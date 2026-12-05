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

public import Papers.arxiv_2502_10909.BalancedCut
public import Papers.arxiv_2502_10909.SubsetDP
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential-Time Approximation Schemes for Feedback Arc Set

This module formalizes all four Feedback Arc Set results of `arXiv:2502.10909`:

* **Lemma 1 (`cor:2approx`, `main.tex` L353)**: Unweighted `FAS` admits a `2`-approximation in
  operational time `O*(2^(τ n / 3))` for every `τ > ω`, via `dkmcAlgorithm` at `k = ⌊n / 2⌋`
  and `wfasExactDP` on both halves.
* **Theorem 1 (`thm:fas`, `main.tex` L429)**: For every `ε > 0`, there is `δ_ε > 0` such that
  unweighted `FAS` is `(1 + ε)`-approximated in operational time `O((2 - δ_ε)^n)` via inductive
  boosting (`1 + 1 / k → 1 + 1 / (k + 1)`) using `wfasSubsetDP`.
* **Proposition 6 (`cor:3approx`, `main.tex` L749)**: Weighted `WFAS` admits a `3`-approximation
  in operational time `O(2^(τ n / 3) · log₂(w_max) · (n^2 + 1))` for every `τ > ω` under the
  Section 4 standing assumption `w_max > n` (correcting the `$k^2$` copy-paste typo in `main.tex`
  L751), via `wdkmcTwoApprox` at `k = ⌊n / 2⌋` and `wfasExactDP` on both halves.
* **Theorem 3 (`main.tex` L768)**: For every `ε > 0`, there is `δ_ε > 0` such that weighted
  `WFAS` is `(1 + ε)`-approximated in operational time `O((2 - δ_ε)^n · log₂(w_max))` under
  `w_max > n` (and `O((2 - δ_ε)^n · wordBits(max 1 (6 n^2 w_max)))` unconditionally), via
  inductive boosting (`1 + 2 / k → 1 + 2 / (k + 1)`).
-/

public section

namespace Papers.arxiv_2502_10909

open Finset

/-- Local decidability instance for adjacency in `inducedDigraph`. -/
local instance instDecRelInducedFAS {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    (S : Finset V) : DecidableRel (inducedDigraph G S).Adj := decRelInduced G S

/-- Local decidability instance for adjacency in `complDigraph`. -/
local instance instDecRelComplFAS {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    (L : Finset V) : DecidableRel (complDigraph G L).Adj := decRelCompl G L

/-! ## Helper: Half-Split Exponential Dominance -/

private theorem two_pow_half_le_rpow_third {τ : ℝ} (hτ : matMulExponent < τ) (n : ℕ) :
    (2 : ℝ) ^ (n - n / 2) ≤ 2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by
  have hτ2 : (2 : ℝ) ≤ τ := le_of_lt (lt_of_le_of_lt two_le_matMulExponent hτ)
  have hhalf : ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 + 1 := by
    have h1 : 2 * (n - n / 2) ≤ n + 1 := by omega
    have h1R : (2 : ℝ) * ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hexp : (n : ℝ) / 2 ≤ τ * (n : ℝ) / 3 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  rw [← Real.rpow_natCast (2 : ℝ) (n - n / 2)]
  calc (2 : ℝ) ^ ((n - n / 2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (τ * (n : ℝ) / 3 + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (2 : ℝ) ^ (τ * (n : ℝ) / 3) * 2 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ = 2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by ring

private theorem poly_mul_two_pow_half_le_rpow_third {τ : ℝ} (hτ : matMulExponent < τ) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ((n : ℝ) + 1) ^ d * (2 : ℝ) ^ (n - n / 2) ≤ C * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by
  have hτ2 : (2 : ℝ) < τ := lt_of_le_of_lt two_le_matMulExponent hτ
  set a : ℝ := (2 : ℝ) ^ ((1 / 2 : ℝ))
  set b : ℝ := (2 : ℝ) ^ (τ / 3)
  have ha1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (by norm_num)
  have hab : a < b := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  obtain ⟨C0, hC0, hpoly⟩ := exists_poly_mul_pow_le_pow ha1 (show 0 < b - a by linarith) d
  refine ⟨2 * C0, by positivity, fun n ↦ ?_⟩
  have hhalf : ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 + 1 := by
    have h1 : 2 * (n - n / 2) ≤ n + 1 := by omega
    have h1R : (2 : ℝ) * ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have h2pow : (2 : ℝ) ^ (n - n / 2) ≤ 2 * a ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) (n - n / 2)]
    have ha_pow : a ^ n = (2 : ℝ) ^ ((n : ℝ) / 2) := by
      dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [ha_pow]
    calc (2 : ℝ) ^ ((n - n / 2 : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hhalf
      _ = 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  have hb_pow : (a + (b - a)) ^ n = (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by
    rw [add_sub_cancel]
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  calc ((n : ℝ) + 1) ^ d * (2 : ℝ) ^ (n - n / 2)
      ≤ ((n : ℝ) + 1) ^ d * (2 * a ^ n) :=
        mul_le_mul_of_nonneg_left h2pow (by positivity)
    _ = 2 * (((n : ℝ) + 1) ^ d * a ^ n) := by ring
    _ ≤ 2 * (C0 * (a + (b - a)) ^ n) := mul_le_mul_of_nonneg_left (hpoly n) (by norm_num)
    _ = 2 * C0 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by rw [hb_pow]; ring

/-! ## Lemma 1 (`cor:2approx`): Unweighted FAS 2-Approximation -/

section UnweightedTwoApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `2`-approximation algorithm for unweighted Feedback Arc Set (`cor:2approx`, `main.tex` L353):
computes an optimal `(⌊n / 2⌋, ⌈n / 2⌉)`-cut `L` via `dkmcAlgorithm`, solves `G[L]` and `G[Lᶜ]`
optimally via `wfasExactDP`, and concatenates the two orderings. -/
noncomputable def fasTwoApprox (G : Digraph V) [DecidableRel G.Adj] : VertexOrdering V :=
  let L := (dkmcAlgorithm G (Nat.div_le_self (Fintype.card V) 2)).1
  let πL := wfasExactDP (inducedDigraph G L) (fun _ _ ↦ 1)
  let πR := wfasExactDP (complDigraph G L) (fun _ _ ↦ 1)
  concatOrdering L πL πR

theorem fasTwoApprox_le (G : Digraph V) [DecidableRel G.Adj] :
    fasCost G (fasTwoApprox G) ≤ 2 * optFAS G := by
  let res := dkmcAlgorithm G (Nat.div_le_self (Fintype.card V) 2)
  let L := res.1
  have hLcard : L.card = Fintype.card V / 2 := res.2.1
  have hLopt : directedCutCard G L = optDKMC G (Fintype.card V / 2) := res.2.2
  have hcost : fasCost G (fasTwoApprox G) =
      optFAS (inducedDigraph G L) + optFAS (complDigraph G L) + directedCutCard G L := by
    unfold fasTwoApprox
    change fasCost G (concatOrdering L
      (wfasExactDP (inducedDigraph G L) (fun _ _ ↦ 1))
      (wfasExactDP (complDigraph G L) (fun _ _ ↦ 1))) = _
    rw [fasCost_concatOrdering, ← wfasCost_one, ← wfasCost_one,
      wfasExactDP_optimal, wfasExactDP_optimal, optFAS_eq_optWFAS, optFAS_eq_optWFAS]
  rw [hcost, hLopt]
  have hsub : optFAS (inducedDigraph G L) + optFAS (complDigraph G L) ≤ optFAS G := by
    rw [optFAS_eq_optWFAS, optFAS_eq_optWFAS, optFAS_eq_optWFAS]
    exact optWFAS_induced_add_compl_le G (fun _ _ ↦ 1) L
  have hcut : optDKMC G (Fintype.card V / 2) ≤ optFAS G :=
    optDKMC_le_optFAS G (Nat.div_le_self (Fintype.card V) 2)
  omega

/-- Operational step count of `fasTwoApprox` on an `n`-vertex digraph. -/
noncomputable def fasTwoApproxSteps (n : ℕ) : ℕ :=
  dkmcSteps n (n / 2) +
    subsetDPStepCost (n / 2) (n / 2) 1 +
    subsetDPStepCost (n - n / 2) (n - n / 2) 1

/-- **Lemma 1 (`cor:2approx`, `main.tex` L353)**:
Unweighted `FAS` admits a `2`-approximation (`fasTwoApprox`) running in operational time
`O*(2^(τ n / 3))` for every `τ > ω`. -/
theorem lemma_fas_two_approx {τ : ℝ} (hτ : matMulExponent < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (fasTwoApproxSteps n : ℝ) ≤ C * ((n : ℝ) + 1) ^ 6 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by
  obtain ⟨C1, hC1, hdkmc⟩ := proposition_dkmc hτ
  refine ⟨C1 + 8, by positivity, fun n ↦ ?_⟩
  have h1 := hdkmc n (n / 2) (Nat.div_le_self n 2)
  have h1' : (dkmcSteps n (n / 2) : ℝ) ≤
      C1 * ((n : ℝ) + 1) ^ 6 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) :=
    h1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hwb1 : wordBits 1 = 1 := by rw [wordBits_eq]; norm_num
  have hdp1 : (subsetDPStepCost (n / 2) (n / 2) 1 : ℝ) ≤
      2 * ((n : ℝ) + 1) ^ 6 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by
    have hle := subsetDPStepCost_full_le (n / 2) 1
    rw [hwb1, mul_one] at hle
    have hcast : (subsetDPStepCost (n / 2) (n / 2) 1 : ℝ) ≤
        (2 : ℝ) ^ (n / 2) * (((n / 2 : ℕ) : ℝ) + 1) ^ 2 := by
      have : ((subsetDPStepCost (n / 2) (n / 2) 1 : ℕ) : ℝ) ≤
          ((2 ^ (n / 2) * ((n / 2 + 1) * (n / 2 + 1)) : ℕ) : ℝ) := by exact_mod_cast hle
      simpa [sq] using this
    have h2le : (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ (n - n / 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpoly : (((n / 2 : ℕ) : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 6 := by
      have hdiv : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 2
      have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      calc (((n / 2 : ℕ) : ℝ) + 1) ^ 2
          ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        _ ≤ ((n : ℝ) + 1) ^ 6 := pow_le_pow_right₀ hge1 (by norm_num)
    have h3 := two_pow_half_le_rpow_third hτ n
    calc (subsetDPStepCost (n / 2) (n / 2) 1 : ℝ)
        ≤ (2 : ℝ) ^ (n - n / 2) * ((n : ℝ) + 1) ^ 6 :=
          hcast.trans (mul_le_mul h2le hpoly (by positivity) (by positivity))
      _ ≤ (2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3)) * ((n : ℝ) + 1) ^ 6 :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 2 * ((n : ℝ) + 1) ^ 6 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by ring
  have hdp2 : (subsetDPStepCost (n - n / 2) (n - n / 2) 1 : ℝ) ≤
      2 * ((n : ℝ) + 1) ^ 6 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by
    have hle := subsetDPStepCost_full_le (n - n / 2) 1
    rw [hwb1, mul_one] at hle
    have hcast : (subsetDPStepCost (n - n / 2) (n - n / 2) 1 : ℝ) ≤
        (2 : ℝ) ^ (n - n / 2) * (((n - n / 2 : ℕ) : ℝ) + 1) ^ 2 := by
      have : ((subsetDPStepCost (n - n / 2) (n - n / 2) 1 : ℕ) : ℝ) ≤
          ((2 ^ (n - n / 2) * ((n - n / 2 + 1) * (n - n / 2 + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hle
      simpa [sq] using this
    have hpoly : (((n - n / 2 : ℕ) : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 6 := by
      have hsub : ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (n / 2)
      have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      calc (((n - n / 2 : ℕ) : ℝ) + 1) ^ 2
          ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        _ ≤ ((n : ℝ) + 1) ^ 6 := pow_le_pow_right₀ hge1 (by norm_num)
    have h3 := two_pow_half_le_rpow_third hτ n
    calc (subsetDPStepCost (n - n / 2) (n - n / 2) 1 : ℝ)
        ≤ (2 : ℝ) ^ (n - n / 2) * ((n : ℝ) + 1) ^ 6 :=
          hcast.trans (mul_le_mul_of_nonneg_left hpoly (by positivity))
      _ ≤ (2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3)) * ((n : ℝ) + 1) ^ 6 :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 2 * ((n : ℝ) + 1) ^ 6 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by ring
  have hnonneg : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 6 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by positivity
  simp only [fasTwoApproxSteps, Nat.cast_add]
  nlinarith

/-- Base-case sub-`2^n` bound for `fasTwoApproxSteps` using `ω ≤ 9 / 4 < 5 / 2`. -/
theorem exists_fasTwoApproxSteps_subtwo :
    ∃ (δ C : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < C ∧
      ∀ n : ℕ, (fasTwoApproxSteps n : ℝ) ≤ C * (2 - δ) ^ n := by
  have hτ : matMulExponent < (5 / 2 : ℝ) :=
    lt_of_le_of_lt matMulExponent_le_nine_quarters (by norm_num)
  obtain ⟨C1, hC1, hstep⟩ := lemma_fas_two_approx hτ
  set a : ℝ := (2 : ℝ) ^ ((5 / 6 : ℝ))
  have ha1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (by norm_num)
  have ha2 : a < 2 := by
    dsimp [a]
    calc (2 : ℝ) ^ ((5 / 6 : ℝ)) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  set δ : ℝ := (2 - a) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  obtain ⟨C2, hC2, hpoly⟩ := exists_poly_mul_pow_le_pow ha1 hδ0 6
  refine ⟨δ, C1 * C2, hδ0, hδ1, by positivity, fun n ↦ ?_⟩
  have ha_pow : a ^ n = (2 : ℝ) ^ ((5 / 2 : ℝ) * (n : ℝ) / 3) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hsum : a + δ = 2 - δ := by dsimp [δ]; ring
  calc (fasTwoApproxSteps n : ℝ)
      ≤ C1 * (((n : ℝ) + 1) ^ 6 * a ^ n) := by rw [ha_pow]; linarith [hstep n]
    _ ≤ C1 * (C2 * (a + δ) ^ n) := mul_le_mul_of_nonneg_left (hpoly n) hC1.le
    _ = C1 * C2 * (2 - δ) ^ n := by rw [hsum]; ring

end UnweightedTwoApprox

/-! ## Proposition 6 (`cor:3approx`): Weighted FAS 3-Approximation -/

section WeightedThreeApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `3`-approximation algorithm for Weighted Feedback Arc Set (`cor:3approx`, `main.tex` L749):
computes a `2`-approximate weighted `(⌊n / 2⌋, ⌈n / 2⌉)`-cut `L` via `wdkmcTwoApprox`, solves
`G[L]` and `G[Lᶜ]` optimally via `wfasExactDP`, and concatenates the two orderings. -/
noncomputable def wfasThreeApprox (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    VertexOrdering V :=
  let L := (wdkmcTwoApprox G w (Nat.div_le_self (Fintype.card V) 2)).1
  let πL := wfasExactDP (inducedDigraph G L) (fun u v ↦ w u.1 v.1)
  let πR := wfasExactDP (complDigraph G L) (fun u v ↦ w u.1 v.1)
  concatOrdering L πL πR

theorem wfasThreeApprox_le (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    wfasCost G w (wfasThreeApprox G w) ≤ 3 * optWFAS G w := by
  let res := wdkmcTwoApprox G w (Nat.div_le_self (Fintype.card V) 2)
  let L := res.1
  have hLcut : weightedDirectedCut G w L ≤ 2 * optWDKMC G w (Fintype.card V / 2) := res.2.2
  have hcost : wfasCost G w (wfasThreeApprox G w) =
      optWFAS (inducedDigraph G L) (fun u v ↦ w u.1 v.1) +
      optWFAS (complDigraph G L) (fun u v ↦ w u.1 v.1) +
      weightedDirectedCut G w L := by
    unfold wfasThreeApprox
    change wfasCost G w (concatOrdering L
      (wfasExactDP (inducedDigraph G L) (fun u v ↦ w u.1 v.1))
      (wfasExactDP (complDigraph G L) (fun u v ↦ w u.1 v.1))) = _
    rw [wfasCost_concatOrdering, wfasExactDP_optimal, wfasExactDP_optimal]
  rw [hcost]
  have hsub := optWFAS_induced_add_compl_le G w L
  have hcut := optWDKMC_le_optWFAS G w (Nat.div_le_self (Fintype.card V) 2)
  omega

/-- Operational step count of `wfasThreeApprox` on an `n`-vertex digraph with max arc weight
`wmax`. -/
noncomputable def wfasThreeApproxSteps (n wmax : ℕ) : ℕ :=
  wdkmcSteps n (n / 2) wmax 1 +
    subsetDPStepCost (n / 2) (n / 2) wmax +
    subsetDPStepCost (n - n / 2) (n - n / 2) wmax

/-- Bit-length upper bound `wordBits (max 1 ((6 n^2 + 1) wmax)) ≤ 12 log₂(wmax)` under the
Section 4 standing assumption `n < wmax` and `2 ≤ wmax`. -/
theorem wordBits_scaled_le_logb {n wmax : ℕ} (hnw : n < wmax) (hw2 : 2 ≤ wmax) :
    (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ) ≤ 12 * Real.logb 2 (wmax : ℝ) := by
  have hn_le : n ≤ wmax := le_of_lt hnw
  have hw1 : 1 ≤ wmax := by omega
  have h1 : max 1 ((6 * (n * n) + 1) * wmax) ≤ wmax ^ 6 := by
    have hnn : n * n ≤ wmax * wmax := Nat.mul_le_mul hn_le hn_le
    have h7 : (6 * (n * n) + 1) * wmax ≤ 8 * wmax ^ 3 := by
      have : 1 ≤ wmax * wmax := Nat.mul_pos hw1 hw1
      nlinarith
    have h23 : 8 ≤ wmax ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ wmax ^ 3 := Nat.pow_le_pow_left hw2 3
    have h8 : 8 * wmax ^ 3 ≤ wmax ^ 6 := by
      calc 8 * wmax ^ 3 ≤ wmax ^ 3 * wmax ^ 3 := Nat.mul_le_mul_right _ h23
        _ = wmax ^ 6 := by ring
    exact max_le (Nat.one_le_pow 6 wmax hw1) (h7.trans h8)
  have hwb6 : (wordBits (wmax ^ 6) : ℝ) ≤ 2 * Real.logb 2 ((wmax ^ 6 : ℕ) : ℝ) :=
    wordBits_le_real_logb (by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
        _ ≤ wmax ^ 6 := Nat.pow_le_pow_left hw2 6)
  have hlog6 : Real.logb 2 ((wmax ^ 6 : ℕ) : ℝ) = 6 * Real.logb 2 (wmax : ℝ) := by
    rw [Nat.cast_pow, Real.logb_pow]; ring
  have hcast : (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ) ≤ (wordBits (wmax ^ 6) : ℝ) := by
    exact_mod_cast wordBits_mono h1
  linarith

/-- General operational step bound for `wfasThreeApproxSteps` valid for all `n, wmax : ℕ`. -/
theorem wfasThreeApproxSteps_bound_general {τ : ℝ} (hτ : matMulExponent < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n wmax : ℕ,
      (wfasThreeApproxSteps n wmax : ℝ) ≤
        C * (2 : ℝ) ^ (τ * (n : ℝ) / 3) *
          (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ) * ((n : ℝ) ^ 2 + 1) := by
  obtain ⟨C1, hC1, hwdkmc⟩ := wdkmcSteps_bound_general hτ
  obtain ⟨C2, hC2, hdp_exp⟩ := poly_mul_two_pow_half_le_rpow_third hτ 2
  refine ⟨C1 + 2 * C2, by positivity, fun n wmax ↦ ?_⟩
  set W := max 1 ((6 * (n * n) + 1) * wmax)
  have hW_ge_6 : max 1 (6 * (n * n) * wmax) ≤ W :=
    max_le (le_max_left 1 _) ((Nat.mul_le_mul_right wmax (Nat.le_succ _)).trans (le_max_right 1 _))
  have hW_ge_w : wmax ≤ W := by
    have h1 : wmax ≤ (6 * (n * n) + 1) * wmax := Nat.le_mul_of_pos_left wmax (Nat.succ_pos _)
    exact h1.trans (le_max_right 1 _)
  have hwb_6 : (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) ≤ (wordBits W : ℝ) := by
    exact_mod_cast wordBits_mono hW_ge_6
  have hwb_w : (wordBits wmax : ℝ) ≤ (wordBits W : ℝ) := by
    exact_mod_cast wordBits_mono hW_ge_w
  have h1 := hwdkmc n (n / 2) wmax 1 one_pos
  have hmax1 : max (1 : ℝ) (1 / 1) = 1 := by norm_num
  rw [hmax1, one_pow, mul_one] at h1
  have hdiv_sq : ((n / 2 : ℕ) : ℝ) ^ 2 + 1 ≤ (n : ℝ) ^ 2 + 1 := by
    have : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 2
    nlinarith
  have h1' : (wdkmcSteps n (n / 2) wmax 1 : ℝ) ≤
      C1 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * (wordBits W : ℝ) * ((n : ℝ) ^ 2 + 1) := by
    have hstep := h1.trans (mul_le_mul_of_nonneg_left hdiv_sq (by positivity))
    have hpos1 : 0 ≤ C1 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by positivity
    have hpos2 : 0 ≤ (n : ℝ) ^ 2 + 1 := by positivity
    have hmono := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwb_6 hpos1) hpos2
    exact hstep.trans (by simpa [mul_assoc] using hmono)
  have hdp_part : ∀ m : ℕ, m ≤ n - n / 2 →
      (subsetDPStepCost m m wmax : ℝ) ≤
        C2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * (wordBits W : ℝ) * ((n : ℝ) ^ 2 + 1) := by
    intro m hm
    have hle := subsetDPStepCost_full_le m wmax
    have hcast : (subsetDPStepCost m m wmax : ℝ) ≤
        (2 : ℝ) ^ m * ((m : ℝ) + 1) ^ 2 * (wordBits wmax : ℝ) := by
      have : ((subsetDPStepCost m m wmax : ℕ) : ℝ) ≤
          ((2 ^ m * ((m + 1) * (m + 1) * wordBits wmax) : ℕ) : ℝ) := by exact_mod_cast hle
      simpa [sq, mul_assoc] using this
    have h2le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (n - n / 2) := pow_le_pow_right₀ (by norm_num) hm
    have hm_le : ((m : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm.trans (Nat.sub_le n (n / 2))
      nlinarith
    have hpoly : ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (n - n / 2) ≤ C2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) :=
      hdp_exp n
    have h1_le_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by nlinarith
    calc (subsetDPStepCost m m wmax : ℝ)
        ≤ (2 : ℝ) ^ m * ((m : ℝ) + 1) ^ 2 * (wordBits wmax : ℝ) := hcast
      _ ≤ ((2 : ℝ) ^ (n - n / 2) * ((n : ℝ) + 1) ^ 2) * (wordBits W : ℝ) :=
          mul_le_mul (mul_le_mul h2le hm_le (by positivity) (by positivity)) hwb_w
            (by positivity) (by positivity)
      _ = (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (n - n / 2)) * (wordBits W : ℝ) := by ring
      _ ≤ (C2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3)) * (wordBits W : ℝ) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ ≤ (C2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * (wordBits W : ℝ)) * ((n : ℝ) ^ 2 + 1) :=
          le_mul_of_one_le_right (by positivity) h1_le_sq
  have hdp1 := hdp_part (n / 2) (by omega)
  have hdp2 := hdp_part (n - n / 2) le_rfl
  simp only [wfasThreeApproxSteps, Nat.cast_add]
  linarith

/-- **Proposition 6 (`cor:3approx`, `main.tex` L749)**:
Weighted Feedback Arc Set admits a `3`-approximation (`wfasThreeApprox`) running in operational
time `O(2^(τ n / 3) · log₂(w_max) · (n^2 + 1))` for every `τ > ω` under the Section 4 standing
assumption `n < wmax` and `2 ≤ wmax` (correcting the `$k^2$` copy-paste typo in `main.tex` L751
to `n^2 + 1`). -/
theorem proposition_wfas_three_approx {τ : ℝ} (hτ : matMulExponent < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n wmax : ℕ, n < wmax → 2 ≤ wmax →
      (wfasThreeApproxSteps n wmax : ℝ) ≤
        C * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * Real.logb 2 (wmax : ℝ) * ((n : ℝ) ^ 2 + 1) := by
  obtain ⟨C0, hC0, hgen⟩ := wfasThreeApproxSteps_bound_general hτ
  refine ⟨12 * C0, by positivity, fun n wmax hnw hw2 ↦ ?_⟩
  have hbase := hgen n wmax
  have hlog := wordBits_scaled_le_logb hnw hw2
  have hpos1 : 0 ≤ C0 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by positivity
  have hpos2 : 0 ≤ (n : ℝ) ^ 2 + 1 := by positivity
  have hmono := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hpos1) hpos2
  calc (wfasThreeApproxSteps n wmax : ℝ)
      ≤ C0 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * (12 * Real.logb 2 (wmax : ℝ)) * ((n : ℝ) ^ 2 + 1) :=
        hbase.trans (by simpa [mul_assoc] using hmono)
    _ = 12 * C0 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * Real.logb 2 (wmax : ℝ) * ((n : ℝ) ^ 2 + 1) := by
        ring

/-- Base-case sub-`2^n` bound for `wfasThreeApproxSteps` using `ω ≤ 9 / 4 < 5 / 2`. -/
theorem exists_wfasThreeApproxSteps_subtwo :
    ∃ (δ C : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < C ∧
      ∀ n wmax : ℕ,
        (wfasThreeApproxSteps n wmax : ℝ) ≤
          C * (2 - δ) ^ n * (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ) := by
  have hτ : matMulExponent < (5 / 2 : ℝ) :=
    lt_of_le_of_lt matMulExponent_le_nine_quarters (by norm_num)
  obtain ⟨C1, hC1, hstep⟩ := wfasThreeApproxSteps_bound_general hτ
  set a : ℝ := (2 : ℝ) ^ ((5 / 6 : ℝ))
  have ha1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (by norm_num)
  have ha2 : a < 2 := by
    dsimp [a]
    calc (2 : ℝ) ^ ((5 / 6 : ℝ)) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  set δ : ℝ := (2 - a) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  obtain ⟨C2, hC2, hpoly⟩ := exists_poly_mul_pow_le_pow ha1 hδ0 2
  refine ⟨δ, C1 * C2, hδ0, hδ1, by positivity, fun n wmax ↦ ?_⟩
  have ha_pow : a ^ n = (2 : ℝ) ^ ((5 / 2 : ℝ) * (n : ℝ) / 3) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hsum : a + δ = 2 - δ := by dsimp [δ]; ring
  have hsq : (n : ℝ) ^ 2 + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have h1 := hstep n wmax
  rw [← ha_pow] at h1
  set W : ℝ := (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ)
  have hW_nonneg : 0 ≤ W := by positivity
  calc (wfasThreeApproxSteps n wmax : ℝ)
      ≤ C1 * a ^ n * W * ((n : ℝ) ^ 2 + 1) := h1
    _ ≤ C1 * (((n : ℝ) + 1) ^ 2 * a ^ n) * W := by
        have hpos : 0 ≤ C1 * a ^ n * W := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsq hpos
        linarith
    _ ≤ C1 * (C2 * (a + δ) ^ n) * W := by
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpoly n) hC1.le) hW_nonneg
        simpa [mul_assoc] using hmul
    _ = C1 * C2 * (2 - δ) ^ n * W := by rw [hsum]; ring

end WeightedThreeApprox

/-! ## Unified Inductive Boosting Framework (Theorems 1 & 3) -/

section FASBoosting

/-- A concrete `(1 + c / k)`-approximation algorithm for Weighted Feedback Arc Set (restricted to
a weight predicate `P : (V → V → ℕ) → Prop`, namely `w = fun _ _ ↦ 1` for unweighted `FAS` or
`True` for arbitrary weights `WFAS`), carrying both its ordering solver and operational step
count. -/
structure WFASApproxAlg.{u} (c k : ℕ) (weighted : Bool) where
  /-- Computes a `(1 + c / k)`-approximate vertex ordering for any admissible weighted digraph. -/
  solve : ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ),
    (weighted = false → ∀ u v, w u v = 1) → VertexOrdering V
  /-- Operational step count on an `n`-vertex digraph with maximum arc weight `wmax`. -/
  steps : ℕ → ℕ → ℕ
  /-- Approximation ratio guarantee: `k * wfasCost ≤ (k + c) * optWFAS`. -/
  approx : ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (hw : weighted = false → ∀ u v, w u v = 1),
    k * wfasCost G w (solve G w hw) ≤ (k + c) * optWFAS G w

/-- Single boosting step (`main.tex` L446–492 & L775–814): given a `(1 + c / k)`-approximation
algorithm `prev` (`1 ≤ c`, `1 ≤ k`) and prefix ratio `α ∈ (0, 1 / 2)`, constructs a
`(1 + c / (k + 1))`-approximation algorithm by running `wfasSubsetDP` up to size `s = ⌊α n⌋`,
solving `G[V \ V*]` exactly for a minimum-cut `s`-subset `V*`, and calling `prev` on `G[V \ S]`
for all `s`-subsets `S`. -/
noncomputable def fasBoostStep.{u} {c k : ℕ} {weighted : Bool}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (prev : WFASApproxAlg.{u} c k weighted)
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    WFASApproxAlg.{u} c (k + 1) weighted where
  solve := fun {V} _ _ G _ w hw ↦
    let n := Fintype.card V
    let s := Nat.floor (α * (n : ℝ))
    have hs : s ≤ n := by
      have h1 : (s : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (mul_nonneg hα0.le (Nat.cast_nonneg n))
      have h2 : (s : ℝ) ≤ (n : ℝ) := h1.trans (by nlinarith)
      exact_mod_cast h2
    let dom := (Finset.univ : Finset V).powersetCard s
    have hne : dom.Nonempty := by
      obtain ⟨L, -, hL⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (by simpa)
      exact ⟨L, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL⟩⟩
    let Vstar := (Finset.exists_min_image dom (fun S ↦ weightedDirectedCut G w S) hne).choose
    let πExact := concatOrdering Vstar (wfasSubsetDP G w Vstar)
      (wfasExactDP (complDigraph G Vstar) (fun a b ↦ w a.1 b.1))
    let cand (S : Finset V) : VertexOrdering V :=
      concatOrdering S (wfasSubsetDP G w S)
        (prev.solve (complDigraph G S) (fun a b ↦ w a.1 b.1) (fun h a b ↦ hw h a.1 b.1))
    let Sbest := (Finset.exists_min_image dom (fun S ↦ wfasCost G w (cand S)) hne).choose
    if wfasCost G w πExact ≤ wfasCost G w (cand Sbest) then πExact else cand Sbest
  steps n wmax :=
    let s := Nat.floor (α * (n : ℝ))
    subsetDPStepCost n s wmax +
      subsetDPStepCost (n - s) (n - s) wmax +
      Nat.choose n s * (prev.steps (n - s) wmax + (n + 1) * (n + 1) * wordBits wmax) +
      (n + 1) * (n + 1) * wordBits wmax
  approx := by
    intro V _ _ G _ w hw
    dsimp only
    set n := Fintype.card V
    set s := Nat.floor (α * (n : ℝ))
    have hs : s ≤ n := by
      have h1 : (s : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (mul_nonneg hα0.le (Nat.cast_nonneg n))
      have h2 : (s : ℝ) ≤ (n : ℝ) := h1.trans (by nlinarith)
      exact_mod_cast h2
    set dom := (Finset.univ : Finset V).powersetCard s
    have hne : dom.Nonempty := by
      obtain ⟨L, -, hL⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (by simpa)
      exact ⟨L, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL⟩⟩
    set hVstar := Finset.exists_min_image dom (fun S ↦ weightedDirectedCut G w S) hne
    set Vstar := hVstar.choose
    set πExact := concatOrdering Vstar (wfasSubsetDP G w Vstar)
      (wfasExactDP (complDigraph G Vstar) (fun a b ↦ w a.1 b.1))
    let cand (S : Finset V) : VertexOrdering V :=
      concatOrdering S (wfasSubsetDP G w S)
        (prev.solve (complDigraph G S) (fun a b ↦ w a.1 b.1) (fun h a b ↦ hw h a.1 b.1))
    set hSbest := Finset.exists_min_image dom (fun S ↦ wfasCost G w (cand S)) hne
    set Sbest := hSbest.choose
    set πOut := if wfasCost G w πExact ≤ wfasCost G w (cand Sbest) then πExact else cand Sbest
    have hle_exact : wfasCost G w πOut ≤ wfasCost G w πExact := by
      dsimp only [πOut]; split_ifs with h <;> omega
    have hle_cand : ∀ S ∈ dom, wfasCost G w πOut ≤ wfasCost G w (cand S) := by
      intro S hS
      have h1 : wfasCost G w πOut ≤ wfasCost G w (cand Sbest) := by
        dsimp only [πOut]; split_ifs with h <;> omega
      exact h1.trans (hSbest.choose_spec.2 S hS)
    by_cases hcase : (k + 1) * weightedDirectedCut G w Vstar ≤ c * optWFAS G w
    · -- Case 1: `a(V*) ≤ (c / (k + 1)) · OPT`, so the exact-suffix candidate for `V*` succeeds.
      have hcost_ex : wfasCost G w πExact ≤ optWFAS G w + weightedDirectedCut G w Vstar := by
        dsimp only [πExact]
        rw [wfasCost_concatOrdering, wfasSubsetDP_optimal, wfasExactDP_optimal]
        have hsub := optWFAS_induced_add_compl_le G w Vstar
        omega
      have h1 : (k + 1) * wfasCost G w πOut ≤
          (k + 1) * (optWFAS G w + weightedDirectedCut G w Vstar) :=
        Nat.mul_le_mul_left (k + 1) (hle_exact.trans hcost_ex)
      nlinarith
    · -- Case 2: `a(V*) > (c / (k + 1)) · OPT`, so taking the `s`-prefix `V''` of an optimal
      -- ordering guarantees `OPT(G[V \ V'']) ≤ (k / (k + 1)) · OPT`.
      obtain ⟨V'', hV''_card, hdecomp⟩ := optWFAS_prefix_decomposition G w hs
      have hV''_mem : V'' ∈ dom :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hV''_card⟩
      have hcut_ge : c * optWFAS G w < (k + 1) * weightedDirectedCut G w V'' := by
        have hminV : weightedDirectedCut G w Vstar ≤ weightedDirectedCut G w V'' :=
          hVstar.choose_spec.2 V'' hV''_mem
        have : (k + 1) * weightedDirectedCut G w Vstar ≤ (k + 1) * weightedDirectedCut G w V'' :=
          Nat.mul_le_mul_left (k + 1) hminV
        omega
      have hR_le : (k + 1) * optWFAS (complDigraph G V'') (fun a b ↦ w a.1 b.1) ≤
          k * optWFAS G w := by
        have h1 : optWFAS G w ≤ (k + 1) * weightedDirectedCut G w V'' := by
          have : 1 * optWFAS G w ≤ c * optWFAS G w := Nat.mul_le_mul_right _ hc
          omega
        nlinarith
      have hcost_V'' : wfasCost G w (cand V'') =
          optWFAS (inducedDigraph G V'') (fun a b ↦ w a.1 b.1) +
          wfasCost (complDigraph G V'') (fun a b ↦ w a.1 b.1)
            (prev.solve (complDigraph G V'') (fun a b ↦ w a.1 b.1) (fun h a b ↦ hw h a.1 b.1)) +
          weightedDirectedCut G w V'' := by
        dsimp only [cand]
        rw [wfasCost_concatOrdering, wfasSubsetDP_optimal]
      have hprev := prev.approx (complDigraph G V'') (fun a b ↦ w a.1 b.1)
        (fun h a b ↦ hw h a.1 b.1)
      have hmul : k * ((k + 1) * wfasCost G w (cand V'')) ≤
          k * ((k + 1 + c) * optWFAS G w) := by
        rw [hcost_V'']
        set L := optWFAS (inducedDigraph G V'') (fun a b ↦ w a.1 b.1)
        set R := optWFAS (complDigraph G V'') (fun a b ↦ w a.1 b.1)
        set A := weightedDirectedCut G w V''
        set costR := wfasCost (complDigraph G V'') (fun a b ↦ w a.1 b.1)
          (prev.solve (complDigraph G V'') (fun a b ↦ w a.1 b.1) (fun h a b ↦ hw h a.1 b.1))
        have hstep1 : (k + 1) * (k * L + k * costR + k * A) ≤
            (k + 1) * (k * L + (k + c) * R + k * A) :=
          Nat.mul_le_mul_left (k + 1) (by omega)
        have hstep2 : (k + 1) * (k * L + (k + c) * R + k * A) =
            k * (k + 1) * (L + A + R) + c * ((k + 1) * R) := by ring
        have hstep2b : k * (k + 1) * (L + A + R) ≤ k * (k + 1) * optWFAS G w :=
          Nat.mul_le_mul_left (k * (k + 1)) hdecomp
        have hstep3 : c * ((k + 1) * R) ≤ c * (k * optWFAS G w) :=
          Nat.mul_le_mul_left c hR_le
        calc k * ((k + 1) * (L + costR + A))
            = (k + 1) * (k * L + k * costR + k * A) := by ring
          _ ≤ k * (k + 1) * optWFAS G w + c * (k * optWFAS G w) := by linarith
          _ = k * ((k + 1 + c) * optWFAS G w) := by ring
      have hcancel : (k + 1) * wfasCost G w (cand V'') ≤ (k + 1 + c) * optWFAS G w :=
        Nat.le_of_mul_le_mul_left hmul (by omega)
      exact (Nat.mul_le_mul_left (k + 1) (hle_cand V'' hV''_mem)).trans hcancel

/-! ## Theorem 1 (`thm:fas`): Unweighted FAS `(1 + ε)`-Approximation Scheme -/

/-- Inductive construction of `(1 + 1 / k)`-approximation algorithms for unweighted `FAS`
running in `O((2 - δ_k)^n)` operational time (`thm:fas`, `main.tex` L435–492). -/
theorem exists_fas_inv_approx.{u} :
    ∀ k : ℕ, 1 ≤ k →
      ∃ (δ C : ℝ) (alg : WFASApproxAlg.{u} 1 k false),
        0 < δ ∧ δ < 1 ∧ 0 < C ∧
        ∀ n : ℕ, (alg.steps n 1 : ℝ) ≤ C * (2 - δ) ^ n := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨δ, C, hδ0, hδ1, hC, hbound⟩ := exists_fasTwoApproxSteps_subtwo
    refine ⟨δ, C,
      { solve := fun G _ _ _ ↦ fasTwoApprox G
        steps := fun n _ ↦ fasTwoApproxSteps n
        approx := fun G _ w hw ↦ by
          have hw1 : w = fun _ _ ↦ 1 := funext fun u ↦ funext fun v ↦ hw rfl u v
          subst hw1
          rw [wfasCost_one, ← optFAS_eq_optWFAS]
          simpa using fasTwoApprox_le G },
      hδ0, hδ1, hC, fun n ↦ hbound n⟩
  | succ k hk ih =>
    obtain ⟨δ, Cprev, prev, hδ0, hδ1, hCprev, hprev_bound⟩ := ih
    obtain ⟨α, δ', Cstep, hα0, hαhalf, hδ'0, hδ'1, hCstep, hstep⟩ :=
      exists_fas_boost_step_bound hδ0 hδ1 2
    let alg := fasBoostStep (le_refl 1) hk prev hα0 hαhalf
    refine ⟨δ', (3 + Cprev + 1) * Cstep, alg, hδ'0, hδ'1, by positivity, fun n ↦ ?_⟩
    set s := Nat.floor (α * (n : ℝ))
    obtain ⟨hb1, hb2, hb3⟩ := hstep n
    have hwb1 : wordBits 1 = 1 := by rw [wordBits_eq]; norm_num
    have hsn : s ≤ n := by
      have h1 : (s : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (mul_nonneg hα0.le (Nat.cast_nonneg n))
      have h2 : (s : ℝ) ≤ (n : ℝ) := h1.trans (by nlinarith)
      exact_mod_cast h2
    have ht1 : (subsetDPStepCost n s 1 : ℝ) ≤ Cstep * (2 - δ') ^ n := by
      have heq : (subsetDPStepCost n s 1 : ℝ) =
          ((n : ℝ) + 1) ^ 2 * ((∑ j ∈ Finset.range (s + 1), Nat.choose n j : ℕ) : ℝ) := by
        rw [subsetDPStepCost_eq, hwb1, mul_one]
        push_cast; ring
      rw [heq]; exact hb1
    have ht2 : (subsetDPStepCost (n - s) (n - s) 1 : ℝ) ≤ Cstep * (2 - δ') ^ n := by
      have hle := subsetDPStepCost_full_le (n - s) 1
      rw [hwb1, mul_one] at hle
      have hcast : (subsetDPStepCost (n - s) (n - s) 1 : ℝ) ≤
          ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (n - s) := by
        have h1 : ((subsetDPStepCost (n - s) (n - s) 1 : ℕ) : ℝ) ≤
            ((2 ^ (n - s) * ((n - s + 1) * (n - s + 1)) : ℕ) : ℝ) := by exact_mod_cast hle
        have hsub : ((n - s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n s
        have hsq : (((n - s : ℕ) : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        have h2 : (2 : ℝ) ^ (n - s) * (((n - s : ℕ) : ℝ) + 1) ^ 2 ≤
            (2 : ℝ) ^ (n - s) * ((n : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have h1' : (subsetDPStepCost (n - s) (n - s) 1 : ℝ) ≤
            (2 : ℝ) ^ (n - s) * (((n - s : ℕ) : ℝ) + 1) ^ 2 := by
          simpa [sq, mul_assoc] using h1
        linarith
      exact hcast.trans hb3
    have ht3 : (Nat.choose n s : ℝ) *
        ((prev.steps (n - s) 1 : ℝ) + ((n : ℝ) + 1) * ((n : ℝ) + 1) * 1) ≤
        (Cprev + 1) * Cstep * (2 - δ') ^ n := by
      have hp := hprev_bound (n - s)
      have h2δ_ge1 : (1 : ℝ) ≤ (2 - δ) ^ (n - s) := one_le_pow₀ (by linarith)
      have hge1_sq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
      have hch_nonneg : (0 : ℝ) ≤ (Nat.choose n s : ℝ) := Nat.cast_nonneg _
      have ha : (Nat.choose n s : ℝ) * (prev.steps (n - s) 1 : ℝ) ≤
          Cprev * (Cstep * (2 - δ') ^ n) := by
        calc (Nat.choose n s : ℝ) * (prev.steps (n - s) 1 : ℝ)
            ≤ (Nat.choose n s : ℝ) * (Cprev * (2 - δ) ^ (n - s)) :=
              mul_le_mul_of_nonneg_left hp hch_nonneg
          _ ≤ Cprev * (((n : ℝ) + 1) ^ 2 * (Nat.choose n s : ℝ) * (2 - δ) ^ (n - s)) := by
              have hprod : 0 ≤ (Nat.choose n s : ℝ) * (2 - δ) ^ (n - s) := by
                exact mul_nonneg hch_nonneg (pow_nonneg (by linarith) _)
              have := mul_le_mul_of_nonneg_right hge1_sq hprod
              nlinarith
          _ ≤ Cprev * (Cstep * (2 - δ') ^ n) := mul_le_mul_of_nonneg_left hb2 hCprev.le
      have hb : (Nat.choose n s : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 1) * 1) ≤
          Cstep * (2 - δ') ^ n := by
        calc (Nat.choose n s : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 1) * 1)
            = ((n : ℝ) + 1) ^ 2 * (Nat.choose n s : ℝ) * 1 := by ring
          _ ≤ ((n : ℝ) + 1) ^ 2 * (Nat.choose n s : ℝ) * (2 - δ) ^ (n - s) :=
              mul_le_mul_of_nonneg_left h2δ_ge1 (by positivity)
          _ ≤ Cstep * (2 - δ') ^ n := hb2
      linarith
    have ht4 : ((n : ℝ) + 1) * ((n : ℝ) + 1) * 1 ≤ Cstep * (2 - δ') ^ n := by
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (n - s) := one_le_pow₀ (by norm_num)
      calc ((n : ℝ) + 1) * ((n : ℝ) + 1) * 1
          = ((n : ℝ) + 1) ^ 2 * 1 := by ring
        _ ≤ ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (n - s) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ ≤ Cstep * (2 - δ') ^ n := hb3
    have hsteps_eq : (alg.steps n 1 : ℝ) =
        (subsetDPStepCost n s 1 : ℝ) +
        (subsetDPStepCost (n - s) (n - s) 1 : ℝ) +
        (Nat.choose n s : ℝ) * ((prev.steps (n - s) 1 : ℝ) + ((n : ℝ) + 1) * ((n : ℝ) + 1) * 1) +
        ((n : ℝ) + 1) * ((n : ℝ) + 1) * 1 := by
      dsimp only [alg, fasBoostStep, s]
      simp only [hwb1, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [hsteps_eq]
    linarith

/-- **Theorem 1 (`thm:fas`, `main.tex` L429)**:
For every `ε > 0`, there exist `δ_ε > 0`, `C > 0`, and a concrete approximation algorithm
computing for every finite digraph `G` a vertex ordering `π` with
`fasCost G π ≤ (1 + ε) · optFAS G` in operational time `≤ C · (2 - δ_ε)^n`. -/
theorem theorem_fas_approx_scheme.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ C : ℝ) (solve : ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj], VertexOrdering V) (steps : ℕ → ℕ),
      0 < δ ∧ δ < 1 ∧ 0 < C ∧
      (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        (fasCost G (solve G) : ℝ) ≤ (1 + ε) * (optFAS G : ℝ)) ∧
      (∀ n : ℕ, (steps n : ℝ) ≤ C * (2 - δ) ^ n) := by
  let k := max 1 (Nat.ceil (1 / ε))
  have hk1 : 1 ≤ k := le_max_left 1 _
  obtain ⟨δ, C, alg, hδ0, hδ1, hC, hbound⟩ := exists_fas_inv_approx.{u} k hk1
  refine ⟨δ, C, fun G _ ↦ alg.solve G (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl), fun n ↦ alg.steps n 1,
    hδ0, hδ1, hC, ?_, hbound⟩
  intro V _ _ G _
  have hnat := alg.approx G (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl)
  rw [wfasCost_one, ← optFAS_eq_optWFAS] at hnat
  have hk_ge : 1 / ε ≤ (k : ℝ) :=
    (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (1 / ε)))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1_le : (1 : ℝ) ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hk_ge
  have hreal : (k : ℝ) * (fasCost G (alg.solve G (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl)) : ℝ) ≤
      ((k : ℝ) + 1) * (optFAS G : ℝ) := by exact_mod_cast hnat
  have hopt_nn : (0 : ℝ) ≤ (optFAS G : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ## Theorem 3 (`main.tex` L768): Weighted FAS `(1 + ε)`-Approximation Scheme -/

/-- Inductive construction of `(1 + 2 / k)`-approximation algorithms for Weighted `FAS`
running in `O((2 - δ_k)^n · wordBits(max 1 ((6 n^2 + 1) wmax)))` operational time (`main.tex`
L768–814). -/
theorem exists_wfas_inv_approx.{u} :
    ∀ k : ℕ, 1 ≤ k →
      ∃ (δ C : ℝ) (alg : WFASApproxAlg.{u} 2 k true),
        0 < δ ∧ δ < 1 ∧ 0 < C ∧
        ∀ n wmax : ℕ,
          (alg.steps n wmax : ℝ) ≤
            C * (2 - δ) ^ n * (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨δ, C, hδ0, hδ1, hC, hbound⟩ := exists_wfasThreeApproxSteps_subtwo
    refine ⟨δ, C,
      { solve := fun G _ w _ ↦ wfasThreeApprox G w
        steps := fun n wmax ↦ wfasThreeApproxSteps n wmax
        approx := fun G _ w _ ↦ by
          simpa using wfasThreeApprox_le G w },
      hδ0, hδ1, hC, hbound⟩
  | succ k hk ih =>
    obtain ⟨δ, Cprev, prev, hδ0, hδ1, hCprev, hprev_bound⟩ := ih
    obtain ⟨α, δ', Cstep, hα0, hαhalf, hδ'0, hδ'1, hCstep, hstep⟩ :=
      exists_fas_boost_step_bound hδ0 hδ1 2
    let alg := fasBoostStep (by norm_num : 1 ≤ 2) hk prev hα0 hαhalf
    refine ⟨δ', (3 + Cprev + 1) * Cstep, alg, hδ'0, hδ'1, by positivity, fun n wmax ↦ ?_⟩
    set s := Nat.floor (α * (n : ℝ))
    obtain ⟨hb1, hb2, hb3⟩ := hstep n
    set W : ℝ := (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ)
    have hW_nn : 0 ≤ W := by positivity
    have hCstep_pow_nn : 0 ≤ Cstep * (2 - δ') ^ n :=
      mul_nonneg hCstep.le (pow_nonneg (by linarith) n)
    have hwb_w : (wordBits wmax : ℝ) ≤ W := by
      have h1 : wmax ≤ (6 * (n * n) + 1) * wmax := Nat.le_mul_of_pos_left wmax (Nat.succ_pos _)
      exact Nat.cast_le.mpr (wordBits_mono (h1.trans (le_max_right 1 _)))
    have hwb_sub : (wordBits (max 1 ((6 * ((n - s) * (n - s)) + 1) * wmax)) : ℝ) ≤ W := by
      have hns : n - s ≤ n := Nat.sub_le n s
      have hsq : (n - s) * (n - s) ≤ n * n := Nat.mul_le_mul hns hns
      have hle : max 1 ((6 * ((n - s) * (n - s)) + 1) * wmax) ≤
          max 1 ((6 * (n * n) + 1) * wmax) :=
        max_le (le_max_left 1 _)
          ((Nat.mul_le_mul_right wmax (by omega)).trans (le_max_right 1 _))
      exact Nat.cast_le.mpr (wordBits_mono hle)
    have ht1 : (subsetDPStepCost n s wmax : ℝ) ≤ Cstep * (2 - δ') ^ n * W := by
      have heq : (subsetDPStepCost n s wmax : ℝ) =
          (((n : ℝ) + 1) ^ 2 * ((∑ j ∈ Finset.range (s + 1), Nat.choose n j : ℕ) : ℝ)) *
            (wordBits wmax : ℝ) := by
        rw [subsetDPStepCost_eq]; push_cast; ring
      rw [heq]
      exact mul_le_mul hb1 hwb_w (by positivity) hCstep_pow_nn
    have ht2 : (subsetDPStepCost (n - s) (n - s) wmax : ℝ) ≤ Cstep * (2 - δ') ^ n * W := by
      have hle := subsetDPStepCost_full_le (n - s) wmax
      have hcast : (subsetDPStepCost (n - s) (n - s) wmax : ℝ) ≤
          (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (n - s)) * (wordBits wmax : ℝ) := by
        have h1 : ((subsetDPStepCost (n - s) (n - s) wmax : ℕ) : ℝ) ≤
            ((2 ^ (n - s) * ((n - s + 1) * (n - s + 1) * wordBits wmax) : ℕ) : ℝ) := by
          exact_mod_cast hle
        have hsub : ((n - s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n s
        have hsq : (((n - s : ℕ) : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        have h1' : (subsetDPStepCost (n - s) (n - s) wmax : ℝ) ≤
            ((2 : ℝ) ^ (n - s) * (((n - s : ℕ) : ℝ) + 1) ^ 2) * (wordBits wmax : ℝ) := by
          simpa [sq, mul_assoc] using h1
        refine h1'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ (2 : ℝ) ^ (n - s) by positivity)
        linarith
      exact hcast.trans (mul_le_mul hb3 hwb_w (by positivity) hCstep_pow_nn)
    have ht3 : (Nat.choose n s : ℝ) *
        ((prev.steps (n - s) wmax : ℝ) + ((n : ℝ) + 1) * ((n : ℝ) + 1) * (wordBits wmax : ℝ)) ≤
        (Cprev + 1) * Cstep * (2 - δ') ^ n * W := by
      have hp : (prev.steps (n - s) wmax : ℝ) ≤ Cprev * (2 - δ) ^ (n - s) * W :=
        (hprev_bound (n - s) wmax).trans
          (mul_le_mul_of_nonneg_left hwb_sub (mul_nonneg hCprev.le (pow_nonneg (by linarith) _)))
      have h2δ_ge1 : (1 : ℝ) ≤ (2 - δ) ^ (n - s) := one_le_pow₀ (by linarith)
      have hge1_sq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
      have hch_nn : (0 : ℝ) ≤ (Nat.choose n s : ℝ) := Nat.cast_nonneg _
      have ha : (Nat.choose n s : ℝ) * (prev.steps (n - s) wmax : ℝ) ≤
          Cprev * (Cstep * (2 - δ') ^ n) * W := by
        calc (Nat.choose n s : ℝ) * (prev.steps (n - s) wmax : ℝ)
            ≤ (Nat.choose n s : ℝ) * (Cprev * (2 - δ) ^ (n - s) * W) :=
              mul_le_mul_of_nonneg_left hp hch_nn
          _ = Cprev * ((Nat.choose n s : ℝ) * (2 - δ) ^ (n - s)) * W := by ring
          _ ≤ Cprev * (((n : ℝ) + 1) ^ 2 * (Nat.choose n s : ℝ) * (2 - δ) ^ (n - s)) * W := by
              have hprod : 0 ≤ (Nat.choose n s : ℝ) * (2 - δ) ^ (n - s) :=
                mul_nonneg hch_nn (pow_nonneg (by linarith) _)
              have h1 : (Nat.choose n s : ℝ) * (2 - δ) ^ (n - s) ≤
                  ((n : ℝ) + 1) ^ 2 * (Nat.choose n s : ℝ) * (2 - δ) ^ (n - s) := by
                have := mul_le_mul_of_nonneg_right hge1_sq hprod
                linarith
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCprev.le) hW_nn
          _ ≤ Cprev * (Cstep * (2 - δ') ^ n) * W :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 hCprev.le) hW_nn
      have hb : (Nat.choose n s : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 1) * (wordBits wmax : ℝ)) ≤
          Cstep * (2 - δ') ^ n * W := by
        have hmul_nn : 0 ≤ ((n : ℝ) + 1) ^ 2 * (Nat.choose n s : ℝ) * (2 - δ) ^ (n - s) :=
          mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
        calc (Nat.choose n s : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 1) * (wordBits wmax : ℝ))
            = (((n : ℝ) + 1) ^ 2 * (Nat.choose n s : ℝ) * 1) * (wordBits wmax : ℝ) := by ring
          _ ≤ (((n : ℝ) + 1) ^ 2 * (Nat.choose n s : ℝ) * (2 - δ) ^ (n - s)) * W :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2δ_ge1 (by positivity)) hwb_w
                (by positivity) hmul_nn
          _ ≤ (Cstep * (2 - δ') ^ n) * W := mul_le_mul_of_nonneg_right hb2 hW_nn
      linarith
    have ht4 : ((n : ℝ) + 1) * ((n : ℝ) + 1) * (wordBits wmax : ℝ) ≤ Cstep * (2 - δ') ^ n * W := by
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (n - s) := one_le_pow₀ (by norm_num)
      calc ((n : ℝ) + 1) * ((n : ℝ) + 1) * (wordBits wmax : ℝ)
          = (((n : ℝ) + 1) ^ 2 * 1) * (wordBits wmax : ℝ) := by ring
        _ ≤ (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (n - s)) * W :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1_le (by positivity)) hwb_w
              (by positivity) (by positivity)
        _ ≤ (Cstep * (2 - δ') ^ n) * W := mul_le_mul_of_nonneg_right hb3 hW_nn
    have hsteps_eq : (alg.steps n wmax : ℝ) =
        (subsetDPStepCost n s wmax : ℝ) +
        (subsetDPStepCost (n - s) (n - s) wmax : ℝ) +
        (Nat.choose n s : ℝ) *
          ((prev.steps (n - s) wmax : ℝ) + ((n : ℝ) + 1) * ((n : ℝ) + 1) * (wordBits wmax : ℝ)) +
        ((n : ℝ) + 1) * ((n : ℝ) + 1) * (wordBits wmax : ℝ) := by
      dsimp only [alg, fasBoostStep, s]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [hsteps_eq]
    linarith

/-- **Theorem 3 (Weighted FAS, `main.tex` L768)**:
For every `ε > 0`, there exist `δ_ε > 0`, `C > 0`, and a concrete approximation algorithm
computing for every weighted digraph `(G, w)` a vertex ordering `π` with
`wfasCost G w π ≤ (1 + ε) · optWFAS G w`, in operational time
`≤ C · (2 - δ_ε)^n · log₂(w_max)` under the Section 4 standing assumption `n < w_max` and
`2 ≤ w_max` (and `≤ C · (2 - δ_ε)^n · wordBits(max 1 ((6 n^2 + 1) w_max))` unconditionally). -/
theorem theorem_wfas_approx_scheme.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ C : ℝ) (solve : ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : Digraph V) [DecidableRel G.Adj], (V → V → ℕ) → VertexOrdering V)
      (steps : ℕ → ℕ → ℕ),
      0 < δ ∧ δ < 1 ∧ 0 < C ∧
      (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
        (w : V → V → ℕ), (wfasCost G w (solve G w) : ℝ) ≤ (1 + ε) * (optWFAS G w : ℝ)) ∧
      (∀ n wmax : ℕ, (steps n wmax : ℝ) ≤
        C * (2 - δ) ^ n * (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ)) ∧
      (∀ n wmax : ℕ, n < wmax → 2 ≤ wmax →
        (steps n wmax : ℝ) ≤ (12 * C) * (2 - δ) ^ n * Real.logb 2 (wmax : ℝ)) := by
  let k := max 1 (Nat.ceil (2 / ε))
  have hk1 : 1 ≤ k := le_max_left 1 _
  obtain ⟨δ, C, alg, hδ0, hδ1, hC, hbound⟩ := exists_wfas_inv_approx.{u} k hk1
  refine ⟨δ, C, fun G _ w ↦ alg.solve G w (fun h ↦ by cases h), alg.steps,
    hδ0, hδ1, hC, ?_, hbound, ?_⟩
  · intro V _ _ G _ w
    have hnat := alg.approx G w (fun h ↦ by cases h)
    have hk_ge : 2 / ε ≤ (k : ℝ) :=
      (Nat.le_ceil (2 / ε)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 / ε)))
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have h2_le : (2 : ℝ) ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hk_ge
    have hreal : (k : ℝ) * (wfasCost G w (alg.solve G w (fun h ↦ by cases h)) : ℝ) ≤
        ((k : ℝ) + 2) * (optWFAS G w : ℝ) := by exact_mod_cast hnat
    have hopt_nn : (0 : ℝ) ≤ (optWFAS G w : ℝ) := Nat.cast_nonneg _
    nlinarith
  · intro n wmax hnw hw2
    have h1 := hbound n wmax
    have hlog := wordBits_scaled_le_logb hnw hw2
    have hpos : 0 ≤ C * (2 - δ) ^ n := mul_nonneg hC.le (pow_nonneg (by linarith) n)
    have h2 := mul_le_mul_of_nonneg_left hlog hpos
    linarith

end FASBoosting

end Papers.arxiv_2502_10909
