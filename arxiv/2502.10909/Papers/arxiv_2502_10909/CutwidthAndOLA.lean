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

public import Papers.arxiv_2502_10909.FeedbackArcSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential-Time Approximation Algorithms for Cutwidth and Optimal Linear Arrangement

This module formalizes all six Directed Cutwidth, DOLA, and OLA propositions of
`arXiv:2502.10909` (Sections 2 and 4):

* **Proposition 2 (`prop:cw`, `main.tex` L500)**: Unweighted `Directed Cutwidth` admits a
  `2`-approximation in operational time `O*(2^(τ n / 3))` for every `τ > ω`.
* **Proposition 3 (`prop:dola`, `main.tex` L590)**: For every `0 < α < 1`, unweighted `DOLA`
  admits a `(1 + 1 / (1 - α))`-approximation in operational time
  `O*(2^(τ n / 3) + 2^((1 - α / 2) n))` for every `τ > ω`.
* **Proposition 4 (`main.tex` L617)**: For every `0 < α < 1`, unweighted `OLA` admits a
  `(1 + 1 / (2 (1 - α)))`-approximation in operational time
  `O*(2^(τ n / 3) + 2^((1 - α / 2) n))` for every `τ > ω`, using reversal averaging.
* **Proposition 7 (`main.tex` L820)**: For every `0 < ε ≤ 1`, `Weighted Directed Cutwidth` admits
  a `(2 + ε)`-approximation in operational time
  `O(2^(τ n / 3) · log₂(w_max) · (1 / ε)^2 · (n^2 + 1))` for every `τ > ω` under the Section 4
  standing assumption `w_max > n` (correcting the `$k^2$` copy-paste typo in `main.tex` L821).
* **Proposition 8 (`main.tex` L844)**: For every `0 < α < 1`, weighted `DOLA` admits a
  `(1 + 1 / (1 - α))`-approximation in operational time
  `O*((2^(τ n / 3) + 2^((1 - α / 4) n)) · wordBits(max 1 ((6 n^2 + 1) w_max)))` (and with
  `log₂(w_max)` under `w_max > n`).
* **Proposition 9 (`main.tex` L848)**: For every `0 < α < 1`, weighted `OLA` admits a
  `(1 + 1 / (2 (1 - α)))`-approximation in the same operational time bound.
-/

public section

namespace Papers.arxiv_2502_10909

open Finset

/-- Local decidability instance for adjacency in `inducedDigraph`. -/
local instance instDecRelInducedCW {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    (S : Finset V) : DecidableRel (inducedDigraph G S).Adj := decRelInduced G S

/-- Local decidability instance for adjacency in `complDigraph`. -/
local instance instDecRelComplCW {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    (L : Finset V) : DecidableRel (complDigraph G L).Adj := decRelCompl G L

/-- Local decidability instance for adjacency in `bidirect`. -/
local instance instDecRelBidirectCW {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (bidirect G).Adj := decRelBidirect G

/-! ## Propositions 2 & 7: Unweighted and Weighted Directed Cutwidth -/

section DirectedCutwidth

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `2`-approximation algorithm for unweighted `Directed Cutwidth` (`prop:cw`, `main.tex` L500). -/
noncomputable def dcwTwoApprox (G : Digraph V) [DecidableRel G.Adj] : VertexOrdering V :=
  if 2 ≤ Fintype.card V then
    let L := (dkmcAlgorithm G (Nat.div_le_self (Fintype.card V) 2)).1
    let πL := wdcwExactDP (inducedDigraph G L) (fun _ _ ↦ 1)
    let πR := wdcwExactDP (complDigraph G L) (fun _ _ ↦ 1)
    concatOrdering L πL πR
  else
    wdcwExactDP G (fun _ _ ↦ 1)

theorem dcwTwoApprox_le (G : Digraph V) [DecidableRel G.Adj] :
    dcwCost G (dcwTwoApprox G) ≤ 2 * optDCW G := by
  unfold dcwTwoApprox
  split_ifs with h2
  · dsimp only
    set L := (dkmcAlgorithm G (Nat.div_le_self (Fintype.card V) 2)).1
    have hLopt : directedCutCard G L = optDKMC G (Fintype.card V / 2) :=
      (dkmcAlgorithm G (Nat.div_le_self (Fintype.card V) 2)).2.2
    have hcost : dcwCost G (concatOrdering L
        (wdcwExactDP (inducedDigraph G L) (fun _ _ ↦ 1))
        (wdcwExactDP (complDigraph G L) (fun _ _ ↦ 1))) ≤
        max (optDCW (inducedDigraph G L)) (optDCW (complDigraph G L)) + directedCutCard G L := by
      rw [← wdcwCost_one, ← weightedDirectedCut_one, optDCW_eq_optWDCW, optDCW_eq_optWDCW]
      have h := wdcwCost_concatOrdering_le G (fun _ _ ↦ 1) L
        (wdcwExactDP (inducedDigraph G L) (fun _ _ ↦ 1))
        (wdcwExactDP (complDigraph G L) (fun _ _ ↦ 1))
      rw [wdcwExactDP_optimal, wdcwExactDP_optimal] at h
      exact h
    have hL : optDCW (inducedDigraph G L) ≤ optDCW G := by
      rw [optDCW_eq_optWDCW, optDCW_eq_optWDCW]
      exact optWDCW_induced_le G (fun _ _ ↦ 1) L
    have hR : optDCW (complDigraph G L) ≤ optDCW G := by
      rw [optDCW_eq_optWDCW, optDCW_eq_optWDCW]
      exact optWDCW_compl_le G (fun _ _ ↦ 1) L
    have hcut : optDKMC G (Fintype.card V / 2) ≤ optDCW G := by
      rw [optDKMC_eq_optWDKMC, optDCW_eq_optWDCW]
      exact optWDKMC_le_optWDCW G (fun _ _ ↦ 1) (by omega) (by omega)
    have hmax : max (optDCW (inducedDigraph G L)) (optDCW (complDigraph G L)) ≤ optDCW G :=
      max_le hL hR
    omega
  · rw [← wdcwCost_one, wdcwExactDP_optimal, ← optDCW_eq_optWDCW]
    omega

/-- Operational step count of `dcwTwoApprox` on an `n`-vertex digraph. -/
noncomputable def dcwTwoApproxSteps (n : ℕ) : ℕ :=
  if 2 ≤ n then fasTwoApproxSteps n else subsetDPStepCost n n 1

/-- **Proposition 2 (`prop:cw`, `main.tex` L500)**:
Unweighted `Directed Cutwidth` admits a `2`-approximation (`dcwTwoApprox`) running in
operational time `O*(2^(τ n / 3))` for every `τ > ω`. -/
theorem proposition_dcw_two_approx {τ : ℝ} (hτ : matMulExponent < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (dcwTwoApproxSteps n : ℝ) ≤ C * ((n : ℝ) + 1) ^ 6 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by
  obtain ⟨C1, hC1, hfas⟩ := lemma_fas_two_approx hτ
  refine ⟨max C1 8, by positivity, fun n ↦ ?_⟩
  unfold dcwTwoApproxSteps
  split_ifs with h2
  · exact (hfas n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  · have hn1 : n ≤ 1 := by omega
    have hwb1 : wordBits 1 = 1 := by rw [wordBits_eq]; norm_num
    have hle : subsetDPStepCost n n 1 ≤ 8 := by
      have h1 := subsetDPStepCost_full_le n 1
      rw [hwb1, mul_one] at h1
      have h2' : 2 ^ n ≤ 2 := by
        calc 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hn1
          _ = 2 := by norm_num
      have h3 : (n + 1) * (n + 1) ≤ 4 := by nlinarith
      nlinarith
    have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 6 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by
      have hτpos : 0 < τ := lt_of_lt_of_le (by linarith [two_le_matMulExponent]) hτ.le
      have ha : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 6 := one_le_pow₀ (by linarith)
      have hb : (1 : ℝ) ≤ (2 : ℝ) ^ (τ * (n : ℝ) / 3) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      nlinarith
    have h8 : (subsetDPStepCost n n 1 : ℝ) ≤ 8 := by exact_mod_cast hle
    have hmax8 : (8 : ℝ) ≤ max C1 8 := le_max_right _ _
    nlinarith

/-- `(2 + ε)`-approximation algorithm for `Weighted Directed Cutwidth` (`main.tex` L820). -/
noncomputable def wdcwApprox (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {ε : ℝ} (hε : 0 < ε) : VertexOrdering V :=
  if 2 ≤ Fintype.card V then
    let L := (wdkmcAlgorithm G w (Nat.div_le_self (Fintype.card V) 2) hε).1
    let πL := wdcwExactDP (inducedDigraph G L) (fun u v ↦ w u.1 v.1)
    let πR := wdcwExactDP (complDigraph G L) (fun u v ↦ w u.1 v.1)
    concatOrdering L πL πR
  else
    wdcwExactDP G w

theorem wdcwApprox_le (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    (wdcwCost G w (wdcwApprox G w hε) : ℝ) ≤ (2 + ε) * (optWDCW G w : ℝ) := by
  unfold wdcwApprox
  split_ifs with h2
  · let res := wdkmcAlgorithm G w (Nat.div_le_self (Fintype.card V) 2) hε
    let L := res.1
    have hLcut : (weightedDirectedCut G w L : ℝ) ≤
        (1 + ε) * (optWDKMC G w (Fintype.card V / 2) : ℝ) := res.2.2
    have hcost : wdcwCost G w (concatOrdering L
        (wdcwExactDP (inducedDigraph G L) (fun u v ↦ w u.1 v.1))
        (wdcwExactDP (complDigraph G L) (fun u v ↦ w u.1 v.1))) ≤
        optWDCW G w + weightedDirectedCut G w L := by
      have h := wdcwCost_concatOrdering_le G w L
        (wdcwExactDP (inducedDigraph G L) (fun u v ↦ w u.1 v.1))
        (wdcwExactDP (complDigraph G L) (fun u v ↦ w u.1 v.1))
      rw [wdcwExactDP_optimal, wdcwExactDP_optimal] at h
      have hL := optWDCW_induced_le G w L
      have hR := optWDCW_compl_le G w L
      have hmax : max (optWDCW (inducedDigraph G L) (fun u v ↦ w u.1 v.1))
          (optWDCW (complDigraph G L) (fun u v ↦ w u.1 v.1)) ≤ optWDCW G w := max_le hL hR
      omega
    have hcut_le : (optWDKMC G w (Fintype.card V / 2) : ℝ) ≤ (optWDCW G w : ℝ) := by
      exact_mod_cast optWDKMC_le_optWDCW G w (by omega) (by omega)
    have hcostR : (wdcwCost G w (concatOrdering L
        (wdcwExactDP (inducedDigraph G L) (fun u v ↦ w u.1 v.1))
        (wdcwExactDP (complDigraph G L) (fun u v ↦ w u.1 v.1))) : ℝ) ≤
        (optWDCW G w : ℝ) + (weightedDirectedCut G w L : ℝ) := by exact_mod_cast hcost
    change (wdcwCost G w (concatOrdering L _ _) : ℝ) ≤ _
    nlinarith
  · rw [wdcwExactDP_optimal]
    have hnn : (0 : ℝ) ≤ (optWDCW G w : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Operational step count of `wdcwApprox` on an `n`-vertex digraph with max arc weight `wmax`. -/
noncomputable def wdcwApproxSteps (n wmax : ℕ) (ε : ℝ) : ℕ :=
  if 2 ≤ n then
    wdkmcSteps n (n / 2) wmax ε +
      subsetDPStepCost (n / 2) (n / 2) wmax +
      subsetDPStepCost (n - n / 2) (n - n / 2) wmax
  else
    subsetDPStepCost n n wmax

private theorem poly_mul_two_pow_half_le_rpow_third_cw {τ : ℝ} (hτ : matMulExponent < τ)
    (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ((n : ℝ) + 1) ^ d * (2 : ℝ) ^ (n - n / 2) ≤ C * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by
  have h2lt : (2 : ℝ) < τ := lt_of_le_of_lt two_le_matMulExponent hτ
  set a : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ)
  set b : ℝ := (2 : ℝ) ^ (τ / 3)
  have ha1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (by norm_num)
  have hab : a < b := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  obtain ⟨C0, hC0, hpoly⟩ := exists_poly_mul_pow_le_pow ha1 (show 0 < b - a by linarith) d
  refine ⟨2 * C0, by positivity, fun n ↦ ?_⟩
  have hceil : ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 + 1 := by
    have hnat : 2 * (n - n / 2) ≤ n + 1 := by omega
    have hr : (2 : ℝ) * ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have h2pow : (2 : ℝ) ^ (n - n / 2) ≤ 2 * a ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) (n - n / 2)]
    calc (2 : ℝ) ^ ((n - n / 2 : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
      _ = 2 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
          congr 2; ring
      _ = 2 * a ^ n := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hbpow : b ^ n = (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hp := hpoly n
  rw [add_sub_cancel, hbpow] at hp
  calc ((n : ℝ) + 1) ^ d * (2 : ℝ) ^ (n - n / 2)
      ≤ ((n : ℝ) + 1) ^ d * (2 * a ^ n) := mul_le_mul_of_nonneg_left h2pow (by positivity)
    _ = 2 * (((n : ℝ) + 1) ^ d * a ^ n) := by ring
    _ ≤ 2 * (C0 * (2 : ℝ) ^ (τ * (n : ℝ) / 3)) := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = (2 * C0) * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by ring

/-- **Proposition 7 (`main.tex` L820)**:
For every `τ > ω`, there is a uniform constant `C > 0` such that for all `0 < ε ≤ 1`,
all `n, wmax` satisfying `n < wmax` and `2 ≤ wmax` (`main.tex` L707), `wdcwApprox` computes a
`(2 + ε)`-approximation for `Weighted Directed Cutwidth` in operational time
`≤ C * 2^(τ n / 3) * log₂(wmax) * (1 / ε)^2 * (n^2 + 1)` (correcting the `$k^2$` copy-paste typo
in `main.tex` L821 to `n^2 + 1`). -/
theorem proposition_wdcw_approx {τ : ℝ} (hτ : matMulExponent < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n wmax : ℕ) (ε : ℝ),
      0 < ε → ε ≤ 1 → n < wmax → 2 ≤ wmax →
      (wdcwApproxSteps n wmax ε : ℝ) ≤
        C * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * Real.logb 2 (wmax : ℝ) *
          (1 / ε) ^ 2 * ((n : ℝ) ^ 2 + 1) := by
  obtain ⟨C1, hC1, hwdkmc⟩ := proposition_wdkmc hτ
  obtain ⟨C2, hC2, hdp_exp⟩ := poly_mul_two_pow_half_le_rpow_third_cw hτ 2
  refine ⟨C1 + 4 * C2 + 16, by positivity, fun n wmax ε hε0 hε1 hnw hw2 ↦ ?_⟩
  have h1_eps : (1 : ℝ) ≤ (1 / ε) ^ 2 := by
    have : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
    nlinarith
  have hwb_le : (wordBits wmax : ℝ) ≤ 2 * Real.logb 2 (wmax : ℝ) := wordBits_le_real_logb hw2
  have hlog_pos : 0 < Real.logb 2 (wmax : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < wmax by omega))
  unfold wdcwApproxSteps
  split_ifs with h2
  · have h1 := hwdkmc n (n / 2) wmax ε hε0 hε1 hnw hw2
    have hdiv_sq : ((n / 2 : ℕ) : ℝ) ^ 2 + 1 ≤ (n : ℝ) ^ 2 + 1 := by
      have : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 2
      nlinarith
    have h1' : (wdkmcSteps n (n / 2) wmax ε : ℝ) ≤
        C1 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * Real.logb 2 (wmax : ℝ) *
          (1 / ε) ^ 2 * ((n : ℝ) ^ 2 + 1) :=
      h1.trans (mul_le_mul_of_nonneg_left hdiv_sq (by positivity))
    have hdp_part : ∀ m : ℕ, m ≤ n - n / 2 →
        (subsetDPStepCost m m wmax : ℝ) ≤
          2 * C2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * Real.logb 2 (wmax : ℝ) *
            (1 / ε) ^ 2 * ((n : ℝ) ^ 2 + 1) := by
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
      have hpoly := hdp_exp n
      have h1_prod : (1 : ℝ) ≤ (1 / ε) ^ 2 * ((n : ℝ) ^ 2 + 1) := by nlinarith
      calc (subsetDPStepCost m m wmax : ℝ)
          ≤ ((2 : ℝ) ^ (n - n / 2) * ((n : ℝ) + 1) ^ 2) * (2 * Real.logb 2 (wmax : ℝ)) :=
            hcast.trans (mul_le_mul (mul_le_mul h2le hm_le (by positivity) (by positivity))
              hwb_le (by positivity) (by positivity))
        _ = 2 * (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (n - n / 2)) * Real.logb 2 (wmax : ℝ) := by ring
        _ ≤ 2 * (C2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3)) * Real.logb 2 (wmax : ℝ) := by
            have h := mul_le_mul_of_nonneg_left hpoly (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul_of_nonneg_right h hlog_pos.le
        _ ≤ (2 * C2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * Real.logb 2 (wmax : ℝ)) *
              ((1 / ε) ^ 2 * ((n : ℝ) ^ 2 + 1)) := by
            have hbase : 0 ≤ 2 * C2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * Real.logb 2 (wmax : ℝ) := by
              positivity
            simpa [mul_assoc] using le_mul_of_one_le_right hbase h1_prod
        _ = 2 * C2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * Real.logb 2 (wmax : ℝ) *
              (1 / ε) ^ 2 * ((n : ℝ) ^ 2 + 1) := by ring
    have hdp1 := hdp_part (n / 2) (by omega)
    have hdp2 := hdp_part (n - n / 2) le_rfl
    have hnn : 0 ≤ (2 : ℝ) ^ (τ * (n : ℝ) / 3) * Real.logb 2 (wmax : ℝ) *
        (1 / ε) ^ 2 * ((n : ℝ) ^ 2 + 1) := by positivity
    simp only [Nat.cast_add]
    nlinarith
  · have hn1 : n ≤ 1 := by omega
    have hle := subsetDPStepCost_full_le n wmax
    have h8 : subsetDPStepCost n n wmax ≤ 8 * wordBits wmax := by
      have h2' : 2 ^ n ≤ 2 := by
        calc 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hn1
          _ = 2 := by norm_num
      have h3 : (n + 1) * (n + 1) ≤ 4 := by nlinarith
      have h4 : 2 ^ n * ((n + 1) * (n + 1) * wordBits wmax) ≤ 8 * wordBits wmax := by
        calc 2 ^ n * ((n + 1) * (n + 1) * wordBits wmax)
            = (2 ^ n * ((n + 1) * (n + 1))) * wordBits wmax := by ring
          _ ≤ (2 * 4) * wordBits wmax := Nat.mul_le_mul_right _ (Nat.mul_le_mul h2' h3)
          _ = 8 * wordBits wmax := by ring
      exact hle.trans h4
    have hcast : (subsetDPStepCost n n wmax : ℝ) ≤ 16 * Real.logb 2 (wmax : ℝ) := by
      have : (subsetDPStepCost n n wmax : ℝ) ≤ 8 * (wordBits wmax : ℝ) := by exact_mod_cast h8
      linarith
    have hτpos : 0 < τ := lt_of_lt_of_le (by linarith [two_le_matMulExponent]) hτ.le
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (τ * (n : ℝ) / 3) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hprod_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (τ * (n : ℝ) / 3) * (1 / ε) ^ 2 * ((n : ℝ) ^ 2 + 1) := by
      have : (1 : ℝ) ≤ (1 / ε) ^ 2 * ((n : ℝ) ^ 2 + 1) := by nlinarith
      nlinarith
    have h16 : (16 : ℝ) ≤ C1 + 4 * C2 + 16 := by linarith
    have hstep : 16 * Real.logb 2 (wmax : ℝ) ≤
        (C1 + 4 * C2 + 16) * Real.logb 2 (wmax : ℝ) *
          ((2 : ℝ) ^ (τ * (n : ℝ) / 3) * (1 / ε) ^ 2 * ((n : ℝ) ^ 2 + 1)) := by
      have ha : 16 * Real.logb 2 (wmax : ℝ) ≤ (C1 + 4 * C2 + 16) * Real.logb 2 (wmax : ℝ) :=
        mul_le_mul_of_nonneg_right h16 hlog_pos.le
      exact ha.trans (le_mul_of_one_le_right (by positivity) hprod_ge1)
    linarith

end DirectedCutwidth

/-! ## Propositions 3, 4, 8, and 9: Directed and Undirected Optimal Linear Arrangement -/

section OLAAlgorithms

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real pigeonhole lemma for weighted DOLA: summing `optWDKMC G w k` over any subset `K` of
valid cut sizes `{1, ..., n - 1}` is at most `optWDOLA G w`. -/
theorem sum_optWDKMC_le_optWDOLA (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k ∧ k ≤ Fintype.card V - 1) :
    ∑ k ∈ K, optWDKMC G w k ≤ optWDOLA G w := by
  by_cases hne : K.Nonempty
  · obtain ⟨k0, hk0⟩ := hne
    have hk0' := hK k0 hk0
    obtain ⟨π, hπ⟩ := exists_optWDOLA G w
    rw [← hπ, wdolaCost_eq_sum]
    let f : ℕ → Fin (Fintype.card V - 1) := fun k ↦
      if hk : 1 ≤ k ∧ k ≤ Fintype.card V - 1 then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩
    have hfinj : Set.InjOn f (K : Set ℕ) := by
      intro a ha b hb hab
      have ha' := hK a ha; have hb' := hK b hb
      simp only [f, dite_eq_left ha', dite_eq_left hb', Fin.mk.injEq] at hab
      omega
    calc ∑ k ∈ K, optWDKMC G w k
        ≤ ∑ k ∈ K, weightedDirectedCut G w (prefixSet π ((f k).val + 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' := hK k hk
          have hval : (f k).val + 1 = k := by simp only [f, dite_eq_left hk']; omega
          rw [hval]
          exact optWDKMC_le G w (card_prefixSet π (by omega))
      _ = ∑ i ∈ K.image f, weightedDirectedCut G w (prefixSet π (i.val + 1)) :=
          (Finset.sum_image
            (f := fun i : Fin (Fintype.card V - 1) ↦
              weightedDirectedCut G w (prefixSet π (i.val + 1))) hfinj).symm
      _ ≤ ∑ i : Fin (Fintype.card V - 1), weightedDirectedCut G w (prefixSet π (i.val + 1)) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Auxiliary cut-range interval `K = [⌊β n⌋, n - ⌊β n⌋]` for `0 < β < 1 / 2`. -/
private noncomputable def olaCutRange (n : ℕ) (β : ℝ) : Finset ℕ :=
  Finset.Icc (Nat.floor (β * (n : ℝ))) (n - Nat.floor (β * (n : ℝ)))

private theorem olaCutRange_props {n : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hm : 1 ≤ Nat.floor (β * (n : ℝ))) :
    (olaCutRange n β).Nonempty ∧
    (∀ k ∈ olaCutRange n β, 1 ≤ k ∧ k ≤ n - 1 ∧
      k ≤ n - Nat.floor (β * (n : ℝ)) ∧ n - k ≤ n - Nat.floor (β * (n : ℝ))) ∧
    (1 - 2 * β) * (n : ℝ) ≤ ((olaCutRange n β).card : ℝ) := by
  set m := Nat.floor (β * (n : ℝ))
  have hm_le : (m : ℝ) ≤ β * (n : ℝ) := Nat.floor_le (mul_nonneg hβ0.le (Nat.cast_nonneg n))
  have h2m_lt : 2 * m < n := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hlt : (2 * m : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast hlt
  refine ⟨⟨m, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
    omega
  · have hcard : (olaCutRange n β).card = n - 2 * m + 1 := by
      dsimp only [olaCutRange]
      rw [Nat.card_Icc]
      omega
    rw [hcard]
    have hcast : ((n - 2 * m + 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (m : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    linarith

private theorem two_pow_sub_floor_le {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) (n : ℕ) :
    (2 : ℝ) ^ (n - Nat.floor (β * (n : ℝ))) ≤ 2 * (2 : ℝ) ^ ((1 - β) * (n : ℝ)) := by
  set m := Nat.floor (β * (n : ℝ))
  have hm_le : (m : ℝ) ≤ β * (n : ℝ) := Nat.floor_le (mul_nonneg hβ0.le (Nat.cast_nonneg n))
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ (n : ℝ) := hm_le.trans (by nlinarith)
    exact_mod_cast this
  have hlt : β * (n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one (β * (n : ℝ))
  have hsub : ((n - m : ℕ) : ℝ) ≤ (1 - β) * (n : ℝ) + 1 := by
    rw [Nat.cast_sub hmn]; linarith
  rw [← Real.rpow_natCast (2 : ℝ) (n - m)]
  calc (2 : ℝ) ^ ((n - m : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ((1 - β) * (n : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hsub
    _ = 2 * (2 : ℝ) ^ ((1 - β) * (n : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]

/-! ### Proposition 3 (`prop:dola`): Unweighted DOLA `(1 + 1 / (1 - α))`-Approximation -/

/-- `(1 + 1 / (1 - α))`-approximation algorithm for unweighted `DOLA` (`prop:dola`,
`main.tex` L590). For small `n` (`⌊(α / 2) n⌋ = 0`), solves `DOLA` exactly via `wdolaExactDP`;
otherwise finds a minimum `(k, n - k)`-cut over `k ∈ [⌊(α / 2) n⌋, n - ⌊(α / 2) n⌋]` via
`dkmcAlgorithm` and solves both sides optimally via `wdolaExactDP`. -/
noncomputable def dolaApprox (G : Digraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : VertexOrdering V :=
  if hm : 1 ≤ Nat.floor ((α / 2) * (Fintype.card V : ℝ)) then
    let K := olaCutRange (Fintype.card V) (α / 2)
    have hprops := olaCutRange_props
      (show 0 < α / 2 by linarith) (show α / 2 < 1 / 2 by linarith) hm
    let cutFor (k : {x : ℕ // x ∈ K}) : Finset V :=
      (dkmcAlgorithm G (k := k.1) (by have := (hprops.2.1 k.1 k.2).2.1; omega)).1
    let kstar := (Finset.exists_min_image K.attach (fun k ↦ directedCutCard G (cutFor k))
      ⟨⟨hprops.1.choose, hprops.1.choose_spec⟩, Finset.mem_attach _ _⟩).choose
    let L := cutFor kstar
    let πL := wdolaExactDP (inducedDigraph G L) (fun _ _ ↦ 1)
    let πR := wdolaExactDP (complDigraph G L) (fun _ _ ↦ 1)
    concatOrdering L πL πR
  else
    wdolaExactDP G (fun _ _ ↦ 1)

theorem dolaApprox_le (G : Digraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (dolaCost G (dolaApprox G hα0 hα1) : ℝ) ≤ (1 + 1 / (1 - α)) * (optDOLA G : ℝ) := by
  unfold dolaApprox
  set n := Fintype.card V
  have h1a : 0 < 1 - α := by linarith
  split_ifs with hm
  · dsimp only
    set K := olaCutRange n (α / 2)
    have hprops := olaCutRange_props
      (show 0 < α / 2 by linarith) (show α / 2 < 1 / 2 by linarith) hm
    let cutFor (k : {x : ℕ // x ∈ K}) : Finset V :=
      (dkmcAlgorithm G (k := k.1) (by have := (hprops.2.1 k.1 k.2).2.1; omega)).1
    set hmin := Finset.exists_min_image K.attach (fun k ↦ directedCutCard G (cutFor k))
      ⟨⟨hprops.1.choose, hprops.1.choose_spec⟩, Finset.mem_attach _ _⟩
    set L := cutFor hmin.choose
    have hcost : dolaCost G (concatOrdering L
        (wdolaExactDP (inducedDigraph G L) (fun _ _ ↦ 1))
        (wdolaExactDP (complDigraph G L) (fun _ _ ↦ 1))) ≤
        optDOLA G + (n - 1) * directedCutCard G L := by
      rw [← wdolaCost_one, ← weightedDirectedCut_one, optDOLA_eq_optWDOLA]
      have h := wdolaCost_concatOrdering_le G (fun _ _ ↦ 1) L
        (wdolaExactDP (inducedDigraph G L) (fun _ _ ↦ 1))
        (wdolaExactDP (complDigraph G L) (fun _ _ ↦ 1))
      rw [wdolaExactDP_optimal, wdolaExactDP_optimal] at h
      have hsub := optWDOLA_induced_add_compl_le G (fun _ _ ↦ 1) L
      dsimp only [n]
      omega
    have hpig : K.card * directedCutCard G L ≤ optDOLA G := by
      rw [optDOLA_eq_optWDOLA, ← weightedDirectedCut_one]
      refine pigeonhole_optWDKMC_le_optWDOLA G (fun _ _ ↦ 1) K
        (fun k hk ↦ ⟨(hprops.2.1 k hk).1, (hprops.2.1 k hk).2.1⟩) fun k hk ↦ ?_
      have hle := hmin.choose_spec.2 ⟨k, hk⟩ (Finset.mem_attach _ _)
      have hopt : directedCutCard G (cutFor ⟨k, hk⟩) = optDKMC G k :=
        (dkmcAlgorithm G (k := k) (by have := (hprops.2.1 k hk).2.1; omega)).2.2
      rw [weightedDirectedCut_one, ← optDKMC_eq_optWDKMC]
      exact hopt ▸ hle
    have hK_ge : (1 - α) * (n : ℝ) ≤ (K.card : ℝ) := by
      have := hprops.2.2; linarith
    have hpigR : (1 - α) * (n : ℝ) * (directedCutCard G L : ℝ) ≤ (optDOLA G : ℝ) := by
      have hp : (K.card : ℝ) * (directedCutCard G L : ℝ) ≤ (optDOLA G : ℝ) := by exact_mod_cast hpig
      have hnn : (0 : ℝ) ≤ (directedCutCard G L : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hcut_bd : (n : ℝ) * (directedCutCard G L : ℝ) ≤ (1 / (1 - α)) * (optDOLA G : ℝ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ h1a]
      linarith
    have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hcostR : (dolaCost G (concatOrdering L
        (wdolaExactDP (inducedDigraph G L) (fun _ _ ↦ 1))
        (wdolaExactDP (complDigraph G L) (fun _ _ ↦ 1))) : ℝ) ≤
        (optDOLA G : ℝ) + (n : ℝ) * (directedCutCard G L : ℝ) := by
      have hc : (dolaCost G (concatOrdering L
          (wdolaExactDP (inducedDigraph G L) (fun _ _ ↦ 1))
          (wdolaExactDP (complDigraph G L) (fun _ _ ↦ 1))) : ℝ) ≤
          (optDOLA G : ℝ) + ((n - 1 : ℕ) : ℝ) * (directedCutCard G L : ℝ) := by exact_mod_cast hcost
      have hnn : (0 : ℝ) ≤ (directedCutCard G L : ℝ) := Nat.cast_nonneg _
      nlinarith
    change (dolaCost G (concatOrdering L _ _) : ℝ) ≤ _
    linarith
  · rw [← wdolaCost_one, wdolaExactDP_optimal, ← optDOLA_eq_optWDOLA]
    have hnn : (0 : ℝ) ≤ (optDOLA G : ℝ) := Nat.cast_nonneg _
    have hpos : (0 : ℝ) ≤ 1 / (1 - α) := by positivity
    nlinarith

/-- Operational step count of `dolaApprox` on an `n`-vertex digraph for parameter `α`. -/
noncomputable def dolaApproxSteps (n : ℕ) (α : ℝ) : ℕ :=
  let m := Nat.floor ((α / 2) * (n : ℝ))
  if 1 ≤ m then
    (∑ k ∈ olaCutRange n (α / 2), dkmcSteps n k) +
      2 * subsetDPStepCost (n - m) (n - m) 1
  else
    subsetDPStepCost n n 1

/-- **Proposition 3 (`prop:dola`, `main.tex` L590)**:
For every `0 < α < 1` and every `τ > ω`, `dolaApprox` computes a `(1 + 1 / (1 - α))`-approximation
for unweighted `DOLA` in operational time `O*(2^(τ n / 3) + 2^((1 - α / 2) n))`. -/
theorem proposition_dola_approx {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ : matMulExponent < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (dolaApproxSteps n α : ℝ) ≤
        C * ((n : ℝ) + 1) ^ 7 *
          ((2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 2) * (n : ℝ))) := by
  obtain ⟨C1, hC1, hdkmc⟩ := proposition_dkmc hτ
  let n0 : ℕ := Nat.ceil (2 / α)
  refine ⟨max (C1 + 4) ((2 : ℝ) ^ n0), by positivity, fun n ↦ ?_⟩
  have hwb1 : wordBits 1 = 1 := by rw [wordBits_eq]; norm_num
  have hge1_pow : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith)
  unfold dolaApproxSteps
  dsimp only
  set m := Nat.floor ((α / 2) * (n : ℝ))
  split_ifs with hm
  · have hprops := olaCutRange_props (show 0 < α / 2 by linarith)
      (show α / 2 < 1 / 2 by linarith) hm
    have hsum : ((∑ k ∈ olaCutRange n (α / 2), dkmcSteps n k : ℕ) : ℝ) ≤
        C1 * ((n : ℝ) + 1) ^ 7 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by
      rw [Nat.cast_sum]
      calc ∑ k ∈ olaCutRange n (α / 2), (dkmcSteps n k : ℝ)
          ≤ ∑ _k ∈ olaCutRange n (α / 2),
              (C1 * ((n : ℝ) + 1) ^ 6 * (2 : ℝ) ^ (τ * (n : ℝ) / 3)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkn : k ≤ n := by have := (hprops.2.1 k hk).2.1; omega
            exact (hdkmc n k hkn).trans
              (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
        _ = ((olaCutRange n (α / 2)).card : ℝ) *
              (C1 * ((n : ℝ) + 1) ^ 6 * (2 : ℝ) ^ (τ * (n : ℝ) / 3)) := by simp
        _ ≤ ((n : ℝ) + 1) * (C1 * ((n : ℝ) + 1) ^ 6 * (2 : ℝ) ^ (τ * (n : ℝ) / 3)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub : olaCutRange n (α / 2) ⊆ Finset.range (n + 1) := by
              intro k hk
              have := (hprops.2.1 k hk).2.1
              exact Finset.mem_range.mpr (by omega)
            have hc : (olaCutRange n (α / 2)).card ≤ n + 1 :=
              (Finset.card_le_card hsub).trans (by simp)
            exact_mod_cast hc
        _ = C1 * ((n : ℝ) + 1) ^ 7 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by ring
    have hdp : ((2 * subsetDPStepCost (n - m) (n - m) 1 : ℕ) : ℝ) ≤
        4 * ((n : ℝ) + 1) ^ 7 * (2 : ℝ) ^ ((1 - α / 2) * (n : ℝ)) := by
      have hle := subsetDPStepCost_full_le (n - m) 1
      rw [hwb1, mul_one] at hle
      have hcast : ((2 * subsetDPStepCost (n - m) (n - m) 1 : ℕ) : ℝ) ≤
          2 * ((2 : ℝ) ^ (n - m) * (((n - m : ℕ) : ℝ) + 1) ^ 2) := by
        have : ((2 * subsetDPStepCost (n - m) (n - m) 1 : ℕ) : ℝ) ≤
            ((2 * (2 ^ (n - m) * ((n - m + 1) * (n - m + 1))) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left 2 hle
        simpa [sq, mul_assoc] using this
      have hsub : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m
      have hsq : (((n - m : ℕ) : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 7 := by
        have h1 : (((n - m : ℕ) : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        exact h1.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      have h2 := two_pow_sub_floor_le (show 0 < α / 2 by linarith)
        (show α / 2 < 1 / 2 by linarith) n
      calc ((2 * subsetDPStepCost (n - m) (n - m) 1 : ℕ) : ℝ)
          ≤ 2 * ((2 : ℝ) ^ (n - m) * ((n : ℝ) + 1) ^ 7) :=
            hcast.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsq (by positivity)) (by norm_num))
        _ ≤ 2 * ((2 * (2 : ℝ) ^ ((1 - α / 2) * (n : ℝ))) * ((n : ℝ) + 1) ^ 7) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2 (by positivity)) (by norm_num)
        _ = 4 * ((n : ℝ) + 1) ^ 7 * (2 : ℝ) ^ ((1 - α / 2) * (n : ℝ)) := by ring
    have hmax1 : C1 + 4 ≤ max (C1 + 4) ((2 : ℝ) ^ n0) := le_max_left _ _
    have hp1 : 0 ≤ ((n : ℝ) + 1) ^ 7 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by positivity
    have hp2 : 0 ≤ ((n : ℝ) + 1) ^ 7 * (2 : ℝ) ^ ((1 - α / 2) * (n : ℝ)) := by positivity
    simp only [Nat.cast_add]
    nlinarith
  · have hlt : (α / 2) * (n : ℝ) < 1 := by
      by_contra hge
      push Not at hge
      have : 1 ≤ Nat.floor ((α / 2) * (n : ℝ)) :=
        Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (α / 2) * (n : ℝ) by simpa using hge)
      exact hm this
    have hn_le : n ≤ n0 := by
      have h1 : (n : ℝ) ≤ 2 / α := by
        rw [le_div_iff₀ hα0]; linarith
      exact_mod_cast h1.trans (Nat.le_ceil (2 / α))
    have hle := subsetDPStepCost_full_le n 1
    rw [hwb1, mul_one] at hle
    have hcast : (subsetDPStepCost n n 1 : ℝ) ≤ (2 : ℝ) ^ n0 * ((n : ℝ) + 1) ^ 7 := by
      have h1 : (subsetDPStepCost n n 1 : ℝ) ≤ (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ 2 := by
        have : ((subsetDPStepCost n n 1 : ℕ) : ℝ) ≤
            ((2 ^ n * ((n + 1) * (n + 1)) : ℕ) : ℝ) := by exact_mod_cast hle
        simpa [sq] using this
      have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n0 := pow_le_pow_right₀ (by norm_num) hn_le
      have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 7 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      exact h1.trans (mul_le_mul h2n hsq (by positivity) (by positivity))
    have hsum_ge1 : (1 : ℝ) ≤
        (2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 2) * (n : ℝ)) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - α / 2) * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (Nat.cast_nonneg n))
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by positivity
      linarith
    have hmax2 : (2 : ℝ) ^ n0 ≤ max (C1 + 4) ((2 : ℝ) ^ n0) := le_max_right _ _
    have h1 : (2 : ℝ) ^ n0 * ((n : ℝ) + 1) ^ 7 ≤
        max (C1 + 4) ((2 : ℝ) ^ n0) * ((n : ℝ) + 1) ^ 7 :=
      mul_le_mul_of_nonneg_right hmax2 (by positivity)
    have h2 := le_mul_of_one_le_right
      (show 0 ≤ max (C1 + 4) ((2 : ℝ) ^ n0) * ((n : ℝ) + 1) ^ 7 by positivity) hsum_ge1
    linarith

/-! ### Proposition 4 (`main.tex` L617): Unweighted OLA `(1 + 1 / (2 (1 - α)))`-Approximation -/

/-- `(1 + 1 / (2 (1 - α)))`-approximation algorithm for unweighted undirected `OLA`
(`main.tex` L617), combining `mkcAlgorithm`, `wdolaExactDP` on both halves, and the
reversal-averaging choice (`exists_optReverse_wolaCost_concatOrdering_le`). -/
noncomputable def olaApprox (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : VertexOrdering V :=
  if hm : 1 ≤ Nat.floor ((α / 2) * (Fintype.card V : ℝ)) then
    let K := olaCutRange (Fintype.card V) (α / 2)
    have hprops := olaCutRange_props
      (show 0 < α / 2 by linarith) (show α / 2 < 1 / 2 by linarith) hm
    let cutFor (k : {x : ℕ // x ∈ K}) : Finset V :=
      (mkcAlgorithm G (k := k.1) (by have := (hprops.2.1 k.1 k.2).2.1; omega)).1
    let kstar := (Finset.exists_min_image K.attach (fun k ↦ undirectedCutCard G (cutFor k))
      ⟨⟨hprops.1.choose, hprops.1.choose_spec⟩, Finset.mem_attach _ _⟩).choose
    let L := cutFor kstar
    let πL := wdolaExactDP (inducedDigraph (bidirect G) L) (fun _ _ ↦ 1)
    let πR := wdolaExactDP (complDigraph (bidirect G) L) (fun _ _ ↦ 1)
    let hrev := exists_optReverse_wolaCost_concatOrdering_le G (w := fun _ _ ↦ 1)
      (fun _ _ ↦ rfl) L πL πR
    concatOrdering L (optReverse hrev.choose πL) (optReverse hrev.choose_spec.choose πR)
  else
    wolaExactDP G (fun _ _ ↦ 1)

theorem olaApprox_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (olaCost G (olaApprox G hα0 hα1) : ℝ) ≤ (1 + 1 / (2 * (1 - α))) * (optOLA G : ℝ) := by
  unfold olaApprox
  set n := Fintype.card V
  have h1a : 0 < 1 - α := by linarith
  split_ifs with hm
  · dsimp only
    set K := olaCutRange n (α / 2)
    have hprops := olaCutRange_props
      (show 0 < α / 2 by linarith) (show α / 2 < 1 / 2 by linarith) hm
    let cutFor (k : {x : ℕ // x ∈ K}) : Finset V :=
      (mkcAlgorithm G (k := k.1) (by have := (hprops.2.1 k.1 k.2).2.1; omega)).1
    set hmin := Finset.exists_min_image K.attach (fun k ↦ undirectedCutCard G (cutFor k))
      ⟨⟨hprops.1.choose, hprops.1.choose_spec⟩, Finset.mem_attach _ _⟩
    set L := cutFor hmin.choose
    set πL := wdolaExactDP (inducedDigraph (bidirect G) L) (fun _ _ ↦ 1)
    set πR := wdolaExactDP (complDigraph (bidirect G) L) (fun _ _ ↦ 1)
    set hrev := exists_optReverse_wolaCost_concatOrdering_le G (w := fun _ _ ↦ 1)
      (fun _ _ ↦ rfl) L πL πR
    have h2cost : 2 * olaCost G (concatOrdering L
        (optReverse hrev.choose πL) (optReverse hrev.choose_spec.choose πR)) ≤
        2 * optOLA G + n * undirectedCutCard G L := by
      have hspec := hrev.choose_spec.choose_spec
      have hLopt : wdolaCost (inducedDigraph (bidirect G) L) (fun _ _ ↦ 1) πL =
          optWDOLA (inducedDigraph (bidirect G) L) (fun _ _ ↦ 1) :=
        wdolaExactDP_optimal (inducedDigraph (bidirect G) L) (fun _ _ ↦ 1)
      have hRopt : wdolaCost (complDigraph (bidirect G) L) (fun _ _ ↦ 1) πR =
          optWDOLA (complDigraph (bidirect G) L) (fun _ _ ↦ 1) :=
        wdolaExactDP_optimal (complDigraph (bidirect G) L) (fun _ _ ↦ 1)
      have hwola1 : wolaCost G (fun _ _ ↦ 1) (concatOrdering L
          (optReverse hrev.choose πL) (optReverse hrev.choose_spec.choose πR)) =
          olaCost G (concatOrdering L
            (optReverse hrev.choose πL) (optReverse hrev.choose_spec.choose πR)) :=
        wolaCost_one G _
      have hcut1 : Fintype.card V * weightedUndirectedCut G (fun _ _ ↦ 1) L =
          Fintype.card V * undirectedCutCard G L :=
        congrArg (Fintype.card V * ·) (weightedUndirectedCut_one G L)
      have hsub := optWOLA_induced_add_compl_le G (fun _ _ ↦ 1) L
      rw [optWOLA_eq_optWDOLA] at hsub
      rw [optOLA_eq_optDOLA, optDOLA_eq_optWDOLA]
      dsimp only [n]
      omega
    have hpig : K.card * undirectedCutCard G L ≤ optOLA G := by
      rw [optOLA_eq_optDOLA, optDOLA_eq_optWDOLA, ← optWOLA_eq_optWDOLA,
        ← weightedUndirectedCut_one]
      refine pigeonhole_optWMKC_le_optWOLA G (fun _ _ ↦ 1) K
        (fun k hk ↦ ⟨(hprops.2.1 k hk).1, (hprops.2.1 k hk).2.1⟩) fun k hk ↦ ?_
      have hle := hmin.choose_spec.2 ⟨k, hk⟩ (Finset.mem_attach _ _)
      have hopt : undirectedCutCard G (cutFor ⟨k, hk⟩) = optMKC G k :=
        (mkcAlgorithm G (k := k) (by have := (hprops.2.1 k hk).2.1; omega)).2.2
      rw [weightedUndirectedCut_one, optWMKC_eq_optWDKMC, ← optDKMC_eq_optWDKMC,
        ← optMKC_eq_optDKMC]
      exact hopt ▸ hle
    have hK_ge : (1 - α) * (n : ℝ) ≤ (K.card : ℝ) := by
      have := hprops.2.2; linarith
    have hpigR : (1 - α) * (n : ℝ) * (undirectedCutCard G L : ℝ) ≤ (optOLA G : ℝ) := by
      have hp : (K.card : ℝ) * (undirectedCutCard G L : ℝ) ≤ (optOLA G : ℝ) := by
        exact_mod_cast hpig
      have hnn : (0 : ℝ) ≤ (undirectedCutCard G L : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hcut_bd : (n : ℝ) * (undirectedCutCard G L : ℝ) ≤ (1 / (1 - α)) * (optOLA G : ℝ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ h1a]
      linarith
    have h2R : 2 * (olaCost G (concatOrdering L
        (optReverse hrev.choose πL) (optReverse hrev.choose_spec.choose πR)) : ℝ) ≤
        2 * (optOLA G : ℝ) + (n : ℝ) * (undirectedCutCard G L : ℝ) := by exact_mod_cast h2cost
    have hdiv2 : (1 / (1 - α)) / 2 = 1 / (2 * (1 - α)) := by field_simp
    change (olaCost G (concatOrdering L _ _) : ℝ) ≤ _
    nlinarith
  · rw [← wolaCost_one, wolaExactDP_optimal, optWOLA_eq_optWDOLA, ← optDOLA_eq_optWDOLA,
      ← optOLA_eq_optDOLA]
    have hnn : (0 : ℝ) ≤ (optOLA G : ℝ) := Nat.cast_nonneg _
    have hpos : (0 : ℝ) ≤ 1 / (2 * (1 - α)) := by positivity
    nlinarith

/-- Operational step count of `olaApprox` (matches `dolaApproxSteps` plus `O(n^2)` reversal
evaluation). -/
noncomputable def olaApproxSteps (n : ℕ) (α : ℝ) : ℕ :=
  dolaApproxSteps n α + 4 * (n + 1) * (n + 1)

/-- **Proposition 4 (`main.tex` L617)**:
For every `0 < α < 1` and every `τ > ω`, `olaApprox` computes a `(1 + 1 / (2 (1 - α)))`-
approximation for unweighted `OLA` in operational time `O*(2^(τ n / 3) + 2^((1 - α / 2) n))`. -/
theorem proposition_ola_approx {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ : matMulExponent < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (olaApproxSteps n α : ℝ) ≤
        C * ((n : ℝ) + 1) ^ 7 *
          ((2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 2) * (n : ℝ))) := by
  obtain ⟨C0, hC0, hdola⟩ := proposition_dola_approx hα0 hα1 hτ
  refine ⟨C0 + 4, by positivity, fun n ↦ ?_⟩
  have h1 := hdola n
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 7 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hsum_ge1 : (1 : ℝ) ≤
      (2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 2) * (n : ℝ)) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - α / 2) * (n : ℝ)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (Nat.cast_nonneg n))
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by positivity
    linarith
  have h4R : ((4 * (n + 1) * (n + 1) : ℕ) : ℝ) ≤
      4 * ((n : ℝ) + 1) ^ 7 *
        ((2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 2) * (n : ℝ))) := by
    have ha : ((4 * (n + 1) * (n + 1) : ℕ) : ℝ) = 4 * ((n : ℝ) + 1) ^ 2 := by push_cast; ring
    rw [ha]
    nlinarith
  simp only [olaApproxSteps, Nat.cast_add]
  linarith

/-! ### Propositions 8 & 9 (`main.tex` L844, L848): Weighted DOLA and Weighted OLA -/

/-- Elementary algebraic inequality from `main.tex` L841:
`(1 + α / 2) / (1 - α / 2) ≤ 1 / (1 - α)` for `0 < α < 1`. -/
theorem weighted_ola_ratio_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (1 + α / 2) / (1 - α / 2) ≤ 1 / (1 - α) := by
  have h1 : 0 < 1 - α / 2 := by linarith
  have h2 : 0 < 1 - α := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- `(1 + 1 / (1 - α))`-approximation algorithm for Weighted `DOLA` (`main.tex` L844), calling
`wdkmcAlgorithm` with `ε = α / 2` over `k ∈ [⌊(α / 4) n⌋, n - ⌊(α / 4) n⌋]`. -/
noncomputable def wdolaApprox (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : VertexOrdering V :=
  if hm : 1 ≤ Nat.floor ((α / 4) * (Fintype.card V : ℝ)) then
    let K := olaCutRange (Fintype.card V) (α / 4)
    have hprops := olaCutRange_props
      (show 0 < α / 4 by linarith) (show α / 4 < 1 / 2 by linarith) hm
    let cutFor (k : {x : ℕ // x ∈ K}) : Finset V :=
      (wdkmcAlgorithm G w (k := k.1) (by have := (hprops.2.1 k.1 k.2).2.1; omega)
        (show 0 < α / 2 by linarith)).1
    let kstar := (Finset.exists_min_image K.attach (fun k ↦ weightedDirectedCut G w (cutFor k))
      ⟨⟨hprops.1.choose, hprops.1.choose_spec⟩, Finset.mem_attach _ _⟩).choose
    let L := cutFor kstar
    let πL := wdolaExactDP (inducedDigraph G L) (fun u v ↦ w u.1 v.1)
    let πR := wdolaExactDP (complDigraph G L) (fun u v ↦ w u.1 v.1)
    concatOrdering L πL πR
  else
    wdolaExactDP G w

theorem wdolaApprox_le (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (wdolaCost G w (wdolaApprox G w hα0 hα1) : ℝ) ≤ (1 + 1 / (1 - α)) * (optWDOLA G w : ℝ) := by
  unfold wdolaApprox
  set n := Fintype.card V
  have h1a : 0 < 1 - α := by linarith
  have h1a2 : 0 < 1 - α / 2 := by linarith
  split_ifs with hm
  · dsimp only
    set K := olaCutRange n (α / 4)
    have hprops := olaCutRange_props
      (show 0 < α / 4 by linarith) (show α / 4 < 1 / 2 by linarith) hm
    let cutFor (k : {x : ℕ // x ∈ K}) : Finset V :=
      (wdkmcAlgorithm G w (k := k.1) (by have := (hprops.2.1 k.1 k.2).2.1; omega)
        (show 0 < α / 2 by linarith)).1
    set hmin := Finset.exists_min_image K.attach (fun k ↦ weightedDirectedCut G w (cutFor k))
      ⟨⟨hprops.1.choose, hprops.1.choose_spec⟩, Finset.mem_attach _ _⟩
    set L := cutFor hmin.choose
    have hcost : wdolaCost G w (concatOrdering L
        (wdolaExactDP (inducedDigraph G L) (fun u v ↦ w u.1 v.1))
        (wdolaExactDP (complDigraph G L) (fun u v ↦ w u.1 v.1))) ≤
        optWDOLA G w + (n - 1) * weightedDirectedCut G w L := by
      have h := wdolaCost_concatOrdering_le G w L
        (wdolaExactDP (inducedDigraph G L) (fun u v ↦ w u.1 v.1))
        (wdolaExactDP (complDigraph G L) (fun u v ↦ w u.1 v.1))
      rw [wdolaExactDP_optimal, wdolaExactDP_optimal] at h
      have hsub := optWDOLA_induced_add_compl_le G w L
      dsimp only [n]
      omega
    have hsum_le : (K.card : ℝ) * (weightedDirectedCut G w L : ℝ) ≤
        (1 + α / 2) * (optWDOLA G w : ℝ) := by
      have h1 : (K.card : ℝ) * (weightedDirectedCut G w L : ℝ) ≤
          ∑ k ∈ K, ((1 + α / 2) * (optWDKMC G w k : ℝ)) := by
        calc (K.card : ℝ) * (weightedDirectedCut G w L : ℝ)
            = ∑ _k ∈ K, (weightedDirectedCut G w L : ℝ) := by simp
          _ ≤ ∑ k ∈ K, ((1 + α / 2) * (optWDKMC G w k : ℝ)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hle : (weightedDirectedCut G w L : ℝ) ≤
                  (weightedDirectedCut G w (cutFor ⟨k, hk⟩) : ℝ) := by
                exact_mod_cast hmin.choose_spec.2 ⟨k, hk⟩ (Finset.mem_attach _ _)
              have happrox := (wdkmcAlgorithm G w (k := k)
                (by have := (hprops.2.1 k hk).2.1; omega)
                (show 0 < α / 2 by linarith)).2.2
              exact hle.trans happrox
      have h2 : ∑ k ∈ K, ((1 + α / 2) * (optWDKMC G w k : ℝ)) ≤
          (1 + α / 2) * (optWDOLA G w : ℝ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast sum_optWDKMC_le_optWDOLA G w K
          (fun k hk ↦ ⟨(hprops.2.1 k hk).1, (hprops.2.1 k hk).2.1⟩)
      exact h1.trans h2
    have hK_ge : (1 - α / 2) * (n : ℝ) ≤ (K.card : ℝ) := by
      have := hprops.2.2; linarith
    have hcut_bd : (n : ℝ) * (weightedDirectedCut G w L : ℝ) ≤
        (1 / (1 - α)) * (optWDOLA G w : ℝ) := by
      have h1 : (1 - α / 2) * ((n : ℝ) * (weightedDirectedCut G w L : ℝ)) ≤
          (1 + α / 2) * (optWDOLA G w : ℝ) := by
        have hnn : (0 : ℝ) ≤ (weightedDirectedCut G w L : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h2 : (n : ℝ) * (weightedDirectedCut G w L : ℝ) ≤
          ((1 + α / 2) / (1 - α / 2)) * (optWDOLA G w : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1a2]
        linarith
      have hratio := weighted_ola_ratio_le hα0 hα1
      have hopt_nn : (0 : ℝ) ≤ (optWDOLA G w : ℝ) := Nat.cast_nonneg _
      exact h2.trans (mul_le_mul_of_nonneg_right hratio hopt_nn)
    have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hcostR : (wdolaCost G w (concatOrdering L
        (wdolaExactDP (inducedDigraph G L) (fun u v ↦ w u.1 v.1))
        (wdolaExactDP (complDigraph G L) (fun u v ↦ w u.1 v.1))) : ℝ) ≤
        (optWDOLA G w : ℝ) + (n : ℝ) * (weightedDirectedCut G w L : ℝ) := by
      have hc : (wdolaCost G w (concatOrdering L
          (wdolaExactDP (inducedDigraph G L) (fun u v ↦ w u.1 v.1))
          (wdolaExactDP (complDigraph G L) (fun u v ↦ w u.1 v.1))) : ℝ) ≤
          (optWDOLA G w : ℝ) + ((n - 1 : ℕ) : ℝ) * (weightedDirectedCut G w L : ℝ) := by
        exact_mod_cast hcost
      have hnn : (0 : ℝ) ≤ (weightedDirectedCut G w L : ℝ) := Nat.cast_nonneg _
      nlinarith
    change (wdolaCost G w (concatOrdering L _ _) : ℝ) ≤ _
    linarith
  · rw [wdolaExactDP_optimal]
    have hnn : (0 : ℝ) ≤ (optWDOLA G w : ℝ) := Nat.cast_nonneg _
    have hpos : (0 : ℝ) ≤ 1 / (1 - α) := by positivity
    nlinarith

/-- Operational step count of `wdolaApprox` on an `n`-vertex weighted digraph. -/
noncomputable def wdolaApproxSteps (n wmax : ℕ) (α : ℝ) : ℕ :=
  let m := Nat.floor ((α / 4) * (n : ℝ))
  if 1 ≤ m then
    (∑ k ∈ olaCutRange n (α / 4), wdkmcSteps n k wmax (α / 2)) +
      2 * subsetDPStepCost (n - m) (n - m) wmax
  else
    subsetDPStepCost n n wmax

/-- **Proposition 8 (`main.tex` L844)**:
For every `0 < α < 1` and every `τ > ω`, `wdolaApprox` computes a `(1 + 1 / (1 - α))`-
approximation for Weighted `DOLA` in operational time
`O*((2^(τ n / 3) + 2^((1 - α / 4) n)) · wordBits(max 1 ((6 n^2 + 1) wmax)))` (and with
`log₂(wmax)` under the Section 4 standing assumption `n < wmax` and `2 ≤ wmax`). -/
theorem proposition_wdola_approx {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ : matMulExponent < τ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n wmax : ℕ,
        (wdolaApproxSteps n wmax α : ℝ) ≤
          C * ((n : ℝ) + 1) ^ 3 *
            ((2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ))) *
            (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ)) ∧
      (∀ n wmax : ℕ, n < wmax → 2 ≤ wmax →
        (wdolaApproxSteps n wmax α : ℝ) ≤
          (12 * C) * ((n : ℝ) + 1) ^ 3 *
            ((2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ))) *
            Real.logb 2 (wmax : ℝ)) := by
  obtain ⟨C1, hC1, hwdkmc⟩ := wdkmcSteps_bound_general hτ
  let n0 : ℕ := Nat.ceil (4 / α)
  let C : ℝ := max (C1 * (2 / α) ^ 2 + 4) ((2 : ℝ) ^ n0)
  have hC : 0 < C := by positivity
  have hgen : ∀ n wmax : ℕ,
      (wdolaApproxSteps n wmax α : ℝ) ≤
        C * ((n : ℝ) + 1) ^ 3 *
          ((2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ))) *
          (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ) := by
    intro n wmax
    set W : ℝ := (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ)
    have hW_nn : 0 ≤ W := by positivity
    have hW_ge_6 : (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) ≤ W :=
      Nat.cast_le.mpr (wordBits_mono
        (max_le (le_max_left 1 _)
          ((Nat.mul_le_mul_right wmax (Nat.le_succ _)).trans (le_max_right 1 _))))
    have hW_ge_w : (wordBits wmax : ℝ) ≤ W :=
      Nat.cast_le.mpr (wordBits_mono
        ((Nat.le_mul_of_pos_left wmax (Nat.succ_pos _)).trans (le_max_right 1 _)))
    have hmax_a2 : max (1 : ℝ) (1 / (α / 2)) = 2 / α := by
      have h1 : 1 / (α / 2) = 2 / α := by field_simp
      rw [h1]
      exact max_eq_right ((one_le_div hα0).mpr (by linarith))
    unfold wdolaApproxSteps
    dsimp only
    set m := Nat.floor ((α / 4) * (n : ℝ))
    split_ifs with hm
    · have hprops := olaCutRange_props (show 0 < α / 4 by linarith)
        (show α / 4 < 1 / 2 by linarith) hm
      have hsum : ((∑ k ∈ olaCutRange n (α / 4), wdkmcSteps n k wmax (α / 2) : ℕ) : ℝ) ≤
          (C1 * (2 / α) ^ 2) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * W := by
        rw [Nat.cast_sum]
        calc ∑ k ∈ olaCutRange n (α / 4), (wdkmcSteps n k wmax (α / 2) : ℝ)
            ≤ ∑ _k ∈ olaCutRange n (α / 4),
                ((C1 * (2 / α) ^ 2) * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * W) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have h1 := hwdkmc n k wmax (α / 2) (by linarith)
              rw [hmax_a2] at h1
              have hkn : (k : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast (show k ≤ n by have := (hprops.2.1 k hk).2.1; omega)
              have hk_sq : (k : ℝ) ^ 2 + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
              have hstep1 : C1 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) *
                  (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) *
                  (2 / α) ^ 2 * ((k : ℝ) ^ 2 + 1) ≤
                  (C1 * (2 / α) ^ 2) * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * W := by
                have ha : (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) * ((k : ℝ) ^ 2 + 1) ≤
                    W * ((n : ℝ) + 1) ^ 2 :=
                  mul_le_mul hW_ge_6 hk_sq (by positivity) hW_nn
                have hb : 0 ≤ C1 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * (2 / α) ^ 2 := by positivity
                have hc := mul_le_mul_of_nonneg_left ha hb
                linarith
              exact h1.trans hstep1
          _ = ((olaCutRange n (α / 4)).card : ℝ) *
                ((C1 * (2 / α) ^ 2) * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * W) := by
              simp
          _ ≤ ((n : ℝ) + 1) *
                ((C1 * (2 / α) ^ 2) * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * W) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hsub : olaCutRange n (α / 4) ⊆ Finset.range (n + 1) := by
                intro k hk
                have := (hprops.2.1 k hk).2.1
                exact Finset.mem_range.mpr (by omega)
              exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
          _ = (C1 * (2 / α) ^ 2) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * W := by ring
      have hdp : ((2 * subsetDPStepCost (n - m) (n - m) wmax : ℕ) : ℝ) ≤
          4 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ)) * W := by
        have hle := subsetDPStepCost_full_le (n - m) wmax
        have hcast : ((2 * subsetDPStepCost (n - m) (n - m) wmax : ℕ) : ℝ) ≤
            2 * ((2 : ℝ) ^ (n - m) * (((n - m : ℕ) : ℝ) + 1) ^ 2 * (wordBits wmax : ℝ)) := by
          have : ((2 * subsetDPStepCost (n - m) (n - m) wmax : ℕ) : ℝ) ≤
              ((2 * (2 ^ (n - m) * ((n - m + 1) * (n - m + 1) * wordBits wmax)) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_left 2 hle
          simpa [sq, mul_assoc] using this
        have hsub : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m
        have hsq : (((n - m : ℕ) : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
          have h1 : (((n - m : ℕ) : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
          exact h1.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
        have h2 := two_pow_sub_floor_le (show 0 < α / 4 by linarith)
          (show α / 4 < 1 / 2 by linarith) n
        calc ((2 * subsetDPStepCost (n - m) (n - m) wmax : ℕ) : ℝ)
            ≤ 2 * (((2 : ℝ) ^ (n - m) * ((n : ℝ) + 1) ^ 3) * W) :=
              hcast.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hW_ge_w
                  (by positivity) (by positivity)) (by norm_num))
          _ ≤ 2 * (((2 * (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ))) * ((n : ℝ) + 1) ^ 3) * W) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h2 (by positivity)) hW_nn) (by norm_num)
          _ = 4 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ)) * W := by ring
      have hmax1 : C1 * (2 / α) ^ 2 + 4 ≤ C := le_max_left _ _
      have hC1_le : C1 * (2 / α) ^ 2 ≤ C := by linarith
      have h4_le : (4 : ℝ) ≤ C := by
        have : 0 ≤ C1 * (2 / α) ^ 2 := by positivity
        linarith
      have hp1 : 0 ≤ ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * W := by positivity
      have hp2 : 0 ≤ ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ)) * W := by positivity
      have hs1 : (C1 * (2 / α) ^ 2) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * W ≤
          C * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * W := by
        have := mul_le_mul_of_nonneg_right hC1_le hp1
        linarith
      have hs2 : 4 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ)) * W ≤
          C * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ)) * W := by
        have := mul_le_mul_of_nonneg_right h4_le hp2
        linarith
      simp only [Nat.cast_add]
      linarith
    · have hlt : (α / 4) * (n : ℝ) < 1 := by
        by_contra hge
        push Not at hge
        exact hm (Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (α / 4) * (n : ℝ) by simpa using hge))
      have hn_le : n ≤ n0 := by
        have h1 : (n : ℝ) ≤ 4 / α := by rw [le_div_iff₀ hα0]; linarith
        exact_mod_cast h1.trans (Nat.le_ceil (4 / α))
      have hle := subsetDPStepCost_full_le n wmax
      have hcast : (subsetDPStepCost n n wmax : ℝ) ≤ (2 : ℝ) ^ n0 * ((n : ℝ) + 1) ^ 3 * W := by
        have h1 : (subsetDPStepCost n n wmax : ℝ) ≤
            (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ 2 * (wordBits wmax : ℝ) := by
          have : ((subsetDPStepCost n n wmax : ℕ) : ℝ) ≤
              ((2 ^ n * ((n + 1) * (n + 1) * wordBits wmax) : ℕ) : ℝ) := by exact_mod_cast hle
          simpa [sq, mul_assoc] using this
        have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n0 := pow_le_pow_right₀ (by norm_num) hn_le
        have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        exact h1.trans (mul_le_mul (mul_le_mul h2n hsq (by positivity) (by positivity)) hW_ge_w
          (by positivity) (by positivity))
      have hsum_ge1 : (1 : ℝ) ≤
          (2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ)) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ)) :=
          Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (Nat.cast_nonneg n))
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by positivity
        linarith
      have hmax2 : (2 : ℝ) ^ n0 ≤ C := le_max_right _ _
      have h1 : (2 : ℝ) ^ n0 * ((n : ℝ) + 1) ^ 3 * W ≤ C * ((n : ℝ) + 1) ^ 3 * W :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmax2 (by positivity)) hW_nn
      have h2 := le_mul_of_one_le_right
        (show 0 ≤ C * ((n : ℝ) + 1) ^ 3 * W by positivity) hsum_ge1
      linarith
  refine ⟨C, hC, hgen, fun n wmax hnw hw2 ↦ ?_⟩
  have h1 := hgen n wmax
  have hlog := wordBits_scaled_le_logb hnw hw2
  have hpos : 0 ≤ C * ((n : ℝ) + 1) ^ 3 *
      ((2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ))) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hlog hpos
  linarith

/-- `(1 + 1 / (2 (1 - α)))`-approximation algorithm for Weighted Undirected `OLA`
(`main.tex` L848), combining `wmkcAlgorithm` (`ε = α / 2`), `wdolaExactDP`, and reversal
averaging (`exists_optReverse_wolaCost_concatOrdering_le`). -/
noncomputable def wolaApprox (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℕ} (hw : ∀ u v, w u v = w v u)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : VertexOrdering V :=
  if hm : 1 ≤ Nat.floor ((α / 4) * (Fintype.card V : ℝ)) then
    let K := olaCutRange (Fintype.card V) (α / 4)
    have hprops := olaCutRange_props
      (show 0 < α / 4 by linarith) (show α / 4 < 1 / 2 by linarith) hm
    let cutFor (k : {x : ℕ // x ∈ K}) : Finset V :=
      (wmkcAlgorithm G w (k := k.1) (by have := (hprops.2.1 k.1 k.2).2.1; omega)
        (show 0 < α / 2 by linarith)).1
    let kstar := (Finset.exists_min_image K.attach (fun k ↦ weightedUndirectedCut G w (cutFor k))
      ⟨⟨hprops.1.choose, hprops.1.choose_spec⟩, Finset.mem_attach _ _⟩).choose
    let L := cutFor kstar
    let πL := wdolaExactDP (inducedDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1)
    let πR := wdolaExactDP (complDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1)
    let hrev := exists_optReverse_wolaCost_concatOrdering_le G hw L πL πR
    concatOrdering L (optReverse hrev.choose πL) (optReverse hrev.choose_spec.choose πR)
  else
    wolaExactDP G w

theorem wolaApprox_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℕ} (hw : ∀ u v, w u v = w v u)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (wolaCost G w (wolaApprox G hw hα0 hα1) : ℝ) ≤
      (1 + 1 / (2 * (1 - α))) * (optWOLA G w : ℝ) := by
  unfold wolaApprox
  set n := Fintype.card V
  have h1a : 0 < 1 - α := by linarith
  have h1a2 : 0 < 1 - α / 2 := by linarith
  split_ifs with hm
  · dsimp only
    set K := olaCutRange n (α / 4)
    have hprops := olaCutRange_props
      (show 0 < α / 4 by linarith) (show α / 4 < 1 / 2 by linarith) hm
    let cutFor (k : {x : ℕ // x ∈ K}) : Finset V :=
      (wmkcAlgorithm G w (k := k.1) (by have := (hprops.2.1 k.1 k.2).2.1; omega)
        (show 0 < α / 2 by linarith)).1
    set hmin := Finset.exists_min_image K.attach (fun k ↦ weightedUndirectedCut G w (cutFor k))
      ⟨⟨hprops.1.choose, hprops.1.choose_spec⟩, Finset.mem_attach _ _⟩
    set L := cutFor hmin.choose
    set πL := wdolaExactDP (inducedDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1)
    set πR := wdolaExactDP (complDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1)
    set hrev := exists_optReverse_wolaCost_concatOrdering_le G hw L πL πR
    have h2cost : 2 * wolaCost G w (concatOrdering L
        (optReverse hrev.choose πL) (optReverse hrev.choose_spec.choose πR)) ≤
        2 * optWOLA G w + n * weightedUndirectedCut G w L := by
      have hspec := hrev.choose_spec.choose_spec
      have hLopt : wdolaCost (inducedDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1) πL =
          optWDOLA (inducedDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1) :=
        wdolaExactDP_optimal (inducedDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1)
      have hRopt : wdolaCost (complDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1) πR =
          optWDOLA (complDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1) :=
        wdolaExactDP_optimal (complDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1)
      have hsub := optWOLA_induced_add_compl_le G w L
      dsimp only [n]
      omega
    have hsum_le : (K.card : ℝ) * (weightedUndirectedCut G w L : ℝ) ≤
        (1 + α / 2) * (optWOLA G w : ℝ) := by
      have h1 : (K.card : ℝ) * (weightedUndirectedCut G w L : ℝ) ≤
          ∑ k ∈ K, ((1 + α / 2) * (optWMKC G w k : ℝ)) := by
        calc (K.card : ℝ) * (weightedUndirectedCut G w L : ℝ)
            = ∑ _k ∈ K, (weightedUndirectedCut G w L : ℝ) := by simp
          _ ≤ ∑ k ∈ K, ((1 + α / 2) * (optWMKC G w k : ℝ)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hle : (weightedUndirectedCut G w L : ℝ) ≤
                  (weightedUndirectedCut G w (cutFor ⟨k, hk⟩) : ℝ) := by
                exact_mod_cast hmin.choose_spec.2 ⟨k, hk⟩ (Finset.mem_attach _ _)
              have happrox := (wmkcAlgorithm G w (k := k)
                (by have := (hprops.2.1 k hk).2.1; omega)
                (show 0 < α / 2 by linarith)).2.2
              exact hle.trans happrox
      have h2 : ∑ k ∈ K, ((1 + α / 2) * (optWMKC G w k : ℝ)) ≤
          (1 + α / 2) * (optWOLA G w : ℝ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [optWOLA_eq_optWDOLA]
        simp_rw [optWMKC_eq_optWDKMC]
        exact_mod_cast sum_optWDKMC_le_optWDOLA (bidirect G) w K
          (fun k hk ↦ ⟨(hprops.2.1 k hk).1, (hprops.2.1 k hk).2.1⟩)
      exact h1.trans h2
    have hK_ge : (1 - α / 2) * (n : ℝ) ≤ (K.card : ℝ) := by
      have := hprops.2.2; linarith
    have hcut_bd : (n : ℝ) * (weightedUndirectedCut G w L : ℝ) ≤
        (1 / (1 - α)) * (optWOLA G w : ℝ) := by
      have h1 : (1 - α / 2) * ((n : ℝ) * (weightedUndirectedCut G w L : ℝ)) ≤
          (1 + α / 2) * (optWOLA G w : ℝ) := by
        have hnn : (0 : ℝ) ≤ (weightedUndirectedCut G w L : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h2 : (n : ℝ) * (weightedUndirectedCut G w L : ℝ) ≤
          ((1 + α / 2) / (1 - α / 2)) * (optWOLA G w : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1a2]
        linarith
      have hratio := weighted_ola_ratio_le hα0 hα1
      have hopt_nn : (0 : ℝ) ≤ (optWOLA G w : ℝ) := Nat.cast_nonneg _
      exact h2.trans (mul_le_mul_of_nonneg_right hratio hopt_nn)
    have h2R : 2 * (wolaCost G w (concatOrdering L
        (optReverse hrev.choose πL) (optReverse hrev.choose_spec.choose πR)) : ℝ) ≤
        2 * (optWOLA G w : ℝ) + (n : ℝ) * (weightedUndirectedCut G w L : ℝ) := by
      exact_mod_cast h2cost
    have hdiv2 : (1 / (1 - α)) / 2 = 1 / (2 * (1 - α)) := by field_simp
    change (wolaCost G w (concatOrdering L _ _) : ℝ) ≤ _
    nlinarith
  · rw [wolaExactDP_optimal]
    have hnn : (0 : ℝ) ≤ (optWOLA G w : ℝ) := Nat.cast_nonneg _
    have hpos : (0 : ℝ) ≤ 1 / (2 * (1 - α)) := by positivity
    nlinarith

/-- Operational step count of `wolaApprox`. -/
noncomputable def wolaApproxSteps (n wmax : ℕ) (α : ℝ) : ℕ :=
  wdolaApproxSteps n wmax α + 4 * (n + 1) * (n + 1) * wordBits wmax

/-- **Proposition 9 (`main.tex` L848)**:
For every `0 < α < 1` and every `τ > ω`, `wolaApprox` computes a `(1 + 1 / (2 (1 - α)))`-
approximation for Weighted Undirected `OLA` in operational time
`O*((2^(τ n / 3) + 2^((1 - α / 4) n)) · wordBits(max 1 ((6 n^2 + 1) wmax)))` (and with
`log₂(wmax)` under `n < wmax` and `2 ≤ wmax`). -/
theorem proposition_wola_approx {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ : matMulExponent < τ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n wmax : ℕ,
        (wolaApproxSteps n wmax α : ℝ) ≤
          C * ((n : ℝ) + 1) ^ 3 *
            ((2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ))) *
            (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ)) ∧
      (∀ n wmax : ℕ, n < wmax → 2 ≤ wmax →
        (wolaApproxSteps n wmax α : ℝ) ≤
          (12 * C) * ((n : ℝ) + 1) ^ 3 *
            ((2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ))) *
            Real.logb 2 (wmax : ℝ)) := by
  obtain ⟨C0, hC0, hgen, -⟩ := proposition_wdola_approx hα0 hα1 hτ
  refine ⟨C0 + 4, by positivity, ?_, ?_⟩
  · intro n wmax
    set W : ℝ := (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ)
    have hW_ge_w : (wordBits wmax : ℝ) ≤ W :=
      Nat.cast_le.mpr (wordBits_mono
        ((Nat.le_mul_of_pos_left wmax (Nat.succ_pos _)).trans (le_max_right 1 _)))
    have h1 := hgen n wmax
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have hsum_ge1 : (1 : ℝ) ≤
        (2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ)) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (Nat.cast_nonneg n))
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by positivity
      linarith
    have h4R : ((4 * (n + 1) * (n + 1) * wordBits wmax : ℕ) : ℝ) ≤
        4 * ((n : ℝ) + 1) ^ 3 *
          ((2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ))) * W := by
      have ha : ((4 * (n + 1) * (n + 1) * wordBits wmax : ℕ) : ℝ) =
          (4 * ((n : ℝ) + 1) ^ 2) * (wordBits wmax : ℝ) := by push_cast; ring
      rw [ha]
      have hb : (4 * ((n : ℝ) + 1) ^ 2) * (wordBits wmax : ℝ) ≤
          (4 * ((n : ℝ) + 1) ^ 3) * W :=
        mul_le_mul (by linarith) hW_ge_w (by positivity) (by positivity)
      have hc := le_mul_of_one_le_right
        (show 0 ≤ 4 * ((n : ℝ) + 1) ^ 3 * W by positivity) hsum_ge1
      linarith
    simp only [wolaApproxSteps, Nat.cast_add]
    linarith
  · intro n wmax hnw hw2
    set W : ℝ := (wordBits (max 1 ((6 * (n * n) + 1) * wmax)) : ℝ)
    have hW_ge_w : (wordBits wmax : ℝ) ≤ W :=
      Nat.cast_le.mpr (wordBits_mono
        ((Nat.le_mul_of_pos_left wmax (Nat.succ_pos _)).trans (le_max_right 1 _)))
    have h1 := hgen n wmax
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have hsum_ge1 : (1 : ℝ) ≤
        (2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ)) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (Nat.cast_nonneg n))
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by positivity
      linarith
    have h4R : ((4 * (n + 1) * (n + 1) * wordBits wmax : ℕ) : ℝ) ≤
        4 * ((n : ℝ) + 1) ^ 3 *
          ((2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ))) * W := by
      have ha : ((4 * (n + 1) * (n + 1) * wordBits wmax : ℕ) : ℝ) =
          (4 * ((n : ℝ) + 1) ^ 2) * (wordBits wmax : ℝ) := by push_cast; ring
      rw [ha]
      have hb : (4 * ((n : ℝ) + 1) ^ 2) * (wordBits wmax : ℝ) ≤
          (4 * ((n : ℝ) + 1) ^ 3) * W :=
        mul_le_mul (by linarith) hW_ge_w (by positivity) (by positivity)
      have hc := le_mul_of_one_le_right
        (show 0 ≤ 4 * ((n : ℝ) + 1) ^ 3 * W by positivity) hsum_ge1
      linarith
    have htot : (wolaApproxSteps n wmax α : ℝ) ≤
        (C0 + 4) * ((n : ℝ) + 1) ^ 3 *
          ((2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ))) * W := by
      simp only [wolaApproxSteps, Nat.cast_add]; linarith
    have hlog := wordBits_scaled_le_logb hnw hw2
    have hpos : 0 ≤ (C0 + 4) * ((n : ℝ) + 1) ^ 3 *
        ((2 : ℝ) ^ (τ * (n : ℝ) / 3) + (2 : ℝ) ^ ((1 - α / 4) * (n : ℝ))) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hlog hpos
    linarith

end OLAAlgorithms

end Papers.arxiv_2502_10909
