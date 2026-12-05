module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Merino, Bernardo Subercaseaux, "A Demigod's Number for the Rubik's Cube",
arXiv:2501.00144v1, https://arxiv.org/abs/2501.00144v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MeanDistance
public import Papers.arxiv_2501_00144.RubiksGroup

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Diameter vs. Mean Distance Bounds and Tightness

Formalization of the vertex-transitive mean-distance identity (Section 2), the diameter versus
mean-distance bound `D < 2 * μ` specialized to the Rubik's cube Cayley graph `rubiksGraph`, the
asymptotic tightness families `C_{2n}` and `Q_n`, and the clique-path non-vertex-transitive
separation (Section 3) of Arturo Merino and Bernardo Subercaseaux, *A Demigod's Number for the
Rubik's Cube* (`arXiv:2501.00144v1`, https://arxiv.org/abs/2501.00144v1).

1. **Cayley-graph distance invariance and vertex-transitive mean distance for `rubiksGraph`**:
   left multiplication preserves shortest-path distance (`rubiksGraph_dist_mul_left`,
   `rubiksGraph_dist_eq_dist_one`), vertex distance sums are constant across vertices
   (`rubiksGraph_sum_dist_eq`), and `rubiksGraph.meanDist` and uniform average distances admit
   single-basepoint formulas (`rubiksGraph_meanDist_eq_sum_dist_div`,
   `rubiksGraph_uniformAvgDist_eq`).
2. **Vertex-transitive diameter bounds for `rubiksGraph`**: positivity of `rubiksGraph.meanDist`
   and `rubiksGraph.diam` (`rubiksGraph_meanDist_pos`, `rubiksGraph_diam_pos`), the strict
   diameter bound `rubiksGraph_diam_lt_two_mul_meanDist`, the uniform-average bound
   `rubiksGraph_diam_le_two_mul_uniformAvgDist`, and integer-diameter corollaries
   `rubiksGraph_diam_le_36_of_meanDist_le` and `rubiksGraph_diam_le_36_of_uniformAvgDist_le`.
3. **Asymptotic tightness of `2` and clique-path separation**: exact diameter-to-mean-distance
   ratios and limits `diam / meanDist → 2` for even cycles `cycleGraph (2 * n)` and hypercubes
   `hypercubeGraph n`, remainder asymptotics relative to `n / 2`, the `n = 9` figure witness
   `cliquePathGraph_fig_nine_witness`, and the clique-path family bound
   `cliquePathGap_paper_witness`.

## Main declarations

- `RubiksCube.rubiksGraph_dist_mul_left`, `RubiksCube.rubiksGraph_dist_eq_dist_one`,
  `RubiksCube.rubiksGraph_sum_dist_eq`, `RubiksCube.rubiksGraph_meanDist_eq_sum_dist_div`,
  `RubiksCube.rubiksGraph_uniformAvgDist_eq`.
- `RubiksCube.rubiksGraph_meanDist_pos`, `RubiksCube.rubiksGraph_diam_pos`,
  `RubiksCube.rubiksGraph_diam_lt_two_mul_meanDist`,
  `RubiksCube.rubiksGraph_diam_le_two_mul_uniformAvgDist`,
  `RubiksCube.rubiksGraph_diam_le_of_meanDist_le`,
  `RubiksCube.rubiksGraph_diam_le_of_two_mul_meanDist_le`,
  `RubiksCube.rubiksGraph_diam_le_36_of_meanDist_le`,
  `RubiksCube.rubiksGraph_diam_le_36_of_uniformAvgDist_le`.
- `RubiksCube.diam_div_meanDist_cycleGraph_two_mul`,
  `RubiksCube.tendsto_diam_div_meanDist_cycleGraph`,
  `RubiksCube.meanDist_cycleGraph_two_mul_eq_half_add`,
  `RubiksCube.tendsto_meanDist_cycleGraph_sub_half`,
  `RubiksCube.not_tendsto_meanDist_cycleGraph_sub_half_zero`,
  `RubiksCube.tendsto_meanDist_cycleGraph_sub_half_sub_quarter`,
  `RubiksCube.diam_div_meanDist_hypercubeGraph`,
  `RubiksCube.tendsto_diam_div_meanDist_hypercubeGraph`,
  `RubiksCube.tendsto_meanDist_hypercubeGraph_sub_half`,
  `RubiksCube.cliquePathGraph_fig_nine_witness`, `RubiksCube.cliquePathGap_paper_witness`.

## Source correspondence

- `sections/prelim.tex` (Section 2, lines 117–222,
  `arXiv:2501.00144v1`):
  - `\label{lemma:dist-auto}` & `\label{lemma:cayley}`: `RubiksCube.rubiksGraph_dist_mul_left`,
    `RubiksCube.rubiksGraph_dist_eq_dist_one` (specializing `SimpleGraph.Iso.dist_eq` and
    `SimpleGraph.mulCayleyLeftIso` to `rubiksGraph`, alongside
    `RubiksCube.rubiksGraph_isVertexTransitive`).
  - `\label{lemma:dist-vertex-transitivity}`: `RubiksCube.rubiksGraph_sum_dist_eq`,
    `RubiksCube.rubiksGraph_meanDist_eq_sum_dist_div`, `RubiksCube.rubiksGraph_uniformAvgDist_eq`
    (specializing `SimpleGraph.IsVertexTransitive.sum_dist_eq`,
    `SimpleGraph.IsVertexTransitive.meanDist_eq_sum_dist_div`, and
    `SimpleGraph.IsVertexTransitive.uniformAvgDist_eq`).
- `sections/results.tex` (Section 3, lines 1–249,
  `arXiv:2501.00144v1`):
  - `\label{lemma:clique}` & `\label{fig:clique}`:
    `SimpleGraph.exists_simpleGraph_card_diam_div_meanDist_ge`,
    `RubiksCube.cliquePathGap_paper_witness`, `RubiksCube.cliquePathGraph_fig_nine_witness`.
  - `\label{thm:d-m-vertex-transitive}`: `RubiksCube.rubiksGraph_meanDist_pos`,
    `RubiksCube.rubiksGraph_diam_pos`, `RubiksCube.rubiksGraph_diam_lt_two_mul_meanDist`,
    `RubiksCube.rubiksGraph_diam_le_two_mul_uniformAvgDist`,
    `RubiksCube.rubiksGraph_diam_le_of_meanDist_le`,
    `RubiksCube.rubiksGraph_diam_le_of_two_mul_meanDist_le`,
    `RubiksCube.rubiksGraph_diam_le_36_of_meanDist_le`,
    `RubiksCube.rubiksGraph_diam_le_36_of_uniformAvgDist_le`.
  - Even-cycle and hypercube tightness (`results.tex` lines 239–248):
    `RubiksCube.diam_div_meanDist_cycleGraph_two_mul`,
    `RubiksCube.tendsto_diam_div_meanDist_cycleGraph`,
    `RubiksCube.diam_div_meanDist_hypercubeGraph`,
    `RubiksCube.tendsto_diam_div_meanDist_hypercubeGraph`,
    `RubiksCube.tendsto_meanDist_hypercubeGraph_sub_half`.

## Formalization Notes

- `sections/results.tex` line 242 (`arXiv:2501.00144v1`) writes
  `n^2 / (2n - 1) = n / 2 + o(1)` for the mean distance of the even cycle `C_{2n}`; the
  difference `n^2 / (2n - 1) - n / 2 = 1 / 4 + 1 / (4 * (2n - 1))` converges to `1 / 4` rather
  than `0` (`RubiksCube.meanDist_cycleGraph_two_mul_eq_half_add`,
  `RubiksCube.tendsto_meanDist_cycleGraph_sub_half`,
  `RubiksCube.not_tendsto_meanDist_cycleGraph_sub_half_zero`,
  `RubiksCube.tendsto_meanDist_cycleGraph_sub_half_sub_quarter`). The asymptotic tightness ratio
  `diam / meanDist = 2 - 1 / n → 2` (`RubiksCube.tendsto_diam_div_meanDist_cycleGraph`) is
  unaffected, and the corresponding `n / 2 + o(1)` remainder for `Q_n` on line 247 holds
  (`RubiksCube.tendsto_meanDist_hypercubeGraph_sub_half`).
-/

@[expose] public section

namespace RubiksCube

/-! ### 1. Cayley Distance Invariance and Vertex-Transitive Mean Distance for `rubiksGraph` -/

/-- Left multiplication by any `a : RubiksGroup` preserves graph distance in the Rubik's cube
Cayley graph `rubiksGraph` (`prelim.tex` lines 148–193). -/
theorem rubiksGraph_dist_mul_left (a u v : RubiksGroup) :
    rubiksGraph.dist (a * u) (a * v) = rubiksGraph.dist u v := by
  rw [rubiksGraph_def]
  have h := (SimpleGraph.mulCayleyLeftIso rubiksGenSetSub a).dist_eq u v
  simpa only [SimpleGraph.mulCayleyLeftIso_apply] using h

/-- Graph distance between `u, v : RubiksGroup` equals distance from the solved state `1` to
`u⁻¹ * v` in `rubiksGraph`. -/
theorem rubiksGraph_dist_eq_dist_one (u v : RubiksGroup) :
    rubiksGraph.dist u v = rubiksGraph.dist 1 (u⁻¹ * v) := by
  have h := rubiksGraph_dist_mul_left u⁻¹ u v
  rw [inv_mul_cancel] at h
  exact h.symm

/-- In the vertex-transitive graph `rubiksGraph`, the sum of distances from any state `u` equals
the sum of distances from any state `x` (`prelim.tex` lines 197–220). -/
theorem rubiksGraph_sum_dist_eq (u x : RubiksGroup) :
    ∑ v : RubiksGroup, (rubiksGraph.dist u v : ℝ) =
      ∑ v : RubiksGroup, (rubiksGraph.dist x v : ℝ) :=
  rubiksGraph_isVertexTransitive.sum_dist_eq u x

/-- The mean distance of `rubiksGraph` equals the sum of distances from any fixed state `x`
divided by `|RubiksGroup| - 1` (`prelim.tex` lines 197–203). -/
theorem rubiksGraph_meanDist_eq_sum_dist_div (x : RubiksGroup) :
    rubiksGraph.meanDist =
      (∑ v : RubiksGroup, (rubiksGraph.dist x v : ℝ)) / ((Fintype.card RubiksGroup : ℝ) - 1) :=
  rubiksGraph_isVertexTransitive.meanDist_eq_sum_dist_div two_le_card_rubiksGroup x

/-- The uniform average distance in `rubiksGraph` from any state `x` (including `x` itself) equals
`((|RubiksGroup| - 1) / |RubiksGroup|) * rubiksGraph.meanDist`. -/
theorem rubiksGraph_uniformAvgDist_eq (x : RubiksGroup) :
    (Fintype.card RubiksGroup : ℝ)⁻¹ * ∑ v : RubiksGroup, (rubiksGraph.dist x v : ℝ) =
      ((Fintype.card RubiksGroup : ℝ) - 1) / (Fintype.card RubiksGroup : ℝ) *
        rubiksGraph.meanDist :=
  rubiksGraph_isVertexTransitive.uniformAvgDist_eq x

/-! ### 2. Vertex-Transitive Diameter Bound Specialized to `rubiksGraph` -/

/-- The mean distance of `rubiksGraph` is strictly positive. -/
theorem rubiksGraph_meanDist_pos : 0 < rubiksGraph.meanDist :=
  rubiksGraph_connected.meanDist_pos two_le_card_rubiksGroup

/-- The diameter of `rubiksGraph` is strictly positive. -/
theorem rubiksGraph_diam_pos : 0 < rubiksGraph.diam := by
  have hnt : Nontrivial RubiksGroup := nontrivial_rubiksGroup
  exact Nat.pos_of_ne_zero (SimpleGraph.connected_iff_diam_ne_zero.mp rubiksGraph_connected)

/-- God's number `rubiksGraph.diam` is strictly less than twice the mean distance
`rubiksGraph.meanDist` (`results.tex` lines 212–237). -/
theorem rubiksGraph_diam_lt_two_mul_meanDist :
    (rubiksGraph.diam : ℝ) < 2 * rubiksGraph.meanDist :=
  rubiksGraph_isVertexTransitive.diam_lt_two_mul_meanDist
    rubiksGraph_connected two_le_card_rubiksGroup

/-- For any fixed base state `x : RubiksGroup`, `rubiksGraph.diam` is at most twice the uniform
average distance from `x`. -/
theorem rubiksGraph_diam_le_two_mul_uniformAvgDist (x : RubiksGroup) :
    (rubiksGraph.diam : ℝ) ≤
      2 * ((Fintype.card RubiksGroup : ℝ)⁻¹ * ∑ v : RubiksGroup, (rubiksGraph.dist x v : ℝ)) :=
  rubiksGraph_isVertexTransitive.diam_le_two_mul_uniformAvgDist rubiksGraph_connected x

/-- Any upper bound `rubiksGraph.meanDist ≤ B` yields the strict bound
`(rubiksGraph.diam : ℝ) < 2 * B`. -/
theorem rubiksGraph_diam_le_of_meanDist_le {B : ℝ} (hB : rubiksGraph.meanDist ≤ B) :
    (rubiksGraph.diam : ℝ) < 2 * B :=
  lt_of_lt_of_le rubiksGraph_diam_lt_two_mul_meanDist (by linarith)

/-- Because `rubiksGraph.diam` is a natural number and `(rubiksGraph.diam : ℝ) < 2 * meanDist`,
any bound `2 * rubiksGraph.meanDist ≤ k + 1` implies `rubiksGraph.diam ≤ k`. -/
theorem rubiksGraph_diam_le_of_two_mul_meanDist_le {k : ℕ}
    (hk : 2 * rubiksGraph.meanDist ≤ (k : ℝ) + 1) : rubiksGraph.diam ≤ k := by
  have hlt : (rubiksGraph.diam : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_lt_of_le rubiksGraph_diam_lt_two_mul_meanDist hk
  exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)

/-- Demigod's-number reduction (`demigod.tex` lines 304–321): if `rubiksGraph.meanDist ≤ 18.4804`,
then `rubiksGraph.diam ≤ 36`. -/
theorem rubiksGraph_diam_le_36_of_meanDist_le (hB : rubiksGraph.meanDist ≤ 18.4804) :
    rubiksGraph.diam ≤ 36 :=
  rubiksGraph_diam_le_of_two_mul_meanDist_le (by norm_num; linarith)

/-- Uniform-average Demigod's-number reduction from the solved state `1 : RubiksGroup`: if the
uniform average distance from `1` is strictly less than `18.5`, then `rubiksGraph.diam ≤ 36`. -/
theorem rubiksGraph_diam_le_36_of_uniformAvgDist_le
    (hB : (Fintype.card RubiksGroup : ℝ)⁻¹ *
      ∑ v : RubiksGroup, (rubiksGraph.dist 1 v : ℝ) < 18.5) :
    rubiksGraph.diam ≤ 36 := by
  have hle := rubiksGraph_diam_le_two_mul_uniformAvgDist 1
  have hlt : (rubiksGraph.diam : ℝ) < 37 := by linarith
  have hlt' : rubiksGraph.diam < 37 := by exact_mod_cast hlt
  exact Nat.lt_succ_iff.mp hlt'

/-! ### 3. Asymptotic Tightness of `2` and Clique-Path Separation -/

/-- Exact diameter-to-mean-distance ratio for the even cycle `cycleGraph (2 * n)` (`1 ≤ n`):
`diam / meanDist = 2 - 1 / n` (`results.tex` lines 239–243). -/
theorem diam_div_meanDist_cycleGraph_two_mul {n : ℕ} (hn : 1 ≤ n) :
    ((SimpleGraph.cycleGraph (2 * n)).diam : ℝ) / (SimpleGraph.cycleGraph (2 * n)).meanDist =
      2 - 1 / (n : ℝ) := by
  rw [SimpleGraph.diam_cycleGraph_two_mul hn, SimpleGraph.meanDist_cycleGraph_two_mul hn]
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have h2n_ne : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- Asymptotic tightness of `diam < 2 * meanDist` along even cycles `C_{2n}`: the ratio
`diam / meanDist` converges to `2` as `n → ∞` (`results.tex` lines 239–243). -/
theorem tendsto_diam_div_meanDist_cycleGraph :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((SimpleGraph.cycleGraph (2 * n)).diam : ℝ) / (SimpleGraph.cycleGraph (2 * n)).meanDist)
      Filter.atTop (nhds 2) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) - 1 / (n : ℝ)) Filter.atTop (nhds 2) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (diam_div_meanDist_cycleGraph_two_mul hn).symm

/-- Exact remainder decomposition of the even-cycle mean distance relative to `n / 2` for `1 ≤ n`:
`meanDist(C_{2n}) = n / 2 + 1 / 4 + 1 / (4 * (2n - 1))`. -/
theorem meanDist_cycleGraph_two_mul_eq_half_add {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.cycleGraph (2 * n)).meanDist =
      (n : ℝ) / 2 + 1 / 4 + 1 / (4 * (2 * (n : ℝ) - 1)) := by
  rw [SimpleGraph.meanDist_cycleGraph_two_mul hn]
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n_ne : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have h4_ne : 4 * (2 * (n : ℝ) - 1) ≠ 0 := by linarith
  rw [eq_comm, div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
    div_add_div _ _ (mul_ne_zero (by norm_num) (by norm_num)) h4_ne,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) h4_ne) h2n_ne]
  ring

/-- For even cycles `C_{2n}`, `meanDist(C_{2n}) - n / 2` converges to `1 / 4` as `n → ∞`. -/
theorem tendsto_meanDist_cycleGraph_sub_half :
    Filter.Tendsto (fun n : ℕ ↦ (SimpleGraph.cycleGraph (2 * n)).meanDist - (n : ℝ) / 2)
      Filter.atTop (nhds (1 / 4)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (4 * (2 * (n : ℝ) - 1))) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_mul_add_inv_atTop_nhds_zero 8 (-4) (by norm_num)).comp
      tendsto_natCast_atTop_atTop
    refine h0.congr (fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    ring
  have hlim :
      Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) + 1 / (4 * (2 * (n : ℝ) - 1)))
        Filter.atTop (nhds (1 / 4)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [meanDist_cycleGraph_two_mul_eq_half_add hn]
  ring

/-- Counterexample to the literal remainder `n / 2 + o(1)` written in `results.tex` line 242 for
even cycles `C_{2n}`: `meanDist(C_{2n}) - n / 2` does not tend to `0`. -/
theorem not_tendsto_meanDist_cycleGraph_sub_half_zero :
    ¬ Filter.Tendsto (fun n : ℕ ↦ (SimpleGraph.cycleGraph (2 * n)).meanDist - (n : ℝ) / 2)
      Filter.atTop (nhds 0) := by
  intro h0
  have heq : (1 / 4 : ℝ) = 0 := tendsto_nhds_unique tendsto_meanDist_cycleGraph_sub_half h0
  norm_num at heq

/-- Repaired asymptotic remainder for `C_{2n}`: `meanDist(C_{2n}) - (n / 2 + 1 / 4)`
tends to `0`. -/
theorem tendsto_meanDist_cycleGraph_sub_half_sub_quarter :
    Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.cycleGraph (2 * n)).meanDist - ((n : ℝ) / 2 + 1 / 4))
      Filter.atTop (nhds 0) := by
  have hsub := tendsto_meanDist_cycleGraph_sub_half.sub_const (1 / 4 : ℝ)
  simp only [sub_self] at hsub
  refine hsub.congr (fun n ↦ ?_)
  ring

/-- Exact diameter-to-mean-distance ratio for the hypercube graph `hypercubeGraph n` (`1 ≤ n`):
`diam / meanDist = 2 - 1 / 2 ^ (n - 1)` (`results.tex` lines 244–248). -/
theorem diam_div_meanDist_hypercubeGraph {n : ℕ} (hn : 1 ≤ n) :
    ((SimpleGraph.hypercubeGraph n).diam : ℝ) / (SimpleGraph.hypercubeGraph n).meanDist =
      2 - 1 / (2 : ℝ) ^ (n - 1) := by
  rw [SimpleGraph.diam_hypercubeGraph, SimpleGraph.meanDist_hypercubeGraph hn]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hpow_split : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hden_ne : (2 : ℝ) ^ n - 1 ≠ 0 := by
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
      exact_mod_cast Nat.one_le_pow (n - 1) 2 (by decide)
    linarith
  rw [hpow_split] at hden_ne ⊢
  field_simp

/-- Asymptotic tightness of `diam < 2 * meanDist` along hypercubes `Q_n`: the ratio
`diam / meanDist` converges to `2` as `n → ∞` (`results.tex` lines 244–248). -/
theorem tendsto_diam_div_meanDist_hypercubeGraph :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((SimpleGraph.hypercubeGraph n).diam : ℝ) / (SimpleGraph.hypercubeGraph n).meanDist)
      Filter.atTop (nhds 2) := by
  have hpow0 : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow_shift : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n - 1)) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp (by simpa only [Nat.add_sub_cancel] using hpow0)
  have hlim :
      Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) - 1 / (2 : ℝ) ^ (n - 1)) Filter.atTop (nhds 2) := by
    have hpow' : Filter.Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ (n - 1)) Filter.atTop (nhds 0) := by
      simpa only [one_div, inv_pow] using hpow_shift
    simpa only [sub_zero] using tendsto_const_nhds.sub hpow'
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (diam_div_meanDist_hypercubeGraph hn).symm

private lemma nat_mul_succ_le_pow_succ (n : ℕ) : n * (n + 1) ≤ 2 ^ (n + 1) := by
  have hlin : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [pow_succ']
      omega
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : k + 1 ≤ 2 ^ k := hlin k
    calc (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      _ ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := by
          rw [pow_succ']
          omega
      _ = 2 ^ (k + 1 + 1) := by
          rw [pow_succ']
          ring

private lemma meanDist_hypercubeGraph_sub_half_eq {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.hypercubeGraph n).meanDist - (n : ℝ) / 2 =
      (n : ℝ) / (2 * ((2 : ℝ) ^ n - 1)) := by
  rw [SimpleGraph.meanDist_hypercubeGraph hn]
  have hpow_split : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    exact_mod_cast Nat.one_le_pow (n - 1) 2 (by decide)
  have hden1 : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  have hden2 : 2 * ((2 : ℝ) ^ n - 1) ≠ 0 := by linarith
  rw [div_sub_div _ _ hden1 (by norm_num : (2 : ℝ) ≠ 0),
    div_eq_div_iff (mul_ne_zero hden1 (by norm_num : (2 : ℝ) ≠ 0)) hden2]
  rw [hpow_split]
  ring

/-- Verification of `results.tex` line 247 for hypercubes `Q_n`: `meanDist(Q_n) - n / 2` tends to
`0` as `n → ∞`. -/
theorem tendsto_meanDist_hypercubeGraph_sub_half :
    Filter.Tendsto (fun n : ℕ ↦ (SimpleGraph.hypercubeGraph n).meanDist - (n : ℝ) / 2)
      Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hupper : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, div_eq_mul_inv, one_mul] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [meanDist_hypercubeGraph_sub_half_eq hn]
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
      exact_mod_cast Nat.one_le_pow (n - 1) 2 (by decide)
    have hpow_split : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have hden_pos : 0 < (2 : ℝ) ^ n - 1 := by linarith
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [meanDist_hypercubeGraph_sub_half_eq hn]
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
      exact_mod_cast Nat.one_le_pow (n - 1) 2 (by decide)
    have hpow_split : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have h2n_le : (2 : ℝ) ^ n ≤ 2 * ((2 : ℝ) ^ n - 1) := by linarith
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow_n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hquad : (n : ℝ) * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast nat_mul_succ_le_pow_succ n
    have hpow_succ : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ']
    have hle1 : (n : ℝ) / (2 * ((2 : ℝ) ^ n - 1)) ≤ (n : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_left hn_nonneg hpow_n_pos h2n_le
    have hle2 : (n : ℝ) / (2 : ℝ) ^ n ≤ 2 / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ hpow_n_pos (by positivity)]
      linarith
    exact hle1.trans hle2

/-- Concrete witness from `fig:clique` (`results.tex` line 89): the clique-path graph
`cliquePathGraph 9 3` on `12` vertices is connected, non-vertex-transitive, has diameter `4`,
and satisfies `meanDist ≤ 21 / 11` (so `2 * meanDist ≤ 42 / 11 < 4 = diam`). -/
theorem cliquePathGraph_fig_nine_witness :
    (SimpleGraph.cliquePathGraph 9 3).Connected ∧
      ¬ (SimpleGraph.cliquePathGraph 9 3).IsVertexTransitive ∧
      (SimpleGraph.cliquePathGraph 9 3).diam = 4 ∧
      (SimpleGraph.cliquePathGraph 9 3).meanDist ≤ 21 / 11 ∧
      2 * (SimpleGraph.cliquePathGraph 9 3).meanDist <
        ((SimpleGraph.cliquePathGraph 9 3).diam : ℝ) := by
  have hconn := SimpleGraph.connected_cliquePathGraph (k := 9) (l := 3) (by decide) (by decide)
  have hdiam : (SimpleGraph.cliquePathGraph 9 3).diam = 4 :=
    SimpleGraph.diam_cliquePathGraph (by decide) (by decide)
  have hle := SimpleGraph.meanDist_cliquePathGraph_le (k := 9) (l := 3) (by decide) (by decide)
  norm_num at hle
  have hlt : 2 * (SimpleGraph.cliquePathGraph 9 3).meanDist <
      ((SimpleGraph.cliquePathGraph 9 3).diam : ℝ) := by
    rw [hdiam]
    norm_num
    linarith
  have hnvt : ¬ (SimpleGraph.cliquePathGraph 9 3).IsVertexTransitive := by
    intro hvt
    have hcard : 2 ≤ Fintype.card (Fin 9 ⊕ Fin 3) := by simp
    linarith [hvt.diam_lt_two_mul_meanDist hconn hcard]
  exact ⟨hconn, hnvt, hdiam, hle, hlt⟩

/-- Clique-path family construction from the proof of `lemma:clique` (`results.tex` lines 4–100):
attaching a path of `⌊√n⌋` vertices to an `n`-clique (`n ≥ 4`) produces a connected graph of
diameter `⌊√n⌋ + 1` and bounded mean distance `meanDist ≤ 5`, yielding
`diam / meanDist ≥ (1 / 5) * √n`. -/
theorem cliquePathGap_paper_witness {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cliquePathGraph n (Nat.sqrt n)).Connected ∧
      (SimpleGraph.cliquePathGraph n (Nat.sqrt n)).diam = Nat.sqrt n + 1 ∧
      (SimpleGraph.cliquePathGraph n (Nat.sqrt n)).meanDist ≤ 5 ∧
      (1 / 5 : ℝ) * Real.sqrt (n : ℝ) ≤
        ((SimpleGraph.cliquePathGraph n (Nat.sqrt n)).diam : ℝ) /
          (SimpleGraph.cliquePathGraph n (Nat.sqrt n)).meanDist := by
  set l : ℕ := Nat.sqrt n
  have hl_ge : 2 ≤ l := Nat.le_sqrt.mpr (by omega)
  have hl_sq : l ^ 2 ≤ n := by simpa only [sq] using Nat.sqrt_le n
  have hn_lt : n < (l + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt n
  have hconn : (SimpleGraph.cliquePathGraph n l).Connected :=
    SimpleGraph.connected_cliquePathGraph (by omega) (by omega)
  have hdiam : (SimpleGraph.cliquePathGraph n l).diam = l + 1 :=
    SimpleGraph.diam_cliquePathGraph (by omega) (by omega)
  have hmean_pos : 0 < (SimpleGraph.cliquePathGraph n l).meanDist := by
    have hcard : 2 ≤ Fintype.card (Fin n ⊕ Fin l) := by simp; omega
    exact hconn.meanDist_pos hcard
  have hmean_le : (SimpleGraph.cliquePathGraph n l).meanDist ≤ 5 := by
    have hle := SimpleGraph.meanDist_cliquePathGraph_le (k := n) (l := l) (by omega) (by omega)
    have hl_le_n : l ≤ n := by
      have : l ≤ l * l := Nat.le_mul_self l
      nlinarith only [hl_sq, this]
    have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hl_r : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge
    have hl_sq_r : (l : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hl_sq
    have hl_le_nr : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl_le_n
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hl_nonneg : (0 : ℝ) ≤ (l : ℝ) := by positivity
    have hnum1 : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
      nlinarith only [hn_nonneg]
    have hnum2 : (n : ℝ) * (l : ℝ) * ((l : ℝ) + 3) ≤ (5 / 2 : ℝ) * (n : ℝ) ^ 2 := by
      have hlin : (l : ℝ) + 3 ≤ (5 / 2 : ℝ) * (l : ℝ) := by linarith
      calc (n : ℝ) * (l : ℝ) * ((l : ℝ) + 3)
          ≤ (n : ℝ) * (l : ℝ) * ((5 / 2 : ℝ) * (l : ℝ)) := by gcongr
        _ = (5 / 2 : ℝ) * (n : ℝ) * (l : ℝ) ^ 2 := by ring
        _ ≤ (5 / 2 : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
        _ = (5 / 2 : ℝ) * (n : ℝ) ^ 2 := by ring
    have hnum3 : (l : ℝ) ^ 2 * ((l : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
      calc (l : ℝ) ^ 2 * ((l : ℝ) - 1) ≤ (n : ℝ) * (n : ℝ) := by gcongr <;> linarith
        _ = (n : ℝ) ^ 2 := (sq _).symm
    have hden_ge : (n : ℝ) ^ 2 ≤ (((n + l : ℕ) : ℝ) * (((n + l : ℕ) : ℝ) - 1)) := by
      push_cast
      nlinarith only [hn_r, hl_r]
    have hden_pos : 0 < (((n + l : ℕ) : ℝ) * (((n + l : ℕ) : ℝ) - 1)) := by
      have : 0 < (n : ℝ) ^ 2 := by positivity
      linarith
    exact hle.trans ((div_le_iff₀ hden_pos).mpr (by linarith))
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ ((SimpleGraph.cliquePathGraph n l).diam : ℝ) := by
    rw [hdiam]
    have hsq := Real.sqrt_le_sqrt (show (n : ℝ) ≤ ((l : ℝ) + 1) ^ 2 by exact_mod_cast hn_lt.le)
    rw [Real.sqrt_sq (by positivity)] at hsq
    push_cast
    exact hsq
  refine ⟨hconn, hdiam, hmean_le, ?_⟩
  rw [le_div_iff₀ hmean_pos]
  calc (1 / 5 : ℝ) * Real.sqrt (n : ℝ) * (SimpleGraph.cliquePathGraph n l).meanDist
      ≤ (1 / 5 : ℝ) * ((SimpleGraph.cliquePathGraph n l).diam : ℝ) * 5 := by gcongr
    _ = ((SimpleGraph.cliquePathGraph n l).diam : ℝ) := by ring

end RubiksCube
