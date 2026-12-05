module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csongor Beke, Anqi Li, Julian Sahasrabudhe,
   "The multicolour size Ramsey number of a path", arXiv:2511.16656,
   https://arxiv.org/abs/2511.16656v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Papers.arxiv_2511_16656.SubgraphFinding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Key Subgraph Lemma (`lem:main`)

This module formalizes the key `P_k`-free subgraph lemma (`lem:main`, `main.tex:443-510`) from
Section 4 of `arXiv:2511.16656` (v2) by iterative degree peeling, `lem:bipartite-finding`, and
`fact:lambdaballsunified`, together with its upper-degree-bounded form (`Δ(G) ≤ β r log r`) for
Section 5, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_16656.lemma_main`: key subgraph lemma (`lem:main`, `main.tex:443-448`).
* `Papers.arxiv_2511_16656.lemma_main_le`: upper-degree-bounded version of `lem:main`
  (`Δ(G) ≤ β r log r`, `0 < β₀ < 1`).
-/

namespace Papers.arxiv_2511_16656

public section

open Finset SimpleGraph

/-! ### 1. Peeling Ratio and Analytic Bounds -/

section PeelConstants

private noncomputable def peelTheta : ℝ := (1 / 2 : ℝ) ^ ((10 : ℝ) / 9)

private lemma peelTheta_pos : 0 < peelTheta :=
  Real.rpow_pos_of_pos (by norm_num) _

private lemma peelTheta_rpow_nine_tenths : peelTheta ^ ((9 : ℝ) / 10) = 1 / 2 := by
  dsimp [peelTheta]
  rw [← Real.rpow_mul (by norm_num), show ((10 : ℝ) / 9) * ((9 : ℝ) / 10) = 1 by norm_num,
    Real.rpow_one]

private lemma peelTheta_lt_half : peelTheta < 1 / 2 := by
  dsimp [peelTheta]
  calc
    (1 / 2 : ℝ) ^ ((10 : ℝ) / 9) < (1 / 2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
    _ = 1 / 2 := Real.rpow_one _

private lemma peelTheta_lt_one : peelTheta < 1 :=
  peelTheta_lt_half.trans (by norm_num)

private lemma ten_div_peelTheta_le : 10 / peelTheta ≤ 22 := by
  have hinv_pow : (peelTheta⁻¹) ^ (9 : ℕ) = (2 : ℝ) ^ (10 : ℕ) := by
    dsimp [peelTheta]
    rw [one_div, Real.inv_rpow (by norm_num), inv_inv, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num),
      show ((10 : ℝ) / 9) * ((9 : ℕ) : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast]
  have hinv_le : peelTheta⁻¹ ≤ 11 / 5 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 9 ≠ 0) (by norm_num) ?_
    rw [hinv_pow]
    norm_num
  rw [div_eq_mul_inv]
  linarith

private lemma peelTheta_pow_mul_rpow (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    (peelTheta ^ m * β) ^ ((9 : ℝ) / 10) = (1 / 2 : ℝ) ^ m * β ^ ((9 : ℝ) / 10) := by
  rw [Real.mul_rpow (pow_nonneg peelTheta_pos.le m) hβ.le, ← Real.rpow_natCast peelTheta m,
    ← Real.rpow_mul peelTheta_pos.le, mul_comm (m : ℝ) ((9 : ℝ) / 10),
    Real.rpow_mul peelTheta_pos.le, peelTheta_rpow_nine_tenths, Real.rpow_natCast]

private lemma sum_half_pow_succ (T : ℕ) :
    ∑ m ∈ Finset.range T, (1 / 2 : ℝ) ^ (m + 1) = 1 - (1 / 2 : ℝ) ^ T := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma one_le_log_of_two_pow_200 {r : ℕ} (hr : 2 ^ 200 ≤ r) : 1 ≤ Real.log r := by
  have h3 : (3 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast le_trans (by decide : 3 ≤ 2 ^ 200) hr
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log r := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private lemma forty_mul_log_rpow_le {r : ℕ} (hr : 2 ^ 200 ≤ r) :
    40 * (Real.log r) ^ ((9 : ℝ) / 10) ≤ (r : ℝ) ^ ((1 : ℝ) / 10) := by
  have hr_pos : (0 : ℝ) < r := by
    exact_mod_cast le_trans (by decide : 1 ≤ 2 ^ 200) hr
  set t : ℝ := (r : ℝ) ^ ((1 : ℝ) / 20)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hr_pos _
  have ht20 : t ^ (20 : ℕ) = (r : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
      show ((1 : ℝ) / 20) * ((20 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have ht2 : t ^ (2 : ℕ) = (r : ℝ) ^ ((1 : ℝ) / 10) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
    norm_num
  have ht_ge : (1024 : ℝ) ≤ t := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 20 ≠ 0) ht_pos.le ?_
    rw [ht20]
    have h200 : (1024 : ℝ) ^ (20 : ℕ) = ((2 ^ 200 : ℕ) : ℝ) := by push_cast; norm_num
    rw [h200]
    exact_mod_cast hr
  have hlog_le : Real.log r ≤ 20 * t := by
    calc
      Real.log r = Real.log (t ^ (20 : ℕ)) := by rw [ht20]
      _ = 20 * Real.log t := by rw [Real.log_pow]; norm_num
      _ ≤ 20 * (t - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht_pos) (by norm_num)
      _ ≤ 20 * t := by linarith
  have hlog_rpow_le : (Real.log r) ^ ((9 : ℝ) / 10) ≤ Real.log r := by
    calc
      (Real.log r) ^ ((9 : ℝ) / 10) ≤ (Real.log r) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_log_of_two_pow_200 hr) (by norm_num)
      _ = Real.log r := Real.rpow_one _
  calc
    40 * (Real.log r) ^ ((9 : ℝ) / 10) ≤ 40 * Real.log r := by linarith
    _ ≤ 40 * (20 * t) := by linarith
    _ = 800 * t := by ring
    _ ≤ t * t := by nlinarith
    _ = t ^ (2 : ℕ) := by ring
    _ = (r : ℝ) ^ ((1 : ℝ) / 10) := ht2

private lemma small_part_coef_le {r m : ℕ} {β : ℝ} (hr200 : 2 ^ 200 ≤ r) (hβ_pos : 0 < β)
    (hm_ge1 : 1 ≤ (β * r * Real.log r) * peelTheta ^ m) :
    10 / (β ^ ((9 : ℝ) / 10) * r) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast le_trans (by decide : 1 ≤ 2 ^ 200) hr200
  have hlog_pos : 0 < Real.log r := by linarith [one_le_log_of_two_pow_200 hr200]
  have hlam_m_pos : 0 < peelTheta ^ m * β := mul_pos (pow_pos peelTheta_pos m) hβ_pos
  have hprod_ge1 : 1 ≤ (peelTheta ^ m * β) * (r * Real.log r) := by linarith
  have hrpow_prod : 1 ≤ (peelTheta ^ m * β) ^ ((9 : ℝ) / 10) *
      ((r : ℝ) ^ ((9 : ℝ) / 10) * (Real.log r) ^ ((9 : ℝ) / 10)) := by
    have h1 : (1 : ℝ) ≤ ((peelTheta ^ m * β) * (r * Real.log r)) ^ ((9 : ℝ) / 10) := by
      calc
        (1 : ℝ) = (1 : ℝ) ^ ((9 : ℝ) / 10) := (Real.one_rpow _).symm
        _ ≤ ((peelTheta ^ m * β) * (r * Real.log r)) ^ ((9 : ℝ) / 10) :=
          Real.rpow_le_rpow (by norm_num) hprod_ge1 (by norm_num)
    rw [Real.mul_rpow hlam_m_pos.le (by positivity), Real.mul_rpow hr_pos.le hlog_pos.le] at h1
    exact h1
  have hr_split : (r : ℝ) = (r : ℝ) ^ ((9 : ℝ) / 10) * (r : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_add hr_pos]; norm_num
  have h40_mul : 40 * ((r : ℝ) ^ ((9 : ℝ) / 10) * (Real.log r) ^ ((9 : ℝ) / 10)) ≤
      (1 / 2 : ℝ) ^ m * β ^ ((9 : ℝ) / 10) * r *
        ((r : ℝ) ^ ((9 : ℝ) / 10) * (Real.log r) ^ ((9 : ℝ) / 10)) := by
    rw [← peelTheta_pow_mul_rpow m hβ_pos]
    calc
      40 * ((r : ℝ) ^ ((9 : ℝ) / 10) * (Real.log r) ^ ((9 : ℝ) / 10))
        = (r : ℝ) ^ ((9 : ℝ) / 10) * (40 * (Real.log r) ^ ((9 : ℝ) / 10)) := by ring
      _ ≤ (r : ℝ) ^ ((9 : ℝ) / 10) * (r : ℝ) ^ ((1 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left (forty_mul_log_rpow_le hr200) (by positivity)
      _ = r * 1 := by rw [← hr_split, mul_one]
      _ ≤ r * ((peelTheta ^ m * β) ^ ((9 : ℝ) / 10) *
          ((r : ℝ) ^ ((9 : ℝ) / 10) * (Real.log r) ^ ((9 : ℝ) / 10))) :=
          mul_le_mul_of_nonneg_left hrpow_prod hr_pos.le
      _ = (peelTheta ^ m * β) ^ ((9 : ℝ) / 10) * r *
          ((r : ℝ) ^ ((9 : ℝ) / 10) * (Real.log r) ^ ((9 : ℝ) / 10)) := by ring
  have h40 : 40 ≤ (1 / 2 : ℝ) ^ m * β ^ ((9 : ℝ) / 10) * r :=
    le_of_mul_le_mul_right h40_mul (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

end PeelConstants

/-! ### 2. Iterative Degree-Peeling Decomposition -/

section DegreePeeling

private noncomputable def stepSlice {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (S : Finset V) : Finset V :=
  let _ : DecidableRel (induceSpan G (Finset.univ \ S)).Adj := instDecidableRelInduceSpanAdj G _
  (Finset.univ \ S).filter fun v ↦
    peelTheta ^ (m + 1) * (G.maxDegree : ℝ) ≤ ((induceSpan G (Finset.univ \ S)).degree v : ℝ)

private noncomputable def stepVUsed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Finset V
  | 0 => ∅
  | m + 1 => stepVUsed G m ∪ stepSlice G m (stepVUsed G m)

private noncomputable def remGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : SimpleGraph V :=
  induceSpan G (Finset.univ \ stepVUsed G m)

private noncomputable scoped instance instDecidableRelRemGraphAdj
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    DecidableRel (remGraph G m).Adj :=
  instDecidableRelInduceSpanAdj G _

private noncomputable def sliceVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : Finset V :=
  stepSlice G m (stepVUsed G m)

private noncomputable def sliceGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : SimpleGraph V :=
  edgeDiff (remGraph G m) (remGraph G (m + 1))

private noncomputable scoped instance instDecidableRelSliceGraphAdj
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    DecidableRel (sliceGraph G m).Adj :=
  instDecidableRelEdgeDiffAdj (remGraph G m) (remGraph G (m + 1))

private lemma stepVUsed_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    stepVUsed G m ∪ sliceVerts G m = stepVUsed G (m + 1) := rfl

private lemma stepVUsed_subset_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    stepVUsed G m ⊆ stepVUsed G (m + 1) := by
  rw [← stepVUsed_succ]
  exact Finset.subset_union_left

private lemma remGraph_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    remGraph G 0 = G := by
  simp [remGraph, stepVUsed, induceSpan_univ]

private lemma remGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    remGraph G m ≤ G :=
  induceSpan_le G _

private lemma remGraph_succ_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    remGraph G (m + 1) ≤ remGraph G m := by
  intro u v hadj
  obtain ⟨hG, hu, hv⟩ := (induceSpan_adj G _ u v).mp hadj
  rw [Finset.mem_sdiff] at hu hv
  exact (induceSpan_adj G _ u v).mpr ⟨hG,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h ↦ hu.2 (stepVUsed_subset_succ G m h)⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h ↦ hv.2 (stepVUsed_subset_succ G m h)⟩⟩

private lemma sliceGraph_le_remGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    sliceGraph G m ≤ remGraph G m :=
  edgeDiff_le _ _

private lemma sliceGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    sliceGraph G m ≤ G :=
  (sliceGraph_le_remGraph G m).trans (remGraph_le G m)

private lemma remGraph_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (v : V) :
    ((remGraph G m).degree v : ℝ) ≤ peelTheta ^ m * (G.maxDegree : ℝ) := by
  induction m with
  | zero =>
    have hdeg0 : (remGraph G 0).degree v = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [remGraph_zero]
    rw [hdeg0, pow_zero, one_mul]
    exact Nat.cast_le.mpr (G.degree_le_maxDegree v)
  | succ m _ =>
    by_cases hv : v ∈ stepVUsed G (m + 1)
    · have hdeg0 : (remGraph G (m + 1)).degree v = 0 :=
        degree_induceSpan_eq_zero_of_notMem G (by simp [hv])
      rw [hdeg0, Nat.cast_zero]
      exact mul_nonneg (pow_nonneg peelTheta_pos.le _) (Nat.cast_nonneg _)
    · have hv_not_m : v ∉ stepVUsed G m := fun h ↦ hv (stepVUsed_subset_succ G m h)
      have hv_not_slice : v ∉ sliceVerts G m := fun h ↦
        hv (stepVUsed_succ G m ▸ Finset.mem_union_right _ h)
      have hlt : ((remGraph G m).degree v : ℝ) < peelTheta ^ (m + 1) * (G.maxDegree : ℝ) := by
        by_contra hge
        push Not at hge
        exact hv_not_slice (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not_m⟩, hge⟩)
      exact (Nat.cast_le.mpr (degree_le_of_le (remGraph_succ_le G m))).trans hlt.le

private lemma sliceGraph_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (v : V) :
    ((sliceGraph G m).degree v : ℝ) ≤ peelTheta ^ m * (G.maxDegree : ℝ) :=
  (Nat.cast_le.mpr (degree_le_of_le (sliceGraph_le_remGraph G m))).trans (remGraph_degree_le G m v)

private lemma sliceGraph_degree_ge_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} {v : V} (hv : v ∈ sliceVerts G m) :
    peelTheta ^ (m + 1) * (G.maxDegree : ℝ) ≤ ((sliceGraph G m).degree v : ℝ) := by
  have hmem : v ∈ stepVUsed G (m + 1) := stepVUsed_succ G m ▸ Finset.mem_union_right _ hv
  have hadj_eq : ∀ w : V, (sliceGraph G m).Adj v w ↔ (remGraph G m).Adj v w := fun w ↦ by
    simp only [sliceGraph, edgeDiff_adj, remGraph, induceSpan_adj, Finset.mem_sdiff,
      Finset.mem_univ, true_and, and_iff_left_iff_imp]
    rintro ⟨_, _, _⟩ hno
    exact hno.2.1 hmem
  have hdeg_eq : (sliceGraph G m).degree v = (remGraph G m).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, hadj_eq w]
  rw [hdeg_eq]
  exact (Finset.mem_filter.mp hv).2

private lemma sliceGraph_isIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (sliceGraph G m).IsIndepSet ((Finset.univ \ sliceVerts G m : Finset V) : Set V) := by
  intro u hu v hv _ hadj
  obtain ⟨hrem, hnot⟩ := (edgeDiff_adj _ _ u v).mp hadj
  obtain ⟨hG, hu_m, hv_m⟩ := (induceSpan_adj G _ u v).mp hrem
  rw [Finset.mem_coe, Finset.mem_sdiff] at hu hv
  rw [Finset.mem_sdiff] at hu_m hv_m
  exact hnot ((induceSpan_adj G _ u v).mpr ⟨hG,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by rw [← stepVUsed_succ]; simp [hu_m.2, hu.2]⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by rw [← stepVUsed_succ]; simp [hv_m.2, hv.2]⟩⟩)

private lemma card_edgeFinset_peeling_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : ℕ) :
    #(remGraph G T).edgeFinset + ∑ m ∈ Finset.range T, #(sliceGraph G m).edgeFinset =
      #G.edgeFinset := by
  induction T with
  | zero =>
    have h0 : (remGraph G 0).edgeFinset = G.edgeFinset := by
      ext e; induction e using Sym2.ind; simp [remGraph_zero]
    simp [h0]
  | succ T ih =>
    have hadd := card_edgeFinset_add_edgeDiff (remGraph_succ_le G T)
    change #(remGraph G (T + 1)).edgeFinset + #(sliceGraph G T).edgeFinset =
      #(remGraph G T).edgeFinset at hadd
    rw [Finset.sum_range_succ]
    omega

private lemma card_sliceVerts_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    ((sliceVerts G m).card : ℝ) * (peelTheta ^ (m + 1) * (G.maxDegree : ℝ)) ≤
      2 * (#(sliceGraph G m).edgeFinset : ℝ) := by
  calc
    ((sliceVerts G m).card : ℝ) * (peelTheta ^ (m + 1) * (G.maxDegree : ℝ))
      = ∑ _v ∈ sliceVerts G m, (peelTheta ^ (m + 1) * (G.maxDegree : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ sliceVerts G m, ((sliceGraph G m).degree v : ℝ) :=
          Finset.sum_le_sum fun v hv ↦ sliceGraph_degree_ge_of_mem G hv
    _ ≤ ∑ v : V, ((sliceGraph G m).degree v : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    _ = 2 * (#(sliceGraph G m).edgeFinset : ℝ) := by
          exact_mod_cast (sliceGraph G m).sum_degrees_eq_twice_card_edges

private lemma card_edgeFinset_pos_of_maxDegree_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : 1 ≤ G.maxDegree) :
    1 ≤ #G.edgeFinset := by
  cases isEmpty_or_nonempty V with
  | inl => simp [SimpleGraph.maxDegree_of_subsingleton] at hmax
  | inr =>
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hv_le : G.degree v ≤ ∑ u : V, G.degree u :=
      Finset.single_le_sum (f := fun u : V ↦ G.degree u) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ v)
    omega

private lemma exists_heavy_slice {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : 1 ≤ G.maxDegree) :
    ∃ m : ℕ, 1 ≤ (G.maxDegree : ℝ) * peelTheta ^ m ∧
      (1 / 2 : ℝ) ^ (m + 1) * (#G.edgeFinset : ℝ) ≤ (#(sliceGraph G m).edgeFinset : ℝ) := by
  classical
  have hex : ∃ n : ℕ, (G.maxDegree : ℝ) * peelTheta ^ n < 1 := by
    refine ⟨G.maxDegree, ?_⟩
    have hpow : peelTheta ^ G.maxDegree ≤ (1 / 2 : ℝ) ^ G.maxDegree :=
      pow_le_pow_left₀ peelTheta_pos.le peelTheta_lt_half.le _
    have hlt : (G.maxDegree : ℝ) < (2 : ℝ) ^ G.maxDegree := by
      exact_mod_cast Nat.lt_two_pow_self (n := G.maxDegree)
    calc
      (G.maxDegree : ℝ) * peelTheta ^ G.maxDegree
        ≤ (G.maxDegree : ℝ) * (1 / 2 : ℝ) ^ G.maxDegree :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = (G.maxDegree : ℝ) / (2 : ℝ) ^ G.maxDegree := by
          rw [one_div, inv_pow, div_eq_mul_inv]
      _ < 1 := (div_lt_one (by positivity)).mpr hlt
  let T : ℕ := Nat.find hex
  have hT_lt : (G.maxDegree : ℝ) * peelTheta ^ T < 1 := Nat.find_spec hex
  have hT_min : ∀ m < T, 1 ≤ (G.maxDegree : ℝ) * peelTheta ^ m :=
    fun m hm ↦ not_lt.mp (Nat.find_min hex hm)
  have hT_pos : 1 ≤ T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    rw [hT0, pow_zero, mul_one] at hT_lt
    have h1 : (1 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hmax
    linarith
  have hrem_zero : #(remGraph G T).edgeFinset = 0 := by
    have hdeg0 : ∀ v : V, (remGraph G T).degree v = 0 := fun v ↦ by
      have h1 : ((remGraph G T).degree v : ℝ) < 1 :=
        (remGraph_degree_le G T v).trans_lt (by rw [mul_comm]; exact hT_lt)
      have h2 : (remGraph G T).degree v < 1 := by exact_mod_cast h1
      omega
    have hsum := (remGraph G T).sum_degrees_eq_twice_card_edges
    simp only [hdeg0, Finset.sum_const_zero] at hsum
    omega
  have hsum_eq : ∑ m ∈ Finset.range T, (#(sliceGraph G m).edgeFinset : ℝ) =
      (#G.edgeFinset : ℝ) := by
    have hnat := card_edgeFinset_peeling_eq G T
    rw [hrem_zero, zero_add] at hnat
    exact_mod_cast hnat
  have hG_pos : (0 : ℝ) < (#G.edgeFinset : ℝ) := by
    exact_mod_cast card_edgeFinset_pos_of_maxDegree_pos G hmax
  by_contra hno
  push Not at hno
  have hstrict : ∀ m ∈ Finset.range T,
      (#(sliceGraph G m).edgeFinset : ℝ) < (1 / 2 : ℝ) ^ (m + 1) * (#G.edgeFinset : ℝ) :=
    fun m hm ↦ hno m (hT_min m (Finset.mem_range.mp hm))
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hstrict
  rw [hsum_eq, ← Finset.sum_mul, sum_half_pow_succ] at hlt
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ T := by positivity
  nlinarith

end DegreePeeling

/-! ### 3. Induced Subgraph Lifting and Support Restriction -/

section InducedLift

private def liftSubgraph {V : Type*} (S : Finset V) (H_sub : SimpleGraph (S : Set V)) :
    SimpleGraph V where
  Adj u v := ∃ (hu : u ∈ (S : Set V)) (hv : v ∈ (S : Set V)), H_sub.Adj ⟨u, hu⟩ ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun v ⟨hv, _, h⟩ ↦ H_sub.loopless.irrefl ⟨v, hv⟩ h⟩

private lemma liftSubgraph_adj {V : Type*} (S : Finset V) (H_sub : SimpleGraph (S : Set V))
    (u v : V) :
    (liftSubgraph S H_sub).Adj u v ↔
      ∃ (hu : u ∈ (S : Set V)) (hv : v ∈ (S : Set V)), H_sub.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
  Iff.rfl

private instance instDecidableRelLiftSubgraphAdj {V : Type*} [DecidableEq V]
    (S : Finset V) (H_sub : SimpleGraph (S : Set V)) [DecidableRel H_sub.Adj] :
    DecidableRel (liftSubgraph S H_sub).Adj := fun u v ↦
  if hu : u ∈ S then
    if hv : v ∈ S then
      decidable_of_iff (H_sub.Adj ⟨u, hu⟩ ⟨v, hv⟩)
        ⟨fun h ↦ ⟨hu, hv, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    else isFalse fun ⟨_, hv', _⟩ ↦ hv hv'
  else isFalse fun ⟨hu', _, _⟩ ↦ hu hu'

private lemma liftSubgraph_le {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {H_sub : SimpleGraph (S : Set V)} (hle : H_sub ≤ G.induce (S : Set V)) :
    liftSubgraph S H_sub ≤ G := fun _ _ ⟨_, _, h⟩ ↦ hle h

private lemma card_edgeFinset_liftSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (H_sub : SimpleGraph (S : Set V)) [DecidableRel H_sub.Adj] :
    #(liftSubgraph S H_sub).edgeFinset = #H_sub.edgeFinset := by
  have hsupp : (liftSubgraph S H_sub).support ⊆ (S : Set V) := by
    intro u hu
    obtain ⟨_, huS, _, _⟩ := (SimpleGraph.mem_support _).mp hu
    exact huS
  let e : (liftSubgraph S H_sub).induce (S : Set V) ≃g H_sub :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ ⟨fun h ↦ ⟨u.prop, v.prop, h⟩, fun ⟨_, _, h⟩ ↦ h⟩ }
  rw [← SimpleGraph.card_edgeFinset_induce_of_support_subset hsupp]
  convert e.card_edgeFinset_eq

private lemma card_edgeFinset_induce_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hsupp : G.support ⊆ (S : Set V)) :
    #(G.induce (S : Set V)).edgeFinset = #G.edgeFinset := by
  classical
  convert SimpleGraph.card_edgeFinset_induce_of_support_subset hsupp

private lemma not_pathGraph_isContained_liftSubgraph {V : Type*} {S : Finset V}
    {H_sub : SimpleGraph (S : Set V)} {k : ℕ} (hk : 2 ≤ k) (hfree : ¬ (pathGraph k ⊑ H_sub)) :
    ¬ (pathGraph k ⊑ liftSubgraph S H_sub) := by
  rintro ⟨f⟩
  have hfS : ∀ i : Fin k, f i ∈ (S : Set V) := fun i ↦ by
    have hex : ∃ j : Fin k, (pathGraph k).Adj i j := by
      by_cases hi : i.val + 1 < k
      · exact ⟨⟨i.val + 1, hi⟩, pathGraph_adj.mpr (Or.inl rfl)⟩
      · exact ⟨⟨i.val - 1, by omega⟩, pathGraph_adj.mpr (Or.inr (by dsimp; omega))⟩
    obtain ⟨j, hij⟩ := hex
    obtain ⟨hiS, _, _⟩ := f.toHom.map_adj hij
    exact hiS
  let fHom : pathGraph k →g H_sub :=
    { toFun := fun i ↦ ⟨f i, hfS i⟩
      map_rel' := fun {_ _} hij ↦ by obtain ⟨_, _, hadj⟩ := f.toHom.map_adj hij; exact hadj }
  exact hfree ⟨⟨fHom, fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩⟩

private lemma degree_induce_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v ≤ G.degree v.val := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
  intro w hw
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hw

private lemma exists_subgraph_of_bipartite_large.{u} {V : Type u} [Fintype V]
    (G_bip : SimpleGraph V) [DecidableRel G_bip.Adj] (A : Finset V)
    (hbip : ∀ u v, G_bip.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A))
    {r k : ℕ} (hk2 : 2 ≤ k)
    (hbig_rk : ∀ {W : Type u} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
      (X Y : Finset W), Disjoint X Y → X ∪ Y = Finset.univ →
      (∀ u v, F.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y)) → (∀ v : W, 0 < F.degree v) →
      (#F.edgeFinset : ℝ) ≤ (r : ℝ) ^ 2 * Real.log r * k → 1 ≤ (10 * X.card) / k →
      ∃ (H : SimpleGraph W) (_ : DecidableRel H.Adj), H ≤ F ∧ ¬ (SimpleGraph.pathGraph k ⊑ H) ∧
        (2 * (#F.edgeFinset : ℝ) / 3) *
          ballsBinsApprox ((10 * X.card) / k) (Y.sup fun v ↦ F.degree v) ≤ (#H.edgeFinset : ℝ))
    (hG_edges : (#G_bip.edgeFinset : ℝ) ≤ (r : ℝ) ^ 2 * Real.log r * k)
    (hA'_large : k ≤ 10 * (A.filter fun v ↦ 0 < G_bip.degree v).card) :
    let A' := A.filter fun v ↦ 0 < G_bip.degree v
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (Δ : ℕ),
      H ≤ G_bip ∧ ¬ (SimpleGraph.pathGraph k ⊑ H) ∧ 1 ≤ Δ ∧ (∃ v : V, Δ ≤ G_bip.degree v) ∧
        (2 * (#G_bip.edgeFinset : ℝ) / 3) * ballsBinsApprox ((10 * A'.card) / k) Δ ≤
          (#H.edgeFinset : ℝ) := by
  let _ : DecidableEq V := Classical.decEq V
  dsimp only
  let A' : Finset V := A.filter fun v ↦ 0 < G_bip.degree v
  have hA'_ge : k ≤ 10 * A'.card := hA'_large
  let B' : Finset V := (Finset.univ \ A).filter fun v ↦ 0 < G_bip.degree v
  let S' : Finset V := A' ∪ B'
  let G_sub : SimpleGraph (S' : Set V) := G_bip.induce (S' : Set V)
  let A_sub : Finset (S' : Set V) := Finset.univ.filter fun v : (S' : Set V) ↦ v.val ∈ A'
  let B_sub : Finset (S' : Set V) := Finset.univ.filter fun v : (S' : Set V) ↦ v.val ∈ B'
  have hdisj_AB' : Disjoint A' B' :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) disjoint_sdiff_self_right
  have hdisj_sub : Disjoint A_sub B_sub := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact Finset.disjoint_left.mp hdisj_AB'
      (Finset.mem_filter.mp hvA).2 (Finset.mem_filter.mp hvB).2
  have huniv_sub : A_sub ∪ B_sub = Finset.univ := by
    ext v
    simp only [A_sub, B_sub, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact Finset.mem_union.mp v.prop
  have hadj_deg_pos : ∀ u v : V, G_bip.Adj u v → 0 < G_bip.degree u := fun u v h ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨v, (G_bip.mem_neighborFinset u v).mpr h⟩
  have hbip_sub : ∀ u v : (S' : Set V),
      G_sub.Adj u v → (u ∈ A_sub ∧ v ∈ B_sub) ∨ (v ∈ A_sub ∧ u ∈ B_sub) := fun u v hadj ↦ by
    have hu_deg := hadj_deg_pos u.val v.val hadj
    have hv_deg := hadj_deg_pos v.val u.val hadj.symm
    rcases hbip u.val v.val hadj with ⟨huA, hvA⟩ | ⟨hvA, huA⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, Finset.mem_filter.mpr ⟨huA, hu_deg⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩, hv_deg⟩⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.mem_filter.mpr ⟨hvA, hv_deg⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ u,
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huA⟩, hu_deg⟩⟩⟩
  have hmem_S' : ∀ w : V, 0 < G_bip.degree w → w ∈ S' := fun w hw ↦ by
    by_cases hwA : w ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwA, hw⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwA⟩, hw⟩)
  have hdeg_pos_sub : ∀ v : (S' : Set V), 0 < G_sub.degree v := fun v ↦ by
    have hv_deg : 0 < G_bip.degree v.val := by
      rcases Finset.mem_union.mp v.prop with hvA | hvB
      · exact (Finset.mem_filter.mp hvA).2
      · exact (Finset.mem_filter.mp hvB).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hv_deg
    obtain ⟨w, hw⟩ := hv_deg
    have hvw : G_bip.Adj v.val w := (G_bip.mem_neighborFinset v.val w).mp hw
    have hwS' : w ∈ (S' : Set V) := hmem_S' w (hadj_deg_pos w v.val hvw.symm)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨⟨w, hwS'⟩, (G_sub.mem_neighborFinset v ⟨w, hwS'⟩).mpr hvw⟩
  have hG_sub_edges_eq : #G_sub.edgeFinset = #G_bip.edgeFinset := by
    have hsupp : G_bip.support ⊆ (S' : Set V) := fun u ⟨w, huw⟩ ↦ hmem_S' u (hadj_deg_pos u w huw)
    exact card_edgeFinset_induce_eq G_bip S' hsupp
  have hA_sub_card : A_sub.card = A'.card := by
    refine Finset.card_bij (fun v _ ↦ v.val) (fun _ hv ↦ (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun a ha ↦
        ⟨⟨a, Finset.mem_union_left _ ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hq'1 : 1 ≤ (10 * A_sub.card) / k := by
    rw [hA_sub_card, Nat.le_div_iff_mul_le (by omega : 0 < k)]; omega
  have hG_sub_edges_le : (#G_sub.edgeFinset : ℝ) ≤ (r : ℝ) ^ 2 * Real.log r * k := by
    rw [hG_sub_edges_eq]; exact hG_edges
  obtain ⟨H_sub, _, hHsub_le, hHsub_free, hHsub_edges⟩ :=
    hbig_rk G_sub A_sub B_sub hdisj_sub huniv_sub hbip_sub hdeg_pos_sub hG_sub_edges_le hq'1
  set Δ_sub : ℕ := B_sub.sup fun v ↦ G_sub.degree v
  have hΔ_ge1 : 1 ≤ Δ_sub := by
    have hA_ne : A_sub.Nonempty := by rw [← Finset.card_pos, hA_sub_card]; omega
    obtain ⟨a, haA⟩ := hA_ne
    have hnb_ne : (G_sub.neighborFinset a).Nonempty := by
      rw [← Finset.card_pos, G_sub.card_neighborFinset_eq_degree]; exact hdeg_pos_sub a
    obtain ⟨b, hb⟩ := hnb_ne
    have hab : G_sub.Adj a b := (G_sub.mem_neighborFinset a b).mp hb
    have hbB : b ∈ B_sub := by
      rcases hbip_sub a b hab with ⟨_, hbB⟩ | ⟨_, haB⟩
      · exact hbB
      · exact absurd haB (Finset.disjoint_left.mp hdisj_sub haA)
    exact (hdeg_pos_sub b).trans_le (Finset.le_sup (f := fun v ↦ G_sub.degree v) hbB)
  have hΔ_ex : ∃ v : V, Δ_sub ≤ G_bip.degree v := by
    have hB_ne : B_sub.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp only [Δ_sub, hempty, Finset.sup_empty, bot_eq_zero] at hΔ_ge1
      omega
    obtain ⟨b, _, hb_eq⟩ := Finset.exists_mem_eq_sup B_sub hB_ne (fun v ↦ G_sub.degree v)
    refine ⟨b.val, ?_⟩
    rw [show Δ_sub = G_sub.degree b from hb_eq]
    exact degree_induce_le G_bip S' b
  refine ⟨liftSubgraph S' H_sub, inferInstance, Δ_sub, liftSubgraph_le hHsub_le,
    not_pathGraph_isContained_liftSubgraph hk2 hHsub_free, hΔ_ge1, hΔ_ex, ?_⟩
  rw [card_edgeFinset_liftSubgraph, ← hG_sub_edges_eq, ← hA_sub_card]
  exact hHsub_edges

end InducedLift

/-! ### 4. Key Subgraph Lemma (`lem:main`) -/

section MainLemma

private lemma lemma_main_core :
    ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ < 1 ∧ ∃ R₀ : ℕ, 2 ≤ R₀ ∧
      ∀ r : ℕ, R₀ ≤ r → ∀ k : ℕ, 200 * Real.log r ≤ (k : ℝ) →
        ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
          {β : ℝ}, 0 < β → β ≤ β₀ →
          (G.maxDegree : ℝ) = β * r * Real.log r →
          (#G.edgeFinset : ℝ) ≤ (r : ℝ) ^ 2 * Real.log r * k →
          ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
            H ≤ G ∧ ¬ (SimpleGraph.pathGraph k ⊑ H) ∧
              10 * (#G.edgeFinset : ℝ) / (β ^ ((9 : ℝ) / 10) * r) ≤ (#H.edgeFinset : ℝ) := by
  obtain ⟨lam₀, hlam₀_pos, hlam₀_lt, hlam⟩ := fact_lambda_balls_unified_25
  obtain ⟨R₁, hR₁, hbig⟩ := lemma_bipartite_finding
  refine ⟨lam₀ / 2, by linarith, by linarith, max R₁ (2 ^ 200),
    hR₁.trans (le_max_left _ _), ?_⟩
  intro r hr k hk V _ _ G _ β hβ_pos hβ_le hmax_eq hG_edges
  have hr1 : R₁ ≤ r := (le_max_left _ _).trans hr
  have hr200 : 2 ^ 200 ≤ r := (le_max_right _ _).trans hr
  have hr2 : 2 ≤ r := le_trans (by decide : 2 ≤ 2 ^ 200) hr200
  have hr_pos : (0 : ℝ) < r := by positivity
  have hlog1 : 1 ≤ Real.log r := one_le_log_of_two_pow_200 hr200
  have hlog_pos : 0 < Real.log r := by linarith
  have hk200 : 200 ≤ k := by exact_mod_cast (show (200 : ℝ) ≤ (k : ℝ) by linarith)
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hGmax_ge1 : 1 ≤ G.maxDegree := by
    have h0 : 0 < G.maxDegree := by exact_mod_cast (show 0 < (G.maxDegree : ℝ) by
      rw [hmax_eq]; positivity)
    omega
  obtain ⟨m, hm_ge1, hm_edges⟩ := exists_heavy_slice G hGmax_ge1
  let E : SimpleGraph V := sliceGraph G m
  let V' : Finset V := sliceVerts G m
  let U : Finset V := Finset.univ \ V'
  obtain ⟨A, _, hAcard, hAbip⟩ := exists_crossGraph_card_ge_half E V' U
    disjoint_sdiff_self_right (Finset.union_sdiff_of_subset (Finset.subset_univ V'))
    (sliceGraph_isIndepSet G m)
  let G_bip : SimpleGraph V := crossGraph E A (Finset.univ \ A)
  let A' : Finset V := A.filter fun v ↦ 0 < G_bip.degree v
  have hG_bip_le_E : G_bip ≤ E := crossGraph_le E A _
  have hG_bip_le : G_bip ≤ G := hG_bip_le_E.trans (sliceGraph_le G m)
  have hG_bip_edges_lo :
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m * (#G.edgeFinset : ℝ) ≤ (#G_bip.edgeFinset : ℝ) := by
    calc
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m * (#G.edgeFinset : ℝ)
        = ((1 / 2 : ℝ) ^ (m + 1) * (#G.edgeFinset : ℝ)) / 2 := by rw [pow_succ]; ring
      _ ≤ (#E.edgeFinset : ℝ) / 2 := div_le_div_of_nonneg_right hm_edges (by norm_num)
      _ ≤ (#G_bip.edgeFinset : ℝ) := hAbip
  have hbip_G : ∀ u v, G_bip.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := fun u v hadj ↦ by
    rcases ((crossGraph_adj E A _ u v).mp hadj).2 with ⟨huA, hv⟩ | ⟨hvA, hu⟩
    · exact Or.inl ⟨huA, (Finset.mem_sdiff.mp hv).2⟩
    · exact Or.inr ⟨hvA, (Finset.mem_sdiff.mp hu).2⟩
  by_cases hA'_small : 10 * A'.card < k
  · have hA'_cov : ∀ u v, G_bip.Adj u v → u ∈ A' ∨ v ∈ A' := fun u v hadj ↦ by
      have hu_deg : 0 < G_bip.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
        exact ⟨v, (G_bip.mem_neighborFinset u v).mpr hadj⟩
      have hv_deg : 0 < G_bip.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
        exact ⟨u, (G_bip.mem_neighborFinset v u).mpr hadj.symm⟩
      rcases hbip_G u v hadj with ⟨huA, _⟩ | ⟨hvA, _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨huA, hu_deg⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hvA, hv_deg⟩)
    have hcoef_le := small_part_coef_le hr200 hβ_pos (hmax_eq ▸ hm_ge1)
    refine ⟨G_bip, inferInstance, hG_bip_le,
      not_pathGraph_isContained_of_edgeCover_card_lt hA'_cov (by omega), ?_⟩
    calc
      10 * (#G.edgeFinset : ℝ) / (β ^ ((9 : ℝ) / 10) * r)
        = (10 / (β ^ ((9 : ℝ) / 10) * r)) * (#G.edgeFinset : ℝ) := by ring
      _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m * (#G.edgeFinset : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef_le (Nat.cast_nonneg _)
      _ ≤ (#G_bip.edgeFinset : ℝ) := hG_bip_edges_lo
  · push Not at hA'_small
    have hG_bip_edges_le : (#G_bip.edgeFinset : ℝ) ≤ (r : ℝ) ^ 2 * Real.log r * k :=
      (Nat.cast_le.mpr (Finset.card_le_card (edgeFinset_mono hG_bip_le))).trans hG_edges
    obtain ⟨H, hdecH, Δ, hH_le, hH_free, hΔ_ge1, ⟨v₀, hv₀⟩, hH_edges⟩ :=
      exists_subgraph_of_bipartite_large G_bip A hbip_G hk2 (hbig r hr1 k hk)
        hG_bip_edges_le hA'_small
    set q' : ℕ := (10 * A'.card) / k
    have hq'1 : 1 ≤ q' := by
      dsimp [q']; rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]; omega
    set lam_m : ℝ := peelTheta ^ m * β
    have hlam_m_pos : 0 < lam_m := mul_pos (pow_pos peelTheta_pos m) hβ_pos
    have hlam_m_le_β : lam_m ≤ β := by
      have hpow1 : peelTheta ^ m ≤ 1 := pow_le_one₀ peelTheta_pos.le peelTheta_lt_one.le
      dsimp [lam_m]; nlinarith
    have hΔ_le_real : (Δ : ℝ) ≤ lam_m * r * Real.log r := by
      have h1 : (Δ : ℝ) ≤ (E.degree v₀ : ℝ) :=
        Nat.cast_le.mpr (hv₀.trans (degree_le_of_le hG_bip_le_E))
      have h2 : (E.degree v₀ : ℝ) ≤ peelTheta ^ m * (G.maxDegree : ℝ) :=
        sliceGraph_degree_le G m v₀
      rw [hmax_eq] at h2
      dsimp [lam_m]
      linarith
    set lam' : ℝ := (Δ : ℝ) / ((r : ℝ) * Real.log r)
    have hlam'_pos : 0 < lam' := by
      have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ_ge1
      dsimp [lam']; positivity
    have hlam'_le : lam' ≤ lam_m := by
      dsimp [lam']; rw [div_le_iff₀ (mul_pos hr_pos hlog_pos)]; linarith
    have hlam'_lt : lam' < lam₀ := by linarith
    have hΔ_eq_lam : (Δ : ℝ) = lam' * r * Real.log r := by
      dsimp [lam']; field_simp [hr_pos.ne', hlog_pos.ne']
    have hq'_le : (q' : ℝ) ≤ 25 * (r : ℝ) / lam' := by
      have hq'k_nat : q' * k ≤ 5 * V'.card + 5 := by
        have h1 : q' * k ≤ 10 * A'.card := Nat.div_mul_le_self _ k
        have h2 : A'.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      have hq'k_r : (q' : ℝ) * k ≤ 5 * (V'.card : ℝ) + 5 := by exact_mod_cast hq'k_nat
      have hV'_bound : (V'.card : ℝ) ≤ 2 * (r : ℝ) * k / (peelTheta ^ (m + 1) * β) := by
        have h1 := card_sliceVerts_mul_le G m
        have h2 : (#E.edgeFinset : ℝ) ≤ (#G.edgeFinset : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (edgeFinset_mono (sliceGraph_le G m)))
        rw [hmax_eq] at h1
        rw [le_div_iff₀ (mul_pos (pow_pos peelTheta_pos (m + 1)) hβ_pos)]
        have hmul : ((V'.card : ℝ) * (peelTheta ^ (m + 1) * β)) * (r * Real.log r) ≤
            (2 * (r : ℝ) * k) * (r * Real.log r) := by linarith
        exact le_of_mul_le_mul_right hmul (mul_pos hr_pos hlog_pos)
      have h5V' : 5 * (V'.card : ℝ) ≤ 22 * ((r : ℝ) / lam_m) * k := by
        have hsplit : 5 * (2 * (r : ℝ) * k / (peelTheta ^ (m + 1) * β)) =
            (10 / peelTheta) * ((r : ℝ) / lam_m) * k := by
          dsimp [lam_m]; rw [pow_succ]
          field_simp [peelTheta_pos.ne', (pow_pos peelTheta_pos m).ne', hβ_pos.ne']; ring
        have h1 := ten_div_peelTheta_le
        have hnn : 0 ≤ ((r : ℝ) / lam_m) * k := by positivity
        nlinarith
      have h5_le : (5 : ℝ) ≤ 3 * ((r : ℝ) / lam_m) * k := by
        have hr_div_ge1 : 1 ≤ (r : ℝ) / lam_m := by
          rw [one_le_div hlam_m_pos]
          have hr2_r : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr2
          linarith
        have hk200_r : (200 : ℝ) ≤ k := Nat.cast_le.mpr hk200
        nlinarith
      have hq'k_le : (q' : ℝ) * k ≤ (25 * (r : ℝ) / lam_m) * k := by
        have : 22 * ((r : ℝ) / lam_m) * k + 3 * ((r : ℝ) / lam_m) * k =
            (25 * (r : ℝ) / lam_m) * k := by ring
        linarith
      exact (le_of_mul_le_mul_right hq'k_le hk_pos).trans
        (div_le_div_of_nonneg_left (by positivity) hlam'_pos hlam'_le)
    have hW_lb : 120 / (lam_m ^ ((9 : ℝ) / 10) * r) ≤ ballsBinsApprox q' Δ := by
      have h1 := hlam hr2 hlam'_pos hlam'_lt hΔ_ge1 hΔ_eq_lam hq'1 hq'_le
      have hpow_le : lam' ^ ((9 : ℝ) / 10) ≤ lam_m ^ ((9 : ℝ) / 10) :=
        Real.rpow_le_rpow hlam'_pos.le hlam'_le (by norm_num)
      exact (div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (Real.rpow_pos_of_pos hlam'_pos _) hr_pos)
        (mul_le_mul_of_nonneg_right hpow_le hr_pos.le)).trans h1
    refine ⟨H, hdecH, hH_le.trans hG_bip_le, hH_free, ?_⟩
    have hW_eq : lam_m ^ ((9 : ℝ) / 10) = (1 / 2 : ℝ) ^ m * β ^ ((9 : ℝ) / 10) :=
      peelTheta_pow_mul_rpow m hβ_pos
    have hhalf_ne : ((1 / 2 : ℝ) ^ m) ≠ 0 := (pow_pos (by norm_num) m).ne'
    have halg : (2 * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m * (#G.edgeFinset : ℝ)) / 3) *
        (120 / (((1 / 2 : ℝ) ^ m * β ^ ((9 : ℝ) / 10)) * r)) =
        20 * (#G.edgeFinset : ℝ) / (β ^ ((9 : ℝ) / 10) * r) := by
      rw [div_mul_div_comm]
      have hnum : 2 * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m * (#G.edgeFinset : ℝ)) * 120 =
          (20 * (#G.edgeFinset : ℝ)) * (3 * (1 / 2 : ℝ) ^ m) := by ring
      have hden : 3 * ((1 / 2 : ℝ) ^ m * β ^ ((9 : ℝ) / 10) * (r : ℝ)) =
          (β ^ ((9 : ℝ) / 10) * (r : ℝ)) * (3 * (1 / 2 : ℝ) ^ m) := by ring
      rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero (by norm_num) hhalf_ne)]
    calc
      10 * (#G.edgeFinset : ℝ) / (β ^ ((9 : ℝ) / 10) * r)
        ≤ 20 * (#G.edgeFinset : ℝ) / (β ^ ((9 : ℝ) / 10) * r) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          linarith [show (0 : ℝ) ≤ (#G.edgeFinset : ℝ) from Nat.cast_nonneg _]
      _ = (2 * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m * (#G.edgeFinset : ℝ)) / 3) *
            (120 / (lam_m ^ ((9 : ℝ) / 10) * r)) := by rw [hW_eq, halg]
      _ ≤ (2 * (#G_bip.edgeFinset : ℝ) / 3) * ballsBinsApprox q' Δ :=
          mul_le_mul (by linarith) hW_lb
            (div_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hlam_m_pos.le _) hr_pos.le))
            (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num))
      _ ≤ (#H.edgeFinset : ℝ) := hH_edges

-- Source correspondence: `lem:main` (`main.tex:443-448`)
/-- Key subgraph lemma (`lem:main`, `main.tex:443-448`): there exists `β₀ ∈ (0, 1]` such that for
all sufficiently large `r` and `k ≥ 200 log r`, every graph `G` with `Δ(G) = β r log r`
(`0 < β ≤ β₀`) and `e(G) ≤ r^2 (log r) k` contains a `P_k`-free subgraph `H ≤ G` with
`e(H) ≥ 10 e(G) / (β^(9/10) r)`. -/
theorem lemma_main :
    ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ 1 ∧ ∃ R₀ : ℕ, 2 ≤ R₀ ∧
      ∀ r : ℕ, R₀ ≤ r → ∀ k : ℕ, 200 * Real.log r ≤ (k : ℝ) →
        ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
          {β : ℝ}, 0 < β → β ≤ β₀ →
          (G.maxDegree : ℝ) = β * r * Real.log r →
          (#G.edgeFinset : ℝ) ≤ (r : ℝ) ^ 2 * Real.log r * k →
          ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
            H ≤ G ∧ ¬ (SimpleGraph.pathGraph k ⊑ H) ∧
              10 * (#G.edgeFinset : ℝ) / (β ^ ((9 : ℝ) / 10) * r) ≤ (#H.edgeFinset : ℝ) := by
  obtain ⟨β₀, hβ₀_pos, hβ₀_lt, hrest⟩ := lemma_main_core
  exact ⟨β₀, hβ₀_pos, hβ₀_lt.le, hrest⟩

/-- Upper-degree-bounded form of `lem:main` with `0 < β₀ < 1` and `Δ(G) ≤ β r log r`. -/
theorem lemma_main_le :
    ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ < 1 ∧ ∃ R₀ : ℕ, 2 ≤ R₀ ∧
      ∀ r : ℕ, R₀ ≤ r → ∀ k : ℕ, 200 * Real.log r ≤ (k : ℝ) →
        ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
          {β : ℝ}, 0 < β → β ≤ β₀ →
          (G.maxDegree : ℝ) ≤ β * r * Real.log r →
          (#G.edgeFinset : ℝ) ≤ (r : ℝ) ^ 2 * Real.log r * k →
          ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
            H ≤ G ∧ ¬ (SimpleGraph.pathGraph k ⊑ H) ∧
              10 * (#G.edgeFinset : ℝ) / (β ^ ((9 : ℝ) / 10) * r) ≤ (#H.edgeFinset : ℝ) := by
  obtain ⟨β₀, hβ₀_pos, hβ₀_lt, R₀, hR₀, hcore⟩ := lemma_main_core
  refine ⟨β₀, hβ₀_pos, hβ₀_lt, max R₀ (2 ^ 200), hR₀.trans (le_max_left _ _), ?_⟩
  intro r hr k hk V _ _ G _ β hβ_pos hβ_le hmax_le hG_edges
  have hr0 : R₀ ≤ r := (le_max_left _ _).trans hr
  have hr200 : 2 ^ 200 ≤ r := (le_max_right _ _).trans hr
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast le_trans (by decide : 1 ≤ 2 ^ 200) hr200
  have hlog1 : 1 ≤ Real.log r := one_le_log_of_two_pow_200 hr200
  have hlog_pos : 0 < Real.log r := by linarith
  have hk2 : 2 ≤ k := by
    have hk200 : 200 ≤ k := by exact_mod_cast (show (200 : ℝ) ≤ (k : ℝ) by linarith)
    omega
  by_cases hdeg0 : G.maxDegree = 0
  · have hG0 : #G.edgeFinset = 0 := by
      have hdeg_all : ∀ v : V, G.degree v = 0 := fun v ↦
        Nat.eq_zero_of_le_zero (hdeg0 ▸ G.degree_le_maxDegree v)
      have hsum := G.sum_degrees_eq_twice_card_edges
      simp only [hdeg_all, Finset.sum_const_zero] at hsum
      omega
    refine ⟨⊥, inferInstance, bot_le, not_pathGraph_isContained_bot hk2, ?_⟩
    simp [hG0]
  · have hmax_pos : (0 : ℝ) < G.maxDegree := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg0)
    set β' : ℝ := (G.maxDegree : ℝ) / ((r : ℝ) * Real.log r)
    have hβ'_pos : 0 < β' := by dsimp [β']; positivity
    have hβ'_le : β' ≤ β := by
      dsimp [β']; rw [div_le_iff₀ (mul_pos hr_pos hlog_pos)]; linarith
    have hmax_eq : (G.maxDegree : ℝ) = β' * r * Real.log r := by
      dsimp [β']; field_simp [hr_pos.ne', hlog_pos.ne']
    obtain ⟨H, hdecH, hHG, hHfree, hH_edges⟩ :=
      hcore r hr0 k hk G hβ'_pos (hβ'_le.trans hβ_le) hmax_eq hG_edges
    refine ⟨H, hdecH, hHG, hHfree, ?_⟩
    have hβ_pow : β' ^ ((9 : ℝ) / 10) ≤ β ^ ((9 : ℝ) / 10) :=
      Real.rpow_le_rpow hβ'_pos.le hβ'_le (by norm_num)
    exact (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_pos (Real.rpow_pos_of_pos hβ'_pos _) hr_pos)
      (mul_le_mul_of_nonneg_right hβ_pow hr_pos.le)).trans hH_edges

end MainLemma

end

end Papers.arxiv_2511_16656
