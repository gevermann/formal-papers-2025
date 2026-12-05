module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Vaidya, Cheng Chang, "Vulnerability
   Measures and Zagreb Indices of Graphs", arXiv:2505.24707 (v1),
   https://arxiv.org/abs/2505.24707v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MooreDiamTwo
public import PaperLib.Combinatorics.TopologicalIndex.Closeness
public import PaperLib.Combinatorics.TopologicalIndex.WienerPolarity

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.TopologicalIndex.HyperZagreb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zagreb-Index Bounds on Closeness and Generalized Closeness

Formalization (under standard Lean axioms) of the Zagreb-index and radius bounds for Dangalchev's
generalized closeness and closeness vulnerability measures from Section 3 of Sanju Vaidya and
Cheng Chang, *Vulnerability Measures and Zagreb Indices of Graphs*, `arXiv:2505.24707v1`
(`VulnerabilityMeasures.tex`):

1. **First-Zagreb bounds on `{C_3, C_4}`-free graphs**: `tqGenClosenessLower`,
   `tqGenClosenessUpper`, `genCloseness_bounds_of_triangle_quadrangle_free`,
   `closeness_bounds_of_triangle_quadrangle_free`, exact equality for diameter at most `3`
   (`genCloseness_eq_of_triangle_quadrangle_free_of_diam_le_three`,
   `closeness_eq_of_triangle_quadrangle_free_of_diam_le_three`), and the strict-gap / `diam ≤ 3`
   equality characterizations (`genCloseness_eq_tq_bounds_iff_diam_le_three`,
   `closeness_eq_tq_bounds_iff_diam_le_three`).
2. **Radius upper bound on closeness**: `closeness_le_of_triangle_quadrangle_free_radius`,
   complete equality characterization via Moore graphs of diameter `2` or `cycleGraph 6`
   (`closeness_eq_radius_bound_iff`, `closeness_eq_radius_bound_of_moore_or_cycleGraph_six`),
   and concrete evaluations on `cycleGraph 5`, `petersenGraph`, and `cycleGraph 6`.
3. **First- and second-Zagreb bounds on trees and graphs of girth at least `7`**:
   `zagrebGenClosenessLower`, `zagrebGenClosenessUpper`,
   `genCloseness_bounds_of_isTree_or_girth_ge_seven`,
   `closeness_bounds_of_isTree_or_girth_ge_seven`, exact equality for diameter at most `4`
   (`genCloseness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four`,
   `closeness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four`), `diam ≤ 4` equality
   characterizations, and concrete benchmarks on `pathGraph 5`, `cycleGraph 7`, `cycleGraph 8`,
   and `cycleGraph 10`.

## Main declarations

- `Papers.arxiv_2505_24707.tqGenClosenessLower`,
  `Papers.arxiv_2505_24707.tqGenClosenessUpper`
- `Papers.arxiv_2505_24707.genCloseness_bounds_of_triangle_quadrangle_free`,
  `Papers.arxiv_2505_24707.closeness_bounds_of_triangle_quadrangle_free`
- `Papers.arxiv_2505_24707.genCloseness_eq_of_triangle_quadrangle_free_of_diam_le_three`,
  `Papers.arxiv_2505_24707.closeness_eq_of_triangle_quadrangle_free_of_diam_le_three`
- `Papers.arxiv_2505_24707.closeness_le_of_triangle_quadrangle_free_radius`,
  `Papers.arxiv_2505_24707.closeness_eq_radius_bound_iff`,
  `Papers.arxiv_2505_24707.closeness_eq_radius_bound_of_moore_or_cycleGraph_six`
- `Papers.arxiv_2505_24707.zagrebGenClosenessLower`,
  `Papers.arxiv_2505_24707.zagrebGenClosenessUpper`
- `Papers.arxiv_2505_24707.genCloseness_bounds_of_isTree_or_girth_ge_seven`,
  `Papers.arxiv_2505_24707.closeness_bounds_of_isTree_or_girth_ge_seven`
- `Papers.arxiv_2505_24707.genCloseness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four`,
  `Papers.arxiv_2505_24707.closeness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four`

## Source correspondence

Corresponds to `VulnerabilityMeasures.tex` (`arXiv:2505.24707v1`):
- Theorem 3.3 (, lines 314--342): `tqGenClosenessLower`, `tqGenClosenessUpper`,
  `genCloseness_bounds_of_triangle_quadrangle_free`,
  `closeness_bounds_of_triangle_quadrangle_free`,
  `genCloseness_eq_of_triangle_quadrangle_free_of_diam_le_three`,
  `closeness_eq_of_triangle_quadrangle_free_of_diam_le_three`.
- Corollary 3.4 (lines 347--362): `closeness_le_of_triangle_quadrangle_free_radius`,
  `closeness_eq_radius_bound_iff`, `closeness_eq_radius_bound_of_moore_or_cycleGraph_six`.
- Theorem 3.5 (, lines 368--413): `zagrebGenClosenessLower`,
  `zagrebGenClosenessUpper`, `genCloseness_bounds_of_isTree_or_girth_ge_seven`,
  `closeness_bounds_of_isTree_or_girth_ge_seven`,
  `genCloseness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four`,
  `closeness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_24707

open SimpleGraph
open scoped Finset

/-! ### 1. Distance-Pair Tail Decomposition Helpers -/

private lemma sum_Icc_distPairCount_split {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (w : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 G.diam, (G.distPairCount k : ℝ) * w k =
      ∑ k ∈ Finset.Icc 1 m, (G.distPairCount k : ℝ) * w k +
        ∑ k ∈ Finset.Icc (m + 1) G.diam, (G.distPairCount k : ℝ) * w k := by
  rcases le_or_gt m G.diam with hmd | hdm
  · have hunion : Finset.Icc 1 G.diam = Finset.Icc 1 m ∪ Finset.Icc (m + 1) G.diam := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) G.diam) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hunion, Finset.sum_union hdisj]
  · have hempty : Finset.Icc (m + 1) G.diam = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, add_zero]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hdm.le) ?_
    intro k hk hnot
    simp only [Finset.mem_Icc] at hk hnot
    have hgt : G.diam < k := by omega
    rw [hG.distPairCount_eq_zero_of_diam_lt hgt]
    simp

private lemma distPairCount_pos_of_le_diam {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ G.diam) :
    0 < G.distPairCount k := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  let w : V := p.getVert k
  have hplen : p.length = G.diam := hp.trans huv
  have hduw : G.dist u w ≤ k := by
    refine (G.dist_le (p.take k)).trans ?_
    rw [Walk.take_length]
    omega
  have hdwv : G.dist w v ≤ G.diam - k := by
    refine (G.dist_le (p.drop k)).trans ?_
    rw [Walk.drop_length, hplen]
  have htri := hG.dist_triangle (u := u) (v := w) (w := v)
  have heq : G.dist u w = k := by omega
  have huw_ne : u ≠ w := by
    intro h
    rw [← h, dist_self] at heq
    omega
  have hmem : (u, w) ∈ Finset.univ.offDiag.filter (fun q : V × V ↦ G.dist q.1 q.2 = k) := by
    simp [Finset.mem_offDiag, huw_ne, heq]
  have hcard : 0 < #(Finset.univ.offDiag.filter (fun q : V × V ↦ G.dist q.1 q.2 = k)) :=
    Finset.card_pos.mpr ⟨(u, w), hmem⟩
  have htwo := hG.two_mul_distPairCount_eq_card_offDiag hk1
  omega

private lemma sum_Icc_distPairCount_pow_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    α ^ G.diam * ∑ k ∈ Finset.Icc s G.diam, (G.distPairCount k : ℝ) ≤
        ∑ k ∈ Finset.Icc s G.diam, (G.distPairCount k : ℝ) * α ^ k ∧
      ∑ k ∈ Finset.Icc s G.diam, (G.distPairCount k : ℝ) * α ^ k ≤
        α ^ s * ∑ k ∈ Finset.Icc s G.diam, (G.distPairCount k : ℝ) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun k hk ↦ ?_, Finset.sum_le_sum fun k hk ↦ ?_⟩
  · simp only [Finset.mem_Icc] at hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα0.le hα1.le hk.2) (Nat.cast_nonneg _)
  · simp only [Finset.mem_Icc] at hk
    rw [mul_comm (α ^ s)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα0.le hα1.le hk.1) (Nat.cast_nonneg _)

private lemma sum_Icc_distPairCount_pow_eq_of_diam_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {s : ℕ} (hd : G.diam ≤ s) (α : ℝ) :
    ∑ k ∈ Finset.Icc s G.diam, (G.distPairCount k : ℝ) * α ^ k =
        α ^ G.diam * ∑ k ∈ Finset.Icc s G.diam, (G.distPairCount k : ℝ) ∧
      ∑ k ∈ Finset.Icc s G.diam, (G.distPairCount k : ℝ) * α ^ k =
        α ^ s * ∑ k ∈ Finset.Icc s G.diam, (G.distPairCount k : ℝ) := by
  rcases lt_or_eq_of_le hd with hlt | heq
  · have hempty : Finset.Icc s G.diam = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hempty]
  · rw [heq, Finset.Icc_self]
    simp [mul_comm]

private lemma sum_Icc_distPairCount_pow_lt_of_lt_diam {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {s : ℕ} (hs : 1 ≤ s) (hd : s < G.diam)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    α ^ G.diam * ∑ k ∈ Finset.Icc s G.diam, (G.distPairCount k : ℝ) <
        ∑ k ∈ Finset.Icc s G.diam, (G.distPairCount k : ℝ) * α ^ k ∧
      ∑ k ∈ Finset.Icc s G.diam, (G.distPairCount k : ℝ) * α ^ k <
        α ^ s * ∑ k ∈ Finset.Icc s G.diam, (G.distPairCount k : ℝ) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  have hpow_lt : α ^ G.diam < α ^ s := pow_lt_pow_right_of_lt_one₀ hα0 hα1 hd
  refine ⟨Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨s, Finset.mem_Icc.mpr ⟨le_rfl, hd.le⟩, ?_⟩,
    Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨G.diam, Finset.mem_Icc.mpr ⟨hd.le, le_rfl⟩, ?_⟩⟩
  · simp only [Finset.mem_Icc] at hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα0.le hα1.le hk.2) (Nat.cast_nonneg _)
  · rw [mul_comm]
    have hpos : (0 : ℝ) < (G.distPairCount s : ℝ) :=
      Nat.cast_pos.mpr (distPairCount_pos_of_le_diam hG hs hd.le)
    exact mul_lt_mul_of_pos_left hpow_lt hpos
  · simp only [Finset.mem_Icc] at hk
    rw [mul_comm (α ^ s)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα0.le hα1.le hk.1) (Nat.cast_nonneg _)
  · rw [mul_comm (α ^ s)]
    have hpos : (0 : ℝ) < (G.distPairCount G.diam : ℝ) :=
      Nat.cast_pos.mpr (distPairCount_pos_of_le_diam hG (by omega) le_rfl)
    exact mul_lt_mul_of_pos_left hpow_lt hpos

/-! ### 2. First-Zagreb Bounds on Triangle- and Quadrangle-Free Graphs -/

/-- Lower bound expression
$L_\alpha(G) = \alpha^d(n(n - 1) - M_1) + \alpha^2(M_1 - 2m) + 2m\alpha$
for the generalized closeness of a triangle- and quadrangle-free graph `G`. -/
noncomputable def tqGenClosenessLower {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  α ^ G.diam * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex) +
    α ^ 2 * (G.firstZagrebIndex - 2 * (#G.edgeFinset : ℝ)) + 2 * (#G.edgeFinset : ℝ) * α

/-- Unapplied definitional expansion of `tqGenClosenessLower`. -/
theorem tqGenClosenessLower_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    tqGenClosenessLower G = fun α : ℝ ↦
      α ^ G.diam * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex) +
        α ^ 2 * (G.firstZagrebIndex - 2 * (#G.edgeFinset : ℝ)) + 2 * (#G.edgeFinset : ℝ) * α := by
  rfl

@[simp, grind =]
theorem tqGenClosenessLower_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    tqGenClosenessLower G α =
      α ^ G.diam * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex) +
        α ^ 2 * (G.firstZagrebIndex - 2 * (#G.edgeFinset : ℝ)) + 2 * (#G.edgeFinset : ℝ) * α := by
  rfl

/-- Upper bound expression
$U_\alpha(G) = \alpha^3(n(n - 1) - M_1) + \alpha^2(M_1 - 2m) + 2m\alpha$
for the generalized closeness of a triangle- and quadrangle-free graph `G`. -/
noncomputable def tqGenClosenessUpper {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  α ^ 3 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex) +
    α ^ 2 * (G.firstZagrebIndex - 2 * (#G.edgeFinset : ℝ)) + 2 * (#G.edgeFinset : ℝ) * α

/-- Unapplied definitional expansion of `tqGenClosenessUpper`. -/
theorem tqGenClosenessUpper_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    tqGenClosenessUpper G = fun α : ℝ ↦
      α ^ 3 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex) +
        α ^ 2 * (G.firstZagrebIndex - 2 * (#G.edgeFinset : ℝ)) + 2 * (#G.edgeFinset : ℝ) * α := by
  rfl

@[simp, grind =]
theorem tqGenClosenessUpper_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    tqGenClosenessUpper G α =
      α ^ 3 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex) +
        α ^ 2 * (G.firstZagrebIndex - 2 * (#G.edgeFinset : ℝ)) + 2 * (#G.edgeFinset : ℝ) * α := by
  rfl

private lemma sum_Icc_one_two (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 2, f k = f 1 + f 2 := by
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [h12]
  simp

private lemma two_mul_sum_distPairCount_ge_three_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) :
    2 * ∑ k ∈ Finset.Icc 3 G.diam, (G.distPairCount k : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex := by
  have htot := hG.two_mul_sum_distPairCount_eq
  have hsplit := sum_Icc_distPairCount_split hG (fun _ ↦ (1 : ℝ)) 2
  simp only [mul_one] at hsplit
  rw [sum_Icc_one_two] at hsplit
  have hd1 : (G.distPairCount 1 : ℝ) = (#G.edgeFinset : ℝ) :=
    mod_cast G.distPairCount_one_eq_card_edgeFinset
  have hd2 := distPairCount_two_eq_half_firstZagrebIndex_sub_edges htri hquad
  linarith

private lemma genCloseness_eq_tq_head_add_tail {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) (α : ℝ) :
    G.genCloseness α =
      2 * (#G.edgeFinset : ℝ) * α + α ^ 2 * (G.firstZagrebIndex - 2 * (#G.edgeFinset : ℝ)) +
        2 * ∑ k ∈ Finset.Icc 3 G.diam, (G.distPairCount k : ℝ) * α ^ k := by
  classical
  rw [hG.genCloseness_eq_sum_erase,
    hG.sum_erase_dist_eq_two_mul_sum_distPairCount (fun k ↦ α ^ k),
    sum_Icc_distPairCount_split hG (fun k ↦ α ^ k) 2, sum_Icc_one_two]
  have hd1 : (G.distPairCount 1 : ℝ) = (#G.edgeFinset : ℝ) :=
    mod_cast G.distPairCount_one_eq_card_edgeFinset
  have hd2 := distPairCount_two_eq_half_firstZagrebIndex_sub_edges htri hquad
  rw [hd1, hd2]
  ring

/-- For any connected triangle- and quadrangle-free finite simple graph `G` and `0 < α < 1`, the
generalized closeness `G.genCloseness α` lies between `tqGenClosenessLower G α` and
`tqGenClosenessUpper G α`. -/
theorem genCloseness_bounds_of_triangle_quadrangle_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    tqGenClosenessLower G α ≤ G.genCloseness α ∧
      G.genCloseness α ≤ tqGenClosenessUpper G α := by
  have hgc := genCloseness_eq_tq_head_add_tail hG htri hquad α
  have htail := two_mul_sum_distPairCount_ge_three_eq hG htri hquad
  obtain ⟨hlo, hhi⟩ := sum_Icc_distPairCount_pow_bounds G 3 hα0 hα1
  rw [tqGenClosenessLower_apply, tqGenClosenessUpper_apply, hgc, ← htail]
  constructor <;> linarith

/-- For any connected triangle- and quadrangle-free finite simple graph `G`, the closeness
`G.closeness` satisfies
$\frac{n(n - 1) - M_1}{2^d} + \frac{M_1 + 2m}{4} \le C(G) \le \frac{n(n - 1) + M_1 + 4m}{8}$. -/
theorem closeness_bounds_of_triangle_quadrangle_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) :
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex) / (2 : ℝ) ^ G.diam +
        (G.firstZagrebIndex + 2 * (#G.edgeFinset : ℝ)) / 4 ≤ G.closeness ∧
      G.closeness ≤
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex +
          4 * (#G.edgeFinset : ℝ)) / 8 := by
  rw [closeness_eq_genCloseness_half]
  obtain ⟨hlo, hhi⟩ :=
    genCloseness_bounds_of_triangle_quadrangle_free hG htri hquad (α := 1 / 2)
      (by norm_num) (by norm_num)
  rw [tqGenClosenessLower_apply, one_div, inv_pow, ← div_eq_inv_mul] at hlo
  rw [tqGenClosenessUpper_apply] at hhi
  constructor <;> linarith

/-- When `G` is a connected triangle- and quadrangle-free finite simple graph with `G.diam ≤ 3`,
both `tqGenClosenessLower G α` and `tqGenClosenessUpper G α` equal `G.genCloseness α`. -/
theorem genCloseness_eq_of_triangle_quadrangle_free_of_diam_le_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) (hd : G.diam ≤ 3) (α : ℝ) :
    tqGenClosenessLower G α = G.genCloseness α ∧
      G.genCloseness α = tqGenClosenessUpper G α := by
  have hgc := genCloseness_eq_tq_head_add_tail hG htri hquad α
  have htail := two_mul_sum_distPairCount_ge_three_eq hG htri hquad
  obtain ⟨hlo, hhi⟩ := sum_Icc_distPairCount_pow_eq_of_diam_le hd α
  rw [tqGenClosenessLower_apply, tqGenClosenessUpper_apply, hgc, ← htail]
  constructor <;> linarith

/-- When `G` is a connected triangle- and quadrangle-free finite simple graph with `G.diam ≤ 3`,
both first-Zagreb closeness bounds equal `G.closeness`. -/
theorem closeness_eq_of_triangle_quadrangle_free_of_diam_le_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) (hd : G.diam ≤ 3) :
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex) / (2 : ℝ) ^ G.diam +
        (G.firstZagrebIndex + 2 * (#G.edgeFinset : ℝ)) / 4 = G.closeness ∧
      G.closeness =
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex +
          4 * (#G.edgeFinset : ℝ)) / 8 := by
  rw [closeness_eq_genCloseness_half]
  obtain ⟨hlo, hhi⟩ :=
    genCloseness_eq_of_triangle_quadrangle_free_of_diam_le_three hG htri hquad hd (1 / 2)
  rw [tqGenClosenessLower_apply, one_div, inv_pow, ← div_eq_inv_mul] at hlo
  rw [tqGenClosenessUpper_apply] at hhi
  constructor <;> linarith

/-- When `3 < G.diam` and `0 < α < 1`, both `tqGenClosenessLower` and `tqGenClosenessUpper` are
strict bounds on `G.genCloseness α`. -/
theorem genCloseness_strict_bounds_of_triangle_quadrangle_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) (hd : 3 < G.diam) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    tqGenClosenessLower G α < G.genCloseness α ∧
      G.genCloseness α < tqGenClosenessUpper G α := by
  have hgc := genCloseness_eq_tq_head_add_tail hG htri hquad α
  have htail := two_mul_sum_distPairCount_ge_three_eq hG htri hquad
  obtain ⟨hlo, hhi⟩ := sum_Icc_distPairCount_pow_lt_of_lt_diam hG (by omega) hd hα0 hα1
  rw [tqGenClosenessLower_apply, tqGenClosenessUpper_apply, hgc, ← htail]
  constructor <;> linarith

/-- For `0 < α < 1` on a connected triangle- and quadrangle-free graph `G`, each of
`tqGenClosenessLower G α = G.genCloseness α` and `G.genCloseness α = tqGenClosenessUpper G α`
holds if and only if `G.diam ≤ 3`. -/
theorem genCloseness_eq_tq_bounds_iff_diam_le_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (tqGenClosenessLower G α = G.genCloseness α ↔ G.diam ≤ 3) ∧
      (G.genCloseness α = tqGenClosenessUpper G α ↔ G.diam ≤ 3) := by
  refine ⟨⟨fun heq ↦ ?_, fun hd ↦
      (genCloseness_eq_of_triangle_quadrangle_free_of_diam_le_three hG htri hquad hd α).1⟩,
    ⟨fun heq ↦ ?_, fun hd ↦
      (genCloseness_eq_of_triangle_quadrangle_free_of_diam_le_three hG htri hquad hd α).2⟩⟩
  · by_contra! hgt
    exact (genCloseness_strict_bounds_of_triangle_quadrangle_free hG htri hquad hgt hα0 hα1).1.ne
      heq
  · by_contra! hgt
    exact (genCloseness_strict_bounds_of_triangle_quadrangle_free hG htri hquad hgt hα0 hα1).2.ne
      heq

/-- On a connected triangle- and quadrangle-free graph `G`, each first-Zagreb closeness bound
holds with equality if and only if `G.diam ≤ 3`. -/
theorem closeness_eq_tq_bounds_iff_diam_le_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) :
    (((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex) / (2 : ℝ) ^ G.diam +
        (G.firstZagrebIndex + 2 * (#G.edgeFinset : ℝ)) / 4 = G.closeness ↔ G.diam ≤ 3) ∧
      (G.closeness =
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex +
          4 * (#G.edgeFinset : ℝ)) / 8 ↔ G.diam ≤ 3) := by
  obtain ⟨hl, hu⟩ := genCloseness_eq_tq_bounds_iff_diam_le_three hG htri hquad (α := 1 / 2)
    (by norm_num) (by norm_num)
  refine ⟨⟨fun heq ↦ hl.mp ?_,
      fun hd ↦ (closeness_eq_of_triangle_quadrangle_free_of_diam_le_three hG htri hquad hd).1⟩,
    ⟨fun heq ↦ hu.mp ?_,
      fun hd ↦ (closeness_eq_of_triangle_quadrangle_free_of_diam_le_three hG htri hquad hd).2⟩⟩
  · rw [closeness_eq_genCloseness_half] at heq
    rw [tqGenClosenessLower_apply, one_div, inv_pow, ← div_eq_inv_mul]
    linarith
  · rw [closeness_eq_genCloseness_half] at heq
    rw [tqGenClosenessUpper_apply]
    linarith

/-! ### 3. Radius Upper Bound on Closeness and Moore / Hexagon Characterization -/

/-- For any connected triangle- and quadrangle-free finite simple graph `G` with `n` vertices,
`m` edges, and radius `r = G.radius.toNat`, the closeness satisfies
$C(G) \le \frac{n(2n - r) + 4m}{8}$. -/
theorem closeness_le_of_triangle_quadrangle_free_radius {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) :
    G.closeness ≤
      ((Fintype.card V : ℝ) * (2 * (Fintype.card V : ℝ) - (G.radius.toNat : ℝ)) +
        4 * (#G.edgeFinset : ℝ)) / 8 := by
  have hhi := (closeness_bounds_of_triangle_quadrangle_free hG htri hquad).2
  have hyam := hG.firstZagrebIndex_le_card_mul_card_add_one_sub_radius htri hquad
  linarith

private lemma cycleGraph_free_four_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (cycleGraph n).CliqueFree 3 ∧ (cycleGraph 4).Free (cycleGraph n) := by
  have heg : ((5 : ℕ) : ℕ∞) ≤ (cycleGraph n).egirth := by
    rw [egirth_cycleGraph_of_three_le (by omega)]
    exact_mod_cast hn
  refine ⟨cliqueFree_of_lt_egirth (by omega) (lt_of_lt_of_le (by decide) heg),
    le_egirth_iff_forall_free_cycleGraph.mp heg 4 (by omega) (by omega)⟩

/-- For a connected triangle- and quadrangle-free finite simple graph `G`, equality
$C(G) = \frac{n(2n - r) + 4m}{8}$ holds if and only if `G` is a Moore graph of diameter `2` or `G`
is isomorphic to `cycleGraph 6`. -/
theorem closeness_eq_radius_bound_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) :
    G.closeness =
        ((Fintype.card V : ℝ) * (2 * (Fintype.card V : ℝ) - (G.radius.toNat : ℝ)) +
          4 * (#G.edgeFinset : ℝ)) / 8 ↔
      G.IsMooreGraphDiamTwo ∨ Nonempty (G ≃g cycleGraph 6) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · have hhi := (closeness_bounds_of_triangle_quadrangle_free hG htri hquad).2
    have hyam := hG.firstZagrebIndex_le_card_mul_card_add_one_sub_radius htri hquad
    have hyeq : G.firstZagrebIndex =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) + 1 - (G.radius.toNat : ℝ)) := by
      linarith
    exact (hG.firstZagrebIndex_eq_card_mul_card_add_one_sub_radius_iff htri hquad).mp hyeq
  · have hyeq : G.firstZagrebIndex =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) + 1 - (G.radius.toNat : ℝ)) :=
      (hG.firstZagrebIndex_eq_card_mul_card_add_one_sub_radius_iff htri hquad).mpr h
    have hd3 : G.diam ≤ 3 := by
      rcases h with hmoore | hiso
      · have hd2 := hmoore.diam_eq
        omega
      · obtain ⟨e⟩ := hiso
        rw [← e.diam_eq, (isSelfCentered_cycleGraph 6).diam_eq]
    have hc_eq := (closeness_eq_of_triangle_quadrangle_free_of_diam_le_three hG htri hquad hd3).2
    linarith

/-- If `G` is a Moore graph of diameter `2` or isomorphic to `cycleGraph 6`, then its closeness
attains the radius upper bound $\frac{n(2n - r) + 4m}{8}$. -/
theorem closeness_eq_radius_bound_of_moore_or_cycleGraph_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsMooreGraphDiamTwo ∨ Nonempty (G ≃g cycleGraph 6)) :
    G.closeness =
      ((Fintype.card V : ℝ) * (2 * (Fintype.card V : ℝ) - (G.radius.toNat : ℝ)) +
        4 * (#G.edgeFinset : ℝ)) / 8 := by
  rcases h with hmoore | hiso
  · exact (closeness_eq_radius_bound_iff hmoore.connected hmoore.cliqueFree_three
      hmoore.free_cycleGraph_four).mpr (Or.inl hmoore)
  · obtain ⟨e⟩ := hiso
    have hconn : G.Connected := e.connected_iff.mpr (connected_cycleGraph (by omega))
    have heg : ((5 : ℕ) : ℕ∞) ≤ G.egirth := by
      rw [e.egirth_eq, egirth_cycleGraph_of_three_le (by omega)]
      decide
    have htri : G.CliqueFree 3 :=
      cliqueFree_of_lt_egirth (by omega) (lt_of_lt_of_le (by decide) heg)
    have hquad : (cycleGraph 4).Free G :=
      le_egirth_iff_forall_free_cycleGraph.mp heg 4 (by omega) (by omega)
    exact (closeness_eq_radius_bound_iff hconn htri hquad).mpr (Or.inr ⟨e⟩)

/-- Concrete Moore-graph witness on the pentagon `cycleGraph 5`: all standing hypotheses hold and
`(cycleGraph 5).closeness` attains the radius bound `15 / 2`. -/
theorem closeness_cycleGraph_five_eq_radius_bound :
    (cycleGraph 5).Connected ∧ (cycleGraph 5).CliqueFree 3 ∧
      (cycleGraph 4).Free (cycleGraph 5) ∧ (cycleGraph 5).IsMooreGraphDiamTwo ∧
      (cycleGraph 5).closeness = 15 / 2 ∧
      ((Fintype.card (Fin 5) : ℝ) * (2 * (Fintype.card (Fin 5) : ℝ) -
          ((cycleGraph 5).radius.toNat : ℝ)) +
        4 * (#(cycleGraph 5).edgeFinset : ℝ)) / 8 = 15 / 2 := by
  have hm := isMooreGraphDiamTwo_cycleGraph_five
  have heq := closeness_eq_radius_bound_of_moore_or_cycleGraph_six (G := cycleGraph 5) (Or.inl hm)
  have hr : (cycleGraph 5).radius.toNat = 2 := hm.toNat_radius_eq_two
  have hedges : #(cycleGraph 5).edgeFinset = 5 := card_edgeFinset_cycleGraph (by omega)
  have hrhs :
      ((Fintype.card (Fin 5) : ℝ) * (2 * (Fintype.card (Fin 5) : ℝ) -
          ((cycleGraph 5).radius.toNat : ℝ)) +
        4 * (#(cycleGraph 5).edgeFinset : ℝ)) / 8 = 15 / 2 := by
    rw [Fintype.card_fin, hr, hedges]
    norm_num
  exact ⟨hm.connected, hm.cliqueFree_three, hm.free_cycleGraph_four, hm, heq.trans hrhs, hrhs⟩

/-- Concrete Moore-graph witness on `petersenGraph`: all standing hypotheses hold and
`petersenGraph.closeness` attains the radius bound `30`. -/
theorem closeness_petersenGraph_eq_radius_bound :
    petersenGraph.Connected ∧ petersenGraph.CliqueFree 3 ∧
      (cycleGraph 4).Free petersenGraph ∧ petersenGraph.IsMooreGraphDiamTwo ∧
      petersenGraph.closeness = 30 ∧
      ((Fintype.card (Fin 5 × Bool) : ℝ) * (2 * (Fintype.card (Fin 5 × Bool) : ℝ) -
          (petersenGraph.radius.toNat : ℝ)) +
        4 * (#petersenGraph.edgeFinset : ℝ)) / 8 = 30 := by
  have hm := isMooreGraphDiamTwo_petersenGraph
  have heq :=
    closeness_eq_radius_bound_of_moore_or_cycleGraph_six (G := petersenGraph) (Or.inl hm)
  have hr : petersenGraph.radius.toNat = 2 := hm.toNat_radius_eq_two
  have hcard : Fintype.card (Fin 5 × Bool) = 10 := by decide
  have hedges : #petersenGraph.edgeFinset = 15 := by decide
  have hrhs :
      ((Fintype.card (Fin 5 × Bool) : ℝ) * (2 * (Fintype.card (Fin 5 × Bool) : ℝ) -
          (petersenGraph.radius.toNat : ℝ)) +
        4 * (#petersenGraph.edgeFinset : ℝ)) / 8 = 30 := by
    rw [hcard, hr, hedges]
    norm_num
  exact ⟨hm.connected, hm.cliqueFree_three, hm.free_cycleGraph_four, hm, heq.trans hrhs, hrhs⟩

/-- Concrete diameter-`3` witness on the hexagon `cycleGraph 6`: `cycleGraph 6` is connected,
triangle- and quadrangle-free, not a Moore graph of diameter `2`, and attains the radius bound
`39 / 4`. -/
theorem closeness_cycleGraph_six_eq_radius_bound :
    (cycleGraph 6).Connected ∧ (cycleGraph 6).CliqueFree 3 ∧
      (cycleGraph 4).Free (cycleGraph 6) ∧ ¬ (cycleGraph 6).IsMooreGraphDiamTwo ∧
      (cycleGraph 6).closeness = 39 / 4 ∧
      ((Fintype.card (Fin 6) : ℝ) * (2 * (Fintype.card (Fin 6) : ℝ) -
          ((cycleGraph 6).radius.toNat : ℝ)) +
        4 * (#(cycleGraph 6).edgeFinset : ℝ)) / 8 = 39 / 4 := by
  obtain ⟨htri, hquad⟩ := cycleGraph_free_four_of_five_le (n := 6) (by omega)
  have heq := closeness_eq_radius_bound_of_moore_or_cycleGraph_six
    (G := cycleGraph 6) (Or.inr ⟨Iso.refl⟩)
  have hnmoore : ¬ (cycleGraph 6).IsMooreGraphDiamTwo := by
    intro hm
    have hg := hm.girth_eq
    rw [girth_cycleGraph_of_three_le (by omega)] at hg
    omega
  have hr : (cycleGraph 6).radius.toNat = 3 := toNat_radius_cycleGraph (by omega)
  have hedges : #(cycleGraph 6).edgeFinset = 6 := card_edgeFinset_cycleGraph (by omega)
  have hrhs :
      ((Fintype.card (Fin 6) : ℝ) * (2 * (Fintype.card (Fin 6) : ℝ) -
          ((cycleGraph 6).radius.toNat : ℝ)) +
        4 * (#(cycleGraph 6).edgeFinset : ℝ)) / 8 = 39 / 4 := by
    rw [Fintype.card_fin, hr, hedges]
    norm_num
  exact ⟨connected_cycleGraph (by omega), htri, hquad, hnmoore, heq.trans hrhs, hrhs⟩

/-! ### 4. First- and Second-Zagreb Bounds on Trees and Graphs of Girth at Least 7 -/

/-- Lower bound expression
$L_\alpha(G) = \alpha^d(n(n - 1) + M_1 - 2m - 2M_2) + 2\alpha^3(M_2 + m)
  + \alpha^2 M_1(1 - 2\alpha) + 2m\alpha(1 - \alpha)$
for the generalized closeness of a tree or connected graph of girth at least `7`. -/
noncomputable def zagrebGenClosenessLower {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  α ^ G.diam * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex -
      2 * (#G.edgeFinset : ℝ) - 2 * G.secondZagrebIndex) +
    2 * α ^ 3 * (G.secondZagrebIndex + (#G.edgeFinset : ℝ)) +
    α ^ 2 * G.firstZagrebIndex * (1 - 2 * α) +
    2 * (#G.edgeFinset : ℝ) * α * (1 - α)

/-- Unapplied definitional expansion of `zagrebGenClosenessLower`. -/
theorem zagrebGenClosenessLower_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    zagrebGenClosenessLower G = fun α : ℝ ↦
      α ^ G.diam * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex -
          2 * (#G.edgeFinset : ℝ) - 2 * G.secondZagrebIndex) +
        2 * α ^ 3 * (G.secondZagrebIndex + (#G.edgeFinset : ℝ)) +
        α ^ 2 * G.firstZagrebIndex * (1 - 2 * α) +
        2 * (#G.edgeFinset : ℝ) * α * (1 - α) := by
  rfl

@[simp, grind =]
theorem zagrebGenClosenessLower_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    zagrebGenClosenessLower G α =
      α ^ G.diam * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex -
          2 * (#G.edgeFinset : ℝ) - 2 * G.secondZagrebIndex) +
        2 * α ^ 3 * (G.secondZagrebIndex + (#G.edgeFinset : ℝ)) +
        α ^ 2 * G.firstZagrebIndex * (1 - 2 * α) +
        2 * (#G.edgeFinset : ℝ) * α * (1 - α) := by
  rfl

/-- Upper bound expression
$U_\alpha(G) = \alpha^4(n(n - 1) + M_1 - 2m - 2M_2) + 2\alpha^3(M_2 + m)
  + \alpha^2 M_1(1 - 2\alpha) + 2m\alpha(1 - \alpha)$
for the generalized closeness of a tree or connected graph of girth at least `7`. -/
noncomputable def zagrebGenClosenessUpper {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  α ^ 4 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex -
      2 * (#G.edgeFinset : ℝ) - 2 * G.secondZagrebIndex) +
    2 * α ^ 3 * (G.secondZagrebIndex + (#G.edgeFinset : ℝ)) +
    α ^ 2 * G.firstZagrebIndex * (1 - 2 * α) +
    2 * (#G.edgeFinset : ℝ) * α * (1 - α)

/-- Unapplied definitional expansion of `zagrebGenClosenessUpper`. -/
theorem zagrebGenClosenessUpper_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    zagrebGenClosenessUpper G = fun α : ℝ ↦
      α ^ 4 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex -
          2 * (#G.edgeFinset : ℝ) - 2 * G.secondZagrebIndex) +
        2 * α ^ 3 * (G.secondZagrebIndex + (#G.edgeFinset : ℝ)) +
        α ^ 2 * G.firstZagrebIndex * (1 - 2 * α) +
        2 * (#G.edgeFinset : ℝ) * α * (1 - α) := by
  rfl

@[simp, grind =]
theorem zagrebGenClosenessUpper_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    zagrebGenClosenessUpper G α =
      α ^ 4 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex -
          2 * (#G.edgeFinset : ℝ) - 2 * G.secondZagrebIndex) +
        2 * α ^ 3 * (G.secondZagrebIndex + (#G.edgeFinset : ℝ)) +
        α ^ 2 * G.firstZagrebIndex * (1 - 2 * α) +
        2 * (#G.edgeFinset : ℝ) * α * (1 - α) := by
  rfl

private lemma sum_Icc_one_three (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 3, f k = f 1 + f 2 + f 3 := by
  have h13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [h13]
  simp [add_assoc]

private lemma sum_Icc_four_five (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 4 5, f k = f 4 + f 5 := by
  have h45 : Finset.Icc 4 5 = {4, 5} := by decide
  rw [h45]
  simp

private lemma connected_and_distPairCount_three_of_isTree_or_girth_ge_seven {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree ∨ (G.Connected ∧ 7 ≤ G.girth)) :
    G.Connected ∧ G.CliqueFree 3 ∧ (cycleGraph 4).Free G ∧
      (G.distPairCount 3 : ℝ) =
        G.secondZagrebIndex - G.firstZagrebIndex + (#G.edgeFinset : ℝ) := by
  have hconn : G.Connected := by
    rcases hG with ht | ⟨hc, _⟩
    · exact ht.connected
    · exact hc
  have htg : G.IsTree ∨ 7 ≤ G.girth := by
    rcases hG with ht | ⟨_, hg⟩
    · exact Or.inl ht
    · exact Or.inr hg
  have hwp : (G.wienerPolarityIndex : ℝ) =
      G.secondZagrebIndex - G.firstZagrebIndex + (#G.edgeFinset : ℝ) :=
    hconn.wienerPolarityIndex_eq_iff.mpr htg
  have heg : ((7 : ℕ) : ℕ∞) ≤ G.egirth := (G.wienerPolarityIndex_eq_iff_seven_le_egirth).mp hwp
  have htri : G.CliqueFree 3 :=
    cliqueFree_of_lt_egirth (by omega) (lt_of_lt_of_le (by decide) heg)
  have hquad : (cycleGraph 4).Free G :=
    le_egirth_iff_forall_free_cycleGraph.mp heg 4 (by omega) (by omega)
  rw [← G.wienerPolarityIndex_def]
  exact ⟨hconn, htri, hquad, hwp⟩

private lemma two_mul_sum_distPairCount_ge_four_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree ∨ (G.Connected ∧ 7 ≤ G.girth)) :
    2 * ∑ k ∈ Finset.Icc 4 G.diam, (G.distPairCount k : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex -
        2 * (#G.edgeFinset : ℝ) - 2 * G.secondZagrebIndex := by
  obtain ⟨hconn, htri, hquad, hd3⟩ :=
    connected_and_distPairCount_three_of_isTree_or_girth_ge_seven hG
  have htot := hconn.two_mul_sum_distPairCount_eq
  have hsplit := sum_Icc_distPairCount_split hconn (fun _ ↦ (1 : ℝ)) 3
  simp only [mul_one] at hsplit
  rw [sum_Icc_one_three] at hsplit
  have hd1 : (G.distPairCount 1 : ℝ) = (#G.edgeFinset : ℝ) :=
    mod_cast G.distPairCount_one_eq_card_edgeFinset
  have hd2 := distPairCount_two_eq_half_firstZagrebIndex_sub_edges htri hquad
  linarith

private lemma genCloseness_eq_zagreb_head_add_tail {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree ∨ (G.Connected ∧ 7 ≤ G.girth)) (α : ℝ) :
    G.genCloseness α =
      2 * α ^ 3 * (G.secondZagrebIndex + (#G.edgeFinset : ℝ)) +
        α ^ 2 * G.firstZagrebIndex * (1 - 2 * α) +
        2 * (#G.edgeFinset : ℝ) * α * (1 - α) +
        2 * ∑ k ∈ Finset.Icc 4 G.diam, (G.distPairCount k : ℝ) * α ^ k := by
  classical
  obtain ⟨hconn, htri, hquad, hd3⟩ :=
    connected_and_distPairCount_three_of_isTree_or_girth_ge_seven hG
  rw [hconn.genCloseness_eq_sum_erase,
    hconn.sum_erase_dist_eq_two_mul_sum_distPairCount (fun k ↦ α ^ k),
    sum_Icc_distPairCount_split hconn (fun k ↦ α ^ k) 3, sum_Icc_one_three]
  have hd1 : (G.distPairCount 1 : ℝ) = (#G.edgeFinset : ℝ) :=
    mod_cast G.distPairCount_one_eq_card_edgeFinset
  have hd2 := distPairCount_two_eq_half_firstZagrebIndex_sub_edges htri hquad
  rw [hd1, hd2, hd3]
  ring

/-- For any finite simple graph `G` that is a tree or a connected graph of girth at least `7`,
and any `0 < α < 1`, the generalized closeness `G.genCloseness α` lies between
`zagrebGenClosenessLower G α` and `zagrebGenClosenessUpper G α`. -/
theorem genCloseness_bounds_of_isTree_or_girth_ge_seven {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree ∨ (G.Connected ∧ 7 ≤ G.girth))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    zagrebGenClosenessLower G α ≤ G.genCloseness α ∧
      G.genCloseness α ≤ zagrebGenClosenessUpper G α := by
  have hgc := genCloseness_eq_zagreb_head_add_tail hG α
  have htail := two_mul_sum_distPairCount_ge_four_eq hG
  obtain ⟨hlo, hhi⟩ := sum_Icc_distPairCount_pow_bounds G 4 hα0 hα1
  rw [zagrebGenClosenessLower_apply, zagrebGenClosenessUpper_apply, hgc, ← htail]
  constructor <;> linarith

/-- For any finite simple graph `G` that is a tree or a connected graph of girth at least `7`,
the closeness `G.closeness` satisfies
$\frac{n(n - 1) + M_1 - 2m - 2M_2}{2^d} + \frac{M_2 + 3m}{4} \le C(G)
  \le \frac{n(n - 1) + M_1 + 2M_2 + 10m}{16}$. -/
theorem closeness_bounds_of_isTree_or_girth_ge_seven {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree ∨ (G.Connected ∧ 7 ≤ G.girth)) :
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex -
        2 * (#G.edgeFinset : ℝ) - 2 * G.secondZagrebIndex) / (2 : ℝ) ^ G.diam +
      (G.secondZagrebIndex + 3 * (#G.edgeFinset : ℝ)) / 4 ≤ G.closeness ∧
    G.closeness ≤
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex +
        2 * G.secondZagrebIndex + 10 * (#G.edgeFinset : ℝ)) / 16 := by
  rw [closeness_eq_genCloseness_half]
  obtain ⟨hlo, hhi⟩ :=
    genCloseness_bounds_of_isTree_or_girth_ge_seven hG (α := 1 / 2) (by norm_num) (by norm_num)
  rw [zagrebGenClosenessLower_apply, one_div, inv_pow, ← div_eq_inv_mul] at hlo
  rw [zagrebGenClosenessUpper_apply] at hhi
  constructor <;> linarith

/-- When `G` is a tree or a connected graph of girth at least `7` with `G.diam ≤ 4`, both
`zagrebGenClosenessLower G α` and `zagrebGenClosenessUpper G α` equal `G.genCloseness α`. -/
theorem genCloseness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree ∨ (G.Connected ∧ 7 ≤ G.girth))
    (hd : G.diam ≤ 4) (α : ℝ) :
    zagrebGenClosenessLower G α = G.genCloseness α ∧
      G.genCloseness α = zagrebGenClosenessUpper G α := by
  have hgc := genCloseness_eq_zagreb_head_add_tail hG α
  have htail := two_mul_sum_distPairCount_ge_four_eq hG
  obtain ⟨hlo, hhi⟩ := sum_Icc_distPairCount_pow_eq_of_diam_le hd α
  rw [zagrebGenClosenessLower_apply, zagrebGenClosenessUpper_apply, hgc, ← htail]
  constructor <;> linarith

/-- When `G` is a tree or a connected graph of girth at least `7` with `G.diam ≤ 4`, both
Zagreb-index closeness bounds equal `G.closeness`. -/
theorem closeness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree ∨ (G.Connected ∧ 7 ≤ G.girth))
    (hd : G.diam ≤ 4) :
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex -
        2 * (#G.edgeFinset : ℝ) - 2 * G.secondZagrebIndex) / (2 : ℝ) ^ G.diam +
      (G.secondZagrebIndex + 3 * (#G.edgeFinset : ℝ)) / 4 = G.closeness ∧
    G.closeness =
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex +
        2 * G.secondZagrebIndex + 10 * (#G.edgeFinset : ℝ)) / 16 := by
  rw [closeness_eq_genCloseness_half]
  obtain ⟨hlo, hhi⟩ :=
    genCloseness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four hG hd (1 / 2)
  rw [zagrebGenClosenessLower_apply, one_div, inv_pow, ← div_eq_inv_mul] at hlo
  rw [zagrebGenClosenessUpper_apply] at hhi
  constructor <;> linarith

/-- When `4 < G.diam` and `0 < α < 1`, both `zagrebGenClosenessLower` and
`zagrebGenClosenessUpper` are strict bounds on `G.genCloseness α`. -/
theorem genCloseness_strict_bounds_of_isTree_or_girth_ge_seven {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree ∨ (G.Connected ∧ 7 ≤ G.girth))
    (hd : 4 < G.diam) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    zagrebGenClosenessLower G α < G.genCloseness α ∧
      G.genCloseness α < zagrebGenClosenessUpper G α := by
  obtain ⟨hconn, _, _, _⟩ := connected_and_distPairCount_three_of_isTree_or_girth_ge_seven hG
  have hgc := genCloseness_eq_zagreb_head_add_tail hG α
  have htail := two_mul_sum_distPairCount_ge_four_eq hG
  obtain ⟨hlo, hhi⟩ := sum_Icc_distPairCount_pow_lt_of_lt_diam hconn (by omega) hd hα0 hα1
  rw [zagrebGenClosenessLower_apply, zagrebGenClosenessUpper_apply, hgc, ← htail]
  constructor <;> linarith

/-- For `0 < α < 1` on a tree or connected graph of girth at least `7`, each of
`zagrebGenClosenessLower G α = G.genCloseness α` and
`G.genCloseness α = zagrebGenClosenessUpper G α` holds if and only if `G.diam ≤ 4`. -/
theorem genCloseness_eq_zagreb_bounds_iff_diam_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree ∨ (G.Connected ∧ 7 ≤ G.girth))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (zagrebGenClosenessLower G α = G.genCloseness α ↔ G.diam ≤ 4) ∧
      (G.genCloseness α = zagrebGenClosenessUpper G α ↔ G.diam ≤ 4) := by
  refine ⟨⟨fun heq ↦ ?_, fun hd ↦
      (genCloseness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four hG hd α).1⟩,
    ⟨fun heq ↦ ?_, fun hd ↦
      (genCloseness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four hG hd α).2⟩⟩
  · by_contra! hgt
    exact (genCloseness_strict_bounds_of_isTree_or_girth_ge_seven hG hgt hα0 hα1).1.ne heq
  · by_contra! hgt
    exact (genCloseness_strict_bounds_of_isTree_or_girth_ge_seven hG hgt hα0 hα1).2.ne heq

/-- On a tree or connected graph of girth at least `7`, each Zagreb-index closeness bound holds
with equality if and only if `G.diam ≤ 4`. -/
theorem closeness_eq_zagreb_bounds_iff_diam_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree ∨ (G.Connected ∧ 7 ≤ G.girth)) :
    (((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex -
        2 * (#G.edgeFinset : ℝ) - 2 * G.secondZagrebIndex) / (2 : ℝ) ^ G.diam +
      (G.secondZagrebIndex + 3 * (#G.edgeFinset : ℝ)) / 4 = G.closeness ↔ G.diam ≤ 4) ∧
    (G.closeness =
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex +
        2 * G.secondZagrebIndex + 10 * (#G.edgeFinset : ℝ)) / 16 ↔ G.diam ≤ 4) := by
  obtain ⟨hl, hu⟩ := genCloseness_eq_zagreb_bounds_iff_diam_le_four hG (α := 1 / 2)
    (by norm_num) (by norm_num)
  refine ⟨⟨fun heq ↦ hl.mp ?_,
      fun hd ↦ (closeness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four hG hd).1⟩,
    ⟨fun heq ↦ hu.mp ?_,
      fun hd ↦ (closeness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four hG hd).2⟩⟩
  · rw [closeness_eq_genCloseness_half] at heq
    rw [zagrebGenClosenessLower_apply, one_div, inv_pow, ← div_eq_inv_mul]
    linarith
  · rw [closeness_eq_genCloseness_half] at heq
    rw [zagrebGenClosenessUpper_apply]
    linarith

/-- Concrete equality witness on `cycleGraph 7` (`girth = 7`, `diam = 3 ≤ 4`): both Zagreb
closeness bounds equal `(cycleGraph 7).closeness = 49 / 4`. -/
theorem closeness_cycleGraph_seven_eq_zagreb_bounds :
    (cycleGraph 7).Connected ∧ 7 ≤ (cycleGraph 7).girth ∧ (cycleGraph 7).diam = 3 ∧
      (cycleGraph 7).closeness = 49 / 4 ∧
      ((Fintype.card (Fin 7) : ℝ) * ((Fintype.card (Fin 7) : ℝ) - 1) +
          (cycleGraph 7).firstZagrebIndex - 2 * (#(cycleGraph 7).edgeFinset : ℝ) -
          2 * (cycleGraph 7).secondZagrebIndex) / (2 : ℝ) ^ (cycleGraph 7).diam +
        ((cycleGraph 7).secondZagrebIndex + 3 * (#(cycleGraph 7).edgeFinset : ℝ)) / 4 = 49 / 4 ∧
      ((Fintype.card (Fin 7) : ℝ) * ((Fintype.card (Fin 7) : ℝ) - 1) +
          (cycleGraph 7).firstZagrebIndex + 2 * (cycleGraph 7).secondZagrebIndex +
          10 * (#(cycleGraph 7).edgeFinset : ℝ)) / 16 = 49 / 4 := by
  have hconn : (cycleGraph 7).Connected := connected_cycleGraph (by omega)
  have hg : (cycleGraph 7).girth = 7 := girth_cycleGraph_of_three_le (by omega)
  have hd : (cycleGraph 7).diam = 3 := (isSelfCentered_cycleGraph 7).diam_eq
  obtain ⟨hlo, hhi⟩ := closeness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four
    (G := cycleGraph 7) (Or.inr ⟨hconn, by omega⟩) (by omega)
  have hm1 := firstZagrebIndex_cycleGraph (m := 7) (by omega)
  have hm2 := secondZagrebIndex_cycleGraph (m := 7) (by omega)
  have hedges : #(cycleGraph 7).edgeFinset = 7 := card_edgeFinset_cycleGraph (by omega)
  have hub :
      ((Fintype.card (Fin 7) : ℝ) * ((Fintype.card (Fin 7) : ℝ) - 1) +
          (cycleGraph 7).firstZagrebIndex + 2 * (cycleGraph 7).secondZagrebIndex +
          10 * (#(cycleGraph 7).edgeFinset : ℝ)) / 16 = 49 / 4 := by
    rw [Fintype.card_fin, hm1, hm2, hedges]
    norm_num
  exact ⟨hconn, by omega, hd, hhi.trans hub, hlo.trans (hhi.trans hub), hub⟩

/-- Concrete equality witness on `cycleGraph 8` (`girth = 8 ≥ 7`, `diam = 4 ≤ 4`): both Zagreb
closeness bounds equal `(cycleGraph 8).closeness = 29 / 2`. -/
theorem closeness_cycleGraph_eight_eq_zagreb_bounds :
    (cycleGraph 8).Connected ∧ 7 ≤ (cycleGraph 8).girth ∧ (cycleGraph 8).diam = 4 ∧
      (cycleGraph 8).closeness = 29 / 2 ∧
      ((Fintype.card (Fin 8) : ℝ) * ((Fintype.card (Fin 8) : ℝ) - 1) +
          (cycleGraph 8).firstZagrebIndex - 2 * (#(cycleGraph 8).edgeFinset : ℝ) -
          2 * (cycleGraph 8).secondZagrebIndex) / (2 : ℝ) ^ (cycleGraph 8).diam +
        ((cycleGraph 8).secondZagrebIndex + 3 * (#(cycleGraph 8).edgeFinset : ℝ)) / 4 = 29 / 2 ∧
      ((Fintype.card (Fin 8) : ℝ) * ((Fintype.card (Fin 8) : ℝ) - 1) +
          (cycleGraph 8).firstZagrebIndex + 2 * (cycleGraph 8).secondZagrebIndex +
          10 * (#(cycleGraph 8).edgeFinset : ℝ)) / 16 = 29 / 2 := by
  have hconn : (cycleGraph 8).Connected := connected_cycleGraph (by omega)
  have hg : (cycleGraph 8).girth = 8 := girth_cycleGraph_of_three_le (by omega)
  have hd : (cycleGraph 8).diam = 4 := (isSelfCentered_cycleGraph 8).diam_eq
  obtain ⟨hlo, hhi⟩ := closeness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four
    (G := cycleGraph 8) (Or.inr ⟨hconn, by omega⟩) (by omega)
  have hm1 := firstZagrebIndex_cycleGraph (m := 8) (by omega)
  have hm2 := secondZagrebIndex_cycleGraph (m := 8) (by omega)
  have hedges : #(cycleGraph 8).edgeFinset = 8 := card_edgeFinset_cycleGraph (by omega)
  have hub :
      ((Fintype.card (Fin 8) : ℝ) * ((Fintype.card (Fin 8) : ℝ) - 1) +
          (cycleGraph 8).firstZagrebIndex + 2 * (cycleGraph 8).secondZagrebIndex +
          10 * (#(cycleGraph 8).edgeFinset : ℝ)) / 16 = 29 / 2 := by
    rw [Fintype.card_fin, hm1, hm2, hedges]
    norm_num
  exact ⟨hconn, by omega, hd, hhi.trans hub, hlo.trans (hhi.trans hub), hub⟩

/-- Concrete strict-gap witness on `cycleGraph 10` (`girth = 10 ≥ 7`, `diam = 5 > 4`): the lower
Zagreb bound `295 / 16`, actual closeness `(cycleGraph 10).closeness = 305 / 16`, and upper Zagreb
bound `155 / 8` satisfy `295 / 16 < (cycleGraph 10).closeness < 155 / 8`. -/
theorem closeness_cycleGraph_ten_strict_zagreb_bounds :
    (cycleGraph 10).Connected ∧ 7 ≤ (cycleGraph 10).girth ∧ (cycleGraph 10).diam = 5 ∧
      (cycleGraph 10).closeness = 305 / 16 ∧
      ((Fintype.card (Fin 10) : ℝ) * ((Fintype.card (Fin 10) : ℝ) - 1) +
          (cycleGraph 10).firstZagrebIndex - 2 * (#(cycleGraph 10).edgeFinset : ℝ) -
          2 * (cycleGraph 10).secondZagrebIndex) / (2 : ℝ) ^ (cycleGraph 10).diam +
        ((cycleGraph 10).secondZagrebIndex + 3 * (#(cycleGraph 10).edgeFinset : ℝ)) / 4 =
          295 / 16 ∧
      ((Fintype.card (Fin 10) : ℝ) * ((Fintype.card (Fin 10) : ℝ) - 1) +
          (cycleGraph 10).firstZagrebIndex + 2 * (cycleGraph 10).secondZagrebIndex +
          10 * (#(cycleGraph 10).edgeFinset : ℝ)) / 16 = 155 / 8 ∧
      295 / 16 < (cycleGraph 10).closeness ∧ (cycleGraph 10).closeness < 155 / 8 := by
  have hconn : (cycleGraph 10).Connected := connected_cycleGraph (by omega)
  have hg : (cycleGraph 10).girth = 10 := girth_cycleGraph_of_three_le (by omega)
  have hd : (cycleGraph 10).diam = 5 := (isSelfCentered_cycleGraph 10).diam_eq
  have hm1 := firstZagrebIndex_cycleGraph (m := 10) (by omega)
  have hm2 := secondZagrebIndex_cycleGraph (m := 10) (by omega)
  have hedges : #(cycleGraph 10).edgeFinset = 10 := card_edgeFinset_cycleGraph (by omega)
  have hd5 : (cycleGraph 10).distPairCount 5 = 5 := by
    have h2 := hconn.two_mul_distPairCount_eq_card_offDiag (k := 5) (by omega)
    have hcard : #(Finset.univ.offDiag.filter
        (fun p : Fin 10 × Fin 10 ↦ (cycleGraph 10).dist p.1 p.2 = 5)) = 10 := by
      have hfilt : Finset.univ.offDiag.filter
          (fun p : Fin 10 × Fin 10 ↦ (cycleGraph 10).dist p.1 p.2 = 5) =
          Finset.univ.offDiag.filter (fun p : Fin 10 × Fin 10 ↦ cycleDist 10 p.1 p.2 = 5) := by
        ext ⟨i, j⟩
        simp [dist_cycleGraph]
      rw [hfilt]
      decide
    omega
  have hd4 : ((cycleGraph 10).distPairCount 4 : ℝ) = 10 := by
    have htail := two_mul_sum_distPairCount_ge_four_eq
      (G := cycleGraph 10) (Or.inr ⟨hconn, by omega⟩)
    rw [hd, sum_Icc_four_five, hd5, Fintype.card_fin, hm1, hm2, hedges] at htail
    norm_num at htail
    linarith
  have hc : (cycleGraph 10).closeness = 305 / 16 := by
    rw [closeness_eq_genCloseness_half,
      genCloseness_eq_zagreb_head_add_tail (G := cycleGraph 10) (Or.inr ⟨hconn, by omega⟩),
      hd, sum_Icc_four_five, hd4, hd5, hm1, hm2, hedges]
    norm_num
  have hlb :
      ((Fintype.card (Fin 10) : ℝ) * ((Fintype.card (Fin 10) : ℝ) - 1) +
          (cycleGraph 10).firstZagrebIndex - 2 * (#(cycleGraph 10).edgeFinset : ℝ) -
          2 * (cycleGraph 10).secondZagrebIndex) / (2 : ℝ) ^ (cycleGraph 10).diam +
        ((cycleGraph 10).secondZagrebIndex + 3 * (#(cycleGraph 10).edgeFinset : ℝ)) / 4 =
          295 / 16 := by
    rw [Fintype.card_fin, hd, hm1, hm2, hedges]
    norm_num
  have hub :
      ((Fintype.card (Fin 10) : ℝ) * ((Fintype.card (Fin 10) : ℝ) - 1) +
          (cycleGraph 10).firstZagrebIndex + 2 * (cycleGraph 10).secondZagrebIndex +
          10 * (#(cycleGraph 10).edgeFinset : ℝ)) / 16 = 155 / 8 := by
    rw [Fintype.card_fin, hm1, hm2, hedges]
    norm_num
  exact ⟨hconn, by omega, hd, hc, hlb, hub, by rw [hc]; norm_num, by rw [hc]; norm_num⟩

/-- Concrete tree equality witness on `pathGraph 5` (`IsTree`, `diam = 4 ≤ 4`): both Zagreb
closeness bounds equal `(pathGraph 5).closeness = 49 / 8`. -/
theorem closeness_pathGraph_five_eq_zagreb_bounds :
    (pathGraph 5).IsTree ∧ (pathGraph 5).diam = 4 ∧
      (pathGraph 5).closeness = 49 / 8 ∧
      ((Fintype.card (Fin 5) : ℝ) * ((Fintype.card (Fin 5) : ℝ) - 1) +
          (pathGraph 5).firstZagrebIndex - 2 * (#(pathGraph 5).edgeFinset : ℝ) -
          2 * (pathGraph 5).secondZagrebIndex) / (2 : ℝ) ^ (pathGraph 5).diam +
        ((pathGraph 5).secondZagrebIndex + 3 * (#(pathGraph 5).edgeFinset : ℝ)) / 4 = 49 / 8 ∧
      ((Fintype.card (Fin 5) : ℝ) * ((Fintype.card (Fin 5) : ℝ) - 1) +
          (pathGraph 5).firstZagrebIndex + 2 * (pathGraph 5).secondZagrebIndex +
          10 * (#(pathGraph 5).edgeFinset : ℝ)) / 16 = 49 / 8 := by
  have htree : (pathGraph 5).IsTree := isTree_pathGraph_add_one 4
  have hd : (pathGraph 5).diam = 4 := diam_pathGraph 5
  obtain ⟨hlo, hhi⟩ := closeness_eq_of_isTree_or_girth_ge_seven_of_diam_le_four
    (G := pathGraph 5) (Or.inl htree) (by omega)
  have hm1 := firstZagrebIndex_pathGraph (l := 5) (by omega)
  have hm2 := secondZagrebIndex_pathGraph (l := 5) (by omega)
  have hedges : #(pathGraph 5).edgeFinset = 4 := by
    have hc := htree.card_edgeFinset
    rw [Fintype.card_fin] at hc
    omega
  have hub :
      ((Fintype.card (Fin 5) : ℝ) * ((Fintype.card (Fin 5) : ℝ) - 1) +
          (pathGraph 5).firstZagrebIndex + 2 * (pathGraph 5).secondZagrebIndex +
          10 * (#(pathGraph 5).edgeFinset : ℝ)) / 16 = 49 / 8 := by
    rw [Fintype.card_fin, hm1, hm2, hedges]
    norm_num
  exact ⟨htree, hd, hhi.trans hub, hlo.trans (hhi.trans hub), hub⟩

end Papers.arxiv_2505_24707
