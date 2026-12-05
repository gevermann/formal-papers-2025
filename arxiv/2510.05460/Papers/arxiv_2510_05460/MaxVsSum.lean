module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Prasanna Ramakrishnan,
   "Fair metric distortion for matching with preferences", arXiv:2510.05460,
   https://arxiv.org/abs/2510.05460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05460.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Max-Distortion vs Sum-Distortion (Section 3 & Appendix A)

Formalization of Section 3 (`main.tex:189-219`) and Appendix A (`main.tex:526-657`) of
*Fair metric distortion for matching with preferences* (`arXiv:2510.05460`):
max-distortion and sum-distortion can differ by a factor of `Θ(n)` in either direction, yet
both quantities bound the fairness ratio up to a factor of `n`.

## Main results

* `Papers.arxiv_2510_05460.exists_small_sum_large_max` (`prop:small-sum-large-max`):
  for every `n ≥ 2`, there exist a metric `d` and a perfect matching `M` with
  `(n / 2) * distortion_n(M, d) ≤ distortion_1(M, d)`.
* `Papers.arxiv_2510_05460.exists_small_max_large_sum` (`prop:small-max-large-sum`):
  for every `n ≥ 2`, there exist a metric `d` and a perfect matching `M` with
  `n * distortion_1(M, d) ≤ distortion_n(M, d)`.
* `Papers.arxiv_2510_05460.fairnessRatio_le_mul_min_distortion` and
  `Papers.arxiv_2510_05460.worstCaseFairnessRatio_le_mul_min_distortion`
  (`prop:distortion-fairness-bounds`): for every `n ≥ 1`,
  `fairness(M, d) ≤ n * min(distortion_1(M, d), distortion_n(M, d))` and
  `fairness(M, σ) ≤ n * min(distortion_1(M, σ), distortion_n(M, σ))`.
-/

public section

namespace Papers.arxiv_2510_05460

open Finset
open scoped ENNReal

/-! ### Proposition 3.1 (`prop:small-sum-large-max`) -/

/-- Cyclic left shift `i ↦ (i + n - 1) mod n` on `Fin n` (sending `a_t` to `b_{t-1}` and
`a_1` to `b_n`). -/
private def cyclicPred (n : ℕ) (hn : 1 ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext
    simp only
    rcases Nat.eq_zero_or_pos i.val with hi | hi
    · rw [hi, zero_add]
      have h1 : n - 1 < n := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : n - 1 + 1 = n := by omega
      rw [h2, Nat.mod_self]
    · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
      have h2 : i.val - 1 + 1 = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt i.isLt]
  right_inv j := by
    ext
    simp only
    by_cases hj : j.val + 1 = n
    · rw [hj, Nat.mod_self, zero_add]
      have h1 : n - 1 < n := by omega
      rw [Nat.mod_eq_of_lt h1]
      omega
    · have h1 : j.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : j.val + 1 + n - 1 = j.val + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private theorem cyclicPred_zero {n : ℕ} (hn : 1 ≤ n) :
    (cyclicPred n hn ⟨0, hn⟩).val = n - 1 := by
  simp only [cyclicPred, Equiv.coe_fn_mk, zero_add]
  exact Nat.mod_eq_of_lt (by omega)

private theorem cyclicPred_pos {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : 0 < i.val) :
    (cyclicPred n hn i).val = i.val - 1 := by
  simp only [cyclicPred, Equiv.coe_fn_mk]
  have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
  rw [h1, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Parameterized family from Appendix A (`main.tex:527-581`) witnessing
`(n / 2) * distortion_n(M, d) ≤ distortion_1(M, d)` with positive finite optimal costs and
finite distortions for any `n ≥ 2` and `k > 1`. -/
theorem exists_small_sum_large_max_of_param {n : ℕ} (hn : 2 ≤ n) {k : ℝ} (hk : 1 < k) :
    ∃ (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)),
      0 < optTopKCost 1 d ∧ 0 < optTopKCost n d ∧
      topKDistortion 1 M d ≠ ⊤ ∧ topKDistortion n M d ≠ ⊤ ∧
      ENNReal.ofReal ((n : ℝ) / 2) * topKDistortion n M d ≤ topKDistortion 1 M d := by
  have hn1 : 1 ≤ n := by omega
  let pos : Fin n ⊕ Fin n → ℝ := fun x ↦
    match x with
    | Sum.inl i => (k + 1) * ((i.val : ℝ) + 1)
    | Sum.inr j => 1 + (k + 1) * ((j.val : ℝ) + 1)
  let d := linePseudoMetric pos
  let M := cyclicPred n hn1
  refine ⟨d, M, ?_⟩
  -- Step 1: Every agent-item distance is at least 1, with equality at `a = b`.
  have hdist_ge_one : ∀ a b : Fin n, 1 ≤ agentDist d a b := by
    intro a b
    rw [agentDist_linePseudoMetric]
    simp only [pos]
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · have hab : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hlt
      have hneg : (k + 1) * ((a.val : ℝ) + 1) - (1 + (k + 1) * ((b.val : ℝ) + 1)) ≤ -1 := by
        nlinarith
      rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [heq]
      have : (k + 1) * ((b.val : ℝ) + 1) - (1 + (k + 1) * ((b.val : ℝ) + 1)) = -1 := by ring
      rw [this, abs_neg, abs_one]
    · have hba : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast hgt
      have hpos : 1 ≤ (k + 1) * ((a.val : ℝ) + 1) - (1 + (k + 1) * ((b.val : ℝ) + 1)) := by
        nlinarith
      rw [abs_of_nonneg (by linarith)]
      exact hpos
  have hdist_diag : ∀ a : Fin n, agentDist d a a = 1 := by
    intro a
    rw [agentDist_linePseudoMetric]
    simp only [pos]
    have : (k + 1) * ((a.val : ℝ) + 1) - (1 + (k + 1) * ((a.val : ℝ) + 1)) = -1 := by ring
    rw [this, abs_neg, abs_one]
  -- Step 2: Optimal max-cost is 1 and optimal sum-cost is n.
  have hopt1 : optTopKCost 1 d = 1 := by
    apply le_antisymm
    · refine (optTopKCost_le 1 d 1).trans ?_
      rw [topKCost_one_le_iff hn1]
      intro a
      simp [hdist_diag a]
    · rw [le_optTopKCost_iff]
      intro M'
      exact (hdist_ge_one ⟨0, hn1⟩ (M' ⟨0, hn1⟩)).trans
        (agentDist_le_topKCost_one hn1 d M' ⟨0, hn1⟩)
  have hoptn : optTopKCost n d = n := by
    apply le_antisymm
    · refine (optTopKCost_le n d 1).trans ?_
      rw [topKCost_self_eq_sum]
      simp [hdist_diag]
    · rw [le_optTopKCost_iff]
      intro M'
      rw [topKCost_self_eq_sum]
      calc
        (n : ℝ) = ∑ _a : Fin n, (1 : ℝ) := by simp
        _ ≤ ∑ a : Fin n, agentDist d a (M' a) := Finset.sum_le_sum (fun a _ ↦ hdist_ge_one a (M' a))
  -- Step 3: Exact costs of M.
  have hM0 : agentDist d ⟨0, hn1⟩ (M ⟨0, hn1⟩) = ((n : ℝ) - 1) * k + n := by
    rw [agentDist_linePseudoMetric]
    simp only [pos, M, cyclicPred_zero hn1]
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
      ring
    rw [hn_cast]
    have hdiff : (k + 1) * ((0 : ℕ) + 1 : ℝ) - (1 + (k + 1) * (n : ℝ)) =
        -(((n : ℝ) - 1) * k + n) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg]
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hMpos : ∀ a : Fin n, a ≠ ⟨0, hn1⟩ → agentDist d a (M a) = k := by
    intro a ha
    have hapos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 ↦ ha (Fin.ext h0))
    rw [agentDist_linePseudoMetric]
    simp only [pos, M, cyclicPred_pos hn1 hapos]
    have ha_cast : ((a.val - 1 : ℕ) : ℝ) + 1 = (a.val : ℝ) := by
      rw [Nat.cast_sub hapos, Nat.cast_one]
      ring
    rw [ha_cast]
    have hdiff : (k + 1) * ((a.val : ℝ) + 1) - (1 + (k + 1) * (a.val : ℝ)) = k := by ring
    rw [hdiff, abs_of_pos (by linarith)]
  have hcost1_ge : ((n : ℝ) - 1) * k + n ≤ topKCost 1 d M := by
    rw [← hM0]
    exact agentDist_le_topKCost_one hn1 d M ⟨0, hn1⟩
  have hcostn : topKCost n d M = 2 * ((n : ℝ) - 1) * k + n := by
    rw [topKCost_self_eq_sum]
    have hsplit : ∑ a : Fin n, agentDist d a (M a) =
        agentDist d ⟨0, hn1⟩ (M ⟨0, hn1⟩) +
          ∑ a ∈ Finset.univ.erase ⟨0, hn1⟩, agentDist d a (M a) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn1⟩ : Fin n))).symm
    rw [hsplit, hM0]
    have hsum_rest : ∑ a ∈ Finset.univ.erase ⟨0, hn1⟩, agentDist d a (M a) =
        ((n : ℝ) - 1) * k := by
      have hcongr : ∑ a ∈ Finset.univ.erase (⟨0, hn1⟩ : Fin n), agentDist d a (M a) =
          ∑ _a ∈ Finset.univ.erase (⟨0, hn1⟩ : Fin n), k :=
        Finset.sum_congr rfl (fun a ha ↦ hMpos a (Finset.ne_of_mem_erase ha))
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
    rw [hsum_rest]
    ring
  -- Step 4: Compare distortions.
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hopt1_pos : 0 < optTopKCost 1 d := by rw [hopt1]; norm_num
  have hoptn_pos : 0 < optTopKCost n d := by rw [hoptn]; exact hn_pos
  have hd1_eq : topKDistortion 1 M d = ENNReal.ofReal (topKCost 1 d M / optTopKCost 1 d) :=
    topKDistortion_eq_ofReal_div hopt1_pos
  have hdn_eq : topKDistortion n M d = ENNReal.ofReal (topKCost n d M / optTopKCost n d) :=
    topKDistortion_eq_ofReal_div hoptn_pos
  refine ⟨hopt1_pos, hoptn_pos, hd1_eq ▸ ENNReal.ofReal_ne_top, hdn_eq ▸ ENNReal.ofReal_ne_top, ?_⟩
  rw [hdn_eq, hd1_eq, hoptn, hopt1, div_one, hcostn, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcalc : ((n : ℝ) / 2) * ((2 * ((n : ℝ) - 1) * k + n) / n) =
      ((n : ℝ) - 1) * k + (n : ℝ) / 2 := by
    field_simp
  rw [hcalc]
  linarith

/-- **Proposition 3.1 (`prop:small-sum-large-max`, `main.tex:191-196`)**:
for every `n ≥ 2`, there exist a metric `d` (with strictly positive optimal costs and finite
distortions) and a perfect matching `M` such that
`(n / 2) * distortion_n(M, d) ≤ distortion_1(M, d)`. -/
theorem exists_small_sum_large_max {n : ℕ} (hn : 2 ≤ n) :
    ∃ (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)),
      0 < optTopKCost 1 d ∧ 0 < optTopKCost n d ∧
      topKDistortion 1 M d ≠ ⊤ ∧ topKDistortion n M d ≠ ⊤ ∧
      ENNReal.ofReal ((n : ℝ) / 2) * topKDistortion n M d ≤ topKDistortion 1 M d :=
  exists_small_sum_large_max_of_param hn (k := 2) (by norm_num)

/-! ### Proposition 3.2 (`prop:small-max-large-sum`) -/

/-- Shortest-path distance along a circle of perimeter `P > 0` for coordinates in `[0, P]`. -/
private def circleDist (P u v : ℝ) : ℝ :=
  min |u - v| (P - |u - v|)

private theorem circleDist_self {P u : ℝ} (hP : 0 ≤ P) : circleDist P u u = 0 := by
  simp [circleDist, hP]

private theorem circleDist_comm (P u v : ℝ) : circleDist P u v = circleDist P v u := by
  simp [circleDist, abs_sub_comm]

private theorem abs_tri_sum_le {P u v w : ℝ}
    (hu0 : 0 ≤ u) (huP : u ≤ P) (hv0 : 0 ≤ v) (hvP : v ≤ P) (hw0 : 0 ≤ w) (hwP : w ≤ P) :
    |u - v| + |v - w| + |u - w| ≤ 2 * P := by
  rcases le_total u v with huv | hvu <;>
  rcases le_total v w with hvw | hwv <;>
  rcases le_total u w with huw | hwu <;>
  simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, *] <;>
  linarith

private theorem circleDist_triangle {P u v w : ℝ}
    (hu0 : 0 ≤ u) (huP : u ≤ P) (hv0 : 0 ≤ v) (hvP : v ≤ P) (hw0 : 0 ≤ w) (hwP : w ≤ P) :
    circleDist P u w ≤ circleDist P u v + circleDist P v w := by
  unfold circleDist
  have h1 : |u - w| ≤ |u - v| + |v - w| := abs_sub_le u v w
  have h2 : |u - v| ≤ |u - w| + |v - w| := by
    simpa [abs_sub_comm w v] using abs_sub_le u w v
  have h3 : |v - w| ≤ |u - v| + |u - w| := by
    simpa [abs_sub_comm v u] using abs_sub_le v u w
  have h4 : |u - v| + |v - w| + |u - w| ≤ 2 * P :=
    abs_tri_sum_le hu0 huP hv0 hvP hw0 hwP
  rcases le_total |u - v| (P - |u - v|) with hab | hab <;>
  rcases le_total |v - w| (P - |v - w|) with hbc | hbc
  · rw [min_eq_left hab, min_eq_left hbc]
    exact (min_le_left _ _).trans h1
  · rw [min_eq_left hab, min_eq_right hbc]
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right hab, min_eq_left hbc]
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right hab, min_eq_right hbc]
    exact (min_le_left _ _).trans (by linarith)

/-- Parameterized family from Appendix A (`main.tex:584-623`) witnessing
`n * distortion_1(M, d) ≤ distortion_n(M, d)` with positive finite optimal costs and finite
distortions for any `n ≥ 2` and `D > 1`. -/
theorem exists_small_max_large_sum_of_param {n : ℕ} (hn : 2 ≤ n) {D : ℝ} (hD : 1 < D) :
    ∃ (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)),
      0 < optTopKCost 1 d ∧ 0 < optTopKCost n d ∧
      topKDistortion 1 M d ≠ ⊤ ∧ topKDistortion n M d ≠ ⊤ ∧
      (n : ℝ≥0∞) * topKDistortion 1 M d ≤ topKDistortion n M d := by
  have hn1 : 1 ≤ n := by omega
  let P : ℝ := (n : ℝ) * D + 1
  have hP0 : 0 ≤ P := by positivity
  let coord : Fin n ⊕ Fin n → ℝ := fun x ↦
    match x with
    | Sum.inl i => 1 + (i.val : ℝ) * D
    | Sum.inr j => if j.val = 0 then 0 else 1 + (j.val : ℝ) * D
  have hcoord_bounds : ∀ x, 0 ≤ coord x ∧ coord x ≤ P := by
    intro x
    cases x with
    | inl i =>
      refine ⟨by positivity, ?_⟩
      have hi : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt.le
      simp only [coord, P]
      nlinarith
    | inr j =>
      simp only [coord, P]
      split_ifs
      · exact ⟨le_rfl, hP0⟩
      · have hj : (j.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast j.isLt.le
        exact ⟨by positivity, by nlinarith⟩
  let d : PseudoMetricSpace (Fin n ⊕ Fin n) :=
    mkPseudoMetricSpace
      (fun x y ↦ circleDist P (coord x) (coord y))
      (fun x ↦ circleDist_self hP0)
      (fun x y ↦ circleDist_comm P (coord x) (coord y))
      (fun x y z ↦ circleDist_triangle (hcoord_bounds x).1 (hcoord_bounds x).2
        (hcoord_bounds y).1 (hcoord_bounds y).2 (hcoord_bounds z).1 (hcoord_bounds z).2)
  let M : Equiv.Perm (Fin n) := (cyclicPred n hn1).symm
  refine ⟨d, M, ?_⟩
  -- Step 1: Every agent has distance ≥ 1 to b_0, with equality at a_0.
  have hdist_b0 : ∀ a : Fin n, 1 ≤ agentDist d a ⟨0, hn1⟩ := by
    intro a
    rw [agentDist_mkPseudoMetricSpace]
    simp only [circleDist, coord, ↓reduceIte, sub_zero]
    have ha0 : 0 ≤ 1 + (a.val : ℝ) * D := by positivity
    rw [abs_of_nonneg ha0]
    have ha_le : (a.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast a.isLt
    have hrem : 1 ≤ P - (1 + (a.val : ℝ) * D) := by
      simp only [P]
      nlinarith
    exact le_min (by nlinarith) hrem
  have hdist_diag0 : agentDist d ⟨0, hn1⟩ ⟨0, hn1⟩ = 1 := by
    rw [agentDist_mkPseudoMetricSpace]
    simp only [circleDist, coord, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, sub_zero,
      abs_one, P]
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact min_eq_left (by nlinarith)
  have hdist_diag_pos : ∀ a : Fin n, a ≠ ⟨0, hn1⟩ → agentDist d a a = 0 := by
    intro a ha
    have ha0 : a.val ≠ 0 := fun h ↦ ha (Fin.ext h)
    rw [agentDist_mkPseudoMetricSpace]
    simp only [coord, ha0, ↓reduceIte]
    exact circleDist_self hP0
  -- Step 2: Optimal max-cost and optimal sum-cost are both 1.
  have hopt1 : optTopKCost 1 d = 1 := by
    apply le_antisymm
    · refine (optTopKCost_le 1 d 1).trans ?_
      rw [topKCost_one_le_iff hn1]
      intro a
      by_cases ha : a = ⟨0, hn1⟩
      · subst ha; simp [hdist_diag0]
      · simp [hdist_diag_pos a ha]
    · rw [le_optTopKCost_iff]
      intro M'
      have h1 := hdist_b0 (M'.symm ⟨0, hn1⟩)
      have h2 := agentDist_le_topKCost_one hn1 d M' (M'.symm ⟨0, hn1⟩)
      rw [Equiv.apply_symm_apply] at h2
      exact h1.trans h2
  have hoptn : optTopKCost n d = 1 := by
    apply le_antisymm
    · refine (optTopKCost_le n d 1).trans ?_
      rw [topKCost_self_eq_sum]
      have hsplit := (Finset.add_sum_erase Finset.univ (fun a : Fin n ↦ agentDist d a a)
        (Finset.mem_univ ⟨0, hn1⟩)).symm
      change ∑ a : Fin n, agentDist d a a ≤ 1
      rw [hsplit, hdist_diag0]
      have hzero : ∑ a ∈ Finset.univ.erase ⟨0, hn1⟩, agentDist d a a = 0 :=
        Finset.sum_eq_zero (fun a ha ↦ hdist_diag_pos a (Finset.ne_of_mem_erase ha))
      linarith
    · rw [le_optTopKCost_iff]
      intro M'
      have h1 := hdist_b0 (M'.symm ⟨0, hn1⟩)
      have h2 := agentDist_le_topKCost_one hn1 d M' (M'.symm ⟨0, hn1⟩)
      rw [Equiv.apply_symm_apply] at h2
      have h3 := topKCost_mono_k hn1 d M'
      exact (h1.trans h2).trans h3
  -- Step 3: Under M(a_t) = b_{t+1 mod n}, every agent has distance D.
  have hM_dist : ∀ a : Fin n, agentDist d a (M a) = D := by
    intro a
    rw [agentDist_mkPseudoMetricSpace]
    have hMval : (M a).val = (a.val + 1) % n := rfl
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    by_cases hlast : a.val + 1 = n
    · have hM0 : (M a).val = 0 := by rw [hMval, hlast, Nat.mod_self]
      simp only [circleDist, coord, hM0, ↓reduceIte, sub_zero, P]
      have ha_eq : (a.val : ℝ) = (n : ℝ) - 1 := by
        have : (a.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hlast
        linarith
      rw [ha_eq, abs_of_nonneg (by nlinarith)]
      have hsub : (n : ℝ) * D + 1 - (1 + ((n : ℝ) - 1) * D) = D := by ring
      rw [hsub]
      exact min_eq_right (by nlinarith)
    · have hlt : a.val + 1 < n := by omega
      have hMne : (M a).val ≠ 0 := by rw [hMval, Nat.mod_eq_of_lt hlt]; omega
      have hMeq : ((M a).val : ℝ) = (a.val : ℝ) + 1 := by
        rw [hMval, Nat.mod_eq_of_lt hlt]
        push_cast
        rfl
      simp only [circleDist, coord, hMne, ↓reduceIte, hMeq, P]
      have hdiff : 1 + (a.val : ℝ) * D - (1 + ((a.val : ℝ) + 1) * D) = -D := by ring
      rw [hdiff, abs_neg, abs_of_pos (by linarith)]
      exact min_eq_left (by nlinarith)
  have hcost1 : topKCost 1 d M = D := by
    apply le_antisymm
    · rw [topKCost_one_le_iff hn1]
      intro a
      exact le_of_eq (hM_dist a)
    · rw [← hM_dist ⟨0, hn1⟩]
      exact agentDist_le_topKCost_one hn1 d M ⟨0, hn1⟩
  have hcostn : topKCost n d M = (n : ℝ) * D := by
    rw [topKCost_self_eq_sum]
    simp [hM_dist]
  -- Step 4: Compare distortions.
  have hopt1_pos : 0 < optTopKCost 1 d := by rw [hopt1]; norm_num
  have hoptn_pos : 0 < optTopKCost n d := by rw [hoptn]; norm_num
  have hd1_eq : topKDistortion 1 M d = ENNReal.ofReal (topKCost 1 d M / optTopKCost 1 d) :=
    topKDistortion_eq_ofReal_div hopt1_pos
  have hdn_eq : topKDistortion n M d = ENNReal.ofReal (topKCost n d M / optTopKCost n d) :=
    topKDistortion_eq_ofReal_div hoptn_pos
  refine ⟨hopt1_pos, hoptn_pos, hd1_eq ▸ ENNReal.ofReal_ne_top, hdn_eq ▸ ENNReal.ofReal_ne_top, ?_⟩
  rw [hd1_eq, hdn_eq, hopt1, hoptn, div_one, div_one, hcost1, hcostn,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]

/-- **Proposition 3.2 (`prop:small-max-large-sum`, `main.tex:198-203`)**:
for every `n ≥ 2`, there exist a metric `d` (with strictly positive optimal costs and finite
distortions) and a perfect matching `M` such that
`n * distortion_1(M, d) ≤ distortion_n(M, d)`. -/
theorem exists_small_max_large_sum {n : ℕ} (hn : 2 ≤ n) :
    ∃ (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Equiv.Perm (Fin n)),
      0 < optTopKCost 1 d ∧ 0 < optTopKCost n d ∧
      topKDistortion 1 M d ≠ ⊤ ∧ topKDistortion n M d ≠ ⊤ ∧
      (n : ℝ≥0∞) * topKDistortion 1 M d ≤ topKDistortion n M d :=
  exists_small_max_large_sum_of_param hn (D := 2) (by norm_num)

/-! ### Proposition 3.3 (`prop:distortion-fairness-bounds`) -/

private theorem topKDistortion_le_mul_one {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (M : Equiv.Perm (Fin n))
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) :
    topKDistortion k M d ≤ (n : ℝ≥0∞) * topKDistortion 1 M d := by
  by_cases htop : topKDistortion 1 M d = ⊤
  · rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr (by omega))]
    exact le_top
  · set D₁ : ℝ := (topKDistortion 1 M d).toReal
    have hD₁ : 0 ≤ D₁ := ENNReal.toReal_nonneg
    have hD₁_eq : ENNReal.ofReal D₁ = topKDistortion 1 M d := ENNReal.ofReal_toReal htop
    have h1 : topKCost 1 d M ≤ D₁ * optTopKCost 1 d :=
      (topKDistortion_le_ofReal_iff hD₁).mp hD₁_eq.ge
    rw [← hD₁_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      topKDistortion_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg n) hD₁)]
    obtain ⟨Moptk, hMoptk⟩ := exists_optTopKCost k d
    calc
      topKCost k d M ≤ (k : ℝ) * topKCost 1 d M := topKCost_le_mul_one hn k d M
      _ ≤ (n : ℝ) * topKCost 1 d M :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) (topKCost_nonneg 1 d M)
      _ ≤ (n : ℝ) * (D₁ * optTopKCost 1 d) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * (D₁ * topKCost 1 d Moptk) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (optTopKCost_le 1 d Moptk) hD₁) (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * (D₁ * topKCost k d Moptk) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (topKCost_mono_k hk1 d Moptk) hD₁) (Nat.cast_nonneg n)
      _ = ((n : ℝ) * D₁) * optTopKCost k d := by rw [hMoptk]; ring

private theorem topKDistortion_le_mul_sum {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (M : Equiv.Perm (Fin n))
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) :
    topKDistortion k M d ≤ (n : ℝ≥0∞) * topKDistortion n M d := by
  by_cases htop : topKDistortion n M d = ⊤
  · rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr (by omega))]
    exact le_top
  · set Dₙ : ℝ := (topKDistortion n M d).toReal
    have hDₙ : 0 ≤ Dₙ := ENNReal.toReal_nonneg
    have hDₙ_eq : ENNReal.ofReal Dₙ = topKDistortion n M d := ENNReal.ofReal_toReal htop
    have hn_le : topKCost n d M ≤ Dₙ * optTopKCost n d :=
      (topKDistortion_le_ofReal_iff hDₙ).mp hDₙ_eq.ge
    rw [← hDₙ_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      topKDistortion_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg n) hDₙ)]
    obtain ⟨Mopt1, hMopt1⟩ := exists_optTopKCost 1 d
    obtain ⟨Moptk, hMoptk⟩ := exists_optTopKCost k d
    calc
      topKCost k d M ≤ topKCost n d M := topKCost_mono_k hkn d M
      _ ≤ Dₙ * optTopKCost n d := hn_le
      _ ≤ Dₙ * topKCost n d Mopt1 := mul_le_mul_of_nonneg_left (optTopKCost_le n d Mopt1) hDₙ
      _ ≤ Dₙ * ((n : ℝ) * topKCost 1 d Mopt1) :=
        mul_le_mul_of_nonneg_left (topKCost_le_mul_one hn n d Mopt1) hDₙ
      _ = Dₙ * ((n : ℝ) * optTopKCost 1 d) := by rw [hMopt1]
      _ ≤ Dₙ * ((n : ℝ) * topKCost 1 d Moptk) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (optTopKCost_le 1 d Moptk) (Nat.cast_nonneg n)) hDₙ
      _ ≤ Dₙ * ((n : ℝ) * topKCost k d Moptk) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (topKCost_mono_k hk1 d Moptk) (Nat.cast_nonneg n)) hDₙ
      _ = ((n : ℝ) * Dₙ) * optTopKCost k d := by rw [hMoptk]; ring

/-- **Proposition 3.3, part 1 (`prop:distortion-fairness-bounds`, `main.tex:208-212`)**:
for any `n ≥ 1`, pseudometric `d`, and perfect matching `M`,
`fairness(M, d) ≤ n * min(distortion_1(M, d), distortion_n(M, d))`. -/
theorem fairnessRatio_le_mul_min_distortion {n : ℕ} (hn : 1 ≤ n)
    (M : Equiv.Perm (Fin n)) (d : PseudoMetricSpace (Fin n ⊕ Fin n)) :
    fairnessRatio M d ≤ (n : ℝ≥0∞) * min (topKDistortion 1 M d) (topKDistortion n M d) := by
  rw [fairnessRatio_le_iff]
  intro k hk1 hkn
  rcases le_total (topKDistortion 1 M d) (topKDistortion n M d) with h | h
  · rw [min_eq_left h]
    exact topKDistortion_le_mul_one hn hk1 hkn M d
  · rw [min_eq_right h]
    exact topKDistortion_le_mul_sum hn hk1 hkn M d

/-- **Proposition 3.3, part 2 (`prop:distortion-fairness-bounds`, `main.tex:213-216`)**:
for any `n ≥ 1`, ordinal instance `σ`, and perfect matching `M`,
`fairness(M, σ) ≤ n * min(distortion_1(M, σ), distortion_n(M, σ))`. -/
theorem worstCaseFairnessRatio_le_mul_min_distortion {n : ℕ} (hn : 1 ≤ n)
    (M : Equiv.Perm (Fin n)) (σ : Profile n) :
    worstCaseFairnessRatio M σ ≤
      (n : ℝ≥0∞) * min (worstCaseTopKDistortion 1 M σ) (worstCaseTopKDistortion n M σ) := by
  rw [worstCaseFairnessRatio_le_iff]
  intro d hd
  refine (fairnessRatio_le_mul_min_distortion hn M d).trans ?_
  gcongr
  · exact le_worstCaseTopKDistortion hd
  · exact le_worstCaseTopKDistortion hd

end Papers.arxiv_2510_05460
