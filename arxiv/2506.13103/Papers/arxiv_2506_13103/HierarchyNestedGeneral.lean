module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "Descriptions of Cantor
   Sets: A Set-Theoretic Survey and Open Problems", arXiv:2506.13103,
   https://arxiv.org/abs/2506.13103, DOI: https://doi.org/10.69882/adba.chf.2026071. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13103.Representations

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Nested and General Cantor Set Hierarchy Relations

This module formalizes the upper half of Section 2.6 (`\label{2.6.HRPD}`, Equation
`\label{eq:hierarchy}`) of Mohsen Soltanifar, *Descriptions of Cantor Sets: A Set-Theoretic Survey
and Open Problems* (`arXiv:2506.13103`), establishing the inclusions and strict separations:
$$\text{General} \;\supsetneq\; \text{Nested} \;\supsetneq\; \text{IFS}.$$

## Main declarations

- `superExpNestedData`, `exists_isNestedCantorSet_not_isIFSCantorSet`: strictness
  $\text{Nested} \supsetneq \text{IFS}$ via a binary nested construction with stage-$n$ interval
  width $3^{-n^2}$.
- `IsNestedCantorSet.toGeneral`: every nested Cantor set containing $\{0, 1\}$ admits a general
  representation by excising a countable pairwise-disjoint family of open subintervals of `[0, 1]`.
- `exists_isGeneralCantorSet_not_isNestedCantorSet`: strictness
  $\text{General} \supsetneq \text{Nested}$ via the full interval `[0, 1]`.

## Source correspondence

- `preprintarticle.tex`:
  - Section 2.6: all declarations in this module.
-/

public section

namespace Papers.arxiv_2506_13103

open Set Filter Topology Metric

/-! ### 1. Strictness: Nested ⊋ IFS -/

section NestedStrictIFS

private lemma nat_le_sq (n : ℕ) : n ≤ n ^ 2 := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [sq]
    nlinarith

private noncomputable def superExpWidth (n : ℕ) : ℝ :=
  (1 / 3 : ℝ) ^ (n ^ 2)

private lemma superExpWidth_pos (n : ℕ) : 0 < superExpWidth n := by
  dsimp only [superExpWidth]
  positivity

private lemma superExpWidth_step (n : ℕ) :
    2 * superExpWidth (n + 1) < superExpWidth n := by
  dsimp only [superExpWidth]
  have hpow : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
  rw [hpow, pow_add]
  have hle : (1 / 3 : ℝ) ^ (2 * n + 1) ≤ (1 / 3 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (n ^ 2) := by positivity
  simp only [pow_one] at hle
  nlinarith

private noncomputable def superExpEndpoints : ℕ → ℕ → ℝ × ℝ
  | 0, _ => (0, 1)
  | n + 1, k =>
      let p := superExpEndpoints n (k / 2)
      if k % 2 = 0 then (p.1, p.1 + superExpWidth (n + 1))
      else (p.2 - superExpWidth (n + 1), p.2)

private lemma superExpEndpoints_diff (n k : ℕ) :
    (superExpEndpoints n k).2 - (superExpEndpoints n k).1 = superExpWidth n := by
  induction n generalizing k with
  | zero => simp [superExpEndpoints, superExpWidth]
  | succ n _ =>
    dsimp only [superExpEndpoints]
    split_ifs <;> ring

private lemma superExpEndpoints_child_subset (n k : ℕ) :
    Icc (superExpEndpoints (n + 1) k).1 (superExpEndpoints (n + 1) k).2 ⊆
      Icc (superExpEndpoints n (k / 2)).1 (superExpEndpoints n (k / 2)).2 := by
  have hdiff := superExpEndpoints_diff n (k / 2)
  have hstep := superExpWidth_step n
  have hwpos := superExpWidth_pos (n + 1)
  intro x hx
  dsimp only [superExpEndpoints] at hx
  split_ifs at hx <;> simp only [mem_Icc] at hx ⊢ <;>
    refine ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩

private lemma superExpEndpoints_mem_Icc :
    ∀ (n k : ℕ), Icc (superExpEndpoints n k).1 (superExpEndpoints n k).2 ⊆ Icc (0 : ℝ) 1
  | 0, _ => by simp [superExpEndpoints]
  | n + 1, k =>
      Subset.trans (superExpEndpoints_child_subset n k) (superExpEndpoints_mem_Icc n (k / 2))

private lemma superExpEndpoints_strictOrder :
    ∀ (n j k : ℕ), j < k → k < 2 ^ n →
      (superExpEndpoints n j).2 < (superExpEndpoints n k).1
  | 0, j, k, hjk, hk => by simp at hk; omega
  | n + 1, j, k, hjk, hk => by
    have hk_half : k / 2 < 2 ^ n := by
      rw [pow_succ'] at hk
      omega
    rcases lt_or_eq_of_le (Nat.div_le_div_right hjk.le : j / 2 ≤ k / 2) with hdiv | hdiv
    · have hih := superExpEndpoints_strictOrder n (j / 2) (k / 2) hdiv hk_half
      have hle_j : (superExpEndpoints (n + 1) j).1 ≤ (superExpEndpoints (n + 1) j).2 := by
        linarith [superExpEndpoints_diff (n + 1) j, superExpWidth_pos (n + 1)]
      have hle_k : (superExpEndpoints (n + 1) k).1 ≤ (superExpEndpoints (n + 1) k).2 := by
        linarith [superExpEndpoints_diff (n + 1) k, superExpWidth_pos (n + 1)]
      have hj_le : (superExpEndpoints (n + 1) j).2 ≤ (superExpEndpoints n (j / 2)).2 :=
        (mem_Icc.mp (superExpEndpoints_child_subset n j (right_mem_Icc.mpr hle_j))).2
      have hk_ge : (superExpEndpoints n (k / 2)).1 ≤ (superExpEndpoints (n + 1) k).1 :=
        (mem_Icc.mp (superExpEndpoints_child_subset n k (left_mem_Icc.mpr hle_k))).1
      linarith
    · have hj0 : j % 2 = 0 := by omega
      have hk0 : ¬ k % 2 = 0 := by omega
      have hdiff := superExpEndpoints_diff n (k / 2)
      have hstep := superExpWidth_step n
      dsimp only [superExpEndpoints]
      rw [hdiv]
      simp only [hj0, hk0, ↓reduceIte]
      linarith

/-- Binary nested Cantor construction with stage-$n$ interval width $3^{-n^2}$, yielding a nested
Cantor set that is not an affine IFS attractor (`Section 2.6`). -/
noncomputable def superExpNestedData : NestedCantorData where
  s n := 2 ^ n
  s_zero := rfl
  s_strictMono _ _ h := Nat.pow_lt_pow_right (by decide) h
  left n k := (superExpEndpoints n k).1
  right n k := (superExpEndpoints n k).2
  left_zero := rfl
  right_zero := rfl
  le_endpoint n k _ := by linarith [superExpEndpoints_diff n k, superExpWidth_pos n]
  mem_Icc n k _ := superExpEndpoints_mem_Icc n k
  strictOrder n j k hjk hk := superExpEndpoints_strictOrder n j k hjk hk
  child_subset_parent n k hk :=
    ⟨k / 2, by omega, superExpEndpoints_child_subset n k⟩
  parent_has_child n j hj :=
    ⟨2 * j, by omega, by simpa using superExpEndpoints_child_subset n (2 * j)⟩
  diam_tendsto ε hε := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
    refine ⟨N, fun n hn k _ ↦ ?_⟩
    rw [superExpEndpoints_diff, superExpWidth]
    have hnsq : N ≤ n ^ 2 := le_trans hn (nat_le_sq n)
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnsq) hN

private lemma superExpEndpoints_zero_left :
    ∀ n : ℕ, (superExpEndpoints n 0).1 = 0
  | 0 => rfl
  | n + 1 => by simp [superExpEndpoints, superExpEndpoints_zero_left n]

private lemma superExpEndpoints_zero_right (n : ℕ) :
    (superExpEndpoints n 0).2 = superExpWidth n := by
  have := superExpEndpoints_diff n 0
  rw [superExpEndpoints_zero_left n, sub_zero] at this
  exact this

private lemma superExpEndpoints_right_child_right (m : ℕ) :
    ∀ d : ℕ, (superExpEndpoints (m + 1 + d) (2 ^ (d + 1) - 1)).2 = superExpWidth m
  | 0 => by
    simp [superExpEndpoints, superExpEndpoints_zero_right m]
  | d + 1 => by
    have hpos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
    have hk_eq : 2 ^ (d + 2) - 1 = 2 * (2 ^ (d + 1) - 1) + 1 := by
      rw [pow_succ']
      omega
    have hdiv : (2 ^ (d + 2) - 1) / 2 = 2 ^ (d + 1) - 1 := by omega
    have hmod : (2 ^ (d + 2) - 1) % 2 ≠ 0 := by omega
    have hstep_idx : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
    rw [hstep_idx]
    dsimp only [superExpEndpoints]
    rw [ite_eq_right hmod, hdiv]
    exact superExpEndpoints_right_child_right m d

private lemma superExpWidth_mem_limitSet (m : ℕ) :
    superExpWidth m ∈ superExpNestedData.limitSet := by
  rw [superExpNestedData.limitSet_def, mem_iInter]
  intro n
  rw [superExpNestedData.stageSet_def, mem_iUnion₂]
  simp only [Finset.mem_range]
  by_cases hnm : n ≤ m
  · refine ⟨0, Nat.pow_pos (by decide), ?_⟩
    dsimp only [superExpNestedData]
    rw [superExpEndpoints_zero_left, superExpEndpoints_zero_right, mem_Icc]
    refine ⟨(superExpWidth_pos m).le, ?_⟩
    dsimp only [superExpWidth]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_left hnm 2)
  · push Not at hnm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hnm)
    have hlt_pow : 2 ^ (d + 1) - 1 < 2 ^ (m.succ + d) := by
      have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (d + 1) ≤ 2 ^ (m.succ + d) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    refine ⟨2 ^ (d + 1) - 1, hlt_pow, ?_⟩
    dsimp only [superExpNestedData]
    have hright : (superExpEndpoints (m.succ + d) (2 ^ (d + 1) - 1)).2 = superExpWidth m :=
      superExpEndpoints_right_child_right m d
    have hdiff := superExpEndpoints_diff (m.succ + d) (2 ^ (d + 1) - 1)
    have hwpos := superExpWidth_pos (m.succ + d)
    rw [mem_Icc, hright]
    refine ⟨by linarith, le_rfl⟩

private lemma superExp_gap_empty (n : ℕ) :
    Disjoint superExpNestedData.limitSet
      (Ioo (superExpWidth (n + 1)) ((1 / 3 : ℝ) ^ (n ^ 2 + 1))) := by
  rw [disjoint_left]
  intro x hx hxIoo
  simp only [mem_Ioo] at hxIoo
  have hx_stage : x ∈ superExpNestedData.stageSet (n + 1) := by
    rw [superExpNestedData.limitSet_def, mem_iInter] at hx
    exact hx (n + 1)
  rw [superExpNestedData.stageSet_def, mem_iUnion₂] at hx_stage
  rcases hx_stage with ⟨k, hk, hxk⟩
  have hk_lt : k < 2 ^ (n + 1) := Finset.mem_range.mp hk
  dsimp only [superExpNestedData] at hxk
  rw [mem_Icc] at hxk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [superExpEndpoints_zero_right] at hxk
    linarith [hxIoo.1, hxk.2]
  · have hleft1 : (1 / 3 : ℝ) ^ (n ^ 2 + 1) ≤ (superExpEndpoints (n + 1) 1).1 := by
      dsimp only [superExpEndpoints]
      simp only [Nat.reduceDiv, Nat.reduceMod, one_ne_zero, ↓reduceIte,
        superExpEndpoints_zero_right, superExpWidth]
      have hwn : (1 / 3 : ℝ) ^ (n ^ 2) = 3 * (1 / 3 : ℝ) ^ (n ^ 2 + 1) := by
        rw [pow_succ']
        ring
      have hexp : n ^ 2 + 1 ≤ (n + 1) ^ 2 := by
        calc
          n ^ 2 + 1 ≤ n ^ 2 + 2 * n + 1 := by omega
          _ = (n + 1) ^ 2 := by ring
      have hwn1 : (1 / 3 : ℝ) ^ ((n + 1) ^ 2) ≤ (1 / 3 : ℝ) ^ (n ^ 2 + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      have hpos : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (n ^ 2 + 1) := by positivity
      linarith
    have hle_k : (superExpEndpoints (n + 1) 1).1 ≤ (superExpEndpoints (n + 1) k).1 := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkpos) with rfl | h1k
      · exact le_rfl
      · linarith [superExpEndpoints_strictOrder (n + 1) 1 k h1k hk_lt,
          superExpEndpoints_diff (n + 1) 1, superExpWidth_pos (n + 1)]
    linarith [hxIoo.2, hxk.1]

/-- Strictness $\text{Nested} \supsetneq \text{IFS}$ (`Section 2.6`):
the limit set of `superExpNestedData` is a nested Cantor set that is not an affine IFS attractor. -/
theorem exists_isNestedCantorSet_not_isIFSCantorSet :
    ∃ Γ : Set ℝ, IsNestedCantorSet Γ ∧ ¬ IsIFSCantorSet Γ := by
  refine ⟨superExpNestedData.limitSet, ⟨superExpNestedData, rfl⟩, ?_⟩
  rw [isIFSCantorSet_def]
  rintro ⟨F, hΓ⟩
  have h1_mem : (1 : ℝ) ∈ F.attractor := by
    rw [← hΓ]
    simpa [superExpWidth] using superExpWidth_mem_limitSet 0
  have hsub01 : F.attractor ⊆ Icc (0 : ℝ) 1 := by
    rw [AffineIFS.attractor_def]
    exact iInter_subset _ 0
  have hex_pos : ∃ k : Fin F.numMaps,
      (F.maps k).shift = 0 ∧ 0 < (F.maps k).ratio := by
    by_contra! hall
    let Spos : Finset (Fin F.numMaps) := Finset.univ.filter (fun k ↦ 0 < (F.maps k).shift)
    by_cases hS : Spos.Nonempty
    · let cmin := Spos.inf' hS (fun k ↦ (F.maps k).shift)
      have hcmin_pos : 0 < cmin := by
        rw [Finset.lt_inf'_iff]
        intro k hk
        exact (Finset.mem_filter.mp hk).2
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hcmin_pos (by norm_num : (1 / 3 : ℝ) < 1)
      have hwm_lt : superExpWidth m < cmin := by
        dsimp only [superExpWidth]
        exact lt_of_le_of_lt
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (nat_le_sq m)) hm
      have hwm_mem : superExpWidth m ∈ F.attractor := hΓ ▸ superExpWidth_mem_limitSet m
      rw [← F.attractor_invariant, F.hutchinson_def, mem_iUnion] at hwm_mem
      rcases hwm_mem with ⟨k, y, hy, hky⟩
      rw [AffineContraction.apply_eq] at hky
      rcases eq_or_lt_of_le (F.maps k).shift_nonneg with hsh0 | hsh_pos
      · have hr0 : (F.maps k).ratio = 0 :=
          le_antisymm (hall k hsh0.symm) (F.maps k).ratio_nonneg
        rw [hr0, ← hsh0, zero_mul, add_zero] at hky
        linarith [superExpWidth_pos m]
      · have hkS : k ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsh_pos⟩
        have hc_le : cmin ≤ (F.maps k).shift := Finset.inf'_le _ hkS
        have hy0 : 0 ≤ y := (hsub01 hy).1
        have hprod0 : 0 ≤ (F.maps k).ratio * y := mul_nonneg (F.maps k).ratio_nonneg hy0
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h1_inv := h1_mem
      rw [← F.attractor_invariant, F.hutchinson_def, mem_iUnion] at h1_inv
      rcases h1_inv with ⟨k, y, _, hky⟩
      have hsh0 : (F.maps k).shift = 0 := by
        by_contra hne
        have hpos : 0 < (F.maps k).shift := lt_of_le_of_ne (F.maps k).shift_nonneg (Ne.symm hne)
        have : k ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩
        rw [hS] at this
        exact Finset.notMem_empty k this
      have hr0 : (F.maps k).ratio = 0 :=
        le_antisymm (hall k hsh0) (F.maps k).ratio_nonneg
      rw [AffineContraction.apply_eq, hr0, hsh0] at hky
      norm_num at hky
  obtain ⟨k₁, hk₁_shift, hk₁_pos⟩ := hex_pos
  set r := (F.maps k₁).ratio
  have hr_lt1 : r < 1 := (F.maps k₁).ratio_lt_one
  have hr_pow_mem : ∀ m : ℕ, r ^ m ∈ F.attractor := by
    intro m
    induction m with
    | zero => simpa using h1_mem
    | succ m ih =>
      rw [← F.attractor_invariant, F.hutchinson_def, mem_iUnion]
      refine ⟨k₁, r ^ m, ih, ?_⟩
      rw [AffineContraction.apply_eq, hk₁_shift, add_zero, pow_succ']
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hk₁_pos (by norm_num : (1 / 9 : ℝ) < 1)
  have h19 : ((1 / 9 : ℝ) ^ n) = (1 / 3 : ℝ) ^ (2 * n) := by
    rw [pow_mul]
    norm_num
  rw [h19] at hn
  let thresh := (1 / 3 : ℝ) ^ (n ^ 2 + 1)
  have hthresh_pos : 0 < thresh := by dsimp only [thresh]; positivity
  have hex_m : ∃ m : ℕ, r ^ m < thresh := exists_pow_lt_of_lt_one hthresh_pos hr_lt1
  let m := Nat.find hex_m
  have hm_lt : r ^ m < thresh := Nat.find_spec hex_m
  have hm_pos : 1 ≤ m := by
    by_contra! hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, pow_zero] at hm_lt
    have hth1 : thresh ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hm_prev : thresh ≤ r ^ (m - 1) := by
    by_contra! hlt
    exact Nat.find_min hex_m (by omega : m - 1 < m) hlt
  have hrm_gt : superExpWidth (n + 1) < r ^ m := by
    have hsplit : m = (m - 1) + 1 := by omega
    rw [hsplit, pow_succ']
    have hwn1 : superExpWidth (n + 1) = (1 / 3 : ℝ) ^ (2 * n) * thresh := by
      dsimp only [superExpWidth, thresh]
      rw [← pow_add]
      congr 1
      ring
    rw [hwn1]
    nlinarith [show (0 : ℝ) < (1 / 3 : ℝ) ^ (2 * n) by positivity]
  have hrm_lim : r ^ m ∈ superExpNestedData.limitSet := hΓ ▸ hr_pow_mem m
  exact disjoint_left.mp (superExp_gap_empty n) hrm_lim ⟨hrm_gt, hm_lt⟩

end NestedStrictIFS

/-! ### 2. Inclusion: Nested → General -/

section NestedToGeneral

private noncomputable def openCompLeft (U : Set ℝ) (x : ℝ) : ℝ :=
  sInf {y : ℝ | Icc y x ⊆ U}

private noncomputable def openCompRight (U : Set ℝ) (x : ℝ) : ℝ :=
  sSup {y : ℝ | Icc x y ⊆ U}

private lemma openComp_bddBelow {U : Set ℝ} (hU_sub : U ⊆ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ U) :
    BddBelow {y : ℝ | Icc y x ⊆ U} := by
  refine ⟨0, fun y hy ↦ ?_⟩
  by_cases hyx : y ≤ x
  · exact (hU_sub (hy (left_mem_Icc.mpr hyx))).1.le
  · linarith [(hU_sub hx).1]

private lemma openComp_bddAbove {U : Set ℝ} (hU_sub : U ⊆ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ U) :
    BddAbove {y : ℝ | Icc x y ⊆ U} := by
  refine ⟨1, fun y hy ↦ ?_⟩
  by_cases hxy : x ≤ y
  · exact (hU_sub (hy (right_mem_Icc.mpr hxy))).2.le
  · linarith [(hU_sub hx).2]

private lemma openComp_mem_and_subset {U : Set ℝ} (hU_op : IsOpen U)
    (hU_sub : U ⊆ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ U) :
    x ∈ Ioo (openCompLeft U x) (openCompRight U x) ∧
      Ioo (openCompLeft U x) (openCompRight U x) ⊆ U := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_op x hx
  have hsubL : Icc (x - δ / 2) x ⊆ U := by
    intro z hz
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    refine ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsubR : Icc x (x + δ / 2) ⊆ U := by
    intro z hz
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    refine ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hL_lt : openCompLeft U x < x :=
    lt_of_le_of_lt (csInf_le (openComp_bddBelow hU_sub hx) hsubL) (by linarith)
  have hx_lt_R : x < openCompRight U x :=
    lt_of_lt_of_le (by linarith) (le_csSup (openComp_bddAbove hU_sub hx) hsubR)
  refine ⟨⟨hL_lt, hx_lt_R⟩, fun z hz ↦ ?_⟩
  obtain ⟨y₁, hy₁_sub, hy₁_lt⟩ := exists_lt_of_csInf_lt ⟨x, by simpa using hx⟩ hz.1
  obtain ⟨y₂, hy₂_sub, hy₂_gt⟩ := exists_lt_of_lt_csSup ⟨x, by simpa using hx⟩ hz.2
  rcases le_or_gt z x with hzx | hxz
  · exact hy₁_sub ⟨hy₁_lt.le, hzx⟩
  · exact hy₂_sub ⟨hxz.le, hy₂_gt.le⟩

private lemma openCompLeft_not_mem {U : Set ℝ} (hU_op : IsOpen U)
    (hU_sub : U ⊆ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ U) :
    openCompLeft U x ∉ U := by
  intro hL
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_op (openCompLeft U x) hL
  have hmem := (openComp_mem_and_subset hU_op hU_sub hx).1
  let ε := min (δ / 2) ((x - openCompLeft U x) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith [hmem.1])
  have hmid_lt : openCompLeft U x + ε < x := by
    have : ε ≤ (x - openCompLeft U x) / 2 := min_le_right _ _
    linarith [hmem.1]
  obtain ⟨y₁, hy₁_sub, hy₁_lt⟩ := exists_lt_of_csInf_lt ⟨x, by simpa using hx⟩
    (by linarith : openCompLeft U x < openCompLeft U x + ε)
  have hsub_ext : Icc (openCompLeft U x - ε) x ⊆ U := by
    intro z hz
    rcases le_or_gt z (openCompLeft U x + ε) with hle | hgt
    · refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hε_δ : ε ≤ δ / 2 := min_le_left _ _
      refine ⟨by linarith [hz.1], by linarith⟩
    · exact hy₁_sub ⟨by linarith, hz.2⟩
  have hle_sInf : openCompLeft U x ≤ openCompLeft U x - ε :=
    csInf_le (openComp_bddBelow hU_sub hx) hsub_ext
  linarith

private lemma openCompRight_not_mem {U : Set ℝ} (hU_op : IsOpen U)
    (hU_sub : U ⊆ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ U) :
    openCompRight U x ∉ U := by
  intro hR
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_op (openCompRight U x) hR
  have hmem := (openComp_mem_and_subset hU_op hU_sub hx).1
  let ε := min (δ / 2) ((openCompRight U x - x) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith [hmem.2])
  have hmid_gt : x < openCompRight U x - ε := by
    have : ε ≤ (openCompRight U x - x) / 2 := min_le_right _ _
    linarith [hmem.2]
  obtain ⟨y₂, hy₂_sub, hy₂_gt⟩ :=
    exists_lt_of_lt_csSup ⟨x, by simpa using hx⟩
      (by linarith : openCompRight U x - ε < openCompRight U x)
  have hsub_ext : Icc x (openCompRight U x + ε) ⊆ U := by
    intro z hz
    rcases le_or_gt (openCompRight U x - ε) z with hge | hlt
    · refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hε_δ : ε ≤ δ / 2 := min_le_left _ _
      refine ⟨by linarith, by linarith [hz.2]⟩
    · exact hy₂_sub ⟨hz.1, by linarith⟩
  have hge_sSup : openCompRight U x + ε ≤ openCompRight U x :=
    le_csSup (openComp_bddAbove hU_sub hx) hsub_ext
  linarith

private lemma openComp_eq_or_disjoint {U : Set ℝ} (hU_op : IsOpen U)
    (hU_sub : U ⊆ Ioo (0 : ℝ) 1) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    (openCompLeft U x = openCompLeft U y ∧ openCompRight U x = openCompRight U y) ∨
      Disjoint (Ioo (openCompLeft U x) (openCompRight U x))
        (Ioo (openCompLeft U y) (openCompRight U y)) := by
  by_cases hdisj : Disjoint (Ioo (openCompLeft U x) (openCompRight U x))
      (Ioo (openCompLeft U y) (openCompRight U y))
  · exact Or.inr hdisj
  · left
    rw [not_disjoint_iff] at hdisj
    rcases hdisj with ⟨z, hzx, hzy⟩
    have hsubx := (openComp_mem_and_subset hU_op hU_sub hx).2
    have hsuby := (openComp_mem_and_subset hU_op hU_sub hy).2
    have hL : openCompLeft U x = openCompLeft U y := by
      rcases lt_trichotomy (openCompLeft U x) (openCompLeft U y) with hlt | heq | hgt
      · exfalso
        exact openCompLeft_not_mem hU_op hU_sub hy (hsubx ⟨hlt, lt_trans hzy.1 hzx.2⟩)
      · exact heq
      · exfalso
        exact openCompLeft_not_mem hU_op hU_sub hx (hsuby ⟨hgt, lt_trans hzx.1 hzy.2⟩)
    have hR : openCompRight U x = openCompRight U y := by
      rcases lt_trichotomy (openCompRight U x) (openCompRight U y) with hlt | heq | hgt
      · exfalso
        exact openCompRight_not_mem hU_op hU_sub hx (hsuby ⟨lt_trans hzy.1 hzx.2, hlt⟩)
      · exact heq
      · exfalso
        exact openCompRight_not_mem hU_op hU_sub hy (hsubx ⟨lt_trans hzx.1 hzy.2, hgt⟩)
    exact ⟨hL, hR⟩

private lemma isOpen_subset_Ioo_repr {U : Set ℝ} (hU_op : IsOpen U)
    (hU_sub : U ⊆ Ioo (0 : ℝ) 1) :
    ∃ a b : ℕ → ℝ,
      (∀ n, a n ≤ b n) ∧
      (∀ n, Ioo (a n) (b n) ⊆ Icc (0 : ℝ) 1) ∧
      Pairwise (fun m n ↦ Disjoint (Ioo (a m) (b m)) (Ioo (a n) (b n))) ∧
      U = ⋃ n : ℕ, Ioo (a n) (b n) := by
  classical
  obtain ⟨e, he_surj⟩ := exists_surjective_nat ℚ
  let a₀ : ℕ → ℝ := fun n ↦ if ((e n : ℚ) : ℝ) ∈ U then openCompLeft U (e n) else 0
  let b₀ : ℕ → ℝ := fun n ↦ if ((e n : ℚ) : ℝ) ∈ U then openCompRight U (e n) else 0
  let dup : ℕ → Prop := fun n ↦ ∃ m < n, a₀ m = a₀ n ∧ b₀ m = b₀ n
  let a : ℕ → ℝ := fun n ↦ if dup n then 0 else a₀ n
  let b : ℕ → ℝ := fun n ↦ if dup n then 0 else b₀ n
  have ha₀_le : ∀ n, a₀ n ≤ b₀ n := by
    intro n
    dsimp only [a₀, b₀]
    split_ifs with hq
    · have hm := (openComp_mem_and_subset hU_op hU_sub hq).1
      linarith [hm.1, hm.2]
    · exact le_rfl
  have ha₀_sub : ∀ n, Ioo (a₀ n) (b₀ n) ⊆ U := by
    intro n
    dsimp only [a₀, b₀]
    split_ifs with hq
    · exact (openComp_mem_and_subset hU_op hU_sub hq).2
    · simp
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only [a, b]
    split_ifs
    · exact le_rfl
    · exact ha₀_le n
  · intro n
    dsimp only [a, b]
    split_ifs
    · simp
    · exact Subset.trans (ha₀_sub n) (Subset.trans hU_sub fun _ h ↦ ⟨h.1.le, h.2.le⟩)
  · intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    by_cases hdm : dup m
    · simp [a, b, hdm]
    · by_cases hdn : dup n
      · simp [a, b, hdn]
      · dsimp only [a, b]
        simp only [hdm, hdn, ↓reduceIte]
        by_cases hqm : ((e m : ℚ) : ℝ) ∈ U
        · by_cases hqn : ((e n : ℚ) : ℝ) ∈ U
          · have ha₀m : a₀ m = openCompLeft U (e m) :=
              ite_eq_left_iff.mpr fun h ↦ (h hqm).elim
            have hb₀m : b₀ m = openCompRight U (e m) :=
              ite_eq_left_iff.mpr fun h ↦ (h hqm).elim
            have ha₀n : a₀ n = openCompLeft U (e n) :=
              ite_eq_left_iff.mpr fun h ↦ (h hqn).elim
            have hb₀n : b₀ n = openCompRight U (e n) :=
              ite_eq_left_iff.mpr fun h ↦ (h hqn).elim
            rw [ha₀m, hb₀m, ha₀n, hb₀n]
            rcases openComp_eq_or_disjoint hU_op hU_sub hqm hqn with ⟨hL, hR⟩ | hdisj
            · exfalso
              exact hdn ⟨m, hlt, by rw [ha₀m, ha₀n, hL], by rw [hb₀m, hb₀n, hR]⟩
            · exact hdisj
          · simp [a₀, b₀, hqn]
        · simp [a₀, b₀, hqm]
  · ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨hL, hR⟩ := (openComp_mem_and_subset hU_op hU_sub hx).1
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_trans hL hR)
      have hrU : ((r : ℚ) : ℝ) ∈ U :=
        (openComp_mem_and_subset hU_op hU_sub hx).2 ⟨hr1, hr2⟩
      obtain ⟨n₀, he_n₀⟩ := he_surj r
      have hcomp_eq : a₀ n₀ = openCompLeft U x ∧ b₀ n₀ = openCompRight U x := by
        dsimp only [a₀, b₀]
        rw [he_n₀]
        simp only [hrU, ↓reduceIte]
        rcases openComp_eq_or_disjoint hU_op hU_sub hrU hx with h | hdisj
        · exact h
        · exfalso
          exact disjoint_left.mp hdisj
            (openComp_mem_and_subset hU_op hU_sub hrU).1 ⟨hr1, hr2⟩
      have hex : ∃ n : ℕ, a₀ n = openCompLeft U x ∧ b₀ n = openCompRight U x :=
        ⟨n₀, hcomp_eq⟩
      let n := Nat.find hex
      have hn_spec := Nat.find_spec hex
      have hn_not_dup : ¬ dup n := by
        rintro ⟨m, hmn, hmL, hmR⟩
        exact Nat.find_min hex hmn ⟨hmL.trans hn_spec.1, hmR.trans hn_spec.2⟩
      refine ⟨n, ?_⟩
      dsimp only [a, b]
      simp only [hn_not_dup, ↓reduceIte]
      rw [hn_spec.1, hn_spec.2]
      exact ⟨hL, hR⟩
    · rintro ⟨n, hx⟩
      apply ha₀_sub n
      dsimp only [a, b] at hx
      split_ifs at hx
      · simp at hx
      · exact hx

/-- Every nested Cantor set containing `{0, 1}` admits a general representation by excising a
countable pairwise-disjoint family of open subintervals of `[0, 1]`
(`Section 2.6`). -/
theorem IsNestedCantorSet.toGeneral {Γ : Set ℝ} (hΓ : IsNestedCantorSet Γ)
    (h0 : (0 : ℝ) ∈ Γ) (h1 : (1 : ℝ) ∈ Γ) :
    IsGeneralCantorSet Γ := by
  rw [isNestedCantorSet_def] at hΓ
  rcases hΓ with ⟨D, rfl⟩
  have hcl : IsClosed D.limitSet := by
    rw [D.limitSet_def]
    refine isClosed_iInter fun n ↦ ?_
    rw [D.stageSet_def]
    exact isClosed_biUnion_finset fun k _ ↦ isClosed_Icc
  have hsub01 : D.limitSet ⊆ Icc (0 : ℝ) 1 := by
    rw [D.limitSet_def, ← D.stageSet_zero]
    exact iInter_subset _ 0
  let U : Set ℝ := Icc (0 : ℝ) 1 \ D.limitSet
  have hU_op : IsOpen U := by
    have hU_eq : U = Ioo (0 : ℝ) 1 \ D.limitSet := by
      ext x
      simp only [U, Set.mem_sdiff]
      constructor
      · rintro ⟨⟨hx0, hx1⟩, hxD⟩
        refine ⟨⟨?_, ?_⟩, hxD⟩
        · exact lt_of_le_of_ne hx0 (fun h ↦ hxD (h ▸ h0))
        · exact lt_of_le_of_ne hx1 (fun h ↦ hxD (h ▸ h1))
      · rintro ⟨⟨hx0, hx1⟩, hxD⟩
        exact ⟨⟨hx0.le, hx1.le⟩, hxD⟩
    rw [hU_eq]
    exact isOpen_Ioo.sdiff hcl
  have hU_sub : U ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    refine ⟨lt_of_le_of_ne hx.1.1 (fun h ↦ hx.2 (h ▸ h0)),
      lt_of_le_of_ne hx.1.2 (fun h ↦ hx.2 (h ▸ h1))⟩
  obtain ⟨a, b, hab, hsub, hdisj, hU_union⟩ := isOpen_subset_Ioo_repr hU_op hU_sub
  rw [isGeneralCantorSet_def]
  refine ⟨a, b, hab, hsub, hdisj, ?_⟩
  rw [← hU_union]
  exact (sdiff_sdiff_eq_self hsub01).symm

end NestedToGeneral

/-! ### 3. Strictness: General ⊋ Nested -/

section GeneralStrictNested

/-- Strictness $\text{General} \supsetneq \text{Nested}$ (`Section 2.6`):
the full closed interval `[0, 1]` admits a general representation (with empty excised intervals)
but no nested Cantor representation. -/
theorem exists_isGeneralCantorSet_not_isNestedCantorSet :
    ∃ Γ : Set ℝ, IsGeneralCantorSet Γ ∧ ¬ IsNestedCantorSet Γ := by
  refine ⟨Icc (0 : ℝ) 1, ?_, ?_⟩
  · rw [isGeneralCantorSet_def]
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ by simp, fun _ _ _ ↦ by simp, by simp⟩
  · rw [isNestedCantorSet_def]
    rintro ⟨D, hD⟩
    have hs1 : 2 ≤ D.s 1 := by
      have : D.s 0 < D.s 1 := D.s_strictMono (by decide : 0 < 1)
      have := D.s_zero
      omega
    have hgap : D.right 1 0 < D.left 1 1 := D.strictOrder 1 0 1 (by decide : 0 < 1) hs1
    let x := (D.right 1 0 + D.left 1 1) / 2
    have hx0 : 0 ≤ x := by
      have h0 :=
        (mem_Icc.mp (D.mem_Icc 1 0 (by omega) (left_mem_Icc.mpr (D.le_endpoint 1 0 (by omega))))).1
      have hle := D.le_endpoint 1 0 (by omega)
      dsimp only [x]
      linarith
    have hx1 : x ≤ 1 := by
      have h1 :=
        (mem_Icc.mp (D.mem_Icc 1 1 (by omega) (right_mem_Icc.mpr (D.le_endpoint 1 1 (by omega))))).2
      have hle := D.le_endpoint 1 1 (by omega)
      dsimp only [x]
      linarith
    have hxD : x ∈ D.stageSet 1 := by
      have hx_lim : x ∈ D.limitSet := hD ▸ ⟨hx0, hx1⟩
      rw [D.limitSet_def, mem_iInter] at hx_lim
      exact hx_lim 1
    rw [D.stageSet_def 1, mem_iUnion₂] at hxD
    simp only [Finset.mem_range] at hxD
    rcases hxD with ⟨k, hk, hxk⟩
    rw [mem_Icc] at hxk
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · have hk_eq : k = 0 := by omega
      subst hk_eq
      dsimp only [x] at hxk
      linarith [hxk.2]
    · dsimp only [x] at hxk
      linarith [hxk.1]
    · have hgt1 : D.right 1 1 < D.left 1 k := D.strictOrder 1 1 k hk2 hk
      dsimp only [x] at hxk
      linarith [D.le_endpoint 1 1 (by omega), hxk.1]

end GeneralStrictNested

end Papers.arxiv_2506_13103
