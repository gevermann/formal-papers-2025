module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Shifted Quadtrees and Centroid Decomposition for Fat Objects (`arXiv:2504.05861`)

This module formalizes the geometric shifting and quadtree centroid decomposition machinery used
in Section 3.2 (`ssec:fat`, `main.tex:642-765`) of `arXiv:2504.05861`.

## Main results

* `exists_chan_shifts`: Chan's shifting lemma (`2 d + 1` shifts make every pair of bounded
  objects simultaneously `(4 d + 2)`-aligned).
* `exists_quadtree_centroid_partition`: quadtree centroid decomposition for `C`-aligned fat
  objects.
* `project_clique_twoHopSpanner`: projection of a one-sided-clique 2-hop spanner onto
  `intersectionGraph V`.
-/

public section

namespace Papers.arxiv_2504_05861

open SimpleGraph

/-! ### 1. Dyadic Quadtree Cells, Affine Rescaling, and Chan's Shifting Lemma -/

/-- A half-open dyadic quadtree cell `∏ i, [m i * 2^k, (m i + 1) * 2^k)` in `ℝ^d`. -/
@[expose] def dyadicCell {d : ℕ} (k : ℤ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, (m i : ℝ) * (2 : ℝ) ^ k ≤ x i ∧ x i < ((m i + 1 : ℤ) : ℝ) * (2 : ℝ) ^ k}

/-- An object `u ⊆ ℝ^d` is `C`-aligned if either `diam u = 0` or `u` is contained in some dyadic
cell of side length `2^k ≤ C * diam u`. -/
@[expose] def IsAligned {d : ℕ} (C : ℝ) (u : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Metric.diam u = 0 ∨
    ∃ (k : ℤ) (m : Fin d → ℤ), (2 : ℝ) ^ k ≤ C * Metric.diam u ∧ u ⊆ dyadicCell k m

/-- Nesting property of dyadic cells: if `k₁ ≤ k₂`, then `dyadicCell k₁ m₁` is either contained
in or disjoint from `dyadicCell k₂ m₂`. -/
private lemma dyadicCell_subset_or_disjoint {d : ℕ} {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂)
    (m₁ m₂ : Fin d → ℤ) :
    dyadicCell k₁ m₁ ⊆ dyadicCell k₂ m₂ ∨ Disjoint (dyadicCell k₁ m₁) (dyadicCell k₂ m₂) := by
  let s : ℕ := (k₂ - k₁).toNat
  have hs : (k₂ - k₁ : ℤ) = (s : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have h2pow : (2 : ℝ) ^ k₂ = ((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ k₁ := by
    have hk2 : k₂ = (s : ℤ) + k₁ := by omega
    rw [hk2, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_cast
  have h2s_pos : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
  by_cases hall : ∀ i : Fin d, m₁ i / (2 : ℤ) ^ s = m₂ i
  · left
    intro x hx i
    have hxi := hx i
    have hdiv : m₂ i * (2 : ℤ) ^ s ≤ m₁ i ∧ m₁ i + 1 ≤ (m₂ i + 1) * (2 : ℤ) ^ s := by
      have h1 := Int.ediv_mul_le (m₁ i) h2s_pos.ne'
      have h2 := Int.lt_ediv_add_one_mul_self (m₁ i) h2s_pos
      rw [hall i] at h1 h2
      constructor
      · linarith
      · omega
    have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ k₁ := zpow_pos (by norm_num) k₁
    rw [h2pow]
    constructor
    · have hcast : ((m₂ i : ℝ) * ((2 ^ s : ℕ) : ℝ)) ≤ (m₁ i : ℝ) := by exact_mod_cast hdiv.1
      calc (m₂ i : ℝ) * (((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ k₁)
          = ((m₂ i : ℝ) * ((2 ^ s : ℕ) : ℝ)) * (2 : ℝ) ^ k₁ := by ring
        _ ≤ (m₁ i : ℝ) * (2 : ℝ) ^ k₁ := mul_le_mul_of_nonneg_right hcast h2k1_pos.le
        _ ≤ x i := hxi.1
    · have hcast : ((m₁ i + 1 : ℤ) : ℝ) ≤ ((m₂ i + 1 : ℤ) : ℝ) * ((2 ^ s : ℕ) : ℝ) := by
        exact_mod_cast hdiv.2
      calc x i < ((m₁ i + 1 : ℤ) : ℝ) * (2 : ℝ) ^ k₁ := hxi.2
        _ ≤ (((m₂ i + 1 : ℤ) : ℝ) * ((2 ^ s : ℕ) : ℝ)) * (2 : ℝ) ^ k₁ :=
            mul_le_mul_of_nonneg_right hcast h2k1_pos.le
        _ = ((m₂ i + 1 : ℤ) : ℝ) * (((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ k₁) := by ring
  · right
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 := hx1 i
    have h2 := hx2 i
    have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ k₁ := zpow_pos (by norm_num) k₁
    rw [h2pow] at h2
    have hlo : (m₂ i : ℝ) * ((2 ^ s : ℕ) : ℝ) < ((m₁ i + 1 : ℤ) : ℝ) := by
      have : (m₂ i : ℝ) * (((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ k₁) <
          ((m₁ i + 1 : ℤ) : ℝ) * (2 : ℝ) ^ k₁ := lt_of_le_of_lt h2.1 h1.2
      nlinarith
    have hhi : (m₁ i : ℝ) < ((m₂ i + 1 : ℤ) : ℝ) * ((2 ^ s : ℕ) : ℝ) := by
      have : (m₁ i : ℝ) * (2 : ℝ) ^ k₁ <
          ((m₂ i + 1 : ℤ) : ℝ) * (((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ k₁) := lt_of_le_of_lt h1.1 h2.2
      nlinarith
    have hlo_z : m₂ i * (2 : ℤ) ^ s < m₁ i + 1 := by exact_mod_cast hlo
    have hhi_z : m₁ i < (m₂ i + 1) * (2 : ℤ) ^ s := by exact_mod_cast hhi
    have heq : m₁ i / (2 : ℤ) ^ s = m₂ i := by
      have hge : m₂ i ≤ m₁ i / (2 : ℤ) ^ s := by
        rw [Int.le_ediv_iff_mul_le h2s_pos]; omega
      have hlt : m₁ i / (2 : ℤ) ^ s < m₂ i + 1 := by
        rw [Int.ediv_lt_iff_lt_mul h2s_pos]; omega
      omega
    exact hi heq

/-- Each dyadic cell at level `k` is partitioned by its `2^d` children at level `k - 1`. -/
private lemma dyadicCell_eq_iUnion_children {d : ℕ} (k : ℤ) (m : Fin d → ℤ) :
    dyadicCell k m =
      ⋃ (b : Fin d → Bool), dyadicCell (k - 1) (fun i ↦ 2 * m i + if b i then 1 else 0) := by
  have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have hk : k = (k - 1) + 1 := by ring
    conv_lhs => rw [hk, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos (by norm_num) (k - 1)
  ext x
  simp only [Set.mem_iUnion, dyadicCell, Set.mem_ofPred_eq]
  constructor
  · intro hx
    refine ⟨fun i ↦ decide ((2 * (m i : ℝ) + 1) * (2 : ℝ) ^ (k - 1) ≤ x i), fun i ↦ ?_⟩
    have hxi := hx i
    rw [h2k] at hxi
    by_cases hmid : (2 * (m i : ℝ) + 1) * (2 : ℝ) ^ (k - 1) ≤ x i
    · simp only [hmid, decide_true, ↓reduceIte]
      push_cast at hxi ⊢
      constructor
      · linarith
      · linarith
    · simp only [hmid, decide_false, Bool.false_eq_true, ↓reduceIte]
      push Not at hmid
      push_cast at hxi ⊢
      constructor
      · linarith
      · linarith
  · rintro ⟨b, hb⟩ i
    have hbi := hb i
    rw [h2k]
    cases h : b i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hbi <;> push_cast at hbi ⊢
    · constructor <;> linarith
    · constructor <;> linarith

/-- Distinct children of a dyadic cell are pairwise disjoint. -/
private lemma dyadicCell_children_disjoint {d : ℕ} (k : ℤ) (m : Fin d → ℤ)
    {b₁ b₂ : Fin d → Bool} (hne : b₁ ≠ b₂) :
    Disjoint
      (dyadicCell (k - 1) (fun i ↦ 2 * m i + if b₁ i then 1 else 0))
      (dyadicCell (k - 1) (fun i ↦ 2 * m i + if b₂ i then 1 else 0)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos (by norm_num) (k - 1)
  have ⟨i, hi⟩ : ∃ i, b₁ i ≠ b₂ i := by
    by_contra h; push Not at h; exact hne (funext h)
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h1 := hx1 i
  have h2 := hx2 i
  cases hb1 : b₁ i <;> cases hb2 : b₂ i
  · exact hi (by rw [hb1, hb2])
  · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
    push_cast at h1 h2; linarith
  · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
    push_cast at h1 h2; linarith
  · exact hi (by rw [hb1, hb2])

/-- The diameter of a dyadic cell `dyadicCell k m` is at most `(d : ℝ) * (2 : ℝ) ^ k`. -/
private lemma dist_le_of_mem_dyadicCell {d : ℕ} {k : ℤ} {m : Fin d → ℤ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ dyadicCell k m) (hy : y ∈ dyadicCell k m) :
    dist x y ≤ (d : ℝ) * (2 : ℝ) ^ k := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  rw [EuclideanSpace.dist_eq]
  have hsq : ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ ((d : ℝ) * (2 : ℝ) ^ k) ^ 2 := by
    have hterm : ∀ i : Fin d, dist (x i) (y i) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by
      intro i
      have hxi := hx i; have hyi := hy i
      have habs : |x i - y i| ≤ (2 : ℝ) ^ k := by
        rw [abs_le]; push_cast at hxi hyi; constructor <;> linarith
      rw [Real.dist_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∑ i : Fin d, dist (x i) (y i) ^ 2
        ≤ ∑ _i : Fin d, ((2 : ℝ) ^ k) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (d : ℝ) * ((2 : ℝ) ^ k) ^ 2 := by simp
      _ ≤ (d : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 2 := by
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · simp
          · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)
      _ = ((d : ℝ) * (2 : ℝ) ^ k) ^ 2 := by ring
  calc Real.sqrt (∑ i : Fin d, dist (x i) (y i) ^ 2)
      ≤ Real.sqrt (((d : ℝ) * (2 : ℝ) ^ k) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (d : ℝ) * (2 : ℝ) ^ k := Real.sqrt_sq (by positivity)

/-- Affine rescaling and shifting map `x ↦ R⁻¹ • (x - x₀) + τ` in `ℝ^d`. -/
@[expose] noncomputable def affMap {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (τ : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  R⁻¹ • (x - x₀) + τ

lemma affMap_eq_smul_add {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (τ : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    affMap x₀ R τ x = R⁻¹ • (x - x₀) + τ := rfl

lemma affMap_injective {d : ℕ} (x₀ τ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    Function.Injective (affMap x₀ R τ) := by
  intro x y h
  unfold affMap at h
  have h1 : R⁻¹ • (x - x₀) = R⁻¹ • (y - x₀) := add_right_cancel h
  have h2 : x - x₀ = y - x₀ := smul_right_injective _ (inv_ne_zero hR.ne') h1
  exact sub_left_inj.mp h2

private lemma dist_affMap {d : ℕ} (x₀ τ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist (affMap x₀ R τ x) (affMap x₀ R τ y) = R⁻¹ * dist x y := by
  unfold affMap
  rw [dist_add_right, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← dist_eq_norm]

private lemma diam_affMap_image {d : ℕ} (x₀ τ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {u : Set (EuclideanSpace ℝ (Fin d))} (hb : Bornology.IsBounded u) :
    Metric.diam (affMap x₀ R τ '' u) = R⁻¹ * Metric.diam u := by
  have hb' : Bornology.IsBounded (affMap x₀ R τ '' u) := by
    rw [Metric.isBounded_iff] at hb ⊢
    obtain ⟨C, hC⟩ := hb
    refine ⟨R⁻¹ * C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_affMap x₀ τ hR]
    exact mul_le_mul_of_nonneg_left (hC hx hy) (inv_nonneg.mpr hR.le)
  rcases u.eq_empty_or_nonempty with rfl | hne
  · simp
  · apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [dist_affMap x₀ τ hR]
      exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hb hx hy) (inv_nonneg.mpr hR.le)
    · rw [← le_div_iff₀' (inv_pos.mpr hR)]
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      intro x hx y hy
      rw [le_div_iff₀' (inv_pos.mpr hR), ← dist_affMap x₀ τ hR]
      exact Metric.dist_le_diam_of_mem hb' ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- Affine rescaling and shifting preserves `IsFatFamily c` with the exact same constant `c`. -/
lemma isFatFamily_affMap_image {d c : ℕ} (x₀ τ : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} (hfat : IsFatFamily c ℱ) :
    IsFatFamily c ((fun u ↦ affMap x₀ R τ '' u) '' ℱ) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hne, hb⟩ := hfat.1 u hu
    refine ⟨hne.image _, ?_⟩
    rw [Metric.isBounded_iff] at hb ⊢
    obtain ⟨C, hC⟩ := hb
    refine ⟨R⁻¹ * C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_affMap x₀ τ hR]
    exact mul_le_mul_of_nonneg_left (hC hx hy) (inv_nonneg.mpr hR.le)
  · intro a ℓ hℓ
    let a' : Fin d → ℝ := fun i ↦ x₀ i + R * (a i - τ i)
    obtain ⟨Q, hQcard, hQhit⟩ := hfat.2 a' (R * ℓ) (mul_pos hR hℓ)
    classical
    refine ⟨Q.image (affMap x₀ R τ), Finset.card_image_le.trans hQcard, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ hinter hdiam
    obtain ⟨_, ⟨x, hx, rfl⟩, hcube⟩ := hinter
    have hmeet' : (u ∩ {y : EuclideanSpace ℝ (Fin d) |
        ∀ i, a' i ≤ y i ∧ y i ≤ a' i + R * ℓ}).Nonempty := by
      refine ⟨x, hx, fun i ↦ ?_⟩
      have hi := hcube i
      simp only [affMap, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi
      have h1 : a i - τ i ≤ R⁻¹ * (x i - x₀ i) := by linarith
      have h2 : R⁻¹ * (x i - x₀ i) ≤ a i - τ i + ℓ := by linarith
      have h1' := mul_le_mul_of_nonneg_left h1 hR.le
      have h2' := mul_le_mul_of_nonneg_left h2 hR.le
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at h1' h2'
      dsimp only [a']
      constructor <;> linarith
    have hdiam' : R * ℓ ≤ Metric.diam u := by
      rw [diam_affMap_image x₀ τ hR (hfat.1 u hu).2] at hdiam
      have := mul_le_mul_of_nonneg_left hdiam hR.le
      rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at this
    obtain ⟨q, hqQ, hqu⟩ := hQhit u hu hmeet' hdiam'
    exact ⟨affMap x₀ R τ q, Finset.mem_image_of_mem _ hqQ, ⟨q, hqu, rfl⟩⟩

/-- **Chan's Shifting Lemma (1D bad-shift uniqueness)**: for an odd modulus `p ≥ 1`, scale `2^m`,
and interval `[a, b]` with `2^m * (b - a) < 1 / p`, at most one shift `j ∈ Fin p` places an
integer grid point `q / 2^m` inside `(a + j/p, b + j/p]`. -/
private lemma chan_shift_at_most_one_bad {p m : ℕ} (hp_odd : Odd p) {a b : ℝ}
    (hba : (2 : ℝ) ^ m * (b - a) < 1 / (p : ℝ))
    {j₁ j₂ : Fin p}
    (h₁ : ∃ q : ℤ, (2 : ℝ) ^ m * (a + (j₁.1 : ℝ) / p) < (q : ℝ) ∧
      (q : ℝ) ≤ (2 : ℝ) ^ m * (b + (j₁.1 : ℝ) / p))
    (h₂ : ∃ q : ℤ, (2 : ℝ) ^ m * (a + (j₂.1 : ℝ) / p) < (q : ℝ) ∧
      (q : ℝ) ≤ (2 : ℝ) ^ m * (b + (j₂.1 : ℝ) / p)) :
    j₁ = j₂ := by
  have hp_pos : 0 < p := Fin.pos j₁
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  obtain ⟨q₁, hq₁l, hq₁r⟩ := h₁
  obtain ⟨q₂, hq₂l, hq₂r⟩ := h₂
  let c₁ : ℕ := (2 ^ m * j₁.1) / p
  let r₁ : ℕ := (2 ^ m * j₁.1) % p
  let c₂ : ℕ := (2 ^ m * j₂.1) / p
  let r₂ : ℕ := (2 ^ m * j₂.1) % p
  have hdiv₁ : (2 : ℝ) ^ m * ((j₁.1 : ℝ) / p) = (c₁ : ℝ) + (r₁ : ℝ) / p := by
    have hnat : p * c₁ + r₁ = 2 ^ m * j₁.1 := Nat.div_add_mod (2 ^ m * j₁.1) p
    have hcast : (p : ℝ) * (c₁ : ℝ) + (r₁ : ℝ) = (2 : ℝ) ^ m * (j₁.1 : ℝ) := by
      exact_mod_cast hnat
    field_simp [hpR.ne']
    linarith
  have hdiv₂ : (2 : ℝ) ^ m * ((j₂.1 : ℝ) / p) = (c₂ : ℝ) + (r₂ : ℝ) / p := by
    have hnat : p * c₂ + r₂ = 2 ^ m * j₂.1 := Nat.div_add_mod (2 ^ m * j₂.1) p
    have hcast : (p : ℝ) * (c₂ : ℝ) + (r₂ : ℝ) = (2 : ℝ) ^ m * (j₂.1 : ℝ) := by
      exact_mod_cast hnat
    field_simp [hpR.ne']
    linarith
  let x₁ : ℝ := ((q₁ - (c₁ : ℤ) : ℤ) : ℝ) - (r₁ : ℝ) / p
  let x₂ : ℝ := ((q₂ - (c₂ : ℤ) : ℤ) : ℝ) - (r₂ : ℝ) / p
  have hx₁l : (2 : ℝ) ^ m * a < x₁ := by
    dsimp only [x₁]; push_cast; rw [mul_add, hdiv₁] at hq₁l; linarith
  have hx₁r : x₁ ≤ (2 : ℝ) ^ m * b := by
    dsimp only [x₁]; push_cast; rw [mul_add, hdiv₁] at hq₁r; linarith
  have hx₂l : (2 : ℝ) ^ m * a < x₂ := by
    dsimp only [x₂]; push_cast; rw [mul_add, hdiv₂] at hq₂l; linarith
  have hx₂r : x₂ ≤ (2 : ℝ) ^ m * b := by
    dsimp only [x₂]; push_cast; rw [mul_add, hdiv₂] at hq₂r; linarith
  have hdiff_lt : |x₁ - x₂| < 1 / (p : ℝ) := by
    rw [abs_lt]; constructor <;> linarith
  let z : ℤ := (p : ℤ) * ((q₁ - (c₁ : ℤ)) - (q₂ - (c₂ : ℤ))) - ((r₁ : ℤ) - (r₂ : ℤ))
  have hz_eq : (z : ℝ) = (p : ℝ) * (x₁ - x₂) := by
    dsimp only [z, x₁, x₂]; push_cast; field_simp [hpR.ne']; ring
  have hz_abs : |(z : ℝ)| < 1 := by
    rw [hz_eq, abs_mul, abs_of_pos hpR]
    calc (p : ℝ) * |x₁ - x₂| < (p : ℝ) * (1 / (p : ℝ)) := mul_lt_mul_of_pos_left hdiff_lt hpR
      _ = 1 := mul_one_div_cancel hpR.ne'
  have hz_zero : z = 0 := by
    have hlt : |z| < 1 := by exact_mod_cast hz_abs
    have := abs_lt.mp hlt
    omega
  have hr_eq : r₁ = r₂ := by
    have hr1_lt : r₁ < p := Nat.mod_lt _ hp_pos
    have hr2_lt : r₂ < p := Nat.mod_lt _ hp_pos
    have hdvd : (p : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) :=
      ⟨(q₁ - (c₁ : ℤ)) - (q₂ - (c₂ : ℤ)), by omega⟩
    obtain ⟨t, ht⟩ := hdvd
    have ht0 : t = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    rw [ht0, mul_zero] at ht
    omega
  have hcop : Nat.Coprime (2 ^ m) p := by
    refine Nat.Coprime.pow_left m ?_
    exact (Nat.coprime_two_left.mpr hp_odd)
  have hmod : j₁.1 ≡ j₂.1 [MOD p] := by
    have hmul : 2 ^ m * j₁.1 ≡ 2 ^ m * j₂.1 [MOD p] := hr_eq
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm hmul
  exact Fin.ext (by
    rw [Nat.ModEq, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
    exact hmod)

/-- **Chan's Shifting Lemma**: given any finite collection of `n` nonempty bounded objects in
`ℝ^d` (`d ≥ 1`), there exist an affine rescaling `(x₀, R)` and `p = 2 * d + 1` diagonal shifts
`τ : Fin p → ℝ^d` such that every shifted object lies in `dyadicCell 1 0` and for every pair of
objects `u, v`, some shift `j : Fin p` makes both `affMap x₀ R (τ j) '' V u` and
`affMap x₀ R (τ j) '' V v` `(4 * d + 2)`-aligned. -/
lemma exists_chan_shifts {d n : ℕ} (hd : 1 ≤ d)
    (V : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (hV : ∀ i, (V i).Nonempty ∧ Bornology.IsBounded (V i)) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (_ : 0 < R)
      (τ : Fin (2 * d + 1) → EuclideanSpace ℝ (Fin d)),
      (∀ (j : Fin (2 * d + 1)) (i : Fin n), affMap x₀ R (τ j) '' V i ⊆ dyadicCell 1 0) ∧
      (∀ u v : Fin n, ∃ j : Fin (2 * d + 1),
        IsAligned ((4 * d + 2 : ℕ) : ℝ) (affMap x₀ R (τ j) '' V u) ∧
        IsAligned ((4 * d + 2 : ℕ) : ℝ) (affMap x₀ R (τ j) '' V v)) := by
  let p : ℕ := 2 * d + 1
  have hp_pos : 0 < p := by omega
  have hp_odd : Odd p := ⟨d, rfl⟩
  have hUnion_bd : Bornology.IsBounded (⋃ i : Fin n, V i) :=
    Bornology.isBounded_iUnion.mpr fun i ↦ (hV i).2
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).mp
    hUnion_bd
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ -M)
  let R : ℝ := ((4 * p * (d + 1) + 1 : ℕ) : ℝ) * M
  have hR_pos : 0 < R := by positivity
  let τ : Fin p → EuclideanSpace ℝ (Fin d) := fun j ↦ WithLp.toLp 2 (fun _ ↦ (j.1 : ℝ) / (p : ℝ))
  have hcoord_small : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) (_ : x ∈ V i) (k : Fin d),
      0 ≤ R⁻¹ * (x k - x₀ k) ∧ R⁻¹ * (x k - x₀ k) ≤ 2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ) := by
    intro i x hx k
    have hxM : ‖x‖ ≤ M := by
      have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M₀ :=
        hM₀ (Set.mem_iUnion.mpr ⟨i, hx⟩)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left _ _)
    have hxk : |x k| ≤ M := (PiLp.norm_apply_le x k).trans hxM
    have hxk' : -M ≤ x k ∧ x k ≤ M := abs_le.mp hxk
    have hx0k : x₀ k = -M := by simp [x₀]
    rw [hx0k]
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hR_pos.le) (by linarith)
    · have h1 : x k - -M ≤ 2 * M := by linarith
      calc R⁻¹ * (x k - -M)
          ≤ R⁻¹ * (2 * M) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hR_pos.le)
        _ = 2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ) := by
            dsimp only [R]; field_simp [hM_pos.ne']
  have hsub_cell : ∀ (j : Fin p) (i : Fin n), affMap x₀ R (τ j) '' V i ⊆ dyadicCell 1 0 := by
    rintro j i _ ⟨x, hx, rfl⟩ k
    have hcs := hcoord_small i x hx k
    have hτk : τ j k = (j.1 : ℝ) / (p : ℝ) := by simp [τ]
    have hjp : (j.1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast hp_pos)]; exact_mod_cast j.2
    have h2div : 2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      have : 2 < 4 * p * (d + 1) + 1 := by nlinarith
      exact_mod_cast this
    simp only [affMap, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hτk,
      Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, Int.cast_one, one_mul, zpow_one]
    constructor
    · have : (0 : ℝ) ≤ (j.1 : ℝ) / (p : ℝ) := by positivity
      linarith
    · linarith
  -- For each single object `i`, at most `d` shifts `j ∈ Fin p` fail `(4*d + 2)`-alignedness.
  have hbad_card : ∀ i : Fin n,
      ∃ B : Finset (Fin p), B.card ≤ d ∧
        ∀ j : Fin p, j ∉ B → IsAligned ((4 * d + 2 : ℕ) : ℝ) (affMap x₀ R (τ j) '' V i) := by
    classical
    intro i
    let u₀ : Set (EuclideanSpace ℝ (Fin d)) := affMap x₀ R 0 '' V i
    have hu₀_ne : u₀.Nonempty := (hV i).1.image _
    have hu₀_bd : Bornology.IsBounded u₀ := by
      rw [Metric.isBounded_iff]
      obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (hV i).2
      refine ⟨R⁻¹ * C, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [dist_affMap x₀ 0 hR_pos]
      exact mul_le_mul_of_nonneg_left (hC hx hy) (inv_nonneg.mpr hR_pos.le)
    have hdiam_eq : ∀ j : Fin p, Metric.diam (affMap x₀ R (τ j) '' V i) = Metric.diam u₀ := by
      intro j
      rw [diam_affMap_image x₀ (τ j) hR_pos (hV i).2, diam_affMap_image x₀ 0 hR_pos (hV i).2]
    by_cases hL0 : Metric.diam u₀ = 0
    · exact ⟨∅, by simp, fun j _ ↦ Or.inl (by rw [hdiam_eq j, hL0])⟩
    · have hL_pos : 0 < Metric.diam u₀ := lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hL0)
      set L := Metric.diam u₀
      have hL_lt : L < 1 / (p : ℝ) := by
        have hdist_le : ∀ x ∈ u₀, ∀ y ∈ u₀,
            dist x y ≤ (d : ℝ) * (2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ)) := by
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          rw [EuclideanSpace.dist_eq]
          have hterm : ∀ k : Fin d,
              dist ((affMap x₀ R 0 x) k) ((affMap x₀ R 0 y) k) ^ 2 ≤
                (2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ)) ^ 2 := by
            intro k
            have hx' := hcoord_small i x hx k
            have hy' := hcoord_small i y hy k
            rw [Real.dist_eq]
            simp only [affMap, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, add_zero]
            have habs : |R⁻¹ * (x k - x₀ k) - R⁻¹ * (y k - x₀ k)| ≤
                2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ) := by
              rw [abs_le]; constructor <;> linarith
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          have hsq : ∑ k : Fin d, dist ((affMap x₀ R 0 x) k) ((affMap x₀ R 0 y) k) ^ 2 ≤
              ((d : ℝ) * (2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ))) ^ 2 := by
            calc ∑ k : Fin d, dist ((affMap x₀ R 0 x) k) ((affMap x₀ R 0 y) k) ^ 2
                ≤ ∑ _k : Fin d, (2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ)) ^ 2 :=
                  Finset.sum_le_sum fun k _ ↦ hterm k
              _ = (d : ℝ) * (2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ)) ^ 2 := by simp
              _ ≤ (d : ℝ) ^ 2 * (2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ)) ^ 2 := by
                  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                  have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
                  exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)
              _ = ((d : ℝ) * (2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ))) ^ 2 := by ring
          calc Real.sqrt (∑ k : Fin d, dist ((affMap x₀ R 0 x) k) ((affMap x₀ R 0 y) k) ^ 2)
              ≤ Real.sqrt (((d : ℝ) * (2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ))) ^ 2) :=
                Real.sqrt_le_sqrt hsq
            _ = (d : ℝ) * (2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ)) := Real.sqrt_sq (by positivity)
        have hL_le : L ≤ (d : ℝ) * (2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ)) :=
          Metric.diam_le_of_forall_dist_le (by positivity) hdist_le
        have hstrict : (d : ℝ) * (2 / ((4 * p * (d + 1) + 1 : ℕ) : ℝ)) < 1 / (p : ℝ) := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by exact_mod_cast hp_pos)]
          have : d * 2 * p < 1 * (4 * p * (d + 1) + 1) := by nlinarith
          exact_mod_cast this
        exact lt_of_le_of_lt hL_le hstrict
      -- Pick maximal `m : ℕ` with `2^m < 1 / (p * L)`.
      have h1_lt : (1 : ℝ) < 1 / ((p : ℝ) * L) := by
        rw [one_lt_div (by positivity)]
        have := mul_lt_mul_of_pos_left hL_lt (by exact_mod_cast hp_pos : (0 : ℝ) < (p : ℝ))
        rwa [mul_one_div_cancel (by positivity)] at this
      let N : ℕ := Nat.ceil (1 / ((p : ℝ) * L)) + 1
      let S : Finset ℕ := (Finset.range N).filter fun m ↦ (2 : ℝ) ^ m < 1 / ((p : ℝ) * L)
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simpa using h1_lt⟩⟩
      let m : ℕ := S.max' hS_ne
      have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
      have hm_lt : (2 : ℝ) ^ m < 1 / ((p : ℝ) * L) := (Finset.mem_filter.mp hm_mem).2
      have hm_succ : 1 / ((p : ℝ) * L) ≤ (2 : ℝ) ^ (m + 1) := by
        by_contra hlt
        push Not at hlt
        have hm1_lt_N : m + 1 < N := by
          have hpow : ((m + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (m + 1) := by
            have : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
            exact_mod_cast this
          have hlt2 : ((m + 1 : ℕ) : ℝ) < 1 / ((p : ℝ) * L) := lt_trans hpow hlt
          have hceil := Nat.le_ceil (1 / ((p : ℝ) * L))
          have : m + 1 < Nat.ceil (1 / ((p : ℝ) * L)) + 1 := by
            by_contra hge; push Not at hge
            have hgeR : (Nat.ceil (1 / ((p : ℝ) * L)) : ℝ) ≤ (m + 1 : ℕ) := by
              exact_mod_cast (show Nat.ceil (1 / ((p : ℝ) * L)) ≤ m + 1 by omega)
            linarith
          exact this
        have hmem1 : m + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1_lt_N, hlt⟩
        have hle := Finset.le_max' S (m + 1) hmem1
        omega
      -- Coordinate inf/sup bounds of `u₀`
      let a : Fin d → ℝ := fun k ↦ sInf ((fun x : EuclideanSpace ℝ (Fin d) ↦ x k) '' u₀)
      let b : Fin d → ℝ := fun k ↦ sSup ((fun x : EuclideanSpace ℝ (Fin d) ↦ x k) '' u₀)
      have hcoord_bd : ∀ k : Fin d,
          (∀ x ∈ u₀, a k ≤ x k ∧ x k ≤ b k) ∧ b k - a k ≤ L := by
        intro k
        have hne_k : ((fun x : EuclideanSpace ℝ (Fin d) ↦ x k) '' u₀).Nonempty := hu₀_ne.image _
        obtain ⟨y₀, hy₀⟩ := hu₀_ne
        have hbd_below : BddBelow ((fun x : EuclideanSpace ℝ (Fin d) ↦ x k) '' u₀) := by
          refine ⟨y₀ k - L, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          have hdist := Metric.dist_le_diam_of_mem hu₀_bd hx hy₀
          have hck : |x k - y₀ k| ≤ dist x y₀ := by
            simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y₀) k
          linarith [(abs_le.mp (hck.trans hdist)).1]
        have hbd_above : BddAbove ((fun x : EuclideanSpace ℝ (Fin d) ↦ x k) '' u₀) := by
          refine ⟨y₀ k + L, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          have hdist := Metric.dist_le_diam_of_mem hu₀_bd hx hy₀
          have hck : |x k - y₀ k| ≤ dist x y₀ := by
            simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y₀) k
          linarith [(abs_le.mp (hck.trans hdist)).2]
        refine ⟨fun x hx ↦ ⟨csInf_le hbd_below ⟨x, hx, rfl⟩, le_csSup hbd_above ⟨x, hx, rfl⟩⟩, ?_⟩
        have hbk_le : ∀ y ∈ u₀, b k ≤ y k + L := by
          intro y hy
          refine csSup_le hne_k ?_
          rintro _ ⟨x, hx, rfl⟩
          have hdist := Metric.dist_le_diam_of_mem hu₀_bd hx hy
          have hck : |x k - y k| ≤ dist x y := by
            simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) k
          linarith [(abs_le.mp (hck.trans hdist)).2]
        have hle_ak : b k - L ≤ a k := by
          refine le_csInf hne_k ?_
          rintro _ ⟨y, hy, rfl⟩
          linarith [hbk_le y hy]
        linarith
      -- Bad shifts for coordinate `k`: at most 1 each
      let isBad : Fin d → Fin p → Prop := fun k j ↦
        ∃ q : ℤ, (2 : ℝ) ^ m * (a k + (j.1 : ℝ) / p) < (q : ℝ) ∧
          (q : ℝ) ≤ (2 : ℝ) ^ m * (b k + (j.1 : ℝ) / p)
      let B : Finset (Fin p) := Finset.univ.filter fun j ↦ ∃ k : Fin d, isBad k j
      have hB_card : B.card ≤ d := by
        have hsub : B ⊆ Finset.univ.biUnion fun k : Fin d ↦ Finset.univ.filter (isBad k) := by
          intro j hj
          obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hk⟩⟩
        calc B.card
            ≤ (Finset.univ.biUnion fun k : Fin d ↦ Finset.univ.filter (isBad k)).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ k : Fin d, (Finset.univ.filter (isBad k)).card := Finset.card_biUnion_le
          _ ≤ ∑ _k : Fin d, 1 := Finset.sum_le_sum fun k _ ↦ by
              refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
              have hba_lt : (2 : ℝ) ^ m * (b k - a k) < 1 / (p : ℝ) := by
                have h2m_lt : (2 : ℝ) ^ m * L < 1 / (p : ℝ) := by
                  have h1 := mul_lt_mul_of_pos_right hm_lt hL_pos
                  have h2 : 1 / ((p : ℝ) * L) * L = 1 / (p : ℝ) := by
                    field_simp [hL_pos.ne', (show (p : ℝ) ≠ 0 by exact_mod_cast hp_pos.ne')]
                  linarith
                calc (2 : ℝ) ^ m * (b k - a k)
                    ≤ (2 : ℝ) ^ m * L := mul_le_mul_of_nonneg_left (hcoord_bd k).2 (by positivity)
                  _ < 1 / (p : ℝ) := h2m_lt
              exact chan_shift_at_most_one_bad hp_odd hba_lt
                (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
          _ = d := by simp
      refine ⟨B, hB_card, fun j hj ↦ ?_⟩
      right
      let q : Fin d → ℤ := fun k ↦ ⌊(2 : ℝ) ^ m * (a k + (j.1 : ℝ) / p)⌋
      refine ⟨-(m : ℤ), q, ?_, ?_⟩
      · rw [hdiam_eq j, zpow_neg, zpow_natCast]
        have h2p : ((4 * d + 2 : ℕ) : ℝ) = 2 * (p : ℝ) := by dsimp only [p]; push_cast; ring
        rw [h2p]
        have hmul := mul_le_mul_of_nonneg_right hm_succ (by positivity : (0 : ℝ) ≤ (p : ℝ) * L)
        rw [div_mul_cancel₀ _ (by positivity), pow_succ] at hmul
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        linarith
      · rintro _ ⟨x, hx, rfl⟩ k
        have hnotbad : ¬ isBad k j := fun hb ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, k, hb⟩)
        have hxu0 : affMap x₀ R 0 x ∈ u₀ := ⟨x, hx, rfl⟩
        have hxk := (hcoord_bd k).1 (affMap x₀ R 0 x) hxu0
        have hshift_eq : (affMap x₀ R (τ j) x) k = (affMap x₀ R 0 x) k + (j.1 : ℝ) / p := by
          simp [affMap, τ]
        have hfloor_le : (q k : ℝ) ≤ (2 : ℝ) ^ m * (a k + (j.1 : ℝ) / p) := Int.floor_le _
        have hlt_succ : (2 : ℝ) ^ m * (a k + (j.1 : ℝ) / p) < ((q k + 1 : ℤ) : ℝ) := by
          push_cast; exact Int.lt_floor_add_one _
        have hb_lt : (2 : ℝ) ^ m * (b k + (j.1 : ℝ) / p) < ((q k + 1 : ℤ) : ℝ) := by
          by_contra hge
          push Not at hge
          exact hnotbad ⟨q k + 1, hlt_succ, hge⟩
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        rw [hshift_eq, zpow_neg, zpow_natCast]
        constructor
        · rw [mul_inv_le_iff₀ h2m_pos]
          calc (q k : ℝ) ≤ (2 : ℝ) ^ m * (a k + (j.1 : ℝ) / p) := hfloor_le
            _ ≤ ((affMap x₀ R 0 x) k + (j.1 : ℝ) / p) * (2 : ℝ) ^ m := by nlinarith [hxk.1]
        · rw [lt_mul_inv_iff₀ h2m_pos]
          calc ((affMap x₀ R 0 x) k + (j.1 : ℝ) / p) * (2 : ℝ) ^ m
              ≤ (2 : ℝ) ^ m * (b k + (j.1 : ℝ) / p) := by nlinarith [hxk.2]
            _ < ((q k + 1 : ℤ) : ℝ) := hb_lt
  refine ⟨x₀, R, hR_pos, τ, hsub_cell, fun u v ↦ ?_⟩
  classical
  obtain ⟨Bu, hBu_card, hBu_ok⟩ := hbad_card u
  obtain ⟨Bv, hBv_card, hBv_ok⟩ := hbad_card v
  have hun_lt : (Bu ∪ Bv).card < (Finset.univ : Finset (Fin p)).card := by
    calc (Bu ∪ Bv).card ≤ Bu.card + Bv.card := Finset.card_union_le Bu Bv
      _ ≤ d + d := Nat.add_le_add hBu_card hBv_card
      _ < p := by omega
      _ = (Finset.univ : Finset (Fin p)).card := by simp
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hun_lt
  rw [Finset.mem_union, not_or] at hj
  exact ⟨j, hBu_ok j hj.1, hBv_ok j hj.2⟩

/-! ### 2. Boundary Hitting Sets and Quadtree Centroid Decomposition -/

/-- For a `c`-fat family and any dyadic cell `γ = dyadicCell k m`, there exists a hitting set
`Q` of cardinality `≤ c * C^d` hitting every `C`-aligned object in the family that meets both
`γ` and `γᶜ`. -/
private lemma exists_boundary_hitting_set {d c C : ℕ} (hC : 1 ≤ C)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))} (hfat : IsFatFamily c ℱ)
    (k : ℤ) (m : Fin d → ℤ) :
    ∃ Q : Finset (EuclideanSpace ℝ (Fin d)), Q.card ≤ c * C ^ d ∧
      ∀ u ∈ ℱ, IsAligned (C : ℝ) u →
        (u ∩ dyadicCell k m).Nonempty → (u ∩ (dyadicCell k m)ᶜ).Nonempty →
        ∃ q ∈ Q, q ∈ u := by
  classical
  have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  let ℓ : ℝ := (2 : ℝ) ^ k
  have hℓ_pos : 0 < ℓ := zpow_pos (by norm_num) k
  let s : ℝ := ℓ / (C : ℝ)
  have hs_pos : 0 < s := div_pos hℓ_pos hCR
  let subCorner : (Fin d → Fin C) → Fin d → ℝ := fun t i ↦ (m i : ℝ) * ℓ + (t i : ℝ) * s
  have hsubQ : ∀ t : Fin d → Fin C,
      ∃ Qt : Finset (EuclideanSpace ℝ (Fin d)), Qt.card ≤ c ∧
        ∀ u ∈ ℱ,
          (u ∩ {x : EuclideanSpace ℝ (Fin d) | ∀ i, subCorner t i ≤ x i ∧
            x i ≤ subCorner t i + s}).Nonempty →
          s ≤ Metric.diam u → ∃ q ∈ Qt, q ∈ u := fun t ↦ hfat.2 (subCorner t) s hs_pos
  choose Qt hQt_card hQt_hit using hsubQ
  let Q : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.biUnion Qt
  refine ⟨Q, ?_, ?_⟩
  · calc Q.card ≤ ∑ t : Fin d → Fin C, (Qt t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin d → Fin C, c := Finset.sum_le_sum fun t _ ↦ hQt_card t
      _ = C ^ d * c := by simp [Fintype.card_pi]
      _ = c * C ^ d := mul_comm _ _
  · intro u hu halign ⟨x, hxu, hxγ⟩ ⟨y, hyu, hyγ⟩
    have hxy_ne : x ≠ y := fun heq ↦ hyγ (heq ▸ hxγ)
    have hdiam_pos : 0 < Metric.diam u :=
      lt_of_lt_of_le (dist_pos.mpr hxy_ne) (Metric.dist_le_diam_of_mem (hfat.1 u hu).2 hxu hyu)
    rcases halign with h0 | ⟨k₁, m₁, h2k1_le, hu_sub⟩
    · linarith
    · have hk_lt : k < k₁ := by
        by_contra hle
        push Not at hle
        rcases dyadicCell_subset_or_disjoint hle m₁ m with hsub | hdisj
        · exact hyγ (hsub (hu_sub hyu))
        · exact Set.disjoint_left.mp hdisj (hu_sub hxu) hxγ
      have hℓ_le : ℓ ≤ (2 : ℝ) ^ k₁ := by
        exact zpow_le_zpow_right₀ (by norm_num) hk_lt.le
      have hs_le : s ≤ Metric.diam u := by
        dsimp only [s]
        rw [div_le_iff₀ hCR, mul_comm]
        exact hℓ_le.trans h2k1_le
      -- Locate the subcube `t` containing `x ∈ dyadicCell k m`.
      let t : Fin d → Fin C := fun i ↦
        ⟨⌊(x i - (m i : ℝ) * ℓ) / s⌋.toNat, by
          have hxi := hxγ i
          have hdiff_nn : 0 ≤ x i - (m i : ℝ) * ℓ := by linarith
          have hdiff_lt : x i - (m i : ℝ) * ℓ < ℓ := by
            have : ((m i + 1 : ℤ) : ℝ) * ℓ = (m i : ℝ) * ℓ + ℓ := by push_cast; ring
            linarith [hxi.2]
          have hdiv_lt : (x i - (m i : ℝ) * ℓ) / s < (C : ℝ) := by
            rw [div_lt_iff₀ hs_pos]
            have : (C : ℝ) * s = ℓ := mul_div_cancel₀ ℓ hCR.ne'
            linarith
          have hfl_nn : 0 ≤ ⌊(x i - (m i : ℝ) * ℓ) / s⌋ :=
            Int.floor_nonneg.mpr (div_nonneg hdiff_nn hs_pos.le)
          have hfl_lt : ⌊(x i - (m i : ℝ) * ℓ) / s⌋ < (C : ℤ) :=
            Int.floor_lt.mpr (by exact_mod_cast hdiv_lt)
          omega⟩
      have hx_sub : ∀ i : Fin d, subCorner t i ≤ x i ∧ x i ≤ subCorner t i + s := by
        intro i
        have hxi := hxγ i
        have hdiff_nn : 0 ≤ x i - (m i : ℝ) * ℓ := by linarith
        have hfl_nn : 0 ≤ ⌊(x i - (m i : ℝ) * ℓ) / s⌋ :=
          Int.floor_nonneg.mpr (div_nonneg hdiff_nn hs_pos.le)
        have hti_cast : ((t i).1 : ℝ) = (⌊(x i - (m i : ℝ) * ℓ) / s⌋ : ℝ) := by
          dsimp only [t]
          exact_mod_cast Int.toNat_of_nonneg hfl_nn
        dsimp only [subCorner]
        rw [hti_cast]
        have h1 : (⌊(x i - (m i : ℝ) * ℓ) / s⌋ : ℝ) ≤ (x i - (m i : ℝ) * ℓ) / s := Int.floor_le _
        have h2 : (x i - (m i : ℝ) * ℓ) / s < (⌊(x i - (m i : ℝ) * ℓ) / s⌋ : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have h1' := mul_le_mul_of_nonneg_right h1 hs_pos.le
        have h2' := mul_lt_mul_of_pos_right h2 hs_pos
        rw [div_mul_cancel₀ _ hs_pos.ne'] at h1' h2'
        constructor <;> linarith
      obtain ⟨q, hqQt, hqu⟩ := hQt_hit t u hu ⟨x, hxu, hx_sub⟩ hs_le
      exact ⟨q, Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hqQt⟩, hqu⟩

/-- **Quadtree Centroid Partition Lemma**: given a nonempty finite set `S` of `C`-aligned objects
from a `c`-fat family all lying inside `dyadicCell 1 0` (with `d ≥ 1`, `C ≥ 1`), there exist
a list `parts` of pairwise disjoint subsets of `S` and a hitting set `Q` of size
`≤ 2 ^ d * c * C ^ d + 1` such that:
- every `P ∈ parts` satisfies `(2 ^ d + 1) * P.card ≤ 2 ^ d * S.card` (i.e. `|P| ≤ α |S|`),
- `(parts.map Finset.card).sum ≤ S.card`, and
- every object `u ∈ S` not belonging to any `P ∈ parts` is hit by some `q ∈ Q`, and any two
  objects `u, v ∈ S` in distinct parts of `parts` are disjoint. -/
lemma exists_quadtree_centroid_partition {d c C n : ℕ} (_hd : 1 ≤ d) (hC : 1 ≤ C)
    (V : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (hfat : IsFatFamily c (Set.range V))
    (halign : ∀ i : Fin n, IsAligned (C : ℝ) (V i))
    (hin0 : ∀ i : Fin n, V i ⊆ dyadicCell 1 0)
    (S : Finset (Fin n)) (hS : 2 ≤ S.card) :
    ∃ (parts : List (Finset (Fin n))) (Q : Finset (EuclideanSpace ℝ (Fin d))),
      Q.card ≤ 2 ^ d * c * C ^ d + 1 ∧
      (∀ P ∈ parts, P ⊆ S ∧ (2 ^ d + 1) * P.card ≤ 2 ^ d * S.card) ∧
      (parts.map Finset.card).sum ≤ S.card ∧
      (∀ u ∈ S, ∀ v ∈ S, (V u ∩ V v).Nonempty →
        (∃ P ∈ parts, u ∈ P ∧ v ∈ P) ∨ (∃ q ∈ Q, q ∈ V u ∨ q ∈ V v)) := by
  classical
  -- Choose a strict positive resolution `δ > 0` below all positive diameters and distinct-point
  -- distances among `S`, then descend from level `1` down to level `k_min` where `d * 2^k_min < δ`.
  let posDiams : Finset ℝ :=
    (S.image fun i ↦ Metric.diam (V i)).filter fun r ↦ 0 < r
  let singDists : Finset ℝ :=
    ((S ×ˢ S).image fun p ↦
      dist (Classical.choose (hfat.1 (V p.1) ⟨p.1, rfl⟩).1)
           (Classical.choose (hfat.1 (V p.2) ⟨p.2, rfl⟩).1)).filter fun r ↦ 0 < r
  let δset : Finset ℝ := insert 1 (posDiams ∪ singDists)
  have hδ_ne : δset.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let δ : ℝ := δset.min' hδ_ne
  have hδ_pos : 0 < δ := by
    have hmem := Finset.min'_mem δset hδ_ne
    simp only [δset, Finset.mem_insert, Finset.mem_union, posDiams, singDists,
      Finset.mem_filter] at hmem
    rcases hmem with h1 | ⟨_, h⟩ | ⟨_, h⟩
    · dsimp only [δ]; rw [h1]; exact zero_lt_one
    · exact h
    · exact h
  have hδ_le_diam : ∀ i ∈ S, 0 < Metric.diam (V i) → δ ≤ Metric.diam (V i) := by
    intro i hi hpos
    exact Finset.min'_le δset _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hi, hpos⟩)))
  have hδ_le_sing : ∀ i ∈ S, ∀ j ∈ S,
      let xi := Classical.choose (hfat.1 (V i) ⟨i, rfl⟩).1
      let xj := Classical.choose (hfat.1 (V j) ⟨j, rfl⟩).1
      xi ≠ xj → δ ≤ dist xi xj := by
    intro i hi j hj xi xj hne
    have hmem : dist xi xj ∈ δset := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩, dist_pos.mpr hne⟩))
    exact Finset.min'_le δset _ hmem
  -- Pick `K : ℕ` so that `(d : ℝ) * (2 : ℝ) ^ (1 - (K : ℤ)) < δ`.
  let K : ℕ := Nat.ceil (2 * (d : ℝ) / δ) + 1
  have hK_small : (d : ℝ) * (2 : ℝ) ^ (1 - (K : ℤ)) < δ := by
    have h2K : 2 * (d : ℝ) / δ < (2 : ℝ) ^ K := by
      have h1 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
      have h2 : 2 * (d : ℝ) / δ < (K : ℝ) := by
        have hc := Nat.le_ceil (2 * (d : ℝ) / δ)
        dsimp only [K]; push_cast; linarith
      linarith
    have hk_eq : (2 : ℝ) ^ (1 - (K : ℤ)) = 2 / (2 : ℝ) ^ K := by
      rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]
    rw [hk_eq, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right h2K hδ_pos
    rwa [div_mul_cancel₀ _ hδ_pos.ne', mul_comm ((2 : ℝ) ^ K) δ, mul_comm (2 : ℝ) (d : ℝ)] at hmul
  -- Helper: count objects in `S` completely contained in `dyadicCell k m`.
  let inCell : ℤ → (Fin d → ℤ) → Finset (Fin n) := fun k m ↦
    S.filter fun i ↦ V i ⊆ dyadicCell k m
  -- Downward descent from `(1, 0)` for at most `K` steps.
  have hdescent : ∀ (t : ℕ) (m : Fin d → ℤ),
      t ≤ K →
      2 ^ d * S.card < (2 ^ d + 1) * (inCell (1 - (t : ℤ)) m).card →
      (∃ (k : ℤ) (m₀ : Fin d → ℤ),
        2 ^ d * S.card < (2 ^ d + 1) * (inCell k m₀).card ∧
        ∀ b : Fin d → Bool,
          (2 ^ d + 1) * (inCell (k - 1) (fun i ↦ 2 * m₀ i + if b i then 1 else 0)).card ≤
            2 ^ d * S.card) ∨
      (∃ m₁ : Fin d → ℤ,
        2 ^ d * S.card < (2 ^ d + 1) * (inCell (1 - (K : ℤ)) m₁).card) := by
    intro t
    have hrec : ∀ s : ℕ, ∀ t m, s = K - t → t ≤ K →
        2 ^ d * S.card < (2 ^ d + 1) * (inCell (1 - (t : ℤ)) m).card →
        (∃ (k : ℤ) (m₀ : Fin d → ℤ),
          2 ^ d * S.card < (2 ^ d + 1) * (inCell k m₀).card ∧
          ∀ b : Fin d → Bool,
            (2 ^ d + 1) * (inCell (k - 1) (fun i ↦ 2 * m₀ i + if b i then 1 else 0)).card ≤
              2 ^ d * S.card) ∨
        (∃ m₁ : Fin d → ℤ,
          2 ^ d * S.card < (2 ^ d + 1) * (inCell (1 - (K : ℤ)) m₁).card) := by
      intro s
      induction s with
      | zero =>
        intro t m hs ht hheavy
        have htK : t = K := by omega
        subst htK
        exact Or.inr ⟨m, hheavy⟩
      | succ s ih =>
        intro t m hs ht hheavy
        by_cases hchild : ∃ b : Fin d → Bool,
            2 ^ d * S.card <
              (2 ^ d + 1) *
                (inCell ((1 - (t : ℤ)) - 1) (fun i ↦ 2 * m i + if b i then 1 else 0)).card
        · obtain ⟨b, hb⟩ := hchild
          have hcast : (1 - (t : ℤ)) - 1 = 1 - ((t + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hcast] at hb
          exact ih (t + 1) (fun i ↦ 2 * m i + if b i then 1 else 0) (by omega) (by omega) hb
        · push Not at hchild
          exact Or.inl ⟨1 - (t : ℤ), m, hheavy, hchild⟩
    intro m ht hheavy
    exact hrec (K - t) t m rfl ht hheavy
  have hroot_heavy : 2 ^ d * S.card < (2 ^ d + 1) * (inCell (1 - (0 : ℕ)) 0).card := by
    have heq : inCell (1 - (0 : ℕ)) 0 = S := by
      ext i
      simp only [inCell, Nat.cast_zero, sub_zero, Finset.mem_filter, and_iff_left_iff_imp]
      intro _; exact hin0 i
    rw [heq]; nlinarith
  rcases hdescent 0 0 (Nat.zero_le K) hroot_heavy with ⟨k, m₀, hheavy, hchildren⟩ | ⟨m₁, hbot⟩
  · -- Case B: cell `γ = dyadicCell k m₀` is heavy, every child is light.
    let child : (Fin d → Bool) → Fin d → ℤ := fun b i ↦ 2 * m₀ i + if b i then 1 else 0
    -- Subcase B1: some child has `(2^d + 1) * |inCell child| ≥ S.card` (centroid cell!).
    by_cases hbig : ∃ b : Fin d → Bool, S.card ≤ (2 ^ d + 1) * (inCell (k - 1) (child b)).card
    · obtain ⟨b, hb_ge⟩ := hbig
      let γ := dyadicCell (k - 1) (child b)
      let Pin := inCell (k - 1) (child b)
      let Pout := S.filter fun i ↦ V i ⊆ γᶜ
      have hdisj : Disjoint Pin Pout := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        obtain ⟨x, hx⟩ := (hfat.1 (V i) ⟨i, rfl⟩).1
        exact (Finset.mem_filter.mp hi2).2 hx ((Finset.mem_filter.mp hi1).2 hx)
      have hsum_le : Pin.card + Pout.card ≤ S.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      have hPout_le : (2 ^ d + 1) * Pout.card ≤ 2 ^ d * S.card := by
        have hb_ge' : S.card ≤ (2 ^ d + 1) * Pin.card := hb_ge
        have hmul : (2 ^ d + 1) * Pin.card + (2 ^ d + 1) * Pout.card ≤
            (2 ^ d + 1) * S.card := by
          rw [← mul_add]
          exact Nat.mul_le_mul_left (2 ^ d + 1) hsum_le
        linarith
      obtain ⟨Q, hQcard, hQhit⟩ := exists_boundary_hitting_set hC hfat (k - 1) (child b)
      have hQcard' : Q.card ≤ 2 ^ d * c * C ^ d + 1 := by
        have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
        nlinarith
      refine ⟨[Pin, Pout], Q, hQcard', ?_, ?_, ?_⟩
      · intro P hP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl
        · exact ⟨Finset.filter_subset _ _, hchildren b⟩
        · exact ⟨Finset.filter_subset _ _, hPout_le⟩
      · simpa using hsum_le
      · intro u hu v hv ⟨x, hxu, hxv⟩
        by_cases hu_in : V u ⊆ γ
        · by_cases hv_in : V v ⊆ γ
          · exact Or.inl ⟨Pin, by simp, Finset.mem_filter.mpr ⟨hu, hu_in⟩,
              Finset.mem_filter.mpr ⟨hv, hv_in⟩⟩
          · -- `v` meets `γ` (at `x ∈ V u ⊆ γ`) and meets `γᶜ` (since `¬ V v ⊆ γ`)
            have hv_out : (V v ∩ γᶜ).Nonempty := by
              rw [Set.not_subset] at hv_in
              obtain ⟨y, hyv, hyγ⟩ := hv_in
              exact ⟨y, hyv, hyγ⟩
            obtain ⟨q, hqQ, hqv⟩ := hQhit (V v) ⟨v, rfl⟩ (halign v) ⟨x, hxv, hu_in hxu⟩ hv_out
            exact Or.inr ⟨q, hqQ, Or.inr hqv⟩
        · by_cases hu_out : V u ⊆ γᶜ
          · by_cases hv_out : V v ⊆ γᶜ
            · exact Or.inl ⟨Pout, by simp, Finset.mem_filter.mpr ⟨hu, hu_out⟩,
                Finset.mem_filter.mpr ⟨hv, hv_out⟩⟩
            · -- `v` meets `γᶜ` (at `x ∈ V u ⊆ γᶜ`) and meets `γ` (since `¬ V v ⊆ γᶜ`)
              have hv_in : (V v ∩ γ).Nonempty := by
                rw [Set.not_subset] at hv_out
                obtain ⟨y, hyv, hyγ⟩ := hv_out
                exact ⟨y, hyv, not_not.mp hyγ⟩
              obtain ⟨q, hqQ, hqv⟩ := hQhit (V v) ⟨v, rfl⟩ (halign v) hv_in ⟨x, hxv, hu_out hxu⟩
              exact Or.inr ⟨q, hqQ, Or.inr hqv⟩
          · -- `u` meets both `γ` and `γᶜ`
            have hu_meet : (V u ∩ γ).Nonempty := by
              rw [Set.not_subset] at hu_out
              obtain ⟨y, hyu, hyγ⟩ := hu_out
              exact ⟨y, hyu, not_not.mp hyγ⟩
            have hu_miss : (V u ∩ γᶜ).Nonempty := by
              rw [Set.not_subset] at hu_in
              obtain ⟨y, hyu, hyγ⟩ := hu_in
              exact ⟨y, hyu, hyγ⟩
            obtain ⟨q, hqQ, hqu⟩ := hQhit (V u) ⟨u, rfl⟩ (halign u) hu_meet hu_miss
            exact Or.inr ⟨q, hqQ, Or.inl hqu⟩
    · -- Subcase B2: EVERY child has `(2^d + 1) * |inCell child| < S.card`!
      -- Partition into `S_out = {i ∈ S | V i ⊆ γᶜ}` and the `2^d` children `inCell (k-1) (child
      -- b)`.
      push Not at hbig
      let γ := dyadicCell k m₀
      let Pout := S.filter fun i ↦ V i ⊆ γᶜ
      let childParts : List (Finset (Fin n)) :=
        (Finset.univ : Finset (Fin d → Bool)).toList.map fun b ↦ inCell (k - 1) (child b)
      let parts : List (Finset (Fin n)) := Pout :: childParts
      have hQchild : ∀ b : Fin d → Bool,
          ∃ Qb : Finset (EuclideanSpace ℝ (Fin d)), Qb.card ≤ c * C ^ d ∧
            ∀ u ∈ Set.range V, IsAligned (C : ℝ) u →
              (u ∩ dyadicCell (k - 1) (child b)).Nonempty →
              (u ∩ (dyadicCell (k - 1) (child b))ᶜ).Nonempty →
              ∃ q ∈ Qb, q ∈ u :=
        fun b ↦ exists_boundary_hitting_set hC hfat (k - 1) (child b)
      choose Qb hQb_card hQb_hit using hQchild
      let Q : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.biUnion Qb
      have hQcard : Q.card ≤ 2 ^ d * c * C ^ d + 1 := by
        calc Q.card ≤ ∑ b : Fin d → Bool, (Qb b).card := Finset.card_biUnion_le
          _ ≤ ∑ _b : Fin d → Bool, c * C ^ d := Finset.sum_le_sum fun b _ ↦ hQb_card b
          _ = 2 ^ d * (c * C ^ d) := by simp [Fintype.card_pi]
          _ ≤ 2 ^ d * c * C ^ d + 1 := by rw [mul_assoc]; omega
      have hPout_disj : Disjoint Pout (inCell k m₀) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        obtain ⟨x, hx⟩ := (hfat.1 (V i) ⟨i, rfl⟩).1
        exact (Finset.mem_filter.mp hi1).2 hx ((Finset.mem_filter.mp hi2).2 hx)
      have hPout_le : (2 ^ d + 1) * Pout.card ≤ 2 ^ d * S.card := by
        have hsum : Pout.card + (inCell k m₀).card ≤ S.card := by
          rw [← Finset.card_union_of_disjoint hPout_disj]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))
        have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
        nlinarith
      have hchild_disj : (Set.univ : Set (Fin d → Bool)).PairwiseDisjoint
          (fun b ↦ inCell (k - 1) (child b)) := by
        intro b₁ _ b₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro i hi1 hi2
        obtain ⟨x, hx⟩ := (hfat.1 (V i) ⟨i, rfl⟩).1
        exact Set.disjoint_left.mp (dyadicCell_children_disjoint k m₀ hne)
          ((Finset.mem_filter.mp hi1).2 hx) ((Finset.mem_filter.mp hi2).2 hx)
      have hsum_parts : (parts.map Finset.card).sum ≤ S.card := by
        have hsum_ch : (childParts.map Finset.card).sum =
            ∑ b : Fin d → Bool, (inCell (k - 1) (child b)).card := by
          dsimp only [childParts]
          rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        have hch_sub : (Finset.univ.biUnion fun b ↦ inCell (k - 1) (child b)) ⊆ inCell k m₀ := by
          intro i hi
          obtain ⟨b, _, hib⟩ := Finset.mem_biUnion.mp hi
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hib).1, ?_⟩
          intro x hx
          rw [dyadicCell_eq_iUnion_children]
          exact Set.mem_iUnion.mpr ⟨b, (Finset.mem_filter.mp hib).2 hx⟩
        have hch_le : (childParts.map Finset.card).sum ≤ (inCell k m₀).card := by
          rw [hsum_ch, ← Finset.card_biUnion (fun b₁ _ b₂ _ hne ↦ hchild_disj (Set.mem_univ _)
            (Set.mem_univ _) hne)]
          exact Finset.card_le_card hch_sub
        have hsum_tot : Pout.card + (inCell k m₀).card ≤ S.card := by
          rw [← Finset.card_union_of_disjoint hPout_disj]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))
        dsimp only [parts]
        rw [List.map_cons, List.sum_cons]
        omega
      refine ⟨parts, Q, hQcard, ?_, hsum_parts, ?_⟩
      · intro P hP
        simp only [parts, childParts, List.mem_cons, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and] at hP
        rcases hP with rfl | ⟨b, rfl⟩
        · exact ⟨Finset.filter_subset _ _, hPout_le⟩
        · exact ⟨Finset.filter_subset _ _, hchildren b⟩
      · intro u hu v hv ⟨x, hxu, hxv⟩
        -- Helper: any object `w ∈ S` not contained in `γᶜ` nor in any child is hit by `Q`.
        have hcross_hit : ∀ w ∈ S, ¬ (V w ⊆ γᶜ) →
            (∀ b : Fin d → Bool, ¬ (V w ⊆ dyadicCell (k - 1) (child b))) →
            ∃ q ∈ Q, q ∈ V w := by
          intro w _ hnotout hnotchild
          rw [Set.not_subset] at hnotout
          obtain ⟨y, hyw, hyγ⟩ := hnotout
          have hyγ' : y ∈ dyadicCell k m₀ := not_not.mp hyγ
          rw [dyadicCell_eq_iUnion_children] at hyγ'
          obtain ⟨b, hyb⟩ := Set.mem_iUnion.mp hyγ'
          have hnotb := hnotchild b
          rw [Set.not_subset] at hnotb
          obtain ⟨z, hzw, hzb⟩ := hnotb
          obtain ⟨q, hqQb, hqw⟩ := hQb_hit b (V w) ⟨w, rfl⟩ (halign w) ⟨y, hyw, hyb⟩ ⟨z, hzw, hzb⟩
          exact ⟨q, Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hqQb⟩, hqw⟩
        by_cases hu_part : V u ⊆ γᶜ ∨ ∃ b : Fin d → Bool, V u ⊆ dyadicCell (k - 1) (child b)
        · by_cases hv_part : V v ⊆ γᶜ ∨ ∃ b : Fin d → Bool, V v ⊆ dyadicCell (k - 1) (child b)
          · -- Both lie in one of the disjoint regions `{γᶜ} ∪ {child b}`, and they share `x`,
            -- so they MUST lie in the SAME region!
            rcases hu_part with huo | ⟨bu, hbu⟩ <;> rcases hv_part with hvo | ⟨bv, hbv⟩
            · exact Or.inl ⟨Pout, by simp [parts], Finset.mem_filter.mpr ⟨hu, huo⟩,
                Finset.mem_filter.mpr ⟨hv, hvo⟩⟩
            · exfalso
              have hxγ : x ∈ γ := by
                dsimp only [γ]
                rw [dyadicCell_eq_iUnion_children]
                exact Set.mem_iUnion.mpr ⟨bv, hbv hxv⟩
              exact huo hxu hxγ
            · exfalso
              have hxγ : x ∈ γ := by
                dsimp only [γ]
                rw [dyadicCell_eq_iUnion_children]
                exact Set.mem_iUnion.mpr ⟨bu, hbu hxu⟩
              exact hvo hxv hxγ
            · have hbeq : bu = bv := by
                by_contra hne
                exact Set.disjoint_left.mp (dyadicCell_children_disjoint k m₀ hne)
                  (hbu hxu) (hbv hxv)
              subst hbeq
              refine Or.inl ⟨inCell (k - 1) (child bu), ?_, Finset.mem_filter.mpr ⟨hu, hbu⟩,
                Finset.mem_filter.mpr ⟨hv, hbv⟩⟩
              simp [parts, childParts]
          · push Not at hv_part
            obtain ⟨q, hqQ, hqv⟩ := hcross_hit v hv hv_part.1 hv_part.2
            exact Or.inr ⟨q, hqQ, Or.inr hqv⟩
        · push Not at hu_part
          obtain ⟨q, hqQ, hqu⟩ := hcross_hit u hu hu_part.1 hu_part.2
          exact Or.inr ⟨q, hqQ, Or.inl hqu⟩
  · -- Case A: hit the bottom level `1 - K` with `inCell (1 - K) m₁` heavy!
    -- Every object in `inCell (1 - K) m₁` must be the SAME singleton `{q₀}`!
    let Pin := inCell (1 - (K : ℤ)) m₁
    have hbot' : 2 ^ d * S.card < (2 ^ d + 1) * Pin.card := hbot
    have hPin_ne : Pin.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hbot'; simp at hbot'
    obtain ⟨i₀, hi₀⟩ := hPin_ne
    let q₀ : EuclideanSpace ℝ (Fin d) := Classical.choose (hfat.1 (V i₀) ⟨i₀, rfl⟩).1
    have hq₀_all : ∀ i ∈ Pin, q₀ ∈ V i := by
      intro i hi
      have hsub_i : V i ⊆ dyadicCell (1 - (K : ℤ)) m₁ := (Finset.mem_filter.mp hi).2
      have hsub_0 : V i₀ ⊆ dyadicCell (1 - (K : ℤ)) m₁ := (Finset.mem_filter.mp hi₀).2
      let qi := Classical.choose (hfat.1 (V i) ⟨i, rfl⟩).1
      have hqi_mem : qi ∈ V i := Classical.choose_spec (hfat.1 (V i) ⟨i, rfl⟩).1
      have hq0_mem : q₀ ∈ V i₀ := Classical.choose_spec (hfat.1 (V i₀) ⟨i₀, rfl⟩).1
      have heq : qi = q₀ := by
        by_contra hne
        have h1 := hδ_le_sing i (Finset.mem_filter.mp hi).1 i₀ (Finset.mem_filter.mp hi₀).1 hne
        have h2 := dist_le_of_mem_dyadicCell (hsub_i hqi_mem) (hsub_0 hq0_mem)
        linarith
      exact heq ▸ hqi_mem
    let Pout := S \ Pin
    have hPout_le : (2 ^ d + 1) * Pout.card ≤ 2 ^ d * S.card := by
      have hcard : Pout.card + Pin.card = S.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      nlinarith [hbot']
    refine ⟨[Pout], {q₀}, by simp, ?_, ?_, ?_⟩
    · intro P hP
      simp only [List.mem_singleton] at hP; subst hP
      exact ⟨Finset.sdiff_subset, hPout_le⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact Finset.card_le_card Finset.sdiff_subset
    · intro u hu v hv _
      by_cases hu_in : u ∈ Pin
      · exact Or.inr ⟨q₀, Finset.mem_singleton_self q₀, Or.inl (hq₀_all u hu_in)⟩
      · by_cases hv_in : v ∈ Pin
        · exact Or.inr ⟨q₀, Finset.mem_singleton_self q₀, Or.inr (hq₀_all v hv_in)⟩
        · exact Or.inl ⟨Pout, by simp, Finset.mem_sdiff.mpr ⟨hu, hu_in⟩,
            Finset.mem_sdiff.mpr ⟨hv, hv_in⟩⟩

/-! ### 3. Generic Fat-Object 2-Hop Spanner Master Theorems -/

/-- Projecting a 2-hop spanner of `bipartiteWithClique` on `(U, W)` (where `U` is a clique in
`intersectionGraph V`) back onto `Fin n`. -/
lemma project_clique_twoHopSpanner {d n : ℕ}
    (V : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (U W : Finset (Fin n)) (q : EuclideanSpace ℝ (Fin d)) (hq : ∀ u ∈ U, q ∈ V u)
    {H : SimpleGraph (U ⊕ W)}
    (hH : IsHopSpanner (bipartiteWithClique fun (u : U) (w : W) ↦ (V u.1 ∩ V w.1).Nonempty) 2 H) :
    ∃ H' : SimpleGraph (Fin n),
      H' ≤ intersectionGraph V ∧
      H'.edgeSet.ncard ≤ H.edgeSet.ncard ∧
      ∀ u ∈ U, ∀ w ∈ W, u ≠ w → (V u ∩ V w).Nonempty →
        ∃ p : H'.Walk u w, p.length ≤ 2 := by
  let proj : U ⊕ W → Fin n := Sum.elim Subtype.val Subtype.val
  let H' : SimpleGraph (Fin n) :=
    { Adj := fun a b ↦ a ≠ b ∧ ∃ x y : U ⊕ W, proj x = a ∧ proj y = b ∧ H.Adj x y
      symm := ⟨fun a b ⟨hne, x, y, hx, hy, hadj⟩ ↦ ⟨hne.symm, y, x, hy, hx, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  refine ⟨H', ?_, ?_, ?_⟩
  · intro a b ⟨hne, x, y, hx, hy, hadj⟩
    refine ⟨hne, ?_⟩
    have hbg := hH.le hadj
    rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
    · simp only [proj, Sum.elim_inl] at hx hy
      rw [← hx, ← hy]
      exact ⟨q, hq u₁.1 u₁.2, hq u₂.1 u₂.2⟩
    · simp only [proj, Sum.elim_inl, Sum.elim_inr] at hx hy
      rw [← hx, ← hy]
      exact hbg
    · simp only [proj, Sum.elim_inl, Sum.elim_inr] at hx hy
      rw [← hx, ← hy, Set.inter_comm]
      exact hbg
    · exact hbg.elim
  · have hsub : H'.edgeSet ⊆ (Sym2.map proj) '' H.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨_, x, y, hx, hy, hadj⟩ := he
        exact ⟨s(x, y), hadj, by simp [hx, hy]⟩
    exact (Set.ncard_le_ncard hsub ((Set.toFinite _).image _)).trans
      (Set.ncard_image_le (Set.toFinite _))
  · intro u hu w hw hne hinter
    obtain ⟨p, hp⟩ := (isHopSpanner_iff_walk.mp hH).2 (Sum.inl ⟨u, hu⟩) (Sum.inr ⟨w, hw⟩) hinter
    have hwalk : ∀ {x y : U ⊕ W} (r : H.Walk x y),
        ∃ r' : H'.Walk (proj x) (proj y), r'.length ≤ r.length := by
      intro x y r
      induction r with
      | nil => exact ⟨.nil, le_rfl⟩
      | @cons a b c hab rest ih =>
        obtain ⟨r', hr'⟩ := ih
        by_cases heq : proj a = proj b
        · exact ⟨r'.copy heq.symm rfl, by simpa using Nat.le_succ_of_le hr'⟩
        · exact ⟨Walk.cons ⟨heq, a, b, rfl, rfl, hab⟩ r', Nat.succ_le_succ hr'⟩
    obtain ⟨r', hr'⟩ := hwalk p
    exact ⟨r', hr'.trans hp⟩

/-- Helper: building a 2-hop spanner on a finite list of subgraphs and summing edge counts. -/
lemma sup_list_edgeSet_ncard_le {V : Type*} (L : List (SimpleGraph V)) :
    (L.foldr (· ⊔ ·) ⊥).edgeSet.ncard ≤ (L.map fun H ↦ H.edgeSet.ncard).sum := by
  induction L with
  | nil => simp
  | cons H rest ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (edgeSet_ncard_sup_le H _).trans (Nat.add_le_add_left ih _)

lemma mem_foldr_sup_le {V : Type*} {L : List (SimpleGraph V)} {H : SimpleGraph V}
    (hH : H ∈ L) : H ≤ L.foldr (· ⊔ ·) ⊥ := by
  induction L with
  | nil => cases hH
  | cons H' rest ih =>
    simp only [List.mem_cons] at hH
    rcases hH with rfl | hmem
    · exact le_sup_left
    · exact (ih hmem).trans le_sup_right

lemma foldr_sup_le_of_forall {V : Type*} {L : List (SimpleGraph V)} {G : SimpleGraph V}
    (h : ∀ H ∈ L, H ≤ G) : L.foldr (· ⊔ ·) ⊥ ≤ G := by
  induction L with
  | nil => exact bot_le
  | cons H' rest ih =>
    exact sup_le (h H' (List.mem_cons_self ..))
      (ih fun H hH ↦ h H (List.mem_cons_of_mem _ hH))


end Papers.arxiv_2504_05861
