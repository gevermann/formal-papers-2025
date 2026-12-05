module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.CompactDimension
public import Papers.arxiv_2505_02336.OverlapBounds
public import Papers.arxiv_2505_02336.SymbolicMetric

import PaperLib.Order.Filter.LiminfLimsup
import Papers.arxiv_2505_02336.ExtremeDimensions
import Papers.arxiv_2505_02336.GeneralDimension

/-!
# Alternating Stretch Control Estimates and Exact Intermediate Dimensions

Uniform word-count control estimates and exact Hausdorff and packing dimension formulas along
alternating progressively overlapping and totally distinct stretch classes
`MovingHole.alternatingStretchSet b m p q` (`arXiv:2505.02336`, Section 4):

- **Control estimates**: uniform two-sided exponential bounds on
  `(∑ i, wordCountVec ω k i) / (∑ i, wordCountVec ω 0 i)` across both the progressively
  overlapping stretch `(stretchBound m p q n, stretchBound m p q n + p n]` and the totally distinct
  stretch `(stretchBound m p q n + p n, stretchBound m p q n + p n + q n]` for every
  `ω ∈ alternatingStretchSet b m p q`.
- **Exact intermediate dimensions**: exact `dimH` and `packingDim`
  evaluations for `survivorSet b ω` and `dynSurvivorSet b ω` on `alternatingStretchSet b m p q`
  under the block-ratio limits.

## Main declarations

* `MovingHole.exists_wordCountVec_control_bounds`: uniform exponential upper and lower control
  bounds on `∑ i, wordCountVec ω k i` along `ω ∈ alternatingStretchSet b m p q`.
* `MovingHole.dimH_and_packingDim_of_mem_alternatingStretchSet`: exact Hausdorff and packing
  dimensions of `survivorSet b ω` for `ω ∈ alternatingStretchSet b m p q` under block-ratio limits.
* `MovingHole.dimH_and_packingDim_dynSurvivorSet_of_mem_alternatingStretchSet`: dynamical survivor
  set counterpart giving the exact Hausdorff and packing dimensions of `dynSurvivorSet b ω`.

## Source correspondence

`Revision-Kong-Sun-Wang-2025.tex`: `\label{lem:control}`, and `\label{prop:intermediate}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace MovingHole

/-! ### 1. Control estimates along alternating stretch sequences -/

section AlternatingControl

private lemma sum_wordCountVec_seg_bounds {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} {r C₁ : ℝ}
    (hbnd : ∀ v ∈ simplexCone b m, ∀ d : ℕ,
      C₁⁻¹ * r ^ d ≤ ∑ i : Fin m, (v ᵥ* M ^ d) i ∧ ∑ i : Fin m, (v ᵥ* M ^ d) i ≤ C₁ * r ^ d)
    (ω : ℕ → Fin m → Fin b) {t d : ℕ}
    (hev : wordCountVec ω (t + d) = wordCountVec ω t ᵥ* M ^ d) :
    C₁⁻¹ * r ^ d * (∑ i : Fin m, wordCountVec ω t i) ≤ ∑ i : Fin m, wordCountVec ω (t + d) i ∧
      ∑ i : Fin m, wordCountVec ω (t + d) i ≤
        C₁ * r ^ d * (∑ i : Fin m, wordCountVec ω t i) := by
  let S : ℕ → ℝ := fun j ↦ ∑ i : Fin m, wordCountVec ω j i
  have hS_pos : 0 < S t := sum_wordCountVec_pos hb hm ω t
  let v : Fin m → ℝ := fun i ↦ wordCountVec ω t i / S t
  have hv : v ∈ simplexCone b m := wordCountVec_div_sum_mem_simplexCone hb hm ω t
  have hhw : wordCountVec ω t = S t • v := funext fun i ↦ (mul_div_cancel₀ _ hS_pos.ne').symm
  have hsum : S (t + d) = S t * ∑ i : Fin m, (v ᵥ* M ^ d) i := by
    change ∑ i : Fin m, wordCountVec ω (t + d) i = _
    rw [hev]; nth_rw 1 [hhw]; rw [Matrix.smul_vecMul]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hlo := mul_le_mul_of_nonneg_left (hbnd v hv d).1 hS_pos.le
  have hhi := mul_le_mul_of_nonneg_left (hbnd v hv d).2 hS_pos.le
  change C₁⁻¹ * r ^ d * S t ≤ S (t + d) ∧ S (t + d) ≤ C₁ * r ^ d * S t
  rw [hsum]; exact ⟨by linarith, by linarith⟩

private lemma wordCountVec_stretchBound_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {C₁ : ℝ} (hC₁ : 1 < C₁)
    (hC₁_bnd : ∀ v ∈ simplexCone b m, ∀ n : ℕ,
      C₁⁻¹ * (poRoot b m) ^ n ≤ ∑ i : Fin m, (v ᵥ* (poMatrix b m) ^ n) i ∧
      ∑ i : Fin m, (v ᵥ* (poMatrix b m) ^ n) i ≤ C₁ * (poRoot b m) ^ n ∧
      C₁⁻¹ * (tdRoot b m) ^ n ≤ ∑ i : Fin m, (v ᵥ* (tdMatrix b m) ^ n) i ∧
      ∑ i : Fin m, (v ᵥ* (tdMatrix b m) ^ n) i ≤ C₁ * (tdRoot b m) ^ n)
    {p q : ℕ → ℕ} {ω : ℕ → Fin m → Fin b} (hω : ω ∈ alternatingStretchSet b m p q) (n : ℕ) :
    let S : ℕ → ℝ := fun k ↦ ∑ i : Fin m, wordCountVec ω k i
    C₁ ^ (-2 * (n : ℤ)) * (tdRoot b m) ^ (∑ i ∈ Finset.range n, q i) *
        (poRoot b m) ^ (∑ i ∈ Finset.range n, p i) * S 0 ≤ S (stretchBound m p q n) ∧
      S (stretchBound m p q n) ≤ C₁ ^ (2 * (n : ℤ)) * (b : ℝ) ^ (n * m) *
        (tdRoot b m) ^ (∑ i ∈ Finset.range n, q i) *
        (poRoot b m) ^ (∑ i ∈ Finset.range n, p i) * S 0 := by
  have hb2 : 2 ≤ b := by omega
  have hm1 : 1 ≤ m := by omega
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁
  have hη_nn : 0 ≤ tdRoot b m := (tdRoot_pos hb hm).le
  have hlam_nn : 0 ≤ poRoot b m := (poRoot_pos hb hm).le
  intro S
  induction n with
  | zero => simp [stretchBound_zero]
  | succ n ih =>
    let ℓn := stretchBound m p q n; let ℓp := ℓn + p n; let ℓpq := ℓp + q n
    have hpo_end : C₁⁻¹ * (poRoot b m) ^ (p n) * S ℓn ≤ S ℓp ∧
        S ℓp ≤ C₁ * (poRoot b m) ^ (p n) * S ℓn := by
      have hev := wordCountVec_add_eq_vecMul_poMatrix_pow hm1 (ω := ω) (k := ℓn) (p := p n)
        (fun j hj1 hj2 ↦ isProgressivelyOverlappingAt_of_mem_alternatingStretchSet hω hj1 hj2)
      exact sum_wordCountVec_seg_bounds hb2 hm1
        (fun v hv d ↦ ⟨(hC₁_bnd v hv d).1, (hC₁_bnd v hv d).2.1⟩) ω hev
    have htd_end : C₁⁻¹ * (tdRoot b m) ^ (q n) * S ℓp ≤ S ℓpq ∧
        S ℓpq ≤ C₁ * (tdRoot b m) ^ (q n) * S ℓp := by
      have hev := wordCountVec_add_eq_vecMul_tdMatrix_pow hm (ω := ω) (k := ℓp) (q := q n)
        (fun j hj1 hj2 ↦ isTotallyDistinctAt_of_mem_alternatingStretchSet hω hj1 hj2)
      exact sum_wordCountVec_seg_bounds hb2 hm1 (fun v hv d ↦ (hC₁_bnd v hv d).2.2) ω hev
    have hbuf := sum_wordCountVec_add_bounds hb2 ω ℓpq m
    rw [show stretchBound m p q (n + 1) = ℓpq + m by dsimp [ℓpq, ℓp, ℓn]; rw [stretchBound_succ]]
    have hC2_neg : C₁ ^ (-2 : ℤ) = C₁⁻¹ * C₁⁻¹ := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, sq, mul_inv]
    have hC2_pos : C₁ ^ (2 : ℤ) = C₁ * C₁ := by
      rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, sq]
    have hstep_lo :
        C₁ ^ (-2 : ℤ) * (tdRoot b m) ^ (q n) * (poRoot b m) ^ (p n) * S ℓn ≤ S (ℓpq + m) := by
      have h1 :
          C₁⁻¹ * (tdRoot b m) ^ (q n) * (C₁⁻¹ * (poRoot b m) ^ (p n) * S ℓn) ≤ S (ℓpq + m) :=
        (mul_le_mul_of_nonneg_left hpo_end.1 (by positivity)).trans (htd_end.1.trans hbuf.1)
      rw [hC2_neg]; linarith only [h1]
    have hstep_hi : S (ℓpq + m) ≤
        C₁ ^ (2 : ℤ) * (b : ℝ) ^ m * (tdRoot b m) ^ (q n) * (poRoot b m) ^ (p n) * S ℓn := by
      have h1 : S (ℓpq + m) ≤ (b : ℝ) ^ m * (C₁ * (tdRoot b m) ^ (q n) *
          (C₁ * (poRoot b m) ^ (p n) * S ℓn)) := hbuf.2.trans (mul_le_mul_of_nonneg_left
        (htd_end.2.trans (mul_le_mul_of_nonneg_left hpo_end.2 (by positivity))) (by positivity))
      rw [hC2_pos]; linarith only [h1]
    have hCn : C₁ ^ (-2 * ((n + 1 : ℕ) : ℤ)) = C₁ ^ (-2 : ℤ) * C₁ ^ (-2 * (n : ℤ)) := by
      rw [← zpow_add₀ hC₁_pos.ne']; congr 1; push_cast; ring
    have hCp : C₁ ^ (2 * ((n + 1 : ℕ) : ℤ)) = C₁ ^ (2 : ℤ) * C₁ ^ (2 * (n : ℤ)) := by
      rw [← zpow_add₀ hC₁_pos.ne']; congr 1; push_cast; ring
    have hb_exp : (b : ℝ) ^ ((n + 1) * m) = (b : ℝ) ^ m * (b : ℝ) ^ (n * m) := by
      rw [← pow_add]; congr 1; ring
    refine ⟨?_, ?_⟩
    · have h1 := (mul_le_mul_of_nonneg_left ih.1 (by positivity :
          0 ≤ C₁ ^ (-2 : ℤ) * (tdRoot b m) ^ (q n) * (poRoot b m) ^ (p n))).trans hstep_lo
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_add, pow_add, hCn]
      linarith only [h1]
    · have h1 := hstep_hi.trans (mul_le_mul_of_nonneg_left ih.2 (by positivity :
          0 ≤ C₁ ^ (2 : ℤ) * (b : ℝ) ^ m * (tdRoot b m) ^ (q n) * (poRoot b m) ^ (p n)))
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_add, pow_add, hCp, hb_exp]
      linarith only [h1]

/-- Exponential upper and lower control estimates for `∑ i, wordCountVec ω k i` along any sequence
`ω ∈ alternatingStretchSet b m p q`: there exists a constant `C₁ > 1` (independent of `p`, `q`,
`ω`, `n`, `k`) controlling every step `k` in both the progressively overlapping stretch
`(stretchBound m p q n, stretchBound m p q n + p n]` and the totally distinct stretch
`(stretchBound m p q n + p n, stretchBound m p q n + p n + q n]`. -/
theorem exists_wordCountVec_control_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ C₁ : ℝ, 1 < C₁ ∧ ∀ (p q : ℕ → ℕ) (ω : ℕ → Fin m → Fin b),
      ω ∈ alternatingStretchSet b m p q → ∀ n k : ℕ,
        (stretchBound m p q n < k → k ≤ stretchBound m p q n + p n →
          C₁ ^ (-2 * (n : ℤ) - 1) * (tdRoot b m) ^ (∑ i ∈ Finset.range n, q i) *
              (poRoot b m) ^ (k - stretchBound m p q n + ∑ i ∈ Finset.range n, p i) ≤
            (∑ i : Fin m, wordCountVec ω k i) / (∑ i : Fin m, wordCountVec ω 0 i) ∧
          (∑ i : Fin m, wordCountVec ω k i) / (∑ i : Fin m, wordCountVec ω 0 i) ≤
            C₁ ^ (2 * (n : ℤ) + 1) * (b : ℝ) ^ (n * m) *
              (tdRoot b m) ^ (∑ i ∈ Finset.range n, q i) *
              (poRoot b m) ^ (k - stretchBound m p q n + ∑ i ∈ Finset.range n, p i)) ∧
        (stretchBound m p q n + p n < k → k ≤ stretchBound m p q n + p n + q n →
          C₁ ^ (-2 * (n : ℤ) - 2) *
              (tdRoot b m) ^ (k - (stretchBound m p q n + p n) + ∑ i ∈ Finset.range n, q i) *
              (poRoot b m) ^ (∑ i ∈ Finset.range (n + 1), p i) ≤
            (∑ i : Fin m, wordCountVec ω k i) / (∑ i : Fin m, wordCountVec ω 0 i) ∧
          (∑ i : Fin m, wordCountVec ω k i) / (∑ i : Fin m, wordCountVec ω 0 i) ≤
            C₁ ^ (2 * (n : ℤ) + 2) * (b : ℝ) ^ (n * m) *
              (tdRoot b m) ^ (k - (stretchBound m p q n + p n) + ∑ i ∈ Finset.range n, q i) *
              (poRoot b m) ^ (∑ i ∈ Finset.range (n + 1), p i)) := by
  have hb2 : 2 ≤ b := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨C₁, hC₁, hC₁_bnd⟩ := exists_bound_simplexCone_pow hb hm
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁
  refine ⟨C₁, hC₁, fun p q ω hω ↦ ?_⟩
  let S : ℕ → ℝ := fun k ↦ ∑ i : Fin m, wordCountVec ω k i
  have hS_pos : ∀ k : ℕ, 0 < S k := fun k ↦ sum_wordCountVec_pos hb2 hm1 ω k
  have hη_nn : 0 ≤ tdRoot b m := (tdRoot_pos hb hm).le
  have hlam_nn : 0 ≤ poRoot b m := (poRoot_pos hb hm).le
  have hpo_seg : ∀ a k : ℕ, (∀ j : ℕ, a < j → j ≤ k → IsProgressivelyOverlappingAt ω j) →
      a ≤ k → C₁⁻¹ * (poRoot b m) ^ (k - a) * S a ≤ S k ∧
        S k ≤ C₁ * (poRoot b m) ^ (k - a) * S a := fun a k hpo hak ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hak
    have hev := wordCountVec_add_eq_vecMul_poMatrix_pow hm1
      (fun j hj1 hj2 ↦ hpo j (by omega) (by omega))
    simpa only [Nat.add_sub_cancel_left] using
      sum_wordCountVec_seg_bounds hb2 hm1
        (fun v hv d ↦ ⟨(hC₁_bnd v hv d).1, (hC₁_bnd v hv d).2.1⟩) ω hev
  have htd_seg : ∀ a k : ℕ, (∀ j : ℕ, a < j → j ≤ k → IsTotallyDistinctAt ω j) → a ≤ k →
      C₁⁻¹ * (tdRoot b m) ^ (k - a) * S a ≤ S k ∧ S k ≤ C₁ * (tdRoot b m) ^ (k - a) * S a :=
    fun a k htd hak ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hak
      have hev := wordCountVec_add_eq_vecMul_tdMatrix_pow hm
        (fun j hj1 hj2 ↦ htd j (by omega) (by omega))
      simpa only [Nat.add_sub_cancel_left] using
        sum_wordCountVec_seg_bounds hb2 hm1 (fun v hv d ↦ (hC₁_bnd v hv d).2.2) ω hev
  have hS_ell := fun n ↦ wordCountVec_stretchBound_bounds hb hm hC₁ hC₁_bnd hω n
  intro n
  have hpo_part : ∀ k : ℕ, stretchBound m p q n < k → k ≤ stretchBound m p q n + p n →
      C₁ ^ (-2 * (n : ℤ) - 1) * (tdRoot b m) ^ (∑ i ∈ Finset.range n, q i) *
          (poRoot b m) ^ (k - stretchBound m p q n + ∑ i ∈ Finset.range n, p i) ≤ S k / S 0 ∧
      S k / S 0 ≤ C₁ ^ (2 * (n : ℤ) + 1) * (b : ℝ) ^ (n * m) *
          (tdRoot b m) ^ (∑ i ∈ Finset.range n, q i) *
          (poRoot b m) ^ (k - stretchBound m p q n + ∑ i ∈ Finset.range n, p i) := by
    intro k hk₁ hk₂
    have hseg := hpo_seg (stretchBound m p q n) k (fun j hj1 hj2 ↦
      isProgressivelyOverlappingAt_of_mem_alternatingStretchSet hω hj1 (hj2.trans hk₂)) hk₁.le
    have hℓ := hS_ell n
    have hexp_lo : C₁ ^ (-2 * (n : ℤ) - 1) = C₁⁻¹ * C₁ ^ (-2 * (n : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hC₁_pos.ne']; congr 1; ring
    have hexp_hi : C₁ ^ (2 * (n : ℤ) + 1) = C₁ * C₁ ^ (2 * (n : ℤ)) := by
      rw [show C₁ * C₁ ^ (2 * (n : ℤ)) = C₁ ^ (1 : ℤ) * C₁ ^ (2 * (n : ℤ)) by rw [zpow_one],
        ← zpow_add₀ hC₁_pos.ne']; congr 1; ring
    rw [le_div_iff₀ (hS_pos 0), div_le_iff₀ (hS_pos 0)]
    refine ⟨?_, ?_⟩
    · have hs1 :
          C₁⁻¹ * (poRoot b m) ^ (k - stretchBound m p q n) * S (stretchBound m p q n) ≤ S k := by
        simpa only [mul_assoc] using hseg.1
      have h1 := (mul_le_mul_of_nonneg_left hℓ.1 (by positivity)).trans hs1
      rw [hexp_lo, pow_add]; linarith only [h1]
    · have hs2 :
          S k ≤ C₁ * (poRoot b m) ^ (k - stretchBound m p q n) * S (stretchBound m p q n) := by
        simpa only [mul_assoc] using hseg.2
      have h1 := hs2.trans (mul_le_mul_of_nonneg_left hℓ.2 (by positivity))
      rw [hexp_hi, pow_add]; linarith only [h1]
  refine fun k ↦ ⟨hpo_part k, fun hk₁ hk₂ ↦ ?_⟩
  have hmid : C₁ ^ (-2 * (n : ℤ) - 1) * (tdRoot b m) ^ (∑ i ∈ Finset.range n, q i) *
        (poRoot b m) ^ (∑ i ∈ Finset.range (n + 1), p i) * S 0 ≤ S (stretchBound m p q n + p n) ∧
      S (stretchBound m p q n + p n) ≤ C₁ ^ (2 * (n : ℤ) + 1) * (b : ℝ) ^ (n * m) *
        (tdRoot b m) ^ (∑ i ∈ Finset.range n, q i) *
        (poRoot b m) ^ (∑ i ∈ Finset.range (n + 1), p i) * S 0 := by
    by_cases hp0 : p n = 0
    · have hℓ := hS_ell n; have h0le := (hS_pos 0).le
      rw [hp0, add_zero, Finset.sum_range_succ, hp0, add_zero]
      have hlo_c : C₁ ^ (-2 * (n : ℤ) - 1) ≤ C₁ ^ (-2 * (n : ℤ)) :=
        zpow_le_zpow_right₀ hC₁.le (by omega)
      have hhi_c : C₁ ^ (2 * (n : ℤ)) ≤ C₁ ^ (2 * (n : ℤ) + 1) :=
        zpow_le_zpow_right₀ hC₁.le (by omega)
      exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          hlo_c (by positivity)) (by positivity)) h0le).trans hℓ.1,
        hℓ.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi_c (by positivity))
            (by positivity)) (by positivity)) h0le)⟩
    · have hm' := hpo_part (stretchBound m p q n + p n) (by omega) le_rfl
      rw [Nat.add_sub_cancel_left, show p n + ∑ i ∈ Finset.range n, p i =
        ∑ i ∈ Finset.range (n + 1), p i by rw [Finset.sum_range_succ, add_comm]] at hm'
      exact ⟨(le_div_iff₀ (hS_pos 0)).mp hm'.1, (div_le_iff₀ (hS_pos 0)).mp hm'.2⟩
  have hseg := htd_seg (stretchBound m p q n + p n) k
    (fun j hj1 hj2 ↦ isTotallyDistinctAt_of_mem_alternatingStretchSet hω hj1 (hj2.trans hk₂)) hk₁.le
  have hexp_lo : C₁ ^ (-2 * (n : ℤ) - 2) = C₁⁻¹ * C₁ ^ (-2 * (n : ℤ) - 1) := by
    rw [← zpow_neg_one, ← zpow_add₀ hC₁_pos.ne']; congr 1; ring
  have hexp_hi : C₁ ^ (2 * (n : ℤ) + 2) = C₁ * C₁ ^ (2 * (n : ℤ) + 1) := by
    rw [show C₁ * C₁ ^ (2 * (n : ℤ) + 1) = C₁ ^ (1 : ℤ) * C₁ ^ (2 * (n : ℤ) + 1) by rw [zpow_one],
      ← zpow_add₀ hC₁_pos.ne']; congr 1; ring
  rw [le_div_iff₀ (hS_pos 0), div_le_iff₀ (hS_pos 0)]
  refine ⟨?_, ?_⟩
  · have hs1 : C₁⁻¹ * (tdRoot b m) ^ (k - (stretchBound m p q n + p n)) *
        S (stretchBound m p q n + p n) ≤ S k := by simpa only [mul_assoc] using hseg.1
    have h1 := (mul_le_mul_of_nonneg_left hmid.1 (by positivity)).trans hs1
    rw [hexp_lo, pow_add]; linarith only [h1]
  · have hs2 : S k ≤ C₁ * (tdRoot b m) ^ (k - (stretchBound m p q n + p n)) *
        S (stretchBound m p q n + p n) := by simpa only [mul_assoc] using hseg.2
    have h1 := hs2.trans (mul_le_mul_of_nonneg_left hmid.2 (by positivity))
    rw [hexp_hi, pow_add]; linarith only [h1]

private lemma log_div_ctrl_of_zpow_bounds {b m n A B : ℕ} {e : ℤ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {C₁ Sk S0 : ℝ} (hC₁ : 1 < C₁) (hSk : 0 < Sk) (hS0 : 0 < S0) (he2 : e ≤ 2)
    (hlo : C₁ ^ (-2 * (n : ℤ) - e) * (tdRoot b m) ^ A * (poRoot b m) ^ B ≤ Sk / S0)
    (hhi : Sk / S0 ≤
      C₁ ^ (2 * (n : ℤ) + e) * (b : ℝ) ^ (n * m) * (tdRoot b m) ^ A * (poRoot b m) ^ B) :
    (A : ℝ) * Real.log (tdRoot b m) + (B : ℝ) * Real.log (poRoot b m) -
        ((2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log S0|) ≤ Real.log Sk ∧
      Real.log Sk ≤ (A : ℝ) * Real.log (tdRoot b m) + (B : ℝ) * Real.log (poRoot b m) +
          ((2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b + |Real.log S0|) := by
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁
  have hη_pos : 0 < tdRoot b m := tdRoot_pos hb hm
  have hlam_pos : 0 < poRoot b m := poRoot_pos hb hm
  have h1 := Real.log_le_log (by positivity) hlo
  have h2 := Real.log_le_log (div_pos hSk hS0) hhi
  rw [Real.log_div hSk.ne' hS0.ne', Real.log_mul (by positivity) (pow_ne_zero _ hlam_pos.ne'),
    Real.log_mul (by positivity) (pow_ne_zero _ hη_pos.ne'),
    Real.log_zpow, Real.log_pow, Real.log_pow] at h1
  rw [Real.log_div hSk.ne' hS0.ne', Real.log_mul (by positivity) (pow_ne_zero _ hlam_pos.ne'),
    Real.log_mul (by positivity) (pow_ne_zero _ hη_pos.ne'),
    Real.log_mul (by positivity) (pow_ne_zero _ (by positivity)),
    Real.log_zpow, Real.log_pow, Real.log_pow, Real.log_pow] at h2
  have hCe := mul_le_mul_of_nonneg_right (by exact_mod_cast he2 : (e : ℝ) ≤ 2) (Real.log_pos hC₁).le
  have habs : -|Real.log S0| ≤ Real.log S0 ∧ Real.log S0 ≤ |Real.log S0| :=
    ⟨neg_abs_le _, le_abs_self _⟩
  push_cast at h1 h2; exact ⟨by linarith, by linarith⟩

end AlternatingControl

/-! ### 2. Exact intermediate Hausdorff and packing dimensions -/

section AlternatingDimensions

private abbrev partSum (u : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, u i

private lemma partSum_add_pos {p q : ℕ → ℕ} (hp_pos : ∀ n : ℕ, 1 ≤ p n) {n : ℕ} (hn : 1 ≤ n) :
    0 < partSum (fun i ↦ p i + q i) n := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp [partSum]; rw [Finset.sum_range_succ]; have := hp_pos n'; omega

private lemma le_partSum_add {p q : ℕ → ℕ} (hp_pos : ∀ n : ℕ, 1 ≤ p n) (n : ℕ) :
    n ≤ partSum (fun i ↦ p i + q i) n := by
  induction n with
  | zero => simp [partSum]
  | succ n ih => dsimp [partSum] at ih ⊢; rw [Finset.sum_range_succ]; have := hp_pos n; omega

private noncomputable abbrev wordVecGrowth (b : ℕ) {m : ℕ} (ω : ℕ → Fin m → Fin b) (k : ℕ) : ℝ :=
  Real.log (∑ i : Fin m, wordCountVec ω k i) / ((k : ℝ) * Real.log b)

private noncomputable abbrev blockErr (b m : ℕ) (p q : ℕ → ℕ) (ω : ℕ → Fin m → Fin b)
    (C₁ : ℝ) (n : ℕ) : ℝ :=
  ((2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b +
    |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|) /
    ((partSum (fun i ↦ p i + q i) n : ℝ) * Real.log b)

private lemma dimH_and_packingDim_eq_wordCountVec {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (ω : ℕ → Fin m → Fin b) :
    dimH (survivorSet b ω) = ENNReal.ofReal (liminf (wordVecGrowth b ω) atTop) ∧
      packingDim (survivorSet b ω) = ENNReal.ofReal (limsup (wordVecGrowth b ω) atTop) ∧
      IsBoundedUnder (· ≤ ·) atTop (wordVecGrowth b ω) ∧
      IsBoundedUnder (· ≥ ·) atTop (wordVecGrowth b ω) := by
  let wvs := wordVecGrowth b ω
  have hb2 : 2 ≤ b := by omega
  have hm1 : 1 ≤ m := by omega
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hw_lo := (isBoundedUnder_wordGrowthSeq hb2 hm1 ω).2.1
  have hw_hi := (isBoundedUnder_wordGrowthSeq hb2 hm1 ω).1
  have hdiff : Tendsto (fun k ↦ wvs k - wordGrowthSeq b ω k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((m + 1 : ℕ) : ℝ)
    refine squeeze_zero' ?_ ?_ h0 <;> filter_upwards [eventually_ge_atTop 1] with k hk
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hcard := sum_wordCountVec_card_bounds hb2 hm1 ω k
      have hpos : (0 : ℝ) < (survivorWords ω k).card :=
        Nat.cast_pos.mpr (card_survivorWords_pos hb2 hm1 ω k)
      rw [show wvs k - wordGrowthSeq b ω k = (Real.log (∑ i : Fin m, wordCountVec ω k i) -
        Real.log ((survivorWords ω k).card : ℝ)) / ((k : ℝ) * Real.log b) by
          rw [wordGrowthSeq_def, sub_div]]
      exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hpos hcard.1)) (mul_pos hk_pos hlogb).le
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hcard := sum_wordCountVec_card_bounds hb2 hm1 ω k
      have hpos : (0 : ℝ) < (survivorWords ω k).card :=
        Nat.cast_pos.mpr (card_survivorWords_pos hb2 hm1 ω k)
      have hlog := Real.log_le_log (sum_wordCountVec_pos hb2 hm1 ω k) hcard.2
      rw [Real.log_mul (by positivity) hpos.ne', Real.log_pow] at hlog
      rw [show wvs k - wordGrowthSeq b ω k = (Real.log (∑ i : Fin m, wordCountVec ω k i) -
        Real.log ((survivorWords ω k).card : ℝ)) / ((k : ℝ) * Real.log b) by
          rw [wordGrowthSeq_def, sub_div]]
      exact (div_le_div_of_nonneg_right (by linarith) (mul_pos hk_pos hlogb).le).trans_eq
        (mul_div_mul_right _ _ hlogb.ne')
  have hS_bdd_hi : IsBoundedUnder (· ≤ ·) atTop wvs := by
    obtain ⟨M, hM⟩ := hw_hi
    refine ⟨M + 1, eventually_map.mpr ?_⟩
    filter_upwards [show ∀ᶠ k in atTop, wordGrowthSeq b ω k ≤ M from by
      simpa [eventually_map] using hM, hdiff.eventually (gt_mem_nhds zero_lt_one)] with k h1 h2
    linarith
  have hS_bdd_lo : IsBoundedUnder (· ≥ ·) atTop wvs := by
    obtain ⟨m₀, hm₀⟩ := hw_lo
    refine ⟨m₀ - 1, eventually_map.mpr ?_⟩
    filter_upwards [show ∀ᶠ k in atTop, m₀ ≤ wordGrowthSeq b ω k from by
      simpa [eventually_map] using hm₀,
      hdiff.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with k h1 h2
    linarith
  have hlim_inf : liminf wvs atTop = liminf (wordGrowthSeq b ω) atTop := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_of_forall_lt_imp_le_of_dense fun d hd ↦
        le_liminf_of_le hw_hi.isCoboundedUnder_ge
          (((eventually_lt_of_lt_liminf hc hS_bdd_lo).and
            (hdiff.eventually (gt_mem_nhds (sub_pos.mpr hd : 0 < c - d)))).mono
              fun _ ⟨h1, h2⟩ ↦ by linarith)
    · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_of_forall_lt_imp_le_of_dense fun d hd ↦
        le_liminf_of_le hS_bdd_hi.isCoboundedUnder_ge
          (((eventually_lt_of_lt_liminf hc hw_lo).and
            (hdiff.eventually (lt_mem_nhds (sub_neg.mpr hd : d - c < 0)))).mono
              fun _ ⟨h1, h2⟩ ↦ by linarith)
  have hlim_sup : limsup wvs atTop = limsup (wordGrowthSeq b ω) atTop := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hS_bdd_lo.isCoboundedUnder_le
        (((eventually_lt_of_limsup_lt (b := limsup (wordGrowthSeq b ω) atTop + ε / 2)
            (by linarith) hw_hi).and
          (hdiff.eventually (gt_mem_nhds (half_pos hε)))).mono fun _ ⟨h1, h2⟩ ↦ by linarith)
    · refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hw_lo.isCoboundedUnder_le
        (((eventually_lt_of_limsup_lt (b := limsup wvs atTop + ε / 2)
            (by linarith) hS_bdd_hi).and
          (hdiff.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hε))))).mono
            fun _ ⟨h1, h2⟩ ↦ by linarith)
  rw [dimH_survivorSet hb hm1 ω, packingDim_survivorSet hb hm1 ω, ← hlim_inf, ← hlim_sup]
  exact ⟨rfl, rfl, hS_bdd_hi, hS_bdd_lo⟩

private lemma weighted_log_div_add_left_le {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {n₁ n₂ n k₁ k₂ : ℕ} (h12 : 0 < n₁ + n₂) (hk₁ : k₁ = n₁ + n) (hk₂ : k₂ = n₁ + n₂ + n) :
    ((k₁ : ℝ) * Real.log (tdRoot b m) + (n₂ : ℝ) * Real.log (poRoot b m)) /
        ((k₂ : ℝ) * Real.log b) ≤
      ((n₁ : ℝ) * Real.log (tdRoot b m) + (n₂ : ℝ) * Real.log (poRoot b m)) /
        (((n₁ + n₂ : ℕ) : ℝ) * Real.log b) := by
  have hraw := (weighted_log_ineq hb hm (n₁ := n₁) (n₂ := n₂) (n := n) h12).1
  rw [show (k₁ : ℝ) = (n₁ : ℝ) + n by exact_mod_cast hk₁,
    show (k₂ : ℝ) = (n₁ : ℝ) + n₂ + n by exact_mod_cast hk₂, Nat.cast_add n₁ n₂]
  simpa only [div_div] using div_le_div_of_nonneg_right hraw
    (Real.log_pos (by exact_mod_cast (by omega : 1 < b))).le

private lemma weighted_log_div_add_right_le {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {n₁ n₂ n k₁ k₂ : ℕ} (h12 : 0 < n₁ + n₂) (hk₁ : k₁ = n₂ + n) (hk₂ : k₂ = n₁ + n₂ + n) :
    ((n₁ : ℝ) * Real.log (tdRoot b m) + (n₂ : ℝ) * Real.log (poRoot b m)) /
        (((n₁ + n₂ : ℕ) : ℝ) * Real.log b) ≤
      ((n₁ : ℝ) * Real.log (tdRoot b m) + (k₁ : ℝ) * Real.log (poRoot b m)) /
        ((k₂ : ℝ) * Real.log b) := by
  have hraw := (weighted_log_ineq hb hm (n₁ := n₁) (n₂ := n₂) (n := n) h12).2
  rw [show (k₁ : ℝ) = (n₂ : ℝ) + n by exact_mod_cast hk₁,
    show (k₂ : ℝ) = (n₁ : ℝ) + n₂ + n by exact_mod_cast hk₂, Nat.cast_add n₁ n₂]
  simpa only [div_div] using div_le_div_of_nonneg_right hraw
    (Real.log_pos (by exact_mod_cast (by omega : 1 < b))).le

private lemma div_le_err_of_num_le (a err_num k : ℝ) {L logb : ℝ} (hnum : 0 ≤ err_num)
    (ha : a ≤ err_num) (hL : 0 < L) (hLk : L ≤ k) (hlogb : 0 < logb) :
    a / (k * logb) ≤ err_num / (L * logb) :=
  div_le_div₀ hnum ha (mul_pos hL hlogb) (mul_le_mul_of_nonneg_right hLk hlogb.le)

private lemma sub_div_le_div_of_sub_le {A E E' logS k L logb : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hLk : L ≤ k) (hlogb : 0 < logb)
    (hE : 0 ≤ E) (hEE' : E' ≤ E) (hlog : A - E' ≤ logS) :
    A / (k * logb) - E / (L * logb) ≤ logS / (k * logb) := by
  have hdiv := div_le_div_of_nonneg_right hlog (mul_pos hk hlogb).le
  have herr := div_le_err_of_num_le E' E k hE hEE' hL hLk hlogb
  rw [sub_div] at hdiv; linarith only [hdiv, herr]

private lemma div_le_div_add_of_le_add {A E E' logS k L logb : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hLk : L ≤ k) (hlogb : 0 < logb)
    (hE : 0 ≤ E) (hE' : E' ≤ E) (hlog : logS ≤ A + E') :
    logS / (k * logb) ≤ A / (k * logb) + E / (L * logb) := by
  have hdiv := div_le_div_of_nonneg_right hlog (mul_pos hk hlogb).le
  have herr := div_le_err_of_num_le E' E k hE hE' hL hLk hlogb
  rw [add_div] at hdiv; linarith only [hdiv, herr]

private lemma err_num_nonneg_and_ge {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {C₁ S0 : ℝ} (hC₁ : 1 < C₁) (n : ℕ) :
    let err_num : ℝ :=
      (2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b + |Real.log S0|
    0 ≤ err_num ∧
      (n : ℝ) * (m : ℝ) * Real.log (poRoot b m) +
        ((2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log S0|) ≤ err_num := by
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have h1 := mul_le_mul_of_nonneg_left (Real.log_lt_log (poRoot_pos hb hm) (poRoot_lt hb hm)).le
    (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m))
  refine ⟨add_nonneg (add_nonneg (mul_nonneg (by positivity) (Real.log_pos hC₁).le)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)) hlogb.le)) (abs_nonneg _),
    by linarith only [h1]⟩

private lemma wvs_buffer_interval_bounds_aux {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {p q : ℕ → ℕ} {ω : ℕ → Fin m → Fin b} {C₁ : ℝ} (hC₁ : 1 < C₁)
    (hp_pos : ∀ n, 1 ≤ p n) (hq_pos : ∀ n, 1 ≤ q n)
    (hlogS_ctrl_2 : ∀ n k : ℕ,
      stretchBound m p q n + p n < k → k ≤ stretchBound m p q n + p n + q n →
        ((k - (stretchBound m p q n + p n) + partSum q n : ℕ) : ℝ) * Real.log (tdRoot b m) +
            (partSum p (n + 1) : ℝ) * Real.log (poRoot b m) -
            ((2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|) ≤
          Real.log (∑ i : Fin m, wordCountVec ω k i) ∧
        Real.log (∑ i : Fin m, wordCountVec ω k i) ≤
          ((k - (stretchBound m p q n + p n) + partSum q n : ℕ) : ℝ) * Real.log (tdRoot b m) +
            (partSum p (n + 1) : ℝ) * Real.log (poRoot b m) +
            ((2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b +
              |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|))
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hk_gt_sub : stretchBound m p q (n + 1) - m < k)
    (hk₂ : k ≤ stretchBound m p q (n + 1)) :
    let Ltilde := partSum (fun i ↦ p i + q i)
    ((((partSum q (n + 1) : ℝ) * Real.log (tdRoot b m) +
        (partSum p (n + 1) : ℝ) * Real.log (poRoot b m)) / ((Ltilde (n + 1) : ℝ) * Real.log b)) *
      ((Ltilde (n + 1) : ℝ) / ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) *
      (((stretchBound m p q (n + 1) - m : ℕ) : ℝ) / (stretchBound m p q (n + 1) : ℝ)) -
        blockErr b m p q ω C₁ n) ≤ wordVecGrowth b ω k ∧
    wordVecGrowth b ω k ≤
      ((((partSum q (n + 1) : ℝ) * Real.log (tdRoot b m) +
          (partSum p (n + 1) : ℝ) * Real.log (poRoot b m)) / ((Ltilde (n + 1) : ℝ) * Real.log b)) *
        ((Ltilde (n + 1) : ℝ) / ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) +
        (blockErr b m p q ω C₁ n + ((m : ℝ) * Real.log b) / ((Ltilde n : ℝ) * Real.log b))) := by
  let Ltilde := partSum (fun i ↦ p i + q i)
  let S : ℕ → ℝ := fun j ↦ ∑ i : Fin m, wordCountVec ω j i
  have hLtilde_pos : ∀ j : ℕ, 1 ≤ j → 0 < Ltilde j := fun _ hj ↦ partSum_add_pos hp_pos hj
  have hS_pos : ∀ j : ℕ, 0 < S j := fun j ↦ sum_wordCountVec_pos (by omega) (by omega) ω j
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlogη_pos : 0 < Real.log (tdRoot b m) := Real.log_pos (one_lt_tdRoot hb hm)
  have hloglam_pos : 0 < Real.log (poRoot b m) := Real.log_pos (one_lt_poRoot hb hm)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hLp : (0 : ℝ) < Ltilde n := Nat.cast_pos.mpr (hLtilde_pos n hn)
  have hL_le_k : (Ltilde n : ℝ) ≤ k := by
    have h_ell_sub_le : Ltilde n ≤ stretchBound m p q (n + 1) - m := by
      rw [stretchBound_succ, stretchBound_def]; dsimp [Ltilde, partSum]; omega
    exact Nat.cast_le.mpr (h_ell_sub_le.trans hk_gt_sub.le)
  let err_num : ℝ :=
    (2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b + |Real.log (S 0)|
  have hnum_err_pos : 0 ≤ err_num := (err_num_nonneg_and_ge hb hm hC₁ (S0 := S 0) n).1
  have h_ell_sub_eq : stretchBound m p q (n + 1) - m = stretchBound m p q n + p n + q n := by
    rw [stretchBound_succ]; omega
  have h_sub_pos : (0 : ℝ) < ((stretchBound m p q (n + 1) - m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by rw [h_ell_sub_eq]; have := hp_pos n; omega)
  have hk_ge_sub : ((stretchBound m p q (n + 1) - m : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr hk_gt_sub.le
  have hSk_bounds := sum_wordCountVec_add_bounds (by omega) ω (stretchBound m p q (n + 1) - m)
    (k - (stretchBound m p q (n + 1) - m))
  rw [show stretchBound m p q (n + 1) - m + (k - (stretchBound m p q (n + 1) - m)) = k by omega]
    at hSk_bounds
  have hS_sub_hi : S k ≤ (b : ℝ) ^ m * S (stretchBound m p q (n + 1) - m) :=
    hSk_bounds.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b))
        (by rw [stretchBound_succ] at hk₂; omega)) (hS_pos _).le)
  have hsub_ctrl := hlogS_ctrl_2 n (stretchBound m p q (n + 1) - m)
    (by rw [h_ell_sub_eq]; have := hq_pos n; omega) (by rw [h_ell_sub_eq])
  rw [show stretchBound m p q (n + 1) - m - (stretchBound m p q n + p n) + partSum q n =
    partSum q (n + 1) by
      dsimp only [partSum]; rw [h_ell_sub_eq, Finset.sum_range_succ]; omega] at hsub_ctrl
  have hlogS_lo := Real.log_le_log (hS_pos _) hSk_bounds.1
  have hlogS_hi : Real.log (S k) ≤
      (m : ℝ) * Real.log b + Real.log (S (stretchBound m p q (n + 1) - m)) := by
    have h := Real.log_le_log (hS_pos k) hS_sub_hi
    rwa [Real.log_mul (pow_ne_zero _ (by positivity)) (hS_pos _).ne', Real.log_pow] at h
  have hLp1_pos : (0 : ℝ) < Ltilde (n + 1) := Nat.cast_pos.mpr (hLtilde_pos (n + 1) (by omega))
  let num_n1 : ℝ :=
    (partSum q (n + 1) : ℝ) * Real.log (tdRoot b m) +
      (partSum p (n + 1) : ℝ) * Real.log (poRoot b m)
  have hnum_pos : 0 ≤ num_n1 := by dsimp [num_n1]; positivity
  have hlogS_hi' : Real.log (S k) ≤ num_n1 + (err_num + (m : ℝ) * Real.log b) := by
    dsimp [num_n1, err_num]; linarith only [hlogS_hi, hsub_ctrl.2]
  have heLo : (2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (S 0)| ≤ err_num := by
    dsimp [err_num]; linarith [show 0 ≤ (n : ℝ) * (m : ℝ) * Real.log b by positivity]
  have hlo_b := sub_div_le_div_of_sub_le hk_pos hLp hL_le_k hlogb hnum_err_pos heLo
    (hsub_ctrl.1.trans hlogS_lo)
  have hhi_b := div_le_div_add_of_le_add hk_pos hLp hL_le_k hlogb
    (by positivity : 0 ≤ err_num + (m : ℝ) * Real.log b) le_rfl hlogS_hi'
  have hrew_lo : (num_n1 / ((Ltilde (n + 1) : ℝ) * Real.log b)) *
      ((Ltilde (n + 1) : ℝ) / ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) *
      (((stretchBound m p q (n + 1) - m : ℕ) : ℝ) / (stretchBound m p q (n + 1) : ℝ)) =
      num_n1 / ((stretchBound m p q (n + 1) : ℝ) * Real.log b) := by
    field_simp [hLp1_pos.ne', h_sub_pos.ne']
  have hle_k := div_le_div_of_nonneg_left hnum_pos (mul_pos hk_pos hlogb)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk₂) hlogb.le)
  have hrew_hi : (num_n1 / ((Ltilde (n + 1) : ℝ) * Real.log b)) *
      ((Ltilde (n + 1) : ℝ) / ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) =
      num_n1 / (((stretchBound m p q (n + 1) - m : ℕ) : ℝ) * Real.log b) := by
    field_simp [hLp1_pos.ne']
  have hle_sub := div_le_div_of_nonneg_left hnum_pos (mul_pos h_sub_pos hlogb)
    (mul_le_mul_of_nonneg_right hk_ge_sub hlogb.le)
  have hadd_split : (err_num + (m : ℝ) * Real.log b) / ((Ltilde n : ℝ) * Real.log b) =
      err_num / ((Ltilde n : ℝ) * Real.log b) +
        ((m : ℝ) * Real.log b) / ((Ltilde n : ℝ) * Real.log b) := add_div ..
  exact ⟨by
      dsimp only [num_n1, wordVecGrowth, blockErr] at hrew_lo hle_k hlo_b ⊢
      linarith only [hrew_lo, hle_k, hlo_b],
    by
      dsimp only [num_n1, wordVecGrowth, blockErr] at hrew_hi hle_sub hhi_b ⊢
      linarith only [hrew_hi, hle_sub, hhi_b, hadd_split]⟩

private lemma wvs_po_interval_bounds_aux {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {p q : ℕ → ℕ} {ω : ℕ → Fin m → Fin b} {C₁ : ℝ} (hC₁ : 1 < C₁)
    (hp_pos : ∀ n, 1 ≤ p n)
    (hlogS_ctrl_1 : ∀ n k, stretchBound m p q n < k → k ≤ stretchBound m p q n + p n →
      (partSum q n : ℝ) * Real.log (tdRoot b m) +
          ((k - stretchBound m p q n + partSum p n : ℕ) : ℝ) * Real.log (poRoot b m) -
          ((2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|) ≤
        Real.log (∑ i : Fin m, wordCountVec ω k i) ∧
      Real.log (∑ i : Fin m, wordCountVec ω k i) ≤
        (partSum q n : ℝ) * Real.log (tdRoot b m) +
          ((k - stretchBound m p q n + partSum p n : ℕ) : ℝ) * Real.log (poRoot b m) +
          ((2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b +
            |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|))
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk₁ : stretchBound m p q n < k)
    (hk_p : k ≤ stretchBound m p q n + p n) :
    let P := partSum p; let Q := partSum q; let Ltilde := partSum (fun i ↦ p i + q i)
    let err := blockErr b m p q ω C₁
    ((Q n : ℝ) * Real.log (tdRoot b m) + (P n : ℝ) * Real.log (poRoot b m)) /
        ((Ltilde n : ℝ) * Real.log b) - err n ≤ wordVecGrowth b ω k ∧
      wordVecGrowth b ω k ≤
        ((Q n : ℝ) * Real.log (tdRoot b m) + (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
          (((Ltilde n : ℝ) + (p n : ℝ)) * Real.log b) + err n := by
  let P := partSum p; let Q := partSum q; let Ltilde := partSum (fun i ↦ p i + q i)
  let S : ℕ → ℝ := fun j ↦ ∑ i : Fin m, wordCountVec ω j i
  have hLtilde_eq : Ltilde n = P n + Q n := Finset.sum_add_distrib
  have hP1 : P (n + 1) = P n + p n := Finset.sum_range_succ p n
  have hLtilde_pos : 0 < Ltilde n := partSum_add_pos hp_pos hn
  have hstretch_eq : stretchBound m p q n = Ltilde n + m * n := stretchBound_def ..
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlogη_pos : 0 < Real.log (tdRoot b m) := Real.log_pos (one_lt_tdRoot hb hm)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hLp : (0 : ℝ) < Ltilde n := Nat.cast_pos.mpr hLtilde_pos
  have hL_le_k : (Ltilde n : ℝ) ≤ k := Nat.cast_le.mpr (by omega)
  let err_num : ℝ :=
    (2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b + |Real.log (S 0)|
  obtain ⟨hnum_err_pos, he_nm⟩ := err_num_nonneg_and_ge hb hm hC₁ (S0 := S 0) n
  have hmn : m * n = n * m := Nat.mul_comm m n
  have h1 := hlogS_ctrl_1 n k hk₁ hk_p
  have hw_lo := weighted_log_div_add_right_le hb hm
    (by omega : 0 < Q n + P n)
    (n := k - stretchBound m p q n + n * m) (k₁ := k - stretchBound m p q n + P n + n * m)
    (k₂ := k) (by omega) (by omega)
  rw [show Q n + P n = Ltilde n from by omega] at hw_lo
  have hw_hi : (((Q n + n * m : ℕ) : ℝ) * Real.log (tdRoot b m) +
        ((k - stretchBound m p q n + P n : ℕ) : ℝ) * Real.log (poRoot b m)) /
        ((k : ℝ) * Real.log b) ≤
      ((Q n : ℝ) * Real.log (tdRoot b m) + (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
        (((Ltilde n : ℝ) + (p n : ℝ)) * Real.log b) := by
    have h12 := weighted_log_div_add_right_le hb hm
      (by omega : 0 < (Q n + n * m) + (k - stretchBound m p q n + P n))
      (n := stretchBound m p q n + p n - k) (k₁ := P (n + 1)) (k₂ := stretchBound m p q n + p n)
      (by omega) (by omega)
    rw [show (Q n + n * m) + (k - stretchBound m p q n + P n) = k from by omega] at h12
    have h13 := weighted_log_div_add_left_le hb hm
      (by have := hp_pos n; omega : 0 < Q n + P (n + 1))
      (n := n * m) (k₁ := Q n + n * m) (k₂ := stretchBound m p q n + p n) rfl (by omega)
    rw [show ((Q n + P (n + 1) : ℕ) : ℝ) = (Ltilde n : ℝ) + (p n : ℝ) by
      exact_mod_cast (by omega : Q n + P (n + 1) = Ltilde n + p n)] at h13
    exact h12.trans h13
  have hlo_s : (Q n : ℝ) * Real.log (tdRoot b m) +
        ((k - stretchBound m p q n + P n + n * m : ℕ) : ℝ) * Real.log (poRoot b m) -
        ((n : ℝ) * (m : ℝ) * Real.log (poRoot b m) +
          ((2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (S 0)|)) ≤ Real.log (S k) := by
    have h1_lo := h1.1
    rw [show ((k - stretchBound m p q n + P n + n * m : ℕ) : ℝ) =
      ((k - stretchBound m p q n + P n : ℕ) : ℝ) + (n : ℝ) * (m : ℝ) by
        rw [Nat.cast_add, Nat.cast_mul], add_mul]
    linarith only [h1_lo]
  have hhi_s : Real.log (S k) ≤
      (((Q n + n * m : ℕ) : ℝ) * Real.log (tdRoot b m) +
        ((k - stretchBound m p q n + P n : ℕ) : ℝ) * Real.log (poRoot b m)) + err_num := by
    have h1_hi := h1.2
    have hnm_nn : 0 ≤ (n : ℝ) * (m : ℝ) * Real.log (tdRoot b m) := by positivity
    rw [show ((Q n + n * m : ℕ) : ℝ) = (Q n : ℝ) + (n : ℝ) * (m : ℝ) by
      rw [Nat.cast_add, Nat.cast_mul], add_mul]
    dsimp [err_num]; linarith only [h1_hi, hnm_nn]
  have hlo_b := sub_div_le_div_of_sub_le hk_pos hLp hL_le_k hlogb hnum_err_pos he_nm hlo_s
  have hhi_b := div_le_div_add_of_le_add hk_pos hLp hL_le_k hlogb hnum_err_pos le_rfl hhi_s
  exact ⟨by dsimp only [wordVecGrowth, blockErr]; linarith only [hlo_b, hw_lo],
    by dsimp only [wordVecGrowth, blockErr]; linarith only [hhi_b, hw_hi]⟩

private lemma wvs_interval_bounds_aux {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {p q : ℕ → ℕ} {ω : ℕ → Fin m → Fin b} {C₁ : ℝ} (hC₁ : 1 < C₁)
    (hp_pos : ∀ n, 1 ≤ p n) (hq_pos : ∀ n, 1 ≤ q n)
    (hlogS_ctrl_1 : ∀ n k, stretchBound m p q n < k → k ≤ stretchBound m p q n + p n →
      (partSum q n : ℝ) * Real.log (tdRoot b m) +
          ((k - stretchBound m p q n + partSum p n : ℕ) : ℝ) * Real.log (poRoot b m) -
          ((2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|) ≤
        Real.log (∑ i : Fin m, wordCountVec ω k i) ∧
      Real.log (∑ i : Fin m, wordCountVec ω k i) ≤
        (partSum q n : ℝ) * Real.log (tdRoot b m) +
          ((k - stretchBound m p q n + partSum p n : ℕ) : ℝ) * Real.log (poRoot b m) +
          ((2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b +
            |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|))
    (hlogS_ctrl_2 : ∀ n k,
      stretchBound m p q n + p n < k → k ≤ stretchBound m p q n + p n + q n →
        ((k - (stretchBound m p q n + p n) + partSum q n : ℕ) : ℝ) * Real.log (tdRoot b m) +
            (partSum p (n + 1) : ℝ) * Real.log (poRoot b m) -
            ((2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|) ≤
          Real.log (∑ i : Fin m, wordCountVec ω k i) ∧
        Real.log (∑ i : Fin m, wordCountVec ω k i) ≤
          ((k - (stretchBound m p q n + p n) + partSum q n : ℕ) : ℝ) * Real.log (tdRoot b m) +
            (partSum p (n + 1) : ℝ) * Real.log (poRoot b m) +
            ((2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b +
              |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|))
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk₁ : stretchBound m p q n < k)
    (hk₂ : k ≤ stretchBound m p q (n + 1)) :
    let P := partSum p
    let Q := partSum q
    let Ltilde := partSum (fun i ↦ p i + q i)
    let err := blockErr b m p q ω C₁
    let a_n := ((Q n : ℝ) * Real.log (tdRoot b m) + (P n : ℝ) * Real.log (poRoot b m)) /
      ((Ltilde n : ℝ) * Real.log b) - err n
    let c_n := ((Q (n + 1) : ℝ) * Real.log (tdRoot b m) +
        (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
      ((Ltilde (n + 1) : ℝ) * Real.log b) - err n
    let d_n := (((Q (n + 1) : ℝ) * Real.log (tdRoot b m) +
        (P (n + 1) : ℝ) * Real.log (poRoot b m)) / ((Ltilde (n + 1) : ℝ) * Real.log b)) *
      ((Ltilde (n + 1) : ℝ) / ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) *
      (((stretchBound m p q (n + 1) - m : ℕ) : ℝ) / (stretchBound m p q (n + 1) : ℝ)) - err n
    let b_n := ((Q n : ℝ) * Real.log (tdRoot b m) + (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
      (((Ltilde n : ℝ) + (p n : ℝ)) * Real.log b) + err n
    let e_n := (((Q (n + 1) : ℝ) * Real.log (tdRoot b m) +
        (P (n + 1) : ℝ) * Real.log (poRoot b m)) / ((Ltilde (n + 1) : ℝ) * Real.log b)) *
      ((Ltilde (n + 1) : ℝ) / ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) +
      (err n + ((m : ℝ) * Real.log b) / ((Ltilde n : ℝ) * Real.log b))
    min a_n (min c_n d_n) ≤ wordVecGrowth b ω k ∧ wordVecGrowth b ω k ≤ max b_n e_n := by
  by_cases hk_p : k ≤ stretchBound m p q n + p n
  · have hpo := wvs_po_interval_bounds_aux hb hm hC₁ hp_pos hlogS_ctrl_1 hn hk₁ hk_p
    exact ⟨(min_le_left _ _).trans hpo.1, hpo.2.trans (le_max_left _ _)⟩
  · by_cases hk_q : k ≤ stretchBound m p q n + p n + q n
    · let P := partSum p; let Q := partSum q; let Ltilde := partSum (fun i ↦ p i + q i)
      let S : ℕ → ℝ := fun j ↦ ∑ i : Fin m, wordCountVec ω j i
      have hLtilde_eq : ∀ j : ℕ, Ltilde j = P j + Q j := fun _ ↦ Finset.sum_add_distrib
      have hP1 : P (n + 1) = P n + p n := Finset.sum_range_succ p n
      have hQ1 : Q (n + 1) = Q n + q n := Finset.sum_range_succ q n
      have hLtilde_pos : 0 < Ltilde n := partSum_add_pos hp_pos hn
      have hstretch_eq : stretchBound m p q n = Ltilde n + m * n := stretchBound_def ..
      have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
      have hlogη_pos : 0 < Real.log (tdRoot b m) := Real.log_pos (one_lt_tdRoot hb hm)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hLp : (0 : ℝ) < Ltilde n := Nat.cast_pos.mpr hLtilde_pos
      have hL_le_k : (Ltilde n : ℝ) ≤ k := Nat.cast_le.mpr (by omega)
      let err_num : ℝ :=
        (2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b + |Real.log (S 0)|
      obtain ⟨hnum_err_pos, he_nm⟩ := err_num_nonneg_and_ge hb hm hC₁ (S0 := S 0) n
      have hmn : m * n = n * m := Nat.mul_comm m n
      have hL_def := hLtilde_eq n; have hL1_def := hLtilde_eq (n + 1)
      have h2 := hlogS_ctrl_2 n k (by omega) hk_q
      have hw_lo : ((Q (n + 1) : ℝ) * Real.log (tdRoot b m) +
            (P (n + 1) : ℝ) * Real.log (poRoot b m)) / ((Ltilde (n + 1) : ℝ) * Real.log b) ≤
          (((k - (stretchBound m p q n + p n) + Q n : ℕ) : ℝ) * Real.log (tdRoot b m) +
              ((P (n + 1) + n * m : ℕ) : ℝ) * Real.log (poRoot b m)) /
            ((k : ℝ) * Real.log b) := by
        have h13 := weighted_log_div_add_right_le hb hm
          (by have := hp_pos n; omega : 0 < Q (n + 1) + P (n + 1)) (n := n * m)
          (k₁ := P (n + 1) + n * m) (k₂ := stretchBound m p q n + p n + q n) rfl (by omega)
        rw [show Q (n + 1) + P (n + 1) = Ltilde (n + 1) from by omega] at h13
        have h12 := weighted_log_div_add_left_le hb hm
          (n₁ := k - (stretchBound m p q n + p n) + Q n) (n₂ := P (n + 1) + n * m)
          (n := stretchBound m p q n + p n + q n - k) (k₁ := Q (n + 1))
          (k₂ := stretchBound m p q n + p n + q n)
          (by have := hp_pos n; omega) (by omega) (by omega)
        rw [show (k - (stretchBound m p q n + p n) + Q n) + (P (n + 1) + n * m) = k from by
          omega] at h12
        exact h13.trans h12
      have hw_hi : (((k - (stretchBound m p q n + p n) + Q n + n * m : ℕ) : ℝ) *
            Real.log (tdRoot b m) + (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
            ((k : ℝ) * Real.log b) ≤
          ((Q n : ℝ) * Real.log (tdRoot b m) + (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
            (((Ltilde n : ℝ) + (p n : ℝ)) * Real.log b) := by
        have h12 := weighted_log_div_add_left_le hb hm
          (by have := hp_pos n; omega : 0 < Q n + P (n + 1))
          (n := k - (stretchBound m p q n + p n) + n * m)
          (k₁ := k - (stretchBound m p q n + p n) + Q n + n * m) (k₂ := k) (by omega) (by omega)
        rwa [show ((Q n + P (n + 1) : ℕ) : ℝ) = (Ltilde n : ℝ) + (p n : ℝ) by
          exact_mod_cast (by omega : Q n + P (n + 1) = Ltilde n + p n)] at h12
      have hlo_s : ((k - (stretchBound m p q n + p n) + Q n : ℕ) : ℝ) * Real.log (tdRoot b m) +
            ((P (n + 1) + n * m : ℕ) : ℝ) * Real.log (poRoot b m) -
          ((n : ℝ) * (m : ℝ) * Real.log (poRoot b m) +
            ((2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (S 0)|)) ≤ Real.log (S k) := by
        have h2_lo := h2.1
        rw [show ((P (n + 1) + n * m : ℕ) : ℝ) = (P (n + 1) : ℝ) + (n : ℝ) * (m : ℝ) by
          rw [Nat.cast_add, Nat.cast_mul], add_mul]
        linarith only [h2_lo]
      have hhi_s : Real.log (S k) ≤
          (((k - (stretchBound m p q n + p n) + Q n + n * m : ℕ) : ℝ) * Real.log (tdRoot b m) +
            (P (n + 1) : ℝ) * Real.log (poRoot b m)) + err_num := by
        have h2_hi := h2.2
        have hnm_nn : 0 ≤ (n : ℝ) * (m : ℝ) * Real.log (tdRoot b m) := by positivity
        rw [show ((k - (stretchBound m p q n + p n) + Q n + n * m : ℕ) : ℝ) =
          ((k - (stretchBound m p q n + p n) + Q n : ℕ) : ℝ) + (n : ℝ) * (m : ℝ) by
            rw [Nat.cast_add, Nat.cast_mul], add_mul]
        dsimp [err_num]; linarith only [h2_hi, hnm_nn]
      have hlo_b := sub_div_le_div_of_sub_le hk_pos hLp hL_le_k hlogb hnum_err_pos he_nm hlo_s
      have hhi_b := div_le_div_add_of_le_add hk_pos hLp hL_le_k hlogb hnum_err_pos le_rfl hhi_s
      exact ⟨((min_le_right _ _).trans (min_le_left _ _)).trans
          (by dsimp only [wordVecGrowth, blockErr]; linarith only [hlo_b, hw_lo]),
        le_trans (by dsimp only [wordVecGrowth, blockErr]; linarith only [hhi_b, hw_hi])
          (le_max_left _ _)⟩
    · have hbuf := wvs_buffer_interval_bounds_aux hb hm hC₁ hp_pos hq_pos hlogS_ctrl_2 hn
        (by rw [stretchBound_succ]; omega) hk₂
      exact ⟨((min_le_right _ _).trans (min_le_right _ _)).trans hbuf.1,
        hbuf.2.trans (le_max_right _ _)⟩

private lemma exists_stretchBound_interval {m : ℕ} {p q : ℕ → ℕ}
    (hp_pos : ∀ n : ℕ, 1 ≤ p n) (N₀ k : ℕ) (hk : stretchBound m p q N₀ + 1 ≤ k) :
    ∃ n : ℕ, N₀ ≤ n ∧ stretchBound m p q n < k ∧ k ≤ stretchBound m p q (n + 1) := by
  have hstretch_top : Tendsto (stretchBound m p q) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by
      change n ≤ stretchBound m p q n
      rw [stretchBound_def]; have hle := le_partSum_add (q := q) hp_pos n; dsimp [partSum] at hle
      omega) tendsto_id
  let S_n : Set ℕ := {n | k ≤ stretchBound m p q n}
  have hSne : S_n.Nonempty := (hstretch_top.eventually_ge_atTop k).exists
  let n1 : ℕ := Nat.find hSne
  have hn1_le : k ≤ stretchBound m p q n1 := Nat.find_spec hSne
  have hn1_pos : 1 ≤ n1 := by
    by_contra h0; have hn0 : n1 = 0 := by omega
    rw [hn0, stretchBound_zero] at hn1_le; omega
  let n : ℕ := n1 - 1
  have hn_not : ¬ k ≤ stretchBound m p q n := Nat.find_min hSne (by omega)
  have hn_ge_N₀ : N₀ ≤ n := by
    by_contra hlt
    have hmono := stretchBound_mono m p q (by omega : n + 1 ≤ N₀)
    rw [show n + 1 = n1 by omega] at hmono; omega
  exact ⟨n, hn_ge_N₀, by omega, by rwa [show n + 1 = n1 by omega]⟩

private lemma tendsto_alternating_block_ratios {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {s t : ℝ} {p q : ℕ → ℕ} (hp_pos : ∀ n : ℕ, 1 ≤ p n)
    (hs_lim : Tendsto (fun n : ℕ ↦
      ((partSum q n : ℕ) : ℝ) /
        (((partSum (fun i ↦ p i + q i) n : ℕ) : ℝ) + (p n : ℝ))) atTop (𝓝 s))
    (ht_lim : Tendsto (fun n : ℕ ↦
      ((partSum q n : ℕ) : ℝ) / ((partSum (fun i ↦ p i + q i) n : ℕ) : ℝ)) atTop (𝓝 t))
    (h0_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) / ((partSum (fun i ↦ p i + q i) n : ℕ) : ℝ)) atTop (𝓝 0)) :
    let P := partSum p
    let Q := partSum q
    let Ltilde := partSum (fun i ↦ p i + q i)
    let α : ℝ := t * (Real.log (tdRoot b m) / Real.log b) +
      (1 - t) * (Real.log (poRoot b m) / Real.log b)
    let β : ℝ := s * (Real.log (tdRoot b m) / Real.log b) +
      (1 - s) * (Real.log (poRoot b m) / Real.log b)
    Tendsto (fun n : ℕ ↦
        ((Ltilde n + p n : ℕ) : ℝ) / ((stretchBound m p q n + p n : ℕ) : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦
        (Ltilde (n + 1) : ℝ) / ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦
        ((stretchBound m p q (n + 1) - m : ℕ) : ℝ) /
          (stretchBound m p q (n + 1) : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦
        ((Q n : ℝ) * Real.log (tdRoot b m) + (P n : ℝ) * Real.log (poRoot b m)) /
          ((Ltilde n : ℝ) * Real.log b)) atTop (𝓝 α) ∧
      Tendsto (fun n : ℕ ↦
        ((Q n : ℝ) * Real.log (tdRoot b m) + (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
          (((Ltilde n : ℝ) + (p n : ℝ)) * Real.log b)) atTop (𝓝 β) := by
  intro P Q Ltilde α β
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hLtilde_eq : ∀ n : ℕ, Ltilde n = P n + Q n := fun _ ↦ Finset.sum_add_distrib
  have hLtilde_pos : ∀ n : ℕ, 1 ≤ n → 0 < Ltilde n := fun _ hn ↦ partSum_add_pos hp_pos hn
  have h_ell_ge : ∀ n : ℕ, n ≤ Ltilde n := fun n ↦ le_partSum_add hp_pos n
  have hm_div_ell : Tendsto (fun n : ℕ ↦ (n : ℝ) * m / (Ltilde n : ℝ)) atTop (𝓝 0) := by
    have h := h0_lim.mul_const (m : ℝ); rw [zero_mul] at h
    exact h.congr fun n ↦ by dsimp [Ltilde]; ring
  have hdiv_ellp : Tendsto (fun n : ℕ ↦
      ((Ltilde n + p n : ℕ) : ℝ) / ((stretchBound m p q n + p n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h_ratio_0 : Tendsto (fun n : ℕ ↦
        (n : ℝ) * m / ((Ltilde n : ℝ) + (p n : ℝ))) atTop (𝓝 0) :=
      squeeze_zero' (eventually_atTop.mpr ⟨1, fun _ _ ↦ by positivity⟩)
        (eventually_atTop.mpr ⟨1, fun n hn ↦ div_le_div_of_nonneg_left (by positivity)
          (Nat.cast_pos.mpr (hLtilde_pos n hn)) (by linarith [show (0 : ℝ) ≤ p n by positivity])⟩)
        hm_div_ell
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 + (n : ℝ) * m / ((Ltilde n : ℝ) + (p n : ℝ))))
        atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add h_ratio_0) (by norm_num)
    rw [add_zero, div_one] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩); dsimp only
    have hLp : (0 : ℝ) < (Ltilde n : ℝ) + (p n : ℝ) := by have := hLtilde_pos n hn; positivity
    have hst : ((stretchBound m p q n + p n : ℕ) : ℝ) =
        ((Ltilde n : ℝ) + (p n : ℝ)) + (n : ℝ) * m := by
      rw [Nat.cast_add, stretchBound_def, Nat.cast_add, Nat.cast_mul]; dsimp [Ltilde, partSum]; ring
    rw [Nat.cast_add, hst]; field_simp [hLp.ne']
  have hdiv_ell_sub : Tendsto (fun n : ℕ ↦
      (Ltilde (n + 1) : ℝ) / ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h_sub_eq : ∀ n : ℕ, stretchBound m p q (n + 1) - m = Ltilde (n + 1) + n * m := fun n ↦ by
      rw [stretchBound_succ, stretchBound_def]; dsimp [Ltilde, partSum]; rw [Finset.sum_range_succ]
      have := Nat.mul_comm m n; omega
    have hm_shift : Tendsto (fun n : ℕ ↦ (n : ℝ) * m / (Ltilde (n + 1) : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun _ _ ↦ by positivity⟩)
        (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) (hm_div_ell.comp (tendsto_add_atTop_nat 1))
      have hpos : (0 : ℝ) < Ltilde (n + 1) := Nat.cast_pos.mpr (hLtilde_pos (n + 1) (by omega))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ n)) (Nat.cast_nonneg m)) hpos.le
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 + (n : ℝ) * m / (Ltilde (n + 1) : ℝ)))
        atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hm_shift) (by norm_num)
    rw [add_zero, div_one] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩); dsimp only
    have hLp : (0 : ℝ) < Ltilde (n + 1) := Nat.cast_pos.mpr (hLtilde_pos (n + 1) (by omega))
    rw [h_sub_eq n, Nat.cast_add, Nat.cast_mul]; field_simp [hLp.ne']
  have h_sub_rat : Tendsto (fun n : ℕ ↦
      ((stretchBound m p q (n + 1) - m : ℕ) : ℝ) /
        (stretchBound m p q (n + 1) : ℝ)) atTop (𝓝 1) := by
    have hm_ell1 : Tendsto (fun n : ℕ ↦
        (m : ℝ) / (stretchBound m p q (n + 1) : ℝ)) atTop (𝓝 0) := by
      have htop : Tendsto (fun n : ℕ ↦ (stretchBound m p q (n + 1) : ℝ)) atTop atTop :=
        tendsto_atTop_mono (fun n ↦ Nat.cast_le.mpr (by
          rw [stretchBound_succ, stretchBound_def]
          have hle_sum : n ≤ ∑ i ∈ Finset.range n, (p i + q i) := h_ell_ge n
          have := hp_pos n; omega)) tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp htop).const_mul (m : ℝ)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hm_ell1
    rw [sub_zero] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩); dsimp only
    have hm_le : m ≤ stretchBound m p q (n + 1) := by rw [stretchBound_succ]; omega
    have hpos : (0 : ℝ) < stretchBound m p q (n + 1) :=
      Nat.cast_pos.mpr (by rw [stretchBound_succ]; omega)
    rw [Nat.cast_sub hm_le]; field_simp [hpos.ne']
  have hratio_alpha : Tendsto (fun n : ℕ ↦
      ((Q n : ℝ) * Real.log (tdRoot b m) + (P n : ℝ) * Real.log (poRoot b m)) /
        ((Ltilde n : ℝ) * Real.log b)) atTop (𝓝 α) := by
    have hlim : Tendsto (fun n : ℕ ↦
        ((Q n : ℝ) / (Ltilde n : ℝ)) * (Real.log (tdRoot b m) / Real.log b) +
          (1 - (Q n : ℝ) / (Ltilde n : ℝ)) * (Real.log (poRoot b m) / Real.log b)) atTop (𝓝 α) :=
      (ht_lim.mul_const _).add (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).mul_const _)
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩); dsimp only
    have hLp : (0 : ℝ) < Ltilde n := Nat.cast_pos.mpr (hLtilde_pos n hn)
    have hPQ : (P n : ℝ) = (Ltilde n : ℝ) - (Q n : ℝ) := by
      have : (P n : ℝ) + (Q n : ℝ) = (Ltilde n : ℝ) := by exact_mod_cast (hLtilde_eq n).symm
      linarith
    rw [hPQ]; field_simp [hLp.ne', hlogb.ne']
  have hratio_beta : Tendsto (fun n : ℕ ↦
      ((Q n : ℝ) * Real.log (tdRoot b m) + (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
        (((Ltilde n : ℝ) + (p n : ℝ)) * Real.log b)) atTop (𝓝 β) := by
    have hlim : Tendsto (fun n : ℕ ↦
        ((Q n : ℝ) / ((Ltilde n : ℝ) + (p n : ℝ))) * (Real.log (tdRoot b m) / Real.log b) +
          (1 - (Q n : ℝ) / ((Ltilde n : ℝ) + (p n : ℝ))) *
            (Real.log (poRoot b m) / Real.log b)) atTop (𝓝 β) :=
      (hs_lim.mul_const _).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hs_lim).mul_const _)
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩); dsimp only
    have hLp : (0 : ℝ) < (Ltilde n : ℝ) + (p n : ℝ) := by have := hLtilde_pos n hn; positivity
    have hPQ : (P (n + 1) : ℝ) = ((Ltilde n : ℝ) + (p n : ℝ)) - (Q n : ℝ) := by
      have h1 : (P (n + 1) : ℝ) = (P n : ℝ) + (p n : ℝ) := by
        exact_mod_cast Finset.sum_range_succ p n
      have h2 : (P n : ℝ) + (Q n : ℝ) = (Ltilde n : ℝ) := by exact_mod_cast (hLtilde_eq n).symm
      linarith
    rw [hPQ]; field_simp [hLp.ne', hlogb.ne']
  exact ⟨hdiv_ellp, hdiv_ell_sub, h_sub_rat, hratio_alpha, hratio_beta⟩

private lemma tendsto_blockErr_zero {b m : ℕ} (hb : 3 ≤ b) {p q : ℕ → ℕ}
    (hp_pos : ∀ n : ℕ, 1 ≤ p n)
    (h0_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) / ((partSum (fun i ↦ p i + q i) n : ℕ) : ℝ)) atTop (𝓝 0))
    (ω : ℕ → Fin m → Fin b) (C₁ : ℝ) :
    Tendsto (blockErr b m p q ω C₁) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ blockErr b m p q ω C₁ n +
        ((m : ℝ) * Real.log b) / ((partSum (fun i ↦ p i + q i) n : ℝ) * Real.log b))
        atTop (𝓝 0) := by
  let Ltilde := partSum (fun i ↦ p i + q i)
  let S0 : ℝ := ∑ i : Fin m, wordCountVec ω 0 i
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hLtilde_pos : ∀ n : ℕ, 1 ≤ n → 0 < Ltilde n := fun _ hn ↦ partSum_add_pos hp_pos hn
  have h_ell_ge : ∀ n : ℕ, n ≤ Ltilde n := fun n ↦ le_partSum_add hp_pos n
  have hLtilde_top : Tendsto (fun n : ℕ ↦ (Ltilde n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.cast_le.mpr (h_ell_ge n)) tendsto_natCast_atTop_atTop
  have herr_tend : Tendsto (blockErr b m p q ω C₁) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Ltilde n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hLtilde_top
    have hlin : Tendsto (fun n : ℕ ↦
        ((n : ℝ) / (Ltilde n : ℝ)) * (2 * Real.log C₁ + (m : ℝ) * Real.log b) / Real.log b +
          (2 * Real.log C₁ + |Real.log S0|) / Real.log b * (Ltilde n : ℝ)⁻¹)
        atTop (𝓝 (0 * (2 * Real.log C₁ + (m : ℝ) * Real.log b) / Real.log b +
          (2 * Real.log C₁ + |Real.log S0|) / Real.log b * 0)) :=
      ((h0_lim.mul_const _).div_const _).add (tendsto_const_nhds.mul hinv)
    rw [zero_mul, zero_div, mul_zero, add_zero] at hlin
    refine hlin.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hLp : (0 : ℝ) < Ltilde n := Nat.cast_pos.mpr (hLtilde_pos n hn)
    dsimp only [blockErr, Ltilde, S0]; field_simp [hLp.ne', hlogb.ne']; ring
  refine ⟨herr_tend, ?_⟩
  have hconst : Tendsto (fun n : ℕ ↦ ((m : ℝ) * Real.log b) / ((Ltilde n : ℝ) * Real.log b))
      atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp hLtilde_top).const_mul (m : ℝ)
    rw [mul_zero] at h1
    exact h1.congr fun n ↦ by
      simp only [Function.comp_apply]
      rw [mul_div_assoc, show (m : ℝ) * (Real.log b / ((Ltilde n : ℝ) * Real.log b)) =
        (m : ℝ) * ((Ltilde n : ℝ)⁻¹ * (Real.log b / Real.log b)) by ring,
        div_self hlogb.ne', mul_one]
  simpa only [add_zero] using herr_tend.add hconst

private lemma tendsto_wvs_sub_m_of_ctrl {b m : ℕ} (hb : 3 ≤ b)
    {p q : ℕ → ℕ} {ω : ℕ → Fin m → Fin b} {C₁ α : ℝ} (hC₁ : 1 < C₁)
    (hp_pos : ∀ n : ℕ, 1 ≤ p n) (hq_pos : ∀ n : ℕ, 1 ≤ q n)
    (hdiv_ell_sub : Tendsto (fun n : ℕ ↦
      (partSum (fun i ↦ p i + q i) (n + 1) : ℝ) /
        ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) atTop (𝓝 1))
    (halpha_s : Tendsto (fun n : ℕ ↦
      ((partSum q (n + 1) : ℝ) * Real.log (tdRoot b m) +
          (partSum p (n + 1) : ℝ) * Real.log (poRoot b m)) /
        ((partSum (fun i ↦ p i + q i) (n + 1) : ℝ) * Real.log b)) atTop (𝓝 α))
    (herr_tend : Tendsto (blockErr b m p q ω C₁) atTop (𝓝 0))
    (hlogS_ctrl_2 : ∀ n k : ℕ,
      stretchBound m p q n + p n < k → k ≤ stretchBound m p q n + p n + q n →
        ((k - (stretchBound m p q n + p n) + partSum q n : ℕ) : ℝ) * Real.log (tdRoot b m) +
            (partSum p (n + 1) : ℝ) * Real.log (poRoot b m) -
            ((2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|) ≤
          Real.log (∑ i : Fin m, wordCountVec ω k i) ∧
        Real.log (∑ i : Fin m, wordCountVec ω k i) ≤
          ((k - (stretchBound m p q n + p n) + partSum q n : ℕ) : ℝ) * Real.log (tdRoot b m) +
            (partSum p (n + 1) : ℝ) * Real.log (poRoot b m) +
            ((2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b +
              |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|)) :
    Tendsto (fun n : ℕ ↦ wordVecGrowth b ω (stretchBound m p q (n + 1) - m)) atTop (𝓝 α) := by
  let P := partSum p; let Q := partSum q; let Ltilde := partSum (fun i ↦ p i + q i)
  let S : ℕ → ℝ := fun k ↦ ∑ i : Fin m, wordCountVec ω k i
  let err := blockErr b m p q ω C₁
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hLtilde_pos : ∀ n : ℕ, 1 ≤ n → 0 < Ltilde n := fun _ hn ↦ partSum_add_pos hp_pos hn
  have h_ell_pos : ∀ n : ℕ, 1 ≤ n → 0 < stretchBound m p q n := fun n hn ↦ by
    rw [stretchBound_def]; have hL := hLtilde_pos n hn; dsimp [Ltilde, partSum] at hL; omega
  have herr_num_nn : ∀ n : ℕ, 0 ≤ (2 * (n : ℝ) + 2) * Real.log C₁ +
      (n : ℝ) * (m : ℝ) * Real.log b + |Real.log (S 0)| := fun n ↦
    add_nonneg (add_nonneg (mul_nonneg (by positivity) (Real.log_pos hC₁).le)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)) hlogb.le)) (abs_nonneg _)
  have hsub_eq : ∀ n : ℕ, stretchBound m p q (n + 1) - m = stretchBound m p q n + p n + q n :=
    fun n ↦ by rw [stretchBound_succ]; omega
  let mid : ℕ → ℝ := fun n ↦
    (((Q (n + 1) : ℝ) * Real.log (tdRoot b m) + (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
      ((Ltilde (n + 1) : ℝ) * Real.log b)) *
      ((Ltilde (n + 1) : ℝ) / ((stretchBound m p q (n + 1) - m : ℕ) : ℝ))
  have hmid_t : Tendsto mid atTop (𝓝 α) := by simpa only [mul_one] using halpha_s.mul hdiv_ell_sub
  have hbnd : ∀ᶠ n in atTop, mid n - err n ≤ wordVecGrowth b ω (stretchBound m p q (n + 1) - m) ∧
      wordVecGrowth b ω (stretchBound m p q (n + 1) - m) ≤ mid n + err n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hk_eq := hsub_eq n; have hq_n := hq_pos n
    have hk_pos : (0 : ℝ) < ((stretchBound m p q (n + 1) - m : ℕ) : ℝ) := by
      rw [hk_eq]; have := h_ell_pos n hn; positivity
    have hctrl_k := hlogS_ctrl_2 n (stretchBound m p q (n + 1) - m) (by omega) (by omega)
    rw [show stretchBound m p q (n + 1) - m - (stretchBound m p q n + p n) + Q n = Q (n + 1) by
      rw [hk_eq]; dsimp [Q, partSum]; rw [Finset.sum_range_succ]; omega] at hctrl_k
    have hL_le : (Ltilde n : ℝ) ≤ ((stretchBound m p q (n + 1) - m : ℕ) : ℝ) := by
      rw [hk_eq, stretchBound_def]; dsimp [Ltilde, partSum]; push_cast
      have := hp_pos n; nlinarith
    have hLp : (0 : ℝ) < Ltilde n := Nat.cast_pos.mpr (hLtilde_pos n hn)
    have hLp1 : (0 : ℝ) < Ltilde (n + 1) := Nat.cast_pos.mpr (hLtilde_pos (n + 1) (by omega))
    have hrew : ((Q (n + 1) : ℝ) * Real.log (tdRoot b m) +
          (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
        (((stretchBound m p q (n + 1) - m : ℕ) : ℝ) * Real.log b) = mid n := by
      dsimp only [mid]; field_simp [hLp1.ne']
    have heLo : (2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (S 0)| ≤
        (2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b + |Real.log (S 0)| := by
      linarith [show 0 ≤ (n : ℝ) * (m : ℝ) * Real.log b by positivity]
    have hlo_b := sub_div_le_div_of_sub_le hk_pos hLp hL_le hlogb (herr_num_nn n) heLo hctrl_k.1
    have hhi_b := div_le_div_add_of_le_add hk_pos hLp hL_le hlogb (herr_num_nn n) le_rfl hctrl_k.2
    change mid n - err n ≤ wordVecGrowth b ω _ ∧ wordVecGrowth b ω _ ≤ mid n + err n
    rw [← hrew]; exact ⟨hlo_b, hhi_b⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [sub_zero] using hmid_t.sub herr_tend)
    (by simpa [add_zero] using hmid_t.add herr_tend)
    (hbnd.mono fun _ h ↦ h.1) (hbnd.mono fun _ h ↦ h.2)

private lemma liminf_le_and_le_limsup_wvs_of_ctrl {b m : ℕ} (hb : 3 ≤ b)
    {p q : ℕ → ℕ} {ω : ℕ → Fin m → Fin b} {C₁ α β : ℝ} (hC₁ : 1 < C₁)
    (hp_pos : ∀ n : ℕ, 1 ≤ p n) (hq_pos : ∀ n : ℕ, 1 ≤ q n)
    (hdiv_ellp : Tendsto (fun n : ℕ ↦
      ((partSum (fun i ↦ p i + q i) n + p n : ℕ) : ℝ) /
        ((stretchBound m p q n + p n : ℕ) : ℝ)) atTop (𝓝 1))
    (hdiv_ell_sub : Tendsto (fun n : ℕ ↦
      (partSum (fun i ↦ p i + q i) (n + 1) : ℝ) /
        ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) atTop (𝓝 1))
    (halpha_s : Tendsto (fun n : ℕ ↦
      ((partSum q (n + 1) : ℝ) * Real.log (tdRoot b m) +
          (partSum p (n + 1) : ℝ) * Real.log (poRoot b m)) /
        ((partSum (fun i ↦ p i + q i) (n + 1) : ℝ) * Real.log b)) atTop (𝓝 α))
    (hratio_beta : Tendsto (fun n : ℕ ↦
      ((partSum q n : ℝ) * Real.log (tdRoot b m) +
          (partSum p (n + 1) : ℝ) * Real.log (poRoot b m)) /
        (((partSum (fun i ↦ p i + q i) n : ℝ) + (p n : ℝ)) * Real.log b)) atTop (𝓝 β))
    (herr_tend : Tendsto (blockErr b m p q ω C₁) atTop (𝓝 0))
    (hlogS_ctrl_1 : ∀ n k : ℕ, stretchBound m p q n < k → k ≤ stretchBound m p q n + p n →
      (partSum q n : ℝ) * Real.log (tdRoot b m) +
          ((k - stretchBound m p q n + partSum p n : ℕ) : ℝ) * Real.log (poRoot b m) -
          ((2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|) ≤
        Real.log (∑ i : Fin m, wordCountVec ω k i) ∧
      Real.log (∑ i : Fin m, wordCountVec ω k i) ≤
        (partSum q n : ℝ) * Real.log (tdRoot b m) +
          ((k - stretchBound m p q n + partSum p n : ℕ) : ℝ) * Real.log (poRoot b m) +
          ((2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b +
            |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|))
    (hlogS_ctrl_2 : ∀ n k : ℕ,
      stretchBound m p q n + p n < k → k ≤ stretchBound m p q n + p n + q n →
        ((k - (stretchBound m p q n + p n) + partSum q n : ℕ) : ℝ) * Real.log (tdRoot b m) +
            (partSum p (n + 1) : ℝ) * Real.log (poRoot b m) -
            ((2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|) ≤
          Real.log (∑ i : Fin m, wordCountVec ω k i) ∧
        Real.log (∑ i : Fin m, wordCountVec ω k i) ≤
          ((k - (stretchBound m p q n + p n) + partSum q n : ℕ) : ℝ) * Real.log (tdRoot b m) +
            (partSum p (n + 1) : ℝ) * Real.log (poRoot b m) +
            ((2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b +
              |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|))
    (hS_bdd_hi : IsBoundedUnder (· ≤ ·) atTop (wordVecGrowth b ω))
    (hS_bdd_lo : IsBoundedUnder (· ≥ ·) atTop (wordVecGrowth b ω)) :
    liminf (wordVecGrowth b ω) atTop ≤ α ∧ β ≤ limsup (wordVecGrowth b ω) atTop := by
  let P := partSum p; let Q := partSum q; let Ltilde := partSum (fun i ↦ p i + q i)
  let S : ℕ → ℝ := fun k ↦ ∑ i : Fin m, wordCountVec ω k i
  let wvs := wordVecGrowth b ω
  let err := blockErr b m p q ω C₁
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hLtilde_pos : ∀ n : ℕ, 1 ≤ n → 0 < Ltilde n := fun _ hn ↦ partSum_add_pos hp_pos hn
  have h_ell_ge : ∀ n : ℕ, n ≤ Ltilde n := fun n ↦ le_partSum_add hp_pos n
  have h_ell_pos : ∀ n : ℕ, 1 ≤ n → 0 < stretchBound m p q n := fun n hn ↦ by
    rw [stretchBound_def]; have hL := hLtilde_pos n hn; dsimp [Ltilde, partSum] at hL; omega
  have herr_num_nn : ∀ n : ℕ, 0 ≤ (2 * (n : ℝ) + 2) * Real.log C₁ +
      (n : ℝ) * (m : ℝ) * Real.log b + |Real.log (S 0)| := fun n ↦
    add_nonneg (add_nonneg (mul_nonneg (by positivity) (Real.log_pos hC₁).le)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)) hlogb.le)) (abs_nonneg _)
  have hsub_inf : Tendsto (fun n : ℕ ↦ wvs (stretchBound m p q (n + 1) - m)) atTop (𝓝 α) :=
    tendsto_wvs_sub_m_of_ctrl hb hC₁ hp_pos hq_pos hdiv_ell_sub halpha_s herr_tend hlogS_ctrl_2
  have hsub_sup : Tendsto (fun n : ℕ ↦ wvs (stretchBound m p q n + p n)) atTop (𝓝 β) := by
    let mid : ℕ → ℝ := fun n ↦
      (((Q n : ℝ) * Real.log (tdRoot b m) + (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
        (((Ltilde n : ℝ) + (p n : ℝ)) * Real.log b)) *
        (((Ltilde n + p n : ℕ) : ℝ) / ((stretchBound m p q n + p n : ℕ) : ℝ))
    have hmid_t : Tendsto mid atTop (𝓝 β) := by simpa only [mul_one] using hratio_beta.mul hdiv_ellp
    have hbnd : ∀ᶠ n in atTop, mid n - err n ≤ wvs (stretchBound m p q n + p n) ∧
        wvs (stretchBound m p q n + p n) ≤ mid n + err n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hp_n := hp_pos n
      have hk_pos : (0 : ℝ) < ((stretchBound m p q n + p n : ℕ) : ℝ) := by
        have := h_ell_pos n hn; positivity
      have hctrl_k := hlogS_ctrl_1 n (stretchBound m p q n + p n) (by omega) le_rfl
      rw [show stretchBound m p q n + p n - stretchBound m p q n + P n = P (n + 1) by
        dsimp [P, partSum]; rw [Finset.sum_range_succ]; omega] at hctrl_k
      have hL_le : (Ltilde n : ℝ) ≤ ((stretchBound m p q n + p n : ℕ) : ℝ) := by
        rw [stretchBound_def]; dsimp [Ltilde, partSum]; push_cast; nlinarith
      have hLp : (0 : ℝ) < Ltilde n := Nat.cast_pos.mpr (hLtilde_pos n hn)
      have hLp1 : (0 : ℝ) < (Ltilde n : ℝ) + (p n : ℝ) := by positivity
      have hrew : ((Q n : ℝ) * Real.log (tdRoot b m) +
            (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
          (((stretchBound m p q n + p n : ℕ) : ℝ) * Real.log b) = mid n := by
        dsimp only [mid]; simp only [Nat.cast_add]; field_simp [hLp1.ne']
      have heLo : (2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (S 0)| ≤
          (2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b + |Real.log (S 0)| := by
        linarith [show 0 ≤ (n : ℝ) * (m : ℝ) * Real.log b by positivity]
      have hlo_b := sub_div_le_div_of_sub_le hk_pos hLp hL_le hlogb (herr_num_nn n) heLo hctrl_k.1
      have hhi_b := div_le_div_add_of_le_add hk_pos hLp hL_le hlogb (herr_num_nn n) le_rfl hctrl_k.2
      change mid n - err n ≤ wvs _ ∧ wvs _ ≤ mid n + err n
      rw [← hrew]; exact ⟨hlo_b, hhi_b⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa [sub_zero] using hmid_t.sub herr_tend)
      (by simpa [add_zero] using hmid_t.add herr_tend)
      (hbnd.mono fun _ h ↦ h.1) (hbnd.mono fun _ h ↦ h.2)
  refine ⟨?_, ?_⟩
  · have hmono : Tendsto (fun n : ℕ ↦ stretchBound m p q (n + 1) - m) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by
        change n ≤ stretchBound m p q (n + 1) - m
        rw [stretchBound_succ, stretchBound_def]
        have hle_sum := h_ell_ge n; have := hp_pos n; have := hq_pos n
        dsimp [Ltilde, partSum] at hle_sum; omega) tendsto_id
    refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ liminf_le_of_frequently_le
      (frequently_atTop.mpr fun N ↦ ?_) hS_bdd_lo
    obtain ⟨n, hny, hnN⟩ := ((hsub_inf.eventually (gt_mem_nhds hy)).and
      (hmono.eventually_ge_atTop N)).exists
    exact ⟨stretchBound m p q (n + 1) - m, hnN, hny.le⟩
  · have hmono : Tendsto (fun n : ℕ ↦ stretchBound m p q n + p n) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by
        change n ≤ stretchBound m p q n + p n
        rw [stretchBound_def]; have hle_sum := h_ell_ge n; have := hp_pos n
        dsimp [Ltilde, partSum] at hle_sum; omega) tendsto_id
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ le_limsup_of_frequently_le
      (frequently_atTop.mpr fun N ↦ ?_) hS_bdd_hi
    obtain ⟨n, hny, hnN⟩ := ((hsub_sup.eventually (lt_mem_nhds hy)).and
      (hmono.eventually_ge_atTop N)).exists
    exact ⟨stretchBound m p q n + p n, hnN, hny.le⟩

/-- Exact Hausdorff and packing dimensions on `alternatingStretchSet b m p q`:
for `3 ≤ b`, `2 ≤ m`, `s ≤ t`, and positive integer sequences `p, q : ℕ → ℕ` (`1 ≤ p n`, `1 ≤ q n`)
satisfying `∑_{i < n} q_i / (∑_{i < n} (p_i + q_i) + p_n) → s`,
`∑_{i < n} q_i / ∑_{i < n} (p_i + q_i) → t`, and `n / ∑_{i < n} (p_i + q_i) → 0`,
every `ω ∈ alternatingStretchSet b m p q` satisfies
`dimH (survivorSet b ω) =
  ENNReal.ofReal (t * (log (tdRoot b m) / log b) + (1 - t) * (log (poRoot b m) / log b))` and
`packingDim (survivorSet b ω) =
  ENNReal.ofReal (s * (log (tdRoot b m) / log b) + (1 - s) * (log (poRoot b m) / log b))`. -/
theorem dimH_and_packingDim_of_mem_alternatingStretchSet {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {s t : ℝ} (hst : s ≤ t) {p q : ℕ → ℕ}
    (hp_pos : ∀ n : ℕ, 1 ≤ p n) (hq_pos : ∀ n : ℕ, 1 ≤ q n)
    (hs_lim : Tendsto (fun n : ℕ ↦
      ((∑ i ∈ Finset.range n, q i : ℕ) : ℝ) /
        (((∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ) + (p n : ℝ))) atTop (𝓝 s))
    (ht_lim : Tendsto (fun n : ℕ ↦
      ((∑ i ∈ Finset.range n, q i : ℕ) : ℝ) /
        ((∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ)) atTop (𝓝 t))
    (h0_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) / ((∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ)) atTop (𝓝 0))
    {ω : ℕ → Fin m → Fin b} (hω : ω ∈ alternatingStretchSet b m p q) :
    dimH (survivorSet b ω) =
        ENNReal.ofReal (t * (Real.log (tdRoot b m) / Real.log b) +
          (1 - t) * (Real.log (poRoot b m) / Real.log b)) ∧
      packingDim (survivorSet b ω) =
        ENNReal.ofReal (s * (Real.log (tdRoot b m) / Real.log b) +
          (1 - s) * (Real.log (poRoot b m) / Real.log b)) := by
  let α : ℝ := t * (Real.log (tdRoot b m) / Real.log b) +
    (1 - t) * (Real.log (poRoot b m) / Real.log b)
  let β : ℝ := s * (Real.log (tdRoot b m) / Real.log b) +
    (1 - s) * (Real.log (poRoot b m) / Real.log b)
  have hα_le_β : α ≤ β := by
    have hlt := (div_log_tdRoot_lt_div_log_poRoot hb hm).le; dsimp [α, β]; nlinarith [hst]
  let P := partSum p; let Q := partSum q; let Ltilde := partSum (fun i ↦ p i + q i)
  obtain ⟨hdiv_ellp, hdiv_ell_sub, h_sub_rat, hratio_alpha, hratio_beta⟩ :=
    tendsto_alternating_block_ratios hb hm hp_pos hs_lim ht_lim h0_lim
  obtain ⟨C₁, hC₁, hctrl⟩ := exists_wordCountVec_control_bounds hb hm
  have hS_pos : ∀ k : ℕ, 0 < ∑ i : Fin m, wordCountVec ω k i :=
    fun k ↦ sum_wordCountVec_pos (by omega) (by omega) ω k
  obtain ⟨hwvs_H, hwvs_P, hS_bdd_hi, hS_bdd_lo⟩ := dimH_and_packingDim_eq_wordCountVec hb hm ω
  obtain ⟨herr_tend, herr_m_tend⟩ := tendsto_blockErr_zero hb hp_pos h0_lim ω C₁
  let err := blockErr b m p q ω C₁
  have hlogS_ctrl_1 : ∀ n k : ℕ, stretchBound m p q n < k → k ≤ stretchBound m p q n + p n →
      (Q n : ℝ) * Real.log (tdRoot b m) +
          ((k - stretchBound m p q n + P n : ℕ) : ℝ) * Real.log (poRoot b m) -
          ((2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|) ≤
        Real.log (∑ i : Fin m, wordCountVec ω k i) ∧
      Real.log (∑ i : Fin m, wordCountVec ω k i) ≤
        (Q n : ℝ) * Real.log (tdRoot b m) +
          ((k - stretchBound m p q n + P n : ℕ) : ℝ) * Real.log (poRoot b m) +
          ((2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b +
            |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|) :=
    fun n k hk₁ hk₂ ↦ log_div_ctrl_of_zpow_bounds hb hm hC₁ (hS_pos k) (hS_pos 0)
      (by omega : (1 : ℤ) ≤ 2) (hctrl p q ω hω n k |>.1 hk₁ hk₂).1
      (hctrl p q ω hω n k |>.1 hk₁ hk₂).2
  have hlogS_ctrl_2 : ∀ n k : ℕ,
      stretchBound m p q n + p n < k → k ≤ stretchBound m p q n + p n + q n →
        ((k - (stretchBound m p q n + p n) + Q n : ℕ) : ℝ) * Real.log (tdRoot b m) +
            (P (n + 1) : ℝ) * Real.log (poRoot b m) -
            ((2 * (n : ℝ) + 2) * Real.log C₁ + |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|) ≤
          Real.log (∑ i : Fin m, wordCountVec ω k i) ∧
        Real.log (∑ i : Fin m, wordCountVec ω k i) ≤
          ((k - (stretchBound m p q n + p n) + Q n : ℕ) : ℝ) * Real.log (tdRoot b m) +
            (P (n + 1) : ℝ) * Real.log (poRoot b m) +
            ((2 * (n : ℝ) + 2) * Real.log C₁ + (n : ℝ) * (m : ℝ) * Real.log b +
              |Real.log (∑ i : Fin m, wordCountVec ω 0 i)|) :=
    fun n k hk₁ hk₂ ↦ log_div_ctrl_of_zpow_bounds hb hm hC₁ (hS_pos k) (hS_pos 0)
      (le_refl 2) (hctrl p q ω hω n k |>.2 hk₁ hk₂).1 (hctrl p q ω hω n k |>.2 hk₁ hk₂).2
  have halpha_s : Tendsto (fun n : ℕ ↦
      ((Q (n + 1) : ℝ) * Real.log (tdRoot b m) + (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
        ((Ltilde (n + 1) : ℝ) * Real.log b)) atTop (𝓝 α) :=
    hratio_alpha.comp (tendsto_add_atTop_nat 1)
  obtain ⟨hliminf_le, hle_limsup⟩ :=
    liminf_le_and_le_limsup_wvs_of_ctrl hb hC₁ hp_pos hq_pos hdiv_ellp hdiv_ell_sub halpha_s
      hratio_beta herr_tend hlogS_ctrl_1 hlogS_ctrl_2 hS_bdd_hi hS_bdd_lo
  let lo_n : ℕ → ℝ := fun n ↦
    min (((Q n : ℝ) * Real.log (tdRoot b m) + (P n : ℝ) * Real.log (poRoot b m)) /
          ((Ltilde n : ℝ) * Real.log b) - err n)
      (min (((Q (n + 1) : ℝ) * Real.log (tdRoot b m) + (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
              ((Ltilde (n + 1) : ℝ) * Real.log b) - err n)
        ((((Q (n + 1) : ℝ) * Real.log (tdRoot b m) +
            (P (n + 1) : ℝ) * Real.log (poRoot b m)) / ((Ltilde (n + 1) : ℝ) * Real.log b)) *
          ((Ltilde (n + 1) : ℝ) / ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) *
          (((stretchBound m p q (n + 1) - m : ℕ) : ℝ) / (stretchBound m p q (n + 1) : ℝ)) -
          err n))
  let hi_n : ℕ → ℝ := fun n ↦
    max (((Q n : ℝ) * Real.log (tdRoot b m) + (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
          (((Ltilde n : ℝ) + (p n : ℝ)) * Real.log b) + err n)
      ((((Q (n + 1) : ℝ) * Real.log (tdRoot b m) +
          (P (n + 1) : ℝ) * Real.log (poRoot b m)) / ((Ltilde (n + 1) : ℝ) * Real.log b)) *
        ((Ltilde (n + 1) : ℝ) / ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) +
        (err n + ((m : ℝ) * Real.log b) / ((Ltilde n : ℝ) * Real.log b)))
  have hlo_n_tend : Tendsto lo_n atTop (𝓝 α) := by
    have ha_t : Tendsto (fun n : ℕ ↦
        ((Q n : ℝ) * Real.log (tdRoot b m) + (P n : ℝ) * Real.log (poRoot b m)) /
          ((Ltilde n : ℝ) * Real.log b) - err n) atTop (𝓝 α) := by
      simpa only [sub_zero] using hratio_alpha.sub herr_tend
    have hc_t : Tendsto (fun n : ℕ ↦ ((Q (n + 1) : ℝ) * Real.log (tdRoot b m) +
        (P (n + 1) : ℝ) * Real.log (poRoot b m)) / ((Ltilde (n + 1) : ℝ) * Real.log b) - err n)
        atTop (𝓝 α) := by
      simpa only [sub_zero] using halpha_s.sub herr_tend
    have hd_t : Tendsto (fun n : ℕ ↦ (((Q (n + 1) : ℝ) * Real.log (tdRoot b m) +
          (P (n + 1) : ℝ) * Real.log (poRoot b m)) / ((Ltilde (n + 1) : ℝ) * Real.log b)) *
        ((Ltilde (n + 1) : ℝ) / ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) *
        (((stretchBound m p q (n + 1) - m : ℕ) : ℝ) / (stretchBound m p q (n + 1) : ℝ)) - err n)
        atTop (𝓝 α) := by
      simpa only [mul_one, sub_zero] using ((halpha_s.mul hdiv_ell_sub).mul h_sub_rat).sub herr_tend
    simpa only [min_self] using ha_t.min (hc_t.min hd_t)
  have hhi_n_tend : Tendsto hi_n atTop (𝓝 β) := by
    have hb_t : Tendsto (fun n : ℕ ↦ ((Q n : ℝ) * Real.log (tdRoot b m) +
        (P (n + 1) : ℝ) * Real.log (poRoot b m)) /
        (((Ltilde n : ℝ) + (p n : ℝ)) * Real.log b) + err n) atTop (𝓝 β) := by
      simpa only [add_zero] using hratio_beta.add herr_tend
    have he_t : Tendsto (fun n : ℕ ↦ (((Q (n + 1) : ℝ) * Real.log (tdRoot b m) +
          (P (n + 1) : ℝ) * Real.log (poRoot b m)) / ((Ltilde (n + 1) : ℝ) * Real.log b)) *
        ((Ltilde (n + 1) : ℝ) / ((stretchBound m p q (n + 1) - m : ℕ) : ℝ)) +
        (err n + ((m : ℝ) * Real.log b) / ((Ltilde n : ℝ) * Real.log b))) atTop (𝓝 α) := by
      simpa only [mul_one, add_zero] using (halpha_s.mul hdiv_ell_sub).add herr_m_tend
    simpa only [max_eq_left hα_le_β] using hb_t.max he_t
  have hle_liminf : α ≤ liminf (wordVecGrowth b ω) atTop := by
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlo_n_tend.eventually (lt_mem_nhds hy))
    refine le_liminf_of_le hS_bdd_hi.isCoboundedUnder_ge (eventually_atTop.mpr
      ⟨stretchBound m p q (max N 1) + 1, fun k hk ↦ ?_⟩)
    obtain ⟨n, hn_ge, hk1, hk2⟩ := exists_stretchBound_interval hp_pos (max N 1) k hk
    exact (hN n (le_trans (le_max_left N 1) hn_ge)).le.trans
      (wvs_interval_bounds_aux hb hm hC₁ hp_pos hq_pos hlogS_ctrl_1 hlogS_ctrl_2
        (le_trans (le_max_right N 1) hn_ge) hk1 hk2).1
  have hlimsup_le : limsup (wordVecGrowth b ω) atTop ≤ β := by
    refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hhi_n_tend.eventually (gt_mem_nhds hy))
    refine limsup_le_of_le hS_bdd_lo.isCoboundedUnder_le (eventually_atTop.mpr
      ⟨stretchBound m p q (max N 1) + 1, fun k hk ↦ ?_⟩)
    obtain ⟨n, hn_ge, hk1, hk2⟩ := exists_stretchBound_interval hp_pos (max N 1) k hk
    exact (wvs_interval_bounds_aux hb hm hC₁ hp_pos hq_pos hlogS_ctrl_1 hlogS_ctrl_2
        (le_trans (le_max_right N 1) hn_ge) hk1 hk2).2.trans
      (hN n (le_trans (le_max_left N 1) hn_ge)).le
  rw [hwvs_H, hwvs_P, le_antisymm hliminf_le hle_liminf, le_antisymm hlimsup_le hle_limsup]
  exact ⟨rfl, rfl⟩

/-- Dynamical survivor set corollary of
`MovingHole.dimH_and_packingDim_of_mem_alternatingStretchSet`: for `3 ≤ b`, `2 ≤ m`, `s ≤ t`,
positive integer sequences `p, q : ℕ → ℕ` (`1 ≤ p n`, `1 ≤ q n`) satisfying the block-ratio limits
`∑_{i < n} q_i / (∑_{i < n} (p_i + q_i) + p_n) → s`,
`∑_{i < n} q_i / ∑_{i < n} (p_i + q_i) → t`, and `n / ∑_{i < n} (p_i + q_i) → 0`,
every `ω ∈ alternatingStretchSet b m p q` satisfies
`dimH (dynSurvivorSet b ω) =
  ENNReal.ofReal (t * (log (tdRoot b m) / log b) + (1 - t) * (log (poRoot b m) / log b))` and
`packingDim (dynSurvivorSet b ω) =
  ENNReal.ofReal (s * (log (tdRoot b m) / log b) + (1 - s) * (log (poRoot b m) / log b))`. -/
theorem dimH_and_packingDim_dynSurvivorSet_of_mem_alternatingStretchSet {b m : ℕ} (hb : 3 ≤ b)
    (hm : 2 ≤ m) {s t : ℝ} (hst : s ≤ t) {p q : ℕ → ℕ}
    (hp_pos : ∀ n : ℕ, 1 ≤ p n) (hq_pos : ∀ n : ℕ, 1 ≤ q n)
    (hs_lim : Tendsto (fun n : ℕ ↦
      ((∑ i ∈ Finset.range n, q i : ℕ) : ℝ) /
        (((∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ) + (p n : ℝ))) atTop (𝓝 s))
    (ht_lim : Tendsto (fun n : ℕ ↦
      ((∑ i ∈ Finset.range n, q i : ℕ) : ℝ) /
        ((∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ)) atTop (𝓝 t))
    (h0_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) / ((∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ)) atTop (𝓝 0))
    {ω : ℕ → Fin m → Fin b} (hω : ω ∈ alternatingStretchSet b m p q) :
    dimH (dynSurvivorSet b ω) =
        ENNReal.ofReal (t * (Real.log (tdRoot b m) / Real.log b) +
          (1 - t) * (Real.log (poRoot b m) / Real.log b)) ∧
      packingDim (dynSurvivorSet b ω) =
        ENNReal.ofReal (s * (Real.log (tdRoot b m) / Real.log b) +
          (1 - s) * (Real.log (poRoot b m) / Real.log b)) := by
  rw [dimH_dynSurvivorSet_eq (by omega) (by omega) ω,
    packingDim_dynSurvivorSet_eq (by omega) (by omega) ω]
  exact dimH_and_packingDim_of_mem_alternatingStretchSet hb hm hst hp_pos hq_pos hs_lim ht_lim
    h0_lim hω

end AlternatingDimensions

end MovingHole
