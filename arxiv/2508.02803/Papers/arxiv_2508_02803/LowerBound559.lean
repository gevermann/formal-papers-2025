module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Jaech, Alan Joseph, "Further
   Improvements to the Lower Bound for an Autoconvolution Inequality", arXiv:2508.02803 (v2),
   https://arxiv.org/abs/2508.02803v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02803.Cert559A
public import Papers.arxiv_2508_02803.Cert559B
public import Papers.arxiv_2508_02803.Cert559C

/-!
# Verified Lower Bound `c >= 0.926529` via the 559-Interval Witness

This module proves rigorously in Lean 4 that the 559-interval step function $f_{559}$ from
Appendix A of Aaron Jaech and Alan Joseph, *Further Improvements to the Lower Bound for an
Autoconvolution Inequality* (`arXiv:2508.02803v2`), satisfies
$$\frac{\|f_{559} * f_{559}\|_{L^2(\mathbb{R})}^2}
       {\|f_{559} * f_{559}\|_{L^\infty(\mathbb{R})} \, \|f_{559} * f_{559}\|_{L^1(\mathbb{R})}}
  \ge 0.926529,$$
establishing $c \ge 0.926529$ and $c \in [0.926529, 1]$.

## Main declarations

- `Papers.«arxiv-2508.02803».witnessStepFunc559_ratio_ge`: proof that
  `926529 / 1000000 ≤ autoconvolutionRatio witnessStepFunc559`.
- `Papers.«arxiv-2508.02803».autoconvolutionConstant_ge_926529`: main lower bound
  `926529 / 1000000 ≤ autoconvolutionConstant`.
- `Papers.«arxiv-2508.02803».autoconvolutionConstant_mem_Icc`: combined bounds
  `autoconvolutionConstant ∈ Set.Icc (926529 / 1000000) 1`.

## Source correspondence

- Abstract (`main.tex`, lines 73–76), Section 1 (lines 102–107),
  and Appendix A (lines 242–340): 559-interval step-function witness achieving ratio
  $\ge 0.926529$.
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02803


section IntegerCertificate

/-- Natural-number discrete convolution $(a *_{\mathrm{disc}} a)_k$ for a sequence
$a : \mathrm{Fin}\; N \to \mathbb{N}$. -/
def discreteConvNat {N : ℕ} (a : Fin N → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin N,
    if h : i.1 ≤ k ∧ k - i.1 < N then
      a i * a ⟨k - i.1, h.2⟩
    else 0

/-- Natural-number unscaled grid values on $[-1/2, 1/2]$. -/
def unscaledGridValueNat {N : ℕ} (a : Fin N → ℕ) (k : ℕ) : ℕ :=
  if k = 0 ∨ 2 * N ≤ k then 0 else discreteConvNat a (k - 1)

/-- Natural-number discrete $L^1$ sum. -/
def l1DiscreteSumNat {N : ℕ} (a : Fin N → ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2 * N - 1), discreteConvNat a k

/-- Natural-number Simpson quadratic sum. -/
def simpsonDiscreteSumNat {N : ℕ} (a : Fin N → ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2 * N),
    (unscaledGridValueNat a k ^ 2 +
      unscaledGridValueNat a k * unscaledGridValueNat a (k + 1) +
      unscaledGridValueNat a (k + 1) ^ 2)

/-- Natural-number discrete $L^\infty$ peak. -/
def maxDiscreteConvNat {N : ℕ} (a : Fin N → ℕ) : ℕ :=
  (Finset.range (2 * N - 1)).fold max 0 (discreteConvNat a)

private lemma discreteConvNat_cast_div {N : ℕ} (a : Fin N → ℕ) (S : ℕ) (hS : (S : ℚ) ≠ 0)
    (k : ℕ) :
    discreteConvRat (fun i : Fin N ↦ (a i : ℚ) / (S : ℚ)) k =
      (discreteConvNat a k : ℚ) / (S : ℚ) ^ 2 := by
  rw [discreteConvRat_def, discreteConvNat, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hik
  · have hsingle :
        (∑ j : Fin N,
          if i.1 + j.1 = k then
            ((a i : ℚ) / (S : ℚ)) * ((a j : ℚ) / (S : ℚ))
          else 0) =
        ((a i : ℚ) / (S : ℚ)) * ((a ⟨k - i.1, hik.2⟩ : ℚ) / (S : ℚ)) := by
      rw [Finset.sum_eq_single ⟨k - i.1, hik.2⟩]
      · simp [show i.1 + (k - i.1) = k by omega]
      · intro j _ hne
        have hneq : i.1 + j.1 ≠ k := by
          intro heq
          apply hne
          ext
          dsimp
          omega
        simp [hneq]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [hsingle, Nat.cast_mul]
    field_simp [hS]
  · have hzero :
        (∑ j : Fin N,
          if i.1 + j.1 = k then
            ((a i : ℚ) / (S : ℚ)) * ((a j : ℚ) / (S : ℚ))
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjN : j.1 < N := j.2
      have hneq : i.1 + j.1 ≠ k := by
        intro heq
        exact hik ⟨by omega, by omega⟩
      simp [hneq]
    rw [hzero]
    simp

private lemma unscaledGridValueNat_cast_div {N : ℕ} (a : Fin N → ℕ) (S : ℕ) (hS : (S : ℚ) ≠ 0)
    (k : ℕ) :
    unscaledGridValueRat (fun i : Fin N ↦ (a i : ℚ) / (S : ℚ)) k =
      (unscaledGridValueNat a k : ℚ) / (S : ℚ) ^ 2 := by
  rw [unscaledGridValueRat_def, unscaledGridValueNat]
  split_ifs
  · simp
  · exact discreteConvNat_cast_div a S hS (k - 1)

private lemma l1DiscreteSumNat_cast_div {N : ℕ} (a : Fin N → ℕ) (S : ℕ) (hS : (S : ℚ) ≠ 0) :
    l1DiscreteSumRat (fun i : Fin N ↦ (a i : ℚ) / (S : ℚ)) =
      (l1DiscreteSumNat a : ℚ) / (S : ℚ) ^ 2 := by
  rw [l1DiscreteSumRat_def, l1DiscreteSumNat, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ discreteConvNat_cast_div a S hS k

private lemma simpsonDiscreteSumNat_cast_div {N : ℕ} (a : Fin N → ℕ) (S : ℕ) (hS : (S : ℚ) ≠ 0) :
    simpsonDiscreteSumRat (fun i : Fin N ↦ (a i : ℚ) / (S : ℚ)) =
      (simpsonDiscreteSumNat a : ℚ) / (S : ℚ) ^ 4 := by
  rw [simpsonDiscreteSumRat_def, simpsonDiscreteSumNat, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [unscaledGridValueNat_cast_div a S hS k, unscaledGridValueNat_cast_div a S hS (k + 1)]
  push_cast
  field_simp [hS]

private lemma maxDiscreteConvNat_cast_div {N : ℕ} (a : Fin N → ℕ) (S : ℕ) (hS : (S : ℚ) ≠ 0) :
    maxDiscreteConvRat (fun i : Fin N ↦ (a i : ℚ) / (S : ℚ)) =
      (maxDiscreteConvNat a : ℚ) / (S : ℚ) ^ 2 := by
  rw [maxDiscreteConvRat_def, maxDiscreteConvNat]
  induction (Finset.range (2 * N - 1)) using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.fold_insert hk, Finset.fold_insert hk, discreteConvNat_cast_div a S hS k, ih,
      Nat.cast_max]
    rcases le_total (discreteConvNat a k : ℚ) ((Finset.fold max 0 (discreteConvNat a) s : ℕ) : ℚ)
      with hle | hge
    · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle (sq_nonneg _))]
    · rw [max_eq_left hge, max_eq_left (div_le_div_of_nonneg_right hge (sq_nonneg _))]

private theorem discreteObjectiveRat_scaled {N : ℕ} (a : Fin N → ℕ) (S : ℕ) (hS : 0 < S)
    (hmax : 0 < maxDiscreteConvNat a) (hl1 : 0 < l1DiscreteSumNat a) :
    discreteObjectiveRat (fun i : Fin N ↦ (a i : ℚ) / (S : ℚ)) =
      (simpsonDiscreteSumNat a : ℚ) /
        (3 * (maxDiscreteConvNat a : ℚ) * (l1DiscreteSumNat a : ℚ)) := by
  have hS_ne : (S : ℚ) ≠ 0 := (Nat.cast_pos.mpr hS).ne'
  have hmax_ne : (maxDiscreteConvNat a : ℚ) ≠ 0 := (Nat.cast_pos.mpr hmax).ne'
  have hl1_ne : (l1DiscreteSumNat a : ℚ) ≠ 0 := (Nat.cast_pos.mpr hl1).ne'
  rw [discreteObjectiveRat_def, simpsonDiscreteSumNat_cast_div a S hS_ne,
    maxDiscreteConvNat_cast_div a S hS_ne, l1DiscreteSumNat_cast_div a S hS_ne]
  field_simp [hS_ne, hmax_ne, hl1_ne]

private lemma sumPow2_ext (f g : ℕ → ℕ) (d lo : ℕ)
    (h : ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = g k) :
    sumPow2 f d lo = sumPow2 g d lo := by
  induction d generalizing lo with
  | zero => exact h lo (le_refl lo) (by omega)
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [sumPow2_succ, sumPow2_succ]
    rw [ih lo (fun k hlo hhi ↦ h k hlo (by omega)),
      ih (lo + 2 ^ d) (fun k hlo hhi ↦ h k (by omega) (by omega))]

private lemma sumPow2_eq_sum (f : ℕ → ℕ) (d lo : ℕ) :
    sumPow2 f d lo = ∑ k ∈ Finset.range (2 ^ d), f (lo + k) := by
  induction d generalizing lo with
  | zero => rw [sumPow2_zero]; simp
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [sumPow2_succ, hpow, Finset.sum_range_add, ih lo, ih (lo + 2 ^ d)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_assoc]

private lemma maxPow2_le_iff (f : ℕ → ℕ) (d lo M : ℕ) :
    maxPow2 f d lo ≤ M ↔ ∀ k < 2 ^ d, f (lo + k) ≤ M := by
  induction d generalizing lo with
  | zero =>
    rw [maxPow2_zero]
    simp only [pow_zero, Nat.lt_one_iff]
    exact ⟨fun h k hk ↦ hk ▸ h, fun h ↦ h 0 rfl⟩
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [maxPow2_succ]
    simp only [max_le_iff, ih]
    refine ⟨fun ⟨hl, hr⟩ k hk ↦ ?_, fun h ↦ ⟨fun k hk ↦ h k (by omega), fun k hk ↦ ?_⟩⟩
    · by_cases hkd : k < 2 ^ d
      · exact hl k hkd
      · have hsub : lo + 2 ^ d + (k - 2 ^ d) = lo + k := by omega
        rw [← hsub]
        exact hr (k - 2 ^ d) (by omega)
    · rw [add_assoc]
      exact h (2 ^ d + k) (by omega)

private lemma certStats_ext (f g : ℕ → ℕ) (d lo : ℕ)
    (h : ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = g k) :
    certStats f d lo = certStats g d lo := by
  induction d generalizing lo with
  | zero =>
    rw [certStats_zero_depth, certStats_zero_depth, h lo (le_refl lo) (by omega)]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [certStats_succ_depth, certStats_succ_depth,
      ih lo (fun k hlo hhi ↦ h k hlo (by omega)),
      ih (lo + 2 ^ d) (fun k hlo hhi ↦ h k (by omega) (by omega))]

private lemma certStats_spec (f : ℕ → ℕ) (d lo : ℕ) :
    let st := certStats f d lo
    st.1 = f lo ∧
      st.2.1 = f (lo + 2 ^ d - 1) ∧
      st.2.2.1 = sumPow2 f d lo ∧
      st.2.2.2.1 = maxPow2 f d lo ∧
      st.2.2.2.2 =
        ∑ k ∈ Finset.range (2 ^ d - 1),
          (f (lo + k) ^ 2 + f (lo + k) * f (lo + k + 1) + f (lo + k + 1) ^ 2) := by
  induction d generalizing lo with
  | zero =>
    rw [certStats_zero_depth, sumPow2_zero, maxPow2_zero]
    simp
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have h1le : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    obtain ⟨ihL1, ihL2, ihL3, ihL4, ihL5⟩ := ih lo
    obtain ⟨ihR1, ihR2, ihR3, ihR4, ihR5⟩ := ih (lo + 2 ^ d)
    rw [certStats_succ_depth, mergeStats_def, sumPow2_succ, maxPow2_succ]
    dsimp only
    refine ⟨ihL1, ?_, ?_, ?_, ?_⟩
    · have hidx : lo + 2 ^ d + 2 ^ d - 1 = lo + 2 ^ (d + 1) - 1 := by omega
      rw [ihR2, hidx]
    · rw [ihL3, ihR3]
    · rw [ihL4, ihR4]
    · rw [ihL5, ihR5, ihL2, ihR1]
      have hsplit : 2 ^ (d + 1) - 1 = (2 ^ d - 1) + (1 + (2 ^ d - 1)) := by omega
      rw [hsplit, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
      simp only [add_zero]
      have hmid : lo + (2 ^ d - 1) = lo + 2 ^ d - 1 := by omega
      rw [hmid]
      have hmid1 : lo + 2 ^ d - 1 + 1 = lo + 2 ^ d := by omega
      rw [hmid1]
      have htail :
          (∑ x ∈ Finset.range (2 ^ d - 1),
            (f (lo + (2 ^ d - 1 + (1 + x))) ^ 2 +
              f (lo + (2 ^ d - 1 + (1 + x))) * f (lo + (2 ^ d - 1 + (1 + x)) + 1) +
              f (lo + (2 ^ d - 1 + (1 + x)) + 1) ^ 2)) =
          ∑ k ∈ Finset.range (2 ^ d - 1),
            (f (lo + 2 ^ d + k) ^ 2 + f (lo + 2 ^ d + k) * f (lo + 2 ^ d + k + 1) +
              f (lo + 2 ^ d + k + 1) ^ 2) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidx : lo + (2 ^ d - 1 + (1 + k)) = lo + 2 ^ d + k := by omega
        rw [hidx]
      rw [htail, add_assoc]

private lemma certStats_zero (f : ℕ → ℕ) (d lo : ℕ)
    (h : ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = 0) :
    certStats f d lo = (0, 0, 0, 0, 0) := by
  induction d generalizing lo with
  | zero =>
    rw [certStats_zero_depth, h lo (le_refl lo) (by omega)]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [certStats_succ_depth, mergeStats_def,
      ih lo (fun k hlo hhi ↦ h k hlo (by omega)),
      ih (lo + 2 ^ d) (fun k hlo hhi ↦ h k (by omega) (by omega))]
    simp

private lemma certStats_succ_eq_merge (f : ℕ → ℕ) (d lo : ℕ) :
    certStats f (d + 1) lo = mergeStats (certStats f d lo) (certStats f d (lo + 2 ^ d)) :=
  certStats_succ_depth f d lo

private lemma evalPow2Cert_eq_tree (f : ℕ → ℕ) (hf : ∀ k, 1120 ≤ k → k < 2048 → f k = 0) :
    evalPow2Cert f =
      match certStats f 11 0 with
      | (f0, fLast, l1, mx, sInt) =>
        let simpson := f0 ^ 2 + sInt + fLast ^ 2
        decide (0 < mx ∧ 0 < l1 ∧ 926529 * (3 * mx * l1) ≤ 1000000 * simpson) := by
  have h11 : certStats f 11 0 = mergeStats (certStats f 10 0) (certStats f 10 1024) :=
    certStats_succ_eq_merge f 10 0
  have h10R : certStats f 10 1024 = mergeStats (certStats f 9 1024) (certStats f 9 1536) :=
    certStats_succ_eq_merge f 9 1024
  have h9L : certStats f 9 1024 = mergeStats (certStats f 8 1024) (certStats f 8 1280) :=
    certStats_succ_eq_merge f 8 1024
  have h8L : certStats f 8 1024 = mergeStats (certStats f 7 1024) (certStats f 7 1152) :=
    certStats_succ_eq_merge f 7 1024
  have h7L : certStats f 7 1024 = mergeStats (certStats f 6 1024) (certStats f 6 1088) :=
    certStats_succ_eq_merge f 6 1024
  have h6R : certStats f 6 1088 = mergeStats (certStats f 5 1088) (certStats f 5 1120) :=
    certStats_succ_eq_merge f 5 1088
  have hz5 : certStats f 5 1120 = (0, 0, 0, 0, 0) :=
    certStats_zero f 5 1120 (fun k hlo hhi ↦ hf k (by omega) (by omega))
  have hz7 : certStats f 7 1152 = (0, 0, 0, 0, 0) :=
    certStats_zero f 7 1152 (fun k hlo hhi ↦ hf k (by omega) (by omega))
  have hz8 : certStats f 8 1280 = (0, 0, 0, 0, 0) :=
    certStats_zero f 8 1280 (fun k hlo hhi ↦ hf k (by omega) (by omega))
  have hz9 : certStats f 9 1536 = (0, 0, 0, 0, 0) :=
    certStats_zero f 9 1536 (fun k hlo hhi ↦ hf k (by omega) (by omega))
  rw [h11, h10R, h9L, h8L, h7L, h6R, hz5, hz7, hz8, hz9, evalPow2Cert_def]
  rcases certStats f 10 0 with ⟨a1, a2, a3, a4, a5⟩
  rcases certStats f 6 1024 with ⟨b1, b2, b3, b4, b5⟩
  rcases certStats f 5 1088 with ⟨c1, c2, c3, c4, c5⟩
  simp only [mergeStats_def, add_zero, Nat.max_zero, max_assoc, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_assoc]

private lemma head_eq_sum (g : ℕ → ℕ) (k : ℕ)
    (hg : ∀ i < 51, ¬ (k < 50 + 559) → g i = 0) :
    (if k < 50 + 559 then sumPow2 g 5 0 + sumPow2 g 4 32 + (g 48 + g 49 + g 50) else 0) =
      ∑ i ∈ Finset.range 51, g i := by
  have h51 : (∑ i ∈ Finset.range 51, g i) =
      sumPow2 g 5 0 + sumPow2 g 4 32 + (g 48 + g 49 + g 50) := by
    rw [sumPow2_eq_sum, sumPow2_eq_sum]
    simp only [zero_add]
    have h51_split : (51 : ℕ) = 32 + (16 + (1 + (1 + 1))) := by norm_num
    rw [h51_split, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_range_add, Finset.sum_range_one]
    norm_num [add_assoc]
  by_cases hk50 : k < 50 + 559
  · rw [ite_eq_left hk50, h51]
  · rw [ite_eq_right hk50]
    symm
    exact Finset.sum_eq_zero fun i hi ↦ hg i (Finset.mem_range.mp hi) hk50

private lemma mid_eq_sum (g : ℕ → ℕ) (k : ℕ)
    (hg : ∀ x < 224, ¬ (196 ≤ k ∧ k < 419 + 559) → g (196 + x) = 0) :
    (if 196 ≤ k ∧ k < 419 + 559 then
      sumPow2 g 6 196 + sumPow2 g 7 260 + sumPow2 g 5 388 else 0) =
      ∑ x ∈ Finset.range 224, g (196 + x) := by
  have h224 : (∑ x ∈ Finset.range 224, g (196 + x)) =
      sumPow2 g 6 196 + sumPow2 g 7 260 + sumPow2 g 5 388 := by
    rw [sumPow2_eq_sum, sumPow2_eq_sum, sumPow2_eq_sum]
    have h224_split : (224 : ℕ) = 64 + (128 + 32) := by norm_num
    rw [h224_split, Finset.sum_range_add, Finset.sum_range_add]
    have ha1 : ∀ x, 196 + (64 + x) = 260 + x := fun x ↦ by omega
    have ha2 : ∀ x, 260 + (128 + x) = 388 + x := fun x ↦ by omega
    simp only [ha1, ha2, add_assoc]
    rfl
  by_cases hkm : 196 ≤ k ∧ k < 419 + 559
  · rw [ite_eq_left hkm, h224]
  · rw [ite_eq_right hkm]
    symm
    exact Finset.sum_eq_zero fun x hx ↦ hg x (Finset.mem_range.mp hx) hkm

private lemma tail_eq_sum (g : ℕ → ℕ) (k : ℕ)
    (hg_inact : ∀ x < 139, ¬ isActive559 (420 + x) → g (420 + x) = 0)
    (hg_lt : ∀ x < 139, ¬ (427 ≤ k) → g (420 + x) = 0) :
    (if 427 ≤ k then
      g 427 + g 428 + g 429 + g 440 + g 441 + g 442 +
        g 453 + g 454 + g 455 + g 467 + g 468 +
        g 480 + g 481 + g 493 + g 494 + g 506 + g 507 +
        g 519 + g 532 + g 545 + g 558
    else 0) = ∑ x ∈ Finset.range 139, g (420 + x) := by
  have h139 : (∑ x ∈ Finset.range 139, g (420 + x)) =
      g 427 + g 428 + g 429 + g 440 + g 441 + g 442 +
        g 453 + g 454 + g 455 + g 467 + g 468 +
        g 480 + g 481 + g 493 + g 494 + g 506 + g 507 +
        g 519 + g 532 + g 545 + g 558 := by
    have hsum_active :
        (∑ x ∈ Finset.range 139, g (420 + x)) =
          ∑ x ∈ (Finset.range 139).filter (fun x ↦ isActive559 (420 + x)), g (420 + x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx139 : x < 139 := Finset.mem_range.mp hx
      by_cases hact : isActive559 (420 + x)
      · simp [hact]
      · simp [hact, hg_inact x hx139 hact]
    have hfilt :
        (Finset.range 139).filter (fun x ↦ isActive559 (420 + x)) =
          {7, 8, 9, 20, 21, 22, 33, 34, 35, 47, 48,
            60, 61, 73, 74, 86, 87, 99, 112, 125, 138} := by
      decide
    rw [hsum_active, hfilt]
    simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]
  by_cases hk427 : 427 ≤ k
  · rw [ite_eq_left hk427, h139]
  · rw [ite_eq_right hk427]
    symm
    exact Finset.sum_eq_zero fun x hx ↦ hg_lt x (Finset.mem_range.mp hx) hk427

private lemma discreteConvEntry_eq_sum (a : ℕ → ℕ)
    (ha_inact : ∀ i < 559, ¬ isActive559 i → a i = 0) (k : ℕ) :
    discreteConvEntry 559 a k =
      if k < 2 * 559 - 1 then
        ∑ i ∈ Finset.range 559,
          if i ≤ k ∧ k - i < 559 then a i * a (k - i) else 0
      else 0 := by
  rw [discreteConvEntry_def]
  by_cases hk_lt : k < 2 * 559 - 1
  · rw [ite_eq_left hk_lt, ite_eq_left hk_lt]
    dsimp only
    let g : ℕ → ℕ := fun i ↦
      if i < 559 ∧ i ≤ k ∧ k - i < 559 then
        let ai := a i
        if ai = 0 then 0 else ai * a (k - i)
      else 0
    have hg_zero : ∀ i, i < 559 → ¬ isActive559 i → g i = 0 := by
      intro i hi hna
      dsimp only [g]
      by_cases hcond : i < 559 ∧ i ≤ k ∧ k - i < 559
      · rw [ite_eq_left hcond]
        rw [ite_eq_left (ha_inact i hi hna)]
      · rw [ite_eq_right hcond]
    rw [head_eq_sum g k (fun i hi hk50 ↦ by
        dsimp only [g]; rw [ite_eq_right (fun h ↦ by omega)]),
      mid_eq_sum g k (fun x hx hkm ↦ by
        dsimp only [g]; rw [ite_eq_right (fun h ↦ by omega)]),
      tail_eq_sum g k
        (fun x hx hact ↦ hg_zero (420 + x) (by omega) hact)
        (fun x hx hk427 ↦ by
          by_cases hx7 : 7 ≤ x
          · dsimp only [g]; rw [ite_eq_right (fun h ↦ by omega)]
          · exact hg_zero (420 + x) (by omega) (by
              rw [isActive559_iff]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              omega))]
    have h0_196 : (∑ i ∈ Finset.range 196, g i) = ∑ i ∈ Finset.range 51, g i := by
      have h196 : (196 : ℕ) = 51 + 145 := by norm_num
      rw [h196, Finset.sum_range_add]
      have hz : (∑ x ∈ Finset.range 145, g (51 + x)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx145 : x < 145 := Finset.mem_range.mp hx
        refine hg_zero (51 + x) (by omega) ?_
        rw [isActive559_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hz, add_zero]
    rw [← h0_196]
    have h559_split : (559 : ℕ) = 196 + (224 + 139) := by norm_num
    have h559_sum : (∑ i ∈ Finset.range 559, g i) =
        (∑ i ∈ Finset.range 196, g i) + (∑ x ∈ Finset.range 224, g (196 + x)) +
          (∑ x ∈ Finset.range 139, g (420 + x)) := by
      rw [h559_split, Finset.sum_range_add, Finset.sum_range_add]
      have ha : ∀ x, 196 + (224 + x) = 420 + x := fun x ↦ by omega
      simp only [ha, add_assoc]
    rw [← h559_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi559 : i < 559 := Finset.mem_range.mp hi
    dsimp only [g]
    by_cases hcond : i ≤ k ∧ k - i < 559
    · rw [ite_eq_left ⟨hi559, hcond⟩, ite_eq_left hcond]
      by_cases hai : a i = 0
      · rw [ite_eq_left hai, hai, zero_mul]
      · rw [ite_eq_right hai]
    · rw [ite_eq_right (fun h ↦ hcond h.2), ite_eq_right hcond]
  · rw [ite_eq_right hk_lt, ite_eq_right hk_lt]

private lemma discreteConvEntry_559_eq (k : ℕ) (_hk : k < 2048) :
    discreteConvEntry 559 heights559Fast k =
      if k < 2 * 559 - 1 then
        discreteConvNat (fun i : Fin 559 ↦ heights559Numerator i.1) k
      else 0 := by
  rw [discreteConvEntry_eq_sum heights559Fast heights559Fast_eq_zero_of_not_active k]
  by_cases hk_lt : k < 2 * 559 - 1
  · rw [ite_eq_left hk_lt, ite_eq_left hk_lt, discreteConvNat, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi559 : i < 559 := Finset.mem_range.mp hi
    rw [dite_eq_left hi559]
    by_cases hcond : i ≤ k ∧ k - i < 559
    · rw [ite_eq_left hcond, dite_eq_left hcond,
        heights559Fast_eq i hi559, heights559Fast_eq (k - i) hcond.2]
    · rw [ite_eq_right hcond, dite_eq_right hcond]
  · rw [ite_eq_right hk_lt, ite_eq_right hk_lt]

private lemma evalPow2Cert_congr (f g : ℕ → ℕ)
    (hf : ∀ k, 1120 ≤ k → k < 2048 → f k = 0)
    (hg : ∀ k, 1120 ≤ k → k < 2048 → g k = 0)
    (h : ∀ k < 2048, f k = g k) :
    evalPow2Cert f = evalPow2Cert g := by
  rw [evalPow2Cert_eq_tree f hf, evalPow2Cert_eq_tree g hg]
  rw [certStats_ext f g 11 0 (fun k _ hk ↦ h k (by simpa using hk))]

private theorem evalPow2Cert_eq_true_iff {N : ℕ} (hN : 0 < N) (hN2 : 2 * N ≤ 1120)
    (a : Fin N → ℕ) :
    evalPow2Cert (fun k ↦ if k < 2 * N - 1 then discreteConvNat a k else 0) = true ↔
      0 < maxDiscreteConvNat a ∧
        0 < l1DiscreteSumNat a ∧
        926529 * (3 * maxDiscreteConvNat a * l1DiscreteSumNat a) ≤
          1000000 * simpsonDiscreteSumNat a := by
  let f := fun k ↦ if k < 2 * N - 1 then discreteConvNat a k else 0
  obtain ⟨hf0, hfLast, hl1_eq, hmx_eq, hsInt_eq⟩ := certStats_spec f 11 0
  have hl1 : sumPow2 f 11 0 = l1DiscreteSumNat a := by
    rw [sumPow2_eq_sum]
    simp only [zero_add]
    have hsplit : (2 ^ 11 : ℕ) = (2 * N - 1) + (2 ^ 11 - (2 * N - 1)) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hhead : (∑ k ∈ Finset.range (2 * N - 1), f k) = l1DiscreteSumNat a := by
      rw [l1DiscreteSumNat]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [f, Finset.mem_range.mp hk]
    have htail : (∑ k ∈ Finset.range (2 ^ 11 - (2 * N - 1)), f (2 * N - 1 + k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [f]
    rw [hhead, htail, add_zero]
  have hmx : maxPow2 f 11 0 = maxDiscreteConvNat a := by
    apply le_antisymm
    · rw [maxPow2_le_iff]
      intro k _
      simp only [zero_add, f]
      split_ifs with hlt
      · exact Finset.le_sup (f := discreteConvNat a) (Finset.mem_range.mpr hlt)
      · exact Nat.zero_le _
    · rw [maxDiscreteConvNat]
      refine Finset.sup_le fun k hk ↦ ?_
      have hlt : k < 2 * N - 1 := Finset.mem_range.mp hk
      have hle := (maxPow2_le_iff f 11 0 (maxPow2 f 11 0)).mp (le_refl _) k (by omega)
      simpa [f, hlt] using hle
  have hsimp :
      f 0 ^ 2 +
        (∑ k ∈ Finset.range (2 ^ 11 - 1),
          (f (0 + k) ^ 2 + f (0 + k) * f (0 + k + 1) + f (0 + k + 1) ^ 2)) +
        f (0 + 2 ^ 11 - 1) ^ 2 = simpsonDiscreteSumNat a := by
    simp only [zero_add]
    have hlast0 : f (2 ^ 11 - 1) = 0 := ite_eq_right (fun h ↦ by omega)
    rw [hlast0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hsplit : 2 ^ 11 - 1 = (2 * N - 1) + (2 ^ 11 - 2 * N) := by omega
    rw [hsplit, Finset.sum_range_add]
    have htail :
        (∑ x ∈ Finset.range (2 ^ 11 - 2 * N),
          (f (2 * N - 1 + x) ^ 2 + f (2 * N - 1 + x) * f (2 * N - 1 + x + 1) +
            f (2 * N - 1 + x + 1) ^ 2)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hf1 : f (2 * N - 1 + x) = 0 := ite_eq_right (fun h ↦ by omega)
      have hf2 : f (2 * N - 1 + x + 1) = 0 := ite_eq_right (fun h ↦ by omega)
      simp only [hf1, hf2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero]
    rw [htail, add_zero]
    have h2N : 2 * N = 1 + (2 * N - 1) := by omega
    rw [simpsonDiscreteSumNat, h2N, Finset.sum_range_add, Finset.sum_range_one]
    have h0 : unscaledGridValueNat a 0 = 0 := by simp [unscaledGridValueNat]
    have h1 : unscaledGridValueNat a 1 = f 0 := by
      rw [unscaledGridValueNat, ite_eq_right (fun h ↦ by omega)]
      simp only [Nat.sub_self, f, ite_eq_left (show 0 < 2 * N - 1 by omega)]
    rw [h0, h1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
    refine congrArg (f 0 ^ 2 + ·) ?_
    rw [Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < 2 * N - 1 := Finset.mem_range.mp hk
    have ha1 : unscaledGridValueNat a (1 + k) = f k := by
      rw [unscaledGridValueNat, ite_eq_right (fun h ↦ by omega)]
      have hsub : 1 + k - 1 = k := by omega
      rw [hsub]
      exact (ite_eq_left hk_lt).symm
    have ha2 : unscaledGridValueNat a (1 + k + 1) = f (k + 1) := by
      by_cases hk1 : k + 1 < 2 * N - 1
      · rw [unscaledGridValueNat, ite_eq_right (fun h ↦ by omega)]
        have hsub : 1 + k + 1 - 1 = k + 1 := by omega
        rw [hsub]
        exact (ite_eq_left hk1).symm
      · rw [unscaledGridValueNat, ite_eq_left (Or.inr (by omega))]
        exact (ite_eq_right hk1).symm
    rw [ha1, ha2]
  rw [evalPow2Cert_eq_tree f (fun k hlo _ ↦ ite_eq_right (fun h ↦ by omega))]
  dsimp only
  rw [hf0, hfLast, hl1_eq, hmx_eq, hsInt_eq, hl1, hmx, hsimp]
  exact decide_eq_true_iff

private lemma mergeStats_assoc (a b c : ℕ × ℕ × ℕ × ℕ × ℕ) :
    mergeStats (mergeStats a b) c = mergeStats a (mergeStats b c) := by
  rcases a with ⟨a1, a2, a3, a4, a5⟩
  rcases b with ⟨b1, b2, b3, b4, b5⟩
  rcases c with ⟨c1, c2, c3, c4, c5⟩
  simp only [mergeStats_def, Prod.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> omega

private lemma evalPow2Cert_of_chunks (f : ℕ → ℕ)
    (hc0 : certStats f 7 0 =
      (487098671777344, 0, 23981297650465917969,
        431346130282812500, 25612944438199138897876639815378393560))
    (hc1 : certStats f 7 128 =
      (0, 428790512212500000, 18817475219188085938,
        431121368698828126, 21865099410072364131849547908775390652))
    (hc2 : certStats f 7 256 =
      (427613754317968750, 429905090340625000, 54563174523851708988,
        431285705524804688, 69232253882699013588084712752042974944))
    (hc3 : certStats f 7 384 =
      (430135726767773438, 428560982014355470, 54277478607937011725,
        431311417062695312, 68525155157599620216272791877787759602))
    (hc4 : certStats f 7 512 =
      (426182461201220704, 431155815701855470, 53932010006466113286,
        431307230421948241, 67662272007185596890319087011930749844))
    (hc5 : certStats f 7 640 =
      (431005039594091797, 425568314052148438, 52162028596409466546,
        431343498204101562, 64304439405740340811396095057452101777))
    (hc6 : certStats f 7 768 =
      (426511993253906250, 411260070888281250, 28801247727082763673,
        431328048782226562, 27449062932015700011077814351576989750))
    (hc7 : certStats f 7 896 =
      (421088256901562500, 0, 7884805753209375000,
        421088256901562500, 5768381223307058717870172119140625000))
    (hc8 : mergeStats (certStats f 6 1024) (certStats f 5 1088) =
      (0, 0, 720466918945312500,
        171281738281250000, 168239425308257341384887695312500000)) :
    evalPow2Cert f = true := by
  rw [evalPow2Cert_def]
  dsimp only
  have h512 : (0 : ℕ) + 2 ^ 9 = 512 := rfl
  have h256 : (0 : ℕ) + 2 ^ 8 = 256 := rfl
  have h128 : (0 : ℕ) + 2 ^ 7 = 128 := rfl
  have h384 : (256 : ℕ) + 2 ^ 7 = 384 := rfl
  have h768 : (512 : ℕ) + 2 ^ 8 = 768 := rfl
  have h640 : (512 : ℕ) + 2 ^ 7 = 640 := rfl
  have h896 : (768 : ℕ) + 2 ^ 7 = 896 := rfl
  rw [certStats_succ_eq_merge _ 9 0, h512,
    certStats_succ_eq_merge _ 8 0, h256,
    certStats_succ_eq_merge _ 7 0, h128,
    certStats_succ_eq_merge _ 7 256, h384,
    certStats_succ_eq_merge _ 8 512, h768,
    certStats_succ_eq_merge _ 7 512, h640,
    certStats_succ_eq_merge _ 7 768, h896,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
    mergeStats_assoc _ (certStats f 6 1024), hc8]
  decide

private theorem verifyWitness559Bound_true :
    verifyWitness559Bound = true :=
  evalPow2Cert_of_chunks (discreteConvEntry 559 heights559Fast)
    certStats_559_c0 certStats_559_c1 certStats_559_c2 certStats_559_c3
    certStats_559_c4 certStats_559_c5 certStats_559_c6 certStats_559_c7
    certStats_559_c8

private theorem witness559_nat_ineq :
    0 < maxDiscreteConvNat (fun i : Fin 559 ↦ heights559Numerator i.1) ∧
      0 < l1DiscreteSumNat (fun i : Fin 559 ↦ heights559Numerator i.1) ∧
      926529 *
        (3 * maxDiscreteConvNat (fun i : Fin 559 ↦ heights559Numerator i.1) *
          l1DiscreteSumNat (fun i : Fin 559 ↦ heights559Numerator i.1)) ≤
        1000000 * simpsonDiscreteSumNat (fun i : Fin 559 ↦ heights559Numerator i.1) := by
  have hcongr := evalPow2Cert_congr (discreteConvEntry 559 heights559Fast)
    (fun k ↦ if k < 2 * 559 - 1 then
      discreteConvNat (fun i : Fin 559 ↦ heights559Numerator i.1) k else 0)
    (fun k hlo _ ↦ by rw [discreteConvEntry_def]; exact ite_eq_right (fun h ↦ by omega))
    (fun k hlo _ ↦ ite_eq_right (fun h ↦ by omega))
    discreteConvEntry_559_eq
  have hv : evalPow2Cert (fun k ↦ if k < 2 * 559 - 1 then
      discreteConvNat (fun i : Fin 559 ↦ heights559Numerator i.1) k else 0) =
      true :=
    hcongr ▸ verifyWitness559Bound_true
  exact (evalPow2Cert_eq_true_iff (by norm_num) (by norm_num) _).mp hv

end IntegerCertificate

section MainBounds

/-- The explicit 559-interval step function from Appendix A achieves an autoconvolution ratio
of at least `0.926529`. -/
theorem witnessStepFunc559_ratio_ge :
    (926529 / 1000000 : ℝ) ≤ autoconvolutionRatio witnessStepFunc559 := by
  have hdef : witnessStepFunc559 = stepFunc heights559 := by
    ext x; exact witnessStepFunc559_def x
  have h559_pos : 0 < (559 : ℕ) := by norm_num
  have hS_pos : 0 < (100000000 : ℕ) := by norm_num
  rw [hdef,
    autoconvolutionRatio_stepFunc_eq_discreteObjective h559_pos heights559_nonneg]
  have hrat_eq : heights559 = fun i : Fin 559 ↦ (heights559Rat i : ℝ) := by
    ext i; exact heights559_apply i
  rw [hrat_eq, ← discreteObjectiveRat_cast]
  have hrat_bound : (926529 / 1000000 : ℚ) ≤ discreteObjectiveRat heights559Rat := by
    have hrat_fn : heights559Rat =
        fun i : Fin 559 ↦ ((heights559Numerator i.1 : ℕ) : ℚ) / (100000000 : ℕ) := by
      ext i; exact heights559Rat_apply i
    obtain ⟨hmax_pos, hl1_pos, hnat⟩ := witness559_nat_ineq
    rw [hrat_fn, discreteObjectiveRat_scaled _ 100000000 hS_pos hmax_pos hl1_pos]
    have hden_pos :
        (0 : ℚ) <
          3 * (maxDiscreteConvNat (fun i : Fin 559 ↦ heights559Numerator i.1) : ℚ) *
            (l1DiscreteSumNat (fun i : Fin 559 ↦ heights559Numerator i.1) : ℚ) := by
      have hm : (0 : ℚ) < maxDiscreteConvNat (fun i : Fin 559 ↦ heights559Numerator i.1) :=
        Nat.cast_pos.mpr hmax_pos
      have hl : (0 : ℚ) < l1DiscreteSumNat (fun i : Fin 559 ↦ heights559Numerator i.1) :=
        Nat.cast_pos.mpr hl1_pos
      positivity
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    generalize maxDiscreteConvNat (fun i : Fin 559 ↦ heights559Numerator i.1) = M at hnat ⊢
    generalize l1DiscreteSumNat (fun i : Fin 559 ↦ heights559Numerator i.1) = L at hnat ⊢
    generalize simpsonDiscreteSumNat (fun i : Fin 559 ↦ heights559Numerator i.1) = S at hnat ⊢
    have hq_nat : (926529 : ℚ) * (3 * (M : ℚ) * (L : ℚ)) ≤ (1000000 : ℚ) * (S : ℚ) := by
      exact_mod_cast hnat
    linarith
  have hcast : ((926529 / 1000000 : ℚ) : ℝ) = (926529 / 1000000 : ℝ) := by
    norm_num
  rw [← hcast]
  exact Rat.cast_le.mpr hrat_bound

/-- Main lower bound (`arXiv:2508.02803v2`, Abstract & Section 1): the autoconvolution constant
satisfies $c \ge 0.926529$. -/
theorem autoconvolutionConstant_ge_926529 :
    (926529 / 1000000 : ℝ) ≤ autoconvolutionConstant :=
  le_trans witnessStepFunc559_ratio_ge
    (le_autoconvolutionConstant witnessStepFunc559_nonneg
      witnessStepFunc559_memLp_one witnessStepFunc559_memLp_two)

/-- Combined upper and lower bounds $0.926529 \le c \le 1$ on the autoconvolution constant. -/
theorem autoconvolutionConstant_mem_Icc :
    autoconvolutionConstant ∈ Set.Icc (926529 / 1000000 : ℝ) 1 :=
  ⟨autoconvolutionConstant_ge_926529, autoconvolutionConstant_le_one⟩

end MainBounds

end Papers.arxiv_2508_02803
