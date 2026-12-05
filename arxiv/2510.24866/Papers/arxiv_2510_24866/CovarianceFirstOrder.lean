module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alminawi, "Covariance of
   Scattering Amplitudes from Counting Carefully", arXiv:2510.24866 (v3),
   https://arxiv.org/abs/2510.24866v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24866.CovarianceLinear
public import Papers.arxiv_2510_24866.DiagramExpansion
public import PaperLib.Combinatorics.Enumerative.BellComposition
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Algebra.MvPolynomial.PDeriv

import PaperLib.Combinatorics.Enumerative.WardPolynomial
import Mathlib.Tactic.Field
import TauCeti.RingTheory.Binomial

/-!
# First-Order Non-Tensor Cancellation and Witnesses (Section 4.1)

Continuation of `Papers/arxiv_2510_24866/CovarianceLinear.lean` completing Section 4.1
(`counting.tex:1114-1181`) of Mohammad Alminawi, *Covariance of Scattering Amplitudes from
Counting Carefully*, `arXiv:2510.24866v3` (`CC BY 4.0`,
`counting.tex`).

## Main declarations

- **Zero-evaluation splits and binomial simplifications (`counting.tex:1114-1148`)**:
  `firstSumREqI`, `firstSumRGtI`, `evalZero_firstDerivSum_eq`, `firstSum_r_eq_i_evalZero`,
  `firstSum_r_gt_i_evalZero`, `secondSum_evalZero`.
- **Recurrence cancellation and main theorem (`counting.tex:1153-1181`)**:
  `combinedFirstAndSecond_evalZero`, `combinedFirstAndSecond_eq_bellRecurrence`,
  `bellRecurrence_cancellation`, `pderiv_amputatedAmplitude_evalZero`,
  `pderiv_pderiv_incompleteBellPoly_zPoly`.
- **Non-vacuity and low-point witnesses**: `exists_covarianceLinear_witness`.

## Formalization notes

- **Propagator exponent (`counting.tex:1133`)**: `\label{First sum first term}` prints
  $(\Gamma^{(2)})^k$ in the denominator instead of $(\Gamma^{(2)})^{k-2}$ for $2 \le k$ and
  $\Gamma^{(2)}$ in the numerator at $k = 1$.
- **Summation limit in `\label{Coefficients to cancel 1}` (`counting.tex:1139`)**: upper limit
  $n - i - k + 2$ overshoots at $k = 1$ (producing negative first Bell index at
  $r = n - i, n - i + 1$) vs. $n - i - k$.
- **Combined sum limits and coefficient (`counting.tex:1153-1154`)**: `counting.tex:1153` prints
  upper limit $n - 2$ for $n - 3$ (the $k = n - 2$ term vanishes), and `counting.tex:1154` prints
  $k$ instead of $k - 1$ (needed so $1 + (k - 1) = k$ matches `counting.tex:1162`).
- **Summation limit in `\label{Coefficients to cancel 2}` (`counting.tex:1167`)**: prints upper
  limit $n - k - 1$ vs. $n - i - 1$ (noted at `counting.tex:1171`).
-/

public section

namespace Papers.arxiv_2510_24866

/-! ### 1. Zero-Evaluation Splits and Binomial Simplifications (`counting.tex:1114-1148`) -/

section FirstOrderCancellation

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $r = i$ part of `evalZero (firstDerivSum Γderiv z1 hz1 hG2 n i)`
(`counting.tex:1124`, first line). -/
noncomputable def firstSumREqI (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1)
    (hG2 : IsUnit (Γderiv 2)) (n i : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 (n - 2),
    propFactor z1 (Γderiv 2) hz1 hG2 k *
      algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
      if i ≤ n - k then
        algebraMap ℚ R ((i : ℚ)⁻¹) * ((n - 2).choose (i - 1) : R) * (Γderiv 2 * z1) *
          Combinatorics.incompleteBellPoly (n - 1 - i) (k - 1)
            (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * (Γderiv (s + 2) * z1 ^ (s + 2)))
      else 0

/-- Definitional unfolding of `firstSumREqI`. -/
theorem firstSumREqI_def (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1)
    (hG2 : IsUnit (Γderiv 2)) (n i : ℕ) :
    firstSumREqI Γderiv z1 hz1 hG2 n i =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        propFactor z1 (Γderiv 2) hz1 hG2 k *
          algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
          if i ≤ n - k then
            algebraMap ℚ R ((i : ℚ)⁻¹) * ((n - 2).choose (i - 1) : R) * (Γderiv 2 * z1) *
              Combinatorics.incompleteBellPoly (n - 1 - i) (k - 1)
                (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) *
                  (Γderiv (s + 2) * z1 ^ (s + 2)))
          else 0 := by rfl

/-- The $r > i$ part of `evalZero (firstDerivSum Γderiv z1 hz1 hG2 n i)`
(`counting.tex:1125`, second line). -/
noncomputable def firstSumRGtI (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1)
    (hG2 : IsUnit (Γderiv 2)) (n i : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 (n - 2),
    propFactor z1 (Γderiv 2) hz1 hG2 k *
      algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
      ∑ r ∈ Finset.Icc (i + 1) (n - k),
        algebraMap ℚ R ((r : ℚ)⁻¹) * ((n - 2).choose (r - 1) : R) *
          (((r + 1).choose i : R) * Γderiv (r - i + 2) * z1 ^ (r - i + 1)) *
          Combinatorics.incompleteBellPoly (n - 1 - r) (k - 1)
            (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * (Γderiv (s + 2) * z1 ^ (s + 2)))

/-- Definitional unfolding of `firstSumRGtI`. -/
theorem firstSumRGtI_def (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1)
    (hG2 : IsUnit (Γderiv 2)) (n i : ℕ) :
    firstSumRGtI Γderiv z1 hz1 hG2 n i =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        propFactor z1 (Γderiv 2) hz1 hG2 k *
          algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
          ∑ r ∈ Finset.Icc (i + 1) (n - k),
            algebraMap ℚ R ((r : ℚ)⁻¹) * ((n - 2).choose (r - 1) : R) *
              (((r + 1).choose i : R) * Γderiv (r - i + 2) * z1 ^ (r - i + 1)) *
              Combinatorics.incompleteBellPoly (n - 1 - r) (k - 1)
                (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) *
                  (Γderiv (s + 2) * z1 ^ (s + 2))) := by rfl

/-- Splitting `evalZero (firstDerivSum Γderiv z1 hz1 hG2 n i)` into `firstSumREqI + firstSumRGtI`
(`counting.tex:1114-1126`). -/
theorem evalZero_firstDerivSum_eq (Γderiv : ℕ → R) (z1 : R) (hvac : Γderiv 1 = 0)
    (hz1 : IsUnit z1) (hG2 : IsUnit (Γderiv 2)) {n i : ℕ} (hn : 3 ≤ n) (hi : 2 ≤ i) :
    evalZero (firstDerivSum Γderiv z1 hz1 hG2 n i) =
      firstSumREqI Γderiv z1 hz1 hG2 n i + firstSumRGtI Γderiv z1 hz1 hG2 n i := by
  rw [firstDerivSum_def, firstSumREqI_def, firstSumRGtI_def, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [map_mul, evalZero_C, map_sum]
  simp_rw [map_sum, map_mul, evalZero_C, Combinatorics.map_incompleteBellPoly,
    incompleteBellPoly_evalZero_zPoly_shift]
  have hcollapse :
      (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (n - 1),
          ((Ring.choose ((k : ℤ) - 2) j : ℤ) : R) * ((n - 2).choose m : R) *
            algebraMap ℚ R
              (((j.factorial * (n + k - j - 2).factorial : ℚ) / ((n - 2).factorial : ℚ))) *
            z1 ^ j * Γderiv 2 ^ j *
            evalZero (MvPolynomial.pderiv i
              (Combinatorics.incompleteBellPoly (n - m - 2) (k - j)
                (fun r ↦ algebraMap ℚ (MvPolynomial ℕ R) (((r + 1 : ℕ) : ℚ)⁻¹) *
                  tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) (r + 1)))) *
            (if m = 0 ∧ j = 0 then 1 else 0)) =
        algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
          evalZero (MvPolynomial.pderiv i
            (Combinatorics.incompleteBellPoly (n - 2) k
              (fun r ↦ algebraMap ℚ (MvPolynomial ℕ R) (((r + 1 : ℕ) : ℚ)⁻¹) *
                tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) (r + 1)))) := by
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp only [Ring.choose_zero_right, Int.cast_one, Nat.choose_zero_right, Nat.cast_one,
          Nat.factorial_zero, Nat.sub_zero, pow_zero, one_mul, mul_one, and_self, ↓reduceIte]
      · intro m _ hm0
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hm0), mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    · intro j _ hj0
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj0), mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
  rw [hcollapse, pderiv_bell_tildeA_evalZero Γderiv z1 hvac hi (n - 2) k,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    show n - 2 - (k - 1) + 1 = n - k by omega, ← mul_assoc, ← mul_add]
  refine congrArg _ ?_
  by_cases hink : i ≤ n - k
  · have hsplit : Finset.Icc i (n - k) = insert i (Finset.Icc (i + 1) (n - k)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ite_eq_left_iff.mpr (fun h ↦ absurd hink h)]
    congr 1
    · rw [pderiv_tildeA_evalZero Γderiv z1 hvac hi i,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl i)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        show n - 2 + 1 - i = n - 1 - i by omega]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rw [pderiv_tildeA_evalZero Γderiv z1 hvac hi r,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        show n - 2 + 1 - r = n - 1 - r by omega]
  · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hink), Finset.sum_empty, Finset.sum_empty, add_zero]

private lemma factorial_rat_ne_zero (n : ℕ) : (n.factorial : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma choose_rat_eq {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℚ) =
      (a.factorial : ℚ) / ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) := by
  rw [eq_div_iff (mul_ne_zero (factorial_rat_ne_zero b) (factorial_rat_ne_zero (a - b)))]
  have hmul := Nat.choose_mul_factorial_mul_factorial h
  rw [mul_assoc] at hmul
  exact_mod_cast hmul

private lemma inv_unit_pow_mul_G2 {S : Type*} [CommRing S] (a : S) (ha : IsUnit a) {k : ℕ}
    (hk : 1 ≤ k) :
    (↑(ha.unit⁻¹) : S) ^ (k - 1) * a =
      if k = 1 then a else (↑(ha.unit⁻¹) : S) ^ (k - 2) := by
  by_cases hk1 : k = 1
  · subst hk1; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]
    have hainv : (↑(ha.unit⁻¹) : S) * a = 1 := ha.unit.inv_val
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, mul_assoc, hainv, mul_one]

private lemma bell_gamma_extract (Γderiv : ℕ → R) (z1 : R) (d j : ℕ) :
    Combinatorics.incompleteBellPoly d j
        (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * (Γderiv (s + 2) * z1 ^ (s + 2))) =
      z1 ^ (2 * j + d) *
        Combinatorics.incompleteBellPoly d j
          (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * Γderiv (s + 2)) := by
  have hseq :
      (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * (Γderiv (s + 2) * z1 ^ (s + 2))) =
        fun s ↦ z1 ^ 2 * (z1 ^ s *
          (algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * Γderiv (s + 2))) := by
    ext s; rw [pow_add]; ring
  rw [hseq, Combinatorics.incompleteBellPoly_smul, Combinatorics.incompleteBellPoly_pow_mul,
    ← pow_mul, ← mul_assoc, ← pow_add]

/-- Evaluating `firstSumREqI` (`counting.tex:1133`, repaired with denominator
$(\Gamma^{(2)})^{k-2}$ for $2 \le k$ and numerator $\Gamma^{(2)}$ at $k = 1$). -/
theorem firstSum_r_eq_i_evalZero (Γderiv : ℕ → R) (z1 : R)
    (hz1 : IsUnit z1) (hG2 : IsUnit (Γderiv 2)) {n i : ℕ} (hn : 3 ≤ n) (hi : 2 ≤ i) :
    firstSumREqI Γderiv z1 hz1 hG2 n i =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        z1 ^ (n - i) * (-1 : R) ^ (k - 1) *
          (if k = 1 then Γderiv 2 else (↑(hG2.unit⁻¹) : R) ^ (k - 2)) *
          ((n + k - 2).choose i : R) *
          Combinatorics.incompleteBellPoly (n + k - i - 2) (k - 1)
            (fun r ↦ if r ≤ 1 then 0 else Γderiv (r + 1)) := by
  rw [firstSumREqI_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk1, hkn⟩
  by_cases hink : i ≤ n - k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hink h), bell_gamma_extract, propFactor_def]
    have hward := ward_gamma_shift Γderiv (n - 1 - i) (k - 1)
    rw [show n - 1 - i + (k - 1) = n + k - i - 2 by omega] at hward
    have hq_bin :
        (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
            (((i : ℚ)⁻¹) * ((n - 2).choose (i - 1) : ℚ)) =
          ((n + k - 2).choose i : ℚ) *
            (((n + k - i - 2).factorial : ℚ) / ((n - 1 - i).factorial : ℚ)) := by
      have h1 := choose_rat_eq (by omega : i - 1 ≤ n - 2)
      have h2 := choose_rat_eq (by omega : i ≤ n + k - 2)
      rw [show n - 2 - (i - 1) = n - 1 - i by omega] at h1
      rw [show n + k - 2 - i = n + k - i - 2 by omega] at h2
      have hifac : (i.factorial : ℚ) = (i : ℚ) * ((i - 1).factorial : ℚ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : i ≠ 0)).symm
      have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hf := factorial_rat_ne_zero
      rw [h1, h2, hifac]
      field_simp
    have hR_bin :
        algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
            (algebraMap ℚ R ((i : ℚ)⁻¹) * ((n - 2).choose (i - 1) : R)) =
          ((n + k - 2).choose i : R) *
            algebraMap ℚ R (((n + k - i - 2).factorial : ℚ) / ((n - 1 - i).factorial : ℚ)) := by
      rw [← map_natCast (algebraMap ℚ R) ((n - 2).choose (i - 1)),
        ← map_natCast (algebraMap ℚ R) ((n + k - 2).choose i),
        ← map_mul, ← map_mul, ← map_mul, hq_bin]
    have hzpow :
        (↑(hz1.unit⁻¹) : R) ^ (2 * k - 2) * (z1 * z1 ^ (2 * (k - 1) + (n - 1 - i))) =
          z1 ^ (n - i) := by
      rw [← pow_succ']
      exact unit_inv_pow_mul_pow hz1 (by omega)
    let B := Combinatorics.incompleteBellPoly (n - 1 - i) (k - 1)
      (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * Γderiv (s + 2))
    rw [← hward]
    calc
      _ = (-1 : R) ^ (k - 1) * ((↑(hG2.unit⁻¹) : R) ^ (k - 1) * Γderiv 2) *
            ((↑(hz1.unit⁻¹) : R) ^ (2 * k - 2) * (z1 * z1 ^ (2 * (k - 1) + (n - 1 - i)))) *
            ((algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
              (algebraMap ℚ R ((i : ℚ)⁻¹) * ((n - 2).choose (i - 1) : R))) * B) := by ring
      _ = _ := by rw [inv_unit_pow_mul_G2 (Γderiv 2) hG2 hk1, hzpow, hR_bin]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hink), mul_zero]
    symm
    by_cases hik : i ≤ n + k - 2
    · rw [Combinatorics.incompleteBellPoly_eq_zero_of_first_eq_zero (by simp) (by omega),
        mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]

/-- Evaluating `firstSumRGtI` (`counting.tex:1138-1140`). -/
theorem firstSum_r_gt_i_evalZero (Γderiv : ℕ → R) (z1 : R)
    (hz1 : IsUnit z1) (hG2 : IsUnit (Γderiv 2)) {n i : ℕ} (hn : 3 ≤ n) (hi : 2 ≤ i) :
    firstSumRGtI Γderiv z1 hz1 hG2 n i =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        z1 ^ (n - i) * (-1 : R) ^ (k - 1) * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
          (((n + k - 2).choose i : R) *
              ∑ r ∈ Finset.Icc 1 (n - i - k),
                ((n + k - i - 2).choose r : R) * Γderiv (r + 2) *
                  Combinatorics.incompleteBellPoly (n + k - i - r - 2) (k - 1)
                    (fun s ↦ if s ≤ 1 then 0 else Γderiv (s + 1)) +
            ((n + k - 2).choose (i - 1) : R) *
              ∑ r ∈ Finset.Icc 1 (n - i - k),
                ((n + k - i - 1).choose (r + 1) : R) * Γderiv (r + 2) *
                  Combinatorics.incompleteBellPoly (n + k - i - r - 2) (k - 1)
                    (fun s ↦ if s ≤ 1 then 0 else Γderiv (s + 1))) := by
  rw [firstSumRGtI_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk1, hkn⟩
  let SΓ : ℕ → R :=
    fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * (Γderiv (s + 2) * z1 ^ (s + 2))
  have hreindex :
      (∑ r ∈ Finset.Icc (i + 1) (n - k),
          algebraMap ℚ R ((r : ℚ)⁻¹) * ((n - 2).choose (r - 1) : R) *
            (((r + 1).choose i : R) * Γderiv (r - i + 2) * z1 ^ (r - i + 1)) *
            Combinatorics.incompleteBellPoly (n - 1 - r) (k - 1) SΓ) =
        ∑ r ∈ Finset.Icc 1 (n - i - k),
          algebraMap ℚ R (((r + i : ℕ) : ℚ)⁻¹) * ((n - 2).choose (r + i - 1) : R) *
            (((r + i + 1).choose i : R) * Γderiv (r + 2) * z1 ^ (r + 1)) *
            Combinatorics.incompleteBellPoly (n - 1 - (r + i)) (k - 1) SΓ := by
    refine Finset.sum_bij (fun r _ ↦ r - i) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨r + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [show r - i + i = r by omega]
  change _ = _
  rw [show (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) *
    (Γderiv (s + 2) * z1 ^ (s + 2))) = SΓ from rfl, hreindex, Finset.mul_sum]
  trans ∑ r ∈ Finset.Icc 1 (n - i - k),
      (z1 ^ (n - i) * (-1 : R) ^ (k - 1) * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
          (((n + k - 2).choose i : R) * ((n + k - i - 2).choose r : R) * Γderiv (r + 2) *
            Combinatorics.incompleteBellPoly (n + k - i - r - 2) (k - 1)
              (fun s ↦ if s ≤ 1 then 0 else Γderiv (s + 1))) +
        z1 ^ (n - i) * (-1 : R) ^ (k - 1) * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
          (((n + k - 2).choose (i - 1) : R) * ((n + k - i - 1).choose (r + 1) : R) *
            Γderiv (r + 2) * Combinatorics.incompleteBellPoly (n + k - i - r - 2) (k - 1)
              (fun s ↦ if s ≤ 1 then 0 else Γderiv (s + 1))))
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    dsimp only [SΓ]
    rw [bell_gamma_extract, propFactor_def]
    have hward := ward_gamma_shift Γderiv (n - 1 - (r + i)) (k - 1)
    rw [show n - 1 - (r + i) + (k - 1) = n + k - i - r - 2 by omega] at hward
    have hq_bin :
        (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
            (((r + i : ℕ) : ℚ)⁻¹ * (((n - 2).choose (r + i - 1) : ℚ) *
              ((r + i + 1).choose i : ℚ))) =
          (((n + k - 2).choose i : ℚ) * ((n + k - i - 2).choose r : ℚ) +
            ((n + k - 2).choose (i - 1) : ℚ) * ((n + k - i - 1).choose (r + 1) : ℚ)) *
            (((n + k - i - r - 2).factorial : ℚ) / ((n - 1 - (r + i)).factorial : ℚ)) := by
      have hpas : ((r + i + 1).choose i : ℚ) =
          ((r + i).choose (i - 1) : ℚ) + ((r + i).choose i : ℚ) := by
        have hnat : (r + i + 1).choose i = (r + i).choose (i - 1) + (r + i).choose i := by
          have h := Nat.choose_succ_succ (r + i) (i - 1)
          simp only [Nat.succ_eq_add_one] at h
          rwa [show (i - 1) + 1 = i by omega] at h
        exact_mod_cast hnat
      have h1 := choose_rat_eq (by omega : r + i - 1 ≤ n - 2)
      have h2 := choose_rat_eq (by omega : i ≤ r + i)
      have h3 := choose_rat_eq (by omega : i - 1 ≤ r + i)
      have h4 := choose_rat_eq (by omega : i ≤ n + k - 2)
      have h5 := choose_rat_eq (by omega : r ≤ n + k - i - 2)
      have h6 := choose_rat_eq (by omega : i - 1 ≤ n + k - 2)
      have h7 := choose_rat_eq (by omega : r + 1 ≤ n + k - i - 1)
      rw [show n - 2 - (r + i - 1) = n - 1 - (r + i) by omega] at h1
      rw [show r + i - i = r by omega] at h2
      rw [show r + i - (i - 1) = r + 1 by omega] at h3
      rw [show n + k - 2 - i = n + k - i - 2 by omega] at h4
      rw [show n + k - i - 2 - r = n + k - i - r - 2 by omega] at h5
      rw [show n + k - 2 - (i - 1) = n + k - i - 1 by omega] at h6
      rw [show n + k - i - 1 - (r + 1) = n + k - i - r - 2 by omega] at h7
      have hfac_ri : ((r + i).factorial : ℚ) =
          ((r + i : ℕ) : ℚ) * ((r + i - 1).factorial : ℚ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : r + i ≠ 0)).symm
      have hri0 : ((r + i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hf := factorial_rat_ne_zero
      rw [hpas, h1, h2, h3, h4, h5, h6, h7, hfac_ri]
      field_simp
      ring
    have hR_bin :
        algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
            (algebraMap ℚ R (((r + i : ℕ) : ℚ)⁻¹) *
              ((n - 2).choose (r + i - 1) : R) * ((r + i + 1).choose i : R)) =
          (((n + k - 2).choose i : R) * ((n + k - i - 2).choose r : R) +
            ((n + k - 2).choose (i - 1) : R) * ((n + k - i - 1).choose (r + 1) : R)) *
            algebraMap ℚ R
              (((n + k - i - r - 2).factorial : ℚ) / ((n - 1 - (r + i)).factorial : ℚ)) := by
      have hcast := congrArg (algebraMap ℚ R) hq_bin
      simp only [map_mul, map_add, map_natCast] at hcast
      linear_combination hcast
    have hzpow :
        (↑(hz1.unit⁻¹) : R) ^ (2 * k - 2) *
            (z1 ^ (r + 1) * z1 ^ (2 * (k - 1) + (n - 1 - (r + i)))) = z1 ^ (n - i) := by
      rw [← pow_add]
      exact unit_inv_pow_mul_pow hz1 (by omega)
    let B := Combinatorics.incompleteBellPoly (n - 1 - (r + i)) (k - 1)
      (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * Γderiv (s + 2))
    rw [← hward]
    calc
      _ = (-1 : R) ^ (k - 1) * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
            ((↑(hz1.unit⁻¹) : R) ^ (2 * k - 2) *
              (z1 ^ (r + 1) * z1 ^ (2 * (k - 1) + (n - 1 - (r + i))))) *
            ((algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
              (algebraMap ℚ R (((r + i : ℕ) : ℚ)⁻¹) * ((n - 2).choose (r + i - 1) : R) *
                ((r + i + 1).choose i : R))) * Γderiv (r + 2) * B) := by ring
      _ = _ := by rw [hzpow, hR_bin]; ring
  · rw [Finset.sum_add_distrib, mul_add]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Evaluating `evalZero (secondDerivSum Γderiv z1 hz1 hG2 n i)` (`counting.tex:1148`,
including $k = 1$ via `Ring.choose ((k : ℤ) - 2) 1 = (k : ℤ) - 2` and denominator
$(\Gamma^{(2)})^{k-2}$ for $2 \le k$). -/
theorem secondSum_evalZero (Γderiv : ℕ → R) (z1 : R) (hvac : Γderiv 1 = 0)
    (hz1 : IsUnit z1) (hG2 : IsUnit (Γderiv 2)) {n i : ℕ} (hn : 3 ≤ n) (hi : 2 ≤ i) :
    evalZero (secondDerivSum Γderiv z1 hz1 hG2 n i) =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        z1 ^ (n - i) * (-1 : R) ^ (k - 1) *
          (if k = 1 then Γderiv 2 else (↑(hG2.unit⁻¹) : R) ^ (k - 2)) *
          ((Ring.choose ((k : ℤ) - 2) 1 : ℤ) : R) *
          ((n + k - 3).choose (i - 1) : R) *
          Combinatorics.incompleteBellPoly (n + k - i - 2) (k - 1)
            (fun r ↦ if r ≤ 1 then 0 else Γderiv (r + 1)) := by
  rw [secondDerivSum_def, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk1, hkn⟩
  rw [map_mul, evalZero_C, map_sum]
  simp_rw [map_sum, map_mul, evalZero_C, pderiv_bell_z_evalZero z1 hi]
  rw [Finset.sum_eq_single 1]
  · by_cases hin : i ≤ n - 1
    · rw [Finset.sum_eq_single (i - 1)]
      · simp only [and_self, ↓reduceIte, mul_one, Nat.factorial_one, Nat.cast_one, one_mul,
          pow_one]
        rw [show n + k - 1 - 2 = n + k - 3 by omega,
          show n - (i - 1) - 2 = n - 1 - i by omega]
        have hbell_eval :
            evalZero (Combinatorics.incompleteBellPoly (n - 1 - i) (k - 1)
                (fun r ↦ algebraMap ℚ (MvPolynomial ℕ R) (((r + 1 : ℕ) : ℚ)⁻¹) *
                  tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) (r + 1))) =
              z1 ^ (2 * (k - 1) + (n - 1 - i)) *
                Combinatorics.incompleteBellPoly (n - 1 - i) (k - 1)
                  (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * Γderiv (s + 2)) := by
          rw [evalZero_apply, Combinatorics.map_incompleteBellPoly, ← bell_gamma_extract]
          refine Combinatorics.incompleteBellPoly_congr fun s _ _ ↦ ?_
          rw [← evalZero_apply, map_mul, RingHom.map_rat_algebraMap,
            tildeA_zPoly_evalZero Γderiv z1 hvac,
            ite_eq_left_iff.mpr (fun h ↦ absurd (show 2 ≤ s + 1 by omega) h),
            show s + 1 + 1 = s + 2 by omega]
        rw [hbell_eval, propFactor_def]
        have hward := ward_gamma_shift Γderiv (n - 1 - i) (k - 1)
        rw [show n - 1 - i + (k - 1) = n + k - i - 2 by omega] at hward
        have hq_bin :
            (((n + k - 3).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
                ((n - 2).choose (i - 1) : ℚ) =
              ((n + k - 3).choose (i - 1) : ℚ) *
                (((n + k - i - 2).factorial : ℚ) / ((n - 1 - i).factorial : ℚ)) := by
          have h1 := choose_rat_eq (by omega : i - 1 ≤ n - 2)
          have h2 := choose_rat_eq (by omega : i - 1 ≤ n + k - 3)
          rw [show n - 2 - (i - 1) = n - 1 - i by omega] at h1
          rw [show n + k - 3 - (i - 1) = n + k - i - 2 by omega] at h2
          have hf := factorial_rat_ne_zero
          rw [h1, h2]
          field_simp
        have hR_bin :
            algebraMap ℚ R (((n + k - 3).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
                ((n - 2).choose (i - 1) : R) =
              ((n + k - 3).choose (i - 1) : R) *
                algebraMap ℚ R
                  (((n + k - i - 2).factorial : ℚ) / ((n - 1 - i).factorial : ℚ)) := by
          rw [← map_natCast (algebraMap ℚ R) ((n - 2).choose (i - 1)),
            ← map_natCast (algebraMap ℚ R) ((n + k - 3).choose (i - 1)),
            ← map_mul, ← map_mul, hq_bin]
        have hzpow :
            (↑(hz1.unit⁻¹) : R) ^ (2 * k - 2) * (z1 * z1 ^ (2 * (k - 1) + (n - 1 - i))) =
              z1 ^ (n - i) := by
          rw [← pow_succ']
          exact unit_inv_pow_mul_pow hz1 (by omega)
        let B := Combinatorics.incompleteBellPoly (n - 1 - i) (k - 1)
          (fun s ↦ algebraMap ℚ R (((s + 1 : ℕ) : ℚ)⁻¹) * Γderiv (s + 2))
        rw [← hward]
        calc
          _ = (-1 : R) ^ (k - 1) * ((↑(hG2.unit⁻¹) : R) ^ (k - 1) * Γderiv 2) *
                ((↑(hz1.unit⁻¹) : R) ^ (2 * k - 2) * (z1 * z1 ^ (2 * (k - 1) + (n - 1 - i)))) *
                ((Ring.choose ((k : ℤ) - 2) 1 : ℤ) : R) *
                ((algebraMap ℚ R (((n + k - 3).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
                    ((n - 2).choose (i - 1) : R)) * B) := by ring
          _ = _ := by rw [inv_unit_pow_mul_G2 (Γderiv 2) hG2 hk1, hzpow, hR_bin]; ring
      · intro m _ hm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hm), mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · have h0 : ∀ m ∈ Finset.range (n - 1), ¬(1 = 1 ∧ m = i - 1) := fun m hm ↦ by
        rw [Finset.mem_range] at hm; omega
      rw [Finset.sum_eq_zero fun m hm ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (h0 m hm)), mul_zero], mul_zero]
      symm
      by_cases hk1 : k = 1
      · subst hk1
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
      · rw [Combinatorics.incompleteBellPoly_eq_zero_of_first_eq_zero (by simp) (by omega),
          mul_zero]
  · intro j _ hj1
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hj1), mul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

end FirstOrderCancellation

/-! ### 2. Recurrence Cancellation and Main Theorem (`counting.tex:1153-1181`) -/

section Cancellation

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Combining `firstSumREqI` and `evalZero (secondDerivSum ...)` (`counting.tex:1153-1154`,
repaired with `(k - 1)` instead of `k`, and exact $k = 1$ cancellation). -/
theorem combinedFirstAndSecond_evalZero (Γderiv : ℕ → R) (z1 : R) (hvac : Γderiv 1 = 0)
    (hz1 : IsUnit z1) (hG2 : IsUnit (Γderiv 2)) {n i : ℕ} (hn : 3 ≤ n) (hi : 2 ≤ i) :
    firstSumREqI Γderiv z1 hz1 hG2 n i +
        evalZero (secondDerivSum Γderiv z1 hz1 hG2 n i) =
      ∑ k ∈ Finset.Icc 1 (n - 3),
        z1 ^ (n - i) * (-1 : R) ^ k * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
          (((n + k - 1).choose i : R) +
            ((k - 1 : ℕ) : R) * ((n + k - 2).choose (i - 1) : R)) *
          Combinatorics.incompleteBellPoly (n + k - i - 1) k
            (fun r ↦ if r ≤ 1 then 0 else Γderiv (r + 1)) := by
  rw [firstSum_r_eq_i_evalZero Γderiv z1 hz1 hG2 hn hi,
    secondSum_evalZero Γderiv z1 hvac hz1 hG2 hn hi, ← Finset.sum_add_distrib]
  have hsplit : Finset.Icc 1 (n - 2) = insert 1 (Finset.Icc 2 (n - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hk1_zero :
      z1 ^ (n - i) * (-1 : R) ^ (1 - 1) *
          (if (1 : ℕ) = 1 then Γderiv 2 else (↑(hG2.unit⁻¹) : R) ^ (1 - 2)) *
          ((n + 1 - 2).choose i : R) *
          Combinatorics.incompleteBellPoly (n + 1 - i - 2) (1 - 1)
            (fun r ↦ if r ≤ 1 then 0 else Γderiv (r + 1)) +
        z1 ^ (n - i) * (-1 : R) ^ (1 - 1) *
          (if (1 : ℕ) = 1 then Γderiv 2 else (↑(hG2.unit⁻¹) : R) ^ (1 - 2)) *
          ((Ring.choose (((1 : ℕ) : ℤ) - 2) 1 : ℤ) : R) *
          ((n + 1 - 3).choose (i - 1) : R) *
          Combinatorics.incompleteBellPoly (n + 1 - i - 2) (1 - 1)
            (fun r ↦ if r ≤ 1 then 0 else Γderiv (r + 1)) = 0 := by
    simp only [Nat.sub_self, pow_zero, mul_one, ↓reduceIte, Nat.cast_one, Ring.choose_one_right,
      Int.cast_sub, Int.cast_one, Int.cast_ofNat]
    rcases lt_trichotomy i (n - 1) with hilt | hieq | higt
    · rw [show n + 1 - i - 2 = (n - i - 2) + 1 by omega,
        Combinatorics.incompleteBellPoly_succ_zero, mul_zero, mul_zero, add_zero]
    · subst hieq
      rw [show n + 1 - 2 = n - 1 by omega, show n + 1 - 3 = n - 2 by omega,
        show n - 1 - 1 = n - 2 by omega, Nat.choose_self, Nat.choose_self, Nat.cast_one]
      ring
    · rw [show n + 1 - 2 = n - 1 by omega, show n + 1 - 3 = n - 2 by omega,
        Nat.choose_eq_zero_of_lt higt, Nat.choose_eq_zero_of_lt (by omega : n - 2 < i - 1),
        Nat.cast_zero]
      ring
  rw [hk1_zero, zero_add]
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Ring.choose_one_right, Int.cast_sub,
      Int.cast_natCast, Int.cast_ofNat,
      show k - 1 - 1 = k - 2 by omega, show n + (k - 1) - 1 = n + k - 2 by omega,
      show n + (k - 1) - 2 = n + k - 3 by omega,
      show n + (k - 1) - i - 1 = n + k - i - 2 by omega]
    have hk2 : (k : R) - 2 = ((k - 2 : ℕ) : R) := by rw [Nat.cast_sub hk.1]; norm_num
    rw [hk2]
    ring

/-- Expansion of `combinedFirstAndSecond_evalZero` via the two Bell polynomial recurrences
`incompleteBellPoly_succ_succ_Icc` and `nsmul_incompleteBellPoly_eq_sum_choose`
(`counting.tex:1153-1168`). -/
theorem combinedFirstAndSecond_eq_bellRecurrence (Γderiv : ℕ → R) (z1 : R)
    (hG2 : IsUnit (Γderiv 2)) (n i : ℕ) (hi : 2 ≤ i) :
    (∑ k ∈ Finset.Icc 1 (n - 3),
        z1 ^ (n - i) * (-1 : R) ^ k * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
          (((n + k - 1).choose i : R) +
            ((k - 1 : ℕ) : R) * ((n + k - 2).choose (i - 1) : R)) *
          Combinatorics.incompleteBellPoly (n + k - i - 1) k
            (fun r ↦ if r ≤ 1 then 0 else Γderiv (r + 1))) =
      ∑ k ∈ Finset.Icc 1 (n - 3),
        z1 ^ (n - i) * (-1 : R) ^ k * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
          (((n + k - 2).choose i : R) *
              ∑ r ∈ Finset.Icc 1 (n - i - 1),
                ((n + k - i - 2).choose r : R) * Γderiv (r + 2) *
                  Combinatorics.incompleteBellPoly (n + k - i - r - 2) (k - 1)
                    (fun s ↦ if s ≤ 1 then 0 else Γderiv (s + 1)) +
            ((n + k - 2).choose (i - 1) : R) *
              ∑ r ∈ Finset.Icc 1 (n - i - 1),
                ((n + k - i - 1).choose (r + 1) : R) * Γderiv (r + 2) *
                  Combinatorics.incompleteBellPoly (n + k - i - r - 2) (k - 1)
                    (fun s ↦ if s ≤ 1 then 0 else Γderiv (s + 1))) := by
  let xΓ : ℕ → R := fun r ↦ if r ≤ 1 then 0 else Γderiv (r + 1)
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk1, hkn⟩
  have hn3 : 3 ≤ n := by omega
  by_cases hin : i ≤ n - 1
  · have hpas : ((n + k - 1).choose i : R) =
        ((n + k - 2).choose (i - 1) : R) + ((n + k - 2).choose i : R) := by
      have hnat : (n + k - 1).choose i =
          (n + k - 2).choose (i - 1) + (n + k - 2).choose i := by
        rw [show n + k - 1 = (n + k - 2) + 1 by omega]
        have h := Nat.choose_succ_succ (n + k - 2) (i - 1)
        simp only [Nat.succ_eq_add_one] at h
        rwa [show (i - 1) + 1 = i by omega] at h
      exact (congrArg (Nat.cast : ℕ → R) hnat).trans (Nat.cast_add _ _)
    have hrec1 :
        Combinatorics.incompleteBellPoly (n + k - i - 1) k xΓ =
          ∑ r ∈ Finset.Icc 1 (n - i - 1),
            ((n + k - i - 2).choose r : R) * Γderiv (r + 2) *
              Combinatorics.incompleteBellPoly (n + k - i - r - 2) (k - 1) xΓ := by
      have hbase := Combinatorics.incompleteBellPoly_succ_succ_Icc
        (by omega : k - 1 ≤ n + k - i - 2) xΓ
      rw [show n + k - i - 2 + 1 = n + k - i - 1 by omega,
        show k - 1 + 1 = k by omega, show n + k - i - 2 - (k - 1) = n - i - 1 by omega] at hbase
      rw [hbase]
      have hsplit : Finset.Icc 0 (n - i - 1) = insert 0 (Finset.Icc 1 (n - i - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : ((n + k - i - 2).choose 0 : R) * xΓ (0 + 1) *
          Combinatorics.incompleteBellPoly (n + k - i - 2 - 0) (k - 1) xΓ = 0 := by simp [xΓ]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      simp only [xΓ, show ¬ r + 1 ≤ 1 by omega, ↓reduceIte, show r + 1 + 1 = r + 2 by omega,
        show n + k - i - 2 - r = n + k - i - r - 2 by omega]
    have hk_eq : ((k - 1 : ℕ) : R) + 1 = (k : R) := by
      rw [Nat.cast_sub hk1, Nat.cast_one]; ring
    have hrec2 :
        (k : R) * Combinatorics.incompleteBellPoly (n + k - i - 1) k xΓ =
          ∑ r ∈ Finset.Icc 1 (n - i - 1),
            ((n + k - i - 1).choose (r + 1) : R) * Γderiv (r + 2) *
              Combinatorics.incompleteBellPoly (n + k - i - r - 2) (k - 1) xΓ := by
      have hbase :=
        Combinatorics.nsmul_incompleteBellPoly_eq_sum_choose (n + k - i - 1) (k - 1) xΓ
      rw [show k - 1 + 1 = k by omega, hk_eq,
        show n + k - i - 1 - (k - 1) = n - i by omega] at hbase
      rw [hbase]
      have hsplit : Finset.Icc 1 (n - i) = insert 1 (Finset.Icc 2 (n - i)) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h1 : ((n + k - i - 1).choose 1 : R) * xΓ 1 *
          Combinatorics.incompleteBellPoly (n + k - i - 1 - 1) (k - 1) xΓ = 0 := by simp [xΓ]
      rw [h1, zero_add]
      refine Finset.sum_bij (fun l _ ↦ l - 1) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
      · intro l₁ hl₁ l₂ hl₂ h; rw [Finset.mem_Icc] at hl₁ hl₂; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro l hl
        rw [Finset.mem_Icc] at hl
        simp only [xΓ, show ¬ l ≤ 1 by omega, ↓reduceIte, show l - 1 + 1 = l by omega,
          show l + 1 = (l - 1) + 2 by omega,
          show n + k - i - 1 - l = n + k - i - (l - 1) - 2 by omega]
    have hcoeff :
        (((n + k - 1).choose i : R) + ((k - 1 : ℕ) : R) * ((n + k - 2).choose (i - 1) : R)) *
            Combinatorics.incompleteBellPoly (n + k - i - 1) k xΓ =
          ((n + k - 2).choose i : R) * Combinatorics.incompleteBellPoly (n + k - i - 1) k xΓ +
            ((n + k - 2).choose (i - 1) : R) *
              ((k : R) * Combinatorics.incompleteBellPoly (n + k - i - 1) k xΓ) := by
      rw [hpas, ← hk_eq]; ring
    rw [mul_assoc _ _ (Combinatorics.incompleteBellPoly (n + k - i - 1) k xΓ), hcoeff,
      hrec2, hrec1]
  · rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt (by omega), show n - i - 1 = 0 by omega]
    simp

private lemma sum_Icc_widen_bell {xΓ : ℕ → R} (hx1 : xΓ 1 = 0) {a b m k : ℕ} (hab : a ≤ b)
    (hlt : ∀ r, a < r → r ≤ b → m - r < 2 * (k - 1)) (f : ℕ → R) :
    (∑ r ∈ Finset.Icc 1 a, f r * Combinatorics.incompleteBellPoly (m - r) (k - 1) xΓ) =
      ∑ r ∈ Finset.Icc 1 b, f r * Combinatorics.incompleteBellPoly (m - r) (k - 1) xΓ := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hab) fun r hr hnot ↦ ?_
  rw [Finset.mem_Icc] at hr hnot
  rw [Combinatorics.incompleteBellPoly_eq_zero_of_first_eq_zero hx1 (hlt r (by omega) hr.2),
    mul_zero]

/-- Identical cancellation between the recurrence-expanded lower-order sum
(`counting.tex:1166-1168`) and the $r > i$ sum (`counting.tex:1138-1140`). -/
theorem bellRecurrence_cancellation (Γderiv : ℕ → R) (z1 : R)
    (hG2 : IsUnit (Γderiv 2)) {n i : ℕ} (hn : 3 ≤ n) (hi : 2 ≤ i) :
    (∑ k ∈ Finset.Icc 1 (n - 3),
        z1 ^ (n - i) * (-1 : R) ^ k * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
          (((n + k - 2).choose i : R) *
              ∑ r ∈ Finset.Icc 1 (n - i - 1),
                ((n + k - i - 2).choose r : R) * Γderiv (r + 2) *
                  Combinatorics.incompleteBellPoly (n + k - i - r - 2) (k - 1)
                    (fun s ↦ if s ≤ 1 then 0 else Γderiv (s + 1)) +
            ((n + k - 2).choose (i - 1) : R) *
              ∑ r ∈ Finset.Icc 1 (n - i - 1),
                ((n + k - i - 1).choose (r + 1) : R) * Γderiv (r + 2) *
                  Combinatorics.incompleteBellPoly (n + k - i - r - 2) (k - 1)
                    (fun s ↦ if s ≤ 1 then 0 else Γderiv (s + 1)))) +
      (∑ k ∈ Finset.Icc 1 (n - 2),
        z1 ^ (n - i) * (-1 : R) ^ (k - 1) * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
          (((n + k - 2).choose i : R) *
              ∑ r ∈ Finset.Icc 1 (n - i - k),
                ((n + k - i - 2).choose r : R) * Γderiv (r + 2) *
                  Combinatorics.incompleteBellPoly (n + k - i - r - 2) (k - 1)
                    (fun s ↦ if s ≤ 1 then 0 else Γderiv (s + 1)) +
            ((n + k - 2).choose (i - 1) : R) *
              ∑ r ∈ Finset.Icc 1 (n - i - k),
                ((n + k - i - 1).choose (r + 1) : R) * Γderiv (r + 2) *
                  Combinatorics.incompleteBellPoly (n + k - i - r - 2) (k - 1)
                    (fun s ↦ if s ≤ 1 then 0 else Γderiv (s + 1)))) = 0 := by
  let xΓ : ℕ → R := fun s ↦ if s ≤ 1 then 0 else Γderiv (s + 1)
  have hx1 : xΓ 1 = 0 := by simp [xΓ]
  have hsplit : Finset.Icc 1 (n - 2) = insert (n - 2) (Finset.Icc 1 (n - 3)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), show n - i - (n - 2) = 0 by omega]
  simp only [show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, mul_zero, add_zero, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk1, hkn⟩
  have hw1 := sum_Icc_widen_bell hx1 (a := n - i - k) (b := n - i - 1) (m := n + k - i - 2)
    (k := k) (by omega) (fun r hr1 hr2 ↦ by omega)
    (fun r ↦ ((n + k - i - 2).choose r : R) * Γderiv (r + 2))
  have hw2 := sum_Icc_widen_bell hx1 (a := n - i - k) (b := n - i - 1) (m := n + k - i - 2)
    (k := k) (by omega) (fun r hr1 hr2 ↦ by omega)
    (fun r ↦ ((n + k - i - 1).choose (r + 1) : R) * Γderiv (r + 2))
  simp_rw [show ∀ r, n + k - i - r - 2 = n + k - i - 2 - r by intro r; omega]
  dsimp only [xΓ] at hw1 hw2
  rw [hw1, hw2]
  have hpow : (-1 : R) ^ k = -((-1 : R) ^ (k - 1)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  ring

/-- **Main theorem of Section 4.1 (`counting.tex:1174`)**:
for all $n \ge 3$ and all $i \ge 2$, the first-order derivative of the $n$-point amputated
connected amplitude with respect to the non-tensor variable $z_i$, evaluated at
$z_2 = z_3 = \dots = 0$, vanishes identically. -/
theorem pderiv_amputatedAmplitude_evalZero (Γderiv : ℕ → R) (z1 : R)
    (hvac : Γderiv 1 = 0) (hz1 : IsUnit z1) (hG2 : IsUnit (Γderiv 2))
    {n i : ℕ} (hn : 3 ≤ n) (hi : 2 ≤ i) :
    MvPolynomial.eval (fun _ ↦ (0 : R))
        (MvPolynomial.pderiv i (amputatedAmplitude (MvPolynomial.C ∘ Γderiv) (zPoly z1)
          (hz1.map MvPolynomial.C) (hG2.map MvPolynomial.C) n)) = 0 := by
  change evalZero (MvPolynomial.pderiv i (amputatedAmplitude (MvPolynomial.C ∘ Γderiv) (zPoly z1)
    (hz1Poly hz1) (hG2Poly hG2) n)) = 0
  rw [pderiv_amputatedAmplitude_eq_firstDerivSum_add_secondDerivSum Γderiv z1 hz1 hG2 n i,
    map_add, evalZero_firstDerivSum_eq Γderiv z1 hvac hz1 hG2 hn hi]
  calc
    firstSumREqI Γderiv z1 hz1 hG2 n i + firstSumRGtI Γderiv z1 hz1 hG2 n i +
        evalZero (secondDerivSum Γderiv z1 hz1 hG2 n i)
      = (firstSumREqI Γderiv z1 hz1 hG2 n i +
          evalZero (secondDerivSum Γderiv z1 hz1 hG2 n i)) +
          firstSumRGtI Γderiv z1 hz1 hG2 n i := by ring
    _ = _ := by
          rw [combinedFirstAndSecond_evalZero Γderiv z1 hvac hz1 hG2 hn hi,
            combinedFirstAndSecond_eq_bellRecurrence Γderiv z1 hG2 n i hi,
            firstSum_r_gt_i_evalZero Γderiv z1 hz1 hG2 hn hi,
            bellRecurrence_cancellation Γderiv z1 hG2 hn hi]

/-- Second partial derivative identity for $B_{m, k}(z_2, z_3, \dots)$
(`counting.tex:1179`): for $i, j \ge 2$ and $k \ge 2$,
$\partial_{z_j} \partial_{z_i} B_{m, k}(z_2, z_3, \dots) =
  \binom{m}{i - 1} \binom{m - (i - 1)}{j - 1} B_{m + 2 - i - j, k - 2}(z_2, z_3, \dots)$. -/
theorem pderiv_pderiv_incompleteBellPoly_zPoly (z1 : R) {i j m k : ℕ}
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    MvPolynomial.pderiv j (MvPolynomial.pderiv i
        (Combinatorics.incompleteBellPoly m k (fun r ↦ zPoly z1 (r + 1)))) =
      ((m.choose (i - 1) : MvPolynomial ℕ R) *
          ((m - (i - 1)).choose (j - 1) : MvPolynomial ℕ R)) *
        Combinatorics.incompleteBellPoly (m + 2 - i - j) (k - 2)
          (fun r ↦ zPoly z1 (r + 1)) := by
  rw [pderiv_incompleteBellPoly_zPoly z1 hi,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ← MvPolynomial.C_eq_natCast, MvPolynomial.pderiv_C_mul,
    pderiv_incompleteBellPoly_zPoly z1 hj,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    MvPolynomial.C_eq_natCast, show k - 1 - 1 = k - 2 by omega, ← mul_assoc]
  by_cases hij : i + j - 2 ≤ m
  · rw [show m - (i - 1) - (j - 1) = m + 2 - i - j by omega]
  · have hzero : (m.choose (i - 1) : MvPolynomial ℕ R) *
        ((m - (i - 1)).choose (j - 1) : MvPolynomial ℕ R) = 0 := by
      by_cases hm1 : m < i - 1
      · rw [Nat.choose_eq_zero_of_lt hm1, Nat.cast_zero, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega : m - (i - 1) < j - 1), Nat.cast_zero, mul_zero]
    rw [hzero, zero_mul, zero_mul]

end Cancellation

/-! ### 3. Non-Vacuity & Low-Point Witnesses -/

section Witness

/-- Concrete rational witness verifying:
1. `covariantTensorSum` at $n = 4$ ($-19/2$) and $n = 5$ ($185/4$), agreeing with
   `covariantTensorSum_eq_sum_wardPoly`,
2. `amputatedAmplitude_of_linear` at $n = 4$ ($-152$) and $n = 5$ ($1480$),
3. nontriviality of `pderiv_tildeA_evalZero` at $r = 2, i = 2$ ($4 \ne 0$), and
4. `pderiv_amputatedAmplitude_evalZero` at $(n, i) = (4, 2), (5, 2), (5, 3)$. -/
theorem exists_covarianceLinear_witness :
    ∃ (Γderiv z : ℕ → ℚ) (z1 : ℚ) (hz1 : IsUnit (z 1)) (hz1' : IsUnit z1)
        (hG2 : IsUnit (Γderiv 2)),
      covariantTensorSum Γderiv hG2 4 = -(19 : ℚ) / 2 ∧
      covariantTensorSum Γderiv hG2 5 = (185 : ℚ) / 4 ∧
      amputatedAmplitude Γderiv z hz1 hG2 4 = -(152 : ℚ) ∧
      amputatedAmplitude Γderiv z hz1 hG2 5 = 1480 ∧
      evalZero (MvPolynomial.pderiv 2
        (tildeA (MvPolynomial.C ∘ Γderiv) (zPoly z1) 2)) = 4 ∧
      MvPolynomial.eval (fun _ ↦ (0 : ℚ)) (MvPolynomial.pderiv 2
        (amputatedAmplitude (MvPolynomial.C ∘ Γderiv) (zPoly z1)
          (hz1'.map MvPolynomial.C) (hG2.map MvPolynomial.C) 4)) = 0 ∧
      MvPolynomial.eval (fun _ ↦ (0 : ℚ)) (MvPolynomial.pderiv 2
        (amputatedAmplitude (MvPolynomial.C ∘ Γderiv) (zPoly z1)
          (hz1'.map MvPolynomial.C) (hG2.map MvPolynomial.C) 5)) = 0 ∧
      MvPolynomial.eval (fun _ ↦ (0 : ℚ)) (MvPolynomial.pderiv 3
        (amputatedAmplitude (MvPolynomial.C ∘ Γderiv) (zPoly z1)
          (hz1'.map MvPolynomial.C) (hG2.map MvPolynomial.C) 5)) = 0 := by
  let Γderiv : ℕ → ℚ := fun k ↦ if k = 1 then 0 else (k : ℚ)
  let z1 : ℚ := 2
  let z : ℕ → ℚ := fun m ↦ if m = 1 then z1 else 0
  have hz1 : IsUnit (z 1) := by norm_num [z, z1]
  have hz1' : IsUnit z1 := by norm_num [z1]
  have hG2 : IsUnit (Γderiv 2) := by norm_num [Γderiv]
  have hvac : Γderiv 1 = 0 := by simp [Γderiv]
  have hz_lin : ∀ m, 2 ≤ m → z m = 0 := fun m hm ↦ by simp [z, show m ≠ 1 by omega]
  have hinv2 : (↑(hG2.unit⁻¹) : ℚ) = 1 / 2 := by
    have hmul : (↑(hG2.unit⁻¹) : ℚ) * 2 = 1 := hG2.unit.inv_val
    linarith
  have h4 : covariantTensorSum Γderiv hG2 4 = -(19 : ℚ) / 2 := by
    rw [covariantTensorSum_eq_sum_wardPoly, show Finset.Icc 1 (4 - 2) = {1, 2} by decide,
      Finset.sum_pair (by decide), show (4 - 2 : ℕ) = 2 by decide,
      Combinatorics.wardPoly_two_one, Combinatorics.wardPoly_two_two, hinv2]
    norm_num [Γderiv]
  have h5 : covariantTensorSum Γderiv hG2 5 = (185 : ℚ) / 4 := by
    rw [covariantTensorSum_eq_sum_wardPoly, show Finset.Icc 1 (5 - 2) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show (5 - 2 : ℕ) = 3 by decide,
      Combinatorics.wardPoly_three_one, Combinatorics.wardPoly_three_two,
      Combinatorics.wardPoly_three_three, hinv2]
    norm_num [Γderiv]
  refine ⟨Γderiv, z, z1, hz1, hz1', hG2, h4, h5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [amputatedAmplitude_of_linear Γderiv z hvac hz_lin hz1 hG2 4, h4]
    norm_num [z, z1]
  · rw [amputatedAmplitude_of_linear Γderiv z hvac hz_lin hz1 hG2 5, h5]
    norm_num [z, z1]
  · rw [pderiv_tildeA_evalZero Γderiv z1 hvac (by decide : 2 ≤ 2) 2]
    norm_num [Γderiv, z1]
  · exact pderiv_amputatedAmplitude_evalZero Γderiv z1 hvac hz1' hG2 (by decide) (by decide)
  · exact pderiv_amputatedAmplitude_evalZero Γderiv z1 hvac hz1' hG2 (by decide) (by decide)
  · exact pderiv_amputatedAmplitude_evalZero Γderiv z1 hvac hz1' hG2 (by decide) (by decide)

end Witness

end Papers.arxiv_2510_24866
