module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.CountingContain

import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Largest Eigenvalue of the Wreath Matrix
and `(4, 3)` Erratum

This module proves the Perron–Frobenius row-sum eigenvalue theorem for nonnegative symmetric
matrices, computes the row sums and largest eigenvalue of `M(n, k)`
(`\label{le:lambda1}` in both the divisible and repaired non-divisible ranges, plus
complementation versions for `k > n / 2`), and verifies the explicit `(4, 3)` counterexample to
the unrestricted `k ∤ n` formulas, re-exporting `CountingContain`.

## Main declarations

* `eigenvalues₀_zero_eq_of_nonneg_rowSum`: largest eigenvalue equals constant row sum for
  symmetric nonnegative matrices.
* `wreathMatrix_rowSum_const`, `wreathMatrix_rowSum_of_dvd`, `wreathMatrix_rowSum_of_not_dvd`:
  constant row sums of `wreathMatrix n k`.
* `wreathMatrix_eigenvalues₀_zero_of_dvd`, `wreathMatrix_eigenvalues₀_zero_of_not_dvd`:
  `\label{le:lambda1}` for `k ∣ n` and `1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n`.
* `wreathMatrix_rowSum_compl_eq`, `wreathMatrix_eigenvalues₀_zero_compl_eq`,
  `wreathMatrix_eigenvalues₀_zero_of_half_lt_of_dvd_sub`,
  `wreathMatrix_eigenvalues₀_zero_of_half_lt_of_not_dvd_sub`: complementation duality.
* `lambda1_literal_counterexample_four_three`: explicit `(4, 3)` counterexample.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 2
(lines 213–240).

## Formalization Notes

At `(n, k) = (4, 3)` (`1 ≤ k ≤ n`, `¬ k ∣ n`, `k > n / 2`), the literal `k ∤ n` formulas in
`main.tex:221-225` give stabilizer size `8` and largest eigenvalue `12`, whereas the true
values are `24` and `4` (`lambda1_literal_counterexample_four_three`). The repaired `k ∤ n`
theorems hold under `1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n`, and `k > n / 2` is handled by
complementation duality (`wreathMatrix_eigenvalues₀_zero_compl_eq`).
-/

public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2501_07269

/-- **Remark `re:max evalue`** (`main.tex:213-215`): if a symmetric nonnegative real matrix `M` on
a nonempty finite type has constant row sum `R`, its largest eigenvalue `eigenvalues₀ ⟨0, _⟩`
equals `R`. -/
theorem eigenvalues₀_zero_eq_of_nonneg_rowSum {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (hnn : ∀ i j, 0 ≤ M i j) {R : ℝ}
    (hrow : ∀ i, ∑ j : V, M i j = R) :
    hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = R := by
  have hlow : R ≤ hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    let ones : V → ℝ := fun _ ↦ 1
    have hray := SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero hM ones
    have hone_dot : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by simp [dotProduct, ones]
    have hM_dot : ones ⬝ᵥ (M *ᵥ ones) = (Fintype.card V : ℝ) * R := by
      simp [dotProduct, Matrix.mulVec, ones, hrow]
    rw [hone_dot, hM_dot, mul_comm (hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)] at hray
    exact le_of_mul_le_mul_left hray (Nat.cast_pos.mpr Fintype.card_pos)
  have hupp : hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ R := by
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let k0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    let b := hM.isHermitian.eigenvectorBasis (e k0)
    let u : V → ℝ := b.ofLp
    have heig : M *ᵥ u = hM.isHermitian.eigenvalues₀ k0 • u := by
      have h := hM.isHermitian.mulVec_eigenvectorBasis (e k0)
      rwa [hM.isHermitian.eigenvalues_apply_equivOfCardEq] at h
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : V ↦ |u i|)
    have hle_u : ∀ j : V, |u j| ≤ |u i₀| := fun j ↦ by
      rw [← hi₀]
      exact Finset.le_sup' (fun i : V ↦ |u i|) (Finset.mem_univ j)
    have hpos_u : 0 < |u i₀| := by
      rw [abs_pos]
      intro hu0
      have hall : ∀ j : V, u j = 0 := fun j ↦ abs_eq_zero.mp (le_antisymm
        (by simpa [hu0] using hle_u j) (abs_nonneg _))
      have hb0 : b = 0 := PiLp.ext hall
      have hnorm := hM.isHermitian.eigenvectorBasis.norm_eq_one (e k0)
      change ‖b‖ = 1 at hnorm
      rw [hb0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hrow_i₀ : |hM.isHermitian.eigenvalues₀ k0| * |u i₀| ≤ R * |u i₀| := by
      have hev := congrFun heig i₀
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hev
      calc
        |hM.isHermitian.eigenvalues₀ k0| * |u i₀|
            = |hM.isHermitian.eigenvalues₀ k0 * u i₀| := (abs_mul _ _).symm
        _ = |∑ j : V, M i₀ j * u j| := by rw [← hev]
        _ ≤ ∑ j : V, |M i₀ j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : V, M i₀ j * |u j| := Finset.sum_congr rfl fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (hnn i₀ j)]
        _ ≤ ∑ j : V, M i₀ j * |u i₀| := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hle_u j) (hnn i₀ j)
        _ = R * |u i₀| := by rw [← Finset.sum_mul, hrow i₀]
    exact (le_abs_self _).trans (le_of_mul_le_mul_right hrow_i₀ hpos_u)
  exact le_antisymm hupp hlow

/-- Every row of `wreathMatrix n k` has the same sum as the row of `wreathId n k`. -/
theorem wreathMatrix_rowSum_const (n k : ℕ) [NeZero n] (ℱ : Wreath n k) :
    ∑ ℱ' : Wreath n k, wreathMatrix n k ℱ ℱ' =
      ∑ ℱ' : Wreath n k, wreathMatrix n k (wreathId n k) ℱ' := by
  let _ := wreath_mulAction_isPretransitive n k
  obtain ⟨π, hπ⟩ := MulAction.exists_smul_eq (Equiv.Perm (ZMod n)) (wreathId n k) ℱ
  rw [← hπ]
  refine Equiv.sum_comp (MulAction.toPerm π)
    (fun ℱ' ↦ wreathMatrix n k (π • wreathId n k) ℱ') |>.symm.trans ?_
  refine Finset.sum_congr rfl fun ℱ' _ ↦ ?_
  exact wreathMatrix_smul π (wreathId n k) ℱ'

private lemma sum_wreathMatrix_row_eq_sum_card (n k : ℕ) [NeZero n] (_hkn : k ≤ n)
    (ℱ : Wreath n k) :
    ∑ ℱ' : Wreath n k, wreathMatrix n k ℱ ℱ' =
      ∑ T ∈ ℱ.val, (#(Finset.univ.filter fun ℱ' : Wreath n k ↦ T ∈ ℱ'.val) : ℝ) := by
  simp only [wreathMatrix_apply]
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  congr 1
  have h1 : ∀ ℱ' : Wreath n k,
      #(ℱ.val ∩ ℱ'.val) = ∑ T ∈ ℱ.val, if T ∈ ℱ'.val then 1 else 0 := fun ℱ' ↦ by
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_comm]
  calc
    ∑ ℱ' : Wreath n k, #(ℱ.val ∩ ℱ'.val)
        = ∑ ℱ' : Wreath n k, ∑ T ∈ ℱ.val, if T ∈ ℱ'.val then 1 else 0 :=
          Finset.sum_congr rfl fun ℱ' _ ↦ h1 ℱ'
    _ = ∑ T ∈ ℱ.val, ∑ ℱ' : Wreath n k, if T ∈ ℱ'.val then 1 else 0 := Finset.sum_comm
    _ = ∑ T ∈ ℱ.val, #(Finset.univ.filter fun ℱ' : Wreath n k ↦ T ∈ ℱ'.val) := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]

/-- Row sum of `wreathMatrix n k` when `1 ≤ k ≤ n` and `k ∣ n` (`main.tex:237`):
`n^2 (n - k)! / (k^2 (k!)^{n/k - 1} (n/k)!)`. -/
theorem wreathMatrix_rowSum_of_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n) (hdvd : k ∣ n)
    (ℱ : Wreath n k) :
    ∑ ℱ' : Wreath n k, wreathMatrix n k ℱ ℱ' =
      ((n : ℝ) ^ 2 * ((n - k).factorial : ℝ)) /
        ((k : ℝ) ^ 2 * (k.factorial : ℝ) ^ (n / k - 1) * ((n / k).factorial : ℝ)) := by
  rw [sum_wreathMatrix_row_eq_sum_card n k hkn ℱ]
  have hm1 : 1 ≤ n / k := div_pos_of_dvd hdvd
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hm_cast : ((n / k : ℕ) : ℝ) = (n : ℝ) / k := by
    rw [eq_div_iff hk_pos.ne']
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hfac_m : ((n / k).factorial : ℝ) = ((n / k : ℕ) : ℝ) * ((n / k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n / k ≠ 0)).symm
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmf_ne : ((n / k - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm : ∀ T ∈ ℱ.val,
      (#(Finset.univ.filter fun ℱ' : Wreath n k ↦ T ∈ ℱ'.val) : ℝ) =
        ((n - k).factorial : ℝ) /
          ((k.factorial : ℝ) ^ (n / k - 1) * ((n / k - 1).factorial : ℝ)) := by
    intro T hT
    let Ts : Johnson.Slice (ZMod n) k := ⟨T, card_mem_wreath_val hkn hT⟩
    have hmul : (#(Finset.univ.filter fun ℱ' : Wreath n k ↦ Ts.1 ∈ ℱ'.val) : ℝ) *
        ((k.factorial : ℝ) ^ (n / k - 1) * ((n / k - 1).factorial : ℝ)) =
        ((n - k).factorial : ℝ) := by
      exact_mod_cast card_wreath_containing_mul_of_dvd' hk1 hkn hdvd Ts
    change (#(Finset.univ.filter fun ℱ' : Wreath n k ↦ Ts.1 ∈ ℱ'.val) : ℝ) = _
    exact (eq_div_iff (mul_ne_zero (pow_ne_zero _ hkf_ne) hmf_ne)).mpr hmul
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_wreath_val hk1 hkn ℱ, Nat.gcd_eq_right hdvd, hm_cast, hfac_m, hm_cast]
  have hden_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  field_simp

/-- Row sum of `wreathMatrix n k` when `1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n` (`main.tex:231`):
`n (n - k)! k! / (2 g (g!)^{n/g})`. -/
theorem wreathMatrix_rowSum_of_not_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hndvd : ¬ k ∣ n) (ℱ : Wreath n k) :
    ∑ ℱ' : Wreath n k, wreathMatrix n k ℱ ℱ' =
      ((n : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ)) /
        (2 * (Nat.gcd n k : ℝ) * ((Nat.gcd n k).factorial : ℝ) ^ (n / Nat.gcd n k)) := by
  have hkn : k ≤ n := by omega
  rw [sum_wreathMatrix_row_eq_sum_card n k hkn ℱ]
  have hg : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
  have hg_pos : (0 : ℝ) < Nat.gcd n k := Nat.cast_pos.mpr (dvd_pos_of_neZero hg)
  have hm_cast : ((n / Nat.gcd n k : ℕ) : ℝ) = (n : ℝ) / (Nat.gcd n k : ℝ) := by
    rw [eq_div_iff hg_pos.ne']
    exact_mod_cast Nat.div_mul_cancel hg
  have hgf_ne : ((Nat.gcd n k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm : ∀ T ∈ ℱ.val,
      (#(Finset.univ.filter fun ℱ' : Wreath n k ↦ T ∈ ℱ'.val) : ℝ) =
        ((n - k).factorial : ℝ) * (k.factorial : ℝ) /
          (2 * ((Nat.gcd n k).factorial : ℝ) ^ (n / Nat.gcd n k)) := by
    intro T hT
    let Ts : Johnson.Slice (ZMod n) k := ⟨T, card_mem_wreath_val hkn hT⟩
    have hmul : (#(Finset.univ.filter fun ℱ' : Wreath n k ↦ Ts.1 ∈ ℱ'.val) : ℝ) *
        (2 * ((Nat.gcd n k).factorial : ℝ) ^ (n / Nat.gcd n k)) =
        ((n - k).factorial : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast card_wreath_containing_mul_of_not_dvd hk1 h2k hndvd Ts
    change (#(Finset.univ.filter fun ℱ' : Wreath n k ↦ Ts.1 ∈ ℱ'.val) : ℝ) = _
    exact (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hgf_ne))).mpr hmul
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_wreath_val hk1 hkn ℱ, hm_cast]
  field_simp

/-- **Lemma `le:lambda1` (divisible case)** (`main.tex:224-226`): when `1 ≤ k ≤ n` and `k ∣ n`,
the largest eigenvalue of `M(n, k)` is `n^2 (n - k)! / (k^2 (k!)^{n/k - 1} (n/k)!)`. -/
theorem wreathMatrix_eigenvalues₀_zero_of_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hdvd : k ∣ n) :
    (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      ((n : ℝ) ^ 2 * ((n - k).factorial : ℝ)) /
        ((k : ℝ) ^ 2 * (k.factorial : ℝ) ^ (n / k - 1) * ((n / k).factorial : ℝ)) :=
  eigenvalues₀_zero_eq_of_nonneg_rowSum (wreathMatrix_isSymm n k) (wreathMatrix_nonneg n k)
    (wreathMatrix_rowSum_of_dvd hk1 hkn hdvd)

/-- **Lemma `le:lambda1` (repaired non-divisible case)** (`main.tex:224-226`): when `1 ≤ k`,
`2 * k ≤ n`, `¬ k ∣ n`, the largest eigenvalue of `M(n, k)` is
`n (n - k)! k! / (2 g (g!)^{n/g})`. -/
theorem wreathMatrix_eigenvalues₀_zero_of_not_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k ≤ n) (hndvd : ¬ k ∣ n) :
    (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      ((n : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ)) /
        (2 * (Nat.gcd n k : ℝ) * ((Nat.gcd n k).factorial : ℝ) ^ (n / Nat.gcd n k)) :=
  eigenvalues₀_zero_eq_of_nonneg_rowSum (wreathMatrix_isSymm n k) (wreathMatrix_nonneg n k)
    (wreathMatrix_rowSum_of_not_dvd hk1 h2k hndvd)

/-- Complementation invariance of `wreathMatrix` row sums (`main.tex:170`). -/
theorem wreathMatrix_rowSum_compl_eq {n k : ℕ} [NeZero n] (hk : k ≤ n) (ℱ : Wreath n k) :
    ∑ ℱ' : Wreath n (n - k), wreathMatrix n (n - k) (wreathComplEquiv n k hk ℱ) ℱ' =
      ∑ ℱ' : Wreath n k, wreathMatrix n k ℱ ℱ' := by
  refine Equiv.sum_comp (wreathComplEquiv n k hk)
    (fun ℱ' ↦ wreathMatrix n (n - k) (wreathComplEquiv n k hk ℱ) ℱ') |>.symm.trans ?_
  refine Finset.sum_congr rfl fun ℱ' _ ↦ wreathMatrix_complEquiv hk ℱ ℱ'

/-- Complementation invariance of the largest eigenvalue of `wreathMatrix` (`main.tex:170`). -/
theorem wreathMatrix_eigenvalues₀_zero_compl_eq {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    (wreathMatrix_isSymm n (n - k)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have h1 := eigenvalues₀_zero_eq_of_nonneg_rowSum (wreathMatrix_isSymm n (n - k))
    (wreathMatrix_nonneg n (n - k)) (wreathMatrix_rowSum_const n (n - k))
  have h2 := eigenvalues₀_zero_eq_of_nonneg_rowSum (wreathMatrix_isSymm n k)
    (wreathMatrix_nonneg n k) (wreathMatrix_rowSum_const n k)
  rw [h1, h2]
  have hrow1 := wreathMatrix_rowSum_const n (n - k) (wreathComplEquiv n k hk (wreathId n k))
  rw [← hrow1, wreathMatrix_rowSum_compl_eq hk (wreathId n k)]

/-- Largest eigenvalue of `M(n, k)` when `k > n / 2`, `k < n`, and `(n - k) ∣ n`, obtained via
complementation duality (`main.tex:170`, `le:lambda1`). -/
theorem wreathMatrix_eigenvalues₀_zero_of_half_lt_of_dvd_sub {n k : ℕ} [NeZero n] (hk : k < n)
    (hdvd : (n - k) ∣ n) :
    (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      ((n : ℝ) ^ 2 * (k.factorial : ℝ)) /
        (((n - k : ℕ) : ℝ) ^ 2 * ((n - k).factorial : ℝ) ^ (n / (n - k) - 1) *
          ((n / (n - k)).factorial : ℝ)) := by
  rw [← wreathMatrix_eigenvalues₀_zero_compl_eq hk.le,
    wreathMatrix_eigenvalues₀_zero_of_dvd (by omega) (Nat.sub_le n k) hdvd,
    Nat.sub_sub_self hk.le]

/-- Largest eigenvalue of `M(n, k)` when `k > n / 2`, `k < n`, and `¬ (n - k) ∣ n`, obtained via
complementation duality (`main.tex:170`, `le:lambda1`). -/
theorem wreathMatrix_eigenvalues₀_zero_of_half_lt_of_not_dvd_sub {n k : ℕ} [NeZero n] (hk : k < n)
    (h2k : n < 2 * k) (hndvd : ¬ (n - k) ∣ n) :
    (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      ((n : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) /
        (2 * (Nat.gcd n (n - k) : ℝ) *
          ((Nat.gcd n (n - k)).factorial : ℝ) ^ (n / Nat.gcd n (n - k))) := by
  rw [← wreathMatrix_eigenvalues₀_zero_compl_eq hk.le,
    wreathMatrix_eigenvalues₀_zero_of_not_dvd (by omega) (by omega) hndvd,
    Nat.sub_sub_self hk.le]

/-- **Case-1 erratum witness (`(n, k) = (4, 3)`)**: here `1 ≤ 3 ≤ 4`, `¬ 3 ∣ 4`, `gcd 4 3 = 1`,
and `k > n / 2` with `(4 - 3) ∣ 4`. The literal `k ∤ n` formulas in `main.tex:221-225` give
stabilizer size `8` and largest eigenvalue `12`, whereas the true values are `1` wreath,
stabilizer size `24`, `M(4, 3) = Matrix.of (fun _ _ ↦ (4 : ℝ))`, and largest eigenvalue `4`. -/
theorem lambda1_literal_counterexample_four_three :
    Fintype.card (Wreath 4 3) = 1 ∧
      Fintype.card (MulAction.stabilizer (Equiv.Perm (ZMod 4)) (wreathId 4 3)) = 24 ∧
      (2 * 4 * (Nat.gcd 4 3).factorial ^ (4 / Nat.gcd 4 3) / Nat.gcd 4 3 : ℕ) = 8 ∧
      wreathMatrix 4 3 = Matrix.of (fun _ _ ↦ (4 : ℝ)) ∧
      (wreathMatrix_isSymm 4 3).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 4 ∧
      (((4 : ℝ) * ((4 - 3).factorial : ℝ) * ((3 : ℕ).factorial : ℝ)) /
        (2 * (Nat.gcd 4 3 : ℝ) * ((Nat.gcd 4 3).factorial : ℝ) ^ (4 / Nat.gcd 4 3))) = 12 := by
  have hcard41 : Fintype.card (Wreath 4 1) = 1 := by
    rw [card_wreath_of_dvd (n := 4) (k := 1) le_rfl (by decide) (one_dvd 4)]
    norm_num [Nat.factorial]
  have hcard43 : Fintype.card (Wreath 4 3) = 1 := by
    rw [Fintype.card_congr (wreathComplEquiv 4 3 (by decide))]
    exact hcard41
  have hstab : Fintype.card (MulAction.stabilizer (Equiv.Perm (ZMod 4)) (wreathId 4 3)) = 24 := by
    classical
    let _ := wreath_mulAction_isPretransitive 4 3
    have horb : Fintype.card (MulAction.orbit (Equiv.Perm (ZMod 4)) (wreathId 4 3)) =
        Fintype.card (Wreath 4 3) := by
      rw [MulAction.orbit_eq_univ (Equiv.Perm (ZMod 4)) (wreathId 4 3)]; simp
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
      (Equiv.Perm (ZMod 4)) (wreathId 4 3)
    rw [horb, hcard43, one_mul, Fintype.card_perm, ZMod.card] at hos
    exact hos
  have hmat : wreathMatrix 4 3 = Matrix.of (fun _ _ ↦ (4 : ℝ)) := by
    let _ : Subsingleton (Wreath 4 3) := Fintype.card_le_one_iff_subsingleton.mp hcard43.le
    ext ℱ₁ ℱ₂
    rw [Subsingleton.elim ℱ₁ ℱ₂, Matrix.of_apply, wreathMatrix_diag (by decide) (by decide) ℱ₂]
    norm_num [show Nat.gcd 4 3 = 1 by decide]
  have heig : (wreathMatrix_isSymm 4 3).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 4 := by
    refine eigenvalues₀_zero_eq_of_nonneg_rowSum (wreathMatrix_isSymm 4 3)
      (wreathMatrix_nonneg 4 3) fun ℱ ↦ ?_
    rw [hmat]
    simp [hcard43]
  refine ⟨hcard43, hstab, ?_, hmat, heig, ?_⟩
  · norm_num [show Nat.gcd 4 3 = 1 by decide, Nat.factorial]
  · norm_num [show Nat.gcd 4 3 = 1 by decide, Nat.factorial]

end Papers.arxiv_2501_07269
