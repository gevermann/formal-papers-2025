module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Yukalov, E. P. Yukalova, D. Sornette,
   "Self-Similar Bridge between Regular and Critical Regions", arXiv:2503.23386 (v1),
   https://arxiv.org/abs/2503.23386v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2503_23386.HardDiskClosedForms
public import Papers.arxiv_2503_23386.HardDiskHankelBridge
public import Papers.arxiv_2503_23386.HardDiskVirialBridge

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Table 1 Hard-Disk Critical-Point and Residue-Exponent Predictions (`k = 2, ..., 9`)

Formalization of the Intermediate Value Theorem and Lipschitz verification of all Table 1
critical packing fractions `x_c` and Lagrange residue critical exponents `α` across orders
`k = 2, ..., 9` in Section 3 (Equation `\label{B5}` and Table 1) of V. I. Yukalov, E. P.
Yukalova, and D. Sornette, *Self-Similar Bridge between Regular and Critical Regions*
(`arXiv:2503.23386v1`).

## Main declarations

- `table1Xc`, `table1Xc_def`, `table1Alpha`, `table1Alpha_def`: reported critical packing
  fractions `x_c` and critical exponents `α` in Table 1 for orders `k = 2, ..., 9`.
- `table1_critical_predictions`: complete Intermediate Value Theorem and Lipschitz verification
  that for every `k = 2, ..., 9`, `hardDiskHankelPoly k` admits a negative real root `A_c < 0`
  whose `|A_c|⁻¹` and `hardDiskResidueExponent k A_c` lie within `5 × 10⁻⁴` of Table 1.

## Source correspondence

- `self_sim_bridge_Arxiv.tex` (`arXiv:2503.23386v1`, Section 3):
  - Table 1 (`k = 2, ..., 9`): `table1Xc`, `table1Alpha`, `table1_critical_predictions`.

## Formalization Notes

In Equation `\label{B5}`, the critical amplitude `C_k` inherits the missing scale factor `x_c ^ α`
from Section 2 (`repairedCriticalAmplitude`), so `Z_k^*(x)` approaches `C_k * (x_c - x) ^ (-α)`
with `C_k = x_c ^ α * ∏_{j ≠ m} (1 + A_j * x_c) ^ n_j`.
-/

@[expose] public section

namespace Papers.arxiv_2503_23386

/-- Reported critical packing fractions `x_c` in Table 1 for orders `k = 2, ..., 9`. -/
noncomputable def table1Xc : ℕ → ℝ
  | 2 => 887 / 1000 | 3 => 999 / 1000 | 4 => 1138 / 1000 | 5 => 1092 / 1000
  | 6 => 998 / 1000 | 7 => 993 / 1000 | 8 => 994 / 1000 | 9 => 994 / 1000 | _ => 0

/-- Definitional identity for `table1Xc`. -/
theorem table1Xc_def :
    table1Xc = fun k ↦ match k with
      | 2 => 887 / 1000 | 3 => 999 / 1000 | 4 => 1138 / 1000 | 5 => 1092 / 1000
      | 6 => 998 / 1000 | 7 => 993 / 1000 | 8 => 994 / 1000 | 9 => 994 / 1000 | _ => 0 := rfl

/-- Reported critical exponents `α` in Table 1 for orders `k = 2, ..., 9`. -/
noncomputable def table1Alpha : ℕ → ℝ
  | 2 => 1773 / 1000 | 3 => 2124 / 1000 | 4 => 2957 / 1000 | 5 => 2591 / 1000
  | 6 => 1831 / 1000 | 7 => 1783 / 1000 | 8 => 1794 / 1000 | 9 => 1790 / 1000 | _ => 0

/-- Definitional identity for `table1Alpha`. -/
theorem table1Alpha_def :
    table1Alpha = fun k ↦ match k with
      | 2 => 1773 / 1000 | 3 => 2124 / 1000 | 4 => 2957 / 1000 | 5 => 2591 / 1000
      | 6 => 1831 / 1000 | 7 => 1783 / 1000 | 8 => 1794 / 1000 | 9 => 1790 / 1000 | _ => 0 := rfl

private lemma natDegree_hardDiskResidueDenPoly_le (k : ℕ) :
    (hardDiskResidueDenPoly k).natDegree ≤ hankelOrder k + 2 := by
  have hd : (hardDiskHankelPoly k).derivative.natDegree ≤ hankelOrder k :=
    (Polynomial.natDegree_derivative_le (hardDiskHankelPoly k)).trans
      ((Nat.sub_le _ 1).trans (natDegree_hardDiskHankelPoly_le k))
  rw [hardDiskResidueDenPoly_def]
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte]
    exact (Polynomial.natDegree_mul_le).trans
      ((Nat.add_le_add (@Polynomial.natDegree_X_le ℝ _) hd).trans (by omega))
  · simp only [hk, ↓reduceIte]
    have h2 : (Polynomial.X * (Polynomial.X - 1 : Polynomial ℝ)).natDegree ≤ 2 := by compute_degree!
    exact (Polynomial.natDegree_mul_le).trans ((Nat.add_le_add h2 hd).trans (by rw [Nat.add_comm]))

private lemma coeff_X_mul_X_sub_one_mul (P : Polynomial ℝ) (i : ℕ) :
    (Polynomial.X * (Polynomial.X - 1) * P).coeff i =
      (if 2 ≤ i then P.coeff (i - 2) else 0) - (if 1 ≤ i then P.coeff (i - 1) else 0) := by
  rw [show Polynomial.X * (Polynomial.X - 1) * P =
    (P * Polynomial.X) * Polynomial.X - P * Polynomial.X by ring, Polynomial.coeff_sub]
  rcases i with _ | _ | i <;> simp

private lemma poly_eq_of_coeff_le {P Q : Polynomial ℝ} {d : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hc : ∀ i ≤ d, P.coeff i = Q.coeff i) : P = Q := by
  ext i; by_cases hi : i ≤ d
  · exact hc i hi
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma det_fin_three_eq (M : Matrix (Fin 3) (Fin 3) ℝ) : M.det = M 0 0 *
    (M 1 1 * M 2 2 - M 1 2 * M 2 1) - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
    M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by rw [Matrix.det_fin_three]; ring

private lemma poly_coeff_eq {P Q : Polynomial ℝ} {d : ℕ} (hc : ∀ i ≤ d, P.coeff i = Q.coeff i)
    (hP : P.natDegree ≤ d := by compute_degree!) (hQ : Q.natDegree ≤ d := by compute_degree!) :
    P = Q := poly_eq_of_coeff_le hP hQ hc

private lemma den_poly_even {k : ℕ} {P Q : Polynomial ℝ} (hP : hardDiskHankelPoly k = P)
    (hk : Even k) (hQ : Q.natDegree ≤ hankelOrder k + 2)
    (hc : ∀ i ≤ hankelOrder k + 2, (Polynomial.X * P.derivative).coeff i = Q.coeff i) :
    hardDiskResidueDenPoly k = Q := by
  refine poly_eq_of_coeff_le (natDegree_hardDiskResidueDenPoly_le k) hQ fun i hi ↦ ?_
  rw [hardDiskResidueDenPoly_def, hP, ite_eq_left_iff.mpr fun h ↦ absurd hk h]; exact hc i hi

private lemma den_poly_odd {k : ℕ} {P Q : Polynomial ℝ} (hP : hardDiskHankelPoly k = P)
    (hk : ¬ Even k) (hQ : Q.natDegree ≤ hankelOrder k + 2)
    (hc : ∀ i ≤ hankelOrder k + 2,
      (if 2 ≤ i then P.derivative.coeff (i - 2) else 0) -
        (if 1 ≤ i then P.derivative.coeff (i - 1) else 0) = Q.coeff i) :
    hardDiskResidueDenPoly k = Q := by
  refine poly_eq_of_coeff_le (natDegree_hardDiskResidueDenPoly_le k) hQ fun i hi ↦ ?_
  rw [hardDiskResidueDenPoly_def, hP, ite_eq_right_iff.mpr fun h ↦ absurd h hk,
    coeff_X_mul_X_sub_one_mul]
  exact hc i hi

private lemma det_fin_four_eq (M : Matrix (Fin 4) (Fin 4) ℝ) : M.det =
    M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
      M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) - M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
      M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
    M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
      M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) - M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
      M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero M, Fin.sum_univ_four]; have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_one,
    pow_one, neg_mul, Fin.val_two, pow_two, h3]
  have hs : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 ∧ Fin.succAbove (2 : Fin 4) 0 = 0 ∧
      Fin.succAbove (2 : Fin 4) 1 = 1 ∧ Fin.succAbove (2 : Fin 4) 2 = 3 ∧
      Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 ∧ Fin.succ (2 : Fin 3) = 3 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; ring

private lemma abs_pow_sub_pow_le {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) (r : ℕ) :
    |x ^ r - y ^ r| ≤ |x - y| * (r : ℝ) * B ^ (r - 1) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg x) hx; induction r with
  | zero => simp
  | succ r ih =>
    have htri : |x ^ (r + 1) - y ^ (r + 1)| ≤ |x| * |x ^ r - y ^ r| + |x - y| * |y| ^ r := by
      rw [show x ^ (r + 1) - y ^ (r + 1) = x * (x ^ r - y ^ r) + (x - y) * y ^ r by ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_pow])
    have h1 := mul_le_mul hx ih (abs_nonneg _) hB
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy r) (abs_nonneg (x - y))
    cases r with
    | zero => simp
    | succ r =>
      have hpow : B * (|x - y| * ((r + 1 : ℕ) : ℝ) * B ^ r) + |x - y| * B ^ (r + 1) =
          |x - y| * ((r + 2 : ℕ) : ℝ) * B ^ (r + 1) := by rw [pow_succ' B r]; push_cast; ring
      simp only [Nat.add_sub_cancel] at h1 h2 ⊢; linarith

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, f r = ∑ r ∈ Finset.range k, f (r + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private noncomputable def polyLipBound (Q : Polynomial ℝ) (d : ℕ) (B : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 d, |Q.coeff r| * (r : ℝ) * B ^ (r - 1)

private lemma polyLipBound_eq_sum_range (Q : Polynomial ℝ) (d : ℕ) (B : ℝ) :
    polyLipBound Q d B = ∑ r ∈ Finset.range d, |Q.coeff (r + 1)| * ((r + 1 : ℕ) : ℝ) * B ^ r := by
  rw [polyLipBound, sum_Icc_one_eq_sum_range]; simp

private lemma abs_poly_eval_sub_le (Q : Polynomial ℝ) {d : ℕ} (hd : Q.natDegree ≤ d)
    {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |Q.eval x - Q.eval y| ≤ |x - y| * polyLipBound Q d B := by
  have hlt : Q.natDegree < d + 1 := Nat.lt_succ_of_le hd
  let g : ℕ → ℝ := fun r ↦ Q.coeff r * x ^ r - Q.coeff r * y ^ r
  have hsum : Q.eval x - Q.eval y = ∑ r ∈ Finset.Icc 1 d, g r := by
    rw [Polynomial.eval_eq_sum_range' hlt, Polynomial.eval_eq_sum_range' hlt,
      ← Finset.sum_sub_distrib, Finset.sum_range_succ']
    have h0 : g 0 = 0 := by simp [g]
    change (∑ k ∈ Finset.range d, g (k + 1)) + g 0 = ∑ r ∈ Finset.Icc 1 d, g r
    rw [h0, add_zero, sum_Icc_one_eq_sum_range]
  rw [hsum, polyLipBound, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  dsimp [g]; rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le hx hy r) (abs_nonneg _)).trans_eq (by ring)

private def Table1Row (k : ℕ) : Prop :=
  ∃ A_c : ℝ, A_c < 0 ∧ (hardDiskHankelPoly k).eval A_c = 0 ∧
    |(|A_c|⁻¹) - table1Xc k| < 5 / 10000 ∧
    |hardDiskResidueExponent k A_c - table1Alpha k| < 5 / 10000

private lemma table1_approx_of_bracket {k dN dD : ℕ} {lo hi : ℝ}
    (P Np Dp : Polynomial ℝ) (hP : hardDiskHankelPoly k = P) (hN : hardDiskResidueNumPoly k = Np)
    (hD : hardDiskResidueDenPoly k = Dp)
    (hlo_ge : -6 / 5 ≤ lo := by norm_num) (hlohi : lo < hi := by norm_num)
    (hhi_lt : hi < 0 := by norm_num) (hdN : Np.natDegree ≤ dN := by compute_degree!)
    (hdD : Dp.natDegree ≤ dD := by compute_degree!)
    (hsign : P.eval lo * P.eval hi ≤ 0 := by norm_num)
    (hxc_lo : |(-lo⁻¹) - table1Xc k| < 5 / 10000 := by norm_num [table1Xc])
    (hxc_hi : |(-hi⁻¹) - table1Xc k| < 5 / 10000 := by norm_num [table1Xc])
    (hden_pos : 0 < |Dp.eval ((lo + hi) / 2)| - ((hi - lo) / 2) * polyLipBound Dp dD (6 / 5) := by
      simp [polyLipBound_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_C]; norm_num)
    (hal_err : |-Np.eval ((lo + hi) / 2) / Dp.eval ((lo + hi) / 2) - table1Alpha k| +
        ((((hi - lo) / 2) * polyLipBound Np dN (6 / 5)) * |Dp.eval ((lo + hi) / 2)| +
          |Np.eval ((lo + hi) / 2)| * (((hi - lo) / 2) * polyLipBound Dp dD (6 / 5))) /
        ((|Dp.eval ((lo + hi) / 2)| - ((hi - lo) / 2) * polyLipBound Dp dD (6 / 5)) *
          |Dp.eval ((lo + hi) / 2)|) < 5 / 10000 := by
      simp [polyLipBound_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_C, table1Alpha]
      norm_num) : Table1Row k := by
  rw [Table1Row, hP]; have hroot : ∃ A_c ∈ Set.Icc lo hi, P.eval A_c = 0 := by
    rcases mul_nonpos_iff.mp hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc' hlohi.le P.continuous.continuousOn ⟨h2, h1⟩
    · exact intermediate_value_Icc hlohi.le P.continuous.continuousOn ⟨h1, h2⟩
  rcases hroot with ⟨A_c, ⟨hloA, hAhi⟩, heval⟩; have hAc_neg : A_c < 0 := lt_of_le_of_lt hAhi hhi_lt
  refine ⟨A_c, hAc_neg, heval, ?_, ?_⟩
  · have h1 : (-lo)⁻¹ ≤ (-A_c)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have h2 : (-A_c)⁻¹ ≤ (-hi)⁻¹ := inv_anti₀ (by linarith) (by linarith); rw [abs_of_neg hAc_neg]
    rw [show (-lo)⁻¹ = -lo⁻¹ by ring] at h1; rw [show (-hi)⁻¹ = -hi⁻¹ by ring] at h2
    rw [abs_lt] at hxc_lo hxc_hi ⊢; constructor <;> linarith
  · rw [hardDiskResidueExponent_def, hN, hD]
    set mid : ℝ := (lo + hi) / 2 with hmid_def; set δ : ℝ := (hi - lo) / 2 with hδ_def
    let εN : ℝ := δ * polyLipBound Np dN (6 / 5); let εD : ℝ := δ * polyLipBound Dp dD (6 / 5)
    have hAc_abs : |A_c| ≤ 6 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmid_abs : |mid| ≤ 6 / 5 := abs_le.mpr
      ⟨by linarith only [hlo_ge, hlohi, hmid_def], by linarith only [hhi_lt, hlohi, hmid_def]⟩
    have hdiff_abs : |A_c - mid| ≤ δ := abs_le.mpr ⟨by linarith only [hloA, hAhi, hmid_def, hδ_def],
      by linarith only [hloA, hAhi, hmid_def, hδ_def]⟩
    have hsum_nn : ∀ Q : Polynomial ℝ, ∀ d, 0 ≤ polyLipBound Q d (6 / 5) :=
      fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hN_lip : |Np.eval A_c - Np.eval mid| ≤ εN := (abs_poly_eval_sub_le Np hdN hAc_abs
      hmid_abs).trans (mul_le_mul_of_nonneg_right hdiff_abs (hsum_nn Np dN))
    have hD_lip : |Dp.eval A_c - Dp.eval mid| ≤ εD := (abs_poly_eval_sub_le Dp hdD hAc_abs
      hmid_abs).trans (mul_le_mul_of_nonneg_right hdiff_abs (hsum_nn Dp dD))
    have hDAc_ge : |Dp.eval mid| - εD ≤ |Dp.eval A_c| := by
      have htri : |Dp.eval mid| ≤ |Dp.eval A_c| + |Dp.eval A_c - Dp.eval mid| := by
        rw [abs_sub_comm]; simpa [sub_eq_add_neg, add_assoc] using
          abs_add_le (Dp.eval A_c) (Dp.eval mid - Dp.eval A_c)
      linarith
    have hεN_nn : 0 ≤ εN := mul_nonneg (by linarith only [hlohi, hδ_def]) (hsum_nn Np dN)
    have hεD_nn : 0 ≤ εD := mul_nonneg (by linarith only [hlohi, hδ_def]) (hsum_nn Dp dD)
    have hDmid_pos : 0 < |Dp.eval mid| := by linarith only [hden_pos, hεD_nn]
    have hDAc_ne : Dp.eval A_c ≠ 0 := abs_pos.mp (lt_of_lt_of_le hden_pos hDAc_ge)
    have hDmid_ne : Dp.eval mid ≠ 0 := abs_pos.mp hDmid_pos
    have hnum_diff : |-Np.eval A_c / Dp.eval A_c - (-Np.eval mid / Dp.eval mid)| ≤
        (εN * |Dp.eval mid| + |Np.eval mid| * εD) / ((|Dp.eval mid| - εD) * |Dp.eval mid|) := by
      have hfrac : -Np.eval A_c / Dp.eval A_c - (-Np.eval mid / Dp.eval mid) =
          ((Np.eval mid - Np.eval A_c) * Dp.eval mid + Np.eval mid * (Dp.eval A_c - Dp.eval mid)) /
            (Dp.eval A_c * Dp.eval mid) := by field_simp; ring
      rw [hfrac, abs_div, abs_mul]; have htop : |(Np.eval mid - Np.eval A_c) * Dp.eval mid +
          Np.eval mid * (Dp.eval A_c - Dp.eval mid)| ≤ εN * |Dp.eval mid| + |Np.eval mid| * εD := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_sub_comm (Np.eval mid)]
        exact add_le_add (mul_le_mul_of_nonneg_right hN_lip (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hD_lip (abs_nonneg _))
      exact div_le_div₀ (add_nonneg (mul_nonneg hεN_nn (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) hεD_nn)) htop (mul_pos hden_pos hDmid_pos)
        (mul_le_mul_of_nonneg_right hDAc_ge (abs_nonneg _))
    have htri_al : |-Np.eval A_c / Dp.eval A_c - table1Alpha k| ≤ |-Np.eval A_c / Dp.eval A_c -
        (-Np.eval mid / Dp.eval mid)| + |-Np.eval mid / Dp.eval mid - table1Alpha k| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_add_le (-Np.eval A_c / Dp.eval A_c -
        (-Np.eval mid / Dp.eval mid)) (-Np.eval mid / Dp.eval mid - table1Alpha k)
    simp_rw [neg_div] at htri_al hnum_diff hal_err ⊢; linarith only [htri_al, hnum_diff, hal_err]

private lemma hankelPoly_expand_one {k : ℕ} (hk : hankelOrder k = 1) : hardDiskHankelPoly k =
    Polynomial.C (hankelCoeff k 0) + Polynomial.C (hankelCoeff k 1) * Polynomial.X := by
  rw [hardDiskHankelPoly_def, hk]; simp [Finset.sum_range_succ]

private lemma hankelPoly_expand_two {k : ℕ} (hk : hankelOrder k = 2) :
    hardDiskHankelPoly k = Polynomial.C (hankelCoeff k 0) + Polynomial.C (hankelCoeff k 1) *
      Polynomial.X + Polynomial.C (hankelCoeff k 2) * Polynomial.X ^ 2 := by
  rw [hardDiskHankelPoly_def, hk]; simp [Finset.sum_range_succ, add_assoc]

private lemma hankelPoly_expand_three {k : ℕ} (hk : hankelOrder k = 3) :
    hardDiskHankelPoly k = Polynomial.C (hankelCoeff k 0) + Polynomial.C (hankelCoeff k 1) *
      Polynomial.X + Polynomial.C (hankelCoeff k 2) * Polynomial.X ^ 2 +
      Polynomial.C (hankelCoeff k 3) * Polynomial.X ^ 3 := by
  rw [hardDiskHankelPoly_def, hk]; simp [Finset.sum_range_succ, add_assoc]

private lemma hankelPoly_expand_four {k : ℕ} (hk : hankelOrder k = 4) :
    hardDiskHankelPoly k = Polynomial.C (hankelCoeff k 0) + Polynomial.C (hankelCoeff k 1) *
      Polynomial.X + Polynomial.C (hankelCoeff k 2) * Polynomial.X ^ 2 +
      Polynomial.C (hankelCoeff k 3) * Polynomial.X ^ 3 +
      Polynomial.C (hankelCoeff k 4) * Polynomial.X ^ 4 := by
  rw [hardDiskHankelPoly_def, hk]; simp [Finset.sum_range_succ, add_assoc]

private lemma residueNumPoly_expand_one {k : ℕ} (hk : hankelOrder k = 1) :
    hardDiskResidueNumPoly k = Polynomial.C (hankelCoeff k 1 * hankelMoment k 1) := by
  rw [hardDiskResidueNumPoly_def, hk]; simp [coeff_hardDiskHankelPoly, hk]

private lemma residueNumPoly_expand_two {k : ℕ} (hk : hankelOrder k = 2) :
    hardDiskResidueNumPoly k = Polynomial.C (hankelCoeff k 1 * hankelMoment k 1 +
      hankelCoeff k 2 * hankelMoment k 2) + Polynomial.C (hankelCoeff k 2 * hankelMoment k 1) *
      Polynomial.X := by
  rw [hardDiskResidueNumPoly_def, hk]
  simp [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
    coeff_hardDiskHankelPoly, hk]
  ring

private lemma residueNumPoly_expand_three {k : ℕ} (hk : hankelOrder k = 3) :
    hardDiskResidueNumPoly k = Polynomial.C (hankelCoeff k 1 * hankelMoment k 1 +
      hankelCoeff k 2 * hankelMoment k 2 + hankelCoeff k 3 * hankelMoment k 3) +
      Polynomial.C (hankelCoeff k 2 * hankelMoment k 1 + hankelCoeff k 3 * hankelMoment k 2) *
      Polynomial.X + Polynomial.C (hankelCoeff k 3 * hankelMoment k 1) * Polynomial.X ^ 2 := by
  rw [hardDiskResidueNumPoly_def, hk]
  simp [Finset.sum_range_succ, coeff_hardDiskHankelPoly, hk,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
    Finset.sum_Icc_succ_top (by omega : 2 ≤ 3)]
  ring

private lemma residueNumPoly_expand_four {k : ℕ} (hk : hankelOrder k = 4) :
    hardDiskResidueNumPoly k = Polynomial.C (hankelCoeff k 1 * hankelMoment k 1 +
      hankelCoeff k 2 * hankelMoment k 2 + hankelCoeff k 3 * hankelMoment k 3 +
      hankelCoeff k 4 * hankelMoment k 4) + Polynomial.C (hankelCoeff k 2 * hankelMoment k 1 +
      hankelCoeff k 3 * hankelMoment k 2 + hankelCoeff k 4 * hankelMoment k 3) * Polynomial.X +
      Polynomial.C (hankelCoeff k 3 * hankelMoment k 1 + hankelCoeff k 4 * hankelMoment k 2) *
      Polynomial.X ^ 2 + Polynomial.C (hankelCoeff k 4 * hankelMoment k 1) *
      Polynomial.X ^ 3 := by
  rw [hardDiskResidueNumPoly_def, hk]
  simp [Finset.sum_range_succ, coeff_hardDiskHankelPoly, hk,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 4), Finset.sum_Icc_succ_top (by omega : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.sum_Icc_succ_top (by omega : 2 ≤ 4),
    Finset.sum_Icc_succ_top (by omega : 2 ≤ 3), Finset.sum_Icc_succ_top (by omega : 3 ≤ 4)]
  ring

private lemma hankelCoeff_one_eval {k : ℕ} (hk : hankelOrder k = 1) (r : ℕ) :
    hankelCoeff k r = (-1 : ℝ) ^ (r + 1) * hankelMoment k ((if (0 : ℕ) < r then 0 else 1) + 1) := by
  rw [hankelCoeff_def, hk, Matrix.det_fin_one]
  simp only [hankelMinor_def, Fin.val_zero, zero_add]

private lemma hankelCoeff_two_eval {k : ℕ} (hk : hankelOrder k = 2) (r : ℕ) : hankelCoeff k r =
    (-1 : ℝ) ^ (r + 2) * (hankelMoment k ((if (0 : ℕ) < r then 0 else 1) + 1) *
      hankelMoment k ((if (1 : ℕ) < r then 1 else 2) + 2) - hankelMoment k
      ((if (0 : ℕ) < r then 0 else 1) + 2) *
        hankelMoment k ((if (1 : ℕ) < r then 1 else 2) + 1)) := by
  rw [hankelCoeff_def, hk, Matrix.det_fin_two]
  simp only [hankelMinor_def, Fin.val_zero, Fin.val_one, zero_add]

private lemma hankelCoeff_three_eval {k : ℕ} (hk : hankelOrder k = 3) (r : ℕ) :
    let m : ℕ → ℕ → ℝ := fun i j ↦ hankelMoment k ((if i < r then i else i + 1) + j + 1)
    hankelCoeff k r = (-1 : ℝ) ^ (r + 3) * (m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1) -
      m 0 1 * (m 1 0 * m 2 2 - m 1 2 * m 2 0) + m 0 2 * (m 1 0 * m 2 1 - m 1 1 * m 2 0)) := by
  dsimp only; rw [hankelCoeff_def, hk, det_fin_three_eq]
  simp only [hankelMinor_def, Fin.val_zero, Fin.val_one, Fin.val_two]

private lemma hankelCoeff_four_eval {k : ℕ} (hk : hankelOrder k = 4) (r : ℕ) :
    let m : ℕ → ℕ → ℝ := fun i j ↦ hankelMoment k ((if i < r then i else i + 1) + j + 1)
    hankelCoeff k r = (-1 : ℝ) ^ (r + 4) *
      (m 0 0 * (m 1 1 * (m 2 2 * m 3 3 - m 2 3 * m 3 2) - m 1 2 * (m 2 1 * m 3 3 - m 2 3 * m 3 1) +
        m 1 3 * (m 2 1 * m 3 2 - m 2 2 * m 3 1)) -
      m 0 1 * (m 1 0 * (m 2 2 * m 3 3 - m 2 3 * m 3 2) -
        m 1 2 * (m 2 0 * m 3 3 - m 2 3 * m 3 0) + m 1 3 * (m 2 0 * m 3 2 - m 2 2 * m 3 0)) +
      m 0 2 * (m 1 0 * (m 2 1 * m 3 3 - m 2 3 * m 3 1) - m 1 1 * (m 2 0 * m 3 3 - m 2 3 * m 3 0) +
        m 1 3 * (m 2 0 * m 3 1 - m 2 1 * m 3 0)) -
      m 0 3 * (m 1 0 * (m 2 1 * m 3 2 - m 2 2 * m 3 1) -
        m 1 1 * (m 2 0 * m 3 2 - m 2 2 * m 3 0) + m 1 2 * (m 2 0 * m 3 1 - m 2 1 * m 3 0))) := by
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  dsimp only; rw [hankelCoeff_def, hk, det_fin_four_eq]
  simp only [hankelMinor_def, Fin.val_zero, Fin.val_one, Fin.val_two, h3]

private lemma table1_k2 : Table1Row 2 := by
  have hk : hankelOrder 2 = 1 := rfl; have hev : Even 2 := by decide
  have hP : hardDiskHankelPoly 2 = Polynomial.C (282 / 125) + Polynomial.C 2 * Polynomial.X := by
    rw [hankelPoly_expand_one hk, hankelCoeff_one_eval hk 0, hankelCoeff_one_eval hk 1]
    simp_rw [hankelMoment_def]; simp only [hev, ↓reduceIte]; refine poly_coeff_eq fun i hi ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      norm_num [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2]
  have hN : hardDiskResidueNumPoly 2 = Polynomial.C 4 := by
    rw [residueNumPoly_expand_one hk, hankelCoeff_one_eval hk 1]
    simp_rw [hankelMoment_def]; simp only [hev, ↓reduceIte]; congr 1
    norm_num [logCumulant_hardDiskB_1]
  have hD : hardDiskResidueDenPoly 2 = Polynomial.C 2 * Polynomial.X := by
    refine den_poly_even hP hev (by compute_degree!) fun i hi ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> norm_num
  exact table1_approx_of_bracket (k := 2) (dN := 0) (dD := 1)
    (lo := -11280005 / 10000000) (hi := -11279995 / 10000000) _ _ _ hP hN hD (hdN := by simp)

private lemma table1_k3 : Table1Row 3 := by
  have hk : hankelOrder 3 = 1 := rfl; have hodd : ¬ Even 3 := by decide
  have hP : hardDiskHankelPoly 3 =
      Polynomial.C (-42617 / 10000) + Polynomial.C (-532 / 125) * Polynomial.X := by
    rw [hankelPoly_expand_one hk, hankelCoeff_one_eval hk 0, hankelCoeff_one_eval hk 1]
    simp_rw [hankelMoment_def]; simp only [hodd, ↓reduceIte]; refine poly_coeff_eq fun i hi ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      norm_num [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2, logCumulant_hardDiskB_3]
  have hN : hardDiskResidueNumPoly 3 = Polynomial.C (283024 / 15625) := by
    rw [residueNumPoly_expand_one hk, hankelCoeff_one_eval hk 1]
    simp_rw [hankelMoment_def]; simp only [hodd, ↓reduceIte]
    congr 1; norm_num [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2]
  have hD : hardDiskResidueDenPoly 3 =
      Polynomial.C (532 / 125) * Polynomial.X + Polynomial.C (-532 / 125) * Polynomial.X ^ 2 := by
    refine den_poly_odd hP hodd (by compute_degree!) fun i hi ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> norm_num
  exact table1_approx_of_bracket (k := 3) (dN := 0) (dD := 2)
    (lo := -50067 / 50000) (hi := -1001339 / 1000000) _ _ _ hP hN hD (hdN := by simp)

private lemma table1_k4 : Table1Row 4 := by
  have hk : hankelOrder 4 = 2 := rfl; have hev : Even 4 := by decide
  have hP : hardDiskHankelPoly 4 = Polynomial.C (-22039349 / 500000000) +
      Polynomial.C (-623497 / 625000) * Polynomial.X +
      Polynomial.C (-134767 / 125000) * Polynomial.X ^ 2 := by
    rw [hankelPoly_expand_two hk, hankelCoeff_two_eval hk 0, hankelCoeff_two_eval hk 1,
      hankelCoeff_two_eval hk 2]; simp_rw [hankelMoment_def]; simp only [hev, ↓reduceIte]
    refine poly_coeff_eq fun i hi ↦ ?_; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with
      rfl | rfl | rfl <;> norm_num [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2,
        logCumulant_hardDiskB_3, logCumulant_hardDiskB_4]
  have hN : hardDiskResidueNumPoly 4 =
      Polynomial.C (1707361 / 3906250) + Polynomial.C (-134767 / 62500) * Polynomial.X := by
    rw [residueNumPoly_expand_two hk, hankelCoeff_two_eval hk 1, hankelCoeff_two_eval hk 2]
    simp_rw [hankelMoment_def]; simp only [hev, ↓reduceIte]; refine poly_coeff_eq fun i hi ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> norm_num [logCumulant_hardDiskB_1,
      logCumulant_hardDiskB_2, logCumulant_hardDiskB_3, logCumulant_hardDiskB_4]
  have hD : hardDiskResidueDenPoly 4 = Polynomial.C (-623497 / 625000) * Polynomial.X +
      Polynomial.C (-134767 / 62500) * Polynomial.X ^ 2 := by
    refine den_poly_even hP hev (by compute_degree!) fun i hi ↦ ?_; rcases (by omega :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact table1_approx_of_bracket (k := 4) (dN := 1) (dD := 2)
    (lo := -878773 / 1000000) (hi := -219693 / 250000) _ _ _ hP hN hD

private lemma table1_k5 : Table1Row 5 := by
  have hk : hankelOrder 5 = 2 := rfl; have hodd : ¬ Even 5 := by decide
  have hP : hardDiskHankelPoly 5 = Polynomial.C (21850152843 / 31250000000) +
      Polynomial.C (-2941579221 / 2500000000) * Polynomial.X +
      Polynomial.C (-1059904949 / 500000000) * Polynomial.X ^ 2 := by
    rw [hankelPoly_expand_two hk, hankelCoeff_two_eval hk 0, hankelCoeff_two_eval hk 1,
      hankelCoeff_two_eval hk 2]; simp_rw [hankelMoment_def]; simp only [hodd, ↓reduceIte]
    refine poly_coeff_eq fun i hi ↦ ?_; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with
      rfl | rfl | rfl <;> norm_num [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2,
        logCumulant_hardDiskB_3, logCumulant_hardDiskB_4, logCumulant_hardDiskB_5]
  have hN : hardDiskResidueNumPoly 5 = Polynomial.C (-20131246882381 / 5000000000000) +
      Polynomial.C (140967358217 / 15625000000) * Polynomial.X := by
    rw [residueNumPoly_expand_two hk, hankelCoeff_two_eval hk 1, hankelCoeff_two_eval hk 2]
    simp_rw [hankelMoment_def]; simp only [hodd, ↓reduceIte]; refine poly_coeff_eq fun i hi ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> norm_num [logCumulant_hardDiskB_1,
      logCumulant_hardDiskB_2, logCumulant_hardDiskB_3, logCumulant_hardDiskB_4,
      logCumulant_hardDiskB_5]
  have hD : hardDiskResidueDenPoly 5 = Polynomial.C (2941579221 / 2500000000) * Polynomial.X +
      Polynomial.C (7657470269 / 2500000000) * Polynomial.X ^ 2 +
      Polynomial.C (-1059904949 / 250000000) * Polynomial.X ^ 3 := by
    refine den_poly_odd hP hodd (by compute_degree!) fun i hi ↦ ?_; rcases (by omega :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact table1_approx_of_bracket (k := 5) (dN := 1) (dD := 3)
    (lo := -457697 / 500000) (hi := -915393 / 1000000) _ _ _ hP hN hD

private lemma table1_k6 : Table1Row 6 := by
  have hk : hankelOrder 6 = 3 := rfl; have hev : Even 6 := by decide
  have hc : hankelCoeff 6 0 = -4093191487221961 / 50000000000000000 ∧
      hankelCoeff 6 1 = -120426006706871 / 625000000000000 ∧
      hankelCoeff 6 2 = -154956618601 / 500000000000 ∧
      hankelCoeff 6 3 = -994059207181 / 5000000000000 := by
    simp only [hankelCoeff_three_eval hk]; simp_rw [hankelMoment_def]; simp only [hev, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2,
      logCumulant_hardDiskB_3, logCumulant_hardDiskB_4, logCumulant_hardDiskB_5,
      logCumulant_hardDiskB_6]
  have hP : hardDiskHankelPoly 6 = Polynomial.C (-4093191487221961 / 50000000000000000) +
      Polynomial.C (-120426006706871 / 625000000000000) * Polynomial.X +
      Polynomial.C (-154956618601 / 500000000000) * Polynomial.X ^ 2 +
      Polynomial.C (-994059207181 / 5000000000000) * Polynomial.X ^ 3 := by
    rw [hankelPoly_expand_three hk, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  have hN : hardDiskResidueNumPoly 6 = Polynomial.C (-4247793435143077 / 50000000000000000) +
      Polynomial.C (-53533425038729 / 312500000000000) * Polynomial.X +
      Polynomial.C (-994059207181 / 2500000000000) * Polynomial.X ^ 2 := by
    rw [residueNumPoly_expand_three hk, hc.2.1, hc.2.2.1, hc.2.2.2]
    simp_rw [hankelMoment_def]; simp only [hev, ↓reduceIte]; refine poly_coeff_eq fun i hi ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      norm_num [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2, logCumulant_hardDiskB_3]
  have hD : hardDiskResidueDenPoly 6 =
      Polynomial.C (-120426006706871 / 625000000000000) * Polynomial.X +
      Polynomial.C (-154956618601 / 250000000000) * Polynomial.X ^ 2 +
      Polynomial.C (-2982177621543 / 5000000000000) * Polynomial.X ^ 3 := by
    refine den_poly_even hP hev (by compute_degree!) fun i hi ↦ ?_; rcases (by omega :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  exact table1_approx_of_bracket (k := 6) (dN := 2) (dD := 3)
    (lo := -1001671 / 1000000) (hi := -100167 / 100000) _ _ _ hP hN hD

private lemma table1_k7 : Table1Row 7 := by
  have hk : hankelOrder 7 = 3 := rfl; have hodd : ¬ Even 7 := by decide
  have hc : hankelCoeff 7 0 = 156431048463605254741 / 500000000000000000000 ∧
      hankelCoeff 7 1 = 2423054752666278253 / 3125000000000000000 ∧
      hankelCoeff 7 2 = 62513726268126489 / 50000000000000000 ∧
      hankelCoeff 7 3 = 39163525955681641 / 50000000000000000 := by
    simp only [hankelCoeff_three_eval hk]; simp_rw [hankelMoment_def]; simp only [hodd, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2,
      logCumulant_hardDiskB_3, logCumulant_hardDiskB_4, logCumulant_hardDiskB_5,
      logCumulant_hardDiskB_6, logCumulant_hardDiskB_7]
  have hP : hardDiskHankelPoly 7 = Polynomial.C (156431048463605254741 / 500000000000000000000) +
      Polynomial.C (2423054752666278253 / 3125000000000000000) * Polynomial.X +
      Polynomial.C (62513726268126489 / 50000000000000000) * Polynomial.X ^ 2 +
      Polynomial.C (39163525955681641 / 50000000000000000) * Polynomial.X ^ 3 := by
    rw [hankelPoly_expand_three hk, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  have hN : hardDiskResidueNumPoly 7 =
      Polynomial.C (-115514802045674042447 / 125000000000000000000) +
      Polynomial.C (-991552204318178877343 / 500000000000000000000) * Polynomial.X +
      Polynomial.C (-5208748952105658253 / 1562500000000000000) * Polynomial.X ^ 2 := by
    rw [residueNumPoly_expand_three hk, hc.2.1, hc.2.2.1, hc.2.2.2]
    simp_rw [hankelMoment_def]; simp only [hodd, ↓reduceIte]; refine poly_coeff_eq fun i hi ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num
      [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2, logCumulant_hardDiskB_3,
        logCumulant_hardDiskB_4]
  have hD : hardDiskResidueDenPoly 7 =
      Polynomial.C (-2423054752666278253 / 3125000000000000000) * Polynomial.X +
      Polynomial.C (-673895128856191609 / 390625000000000000) * Polynomial.X ^ 2 +
      Polynomial.C (1507374933841611 / 10000000000000000) * Polynomial.X ^ 3 +
      Polynomial.C (117490577867044923 / 50000000000000000) * Polynomial.X ^ 4 := by
    refine den_poly_odd hP hodd (by compute_degree!) fun i hi ↦ ?_; rcases (by omega :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  exact table1_approx_of_bracket (k := 7) (dN := 2) (dD := 4)
    (lo := -1007097 / 1000000) (hi := -125887 / 125000) _ _ _ hP hN hD

private lemma table1_k8 : Table1Row 8 := by
  have hk : hankelOrder 8 = 4 := rfl; have hev : Even 8 := by decide
  have hc : hankelCoeff 8 0 = 8279151920500248602661 / 5000000000000000000000000 ∧
      hankelCoeff 8 1 = 14683898638166709237629 / 5000000000000000000000000 ∧
      hankelCoeff 8 2 = 236252139850429397009 / 62500000000000000000000 ∧
      hankelCoeff 8 3 = -70376485473736659 / 250000000000000000000 ∧
      hankelCoeff 8 4 = -1373585081896462351 / 500000000000000000000 := by
    simp only [hankelCoeff_four_eval hk]; simp_rw [hankelMoment_def]; simp only [hev, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2,
      logCumulant_hardDiskB_3, logCumulant_hardDiskB_4, logCumulant_hardDiskB_5,
      logCumulant_hardDiskB_6, logCumulant_hardDiskB_7, logCumulant_hardDiskB_8]
  have hP : hardDiskHankelPoly 8 =
      Polynomial.C (8279151920500248602661 / 5000000000000000000000000) +
      Polynomial.C (14683898638166709237629 / 5000000000000000000000000) * Polynomial.X +
      Polynomial.C (236252139850429397009 / 62500000000000000000000) * Polynomial.X ^ 2 +
      Polynomial.C (-70376485473736659 / 250000000000000000000) * Polynomial.X ^ 3 +
      Polynomial.C (-1373585081896462351 / 500000000000000000000) * Polynomial.X ^ 4 := by
    rw [hankelPoly_expand_four hk, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]
  have hN : hardDiskResidueNumPoly 8 =
      Polynomial.C (1016364348673333181767 / 625000000000000000000000) +
      Polynomial.C (13425733413046356201513 / 5000000000000000000000000) * Polynomial.X +
      Polynomial.C (176081375178967026741 / 31250000000000000000000) * Polynomial.X ^ 2 +
      Polynomial.C (-1373585081896462351 / 250000000000000000000) * Polynomial.X ^ 3 := by
    rw [residueNumPoly_expand_four hk, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]
    simp_rw [hankelMoment_def]; simp only [hev, ↓reduceIte]; refine poly_coeff_eq fun i hi ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> norm_num
      [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2, logCumulant_hardDiskB_3,
        logCumulant_hardDiskB_4]
  have hD : hardDiskResidueDenPoly 8 =
      Polynomial.C (14683898638166709237629 / 5000000000000000000000000) * Polynomial.X +
      Polynomial.C (236252139850429397009 / 31250000000000000000000) * Polynomial.X ^ 2 +
      Polynomial.C (-211129456421209977 / 250000000000000000000) * Polynomial.X ^ 3 +
      Polynomial.C (-1373585081896462351 / 125000000000000000000) * Polynomial.X ^ 4 := by
    refine den_poly_even hP hev (by compute_degree!) fun i hi ↦ ?_; rcases (by omega :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact table1_approx_of_bracket (k := 8) (dN := 3) (dD := 4)
    (lo := -1005977 / 1000000) (hi := -125747 / 125000) _ _ _ hP hN hD

private lemma table1_k9 : Table1Row 9 := by
  have hk : hankelOrder 9 = 4 := rfl; have hodd : ¬ Even 9 := by decide
  have hc : hankelCoeff 9 0 = -311854517679799069370179103 / 50000000000000000000000000000 ∧
      hankelCoeff 9 1 = -65938160663300534728082583 / 5000000000000000000000000000 ∧
      hankelCoeff 9 2 = -2425762970079434684256443 / 125000000000000000000000000 ∧
      hankelCoeff 9 3 = -35016553720878581255513 / 5000000000000000000000000 ∧
      hankelCoeff 9 4 = 2671984121826195291101 / 500000000000000000000000 := by
    simp only [hankelCoeff_four_eval hk]; simp_rw [hankelMoment_def]; simp only [hodd, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2,
      logCumulant_hardDiskB_3, logCumulant_hardDiskB_4, logCumulant_hardDiskB_5,
      logCumulant_hardDiskB_6, logCumulant_hardDiskB_7, logCumulant_hardDiskB_8,
      logCumulant_hardDiskB_9]
  have hP : hardDiskHankelPoly 9 =
      Polynomial.C (-311854517679799069370179103 / 50000000000000000000000000000) +
      Polynomial.C (-65938160663300534728082583 / 5000000000000000000000000000) * Polynomial.X +
      Polynomial.C (-2425762970079434684256443 / 125000000000000000000000000) * Polynomial.X ^ 2 +
      Polynomial.C (-35016553720878581255513 / 5000000000000000000000000) * Polynomial.X ^ 3 +
      Polynomial.C (2671984121826195291101 / 500000000000000000000000) * Polynomial.X ^ 4 := by
    rw [hankelPoly_expand_four hk, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]
  have hN : hardDiskResidueNumPoly 9 =
      Polynomial.C (115713282980188357208207413 / 6250000000000000000000000000) +
      Polynomial.C (1630158884951409474212339589 / 50000000000000000000000000000) * Polynomial.X +
      Polynomial.C (52580479991185241308862929 / 1000000000000000000000000000) *
        Polynomial.X ^ 2 + Polynomial.C (-355373888202883973716433 / 15625000000000000000000000) *
        Polynomial.X ^ 3 := by
    rw [residueNumPoly_expand_four hk, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]
    simp_rw [hankelMoment_def]; simp only [hodd, ↓reduceIte]; refine poly_coeff_eq fun i hi ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> norm_num
      [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2, logCumulant_hardDiskB_3,
        logCumulant_hardDiskB_4, logCumulant_hardDiskB_5]
  have hD : hardDiskResidueDenPoly 9 =
      Polynomial.C (65938160663300534728082583 / 5000000000000000000000000000) * Polynomial.X +
      Polynomial.C (128122876943054240012432857 / 5000000000000000000000000000) * Polynomial.X ^ 2 +
      Polynomial.C (-2225284411092975774349411 / 125000000000000000000000000) * Polynomial.X ^ 3 +
      Polynomial.C (-211929026035683555410579 / 5000000000000000000000000) * Polynomial.X ^ 4 +
      Polynomial.C (2671984121826195291101 / 125000000000000000000000) * Polynomial.X ^ 5 := by
    refine den_poly_odd hP hodd (by compute_degree!) fun i hi ↦ ?_; rcases (by omega :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact table1_approx_of_bracket (k := 9) (dN := 3) (dD := 5)
    (lo := -1006379 / 1000000) (hi := -503189 / 500000) _ _ _ hP hN hD

/-- Complete verification of Table 1 across all orders `k = 2, ..., 9`: for each `k`,
`hardDiskHankelPoly k` admits a negative real root `A_c < 0` whose critical packing fraction
`x_c = |A_c|⁻¹` and residue critical exponent `α = hardDiskResidueExponent k A_c` lie within
`5 / 10000` of the reported Table 1 values. -/
theorem table1_critical_predictions :
    ∀ k ∈ Finset.Icc 2 9, ∃ A_c : ℝ, A_c < 0 ∧ (hardDiskHankelPoly k).eval A_c = 0 ∧
        |(|A_c|⁻¹) - table1Xc k| < 5 / 10000 ∧
        |hardDiskResidueExponent k A_c - table1Alpha k| < 5 / 10000 := by
  intro k hk; rw [Finset.mem_Icc] at hk
  rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact table1_k2 | exact table1_k3 | exact table1_k4 | exact table1_k5 |
      exact table1_k6 | exact table1_k7 | exact table1_k8 | exact table1_k9

end Papers.arxiv_2503_23386
