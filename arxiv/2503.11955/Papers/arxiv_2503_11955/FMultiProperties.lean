module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Shibukawa, S. Tsuchimi, "A
   generalization of Zwegers' multivariable $\mu$-function", arXiv:2503.11955,
   https://arxiv.org/abs/2503.11955v1. Original paper copyright (c) 2025 G. Shibukawa and
   S. Tsuchimi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11955.QSeriesBasic
public import Papers.arxiv_2503_11955.QSeriesF1
public import Papers.arxiv_2503_11955.QSeriesF1Shift

import PaperLib.Analysis.QCalculus.QThetaSeries
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Properties of the Multivariable $q$-Series $f_N$

Formalization of Proposition 1 (`prop: fN`, eqs. (2.21)--(2.27)) and Corollary 2 (`coro: fN`,
eqs. (2.28)--(2.33)) for $f_N(x_0, \dots, x_N; a; q)$ from G. Shibukawa and S. Tsuchimi,
*"A generalization of Zwegers' multivariable $\mu$-function"* (`arXiv:2503.11955`), proved
under standard Lean axioms.

## Main declarations

* Proposition 1: `fMulti_eq_tsum_fMulti_one` (2.21), `fMulti_sub_shift_cleared`,
  `fMulti_sub_shift` (2.22), `fMulti_perm` (2.24), `fMulti_shift_eq_shift` (2.23),
  `fMulti_inversion` (2.25), `fMulti_qdiff_a_x0` (2.26), `fMulti_qdiff_x0` (2.27).
* Corollary 2 ($a = q$): `fMulti_q_eq_tsum_fMulti_one` (2.28), `fMulti_q_sub_shift` (2.29),
  `fMulti_q_shift_eq_shift` (2.30), `fMulti_q_perm` (2.31), `fMulti_q_inv` (2.32),
  `fMulti_q_shift_N` (2.33).

## Source correspondence

* `main.tex` (`arXiv:2503.11955v1`):
  - Section 2, Proposition 1 (`prop: fN`, `L1005-1153`, eqs. (2.21)--(2.27)).
  - Section 2, Corollary 2 (`coro: fN`, `L1155-1235`, eqs. (2.28)--(2.33)).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2503_11955

open Complex Filter

public section

/-! ### Private Helpers: Tuple Decomposition, Theta Non-Vanishing, and Quadratic Exponent -/

private lemma fin_val_ne {n : ℕ} {a b : Fin n} (h : a.1 ≠ b.1) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

private lemma prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {b : ℂ}
    (hb : b ≠ 0) (f : ι → ℤ) : (∏ i ∈ s, b ^ f i) = b ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hb]

private def finSnocIntEquiv {N : ℕ} (hN : 0 < N) : (Fin (N - 1) → ℤ) × ℤ ≃ (Fin N → ℤ) where
  toFun p i := if h : i.1 < N - 1 then p.1 ⟨i.1, h⟩ else p.2
  invFun n := (fun j ↦ n ⟨j.1, by omega⟩, n ⟨N - 1, by omega⟩)
  left_inv p := by
    ext j
    · simp [j.isLt]
    · simp
  right_inv n := by
    ext i
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega

private lemma finSnocIntEquiv_init {N : ℕ} (hN : 0 < N) (n : Fin (N - 1) → ℤ) (m : ℤ)
    (j : Fin (N - 1)) : finSnocIntEquiv hN (n, m) ⟨j.1, by omega⟩ = n j := by
  dsimp only [finSnocIntEquiv, Equiv.coe_fn_mk]
  split_ifs with h
  · rfl
  · exfalso; exact h j.isLt

private lemma finSnocIntEquiv_last {N : ℕ} (hN : 0 < N) (n : Fin (N - 1) → ℤ) (m : ℤ) :
    finSnocIntEquiv hN (n, m) ⟨N - 1, by omega⟩ = m := by
  dsimp only [finSnocIntEquiv, Equiv.coe_fn_mk]
  split_ifs with h
  · exfalso; omega
  · rfl

private lemma sum_fin_eq_init_add_last {N : ℕ} (hN : 0 < N) (g : Fin N → ℤ) :
    ∑ i : Fin N, g i = (∑ j : Fin (N - 1), g ⟨j.1, by omega⟩) + g ⟨N - 1, by omega⟩ := by
  rcases Nat.exists_eq_succ_of_ne_zero hN.ne' with ⟨k, rfl⟩
  rw [Fin.sum_univ_castSucc]; rfl

private lemma prod_fin_eq_init_mul_last {N : ℕ} (hN : 0 < N) (g : Fin N → ℂ) :
    ∏ i : Fin N, g i = (∏ j : Fin (N - 1), g ⟨j.1, by omega⟩) * g ⟨N - 1, by omega⟩ := by
  rcases Nat.exists_eq_succ_of_ne_zero hN.ne' with ⟨k, rfl⟩
  rw [Fin.prod_univ_castSucc]; rfl

private lemma intSum_finSnocIntEquiv {N : ℕ} (hN : 0 < N) (n : Fin (N - 1) → ℤ) (m : ℤ) :
    intSum (finSnocIntEquiv hN (n, m)) = intSum n + m := by
  rw [intSum_def, intSum_def, sum_fin_eq_init_add_last hN, finSnocIntEquiv_last]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ finSnocIntEquiv_init hN n m j

private lemma qThetaSeries_mul_q_ne_zero {q x : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx : x ≠ 0)
    (hθ : QCalculus.qThetaSeries q x ≠ 0) : QCalculus.qThetaSeries q (x * q) ≠ 0 := by
  have h := QCalculus.qThetaSeries_mul_q hq hq0 hx
  intro h0; rw [h0, mul_zero] at h; exact hθ h

private lemma qThetaSeries_mul_zpow_ne_zero {q x : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx : x ≠ 0)
    (hθ : QCalculus.qThetaSeries q x ≠ 0) (k : ℤ) :
    QCalculus.qThetaSeries q (x * q ^ k) ≠ 0 := by
  rw [QCalculus.qThetaSeries_mul_zpow hq hq0 hx k]
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hq0)) hθ

private lemma qThetaSeries_inv_ne_zero {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0)
    (hθ : QCalculus.qThetaSeries q x ≠ 0) : QCalculus.qThetaSeries q x⁻¹ ≠ 0 := by
  have h := QCalculus.qThetaSeries_inv hq hx
  intro h0; rw [h0, mul_zero] at h; exact hθ h

private lemma qThetaSeries_q_div_eq {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    QCalculus.qThetaSeries q (q / z) = QCalculus.qThetaSeries q z := by
  have hzq : z / q ≠ 0 := div_ne_zero hz hq0
  have h1 := QCalculus.qThetaSeries_inv hq hzq
  have h2 := QCalculus.qThetaSeries_mul_q hq hq0 hzq
  rw [show (z / q)⁻¹ = q / z by field_simp [hz, hq0]] at h1
  rw [show z / q * q = z by field_simp [hq0]] at h2
  exact mul_left_cancel₀ hzq (h1.symm.trans h2)

private lemma no_pole_of_qThetaSeries {q x : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx : x ≠ 0)
    (hθ : QCalculus.qThetaSeries q x ≠ 0) (k : ℤ) : -x * q ^ k ≠ 1 :=
  (qThetaSeries_ne_zero_iff_no_pole hq hq0 hx).mp hθ k

private noncomputable def midProd {N : ℕ} (x : Fin (N + 1) → ℂ) (q : ℂ)
    (n : Fin (N - 1) → ℤ) : ℂ :=
  ∏ j : Fin (N - 1),
    x ⟨j.1 + 1, by omega⟩ ^ (-(n j)) * q ^ (n j * (n j + 1) / 2) /
      QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩)

private lemma midProd_def {N : ℕ} (x : Fin (N + 1) → ℂ) (q : ℂ) (n : Fin (N - 1) → ℤ) :
    midProd x q n = ∏ j : Fin (N - 1),
      x ⟨j.1 + 1, by omega⟩ ^ (-(n j)) * q ^ (n j * (n j + 1) / 2) /
        QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩) := by
  rw [midProd]

private lemma fMulti_one_term_eq {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (a q : ℂ)
    (hq0 : q ≠ 0) (n : Fin (N - 1) → ℤ) (m : ℤ) :
    (TauCeti.qPochhammerInf (-a * x 0 * q ^ intSum (finSnocIntEquiv hN (n, m))) q /
        TauCeti.qPochhammerInf (-x 0 * q ^ intSum (finSnocIntEquiv hN (n, m))) q) *
      ∏ j : Fin N, x (Fin.succ j) ^ (-(finSnocIntEquiv hN (n, m) j)) *
        q ^ (finSnocIntEquiv hN (n, m) j * (finSnocIntEquiv hN (n, m) j + 1) / 2) /
          QCalculus.qThetaSeries q (x (Fin.succ j)) =
      midProd x q n *
        ((TauCeti.qPochhammerInf (-a * (x 0 * q ^ intSum n) * q ^ m) q /
            TauCeti.qPochhammerInf (-(x 0 * q ^ intSum n) * q ^ m) q) *
          (x ⟨N, by omega⟩ ^ (-m) * q ^ (m * (m + 1) / 2) /
            QCalculus.qThetaSeries q (x ⟨N, by omega⟩))) := by
  rw [intSum_finSnocIntEquiv hN, prod_fin_eq_init_mul_last hN, midProd_def]
  have h1 : -a * x 0 * q ^ (intSum n + m) = -a * (x 0 * q ^ intSum n) * q ^ m := by
    rw [zpow_add₀ hq0]; ring
  have h2 : -x 0 * q ^ (intSum n + m) = -(x 0 * q ^ intSum n) * q ^ m := by
    rw [zpow_add₀ hq0]; ring
  have hprod : ∏ j : Fin (N - 1),
      x (Fin.succ ⟨j.1, by omega⟩) ^ (-(finSnocIntEquiv hN (n, m) ⟨j.1, by omega⟩)) *
        q ^ (finSnocIntEquiv hN (n, m) ⟨j.1, by omega⟩ *
          (finSnocIntEquiv hN (n, m) ⟨j.1, by omega⟩ + 1) / 2) /
          QCalculus.qThetaSeries q (x (Fin.succ ⟨j.1, by omega⟩)) =
      ∏ j : Fin (N - 1),
        x ⟨j.1 + 1, by omega⟩ ^ (-(n j)) * q ^ (n j * (n j + 1) / 2) /
          QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [finSnocIntEquiv_init]; rfl
  have hlast_idx : (Fin.succ ⟨N - 1, by omega⟩ : Fin (N + 1)) = ⟨N, by omega⟩ := by
    apply Fin.ext; simp; omega
  rw [h1, h2, hprod, finSnocIntEquiv_last, hlast_idx]; ring

private lemma fMulti_one_tsum_m {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (a q : ℂ)
    (hq0 : q ≠ 0) (n : Fin (N - 1) → ℤ) :
    (∑' m : ℤ,
      (TauCeti.qPochhammerInf (-a * x 0 * q ^ intSum (finSnocIntEquiv hN (n, m))) q /
          TauCeti.qPochhammerInf (-x 0 * q ^ intSum (finSnocIntEquiv hN (n, m))) q) *
        ∏ j : Fin N, x (Fin.succ j) ^ (-(finSnocIntEquiv hN (n, m) j)) *
          q ^ (finSnocIntEquiv hN (n, m) j * (finSnocIntEquiv hN (n, m) j + 1) / 2) /
            QCalculus.qThetaSeries q (x (Fin.succ j))) =
      midProd x q n * fMulti ![x 0 * q ^ intSum n, x ⟨N, by omega⟩] a q := by
  rw [tsum_congr (fMulti_one_term_eq hN x a q hq0 n), tsum_mul_left, fMulti_fin_one_eq]

private lemma summable_fMulti_one_outer {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (a : ℂ)
    {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : ∀ k : ℤ, -x 0 * q ^ k ≠ 1)
    (hx_ne : ∀ j : Fin N, x (Fin.succ j) ≠ 0) :
    Summable fun n : Fin (N - 1) → ℤ ↦
      midProd x q n * fMulti ![x 0 * q ^ intSum n, x ⟨N, by omega⟩] a q := by
  have hs := (finSnocIntEquiv hN).summable_iff.mpr (summable_fMulti (a := a) hq hq0 hx0 hx_ne)
  exact hs.prod.congr fun n ↦ fMulti_one_tsum_m hN x a q hq0 n

private lemma sum_tri_add_intSum_tri {N : ℕ} (n : Fin (N - 1) → ℤ) :
    (∑ j : Fin (N - 1), n j * (n j + 1) / 2) + intSum n * (intSum n - 1) / 2 =
      ((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2) / 2 := by
  have h2 : ((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2) =
      2 * ((∑ j : Fin (N - 1), n j * (n j + 1) / 2) + intSum n * (intSum n - 1) / 2) := by
    have hmul : ∀ m : ℤ, 2 * (m * (m + 1) / 2) = m * (m + 1) := fun m ↦
      Int.mul_ediv_cancel' (Int.even_mul_succ_self m).two_dvd
    have hmul' : 2 * (intSum n * (intSum n - 1) / 2) = intSum n * (intSum n - 1) :=
      Int.mul_ediv_cancel' (Int.even_mul_pred_self (intSum n)).two_dvd
    rw [mul_add, Finset.mul_sum]; simp_rw [hmul, hmul']
    have hsq : ∑ j : Fin (N - 1), n j * (n j + 1) = (∑ j : Fin (N - 1), n j ^ 2) + intSum n := by
      rw [intSum_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq]; ring
  rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma basicHypergeom_one_one_eq_f1SubShift {a q z : ℂ} (ha : a ≠ 0) (hq0 : q ≠ 0) :
    QCalculus.basicHypergeom ![q / a] ![0] q (a * z) =
      ∑' m : ℕ, (f1SubShiftCoeff a q m / TauCeti.qPochhammer q q m) * z ^ m := by
  rw [QCalculus.basicHypergeom_def]
  refine tsum_congr fun m ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left, mul_one]
  rw [show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) by norm_num, zpow_one,
    ← f1SubShiftCoeff_eq_qPochhammer ha hq0 m, mul_pow]
  ring

/-! ### Proposition 1: Fundamental Identities and $q$-Difference Equations for $f_N$ -/

/-- Proposition 1 (`prop: fN`, (2.21), `main.tex:1010-1011`): decomposition of $f_N$ as an
$(N - 1)$-fold bilateral sum of $f_1(x_0 q^{|n|}, x_N; a; q)$. -/
theorem fMulti_eq_tsum_fMulti_one {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (a : ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : ∀ k : ℤ, -x 0 * q ^ k ≠ 1)
    (hx_ne : ∀ j : Fin N, x (Fin.succ j) ≠ 0) :
    fMulti x a q =
      ∑' n : Fin (N - 1) → ℤ,
        (∏ j : Fin (N - 1),
          x ⟨j.1 + 1, by omega⟩ ^ (-(n j)) * q ^ (n j * (n j + 1) / 2) /
            QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩)) *
          fMulti ![x 0 * q ^ intSum n, x ⟨N, by omega⟩] a q := by
  have hs : Summable fun p : (Fin (N - 1) → ℤ) × ℤ ↦
      (TauCeti.qPochhammerInf (-a * x 0 * q ^ intSum (finSnocIntEquiv hN p)) q /
          TauCeti.qPochhammerInf (-x 0 * q ^ intSum (finSnocIntEquiv hN p)) q) *
        ∏ j : Fin N, x (Fin.succ j) ^ (-(finSnocIntEquiv hN p j)) *
          q ^ (finSnocIntEquiv hN p j * (finSnocIntEquiv hN p j + 1) / 2) /
            QCalculus.qThetaSeries q (x (Fin.succ j)) :=
    (finSnocIntEquiv hN).summable_iff.mpr (summable_fMulti (a := a) hq hq0 hx0 hx_ne)
  rw [fMulti_def, ← (finSnocIntEquiv hN).tsum_eq, hs.tsum_prod]
  refine tsum_congr fun n ↦ ?_
  rw [fMulti_one_tsum_m hN x a q hq0 n, midProd_def]

/-- Cleared version of Proposition 1 (`prop: fN`, (2.22), `main.tex:1013-1022`), valid for all
$a \in \mathbb{C}$ (including $a = 0$ and $a = q^{r+1}$), using the cleared numerator polynomials
`f1SubShiftCoeff`. -/
theorem fMulti_sub_shift_cleared {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (y a : ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hy : y ≠ 0) (hx_ne : ∀ j : Fin (N + 1), x j ≠ 0)
    (hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x j) ≠ 0)
    (hθyx₀ : QCalculus.qThetaSeries q (y / x 0) ≠ 0)
    (hθxNy : QCalculus.qThetaSeries q (x ⟨N, by omega⟩ * y) ≠ 0) :
    fMulti x a q -
        fMulti (Function.update (Function.update x 0 (x 0 * y⁻¹)) ⟨N, by omega⟩
          (x ⟨N, by omega⟩ * y)) a q =
      (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf a q *
          QCalculus.qThetaSeries q (-y) *
          QCalculus.qThetaSeries q (-((x ⟨N, by omega⟩ * y) / x 0)) /
        (QCalculus.qThetaSeries q (y / x 0) * QCalculus.qThetaSeries q (x ⟨N, by omega⟩ * y) *
          ∏ j : Fin (N + 1), QCalculus.qThetaSeries q (x j))) *
        ∑' n : Fin (N - 1) → ℤ,
          q ^ (((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2) / 2) *
            (∑' m : ℕ, (f1SubShiftCoeff a q m / TauCeti.qPochhammer q q m) *
              (x 0 * q ^ intSum n * x ⟨N, by omega⟩) ^ m) *
            ∏ j : Fin (N - 1),
              (-(x 0 * x ⟨N, by omega⟩ / x ⟨j.1 + 1, by omega⟩)) ^ (n j) := by
  let x' : Fin (N + 1) → ℂ :=
    Function.update (Function.update x 0 (x 0 * y⁻¹)) ⟨N, by omega⟩ (x ⟨N, by omega⟩ * y)
  have hN_ne0 : (⟨N, by omega⟩ : Fin (N + 1)) ≠ 0 := fin_val_ne (by dsimp; omega)
  have hx0_np : ∀ k : ℤ, -x 0 * q ^ k ≠ 1 :=
    no_pole_of_qThetaSeries hq hq0 (hx_ne 0) (hθx 0)
  have hx'0_eq : x' 0 = x 0 * y⁻¹ := by
    dsimp only [x']; rw [Function.update_of_ne hN_ne0.symm, Function.update_self]
  have hx'0_ne : x' 0 ≠ 0 := by rw [hx'0_eq]; exact mul_ne_zero (hx_ne 0) (inv_ne_zero hy)
  have hθx'0 : QCalculus.qThetaSeries q (x' 0) ≠ 0 := by
    rw [hx'0_eq]
    have hi := QCalculus.qThetaSeries_inv hq (div_ne_zero hy (hx_ne 0))
    rw [show (y / x 0)⁻¹ = x 0 * y⁻¹ by field_simp [hx_ne 0, hy]] at hi
    intro h0; rw [h0, mul_zero] at hi; exact hθyx₀ hi
  have hx'0_np : ∀ k : ℤ, -x' 0 * q ^ k ≠ 1 := no_pole_of_qThetaSeries hq hq0 hx'0_ne hθx'0
  have hx_succ_ne : ∀ j : Fin N, x (Fin.succ j) ≠ 0 := fun j ↦ hx_ne (Fin.succ j)
  have hx'_succ_ne : ∀ j : Fin N, x' (Fin.succ j) ≠ 0 := fun j ↦ by
    dsimp only [x']
    by_cases hj : Fin.succ j = ⟨N, by omega⟩
    · rw [hj, Function.update_self]; exact mul_ne_zero (hx_ne ⟨N, by omega⟩) hy
    · rw [Function.update_of_ne hj, Function.update_of_ne (Fin.succ_ne_zero j)]
      exact hx_ne (Fin.succ j)
  have hx'_mid : ∀ j : Fin (N - 1), x' ⟨j.1 + 1, by omega⟩ = x ⟨j.1 + 1, by omega⟩ := fun j ↦ by
    dsimp only [x']
    rw [Function.update_of_ne (fin_val_ne (by dsimp; omega)),
      Function.update_of_ne (fin_val_ne (by dsimp; omega))]
  have hx'N : x' ⟨N, by omega⟩ = x ⟨N, by omega⟩ * y := Function.update_self _ _ _
  have hs1 := summable_fMulti_one_outer hN x a hq hq0 hx0_np hx_succ_ne
  have hs2 := summable_fMulti_one_outer hN x' a hq hq0 hx'0_np hx'_succ_ne
  have hf1 := fMulti_eq_tsum_fMulti_one hN x a hq hq0 hx0_np hx_succ_ne
  have hf2 := fMulti_eq_tsum_fMulti_one hN x' a hq hq0 hx'0_np hx'_succ_ne
  simp_rw [← midProd_def] at hf1 hf2
  change fMulti x a q - fMulti x' a q = _
  rw [hf1, hf2, ← hs1.tsum_sub hs2, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hmid_congr : midProd x' q n = midProd x q n := by
    rw [midProd_def, midProd_def]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hx'_mid j]
  rw [hmid_congr, hx'0_eq, hx'N, ← mul_sub,
    show x 0 * y⁻¹ * q ^ intSum n = (x 0 * q ^ intSum n) * y⁻¹ by ring]
  set s : ℤ := intSum n
  have hx0s_ne : x 0 * q ^ s ≠ 0 := mul_ne_zero (hx_ne 0) (zpow_ne_zero s hq0)
  have hxN_ne : x ⟨N, by omega⟩ ≠ 0 := hx_ne ⟨N, by omega⟩
  have hθx0s : QCalculus.qThetaSeries q (x 0 * q ^ s) ≠ 0 :=
    qThetaSeries_mul_zpow_ne_zero hq hq0 (hx_ne 0) (hθx 0) s
  have hθyx0s : QCalculus.qThetaSeries q (y / (x 0 * q ^ s)) ≠ 0 := by
    rw [show y / (x 0 * q ^ s) = (y / x 0) * q ^ (-s) by
      rw [zpow_neg]; field_simp [hx_ne 0, zpow_ne_zero s hq0]]
    exact qThetaSeries_mul_zpow_ne_zero hq hq0 (div_ne_zero hy (hx_ne 0)) hθyx₀ (-s)
  rw [fMulti_one_sub_shift_cleared (x 0 * q ^ s) (x ⟨N, by omega⟩) y a hq hq0 hx0s_ne hxN_ne
    hy hθx0s (hθx ⟨N, by omega⟩) hθyx0s hθxNy]
  have hqθ_num : QCalculus.qThetaSeries q (-(x ⟨N, by omega⟩ * y / (x 0 * q ^ s))) =
      (-(x ⟨N, by omega⟩ * y / x 0)) ^ s * q ^ (-(s * (s + 1) / 2)) *
        QCalculus.qThetaSeries q (-((x ⟨N, by omega⟩ * y) / x 0)) := by
    have harg : -(x ⟨N, by omega⟩ * y / (x 0 * q ^ s)) =
        (-((x ⟨N, by omega⟩ * y) / x 0)) * q ^ (-s) := by
      rw [zpow_neg]; field_simp [hx_ne 0, zpow_ne_zero s hq0]
    have hmul := QCalculus.qThetaSeries_mul_zpow hq hq0
      (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hxN_ne hy) (hx_ne 0))) (-s)
    rw [neg_neg, show (-s) * (-s - 1) / 2 = s * (s + 1) / 2 by congr 1; ring] at hmul
    rw [harg, hmul]
  have hqθ_den1 : QCalculus.qThetaSeries q (x 0 * q ^ s) =
      x 0 ^ (-s) * q ^ (-(s * (s - 1) / 2)) * QCalculus.qThetaSeries q (x 0) :=
    QCalculus.qThetaSeries_mul_zpow hq hq0 (hx_ne 0) s
  have hqθ_den2 : QCalculus.qThetaSeries q (y / (x 0 * q ^ s)) =
      (y / x 0) ^ s * q ^ (-(s * (s + 1) / 2)) * QCalculus.qThetaSeries q (y / x 0) := by
    have harg : y / (x 0 * q ^ s) = (y / x 0) * q ^ (-s) := by
      rw [zpow_neg]; field_simp [hx_ne 0, zpow_ne_zero s hq0]
    have hmul := QCalculus.qThetaSeries_mul_zpow hq hq0 (div_ne_zero hy (hx_ne 0)) (-s)
    rw [neg_neg, show (-s) * (-s - 1) / 2 = s * (s + 1) / 2 by congr 1; ring] at hmul
    rw [harg, hmul]
  have hpow_z : (-(x ⟨N, by omega⟩ * y / x 0)) ^ s / (x 0 ^ (-s) * (y / x 0) ^ s) =
      (-x 0 * x ⟨N, by omega⟩) ^ s := by
    have heq : -(x ⟨N, by omega⟩ * y / x 0) = (-x 0 * x ⟨N, by omega⟩) * (x 0)⁻¹ * (y / x 0) := by
      field_simp [hx_ne 0]
    rw [heq, mul_zpow, mul_zpow, zpow_neg, inv_zpow]
    field_simp [zpow_ne_zero s (div_ne_zero hy (hx_ne 0)), zpow_ne_zero s (hx_ne 0)]
  have hθ_prod : (∏ j : Fin (N + 1), QCalculus.qThetaSeries q (x j)) =
      QCalculus.qThetaSeries q (x 0) *
        (∏ j : Fin (N - 1), QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩)) *
          QCalculus.qThetaSeries q (x ⟨N, by omega⟩) := by
    rw [Fin.prod_univ_succ, prod_fin_eq_init_mul_last hN]
    have hlast_idx : (Fin.succ ⟨N - 1, by omega⟩ : Fin (N + 1)) = ⟨N, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hlast_idx]
    have hsub : ∏ j : Fin (N - 1), QCalculus.qThetaSeries q (x (Fin.succ ⟨j.1, by omega⟩)) =
        ∏ j : Fin (N - 1), QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩) := rfl
    rw [hsub, mul_assoc]
  have hmid_split : midProd x q n =
      ((∏ j : Fin (N - 1), x ⟨j.1 + 1, by omega⟩ ^ (-(n j))) *
        q ^ (∑ j : Fin (N - 1), n j * (n j + 1) / 2)) /
          ∏ j : Fin (N - 1), QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩) := by
    rw [midProd_def, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      prod_zpow_eq_zpow_sum Finset.univ hq0]
  have hx_prod_split : (-x 0 * x ⟨N, by omega⟩) ^ s *
      (∏ j : Fin (N - 1), x ⟨j.1 + 1, by omega⟩ ^ (-(n j))) =
      ∏ j : Fin (N - 1), (-(x 0 * x ⟨N, by omega⟩ / x ⟨j.1 + 1, by omega⟩)) ^ (n j) := by
    have hprod_s : (-x 0 * x ⟨N, by omega⟩) ^ s =
        ∏ j : Fin (N - 1), (-x 0 * x ⟨N, by omega⟩) ^ (n j) := by
      dsimp only [s]; rw [intSum_def]
      exact (prod_zpow_eq_zpow_sum Finset.univ (mul_ne_zero (neg_ne_zero.mpr (hx_ne 0)) hxN_ne)
        n).symm
    rw [hprod_s, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    conv_rhs =>
      rw [show -(x 0 * x ⟨N, by omega⟩ / x ⟨j.1 + 1, by omega⟩) =
        (-x 0 * x ⟨N, by omega⟩) * (x ⟨j.1 + 1, by omega⟩)⁻¹ by ring,
        mul_zpow, inv_zpow, ← zpow_neg]
  have hq_quad : q ^ (∑ j : Fin (N - 1), n j * (n j + 1) / 2) * q ^ (s * (s - 1) / 2) =
      q ^ (((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2) / 2) := by
    rw [← zpow_add₀ hq0]; congr 1; exact sum_tri_add_intSum_tri n
  have hθ_mid_ne : (∏ j : Fin (N - 1), QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hθx ⟨j.1 + 1, by omega⟩
  have hq_exp_ne1 : q ^ (-(s * (s + 1) / 2)) ≠ 0 := zpow_ne_zero _ hq0
  have hq_exp_ne2 : q ^ (-(s * (s - 1) / 2)) ≠ 0 := zpow_ne_zero _ hq0
  have hq_exp_ne3 : q ^ (s * (s - 1) / 2) ≠ 0 := zpow_ne_zero _ hq0
  rw [hqθ_num, hqθ_den1, hqθ_den2, hmid_split]
  set P₀ := TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf a q *
    QCalculus.qThetaSeries q (-y) * QCalculus.qThetaSeries q (-((x ⟨N, by omega⟩ * y) / x 0))
  set D₀ := QCalculus.qThetaSeries q (y / x 0) * QCalculus.qThetaSeries q (x ⟨N, by omega⟩ * y)
  set S_in := ∑' m : ℕ, (f1SubShiftCoeff a q m / TauCeti.qPochhammer q q m) *
    (x 0 * q ^ s * x ⟨N, by omega⟩) ^ m
  have h_red :
      TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf a q *
          QCalculus.qThetaSeries q (-y) *
          ((-(x ⟨N, by omega⟩ * y / x 0)) ^ s * q ^ (-(s * (s + 1) / 2)) *
            QCalculus.qThetaSeries q (-((x ⟨N, by omega⟩ * y) / x 0))) /
        ((x 0 ^ (-s) * q ^ (-(s * (s - 1) / 2)) * QCalculus.qThetaSeries q (x 0)) *
          QCalculus.qThetaSeries q (x ⟨N, by omega⟩) *
          ((y / x 0) ^ s * q ^ (-(s * (s + 1) / 2)) * QCalculus.qThetaSeries q (y / x 0)) *
          QCalculus.qThetaSeries q (x ⟨N, by omega⟩ * y)) =
      (P₀ / (D₀ * QCalculus.qThetaSeries q (x 0) * QCalculus.qThetaSeries q (x ⟨N, by omega⟩))) *
        ((-x 0 * x ⟨N, by omega⟩) ^ s * q ^ (s * (s - 1) / 2)) := by
    rw [← hpow_z, zpow_neg _ (s * (s - 1) / 2)]
    dsimp only [P₀, D₀]
    field_simp [hθx 0, hθx ⟨N, by omega⟩, hθyx₀, hθxNy, hq_exp_ne1, hq_exp_ne2, hq_exp_ne3,
      zpow_ne_zero s (hx_ne 0), zpow_ne_zero s (div_ne_zero hy (hx_ne 0))]
  rw [h_red]
  set M_x := ∏ j : Fin (N - 1), x ⟨j.1 + 1, by omega⟩ ^ (-(n j))
  set M_θ := ∏ j : Fin (N - 1), QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩)
  have h_rearr :
      (M_x * q ^ (∑ j : Fin (N - 1), n j * (n j + 1) / 2) / M_θ) *
        ((P₀ / (D₀ * QCalculus.qThetaSeries q (x 0) *
            QCalculus.qThetaSeries q (x ⟨N, by omega⟩))) *
          ((-x 0 * x ⟨N, by omega⟩) ^ s * q ^ (s * (s - 1) / 2)) * S_in) =
      (P₀ / (D₀ * (QCalculus.qThetaSeries q (x 0) * M_θ *
          QCalculus.qThetaSeries q (x ⟨N, by omega⟩)))) *
        ((q ^ (∑ j : Fin (N - 1), n j * (n j + 1) / 2) * q ^ (s * (s - 1) / 2)) * S_in *
          ((-x 0 * x ⟨N, by omega⟩) ^ s * M_x)) := by
    field_simp [hθx 0, hθx ⟨N, by omega⟩, hθyx₀, hθxNy, hθ_mid_ne]
  rw [h_rearr, ← hθ_prod, hq_quad, hx_prod_split]

/-- Proposition 1 (`prop: fN`, (2.22), `main.tex:1013-1022`): difference identity for $f_N$ under
simultaneous opposite shifts of $x_0$ and $x_N$ in terms of ${}_1\phi_1(q/a; 0; q; a x_0 x_N
q^{|n|})$. -/
theorem fMulti_sub_shift {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (y a : ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) (hqa : TauCeti.qPochhammerInf (q / a) q ≠ 0)
    (hy : y ≠ 0) (hx_ne : ∀ j : Fin (N + 1), x j ≠ 0)
    (hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x j) ≠ 0)
    (hθyx₀ : QCalculus.qThetaSeries q (y / x 0) ≠ 0)
    (hθxNy : QCalculus.qThetaSeries q (x ⟨N, by omega⟩ * y) ≠ 0) :
    fMulti x a q -
        fMulti (Function.update (Function.update x 0 (x 0 * y⁻¹)) ⟨N, by omega⟩
          (x ⟨N, by omega⟩ * y)) a q =
      (TauCeti.qPochhammerInf q q * QCalculus.qThetaSeries q (-a) *
          QCalculus.qThetaSeries q (-y) *
          QCalculus.qThetaSeries q (-((x ⟨N, by omega⟩ * y) / x 0)) /
        (TauCeti.qPochhammerInf (q / a) q * QCalculus.qThetaSeries q (y / x 0) *
          QCalculus.qThetaSeries q (x ⟨N, by omega⟩ * y) *
          ∏ j : Fin (N + 1), QCalculus.qThetaSeries q (x j))) *
        ∑' n : Fin (N - 1) → ℤ,
          q ^ (((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2) / 2) *
            QCalculus.basicHypergeom ![q / a] ![0] q
              (a * x 0 * x ⟨N, by omega⟩ * q ^ intSum n) *
            ∏ j : Fin (N - 1),
              (-(x 0 * x ⟨N, by omega⟩ / x ⟨j.1 + 1, by omega⟩)) ^ (n j) := by
  rw [fMulti_sub_shift_cleared hN x y a hq hq0 hy hx_ne hθx hθyx₀ hθxNy]
  have hθa := QCalculus.qThetaSeries_eq_tripleProduct hq (neg_ne_zero.mpr ha)
  rw [neg_neg, show -q / -a = q / a by field_simp [ha]] at hθa
  have hpre : TauCeti.qPochhammerInf q q * QCalculus.qThetaSeries q (-a) /
      TauCeti.qPochhammerInf (q / a) q =
      TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf a q := by
    rw [hθa]; field_simp [hqa]
  have hser : ∀ n : Fin (N - 1) → ℤ,
      QCalculus.basicHypergeom ![q / a] ![0] q (a * x 0 * x ⟨N, by omega⟩ * q ^ intSum n) =
        ∑' m : ℕ, (f1SubShiftCoeff a q m / TauCeti.qPochhammer q q m) *
          (x 0 * q ^ intSum n * x ⟨N, by omega⟩) ^ m := fun n ↦ by
    rw [show a * x 0 * x ⟨N, by omega⟩ * q ^ intSum n =
      a * (x 0 * q ^ intSum n * x ⟨N, by omega⟩) by ring]
    exact basicHypergeom_one_one_eq_f1SubShift ha hq0
  simp_rw [hser]
  congr 1; rw [← hpre]
  have hθ_prod_ne : (∏ j : Fin (N + 1), QCalculus.qThetaSeries q (x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hθx j
  field_simp [hqa, hθyx₀, hθxNy, hθ_prod_ne]

private lemma fMulti_perm_tail {N : ℕ} (x : Fin (N + 1) → ℂ) (a q : ℂ)
    (τ : Equiv.Perm (Fin N)) :
    fMulti (x ∘ Equiv.Perm.decomposeFin.symm (0, τ)) a q = fMulti x a q := by
  rw [fMulti_def, fMulti_def]
  let e : (Fin N → ℤ) ≃ (Fin N → ℤ) :=
    { toFun := fun n ↦ n ∘ τ
      invFun := fun n ↦ n ∘ τ.symm
      left_inv := fun n ↦ by ext j; simp
      right_inv := fun n ↦ by ext j; simp }
  rw [← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk, Function.comp_apply]
  have hint : intSum (n ∘ τ) = intSum n := by
    rw [intSum_def, intSum_def]; exact Equiv.sum_comp τ n
  have hzero : Equiv.Perm.decomposeFin.symm (0, τ) 0 = 0 :=
    Equiv.Perm.decomposeFin_symm_apply_zero 0 τ
  have hterm : ∀ j : Fin N,
      Equiv.Perm.decomposeFin.symm (0, τ) (Fin.succ j) = Fin.succ (τ j) := fun j ↦ by
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  have hprod :
      (∏ j : Fin N,
        x (Equiv.Perm.decomposeFin.symm (0, τ) (Fin.succ j)) ^ (-(n (τ j))) *
          q ^ (n (τ j) * (n (τ j) + 1) / 2) /
            QCalculus.qThetaSeries q (x (Equiv.Perm.decomposeFin.symm (0, τ) (Fin.succ j)))) =
      ∏ j : Fin N,
        x (Fin.succ j) ^ (-(n j)) * q ^ (n j * (n j + 1) / 2) /
          QCalculus.qThetaSeries q (x (Fin.succ j)) := by
    simp_rw [hterm]
    exact Equiv.prod_comp τ fun i ↦
      x (Fin.succ i) ^ (-(n i)) * q ^ (n i * (n i + 1) / 2) /
        QCalculus.qThetaSeries q (x (Fin.succ i))
  rw [hint, hzero, hprod]

private lemma fMulti_swap_zero_last {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (a : ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx_ne : ∀ j : Fin (N + 1), x j ≠ 0)
    (hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x j) ≠ 0) :
    fMulti (x ∘ Equiv.swap 0 ⟨N, by omega⟩) a q = fMulti x a q := by
  have hy_ne : x 0 / x ⟨N, by omega⟩ ≠ 0 := div_ne_zero (hx_ne 0) (hx_ne ⟨N, by omega⟩)
  have hθyx0 : QCalculus.qThetaSeries q ((x 0 / x ⟨N, by omega⟩) / x 0) ≠ 0 := by
    rw [show (x 0 / x ⟨N, by omega⟩) / x 0 = (x ⟨N, by omega⟩)⁻¹ by field_simp [hx_ne 0]]
    exact qThetaSeries_inv_ne_zero hq (hx_ne ⟨N, by omega⟩) (hθx ⟨N, by omega⟩)
  have hθxNy : QCalculus.qThetaSeries q (x ⟨N, by omega⟩ * (x 0 / x ⟨N, by omega⟩)) ≠ 0 := by
    rw [mul_div_cancel₀ _ (hx_ne ⟨N, by omega⟩)]; exact hθx 0
  have h := fMulti_sub_shift_cleared hN x (x 0 / x ⟨N, by omega⟩) a hq hq0 hy_ne hx_ne hθx
    hθyx0 hθxNy
  rw [show -((x ⟨N, by omega⟩ * (x 0 / x ⟨N, by omega⟩)) / x 0) = -1 by
    field_simp [hx_ne 0, hx_ne ⟨N, by omega⟩], QCalculus.qThetaSeries_neg_one hq] at h
  simp only [mul_zero, zero_div, zero_mul] at h
  have hupd :
      Function.update (Function.update x 0 (x 0 * (x 0 / x ⟨N, by omega⟩)⁻¹))
        ⟨N, by omega⟩ (x ⟨N, by omega⟩ * (x 0 / x ⟨N, by omega⟩)) =
      x ∘ Equiv.swap 0 ⟨N, by omega⟩ := by
    ext j; dsimp only [Function.comp_apply]
    by_cases hjN : j = ⟨N, by omega⟩
    · subst hjN
      rw [Function.update_self, Equiv.swap_apply_right, mul_div_cancel₀ _ (hx_ne ⟨N, by omega⟩)]
    · rw [Function.update_of_ne hjN]
      by_cases hj0 : j = 0
      · subst hj0; rw [Function.update_self, Equiv.swap_apply_left]
        field_simp [hx_ne 0, hx_ne ⟨N, by omega⟩]
      · rw [Function.update_of_ne hj0, Equiv.swap_apply_of_ne_of_ne hj0 hjN]
  rw [hupd] at h; exact (sub_eq_zero.mp h).symm

private lemma fMulti_swap_zero {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (a : ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx_ne : ∀ j : Fin (N + 1), x j ≠ 0)
    (hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x j) ≠ 0) (p : Fin (N + 1)) :
    fMulti (x ∘ Equiv.swap 0 p) a q = fMulti x a q := by
  refine Fin.cases (by simp) (fun j ↦ ?_) p
  let τ : Equiv.Perm (Fin N) := Equiv.swap j ⟨N - 1, by omega⟩
  let στ : Equiv.Perm (Fin (N + 1)) := Equiv.Perm.decomposeFin.symm (0, τ)
  have hN_succ : (⟨N, by omega⟩ : Fin (N + 1)) = Fin.succ ⟨N - 1, by omega⟩ := by
    apply Fin.ext; simp; omega
  have hN_ne0 : (⟨N, by omega⟩ : Fin (N + 1)) ≠ 0 := fin_val_ne (by dsimp; omega)
  have hστ0 : στ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 τ
  have hστs : ∀ i : Fin N, στ (Fin.succ i) = Fin.succ (τ i) := fun i ↦ by
    dsimp only [στ]
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  have hcomp : Equiv.swap (0 : Fin (N + 1)) (Fin.succ j) =
      στ * Equiv.swap (0 : Fin (N + 1)) ⟨N, by omega⟩ * στ := by
    refine Equiv.ext fun k ↦ ?_
    cases k using Fin.cases with
    | zero =>
      have hL : Equiv.swap (0 : Fin (N + 1)) (Fin.succ j) 0 = Fin.succ j :=
        Equiv.swap_apply_left _ _
      have hR : (στ * Equiv.swap (0 : Fin (N + 1)) ⟨N, by omega⟩ * στ) 0 = Fin.succ j := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hστ0, Equiv.swap_apply_left, hN_succ,
          hστs]
        simp [τ]
      exact hL.trans hR.symm
    | succ i =>
      by_cases hij : i = j
      · subst hij
        have hL : Equiv.swap (0 : Fin (N + 1)) (Fin.succ i) (Fin.succ i) = 0 :=
          Equiv.swap_apply_right _ _
        have hR : (στ * Equiv.swap (0 : Fin (N + 1)) ⟨N, by omega⟩ * στ) (Fin.succ i) = 0 := by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hστs,
            show τ i = (⟨N - 1, by omega⟩ : Fin N) from Equiv.swap_apply_left _ _, ← hN_succ,
            Equiv.swap_apply_right, hστ0]
        exact hL.trans hR.symm
      · by_cases hiN : i = ⟨N - 1, by omega⟩
        · subst hiN
          have hj_ne : Fin.succ j ≠ (⟨N, by omega⟩ : Fin (N + 1)) := by
            rw [hN_succ]; exact (Fin.succ_injective N).ne (Ne.symm hij)
          have hL : Equiv.swap (0 : Fin (N + 1)) (Fin.succ j) (Fin.succ ⟨N - 1, by omega⟩) =
              (⟨N, by omega⟩ : Fin (N + 1)) := by
            rw [← hN_succ, Equiv.swap_apply_of_ne_of_ne hN_ne0 hj_ne.symm]
          have hR : (στ * Equiv.swap (0 : Fin (N + 1)) ⟨N, by omega⟩ * στ)
              (Fin.succ ⟨N - 1, by omega⟩) = (⟨N, by omega⟩ : Fin (N + 1)) := by
            rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hστs,
              show τ ⟨N - 1, by omega⟩ = j from Equiv.swap_apply_right _ _,
              Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hj_ne, hστs,
              show τ j = (⟨N - 1, by omega⟩ : Fin N) from Equiv.swap_apply_left _ _, ← hN_succ]
          exact hL.trans hR.symm
        · have hτi : τ i = i := Equiv.swap_apply_of_ne_of_ne hij hiN
          have hiN' : Fin.succ i ≠ (⟨N, by omega⟩ : Fin (N + 1)) := by
            rw [hN_succ]; exact (Fin.succ_injective N).ne hiN
          have hij' : Fin.succ i ≠ Fin.succ j := (Fin.succ_injective N).ne hij
          have hL : Equiv.swap (0 : Fin (N + 1)) (Fin.succ j) (Fin.succ i) = Fin.succ i :=
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hij'
          have hR : (στ * Equiv.swap (0 : Fin (N + 1)) ⟨N, by omega⟩ * στ) (Fin.succ i) =
              Fin.succ i := by
            rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hστs, hτi,
              Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hiN', hστs, hτi]
          exact hL.trans hR.symm
  have hcomp_fun : x ∘ Equiv.swap 0 (Fin.succ j) =
      ((x ∘ στ) ∘ Equiv.swap 0 ⟨N, by omega⟩) ∘ στ := by
    ext k; rw [Function.comp_apply, hcomp, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; rfl
  rw [hcomp_fun, fMulti_perm_tail _ a q τ,
    fMulti_swap_zero_last hN (x ∘ στ) a hq hq0 (fun k ↦ hx_ne (στ k)) (fun k ↦ hθx (στ k)),
    fMulti_perm_tail x a q τ]

/-- Proposition 1 (`prop: fN`, (2.24), `main.tex:1030-1033`): full permutation symmetry
$f_N(x_{\sigma(0)}, \dots, x_{\sigma(N)}; a; q) = f_N(x_0, \dots, x_N; a; q)$ for any
$\sigma \in \mathfrak{S}_{N+1}$. -/
theorem fMulti_perm {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (a : ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx_ne : ∀ j : Fin (N + 1), x j ≠ 0)
    (hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x j) ≠ 0)
    (σ : Equiv.Perm (Fin (N + 1))) :
    fMulti (x ∘ σ) a q = fMulti x a q := by
  have hdec : σ = Equiv.Perm.decomposeFin.symm (Equiv.Perm.decomposeFin σ) :=
    (Equiv.Perm.decomposeFin.symm_apply_apply σ).symm
  set p := (Equiv.Perm.decomposeFin σ).1
  set e := (Equiv.Perm.decomposeFin σ).2
  have hprod : Equiv.Perm.decomposeFin.symm (p, e) =
      Equiv.swap 0 p * Equiv.Perm.decomposeFin.symm (0, e) := by
    refine Equiv.ext fun k ↦ ?_
    rw [Equiv.Perm.mul_apply]
    cases k using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.decomposeFin_symm_apply_succ,
        Equiv.swap_self, Equiv.refl_apply]
  have hcomp : x ∘ σ = (x ∘ Equiv.swap 0 p) ∘ Equiv.Perm.decomposeFin.symm (0, e) := by
    rw [hdec, show Equiv.Perm.decomposeFin σ = (p, e) from rfl, hprod]; ext k; rfl
  rw [hcomp, fMulti_perm_tail (x ∘ Equiv.swap 0 p) a q e,
    fMulti_swap_zero hN x a hq hq0 hx_ne hθx p]

private lemma fMulti_shift_zero_eq_last {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (a : ℂ)
    {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx_ne : ∀ j : Fin (N + 1), x j ≠ 0)
    (hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x j) ≠ 0) :
    fMulti (Function.update x 0 (x 0 * q)) a q =
      fMulti (Function.update x ⟨N, by omega⟩ (x ⟨N, by omega⟩ * q)) a q := by
  let x' : Fin (N + 1) → ℂ := Function.update x 0 (x 0 * q)
  have hN_ne0 : (⟨N, by omega⟩ : Fin (N + 1)) ≠ 0 := fin_val_ne (by dsimp; omega)
  have hx'_ne : ∀ j : Fin (N + 1), x' j ≠ 0 := fun j ↦ by
    dsimp only [x']
    by_cases hj : j = 0
    · subst hj; rw [Function.update_self]; exact mul_ne_zero (hx_ne 0) hq0
    · rw [Function.update_of_ne hj]; exact hx_ne j
  have hθx' : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x' j) ≠ 0 := fun j ↦ by
    dsimp only [x']
    by_cases hj : j = 0
    · subst hj; rw [Function.update_self]
      exact qThetaSeries_mul_q_ne_zero hq hq0 (hx_ne 0) (hθx 0)
    · rw [Function.update_of_ne hj]; exact hθx j
  have hθqx'0 : QCalculus.qThetaSeries q (q / x' 0) ≠ 0 := by
    rw [qThetaSeries_q_div_eq hq hq0 (hx'_ne 0)]; exact hθx' 0
  have hθx'Nq : QCalculus.qThetaSeries q (x' ⟨N, by omega⟩ * q) ≠ 0 :=
    qThetaSeries_mul_q_ne_zero hq hq0 (hx'_ne ⟨N, by omega⟩) (hθx' ⟨N, by omega⟩)
  have h := fMulti_sub_shift_cleared hN x' q a hq hq0 hq0 hx'_ne hθx' hθqx'0 hθx'Nq
  have hnegq : QCalculus.qThetaSeries q (-q) = 0 := by
    have hm := QCalculus.qThetaSeries_mul_q hq hq0 (by norm_num : (-1 : ℂ) ≠ 0)
    simpa [QCalculus.qThetaSeries_neg_one hq] using hm.symm
  rw [hnegq] at h; simp only [mul_zero, zero_mul, zero_div] at h
  have hupd :
      Function.update (Function.update x' 0 (x' 0 * q⁻¹)) ⟨N, by omega⟩ (x' ⟨N, by omega⟩ * q) =
        Function.update x ⟨N, by omega⟩ (x ⟨N, by omega⟩ * q) := by
    ext j; dsimp only [x']
    by_cases hjN : j = ⟨N, by omega⟩
    · subst hjN; rw [Function.update_self, Function.update_self, Function.update_of_ne hN_ne0]
    · rw [Function.update_of_ne hjN, Function.update_of_ne hjN]
      by_cases hj0 : j = 0
      · subst hj0; rw [Function.update_self, Function.update_self]; field_simp [hq0]
      · rw [Function.update_of_ne hj0, Function.update_of_ne hj0]
  rw [hupd] at h; exact sub_eq_zero.mp h

/-- Proposition 1 (`prop: fN`, (2.23), `main.tex:1024-1028`): invariance of $q$-shifts across
coordinates, $T_{x_r} f_N = T_{x_s} f_N$ for all $r, s \in \{0, \dots, N\}$. -/
theorem fMulti_shift_eq_shift {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (a : ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx_ne : ∀ j : Fin (N + 1), x j ≠ 0)
    (hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x j) ≠ 0) (r s : Fin (N + 1)) :
    fMulti (Function.update x r (x r * q)) a q =
      fMulti (Function.update x s (x s * q)) a q := by
  have hshift_zero : ∀ t : Fin (N + 1),
      fMulti (Function.update x t (x t * q)) a q =
        fMulti (Function.update x 0 (x 0 * q)) a q := fun t ↦ by
    by_cases ht0 : t = 0
    · subst ht0; rfl
    · let σ : Equiv.Perm (Fin (N + 1)) := Equiv.swap t ⟨N, by omega⟩
      have hN_ne0 : (⟨N, by omega⟩ : Fin (N + 1)) ≠ 0 := fin_val_ne (by dsimp; omega)
      have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm ht0) hN_ne0.symm
      have hσN : σ ⟨N, by omega⟩ = t := Equiv.swap_apply_right _ _
      have hupd1 : (Function.update x t (x t * q)) ∘ σ =
          Function.update (x ∘ σ) ⟨N, by omega⟩ ((x ∘ σ) ⟨N, by omega⟩ * q) := by
        ext j; dsimp only [Function.comp_apply]
        by_cases hj : j = ⟨N, by omega⟩
        · subst hj; rw [Function.update_self, hσN, Function.update_self]
        · rw [Function.update_of_ne hj,
            Function.update_of_ne fun h ↦ hj (σ.injective (h.trans hσN.symm))]; rfl
      have hupd2 : (Function.update x 0 (x 0 * q)) ∘ σ =
          Function.update (x ∘ σ) 0 ((x ∘ σ) 0 * q) := by
        ext j; dsimp only [Function.comp_apply]
        by_cases hj : j = 0
        · subst hj; rw [Function.update_self, hσ0, Function.update_self]
        · rw [Function.update_of_ne hj,
            Function.update_of_ne fun h ↦ hj (σ.injective (h.trans hσ0.symm))]; rfl
      have hne_upd : ∀ (u : Fin (N + 1) → ℂ) (k : Fin (N + 1)),
          (∀ j, u j ≠ 0) → ∀ j, Function.update u k (u k * q) j ≠ 0 := fun u k hu j ↦ by
        by_cases hjk : j = k
        · subst hjk; rw [Function.update_self]; exact mul_ne_zero (hu j) hq0
        · rw [Function.update_of_ne hjk]; exact hu j
      have hθ_upd : ∀ (u : Fin (N + 1) → ℂ) (k : Fin (N + 1)),
          (∀ j, u j ≠ 0) → (∀ j, QCalculus.qThetaSeries q (u j) ≠ 0) →
          ∀ j, QCalculus.qThetaSeries q (Function.update u k (u k * q) j) ≠ 0 :=
        fun u k hu hθu j ↦ by
          by_cases hjk : j = k
          · subst hjk; rw [Function.update_self]
            exact qThetaSeries_mul_q_ne_zero hq hq0 (hu j) (hθu j)
          · rw [Function.update_of_ne hjk]; exact hθu j
      have hp1 := fMulti_perm hN (Function.update x t (x t * q)) a hq hq0
        (hne_upd x t hx_ne) (hθ_upd x t hx_ne hθx) σ
      have hp2 := fMulti_perm hN (Function.update x 0 (x 0 * q)) a hq hq0
        (hne_upd x 0 hx_ne) (hθ_upd x 0 hx_ne hθx) σ
      have h0N := fMulti_shift_zero_eq_last hN (x ∘ σ) a hq hq0
        (fun j ↦ hx_ne (σ j)) (fun j ↦ hθx (σ j))
      rw [← hp1, hupd1, ← h0N, ← hupd2, hp2]
  exact (hshift_zero r).trans (hshift_zero s).symm

/-- Proposition 1 (`prop: fN`, (2.25), `main.tex:1034-1039`): inversion identity
$f_N(x_0, \dots, x_N; a; q) =
\frac{\prod_{j=0}^N \theta_q(a x_j)}{\prod_{j=0}^N \theta_q(x_j)}
f_N(q/(a x_0), \dots, q/(a x_N); a; q)$. -/
theorem fMulti_inversion {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (a : ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) (hx_ne : ∀ j : Fin (N + 1), x j ≠ 0)
    (hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x j) ≠ 0)
    (hθax : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (a * x j) ≠ 0) :
    fMulti x a q =
      (∏ j : Fin (N + 1), QCalculus.qThetaSeries q (a * x j) / QCalculus.qThetaSeries q (x j)) *
        fMulti (fun j ↦ q / (a * x j)) a q := by
  let y : Fin (N + 1) → ℂ := fun j ↦ q / (a * x j)
  have hx0_np : ∀ k : ℤ, -x 0 * q ^ k ≠ 1 := no_pole_of_qThetaSeries hq hq0 (hx_ne 0) (hθx 0)
  have hy_ne : ∀ j : Fin (N + 1), y j ≠ 0 := fun j ↦ div_ne_zero hq0 (mul_ne_zero ha (hx_ne j))
  have hθy_eq : ∀ j : Fin (N + 1),
      QCalculus.qThetaSeries q (y j) = QCalculus.qThetaSeries q (a * x j) := fun j ↦
    qThetaSeries_q_div_eq hq hq0 (mul_ne_zero ha (hx_ne j))
  have hy0_np : ∀ k : ℤ, -y 0 * q ^ k ≠ 1 :=
    no_pole_of_qThetaSeries hq hq0 (hy_ne 0) (by rw [hθy_eq 0]; exact hθax 0)
  rw [fMulti_eq_tsum_fMulti_one hN x a hq hq0 hx0_np fun j ↦ hx_ne (Fin.succ j),
    fMulti_eq_tsum_fMulti_one hN y a hq hq0 hy0_np fun j ↦ hy_ne (Fin.succ j), ← tsum_mul_left]
  simp_rw [← midProd_def]
  nth_rw 2 [← (Equiv.neg (Fin (N - 1) → ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply]
  set s : ℤ := intSum n
  have hs_neg : intSum (-n) = -s := by
    dsimp only [s]; simp only [intSum_def, Pi.neg_apply, Finset.sum_neg_distrib]
  have hx0s_ne : x 0 * q ^ s ≠ 0 := mul_ne_zero (hx_ne 0) (zpow_ne_zero s hq0)
  have hθx0s : QCalculus.qThetaSeries q (x 0 * q ^ s) ≠ 0 :=
    qThetaSeries_mul_zpow_ne_zero hq hq0 (hx_ne 0) (hθx 0) s
  have hθax0s : QCalculus.qThetaSeries q (a * (x 0 * q ^ s)) ≠ 0 := by
    rw [show a * (x 0 * q ^ s) = (a * x 0) * q ^ s by ring]
    exact qThetaSeries_mul_zpow_ne_zero hq hq0 (mul_ne_zero ha (hx_ne 0)) (hθax 0) s
  have hf1_inv := fMulti_one_inversion (x 0 * q ^ s) (x ⟨N, by omega⟩) a hq hq0 ha hx0s_ne
    (hx_ne ⟨N, by omega⟩) hθx0s (hθx ⟨N, by omega⟩) hθax0s (hθax ⟨N, by omega⟩)
  have harg0 : y 0 * q ^ intSum (-n) = q / (a * (x 0 * q ^ s)) := by
    rw [hs_neg, zpow_neg]; dsimp only [y]; field_simp [ha, hx_ne 0, zpow_ne_zero s hq0]
  have hθ_ratio0 :
      QCalculus.qThetaSeries q (a * (x 0 * q ^ s)) / QCalculus.qThetaSeries q (x 0 * q ^ s) =
        a ^ (-s) * (QCalculus.qThetaSeries q (a * x 0) / QCalculus.qThetaSeries q (x 0)) := by
    rw [show a * (x 0 * q ^ s) = (a * x 0) * q ^ s by ring,
      QCalculus.qThetaSeries_mul_zpow hq hq0 (mul_ne_zero ha (hx_ne 0)) s,
      QCalculus.qThetaSeries_mul_zpow hq hq0 (hx_ne 0) s, mul_zpow]
    field_simp [zpow_ne_zero s ha, zpow_ne_zero s (hx_ne 0), zpow_ne_zero s hq0, hθx 0]
  have hprod_split :
      (∏ j : Fin (N + 1), QCalculus.qThetaSeries q (a * x j) / QCalculus.qThetaSeries q (x j)) =
      (QCalculus.qThetaSeries q (a * x 0) * QCalculus.qThetaSeries q (a * x ⟨N, by omega⟩) /
          (QCalculus.qThetaSeries q (x 0) * QCalculus.qThetaSeries q (x ⟨N, by omega⟩))) *
        ∏ j : Fin (N - 1),
          QCalculus.qThetaSeries q (a * x ⟨j.1 + 1, by omega⟩) /
            QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩) := by
    rw [Fin.prod_univ_succ, prod_fin_eq_init_mul_last hN]
    have hlast_idx : (Fin.succ ⟨N - 1, by omega⟩ : Fin (N + 1)) = ⟨N, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hlast_idx]
    have hsub : ∏ j : Fin (N - 1),
        QCalculus.qThetaSeries q (a * x (Fin.succ ⟨j.1, by omega⟩)) /
          QCalculus.qThetaSeries q (x (Fin.succ ⟨j.1, by omega⟩)) =
        ∏ j : Fin (N - 1),
          QCalculus.qThetaSeries q (a * x ⟨j.1 + 1, by omega⟩) /
            QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩) := rfl
    rw [hsub]; ring
  have hmid_rhs :
      (∏ j : Fin (N - 1),
        QCalculus.qThetaSeries q (a * x ⟨j.1 + 1, by omega⟩) /
          QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩)) *
      midProd y q (-n) = a ^ (-s) * midProd x q n := by
    have has : a ^ (-s) = ∏ j : Fin (N - 1), a ^ (-(n j)) := by
      dsimp only [s]; rw [intSum_def, ← Finset.sum_neg_distrib]
      exact (prod_zpow_eq_zpow_sum Finset.univ ha _).symm
    rw [midProd_def, midProd_def, ← Finset.prod_mul_distrib, has, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hθaxj := hθax ⟨j.1 + 1, by omega⟩
    have hq_exp : q ^ (n j) * q ^ ((-n j) * (-n j + 1) / 2) = q ^ (n j * (n j + 1) / 2) := by
      rw [← zpow_add₀ hq0]; congr 1
      have hid : n j * (n j + 1) = (-n j) * (-n j + 1) + 2 * n j := by ring
      rw [hid, Int.add_mul_ediv_left _ _ (by norm_num)]; ring
    rw [Pi.neg_apply, neg_neg, hθy_eq ⟨j.1 + 1, by omega⟩]
    dsimp only [y]
    rw [div_zpow, mul_zpow, zpow_neg]
    calc (QCalculus.qThetaSeries q (a * x ⟨j.1 + 1, by omega⟩) /
            QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩)) *
          (q ^ n j / (a ^ n j * x ⟨j.1 + 1, by omega⟩ ^ n j) * q ^ ((-n j) * (-n j + 1) / 2) /
            QCalculus.qThetaSeries q (a * x ⟨j.1 + 1, by omega⟩))
        = (a ^ n j)⁻¹ * (x ⟨j.1 + 1, by omega⟩ ^ n j)⁻¹ *
            (q ^ n j * q ^ ((-n j) * (-n j + 1) / 2)) /
            QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩) *
            (QCalculus.qThetaSeries q (a * x ⟨j.1 + 1, by omega⟩) /
              QCalculus.qThetaSeries q (a * x ⟨j.1 + 1, by omega⟩)) := by ring
      _ = _ := by rw [div_self hθaxj, mul_one, hq_exp, ← zpow_neg, ← zpow_neg]; ring
  rw [hf1_inv, harg0, hprod_split]
  set Q₀ := QCalculus.qThetaSeries q (a * x 0) * QCalculus.qThetaSeries q (a * x ⟨N, by omega⟩) /
    (QCalculus.qThetaSeries q (x 0) * QCalculus.qThetaSeries q (x ⟨N, by omega⟩))
  have h_coeff :
      QCalculus.qThetaSeries q (a * (x 0 * q ^ s)) *
          QCalculus.qThetaSeries q (a * x ⟨N, by omega⟩) /
          (QCalculus.qThetaSeries q (x 0 * q ^ s) * QCalculus.qThetaSeries q (x ⟨N, by omega⟩)) =
        a ^ (-s) * Q₀ := by
    rw [show QCalculus.qThetaSeries q (a * (x 0 * q ^ s)) *
          QCalculus.qThetaSeries q (a * x ⟨N, by omega⟩) /
        (QCalculus.qThetaSeries q (x 0 * q ^ s) * QCalculus.qThetaSeries q (x ⟨N, by omega⟩)) =
        (QCalculus.qThetaSeries q (a * (x 0 * q ^ s)) / QCalculus.qThetaSeries q (x 0 * q ^ s)) *
          (QCalculus.qThetaSeries q (a * x ⟨N, by omega⟩) /
            QCalculus.qThetaSeries q (x ⟨N, by omega⟩)) by ring, hθ_ratio0]
    dsimp only [Q₀]; ring
  rw [h_coeff]
  calc midProd x q n * (a ^ (-s) * Q₀ * fMulti ![q / (a * (x 0 * q ^ s)), y ⟨N, by omega⟩] a q)
      = Q₀ * (a ^ (-s) * midProd x q n) *
          fMulti ![q / (a * (x 0 * q ^ s)), y ⟨N, by omega⟩] a q := by ring
    _ = _ := by rw [← hmid_rhs]; ring

/-- Proposition 1 (`prop: fN`, (2.26), `main.tex:1043`): first-order $q$-difference equation
$[(1 - a) T_a + a T_{x_0} - 1] f_N = 0$. -/
theorem fMulti_qdiff_a_x0 {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (a : ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : ∀ k : ℤ, -x 0 * q ^ k ≠ 1)
    (hx_ne : ∀ j : Fin N, x (Fin.succ j) ≠ 0) :
    (1 - a) * fMulti x (a * q) q + a * fMulti (Function.update x 0 (x 0 * q)) a q -
        fMulti x a q = 0 := by
  let x' := Function.update x 0 (x 0 * q)
  have hx'0 : ∀ k : ℤ, -x' 0 * q ^ k ≠ 1 := by
    dsimp only [x']; rw [Function.update_self]; exact hx_mul_q_ne_one hq0 hx0
  have hx'_ne : ∀ j : Fin N, x' (Fin.succ j) ≠ 0 := fun j ↦ by
    dsimp only [x']; rw [Function.update_of_ne (Fin.succ_ne_zero j)]; exact hx_ne j
  have hs1 := (summable_fMulti_one_outer hN x (a * q) hq hq0 hx0 hx_ne).mul_left (1 - a)
  have hs2 := (summable_fMulti_one_outer hN x' a hq hq0 hx'0 hx'_ne).mul_left a
  have hs3 := summable_fMulti_one_outer hN x a hq hq0 hx0 hx_ne
  have hf1 := fMulti_eq_tsum_fMulti_one hN x (a * q) hq hq0 hx0 hx_ne
  have hf2 := fMulti_eq_tsum_fMulti_one hN x' a hq hq0 hx'0 hx'_ne
  have hf3 := fMulti_eq_tsum_fMulti_one hN x a hq hq0 hx0 hx_ne
  simp_rw [← midProd_def] at hf1 hf2 hf3
  rw [hf1, hf2, hf3, ← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2,
    ← (hs1.add hs2).tsum_sub hs3]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  have hmid : midProd x' q n = midProd x q n := by
    rw [midProd_def, midProd_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [x']; rw [Function.update_of_ne (fin_val_ne (by dsimp; omega))]
  have hlast : x' ⟨N, by omega⟩ = x ⟨N, by omega⟩ := by
    dsimp only [x']; rw [Function.update_of_ne (fin_val_ne (by dsimp; omega))]
  have hx0_n : ∀ k : ℤ, -(x 0 * q ^ intSum n) * q ^ k ≠ 1 := fun k ↦ by
    rw [show -(x 0 * q ^ intSum n) * q ^ k = -x 0 * q ^ (intSum n + k) by
      rw [zpow_add₀ hq0]; ring]
    exact hx0 (intSum n + k)
  have hxN_ne : x ⟨N, by omega⟩ ≠ 0 := by
    have heq : (⟨N, by omega⟩ : Fin (N + 1)) = Fin.succ ⟨N - 1, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [heq]; exact hx_ne ⟨N - 1, by omega⟩
  have hx'0_val : x' 0 * q ^ intSum n = (x 0 * q ^ intSum n) * q := by
    dsimp only [x']; rw [Function.update_self]; ring
  rw [hmid, hlast, hx'0_val]
  linear_combination
    midProd x q n *
      fMulti_one_qdiff_4 (x 0 * q ^ intSum n) (x ⟨N, by omega⟩) a hq hq0 hx0_n hxN_ne

private lemma fMulti_shift_all_tail_to_zero {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (a : ℂ)
    {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hu_ne : ∀ j : Fin (N + 1), u j ≠ 0)
    (hθu : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (u j) ≠ 0) :
    fMulti (fun j : Fin (N + 1) ↦ if j = 0 then u 0 else u j * q) a q =
      fMulti (Function.update u 0 (u 0 * q ^ N)) a q := by
  let g : ℕ → Fin (N + 1) → ℂ := fun m j ↦
    if j = 0 then u 0 * q ^ (N - m) else if j.1 ≤ m then u j * q else u j
  have hg_step : ∀ m : ℕ, m < N → fMulti (g m) a q = fMulti (g (m + 1)) a q := fun m hm ↦ by
    let k : Fin (N + 1) := ⟨m + 1, by omega⟩
    let base : Fin (N + 1) → ℂ := Function.update (g (m + 1)) k (u k)
    have hk0 : k ≠ 0 := fin_val_ne (by dsimp [k]; omega)
    have hbase_ne : ∀ j : Fin (N + 1), base j ≠ 0 := fun j ↦ by
      dsimp only [base, g]
      by_cases hjk : j = k
      · subst hjk; rw [Function.update_self]; exact hu_ne k
      · rw [Function.update_of_ne hjk]
        split_ifs
        · exact mul_ne_zero (hu_ne 0) (pow_ne_zero _ hq0)
        · exact mul_ne_zero (hu_ne j) hq0
        · exact hu_ne j
    have hθbase : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (base j) ≠ 0 := fun j ↦ by
      dsimp only [base, g]
      by_cases hjk : j = k
      · subst hjk; rw [Function.update_self]; exact hθu k
      · rw [Function.update_of_ne hjk]
        split_ifs
        · simpa only [zpow_natCast] using
            qThetaSeries_mul_zpow_ne_zero hq hq0 (hu_ne 0) (hθu 0) ((N - (m + 1) : ℕ) : ℤ)
        · exact qThetaSeries_mul_q_ne_zero hq hq0 (hu_ne j) (hθu j)
        · exact hθu j
    have hgm_eq : g m = Function.update base 0 (base 0 * q) := by
      ext j; dsimp only [base]
      by_cases hj0 : j = 0
      · subst hj0; rw [Function.update_self, Function.update_of_ne hk0.symm]
        dsimp only [g]
        simp only [↓reduceIte, show N - m = (N - (m + 1)) + 1 by omega, pow_succ]; ring
      · rw [Function.update_of_ne hj0]
        by_cases hjk : j = k
        · subst hjk; rw [Function.update_self]; dsimp only [g]
          simp [hk0, show ¬ k.1 ≤ m by dsimp [k]; omega]
        · rw [Function.update_of_ne hjk]; dsimp only [g]
          have hj_val : j.1 ≠ m + 1 := fun hv ↦ hjk (Fin.ext hv)
          simp only [hj0, ↓reduceIte, show (j.1 ≤ m) ↔ (j.1 ≤ m + 1) by omega]
    have hgm1_eq : g (m + 1) = Function.update base k (base k * q) := by
      ext j; dsimp only [base]
      by_cases hjk : j = k
      · subst hjk; rw [Function.update_self, Function.update_self]; dsimp only [g]
        simp [hk0, show k.1 ≤ m + 1 by dsimp [k]; omega]
      · rw [Function.update_of_ne hjk, Function.update_of_ne hjk]
    rw [hgm_eq, hgm1_eq]
    exact fMulti_shift_eq_shift hN base a hq hq0 hbase_ne hθbase 0 k
  have hg_all : ∀ m : ℕ, m ≤ N → fMulti (g 0) a q = fMulti (g m) a q := fun m hm ↦ by
    induction m with
    | zero => rfl
    | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (hg_step m hm)
  have hg0_eq : g 0 = Function.update u 0 (u 0 * q ^ N) := by
    ext j; dsimp only [g]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · rw [Function.update_of_ne hj0]
      have hj_pos : 0 < j.1 := Fin.pos_of_ne_zero hj0
      simp [hj0, show ¬ j.1 ≤ 0 by omega]
  have hgN_eq : g N = fun j : Fin (N + 1) ↦ if j = 0 then u 0 else u j * q := by
    ext j; dsimp only [g]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp [hj0, Nat.le_of_lt_succ j.isLt]
  rw [← hgN_eq, ← hg0_eq]; exact (hg_all N le_rfl).symm

/-- Proposition 1 (`prop: fN`, (2.27), `main.tex:1048-1050`): order-$(N+1)$ $q$-difference
equation $[T_{x_0}^{N+1} - T_{x_0}^N + a X_N T_{x_0} - X_N] f_N = 0$. -/
theorem fMulti_qdiff_x0 {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (a : ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx_ne : ∀ j : Fin (N + 1), x j ≠ 0)
    (hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x j) ≠ 0) :
    fMulti (Function.update x 0 (x 0 * q ^ (N + 1))) a q -
        fMulti (Function.update x 0 (x 0 * q ^ N)) a q +
        a * prodX x * fMulti (Function.update x 0 (x 0 * q)) a q -
        prodX x * fMulti x a q = 0 := by
  let x' : Fin (N + 1) → ℂ := fun j ↦
    if j = 0 ∨ j = ⟨N, by omega⟩ then x j else x j * q
  let x2 : Fin (N + 1) → ℂ := Function.update x' ⟨N, by omega⟩ (x ⟨N, by omega⟩ * q ^ 2)
  let x1 : Fin (N + 1) → ℂ := Function.update x' ⟨N, by omega⟩ (x ⟨N, by omega⟩ * q)
  let xN1 : Fin (N + 1) → ℂ := Function.update x ⟨N, by omega⟩ (x ⟨N, by omega⟩ * q)
  have hN_ne0 : (⟨N, by omega⟩ : Fin (N + 1)) ≠ 0 := fin_val_ne (by dsimp; omega)
  have hx'0 : x' 0 = x 0 := by simp [x']
  have hx'_mid : ∀ j : Fin (N - 1), x' ⟨j.1 + 1, by omega⟩ = x ⟨j.1 + 1, by omega⟩ * q :=
    fun j ↦ by
      dsimp only [x']
      split_ifs with h
      · rcases h with h0 | hN' <;> exfalso
        · exact fin_val_ne (by dsimp; omega) h0
        · exact fin_val_ne (by dsimp; omega) hN'
      · rfl
  have hx0_np : ∀ k : ℤ, -x 0 * q ^ k ≠ 1 := no_pole_of_qThetaSeries hq hq0 (hx_ne 0) (hθx 0)
  have hx2_0 : x2 0 = x 0 := by dsimp only [x2]; rw [Function.update_of_ne hN_ne0.symm, hx'0]
  have hx1_0 : x1 0 = x 0 := by dsimp only [x1]; rw [Function.update_of_ne hN_ne0.symm, hx'0]
  have hx2_0_np : ∀ k : ℤ, -x2 0 * q ^ k ≠ 1 := by rw [hx2_0]; exact hx0_np
  have hx1_0_np : ∀ k : ℤ, -x1 0 * q ^ k ≠ 1 := by rw [hx1_0]; exact hx0_np
  have hxN1_0_np : ∀ k : ℤ, -xN1 0 * q ^ k ≠ 1 := by
    dsimp only [xN1]; rw [Function.update_of_ne hN_ne0.symm]; exact hx0_np
  have hx_succ_ne : ∀ j : Fin N, x (Fin.succ j) ≠ 0 := fun j ↦ hx_ne (Fin.succ j)
  have hx2_succ_ne : ∀ j : Fin N, x2 (Fin.succ j) ≠ 0 := fun j ↦ by
    dsimp only [x2]
    by_cases hj : Fin.succ j = ⟨N, by omega⟩
    · rw [hj, Function.update_self]; exact mul_ne_zero (hx_ne ⟨N, by omega⟩) (pow_ne_zero 2 hq0)
    · rw [Function.update_of_ne hj]; dsimp only [x']
      split_ifs <;> [exact hx_ne (Fin.succ j); exact mul_ne_zero (hx_ne (Fin.succ j)) hq0]
  have hx1_succ_ne : ∀ j : Fin N, x1 (Fin.succ j) ≠ 0 := fun j ↦ by
    dsimp only [x1]
    by_cases hj : Fin.succ j = ⟨N, by omega⟩
    · rw [hj, Function.update_self]; exact mul_ne_zero (hx_ne ⟨N, by omega⟩) hq0
    · rw [Function.update_of_ne hj]; dsimp only [x']
      split_ifs <;> [exact hx_ne (Fin.succ j); exact mul_ne_zero (hx_ne (Fin.succ j)) hq0]
  have hxN1_succ_ne : ∀ j : Fin N, xN1 (Fin.succ j) ≠ 0 := fun j ↦ by
    dsimp only [xN1]
    by_cases hj : Fin.succ j = ⟨N, by omega⟩
    · rw [hj, Function.update_self]; exact mul_ne_zero (hx_ne ⟨N, by omega⟩) hq0
    · rw [Function.update_of_ne hj]; exact hx_ne (Fin.succ j)
  have hs_x2 := summable_fMulti_one_outer hN x2 a hq hq0 hx2_0_np hx2_succ_ne
  have hs_x1 := summable_fMulti_one_outer hN x1 a hq hq0 hx1_0_np hx1_succ_ne
  have hs_xN1 := (summable_fMulti_one_outer hN xN1 a hq hq0 hxN1_0_np hxN1_succ_ne).mul_left
    (-a * prodX x)
  have hs_x := (summable_fMulti_one_outer hN x a hq hq0 hx0_np hx_succ_ne).mul_left (prodX x)
  have hmain_mid : fMulti x2 a q - fMulti x1 a q =
      (-a * prodX x) * fMulti xN1 a q + prodX x * fMulti x a q := by
    have hf2 := fMulti_eq_tsum_fMulti_one hN x2 a hq hq0 hx2_0_np hx2_succ_ne
    have hf1 := fMulti_eq_tsum_fMulti_one hN x1 a hq hq0 hx1_0_np hx1_succ_ne
    have hfN1 := fMulti_eq_tsum_fMulti_one hN xN1 a hq hq0 hxN1_0_np hxN1_succ_ne
    have hf0 := fMulti_eq_tsum_fMulti_one hN x a hq hq0 hx0_np hx_succ_ne
    simp_rw [← midProd_def] at hf2 hf1 hfN1 hf0
    rw [hf2, hf1, hfN1, hf0, ← tsum_mul_left, ← tsum_mul_left, ← hs_x2.tsum_sub hs_x1,
      ← hs_xN1.tsum_add hs_x]
    refine tsum_congr fun n ↦ ?_
    let xq : Fin (N + 1) → ℂ := fun j ↦ x j * q
    have hj_mid : ∀ j : Fin (N - 1),
        x2 ⟨j.1 + 1, by omega⟩ = xq ⟨j.1 + 1, by omega⟩ ∧
        x1 ⟨j.1 + 1, by omega⟩ = xq ⟨j.1 + 1, by omega⟩ ∧
        xN1 ⟨j.1 + 1, by omega⟩ = x ⟨j.1 + 1, by omega⟩ := fun j ↦ by
      have hjN : (⟨j.1 + 1, by omega⟩ : Fin (N + 1)) ≠ ⟨N, by omega⟩ :=
        fin_val_ne (by dsimp; omega)
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [x2, xq]; rw [Function.update_of_ne hjN, hx'_mid j]
      · dsimp only [x1, xq]; rw [Function.update_of_ne hjN, hx'_mid j]
      · dsimp only [xN1]; rw [Function.update_of_ne hjN]
    have hx2_N : x2 ⟨N, by omega⟩ = x ⟨N, by omega⟩ * q ^ 2 := Function.update_self _ _ _
    have hx1_N : x1 ⟨N, by omega⟩ = x ⟨N, by omega⟩ * q := Function.update_self _ _ _
    have hxN1_0 : xN1 0 = x 0 := by dsimp only [xN1]; rw [Function.update_of_ne hN_ne0.symm]
    have hxN1_N : xN1 ⟨N, by omega⟩ = x ⟨N, by omega⟩ * q := Function.update_self _ _ _
    set s : ℤ := intSum n
    have hx0s_ne : x 0 * q ^ s ≠ 0 := mul_ne_zero (hx_ne 0) (zpow_ne_zero s hq0)
    have hθx0s : QCalculus.qThetaSeries q (x 0 * q ^ s) ≠ 0 :=
      qThetaSeries_mul_zpow_ne_zero hq hq0 (hx_ne 0) (hθx 0) s
    have hxN_ne : x ⟨N, by omega⟩ ≠ 0 := hx_ne ⟨N, by omega⟩
    have hθxN : QCalculus.qThetaSeries q (x ⟨N, by omega⟩) ≠ 0 := hθx ⟨N, by omega⟩
    have hθxNq : QCalculus.qThetaSeries q (x ⟨N, by omega⟩ * q) ≠ 0 :=
      qThetaSeries_mul_q_ne_zero hq hq0 hxN_ne hθxN
    have hθxNq2 : QCalculus.qThetaSeries q (x ⟨N, by omega⟩ * q ^ 2) ≠ 0 := by
      rw [← zpow_natCast]; exact qThetaSeries_mul_zpow_ne_zero hq hq0 hxN_ne hθxN 2
    have hsymm2 := fMulti_one_symm (x 0 * q ^ s) (x ⟨N, by omega⟩ * q ^ 2) a hq hq0 hx0s_ne
      (mul_ne_zero hxN_ne (pow_ne_zero 2 hq0)) hθx0s hθxNq2
    have hsymm1 := fMulti_one_symm (x 0 * q ^ s) (x ⟨N, by omega⟩ * q) a hq hq0 hx0s_ne
      (mul_ne_zero hxN_ne hq0) hθx0s hθxNq
    have hsymm0 := fMulti_one_symm (x 0 * q ^ s) (x ⟨N, by omega⟩) a hq hq0 hx0s_ne hxN_ne
      hθx0s hθxN
    have hq5 := fMulti_one_qdiff_5 (x ⟨N, by omega⟩) (x 0 * q ^ s) a hq hq0
      (no_pole_of_qThetaSeries hq hq0 hxN_ne hθxN) hx0s_ne
    have hf1_diff :
        fMulti ![x 0 * q ^ s, x ⟨N, by omega⟩ * q ^ 2] a q -
          fMulti ![x 0 * q ^ s, x ⟨N, by omega⟩ * q] a q =
        -a * x ⟨N, by omega⟩ * (x 0 * q ^ s) *
            fMulti ![x 0 * q ^ s, x ⟨N, by omega⟩ * q] a q +
          x ⟨N, by omega⟩ * (x 0 * q ^ s) * fMulti ![x 0 * q ^ s, x ⟨N, by omega⟩] a q := by
      rw [hsymm2, hsymm1, hsymm0]; linear_combination hq5
    have hC_shift : midProd xq q n * q ^ s =
        (∏ j : Fin (N - 1), x ⟨j.1 + 1, by omega⟩) * midProd x q n := by
      have hqs : q ^ s = ∏ j : Fin (N - 1), q ^ (n j) := by
        dsimp only [s]; rw [intSum_def]
        exact (prod_zpow_eq_zpow_sum Finset.univ hq0 _).symm
      rw [midProd_def, midProd_def, hqs, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hxj_ne : x ⟨j.1 + 1, by omega⟩ ≠ 0 := hx_ne ⟨j.1 + 1, by omega⟩
      have hθxj : QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩) ≠ 0 :=
        hθx ⟨j.1 + 1, by omega⟩
      have hθq := QCalculus.qThetaSeries_mul_q hq hq0 hxj_ne
      have hq_cancel : q ^ (-(n j)) * q ^ (n j) = 1 := by
        rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
      dsimp only [xq]
      rw [mul_zpow, show QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩ * q) =
        (x ⟨j.1 + 1, by omega⟩)⁻¹ * QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩) by
        rw [hθq]; field_simp [hxj_ne]]
      calc x ⟨j.1 + 1, by omega⟩ ^ (-(n j)) * q ^ (-(n j)) * q ^ (n j * (n j + 1) / 2) /
            ((x ⟨j.1 + 1, by omega⟩)⁻¹ * QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩)) *
            q ^ n j
          = x ⟨j.1 + 1, by omega⟩ * (x ⟨j.1 + 1, by omega⟩ ^ (-(n j)) *
              (q ^ (-(n j)) * q ^ n j) * q ^ (n j * (n j + 1) / 2) /
              QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩)) := by
            field_simp [hxj_ne, hθxj]
        _ = _ := by rw [hq_cancel, mul_one]
    have hprodX : x ⟨N, by omega⟩ * x 0 * ∏ j : Fin (N - 1), x ⟨j.1 + 1, by omega⟩ =
        prodX x := by
      rw [prodX_def, Fin.prod_univ_succ, prod_fin_eq_init_mul_last hN]
      have hlast_idx : (Fin.succ ⟨N - 1, by omega⟩ : Fin (N + 1)) = ⟨N, by omega⟩ := by
        apply Fin.ext; simp; omega
      rw [hlast_idx]
      have hsub : ∏ j : Fin (N - 1), x (Fin.succ ⟨j.1, by omega⟩) =
          ∏ j : Fin (N - 1), x ⟨j.1 + 1, by omega⟩ := rfl
      rw [hsub]; ring
    have hprod_x2 : midProd x2 q n = midProd xq q n := by
      rw [midProd_def, midProd_def]; exact Finset.prod_congr rfl fun j _ ↦ by rw [(hj_mid j).1]
    have hprod_x1 : midProd x1 q n = midProd xq q n := by
      rw [midProd_def, midProd_def]; exact Finset.prod_congr rfl fun j _ ↦ by rw [(hj_mid j).2.1]
    have hprod_xN1 : midProd xN1 q n = midProd x q n := by
      rw [midProd_def, midProd_def]; exact Finset.prod_congr rfl fun j _ ↦ by rw [(hj_mid j).2.2]
    rw [hx2_0, hx1_0, hx2_N, hx1_N, hxN1_0, hxN1_N, hprod_x2, hprod_x1, hprod_xN1, ← mul_sub,
      hf1_diff]
    calc midProd xq q n * (-a * x ⟨N, by omega⟩ * (x 0 * q ^ s) *
            fMulti ![x 0 * q ^ s, x ⟨N, by omega⟩ * q] a q +
          x ⟨N, by omega⟩ * (x 0 * q ^ s) * fMulti ![x 0 * q ^ s, x ⟨N, by omega⟩] a q)
        = -a * (x ⟨N, by omega⟩ * x 0) * (midProd xq q n * q ^ s) *
            fMulti ![x 0 * q ^ s, x ⟨N, by omega⟩ * q] a q +
          (x ⟨N, by omega⟩ * x 0) * (midProd xq q n * q ^ s) *
            fMulti ![x 0 * q ^ s, x ⟨N, by omega⟩] a q := by ring
      _ = -a * (x ⟨N, by omega⟩ * x 0 * ∏ j : Fin (N - 1), x ⟨j.1 + 1, by omega⟩) *
            (midProd x q n * fMulti ![x 0 * q ^ s, x ⟨N, by omega⟩ * q] a q) +
          (x ⟨N, by omega⟩ * x 0 * ∏ j : Fin (N - 1), x ⟨j.1 + 1, by omega⟩) *
            (midProd x q n * fMulti ![x 0 * q ^ s, x ⟨N, by omega⟩] a q) := by
          rw [hC_shift]; ring
      _ = _ := by rw [hprodX]
  have hx1_tail : x1 = fun j : Fin (N + 1) ↦ if j = 0 then x 0 else x j * q := by
    ext j; dsimp only [x1]
    by_cases hjN : j = ⟨N, by omega⟩
    · subst hjN; rw [Function.update_self]; simp [hN_ne0]
    · rw [Function.update_of_ne hjN]; dsimp only [x']
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp [hj0, hjN]
  have hx1_eq : fMulti x1 a q = fMulti (Function.update x 0 (x 0 * q ^ N)) a q := by
    rw [hx1_tail]; exact fMulti_shift_all_tail_to_zero hN x a hq hq0 hx_ne hθx
  have hx2_tail : x2 = fun j : Fin (N + 1) ↦ if j = 0 then xN1 0 else xN1 j * q := by
    ext j; dsimp only [x2, xN1]
    by_cases hjN : j = ⟨N, by omega⟩
    · subst hjN; rw [Function.update_self, Function.update_self]
      by_cases h0 : (⟨N, by omega⟩ : Fin (N + 1)) = 0
      · exact absurd h0 hN_ne0
      · simp [h0]; ring
    · rw [Function.update_of_ne hjN, Function.update_of_ne hjN]
      by_cases hj0 : j = 0
      · subst hj0; simp [hx'0, Function.update_of_ne hN_ne0.symm]
      · dsimp only [x']; simp [hj0, hjN]
  have hxN1_ne : ∀ j : Fin (N + 1), xN1 j ≠ 0 := fun j ↦ by
    dsimp only [xN1]
    by_cases hjN : j = ⟨N, by omega⟩
    · subst hjN; rw [Function.update_self]; exact mul_ne_zero (hx_ne ⟨N, by omega⟩) hq0
    · rw [Function.update_of_ne hjN]; exact hx_ne j
  have hθxN1 : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (xN1 j) ≠ 0 := fun j ↦ by
    dsimp only [xN1]
    by_cases hjN : j = ⟨N, by omega⟩
    · subst hjN; rw [Function.update_self]
      exact qThetaSeries_mul_q_ne_zero hq hq0 (hx_ne ⟨N, by omega⟩) (hθx ⟨N, by omega⟩)
    · rw [Function.update_of_ne hjN]; exact hθx j
  have hx2_eq : fMulti x2 a q = fMulti (Function.update x 0 (x 0 * q ^ (N + 1))) a q := by
    rw [hx2_tail, fMulti_shift_all_tail_to_zero hN xN1 a hq hq0 hxN1_ne hθxN1]
    let base := Function.update x 0 (x 0 * q ^ N)
    have hbase_ne : ∀ j : Fin (N + 1), base j ≠ 0 := fun j ↦ by
      dsimp only [base]
      by_cases hj0 : j = 0
      · subst hj0; rw [Function.update_self]; exact mul_ne_zero (hx_ne 0) (pow_ne_zero N hq0)
      · rw [Function.update_of_ne hj0]; exact hx_ne j
    have hθbase : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (base j) ≠ 0 := fun j ↦ by
      dsimp only [base]
      by_cases hj0 : j = 0
      · subst hj0; rw [Function.update_self]
        simpa only [zpow_natCast] using
          qThetaSeries_mul_zpow_ne_zero hq hq0 (hx_ne 0) (hθx 0) (N : ℤ)
      · rw [Function.update_of_ne hj0]; exact hθx j
    have hL : Function.update xN1 0 (xN1 0 * q ^ N) =
        Function.update base ⟨N, by omega⟩ (base ⟨N, by omega⟩ * q) := by
      ext j; dsimp only [base, xN1]
      by_cases hj0 : j = 0
      · subst hj0
        rw [Function.update_self, Function.update_of_ne hN_ne0.symm,
          Function.update_of_ne hN_ne0.symm, Function.update_self]
      · rw [Function.update_of_ne hj0]
        by_cases hjN : j = ⟨N, by omega⟩
        · subst hjN; rw [Function.update_self, Function.update_self, Function.update_of_ne hN_ne0]
        · rw [Function.update_of_ne hjN, Function.update_of_ne hjN, Function.update_of_ne hj0]
    have hR : Function.update base 0 (base 0 * q) = Function.update x 0 (x 0 * q ^ (N + 1)) := by
      ext j; dsimp only [base]
      by_cases hj0 : j = 0
      · subst hj0; rw [Function.update_self, Function.update_self, Function.update_self, pow_succ]
        ring
      · rw [Function.update_of_ne hj0, Function.update_of_ne hj0, Function.update_of_ne hj0]
    rw [hL, fMulti_shift_eq_shift hN base a hq hq0 hbase_ne hθbase ⟨N, by omega⟩ 0, hR]
  have hxN1_eq : fMulti xN1 a q = fMulti (Function.update x 0 (x 0 * q)) a q :=
    fMulti_shift_eq_shift hN x a hq hq0 hx_ne hθx ⟨N, by omega⟩ 0
  rw [hx2_eq, hx1_eq, hxN1_eq] at hmain_mid
  linear_combination hmain_mid

/-! ### Corollary 2: Specialization $a = q$ of Proposition 1 -/

/-- Corollary 2 (`coro: fN`, (2.28), `main.tex:1160-1164`): decomposition of $f_N(\cdot; q; q)$
as an $(N - 1)$-fold bilateral sum of $f_1(x_0 q^{|n|}, x_N; q; q)$. -/
theorem fMulti_q_eq_tsum_fMulti_one {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : ∀ k : ℤ, -x 0 * q ^ k ≠ 1)
    (hx_ne : ∀ j : Fin N, x (Fin.succ j) ≠ 0) :
    fMulti x q q =
      ∑' n : Fin (N - 1) → ℤ,
        (∏ j : Fin (N - 1),
          x ⟨j.1 + 1, by omega⟩ ^ (-(n j)) * q ^ (n j * (n j + 1) / 2) /
            QCalculus.qThetaSeries q (x ⟨j.1 + 1, by omega⟩)) *
          fMulti ![x 0 * q ^ intSum n, x ⟨N, by omega⟩] q q :=
  fMulti_eq_tsum_fMulti_one hN x q hq hq0 hx0 hx_ne

/-- Corollary 2 (`coro: fN`, (2.29), `main.tex:1167-1171`): difference identity for
$f_N(\cdot; q; q)$ under opposite shifts of $x_0$ and $x_N$. -/
theorem fMulti_q_sub_shift {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) (y : ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hy : y ≠ 0) (hx_ne : ∀ j : Fin (N + 1), x j ≠ 0)
    (hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x j) ≠ 0)
    (hθyx₀ : QCalculus.qThetaSeries q (y / x 0) ≠ 0)
    (hθxNy : QCalculus.qThetaSeries q (x ⟨N, by omega⟩ * y) ≠ 0) :
    fMulti x q q -
        fMulti (Function.update (Function.update x 0 (x 0 * y⁻¹)) ⟨N, by omega⟩
          (x ⟨N, by omega⟩ * y)) q q =
      (TauCeti.qPochhammerInf q q ^ 3 * QCalculus.qThetaSeries q (-y) *
          QCalculus.qThetaSeries q (-((x ⟨N, by omega⟩ * y) / x 0)) /
        (QCalculus.qThetaSeries q (y / x 0) * QCalculus.qThetaSeries q (x ⟨N, by omega⟩ * y) *
          ∏ j : Fin (N + 1), QCalculus.qThetaSeries q (x j))) *
        ∑' n : Fin (N - 1) → ℤ,
          q ^ (((∑ j : Fin (N - 1), n j ^ 2) + intSum n ^ 2) / 2) *
            ∏ j : Fin (N - 1),
              (-(x 0 * x ⟨N, by omega⟩ / x ⟨j.1 + 1, by omega⟩)) ^ (n j) := by
  rw [fMulti_sub_shift_cleared hN x y q hq hq0 hy hx_ne hθx hθyx₀ hθxNy]
  have hser : ∀ n : Fin (N - 1) → ℤ,
      (∑' m : ℕ, (f1SubShiftCoeff q q m / TauCeti.qPochhammer q q m) *
        (x 0 * q ^ intSum n * x ⟨N, by omega⟩) ^ m) = 1 := fun n ↦ by
    rw [tsum_eq_single 0]
    · simp
    · intro m hm
      rw [f1SubShiftCoeff_at_q q (Nat.pos_of_ne_zero hm), zero_div, zero_mul]
  simp_rw [hser, mul_one]; congr 1

/-- Corollary 2 (`coro: fN`, (2.30), `main.tex:1174-1176`): $q$-shift invariance
$T_{x_r} f_N(\cdot; q; q) = T_{x_s} f_N(\cdot; q; q)$. -/
theorem fMulti_q_shift_eq_shift {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx_ne : ∀ j : Fin (N + 1), x j ≠ 0)
    (hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x j) ≠ 0) (r s : Fin (N + 1)) :
    fMulti (Function.update x r (x r * q)) q q =
      fMulti (Function.update x s (x s * q)) q q :=
  fMulti_shift_eq_shift hN x q hq hq0 hx_ne hθx r s

/-- Corollary 2 (`coro: fN`, (2.31), `main.tex:1179-1181`): permutation symmetry of
$f_N(x_0, \dots, x_N; q; q)$. -/
theorem fMulti_q_perm {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx_ne : ∀ j : Fin (N + 1), x j ≠ 0)
    (hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x j) ≠ 0)
    (σ : Equiv.Perm (Fin (N + 1))) :
    fMulti (x ∘ σ) q q = fMulti x q q :=
  fMulti_perm hN x q hq hq0 hx_ne hθx σ

/-- Corollary 2 (`coro: fN`, (2.32), `main.tex:1184-1186`): reciprocal symmetry
$f_N(x_0^{-1}, \dots, x_N^{-1}; q; q) = X_N f_N(x_0, \dots, x_N; q; q)$. -/
theorem fMulti_q_inv {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℂ) {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx_ne : ∀ j : Fin (N + 1), x j ≠ 0)
    (hθx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (x j) ≠ 0) :
    fMulti (fun j ↦ (x j)⁻¹) q q = prodX x * fMulti x q q := by
  have hθqx : ∀ j : Fin (N + 1), QCalculus.qThetaSeries q (q * x j) ≠ 0 := fun j ↦ by
    rw [mul_comm q]; exact qThetaSeries_mul_q_ne_zero hq hq0 (hx_ne j) (hθx j)
  have hinv := fMulti_inversion hN x q hq hq0 hq0 hx_ne hθx hθqx
  have harg : (fun j : Fin (N + 1) ↦ q / (q * x j)) = fun j ↦ (x j)⁻¹ := by
    ext j; field_simp [hq0]
  have hprod : (∏ j : Fin (N + 1),
      QCalculus.qThetaSeries q (q * x j) / QCalculus.qThetaSeries q (x j)) = (prodX x)⁻¹ := by
    rw [prodX_def, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hq_mul := QCalculus.qThetaSeries_mul_q hq hq0 (hx_ne j)
    have hxj := hx_ne j
    have hθj := hθx j
    have hθjq := qThetaSeries_mul_q_ne_zero hq hq0 hxj hθj
    rw [mul_comm q (x j), hq_mul]; field_simp [hxj, hθj, hθjq]
  rw [harg, hprod] at hinv
  have hX_ne : prodX x ≠ 0 := by
    rw [prodX_def]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx_ne j
  calc fMulti (fun j ↦ (x j)⁻¹) q q
      = prodX x * ((prodX x)⁻¹ * fMulti (fun j ↦ (x j)⁻¹) q q) := by field_simp [hX_ne]
    _ = prodX x * fMulti x q q := by rw [← hinv]

private lemma tsum_prod_fin_int_eq_prod_tsum {N : ℕ} (g : Fin N → ℤ → ℂ)
    (hg : ∀ j : Fin N, Summable fun m : ℤ ↦ ‖g j m‖) :
    Summable (fun m : Fin N → ℤ ↦ ‖∏ j : Fin N, g j (m j)‖) ∧
      (∑' m : Fin N → ℤ, ∏ j : Fin N, g j (m j)) = ∏ j : Fin N, ∑' k : ℤ, g j k := by
  induction N with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_eq_single (fun _ ↦ 0) fun a ha ↦ absurd (Subsingleton.elim a _) ha,
      Fin.prod_univ_zero, Fin.prod_univ_zero]
  | succ N ih =>
    obtain ⟨hnorm_tail, htsum_tail⟩ := ih (fun j ↦ g (Fin.succ j)) (fun j ↦ hg (Fin.succ j))
    let e : ℤ × (Fin N → ℤ) ≃ (Fin (N + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ ℤ) p.1 p.2
        invFun := fun m ↦ (m 0, Fin.tail m)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun m ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
    have hprod_norm : Summable fun p : ℤ × (Fin N → ℤ) ↦
        ‖g 0 p.1 * ∏ j : Fin N, g (Fin.succ j) (p.2 j)‖ := by
      have hle : Summable fun p : ℤ × (Fin N → ℤ) ↦
          ‖g 0 p.1‖ * ‖∏ j : Fin N, g (Fin.succ j) (p.2 j)‖ := by
        refine (summable_prod_of_nonneg fun p ↦
          mul_nonneg (norm_nonneg _) (norm_nonneg _)).mpr ⟨?_, ?_⟩
        · exact fun m ↦ hnorm_tail.mul_left ‖g 0 m‖
        · simp_rw [tsum_mul_left]; exact (hg 0).mul_right _
      exact hle.congr fun p ↦ (norm_mul _ _).symm
    have hnorm_all : Summable fun m : Fin (N + 1) → ℤ ↦ ‖∏ j : Fin (N + 1), g j (m j)‖ := by
      rw [← e.summable_iff]
      refine hprod_norm.congr fun ⟨m, r⟩ ↦ ?_
      dsimp only [e, Equiv.coe_fn_mk, Function.comp_apply]; rw [Fin.prod_univ_succ]; simp
    have hprod_sum : Summable fun p : ℤ × (Fin N → ℤ) ↦
        g 0 p.1 * ∏ j : Fin N, g (Fin.succ j) (p.2 j) := hprod_norm.of_norm
    refine ⟨hnorm_all, ?_⟩
    have hrw : (fun p : ℤ × (Fin N → ℤ) ↦ ∏ j : Fin (N + 1), g j (e p j)) =
        fun p ↦ g 0 p.1 * ∏ j : Fin N, g (Fin.succ j) (p.2 j) := by
      ext ⟨m, r⟩; dsimp only [e, Equiv.coe_fn_mk]; rw [Fin.prod_univ_succ]; simp
    rw [← e.tsum_eq, hrw, hprod_sum.tsum_prod]
    simp_rw [tsum_mul_left, htsum_tail]
    rw [tsum_mul_right, Fin.prod_univ_succ]

/-- Corollary 2 (`coro: fN`, (2.33), `main.tex:1189-1191`): $N$-fold $q$-shift relation
$T_{x_0}^N f_N(x_0, \dots, x_N; q; q) = -X_N f_N(x_0, \dots, x_N; q; q) + 1$. -/
theorem fMulti_q_shift_N {N : ℕ} (x : Fin (N + 1) → ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx0 : ∀ k : ℤ, -x 0 * q ^ k ≠ 1) (hx_ne : ∀ j : Fin N, x (Fin.succ j) ≠ 0)
    (hθ : ∀ j : Fin N, QCalculus.qThetaSeries q (x (Fin.succ j)) ≠ 0) :
    fMulti (Function.update x 0 (x 0 * q ^ N)) q q = -prodX x * fMulti x q q + 1 := by
  let x' := Function.update x 0 (x 0 * q ^ N)
  have hpoch_ratio : ∀ k : ℤ,
      TauCeti.qPochhammerInf (-q * x 0 * q ^ k) q /
          TauCeti.qPochhammerInf (-x 0 * q ^ k) q = (1 + x 0 * q ^ k)⁻¹ := fun k ↦ by
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (-x 0 * q ^ k)
    have hne : TauCeti.qPochhammerInf (-q * x 0 * q ^ k) q ≠ 0 := by
      refine TauCeti.qPochhammerInf_ne_zero hq fun r hr ↦ hx0 (k + 1 + r) ?_
      rwa [show -x 0 * q ^ (k + 1 + r) = -q * x 0 * q ^ k * q ^ r by
        rw [zpow_add₀ hq0, zpow_add_one₀ hq0, zpow_natCast]; ring]
    rw [show -x 0 * q ^ k * q = -q * x 0 * q ^ k by ring,
      show 1 - -x 0 * q ^ k = 1 + x 0 * q ^ k by ring] at hshift
    rw [hshift, mul_comm (1 + x 0 * q ^ k), div_mul_eq_div_div, div_self hne, one_div]
  let e : (Fin N → ℤ) ≃ (Fin N → ℤ) := Equiv.piCongrRight fun _ ↦ Equiv.subRight (1 : ℤ)
  have he_apply : ∀ (n : Fin N → ℤ) (j : Fin N), e n j = n j - 1 := fun _ _ ↦ rfl
  have he_intSum : ∀ n : Fin N → ℤ, intSum (e n) + (N : ℤ) = intSum n := fun n ↦ by
    simp only [intSum_def, he_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one]; ring
  rw [fMulti_def, ← e.tsum_eq]
  let T₁ : (Fin N → ℤ) → ℂ := fun n ↦
    ∏ j : Fin N, x (Fin.succ j) ^ (-(n j) + 1) * q ^ (n j * (n j - 1) / 2) /
      QCalculus.qThetaSeries q (x (Fin.succ j))
  let T₂ : (Fin N → ℤ) → ℂ := fun n ↦
    prodX x * ((TauCeti.qPochhammerInf (-q * x 0 * q ^ intSum n) q /
        TauCeti.qPochhammerInf (-x 0 * q ^ intSum n) q) *
      ∏ j : Fin N, x (Fin.succ j) ^ (-(n j)) * q ^ (n j * (n j + 1) / 2) /
        QCalculus.qThetaSeries q (x (Fin.succ j)))
  have hterm_eq : ∀ n : Fin N → ℤ,
      ((TauCeti.qPochhammerInf (-q * x' 0 * q ^ intSum (e n)) q /
          TauCeti.qPochhammerInf (-x' 0 * q ^ intSum (e n)) q) *
        ∏ j : Fin N, x' (Fin.succ j) ^ (-(e n j)) * q ^ (e n j * (e n j + 1) / 2) /
          QCalculus.qThetaSeries q (x' (Fin.succ j))) = T₁ n - T₂ n := fun n ↦ by
    have hx'0 : x' 0 = x 0 * q ^ N := Function.update_self _ _ _
    have hx's : ∀ j : Fin N, x' (Fin.succ j) = x (Fin.succ j) := fun j ↦ by
      dsimp only [x']; rw [Function.update_of_ne (Fin.succ_ne_zero j)]
    simp_rw [hx'0, hx's, he_apply]
    have hq_exp : -q * (x 0 * q ^ N) * q ^ intSum (e n) = -q * x 0 * q ^ intSum n := by
      rw [← zpow_natCast q N]
      calc -q * (x 0 * q ^ (N : ℤ)) * q ^ intSum (e n)
          = -q * x 0 * (q ^ (N : ℤ) * q ^ intSum (e n)) := by ring
        _ = -q * x 0 * q ^ (intSum (e n) + (N : ℤ)) := by
            rw [← zpow_add₀ hq0, add_comm (N : ℤ)]
        _ = _ := by rw [he_intSum n]
    have hq_exp' : -(x 0 * q ^ N) * q ^ intSum (e n) = -x 0 * q ^ intSum n := by
      rw [← zpow_natCast q N]
      calc -(x 0 * q ^ (N : ℤ)) * q ^ intSum (e n)
          = -x 0 * (q ^ (N : ℤ) * q ^ intSum (e n)) := by ring
        _ = -x 0 * q ^ (intSum (e n) + (N : ℤ)) := by
            rw [← zpow_add₀ hq0, add_comm (N : ℤ)]
        _ = _ := by rw [he_intSum n]
    have h1x : 1 + x 0 * q ^ intSum n ≠ 0 := by
      rw [← sub_neg_eq_add, ← neg_mul]; exact sub_ne_zero.mpr (hx0 (intSum n)).symm
    have hsplit : (1 + x 0 * q ^ intSum n)⁻¹ =
        1 - x 0 * q ^ intSum n * (1 + x 0 * q ^ intSum n)⁻¹ := by
      field_simp [h1x]; ring
    have hprod_id : (∏ j : Fin N, x (Fin.succ j) ^ (-(n j - 1)) *
          q ^ ((n j - 1) * (n j - 1 + 1) / 2) /
            QCalculus.qThetaSeries q (x (Fin.succ j))) = T₁ n := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show -(n j - 1) = -(n j) + 1 by ring,
        show (n j - 1) * (n j - 1 + 1) = n j * (n j - 1) by ring]
    have hT2_id : x 0 * q ^ intSum n * T₁ n =
        prodX x * ∏ j : Fin N, x (Fin.succ j) ^ (-(n j)) * q ^ (n j * (n j + 1) / 2) /
          QCalculus.qThetaSeries q (x (Fin.succ j)) := by
      have hqs : q ^ intSum n = ∏ j : Fin N, q ^ (n j) := by
        rw [intSum_def]; exact (prod_zpow_eq_zpow_sum Finset.univ hq0 _).symm
      dsimp only [T₁]
      rw [prodX_def, Fin.prod_univ_succ, hqs, mul_assoc (x 0), mul_assoc (x 0),
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hxj := hx_ne j
      have hpow_x : x (Fin.succ j) * x (Fin.succ j) ^ (-(n j)) =
          x (Fin.succ j) ^ (-(n j) + 1) := by
        rw [add_comm (-(n j)) 1, zpow_add₀ hxj, zpow_one]
      have hpow_q : q ^ (n j) * q ^ (n j * (n j - 1) / 2) = q ^ (n j * (n j + 1) / 2) := by
        rw [← zpow_add₀ hq0]; congr 1
        have hid : n j * (n j + 1) = n j * (n j - 1) + 2 * n j := by ring
        rw [hid, Int.add_mul_ediv_left _ _ (by norm_num)]; ring
      rw [← hpow_x, ← hpow_q]; ring
    rw [hq_exp, hq_exp', hpoch_ratio (intSum n), hprod_id]
    dsimp only [T₂]; rw [hpoch_ratio (intSum n)]
    calc (1 + x 0 * q ^ intSum n)⁻¹ * T₁ n
        = (1 - x 0 * q ^ intSum n * (1 + x 0 * q ^ intSum n)⁻¹) * T₁ n := by rw [← hsplit]
      _ = T₁ n - (1 + x 0 * q ^ intSum n)⁻¹ * (x 0 * q ^ intSum n * T₁ n) := by ring
      _ = _ := by rw [hT2_id]; ring
  let g : Fin N → ℤ → ℂ := fun j m ↦
    x (Fin.succ j) ^ m * q ^ (m * (m - 1) / 2) / QCalculus.qThetaSeries q (x (Fin.succ j))
  have hg_norm : ∀ j : Fin N, Summable fun m : ℤ ↦ ‖g j m‖ := fun j ↦
    ((QCalculus.summable_norm_qThetaSeries hq (hx_ne j)).div_const
      ‖QCalculus.qThetaSeries q (x (Fin.succ j))‖).congr fun m ↦ by simp only [g, norm_div]
  obtain ⟨hT1_norm_g, hT1_prod_g⟩ := tsum_prod_fin_int_eq_prod_tsum g hg_norm
  let e_flip : (Fin N → ℤ) ≃ (Fin N → ℤ) :=
    Equiv.piCongrRight fun _ ↦ (Equiv.neg ℤ).trans (Equiv.addRight (1 : ℤ))
  have he_flip_apply : ∀ (m : Fin N → ℤ) (j : Fin N), e_flip m j = -m j + 1 := fun _ _ ↦ rfl
  have hT1_eq_g : ∀ m : Fin N → ℤ, T₁ (e_flip m) = ∏ j : Fin N, g j (m j) := fun m ↦ by
    dsimp only [T₁, g]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [he_flip_apply, show -(-m j + 1) + 1 = m j by ring,
      show (-m j + 1) * (-m j + 1 - 1) = m j * (m j - 1) by ring]
  have hs_T1 : Summable T₁ := by
    rw [← e_flip.summable_iff]; exact hT1_norm_g.of_norm.congr fun m ↦ (hT1_eq_g m).symm
  have hs_T2 : Summable T₂ := (summable_fMulti (a := q) hq hq0 hx0 hx_ne).mul_left (prodX x)
  have hT1_sum : ∑' n : Fin N → ℤ, T₁ n = 1 := by
    rw [← e_flip.tsum_eq, tsum_congr hT1_eq_g, hT1_prod_g]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    dsimp only [g]; rw [tsum_div_const, ← QCalculus.qThetaSeries_def]; exact div_self (hθ j)
  have hT2_sum : ∑' n : Fin N → ℤ, T₂ n = prodX x * fMulti x q q := by
    dsimp only [T₂]; rw [tsum_mul_left, ← fMulti_def]
  have hsub : (∑' n : Fin N → ℤ, (T₁ n - T₂ n)) =
      (∑' n : Fin N → ℤ, T₁ n) - ∑' n : Fin N → ℤ, T₂ n := hs_T1.tsum_sub hs_T2
  rw [tsum_congr hterm_eq, hsub, hT1_sum, hT2_sum]; ring

end

end Papers.arxiv_2503_11955
