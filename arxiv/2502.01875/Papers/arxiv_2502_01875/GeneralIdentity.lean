module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a formula of the $q$-series $_{2k+4}\phi_{2k+3}$ and its applications", arXiv:2502.01875
   (v1), https://arxiv.org/abs/2502.01875. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01875.GeneralTheorem

/-!
# Specializations of the General Multivariable $q$-Series Identity ($k = 2, 3$)

Formalization of the $k = 2$ and $k = 3$ specializations (`\label{cor k-2,3}`(a)--(b)) and a
concrete non-vacuity witness for the general multivariable $q$-series identity from George E.
Andrews and Mohamed El Bachraoui, *On a formula of the $q$-series ${}_{2k+4}\phi_{2k+3}$ and its
applications* (`main.tex`, arXiv:2502.01875v1). This module also
publicly re-exports `Papers.arxiv_2502_01875.CubeRootSplitting`,
`Papers.arxiv_2502_01875.TelescopingTail`, and `Papers.arxiv_2502_01875.GeneralTheorem`.

## Main declarations

* $k = 2$ specialization (`\label{cor k-2,3}`(a)):
  `Papers.arxiv_2502_01875.summable_norm_cor_k_two`,
  `Papers.arxiv_2502_01875.hasSum_cor_k_two`,
  `Papers.arxiv_2502_01875.tsum_cor_k_two`.
* $k = 3$ double-series specialization (`\label{cor k-2,3}`(b)):
  `Papers.arxiv_2502_01875.summable_norm_cor_k_three`,
  `Papers.arxiv_2502_01875.hasSum_cor_k_three`,
  `Papers.arxiv_2502_01875.tsum_cor_k_three`,
  `Papers.arxiv_2502_01875.tsum_tsum_cor_k_three`.
* Concrete non-vacuity witness: `Papers.arxiv_2502_01875.general_identity_witness_n2`.

## Source correspondence

* `main.tex`:
  - Section 1, `\label{cor k-2,3}`(a) (lines 146--148):
    `Papers.arxiv_2502_01875.summable_norm_cor_k_two`,
    `Papers.arxiv_2502_01875.hasSum_cor_k_two`,
    `Papers.arxiv_2502_01875.tsum_cor_k_two`.
  - Section 1, `\label{cor k-2,3}`(b) (lines 149--154):
    `Papers.arxiv_2502_01875.summable_norm_cor_k_three`,
    `Papers.arxiv_2502_01875.hasSum_cor_k_three`,
    `Papers.arxiv_2502_01875.tsum_cor_k_three`,
    `Papers.arxiv_2502_01875.tsum_tsum_cor_k_three`.

## Formalization Notes

None in the formalized statements (standard nondegeneracy hypotheses are stated explicitly).
-/

public section

namespace Papers.arxiv_2502_01875

open TauCeti (qPochhammer qPochhammerInf)

/-! ### Corollaries for $k = 2$ and $k = 3$ and non-vacuity witness -/

section Corollaries

/-- Absolute summability for the $k = 2$ specialization (`\label{cor k-2,3}`(a)), allowing
$y = \pm 1$ and $z = \pm 1$. -/
theorem summable_norm_cor_k_two {y z q : ℂ} (hq : ‖q‖ < 1)
    (hy1 : qPochhammerInf (q * y) q ≠ 0) (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    Summable fun n : ℕ ↦
      ‖q ^ n * (qPochhammer z q n * qPochhammer z⁻¹ q n) /
        (qPochhammer (q * y) q n * qPochhammer (q / y) q n)‖ := by
  simpa only [zero_add] using summable_norm_tail_k_two (z := z) hq hy1 hy2 0

/-- $k = 2$ specialization (`\label{cor k-2,3}`(a), `HasSum` form), allowing $y = \pm 1$ and
$z = \pm 1$. -/
theorem hasSum_cor_k_two {y z q : ℂ} (hq : ‖q‖ < 1) (hy : y ≠ 0) (hz : z ≠ 0)
    (hyz : y + y⁻¹ ≠ z + z⁻¹) (hy1 : qPochhammerInf (q * y) q ≠ 0)
    (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        q ^ n * (qPochhammer z q n * qPochhammer z⁻¹ q n) /
          (qPochhammer (q * y) q n * qPochhammer (q / y) q n))
      (qC z y *
        ((1 - y) * (1 - y⁻¹) -
          qPochhammerInf z q * qPochhammerInf z⁻¹ q /
            (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q))) := by
  simpa only [zero_add, ite_true] using hasSum_tail_k_two hq hy hz hyz hy1 hy2 0

/-- $k = 2$ specialization (`\label{cor k-2,3}`(a), `tsum` form), allowing $y = \pm 1$ and
$z = \pm 1$. -/
theorem tsum_cor_k_two {y z q : ℂ} (hq : ‖q‖ < 1) (hy : y ≠ 0) (hz : z ≠ 0)
    (hyz : y + y⁻¹ ≠ z + z⁻¹) (hy1 : qPochhammerInf (q * y) q ≠ 0)
    (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    (∑' n : ℕ,
        q ^ n * (qPochhammer z q n * qPochhammer z⁻¹ q n) /
          (qPochhammer (q * y) q n * qPochhammer (q / y) q n)) =
      qC z y *
        ((1 - y) * (1 - y⁻¹) -
          qPochhammerInf z q * qPochhammerInf z⁻¹ q /
            (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q)) :=
  (hasSum_cor_k_two hq hy hz hyz hy1 hy2).tsum_eq

private def finTwoEquiv : ℕ × ℕ ≃ (Fin 2 → ℕ) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private lemma finTwoEquiv_apply (p : ℕ × ℕ) : finTwoEquiv p = ![p.1, p.2] := rfl

private lemma generalSumTerm_finTwo (x y z q : ℂ) (m n : ℕ) :
    generalSumTerm ![x, y, z] q ![m, n] =
      q ^ (2 * m + n) *
        (qPochhammer y q m * qPochhammer y⁻¹ q m *
          (qPochhammer z q (m + n) * qPochhammer z⁻¹ q (m + n))) /
        (qPochhammer (q * x) q m * qPochhammer (q / x) q m *
          (qPochhammer (q * y) q (m + n) * qPochhammer (q / y) q (m + n))) := by
  rw [generalSumTerm_def, Fin.prod_univ_two, Fin.prod_univ_two, Fin.sum_univ_two]
  have hIic0 : (∑ j ∈ Finset.Iic (0 : Fin 2), ![m, n] j) = m := by
    have : (Finset.Iic (0 : Fin 2)) = {0} := by decide
    simp [this]
  have hIic1 : (∑ j ∈ Finset.Iic (1 : Fin 2), ![m, n] j) = m + n := by
    have : (Finset.Iic (1 : Fin 2)) = Finset.univ := by decide
    simp [this, Fin.sum_univ_two]
  rw [hIic0, hIic1]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.sub_zero, div_eq_mul_inv]
  ring

/-- Absolute summability for the $k = 3$ double series (`\label{cor k-2,3}`(b)) on `ℕ × ℕ`,
allowing $x, y, z = \pm 1$. -/
theorem summable_norm_cor_k_three {x y z q : ℂ} (hq : ‖q‖ < 1)
    (hx1 : qPochhammerInf (q * x) q ≠ 0) (hx2 : qPochhammerInf (q / x) q ≠ 0)
    (hy1 : qPochhammerInf (q * y) q ≠ 0) (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    Summable fun p : ℕ × ℕ ↦
      ‖q ^ (2 * p.1 + p.2) *
        (qPochhammer y q p.1 * qPochhammer y⁻¹ q p.1 *
          (qPochhammer z q (p.1 + p.2) * qPochhammer z⁻¹ q (p.1 + p.2))) /
        (qPochhammer (q * x) q p.1 * qPochhammer (q / x) q p.1 *
          (qPochhammer (q * y) q (p.1 + p.2) * qPochhammer (q / y) q (p.1 + p.2)))‖ := by
  have hbq : ∀ i : Fin 2, qPochhammerInf (q * (![x, y, z] : Fin 3 → ℂ) i.castSucc) q ≠ 0 ∧
      qPochhammerInf (q / (![x, y, z] : Fin 3 → ℂ) i.castSucc) q ≠ 0 := by
    intro i; fin_cases i
    · exact ⟨hx1, hx2⟩
    · exact ⟨hy1, hy2⟩
  refine (finTwoEquiv.summable_iff.mpr
    (summable_norm_generalSumTerm ![x, y, z] hq hbq)).congr fun p ↦ ?_
  rw [Function.comp_apply, finTwoEquiv_apply, generalSumTerm_finTwo]

/-- $k = 3$ double-series specialization (`\label{cor k-2,3}`(b), `HasSum` form on `ℕ × ℕ`),
allowing $x, y, z = \pm 1$. -/
theorem hasSum_cor_k_three {x y z q : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x + x⁻¹ ≠ y + y⁻¹) (hxz : x + x⁻¹ ≠ z + z⁻¹) (hyz : y + y⁻¹ ≠ z + z⁻¹)
    (hx1 : qPochhammerInf (q * x) q ≠ 0) (hx2 : qPochhammerInf (q / x) q ≠ 0)
    (hy1 : qPochhammerInf (q * y) q ≠ 0) (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    HasSum
      (fun p : ℕ × ℕ ↦
        q ^ (2 * p.1 + p.2) *
          (qPochhammer y q p.1 * qPochhammer y⁻¹ q p.1 *
            (qPochhammer z q (p.1 + p.2) * qPochhammer z⁻¹ q (p.1 + p.2))) /
          (qPochhammer (q * x) q p.1 * qPochhammer (q / x) q p.1 *
            (qPochhammer (q * y) q (p.1 + p.2) * qPochhammer (q / y) q (p.1 + p.2))))
      (qD x y * qC z y * qC z x -
        qD x z * qC z y * qC y x *
          ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
            (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q)) +
        qD y z * qC z y * (qC y x - qC z x) *
          ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
            (qPochhammerInf (q * x) q * qPochhammerInf (q / x) q))) := by
  let b : Fin 3 → ℂ := ![x, y, z]
  have hb0 : ∀ i : Fin 3, b i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  have hbq : ∀ i : Fin 2, qPochhammerInf (q * b i.castSucc) q ≠ 0 ∧
      qPochhammerInf (q / b i.castSucc) q ≠ 0 := fun i ↦ by
    fin_cases i
    · exact ⟨hx1, hx2⟩
    · exact ⟨hy1, hy2⟩
  have hbd : ∀ i j : Fin 3, i ≠ j → b i + (b i)⁻¹ ≠ b j + (b j)⁻¹ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
    all_goals first | exact hxy | exact hxz | exact hyz | exact hxy.symm | exact hxz.symm |
      exact hyz.symm
  have hsum := finTwoEquiv.hasSum_iff.mpr (hasSum_general_identity_cleared hq hb0 hbq hbd)
  have hsum' : HasSum
      (fun p : ℕ × ℕ ↦
        q ^ (2 * p.1 + p.2) *
          (qPochhammer y q p.1 * qPochhammer y⁻¹ q p.1 *
            (qPochhammer z q (p.1 + p.2) * qPochhammer z⁻¹ q (p.1 + p.2))) /
          (qPochhammer (q * x) q p.1 * qPochhammer (q / x) q p.1 *
            (qPochhammer (q * y) q (p.1 + p.2) * qPochhammer (q / y) q (p.1 + p.2))))
      (∑ i : Fin 3,
        coeffA b i * (∏ j ∈ Finset.univ.erase i, (1 - b j) * (1 - (b j)⁻¹)) *
          (if i = Fin.last 2 then 1
           else (qPochhammerInf (q * b (Fin.last 2)) q *
              qPochhammerInf (q / b (Fin.last 2)) q) /
            (qPochhammerInf (q * b i) q * qPochhammerInf (q / b i) q))) :=
    hsum.congr_fun fun p ↦ by
      rw [Function.comp_apply, finTwoEquiv_apply, generalSumTerm_finTwo]
  convert hsum' using 1
  rw [Fin.sum_univ_three]
  have hc0 : coeffA b 0 = qC z y * (qC y x - qC z x) := by
    rw [coeffA_eq_prod hbd 0,
      show (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} by decide,
      Finset.prod_pair (by decide)]
    change qC x y * qC x z = qC z y * (qC y x - qC z x)
    rw [mul_comm (qC x y) (qC x z), ← qC_mul_sub_qC hxy hxz hyz.symm, qC_swap x z, qC_swap x y]
    ring
  have hc1 : coeffA b 1 = -qC z y * qC y x := by
    rw [coeffA_eq_prod hbd 1,
      show (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} by decide,
      Finset.prod_pair (by decide)]
    change qC y x * qC y z = -qC z y * qC y x
    rw [qC_swap y z]; ring
  have hc2 : coeffA b 2 = qC z y * qC z x := by
    rw [coeffA_eq_prod hbd 2,
      show (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} by decide,
      Finset.prod_pair (by decide)]
    change qC z x * qC z y = qC z y * qC z x
    ring
  have hd0 : (∏ j ∈ Finset.univ.erase (0 : Fin 3), (1 - b j) * (1 - (b j)⁻¹)) = qD y z := by
    rw [show (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} by decide,
      Finset.prod_pair (by decide), qD_def]
    change (1 - y) * (1 - y⁻¹) * ((1 - z) * (1 - z⁻¹)) = _; ring
  have hd1 : (∏ j ∈ Finset.univ.erase (1 : Fin 3), (1 - b j) * (1 - (b j)⁻¹)) = qD x z := by
    rw [show (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} by decide,
      Finset.prod_pair (by decide), qD_def]
    change (1 - x) * (1 - x⁻¹) * ((1 - z) * (1 - z⁻¹)) = _; ring
  have hd2 : (∏ j ∈ Finset.univ.erase (2 : Fin 3), (1 - b j) * (1 - (b j)⁻¹)) = qD x y := by
    rw [show (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} by decide,
      Finset.prod_pair (by decide), qD_def]
    change (1 - x) * (1 - x⁻¹) * ((1 - y) * (1 - y⁻¹)) = _; ring
  rw [hc0, hc1, hc2, hd0, hd1, hd2]
  have hne02 : (0 : Fin 3) ≠ Fin.last 2 := by decide
  have hne12 : (1 : Fin 3) ≠ Fin.last 2 := by decide
  have hlast : b (Fin.last 2) = z := rfl
  have h0 : b 0 = x := rfl
  have h1 : b 1 = y := rfl
  simp only [hne02, hne12, show (2 : Fin 3) = Fin.last 2 from rfl, ite_false, ite_true, mul_one,
    hlast, h0, h1]
  ring

/-- $k = 3$ double-series specialization (`\label{cor k-2,3}`(b), `tsum` form on `ℕ × ℕ`),
allowing $x, y, z = \pm 1$. -/
theorem tsum_cor_k_three {x y z q : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x + x⁻¹ ≠ y + y⁻¹) (hxz : x + x⁻¹ ≠ z + z⁻¹) (hyz : y + y⁻¹ ≠ z + z⁻¹)
    (hx1 : qPochhammerInf (q * x) q ≠ 0) (hx2 : qPochhammerInf (q / x) q ≠ 0)
    (hy1 : qPochhammerInf (q * y) q ≠ 0) (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    (∑' p : ℕ × ℕ,
        q ^ (2 * p.1 + p.2) *
          (qPochhammer y q p.1 * qPochhammer y⁻¹ q p.1 *
            (qPochhammer z q (p.1 + p.2) * qPochhammer z⁻¹ q (p.1 + p.2))) /
          (qPochhammer (q * x) q p.1 * qPochhammer (q / x) q p.1 *
            (qPochhammer (q * y) q (p.1 + p.2) * qPochhammer (q / y) q (p.1 + p.2)))) =
      qD x y * qC z y * qC z x -
        qD x z * qC z y * qC y x *
          ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
            (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q)) +
        qD y z * qC z y * (qC y x - qC z x) *
          ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
            (qPochhammerInf (q * x) q * qPochhammerInf (q / x) q)) :=
  (hasSum_cor_k_three hq hx hy hz hxy hxz hyz hx1 hx2 hy1 hy2).tsum_eq

/-- Iterated `∑' m, ∑' n` form of the $k = 3$ double-series specialization
(`\label{cor k-2,3}`(b)), allowing $x, y, z = \pm 1$. -/
theorem tsum_tsum_cor_k_three {x y z q : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x + x⁻¹ ≠ y + y⁻¹) (hxz : x + x⁻¹ ≠ z + z⁻¹) (hyz : y + y⁻¹ ≠ z + z⁻¹)
    (hx1 : qPochhammerInf (q * x) q ≠ 0) (hx2 : qPochhammerInf (q / x) q ≠ 0)
    (hy1 : qPochhammerInf (q * y) q ≠ 0) (hy2 : qPochhammerInf (q / y) q ≠ 0) :
    (∑' m : ℕ, ∑' n : ℕ,
        q ^ (2 * m + n) *
          (qPochhammer y q m * qPochhammer y⁻¹ q m *
            (qPochhammer z q (m + n) * qPochhammer z⁻¹ q (m + n))) /
          (qPochhammer (q * x) q m * qPochhammer (q / x) q m *
            (qPochhammer (q * y) q (m + n) * qPochhammer (q / y) q (m + n)))) =
      qD x y * qC z y * qC z x -
        qD x z * qC z y * qC y x *
          ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
            (qPochhammerInf (q * y) q * qPochhammerInf (q / y) q)) +
        qD y z * qC z y * (qC y x - qC z x) *
          ((qPochhammerInf (q * z) q * qPochhammerInf (q / z) q) /
            (qPochhammerInf (q * x) q * qPochhammerInf (q / x) q)) := by
  have hs := (hasSum_cor_k_three hq hx hy hz hxy hxz hyz hx1 hx2 hy1 hy2).summable
  rw [← hs.tsum_prod]
  exact tsum_cor_k_three hq hx hy hz hxy hxz hyz hx1 hx2 hy1 hy2

private lemma qPochhammerInf_oddNat_one_half_ne_zero (m : ℕ) (hm_gt : 1 < m) (hm_odd : m % 2 = 1) :
    qPochhammerInf (m : ℂ) (1 / 2) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
  have hpow : (m : ℂ) = (2 : ℂ) ^ k := by
    have h2 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    calc (m : ℂ) = (m : ℂ) * (1 / 2 : ℂ) ^ k * (2 : ℂ) ^ k := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ = (2 : ℂ) ^ k := by rw [hk, one_mul]
  have hnat : m = 2 ^ k := by exact_mod_cast hpow
  cases k with
  | zero => omega
  | succ k =>
    have h2 : (2 ^ (k + 1)) % 2 = 0 := by rw [pow_succ', Nat.mul_mod_right]
    omega

/-- Concrete joint non-vacuity witness for `Papers.arxiv_2502_01875.tsum_general_identity` on a
non-degenerate $k = 3$ ($n = 2$) instance at $q = 1 / 2$ and $b = (1 / 3, 1 / 5, 1 / 7)$, showing
all hypotheses hold simultaneously. -/
theorem general_identity_witness_n2 :
    let b : Fin 3 → ℂ := ![1 / 3, 1 / 5, 1 / 7]
    let q : ℂ := 1 / 2
    (‖q‖ < 1 ∧ (∀ i : Fin 3, b i ≠ 0) ∧
      (∀ i : Fin 3, qPochhammerInf (b i) q ≠ 0 ∧ qPochhammerInf (b i)⁻¹ q ≠ 0) ∧
      (∀ i j : Fin 3, i ≠ j → b i + (b i)⁻¹ ≠ b j + (b j)⁻¹)) ∧
    (∑' m : Fin 2 → ℕ, generalSumTerm b q m) =
      (qPochhammerInf (q * b (Fin.last 2)) q * qPochhammerInf (q / b (Fin.last 2)) q) *
        (∏ i : Fin 3, (1 - b i) * (1 - (b i)⁻¹)) *
        ∑ i : Fin 3, coeffA b i / (qPochhammerInf (b i) q * qPochhammerInf (b i)⁻¹ q) := by
  intro b q
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hb0 : ∀ i : Fin 3, b i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [b]
  have hb : ∀ i : Fin 3, qPochhammerInf (b i) q ≠ 0 ∧ qPochhammerInf (b i)⁻¹ q ≠ 0 := by
    intro i; fin_cases i
    · refine ⟨TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [b]), ?_⟩
      dsimp only [b, q]; norm_num; exact qPochhammerInf_oddNat_one_half_ne_zero 3 (by norm_num) rfl
    · refine ⟨TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [b]), ?_⟩
      dsimp only [b, q]; norm_num; exact qPochhammerInf_oddNat_one_half_ne_zero 5 (by norm_num) rfl
    · refine ⟨TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [b]), ?_⟩
      dsimp only [b, q]; norm_num; exact qPochhammerInf_oddNat_one_half_ne_zero 7 (by norm_num) rfl
  have hbd : ∀ i j : Fin 3, i ≠ j → b i + (b i)⁻¹ ≠ b j + (b j)⁻¹ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [b]
  exact ⟨⟨hq, hb0, hb, hbd⟩, tsum_general_identity hq hb0 hb hbd⟩

end Corollaries

end Papers.arxiv_2502_01875
