module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Four classes
   of LCD codes from (*)-(L,P)-twisted generalized Reed-Solomon codes", arXiv:2509.14878 (v1),
   https://arxiv.org/abs/2509.14878. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14878.LCDClasses

/-!
# Concrete Finite-Field Examples for LCD Classes 1–2

This module formalizes Section 4.3 Examples 4.1–4.4 of `arXiv:2509.14878` over prime fields
`ZMod q` (`q ∈ {23, 41, 43, 61}`) (noting that Examples 4.5–4.8 are formalized in
`Papers.arxiv_2509_14878.ExamplesLast`), twist-sum calculation verification for Example 4.4, and
standing-hypothesis non-vacuity for LCD Classes 1–2:

1. **First LCD class (`2 * k + 2 * ℓ + 1 ≤ n`, initial non-unit multiplier)**:
   `lcdClassOneMdsCode` (`[12, 2, 11]_{61}`, Example 4.1) and
   `lcdClassOneNmdsCode` (`[11, 2, 9]_{23}`, Example 4.2).
2. **Second LCD class (`n = 2 * k + ℓ + r`, initial non-unit multiplier, nonzero twist sum)**:
   `lcdClassTwoMdsCode` (`[7, 2, 6]_{43}`, `r = 0`, twist sum `5 ≠ 0`, Example 4.3) and
   `lcdClassTwoNmdsCode` (`[8, 2, 6]_{41}`, `r = 1`, twist
   sum `4 ≠ 0`, Example 4.4).
3. **Example 4.4 twist-sum calculation verification**:
   `one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds_ne_neg_two` (verifying that the twist sum in
   `ZMod 41` equals `4`, rather than the printed value `-2` in `LCD__L,P_TGRS.tex:1133`).
4. **Standing-hypothesis non-vacuity witness**:
   `nonvacuity_lcdClasses_one_and_two` (joint witness for Theorem 4.1 on `lcdClassOneMdsCode` and
   Theorem 4.2 on `lcdClassTwoMdsCode`).

## Main declarations

* **First LCD class (Examples 4.1–4.2)**:
  `Papers.arxiv_2509_14878.lcdClassOneMdsAlpha`,
  `Papers.arxiv_2509_14878.lcdClassOneMdsAlpha_def`,
  `Papers.arxiv_2509_14878.lcdClassOneMdsEta`,
  `Papers.arxiv_2509_14878.lcdClassOneMdsEta_def`,
  `Papers.arxiv_2509_14878.lcdClassOneMdsWeight`,
  `Papers.arxiv_2509_14878.lcdClassOneMdsWeight_def`,
  `Papers.arxiv_2509_14878.lcdClassOneMdsCode`,
  `Papers.arxiv_2509_14878.lcdClassOneMdsCode_def`,
  `Papers.arxiv_2509_14878.X_pow_twelve_sub_C_one_eq_prod_lcdClassOneMdsAlpha`,
  `Papers.arxiv_2509_14878.starLPTGRSGenMatrix_lcdClassOneMdsCode`,
  `Papers.arxiv_2509_14878.isLCD_lcdClassOneMdsCode`,
  `Papers.arxiv_2509_14878.finrank_lcdClassOneMdsCode`,
  `Papers.arxiv_2509_14878.isMDS_lcdClassOneMdsCode`,
  `Papers.arxiv_2509_14878.hammingMinDist_lcdClassOneMdsCode`,
  `Papers.arxiv_2509_14878.lcdClassOneNmdsAlpha`,
  `Papers.arxiv_2509_14878.lcdClassOneNmdsAlpha_def`,
  `Papers.arxiv_2509_14878.lcdClassOneNmdsEta`,
  `Papers.arxiv_2509_14878.lcdClassOneNmdsEta_def`,
  `Papers.arxiv_2509_14878.lcdClassOneNmdsWeight`,
  `Papers.arxiv_2509_14878.lcdClassOneNmdsWeight_def`,
  `Papers.arxiv_2509_14878.lcdClassOneNmdsCode`,
  `Papers.arxiv_2509_14878.lcdClassOneNmdsCode_def`,
  `Papers.arxiv_2509_14878.X_pow_eleven_sub_C_one_eq_prod_lcdClassOneNmdsAlpha`,
  `Papers.arxiv_2509_14878.starLPTGRSGenMatrix_lcdClassOneNmdsCode`,
  `Papers.arxiv_2509_14878.isLCD_lcdClassOneNmdsCode`,
  `Papers.arxiv_2509_14878.finrank_lcdClassOneNmdsCode`,
  `Papers.arxiv_2509_14878.isNMDS_lcdClassOneNmdsCode`,
  `Papers.arxiv_2509_14878.hammingMinDist_lcdClassOneNmdsCode`,
  `Papers.arxiv_2509_14878.hammingMinDist_euclideanDual_lcdClassOneNmdsCode`.
* **Second LCD class (Examples 4.3–4.4)**:
  `Papers.arxiv_2509_14878.lcdClassTwoMdsAlpha`,
  `Papers.arxiv_2509_14878.lcdClassTwoMdsAlpha_def`,
  `Papers.arxiv_2509_14878.lcdClassTwoMdsEta`,
  `Papers.arxiv_2509_14878.lcdClassTwoMdsEta_def`,
  `Papers.arxiv_2509_14878.lcdClassTwoMdsWeight`,
  `Papers.arxiv_2509_14878.lcdClassTwoMdsWeight_def`,
  `Papers.arxiv_2509_14878.lcdClassTwoMdsCode`,
  `Papers.arxiv_2509_14878.lcdClassTwoMdsCode_def`,
  `Papers.arxiv_2509_14878.X_pow_seven_sub_C_one_eq_prod_lcdClassTwoMdsAlpha`,
  `Papers.arxiv_2509_14878.prod_lcdClassTwoMdsAlpha`,
  `Papers.arxiv_2509_14878.completeSymmPoly_lcdClassTwoMdsAlpha`,
  `Papers.arxiv_2509_14878.starLPTGRSGenMatrix_lcdClassTwoMdsCode`,
  `Papers.arxiv_2509_14878.one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoMds`,
  `Papers.arxiv_2509_14878.one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoMds_ne_zero`,
  `Papers.arxiv_2509_14878.isLCD_lcdClassTwoMdsCode`,
  `Papers.arxiv_2509_14878.finrank_lcdClassTwoMdsCode`,
  `Papers.arxiv_2509_14878.isMDS_lcdClassTwoMdsCode`,
  `Papers.arxiv_2509_14878.hammingMinDist_lcdClassTwoMdsCode`,
  `Papers.arxiv_2509_14878.lcdClassTwoNmdsAlpha`,
  `Papers.arxiv_2509_14878.lcdClassTwoNmdsAlpha_def`,
  `Papers.arxiv_2509_14878.lcdClassTwoNmdsEta`,
  `Papers.arxiv_2509_14878.lcdClassTwoNmdsEta_def`,
  `Papers.arxiv_2509_14878.lcdClassTwoNmdsWeight`,
  `Papers.arxiv_2509_14878.lcdClassTwoNmdsWeight_def`,
  `Papers.arxiv_2509_14878.lcdClassTwoNmdsCode`,
  `Papers.arxiv_2509_14878.lcdClassTwoNmdsCode_def`,
  `Papers.arxiv_2509_14878.X_pow_eight_sub_C_one_eq_prod_lcdClassTwoNmdsAlpha`,
  `Papers.arxiv_2509_14878.prod_lcdClassTwoNmdsAlpha`,
  `Papers.arxiv_2509_14878.completeSymmPoly_lcdClassTwoNmdsAlpha`,
  `Papers.arxiv_2509_14878.starLPTGRSGenMatrix_lcdClassTwoNmdsCode`,
  `Papers.arxiv_2509_14878.one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds`,
  `Papers.arxiv_2509_14878.one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds_ne_zero`,
  `Papers.arxiv_2509_14878.one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds_ne_neg_two`,
  `Papers.arxiv_2509_14878.isLCD_lcdClassTwoNmdsCode`,
  `Papers.arxiv_2509_14878.finrank_lcdClassTwoNmdsCode`,
  `Papers.arxiv_2509_14878.isNMDS_lcdClassTwoNmdsCode`,
  `Papers.arxiv_2509_14878.hammingMinDist_lcdClassTwoNmdsCode`,
  `Papers.arxiv_2509_14878.hammingMinDist_euclideanDual_lcdClassTwoNmdsCode`.
* **Standing-hypothesis non-vacuity witness**:
  `Papers.arxiv_2509_14878.nonvacuity_lcdClasses_one_and_two`.

## Source correspondence

* `LCD__L,P_TGRS.tex`:
  * `\label{*LPTGRSLCDMDSexample}`, `\label{table_example1.3}`:
    `Papers.arxiv_2509_14878.lcdClassOneMdsAlpha`,
    `Papers.arxiv_2509_14878.lcdClassOneMdsEta`,
    `Papers.arxiv_2509_14878.lcdClassOneMdsWeight`,
    `Papers.arxiv_2509_14878.lcdClassOneMdsCode`,
    `Papers.arxiv_2509_14878.X_pow_twelve_sub_C_one_eq_prod_lcdClassOneMdsAlpha`,
    `Papers.arxiv_2509_14878.starLPTGRSGenMatrix_lcdClassOneMdsCode`,
    `Papers.arxiv_2509_14878.isLCD_lcdClassOneMdsCode`,
    `Papers.arxiv_2509_14878.finrank_lcdClassOneMdsCode`,
    `Papers.arxiv_2509_14878.isMDS_lcdClassOneMdsCode`,
    `Papers.arxiv_2509_14878.hammingMinDist_lcdClassOneMdsCode`.
  * `\label{*LPTGRSLCDNMDSexample}`, `\label{table_example1.4}`:
    `Papers.arxiv_2509_14878.lcdClassOneNmdsAlpha`,
    `Papers.arxiv_2509_14878.lcdClassOneNmdsEta`,
    `Papers.arxiv_2509_14878.lcdClassOneNmdsWeight`,
    `Papers.arxiv_2509_14878.lcdClassOneNmdsCode`,
    `Papers.arxiv_2509_14878.X_pow_eleven_sub_C_one_eq_prod_lcdClassOneNmdsAlpha`,
    `Papers.arxiv_2509_14878.starLPTGRSGenMatrix_lcdClassOneNmdsCode`,
    `Papers.arxiv_2509_14878.isLCD_lcdClassOneNmdsCode`,
    `Papers.arxiv_2509_14878.finrank_lcdClassOneNmdsCode`,
    `Papers.arxiv_2509_14878.isNMDS_lcdClassOneNmdsCode`,
    `Papers.arxiv_2509_14878.hammingMinDist_lcdClassOneNmdsCode`,
    `Papers.arxiv_2509_14878.hammingMinDist_euclideanDual_lcdClassOneNmdsCode`.
  * `\label{*LPTGRSLCD2MDSexample}`, `\label{examplecondition}`:
    `Papers.arxiv_2509_14878.lcdClassTwoMdsAlpha`,
    `Papers.arxiv_2509_14878.lcdClassTwoMdsEta`,
    `Papers.arxiv_2509_14878.lcdClassTwoMdsWeight`,
    `Papers.arxiv_2509_14878.lcdClassTwoMdsCode`,
    `Papers.arxiv_2509_14878.X_pow_seven_sub_C_one_eq_prod_lcdClassTwoMdsAlpha`,
    `Papers.arxiv_2509_14878.prod_lcdClassTwoMdsAlpha`,
    `Papers.arxiv_2509_14878.completeSymmPoly_lcdClassTwoMdsAlpha`,
    `Papers.arxiv_2509_14878.starLPTGRSGenMatrix_lcdClassTwoMdsCode`,
    `Papers.arxiv_2509_14878.one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoMds`,
    `Papers.arxiv_2509_14878.one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoMds_ne_zero`,
    `Papers.arxiv_2509_14878.isLCD_lcdClassTwoMdsCode`,
    `Papers.arxiv_2509_14878.finrank_lcdClassTwoMdsCode`,
    `Papers.arxiv_2509_14878.isMDS_lcdClassTwoMdsCode`,
    `Papers.arxiv_2509_14878.hammingMinDist_lcdClassTwoMdsCode`.
  * `\label{*LPTGRSLCD2NMDSexample}`, `\label{table_example2.2}`:
    `Papers.arxiv_2509_14878.lcdClassTwoNmdsAlpha`,
    `Papers.arxiv_2509_14878.lcdClassTwoNmdsEta`,
    `Papers.arxiv_2509_14878.lcdClassTwoNmdsWeight`,
    `Papers.arxiv_2509_14878.lcdClassTwoNmdsCode`,
    `Papers.arxiv_2509_14878.X_pow_eight_sub_C_one_eq_prod_lcdClassTwoNmdsAlpha`,
    `Papers.arxiv_2509_14878.prod_lcdClassTwoNmdsAlpha`,
    `Papers.arxiv_2509_14878.completeSymmPoly_lcdClassTwoNmdsAlpha`,
    `Papers.arxiv_2509_14878.starLPTGRSGenMatrix_lcdClassTwoNmdsCode`,
    `Papers.arxiv_2509_14878.one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds`,
    `Papers.arxiv_2509_14878.one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds_ne_zero`,
    `Papers.arxiv_2509_14878.one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds_ne_neg_two`,
    `Papers.arxiv_2509_14878.isLCD_lcdClassTwoNmdsCode`,
    `Papers.arxiv_2509_14878.finrank_lcdClassTwoNmdsCode`,
    `Papers.arxiv_2509_14878.isNMDS_lcdClassTwoNmdsCode`,
    `Papers.arxiv_2509_14878.hammingMinDist_lcdClassTwoNmdsCode`,
    `Papers.arxiv_2509_14878.hammingMinDist_euclideanDual_lcdClassTwoNmdsCode`.

## Formalization notes

See `Papers/arxiv_2509_14878/README.md` (`## Formalization Notes`) for the twist-sum calculation
note in Example 4.4 (`LCD__L,P_TGRS.tex:1133`, `arXiv:2509.14878v1`), verified by
`Papers.arxiv_2509_14878.one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds_ne_neg_two` and
`Papers.arxiv_2509_14878.one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14878

open Polynomial Module TauCeti
open scoped BigOperators Matrix

/-! ### Private Verification Helpers -/

section Helpers

private lemma zmod_dvd_card_sub_one {q n : ℕ} [NeZero q] (hdvd : n ∣ q - 1) :
    n ∣ Fintype.card (ZMod q) - 1 := by
  rwa [ZMod.card q]

private lemma X_pow_sub_C_one_eq_prod_zmod {q n : ℕ} [Fact (Nat.Prime q)]
    (hdvd : n ∣ q - 1) {α : Fin n → ZMod q}
    (hα : Function.Injective α) (hpow : ∀ i : Fin n, α i ^ n = 1) :
    X ^ n - C (1 : ZMod q) = ∏ i : Fin n, (X - C (α i)) :=
  (X_pow_sub_C_eq_prod_iff_injective_and_pow_eq
    (lam := (1 : (ZMod q)ˣ)) (zmod_dvd_card_sub_one hdvd)).mpr ⟨hα, hpow⟩

private lemma starLPTGRSGenMatrix_two_eq {F : Type*} [Field F] {n ℓ : ℕ}
    (α v : Fin n → F) (η : Fin (ℓ + 1) → F) (r₀ r₁ : Fin n → F)
    (h₀ : ∀ s : Fin n, v s * (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (2 + (t : ℕ))) = r₀ s)
    (h₁ : ∀ s : Fin n, v s * α s = r₁ s) :
    starLPTGRSGenMatrix α v η 2 = Matrix.of ![r₀, r₁] := by
  ext i s
  fin_cases i
  · simpa [starLPTGRSGenMatrix_apply] using h₀ s
  · simpa [starLPTGRSGenMatrix_apply] using h₁ s

private lemma one_add_sum_eta_mul_starLPTGRSPhi_zmod {q n ℓ r : ℕ} [Fact (Nat.Prime q)]
    (hdvd : n ∣ q - 1) {α : Fin n → ZMod q}
    (hpoly : X ^ n - C (1 : ZMod q) = ∏ i : Fin n, (X - C (α i)))
    (η : Fin (ℓ + 1) → ZMod q) (hℓ : ℓ < n) (hr : r ≤ ℓ) {val : ZMod q}
    (hval : 1 + (∑ j : Fin (ℓ - r + 1),
      η ⟨r + (j : ℕ), by omega⟩ * η ⟨ℓ - (j : ℕ), by omega⟩) = val) :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin (ℓ + 1) ↦ r ≤ (t : ℕ)),
      η t * starLPTGRSPhi α η (ℓ + 1 + r - (t : ℕ))) = val := by
  have hn := zmod_dvd_card_sub_one hdvd
  rw [sum_eta_mul_starLPTGRSPhi_of_X_pow_sub_C_eq_prod
    (lam := (1 : (ZMod q)ˣ)) hn hpoly η hℓ hr, Units.val_one, one_mul, hval]

private lemma notMem_neg_one_zero_one_of_ne {F : Type*} [Field F] {x : F}
    (h : x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1) : x ∉ ({-1, 0, 1} : Set F) := by
  rcases h with ⟨hm1, h0, h1⟩
  simp [hm1, h0, h1]

private lemma mem_neg_one_one_of_or {F : Type*} [Field F] {x : F}
    (h : x = -1 ∨ x = 1) : x ∈ ({-1, 1} : Set F) := by
  rcases h with rfl | rfl <;> simp

private lemma isLCD_and_finrank_class_one {q n ℓ : ℕ} [Fact (Nat.Prime q)]
    {code : LinearCode (ZMod q) (Fin n)} {α v : Fin n → ZMod q} {η : Fin (ℓ + 1) → ZMod q}
    (hcode : code = starLPTGRSCode α v η 2)
    (hdvd : n ∣ q - 1) (hpoly : X ^ n - C (1 : ZMod q) = ∏ i : Fin n, (X - C (α i)))
    (hkℓ : 2 * 2 + 2 * ℓ + 1 ≤ n)
    (hv_nonunit : ∀ s : Fin n, (s : ℕ) < 2 - 1 → v s ≠ -1 ∧ v s ≠ 0 ∧ v s ≠ 1)
    (hv_unit : ∀ s : Fin n, 2 - 1 ≤ (s : ℕ) → v s = -1 ∨ v s = 1)
    (hv : ∀ s : Fin n, v s ≠ 0) :
    code.IsLCD ∧ Module.finrank (ZMod q) code = 2 := by
  subst hcode
  have hn := zmod_dvd_card_sub_one hdvd
  have hα := injective_of_X_pow_sub_C_eq_prod (lam := (1 : (ZMod q)ˣ)) hn hpoly
  exact ⟨isLCD_starLPTGRSCode_le_first (lam := (1 : (ZMod q)ˣ)) hn hpoly η (le_refl 2) hkℓ
      (fun s hs ↦ notMem_neg_one_zero_one_of_ne (hv_nonunit s hs))
      (fun s hs ↦ mem_neg_one_one_of_or (hv_unit s hs)),
    finrank_starLPTGRSCode hα hv η (by omega)⟩

private lemma isLCD_and_finrank_class_two {q n ℓ r : ℕ} [Fact (Nat.Prime q)]
    {code : LinearCode (ZMod q) (Fin n)} {α v : Fin n → ZMod q} {η : Fin (ℓ + 1) → ZMod q}
    (hcode : code = starLPTGRSCode α v η 2)
    (hdvd : n ∣ q - 1) (hpoly : X ^ n - C (1 : ZMod q) = ∏ i : Fin n, (X - C (α i)))
    (hr : r ≤ ℓ) (hn_eq : n = 2 * 2 + ℓ + r)
    (hv_nonunit : ∀ s : Fin n, (s : ℕ) < 2 - 1 → v s ≠ -1 ∧ v s ≠ 0 ∧ v s ≠ 1)
    (hv_unit : ∀ s : Fin n, 2 - 1 ≤ (s : ℕ) → v s = -1 ∨ v s = 1)
    (hv : ∀ s : Fin n, v s ≠ 0)
    (hphi :
      1 + (∑ t ∈ Finset.univ.filter (fun t : Fin (ℓ + 1) ↦ r ≤ (t : ℕ)),
        η t * starLPTGRSPhi α η (ℓ + 1 + r - (t : ℕ))) ≠ 0) :
    code.IsLCD ∧ Module.finrank (ZMod q) code = 2 := by
  subst hcode
  have hn := zmod_dvd_card_sub_one hdvd
  have hα := injective_of_X_pow_sub_C_eq_prod (lam := (1 : (ZMod q)ˣ)) hn hpoly
  exact ⟨isLCD_starLPTGRSCode_eq_first (lam := (1 : (ZMod q)ˣ)) hn hpoly η (le_refl 2) hr hn_eq
      (fun s hs ↦ notMem_neg_one_zero_one_of_ne (hv_nonunit s hs))
      (fun s hs ↦ mem_neg_one_one_of_or (hv_unit s hs)) hphi,
    finrank_starLPTGRSCode hα hv η (by omega)⟩

private lemma isMDS_and_hammingMinDist_zmod {q n ℓ : ℕ} [Fact (Nat.Prime q)]
    {code : LinearCode (ZMod q) (Fin n)} {α v : Fin n → ZMod q} {η : Fin (ℓ + 1) → ZMod q}
    (hcode : code = starLPTGRSCode α v η 2)
    (hdvd : n ∣ q - 1) (hpoly : X ^ n - C (1 : ZMod q) = ∏ i : Fin n, (X - C (α i)))
    (hkℓ : 2 + ℓ < n) (hv : ∀ s : Fin n, v s ≠ 0)
    (hratio : ∀ s a : Fin n,
      (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (2 + (t : ℕ))) * α a =
        (1 + ∑ t : Fin (ℓ + 1), η t * α a ^ (2 + (t : ℕ))) * α s → s = a) :
    IsMDS code ∧ (code : Set (Fin n → ZMod q)).hammingMinDist = n - 1 := by
  subst hcode
  have hn := zmod_dvd_card_sub_one hdvd
  have hα := injective_of_X_pow_sub_C_eq_prod (lam := (1 : (ZMod q)ˣ)) hn hpoly
  have hα0 := ne_zero_of_X_pow_sub_C_eq_prod (lam := (1 : (ZMod q)ˣ)) hn hpoly
  refine isMDS_and_hammingMinDist_starLPTGRSCode_two_of_injective hkℓ hα hv hα0 ?_
  intro s a hsa
  exact hratio s a ((div_eq_div_iff (hα0 s) (hα0 a)).mp hsa)

private lemma isNMDS_and_hammingMinDist_zmod {q n ℓ : ℕ} [Fact (Nat.Prime q)]
    {code : LinearCode (ZMod q) (Fin n)} {α v : Fin n → ZMod q} {η : Fin (ℓ + 1) → ZMod q}
    (hcode : code = starLPTGRSCode α v η 2)
    (hdvd : n ∣ q - 1) (hpoly : X ^ n - C (1 : ZMod q) = ∏ i : Fin n, (X - C (α i)))
    (hkℓ : 2 + ℓ < n) (hv : ∀ s : Fin n, v s ≠ 0)
    (hex : ∃ a b : Fin n, a ≠ b ∧
      (1 + ∑ t : Fin (ℓ + 1), η t * α a ^ (2 + (t : ℕ))) * α b =
        (1 + ∑ t : Fin (ℓ + 1), η t * α b ^ (2 + (t : ℕ))) * α a)
    (hcard : ∀ a : Fin n,
      (Finset.univ.filter fun s : Fin n ↦
        (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (2 + (t : ℕ))) * α a =
          (1 + ∑ t : Fin (ℓ + 1), η t * α a ^ (2 + (t : ℕ))) * α s).card ≤ 2) :
    IsNMDS code ∧ (code : Set (Fin n → ZMod q)).hammingMinDist = n - 2 ∧
      (code.euclideanDual : Set (Fin n → ZMod q)).hammingMinDist = 2 := by
  subst hcode
  have hn := zmod_dvd_card_sub_one hdvd
  have hα := injective_of_X_pow_sub_C_eq_prod (lam := (1 : (ZMod q)ˣ)) hn hpoly
  have hα0 := ne_zero_of_X_pow_sub_C_eq_prod (lam := (1 : (ZMod q)ˣ)) hn hpoly
  refine isNMDS_and_hammingMinDist_starLPTGRSCode_two_of_card_filter_le_two hkℓ hα hv hα0 ?_ ?_
  · obtain ⟨a, b, hab, heq⟩ := hex
    exact ⟨a, b, hab, (div_eq_div_iff (hα0 a) (hα0 b)).mpr heq⟩
  · intro a
    have hflt :
        (Finset.univ.filter fun s : Fin n ↦
          (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (2 + (t : ℕ))) / α s =
            (1 + ∑ t : Fin (ℓ + 1), η t * α a ^ (2 + (t : ℕ))) / α a) =
        Finset.univ.filter fun s : Fin n ↦
          (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (2 + (t : ℕ))) * α a =
            (1 + ∑ t : Fin (ℓ + 1), η t * α a ^ (2 + (t : ℕ))) * α s :=
      Finset.filter_congr fun s _ ↦ div_eq_div_iff (hα0 s) (hα0 a)
    rw [hflt]
    exact hcard a

end Helpers

/-! ### Local Prime-Field Witnesses and Concrete Code Constructions -/

section ConcreteExamples

/-- Local primality witness for `ZMod 23`. -/
local instance instFactPrimeTwentyThree : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- Local primality witness for `ZMod 41`. -/
local instance instFactPrimeFortyOne : Fact (Nat.Prime 41) := ⟨by decide⟩

/-- Local primality witness for `ZMod 43`. -/
local instance instFactPrimeFortyThree : Fact (Nat.Prime 43) := ⟨by decide⟩

/-- Local primality witness for `ZMod 61`. -/
local instance instFactPrimeSixtyOne : Fact (Nat.Prime 61) := ⟨by decide⟩

/-! ### 1. Example 4.1 — First LCD Class: MDS `[12, 2, 11]_{61}` Code -/

/-- Evaluation tuple `(1, 11, 13, 14, 21, 29, 32, 40, 47, 48, 50, 60)` of `12`-th roots of unity in
`ZMod 61` for the `[12, 2, 11]_{61}` LCD MDS code (Example 4.1). -/
def lcdClassOneMdsAlpha : Fin 12 → ZMod 61 :=
  ![1, 11, 13, 14, 21, 29, 32, 40, 47, 48, 50, 60]

/-- Explicit tuple formula for `lcdClassOneMdsAlpha`. -/
theorem lcdClassOneMdsAlpha_def :
    lcdClassOneMdsAlpha = ![1, 11, 13, 14, 21, 29, 32, 40, 47, 48, 50, 60] := by rfl

/-- Twist vector `(1, 2, 3, 4)` in `ZMod 61` (`ℓ = 3`) for the `[12, 2, 11]_{61}` LCD MDS code. -/
def lcdClassOneMdsEta : Fin 4 → ZMod 61 := ![1, 2, 3, 4]

/-- Explicit tuple formula for `lcdClassOneMdsEta`. -/
theorem lcdClassOneMdsEta_def : lcdClassOneMdsEta = ![1, 2, 3, 4] := by rfl

/-- Column multiplier vector `(2, 1, ..., 1)` in `ZMod 61` for the first-class `[12, 2, 11]_{61}`
LCD MDS code. -/
def lcdClassOneMdsWeight : Fin 12 → ZMod 61 := ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Explicit tuple formula for `lcdClassOneMdsWeight`. -/
theorem lcdClassOneMdsWeight_def :
    lcdClassOneMdsWeight = ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by rfl

/-- The first-class LCD MDS `[12, 2, 11]_{61}` $(*)$-$(\mathcal{L},\mathcal{P})$-twisted GRS code
over `ZMod 61`. -/
def lcdClassOneMdsCode : LinearCode (ZMod 61) (Fin 12) :=
  starLPTGRSCode lcdClassOneMdsAlpha lcdClassOneMdsWeight lcdClassOneMdsEta 2

/-- Defining equation for `lcdClassOneMdsCode`. -/
theorem lcdClassOneMdsCode_def :
    lcdClassOneMdsCode =
      starLPTGRSCode lcdClassOneMdsAlpha lcdClassOneMdsWeight lcdClassOneMdsEta 2 := by rfl

/-- Over `ZMod 61`, the binomial `X ^ 12 - C 1` splits into linear factors along
`lcdClassOneMdsAlpha`. -/
theorem X_pow_twelve_sub_C_one_eq_prod_lcdClassOneMdsAlpha :
    X ^ 12 - C (1 : ZMod 61) = ∏ i : Fin 12, (X - C (lcdClassOneMdsAlpha i)) :=
  X_pow_sub_C_one_eq_prod_zmod (by decide) (by decide) (by decide)

/-- Explicit `2 × 12` generator matrix of `lcdClassOneMdsCode` over `ZMod 61`. -/
theorem starLPTGRSGenMatrix_lcdClassOneMdsCode :
    starLPTGRSGenMatrix lcdClassOneMdsAlpha lcdClassOneMdsWeight lcdClassOneMdsEta 2 =
      Matrix.of ![![22, 25, 33, 40, 26, 8, 6, 21, 26, 19, 42, 60],
        ![2, 11, 13, 14, 21, 29, 32, 40, 47, 48, 50, 60]] :=
  starLPTGRSGenMatrix_two_eq _ _ _ _ _ (by decide) (by decide)

/-- `lcdClassOneMdsCode` is a linear complementary dual code over `ZMod 61`. -/
theorem isLCD_lcdClassOneMdsCode : lcdClassOneMdsCode.IsLCD :=
  (isLCD_and_finrank_class_one lcdClassOneMdsCode_def (by decide)
    X_pow_twelve_sub_C_one_eq_prod_lcdClassOneMdsAlpha (by decide) (by decide) (by decide)
    (by decide)).1

/-- `lcdClassOneMdsCode` has dimension `2` over `ZMod 61`. -/
theorem finrank_lcdClassOneMdsCode : Module.finrank (ZMod 61) lcdClassOneMdsCode = 2 :=
  (isLCD_and_finrank_class_one lcdClassOneMdsCode_def (by decide)
    X_pow_twelve_sub_C_one_eq_prod_lcdClassOneMdsAlpha (by decide) (by decide) (by decide)
    (by decide)).2

/-- `lcdClassOneMdsCode` is Maximum Distance Separable over `ZMod 61`. -/
theorem isMDS_lcdClassOneMdsCode : IsMDS lcdClassOneMdsCode :=
  (isMDS_and_hammingMinDist_zmod lcdClassOneMdsCode_def (by decide)
    X_pow_twelve_sub_C_one_eq_prod_lcdClassOneMdsAlpha (by decide) (by decide) (by decide)).1

/-- `lcdClassOneMdsCode` has minimum Hamming distance `11`. -/
theorem hammingMinDist_lcdClassOneMdsCode :
    (lcdClassOneMdsCode : Set (Fin 12 → ZMod 61)).hammingMinDist = 11 :=
  (isMDS_and_hammingMinDist_zmod lcdClassOneMdsCode_def (by decide)
    X_pow_twelve_sub_C_one_eq_prod_lcdClassOneMdsAlpha (by decide) (by decide) (by decide)).2

/-! ### 2. Example 4.2 — First LCD Class: NMDS `[11, 2, 9]_{23}` Code -/

/-- Evaluation tuple `(1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18)` of `11`-th roots of unity in `ZMod 23`
for the `[11, 2, 9]_{23}` LCD NMDS code (Example 4.2). -/
def lcdClassOneNmdsAlpha : Fin 11 → ZMod 23 := ![1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18]

/-- Explicit tuple formula for `lcdClassOneNmdsAlpha`. -/
theorem lcdClassOneNmdsAlpha_def :
    lcdClassOneNmdsAlpha = ![1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] := by rfl

/-- Twist vector `(1, 2, 3, 4)` in `ZMod 23` (`ℓ = 3`) for the `[11, 2, 9]_{23}` LCD NMDS code. -/
def lcdClassOneNmdsEta : Fin 4 → ZMod 23 := ![1, 2, 3, 4]

/-- Explicit tuple formula for `lcdClassOneNmdsEta`. -/
theorem lcdClassOneNmdsEta_def : lcdClassOneNmdsEta = ![1, 2, 3, 4] := by rfl

/-- Column multiplier vector `(2, 1, ..., 1)` in `ZMod 23` for the first-class `[11, 2, 9]_{23}`
LCD NMDS code. -/
def lcdClassOneNmdsWeight : Fin 11 → ZMod 23 := ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Explicit tuple formula for `lcdClassOneNmdsWeight`. -/
theorem lcdClassOneNmdsWeight_def :
    lcdClassOneNmdsWeight = ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by rfl

/-- The first-class LCD NMDS `[11, 2, 9]_{23}` $(*)$-$(\mathcal{L},\mathcal{P})$-twisted GRS code
over `ZMod 23`. -/
def lcdClassOneNmdsCode : LinearCode (ZMod 23) (Fin 11) :=
  starLPTGRSCode lcdClassOneNmdsAlpha lcdClassOneNmdsWeight lcdClassOneNmdsEta 2

/-- Defining equation for `lcdClassOneNmdsCode`. -/
theorem lcdClassOneNmdsCode_def :
    lcdClassOneNmdsCode =
      starLPTGRSCode lcdClassOneNmdsAlpha lcdClassOneNmdsWeight lcdClassOneNmdsEta 2 := by rfl

/-- Over `ZMod 23`, the binomial `X ^ 11 - C 1` splits into linear factors along
`lcdClassOneNmdsAlpha`. -/
theorem X_pow_eleven_sub_C_one_eq_prod_lcdClassOneNmdsAlpha :
    X ^ 11 - C (1 : ZMod 23) = ∏ i : Fin 11, (X - C (lcdClassOneNmdsAlpha i)) :=
  X_pow_sub_C_one_eq_prod_zmod (by decide) (by decide) (by decide)

/-- Explicit `2 × 11` generator matrix of `lcdClassOneNmdsCode` over `ZMod 23`. -/
theorem starLPTGRSGenMatrix_lcdClassOneNmdsCode :
    starLPTGRSGenMatrix lcdClassOneNmdsAlpha lcdClassOneNmdsWeight lcdClassOneNmdsEta 2 =
      Matrix.of ![![22, 13, 14, 18, 18, 9, 3, 9, 11, 13, 7],
        ![2, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18]] :=
  starLPTGRSGenMatrix_two_eq _ _ _ _ _ (by decide) (by decide)

/-- `lcdClassOneNmdsCode` is a linear complementary dual code over `ZMod 23`. -/
theorem isLCD_lcdClassOneNmdsCode : lcdClassOneNmdsCode.IsLCD :=
  (isLCD_and_finrank_class_one lcdClassOneNmdsCode_def (by decide)
    X_pow_eleven_sub_C_one_eq_prod_lcdClassOneNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).1

/-- `lcdClassOneNmdsCode` has dimension `2` over `ZMod 23`. -/
theorem finrank_lcdClassOneNmdsCode : Module.finrank (ZMod 23) lcdClassOneNmdsCode = 2 :=
  (isLCD_and_finrank_class_one lcdClassOneNmdsCode_def (by decide)
    X_pow_eleven_sub_C_one_eq_prod_lcdClassOneNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).2

/-- `lcdClassOneNmdsCode` is near MDS over `ZMod 23`. -/
theorem isNMDS_lcdClassOneNmdsCode : IsNMDS lcdClassOneNmdsCode :=
  (isNMDS_and_hammingMinDist_zmod lcdClassOneNmdsCode_def (by decide)
    X_pow_eleven_sub_C_one_eq_prod_lcdClassOneNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).1

/-- `lcdClassOneNmdsCode` has minimum Hamming distance `9`. -/
theorem hammingMinDist_lcdClassOneNmdsCode :
    (lcdClassOneNmdsCode : Set (Fin 11 → ZMod 23)).hammingMinDist = 9 :=
  (isNMDS_and_hammingMinDist_zmod lcdClassOneNmdsCode_def (by decide)
    X_pow_eleven_sub_C_one_eq_prod_lcdClassOneNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).2.1

/-- The Euclidean dual of `lcdClassOneNmdsCode` has minimum Hamming distance `2`. -/
theorem hammingMinDist_euclideanDual_lcdClassOneNmdsCode :
    (lcdClassOneNmdsCode.euclideanDual : Set (Fin 11 → ZMod 23)).hammingMinDist = 2 :=
  (isNMDS_and_hammingMinDist_zmod lcdClassOneNmdsCode_def (by decide)
    X_pow_eleven_sub_C_one_eq_prod_lcdClassOneNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).2.2

/-! ### 3. Example 4.3 — Second LCD Class: MDS `[7, 2, 6]_{43}` Code (`r = 0`) -/

/-- Evaluation tuple `(1, 4, 11, 16, 21, 35, 41)` of `7`-th roots of unity in `ZMod 43` for the
second-class `[7, 2, 6]_{43}` LCD MDS code (`r = 0`, Example 4.3). -/
def lcdClassTwoMdsAlpha : Fin 7 → ZMod 43 := ![1, 4, 11, 16, 21, 35, 41]

/-- Explicit tuple formula for `lcdClassTwoMdsAlpha`. -/
theorem lcdClassTwoMdsAlpha_def : lcdClassTwoMdsAlpha = ![1, 4, 11, 16, 21, 35, 41] := by rfl

/-- Twist vector `(1, 1, 1, 1)` in `ZMod 43` (`ℓ = 3`) for the `[7, 2, 6]_{43}` LCD MDS code. -/
def lcdClassTwoMdsEta : Fin 4 → ZMod 43 := ![1, 1, 1, 1]

/-- Explicit tuple formula for `lcdClassTwoMdsEta`. -/
theorem lcdClassTwoMdsEta_def : lcdClassTwoMdsEta = ![1, 1, 1, 1] := by rfl

/-- Column multiplier vector `(2, 1, ..., 1)` in `ZMod 43` for the second-class `[7, 2, 6]_{43}`
LCD MDS code. -/
def lcdClassTwoMdsWeight : Fin 7 → ZMod 43 := ![2, 1, 1, 1, 1, 1, 1]

/-- Explicit tuple formula for `lcdClassTwoMdsWeight`. -/
theorem lcdClassTwoMdsWeight_def : lcdClassTwoMdsWeight = ![2, 1, 1, 1, 1, 1, 1] := by rfl

/-- The second-class LCD MDS `[7, 2, 6]_{43}` $(*)$-$(\mathcal{L},\mathcal{P})$-twisted GRS code
over `ZMod 43` (`r = 0`). -/
def lcdClassTwoMdsCode : LinearCode (ZMod 43) (Fin 7) :=
  starLPTGRSCode lcdClassTwoMdsAlpha lcdClassTwoMdsWeight lcdClassTwoMdsEta 2

/-- Defining equation for `lcdClassTwoMdsCode`. -/
theorem lcdClassTwoMdsCode_def :
    lcdClassTwoMdsCode =
      starLPTGRSCode lcdClassTwoMdsAlpha lcdClassTwoMdsWeight lcdClassTwoMdsEta 2 := by rfl

/-- Over `ZMod 43`, the binomial `X ^ 7 - C 1` splits into linear factors along
`lcdClassTwoMdsAlpha`. -/
theorem X_pow_seven_sub_C_one_eq_prod_lcdClassTwoMdsAlpha :
    X ^ 7 - C (1 : ZMod 43) = ∏ i : Fin 7, (X - C (lcdClassTwoMdsAlpha i)) :=
  X_pow_sub_C_one_eq_prod_zmod (by decide) (by decide) (by decide)

/-- The product of the evaluation nodes `lcdClassTwoMdsAlpha` equals `1` in `ZMod 43`. -/
theorem prod_lcdClassTwoMdsAlpha : ∏ i : Fin 7, lcdClassTwoMdsAlpha i = 1 := by decide

/-- The complete symmetric polynomials `S_1, S_2, S_3, S_4` vanish on `lcdClassTwoMdsAlpha`. -/
theorem completeSymmPoly_lcdClassTwoMdsAlpha :
    ∀ d ∈ ({1, 2, 3, 4} : Finset ℕ), completeSymmPoly lcdClassTwoMdsAlpha d = 0 := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  exact completeSymmPoly_eq_zero_of_X_pow_sub_C_eq_prod
    (lam := (1 : (ZMod 43)ˣ)) (zmod_dvd_card_sub_one (by decide))
    X_pow_seven_sub_C_one_eq_prod_lcdClassTwoMdsAlpha (by omega) (by omega)

/-- Explicit `2 × 7` generator matrix of `lcdClassTwoMdsCode` over `ZMod 43`. -/
theorem starLPTGRSGenMatrix_lcdClassTwoMdsCode :
    starLPTGRSGenMatrix lcdClassTwoMdsAlpha lcdClassTwoMdsWeight lcdClassTwoMdsEta 2 =
      Matrix.of ![![10, 28, 28, 35, 24, 35, 24], ![2, 4, 11, 16, 21, 35, 41]] :=
  starLPTGRSGenMatrix_two_eq _ _ _ _ _ (by decide) (by decide)

/-- For `lcdClassTwoMdsCode` (`ℓ = 3, r = 0`), the twist sum
`1 + ∑_{t ≥ 0} η_t Φ_{4 - t}` evaluates to `5` in `ZMod 43`. -/
theorem one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoMds :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 0 ≤ (t : ℕ)),
      lcdClassTwoMdsEta t *
        starLPTGRSPhi lcdClassTwoMdsAlpha lcdClassTwoMdsEta (4 - (t : ℕ))) = 5 :=
  one_add_sum_eta_mul_starLPTGRSPhi_zmod (r := 0) (by decide)
    X_pow_seven_sub_C_one_eq_prod_lcdClassTwoMdsAlpha lcdClassTwoMdsEta (by decide) (by decide)
    (by decide)

/-- Nonvanishing of the twist sum `1 + ∑_{t ≥ 0} η_t Φ_{4 - t}` in `ZMod 43` for
`lcdClassTwoMdsCode`. -/
theorem one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoMds_ne_zero :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 0 ≤ (t : ℕ)),
      lcdClassTwoMdsEta t *
        starLPTGRSPhi lcdClassTwoMdsAlpha lcdClassTwoMdsEta (4 - (t : ℕ))) ≠ 0 := by
  rw [one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoMds]
  decide

/-- `lcdClassTwoMdsCode` is a linear complementary dual code over `ZMod 43`. -/
theorem isLCD_lcdClassTwoMdsCode : lcdClassTwoMdsCode.IsLCD :=
  (isLCD_and_finrank_class_two (r := 0) lcdClassTwoMdsCode_def (by decide)
    X_pow_seven_sub_C_one_eq_prod_lcdClassTwoMdsAlpha (by decide) rfl (by decide) (by decide)
    (by decide) one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoMds_ne_zero).1

/-- `lcdClassTwoMdsCode` has dimension `2` over `ZMod 43`. -/
theorem finrank_lcdClassTwoMdsCode : Module.finrank (ZMod 43) lcdClassTwoMdsCode = 2 :=
  (isLCD_and_finrank_class_two (r := 0) lcdClassTwoMdsCode_def (by decide)
    X_pow_seven_sub_C_one_eq_prod_lcdClassTwoMdsAlpha (by decide) rfl (by decide) (by decide)
    (by decide) one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoMds_ne_zero).2

/-- `lcdClassTwoMdsCode` is Maximum Distance Separable over `ZMod 43`. -/
theorem isMDS_lcdClassTwoMdsCode : IsMDS lcdClassTwoMdsCode :=
  (isMDS_and_hammingMinDist_zmod lcdClassTwoMdsCode_def (by decide)
    X_pow_seven_sub_C_one_eq_prod_lcdClassTwoMdsAlpha (by decide) (by decide) (by decide)).1

/-- `lcdClassTwoMdsCode` has minimum Hamming distance `6`. -/
theorem hammingMinDist_lcdClassTwoMdsCode :
    (lcdClassTwoMdsCode : Set (Fin 7 → ZMod 43)).hammingMinDist = 6 :=
  (isMDS_and_hammingMinDist_zmod lcdClassTwoMdsCode_def (by decide)
    X_pow_seven_sub_C_one_eq_prod_lcdClassTwoMdsAlpha (by decide) (by decide) (by decide)).2

/-! ### 4. Example 4.4 — Second LCD Class: NMDS `[8, 2, 6]_{41}` Code (`r = 1`) -/

/-- Evaluation tuple `(1, 3, 9, 14, 27, 32, 38, 40)` of `8`-th roots of unity in `ZMod 41` for the
second-class `[8, 2, 6]_{41}` LCD NMDS code (`r = 1`, Example 4.4). -/
def lcdClassTwoNmdsAlpha : Fin 8 → ZMod 41 := ![1, 3, 9, 14, 27, 32, 38, 40]

/-- Explicit tuple formula for `lcdClassTwoNmdsAlpha`. -/
theorem lcdClassTwoNmdsAlpha_def : lcdClassTwoNmdsAlpha = ![1, 3, 9, 14, 27, 32, 38, 40] := by rfl

/-- Twist vector `(1, 1, 1, 1)` in `ZMod 41` (`ℓ = 3`) for the `[8, 2, 6]_{41}` LCD NMDS code. -/
def lcdClassTwoNmdsEta : Fin 4 → ZMod 41 := ![1, 1, 1, 1]

/-- Explicit tuple formula for `lcdClassTwoNmdsEta`. -/
theorem lcdClassTwoNmdsEta_def : lcdClassTwoNmdsEta = ![1, 1, 1, 1] := by rfl

/-- Column multiplier vector `(2, 1, ..., 1)` in `ZMod 41` for the second-class `[8, 2, 6]_{41}`
LCD NMDS code. -/
def lcdClassTwoNmdsWeight : Fin 8 → ZMod 41 := ![2, 1, 1, 1, 1, 1, 1, 1]

/-- Explicit tuple formula for `lcdClassTwoNmdsWeight`. -/
theorem lcdClassTwoNmdsWeight_def : lcdClassTwoNmdsWeight = ![2, 1, 1, 1, 1, 1, 1, 1] := by rfl

/-- The second-class LCD NMDS `[8, 2, 6]_{41}` $(*)$-$(\mathcal{L},\mathcal{P})$-twisted GRS code
over `ZMod 41` (`r = 1`). -/
def lcdClassTwoNmdsCode : LinearCode (ZMod 41) (Fin 8) :=
  starLPTGRSCode lcdClassTwoNmdsAlpha lcdClassTwoNmdsWeight lcdClassTwoNmdsEta 2

/-- Defining equation for `lcdClassTwoNmdsCode`. -/
theorem lcdClassTwoNmdsCode_def :
    lcdClassTwoNmdsCode =
      starLPTGRSCode lcdClassTwoNmdsAlpha lcdClassTwoNmdsWeight lcdClassTwoNmdsEta 2 := by rfl

/-- Over `ZMod 41`, the binomial `X ^ 8 - C 1` splits into linear factors along
`lcdClassTwoNmdsAlpha`. -/
theorem X_pow_eight_sub_C_one_eq_prod_lcdClassTwoNmdsAlpha :
    X ^ 8 - C (1 : ZMod 41) = ∏ i : Fin 8, (X - C (lcdClassTwoNmdsAlpha i)) :=
  X_pow_sub_C_one_eq_prod_zmod (by decide) (by decide) (by decide)

/-- The product of the evaluation nodes `lcdClassTwoNmdsAlpha` equals `-1` in `ZMod 41`. -/
theorem prod_lcdClassTwoNmdsAlpha : ∏ i : Fin 8, lcdClassTwoNmdsAlpha i = -1 := by decide

/-- The complete symmetric polynomials `S_1` and `S_2` vanish on `lcdClassTwoNmdsAlpha`. -/
theorem completeSymmPoly_lcdClassTwoNmdsAlpha :
    ∀ d ∈ ({1, 2} : Finset ℕ), completeSymmPoly lcdClassTwoNmdsAlpha d = 0 := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  exact completeSymmPoly_eq_zero_of_X_pow_sub_C_eq_prod
    (lam := (1 : (ZMod 41)ˣ)) (zmod_dvd_card_sub_one (by decide))
    X_pow_eight_sub_C_one_eq_prod_lcdClassTwoNmdsAlpha (by omega) (by omega)

/-- Explicit `2 × 8` generator matrix of `lcdClassTwoNmdsCode` over `ZMod 41`. -/
theorem starLPTGRSGenMatrix_lcdClassTwoNmdsCode :
    starLPTGRSGenMatrix lcdClassTwoNmdsAlpha lcdClassTwoNmdsWeight lcdClassTwoNmdsEta 2 =
      Matrix.of ![![10, 33, 1, 15, 8, 1, 26, 1], ![2, 3, 9, 14, 27, 32, 38, 40]] :=
  starLPTGRSGenMatrix_two_eq _ _ _ _ _ (by decide) (by decide)

/-- For `lcdClassTwoNmdsCode` (`ℓ = 3, r = 1`), the twist sum
`1 + ∑_{t ≥ 1} η_t Φ_{5 - t}` evaluates to `4` in `ZMod 41`. -/
theorem one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 1 ≤ (t : ℕ)),
      lcdClassTwoNmdsEta t *
        starLPTGRSPhi lcdClassTwoNmdsAlpha lcdClassTwoNmdsEta (5 - (t : ℕ))) = 4 :=
  one_add_sum_eta_mul_starLPTGRSPhi_zmod (r := 1) (by decide)
    X_pow_eight_sub_C_one_eq_prod_lcdClassTwoNmdsAlpha lcdClassTwoNmdsEta (by decide) (by decide)
    (by decide)

/-- Nonvanishing of the twist sum `1 + ∑_{t ≥ 1} η_t Φ_{5 - t}` in `ZMod 41` for
`lcdClassTwoNmdsCode`. -/
theorem one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds_ne_zero :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 1 ≤ (t : ℕ)),
      lcdClassTwoNmdsEta t *
        starLPTGRSPhi lcdClassTwoNmdsAlpha lcdClassTwoNmdsEta (5 - (t : ℕ))) ≠ 0 := by
  rw [one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds]
  decide

/-- In Example 4.4, the `r = 1` twist sum in `ZMod 41` equals `4` rather than `-2`
(`LCD__L,P_TGRS.tex:1133`). -/
theorem one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds_ne_neg_two :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 1 ≤ (t : ℕ)),
      lcdClassTwoNmdsEta t *
        starLPTGRSPhi lcdClassTwoNmdsAlpha lcdClassTwoNmdsEta (5 - (t : ℕ))) ≠
      (-2 : ZMod 41) := by
  rw [one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds]
  decide

/-- `lcdClassTwoNmdsCode` is a linear complementary dual code over `ZMod 41`. -/
theorem isLCD_lcdClassTwoNmdsCode : lcdClassTwoNmdsCode.IsLCD :=
  (isLCD_and_finrank_class_two (r := 1) lcdClassTwoNmdsCode_def (by decide)
    X_pow_eight_sub_C_one_eq_prod_lcdClassTwoNmdsAlpha (by decide) rfl (by decide) (by decide)
    (by decide) one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds_ne_zero).1

/-- `lcdClassTwoNmdsCode` has dimension `2` over `ZMod 41`. -/
theorem finrank_lcdClassTwoNmdsCode : Module.finrank (ZMod 41) lcdClassTwoNmdsCode = 2 :=
  (isLCD_and_finrank_class_two (r := 1) lcdClassTwoNmdsCode_def (by decide)
    X_pow_eight_sub_C_one_eq_prod_lcdClassTwoNmdsAlpha (by decide) rfl (by decide) (by decide)
    (by decide) one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoNmds_ne_zero).2

/-- `lcdClassTwoNmdsCode` is near MDS over `ZMod 41`. -/
theorem isNMDS_lcdClassTwoNmdsCode : IsNMDS lcdClassTwoNmdsCode :=
  (isNMDS_and_hammingMinDist_zmod lcdClassTwoNmdsCode_def (by decide)
    X_pow_eight_sub_C_one_eq_prod_lcdClassTwoNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).1

/-- `lcdClassTwoNmdsCode` has minimum Hamming distance `6`. -/
theorem hammingMinDist_lcdClassTwoNmdsCode :
    (lcdClassTwoNmdsCode : Set (Fin 8 → ZMod 41)).hammingMinDist = 6 :=
  (isNMDS_and_hammingMinDist_zmod lcdClassTwoNmdsCode_def (by decide)
    X_pow_eight_sub_C_one_eq_prod_lcdClassTwoNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).2.1

/-- The Euclidean dual of `lcdClassTwoNmdsCode` has minimum Hamming distance `2`. -/
theorem hammingMinDist_euclideanDual_lcdClassTwoNmdsCode :
    (lcdClassTwoNmdsCode.euclideanDual : Set (Fin 8 → ZMod 41)).hammingMinDist = 2 :=
  (isNMDS_and_hammingMinDist_zmod lcdClassTwoNmdsCode_def (by decide)
    X_pow_eight_sub_C_one_eq_prod_lcdClassTwoNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).2.2

/-! ### 5. Standing-Hypothesis Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for all standing and local hypotheses of Theorem 4.1 on
`lcdClassOneMdsCode` over `ZMod 61` and Theorem 4.2 on `lcdClassTwoMdsCode` over `ZMod 43`. -/
theorem nonvacuity_lcdClasses_one_and_two :
    (Odd (Fintype.card (ZMod 61)) ∧ (2 : ℕ) ≤ 2 ∧ 2 * 2 + 2 * 3 + 1 ≤ 12 ∧
      12 ∣ Fintype.card (ZMod 61) - 1 ∧
      orderOf (1 : (ZMod 61)ˣ) ∣ (Fintype.card (ZMod 61) - 1) / 12 ∧
      (∀ i : Fin 12, lcdClassOneMdsAlpha i ≠ 0) ∧
      Function.Injective lcdClassOneMdsAlpha ∧
      X ^ 12 - C (1 : ZMod 61) = ∏ i : Fin 12, (X - C (lcdClassOneMdsAlpha i)) ∧
      lcdClassOneMdsEta ≠ 0 ∧
      (∀ s : Fin 12, lcdClassOneMdsWeight s ≠ 0) ∧
      (∀ s : Fin 12, (s : ℕ) < 2 - 1 →
        lcdClassOneMdsWeight s ∉ ({-1, 0, 1} : Set (ZMod 61))) ∧
      (∀ s : Fin 12, 2 - 1 ≤ (s : ℕ) →
        lcdClassOneMdsWeight s ∈ ({-1, 1} : Set (ZMod 61))) ∧
      lcdClassOneMdsCode.IsLCD) ∧
    (Odd (Fintype.card (ZMod 43)) ∧ (2 : ℕ) ≤ 2 ∧ (0 : ℕ) ≤ 3 ∧
      (7 : ℕ) = 2 * 2 + 3 + 0 ∧
      7 ∣ Fintype.card (ZMod 43) - 1 ∧
      orderOf (1 : (ZMod 43)ˣ) ∣ (Fintype.card (ZMod 43) - 1) / 7 ∧
      (∀ i : Fin 7, lcdClassTwoMdsAlpha i ≠ 0) ∧
      Function.Injective lcdClassTwoMdsAlpha ∧
      X ^ 7 - C (1 : ZMod 43) = ∏ i : Fin 7, (X - C (lcdClassTwoMdsAlpha i)) ∧
      lcdClassTwoMdsEta ≠ 0 ∧
      (∀ s : Fin 7, lcdClassTwoMdsWeight s ≠ 0) ∧
      (∀ s : Fin 7, (s : ℕ) < 2 - 1 →
        lcdClassTwoMdsWeight s ∉ ({-1, 0, 1} : Set (ZMod 43))) ∧
      (∀ s : Fin 7, 2 - 1 ≤ (s : ℕ) →
        lcdClassTwoMdsWeight s ∈ ({-1, 1} : Set (ZMod 43))) ∧
      1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 0 ≤ (t : ℕ)),
        lcdClassTwoMdsEta t *
          starLPTGRSPhi lcdClassTwoMdsAlpha lcdClassTwoMdsEta (4 - (t : ℕ))) ≠ 0 ∧
      lcdClassTwoMdsCode.IsLCD) := by
  refine ⟨⟨by rw [ZMod.card]; decide, le_rfl, by decide, by rw [ZMod.card]; decide, ?_,
    by decide, by decide, X_pow_twelve_sub_C_one_eq_prod_lcdClassOneMdsAlpha, by decide, by decide,
    fun s hs ↦ notMem_neg_one_zero_one_of_ne (by revert s hs; decide),
    fun s hs ↦ mem_neg_one_one_of_or (by revert s hs; decide),
    isLCD_lcdClassOneMdsCode⟩,
    ⟨by rw [ZMod.card]; decide, le_rfl, by decide, rfl, by rw [ZMod.card]; decide, ?_,
    by decide, by decide, X_pow_seven_sub_C_one_eq_prod_lcdClassTwoMdsAlpha, by decide, by decide,
    fun s hs ↦ notMem_neg_one_zero_one_of_ne (by revert s hs; decide),
    fun s hs ↦ mem_neg_one_one_of_or (by revert s hs; decide),
    one_add_sum_eta_mul_starLPTGRSPhi_lcdClassTwoMds_ne_zero,
    isLCD_lcdClassTwoMdsCode⟩⟩ <;>
  · rw [orderOf_one]
    exact one_dvd _

end ConcreteExamples

end Papers.arxiv_2509_14878
