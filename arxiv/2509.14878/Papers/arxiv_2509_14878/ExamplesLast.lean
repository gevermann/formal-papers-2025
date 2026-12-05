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
# Concrete Finite-Field Examples for LCD Classes 3–4 and Non-Vacuity Witnesses

This module formalizes Section 4.3 Examples 4.5–4.8 of `arXiv:2509.14878` over prime fields
`ZMod q` (`q ∈ {23, 29, 61, 73}`), Case-1 discrepancy verification for Example 4.7, and joint
standing-hypothesis non-vacuity witness theorems:

1. **Third LCD class (`2 * k + 2 * ℓ + 1 ≤ n`, terminal non-unit multiplier)**:
   `lcdClassThreeMdsCode` (`[12, 2, 11]_{61}`, Example 4.5) and
   `lcdClassThreeNmdsCode` (`[11, 2, 9]_{23}`, Example 4.6).
2. **Fourth LCD class (`n = 2 * k + ℓ + r`, terminal non-unit multiplier, nonzero twist sum)**:
   `lcdClassFourMdsCode` (`[9, 2, 8]_{73}`, `r = 2`, twist sum `25 ≠ 0`, `r = 1` sum `26 ≠ 0`,
   Example 4.7) and `lcdClassFourNmdsCode` (`[7, 2, 5]_{29}`,
   `r = 0`, twist sum `5 ≠ 0`, Example 4.8).
3. **Example 4.7 Case-1 discrepancy verification**:
   `nine_ne_two_mul_two_add_three_add_one` (`9 ≠ 2 * 2 + 3 + 1`, refuting `r = 1`) and
   `one_add_sum_eta_mul_starLPTGRSPhi_lcdClassFourMds_ne_twentyOne` /
   `one_add_sum_eta_mul_starLPTGRSPhi_two_lcdClassFourMds_ne_twentyOne` (refuting the printed sum
   `21` in `LCD__L,P_TGRS.tex:1166,1185`).
4. **Standing-hypothesis non-vacuity witnesses**:
   `nonvacuity_parityCheck_starLPTGRSCode` and `nonvacuity_lcdClasses_three_and_four`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14878

open Polynomial Module TauCeti
open scoped BigOperators Matrix

/-! ### Private Verification Helpers -/

section Helpers

private lemma zmod_dvd_card_sub_one {q n : ℕ} [NeZero q] (hdvd : n ∣ q - 1) :
    n ∣ Fintype.card (ZMod q) - 1 := by rwa [ZMod.card q]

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
  rcases h with ⟨hm1, h0, h1⟩; simp [hm1, h0, h1]

private lemma mem_neg_one_one_of_or {F : Type*} [Field F] {x : F}
    (h : x = -1 ∨ x = 1) : x ∈ ({-1, 1} : Set F) := by
  rcases h with rfl | rfl <;> simp

private lemma isLCD_and_finrank_class_three {q n ℓ : ℕ} [Fact (Nat.Prime q)]
    {code : LinearCode (ZMod q) (Fin n)} {α v : Fin n → ZMod q} {η : Fin (ℓ + 1) → ZMod q}
    (hcode : code = starLPTGRSCode α v η 2)
    (hdvd : n ∣ q - 1) (hpoly : X ^ n - C (1 : ZMod q) = ∏ i : Fin n, (X - C (α i)))
    (hkℓ : 2 * 2 + 2 * ℓ + 1 ≤ n)
    (hv_unit : ∀ s : Fin n, (s : ℕ) < n - 2 + 1 → v s = -1 ∨ v s = 1)
    (hv_nonunit : ∀ s : Fin n, n - 2 + 1 ≤ (s : ℕ) → v s ≠ -1 ∧ v s ≠ 0 ∧ v s ≠ 1)
    (hv : ∀ s : Fin n, v s ≠ 0) :
    code.IsLCD ∧ Module.finrank (ZMod q) code = 2 := by
  subst hcode
  have hn := zmod_dvd_card_sub_one hdvd
  have hα := injective_of_X_pow_sub_C_eq_prod (lam := (1 : (ZMod q)ˣ)) hn hpoly
  exact ⟨isLCD_starLPTGRSCode_le_last (lam := (1 : (ZMod q)ˣ)) hn hpoly η (le_refl 2) hkℓ
      (fun s hs ↦ mem_neg_one_one_of_or (hv_unit s hs))
      (fun s hs ↦ notMem_neg_one_zero_one_of_ne (hv_nonunit s hs)),
    finrank_starLPTGRSCode hα hv η (by omega)⟩

private lemma isLCD_and_finrank_class_four {q n ℓ r : ℕ} [Fact (Nat.Prime q)]
    {code : LinearCode (ZMod q) (Fin n)} {α v : Fin n → ZMod q} {η : Fin (ℓ + 1) → ZMod q}
    (hcode : code = starLPTGRSCode α v η 2)
    (hdvd : n ∣ q - 1) (hpoly : X ^ n - C (1 : ZMod q) = ∏ i : Fin n, (X - C (α i)))
    (hr : r ≤ ℓ) (hn_eq : n = 2 * 2 + ℓ + r)
    (hv_unit : ∀ s : Fin n, (s : ℕ) < n - 2 + 1 → v s = -1 ∨ v s = 1)
    (hv_nonunit : ∀ s : Fin n, n - 2 + 1 ≤ (s : ℕ) → v s ≠ -1 ∧ v s ≠ 0 ∧ v s ≠ 1)
    (hv : ∀ s : Fin n, v s ≠ 0)
    (hphi :
      1 + (∑ t ∈ Finset.univ.filter (fun t : Fin (ℓ + 1) ↦ r ≤ (t : ℕ)),
        η t * starLPTGRSPhi α η (ℓ + 1 + r - (t : ℕ))) ≠ 0) :
    code.IsLCD ∧ Module.finrank (ZMod q) code = 2 := by
  subst hcode
  have hn := zmod_dvd_card_sub_one hdvd
  have hα := injective_of_X_pow_sub_C_eq_prod (lam := (1 : (ZMod q)ˣ)) hn hpoly
  exact ⟨isLCD_starLPTGRSCode_eq_last (lam := (1 : (ZMod q)ˣ)) hn hpoly η (le_refl 2) hr hn_eq
      (fun s hs ↦ mem_neg_one_one_of_or (hv_unit s hs))
      (fun s hs ↦ notMem_neg_one_zero_one_of_ne (hv_nonunit s hs)) hphi,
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
  exact isMDS_and_hammingMinDist_starLPTGRSCode_two_of_injective hkℓ hα hv hα0
    fun s a hsa ↦ hratio s a ((div_eq_div_iff (hα0 s) (hα0 a)).mp hsa)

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
  refine isNMDS_and_hammingMinDist_starLPTGRSCode_two_of_card_filter_le_two hkℓ hα hv hα0
    (let ⟨a, b, hab, heq⟩ := hex; ⟨a, b, hab, (div_eq_div_iff (hα0 a) (hα0 b)).mpr heq⟩)
    fun a ↦ ?_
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
local instance instFactPrimeTwentyThreeLast : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- Local primality witness for `ZMod 29`. -/
local instance instFactPrimeTwentyNine : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Local primality witness for `ZMod 61`. -/
local instance instFactPrimeSixtyOneLast : Fact (Nat.Prime 61) := ⟨by decide⟩

/-- Local primality witness for `ZMod 73`. -/
local instance instFactPrimeSeventyThree : Fact (Nat.Prime 73) := ⟨by decide⟩

/-! ### 1. Example 4.5 — Third LCD Class: MDS `[12, 2, 11]_{61}` Code -/

/-- Evaluation tuple `(1, 11, 13, 14, 21, 29, 32, 40, 47, 48, 50, 60)` in `ZMod 61`
(Example 4.5). -/
def lcdClassThreeMdsAlpha : Fin 12 → ZMod 61 := ![1, 11, 13, 14, 21, 29, 32, 40, 47, 48, 50, 60]

/-- Explicit tuple formula for `lcdClassThreeMdsAlpha`. -/
theorem lcdClassThreeMdsAlpha_def :
    lcdClassThreeMdsAlpha = ![1, 11, 13, 14, 21, 29, 32, 40, 47, 48, 50, 60] := by rfl

/-- Twist vector `(1, 2, 3, 4)` in `ZMod 61` (`ℓ = 3`) for `lcdClassThreeMdsCode`. -/
def lcdClassThreeMdsEta : Fin 4 → ZMod 61 := ![1, 2, 3, 4]

/-- Explicit tuple formula for `lcdClassThreeMdsEta`. -/
theorem lcdClassThreeMdsEta_def : lcdClassThreeMdsEta = ![1, 2, 3, 4] := by rfl

/-- Column multipliers `(-1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 2)` in `ZMod 61`. -/
def lcdClassThreeMdsWeight : Fin 12 → ZMod 61 := ![-1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 2]

/-- Explicit tuple formula for `lcdClassThreeMdsWeight`. -/
theorem lcdClassThreeMdsWeight_def :
    lcdClassThreeMdsWeight = ![-1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 2] := by rfl

/-- Third-class LCD MDS `[12, 2, 11]_{61}` $(*)$-$(\mathcal{L},\mathcal{P})$-TGRS code. -/
def lcdClassThreeMdsCode : LinearCode (ZMod 61) (Fin 12) :=
  starLPTGRSCode lcdClassThreeMdsAlpha lcdClassThreeMdsWeight lcdClassThreeMdsEta 2

/-- Defining equation for `lcdClassThreeMdsCode`. -/
theorem lcdClassThreeMdsCode_def :
    lcdClassThreeMdsCode =
      starLPTGRSCode lcdClassThreeMdsAlpha lcdClassThreeMdsWeight lcdClassThreeMdsEta 2 := by rfl

/-- Over `ZMod 61`, `X ^ 12 - C 1` splits into linear factors along `lcdClassThreeMdsAlpha`. -/
theorem X_pow_twelve_sub_C_one_eq_prod_lcdClassThreeMdsAlpha :
    X ^ 12 - C (1 : ZMod 61) = ∏ i : Fin 12, (X - C (lcdClassThreeMdsAlpha i)) :=
  X_pow_sub_C_one_eq_prod_zmod (by decide) (by decide) (by decide)

/-- Explicit `2 × 12` generator matrix of `lcdClassThreeMdsCode` over `ZMod 61`. -/
theorem starLPTGRSGenMatrix_lcdClassThreeMdsCode :
    starLPTGRSGenMatrix lcdClassThreeMdsAlpha lcdClassThreeMdsWeight lcdClassThreeMdsEta 2 =
      Matrix.of ![![50, 25, 28, 21, 35, 8, 6, 21, 26, 19, 19, 59],
        ![60, 11, 48, 47, 40, 29, 32, 40, 47, 48, 11, 59]] :=
  starLPTGRSGenMatrix_two_eq _ _ _ _ _ (by decide) (by decide)

/-- `lcdClassThreeMdsCode` is a linear complementary dual code over `ZMod 61`. -/
theorem isLCD_lcdClassThreeMdsCode : lcdClassThreeMdsCode.IsLCD :=
  (isLCD_and_finrank_class_three lcdClassThreeMdsCode_def (by decide)
    X_pow_twelve_sub_C_one_eq_prod_lcdClassThreeMdsAlpha (by decide) (by decide) (by decide)
    (by decide)).1

/-- `lcdClassThreeMdsCode` has dimension `2` over `ZMod 61`. -/
theorem finrank_lcdClassThreeMdsCode : Module.finrank (ZMod 61) lcdClassThreeMdsCode = 2 :=
  (isLCD_and_finrank_class_three lcdClassThreeMdsCode_def (by decide)
    X_pow_twelve_sub_C_one_eq_prod_lcdClassThreeMdsAlpha (by decide) (by decide) (by decide)
    (by decide)).2

/-- `lcdClassThreeMdsCode` is Maximum Distance Separable over `ZMod 61`. -/
theorem isMDS_lcdClassThreeMdsCode : IsMDS lcdClassThreeMdsCode :=
  (isMDS_and_hammingMinDist_zmod lcdClassThreeMdsCode_def (by decide)
    X_pow_twelve_sub_C_one_eq_prod_lcdClassThreeMdsAlpha (by decide) (by decide) (by decide)).1

/-- `lcdClassThreeMdsCode` has minimum Hamming distance `11`. -/
theorem hammingMinDist_lcdClassThreeMdsCode :
    (lcdClassThreeMdsCode : Set (Fin 12 → ZMod 61)).hammingMinDist = 11 :=
  (isMDS_and_hammingMinDist_zmod lcdClassThreeMdsCode_def (by decide)
    X_pow_twelve_sub_C_one_eq_prod_lcdClassThreeMdsAlpha (by decide) (by decide) (by decide)).2

/-! ### 2. Example 4.6 — Third LCD Class: NMDS `[11, 2, 9]_{23}` Code -/

/-- Evaluation tuple `(1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18)` in `ZMod 23` (Example 4.6). -/
def lcdClassThreeNmdsAlpha : Fin 11 → ZMod 23 := ![1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18]

/-- Explicit tuple formula for `lcdClassThreeNmdsAlpha`. -/
theorem lcdClassThreeNmdsAlpha_def :
    lcdClassThreeNmdsAlpha = ![1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] := by rfl

/-- Twist vector `(1, 2, 3, 4)` in `ZMod 23` (`ℓ = 3`) for `lcdClassThreeNmdsCode`. -/
def lcdClassThreeNmdsEta : Fin 4 → ZMod 23 := ![1, 2, 3, 4]

/-- Explicit tuple formula for `lcdClassThreeNmdsEta`. -/
theorem lcdClassThreeNmdsEta_def : lcdClassThreeNmdsEta = ![1, 2, 3, 4] := by rfl

/-- Column multipliers `(-1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 2)` in `ZMod 23`. -/
def lcdClassThreeNmdsWeight : Fin 11 → ZMod 23 := ![-1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 2]

/-- Explicit tuple formula for `lcdClassThreeNmdsWeight`. -/
theorem lcdClassThreeNmdsWeight_def :
    lcdClassThreeNmdsWeight = ![-1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 2] := by rfl

/-- Third-class LCD NMDS `[11, 2, 9]_{23}` $(*)$-$(\mathcal{L},\mathcal{P})$-TGRS code. -/
def lcdClassThreeNmdsCode : LinearCode (ZMod 23) (Fin 11) :=
  starLPTGRSCode lcdClassThreeNmdsAlpha lcdClassThreeNmdsWeight lcdClassThreeNmdsEta 2

/-- Defining equation for `lcdClassThreeNmdsCode`. -/
theorem lcdClassThreeNmdsCode_def :
    lcdClassThreeNmdsCode =
      starLPTGRSCode lcdClassThreeNmdsAlpha lcdClassThreeNmdsWeight lcdClassThreeNmdsEta 2 := by rfl

/-- Over `ZMod 23`, `X ^ 11 - C 1` splits into linear factors along `lcdClassThreeNmdsAlpha`. -/
theorem X_pow_eleven_sub_C_one_eq_prod_lcdClassThreeNmdsAlpha :
    X ^ 11 - C (1 : ZMod 23) = ∏ i : Fin 11, (X - C (lcdClassThreeNmdsAlpha i)) :=
  X_pow_sub_C_one_eq_prod_zmod (by decide) (by decide) (by decide)

/-- Explicit `2 × 11` generator matrix of `lcdClassThreeNmdsCode` over `ZMod 23`. -/
theorem starLPTGRSGenMatrix_lcdClassThreeNmdsCode :
    starLPTGRSGenMatrix lcdClassThreeNmdsAlpha lcdClassThreeNmdsWeight lcdClassThreeNmdsEta 2 =
      Matrix.of ![![12, 13, 9, 5, 5, 14, 3, 14, 12, 10, 14],
        ![22, 2, 20, 19, 17, 15, 9, 11, 10, 7, 13]] :=
  starLPTGRSGenMatrix_two_eq _ _ _ _ _ (by decide) (by decide)

/-- `lcdClassThreeNmdsCode` is a linear complementary dual code over `ZMod 23`. -/
theorem isLCD_lcdClassThreeNmdsCode : lcdClassThreeNmdsCode.IsLCD :=
  (isLCD_and_finrank_class_three lcdClassThreeNmdsCode_def (by decide)
    X_pow_eleven_sub_C_one_eq_prod_lcdClassThreeNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).1

/-- `lcdClassThreeNmdsCode` has dimension `2` over `ZMod 23`. -/
theorem finrank_lcdClassThreeNmdsCode : Module.finrank (ZMod 23) lcdClassThreeNmdsCode = 2 :=
  (isLCD_and_finrank_class_three lcdClassThreeNmdsCode_def (by decide)
    X_pow_eleven_sub_C_one_eq_prod_lcdClassThreeNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).2

/-- `lcdClassThreeNmdsCode` is near MDS over `ZMod 23`. -/
theorem isNMDS_lcdClassThreeNmdsCode : IsNMDS lcdClassThreeNmdsCode :=
  (isNMDS_and_hammingMinDist_zmod lcdClassThreeNmdsCode_def (by decide)
    X_pow_eleven_sub_C_one_eq_prod_lcdClassThreeNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).1

/-- `lcdClassThreeNmdsCode` has minimum Hamming distance `9`. -/
theorem hammingMinDist_lcdClassThreeNmdsCode :
    (lcdClassThreeNmdsCode : Set (Fin 11 → ZMod 23)).hammingMinDist = 9 :=
  (isNMDS_and_hammingMinDist_zmod lcdClassThreeNmdsCode_def (by decide)
    X_pow_eleven_sub_C_one_eq_prod_lcdClassThreeNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).2.1

/-- The Euclidean dual of `lcdClassThreeNmdsCode` has minimum Hamming distance `2`. -/
theorem hammingMinDist_euclideanDual_lcdClassThreeNmdsCode :
    (lcdClassThreeNmdsCode.euclideanDual : Set (Fin 11 → ZMod 23)).hammingMinDist = 2 :=
  (isNMDS_and_hammingMinDist_zmod lcdClassThreeNmdsCode_def (by decide)
    X_pow_eleven_sub_C_one_eq_prod_lcdClassThreeNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).2.2

/-! ### 3. Example 4.7 — Fourth LCD Class: MDS `[9, 2, 8]_{73}` Code (`r = 2`) -/

/-- Evaluation tuple `(1, 2, 4, 8, 16, 32, 37, 55, 64)` in `ZMod 73` (`n = 2 * 2 + 3 + 2`). -/
def lcdClassFourMdsAlpha : Fin 9 → ZMod 73 := ![1, 2, 4, 8, 16, 32, 37, 55, 64]

/-- Explicit tuple formula for `lcdClassFourMdsAlpha`. -/
theorem lcdClassFourMdsAlpha_def :
    lcdClassFourMdsAlpha = ![1, 2, 4, 8, 16, 32, 37, 55, 64] := by rfl

/-- Twist vector `(1, 2, 3, 4)` in `ZMod 73` (`ℓ = 3`) for `lcdClassFourMdsCode`. -/
def lcdClassFourMdsEta : Fin 4 → ZMod 73 := ![1, 2, 3, 4]

/-- Explicit tuple formula for `lcdClassFourMdsEta`. -/
theorem lcdClassFourMdsEta_def : lcdClassFourMdsEta = ![1, 2, 3, 4] := by rfl

/-- Column multipliers `(1, 1, -1, -1, -1, 1, 1, -1, 2)` in `ZMod 73`. -/
def lcdClassFourMdsWeight : Fin 9 → ZMod 73 := ![1, 1, -1, -1, -1, 1, 1, -1, 2]

/-- Explicit tuple formula for `lcdClassFourMdsWeight`. -/
theorem lcdClassFourMdsWeight_def :
    lcdClassFourMdsWeight = ![1, 1, -1, -1, -1, 1, 1, -1, 2] := by rfl

/-- Fourth-class LCD MDS `[9, 2, 8]_{73}` $(*)$-$(\mathcal{L},\mathcal{P})$-TGRS code (`r = 2`). -/
def lcdClassFourMdsCode : LinearCode (ZMod 73) (Fin 9) :=
  starLPTGRSCode lcdClassFourMdsAlpha lcdClassFourMdsWeight lcdClassFourMdsEta 2

/-- Defining equation for `lcdClassFourMdsCode`. -/
theorem lcdClassFourMdsCode_def :
    lcdClassFourMdsCode =
      starLPTGRSCode lcdClassFourMdsAlpha lcdClassFourMdsWeight lcdClassFourMdsEta 2 := by rfl

/-- Over `ZMod 73`, `X ^ 9 - C 1` splits into linear factors along `lcdClassFourMdsAlpha`. -/
theorem X_pow_nine_sub_C_one_eq_prod_lcdClassFourMdsAlpha :
    X ^ 9 - C (1 : ZMod 73) = ∏ i : Fin 9, (X - C (lcdClassFourMdsAlpha i)) :=
  X_pow_sub_C_one_eq_prod_zmod (by decide) (by decide) (by decide)

/-- The product of the evaluation nodes `lcdClassFourMdsAlpha` equals `1` in `ZMod 73`. -/
theorem prod_lcdClassFourMdsAlpha : ∏ i : Fin 9, lcdClassFourMdsAlpha i = 1 := by decide

/-- The complete symmetric polynomials `S_1` and `S_2` vanish on `lcdClassFourMdsAlpha`. -/
theorem completeSymmPoly_lcdClassFourMdsAlpha :
    ∀ d ∈ ({1, 2} : Finset ℕ), completeSymmPoly lcdClassFourMdsAlpha d = 0 := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  exact completeSymmPoly_eq_zero_of_X_pow_sub_C_eq_prod
    (lam := (1 : (ZMod 73)ˣ)) (zmod_dvd_card_sub_one (by decide))
    X_pow_nine_sub_C_one_eq_prod_lcdClassFourMdsAlpha (by omega) (by omega)

/-- Explicit `2 × 9` generator matrix of `lcdClassFourMdsCode` over `ZMod 73`. -/
theorem starLPTGRSGenMatrix_lcdClassFourMdsCode :
    starLPTGRSGenMatrix lcdClassFourMdsAlpha lcdClassFourMdsWeight lcdClassFourMdsEta 2 =
      Matrix.of ![![11, 51, 28, 18, 57, 71, 52, 16, 32],
        ![1, 2, 69, 65, 57, 32, 37, 18, 55]] :=
  starLPTGRSGenMatrix_two_eq _ _ _ _ _ (by decide) (by decide)

/-- For `lcdClassFourMdsCode` at `r = 1` (`ℓ = 3`), `1 + ∑_{t ≥ 1} η_t Φ_{5 - t}` equals `26`. -/
theorem one_add_sum_eta_mul_starLPTGRSPhi_lcdClassFourMds :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 1 ≤ (t : ℕ)),
      lcdClassFourMdsEta t *
        starLPTGRSPhi lcdClassFourMdsAlpha lcdClassFourMdsEta (5 - (t : ℕ))) = 26 :=
  one_add_sum_eta_mul_starLPTGRSPhi_zmod (r := 1) (by decide)
    X_pow_nine_sub_C_one_eq_prod_lcdClassFourMdsAlpha lcdClassFourMdsEta (by decide) (by decide)
    (by decide)

/-- Nonvanishing of `1 + ∑_{t ≥ 1} η_t Φ_{5 - t}` in `ZMod 73` for `lcdClassFourMdsCode`. -/
theorem one_add_sum_eta_mul_starLPTGRSPhi_lcdClassFourMds_ne_zero :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 1 ≤ (t : ℕ)),
      lcdClassFourMdsEta t *
        starLPTGRSPhi lcdClassFourMdsAlpha lcdClassFourMdsEta (5 - (t : ℕ))) ≠ 0 := by
  rw [one_add_sum_eta_mul_starLPTGRSPhi_lcdClassFourMds]; decide

/-- Case-1 discrepancy: the `r = 1` twist sum is `26`, not `21` (`LCD__L,P_TGRS.tex:1185`). -/
theorem one_add_sum_eta_mul_starLPTGRSPhi_lcdClassFourMds_ne_twentyOne :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 1 ≤ (t : ℕ)),
      lcdClassFourMdsEta t *
        starLPTGRSPhi lcdClassFourMdsAlpha lcdClassFourMdsEta (5 - (t : ℕ))) ≠ (21 : ZMod 73) := by
  rw [one_add_sum_eta_mul_starLPTGRSPhi_lcdClassFourMds]; decide

/-- For `lcdClassFourMdsCode` (`r = 2`), `1 + ∑_{t ≥ 2} η_t Φ_{6 - t}` equals `25` in `ZMod 73`. -/
theorem one_add_sum_eta_mul_starLPTGRSPhi_two_lcdClassFourMds :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 2 ≤ (t : ℕ)),
      lcdClassFourMdsEta t *
        starLPTGRSPhi lcdClassFourMdsAlpha lcdClassFourMdsEta (6 - (t : ℕ))) = 25 :=
  one_add_sum_eta_mul_starLPTGRSPhi_zmod (r := 2) (by decide)
    X_pow_nine_sub_C_one_eq_prod_lcdClassFourMdsAlpha lcdClassFourMdsEta (by decide) (by decide)
    (by decide)

/-- Nonvanishing of `1 + ∑_{t ≥ 2} η_t Φ_{6 - t}` in `ZMod 73` for `lcdClassFourMdsCode`. -/
theorem one_add_sum_eta_mul_starLPTGRSPhi_two_lcdClassFourMds_ne_zero :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 2 ≤ (t : ℕ)),
      lcdClassFourMdsEta t *
        starLPTGRSPhi lcdClassFourMdsAlpha lcdClassFourMdsEta (6 - (t : ℕ))) ≠ 0 := by
  rw [one_add_sum_eta_mul_starLPTGRSPhi_two_lcdClassFourMds]; decide

/-- Case-1 discrepancy: the `r = 2` twist sum is `25`, not `21` (`LCD__L,P_TGRS.tex:1185`). -/
theorem one_add_sum_eta_mul_starLPTGRSPhi_two_lcdClassFourMds_ne_twentyOne :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 2 ≤ (t : ℕ)),
      lcdClassFourMdsEta t *
        starLPTGRSPhi lcdClassFourMdsAlpha lcdClassFourMdsEta (6 - (t : ℕ))) ≠ (21 : ZMod 73) := by
  rw [one_add_sum_eta_mul_starLPTGRSPhi_two_lcdClassFourMds]; decide

/-- Case-1 parameter discrepancy: `n = 9, k = 2, ℓ = 3` refutes `r = 1`
(`LCD__L,P_TGRS.tex:1166`). -/
theorem nine_ne_two_mul_two_add_three_add_one : (9 : ℕ) ≠ 2 * 2 + 3 + 1 := by decide

/-- `lcdClassFourMdsCode` is a linear complementary dual code over `ZMod 73`. -/
theorem isLCD_lcdClassFourMdsCode : lcdClassFourMdsCode.IsLCD :=
  (isLCD_and_finrank_class_four (r := 2) lcdClassFourMdsCode_def (by decide)
    X_pow_nine_sub_C_one_eq_prod_lcdClassFourMdsAlpha (by decide) rfl (by decide) (by decide)
    (by decide) one_add_sum_eta_mul_starLPTGRSPhi_two_lcdClassFourMds_ne_zero).1

/-- `lcdClassFourMdsCode` has dimension `2` over `ZMod 73`. -/
theorem finrank_lcdClassFourMdsCode : Module.finrank (ZMod 73) lcdClassFourMdsCode = 2 :=
  (isLCD_and_finrank_class_four (r := 2) lcdClassFourMdsCode_def (by decide)
    X_pow_nine_sub_C_one_eq_prod_lcdClassFourMdsAlpha (by decide) rfl (by decide) (by decide)
    (by decide) one_add_sum_eta_mul_starLPTGRSPhi_two_lcdClassFourMds_ne_zero).2

/-- `lcdClassFourMdsCode` is Maximum Distance Separable over `ZMod 73`. -/
theorem isMDS_lcdClassFourMdsCode : IsMDS lcdClassFourMdsCode :=
  (isMDS_and_hammingMinDist_zmod lcdClassFourMdsCode_def (by decide)
    X_pow_nine_sub_C_one_eq_prod_lcdClassFourMdsAlpha (by decide) (by decide) (by decide)).1

/-- `lcdClassFourMdsCode` has minimum Hamming distance `8`. -/
theorem hammingMinDist_lcdClassFourMdsCode :
    (lcdClassFourMdsCode : Set (Fin 9 → ZMod 73)).hammingMinDist = 8 :=
  (isMDS_and_hammingMinDist_zmod lcdClassFourMdsCode_def (by decide)
    X_pow_nine_sub_C_one_eq_prod_lcdClassFourMdsAlpha (by decide) (by decide) (by decide)).2

/-! ### 4. Example 4.8 — Fourth LCD Class: NMDS `[7, 2, 5]_{29}` Code (`r = 0`) -/

/-- Evaluation tuple `(1, 7, 16, 20, 23, 24, 25)` in `ZMod 29` (Example 4.8, `r = 0`). -/
def lcdClassFourNmdsAlpha : Fin 7 → ZMod 29 := ![1, 7, 16, 20, 23, 24, 25]

/-- Explicit tuple formula for `lcdClassFourNmdsAlpha`. -/
theorem lcdClassFourNmdsAlpha_def :
    lcdClassFourNmdsAlpha = ![1, 7, 16, 20, 23, 24, 25] := by rfl

/-- Twist vector `(1, 1, 1, 1)` in `ZMod 29` (`ℓ = 3`) for `lcdClassFourNmdsCode`. -/
def lcdClassFourNmdsEta : Fin 4 → ZMod 29 := ![1, 1, 1, 1]

/-- Explicit tuple formula for `lcdClassFourNmdsEta`. -/
theorem lcdClassFourNmdsEta_def : lcdClassFourNmdsEta = ![1, 1, 1, 1] := by rfl

/-- Column multipliers `(1, -1, -1, 1, 1, -1, 2)` in `ZMod 29`. -/
def lcdClassFourNmdsWeight : Fin 7 → ZMod 29 := ![1, -1, -1, 1, 1, -1, 2]

/-- Explicit tuple formula for `lcdClassFourNmdsWeight`. -/
theorem lcdClassFourNmdsWeight_def :
    lcdClassFourNmdsWeight = ![1, -1, -1, 1, 1, -1, 2] := by rfl

/-- Fourth-class LCD NMDS `[7, 2, 5]_{29}` $(*)$-$(\mathcal{L},\mathcal{P})$-TGRS code (`r = 0`). -/
def lcdClassFourNmdsCode : LinearCode (ZMod 29) (Fin 7) :=
  starLPTGRSCode lcdClassFourNmdsAlpha lcdClassFourNmdsWeight lcdClassFourNmdsEta 2

/-- Defining equation for `lcdClassFourNmdsCode`. -/
theorem lcdClassFourNmdsCode_def :
    lcdClassFourNmdsCode =
      starLPTGRSCode lcdClassFourNmdsAlpha lcdClassFourNmdsWeight lcdClassFourNmdsEta 2 := by rfl

/-- Over `ZMod 29`, `X ^ 7 - C 1` splits into linear factors along `lcdClassFourNmdsAlpha`. -/
theorem X_pow_seven_sub_C_one_eq_prod_lcdClassFourNmdsAlpha :
    X ^ 7 - C (1 : ZMod 29) = ∏ i : Fin 7, (X - C (lcdClassFourNmdsAlpha i)) :=
  X_pow_sub_C_one_eq_prod_zmod (by decide) (by decide) (by decide)

/-- The product of the evaluation nodes `lcdClassFourNmdsAlpha` equals `1` in `ZMod 29`. -/
theorem prod_lcdClassFourNmdsAlpha : ∏ i : Fin 7, lcdClassFourNmdsAlpha i = 1 := by decide

/-- The first complete symmetric polynomial `S_1` vanishes on `lcdClassFourNmdsAlpha`. -/
theorem completeSymmPoly_lcdClassFourNmdsAlpha :
    completeSymmPoly lcdClassFourNmdsAlpha 1 = 0 :=
  completeSymmPoly_eq_zero_of_X_pow_sub_C_eq_prod
    (lam := (1 : (ZMod 29)ˣ)) (zmod_dvd_card_sub_one (by decide))
    X_pow_seven_sub_C_one_eq_prod_lcdClassFourNmdsAlpha le_rfl (by decide)

/-- Explicit `2 × 7` generator matrix of `lcdClassFourNmdsCode` over `ZMod 29`. -/
theorem starLPTGRSGenMatrix_lcdClassFourNmdsCode :
    starLPTGRSGenMatrix lcdClassFourNmdsAlpha lcdClassFourNmdsWeight lcdClassFourNmdsEta 2 =
      Matrix.of ![![5, 3, 7, 22, 11, 18, 23], ![1, 22, 13, 20, 23, 5, 21]] :=
  starLPTGRSGenMatrix_two_eq _ _ _ _ _ (by decide) (by decide)

/-- For `lcdClassFourNmdsCode` (`ℓ = 3, r = 0`), `1 + ∑_{t ≥ 0} η_t Φ_{4 - t}` equals `5`. -/
theorem one_add_sum_eta_mul_starLPTGRSPhi_lcdClassFourNmds :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 0 ≤ (t : ℕ)),
      lcdClassFourNmdsEta t *
        starLPTGRSPhi lcdClassFourNmdsAlpha lcdClassFourNmdsEta (4 - (t : ℕ))) = 5 :=
  one_add_sum_eta_mul_starLPTGRSPhi_zmod (r := 0) (by decide)
    X_pow_seven_sub_C_one_eq_prod_lcdClassFourNmdsAlpha lcdClassFourNmdsEta (by decide) (by decide)
    (by decide)

/-- Nonvanishing of `1 + ∑_{t ≥ 0} η_t Φ_{4 - t}` in `ZMod 29` for `lcdClassFourNmdsCode`. -/
theorem one_add_sum_eta_mul_starLPTGRSPhi_lcdClassFourNmds_ne_zero :
    1 + (∑ t ∈ Finset.univ.filter (fun t : Fin 4 ↦ 0 ≤ (t : ℕ)),
      lcdClassFourNmdsEta t *
        starLPTGRSPhi lcdClassFourNmdsAlpha lcdClassFourNmdsEta (4 - (t : ℕ))) ≠ 0 := by
  rw [one_add_sum_eta_mul_starLPTGRSPhi_lcdClassFourNmds]; decide

/-- `lcdClassFourNmdsCode` is a linear complementary dual code over `ZMod 29`. -/
theorem isLCD_lcdClassFourNmdsCode : lcdClassFourNmdsCode.IsLCD :=
  (isLCD_and_finrank_class_four (r := 0) lcdClassFourNmdsCode_def (by decide)
    X_pow_seven_sub_C_one_eq_prod_lcdClassFourNmdsAlpha (by decide) rfl (by decide) (by decide)
    (by decide) one_add_sum_eta_mul_starLPTGRSPhi_lcdClassFourNmds_ne_zero).1

/-- `lcdClassFourNmdsCode` has dimension `2` over `ZMod 29`. -/
theorem finrank_lcdClassFourNmdsCode : Module.finrank (ZMod 29) lcdClassFourNmdsCode = 2 :=
  (isLCD_and_finrank_class_four (r := 0) lcdClassFourNmdsCode_def (by decide)
    X_pow_seven_sub_C_one_eq_prod_lcdClassFourNmdsAlpha (by decide) rfl (by decide) (by decide)
    (by decide) one_add_sum_eta_mul_starLPTGRSPhi_lcdClassFourNmds_ne_zero).2

/-- `lcdClassFourNmdsCode` is near MDS over `ZMod 29`. -/
theorem isNMDS_lcdClassFourNmdsCode : IsNMDS lcdClassFourNmdsCode :=
  (isNMDS_and_hammingMinDist_zmod lcdClassFourNmdsCode_def (by decide)
    X_pow_seven_sub_C_one_eq_prod_lcdClassFourNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).1

/-- `lcdClassFourNmdsCode` has minimum Hamming distance `5`. -/
theorem hammingMinDist_lcdClassFourNmdsCode :
    (lcdClassFourNmdsCode : Set (Fin 7 → ZMod 29)).hammingMinDist = 5 :=
  (isNMDS_and_hammingMinDist_zmod lcdClassFourNmdsCode_def (by decide)
    X_pow_seven_sub_C_one_eq_prod_lcdClassFourNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).2.1

/-- The Euclidean dual of `lcdClassFourNmdsCode` has minimum Hamming distance `2`. -/
theorem hammingMinDist_euclideanDual_lcdClassFourNmdsCode :
    (lcdClassFourNmdsCode.euclideanDual : Set (Fin 7 → ZMod 29)).hammingMinDist = 2 :=
  (isNMDS_and_hammingMinDist_zmod lcdClassFourNmdsCode_def (by decide)
    X_pow_seven_sub_C_one_eq_prod_lcdClassFourNmdsAlpha (by decide) (by decide) (by decide)
    (by decide)).2.2

/-! ### 5. Standing-Hypothesis Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for the standing hypotheses of the parity-check matrix and
dimension theorems (`q = 61, n = 12, ℓ = 3, k = 2`). -/
theorem nonvacuity_parityCheck_starLPTGRSCode :
    Odd (Fintype.card (ZMod 61)) ∧ (2 : ℕ) ≤ 2 ∧ (2 : ℕ) + 3 < 12 ∧
      Function.Injective lcdClassThreeMdsAlpha ∧
      (∀ s, lcdClassThreeMdsWeight s ≠ 0) ∧
      lcdClassThreeMdsEta ≠ 0 ∧
      (starLPTGRSCode lcdClassThreeMdsAlpha lcdClassThreeMdsWeight
        lcdClassThreeMdsEta 2).IsParityCheckMatrix
        (starLPTGRSParityMatrix lcdClassThreeMdsAlpha lcdClassThreeMdsWeight
          lcdClassThreeMdsEta 2) ∧
      Module.finrank (ZMod 61)
        (starLPTGRSCode lcdClassThreeMdsAlpha lcdClassThreeMdsWeight lcdClassThreeMdsEta 2) =
          2 := by
  refine ⟨by rw [ZMod.card]; decide, le_rfl, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact isParityCheckMatrix_starLPTGRSParityMatrix (by decide) (by decide)
      lcdClassThreeMdsEta (by decide) (by decide)
  · exact finrank_lcdClassThreeMdsCode

/-- Joint non-vacuity witness for the standing hypotheses of the third and fourth LCD classes
(`lcdClassThreeMdsCode` over `ZMod 61` and `lcdClassFourMdsCode` over `ZMod 73`). -/
theorem nonvacuity_lcdClasses_three_and_four :
    (Odd (Fintype.card (ZMod 61)) ∧ (2 : ℕ) ≤ 2 ∧
      lcdClassThreeMdsEta ≠ 0 ∧
      orderOf (1 : (ZMod 61)ˣ) ∣ (Fintype.card (ZMod 61) - 1) / 12 ∧
      lcdClassThreeMdsCode.IsLCD) ∧
    (Odd (Fintype.card (ZMod 73)) ∧ (2 : ℕ) ≤ 2 ∧
      lcdClassFourMdsEta ≠ 0 ∧
      orderOf (1 : (ZMod 73)ˣ) ∣ (Fintype.card (ZMod 73) - 1) / 9 ∧
      lcdClassFourMdsCode.IsLCD) := by
  refine ⟨⟨by rw [ZMod.card]; decide, le_rfl, by decide, ?_, isLCD_lcdClassThreeMdsCode⟩,
    ⟨by rw [ZMod.card]; decide, le_rfl, by decide, ?_, isLCD_lcdClassFourMdsCode⟩⟩ <;>
  · rw [orderOf_one]
    exact one_dvd _

end ConcreteExamples

end Papers.arxiv_2509_14878
