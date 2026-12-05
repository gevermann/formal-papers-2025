module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. S. Gireesh, HemanthKumar B, "On
   $7^k$-regular partitions modulo powers of $7$", arXiv:2503.02366,
   https://arxiv.org/abs/2503.02366. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02366.Defs
public import Papers.arxiv_2503_02366.ModularEquation
public import Papers.arxiv_2503_02366.Preliminaries

/-!
# Garvan's $\eta$-Quotient Huffing Identities and Partition Generating Functions

This module packages `etaProd ℤ r hr` and its Laurent coercion as multiplicative units `etaUnit`
and `etaLaurent`, establishes the $7$-invariance of `etaLaurent (7 * m) ^ z`, proves Garvan's
four $\eta$-quotient huffing identities together with their `PowerSeries.dissect 7` corollaries
in `ℤ⟦X⟧`, and derives Garvan's generating functions for $p(7^{2k-1} n + \lambda_{2k-1})$ and
$p(7^{2k} n + \lambda_{2k})$, under standard Lean axioms.

## Main declarations

* **Infinite $q$-Pochhammer units and $7$-invariance**: `etaUnit`, `etaLaurent`, `expand_etaUnit`,
  `etaUnit_seven_mul_zpow_eq_expand`, `etaLaurent_seven_mul_zpow_coeff_not_dvd`, `xiUnit_inv_eq`,
  `garvanTUnit_inv_eq`.
* **$\eta$-quotient huffing identities and `dissect 7` bridges**:
  `huff7_eta_four_mul_sub_one`, `huff7_eta_four_mul_sub_three`, `huff7_eta_four_mul`,
  `huff7_eta_four_mul_add_one` (with `_finsum` forms), `expand_seven_eta_pow_div`,
  `dissect_seven_one_X_pow_mul_eta_four_mul_sub_one`,
  `dissect_seven_five_X_pow_mul_eta_four_mul_sub_three`,
  `dissect_seven_six_X_pow_mul_eta_four_mul`,
  `dissect_seven_four_X_pow_mul_eta_four_mul_add_one`.
* **Garvan's partition generating functions**: `partitionProgOdd`, `partitionProgEven`,
  `dissect_seven_five_partitionSeries`, `garvan_partition_genfun_odd`,
  `garvan_partition_genfun_even` (with `_finsum` forms).

## Source correspondence

* `main.tex`:
  - Section 1 (`\label{intro}`, lines 79--94, `\eqref{H1}`--`\eqref{H2}`): `partitionProgOdd`,
    `partitionProgEven`, `garvan_partition_genfun_odd`, `garvan_partition_genfun_even`.
  - Section 2 (`Preliminaries`, lines 182--204, `\eqref{H4i-1}`--`\eqref{H4i}`):
    `huff7_eta_four_mul_sub_one`, `huff7_eta_four_mul_sub_three`, `huff7_eta_four_mul`, and the
    $4i + 1$ companion `huff7_eta_four_mul_add_one`.

## Formalization Notes

None.
-/

public section

open scoped LaurentSeries PowerSeries

namespace Papers.arxiv_2503_02366

/-! ### 1. Infinite $q$-Pochhammer Units, $7$-Invariance, and Modular Unit Relations -/

/-- The infinite $q$-Pochhammer product $f_r = (q^r; q^r)_\infty$ bundled as a unit in `ℤ⟦X⟧ˣ`.
-/
@[expose] noncomputable def etaUnit (r : ℕ) (hr : r ≠ 0 := by positivity) : ℤ⟦X⟧ˣ :=
  (isUnit_etaProd ℤ r hr).unit

/-- Definitional unfolding of `etaUnit`. -/
theorem etaUnit_def (r : ℕ) (hr : r ≠ 0) :
    etaUnit r hr = (isUnit_etaProd ℤ r hr).unit := rfl

/-- The underlying power series of `etaUnit r hr` is `etaProd ℤ r hr`. -/
@[simp, grind =]
theorem val_etaUnit (r : ℕ) (hr : r ≠ 0) :
    ((etaUnit r hr : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = etaProd ℤ r hr := rfl

/-- The unit `etaUnit 1 one_ne_zero` coerces to Euler's pentagonal series. -/
theorem val_etaUnit_one :
    ((etaUnit 1 one_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = PowerSeries.pentagonalSeries ℤ := by
  rw [val_etaUnit, etaProd_one]

/-- The inverse of `etaUnit 1 one_ne_zero` in `ℤ⟦X⟧` equals `Nat.Partition.partitionSeries ℤ`. -/
theorem partitionSeries_eq_val_inv_etaUnit_one :
    Nat.Partition.partitionSeries ℤ = (((etaUnit 1 one_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  have h1 := etaProd_one_mul_partitionSeries ℤ
  rw [← val_etaUnit 1 one_ne_zero] at h1
  calc Nat.Partition.partitionSeries ℤ
      = (((etaUnit 1 one_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) *
          (((etaUnit 1 one_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) * Nat.Partition.partitionSeries ℤ) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (((etaUnit 1 one_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by rw [h1, mul_one]

/-- The infinite $q$-Pochhammer product $f_r$ bundled as a Laurent-series unit in `ℤ⸨X⸩ˣ`. -/
@[expose] noncomputable def etaLaurent (r : ℕ) (hr : r ≠ 0 := by positivity) : ℤ⸨X⸩ˣ :=
  Units.map (HahnSeries.ofPowerSeries ℤ ℤ).toMonoidHom (etaUnit r hr)

/-- Definitional unfolding of `etaLaurent`. -/
theorem etaLaurent_def (r : ℕ) (hr : r ≠ 0) :
    etaLaurent r hr = Units.map (HahnSeries.ofPowerSeries ℤ ℤ).toMonoidHom (etaUnit r hr) := rfl

/-- The underlying Laurent series of `etaLaurent r hr` is `(etaProd ℤ r hr : ℤ⸨X⸩)`. -/
@[simp, grind =]
theorem val_etaLaurent (r : ℕ) (hr : r ≠ 0) :
    ((etaLaurent r hr : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) = (etaProd ℤ r hr : ℤ⸨X⸩) := rfl

/-- Mapping `etaUnit r hr` into `ℤ⸨X⸩ˣ` along `HahnSeries.ofPowerSeries ℤ ℤ` gives `etaLaurent`. -/
theorem unitsMap_ofPowerSeries_etaUnit (r : ℕ) (hr : r ≠ 0) :
    Units.map (HahnSeries.ofPowerSeries ℤ ℤ).toMonoidHom (etaUnit r hr) = etaLaurent r hr := rfl

/-- Coercing the underlying power series of `etaUnit r hr ^ z` to `ℤ⸨X⸩` gives
`(etaLaurent r hr ^ z : ℤ⸨X⸩)`. -/
@[simp]
theorem coe_val_etaUnit_zpow (r : ℕ) (hr : r ≠ 0) (z : ℤ) :
    (((etaUnit r hr ^ z : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) : ℤ⸨X⸩) =
      ((etaLaurent r hr ^ z : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  change (HahnSeries.ofPowerSeries ℤ ℤ).toMonoidHom ((etaUnit r hr ^ z : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = _
  rw [← Units.coe_map, map_zpow, unitsMap_ofPowerSeries_etaUnit]

/-- Coercing the underlying power series of `(etaUnit r hr)⁻¹` to `ℤ⸨X⸩` gives
`((etaLaurent r hr)⁻¹ : ℤ⸨X⸩)`. -/
@[simp]
theorem coe_val_etaUnit_inv (r : ℕ) (hr : r ≠ 0) :
    ((((etaUnit r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) : ℤ⸨X⸩) = (((etaLaurent r hr)⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  simpa only [zpow_neg_one] using coe_val_etaUnit_zpow r hr (-1)

/-- Coercing the underlying power series of `etaUnit r hr ^ n` to `ℤ⸨X⸩` gives
`(etaLaurent r hr ^ n : ℤ⸨X⸩)`. -/
theorem coe_val_etaUnit_pow (r : ℕ) (hr : r ≠ 0) (n : ℕ) :
    (((etaUnit r hr ^ n : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) : ℤ⸨X⸩) =
      ((etaLaurent r hr ^ n : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  simp

/-- Every integer power of `etaUnit r hr` has constant coefficient `1`. -/
@[simp, grind =]
theorem constantCoeff_etaUnit_zpow (r : ℕ) (hr : r ≠ 0) (z : ℤ) :
    PowerSeries.constantCoeff ((etaUnit r hr ^ z : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
  have h1 : Units.map PowerSeries.constantCoeff.toMonoidHom (etaUnit r hr) = 1 := by
    apply Units.ext
    change PowerSeries.constantCoeff ((etaUnit r hr : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1
    simp
  have hz : Units.map PowerSeries.constantCoeff.toMonoidHom (etaUnit r hr ^ z) = 1 := by
    rw [map_zpow, h1, one_zpow]
  exact congrArg Units.val hz

/-- The inverse `(etaUnit r hr)⁻¹` has constant coefficient `1`. -/
@[simp, grind =]
theorem constantCoeff_etaUnit_inv (r : ℕ) (hr : r ≠ 0) :
    PowerSeries.constantCoeff (((etaUnit r hr)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
  simpa only [zpow_neg_one] using constantCoeff_etaUnit_zpow r hr (-1)

/-- `PowerSeries.expand m hm` sends `etaUnit r hr` to `etaUnit (m * r) (mul_ne_zero hm hr)`. -/
theorem etaUnit_map_expand {m r : ℕ} (hm : m ≠ 0) (hr : r ≠ 0) :
    Units.map (PowerSeries.expand m hm).toMonoidHom (etaUnit r hr) =
      etaUnit (m * r) (mul_ne_zero hm hr) := by
  apply Units.ext
  change PowerSeries.expand m hm ((etaUnit r hr : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = _
  rw [val_etaUnit, val_etaUnit, expand_etaProd]

/-- Expanding any integer power of `etaUnit r hr` by `m ≠ 0` multiplies the index by `m`. -/
theorem expand_etaUnit {m r : ℕ} (hm : m ≠ 0) (hr : r ≠ 0) (z : ℤ) :
    PowerSeries.expand m hm ((etaUnit r hr ^ z : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
      ((etaUnit (m * r) (mul_ne_zero hm hr) ^ z : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  have hmap := congrArg (· ^ z) (etaUnit_map_expand hm hr)
  rw [← map_zpow] at hmap
  exact congrArg Units.val hmap

/-- In `ℤ⟦X⟧ˣ`, `etaUnit (7 * m) _ ^ z` is the image of `etaUnit m _ ^ z` under
`PowerSeries.expand 7`. -/
theorem etaUnit_seven_mul_zpow_eq_expand {m : ℕ} (hm : m ≠ 0) (z : ℤ) :
    Units.map (PowerSeries.expand 7 (NeZero.ne 7)).toMonoidHom (etaUnit m hm ^ z) =
      etaUnit (7 * m) (mul_ne_zero (NeZero.ne 7) hm) ^ z := by
  rw [map_zpow, etaUnit_map_expand (NeZero.ne 7) hm]

/-- In `ℤ⟦X⟧`, `((etaUnit (7 * m) _ ^ z : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)` is `PowerSeries.expand 7` of
`etaUnit m _ ^ z`. -/
theorem expand_seven_etaUnit_zpow {m : ℕ} (hm : m ≠ 0) (z : ℤ) :
    PowerSeries.expand 7 (NeZero.ne 7) ((etaUnit m hm ^ z : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
      ((etaUnit (7 * m) (mul_ne_zero (NeZero.ne 7) hm) ^ z : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) :=
  expand_etaUnit (NeZero.ne 7) hm z

/-- Every integer power of `etaLaurent (7 * m)` vanishes at exponents not divisible by `7`. -/
theorem etaLaurent_seven_mul_zpow_coeff_not_dvd {m : ℕ} (hm : m ≠ 0) (z : ℤ) {n : ℤ}
    (hn : ¬ (7 : ℤ) ∣ n) :
    ((etaLaurent (7 * m) (mul_ne_zero (NeZero.ne 7) hm) ^ z : ℤ⸨X⸩ˣ) : ℤ⸨X⸩).coeff n = 0 := by
  rw [← coe_val_etaUnit_zpow, ← expand_seven_etaUnit_zpow hm z]
  exact coeff_coe_expand_seven_not_dvd _ hn

/-- Every integer power of `etaLaurent 7` vanishes at exponents not divisible by `7`. -/
theorem etaLaurent_seven_zpow_coeff_not_dvd (z : ℤ) {n : ℤ} (hn : ¬ (7 : ℤ) ∣ n) :
    ((etaLaurent 7 ^ z : ℤ⸨X⸩ˣ) : ℤ⸨X⸩).coeff n = 0 := by
  simpa using etaLaurent_seven_mul_zpow_coeff_not_dvd (m := 1) one_ne_zero z hn

/-- Every integer power of `etaLaurent 49` vanishes at exponents not divisible by `7`. -/
theorem etaLaurent_49_zpow_coeff_not_dvd (z : ℤ) {n : ℤ} (hn : ¬ (7 : ℤ) ∣ n) :
    ((etaLaurent 49 ^ z : ℤ⸨X⸩ˣ) : ℤ⸨X⸩).coeff n = 0 := by
  simpa using etaLaurent_seven_mul_zpow_coeff_not_dvd (m := 7) (NeZero.ne 7) z hn

private lemma sevenInvariant_mul {g h : ℤ⸨X⸩}
    (hg : ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → g.coeff m = 0)
    (hh : ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → h.coeff m = 0) :
    ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → (g * h).coeff m = 0 := by
  intro m hm
  have hmul : huff7 (g * h) = g * h := by
    rw [huff7_mul_of_left hg h, huff7_eq_self_of_not_dvd_eq_zero hh]
  have hc := congrArg (fun x : ℤ⸨X⸩ ↦ x.coeff m) hmul
  rw [coeff_huff7_of_not_dvd hm] at hc
  exact hc.symm

private lemma sevenInvariant_single_seven_mul (k : ℤ) :
    ∀ m : ℤ, ¬ (7 : ℤ) ∣ m → (HahnSeries.single (7 * k) (1 : ℤ)).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_single]
  split_ifs with hmk
  · subst hmk; exact absurd (dvd_mul_right 7 k) hm
  · rfl

/-- Explicit factorization of `xiUnit⁻¹` in `ℤ⸨X⸩ˣ` as $q^2 f_{49} / f_1$. -/
theorem xiUnit_inv_eq :
    xiUnit⁻¹ = LaurentSeries.singleUnit ℤ 2 * etaLaurent 49 * (etaLaurent 1)⁻¹ := by
  have hval : ((xiUnit : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) *
        ((LaurentSeries.singleUnit ℤ 2 * etaLaurent 49 : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) =
      ((etaLaurent 1 : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
    rw [Units.val_mul, LaurentSeries.val_singleUnit, val_etaLaurent, val_etaLaurent,
      ← xiSeries_def, etaProd_one, etaProd_def ℤ 49 (NeZero.ne 49)]
    exact xiSeries_mul_denom
  have hu : xiUnit * (LaurentSeries.singleUnit ℤ 2 * etaLaurent 49) = etaLaurent 1 :=
    Units.val_injective hval
  calc xiUnit⁻¹
      = xiUnit⁻¹ * (xiUnit * (LaurentSeries.singleUnit ℤ 2 * etaLaurent 49)) *
          (etaLaurent 1)⁻¹ := by rw [hu, mul_assoc, mul_inv_cancel, mul_one]
    _ = LaurentSeries.singleUnit ℤ 2 * etaLaurent 49 * (etaLaurent 1)⁻¹ := by
        rw [← mul_assoc xiUnit⁻¹ xiUnit, inv_mul_cancel, one_mul]

/-- Explicit factorization of `garvanTUnit⁻¹` in `ℤ⸨X⸩ˣ` as $q^7 f_{49}^4 / f_7^4$. -/
theorem garvanTUnit_inv_eq :
    garvanTUnit⁻¹ =
      LaurentSeries.singleUnit ℤ 7 * etaLaurent 49 ^ 4 * (etaLaurent 7)⁻¹ ^ 4 := by
  have hval : ((garvanTUnit : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) *
        ((LaurentSeries.singleUnit ℤ 7 * etaLaurent 49 ^ 4 : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) =
      ((etaLaurent 7 ^ 4 : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      LaurentSeries.val_singleUnit, val_etaLaurent, val_etaLaurent, ← garvanT_def,
      etaProd_def ℤ 49 (NeZero.ne 49), etaProd_def ℤ 7 (NeZero.ne 7)]
    exact garvanT_mul_denom
  have hu : garvanTUnit * (LaurentSeries.singleUnit ℤ 7 * etaLaurent 49 ^ 4) =
      etaLaurent 7 ^ 4 :=
    Units.val_injective hval
  calc garvanTUnit⁻¹
      = garvanTUnit⁻¹ * (garvanTUnit * (LaurentSeries.singleUnit ℤ 7 * etaLaurent 49 ^ 4)) *
          (etaLaurent 7)⁻¹ ^ 4 := by
        rw [hu, mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, mul_one]
    _ = LaurentSeries.singleUnit ℤ 7 * etaLaurent 49 ^ 4 * (etaLaurent 7)⁻¹ ^ 4 := by
        rw [← mul_assoc garvanTUnit⁻¹ garvanTUnit, inv_mul_cancel, one_mul]

/-- Explicit `etaLaurent` expression for `xiInv`. -/
theorem xiInv_eq_etaLaurent :
    xiInv = HahnSeries.single 2 1 *
      ((etaLaurent 49 * (etaLaurent 1)⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  rw [xiInv_def, xiUnit_inv_eq]
  simp only [Units.val_mul, LaurentSeries.val_singleUnit, mul_assoc]

/-- Explicit `etaLaurent` expression for `garvanTInv`. -/
theorem garvanTInv_eq_etaLaurent :
    garvanTInv = HahnSeries.single 7 1 *
      (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ 4 : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  rw [garvanTInv_def, garvanTUnit_inv_eq]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, LaurentSeries.val_singleUnit, mul_pow,
    mul_assoc]

/-! ### 2. Garvan's $\eta$-Quotient Huffing Identities and `PowerSeries.dissect 7` Bridges -/

private lemma huff7_eta_shift_common {m : ℕ} (c s : ℤ)
    (hc : c + s = 2 * (m : ℤ)) (hdvd : (7 : ℤ) ∣ c) :
    huff7 (HahnSeries.single s 1 *
        (((etaLaurent 7 * (etaLaurent 1)⁻¹) ^ m : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) =
      (((LaurentSeries.singleUnit ℤ (-c) *
          (etaLaurent 49 * (etaLaurent 7)⁻¹)⁻¹ ^ m : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) *
        huff7 (xiInv ^ m) := by
  let U : ℤ⸨X⸩ˣ := LaurentSeries.singleUnit ℤ c * (etaLaurent 49 * (etaLaurent 7)⁻¹) ^ m
  have hU_inv : U⁻¹ = LaurentSeries.singleUnit ℤ (-c) *
      (etaLaurent 49 * (etaLaurent 7)⁻¹)⁻¹ ^ m := by
    dsimp [U]
    rw [mul_inv_rev, LaurentSeries.inv_singleUnit, inv_pow, mul_comm]
  have hU_7 : ∀ n : ℤ, ¬ (7 : ℤ) ∣ n → (U : ℤ⸨X⸩).coeff n = 0 := by
    obtain ⟨q, rfl⟩ := hdvd
    have h49 : ∀ n : ℤ, ¬ (7 : ℤ) ∣ n →
        ((etaLaurent 49 ^ (m : ℤ) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩).coeff n = 0 := fun _ hn ↦
      etaLaurent_49_zpow_coeff_not_dvd (m : ℤ) hn
    have h7 : ∀ n : ℤ, ¬ (7 : ℤ) ∣ n →
        ((etaLaurent 7 ^ (-(m : ℤ)) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩).coeff n = 0 := fun _ hn ↦
      etaLaurent_seven_zpow_coeff_not_dvd (-(m : ℤ)) hn
    have hratio : (etaLaurent 49 * (etaLaurent 7)⁻¹) ^ m =
        etaLaurent 49 ^ (m : ℤ) * etaLaurent 7 ^ (-(m : ℤ)) := by
      rw [mul_pow, zpow_natCast, zpow_neg, zpow_natCast, inv_pow]
    have hUval : (U : ℤ⸨X⸩) = HahnSeries.single (7 * q) 1 *
        (((etaLaurent 49 ^ (m : ℤ) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) *
          ((etaLaurent 7 ^ (-(m : ℤ)) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) := by
      change ((LaurentSeries.singleUnit ℤ (7 * q) *
          (etaLaurent 49 * (etaLaurent 7)⁻¹) ^ m : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) = _
      rw [hratio, Units.val_mul, Units.val_mul, LaurentSeries.val_singleUnit]
    rw [hUval]
    exact sevenInvariant_mul (sevenInvariant_single_seven_mul q) (sevenInvariant_mul h49 h7)
  have hxi : xiInv ^ m = (U : ℤ⸨X⸩) * (HahnSeries.single s 1 *
      (((etaLaurent 7 * (etaLaurent 1)⁻¹) ^ m : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) := by
    rw [xiInv_def, ← Units.val_pow_eq_pow_val, xiUnit_inv_eq]
    have hunit : (LaurentSeries.singleUnit ℤ 2 * etaLaurent 49 * (etaLaurent 1)⁻¹) ^ m =
        U * (LaurentSeries.singleUnit ℤ s * (etaLaurent 7 * (etaLaurent 1)⁻¹) ^ m) := by
      dsimp [U]
      rw [mul_pow, mul_pow, LaurentSeries.singleUnit_pow, mul_pow, mul_pow]
      have hsing : LaurentSeries.singleUnit ℤ ((m : ℤ) * 2) =
          LaurentSeries.singleUnit ℤ c * LaurentSeries.singleUnit ℤ s := by
        rw [← LaurentSeries.singleUnit_add, hc]; ring_nf
      rw [hsing]
      calc LaurentSeries.singleUnit ℤ c * LaurentSeries.singleUnit ℤ s * etaLaurent 49 ^ m *
            (etaLaurent 1)⁻¹ ^ m
          = LaurentSeries.singleUnit ℤ c * LaurentSeries.singleUnit ℤ s *
              (etaLaurent 49 ^ m * ((etaLaurent 7)⁻¹ ^ m * etaLaurent 7 ^ m)) *
              (etaLaurent 1)⁻¹ ^ m := by
            rw [← mul_pow, inv_mul_cancel, one_pow, mul_one]
        _ = _ := by ac_rfl
    have hval := congrArg Units.val hunit
    simpa only [Units.val_mul, LaurentSeries.val_singleUnit] using hval
  rw [hxi, huff7_mul_of_left hU_7, ← mul_assoc, ← Units.val_mul, ← hU_inv, inv_mul_cancel,
    Units.val_one, one_mul]

private lemma huff7_eta_shift_term (c : ℤ) (m s : ℕ) (hm : m ≤ 4 * s) (e : ℤ)
    (hcs : 7 * (s : ℤ) - c = e) :
    (((LaurentSeries.singleUnit ℤ (-c) *
        (etaLaurent 49 * (etaLaurent 7)⁻¹)⁻¹ ^ m : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) * garvanTInv ^ s =
      HahnSeries.single e 1 *
        (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * s - m) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  rw [garvanTInv_def, ← Units.val_pow_eq_pow_val, garvanTUnit_inv_eq, ← Units.val_mul]
  have hunit : (LaurentSeries.singleUnit ℤ (-c) * (etaLaurent 49 * (etaLaurent 7)⁻¹)⁻¹ ^ m) *
      (LaurentSeries.singleUnit ℤ 7 * etaLaurent 49 ^ 4 * (etaLaurent 7)⁻¹ ^ 4) ^ s =
      LaurentSeries.singleUnit ℤ e * (etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * s - m) := by
    rw [mul_pow, mul_pow, LaurentSeries.singleUnit_pow, ← pow_mul, ← pow_mul]
    have hsing : LaurentSeries.singleUnit ℤ (-c) * LaurentSeries.singleUnit ℤ ((s : ℤ) * 7) =
        LaurentSeries.singleUnit ℤ e := by
      rw [← LaurentSeries.singleUnit_add]
      congr 1; omega
    have heta : (etaLaurent 49 * (etaLaurent 7)⁻¹)⁻¹ ^ m *
        (etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * s) =
        (etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * s - m) := by
      conv_lhs => rw [← Nat.add_sub_of_le hm, pow_add]
      rw [inv_pow, ← mul_assoc, inv_mul_cancel, one_mul]
    calc (LaurentSeries.singleUnit ℤ (-c) * (etaLaurent 49 * (etaLaurent 7)⁻¹)⁻¹ ^ m) *
          (LaurentSeries.singleUnit ℤ ((s : ℤ) * 7) * etaLaurent 49 ^ (4 * s) *
            (etaLaurent 7)⁻¹ ^ (4 * s))
        = (LaurentSeries.singleUnit ℤ (-c) * LaurentSeries.singleUnit ℤ ((s : ℤ) * 7)) *
            ((etaLaurent 49 * (etaLaurent 7)⁻¹)⁻¹ ^ m *
              (etaLaurent 49 ^ (4 * s) * (etaLaurent 7)⁻¹ ^ (4 * s))) := by ac_rfl
      _ = (LaurentSeries.singleUnit ℤ (-c) * LaurentSeries.singleUnit ℤ ((s : ℤ) * 7)) *
            ((etaLaurent 49 * (etaLaurent 7)⁻¹)⁻¹ ^ m *
              (etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * s)) := by rw [← mul_pow]
      _ = LaurentSeries.singleUnit ℤ e * (etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * s - m) := by
          rw [hsing, heta]
  rw [hunit, Units.val_mul, LaurentSeries.val_singleUnit]

/-- Garvan's $\eta$-quotient huffing identity for exponent $4i - 1$ (`Finset.Icc` form):
$H\bigl(q^{i-2} (f_7/f_1)^{4i-1}\bigr) = \sum_{j=1}^{7i} m_{4i-1,\, i+j-1}\, q^{7j-7}
(f_{49}/f_7)^{4j-3}$ for all $i \ge 1$. -/
theorem huff7_eta_four_mul_sub_one {i : ℕ} (hi : 1 ≤ i) :
    huff7 (HahnSeries.single ((i : ℤ) - 2) 1 *
        (((etaLaurent 7 * (etaLaurent 1)⁻¹) ^ (4 * i - 1) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) =
      ∑ j ∈ Finset.Icc 1 (7 * i),
        (garvanM (4 * i - 1) (i + j - 1) : ℤ⸨X⸩) * HahnSeries.single (7 * (j : ℤ) - 7) 1 *
          (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * j - 3) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  have hm1 : 1 ≤ 4 * i - 1 := by omega
  rw [huff7_eta_shift_common (7 * (i : ℤ)) ((i : ℤ) - 2) (by omega) (dvd_mul_right 7 _),
    huff7_xiInv_pow_eq_sum hm1]
  have htrim : ∑ s ∈ Finset.Icc 1 (2 * (4 * i - 1)),
        (garvanM (4 * i - 1) s : ℤ⸨X⸩) * garvanTInv ^ s =
      ∑ s ∈ Finset.Icc i (2 * (4 * i - 1)),
        (garvanM (4 * i - 1) s : ℤ⸨X⸩) * garvanTInv ^ s := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc hi le_rfl) fun s hs hsnot ↦ ?_
    rw [Finset.mem_Icc] at hs hsnot
    rw [garvanM_eq_zero_of_lt (by omega)]; simp
  have hreidx : ∑ s ∈ Finset.Icc i (2 * (4 * i - 1)),
        (garvanM (4 * i - 1) s : ℤ⸨X⸩) * garvanTInv ^ s =
      ∑ j ∈ Finset.Icc 1 (7 * i),
        (garvanM (4 * i - 1) (i + j - 1) : ℤ⸨X⸩) * garvanTInv ^ (i + j - 1) := by
    have hsub : Finset.Icc 1 (7 * i - 1) ⊆ Finset.Icc 1 (7 * i) :=
      Finset.Icc_subset_Icc_right (by omega)
    have h1 : ∑ s ∈ Finset.Icc i (2 * (4 * i - 1)),
          (garvanM (4 * i - 1) s : ℤ⸨X⸩) * garvanTInv ^ s =
        ∑ j ∈ Finset.Icc 1 (7 * i - 1),
          (garvanM (4 * i - 1) (i + j - 1) : ℤ⸨X⸩) * garvanTInv ^ (i + j - 1) := by
      refine Finset.sum_nbij (fun s ↦ s - i + 1) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
      · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at h; omega
      · intro j hj; rw [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨i + j - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp; omega⟩
      · intro s hs; have hs1 := (Finset.mem_Icc.mp hs).1
        rw [show i + (s - i + 1) - 1 = s by omega]
    rw [h1]
    refine Finset.sum_subset hsub fun j hj hjnot ↦ ?_
    rw [Finset.mem_Icc] at hj hjnot
    rw [garvanM_eq_zero_of_gt (by omega)]; simp
  rw [htrim, hreidx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [mul_left_comm, huff7_eta_shift_term (7 * (i : ℤ)) (4 * i - 1) (i + j - 1) (by omega)
    (7 * (j : ℤ) - 7) (by omega), show 4 * (i + j - 1) - (4 * i - 1) = 4 * j - 3 by omega,
    mul_assoc]

private lemma finsum_Icc_eq_sum_of_vanish {R : Type*} [AddCommMonoid R] (N : ℕ)
    (f : ℕ → R) (hzero : ∀ j : ℕ, N < j → f j = 0) :
    (∑ᶠ j : ℕ, if 1 ≤ j then f j else 0) = ∑ j ∈ Finset.Icc 1 N, f j := by
  refine Eq.trans (finsum_eq_sum_of_support_subset _ (s := Finset.Icc 1 N) fun j hj ↦ ?_)
    (Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_Icc.mp hj).1)
  rw [Function.mem_support, ne_eq] at hj
  rw [Finset.coe_Icc, Set.mem_Icc]
  split_ifs at hj with hj1
  · refine ⟨hj1, ?_⟩
    by_contra! hgt
    exact hj (hzero j hgt)
  · exact absurd rfl hj

/-- Garvan's $\eta$-quotient huffing identity for exponent $4i - 1$ (`finsum` form):
$H\bigl(q^{i-2} (f_7/f_1)^{4i-1}\bigr) = \sum_{j \ge 1} m_{4i-1,\, i+j-1}\, q^{7j-7}
(f_{49}/f_7)^{4j-3}$ for all $i \ge 1$. -/
theorem huff7_eta_four_mul_sub_one_finsum {i : ℕ} (hi : 1 ≤ i) :
    huff7 (HahnSeries.single ((i : ℤ) - 2) 1 *
        (((etaLaurent 7 * (etaLaurent 1)⁻¹) ^ (4 * i - 1) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) =
      ∑ᶠ j : ℕ, if 1 ≤ j then
        (garvanM (4 * i - 1) (i + j - 1) : ℤ⸨X⸩) * HahnSeries.single (7 * (j : ℤ) - 7) 1 *
          (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * j - 3) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) else 0 := by
  rw [huff7_eta_four_mul_sub_one hi, finsum_Icc_eq_sum_of_vanish _ _ fun j hj ↦ ?_]
  rw [garvanM_eq_zero_of_gt (by omega)]; simp

/-- Garvan's $\eta$-quotient huffing identity for exponent $4i - 3$ (`Finset.Icc` form):
$H\bigl(q^{i+1} (f_7/f_1)^{4i-3}\bigr) = \sum_{j=1}^{7i} m_{4i-3,\, i+j-1}\, q^{7j}
(f_{49}/f_7)^{4j-1}$ for all $i \ge 1$. -/
theorem huff7_eta_four_mul_sub_three {i : ℕ} (hi : 1 ≤ i) :
    huff7 (HahnSeries.single ((i : ℤ) + 1) 1 *
        (((etaLaurent 7 * (etaLaurent 1)⁻¹) ^ (4 * i - 3) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) =
      ∑ j ∈ Finset.Icc 1 (7 * i),
        (garvanM (4 * i - 3) (i + j - 1) : ℤ⸨X⸩) * HahnSeries.single (7 * (j : ℤ)) 1 *
          (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * j - 1) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  have hm1 : 1 ≤ 4 * i - 3 := by omega
  have hc : 7 * ((i : ℤ) - 1) + ((i : ℤ) + 1) = 2 * ((4 * i - 3 : ℕ) : ℤ) := by omega
  rw [huff7_eta_shift_common (7 * ((i : ℤ) - 1)) ((i : ℤ) + 1) hc (dvd_mul_right 7 _),
    huff7_xiInv_pow_eq_sum hm1]
  have htrim : ∑ s ∈ Finset.Icc 1 (2 * (4 * i - 3)),
        (garvanM (4 * i - 3) s : ℤ⸨X⸩) * garvanTInv ^ s =
      ∑ s ∈ Finset.Icc i (2 * (4 * i - 3)),
        (garvanM (4 * i - 3) s : ℤ⸨X⸩) * garvanTInv ^ s := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc hi le_rfl) fun s hs hsnot ↦ ?_
    rw [Finset.mem_Icc] at hs hsnot
    rw [garvanM_eq_zero_of_lt (by omega)]; simp
  have hreidx : ∑ s ∈ Finset.Icc i (2 * (4 * i - 3)),
        (garvanM (4 * i - 3) s : ℤ⸨X⸩) * garvanTInv ^ s =
      ∑ j ∈ Finset.Icc 1 (7 * i),
        (garvanM (4 * i - 3) (i + j - 1) : ℤ⸨X⸩) * garvanTInv ^ (i + j - 1) := by
    have hsub : Finset.Icc 1 (7 * i - 5) ⊆ Finset.Icc 1 (7 * i) :=
      Finset.Icc_subset_Icc_right (by omega)
    have h1 : ∑ s ∈ Finset.Icc i (2 * (4 * i - 3)),
          (garvanM (4 * i - 3) s : ℤ⸨X⸩) * garvanTInv ^ s =
        ∑ j ∈ Finset.Icc 1 (7 * i - 5),
          (garvanM (4 * i - 3) (i + j - 1) : ℤ⸨X⸩) * garvanTInv ^ (i + j - 1) := by
      refine Finset.sum_nbij (fun s ↦ s - i + 1) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
      · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at h; omega
      · intro j hj; rw [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨i + j - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp; omega⟩
      · intro s hs; have hs1 := (Finset.mem_Icc.mp hs).1
        rw [show i + (s - i + 1) - 1 = s by omega]
    rw [h1]
    refine Finset.sum_subset hsub fun j hj hjnot ↦ ?_
    rw [Finset.mem_Icc] at hj hjnot
    rw [garvanM_eq_zero_of_gt (by omega)]; simp
  rw [htrim, hreidx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [mul_left_comm, huff7_eta_shift_term (7 * ((i : ℤ) - 1)) (4 * i - 3) (i + j - 1) (by omega)
    (7 * (j : ℤ)) (by omega), show 4 * (i + j - 1) - (4 * i - 3) = 4 * j - 1 by omega, mul_assoc]

/-- Garvan's $\eta$-quotient huffing identity for exponent $4i - 3$ (`finsum` form):
$H\bigl(q^{i+1} (f_7/f_1)^{4i-3}\bigr) = \sum_{j \ge 1} m_{4i-3,\, i+j-1}\, q^{7j}
(f_{49}/f_7)^{4j-1}$ for all $i \ge 1$. -/
theorem huff7_eta_four_mul_sub_three_finsum {i : ℕ} (hi : 1 ≤ i) :
    huff7 (HahnSeries.single ((i : ℤ) + 1) 1 *
        (((etaLaurent 7 * (etaLaurent 1)⁻¹) ^ (4 * i - 3) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) =
      ∑ᶠ j : ℕ, if 1 ≤ j then
        (garvanM (4 * i - 3) (i + j - 1) : ℤ⸨X⸩) * HahnSeries.single (7 * (j : ℤ)) 1 *
          (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * j - 1) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) else 0 := by
  rw [huff7_eta_four_mul_sub_three hi, finsum_Icc_eq_sum_of_vanish _ _ fun j hj ↦ ?_]
  rw [garvanM_eq_zero_of_gt (by omega)]; simp

/-- Garvan's $\eta$-quotient huffing identity for exponent $4i$ (`Finset.Icc` form):
$H\bigl(q^{i} (f_7/f_1)^{4i}\bigr) = \sum_{j=1}^{7i} m_{4i,\, i+j}\, q^{7j} (f_{49}/f_7)^{4j}$
for all $i \ge 1$. -/
theorem huff7_eta_four_mul {i : ℕ} (hi : 1 ≤ i) :
    huff7 (HahnSeries.single (i : ℤ) 1 *
        (((etaLaurent 7 * (etaLaurent 1)⁻¹) ^ (4 * i) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) =
      ∑ j ∈ Finset.Icc 1 (7 * i),
        (garvanM (4 * i) (i + j) : ℤ⸨X⸩) * HahnSeries.single (7 * (j : ℤ)) 1 *
          (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * j) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  have hc : 7 * (i : ℤ) + (i : ℤ) = 2 * ((4 * i : ℕ) : ℤ) := by push_cast; ring
  rw [huff7_eta_shift_common (7 * (i : ℤ)) (i : ℤ) hc (dvd_mul_right 7 _),
    huff7_xiInv_four_mul_pow_eq_sum hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [mul_left_comm, huff7_eta_shift_term (7 * (i : ℤ)) (4 * i) (i + j) (by omega)
    (7 * (j : ℤ)) (by push_cast; ring), show 4 * (i + j) - 4 * i = 4 * j by omega, mul_assoc]

/-- Garvan's $\eta$-quotient huffing identity for exponent $4i$ (`finsum` form):
$H\bigl(q^{i} (f_7/f_1)^{4i}\bigr) = \sum_{j \ge 1} m_{4i,\, i+j}\, q^{7j} (f_{49}/f_7)^{4j}$
for all $i \ge 1$. -/
theorem huff7_eta_four_mul_finsum {i : ℕ} (hi : 1 ≤ i) :
    huff7 (HahnSeries.single (i : ℤ) 1 *
        (((etaLaurent 7 * (etaLaurent 1)⁻¹) ^ (4 * i) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) =
      ∑ᶠ j : ℕ, if 1 ≤ j then
        (garvanM (4 * i) (i + j) : ℤ⸨X⸩) * HahnSeries.single (7 * (j : ℤ)) 1 *
          (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * j) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) else 0 := by
  rw [huff7_eta_four_mul hi, finsum_Icc_eq_sum_of_vanish _ _ fun j hj ↦ ?_]
  rw [garvanM_eq_zero_of_gt (by omega)]; simp

/-- Companion $\eta$-quotient huffing identity for exponent $4i + 1$ (`Finset.Icc` form):
$H\bigl(q^{i+2} (f_7/f_1)^{4i+1}\bigr) = \sum_{j=1}^{7i+2} m_{4i+1,\, i+j}\, q^{7j}
(f_{49}/f_7)^{4j-1}$ for all $i \ge 1$. -/
theorem huff7_eta_four_mul_add_one {i : ℕ} (hi : 1 ≤ i) :
    huff7 (HahnSeries.single ((i : ℤ) + 2) 1 *
        (((etaLaurent 7 * (etaLaurent 1)⁻¹) ^ (4 * i + 1) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) =
      ∑ j ∈ Finset.Icc 1 (7 * i + 2),
        (garvanM (4 * i + 1) (i + j) : ℤ⸨X⸩) * HahnSeries.single (7 * (j : ℤ)) 1 *
          (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * j - 1) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  have hm1 : 1 ≤ 4 * i + 1 := by omega
  have hc : 7 * (i : ℤ) + ((i : ℤ) + 2) = 2 * ((4 * i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [huff7_eta_shift_common (7 * (i : ℤ)) ((i : ℤ) + 2) hc (dvd_mul_right 7 _),
    huff7_xiInv_pow_eq_sum hm1]
  have htrim : ∑ s ∈ Finset.Icc 1 (2 * (4 * i + 1)),
        (garvanM (4 * i + 1) s : ℤ⸨X⸩) * garvanTInv ^ s =
      ∑ s ∈ Finset.Icc (i + 1) (2 * (4 * i + 1)),
        (garvanM (4 * i + 1) s : ℤ⸨X⸩) * garvanTInv ^ s := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) fun s hs hsnot ↦ ?_
    rw [Finset.mem_Icc] at hs hsnot
    rw [garvanM_eq_zero_of_lt (by omega)]; simp
  have hreidx : ∑ s ∈ Finset.Icc (i + 1) (2 * (4 * i + 1)),
        (garvanM (4 * i + 1) s : ℤ⸨X⸩) * garvanTInv ^ s =
      ∑ j ∈ Finset.Icc 1 (7 * i + 2),
        (garvanM (4 * i + 1) (i + j) : ℤ⸨X⸩) * garvanTInv ^ (i + j) := by
    refine Finset.sum_nbij (fun s ↦ s - i) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
    · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at h; omega
    · intro j hj; rw [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨i + j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp; omega⟩
    · intro s hs; have hs1 := (Finset.mem_Icc.mp hs).1
      rw [show i + (s - i) = s by omega]
  rw [htrim, hreidx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [mul_left_comm, huff7_eta_shift_term (7 * (i : ℤ)) (4 * i + 1) (i + j) (by omega)
    (7 * (j : ℤ)) (by push_cast; ring), show 4 * (i + j) - (4 * i + 1) = 4 * j - 1 by omega,
    mul_assoc]

/-- Companion $\eta$-quotient huffing identity for exponent $4i + 1$ (`finsum` form):
$H\bigl(q^{i+2} (f_7/f_1)^{4i+1}\bigr) = \sum_{j \ge 1} m_{4i+1,\, i+j}\, q^{7j}
(f_{49}/f_7)^{4j-1}$ for all $i \ge 1$. -/
theorem huff7_eta_four_mul_add_one_finsum {i : ℕ} (hi : 1 ≤ i) :
    huff7 (HahnSeries.single ((i : ℤ) + 2) 1 *
        (((etaLaurent 7 * (etaLaurent 1)⁻¹) ^ (4 * i + 1) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) =
      ∑ᶠ j : ℕ, if 1 ≤ j then
        (garvanM (4 * i + 1) (i + j) : ℤ⸨X⸩) * HahnSeries.single (7 * (j : ℤ)) 1 *
          (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (4 * j - 1) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) else 0 := by
  rw [huff7_eta_four_mul_add_one hi, finsum_Icc_eq_sum_of_vanish _ _ fun j hj ↦ ?_]
  rw [garvanM_eq_zero_of_gt (by omega)]; simp

/-- Coercion and $7$-expansion bridge: expanding
`X ^ (j - 1) * (etaUnit 7 ^ a * etaUnit 1 ^ b)` by `7` and coercing to `ℤ⸨X⸩` gives
`single (7 * (j - 1)) 1 * (etaLaurent 49 ^ a * etaLaurent 7 ^ b)`. -/
theorem expand_seven_eta_pow_div {j : ℕ} (hj : 1 ≤ j) (a b : ℤ) :
    ((PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.X ^ (j - 1) *
        ((etaUnit 7 ^ a * etaUnit 1 ^ b : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) : ℤ⟦X⟧) : ℤ⸨X⸩) =
      HahnSeries.single (7 * ((j : ℤ) - 1)) 1 *
        ((etaLaurent 49 ^ a * etaLaurent 7 ^ b : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  simp only [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul, Units.val_mul,
    expand_seven_etaUnit_zpow (NeZero.ne 7) a, expand_seven_etaUnit_zpow one_ne_zero b,
    PowerSeries.coe_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one,
    coe_val_etaUnit_zpow]
  rw [show ((7 * (j - 1) : ℕ) : ℤ) = 7 * ((j : ℤ) - 1) by omega]

private lemma etaLaurent_ratio_coe_pow (n : ℕ) :
    ((((etaUnit 7 * (etaUnit 1)⁻¹ : ℤ⟦X⟧ˣ) ^ n : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) : ℤ⸨X⸩) =
      (((etaLaurent 7 * (etaLaurent 1)⁻¹ : ℤ⸨X⸩ˣ) ^ n : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, PowerSeries.coe_pow,
    Units.val_mul, PowerSeries.coe_mul]
  have h7 : ((etaUnit 7 : ℤ⟦X⟧ˣ) : ℤ⸨X⸩) = ((etaLaurent 7 : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
    simpa only [zpow_one] using coe_val_etaUnit_zpow 7 (NeZero.ne 7) 1
  rw [h7, coe_val_etaUnit_inv, ← Units.val_mul]

private lemma etaLaurent_49_ratio_zpow (n : ℕ) :
    ((etaLaurent 49 ^ (n : ℤ) * etaLaurent 7 ^ (-(n : ℤ)) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) =
      (((etaLaurent 49 * (etaLaurent 7)⁻¹ : ℤ⸨X⸩ˣ) ^ n : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
  rw [mul_pow, zpow_natCast, zpow_neg, zpow_natCast, inv_pow]

private lemma etaUnit_ratio_pow_zpow (n : ℕ) :
    (((etaUnit 7 * (etaUnit 1)⁻¹ : ℤ⟦X⟧ˣ) ^ n : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
      ((etaUnit 7 ^ (n : ℤ) * etaUnit 1 ^ (-(n : ℤ)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  rw [mul_pow, zpow_natCast, zpow_neg, zpow_natCast, inv_pow]

private lemma dissect_seven_eta_bridge {r : ℕ} (hr : r < 7) {s q : ℤ}
    (hsq : s + (r : ℤ) = 7 * q) {i a : ℕ} {S : Finset ℕ} (hS : ∀ j ∈ S, 1 ≤ j)
    (m : ℕ → ℤ) (b : ℕ → ℕ)
    (huf : huff7 (HahnSeries.single (s + ((i - 1 : ℕ) : ℤ)) 1 *
        (((etaLaurent 7 * (etaLaurent 1)⁻¹) ^ a : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) =
      ∑ j ∈ S, (m j : ℤ⸨X⸩) * HahnSeries.single (7 * (q + ((j : ℤ) - 1))) 1 *
        (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (b j) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) :
    PowerSeries.dissect 7 r (PowerSeries.X ^ (i - 1) *
        (((etaUnit 7 * (etaUnit 1)⁻¹) ^ a : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
      ∑ j ∈ S, (m j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
        (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (b j) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  refine eq_of_single_mul_coe_expand_eq (7 * q) ?_
  rw [← huff7_single_mul_coe hr hsq]
  have hL : HahnSeries.single s 1 *
        ((PowerSeries.X ^ (i - 1) *
            (((etaUnit 7 * (etaUnit 1)⁻¹) ^ a : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) : ℤ⟦X⟧) : ℤ⸨X⸩) =
      HahnSeries.single (s + ((i - 1 : ℕ) : ℤ)) 1 *
        (((etaLaurent 7 * (etaLaurent 1)⁻¹) ^ a : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
    rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X, HahnSeries.single_pow,
      one_pow, nsmul_eq_mul, mul_one, ← mul_assoc, HahnSeries.single_mul_single, one_mul,
      etaLaurent_ratio_coe_pow]
  rw [hL, huf, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := hS j hj
  have hc : PowerSeries.expand 7 (NeZero.ne 7) (m j : ℤ⟦X⟧) = (m j : ℤ⟦X⟧) := by
    rw [show (m j : ℤ⟦X⟧) = PowerSeries.C (m j) by simp, PowerSeries.expand_C]
  rw [mul_assoc (m j : ℤ⟦X⟧), map_mul, map_mul, hc,
    map_intCast (HahnSeries.ofPowerSeries ℤ ℤ)]
  have hexp : ((PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.X ^ (j - 1) *
        (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (b j) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) : ℤ⟦X⟧) : ℤ⸨X⸩) =
      HahnSeries.single (7 * ((j : ℤ) - 1)) 1 *
        (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ (b j) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
    rw [etaUnit_ratio_pow_zpow, expand_seven_eta_pow_div hj1, etaLaurent_49_ratio_zpow]
  rw [hexp, mul_left_comm (HahnSeries.single (7 * q) 1), ← mul_assoc (HahnSeries.single (7 * q) 1),
    HahnSeries.single_mul_single, one_mul,
    show 7 * q + 7 * ((j : ℤ) - 1) = 7 * (q + ((j : ℤ) - 1)) by ring, mul_assoc]

/-- Un-expanded $(7, 1)$-dissection of $q^{i-1} (f_7/f_1)^{4i-1}$ in `ℤ⟦X⟧` for $i \ge 1$. -/
theorem dissect_seven_one_X_pow_mul_eta_four_mul_sub_one {i : ℕ} (hi : 1 ≤ i) :
    PowerSeries.dissect 7 1 (PowerSeries.X ^ (i - 1) *
        (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * i - 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
      ∑ j ∈ Finset.Icc 1 (7 * i),
        (garvanM (4 * i - 1) (i + j - 1) : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 3) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  refine dissect_seven_eta_bridge (by decide : 1 < 7)
    (by decide : (-1 : ℤ) + (1 : ℕ) = 7 * 0) (fun _ hj ↦ (Finset.mem_Icc.mp hj).1)
    (fun j ↦ garvanM (4 * i - 1) (i + j - 1)) (fun j ↦ 4 * j - 3) ?_
  rw [show (-1 : ℤ) + ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 2 by omega]
  simpa only [zero_add, show ∀ j : ℕ, 7 * ((j : ℤ) - 1) = 7 * (j : ℤ) - 7 by intro j; ring] using
    huff7_eta_four_mul_sub_one hi

/-- Un-expanded $(7, 5)$-dissection of $q^{i-1} (f_7/f_1)^{4i-3}$ in `ℤ⟦X⟧` for $i \ge 1$. -/
theorem dissect_seven_five_X_pow_mul_eta_four_mul_sub_three {i : ℕ} (hi : 1 ≤ i) :
    PowerSeries.dissect 7 5 (PowerSeries.X ^ (i - 1) *
        (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * i - 3) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
      ∑ j ∈ Finset.Icc 1 (7 * i),
        (garvanM (4 * i - 3) (i + j - 1) : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  refine dissect_seven_eta_bridge (by decide : 5 < 7)
    (by decide : (2 : ℤ) + (5 : ℕ) = 7 * 1) (fun _ hj ↦ (Finset.mem_Icc.mp hj).1)
    (fun j ↦ garvanM (4 * i - 3) (i + j - 1)) (fun j ↦ 4 * j - 1) ?_
  rw [show (2 : ℤ) + ((i - 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega]
  simpa only [show ∀ j : ℕ, 7 * ((1 : ℤ) + ((j : ℤ) - 1)) = 7 * (j : ℤ) by intro j; ring] using
    huff7_eta_four_mul_sub_three hi

/-- Un-expanded $(7, 6)$-dissection of $q^{i-1} (f_7/f_1)^{4i}$ in `ℤ⟦X⟧` for $i \ge 1$. -/
theorem dissect_seven_six_X_pow_mul_eta_four_mul {i : ℕ} (hi : 1 ≤ i) :
    PowerSeries.dissect 7 6 (PowerSeries.X ^ (i - 1) *
        (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * i) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
      ∑ j ∈ Finset.Icc 1 (7 * i),
        (garvanM (4 * i) (i + j) : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  refine dissect_seven_eta_bridge (by decide : 6 < 7)
    (by decide : (1 : ℤ) + (6 : ℕ) = 7 * 1) (fun _ hj ↦ (Finset.mem_Icc.mp hj).1)
    (fun j ↦ garvanM (4 * i) (i + j)) (fun j ↦ 4 * j) ?_
  rw [show (1 : ℤ) + ((i - 1 : ℕ) : ℤ) = (i : ℤ) by omega]
  simpa only [show ∀ j : ℕ, 7 * ((1 : ℤ) + ((j : ℤ) - 1)) = 7 * (j : ℤ) by intro j; ring] using
    huff7_eta_four_mul hi

/-- Un-expanded $(7, 4)$-dissection of $q^{i-1} (f_7/f_1)^{4i+1}$ in `ℤ⟦X⟧` for $i \ge 1$. -/
theorem dissect_seven_four_X_pow_mul_eta_four_mul_add_one {i : ℕ} (hi : 1 ≤ i) :
    PowerSeries.dissect 7 4 (PowerSeries.X ^ (i - 1) *
        (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * i + 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
      ∑ j ∈ Finset.Icc 1 (7 * i + 2),
        (garvanM (4 * i + 1) (i + j) : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  refine dissect_seven_eta_bridge (by decide : 4 < 7)
    (by decide : (3 : ℤ) + (4 : ℕ) = 7 * 1) (fun _ hj ↦ (Finset.mem_Icc.mp hj).1)
    (fun j ↦ garvanM (4 * i + 1) (i + j)) (fun j ↦ 4 * j - 1) ?_
  rw [show (3 : ℤ) + ((i - 1 : ℕ) : ℤ) = (i : ℤ) + 2 by omega]
  simpa only [show ∀ j : ℕ, 7 * ((1 : ℤ) + ((j : ℤ) - 1)) = 7 * (j : ℤ) by intro j; ring] using
    huff7_eta_four_mul_add_one hi

/-! ### 3. Garvan's Partition Generating Functions -/

/-- Generating series $\sum_{n \ge 0} p(7^{2k-1} n + \lambda_{2k-1}) q^n \in \mathbb{Z}\llbracket
X \rrbracket$. -/
@[expose] noncomputable def partitionProgOdd (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (Fintype.card (Nat.Partition (7 ^ (2 * k - 1) * n + lambdaRecip (2 * k - 1))) : ℤ)

/-- Definitional unfolding of `partitionProgOdd`. -/
theorem partitionProgOdd_def (k : ℕ) :
    partitionProgOdd k = PowerSeries.mk fun n ↦
      (Fintype.card (Nat.Partition (7 ^ (2 * k - 1) * n + lambdaRecip (2 * k - 1))) : ℤ) := rfl

/-- The `n`-th coefficient of `partitionProgOdd k` is
`p(7 ^ (2 * k - 1) * n + lambdaRecip (2 * k - 1))`. -/
@[simp, grind =]
theorem coeff_partitionProgOdd (k n : ℕ) :
    (partitionProgOdd k).coeff n =
      (Fintype.card (Nat.Partition (7 ^ (2 * k - 1) * n + lambdaRecip (2 * k - 1))) : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Generating series $\sum_{n \ge 0} p(7^{2k} n + \lambda_{2k}) q^n \in \mathbb{Z}\llbracket X
\rrbracket$. -/
@[expose] noncomputable def partitionProgEven (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (Fintype.card (Nat.Partition (7 ^ (2 * k) * n + lambdaRecip (2 * k))) : ℤ)

/-- Definitional unfolding of `partitionProgEven`. -/
theorem partitionProgEven_def (k : ℕ) :
    partitionProgEven k = PowerSeries.mk fun n ↦
      (Fintype.card (Nat.Partition (7 ^ (2 * k) * n + lambdaRecip (2 * k))) : ℤ) := rfl

/-- The `n`-th coefficient of `partitionProgEven k` is
`p(7 ^ (2 * k) * n + lambdaRecip (2 * k))`. -/
@[simp, grind =]
theorem coeff_partitionProgEven (k n : ℕ) :
    (partitionProgEven k).coeff n =
      (Fintype.card (Nat.Partition (7 ^ (2 * k) * n + lambdaRecip (2 * k))) : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Arithmetic-progression bridge from `2 * k - 1` to `2 * k`:
`7 ^ (2 * k - 1) * (7 * n + 6) + lambdaRecip (2 * k - 1) = 7 ^ (2 * k) * n + lambdaRecip (2 * k)`
for `1 ≤ k`. -/
theorem seven_pow_mul_add_six_add_lambdaRecip {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    7 ^ (2 * k - 1) * (7 * n + 6) + lambdaRecip (2 * k - 1) =
      7 ^ (2 * k) * n + lambdaRecip (2 * k) := by
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  have heven : ¬ Odd (2 * k) := by simp [Nat.not_odd_iff_even]
  have h1 := twenty_four_mul_lambdaRecip (2 * k - 1)
  have h2 := twenty_four_mul_lambdaRecip (2 * k)
  simp only [hodd, heven, ↓reduceIte] at h1 h2
  have hpow : 7 ^ (2 * k) = 7 * 7 ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 24) ?_
  rw [mul_add, h1, mul_add 24, h2, hpow]
  ring

/-- Arithmetic-progression bridge from `2 * k` to `2 * (k + 1) - 1`:
`7 ^ (2 * k) * (7 * n + 4) + lambdaRecip (2 * k) =
  7 ^ (2 * (k + 1) - 1) * n + lambdaRecip (2 * (k + 1) - 1)`. -/
theorem seven_pow_mul_add_four_add_lambdaRecip (k n : ℕ) :
    7 ^ (2 * k) * (7 * n + 4) + lambdaRecip (2 * k) =
      7 ^ (2 * (k + 1) - 1) * n + lambdaRecip (2 * (k + 1) - 1) := by
  have heven : ¬ Odd (2 * k) := by simp [Nat.not_odd_iff_even]
  have hodd : Odd (2 * (k + 1) - 1) := ⟨k, by omega⟩
  have h1 := twenty_four_mul_lambdaRecip (2 * k)
  have h2 := twenty_four_mul_lambdaRecip (2 * (k + 1) - 1)
  simp only [heven, hodd, ↓reduceIte] at h1 h2
  have hpow : 7 ^ (2 * (k + 1) - 1) = 7 * 7 ^ (2 * k) := by
    conv_lhs => rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ']
  refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 24) ?_
  rw [mul_add, h1, mul_add 24, h2, hpow]
  ring

/-- Helper connecting `coeff` of `PowerSeries.dissect 7 r` on a progression partition series to
`7 ^ m * (7 * n + r) + lam`. -/
theorem coeff_dissect_partitionProg (m lam r n : ℕ) :
    (PowerSeries.dissect 7 r
        (PowerSeries.mk fun j ↦ (Fintype.card (Nat.Partition (7 ^ m * j + lam)) : ℤ))).coeff n =
      (Fintype.card (Nat.Partition (7 ^ m * (7 * n + r) + lam)) : ℤ) := by
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_mk]

/-- At `k = 1`, `partitionProgOdd 1` equals `PowerSeries.dissect 7 5 (Nat.Partition.partitionSeries
ℤ)`. -/
theorem partitionProgOdd_one_eq_dissect :
    partitionProgOdd 1 = PowerSeries.dissect 7 5 (Nat.Partition.partitionSeries ℤ) := by
  ext n
  rw [coeff_partitionProgOdd, PowerSeries.coeff_dissect, Nat.Partition.coeff_partitionSeries]
  simp [lambdaRecip_one]

/-- Dissecting `partitionProgOdd k` at residue `6 mod 7` yields `partitionProgEven k`. -/
theorem dissect_seven_six_partitionProgOdd {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.dissect 7 6 (partitionProgOdd k) = partitionProgEven k := by
  ext n
  rw [PowerSeries.coeff_dissect, coeff_partitionProgOdd, coeff_partitionProgEven,
    seven_pow_mul_add_six_add_lambdaRecip hk n]

/-- Dissecting `partitionProgEven k` at residue `4 mod 7` yields `partitionProgOdd (k + 1)`. -/
theorem dissect_seven_four_partitionProgEven (k : ℕ) :
    PowerSeries.dissect 7 4 (partitionProgEven k) = partitionProgOdd (k + 1) := by
  ext n
  rw [PowerSeries.coeff_dissect, coeff_partitionProgEven, coeff_partitionProgOdd,
    seven_pow_mul_add_four_add_lambdaRecip k n]

/-- Ramanujan's generating function for $p(7n + 5)$:
$\sum_{n \ge 0} p(7n + 5) q^n = 7 \frac{f_7^3}{f_1^4} + 49 q \frac{f_7^7}{f_1^8}$. -/
theorem dissect_seven_five_partitionSeries :
    PowerSeries.dissect 7 5 (Nat.Partition.partitionSeries ℤ) =
      (7 : ℤ⟦X⟧) * ((etaUnit 7 ^ (3 : ℤ) * etaUnit 1 ^ (-4 : ℤ) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) +
        (49 : ℤ⟦X⟧) * PowerSeries.X *
          ((etaUnit 7 ^ (7 : ℤ) * etaUnit 1 ^ (-8 : ℤ) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  refine eq_of_single_mul_coe_expand_eq 7 ?_
  have hdis := huff7_single_mul_coe (by decide : 5 < 7)
    (by decide : (2 : ℤ) + (5 : ℕ) = 7 * 1) (Nat.Partition.partitionSeries ℤ)
  rw [mul_one] at hdis
  rw [← hdis]
  have hpart : (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) =
      (((etaLaurent 1)⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
    rw [partitionSeries_eq_val_inv_etaUnit_one, coe_val_etaUnit_inv]
  have hxi : HahnSeries.single 2 1 * (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) =
      (((etaLaurent 49)⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) * xiInv := by
    rw [hpart, xiInv_eq_etaLaurent, Units.val_mul]
    have h49 : (((etaLaurent 49)⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) *
        ((etaLaurent 49 : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc HahnSeries.single 2 1 * (((etaLaurent 1)⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)
        = HahnSeries.single 2 1 *
            (((((etaLaurent 49)⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) * ((etaLaurent 49 : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) *
              (((etaLaurent 1)⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) := by rw [h49, one_mul]
      _ = _ := by ring
  have h49inv : ∀ n : ℤ, ¬ (7 : ℤ) ∣ n →
      (((etaLaurent 49)⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩).coeff n = 0 := fun _ hn ↦ by
    simpa only [zpow_neg_one] using etaLaurent_49_zpow_coeff_not_dvd (-1) hn
  rw [hxi, huff7_mul_of_left h49inv, ← pow_one xiInv,
    huff7_xiInv_pow_eq_sum (by decide : 1 ≤ 1)]
  rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  have hm1 : (garvanM 1 1 : ℤ⸨X⸩) = 7 := by
    rw [garvanM_of_le_seven (by decide) (by decide) (by decide)]; rfl
  have hm2 : (garvanM 1 2 : ℤ⸨X⸩) = 49 := by
    rw [garvanM_of_le_seven (by decide) (by decide) (by decide)]
    rw [show garvanMBase 1 2 = 49 by decide]; norm_num
  rw [hm1, hm2, pow_one, mul_add]
  have hT1 : (((etaLaurent 49)⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) * ((7 : ℤ⸨X⸩) * garvanTInv) =
      (7 : ℤ⸨X⸩) * (HahnSeries.single 7 1 *
        ((etaLaurent 49 ^ (3 : ℤ) * etaLaurent 7 ^ (-4 : ℤ) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) := by
    have hu : (etaLaurent 49)⁻¹ * (etaLaurent 49 * (etaLaurent 7)⁻¹) ^ 4 =
        etaLaurent 49 ^ (3 : ℤ) * etaLaurent 7 ^ (-4 : ℤ) := by
      rw [mul_pow, ← zpow_natCast, ← zpow_neg_one, ← mul_assoc, ← zpow_add, inv_pow,
        ← zpow_natCast, ← zpow_neg]
      norm_num
    calc (((etaLaurent 49)⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) * ((7 : ℤ⸨X⸩) * garvanTInv)
        = (7 : ℤ⸨X⸩) * (HahnSeries.single 7 1 *
            (((etaLaurent 49)⁻¹ * (etaLaurent 49 * (etaLaurent 7)⁻¹) ^ 4 : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) := by
          rw [garvanTInv_eq_etaLaurent, Units.val_mul]; ring
      _ = (7 : ℤ⸨X⸩) * (HahnSeries.single 7 1 *
            ((etaLaurent 49 ^ (3 : ℤ) * etaLaurent 7 ^ (-4 : ℤ) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩)) := by
          rw [hu]
  have hT2 : (((etaLaurent 49)⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) * ((49 : ℤ⸨X⸩) * garvanTInv ^ 2) =
      (49 : ℤ⸨X⸩) * (HahnSeries.single 7 1 * (HahnSeries.single 7 1 *
        ((etaLaurent 49 ^ (7 : ℤ) * etaLaurent 7 ^ (-8 : ℤ) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩))) := by
    have hu : (etaLaurent 49)⁻¹ * (etaLaurent 49 * (etaLaurent 7)⁻¹) ^ 8 =
        etaLaurent 49 ^ (7 : ℤ) * etaLaurent 7 ^ (-8 : ℤ) := by
      rw [mul_pow, ← zpow_natCast, ← zpow_neg_one, ← mul_assoc, ← zpow_add, inv_pow,
        ← zpow_natCast, ← zpow_neg]
      norm_num
    have hpow2 : (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ 4 : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) ^ 2 =
        (((etaLaurent 49 * (etaLaurent 7)⁻¹) ^ 8 : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul]
    have hs : HahnSeries.single ((2 : ℕ) • (7 : ℤ)) (1 : ℤ) =
        HahnSeries.single 7 1 * HahnSeries.single 7 1 := by
      symm
      rw [HahnSeries.single_mul_single, one_mul, nsmul_eq_mul]
      norm_num
    calc (((etaLaurent 49)⁻¹ : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) * ((49 : ℤ⸨X⸩) * garvanTInv ^ 2)
        = (49 : ℤ⸨X⸩) * (HahnSeries.single 7 1 * (HahnSeries.single 7 1 *
            (((etaLaurent 49)⁻¹ * (etaLaurent 49 * (etaLaurent 7)⁻¹) ^ 8 : ℤ⸨X⸩ˣ) : ℤ⸨X⸩))) := by
          rw [garvanTInv_eq_etaLaurent, mul_pow, hpow2, HahnSeries.single_pow, one_pow, hs,
            Units.val_mul]
          ring
      _ = (49 : ℤ⸨X⸩) * (HahnSeries.single 7 1 * (HahnSeries.single 7 1 *
            ((etaLaurent 49 ^ (7 : ℤ) * etaLaurent 7 ^ (-8 : ℤ) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩))) := by
          rw [hu]
  rw [hT1, hT2]
  have hexp1 : ((PowerSeries.expand 7 (NeZero.ne 7)
        ((etaUnit 7 ^ (3 : ℤ) * etaUnit 1 ^ (-4 : ℤ) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) : ℤ⟦X⟧) : ℤ⸨X⸩) =
      ((etaLaurent 49 ^ (3 : ℤ) * etaLaurent 7 ^ (-4 : ℤ) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
    have h := expand_seven_eta_pow_div (j := 1) (by decide) 3 (-4)
    simp only [Nat.sub_self, pow_zero, one_mul] at h
    rw [show (7 * (((1 : ℕ) : ℤ) - 1)) = 0 by norm_num, HahnSeries.single_zero_one, one_mul] at h
    exact h
  have hexp2 : ((PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.X *
        ((etaUnit 7 ^ (7 : ℤ) * etaUnit 1 ^ (-8 : ℤ) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) : ℤ⟦X⟧) : ℤ⸨X⸩) =
      HahnSeries.single 7 1 *
        ((etaLaurent 49 ^ (7 : ℤ) * etaLaurent 7 ^ (-8 : ℤ) : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) := by
    have h := expand_seven_eta_pow_div (j := 2) (by decide) 7 (-8)
    simp only [show 2 - 1 = 1 by rfl, pow_one] at h
    rw [show (7 * (((2 : ℕ) : ℤ) - 1)) = 7 by norm_num] at h
    exact h
  have h7c : ((PowerSeries.expand 7 (NeZero.ne 7) (7 : ℤ⟦X⟧) : ℤ⟦X⟧) : ℤ⸨X⸩) = 7 := by
    rw [show (7 : ℤ⟦X⟧) = ((7 : ℕ) : ℤ⟦X⟧) by norm_num, map_natCast, map_natCast]; norm_num
  have h49c : ((PowerSeries.expand 7 (NeZero.ne 7) (49 : ℤ⟦X⟧) : ℤ⟦X⟧) : ℤ⸨X⸩) = 49 := by
    rw [show (49 : ℤ⟦X⟧) = ((49 : ℕ) : ℤ⟦X⟧) by norm_num, map_natCast, map_natCast]; norm_num
  rw [mul_assoc (49 : ℤ⟦X⟧), map_add, map_mul, map_mul, PowerSeries.coe_add, PowerSeries.coe_mul,
    PowerSeries.coe_mul, h7c, h49c, hexp1, hexp2, mul_add]
  ring

private lemma garvan_partition_genfun_odd_one :
    partitionProgOdd 1 =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * 1 - 1)),
        (garvanX (2 * 1 - 1) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          ((etaUnit 7 ^ (4 * (j : ℤ) - 1) * etaUnit 1 ^ (-(4 * (j : ℤ))) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  rw [partitionProgOdd_one_eq_dissect, dissect_seven_five_partitionSeries]
  rw [show 7 ^ (2 * 1 - 1) = 7 by norm_num, show 2 * 1 - 1 = 1 by norm_num]
  have hsplit : Finset.Icc 1 7 = insert 1 (insert 2 (Finset.Icc 3 7)) := by decide
  rw [hsplit, Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
  have hrest : ∑ j ∈ Finset.Icc 3 7,
      (garvanX 1 j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
        ((etaUnit 7 ^ (4 * (j : ℤ) - 1) * etaUnit 1 ^ (-(4 * (j : ℤ))) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [garvanX_one_of_three_le (Finset.mem_Icc.mp hj).1]; simp
  rw [hrest, add_zero, garvanX_one_one, garvanX_one_two]
  norm_num

private lemma dissect_sum {ι : Type*} (m r : ℕ) (s : Finset ι) (f : ι → ℤ⟦X⟧) :
    PowerSeries.dissect m r (∑ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.dissect m r (f i) := by
  ext n; simp [map_sum]

private lemma dissect_intCast_mul (m r : ℕ) (c : ℤ) (f : ℤ⟦X⟧) :
    PowerSeries.dissect m r ((c : ℤ⟦X⟧) * f) = (c : ℤ⟦X⟧) * PowerSeries.dissect m r f := by
  ext n; simp [PowerSeries.coeff_dissect]

private lemma garvan_partition_genfun_even_of_odd {k : ℕ} (hk : 1 ≤ k)
    (hodd : partitionProgOdd k =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k - 1)),
        (garvanX (2 * k - 1) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          ((etaUnit 7 ^ (4 * (j : ℤ) - 1) * etaUnit 1 ^ (-(4 * (j : ℤ))) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) :
    partitionProgEven k =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k)),
        (garvanX (2 * k) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          ((etaUnit 7 ^ (4 * (j : ℤ)) * etaUnit 1 ^ (-(4 * (j : ℤ) + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  rw [← dissect_seven_six_partitionProgOdd hk, hodd, dissect_sum]
  have hstep : ∀ i ∈ Finset.Icc 1 (7 ^ (2 * k - 1)),
      PowerSeries.dissect 7 6 ((garvanX (2 * k - 1) i : ℤ⟦X⟧) * PowerSeries.X ^ (i - 1) *
          ((etaUnit 7 ^ (4 * (i : ℤ) - 1) * etaUnit 1 ^ (-(4 * (i : ℤ))) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
        ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k)),
          ((garvanX (2 * k - 1) i * garvanM (4 * i) (i + j) : ℤ) : ℤ⟦X⟧) *
            PowerSeries.X ^ (j - 1) *
            ((etaUnit 7 ^ (4 * (j : ℤ)) * etaUnit 1 ^ (-(4 * (j : ℤ) + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hile : i ≤ 7 ^ (2 * k - 1) := (Finset.mem_Icc.mp hi).2
    have hfact : etaUnit 7 ^ (4 * (i : ℤ) - 1) * etaUnit 1 ^ (-(4 * (i : ℤ))) =
        (etaUnit 7)⁻¹ * (etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * i) := by
      rw [mul_pow, inv_pow, ← mul_assoc, ← zpow_neg_one (etaUnit 7), ← zpow_natCast (etaUnit 7),
        ← zpow_add, ← zpow_natCast (etaUnit 1), ← zpow_neg]
      congr 2
    have hexp7 : (((etaUnit 7)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
        PowerSeries.expand 7 (NeZero.ne 7) (((etaUnit 1)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
      simpa only [zpow_neg_one, Nat.mul_one] using
        (expand_seven_etaUnit_zpow one_ne_zero (-1)).symm
    rw [mul_assoc (garvanX (2 * k - 1) i : ℤ⟦X⟧), dissect_intCast_mul, hfact, Units.val_mul,
      hexp7, mul_left_comm (PowerSeries.X ^ (i - 1)),
      PowerSeries.dissect_expand_mul (NeZero.ne 7) (by decide : 6 < 7),
      dissect_seven_six_X_pow_mul_eta_four_mul hi1, Finset.mul_sum, Finset.mul_sum]
    have hsub : Finset.Icc 1 (7 * i) ⊆ Finset.Icc 1 (7 ^ (2 * k)) := by
      refine Finset.Icc_subset_Icc_right ?_
      have h7pow : 7 * 7 ^ (2 * k - 1) = 7 ^ (2 * k) := by
        conv_rhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
      rw [← h7pow]; exact Nat.mul_le_mul_left 7 hile
    rw [Finset.sum_subset hsub (fun j hj hjnot ↦ by
      rw [Finset.mem_Icc] at hj hjnot
      rw [garvanM_eq_zero_of_gt (by omega)]; simp)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hunit : ((etaUnit 1)⁻¹ : ℤ⟦X⟧ˣ) * (etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j) =
        etaUnit 7 ^ (4 * (j : ℤ)) * etaUnit 1 ^ (-(4 * (j : ℤ) + 1)) := by
      rw [mul_pow, inv_pow, mul_left_comm, ← zpow_natCast (etaUnit 7),
        ← zpow_natCast (etaUnit 1), ← zpow_neg, ← zpow_neg_one (etaUnit 1), ← zpow_add]
      congr 2; push_cast; ring
    rw [mul_assoc (garvanM (4 * i) (i + j) : ℤ⟦X⟧),
      mul_left_comm (((etaUnit 1)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧),
      mul_left_comm (((etaUnit 1)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧), ← Units.val_mul, hunit, ← mul_assoc,
      ← mul_assoc, ← Int.cast_mul]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hcoeff : ∑ i ∈ Finset.Icc 1 (7 ^ (2 * k - 1)),
      ((garvanX (2 * k - 1) i * garvanM (4 * i) (i + j) : ℤ) : ℤ⟦X⟧) =
      (garvanX (2 * k) j : ℤ⟦X⟧) := by
    rw [← Int.cast_sum]
    conv_rhs => rw [show 2 * k = (2 * k - 1) + 1 by omega,
      garvanX_succ_of_odd_eq_sum (by omega) ⟨k - 1, by omega⟩ hj1]
    congr 1
    let M := max (7 ^ (2 * k - 1)) (7 * j)
    have hL : ∑ i ∈ Finset.Icc 1 (7 ^ (2 * k - 1)),
          garvanX (2 * k - 1) i * garvanM (4 * i) (i + j) =
        ∑ i ∈ Finset.Icc 1 M, garvanX (2 * k - 1) i * garvanM (4 * i) (i + j) :=
      Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun i hi hinot ↦ by
        rw [Finset.mem_Icc] at hi hinot
        rw [garvanX_eq_zero_of_pow_le (by omega), zero_mul]
    have hR : ∑ i ∈ Finset.Icc 1 (7 * j),
          garvanX (2 * k - 1) i * garvanM (4 * i) (i + j) =
        ∑ i ∈ Finset.Icc 1 M, garvanX (2 * k - 1) i * garvanM (4 * i) (i + j) :=
      Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun i hi hinot ↦ by
        rw [Finset.mem_Icc] at hi hinot
        rw [garvanM_eq_zero_of_lt (by omega), mul_zero]
    rw [hL, hR]
  simp_rw [← Finset.sum_mul]
  rw [hcoeff]

private lemma garvan_partition_genfun_odd_succ_of_even {k : ℕ} (hk : 1 ≤ k)
    (heven : partitionProgEven k =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k)),
        (garvanX (2 * k) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          ((etaUnit 7 ^ (4 * (j : ℤ)) * etaUnit 1 ^ (-(4 * (j : ℤ) + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) :
    partitionProgOdd (k + 1) =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * (k + 1) - 1)),
        (garvanX (2 * (k + 1) - 1) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          ((etaUnit 7 ^ (4 * (j : ℤ) - 1) * etaUnit 1 ^ (-(4 * (j : ℤ))) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  have htrim : partitionProgEven k =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k) - 1),
        (garvanX (2 * k) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          ((etaUnit 7 ^ (4 * (j : ℤ)) * etaUnit 1 ^ (-(4 * (j : ℤ) + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    rw [heven]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le _ 1)) fun j hj hjnot ↦ ?_
    rw [Finset.mem_Icc] at hj hjnot
    have hpow : 1 ≤ 7 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
    rw [garvanX_eq_zero_of_pow_le (by omega)]; simp
  rw [← dissect_seven_four_partitionProgEven k, htrim, dissect_sum]
  have hstep : ∀ i ∈ Finset.Icc 1 (7 ^ (2 * k) - 1),
      PowerSeries.dissect 7 4 ((garvanX (2 * k) i : ℤ⟦X⟧) * PowerSeries.X ^ (i - 1) *
          ((etaUnit 7 ^ (4 * (i : ℤ)) * etaUnit 1 ^ (-(4 * (i : ℤ) + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
        ∑ j ∈ Finset.Icc 1 (7 ^ (2 * (k + 1) - 1)),
          ((garvanX (2 * k) i * garvanM (4 * i + 1) (i + j) : ℤ) : ℤ⟦X⟧) *
            PowerSeries.X ^ (j - 1) *
            ((etaUnit 7 ^ (4 * (j : ℤ) - 1) * etaUnit 1 ^ (-(4 * (j : ℤ))) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hile : i ≤ 7 ^ (2 * k) - 1 := (Finset.mem_Icc.mp hi).2
    have hfact : etaUnit 7 ^ (4 * (i : ℤ)) * etaUnit 1 ^ (-(4 * (i : ℤ) + 1)) =
        (etaUnit 7)⁻¹ * (etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * i + 1) := by
      rw [mul_pow, inv_pow, ← mul_assoc, ← zpow_neg_one (etaUnit 7), ← zpow_natCast (etaUnit 7),
        ← zpow_add, ← zpow_natCast (etaUnit 1), ← zpow_neg]
      congr 2; push_cast; ring
    have hexp7 : (((etaUnit 7)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
        PowerSeries.expand 7 (NeZero.ne 7) (((etaUnit 1)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
      simpa only [zpow_neg_one, Nat.mul_one] using
        (expand_seven_etaUnit_zpow one_ne_zero (-1)).symm
    rw [mul_assoc (garvanX (2 * k) i : ℤ⟦X⟧), dissect_intCast_mul, hfact, Units.val_mul,
      hexp7, mul_left_comm (PowerSeries.X ^ (i - 1)),
      PowerSeries.dissect_expand_mul (NeZero.ne 7) (by decide : 4 < 7),
      dissect_seven_four_X_pow_mul_eta_four_mul_add_one hi1, Finset.mul_sum, Finset.mul_sum]
    have hsub : Finset.Icc 1 (7 * i + 2) ⊆ Finset.Icc 1 (7 ^ (2 * (k + 1) - 1)) := by
      refine Finset.Icc_subset_Icc_right ?_
      have h7pow : 7 * 7 ^ (2 * k) = 7 ^ (2 * (k + 1) - 1) := by
        conv_rhs => rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ']
      have h1pow : 1 ≤ 7 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
      omega
    rw [Finset.sum_subset hsub (fun j hj hjnot ↦ by
      rw [Finset.mem_Icc] at hj hjnot
      rw [garvanM_eq_zero_of_gt (by omega)]; simp)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hunit : ((etaUnit 1)⁻¹ : ℤ⟦X⟧ˣ) * (etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 1) =
        etaUnit 7 ^ (4 * (j : ℤ) - 1) * etaUnit 1 ^ (-(4 * (j : ℤ))) := by
      rw [mul_pow, inv_pow, mul_left_comm, ← zpow_natCast (etaUnit 7),
        ← zpow_natCast (etaUnit 1), ← zpow_neg, ← zpow_neg_one (etaUnit 1), ← zpow_add]
      congr 2 <;> omega
    rw [mul_assoc (garvanM (4 * i + 1) (i + j) : ℤ⟦X⟧),
      mul_left_comm (((etaUnit 1)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧),
      mul_left_comm (((etaUnit 1)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧), ← Units.val_mul, hunit, ← mul_assoc,
      ← mul_assoc, ← Int.cast_mul]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hcoeff : ∑ i ∈ Finset.Icc 1 (7 ^ (2 * k) - 1),
      ((garvanX (2 * k) i * garvanM (4 * i + 1) (i + j) : ℤ) : ℤ⟦X⟧) =
      (garvanX (2 * (k + 1) - 1) j : ℤ⟦X⟧) := by
    rw [← Int.cast_sum]
    conv_rhs => rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      garvanX_succ_of_even_eq_sum (by omega) ⟨k, by ring⟩ hj1]
    congr 1
    let M := max (7 ^ (2 * k)) (7 * j)
    have hL : ∑ i ∈ Finset.Icc 1 (7 ^ (2 * k) - 1),
          garvanX (2 * k) i * garvanM (4 * i + 1) (i + j) =
        ∑ i ∈ Finset.Icc 1 M, garvanX (2 * k) i * garvanM (4 * i + 1) (i + j) :=
      Finset.sum_subset (Finset.Icc_subset_Icc_right ((Nat.sub_le _ 1).trans (le_max_left _ _)))
        fun i hi hinot ↦ by
          rw [Finset.mem_Icc] at hi hinot
          have h1pow : 1 ≤ 7 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
          rw [garvanX_eq_zero_of_pow_le (by omega), zero_mul]
    have hR : ∑ i ∈ Finset.Icc 1 (7 * j),
          garvanX (2 * k) i * garvanM (4 * i + 1) (i + j) =
        ∑ i ∈ Finset.Icc 1 M, garvanX (2 * k) i * garvanM (4 * i + 1) (i + j) :=
      Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun i hi hinot ↦ by
        rw [Finset.mem_Icc] at hi hinot
        rw [garvanM_eq_zero_of_lt (by omega), mul_zero]
    rw [hL, hR]
  simp_rw [← Finset.sum_mul]
  rw [hcoeff]

/-- Garvan's generating function for $p(7^{2k-1} n + \lambda_{2k-1})$ (`Finset.Icc` form):
for every $k \ge 1$,
$\sum_{n \ge 0} p(7^{2k-1} n + \lambda_{2k-1}) q^n = \sum_{j = 1}^{7^{2k-1}} x_{2k-1, j}\,
q^{j-1} \frac{f_7^{4j-1}}{f_1^{4j}}$. -/
theorem garvan_partition_genfun_odd {k : ℕ} (hk : 1 ≤ k) :
    partitionProgOdd k =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k - 1)),
        (garvanX (2 * k - 1) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          ((etaUnit 7 ^ (4 * (j : ℤ) - 1) * etaUnit 1 ^ (-(4 * (j : ℤ))) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · exact garvan_partition_genfun_odd_one
    · have hk1 : 1 ≤ k := by omega
      exact garvan_partition_genfun_odd_succ_of_even hk1
        (garvan_partition_genfun_even_of_odd hk1 (ih hk1))

/-- Garvan's generating function for $p(7^{2k-1} n + \lambda_{2k-1})$ (`finsum` form). -/
theorem garvan_partition_genfun_odd_finsum {k : ℕ} (hk : 1 ≤ k) :
    partitionProgOdd k =
      ∑ᶠ j : ℕ, if 1 ≤ j then
        (garvanX (2 * k - 1) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          ((etaUnit 7 ^ (4 * (j : ℤ) - 1) * etaUnit 1 ^ (-(4 * (j : ℤ))) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
      else 0 := by
  rw [garvan_partition_genfun_odd hk, finsum_Icc_eq_sum_of_vanish _ _ fun j hj ↦ ?_]
  rw [garvanX_eq_zero_of_pow_le hj.le]; simp

/-- Garvan's generating function for $p(7^{2k} n + \lambda_{2k})$ (`Finset.Icc` form):
for every $k \ge 1$,
$\sum_{n \ge 0} p(7^{2k} n + \lambda_{2k}) q^n = \sum_{j = 1}^{7^{2k}} x_{2k, j}\,
q^{j-1} \frac{f_7^{4j}}{f_1^{4j+1}}$. -/
theorem garvan_partition_genfun_even {k : ℕ} (hk : 1 ≤ k) :
    partitionProgEven k =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k)),
        (garvanX (2 * k) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          ((etaUnit 7 ^ (4 * (j : ℤ)) * etaUnit 1 ^ (-(4 * (j : ℤ) + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) :=
  garvan_partition_genfun_even_of_odd hk (garvan_partition_genfun_odd hk)

/-- Garvan's generating function for $p(7^{2k} n + \lambda_{2k})$ (`finsum` form). -/
theorem garvan_partition_genfun_even_finsum {k : ℕ} (hk : 1 ≤ k) :
    partitionProgEven k =
      ∑ᶠ j : ℕ, if 1 ≤ j then
        (garvanX (2 * k) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          ((etaUnit 7 ^ (4 * (j : ℤ)) * etaUnit 1 ^ (-(4 * (j : ℤ) + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
      else 0 := by
  rw [garvan_partition_genfun_even hk, finsum_Icc_eq_sum_of_vanish _ _ fun j hj ↦ ?_]
  rw [garvanX_eq_zero_of_pow_le hj.le]; simp

/-- Sanity check: `(partitionProgOdd 1).coeff 0 = p(5) = 7`. -/
theorem coeff_zero_partitionProgOdd_one : (partitionProgOdd 1).coeff 0 = 7 := by
  have h := congrArg PowerSeries.constantCoeff (garvan_partition_genfun_odd (k := 1) le_rfl)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [h, map_sum, Finset.sum_eq_single 1]
  · simp [map_ofNat]
  · intro j hj hne
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_sub : j - 1 ≠ 0 := by omega
    simp [map_mul, map_pow, PowerSeries.constantCoeff_X, hj_sub]
  · intro h1; exact absurd (by decide : 1 ∈ Finset.Icc 1 (7 ^ (2 * 1 - 1))) h1

end Papers.arxiv_2503_02366
