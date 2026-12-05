module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "$q$-analogues of
   $\pi$-formulas due to Ramanujan and Guillera", arXiv:2509.05897,
   https://arxiv.org/abs/2509.05897v1. Original paper copyright (c) 2025 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05897.GuilleraSeries

/-!
# Guillera `EKHAD`-Normalization and Carlson Specialization (Section 4)

Formalization of the `EKHAD`-normalization identities and right-half-plane Carlson series
evaluations for Section 4 (*$q$-analogues of Guillera's formulas*) of John M. Campbell's paper
*$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera* (`arXiv:2509.05897`):

1. **`EKHAD`-normalization of `\eqref{EKHADqGuillera}`**:
   `ekhadNormalizeF_guilleraSeed`, `ekhadNormalizeG_guilleraSeed`, `guilleraSeed_zeilberger`, and
   `isWZPair_ekhadNormalize_guillera`, proving via `isWZPair_ekhadNormalize` that the `EKHAD`
   seed `guilleraEKHADSeed` normalizes to `(guilleraF, guilleraG)`.
2. **Uniform right-half-plane bounds and Carlson specialization**:
   uniform bounds on `{k : ℂ | 0 ≤ k.re}`, `tendsto_guilleraF_atTop`,
   `tendsto_sum_guilleraF_atTop`, `hasSum_guilleraG_zero` (via
   `hasSum_G_zero_eq_G_zero_one_half_of_wz`), and `hasSum_guilleraH_zero` (via
   `hasSum_wzCompanionH_of_hasSum_G`).

## Main declarations

* `Papers.arxiv_2509_05897.ekhadNormalizeF_guilleraSeed`,
  `Papers.arxiv_2509_05897.ekhadNormalizeG_guilleraSeed`,
  `Papers.arxiv_2509_05897.guilleraSeed_zeilberger`,
  `Papers.arxiv_2509_05897.isWZPair_ekhadNormalize_guillera`: `EKHAD`-normalization WZ
  difference equation for the Guillera seed `\eqref{EKHADqGuillera}`.
* `Papers.arxiv_2509_05897.summable_pow_mul_rpow_sq`,
  `Papers.arxiv_2509_05897.tendsto_guilleraF_atTop`,
  `Papers.arxiv_2509_05897.tendsto_sum_guilleraF_atTop`: Gaussian-type summability and boundary
  row vanishing on `{k : ℂ | 0 ≤ k.re}`.
* `Papers.arxiv_2509_05897.hasSum_guilleraG_zero`,
  `Papers.arxiv_2509_05897.hasSum_guilleraH_zero`: right-half-plane Carlson and diagonal WZ
  series evaluations for `s ∈ (0, 1)`.

## Source correspondence

* Section 4 (`\eqref{EKHADqGuillera}`): `ekhadNormalizeF_guilleraSeed`,
  `ekhadNormalizeG_guilleraSeed`, `guilleraSeed_zeilberger`,
  `isWZPair_ekhadNormalize_guillera`.
* Section 4: `tendsto_guilleraF_atTop`, `hasSum_guilleraG_zero`.
* Section 4: `tendsto_sum_guilleraF_atTop`, `hasSum_guilleraH_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Metric Set Topology

/-! ### `EKHAD`-Normalization of `\eqref{EKHADqGuillera}` -/

section GuilleraEKHAD

/-- Odd integer powers of `s` never equal `1` on the punctured open unit disk `0 < ‖s‖ < 1`. -/
theorem guillera_odd_zpow_ne_one {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (m : ℤ) :
    s ^ (2 * m + 1) ≠ 1 := by
  intro h
  have hnorm : ‖s ^ (2 * m + 1)‖ = 1 := by rw [h, norm_one]
  rw [norm_zpow] at hnorm
  rcases lt_trichotomy (2 * m + 1) 0 with hneg | hzero | hpos
  · have hp : 0 < -(2 * m + 1) := by omega
    have h1 : ‖s‖ ^ (2 * m + 1) = (‖s‖ ^ (-(2 * m + 1)).toNat)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hp.le, ← zpow_neg]; congr 1; omega
    rw [h1] at hnorm
    exact inv_ne_one.mpr (pow_lt_one₀ hs0.le hs1 (by omega)).ne hnorm
  · omega
  · have h1 : ‖s‖ ^ (2 * m + 1) = ‖s‖ ^ (2 * m + 1).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hpos.le]
    rw [h1] at hnorm
    exact (pow_lt_one₀ hs0.le hs1 (by omega)).ne hnorm

private lemma one_sub_pow_ne_zero' {s : ℂ} (hs1 : ‖s‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 - s ^ m ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by
    have hnorm : ‖s ^ m‖ = 1 := by rw [← h, norm_one]
    rw [norm_pow] at hnorm
    exact (pow_lt_one₀ (norm_nonneg s) hs1 hm.ne').ne hnorm

private lemma one_add_pow_ne_zero' {s : ℂ} (hs1 : ‖s‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 + s ^ m ≠ 0 := by
  intro h
  have h1 : s ^ m = -1 := by linear_combination h
  have hnorm : ‖s ^ m‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_pow] at hnorm
  exact (pow_lt_one₀ (norm_nonneg s) hs1 hm.ne').ne hnorm

private lemma guilleraEKHADP2_ne_zero {s : ℂ} (hs1 : ‖s‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    guilleraEKHADP2 n s ≠ 0 := by
  rw [guilleraEKHADP2_def]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 3 (one_sub_pow_ne_zero' hs1 (by omega)))
        (pow_ne_zero 3 (one_add_pow_ne_zero' hs1 (by omega))))
      (pow_ne_zero 3 (one_add_pow_ne_zero' hs1 (by omega))))
    (pow_ne_zero 2 (one_sub_pow_ne_zero' hs1 (by omega)))

private lemma guilleraEKHADP1_ne_zero {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) {n : ℕ}
    (hn : 1 ≤ n) : guilleraEKHADP1 n s ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  rw [guilleraEKHADP1_succ]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · exact neg_ne_zero.mpr (pow_ne_zero _ hs_ne)
  · exact pow_ne_zero 3 (one_sub_pow_ne_zero' hs1 (by omega))
  · refine sub_ne_zero.mpr fun h ↦ guillera_odd_zpow_ne_one hs0 hs1 (2 * (m : ℤ) + 1) ?_
    convert h.symm using 2; push_cast; ring
  · exact one_sub_pow_ne_zero' hs1 (by omega)

private noncomputable def guilleraFPrefactor (n : ℕ) (s : ℂ) : ℂ :=
  8 * s ^ (2 * n ^ 2) * (s + 1) ^ 5 * (1 - s ^ (2 * n)) ^ 3 / ((1 - s) ^ 3 * s) *
    guilleraNPoch n s

private lemma guilleraFPrefactor_one {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) :
    guilleraFPrefactor 1 s = -1 := by
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  have h1s : 1 - s ≠ 0 := by
    simpa using one_sub_pow_ne_zero' hs1 (by norm_num : 0 < 1)
  have h1ps : 1 + s ≠ 0 := by
    simpa using one_add_pow_ne_zero' hs1 (by norm_num : 0 < 1)
  have h1s2 : 1 - s ^ 2 ≠ 0 := one_sub_pow_ne_zero' hs1 (by norm_num : 0 < 2)
  rw [guilleraFPrefactor, guilleraNPoch_def]
  simp only [TauCeti.qPochhammer_one, Nat.one_pow, mul_one]
  field_simp [hs_ne, h1s, h1ps, h1s2]
  ring

private lemma guilleraFPrefactor_succ {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) {n : ℕ}
    (hn : 1 ≤ n) :
    guilleraFPrefactor (n + 1) s =
      -(guilleraEKHADP1 n s / guilleraEKHADP2 n s) * guilleraFPrefactor n s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = s ^ (2 * (m + 1)) := ⟨_, rfl⟩
  have h1X : 1 + X ≠ 0 := by rw [hX]; exact one_add_pow_ne_zero' hs1 (by omega)
  have h1sX : 1 + s * X ≠ 0 := by
    have hp : s * X = s ^ (2 * (m + 1) + 1) := by rw [hX]; ring
    rw [hp]; exact one_add_pow_ne_zero' hs1 (by omega)
  have h1s2X : 1 - s ^ 2 * X ≠ 0 := by
    have hp : s ^ 2 * X = s ^ (2 * (m + 1) + 2) := by rw [hX]; ring
    rw [hp]; exact one_sub_pow_ne_zero' hs1 (by omega)
  have h1mX : 1 - X ≠ 0 := by rw [hX]; exact one_sub_pow_ne_zero' hs1 (by omega)
  have h1s : 1 - s ≠ 0 := by
    simpa using one_sub_pow_ne_zero' hs1 (by norm_num : 0 < 1)
  have hNP : guilleraNPoch (m + 1 + 1) s =
      guilleraNPoch (m + 1) s *
        ((1 - s * X) ^ 3 * (1 - s⁻¹ * X ^ 2) * (1 - s * X ^ 2) /
          ((1 + X) ^ 3 * (1 + s * X) ^ 3 * (1 - s ^ 2 * X) ^ 5)) := by
    rw [guilleraNPoch_def (m + 1 + 1) s, guilleraNPoch_def (m + 1) s,
      TauCeti.qPochhammer_succ s (s ^ 2) (m + 1),
      TauCeti.qPochhammer_succ (-1) (s ^ 2) (m + 1),
      TauCeti.qPochhammer_succ (-s) (s ^ 2) (m + 1),
      TauCeti.qPochhammer_succ (s ^ 2) (s ^ 2) (m + 1),
      TauCeti.qPochhammer_succ s⁻¹ (s ^ 4) (m + 1),
      TauCeti.qPochhammer_succ s (s ^ 4) (m + 1)]
    have ha1 : 1 - s * (s ^ 2) ^ (m + 1) = 1 - s * X := by rw [hX, ← pow_mul]
    have ha2 : 1 - (-1 : ℂ) * (s ^ 2) ^ (m + 1) = 1 + X := by rw [hX, ← pow_mul]; ring
    have ha3 : 1 - (-s) * (s ^ 2) ^ (m + 1) = 1 + s * X := by rw [hX, ← pow_mul]; ring
    have ha4 : 1 - s ^ 2 * (s ^ 2) ^ (m + 1) = 1 - s ^ 2 * X := by rw [hX, ← pow_mul]
    have ha5 : 1 - s⁻¹ * (s ^ 4) ^ (m + 1) = 1 - s⁻¹ * X ^ 2 := by
      rw [hX, ← pow_mul, ← pow_mul]; congr 2; ring
    have ha6 : 1 - s * (s ^ 4) ^ (m + 1) = 1 - s * X ^ 2 := by
      rw [hX, ← pow_mul, ← pow_mul]; congr 2; ring
    rw [ha1, ha2, ha3, ha4, ha5, ha6]
    generalize TauCeti.qPochhammer s (s ^ 2) (m + 1) = p1,
      TauCeti.qPochhammer (-1) (s ^ 2) (m + 1) = p2,
      TauCeti.qPochhammer (-s) (s ^ 2) (m + 1) = p3,
      TauCeti.qPochhammer (s ^ 2) (s ^ 2) (m + 1) = p4,
      TauCeti.qPochhammer s⁻¹ (s ^ 4) (m + 1) = p5,
      TauCeti.qPochhammer s (s ^ 4) (m + 1) = p6,
      1 - s * X = a, 1 + X = b, 1 + s * X = c, 1 - s ^ 2 * X = d,
      1 - s⁻¹ * X ^ 2 = e, 1 - s * X ^ 2 = f
    rw [mul_pow, mul_pow, mul_pow, mul_pow, div_mul_eq_mul_div,
      mul_div_mul_comm, div_mul_div_comm]
    ring
  have hp1 : guilleraEKHADP1 (m + 1) s =
      -s ^ 2 * X ^ 2 * (1 - s * X) ^ 3 * (1 - s⁻¹ * X ^ 2) * (1 - s * X ^ 2) := by
    rw [guilleraEKHADP1_succ]
    have e1 : s ^ (4 * (m + 1) + 2) = s ^ 2 * X ^ 2 := by
      rw [hX, ← pow_mul, ← pow_add]; congr 1; omega
    have e2 : s ^ (2 * (m + 1) + 1) = s * X := by rw [hX, ← pow_succ']
    have e3 : s ^ (4 * ((m + 1 : ℕ) : ℤ) - 1) = s⁻¹ * X ^ 2 := by
      rw [hX, ← zpow_neg_one, ← zpow_natCast _ 2, ← zpow_natCast s (2 * (m + 1)),
        ← zpow_mul, ← zpow_add₀ hs_ne]
      congr 1; push_cast; ring
    have e4 : s ^ (4 * (m + 1) + 1) = s * X ^ 2 := by
      rw [hX, ← pow_mul, ← pow_succ']; congr 1; omega
    rw [e1, e2, e3, e4]; ring
  have hp2 : guilleraEKHADP2 (m + 1) s =
      (1 - X) ^ 3 * (1 + X) ^ 3 * (1 + s * X) ^ 3 * (1 - s ^ 2 * X) ^ 2 := by
    rw [guilleraEKHADP2_def]
    have e1 : s ^ (2 * (m + 1) + 1) = s * X := by rw [hX, ← pow_succ']
    have e2 : s ^ (2 * (m + 1) + 2) = s ^ 2 * X := by
      rw [hX, show 2 * (m + 1) + 2 = 2 + 2 * (m + 1) by omega, pow_add]
    rw [e1, e2, ← hX]
  have hpow : s ^ (2 * (m + 1 + 1) ^ 2) = s ^ 2 * X ^ 2 * s ^ (2 * (m + 1) ^ 2) := by
    rw [hX, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have h1s2n : s ^ (2 * (m + 1 + 1)) = s ^ 2 * X := by
    rw [hX, show 2 * (m + 1 + 1) = 2 + 2 * (m + 1) by omega, pow_add]
  simp only [guilleraFPrefactor]
  rw [hpow, h1s2n, ← hX]
  have hB_ne : (1 + X) ^ 3 * (1 + s * X) ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 h1X) (pow_ne_zero 3 h1sX)
  have hC_ne : 1 - s ^ 2 * X ≠ 0 := h1s2X
  have hD_ne : 1 - X ≠ 0 := h1mX
  have hd0 : (1 - s) ^ 3 * s ≠ 0 := mul_ne_zero (pow_ne_zero 3 h1s) hs_ne
  have hp1' : guilleraEKHADP1 (m + 1) s =
      -s ^ 2 * X ^ 2 * ((1 - s * X) ^ 3 * (1 - s⁻¹ * X ^ 2) * (1 - s * X ^ 2)) := by
    rw [hp1]; ring
  have hp2' : guilleraEKHADP2 (m + 1) s =
      (1 - X) ^ 3 * ((1 + X) ^ 3 * (1 + s * X) ^ 3) * (1 - s ^ 2 * X) ^ 2 := by
    rw [hp2]; ring
  generalize s ^ (2 * (m + 1) ^ 2) = p2, guilleraNPoch (m + 1) s = np,
    (1 - s * X) ^ 3 * (1 - s⁻¹ * X ^ 2) * (1 - s * X ^ 2) = A,
    (1 + X) ^ 3 * (1 + s * X) ^ 3 = B, 1 - s ^ 2 * X = C, 1 - X = D
    at hNP hp1' hp2' hB_ne hC_ne hD_ne ⊢
  rw [hNP, hp1', hp2']
  field_simp [hB_ne, hC_ne, hD_ne, hd0]

/-- `EKHAD`-normalization of `guilleraEKHADSeed` reproduces `guilleraF` for all `1 ≤ n`. -/
theorem ekhadNormalizeF_guilleraSeed {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeF (fun i ↦ guilleraEKHADP1 i s) (fun i ↦ guilleraEKHADP2 i s)
      (fun i j ↦ guilleraEKHADSeed i j s) n k = guilleraF n (k : ℂ) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs0
  have hF_split : guilleraF (m + 1) (k : ℂ) s =
      guilleraFPrefactor (m + 1) s * guilleraEKHADSeed (m + 1) (k : ℂ) s := by
    rw [guilleraF_def, guilleraFPrefactor, guilleraEKHADSeed_succ,
      Complex.cpow_add _ _ hs_ne, Complex.cpow_natCast]
    ring
  rw [hF_split]
  clear hF_split
  suffices hprod :
      (-1 : ℂ) ^ (m + 1) *
          (∏ i ∈ Finset.Ico 1 (m + 1), guilleraEKHADP1 i s / guilleraEKHADP2 i s) =
        guilleraFPrefactor (m + 1) s by
    rw [ekhadNormalizeF_def, hprod]
  induction m with
  | zero =>
    rw [guilleraFPrefactor_one hs0 hs1]
    simp
  | succ m ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), pow_succ (-1 : ℂ) (m + 1),
      guilleraFPrefactor_succ hs0 hs1 (by omega : 1 ≤ m + 1), ← ih]
    ring

/-- `EKHAD`-normalization of `guilleraEKHADG` reproduces `guilleraG` for all `1 ≤ n`. -/
theorem ekhadNormalizeG_guilleraSeed {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeG (fun i ↦ guilleraEKHADP1 i s) (fun i ↦ guilleraEKHADP2 i s)
      (fun i j ↦ guilleraEKHADG i j s) n k = guilleraG n (k : ℂ) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hp2 : guilleraEKHADP2 (m + 1) s ≠ 0 := guilleraEKHADP2_ne_zero hs1 hn
  have hprod : ∏ i ∈ Finset.Ico 1 (m + 1), guilleraEKHADP1 i s / guilleraEKHADP2 i s ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    exact div_ne_zero (guilleraEKHADP1_ne_zero hs0 hs1 hi1) (guilleraEKHADP2_ne_zero hs1 hi1)
  have hsign : (-1 : ℂ) ^ (m + 1 + 1) * (-1 : ℂ) ^ (m + 1 + 1) = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
  rw [ekhadNormalizeG_def, guilleraEKHADG_succ]
  set P := ∏ i ∈ Finset.Ico 1 (m + 1), guilleraEKHADP1 i s / guilleraEKHADP2 i s
  have halg : (-1 : ℂ) ^ (m + 1 + 1) * P *
      ((-1 : ℂ) ^ (m + 1 + 1) * guilleraEKHADP2 (m + 1) s * P⁻¹ *
        guilleraG (m + 1) (k : ℂ) s / guilleraEKHADP2 (m + 1) s) =
      ((-1 : ℂ) ^ (m + 1 + 1) * (-1 : ℂ) ^ (m + 1 + 1)) * (P * P⁻¹) *
        (guilleraEKHADP2 (m + 1) s / guilleraEKHADP2 (m + 1) s) * guilleraG (m + 1) (k : ℂ) s := by
    ring
  rw [halg, hsign, mul_inv_cancel₀ hprod, div_self hp2]
  ring

/-- First-order $q$-Zeilberger recurrence satisfied by the seed `(guilleraEKHADSeed,
guilleraEKHADG)` with polynomial coefficients `(guilleraEKHADP1, guilleraEKHADP2)` for `1 ≤ n`. -/
theorem guilleraSeed_zeilberger {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    guilleraEKHADP1 n s * guilleraEKHADSeed (n + 1) (k : ℂ) s +
        guilleraEKHADP2 n s * guilleraEKHADSeed n (k : ℂ) s =
      guilleraEKHADG n ((k + 1 : ℕ) : ℂ) s - guilleraEKHADG n (k : ℂ) s := by
  have hp2 : guilleraEKHADP2 n s ≠ 0 := guilleraEKHADP2_ne_zero hs1 hn
  have hprod_ne : (-1 : ℂ) ^ (n + 1) *
      (∏ i ∈ Finset.Ico 1 n, guilleraEKHADP1 i s / guilleraEKHADP2 i s) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    exact div_ne_zero (guilleraEKHADP1_ne_zero hs0 hs1 hi1) (guilleraEKHADP2_ne_zero hs1 hi1)
  have hF_n := ekhadNormalizeF_guilleraSeed hs0 hs1 hn k
  have hF_n1 := ekhadNormalizeF_guilleraSeed hs0 hs1 (by omega : 1 ≤ n + 1) k
  have hG_k := ekhadNormalizeG_guilleraSeed hs0 hs1 hn k
  have hG_k1 := ekhadNormalizeG_guilleraSeed hs0 hs1 hn (k + 1)
  have hWZ := isWZPair_guillera hs0 hs1 n k
  have hnorm_eq :
      ekhadNormalizeF (fun i ↦ guilleraEKHADP1 i s) (fun i ↦ guilleraEKHADP2 i s)
          (fun i j ↦ guilleraEKHADSeed i j s) (n + 1) k -
        ekhadNormalizeF (fun i ↦ guilleraEKHADP1 i s) (fun i ↦ guilleraEKHADP2 i s)
          (fun i j ↦ guilleraEKHADSeed i j s) n k =
      ekhadNormalizeG (fun i ↦ guilleraEKHADP1 i s) (fun i ↦ guilleraEKHADP2 i s)
          (fun i j ↦ guilleraEKHADG i j s) n (k + 1) -
        ekhadNormalizeG (fun i ↦ guilleraEKHADP1 i s) (fun i ↦ guilleraEKHADP2 i s)
          (fun i j ↦ guilleraEKHADG i j s) n k := by
    dsimp only at hWZ
    rw [hF_n1, hF_n, hG_k1, hG_k]
    exact hWZ
  simp only [ekhadNormalizeF_def, ekhadNormalizeG_def, Finset.prod_Ico_succ_top hn,
    pow_succ (-1 : ℂ) n] at hnorm_eq
  set P := ∏ i ∈ Finset.Ico 1 n, guilleraEKHADP1 i s / guilleraEKHADP2 i s
  have halg :
      ((-1 : ℂ) ^ n * -1 * P) *
          ((guilleraEKHADP1 n s * guilleraEKHADSeed (n + 1) (k : ℂ) s +
            guilleraEKHADP2 n s * guilleraEKHADSeed n (k : ℂ) s) / guilleraEKHADP2 n s) =
        ((-1 : ℂ) ^ n * -1 * P) *
          ((guilleraEKHADG n ((k + 1 : ℕ) : ℂ) s - guilleraEKHADG n (k : ℂ) s) /
            guilleraEKHADP2 n s) := by
    have h1 :
        (-1 : ℂ) ^ n * -1 * (P * (guilleraEKHADP1 n s / guilleraEKHADP2 n s)) *
            guilleraEKHADSeed (n + 1) (k : ℂ) s -
          (-1 : ℂ) ^ n * P * guilleraEKHADSeed n (k : ℂ) s =
        ((-1 : ℂ) ^ n * -1 * P) *
          ((guilleraEKHADP1 n s * guilleraEKHADSeed (n + 1) (k : ℂ) s +
            guilleraEKHADP2 n s * guilleraEKHADSeed n (k : ℂ) s) / guilleraEKHADP2 n s) := by
      field_simp [hp2]; ring
    have h2 :
        (-1 : ℂ) ^ n * -1 * P * (guilleraEKHADG n ((k + 1 : ℕ) : ℂ) s / guilleraEKHADP2 n s) -
          (-1 : ℂ) ^ n * -1 * P * (guilleraEKHADG n (k : ℂ) s / guilleraEKHADP2 n s) =
        ((-1 : ℂ) ^ n * -1 * P) *
          ((guilleraEKHADG n ((k + 1 : ℕ) : ℂ) s - guilleraEKHADG n (k : ℂ) s) /
            guilleraEKHADP2 n s) := by
      ring
    rw [← h1, ← h2]
    exact hnorm_eq
  have hdiv_eq := mul_left_cancel₀ hprod_ne halg
  exact (div_left_inj₀ hp2).mp hdiv_eq

/-- Application of `isWZPair_ekhadNormalize` to `(guilleraEKHADSeed, guilleraEKHADG)` yielding
the $q$-WZ difference equation for `1 ≤ n`. -/
theorem isWZPair_ekhadNormalize_guillera {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeF (fun i ↦ guilleraEKHADP1 i s) (fun i ↦ guilleraEKHADP2 i s)
        (fun i j ↦ guilleraEKHADSeed i j s) (n + 1) k -
      ekhadNormalizeF (fun i ↦ guilleraEKHADP1 i s) (fun i ↦ guilleraEKHADP2 i s)
        (fun i j ↦ guilleraEKHADSeed i j s) n k =
    ekhadNormalizeG (fun i ↦ guilleraEKHADP1 i s) (fun i ↦ guilleraEKHADP2 i s)
        (fun i j ↦ guilleraEKHADG i j s) n (k + 1) -
      ekhadNormalizeG (fun i ↦ guilleraEKHADP1 i s) (fun i ↦ guilleraEKHADP2 i s)
        (fun i j ↦ guilleraEKHADG i j s) n k := by
  refine isWZPair_ekhadNormalize (fun i j ↦ ?_)
    (fun _ hi ↦ guilleraEKHADP2_ne_zero hs1 hi) hn k
  by_cases hi : 1 ≤ i
  · exact guilleraSeed_zeilberger hs0 hs1 hi j
  · obtain rfl : i = 0 := by omega
    simp

end GuilleraEKHAD

/-! ### Uniform Right-Half-Plane Bounds and Carlson Specialization -/

section GuilleraCarlson

private lemma norm_sc_cpow_two_mul_le_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℂ}
    (hk : 0 ≤ k.re) : ‖(s : ℂ) ^ (2 * k)‖ ≤ 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hs0]
  exact Real.rpow_le_one hs0.le hs1.le (by simp; linarith)

private lemma exists_pos_le_of_tendsto {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n) {L : ℝ} (hL : 0 < L)
    (htend : Tendsto d atTop (nhds L)) : ∃ δ > 0, ∀ n, δ ≤ d n := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (L / 2) (half_pos hL)
  have hge : ∀ n, N ≤ n → L / 2 ≤ d n := by
    intro n hn
    have hdist := hN n hn
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  by_cases hN0 : N = 0
  · subst hN0
    exact ⟨L / 2, half_pos hL, fun n ↦ hge n (Nat.zero_le n)⟩
  · have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr hN0
    let m : ℝ := (Finset.range N).inf' hne d
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun n _ ↦ hd_pos n
    refine ⟨min (L / 2) m, lt_min (half_pos hL) hm_pos, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · exact (min_le_left _ _).trans (hge n hn)
    · push Not at hn
      exact (min_le_right _ _).trans (Finset.inf'_le d (Finset.mem_range.mpr hn))

/-- Norm of a finite complex $q$-Pochhammer product expanded as a product of factor norms. -/
theorem guillera_norm_qPochhammer_eq_prod (a q : ℂ) (m : ℕ) :
    ‖TauCeti.qPochhammer a q m‖ = ∏ j ∈ Finset.range m, ‖1 - a * q ^ j‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, norm_mul, Finset.prod_range_succ, ih]

/-- Monotonicity of finite products of nonnegative real terms. -/
theorem guillera_finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Strict positivity of the real infinite $q$-Pochhammer product for `0 ≤ r₀ < 1` and
`0 ≤ r₁ < 1`. -/
theorem guillera_qPochhammerInf_real_pos {r₀ r₁ : ℝ} (hr₀_nonneg : 0 ≤ r₀)
    (hr₁_nonneg : 0 ≤ r₁) (hr₀ : r₀ < 1) (hr₁ : r₁ < 1) :
    0 < TauCeti.qPochhammerInf r₀ r₁ := by
  have hr₀_norm : ‖r₀‖ < 1 := by rwa [Real.norm_of_nonneg hr₀_nonneg]
  have hr₁_norm : ‖r₁‖ < 1 := by rwa [Real.norm_of_nonneg hr₁_nonneg]
  have hne : TauCeti.qPochhammerInf r₀ r₁ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr₁_norm hr₀_norm
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf r₀ r₁ :=
    ge_of_tendsto' (TauCeti.tendsto_qPochhammer hr₁_norm r₀) fun m ↦
      (TauCeti.qPochhammer_pos hr₀ hr₁_nonneg hr₁.le m).le
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Uniform lower bound on `‖TauCeti.qPochhammer a q n‖` by the real infinite $q$-Pochhammer
product `TauCeti.qPochhammerInf r₀ r₁` when `‖a‖ ≤ r₀ < 1` and `‖q‖ ≤ r₁ < 1`. -/
theorem guillera_norm_qPochhammer_ge_qPochhammerInf_real {a q : ℂ} {r₀ r₁ : ℝ}
    (hr₀_nonneg : 0 ≤ r₀) (hr₁_nonneg : 0 ≤ r₁) (hr₀ : r₀ < 1) (hr₁ : r₁ < 1)
    (ha : ‖a‖ ≤ r₀) (hq : ‖q‖ ≤ r₁) (n : ℕ) :
    TauCeti.qPochhammerInf r₀ r₁ ≤ ‖TauCeti.qPochhammer a q n‖ := by
  have hr₁_norm : ‖r₁‖ < 1 := by rwa [Real.norm_of_nonneg hr₁_nonneg]
  have hinf_eq : TauCeti.qPochhammerInf r₀ r₁ =
      TauCeti.qPochhammer r₀ r₁ n * TauCeti.qPochhammerInf (r₀ * r₁ ^ n) r₁ :=
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hr₁_norm r₀ n
  have htail_le : TauCeti.qPochhammerInf (r₀ * r₁ ^ n) r₁ ≤ 1 := by
    refine le_of_tendsto' (TauCeti.tendsto_qPochhammer hr₁_norm _) fun m ↦ ?_
    rw [TauCeti.qPochhammer_def]
    calc ∏ j ∈ Finset.range m, (1 - r₀ * r₁ ^ n * r₁ ^ j)
        ≤ ∏ _j ∈ Finset.range m, (1 : ℝ) := by
          refine guillera_finset_prod_le_prod_of_nonneg (Finset.range m)
            (fun j _ ↦ ?_) (fun j _ ↦ ?_)
          · have hle : r₀ * r₁ ^ n * r₁ ^ j ≤ 1 := by
              calc r₀ * r₁ ^ n * r₁ ^ j ≤ 1 * 1 * 1 :=
                    mul_le_mul (mul_le_mul hr₀.le (pow_le_one₀ hr₁_nonneg hr₁.le)
                      (by positivity) zero_le_one) (pow_le_one₀ hr₁_nonneg hr₁.le)
                      (by positivity) (by positivity)
                _ = 1 := by norm_num
            linarith
          · have hpos : 0 ≤ r₀ * r₁ ^ n * r₁ ^ j := by positivity
            linarith
      _ = 1 := by simp
  have hfin_nonneg : 0 ≤ TauCeti.qPochhammer r₀ r₁ n :=
    (TauCeti.qPochhammer_pos hr₀ hr₁_nonneg hr₁.le n).le
  have hfin_le : TauCeti.qPochhammer r₀ r₁ n ≤ ‖TauCeti.qPochhammer a q n‖ := by
    rw [TauCeti.qPochhammer_def, guillera_norm_qPochhammer_eq_prod]
    refine guillera_finset_prod_le_prod_of_nonneg (Finset.range n) (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · have hle : r₀ * r₁ ^ j ≤ 1 := by
        calc r₀ * r₁ ^ j ≤ 1 * 1 :=
              mul_le_mul hr₀.le (pow_le_one₀ hr₁_nonneg hr₁.le) (pow_nonneg hr₁_nonneg j)
                zero_le_one
          _ = 1 := mul_one 1
      linarith
    · have hmul : ‖a * q ^ j‖ ≤ r₀ * r₁ ^ j := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg q) hq j)
          (pow_nonneg (norm_nonneg q) j) hr₀_nonneg
      have hrev := norm_sub_norm_le (1 : ℂ) (a * q ^ j)
      rw [norm_one] at hrev
      linarith
  have hinf_le : TauCeti.qPochhammerInf r₀ r₁ ≤ TauCeti.qPochhammer r₀ r₁ n := by
    rw [hinf_eq]
    exact mul_le_of_le_one_right hfin_nonneg htail_le
  exact hinf_le.trans hfin_le

private lemma norm_qPochhammerInf_ge_real {a q : ℂ} {r₀ r₁ : ℝ} (hr₀_nonneg : 0 ≤ r₀)
    (hr₁_nonneg : 0 ≤ r₁) (hr₀ : r₀ < 1) (hr₁ : r₁ < 1) (ha : ‖a‖ ≤ r₀) (hq : ‖q‖ ≤ r₁) :
    TauCeti.qPochhammerInf r₀ r₁ ≤ ‖TauCeti.qPochhammerInf a q‖ :=
  ge_of_tendsto' ((TauCeti.tendsto_qPochhammer (lt_of_le_of_lt hq hr₁) a).norm)
    (guillera_norm_qPochhammer_ge_qPochhammerInf_real hr₀_nonneg hr₁_nonneg hr₀ hr₁ ha hq)

private lemma norm_guilleraNPoch_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C > 0, ∀ n : ℕ, ‖guilleraNPoch n (s : ℂ)‖ ≤ C := by
  let sc : ℂ := (s : ℂ)
  have hsc_norm : ‖sc‖ = s := Complex.norm_of_nonneg hs0.le
  have hsc0 : 0 < ‖sc‖ := by rwa [hsc_norm]
  have hsc1 : ‖sc‖ < 1 := by rwa [hsc_norm]
  have hs2 : ‖sc ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hsc1
  have hs4 : ‖sc ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hsc0.le hsc1 (by norm_num)
  have h1 : ∀ n : ℕ, ‖TauCeti.qPochhammer sc (sc ^ 2) n‖ ≤ Real.exp (‖sc‖ / (1 - ‖sc ^ 2‖)) :=
    fun n ↦ QCalculus.norm_qPochhammer_le_exp sc hs2 n
  have h2 : ∀ n : ℕ, ‖TauCeti.qPochhammer sc⁻¹ (sc ^ 4) n‖ ≤
      Real.exp (‖sc⁻¹‖ / (1 - ‖sc ^ 4‖)) :=
    fun n ↦ QCalculus.norm_qPochhammer_le_exp sc⁻¹ hs4 n
  have h3 : ∀ n : ℕ, ‖TauCeti.qPochhammer sc (sc ^ 4) n‖ ≤
      Real.exp (‖sc‖ / (1 - ‖sc ^ 4‖)) :=
    fun n ↦ QCalculus.norm_qPochhammer_le_exp sc hs4 n
  have hd1_ne : TauCeti.qPochhammerInf (-1) (sc ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hs2 fun j h ↦ ?_
    cases j with
    | zero => simp at h; norm_num at h
    | succ j =>
      have hlt : ‖(-1 : ℂ) * (sc ^ 2) ^ (j + 1)‖ < 1 := by
        rw [norm_mul, norm_neg, norm_one, one_mul, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hs2 (by omega)
      rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hd2_ne : TauCeti.qPochhammerInf (-sc) (sc ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs2 (by rwa [norm_neg])
  have hd3_ne : TauCeti.qPochhammerInf (sc ^ 2) (sc ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs2 hs2
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_pos_le_of_tendsto
    (fun n ↦ norm_pos_iff.mpr <| TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ by
      cases j with
      | zero => simp at h; norm_num at h
      | succ j =>
        have hlt : ‖(-1 : ℂ) * (sc ^ 2) ^ (j + 1)‖ < 1 := by
          rw [norm_mul, norm_neg, norm_one, one_mul, norm_pow]
          exact pow_lt_one₀ (norm_nonneg _) hs2 (by omega)
        rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt)
    (norm_pos_iff.mpr hd1_ne)
    (TauCeti.tendsto_qPochhammer hs2 (-1)).norm
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_pos_le_of_tendsto
    (fun n ↦ norm_pos_iff.mpr <| TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ by
      have hlt : ‖(-sc) * (sc ^ 2) ^ j‖ < 1 := by
        rw [norm_mul, norm_neg, norm_pow]
        exact (mul_le_of_le_one_right hsc0.le (pow_le_one₀ (norm_nonneg _) hs2.le)).trans_lt hsc1
      rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt)
    (norm_pos_iff.mpr hd2_ne)
    (TauCeti.tendsto_qPochhammer hs2 (-sc)).norm
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := exists_pos_le_of_tendsto
    (fun n ↦ norm_pos_iff.mpr <| TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ by
      have hlt : ‖(sc ^ 2) * (sc ^ 2) ^ j‖ < 1 := by
        rw [norm_mul, norm_pow (sc ^ 2) j]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hs2.le (n := j))).trans_lt hs2
      rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt)
    (norm_pos_iff.mpr hd3_ne)
    (TauCeti.tendsto_qPochhammer hs2 (sc ^ 2)).norm
  let E1 : ℝ := Real.exp (‖sc‖ / (1 - ‖sc ^ 2‖))
  let E2 : ℝ := Real.exp (‖sc⁻¹‖ / (1 - ‖sc ^ 4‖))
  let E3 : ℝ := Real.exp (‖sc‖ / (1 - ‖sc ^ 4‖))
  refine ⟨E1 ^ 3 / (δ₁ ^ 3 * δ₂ ^ 3 * δ₃ ^ 5) * (E2 * E3), by positivity, fun n ↦ ?_⟩
  rw [guilleraNPoch_def, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_pow, norm_pow]
  have hnum1 : ‖TauCeti.qPochhammer sc (sc ^ 2) n‖ ^ 3 ≤ E1 ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) (h1 n) 3
  have hden : δ₁ ^ 3 * δ₂ ^ 3 * δ₃ ^ 5 ≤
      ‖TauCeti.qPochhammer (-1) (sc ^ 2) n‖ ^ 3 *
        ‖TauCeti.qPochhammer (-sc) (sc ^ 2) n‖ ^ 3 *
        ‖TauCeti.qPochhammer (sc ^ 2) (sc ^ 2) n‖ ^ 5 := by
    exact mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ hδ₁_pos.le (hδ₁ n) 3)
        (pow_le_pow_left₀ hδ₂_pos.le (hδ₂ n) 3) (by positivity) (by positivity))
      (pow_le_pow_left₀ hδ₃_pos.le (hδ₃ n) 5) (by positivity) (by positivity)
  have hdiv : ‖TauCeti.qPochhammer sc (sc ^ 2) n‖ ^ 3 /
      (‖TauCeti.qPochhammer (-1) (sc ^ 2) n‖ ^ 3 *
        ‖TauCeti.qPochhammer (-sc) (sc ^ 2) n‖ ^ 3 *
        ‖TauCeti.qPochhammer (sc ^ 2) (sc ^ 2) n‖ ^ 5) ≤
      E1 ^ 3 / (δ₁ ^ 3 * δ₂ ^ 3 * δ₃ ^ 5) :=
    div_le_div₀ (by positivity) hnum1 (by positivity) hden
  have hmul2 : ‖TauCeti.qPochhammer sc⁻¹ (sc ^ 4) n‖ * ‖TauCeti.qPochhammer sc (sc ^ 4) n‖ ≤
      E2 * E3 :=
    mul_le_mul (h2 n) (h3 n) (norm_nonneg _) (by positivity)
  exact mul_le_mul hdiv hmul2 (by positivity) (by positivity)

private lemma norm_guilleraKPoch_neg_ratio_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (n : ℕ)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖TauCeti.qPochhammerInf ((s : ℂ) ^ (3 - 4 * (n : ℤ)) * w) ((s : ℂ) ^ 2) /
        TauCeti.qPochhammerInf ((s : ℂ) ^ (3 - 4 * (n : ℤ))) ((s : ℂ) ^ 2)‖ ≤
      (2 * Real.exp (s ^ 5 / (1 - s ^ 2)) / TauCeti.qPochhammerInf (s ^ 3) (s ^ 2)) *
        ((2 / (1 - s)) ^ 2) ^ n := by
  let sc : ℂ := (s : ℂ)
  have hsc_ne : sc ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hsc_norm : ‖sc‖ = s := Complex.norm_of_nonneg hs0.le
  have hs2_lt : s ^ 2 < 1 := by nlinarith
  have hsc2 : ‖sc ^ 2‖ < 1 := by rw [norm_pow, hsc_norm]; exact hs2_lt
  have hsc2_norm : ‖sc ^ 2‖ = s ^ 2 := by rw [norm_pow, hsc_norm]
  have hq3_pos : 0 < TauCeti.qPochhammerInf (s ^ 3) (s ^ 2) :=
    guillera_qPochhammerInf_real_pos (by positivity) (by positivity) (by nlinarith) hs2_lt
  have hexp_shift : sc ^ (3 - 4 * (n : ℤ)) * (sc ^ 2) ^ (2 * n) = sc ^ 3 := by
    rw [← pow_mul, ← zpow_natCast sc (2 * (2 * n)), ← zpow_add₀ hsc_ne, ← zpow_natCast sc 3]
    congr 1; push_cast; ring
  have hsplit1 : TauCeti.qPochhammerInf (sc ^ (3 - 4 * (n : ℤ)) * w) (sc ^ 2) =
      TauCeti.qPochhammer (sc ^ (3 - 4 * (n : ℤ)) * w) (sc ^ 2) (2 * n) *
        TauCeti.qPochhammerInf (sc ^ 3 * w) (sc ^ 2) := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hsc2 _ (2 * n)]
    congr 2
    calc sc ^ (3 - 4 * (n : ℤ)) * w * (sc ^ 2) ^ (2 * n)
        = (sc ^ (3 - 4 * (n : ℤ)) * (sc ^ 2) ^ (2 * n)) * w := by ring
      _ = sc ^ 3 * w := by rw [hexp_shift]
  have hsplit2 : TauCeti.qPochhammerInf (sc ^ (3 - 4 * (n : ℤ))) (sc ^ 2) =
      TauCeti.qPochhammer (sc ^ (3 - 4 * (n : ℤ))) (sc ^ 2) (2 * n) *
        TauCeti.qPochhammerInf (sc ^ 3) (sc ^ 2) := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hsc2 _ (2 * n), hexp_shift]
  have hinf_num : ‖TauCeti.qPochhammerInf (sc ^ 3 * w) (sc ^ 2)‖ ≤
      2 * Real.exp (s ^ 5 / (1 - s ^ 2)) := by
    have hle := TauCeti.norm_qPochhammerInf_le hsc2 (sc ^ 3 * w)
    have hsc3w : ‖sc ^ 3 * w‖ ≤ s ^ 3 := by
      rw [norm_mul, norm_pow, hsc_norm]
      exact mul_le_of_le_one_right (by positivity) hw
    have h1 : ‖1 - sc ^ 3 * w‖ ≤ 2 := by
      calc ‖1 - sc ^ 3 * w‖ ≤ ‖(1 : ℂ)‖ + ‖sc ^ 3 * w‖ := norm_sub_le _ _
        _ ≤ 1 + s ^ 3 := by rw [norm_one]; linarith
        _ ≤ 2 := by nlinarith
    have h2 : ‖sc ^ 2‖ * ‖sc ^ 3 * w‖ / (1 - ‖sc ^ 2‖) ≤ s ^ 5 / (1 - s ^ 2) := by
      rw [hsc2_norm]
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hs2_lt).le
      calc s ^ 2 * ‖sc ^ 3 * w‖ ≤ s ^ 2 * s ^ 3 :=
            mul_le_mul_of_nonneg_left hsc3w (by positivity)
        _ = s ^ 5 := by ring
    exact hle.trans (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) zero_le_two)
  have hinf_den : TauCeti.qPochhammerInf (s ^ 3) (s ^ 2) ≤
      ‖TauCeti.qPochhammerInf (sc ^ 3) (sc ^ 2)‖ :=
    norm_qPochhammerInf_ge_real (by positivity) (by positivity) (by nlinarith) hs2_lt
      (by rw [norm_pow, hsc_norm]) (by rw [norm_pow, hsc_norm])
  have hfin_bound :
      ‖TauCeti.qPochhammer (sc ^ (3 - 4 * (n : ℤ)) * w) (sc ^ 2) (2 * n)‖ /
        ‖TauCeti.qPochhammer (sc ^ (3 - 4 * (n : ℤ))) (sc ^ 2) (2 * n)‖ ≤
      ((2 / (1 - s)) ^ 2) ^ n := by
    rw [guillera_norm_qPochhammer_eq_prod, guillera_norm_qPochhammer_eq_prod,
      ← Finset.prod_div_distrib, ← pow_mul]
    have hterm : ∀ j ∈ Finset.range (2 * n),
        ‖1 - sc ^ (3 - 4 * (n : ℤ)) * w * (sc ^ 2) ^ j‖ /
          ‖1 - sc ^ (3 - 4 * (n : ℤ)) * (sc ^ 2) ^ j‖ ≤ 2 / (1 - s) := by
      intro j hj
      have hj_lt : j < 2 * n := Finset.mem_range.mp hj
      let e : ℤ := 3 - 4 * (n : ℤ) + 2 * (j : ℤ)
      have he_pow : sc ^ (3 - 4 * (n : ℤ)) * (sc ^ 2) ^ j = sc ^ e := by
        rw [← pow_mul, ← zpow_natCast sc (2 * j), ← zpow_add₀ hsc_ne]
        congr 1
      have he_norm : ‖sc ^ e‖ = s ^ e := by
        rw [norm_zpow, Complex.norm_of_nonneg hs0.le]
      rw [show sc ^ (3 - 4 * (n : ℤ)) * w * (sc ^ 2) ^ j = sc ^ e * w by rw [← he_pow]; ring,
        he_pow]
      by_cases hj_last : j = 2 * n - 1
      · have he1 : e = 1 := by dsimp only [e]; omega
        rw [he1, zpow_one]
        have hn1 : ‖1 - sc * w‖ ≤ 2 := by
          calc ‖1 - sc * w‖ ≤ ‖(1 : ℂ)‖ + ‖sc * w‖ := norm_sub_le _ _
            _ ≤ 1 + s := by
                rw [norm_one, norm_mul, hsc_norm]
                linarith [mul_le_of_le_one_right hs0.le hw]
            _ ≤ 2 := by linarith
        have hn2 : 1 - s ≤ ‖1 - sc‖ := by
          have hrev := norm_sub_norm_le (1 : ℂ) sc
          rw [norm_one, hsc_norm] at hrev
          linarith
        exact div_le_div₀ zero_le_two hn1 (sub_pos.mpr hs1) hn2
      · have he_neg : e ≤ -1 := by dsimp only [e]; omega
        have hs_ge_inv : s⁻¹ ≤ s ^ e := by
          rw [← zpow_neg_one]
          exact zpow_le_zpow_right_of_le_one₀ hs0 hs1.le he_neg
        have hs_e_pos : 0 < s ^ e := zpow_pos hs0 e
        have h1_le_se : 1 ≤ s ^ e := (one_le_inv₀ hs0 |>.mpr hs1.le).trans hs_ge_inv
        have hn1 : ‖1 - sc ^ e * w‖ ≤ 2 * s ^ e := by
          calc ‖1 - sc ^ e * w‖ ≤ ‖(1 : ℂ)‖ + ‖sc ^ e * w‖ := norm_sub_le _ _
            _ ≤ 1 + s ^ e := by
                rw [norm_one, norm_mul, he_norm]
                linarith [mul_le_of_le_one_right hs_e_pos.le hw]
            _ ≤ 2 * s ^ e := by linarith
        have hn2 : (1 - s) * s ^ e ≤ ‖1 - sc ^ e‖ := by
          have hrev := norm_sub_norm_le (sc ^ e) (1 : ℂ)
          rw [norm_one, norm_sub_rev, he_norm] at hrev
          have h1_le_sse : 1 ≤ s * s ^ e := by
            calc (1 : ℝ) = s * s⁻¹ := (mul_inv_cancel₀ hs0.ne').symm
              _ ≤ s * s ^ e := mul_le_mul_of_nonneg_left hs_ge_inv hs0.le
          linarith
        calc ‖1 - sc ^ e * w‖ / ‖1 - sc ^ e‖
            ≤ (2 * s ^ e) / ((1 - s) * s ^ e) :=
              div_le_div₀ (by positivity) hn1 (mul_pos (sub_pos.mpr hs1) hs_e_pos) hn2
          _ = 2 / (1 - s) := mul_div_mul_right 2 (1 - s) hs_e_pos.ne'
    calc ∏ j ∈ Finset.range (2 * n),
          ‖1 - sc ^ (3 - 4 * (n : ℤ)) * w * (sc ^ 2) ^ j‖ /
            ‖1 - sc ^ (3 - 4 * (n : ℤ)) * (sc ^ 2) ^ j‖
        ≤ ∏ _j ∈ Finset.range (2 * n), (2 / (1 - s)) :=
          guillera_finset_prod_le_prod_of_nonneg (Finset.range (2 * n))
            (fun _ _ ↦ by positivity) hterm
      _ = (2 / (1 - s)) ^ (2 * n) := by rw [Finset.prod_const, Finset.card_range]
  rw [hsplit1, hsplit2, norm_div, norm_mul, norm_mul]
  have hrew : ‖TauCeti.qPochhammer (sc ^ (3 - 4 * (n : ℤ)) * w) (sc ^ 2) (2 * n)‖ *
      ‖TauCeti.qPochhammerInf (sc ^ 3 * w) (sc ^ 2)‖ /
      (‖TauCeti.qPochhammer (sc ^ (3 - 4 * (n : ℤ))) (sc ^ 2) (2 * n)‖ *
        ‖TauCeti.qPochhammerInf (sc ^ 3) (sc ^ 2)‖) =
      (‖TauCeti.qPochhammerInf (sc ^ 3 * w) (sc ^ 2)‖ /
        ‖TauCeti.qPochhammerInf (sc ^ 3) (sc ^ 2)‖) *
      (‖TauCeti.qPochhammer (sc ^ (3 - 4 * (n : ℤ)) * w) (sc ^ 2) (2 * n)‖ /
        ‖TauCeti.qPochhammer (sc ^ (3 - 4 * (n : ℤ))) (sc ^ 2) (2 * n)‖) := by ring
  rw [hrew]
  refine mul_le_mul ?_ hfin_bound (by positivity) (by positivity)
  exact div_le_div₀ (by positivity) hinf_num hq3_pos hinf_den

private lemma norm_guilleraKPoch_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (A B : ℝ), 0 < A ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → ‖guilleraKPoch n k (s : ℂ)‖ ≤ A * B ^ n := by
  let sc : ℂ := (s : ℂ)
  have hs2_lt : s ^ 2 < 1 := by nlinarith
  have hsc_norm : ‖sc‖ = s := Complex.norm_of_nonneg hs0.le
  have hsc2 : ‖sc ^ 2‖ < 1 := by rw [norm_pow, hsc_norm]; exact hs2_lt
  have hq1_pos : 0 < TauCeti.qPochhammerInf s (s ^ 2) :=
    guillera_qPochhammerInf_real_pos hs0.le (by positivity) hs1 hs2_lt
  have hq2_pos : 0 < TauCeti.qPochhammerInf (s ^ 2) (s ^ 2) :=
    guillera_qPochhammerInf_real_pos (by positivity) (by positivity) hs2_lt hs2_lt
  let C1 : ℝ := (‖TauCeti.qPochhammerInf sc (sc ^ 2)‖ / TauCeti.qPochhammerInf s (s ^ 2)) ^ 3
  let C2 : ℝ := (2 * Real.exp (s ^ 2 / (1 - s ^ 2)) / TauCeti.qPochhammerInf (s ^ 2) (s ^ 2)) ^ 2
  let C3 : ℝ := 2 * Real.exp (s ^ 5 / (1 - s ^ 2)) / TauCeti.qPochhammerInf (s ^ 3) (s ^ 2)
  have hq3_pos : 0 < TauCeti.qPochhammerInf (s ^ 3) (s ^ 2) :=
    guillera_qPochhammerInf_real_pos (by positivity) (by positivity) (by nlinarith) hs2_lt
  have hC1_pos : 0 < C1 := by
    refine pow_pos (div_pos ?_ hq1_pos) 3
    exact norm_pos_iff.mpr <| TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hsc2
      (by rwa [hsc_norm])
  have hC2_pos : 0 < C2 := by positivity
  have hC3_pos : 0 < C3 := by positivity
  refine ⟨C1 * C2 * C3, max 1 ((2 / (1 - s)) ^ 2), by positivity, le_max_left _ _, fun n k hk ↦ ?_⟩
  let w : ℂ := sc ^ (2 * k)
  have hw : ‖w‖ ≤ 1 := norm_sc_cpow_two_mul_le_one hs0 hs1 hk
  have hb1 : ‖TauCeti.qPochhammerInf sc (sc ^ 2) /
      TauCeti.qPochhammerInf (sc * w) (sc ^ 2)‖ ^ 3 ≤ C1 := by
    rw [norm_div]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    refine div_le_div_of_nonneg_left (norm_nonneg _) hq1_pos ?_
    refine norm_qPochhammerInf_ge_real hs0.le (by positivity) hs1 hs2_lt ?_
      (by rw [norm_pow, hsc_norm])
    rw [norm_mul, hsc_norm]
    exact mul_le_of_le_one_right hs0.le hw
  have hb2 : ‖TauCeti.qPochhammerInf (sc ^ (2 + 2 * n) * w) (sc ^ 2) /
      TauCeti.qPochhammerInf (sc ^ (2 + 2 * n)) (sc ^ 2)‖ ^ 2 ≤ C2 := by
    rw [norm_div]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have hnum : ‖TauCeti.qPochhammerInf (sc ^ (2 + 2 * n) * w) (sc ^ 2)‖ ≤
        2 * Real.exp (s ^ 2 / (1 - s ^ 2)) := by
      have hle := TauCeti.norm_qPochhammerInf_le hsc2 (sc ^ (2 + 2 * n) * w)
      have hsn : ‖sc ^ (2 + 2 * n) * w‖ ≤ s ^ 2 := by
        rw [norm_mul, norm_pow, hsc_norm]
        calc s ^ (2 + 2 * n) * ‖w‖ ≤ s ^ 2 * 1 :=
              mul_le_mul (pow_le_pow_of_le_one hs0.le hs1.le (by omega)) hw (norm_nonneg _)
                (by positivity)
          _ = s ^ 2 := mul_one _
      have hn1 : ‖1 - sc ^ (2 + 2 * n) * w‖ ≤ 2 := by
        calc ‖1 - sc ^ (2 + 2 * n) * w‖ ≤ ‖(1 : ℂ)‖ + ‖sc ^ (2 + 2 * n) * w‖ := norm_sub_le _ _
          _ ≤ 1 + s ^ 2 := by rw [norm_one]; linarith
          _ ≤ 2 := by nlinarith
      have hn2 : ‖sc ^ 2‖ * ‖sc ^ (2 + 2 * n) * w‖ / (1 - ‖sc ^ 2‖) ≤ s ^ 2 / (1 - s ^ 2) := by
        rw [norm_pow, hsc_norm]
        refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hs2_lt).le
        have hle1 : s ^ 2 * ‖sc ^ (2 + 2 * n) * w‖ ≤ s ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (hsn.trans (by nlinarith)) (by positivity)
        linarith
      exact hle.trans (mul_le_mul hn1 (Real.exp_le_exp.mpr hn2) (Real.exp_nonneg _) zero_le_two)
    have hden : TauCeti.qPochhammerInf (s ^ 2) (s ^ 2) ≤
        ‖TauCeti.qPochhammerInf (sc ^ (2 + 2 * n)) (sc ^ 2)‖ := by
      refine norm_qPochhammerInf_ge_real (by positivity) (by positivity) hs2_lt hs2_lt ?_
        (by rw [norm_pow, hsc_norm])
      rw [norm_pow, hsc_norm]
      exact pow_le_pow_of_le_one hs0.le hs1.le (by omega)
    exact div_le_div₀ (by positivity) hnum hq2_pos hden
  have hb3 := norm_guilleraKPoch_neg_ratio_le hs0 hs1 n hw
  rw [guilleraKPoch_def, norm_div, norm_mul, norm_pow, norm_pow]
  have hrew :
      ‖TauCeti.qPochhammerInf sc (sc ^ 2) / TauCeti.qPochhammerInf (sc * w) (sc ^ 2)‖ ^ 3 /
        (‖TauCeti.qPochhammerInf (sc ^ (3 - 4 * (n : ℤ))) (sc ^ 2) /
            TauCeti.qPochhammerInf (sc ^ (3 - 4 * (n : ℤ)) * w) (sc ^ 2)‖ *
          ‖TauCeti.qPochhammerInf (sc ^ (2 + 2 * n)) (sc ^ 2) /
            TauCeti.qPochhammerInf (sc ^ (2 + 2 * n) * w) (sc ^ 2)‖ ^ 2) =
      ‖TauCeti.qPochhammerInf sc (sc ^ 2) / TauCeti.qPochhammerInf (sc * w) (sc ^ 2)‖ ^ 3 *
        ‖TauCeti.qPochhammerInf (sc ^ (2 + 2 * n) * w) (sc ^ 2) /
          TauCeti.qPochhammerInf (sc ^ (2 + 2 * n)) (sc ^ 2)‖ ^ 2 *
        ‖TauCeti.qPochhammerInf (sc ^ (3 - 4 * (n : ℤ)) * w) (sc ^ 2) /
          TauCeti.qPochhammerInf (sc ^ (3 - 4 * (n : ℤ))) (sc ^ 2)‖ := by
    set a := ‖TauCeti.qPochhammerInf sc (sc ^ 2) / TauCeti.qPochhammerInf (sc * w) (sc ^ 2)‖
    set u1 := TauCeti.qPochhammerInf (sc ^ (3 - 4 * (n : ℤ))) (sc ^ 2)
    set v1 := TauCeti.qPochhammerInf (sc ^ (3 - 4 * (n : ℤ)) * w) (sc ^ 2)
    set u2 := TauCeti.qPochhammerInf (sc ^ (2 + 2 * n)) (sc ^ 2)
    set v2 := TauCeti.qPochhammerInf (sc ^ (2 + 2 * n) * w) (sc ^ 2)
    rw [div_eq_mul_inv, mul_inv, ← inv_pow, ← norm_inv, ← norm_inv, inv_div, inv_div]
    ring
  rw [hrew]
  calc
    ‖TauCeti.qPochhammerInf sc (sc ^ 2) / TauCeti.qPochhammerInf (sc * w) (sc ^ 2)‖ ^ 3 *
        ‖TauCeti.qPochhammerInf (sc ^ (2 + 2 * n) * w) (sc ^ 2) /
          TauCeti.qPochhammerInf (sc ^ (2 + 2 * n)) (sc ^ 2)‖ ^ 2 *
        ‖TauCeti.qPochhammerInf (sc ^ (3 - 4 * (n : ℤ)) * w) (sc ^ 2) /
          TauCeti.qPochhammerInf (sc ^ (3 - 4 * (n : ℤ))) (sc ^ 2)‖
      ≤ C1 * C2 * (C3 * ((2 / (1 - s)) ^ 2) ^ n) :=
        mul_le_mul (mul_le_mul hb1 hb2 (by positivity) (by positivity)) hb3 (by positivity)
          (by positivity)
    _ ≤ C1 * C2 * (C3 * (max 1 ((2 / (1 - s)) ^ 2)) ^ n) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) n
    _ = (C1 * C2 * C3) * (max 1 ((2 / (1 - s)) ^ 2)) ^ n := by ring

private lemma norm_add_unit_le {x y : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) :
    ‖x + y‖ ≤ r + 1 :=
  (norm_add_le x y).trans (add_le_add hx hy)

private lemma norm_add_nat_mul_le {x y : ℂ} (c : ℕ) {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) :
    ‖x + (c : ℂ) * y‖ ≤ r + c := by
  calc ‖x + (c : ℂ) * y‖ ≤ ‖x‖ + ‖(c : ℂ) * y‖ := norm_add_le _ _
    _ = ‖x‖ + (c : ℝ) * ‖y‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ r + (c : ℝ) * 1 := add_le_add hx (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg c))
    _ = r + c := by ring

private lemma norm_sub_nat_mul_le {x y : ℂ} (c : ℕ) {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) :
    ‖x - (c : ℂ) * y‖ ≤ r + c := by
  calc ‖x - (c : ℂ) * y‖ ≤ ‖x‖ + ‖(c : ℂ) * y‖ := norm_sub_le _ _
    _ = ‖x‖ + (c : ℝ) * ‖y‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ r + (c : ℝ) * 1 := add_le_add hx (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg c))
    _ = r + c := by ring

private lemma norm_guilleraTau_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (n : ℕ) {k : ℂ}
    (hk : 0 ≤ k.re) : ‖guilleraTau n k (s : ℂ)‖ ≤ 34 := by
  let sc : ℂ := (s : ℂ)
  have hsc_ne : sc ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hsc_norm : ‖sc‖ = s := Complex.norm_of_nonneg hs0.le
  have hw : ‖sc ^ (2 * k)‖ ≤ 1 := norm_sc_cpow_two_mul_le_one hs0 hs1 hk
  have hp1 : ∀ a b : ℕ, ‖sc ^ (2 * k + ((a * n + b : ℕ) : ℂ))‖ ≤ 1 := by
    intro a b
    rw [Complex.cpow_add _ _ hsc_ne, Complex.cpow_natCast, norm_mul, norm_pow, hsc_norm]
    exact (mul_le_of_le_one_left (pow_nonneg hs0.le _) hw).trans (pow_le_one₀ hs0.le hs1.le)
  have hp2 : ∀ a b : ℕ, ‖sc ^ (a * n + b)‖ ≤ 1 := by
    intro a b
    rw [norm_pow, hsc_norm]
    exact pow_le_one₀ hs0.le hs1.le
  have h0 : ‖-(3 : ℂ) * sc ^ (2 * k + ((4 * n + 1 : ℕ) : ℂ))‖ ≤ 3 := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat]
    exact mul_le_of_le_one_right (by norm_num) (hp1 4 1)
  have h1 := norm_sub_nat_mul_le 3 h0 (hp1 6 2)
  have h2 := norm_add_unit_le h1 (hp1 8 1)
  have h3 := norm_sub_nat_mul_le 2 h2 (hp1 8 3)
  have h4 := norm_add_nat_mul_le 3 h3 (hp1 10 2)
  have h5 := norm_add_nat_mul_le 3 h4 (hp1 12 3)
  have h6 := norm_add_unit_le h5 (hp1 14 4)
  have h7 := norm_add_nat_mul_le 3 h6 (hp2 2 1)
  have h8 := norm_add_nat_mul_le 3 h7 (hp2 4 2)
  have h9 := norm_sub_nat_mul_le 2 h8 (hp2 6 1)
  have h10 := norm_add_unit_le h9 (hp2 6 3)
  have h11 := norm_sub_nat_mul_le 3 h10 (hp2 8 2)
  have h12 := norm_sub_nat_mul_le 3 h11 (hp2 10 3)
  have h13 := norm_add_unit_le h12 (by rw [norm_one])
  rw [guilleraTau_def]
  exact h13.trans (by norm_num)

private lemma norm_guilleraF_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → ‖guilleraF n k (s : ℂ)‖ ≤ C * B ^ n * s ^ (2 * n ^ 2) := by
  let sc : ℂ := (s : ℂ)
  have hsc_ne : sc ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hsc_norm : ‖sc‖ = s := Complex.norm_of_nonneg hs0.le
  obtain ⟨CN, hCN_pos, hCN⟩ := norm_guilleraNPoch_le hs0 hs1
  obtain ⟨AK, B, hAK_pos, hB, hAK⟩ := norm_guilleraKPoch_le hs0 hs1
  have hden_pos : 0 < ‖(1 - sc) ^ 3 * sc‖ := by
    rw [norm_mul, norm_pow, hsc_norm]
    have h1s : 0 < ‖1 - sc‖ := norm_pos_iff.mpr <| by
      simpa using one_sub_pow_ne_zero' (by rwa [hsc_norm]) (by norm_num : 0 < 1)
    positivity
  let C : ℝ := 8 * (s + 1) ^ 5 * 8 / ‖(1 - sc) ^ 3 * sc‖ * CN * AK
  refine ⟨C, B, by positivity, hB, fun n k hk ↦ ?_⟩
  rw [guilleraF_def, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have hcpow : ‖sc ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ))‖ ≤ s ^ (2 * n ^ 2) := by
    rw [Complex.cpow_add _ _ hsc_ne, Complex.cpow_natCast, norm_mul, norm_pow, hsc_norm]
    exact mul_le_of_le_one_left (by positivity) (norm_sc_cpow_two_mul_le_one hs0 hs1 hk)
  have hs1p : ‖sc + 1‖ ≤ s + 1 := by
    calc ‖sc + 1‖ ≤ ‖sc‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = s + 1 := by rw [hsc_norm, norm_one]
  have h1s2n : ‖1 - sc ^ (2 * n)‖ ^ 3 ≤ 8 := by
    have h1 : ‖1 - sc ^ (2 * n)‖ ≤ 2 := by
      calc ‖1 - sc ^ (2 * n)‖ ≤ ‖(1 : ℂ)‖ + ‖sc ^ (2 * n)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by
            rw [norm_one, norm_pow, hsc_norm]
            linarith [pow_le_one₀ hs0.le hs1.le (n := 2 * n)]
        _ = 2 := by norm_num
    calc ‖1 - sc ^ (2 * n)‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h1 3
      _ = 8 := by norm_num
  have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
  rw [h8]
  have hpre : 8 * ‖sc ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ))‖ * ‖sc + 1‖ ^ 5 *
      ‖1 - sc ^ (2 * n)‖ ^ 3 / ‖(1 - sc) ^ 3 * sc‖ ≤
      (8 * (s + 1) ^ 5 * 8 / ‖(1 - sc) ^ 3 * sc‖) * s ^ (2 * n ^ 2) := by
    have hnum : 8 * ‖sc ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ))‖ * ‖sc + 1‖ ^ 5 *
        ‖1 - sc ^ (2 * n)‖ ^ 3 ≤ 8 * s ^ (2 * n ^ 2) * (s + 1) ^ 5 * 8 :=
      mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hcpow (by norm_num))
          (pow_le_pow_left₀ (norm_nonneg _) hs1p 5) (by positivity) (by positivity))
        h1s2n (by positivity) (by positivity)
    calc 8 * ‖sc ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ))‖ * ‖sc + 1‖ ^ 5 *
          ‖1 - sc ^ (2 * n)‖ ^ 3 / ‖(1 - sc) ^ 3 * sc‖
        ≤ (8 * s ^ (2 * n ^ 2) * (s + 1) ^ 5 * 8) / ‖(1 - sc) ^ 3 * sc‖ :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = (8 * (s + 1) ^ 5 * 8 / ‖(1 - sc) ^ 3 * sc‖) * s ^ (2 * n ^ 2) := by ring
  calc
    8 * ‖sc ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ))‖ * ‖sc + 1‖ ^ 5 *
        ‖1 - sc ^ (2 * n)‖ ^ 3 / ‖(1 - sc) ^ 3 * sc‖ *
        ‖guilleraNPoch n sc‖ * ‖guilleraKPoch n k sc‖
      ≤ ((8 * (s + 1) ^ 5 * 8 / ‖(1 - sc) ^ 3 * sc‖) * s ^ (2 * n ^ 2)) * CN * (AK * B ^ n) :=
        mul_le_mul (mul_le_mul hpre (hCN n) (norm_nonneg _) (by positivity))
          (hAK n hk) (norm_nonneg _) (by positivity)
    _ = C * B ^ n * s ^ (2 * n ^ 2) := by dsimp only [C]; ring

private lemma norm_guilleraG_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → ‖guilleraG n k (s : ℂ)‖ ≤ C * B ^ n * s ^ (2 * n ^ 2) := by
  let sc : ℂ := (s : ℂ)
  have hsc_ne : sc ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hsc_norm : ‖sc‖ = s := Complex.norm_of_nonneg hs0.le
  obtain ⟨CN, hCN_pos, hCN⟩ := norm_guilleraNPoch_le hs0 hs1
  obtain ⟨AK, B, hAK_pos, hB, hAK⟩ := norm_guilleraKPoch_le hs0 hs1
  have hs2_lt : s ^ 2 < 1 := by nlinarith
  have h1s_pos : 0 < ‖1 - sc‖ := norm_pos_iff.mpr <| by
    simpa using one_sub_pow_ne_zero' (by rwa [hsc_norm]) (by norm_num : 0 < 1)
  have hd1_pos : 0 < ‖(1 - sc) ^ 3 * sc‖ * (1 - s ^ 2) ^ 3 := by
    rw [norm_mul, norm_pow, hsc_norm]
    have h1 : 0 < 1 - s ^ 2 := sub_pos.mpr hs2_lt
    positivity
  have hd2_pos : 0 < s ^ 3 * (1 - s) ^ 3 := by
    have h1 : 0 < 1 - s := sub_pos.mpr hs1
    positivity
  let C : ℝ := (8 * (s + 1) ^ 5 / (‖(1 - sc) ^ 3 * sc‖ * (1 - s ^ 2) ^ 3)) * CN * AK *
    (2 / (s ^ 3 * (1 - s) ^ 3) * 34)
  refine ⟨C, B, by positivity, hB, fun n k hk ↦ ?_⟩
  have hpow_merge : sc ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ)) * sc ^ (1 - 2 * k) =
      sc ^ (2 * n ^ 2 + 1) := by
    rw [← Complex.cpow_add _ _ hsc_ne,
      show 2 * k + ((2 * n ^ 2 : ℕ) : ℂ) + (1 - 2 * k) = ((2 * n ^ 2 + 1 : ℕ) : ℂ) by
        push_cast; ring,
      Complex.cpow_natCast]
  have hrew : guilleraG n k sc =
      (8 * (sc ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ)) * sc ^ (1 - 2 * k)) * (sc + 1) ^ 5 /
        ((1 - sc) ^ 3 * sc * (1 + sc ^ (2 * n)) ^ 3)) *
      guilleraNPoch n sc * guilleraKPoch n k sc *
      ((sc ^ (2 * k + 2) - sc ^ (4 * n + 1)) / (sc ^ 3 * (1 + sc ^ (2 * n + 1)) ^ 3) *
        guilleraTau n k sc) := by
    rw [guilleraG_def]; ring
  rw [hrew, hpow_merge, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_div, norm_mul,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, norm_pow,
    norm_pow]
  have hcpow : ‖sc‖ ^ (2 * n ^ 2 + 1) ≤ s ^ (2 * n ^ 2) := by
    rw [hsc_norm]
    exact pow_le_pow_of_le_one hs0.le hs1.le (by omega)
  have hs1p : ‖sc + 1‖ ≤ s + 1 := by
    calc ‖sc + 1‖ ≤ ‖sc‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = s + 1 := by rw [hsc_norm, norm_one]
  have h1p2n : 1 - s ^ 2 ≤ ‖1 + sc ^ (2 * n)‖ := by
    cases n with
    | zero =>
      simp only [Nat.mul_zero, pow_zero]
      have h2 : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
      rw [h2]; nlinarith
    | succ m =>
      have hrev := norm_sub_norm_le (1 : ℂ) (-sc ^ (2 * (m + 1)))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow, hsc_norm] at hrev
      have hle : s ^ (2 * (m + 1)) ≤ s ^ 2 := pow_le_pow_of_le_one hs0.le hs1.le (by omega)
      linarith
  have h1p2n1 : 1 - s ≤ ‖1 + sc ^ (2 * n + 1)‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (-sc ^ (2 * n + 1))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow, hsc_norm] at hrev
    have hle : s ^ (2 * n + 1) ≤ s := by
      simpa using pow_le_pow_of_le_one hs0.le hs1.le (by omega : 1 ≤ 2 * n + 1)
    linarith
  have hsub2 : ‖sc ^ (2 * k + 2) - sc ^ (4 * n + 1)‖ ≤ 2 := by
    have hsplit : sc ^ (2 * k + 2) = sc ^ (2 * k) * sc ^ 2 := by
      rw [Complex.cpow_add _ _ hsc_ne, Complex.cpow_two]
    calc ‖sc ^ (2 * k + 2) - sc ^ (4 * n + 1)‖
        ≤ ‖sc ^ (2 * k + 2)‖ + ‖sc ^ (4 * n + 1)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          rw [hsplit, norm_mul, norm_pow, norm_pow, hsc_norm]
          have ha : ‖sc ^ (2 * k)‖ * s ^ 2 ≤ 1 :=
            (mul_le_of_le_one_left (by positivity)
              (norm_sc_cpow_two_mul_le_one hs0 hs1 hk)).trans (by nlinarith)
          have hb : s ^ (4 * n + 1) ≤ 1 := pow_le_one₀ hs0.le hs1.le
          linarith
      _ = 2 := by norm_num
  have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
  rw [h8]
  have hp1 : 8 * ‖sc‖ ^ (2 * n ^ 2 + 1) * ‖sc + 1‖ ^ 5 /
      (‖1 - sc‖ ^ 3 * ‖sc‖ * ‖1 + sc ^ (2 * n)‖ ^ 3) ≤
      (8 * (s + 1) ^ 5 / (‖(1 - sc) ^ 3 * sc‖ * (1 - s ^ 2) ^ 3)) * s ^ (2 * n ^ 2) := by
    have hnum : 8 * ‖sc‖ ^ (2 * n ^ 2 + 1) * ‖sc + 1‖ ^ 5 ≤ 8 * s ^ (2 * n ^ 2) * (s + 1) ^ 5 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcpow (by norm_num))
        (pow_le_pow_left₀ (norm_nonneg _) hs1p 5) (by positivity) (by positivity)
    have hden : ‖(1 - sc) ^ 3 * sc‖ * (1 - s ^ 2) ^ 3 ≤
        ‖1 - sc‖ ^ 3 * ‖sc‖ * ‖1 + sc ^ (2 * n)‖ ^ 3 := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_pos.mpr hs2_lt).le h1p2n 3) (by positivity)
    calc 8 * ‖sc‖ ^ (2 * n ^ 2 + 1) * ‖sc + 1‖ ^ 5 /
          (‖1 - sc‖ ^ 3 * ‖sc‖ * ‖1 + sc ^ (2 * n)‖ ^ 3)
        ≤ (8 * s ^ (2 * n ^ 2) * (s + 1) ^ 5) / (‖(1 - sc) ^ 3 * sc‖ * (1 - s ^ 2) ^ 3) :=
          div_le_div₀ (by positivity) hnum hd1_pos hden
      _ = (8 * (s + 1) ^ 5 / (‖(1 - sc) ^ 3 * sc‖ * (1 - s ^ 2) ^ 3)) * s ^ (2 * n ^ 2) := by ring
  have hp2 : ‖sc ^ (2 * k + 2) - sc ^ (4 * n + 1)‖ /
      (‖sc‖ ^ 3 * ‖1 + sc ^ (2 * n + 1)‖ ^ 3) * ‖guilleraTau n k sc‖ ≤
      2 / (s ^ 3 * (1 - s) ^ 3) * 34 := by
    have hden : s ^ 3 * (1 - s) ^ 3 ≤ ‖sc‖ ^ 3 * ‖1 + sc ^ (2 * n + 1)‖ ^ 3 := by
      rw [hsc_norm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_pos.mpr hs1).le h1p2n1 3) (by positivity)
    exact mul_le_mul
      (div_le_div₀ zero_le_two hsub2 hd2_pos hden)
      (norm_guilleraTau_le hs0 hs1 n hk) (norm_nonneg _) (by positivity)
  calc
    8 * ‖sc‖ ^ (2 * n ^ 2 + 1) * ‖sc + 1‖ ^ 5 /
        (‖1 - sc‖ ^ 3 * ‖sc‖ * ‖1 + sc ^ (2 * n)‖ ^ 3) *
        ‖guilleraNPoch n sc‖ * ‖guilleraKPoch n k sc‖ *
        (‖sc ^ (2 * k + 2) - sc ^ (4 * n + 1)‖ / (‖sc‖ ^ 3 * ‖1 + sc ^ (2 * n + 1)‖ ^ 3) *
          ‖guilleraTau n k sc‖)
      ≤ ((8 * (s + 1) ^ 5 / (‖(1 - sc) ^ 3 * sc‖ * (1 - s ^ 2) ^ 3)) * s ^ (2 * n ^ 2)) *
          CN * (AK * B ^ n) * (2 / (s ^ 3 * (1 - s) ^ 3) * 34) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul hp1 (hCN n) (norm_nonneg _) (by positivity))
            (hAK n hk) (norm_nonneg _) (by positivity))
          hp2 (by positivity) (by positivity)
    _ = C * B ^ n * s ^ (2 * n ^ 2) := by dsimp only [C]; ring

private lemma eventually_pow_mul_rpow_sq_le {s B : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hB : 1 ≤ B) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → B ^ n * s ^ (2 * n ^ 2) ≤ (1 / 2 : ℝ) ^ n := by
  have hs2_nonneg : 0 ≤ s ^ 2 := by positivity
  have hs2_lt : s ^ 2 < 1 := by nlinarith
  have htend : Tendsto (fun n : ℕ ↦ B * (s ^ 2) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := B)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hs2_nonneg hs2_lt)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hle_half : B * (s ^ 2) ^ n ≤ 1 / 2 := by
    have hd := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd.le
  have hexp : s ^ (2 * n ^ 2) = ((s ^ 2) ^ n) ^ n := by
    rw [← pow_mul, ← pow_mul]
    congr 1; ring
  rw [hexp, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hle_half n

/-- Summability of the Gaussian-damped sequence `B ^ n * s ^ (2 * n ^ 2)` for `0 < s < 1` and
`1 ≤ B`. -/
theorem summable_pow_mul_rpow_sq {s B : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hB : 1 ≤ B) :
    Summable (fun n : ℕ ↦ B ^ n * s ^ (2 * n ^ 2)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_pow_mul_rpow_sq_le hs0 hs1 hB
  rw [← summable_nat_add_iff N₀]
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + N₀)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective N₀)
  exact hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)

/-- Asymptotic vanishing `guilleraF n k (s : ℂ) → 0` as `n → ∞` for `s ∈ (0, 1)` and
`0 ≤ k.re`. -/
theorem tendsto_guilleraF_atTop {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℂ} (hk : 0 ≤ k.re) :
    Tendsto (fun n : ℕ ↦ guilleraF n k (s : ℂ)) atTop (nhds 0) := by
  obtain ⟨C, B, _, hB, hbound⟩ := norm_guilleraF_le hs0 hs1
  have hsum : Summable (fun n : ℕ ↦ C * (B ^ n * s ^ (2 * n ^ 2))) :=
    (summable_pow_mul_rpow_sq hs0 hs1 hB).mul_left C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum.tendsto_atTop_zero
  calc ‖guilleraF n k (s : ℂ)‖ ≤ C * B ^ n * s ^ (2 * n ^ 2) := hbound n hk
    _ = C * (B ^ n * s ^ (2 * n ^ 2)) := by ring

/-- Boundary row sum vanishing `∑ k ∈ Finset.range N, guilleraF N (k : ℂ) (s : ℂ) → 0` as
`N → ∞` for `s ∈ (0, 1)`. -/
theorem tendsto_sum_guilleraF_atTop {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, guilleraF N (k : ℂ) (s : ℂ)) atTop (nhds 0) := by
  obtain ⟨C, B, _, hB, hbound⟩ := norm_guilleraF_le hs0 hs1
  obtain ⟨N₀, hN₀⟩ := eventually_pow_mul_rpow_sq_le hs0 hs1 hB
  have hbase : Tendsto (fun N : ℕ ↦ C * ((N : ℝ) ^ 1 / (2 : ℝ) ^ N)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero_norm' ?_ hbase
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc ‖∑ k ∈ Finset.range N, guilleraF N (k : ℂ) (s : ℂ)‖
      ≤ ∑ _k ∈ Finset.range N, (C * B ^ N * s ^ (2 * N ^ 2)) :=
        norm_sum_le_of_le _ fun k _ ↦ hbound N (show (0 : ℝ) ≤ ((k : ℂ)).re by simp)
    _ = C * (N : ℝ) * (B ^ N * s ^ (2 * N ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ C * (N : ℝ) * (1 / 2 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_left (hN₀ N hN) (by positivity)
    _ = C * ((N : ℝ) ^ 1 / (2 : ℝ) ^ N) := by
        rw [pow_one, one_div, inv_pow, div_eq_mul_inv]; ring

private lemma differentiable_cpow_shift {s : ℝ} (hs0 : 0 < s) (c : ℂ) :
    Differentiable ℂ (fun k : ℂ ↦ (s : ℂ) ^ (2 * k + c)) :=
  (((differentiable_const (2 : ℂ)).mul differentiable_id).add
    (differentiable_const c)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hs0.ne'))

private lemma differentiable_guilleraTau {s : ℝ} (hs0 : 0 < s) (n : ℕ) :
    Differentiable ℂ (fun k : ℂ ↦ guilleraTau n k (s : ℂ)) := by
  have ht := differentiable_cpow_shift hs0
  have heq : (fun k : ℂ ↦ guilleraTau n k (s : ℂ)) = fun k : ℂ ↦
      (-3 * (s : ℂ) ^ (2 * k + ((4 * n + 1 : ℕ) : ℂ)) -
        3 * (s : ℂ) ^ (2 * k + ((6 * n + 2 : ℕ) : ℂ)) +
        (s : ℂ) ^ (2 * k + ((8 * n + 1 : ℕ) : ℂ)) -
        2 * (s : ℂ) ^ (2 * k + ((8 * n + 3 : ℕ) : ℂ)) +
        3 * (s : ℂ) ^ (2 * k + ((10 * n + 2 : ℕ) : ℂ)) +
        3 * (s : ℂ) ^ (2 * k + ((12 * n + 3 : ℕ) : ℂ)) +
        (s : ℂ) ^ (2 * k + ((14 * n + 4 : ℕ) : ℂ))) +
      (3 * (s : ℂ) ^ (2 * n + 1) + 3 * (s : ℂ) ^ (4 * n + 2) -
        2 * (s : ℂ) ^ (6 * n + 1) + (s : ℂ) ^ (6 * n + 3) -
        3 * (s : ℂ) ^ (8 * n + 2) - 3 * (s : ℂ) ^ (10 * n + 3) + 1) := by
    ext k; rw [guilleraTau_def]; ring
  rw [heq]
  exact ((((((((differentiable_const (-3 : ℂ)).mul (ht _)).sub
    ((differentiable_const (3 : ℂ)).mul (ht _))).add (ht _)).sub
    ((differentiable_const (2 : ℂ)).mul (ht _))).add
    ((differentiable_const (3 : ℂ)).mul (ht _))).add
    ((differentiable_const (3 : ℂ)).mul (ht _))).add (ht _)).add (differentiable_const _)

private lemma differentiableOn_guilleraG {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (n : ℕ) :
    DifferentiableOn ℂ (fun k : ℂ ↦ guilleraG n k (s : ℂ)) {k : ℂ | 0 ≤ k.re} := by
  let sc : ℂ := (s : ℂ)
  have hsc_ne : sc ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hsc_norm : ‖sc‖ = s := Complex.norm_of_nonneg hs0.le
  have hsc0 : 0 < ‖sc‖ := by rwa [hsc_norm]
  have hsc1 : ‖sc‖ < 1 := by rwa [hsc_norm]
  have hsc2 : ‖sc ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hsc1
  have hw_diff : Differentiable ℂ (fun k : ℂ ↦ sc ^ (2 * k)) :=
    ((differentiable_const (2 : ℂ)).mul differentiable_id).const_cpow (Or.inl hsc_ne)
  have hp_inf : Differentiable ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf z (sc ^ 2)) :=
    TauCeti.differentiable_qPochhammerInf_left hsc2
  have hd2_ne : TauCeti.qPochhammerInf (sc ^ (3 - 4 * (n : ℤ))) (sc ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hsc2 fun j h ↦ ?_
    have hp : (sc ^ 2) ^ j = sc ^ (2 * (j : ℤ)) := by
      rw [← pow_mul, ← zpow_natCast, Nat.cast_mul]; rfl
    rw [hp, ← zpow_add₀ hsc_ne] at h
    exact guillera_odd_zpow_ne_one hsc0 hsc1 (1 - 2 * (n : ℤ) + (j : ℤ))
      (by convert h using 2; ring)
  have hd3_ne : TauCeti.qPochhammerInf (sc ^ (2 + 2 * n)) (sc ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hsc2 ?_
    rw [norm_pow]; exact pow_lt_one₀ hsc0.le hsc1 (by omega)
  let K : ℂ → ℂ := fun k ↦
    (TauCeti.qPochhammerInf sc (sc ^ 2) ^ 3 *
      TauCeti.qPochhammerInf (sc ^ (3 - 4 * (n : ℤ)) * sc ^ (2 * k)) (sc ^ 2) *
      TauCeti.qPochhammerInf (sc ^ (2 + 2 * n) * sc ^ (2 * k)) (sc ^ 2) ^ 2) /
    (TauCeti.qPochhammerInf (sc * sc ^ (2 * k)) (sc ^ 2) ^ 3 *
      TauCeti.qPochhammerInf (sc ^ (3 - 4 * (n : ℤ))) (sc ^ 2) *
      TauCeti.qPochhammerInf (sc ^ (2 + 2 * n)) (sc ^ 2) ^ 2)
  have hK_diff : DifferentiableOn ℂ K {k : ℂ | 0 ≤ k.re} := by
    refine DifferentiableOn.div ?_ ?_ ?_
    · refine (((differentiable_const _).mul
          (hp_inf.comp ((differentiable_const _).mul hw_diff))).mul
        ((hp_inf.comp ((differentiable_const _).mul hw_diff)).pow 2)).differentiableOn
    · refine ((((hp_inf.comp ((differentiable_const _).mul hw_diff)).pow 3).mul
          (differentiable_const _)).mul (differentiable_const _)).differentiableOn
    · intro k hk
      have h1 : TauCeti.qPochhammerInf (sc * sc ^ (2 * k)) (sc ^ 2) ≠ 0 := by
        refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hsc2 ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_right hsc0.le (norm_sc_cpow_two_mul_le_one hs0 hs1 hk)).trans_lt
          hsc1
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h1) hd2_ne) (pow_ne_zero 2 hd3_ne)
  let G' : ℂ → ℂ := fun k ↦
    8 * sc ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ)) * (sc + 1) ^ 5 /
        ((1 - sc) ^ 3 * sc * (1 + sc ^ (2 * n)) ^ 3) *
      guilleraNPoch n sc * K k *
      (sc ^ (1 - 2 * k) * (sc ^ (2 * k + 2) - sc ^ (4 * n + 1)) /
        (sc ^ 3 * (1 + sc ^ (2 * n + 1)) ^ 3) * guilleraTau n k sc)
  have hG'_diff : DifferentiableOn ℂ G' {k : ℂ | 0 ≤ k.re} := by
    have hd_a : Differentiable ℂ (fun k : ℂ ↦ sc ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ))) :=
      (((differentiable_const (2 : ℂ)).mul differentiable_id).add
        (differentiable_const _)).const_cpow (Or.inl hsc_ne)
    have hd_b : Differentiable ℂ (fun k : ℂ ↦ sc ^ (1 - 2 * k)) :=
      ((differentiable_const (1 : ℂ)).sub
        ((differentiable_const (2 : ℂ)).mul differentiable_id)).const_cpow (Or.inl hsc_ne)
    have hd_c : Differentiable ℂ (fun k : ℂ ↦ sc ^ (2 * k + 2)) :=
      (((differentiable_const (2 : ℂ)).mul differentiable_id).add
        (differentiable_const (2 : ℂ))).const_cpow (Or.inl hsc_ne)
    have hd_tau : Differentiable ℂ (fun k : ℂ ↦ guilleraTau n k sc) :=
      differentiable_guilleraTau hs0 n
    have hp1 : DifferentiableOn ℂ
        (fun k : ℂ ↦ 8 * sc ^ (2 * k + ((2 * n ^ 2 : ℕ) : ℂ)) * (sc + 1) ^ 5 /
          ((1 - sc) ^ 3 * sc * (1 + sc ^ (2 * n)) ^ 3) * guilleraNPoch n sc * K k)
        {k : ℂ | 0 ≤ k.re} :=
      (((((differentiable_const _).mul hd_a).mul (differentiable_const _)).div_const _).mul
        (differentiable_const _)).differentiableOn.mul hK_diff
    have hp2 : Differentiable ℂ
        (fun k : ℂ ↦ sc ^ (1 - 2 * k) * (sc ^ (2 * k + 2) - sc ^ (4 * n + 1)) /
          (sc ^ 3 * (1 + sc ^ (2 * n + 1)) ^ 3) * guilleraTau n k sc) :=
      ((hd_b.mul (hd_c.sub (differentiable_const _))).div_const _).mul hd_tau
    exact hp1.mul hp2.differentiableOn
  refine hG'_diff.congr fun k hk ↦ ?_
  have h1 : TauCeti.qPochhammerInf (sc * sc ^ (2 * k)) (sc ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hsc2 ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right hsc0.le (norm_sc_cpow_two_mul_le_one hs0 hs1 hk)).trans_lt hsc1
  have h4 : TauCeti.qPochhammerInf (sc ^ (2 + 2 * n) * sc ^ (2 * k)) (sc ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hsc2 ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg hsc0.le _)
      (norm_sc_cpow_two_mul_le_one hs0 hs1 hk)).trans_lt (pow_lt_one₀ hsc0.le hsc1 (by omega))
  have hK_eq : K k = guilleraKPoch n k sc := by
    dsimp only [K]; rw [guilleraKPoch_def]; field_simp [h1, hd2_ne, hd3_ne, h4]
  dsimp only [G']
  rw [hK_eq, guilleraG_def]

private lemma guilleraG_succ_one_half {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (n : ℕ) :
    guilleraG (n + 1) (1 / 2) (s : ℂ) = 0 := by
  let sc : ℂ := (s : ℂ)
  have hsc_ne : sc ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hsc_norm : ‖sc‖ = s := Complex.norm_of_nonneg hs0.le
  have hsc2 : ‖sc ^ 2‖ < 1 := by rw [norm_pow, hsc_norm]; nlinarith
  have hpow : sc ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) * sc ^ (2 * (1 / 2 : ℂ)) =
      (sc ^ 2) ^ (-2 * (n : ℤ)) := by
    rw [show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, Complex.cpow_one, mul_comm,
      ← zpow_one_add₀ hsc_ne, ← zpow_natCast sc 2, ← zpow_mul]
    congr 1; push_cast; ring
  have hinf0 : TauCeti.qPochhammerInf
      (sc ^ (3 - 4 * ((n + 1 : ℕ) : ℤ)) * sc ^ (2 * (1 / 2 : ℂ))) (sc ^ 2) = 0 := by
    rw [hpow, TauCeti.qPochhammerInf_eq_qPochhammer_mul hsc2 _ (2 * n)]
    have hexp1 : (sc ^ 2) ^ (-2 * (n : ℤ)) * (sc ^ 2) ^ (2 * n) = 1 := by
      rw [← zpow_natCast (sc ^ 2) (2 * n), ← zpow_add₀ (pow_ne_zero 2 hsc_ne),
        show -2 * (n : ℤ) + ((2 * n : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero]
    rw [hexp1, TauCeti.qPochhammerInf_one_left, mul_zero]
  have hK0 : guilleraKPoch (n + 1) (1 / 2) sc = 0 := by
    rw [guilleraKPoch_def, hinf0]; simp
  rw [guilleraG_def, hK0]; simp

/-- Carlson right-half-plane evaluation `HasSum (fun n ↦ guilleraG n 0 s) (guilleraG 0 (1 / 2) s)`
for real `s ∈ (0, 1)`. -/
theorem hasSum_guilleraG_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasSum (fun n : ℕ ↦ guilleraG n 0 (s : ℂ)) (guilleraG 0 (1 / 2) (s : ℂ)) := by
  have hsc_norm : ‖(s : ℂ)‖ = s := Complex.norm_of_nonneg hs0.le
  have hsc0 : 0 < ‖(s : ℂ)‖ := by rwa [hsc_norm]
  have hsc1 : ‖(s : ℂ)‖ < 1 := by rwa [hsc_norm]
  obtain ⟨C, B, _, hB, hbound⟩ := norm_guilleraG_le hs0 hs1
  let M : ℕ → ℝ := fun n ↦ C * (B ^ n * s ^ (2 * n ^ 2))
  have hM : Summable M := (summable_pow_mul_rpow_sq hs0 hs1 hB).mul_left C
  refine hasSum_G_zero_eq_G_zero_one_half_of_wz
    (F := fun n k ↦ guilleraF n k (s : ℂ)) (G := fun n k ↦ guilleraG n k (s : ℂ))
    (fun n _ hk ↦ guillera_wz_eq hsc0 hsc1 n (norm_sc_cpow_two_mul_le_one hs0 hs1 hk))
    (fun _ ↦ guilleraF_zero_left _ _)
    (fun hk ↦ tendsto_guilleraF_atTop hs0 hs1 hk)
    hM
    (fun n _ hk ↦ (hbound n hk).trans_eq (by dsimp only [M]; ring))
    (fun n ↦ (differentiableOn_guilleraG hs0 hs1 n).mono fun (_ : ℂ) (hk : 0 < _) ↦ le_of_lt hk)
    (fun n ↦ (differentiableOn_guilleraG hs0 hs1 n).continuousOn)
    (guilleraG_succ_one_half hs0 hs1)

private lemma hasSum_diag_of_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {F G : ℕ → ℕ → ℂ} {gHalf : ℂ}
    (hWZ : IsWZPair F G)
    (hG0 : HasSum (fun n : ℕ ↦ G n 0) gHalf)
    (hFinf : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, F N k) atTop (nhds 0))
    {CF BF CG BG : ℝ} (hBF : 1 ≤ BF) (hBG : 1 ≤ BG)
    (hboundF : ∀ n k : ℕ, ‖F n k‖ ≤ CF * BF ^ n * s ^ (2 * n ^ 2))
    (hboundG : ∀ n k : ℕ, ‖G n k‖ ≤ CG * BG ^ n * s ^ (2 * n ^ 2)) :
    HasSum (fun n : ℕ ↦ F (n + 1) n + G n n) gHalf := by
  have hsumF : Summable (fun n : ℕ ↦ CF * (BF ^ (n + 1) * s ^ (2 * (n + 1) ^ 2))) :=
    ((summable_pow_mul_rpow_sq hs0 hs1 hBF).comp_injective (add_left_injective 1)).mul_left CF
  have hsumG : Summable (fun n : ℕ ↦ CG * (BG ^ n * s ^ (2 * n ^ 2))) :=
    (summable_pow_mul_rpow_sq hs0 hs1 hBG).mul_left CG
  have hH_sum : Summable (fun n : ℕ ↦ wzCompanionH F G n 0) := by
    refine (hsumF.add hsumG).of_norm_bounded fun n ↦ ?_
    rw [wzCompanionH_def, add_zero]
    have h1 := hboundF (n + 1) n
    have h2 := hboundG n n
    calc ‖F (n + 1) n + G n n‖
        ≤ ‖F (n + 1) n‖ + ‖G n n‖ := norm_add_le _ _
      _ ≤ CF * (BF ^ (n + 1) * s ^ (2 * (n + 1) ^ 2)) + CG * (BG ^ n * s ^ (2 * n ^ 2)) :=
          add_le_add (h1.trans_eq (by ring)) (h2.trans_eq (by ring))
  have hres := hasSum_wzCompanionH_of_hasSum_G hWZ hG0 hH_sum hFinf
  refine hres.congr_fun fun n ↦ ?_
  rw [wzCompanionH_def, add_zero]

/-- Diagonal companion series evaluation
`HasSum (fun n ↦ guilleraH n 0 s) (guilleraG 0 (1 / 2) s)` for real `s ∈ (0, 1)`. -/
theorem hasSum_guilleraH_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasSum (fun n : ℕ ↦ guilleraH n 0 (s : ℂ)) (guilleraG 0 (1 / 2) (s : ℂ)) := by
  have hsc_norm : ‖(s : ℂ)‖ = s := Complex.norm_of_nonneg hs0.le
  have hsc0 : 0 < ‖(s : ℂ)‖ := by rwa [hsc_norm]
  have hsc1 : ‖(s : ℂ)‖ < 1 := by rwa [hsc_norm]
  obtain ⟨CF, BF, _, hBF, hboundF⟩ := norm_guilleraF_le hs0 hs1
  obtain ⟨CG, BG, _, hBG, hboundG⟩ := norm_guilleraG_le hs0 hs1
  have hG0' : HasSum (fun n : ℕ ↦ guilleraG n ((0 : ℕ) : ℂ) (s : ℂ))
      (guilleraG 0 (1 / 2) (s : ℂ)) := by
    simpa only [Nat.cast_zero] using hasSum_guilleraG_zero hs0 hs1
  have hdiag := hasSum_diag_of_bounds hs0 hs1
    (isWZPair_guillera hsc0 hsc1)
    hG0'
    (tendsto_sum_guilleraF_atTop hs0 hs1)
    hBF hBG
    (fun n k ↦ hboundF n (show (0 : ℝ) ≤ ((k : ℂ)).re by simp))
    (fun n k ↦ hboundG n (show (0 : ℝ) ≤ ((k : ℂ)).re by simp))
  refine hdiag.congr_fun fun n ↦ ?_
  rw [guilleraH_def, add_zero]

end GuilleraCarlson

end Papers.arxiv_2509_05897
