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

public import Papers.arxiv_2509_05897.RamanujanCarlson

/-!
# Ramanujan's $q$-Analogues of $\pi$-Formulas (Section 3, Theorems 1 and 2)

Complete proofs of Theorems 1 and 2 (`\label{qnegquarttheorem}` and `\label{q64theorem}`,
Section 3, lines 708--897) of John M. Campbell's paper
*$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera* (`arXiv:2509.05897`):

1. **Diagonal companion reduction (`ramanujan64Term_eq_H_zero`)**:
   exact term-by-term algebraic reduction relating the series summand `ramanujan64Term n (q : ℂ)`
   of Theorem 2 to the WZ diagonal companion `ramanujanH n 0 ((q ^ 2 : ℝ) : ℂ)` on `(0, 1)`.
2. **Compact-annulus Weierstrass bounds and punctured-disk holomorphy**:
   uniform Gaussian-damped bounds on `{q : ℂ | r ≤ ‖q‖ ∧ ‖q‖ ≤ R}` for `0 < r ≤ R < 1` and
   holomorphy of both infinite series across `{q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}`.
3. **Main $q$-Ramanujan identities (`theorem_qnegquarttheorem`, `theorem_q64theorem`)**:
   analytic continuation from `(0, 1)` to all `q : ℂ` with `0 < ‖q‖ < 1` via
   `eqOn_puncturedUnitDisk_of_eqOn_Ioo`.

## Main declarations

* `Papers.arxiv_2509_05897.ramanujan64Term_eq_H_zero`: exact identity between
  `ramanujan64Term n (q : ℂ)` and `ramanujanH n 0 ((q ^ 2 : ℝ) : ℂ)` for `q ∈ (0, 1)`.
* `Papers.arxiv_2509_05897.theorem_qnegquarttheorem`: Theorem 1 on
  `{q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}`.
* `Papers.arxiv_2509_05897.theorem_q64theorem`: Theorem 2 on
  `{q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}`.

## Source correspondence

* Section 3 (`\label{qnegquarttheorem}`, lines 708--846): `theorem_qnegquarttheorem`.
* Section 3 (`\label{q64theorem}`, lines 858--897): `ramanujan64Term_eq_H_zero`,
  `theorem_q64theorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Metric Set Topology

/-! ### Diagonal Companion Reduction, Annulus Bounds, and Main Theorems -/

section RamanujanMainTheorems

private lemma ramanujanBaseCoeff_succ_step {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ)
    (hk : 1 ≤ k) :
    let qc : ℂ := (q : ℂ)
    let sc : ℂ := ((q ^ 2 : ℝ) : ℂ)
    let X : ℂ := qc ^ k
    ramanujanBaseCoeff (k + 1) sc * (1 - sc ^ (k + 1)) ^ 2 =
      (-qc ^ 3 * X ^ 6 * (1 - qc⁻¹ * X ^ 4) * (1 - qc * X ^ 4) * (1 - qc * X ^ 2) /
        ((1 + X ^ 2) ^ 2 * (1 + qc * X ^ 2) ^ 2 * (1 - qc ^ 2 * X ^ 2))) *
      ramanujanBaseCoeff k sc := by
  intro qc sc X
  have hqc_ne : qc ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqc_norm : ‖qc‖ = q := Complex.norm_of_nonneg hq0.le
  have hqc1 : ‖qc‖ < 1 := by rwa [hqc_norm]
  have hu : sc ^ (1 / 2 : ℂ) = qc := by
    dsimp only [sc, qc]
    rw [Complex.ofReal_pow, sq_cpow_one_half_of_re_pos (by simpa using hq0)]
  have hsc_eq : sc = qc ^ 2 := by dsimp only [sc, qc]; rw [Complex.ofReal_pow]
  have hX2 : sc ^ k = X ^ 2 := by dsimp only [X]; rw [hsc_eq, ← pow_mul, mul_comm, pow_mul]
  have hX4 : (sc ^ 2) ^ k = X ^ 4 := by
    rw [← pow_mul, mul_comm 2 k, pow_mul, hX2]; ring
  have h1q : 1 - qc ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hqc1; exact lt_irrefl 1 hqc1
  have h1pX2 : 1 + X ^ 2 ≠ 0 := fun h ↦ by
    have heq : X ^ 2 = -1 := by linear_combination h
    have hlt : ‖X ^ 2‖ < 1 := by
      dsimp only [X]; rw [← pow_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
    rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1puX2 : 1 + qc * X ^ 2 ≠ 0 := fun h ↦ by
    have heq : qc * X ^ 2 = -1 := by linear_combination h
    have hlt : ‖qc * X ^ 2‖ < 1 := by
      dsimp only [X]; rw [← pow_mul, ← pow_succ', norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
    rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1u2X2 : 1 - qc ^ 2 * X ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt : ‖qc ^ 2 * X ^ 2‖ < 1 := by
      dsimp only [X]; rw [← pow_mul, ← pow_add, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hp4 : TauCeti.qPochhammer (-1) sc k ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ hj
    cases j with
    | zero => simp at hj; norm_num at hj
    | succ j =>
      have hlt : ‖(-1 : ℂ) * sc ^ (j + 1)‖ < 1 := by
        rw [hsc_eq, norm_mul, norm_neg, norm_one, one_mul, ← pow_mul, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hp5 : TauCeti.qPochhammer (-qc) sc k ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ hj
    have hlt : ‖(-qc) * sc ^ j‖ < 1 := by
      rw [hsc_eq, neg_mul, norm_neg, ← pow_mul, ← pow_succ', norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
    rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hp6 : TauCeti.qPochhammer sc sc k ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ hj
    have hlt : ‖sc * sc ^ j‖ < 1 := by
      rw [hsc_eq, ← pow_succ', ← pow_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
    rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
  rw [ramanujanBaseCoeff_def (k + 1) sc, ramanujanBaseCoeff_def k sc]
  dsimp only
  rw [hu, pow_succ (-1 : ℂ) k,
    TauCeti.qPochhammer_succ qc⁻¹ (sc ^ 2) k,
    TauCeti.qPochhammer_succ qc (sc ^ 2) k,
    TauCeti.qPochhammer_succ qc sc k,
    TauCeti.qPochhammer_succ (-1) sc k,
    TauCeti.qPochhammer_succ (-qc) sc k,
    TauCeti.qPochhammer_succ sc sc k]
  have hexp : qc ^ (3 * ((k + 1 : ℕ) : ℤ) ^ 2 - 2) =
      qc ^ (3 * (k : ℤ) ^ 2 - 2) * (qc ^ 3 * X ^ 6) := by
    dsimp only [X]
    rw [← zpow_natCast qc 3, ← zpow_natCast (qc ^ k) 6, ← zpow_natCast qc k,
      ← zpow_mul, ← zpow_add₀ hqc_ne, ← zpow_add₀ hqc_ne]
    congr 1; push_cast; ring
  have hsk1 : sc ^ (k + 1) = qc ^ 2 * X ^ 2 := by rw [pow_succ', hX2, hsc_eq]
  have hssk : sc * sc ^ k = qc ^ 2 * X ^ 2 := by rw [hX2, hsc_eq]
  have hm1 : 1 - (-1 : ℂ) * X ^ 2 = 1 + X ^ 2 := by ring
  have hmq : 1 - (-qc) * X ^ 2 = 1 + qc * X ^ 2 := by ring
  rw [hexp, hsk1, hssk, hX4, hX2, hm1, hmq]
  generalize TauCeti.qPochhammer qc⁻¹ (sc ^ 2) k = p1,
    TauCeti.qPochhammer qc (sc ^ 2) k = p2,
    TauCeti.qPochhammer qc sc k = p3,
    TauCeti.qPochhammer (-1) sc k = p4,
    TauCeti.qPochhammer (-qc) sc k = p5,
    TauCeti.qPochhammer sc sc k = p6 at hp4 hp5 hp6 ⊢
  field_simp [h1q, h1pX2, h1puX2, h1u2X2, hp4, hp5, hp6]

private lemma ramanujan64_rational_succ (u X : ℂ) (hu : u ≠ 0) (hX : X ≠ 0)
    (h1pu : 1 + u ≠ 0) (hup1 : u + 1 ≠ 0) (h1pX2 : 1 + X ^ 2 ≠ 0) :
    (X ^ 2 / u ^ 3) * ((1 - u) ^ 2 / (4 * (1 + u) ^ 3)) * (4 / (1 + X ^ 2) ^ 2) *
      ((1 + u) / (1 + u * X ^ 2)) *
      (((1 - X ^ 2 / u) *
        (3 * u ^ 3 * X ^ 10 + 3 * u ^ 2 * X ^ 8 - u ^ 3 * X ^ 6 + 2 * u * X ^ 6 -
          3 * u ^ 2 * X ^ 4 - 3 * u * X ^ 2 - 1)) / (1 + u * X ^ 2) ^ 2) =
    (-(u - 1) ^ 2 / (u ^ 3 * (u + 1) ^ 2)) *
      ((-u ^ 3 * X ^ 6 * (1 - u * X ^ 2) / ((1 + X ^ 2) ^ 2 * (1 + u * X ^ 2) ^ 2)) * X ^ 2 *
        (X ^ 4 * (1 - u * X ^ 2) * (u - X ^ 2) / u) * (1 / (1 - u ^ 2 * X ^ 4)) +
      ((X ^ 4 - u * X ^ 2) / (1 + X ^ 2) ^ 2) *
        ((u ^ 3 * X ^ 10 + u ^ 2 * X ^ 8 + 2 * u * X ^ 6 - u ^ 2 * X ^ 4 - 2 * u * X ^ 2 - 1) /
          (u * (1 + u * X ^ 2) ^ 2))) := by
  have h1u2X4' : 1 - u ^ 2 * X ^ 4 = (1 - u * X ^ 2) * (1 + u * X ^ 2) := by ring
  rw [h1u2X4']
  field_simp [hu, hX, h1pu, hup1, h1pX2]
  ring

/-- Exact term-by-term identity between `ramanujan64Term n (q : ℂ)` and the diagonal WZ companion
`ramanujanH n 0 ((q ^ 2 : ℝ) : ℂ)` for `q ∈ (0, 1)`. -/
theorem ramanujan64Term_eq_H_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ramanujan64Term n (q : ℂ) =
      (-((q : ℂ) - 1) ^ 2 / ((q : ℂ) ^ 3 * ((q : ℂ) + 1) ^ 2)) *
        ramanujanH n 0 ((q ^ 2 : ℝ) : ℂ) := by
  let qc : ℂ := (q : ℂ)
  let sc : ℂ := ((q ^ 2 : ℝ) : ℂ)
  have hqc_ne : qc ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqc_norm : ‖qc‖ = q := Complex.norm_of_nonneg hq0.le
  have hqc1 : ‖qc‖ < 1 := by rwa [hqc_norm]
  have hs0 : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hs1 : q ^ 2 < 1 := by nlinarith
  have hsc_norm : ‖sc‖ = q ^ 2 := Complex.norm_of_nonneg hs0.le
  have hsc0 : 0 < ‖sc‖ := by rwa [hsc_norm]
  have hsc1 : ‖sc‖ < 1 := by rwa [hsc_norm]
  have hu : sc ^ (1 / 2 : ℂ) = qc := by
    dsimp only [sc, qc]
    rw [Complex.ofReal_pow, sq_cpow_one_half_of_re_pos (by simpa using hq0)]
  have hsc_eq : sc = qc ^ 2 := by dsimp only [sc, qc]; rw [Complex.ofReal_pow]
  have h1q : 1 - qc ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hqc1; exact lt_irrefl 1 hqc1
  have h1pq : 1 + qc ≠ 0 := fun h ↦ by
    have heq : qc = -1 := by linear_combination h
    rw [heq, norm_neg, norm_one] at hqc1; exact lt_irrefl 1 hqc1
  have hqcp1 : qc + 1 ≠ 0 := by rw [add_comm]; exact h1pq
  cases n with
  | zero =>
    have hK1 : ramanujanKRatio 1 1 sc = 1 := ramanujanKRatio_one_right hsc0 hsc1 1
    have hG0 := ramanujanNegQuartTerm_eq_G_zero hq0 hq1 0
    have hG0_val : ramanujanG 0 0 sc = -((qc + 1) * (qc ^ 2 + qc + 1) / qc ^ 3) := by
      have hterm0 : ramanujanNegQuartTerm 0 qc = (qc ^ 3 - 1) / qc ^ 3 := by
        rw [ramanujanNegQuartTerm_def, ramanujanNegQuartPoly_def]
        simp only [Nat.cast_zero, mul_zero, zero_sub, zero_add, pow_zero, pow_one,
          TauCeti.qPochhammer_zero]
        have hexp : qc ^ (3 * (-1 : ℤ) * 1) = (qc ^ 3)⁻¹ := by
          have he : (3 * (-1 : ℤ) * 1 : ℤ) = -((3 : ℕ) : ℤ) := by norm_num
          rw [he, zpow_neg, zpow_natCast]
        rw [hexp]; field_simp [hqc_ne]; ring
      change ramanujanNegQuartTerm 0 qc = (-(qc - 1) / (qc + 1)) * ramanujanG 0 0 sc at hG0
      rw [hterm0] at hG0
      have h1q_ne : qc - 1 ≠ 0 := fun h ↦ h1q (by linear_combination -h)
      field_simp [hqc_ne, hqcp1] at hG0 ⊢
      apply mul_left_cancel₀ h1q_ne
      linear_combination hG0
    have hF1 : ramanujanF 1 0 sc = 1 := by
      rw [ramanujanF_succ]
      dsimp only
      rw [ramanujanBaseCoeff_def]
      dsimp only
      simp only [mul_zero, zero_add, Complex.cpow_zero, TauCeti.qPochhammer_one, pow_one]
      rw [hu, hK1, hsc_eq]
      have hexp1 : qc ^ (3 * ((1 : ℕ) : ℤ) ^ 2 - 2) = qc := by
        have : (3 * ((1 : ℕ) : ℤ) ^ 2 - 2) = 1 := rfl
        rw [this, zpow_one]
      have hexp2 : qc ^ (3 - 4 * ((1 : ℕ) : ℤ)) = qc⁻¹ := by
        rw [← zpow_neg_one]; congr 1
      have h1q2 : 1 - qc ^ 2 ≠ 0 := by
        have hsq : 1 - qc ^ 2 = (1 - qc) * (1 + qc) := by ring
        rw [hsq]; exact mul_ne_zero h1q h1pq
      rw [hexp1, hexp2]
      field_simp [hqc_ne, h1q, h1pq, h1q2]
      ring
    change ramanujan64Term 0 qc = (-(qc - 1) ^ 2 / (qc ^ 3 * (qc + 1) ^ 2)) * ramanujanH 0 0 sc
    rw [ramanujan64Term_def, ramanujan64NumPoly_def, ramanujan64DenPoly_def, ramanujanH_def]
    simp only [Nat.cast_zero, mul_zero, zero_sub, zero_add, pow_zero, pow_one,
      TauCeti.qPochhammer_zero]
    rw [hF1, hG0_val]
    have hexp5 : qc ^ ((-1 : ℤ) * 5) = (qc ^ 5)⁻¹ := by
      have he : ((-1 : ℤ) * 5 : ℤ) = -((5 : ℕ) : ℤ) := by norm_num
      rw [he, zpow_neg, zpow_natCast]
    rw [hexp5, zpow_neg_one]
    field_simp [hqc_ne, hqcp1]
    ring
  | succ m =>
    let k : ℕ := m + 1
    let X : ℂ := qc ^ k
    have hX_ne : X ≠ 0 := pow_ne_zero _ hqc_ne
    have hX2 : X ^ 2 = sc ^ k := by dsimp only [X]; rw [hsc_eq, ← pow_mul, mul_comm, pow_mul]
    have h1X2 : 1 - X ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hlt : ‖X ^ 2‖ < 1 := by
        dsimp only [X]; rw [← pow_mul, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1pX2 : 1 + X ^ 2 ≠ 0 := fun h ↦ by
      have heq : X ^ 2 = -1 := by linear_combination h
      have hlt : ‖X ^ 2‖ < 1 := by
        dsimp only [X]; rw [← pow_mul, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1puX2 : 1 + qc * X ^ 2 ≠ 0 := fun h ↦ by
      have heq : qc * X ^ 2 = -1 := by linear_combination h
      have hlt : ‖qc * X ^ 2‖ < 1 := by
        dsimp only [X]; rw [← pow_mul, ← pow_succ', norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1u2X4 : 1 - qc ^ 2 * X ^ 4 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hlt : ‖qc ^ 2 * X ^ 4‖ < 1 := by
        dsimp only [X]; rw [← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1uX4 : 1 - qc * X ^ 4 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hlt : ‖qc * X ^ 4‖ < 1 := by
        dsimp only [X]; rw [← pow_mul, ← pow_succ', norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1uinvX4 : 1 - qc⁻¹ * X ^ 4 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hlt : ‖qc⁻¹ * X ^ 4‖ < 1 := by
        dsimp only [X]; rw [← pow_mul]
        have he : qc⁻¹ * qc ^ (k * 4) = qc ^ (4 * m + 3) := by
          have hk4 : k * 4 = (4 * m + 3) + 1 := by dsimp only [k]; omega
          rw [hk4, pow_succ']; field_simp [hqc_ne]
        rw [he, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hqX4 : qc - X ^ 4 ≠ 0 := fun h ↦ h1uinvX4 <| by
      rw [← sub_eq_zero.mp h, inv_mul_cancel₀ hqc_ne, sub_self]
    have h1u2X2 : 1 - qc ^ 2 * X ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hlt : ‖qc ^ 2 * X ^ 2‖ < 1 := by
        dsimp only [X]; rw [← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1uXm4 : 1 - qc * X ^ (-4 : ℤ) ≠ 0 := by
      have ha : qc * X ^ (-4 : ℤ) = qc ^ (2 * (-2 * (k : ℤ)) + 1) := by
        dsimp only [X]; rw [← zpow_natCast qc, ← zpow_mul, ← zpow_one_add₀ hqc_ne]
        congr 1; ring
      rw [ha]; exact sub_ne_zero.mpr (odd_zpow_ne_one_disk (by rwa [hqc_norm]) hqc1 _).symm
    have h1uinvXm4 : 1 - qc⁻¹ * X ^ (-4 : ℤ) ≠ 0 := by
      have ha : qc⁻¹ * X ^ (-4 : ℤ) = qc ^ (2 * (-2 * (k : ℤ) - 1) + 1) := by
        dsimp only [X]; rw [← zpow_neg_one, ← zpow_natCast qc, ← zpow_mul, ← zpow_add₀ hqc_ne]
        congr 1; ring
      rw [ha]; exact sub_ne_zero.mpr (odd_zpow_ne_one_disk (by rwa [hqc_norm]) hqc1 _).symm
    have h1uXm2 : 1 - qc * X ^ (-2 : ℤ) ≠ 0 := by
      have ha : qc * X ^ (-2 : ℤ) = qc ^ (2 * (-(k : ℤ)) + 1) := by
        dsimp only [X]; rw [← zpow_natCast qc, ← zpow_mul, ← zpow_one_add₀ hqc_ne]
        congr 1; ring
      rw [ha]; exact sub_ne_zero.mpr (odd_zpow_ne_one_disk (by rwa [hqc_norm]) hqc1 _).symm
    have hpoch_34k : TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) (qc ^ 2) k ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      have ha : qc ^ (3 - 4 * (k : ℤ)) * (qc ^ 2) ^ j =
          qc ^ (2 * (1 - 2 * (k : ℤ) + (j : ℤ)) + 1) := by
        rw [← pow_mul, ← zpow_natCast qc (2 * j), ← zpow_add₀ hqc_ne]
        congr 1; push_cast; ring
      rw [ha] at hj
      exact odd_zpow_ne_one_disk (by rwa [hqc_norm]) hqc1 _ hj
    have hpoch_2k2 : TauCeti.qPochhammer (qc ^ (2 * k + 2)) (qc ^ 2) k ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      have hlt : ‖qc ^ (2 * k + 2) * (qc ^ 2) ^ j‖ < 1 := by
        rw [← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hpoch_q : TauCeti.qPochhammer qc (qc ^ 2) k ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      have hlt : ‖qc * (qc ^ 2) ^ j‖ < 1 := by
        rw [← pow_mul, ← pow_succ', norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hpoch_q3 : TauCeti.qPochhammer (qc ^ 3) (qc ^ 2) k ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      have hlt : ‖qc ^ 3 * (qc ^ 2) ^ j‖ < 1 := by
        rw [← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hpoch_negq : TauCeti.qPochhammer (-qc) (qc ^ 2) k ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      have hlt : ‖(-qc) * (qc ^ 2) ^ j‖ < 1 := by
        rw [neg_mul, norm_neg, ← pow_mul, ← pow_succ', norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hpoch_neg1 : TauCeti.qPochhammer (-1) (qc ^ 2) k ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      cases j with
      | zero => simp at hj; norm_num at hj
      | succ j =>
        have hlt : ‖(-1 : ℂ) * (qc ^ 2) ^ (j + 1)‖ < 1 := by
          rw [norm_mul, norm_neg, norm_one, one_mul, ← pow_mul, norm_pow]
          exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
        rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hpoch_q2 : TauCeti.qPochhammer (qc ^ 2) (qc ^ 2) k ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      have hlt : ‖(qc ^ 2) * (qc ^ 2) ^ j‖ < 1 := by
        rw [← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hpoch_12m : TauCeti.qPochhammer (qc ^ (1 - 2 * (m : ℤ))) (qc ^ 2) m ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      have ha : qc ^ (1 - 2 * (m : ℤ)) * (qc ^ 2) ^ j =
          qc ^ (2 * (-(m : ℤ) + (j : ℤ)) + 1) := by
        rw [← pow_mul, ← zpow_natCast qc (2 * j), ← zpow_add₀ hqc_ne]
        congr 1; push_cast; ring
      rw [ha] at hj
      exact odd_zpow_ne_one_disk (by rwa [hqc_norm]) hqc1 _ hj
    have hpoch_12k : TauCeti.qPochhammer (qc ^ (1 - 2 * (k : ℤ))) (qc ^ 2) k ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      have ha : qc ^ (1 - 2 * (k : ℤ)) * (qc ^ 2) ^ j =
          qc ^ (2 * (-(k : ℤ) + (j : ℤ)) + 1) := by
        rw [← pow_mul, ← zpow_natCast qc (2 * j), ← zpow_add₀ hqc_ne]
        congr 1; push_cast; ring
      rw [ha] at hj
      exact odd_zpow_ne_one_disk (by rwa [hqc_norm]) hqc1 _ hj
    have hmid_G :
        TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ)) * sc ^ k) sc (2 * m + 1) /
            TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) sc (2 * m + 1) =
          TauCeti.qPochhammer qc (qc ^ 2) k /
            TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) (qc ^ 2) k := by
      have hlen1 : 2 * m + 1 = m + k := by dsimp only [k]; omega
      have hlen2 : 2 * m + 1 = k + m := by dsimp only [k]; omega
      have hnum_split :
          TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ)) * sc ^ k) sc (2 * m + 1) =
            TauCeti.qPochhammer (qc ^ (1 - 2 * (m : ℤ))) (qc ^ 2) m *
              TauCeti.qPochhammer qc (qc ^ 2) k := by
        rw [hlen1, hsc_eq, TauCeti.qPochhammer_add]
        have ha1 : qc ^ (3 - 4 * (k : ℤ)) * (qc ^ 2) ^ k = qc ^ (1 - 2 * (m : ℤ)) := by
          rw [← pow_mul, ← zpow_natCast qc (2 * k), ← zpow_add₀ hqc_ne]
          congr 1; dsimp only [k]; push_cast; ring
        have ha2 : qc ^ (1 - 2 * (m : ℤ)) * (qc ^ 2) ^ m = qc := by
          rw [← pow_mul, ← zpow_natCast qc (2 * m), ← zpow_add₀ hqc_ne,
            show 1 - 2 * (m : ℤ) + ↑(2 * m) = 1 by push_cast; ring, zpow_one]
        rw [ha1, ha2]
      have hden_split :
          TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) sc (2 * m + 1) =
            TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) (qc ^ 2) k *
              TauCeti.qPochhammer (qc ^ (1 - 2 * (m : ℤ))) (qc ^ 2) m := by
        rw [hlen2, hsc_eq, TauCeti.qPochhammer_add]
        have ha1 : qc ^ (3 - 4 * (k : ℤ)) * (qc ^ 2) ^ k = qc ^ (1 - 2 * (m : ℤ)) := by
          rw [← pow_mul, ← zpow_natCast qc (2 * k), ← zpow_add₀ hqc_ne]
          congr 1; dsimp only [k]; push_cast; ring
        rw [ha1]
      rw [hnum_split, hden_split]
      field_simp [hpoch_12m, hpoch_34k]
    have hpoch_34k1 :
        TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ))) (qc ^ 2) (k + 1) *
            (1 - qc * X ^ (-2 : ℤ)) =
          (1 - qc⁻¹ * X ^ (-4 : ℤ)) * (1 - qc * X ^ (-4 : ℤ)) *
            TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) (qc ^ 2) k := by
      have ha0 : qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ)) = qc⁻¹ * X ^ (-4 : ℤ) := by
        dsimp only [X]; rw [← zpow_neg_one, ← zpow_natCast qc k, ← zpow_mul, ← zpow_add₀ hqc_ne]
        congr 1; push_cast; ring
      have ha1 : qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ)) * qc ^ 2 = qc * X ^ (-4 : ℤ) := by
        dsimp only [X]; rw [← zpow_natCast qc 2, ← zpow_natCast qc k, ← zpow_mul,
          ← zpow_add₀ hqc_ne, ← zpow_one_add₀ hqc_ne]
        congr 1; push_cast; ring
      have ha2 : qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ)) * qc ^ 2 * qc ^ 2 =
          qc ^ (3 - 4 * (k : ℤ)) := by
        rw [← zpow_natCast qc 2, ← zpow_add₀ hqc_ne, ← zpow_add₀ hqc_ne]
        exact congrArg _ (by push_cast; ring)
      have ha3 : qc ^ (3 - 4 * (k : ℤ)) * (qc ^ 2) ^ m = qc * X ^ (-2 : ℤ) := by
        dsimp only [X]; rw [← pow_mul, ← zpow_natCast qc (2 * m), ← zpow_natCast qc k,
          ← zpow_mul, ← zpow_add₀ hqc_ne, ← zpow_one_add₀ hqc_ne]
        congr 1; dsimp only [k]; push_cast; ring
      change TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ))) (qc ^ 2) (m + 1 + 1) *
          (1 - qc * X ^ (-2 : ℤ)) =
        (1 - qc⁻¹ * X ^ (-4 : ℤ)) * (1 - qc * X ^ (-4 : ℤ)) *
          TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) (qc ^ 2) (m + 1)
      rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ_left,
        TauCeti.qPochhammer_succ, ha2, ha1, ha0, ha3]
      ring
    have hmid_F :
        TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ)) * sc ^ k) sc (2 * k + 1) /
            TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ))) sc (2 * k + 1) =
          (X ^ 4 * (1 - qc * X ^ 2) * (qc - X ^ 2) / qc) /
            ((1 - qc⁻¹ * X ^ 4) * (1 - qc * X ^ 4)) *
            (TauCeti.qPochhammer qc (qc ^ 2) k /
              TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) (qc ^ 2) k) := by
      have hlen : 2 * k + 1 = (k + 1) + k := by omega
      have hnum_split :
          TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ)) * sc ^ k) sc (2 * k + 1) =
            (1 - qc⁻¹ * X ^ (-2 : ℤ)) *
              TauCeti.qPochhammer (qc ^ (1 - 2 * (k : ℤ))) (qc ^ 2) k *
              TauCeti.qPochhammer qc (qc ^ 2) k := by
        rw [hlen, hsc_eq, TauCeti.qPochhammer_add]
        have ha1 : qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ)) * (qc ^ 2) ^ k =
            qc ^ (1 - 2 * ((k + 1 : ℕ) : ℤ)) := by
          rw [← pow_mul, ← zpow_natCast qc (2 * k), ← zpow_add₀ hqc_ne]
          congr 1; push_cast; ring
        have ha2 : qc ^ (1 - 2 * ((k + 1 : ℕ) : ℤ)) * (qc ^ 2) ^ (k + 1) = qc := by
          rw [← pow_mul, ← zpow_natCast qc (2 * (k + 1)), ← zpow_add₀ hqc_ne,
            show 1 - 2 * ((k + 1 : ℕ) : ℤ) + ↑(2 * (k + 1)) = 1 by push_cast; ring, zpow_one]
        have ha3 : qc ^ (1 - 2 * ((k + 1 : ℕ) : ℤ)) = qc⁻¹ * X ^ (-2 : ℤ) := by
          dsimp only [X]; rw [← zpow_neg_one, ← zpow_natCast qc k, ← zpow_mul, ← zpow_add₀ hqc_ne]
          congr 1; push_cast; ring
        have ha4 : qc ^ (1 - 2 * ((k + 1 : ℕ) : ℤ)) * qc ^ 2 = qc ^ (1 - 2 * (k : ℤ)) := by
          rw [← zpow_natCast qc 2, ← zpow_add₀ hqc_ne]
          exact congrArg _ (by push_cast; ring)
        rw [ha1, ha2, TauCeti.qPochhammer_succ_left, ha4, ha3]
      have hden_split :
          TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ))) sc (2 * k + 1) =
            TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ))) (qc ^ 2) (k + 1) *
              TauCeti.qPochhammer (qc ^ (1 - 2 * (k : ℤ))) (qc ^ 2) k := by
        rw [hlen, hsc_eq, TauCeti.qPochhammer_add]
        have ha1 : qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ)) * (qc ^ 2) ^ (k + 1) =
            qc ^ (1 - 2 * (k : ℤ)) := by
          rw [← pow_mul, ← zpow_natCast qc (2 * (k + 1)), ← zpow_add₀ hqc_ne]
          congr 1; push_cast; ring
        rw [ha1]
      have hpoch_34k1_ne :
          TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ))) (qc ^ 2) (k + 1) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpoch_34k1
        exact mul_ne_zero (mul_ne_zero h1uinvXm4 h1uXm4) hpoch_34k hpoch_34k1.symm
      rw [hnum_split, hden_split]
      have hcancel :
          (1 - qc⁻¹ * X ^ (-2 : ℤ)) *
              TauCeti.qPochhammer (qc ^ (1 - 2 * (k : ℤ))) (qc ^ 2) k *
              TauCeti.qPochhammer qc (qc ^ 2) k /
            (TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ))) (qc ^ 2) (k + 1) *
              TauCeti.qPochhammer (qc ^ (1 - 2 * (k : ℤ))) (qc ^ 2) k) =
          (1 - qc⁻¹ * X ^ (-2 : ℤ)) *
            (TauCeti.qPochhammer qc (qc ^ 2) k /
              TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ))) (qc ^ 2) (k + 1)) := by
        field_simp [hpoch_12k, hpoch_34k1_ne]
      rw [hcancel]
      have hrat_mp :
          (1 - qc⁻¹ * X ^ (-2 : ℤ)) /
              TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ))) (qc ^ 2) (k + 1) =
            ((X ^ 4 * (1 - qc * X ^ 2) * (qc - X ^ 2) / qc) /
              ((1 - qc⁻¹ * X ^ 4) * (1 - qc * X ^ 4))) /
              TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) (qc ^ 2) k := by
        rw [div_eq_div_iff hpoch_34k1_ne hpoch_34k]
        apply mul_right_cancel₀ h1uXm2
        calc
          (1 - qc⁻¹ * X ^ (-2 : ℤ)) *
              TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) (qc ^ 2) k *
              (1 - qc * X ^ (-2 : ℤ))
            = (1 - qc⁻¹ * X ^ (-2 : ℤ)) * (1 - qc * X ^ (-2 : ℤ)) *
                TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) (qc ^ 2) k := by ring
          _ = ((X ^ 4 * (1 - qc * X ^ 2) * (qc - X ^ 2) / qc) /
                ((1 - qc⁻¹ * X ^ 4) * (1 - qc * X ^ 4))) *
              ((1 - qc⁻¹ * X ^ (-4 : ℤ)) * (1 - qc * X ^ (-4 : ℤ)) *
                TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) (qc ^ 2) k) := by
              have hX2_ne : X ^ 2 ≠ 0 := pow_ne_zero 2 hX_ne
              have hX4_ne : X ^ 4 ≠ 0 := pow_ne_zero 4 hX_ne
              have hx2 : X ^ (-2 : ℤ) = (X ^ 2)⁻¹ := by
                rw [zpow_neg, ← zpow_natCast X 2]; rfl
              have hx4 : X ^ (-4 : ℤ) = (X ^ 4)⁻¹ := by
                rw [zpow_neg, ← zpow_natCast X 4]; rfl
              rw [hx2, hx4]
              field_simp [hqc_ne, hX2_ne, hX4_ne, h1uinvX4, h1uX4, hqX4]
              ring
          _ = ((X ^ 4 * (1 - qc * X ^ 2) * (qc - X ^ 2) / qc) /
                ((1 - qc⁻¹ * X ^ 4) * (1 - qc * X ^ 4))) *
              (TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ))) (qc ^ 2) (k + 1) *
                (1 - qc * X ^ (-2 : ℤ))) := by rw [← hpoch_34k1]
          _ = ((X ^ 4 * (1 - qc * X ^ 2) * (qc - X ^ 2) / qc) /
                ((1 - qc⁻¹ * X ^ 4) * (1 - qc * X ^ 4))) *
              TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ))) (qc ^ 2) (k + 1) *
              (1 - qc * X ^ (-2 : ℤ)) := by ring
      rw [← mul_div_assoc, mul_div_right_comm, hrat_mp, div_mul_eq_mul_div, mul_div_assoc]
    have hK_k : ramanujanKRatio k (sc ^ (k : ℂ)) sc =
        TauCeti.qPochhammer qc (qc ^ 2) k / TauCeti.qPochhammer (qc ^ (2 * k + 2)) (qc ^ 2) k := by
      rw [ramanujanKRatio_natCast hsc0 hsc1 k k, hu, hsc_eq, ← pow_mul]
      congr 2
    have hK_k1 : ramanujanKRatio (k + 1) (sc ^ (k : ℂ)) sc =
        ((1 - qc ^ 2 * X ^ 2) / (1 - qc ^ 2 * X ^ 4)) *
          (TauCeti.qPochhammer qc (qc ^ 2) k /
            TauCeti.qPochhammer (qc ^ (2 * k + 2)) (qc ^ 2) k) := by
      rw [ramanujanKRatio_natCast hsc0 hsc1 (k + 1) k, hu, hsc_eq, ← pow_mul,
        show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 from rfl]
      have hshift_k :
          TauCeti.qPochhammer (qc ^ (2 * (k + 1) + 2)) (qc ^ 2) k * (1 - qc ^ 2 * X ^ 2) =
            TauCeti.qPochhammer (qc ^ (2 * k + 2)) (qc ^ 2) k * (1 - qc ^ 2 * X ^ 4) := by
        have h1 := (TauCeti.qPochhammer_succ_left (qc ^ (2 * k + 2)) (qc ^ 2) k).symm.trans
          (TauCeti.qPochhammer_succ (qc ^ (2 * k + 2)) (qc ^ 2) k)
        have ha1 : qc ^ (2 * k + 2) * qc ^ 2 = qc ^ (2 * (k + 1) + 2) := by
          rw [← pow_add]; congr 1
        have ha2 : qc ^ (2 * k + 2) * (qc ^ 2) ^ k = qc ^ (4 * k + 2) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have ha3 : 1 - qc ^ (2 * k + 2) = 1 - qc ^ 2 * X ^ 2 := by
          dsimp only [X]; rw [← pow_mul, ← pow_add]; congr 2; ring
        have ha4 : 1 - qc ^ (4 * k + 2) = 1 - qc ^ 2 * X ^ 4 := by
          dsimp only [X]; rw [← pow_mul, ← pow_add]; congr 2; ring
        rw [ha1, ha2, ha3, ha4] at h1
        linear_combination h1
      have hpoch_2k4_ne : TauCeti.qPochhammer (qc ^ (2 * (k + 1) + 2)) (qc ^ 2) k ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hshift_k
        exact mul_ne_zero hpoch_2k2 h1u2X4 hshift_k.symm
      rw [div_mul_div_comm, div_eq_div_iff hpoch_2k4_ne (mul_ne_zero h1u2X4 hpoch_2k2)]
      calc TauCeti.qPochhammer qc (qc ^ 2) k * ((1 - qc ^ 2 * X ^ 4) *
              TauCeti.qPochhammer (qc ^ (2 * k + 2)) (qc ^ 2) k)
          = TauCeti.qPochhammer qc (qc ^ 2) k *
              (TauCeti.qPochhammer (qc ^ (2 * k + 2)) (qc ^ 2) k * (1 - qc ^ 2 * X ^ 4)) := by
            ring
        _ = TauCeti.qPochhammer qc (qc ^ 2) k *
              (TauCeti.qPochhammer (qc ^ (2 * (k + 1) + 2)) (qc ^ 2) k *
                (1 - qc ^ 2 * X ^ 2)) := by rw [← hshift_k]
        _ = (1 - qc ^ 2 * X ^ 2) * TauCeti.qPochhammer qc (qc ^ 2) k *
              TauCeti.qPochhammer (qc ^ (2 * (k + 1) + 2)) (qc ^ 2) k := by ring
    have hbase_step :
        ramanujanBaseCoeff (k + 1) sc * (1 - sc ^ (k + 1)) ^ 2 =
          (-qc ^ 3 * X ^ 6 * (1 - qc⁻¹ * X ^ 4) * (1 - qc * X ^ 4) * (1 - qc * X ^ 2) /
            ((1 + X ^ 2) ^ 2 * (1 + qc * X ^ 2) ^ 2 * (1 - qc ^ 2 * X ^ 2))) *
          ramanujanBaseCoeff k sc :=
      ramanujanBaseCoeff_succ_step hq0 hq1 k (by dsimp only [k]; omega)
    have hR_val :
        ramanujanRCofactor k (sc ^ (k : ℂ)) sc =
          ((X ^ 4 - qc * X ^ 2) / (1 + X ^ 2) ^ 2) *
            ((qc ^ 3 * X ^ 10 + qc ^ 2 * X ^ 8 + 2 * qc * X ^ 6 - qc ^ 2 * X ^ 4 -
                2 * qc * X ^ 2 - 1) /
              (qc * (1 + qc * X ^ 2) ^ 2)) := by
      rw [ramanujanRCofactor_def]
      dsimp only
      simp only [Complex.cpow_natCast]
      rw [hu, ← hX2, hsc_eq]
      have e1 : (qc ^ 2) ^ (2 * k) = X ^ 4 := by
        dsimp only [X]; rw [← pow_mul, ← pow_mul]; congr 1; ring
      have e2 : (qc ^ 2) ^ (2 * k + 1) = qc ^ 2 * X ^ 4 := by
        dsimp only [X]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      have e3 : (qc ^ 2) ^ (3 * k) = X ^ 6 := by
        dsimp only [X]; rw [← pow_mul, ← pow_mul]; congr 1; ring
      have e4 : (qc ^ 2) ^ (4 * k + 1) = qc ^ 2 * X ^ 8 := by
        dsimp only [X]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      have e5 : (qc ^ 2) ^ (5 * k + 1) = qc ^ 2 * X ^ 10 := by
        dsimp only [X]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      have e6 : (qc ^ 2) ^ (k + 1) = qc ^ 2 * X ^ 2 := by
        dsimp only [X]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      rw [e1, e2, e3, e4, e5, e6]
      congr 1; ring
    have hq4_den :
        TauCeti.qPochhammer (qc ^ 2) (qc ^ 4) k * TauCeti.qPochhammer (qc ^ 6) (qc ^ 4) k =
          TauCeti.qPochhammer qc (qc ^ 2) k * TauCeti.qPochhammer (qc ^ 3) (qc ^ 2) k *
            (TauCeti.qPochhammer (-qc) (qc ^ 2) k *
              TauCeti.qPochhammer (-qc ^ 3) (qc ^ 2) k) := by
      have h1 := QCalculus.qPochhammer_sq_sq qc (qc ^ 2) k
      have h2 := QCalculus.qPochhammer_sq_sq (qc ^ 3) (qc ^ 2) k
      have hq4 : (qc ^ 2) ^ 2 = qc ^ 4 := by ring
      have hq6 : (qc ^ 3) ^ 2 = qc ^ 6 := by ring
      rw [hq4] at h1 h2
      rw [hq6] at h2
      rw [h1, h2]
      ring
    have hnegq_rel :
        TauCeti.qPochhammer (-qc ^ 3) (qc ^ 2) k * (1 + qc) =
          TauCeti.qPochhammer (-qc) (qc ^ 2) k * (1 + qc * X ^ 2) := by
      have hL : (1 - (-qc)) * TauCeti.qPochhammer ((-qc) * qc ^ 2) (qc ^ 2) k =
          TauCeti.qPochhammer (-qc) (qc ^ 2) k * (1 - (-qc) * (qc ^ 2) ^ k) := by
        rw [← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]
      have ha1 : 1 - (-qc) = 1 + qc := by ring
      have ha2 : (-qc) * qc ^ 2 = -qc ^ 3 := by ring
      have ha3 : 1 - (-qc) * (qc ^ 2) ^ k = 1 + qc * X ^ 2 := by
        dsimp only [X]; rw [← pow_mul]; ring
      rw [ha1, ha2, ha3] at hL
      linear_combination hL
    have hneg1_rel :
        TauCeti.qPochhammer (-1) (qc ^ 2) k * (1 + X ^ 2) =
          2 * TauCeti.qPochhammer (-qc ^ 2) (qc ^ 2) k := by
      have hL : (1 - (-1 : ℂ)) * TauCeti.qPochhammer ((-1 : ℂ) * qc ^ 2) (qc ^ 2) k =
          TauCeti.qPochhammer (-1) (qc ^ 2) k * (1 - (-1 : ℂ) * (qc ^ 2) ^ k) := by
        rw [← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]
      have ha1 : 1 - (-1 : ℂ) = 2 := by norm_num
      have ha2 : (-1 : ℂ) * qc ^ 2 = -qc ^ 2 := by ring
      have ha3 : 1 - (-1 : ℂ) * (qc ^ 2) ^ k = 1 + X ^ 2 := by
        dsimp only [X]; rw [← pow_mul]; ring
      rw [ha1, ha2, ha3] at hL
      linear_combination -hL
    have hpow_q64 :
        qc ^ (((k : ℤ) - 1) * (3 * (k : ℤ) + 5)) =
          qc ^ (3 * (k : ℤ) ^ 2 - 2) * (X ^ 2 / qc ^ 3) := by
      dsimp only [X]
      rw [← pow_mul, ← zpow_natCast qc (k * 2), ← zpow_natCast qc 3, div_eq_mul_inv,
        ← zpow_neg, ← zpow_add₀ hqc_ne, ← zpow_add₀ hqc_ne]
      exact congrArg _ (by push_cast; ring)
    have hnum_64 :
        ramanujan64NumPoly k qc =
          (1 - X ^ 2 / qc) *
            (3 * qc ^ 3 * X ^ 10 + 3 * qc ^ 2 * X ^ 8 - qc ^ 3 * X ^ 6 + 2 * qc * X ^ 6 -
              3 * qc ^ 2 * X ^ 4 - 3 * qc * X ^ 2 - 1) := by
      rw [ramanujan64NumPoly_def]
      dsimp only [X]
      have e0 : qc ^ (2 * (k : ℤ) - 1) = (qc ^ k) ^ 2 / qc := by
        rw [← pow_mul, ← zpow_natCast qc (k * 2), div_eq_mul_inv, ← zpow_neg_one,
          ← zpow_add₀ hqc_ne]
        exact congrArg (qc ^ ·) (by push_cast; ring)
      have e1 : qc ^ (10 * k + 3) = qc ^ 3 * (qc ^ k) ^ 10 := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have e2 : qc ^ (8 * k + 2) = qc ^ 2 * (qc ^ k) ^ 8 := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have e3 : qc ^ (6 * k + 3) = qc ^ 3 * (qc ^ k) ^ 6 := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have e4 : qc ^ (6 * k + 1) = qc * (qc ^ k) ^ 6 := by
        rw [← pow_mul, ← pow_succ']; congr 1; omega
      have e5 : qc ^ (4 * k + 2) = qc ^ 2 * (qc ^ k) ^ 4 := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have e6 : qc ^ (2 * k + 1) = qc * (qc ^ k) ^ 2 := by
        rw [← pow_mul, ← pow_succ']; congr 1; omega
      rw [e0, e1, e2, e3, e4, e5, e6]
      ring
    have hden_64 : ramanujan64DenPoly k qc = (1 + qc * X ^ 2) ^ 2 := by
      rw [ramanujan64DenPoly_def]
      dsimp only [X]; rw [← pow_mul, ← pow_succ']; ring
    set B₀ : ℂ :=
      ramanujanBaseCoeff k sc *
        (TauCeti.qPochhammer qc (qc ^ 2) k /
          TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) (qc ^ 2) k) *
        (TauCeti.qPochhammer qc (qc ^ 2) k /
          TauCeti.qPochhammer (qc ^ (2 * k + 2)) (qc ^ 2) k)
    have hF_B0 :
        ramanujanF (k + 1) (k : ℂ) sc =
          ((-qc ^ 3 * X ^ 6 * (1 - qc * X ^ 2) / ((1 + X ^ 2) ^ 2 * (1 + qc * X ^ 2) ^ 2)) *
            X ^ 2 * (X ^ 4 * (1 - qc * X ^ 2) * (qc - X ^ 2) / qc) *
            (1 / (1 - qc ^ 2 * X ^ 4))) * B₀ := by
      have hF_def :
          ramanujanF (k + 1) (k : ℂ) sc =
            ramanujanBaseCoeff (k + 1) sc * (1 - sc ^ (k + 1)) ^ 2 * sc ^ (k : ℂ) *
              (TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ)) * sc ^ k) sc (2 * k + 1) /
                TauCeti.qPochhammer (qc ^ (3 - 4 * ((k + 1 : ℕ) : ℤ))) sc (2 * k + 1)) *
              ramanujanKRatio (k + 1) (sc ^ (k : ℂ)) sc := by
        rw [ramanujanF_succ]
        dsimp only
        rw [hu, Complex.cpow_natCast]
      rw [hF_def, hbase_step, hmid_F, hK_k1, Complex.cpow_natCast, ← hX2]
      dsimp only [B₀]
      field_simp [h1pX2, h1puX2, h1u2X2, h1uinvX4, h1uX4, h1u2X4, hqX4]
    have hG_B0 :
        ramanujanG k (k : ℂ) sc =
          (((X ^ 4 - qc * X ^ 2) / (1 + X ^ 2) ^ 2) *
            ((qc ^ 3 * X ^ 10 + qc ^ 2 * X ^ 8 + 2 * qc * X ^ 6 - qc ^ 2 * X ^ 4 -
                2 * qc * X ^ 2 - 1) /
              (qc * (1 + qc * X ^ 2) ^ 2))) * B₀ := by
      have hG_def :
          ramanujanG k (k : ℂ) sc =
            ramanujanBaseCoeff k sc *
              (TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ)) * sc ^ k) sc (2 * m + 1) /
                TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) sc (2 * m + 1)) *
              ramanujanKRatio k (sc ^ (k : ℂ)) sc * ramanujanRCofactor k (sc ^ (k : ℂ)) sc := by
        change ramanujanG (m + 1) (k : ℂ) sc = _
        rw [ramanujanG_succ]
        dsimp only
        rw [hu, Complex.cpow_natCast]
      rw [hG_def, hmid_G, hK_k, hR_val]
      dsimp only [B₀]
      ring
    have hH_B0 :
        ramanujanH k 0 sc =
          ((-qc ^ 3 * X ^ 6 * (1 - qc * X ^ 2) / ((1 + X ^ 2) ^ 2 * (1 + qc * X ^ 2) ^ 2)) *
              X ^ 2 * (X ^ 4 * (1 - qc * X ^ 2) * (qc - X ^ 2) / qc) *
               (1 / (1 - qc ^ 2 * X ^ 4)) +
            ((X ^ 4 - qc * X ^ 2) / (1 + X ^ 2) ^ 2) *
              ((qc ^ 3 * X ^ 10 + qc ^ 2 * X ^ 8 + 2 * qc * X ^ 6 - qc ^ 2 * X ^ 4 -
                  2 * qc * X ^ 2 - 1) /
                (qc * (1 + qc * X ^ 2) ^ 2))) * B₀ := by
      rw [ramanujanH_def, add_zero, hF_B0, hG_B0, ← add_mul]
    have h64_B0 :
        ramanujan64Term k qc =
          ((X ^ 2 / qc ^ 3) * ((1 - qc) ^ 2 / (4 * (1 + qc) ^ 3)) * (4 / (1 + X ^ 2) ^ 2) *
            ((1 + qc) / (1 + qc * X ^ 2)) *
            (((1 - X ^ 2 / qc) *
              (3 * qc ^ 3 * X ^ 10 + 3 * qc ^ 2 * X ^ 8 - qc ^ 3 * X ^ 6 + 2 * qc * X ^ 6 -
                3 * qc ^ 2 * X ^ 4 - 3 * qc * X ^ 2 - 1)) / (1 + qc * X ^ 2) ^ 2)) * B₀ := by
      rw [ramanujan64Term_def, hpow_q64, hq4_den, hnum_64, hden_64]
      have hneg1_sq : TauCeti.qPochhammer (-qc ^ 2) (qc ^ 2) k ^ 2 =
          TauCeti.qPochhammer (-1) (qc ^ 2) k ^ 2 * (1 + X ^ 2) ^ 2 / 4 := by
        linear_combination -(TauCeti.qPochhammer (-1) (qc ^ 2) k * (1 + X ^ 2) +
          2 * TauCeti.qPochhammer (-qc ^ 2) (qc ^ 2) k) / 4 * hneg1_rel
      have hnegq_prod :
          TauCeti.qPochhammer (-qc) (qc ^ 2) k * TauCeti.qPochhammer (-qc ^ 3) (qc ^ 2) k =
            TauCeti.qPochhammer (-qc) (qc ^ 2) k ^ 2 * (1 + qc * X ^ 2) / (1 + qc) := by
        rw [eq_div_iff h1pq]
        calc TauCeti.qPochhammer (-qc) (qc ^ 2) k * TauCeti.qPochhammer (-qc ^ 3) (qc ^ 2) k *
                (1 + qc)
            = TauCeti.qPochhammer (-qc) (qc ^ 2) k *
                (TauCeti.qPochhammer (-qc ^ 3) (qc ^ 2) k * (1 + qc)) := by ring
          _ = TauCeti.qPochhammer (-qc) (qc ^ 2) k *
                (TauCeti.qPochhammer (-qc) (qc ^ 2) k * (1 + qc * X ^ 2)) := by rw [hnegq_rel]
          _ = TauCeti.qPochhammer (-qc) (qc ^ 2) k ^ 2 * (1 + qc * X ^ 2) := by ring
      rw [hneg1_sq, hnegq_prod]
      dsimp only [B₀]
      rw [ramanujanBaseCoeff_def]
      dsimp only
      have hq22 : (qc ^ 2) ^ 2 = qc ^ 4 := by ring
      rw [hu, hsc_eq, hq22]
      generalize TauCeti.qPochhammer qc (qc ^ 2) k = p1,
        TauCeti.qPochhammer (qc ^ 3) (qc ^ 2) k = p2,
        TauCeti.qPochhammer (-1) (qc ^ 2) k = p3,
        TauCeti.qPochhammer (-qc) (qc ^ 2) k = p4,
        TauCeti.qPochhammer (qc ^ 2) (qc ^ 2) k = p5,
        TauCeti.qPochhammer (qc ^ (3 - 4 * (k : ℤ))) (qc ^ 2) k = p6,
        TauCeti.qPochhammer (qc ^ (2 * k + 2)) (qc ^ 2) k = p7,
        TauCeti.qPochhammer qc⁻¹ (qc ^ 4) k = p8,
        TauCeti.qPochhammer qc (qc ^ 4) k = p9
        at hpoch_q hpoch_q3 hpoch_neg1 hpoch_negq hpoch_q2 hpoch_34k hpoch_2k2 ⊢
      field_simp [hqc_ne, h1q, h1pq, h1X2, h1pX2, h1puX2,
        hpoch_q, hpoch_q3, hpoch_neg1, hpoch_negq, hpoch_q2, hpoch_34k, hpoch_2k2]
    change ramanujan64Term k qc = (-(qc - 1) ^ 2 / (qc ^ 3 * (qc + 1) ^ 2)) * ramanujanH k 0 sc
    rw [h64_B0, hH_B0]
    have hrat := ramanujan64_rational_succ qc X hqc_ne hX_ne h1pq hqcp1 h1pX2
    linear_combination B₀ * hrat

private lemma norm_add_unit_le' {x y : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) :
    ‖x + y‖ ≤ r + 1 :=
  (norm_add_le x y).trans (add_le_add hx hy)

private lemma norm_sub_unit_le' {x y : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) :
    ‖x - y‖ ≤ r + 1 :=
  (norm_sub_le x y).trans (add_le_add hx hy)

private lemma norm_sub_nat_mul_le' {x y : ℂ} (c : ℕ) {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) :
    ‖x - (c : ℂ) * y‖ ≤ r + c := by
  calc ‖x - (c : ℂ) * y‖ ≤ ‖x‖ + ‖(c : ℂ) * y‖ := norm_sub_le _ _
    _ = ‖x‖ + (c : ℝ) * ‖y‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ r + (c : ℝ) * 1 := add_le_add hx (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg c))
    _ = r + c := by ring

private lemma norm_add_nat_mul_le' {x y : ℂ} (c : ℕ) {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) :
    ‖x + (c : ℂ) * y‖ ≤ r + c := by
  calc ‖x + (c : ℂ) * y‖ ≤ ‖x‖ + ‖(c : ℂ) * y‖ := norm_add_le _ _
    _ = ‖x‖ + (c : ℝ) * ‖y‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ r + (c : ℝ) * 1 := add_le_add hx (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg c))
    _ = r + c := by ring

private lemma finset_prod_le_prod_of_nonneg' {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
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

private lemma norm_ramanujanNegQuartTerm_annulus_le {r R : ℝ} (hr0 : 0 < r) (hrR : r ≤ R)
    (hR1 : R < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {q : ℂ}, r ≤ ‖q‖ → ‖q‖ ≤ R →
        ‖ramanujanNegQuartTerm n q‖ ≤ C * B ^ n * R ^ (3 * n ^ 2) := by
  have hR0 : 0 < R := lt_of_lt_of_le hr0 hrR
  have hR2 : R ^ 2 < 1 := pow_lt_one₀ hR0.le hR1 (by norm_num)
  have hR3 : R ^ 3 < 1 := pow_lt_one₀ hR0.le hR1 (by norm_num)
  have hR4 : R ^ 4 < 1 := pow_lt_one₀ hR0.le hR1 (by norm_num)
  let E1 : ℝ := Real.exp (R / (1 - R ^ 2))
  let E2 : ℝ := Real.exp (R / (1 - R ^ 4))
  let E3 : ℝ := Real.exp (R ^ 3 / (1 - R ^ 4))
  let δ₁ : ℝ := TauCeti.qPochhammerInf (R ^ 2) (R ^ 2)
  let δ₂ : ℝ := TauCeti.qPochhammerInf (R ^ 3) (R ^ 2)
  have hδ₁_pos : 0 < δ₁ := qPochhammerInf_real_pos (by positivity) (by positivity) hR2 hR2
  have hδ₂_pos : 0 < δ₂ := qPochhammerInf_real_pos (by positivity) (by positivity) hR3 hR2
  let C : ℝ := (1 / r ^ 3) * (E1 / (δ₁ ^ 2 * δ₁ ^ 3 * δ₂ ^ 2)) * (E2 * E3) * 8
  refine ⟨C, 1, by positivity, le_rfl, fun n q hqr hqR ↦ ?_⟩
  have hq0 : 0 < ‖q‖ := lt_of_lt_of_le hr0 hqr
  have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hqR hR1
  have hq2_le : ‖q ^ 2‖ ≤ R ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ hq0.le hqR 2
  have hq3_le : ‖q ^ 3‖ ≤ R ^ 3 := by
    rw [norm_pow]; exact pow_le_pow_left₀ hq0.le hqR 3
  have hq4_le : ‖q ^ 4‖ ≤ R ^ 4 := by
    rw [norm_pow]; exact pow_le_pow_left₀ hq0.le hqR 4
  have hq2_lt : ‖q ^ 2‖ < 1 := lt_of_le_of_lt hq2_le hR2
  have hq4_lt : ‖q ^ 4‖ < 1 := lt_of_le_of_lt hq4_le hR4
  have hpow_le : ‖q ^ (3 * ((n : ℤ) - 1) * ((n : ℤ) + 1))‖ ≤ (1 / r ^ 3) * R ^ (3 * n ^ 2) := by
    rw [norm_zpow]
    have hexp : ‖q‖ ^ (3 * ((n : ℤ) - 1) * ((n : ℤ) + 1)) = ‖q‖ ^ (3 * n ^ 2) / ‖q‖ ^ 3 := by
      have he : 3 * ((n : ℤ) - 1) * ((n : ℤ) + 1) =
          ((3 * n ^ 2 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) := by
        push_cast; ring
      rw [he, zpow_sub₀ hq0.ne', zpow_natCast, zpow_natCast]
    rw [hexp, one_div_mul_eq_div]
    exact div_le_div₀ (by positivity)
      (pow_le_pow_left₀ hq0.le hqR (3 * n ^ 2))
      (by positivity)
      (pow_le_pow_left₀ hr0.le hqr 3)
  have hn1 : ‖TauCeti.qPochhammer q (q ^ 2) n‖ ≤ E1 := by
    refine (QCalculus.norm_qPochhammer_le_exp q hq2_lt n).trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div₀ (by positivity) hqR (sub_pos.mpr hR2) (by linarith)
  have hn2 : ‖TauCeti.qPochhammer q (q ^ 4) n‖ ≤ E2 := by
    refine (QCalculus.norm_qPochhammer_le_exp q hq4_lt n).trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div₀ (by positivity) hqR (sub_pos.mpr hR4) (by linarith)
  have hn3 : ‖TauCeti.qPochhammer (q ^ 3) (q ^ 4) n‖ ≤ E3 := by
    refine (QCalculus.norm_qPochhammer_le_exp (q ^ 3) hq4_lt n).trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div₀ (by positivity) hq3_le (sub_pos.mpr hR4) (by linarith)
  have hd1 : δ₁ ≤ ‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ :=
    norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR2 hR2
      (by rwa [norm_neg]) hq2_le n
  have hd2 : δ₁ ≤ ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ :=
    norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR2 hR2 hq2_le hq2_le n
  have hd3 : δ₂ ≤ ‖TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n‖ :=
    norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR3 hR2
      (by rwa [norm_neg]) hq2_le n
  have hpoly : ‖ramanujanNegQuartPoly n q‖ ≤ 8 := by
    rw [ramanujanNegQuartPoly_def]
    have hp : ∀ m : ℕ, ‖q ^ m‖ ≤ 1 := fun m ↦ by
      rw [norm_pow]; exact pow_le_one₀ hq0.le hq1.le
    have ha1 : ‖-2 * q ^ (2 * n + 1)‖ ≤ 2 := by
      rw [norm_mul, norm_neg, Complex.norm_ofNat]
      exact mul_le_of_le_one_right zero_le_two (hp _)
    have ha2 := norm_add_unit_le' ha1 (hp (4 * n + 1))
    have ha3 := norm_sub_unit_le' ha2 (hp (4 * n + 2))
    have ha4 := norm_add_unit_le' ha3 (hp (6 * n + 1))
    have ha5 := norm_add_unit_le' ha4 (hp (8 * n + 2))
    have ha6 := norm_add_unit_le' ha5 (hp (10 * n + 3))
    have ha7 := norm_sub_unit_le' ha6 (by rw [norm_one])
    linarith
  rw [ramanujanNegQuartTerm_def]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    ‖q ^ (3 * ((n : ℤ) - 1) * ((n : ℤ) + 1))‖ *
        (‖TauCeti.qPochhammer q (q ^ 2) n‖ /
          (‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ ^ 2 *
            ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ^ 3 *
            ‖TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n‖ ^ 2)) *
        (‖TauCeti.qPochhammer q (q ^ 4) n‖ * ‖TauCeti.qPochhammer (q ^ 3) (q ^ 4) n‖) *
        ‖ramanujanNegQuartPoly n q‖
      ≤ ((1 / r ^ 3) * R ^ (3 * n ^ 2)) * (E1 / (δ₁ ^ 2 * δ₁ ^ 3 * δ₂ ^ 2)) *
          (E2 * E3) * 8 :=
        mul_le_mul
          (mul_le_mul
            (mul_le_mul hpow_le
              (div_le_div₀ (by positivity) hn1 (by positivity)
                (mul_le_mul
                  (mul_le_mul (pow_le_pow_left₀ hδ₁_pos.le hd1 2)
                    (pow_le_pow_left₀ hδ₁_pos.le hd2 3) (by positivity) (by positivity))
                  (pow_le_pow_left₀ hδ₂_pos.le hd3 2) (by positivity) (by positivity)))
              (by positivity) (by positivity))
            (mul_le_mul hn2 hn3 (norm_nonneg _) (by positivity))
            (by positivity) (by positivity))
          hpoly (norm_nonneg _) (by positivity)
    _ = C * 1 * R ^ (3 * n ^ 2) := by dsimp only [C]; ring

private lemma norm_ramanujan64Term_annulus_le {r R : ℝ} (hr0 : 0 < r) (hrR : r ≤ R)
    (hR1 : R < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {q : ℂ}, r ≤ ‖q‖ → ‖q‖ ≤ R →
        ‖ramanujan64Term n q‖ ≤ C * B ^ n * R ^ (3 * n ^ 2) := by
  have hR0 : 0 < R := lt_of_lt_of_le hr0 hrR
  have hR2 : R ^ 2 < 1 := pow_lt_one₀ hR0.le hR1 (by norm_num)
  have hR4 : R ^ 4 < 1 := pow_lt_one₀ hR0.le hR1 (by norm_num)
  have hR6 : R ^ 6 < 1 := pow_lt_one₀ hR0.le hR1 (by norm_num)
  let E1 : ℝ := Real.exp (R / (1 - R ^ 2))
  let E2 : ℝ := Real.exp (R ^ 3 / (1 - R ^ 2))
  let E3 : ℝ := Real.exp (r⁻¹ / (1 - R ^ 4))
  let E4 : ℝ := Real.exp (R / (1 - R ^ 4))
  let δ₁ : ℝ := TauCeti.qPochhammerInf (R ^ 2) (R ^ 2)
  let δ₂ : ℝ := TauCeti.qPochhammerInf (R ^ 2) (R ^ 4)
  let δ₃ : ℝ := TauCeti.qPochhammerInf (R ^ 6) (R ^ 4)
  have hδ₁_pos : 0 < δ₁ := qPochhammerInf_real_pos (by positivity) (by positivity) hR2 hR2
  have hδ₂_pos : 0 < δ₂ := qPochhammerInf_real_pos (by positivity) (by positivity) hR2 hR4
  have hδ₃_pos : 0 < δ₃ := qPochhammerInf_real_pos (by positivity) (by positivity) hR6 hR4
  let B : ℝ := max 1 (R / (1 - R))
  let C : ℝ := (1 / r ^ 5) * (E1 ^ 4 * E2 / (δ₁ ^ 2 * δ₁ ^ 3 * δ₁)) *
    (E3 * E4 / (δ₂ * δ₃)) * (16 * (1 + r⁻¹) / (1 - R) ^ 2)
  refine ⟨C, B, by positivity, le_max_left _ _, fun n q hqr hqR ↦ ?_⟩
  have hq0 : 0 < ‖q‖ := lt_of_lt_of_le hr0 hqr
  have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hqR hR1
  have hq2_le : ‖q ^ 2‖ ≤ R ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ hq0.le hqR 2
  have hq3_le : ‖q ^ 3‖ ≤ R ^ 3 := by
    rw [norm_pow]; exact pow_le_pow_left₀ hq0.le hqR 3
  have hq4_le : ‖q ^ 4‖ ≤ R ^ 4 := by
    rw [norm_pow]; exact pow_le_pow_left₀ hq0.le hqR 4
  have hq6_le : ‖q ^ 6‖ ≤ R ^ 6 := by
    rw [norm_pow]; exact pow_le_pow_left₀ hq0.le hqR 6
  have hq2_lt : ‖q ^ 2‖ < 1 := lt_of_le_of_lt hq2_le hR2
  have hq4_lt : ‖q ^ 4‖ < 1 := lt_of_le_of_lt hq4_le hR4
  have hpow_le : ‖q ^ (((n : ℤ) - 1) * (3 * (n : ℤ) + 5))‖ ≤
      (1 / r ^ 5) * R ^ (3 * n ^ 2) := by
    rw [norm_zpow]
    have hexp : ‖q‖ ^ (((n : ℤ) - 1) * (3 * (n : ℤ) + 5)) =
        ‖q‖ ^ (3 * n ^ 2) * ‖q‖ ^ (2 * n) / ‖q‖ ^ 5 := by
      have he : ((n : ℤ) - 1) * (3 * (n : ℤ) + 5) =
          ((3 * n ^ 2 + 2 * n : ℕ) : ℤ) - ((5 : ℕ) : ℤ) := by push_cast; ring
      rw [he, zpow_sub₀ hq0.ne', zpow_natCast, zpow_natCast, pow_add]
    rw [hexp, one_div_mul_eq_div]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hr0.le hqr 5)
    calc ‖q‖ ^ (3 * n ^ 2) * ‖q‖ ^ (2 * n)
        ≤ R ^ (3 * n ^ 2) * 1 :=
          mul_le_mul (pow_le_pow_left₀ hq0.le hqR _) (pow_le_one₀ hq0.le hq1.le)
            (by positivity) (by positivity)
      _ = R ^ (3 * n ^ 2) := mul_one _
  have hn1 : ‖TauCeti.qPochhammer q (q ^ 2) n‖ ≤ E1 := by
    refine (QCalculus.norm_qPochhammer_le_exp q hq2_lt n).trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div₀ (by positivity) hqR (sub_pos.mpr hR2) (by linarith)
  have hn2 : ‖TauCeti.qPochhammer (q ^ 3) (q ^ 2) n‖ ≤ E2 := by
    refine (QCalculus.norm_qPochhammer_le_exp (q ^ 3) hq2_lt n).trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div₀ (by positivity) hq3_le (sub_pos.mpr hR2) (by linarith)
  have hn3 : ‖TauCeti.qPochhammer q⁻¹ (q ^ 4) n‖ ≤ E3 := by
    refine (QCalculus.norm_qPochhammer_le_exp q⁻¹ hq4_lt n).trans (Real.exp_le_exp.mpr ?_)
    have hinv : ‖q⁻¹‖ ≤ r⁻¹ := by rw [norm_inv]; exact inv_anti₀ hr0 hqr
    exact div_le_div₀ (by positivity) hinv (sub_pos.mpr hR4) (by linarith)
  have hn4 : ‖TauCeti.qPochhammer q (q ^ 4) n‖ ≤ E4 := by
    refine (QCalculus.norm_qPochhammer_le_exp q hq4_lt n).trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div₀ (by positivity) hqR (sub_pos.mpr hR4) (by linarith)
  have hd1 : δ₁ ≤ ‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ :=
    norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR2 hR2
      (by rwa [norm_neg]) hq2_le n
  have hd2 : δ₁ ≤ ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ :=
    norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR2 hR2 hq2_le hq2_le n
  have hd3 : δ₁ ≤ ‖TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) n‖ := by
    refine norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR2 hR2 ?_
      hq2_le n
    rw [norm_pow]
    exact (pow_le_pow_of_le_one hq0.le hq1.le (by omega : 2 ≤ 2 * n + 2)).trans
      (pow_le_pow_left₀ hq0.le hqR 2)
  have hd4 : δ₂ ≤ ‖TauCeti.qPochhammer (q ^ 2) (q ^ 4) n‖ :=
    norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR2 hR4 hq2_le hq4_le n
  have hd5 : δ₃ ≤ ‖TauCeti.qPochhammer (q ^ 6) (q ^ 4) n‖ :=
    norm_qPochhammer_ge_qPochhammerInf_real (by positivity) (by positivity) hR6 hR4 hq6_le hq4_le n
  have hd_neg : ((1 - R) / R) ^ n ≤ ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖ := by
    rw [norm_qPochhammer_eq_prod]
    conv_lhs => rw [← Finset.card_range n, ← Finset.prod_const]
    refine finset_prod_le_prod_of_nonneg' (Finset.range n)
      (fun _ _ ↦ div_nonneg (sub_pos.mpr hR1).le hR0.le) fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    let e : ℤ := 3 - 4 * (n : ℤ) + 2 * (j : ℤ)
    have he_neg : e ≤ -1 := by dsimp only [e]; omega
    have he_pow : q ^ (3 - 4 * (n : ℤ)) * (q ^ 2) ^ j = q ^ e := by
      have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
      rw [← pow_mul, ← zpow_natCast q (2 * j), ← zpow_add₀ hq_ne]; congr 1
    rw [he_pow]
    have hge_Rinv : R⁻¹ ≤ ‖q‖ ^ e := by
      have hpos_neg_e : 0 ≤ -e := by omega
      lift -e to ℕ using hpos_neg_e with m hm
      have hm1 : 1 ≤ m := by omega
      have he_eq : e = -(m : ℤ) := by omega
      have hqm_le_R : ‖q‖ ^ m ≤ R :=
        (pow_le_pow_left₀ hq0.le hqR m).trans
          ((pow_le_pow_of_le_one hR0.le hR1.le hm1).trans_eq (pow_one R))
      rw [he_eq, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hq0 m) hqm_le_R
    have hrev := norm_sub_norm_le (q ^ e) (1 : ℂ)
    rw [norm_one, norm_zpow, norm_sub_rev] at hrev
    have hinv_eq : R⁻¹ - 1 = (1 - R) / R := by field_simp [hR0.ne']
    linarith
  have hd_neg_inv : 1 / ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖ ≤ B ^ n := by
    have hpos : 0 < ((1 - R) / R) ^ n := pow_pos (div_pos (sub_pos.mpr hR1) hR0) n
    calc 1 / ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖
        ≤ 1 / ((1 - R) / R) ^ n := one_div_le_one_div_of_le hpos hd_neg
      _ = (R / (1 - R)) ^ n := by rw [one_div, ← inv_pow, inv_div]
      _ ≤ B ^ n := pow_le_pow_left₀ (by positivity) (le_max_right _ _) n
  have hpoly_num : ‖ramanujan64NumPoly n q‖ ≤ 16 * (1 + r⁻¹) := by
    rw [ramanujan64NumPoly_def, norm_mul]
    have hf1 : ‖1 - q ^ (2 * (n : ℤ) - 1)‖ ≤ 1 + r⁻¹ := by
      cases n with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, zero_sub, zpow_neg_one]
        calc ‖1 - q⁻¹‖ ≤ ‖(1 : ℂ)‖ + ‖q⁻¹‖ := norm_sub_le _ _
          _ ≤ 1 + r⁻¹ := by rw [norm_one, norm_inv]; linarith [inv_anti₀ hr0 hqr]
      | succ m =>
        have he : 2 * ((m + 1 : ℕ) : ℤ) - 1 = ((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
        have hr1 : 1 ≤ r⁻¹ := by simpa using inv_anti₀ hr0 (hrR.trans hR1.le)
        rw [he, zpow_natCast]
        calc ‖1 - q ^ (2 * m + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (2 * m + 1)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
              rw [norm_one, norm_pow]
              linarith [pow_le_one₀ hq0.le hq1.le (n := 2 * m + 1)]
          _ ≤ 1 + r⁻¹ := by linarith
    have hp : ∀ m : ℕ, ‖q ^ m‖ ≤ 1 := fun m ↦ by
      rw [norm_pow]; exact pow_le_one₀ hq0.le hq1.le
    have ha1 : ‖(3 : ℂ) * q ^ (10 * n + 3)‖ ≤ 3 := by
      rw [norm_mul, Complex.norm_ofNat]; exact mul_le_of_le_one_right (by norm_num) (hp _)
    have ha2 := norm_add_nat_mul_le' 3 ha1 (hp (8 * n + 2))
    have ha3 := norm_sub_unit_le' ha2 (hp (6 * n + 3))
    have ha4 := norm_add_nat_mul_le' 2 ha3 (hp (6 * n + 1))
    have ha5 := norm_sub_nat_mul_le' 3 ha4 (hp (4 * n + 2))
    have ha6 := norm_sub_nat_mul_le' 3 ha5 (hp (2 * n + 1))
    have ha7 := norm_sub_unit_le' ha6 (by rw [norm_one])
    have hf2 :
        ‖3 * q ^ (10 * n + 3) + 3 * q ^ (8 * n + 2) - q ^ (6 * n + 3) + 2 * q ^ (6 * n + 1) -
          3 * q ^ (4 * n + 2) - 3 * q ^ (2 * n + 1) - 1‖ ≤ 16 := by
      have ha7' :
          ‖3 * q ^ (10 * n + 3) + 3 * q ^ (8 * n + 2) - q ^ (6 * n + 3) + 2 * q ^ (6 * n + 1) -
            3 * q ^ (4 * n + 2) - 3 * q ^ (2 * n + 1) - 1‖ ≤
          3 + 3 + 1 + 2 + 3 + 3 + 1 := by
        simpa only [Nat.cast_ofNat, mul_assoc] using ha7
      linarith
    calc ‖1 - q ^ (2 * (n : ℤ) - 1)‖ *
          ‖3 * q ^ (10 * n + 3) + 3 * q ^ (8 * n + 2) - q ^ (6 * n + 3) + 2 * q ^ (6 * n + 1) -
            3 * q ^ (4 * n + 2) - 3 * q ^ (2 * n + 1) - 1‖
        ≤ (1 + r⁻¹) * 16 := mul_le_mul hf1 hf2 (norm_nonneg _) (by positivity)
      _ = 16 * (1 + r⁻¹) := by ring
  have hpoly_den : (1 - R) ^ 2 ≤ ‖ramanujan64DenPoly n q‖ := by
    rw [ramanujan64DenPoly_def, norm_pow]
    have h1 : 1 - R ≤ ‖1 + q ^ (2 * n + 1)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (-q ^ (2 * n + 1))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow] at hrev
      have hle : ‖q‖ ^ (2 * n + 1) ≤ R :=
        (pow_le_pow_of_le_one hq0.le hq1.le (by omega : 1 ≤ 2 * n + 1)).trans
          (by rw [pow_one]; exact hqR)
      linarith
    exact pow_le_pow_left₀ (sub_pos.mpr hR1).le h1 2
  rw [ramanujan64Term_def]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have h1 :
      ‖TauCeti.qPochhammer q (q ^ 2) n‖ ^ 4 * ‖TauCeti.qPochhammer (q ^ 3) (q ^ 2) n‖ /
        (‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ ^ 2 *
          ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ^ 3 *
          ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖ *
          ‖TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) n‖) ≤
      (E1 ^ 4 * E2 / (δ₁ ^ 2 * δ₁ ^ 3 * δ₁)) * B ^ n := by
    have hrew :
        ‖TauCeti.qPochhammer q (q ^ 2) n‖ ^ 4 * ‖TauCeti.qPochhammer (q ^ 3) (q ^ 2) n‖ /
          (‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ ^ 2 *
            ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ^ 3 *
            ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖ *
            ‖TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) n‖) =
        (‖TauCeti.qPochhammer q (q ^ 2) n‖ ^ 4 * ‖TauCeti.qPochhammer (q ^ 3) (q ^ 2) n‖ /
          (‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ ^ 2 *
            ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ^ 3 *
            ‖TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) n‖)) *
        (1 / ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖) := by ring
    rw [hrew]
    refine mul_le_mul ?_ hd_neg_inv (by positivity) (by positivity)
    exact div_le_div₀ (by positivity)
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn1 4) hn2 (norm_nonneg _) (by positivity))
      (by positivity)
      (mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ hδ₁_pos.le hd1 2)
          (pow_le_pow_left₀ hδ₁_pos.le hd2 3) (by positivity) (by positivity))
        hd3 (by positivity) (by positivity))
  have h2 :
      ‖TauCeti.qPochhammer q⁻¹ (q ^ 4) n‖ * ‖TauCeti.qPochhammer q (q ^ 4) n‖ /
        (‖TauCeti.qPochhammer (q ^ 2) (q ^ 4) n‖ * ‖TauCeti.qPochhammer (q ^ 6) (q ^ 4) n‖) ≤
      E3 * E4 / (δ₂ * δ₃) :=
    div_le_div₀ (by positivity) (mul_le_mul hn3 hn4 (norm_nonneg _) (by positivity))
      (by positivity) (mul_le_mul hd4 hd5 (by positivity) (by positivity))
  have h3 : ‖ramanujan64NumPoly n q‖ / ‖ramanujan64DenPoly n q‖ ≤ 16 * (1 + r⁻¹) / (1 - R) ^ 2 :=
    div_le_div₀ (by positivity) hpoly_num (by positivity) hpoly_den
  calc
    ‖q ^ (((n : ℤ) - 1) * (3 * (n : ℤ) + 5))‖ *
        (‖TauCeti.qPochhammer q (q ^ 2) n‖ ^ 4 * ‖TauCeti.qPochhammer (q ^ 3) (q ^ 2) n‖ /
          (‖TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n‖ ^ 2 *
            ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ ^ 3 *
            ‖TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n‖ *
            ‖TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) n‖)) *
        (‖TauCeti.qPochhammer q⁻¹ (q ^ 4) n‖ * ‖TauCeti.qPochhammer q (q ^ 4) n‖ /
          (‖TauCeti.qPochhammer (q ^ 2) (q ^ 4) n‖ * ‖TauCeti.qPochhammer (q ^ 6) (q ^ 4) n‖)) *
        (‖ramanujan64NumPoly n q‖ / ‖ramanujan64DenPoly n q‖)
      ≤ ((1 / r ^ 5) * R ^ (3 * n ^ 2)) * ((E1 ^ 4 * E2 / (δ₁ ^ 2 * δ₁ ^ 3 * δ₁)) * B ^ n) *
          (E3 * E4 / (δ₂ * δ₃)) * (16 * (1 + r⁻¹) / (1 - R) ^ 2) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul hpow_le h1 (by positivity) (by positivity))
            h2 (by positivity) (by positivity))
          h3 (by positivity) (by positivity)
    _ = C * B ^ n * R ^ (3 * n ^ 2) := by dsimp only [C]; ring

private lemma differentiableOn_qPochhammer_of_differentiableOn {U : Set ℂ}
    {a b : ℂ → ℂ} (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U) (n : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ TauCeti.qPochhammer (a q) (b q) n) U := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [TauCeti.qPochhammer_succ]
    exact ih.mul ((differentiableOn_const 1).sub (ha.mul (hb.pow n)))

private lemma differentiableOn_ramanujanNegQuartTerm (n : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ ramanujanNegQuartTerm n q) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := by
  let U : Set ℂ := {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}
  have hid : DifferentiableOn ℂ (fun q : ℂ ↦ q) U := differentiableOn_id
  have hq_ne : ∀ q ∈ U, q ≠ 0 := fun _ hq ↦ norm_pos_iff.mp hq.1
  have hp_pow : DifferentiableOn ℂ (fun q : ℂ ↦ q ^ (3 * ((n : ℤ) - 1) * ((n : ℤ) + 1))) U :=
    fun q hq ↦ (differentiableAt_id.zpow (Or.inl (hq_ne q hq))).differentiableWithinAt
  have h1 := differentiableOn_qPochhammer_of_differentiableOn hid (hid.pow 2) n
  have h2 := differentiableOn_qPochhammer_of_differentiableOn ((hid.pow 2).neg) (hid.pow 2) n
  have h3 := differentiableOn_qPochhammer_of_differentiableOn (hid.pow 2) (hid.pow 2) n
  have h4 := differentiableOn_qPochhammer_of_differentiableOn ((hid.pow 3).neg) (hid.pow 2) n
  have h5 := differentiableOn_qPochhammer_of_differentiableOn hid (hid.pow 4) n
  have h6 := differentiableOn_qPochhammer_of_differentiableOn (hid.pow 3) (hid.pow 4) n
  have hpoly : DifferentiableOn ℂ (fun q : ℂ ↦ ramanujanNegQuartPoly n q) U := by
    have heq : (fun q : ℂ ↦ ramanujanNegQuartPoly n q) = fun q : ℂ ↦
        -2 * q ^ (2 * n + 1) + q ^ (4 * n + 1) - q ^ (4 * n + 2) + q ^ (6 * n + 1) +
          q ^ (8 * n + 2) + q ^ (10 * n + 3) - 1 := funext fun q ↦ ramanujanNegQuartPoly_def n q
    rw [heq]
    exact (((((((differentiableOn_const _).mul (hid.pow _)).add
      (hid.pow _)).sub (hid.pow _)).add (hid.pow _)).add (hid.pow _)).add
      (hid.pow _)).sub (differentiableOn_const 1)
  have hden_ne : ∀ q ∈ U,
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 2 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n ^ 2 ≠ 0 := by
    intro q hq
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ?_) (pow_ne_zero 3 ?_)) (pow_ne_zero 2 ?_)
    · rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
      have hlt : ‖(-q ^ 2) * (q ^ 2) ^ j‖ < 1 := by
        rw [neg_mul, norm_neg, ← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ hq.1.le hq.2 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    · rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
      have hlt : ‖(q ^ 2) * (q ^ 2) ^ j‖ < 1 := by
        rw [← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ hq.1.le hq.2 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    · rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
      have hlt : ‖(-q ^ 3) * (q ^ 2) ^ j‖ < 1 := by
        rw [neg_mul, norm_neg, ← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ hq.1.le hq.2 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hdiv := h1.div (((h2.pow 2).mul (h3.pow 3)).mul (h4.pow 2)) hden_ne
  exact (((((differentiableOn_const _).mul hp_pow).mul hdiv).mul (h5.mul h6)).mul hpoly).congr
    fun q _ ↦ ramanujanNegQuartTerm_def n q

private lemma differentiableOn_ramanujan64Term (n : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ ramanujan64Term n q) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := by
  let U : Set ℂ := {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}
  have hid : DifferentiableOn ℂ (fun q : ℂ ↦ q) U := differentiableOn_id
  have hq_ne : ∀ q ∈ U, q ≠ 0 := fun _ hq ↦ norm_pos_iff.mp hq.1
  have hp_pow : DifferentiableOn ℂ (fun q : ℂ ↦ q ^ (((n : ℤ) - 1) * (3 * (n : ℤ) + 5))) U :=
    fun q hq ↦ (differentiableAt_id.zpow (Or.inl (hq_ne q hq))).differentiableWithinAt
  have hp_inv : DifferentiableOn ℂ (fun q : ℂ ↦ q⁻¹) U :=
    fun q hq ↦ (differentiableAt_inv (hq_ne q hq)).differentiableWithinAt
  have hp_34 : DifferentiableOn ℂ (fun q : ℂ ↦ q ^ (3 - 4 * (n : ℤ))) U :=
    fun q hq ↦ (differentiableAt_id.zpow (Or.inl (hq_ne q hq))).differentiableWithinAt
  have hp_21 : DifferentiableOn ℂ (fun q : ℂ ↦ q ^ (2 * (n : ℤ) - 1)) U :=
    fun q hq ↦ (differentiableAt_id.zpow (Or.inl (hq_ne q hq))).differentiableWithinAt
  have h1 := differentiableOn_qPochhammer_of_differentiableOn hid (hid.pow 2) n
  have h2 := differentiableOn_qPochhammer_of_differentiableOn (hid.pow 3) (hid.pow 2) n
  have h3 := differentiableOn_qPochhammer_of_differentiableOn ((hid.pow 2).neg) (hid.pow 2) n
  have h4 := differentiableOn_qPochhammer_of_differentiableOn (hid.pow 2) (hid.pow 2) n
  have h5 := differentiableOn_qPochhammer_of_differentiableOn hp_34 (hid.pow 2) n
  have h6 := differentiableOn_qPochhammer_of_differentiableOn (hid.pow (2 * n + 2)) (hid.pow 2) n
  have h7 := differentiableOn_qPochhammer_of_differentiableOn hp_inv (hid.pow 4) n
  have h8 := differentiableOn_qPochhammer_of_differentiableOn hid (hid.pow 4) n
  have h9 := differentiableOn_qPochhammer_of_differentiableOn (hid.pow 2) (hid.pow 4) n
  have h10 := differentiableOn_qPochhammer_of_differentiableOn (hid.pow 6) (hid.pow 4) n
  have hden1_ne : ∀ q ∈ U,
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 2 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n *
        TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) n ≠ 0 := by
    intro q hq
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ?_) (pow_ne_zero 3 ?_)) ?_) ?_
    · rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
      have hlt : ‖(-q ^ 2) * (q ^ 2) ^ j‖ < 1 := by
        rw [neg_mul, norm_neg, ← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ hq.1.le hq.2 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    · rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
      have hlt : ‖(q ^ 2) * (q ^ 2) ^ j‖ < 1 := by
        rw [← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ hq.1.le hq.2 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    · rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
      have ha : q ^ (3 - 4 * (n : ℤ)) * (q ^ 2) ^ j =
          q ^ (2 * (1 - 2 * (n : ℤ) + (j : ℤ)) + 1) := by
        rw [← pow_mul, ← zpow_natCast q (2 * j), ← zpow_add₀ (hq_ne q hq)]
        congr 1; push_cast; ring
      rw [ha] at hj
      exact odd_zpow_ne_one_disk hq.1 hq.2 _ hj
    · rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
      have hlt : ‖q ^ (2 * n + 2) * (q ^ 2) ^ j‖ < 1 := by
        rw [← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ hq.1.le hq.2 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hden2_ne : ∀ q ∈ U,
      TauCeti.qPochhammer (q ^ 2) (q ^ 4) n * TauCeti.qPochhammer (q ^ 6) (q ^ 4) n ≠ 0 := by
    intro q hq
    refine mul_ne_zero ?_ ?_
    · rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
      have hlt : ‖q ^ 2 * (q ^ 4) ^ j‖ < 1 := by
        rw [← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ hq.1.le hq.2 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    · rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
      have hlt : ‖q ^ 6 * (q ^ 4) ^ j‖ < 1 := by
        rw [← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ hq.1.le hq.2 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hnum_poly : DifferentiableOn ℂ (fun q : ℂ ↦ ramanujan64NumPoly n q) U := by
    have heq : (fun q : ℂ ↦ ramanujan64NumPoly n q) = fun q : ℂ ↦
        (1 - q ^ (2 * (n : ℤ) - 1)) *
          (3 * q ^ (10 * n + 3) + 3 * q ^ (8 * n + 2) - q ^ (6 * n + 3) + 2 * q ^ (6 * n + 1) -
            3 * q ^ (4 * n + 2) - 3 * q ^ (2 * n + 1) - 1) :=
      funext fun q ↦ ramanujan64NumPoly_def n q
    rw [heq]
    exact ((differentiableOn_const 1).sub hp_21).mul
      ((((((((differentiableOn_const _).mul (hid.pow _)).add
        ((differentiableOn_const _).mul (hid.pow _))).sub
        (hid.pow _)).add
        ((differentiableOn_const _).mul (hid.pow _))).sub
        ((differentiableOn_const _).mul (hid.pow _))).sub
        ((differentiableOn_const _).mul (hid.pow _))).sub
        (differentiableOn_const 1))
  have hden_poly : DifferentiableOn ℂ (fun q : ℂ ↦ ramanujan64DenPoly n q) U := by
    have heq : (fun q : ℂ ↦ ramanujan64DenPoly n q) = fun q : ℂ ↦ (1 + q ^ (2 * n + 1)) ^ 2 :=
      funext fun q ↦ ramanujan64DenPoly_def n q
    rw [heq]
    exact ((differentiableOn_const 1).add (hid.pow _)).pow 2
  have hden_poly_ne : ∀ q ∈ U, ramanujan64DenPoly n q ≠ 0 := by
    intro q hq
    rw [ramanujan64DenPoly_def]
    refine pow_ne_zero 2 fun h ↦ ?_
    have heq : q ^ (2 * n + 1) = -1 := by linear_combination h
    have hlt : ‖q ^ (2 * n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ hq.1.le hq.2 (by omega)
    rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hdiv1 := ((h1.pow 4).mul h2).div ((((h3.pow 2).mul (h4.pow 3)).mul h5).mul h6) hden1_ne
  have hdiv2 := (h7.mul h8).div (h9.mul h10) hden2_ne
  have hdiv3 := hnum_poly.div hden_poly hden_poly_ne
  exact (((((differentiableOn_const _).mul hp_pow).mul hdiv1).mul hdiv2).mul hdiv3).congr
    fun q _ ↦ ramanujan64Term_def n q

private lemma differentiableOn_tsum_puncturedUnitDisk {f : ℕ → ℂ → ℂ}
    (hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (f n) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1})
    (hf_bound : ∀ {r R : ℝ}, 0 < r → R < 1 →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ (n : ℕ) {q : ℂ}, r ≤ ‖q‖ → ‖q‖ ≤ R → ‖f n q‖ ≤ M n) :
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, f n q) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := by
  intro q₀ hq₀
  let r : ℝ := ‖q₀‖ / 2
  let R : ℝ := (‖q₀‖ + 1) / 2
  have hr0 : 0 < r := half_pos hq₀.1
  have hR1 : R < 1 := by dsimp only [R]; linarith [hq₀.2]
  let V : Set ℂ := {q : ℂ | r < ‖q‖ ∧ ‖q‖ < R}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hq₀V : q₀ ∈ V := ⟨by dsimp only [r]; linarith [hq₀.1], by dsimp only [R]; linarith [hq₀.2]⟩
  have hVU : V ⊆ {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := fun q hq ↦
    ⟨lt_trans hr0 hq.1, lt_trans hq.2 hR1⟩
  obtain ⟨M, hM, hbound⟩ := hf_bound hr0 hR1
  have hdiffV : DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, f n q) V :=
    Complex.differentiableOn_tsum_of_summable_norm hM
      (fun n ↦ (hf_diff n).mono hVU) hV_open
      fun n q hq ↦ hbound n (le_of_lt hq.1) (le_of_lt hq.2)
  exact ((hdiffV q₀ hq₀V).differentiableAt (hV_open.mem_nhds hq₀V)).differentiableWithinAt

/-- Campbell's $q$-analogue of Ramanujan's $-1/4$ series for $\pi$ (`\label{qnegquarttheorem}`,
Section 3, lines 708--723), valid for all complex $q$ in the punctured open unit disk
$0 < \lVert q \rVert < 1$:
$$\sum_{n=0}^{\infty} (-1)^n q^{3(n-1)(n+1)}
\left[\begin{matrix} q \\ -q^2, -q^2, q^2, q^2, q^2, -q^3, -q^3 \end{matrix}
\;\middle|\; q^2\right]_n [q, q^3 \mid q^4]_n \, \rho(n, q)
= \frac{(q-1)(q+1)^3}{q^3}
\left[\begin{matrix} q, q \\ q^2, q^3 \end{matrix} \;\middle|\; q^2\right]_{1/2}.$$ -/
theorem theorem_qnegquarttheorem {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ramanujanNegQuartTerm n q)
      ((q - 1) * (q + 1) ^ 3 / q ^ 3 * rhsRatioTwo q) := by
  let U : Set ℂ := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}
  have hbound_annulus : ∀ {r R : ℝ}, 0 < r → R < 1 →
      ∃ M : ℕ → ℝ, Summable M ∧
        ∀ (n : ℕ) {z : ℂ}, r ≤ ‖z‖ → ‖z‖ ≤ R → ‖ramanujanNegQuartTerm n z‖ ≤ M n := by
    intro r R hr0 hR1
    by_cases hrR : r ≤ R
    · obtain ⟨C, B, _, hB, hbound⟩ := norm_ramanujanNegQuartTerm_annulus_le hr0 hrR hR1
      have hR0 : 0 < R := lt_of_lt_of_le hr0 hrR
      exact ⟨fun n ↦ C * (B ^ n * R ^ (3 * n ^ 2)),
        (summable_pow_mul_rpow_three_sq hR0 hR1 hB).mul_left C,
        fun n z hzr hzR ↦ (hbound n hzr hzR).trans_eq (by ring)⟩
    · exact ⟨fun _ ↦ 0, summable_zero, fun n z hzr hzR ↦ absurd (hzr.trans hzR) hrR⟩
  have hLHS_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, ramanujanNegQuartTerm n z) U :=
    differentiableOn_tsum_puncturedUnitDisk differentiableOn_ramanujanNegQuartTerm hbound_annulus
  have hRHS_diff :
      DifferentiableOn ℂ (fun z : ℂ ↦ (z - 1) * (z + 1) ^ 3 / z ^ 3 * rhsRatioTwo z) U := by
    have hrat : DifferentiableOn ℂ (fun z : ℂ ↦ (z - 1) * (z + 1) ^ 3 / z ^ 3) U :=
      (((differentiableOn_id.sub (differentiableOn_const 1)).mul
        ((differentiableOn_id.add (differentiableOn_const 1)).pow 3)).div
        (differentiableOn_id.pow 3)
        fun z hz ↦ pow_ne_zero 3 (norm_pos_iff.mp hz.1))
    exact hrat.mul (differentiableOn_rhsRatioTwo.mono fun z hz ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hz.2)
  have hEq_real : ∀ t : ℝ, 0 < t → t < 1 →
      (∑' n : ℕ, ramanujanNegQuartTerm n (t : ℂ)) =
        ((t : ℂ) - 1) * ((t : ℂ) + 1) ^ 3 / (t : ℂ) ^ 3 * rhsRatioTwo (t : ℂ) := by
    intro t ht0 ht1
    have hG := (hasSum_ramanujanG_zero ht0 ht1).mul_left (-((t : ℂ) - 1) / ((t : ℂ) + 1))
    have hG_congr :
        HasSum (fun n : ℕ ↦ ramanujanNegQuartTerm n (t : ℂ))
          ((-((t : ℂ) - 1) / ((t : ℂ) + 1)) * ramanujanG 0 (1 / 2) ((t ^ 2 : ℝ) : ℂ)) :=
      hG.congr_fun fun n ↦ ramanujanNegQuartTerm_eq_G_zero ht0 ht1 n
    rw [hG_congr.tsum_eq, ramanujanG_zero_one_half_eq ht0 ht1]
  have htsum_eq := eqOn_puncturedUnitDisk_of_eqOn_Ioo hLHS_diff hRHS_diff hEq_real hq0 hq1
  obtain ⟨M, hM, hbound⟩ := hbound_annulus (half_pos hq0) (by linarith : (‖q‖ + 1) / 2 < 1)
  have hsum : Summable (fun n : ℕ ↦ ramanujanNegQuartTerm n q) :=
    Summable.of_norm_bounded hM fun n ↦ hbound n (by linarith) (by linarith)
  rw [← htsum_eq]
  exact hsum.hasSum

/-- Campbell's $q$-analogue of Ramanujan's $1/64$ series for $\pi$ (`\label{q64theorem}`,
Section 3, lines 858--878), valid for all complex $q$ in the punctured open unit disk
$0 < \lVert q \rVert < 1$:
$$\sum_{n=0}^{\infty} (-1)^n q^{(n-1)(3n+5)}
\left[\begin{matrix} q, q, q, q, q^3 \\ -q^2, -q^2, q^2, q^2, q^2, q^{3-4n}, q^{2n+2} \end{matrix}
\;\middle|\; q^2\right]_n
\left[\begin{matrix} q^{-1}, q \\ q^2, q^6 \end{matrix} \;\middle|\; q^4\right]_n
\frac{\rho_1(n, q)}{\rho_2(n, q)}
= \frac{(q-1)^2(q+1)^2}{q^6}
\left[\begin{matrix} q, q \\ q^2, q^3 \end{matrix} \;\middle|\; q^2\right]_{1/2}.$$ -/
theorem theorem_q64theorem {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ramanujan64Term n q)
      ((q - 1) ^ 2 * (q + 1) ^ 2 / q ^ 6 * rhsRatioTwo q) := by
  let U : Set ℂ := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}
  have hbound_annulus : ∀ {r R : ℝ}, 0 < r → R < 1 →
      ∃ M : ℕ → ℝ, Summable M ∧
        ∀ (n : ℕ) {z : ℂ}, r ≤ ‖z‖ → ‖z‖ ≤ R → ‖ramanujan64Term n z‖ ≤ M n := by
    intro r R hr0 hR1
    by_cases hrR : r ≤ R
    · obtain ⟨C, B, _, hB, hbound⟩ := norm_ramanujan64Term_annulus_le hr0 hrR hR1
      have hR0 : 0 < R := lt_of_lt_of_le hr0 hrR
      exact ⟨fun n ↦ C * (B ^ n * R ^ (3 * n ^ 2)),
        (summable_pow_mul_rpow_three_sq hR0 hR1 hB).mul_left C,
        fun n z hzr hzR ↦ (hbound n hzr hzR).trans_eq (by ring)⟩
    · exact ⟨fun _ ↦ 0, summable_zero, fun n z hzr hzR ↦ absurd (hzr.trans hzR) hrR⟩
  have hLHS_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, ramanujan64Term n z) U :=
    differentiableOn_tsum_puncturedUnitDisk differentiableOn_ramanujan64Term hbound_annulus
  have hRHS_diff :
      DifferentiableOn ℂ (fun z : ℂ ↦ (z - 1) ^ 2 * (z + 1) ^ 2 / z ^ 6 * rhsRatioTwo z) U := by
    have hrat : DifferentiableOn ℂ (fun z : ℂ ↦ (z - 1) ^ 2 * (z + 1) ^ 2 / z ^ 6) U :=
      ((((differentiableOn_id.sub (differentiableOn_const 1)).pow 2).mul
        ((differentiableOn_id.add (differentiableOn_const 1)).pow 2)).div
        (differentiableOn_id.pow 6)
        fun z hz ↦ pow_ne_zero 6 (norm_pos_iff.mp hz.1))
    exact hrat.mul (differentiableOn_rhsRatioTwo.mono fun z hz ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hz.2)
  have hEq_real : ∀ t : ℝ, 0 < t → t < 1 →
      (∑' n : ℕ, ramanujan64Term n (t : ℂ)) =
        ((t : ℂ) - 1) ^ 2 * ((t : ℂ) + 1) ^ 2 / (t : ℂ) ^ 6 * rhsRatioTwo (t : ℂ) := by
    intro t ht0 ht1
    have hH := (hasSum_ramanujanH_zero ht0 ht1).mul_left
      (-((t : ℂ) - 1) ^ 2 / ((t : ℂ) ^ 3 * ((t : ℂ) + 1) ^ 2))
    have hH_congr :
        HasSum (fun n : ℕ ↦ ramanujan64Term n (t : ℂ))
          ((-((t : ℂ) - 1) ^ 2 / ((t : ℂ) ^ 3 * ((t : ℂ) + 1) ^ 2)) *
            ramanujanG 0 (1 / 2) ((t ^ 2 : ℝ) : ℂ)) :=
      hH.congr_fun fun n ↦ ramanujan64Term_eq_H_zero ht0 ht1 n
    rw [hH_congr.tsum_eq, ramanujanG_zero_one_half_eq_thm2 ht0 ht1]
  have htsum_eq := eqOn_puncturedUnitDisk_of_eqOn_Ioo hLHS_diff hRHS_diff hEq_real hq0 hq1
  obtain ⟨M, hM, hbound⟩ := hbound_annulus (half_pos hq0) (by linarith : (‖q‖ + 1) / 2 < 1)
  have hsum : Summable (fun n : ℕ ↦ ramanujan64Term n q) :=
    Summable.of_norm_bounded hM fun n ↦ hbound n (by linarith) (by linarith)
  rw [← htsum_eq]
  exact hsum.hasSum

end RamanujanMainTheorems

end Papers.arxiv_2509_05897
