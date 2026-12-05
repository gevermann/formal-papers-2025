module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, "Refined
   enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths",
   arXiv:2501.09208v2, https://arxiv.org/abs/2501.09208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09208.LagrangeInversion

/-!
# Straight-Shape Coefficient Extractions (Section 5: Lemmas 12–14)

This file formalizes Section 5 (Lemmas 12, 13, and 14) of Christian Krattenthaler's
*Refined enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths*
(`arXiv:2501.09208v2`), extracting `[z^n]` from each of the three summands in Proposition 9
over any field `K` of characteristic zero.

## Main declarations

* `Papers.arxiv_2501_09208.straightTriples`, `Papers.arxiv_2501_09208.mem_straightTriples`:
  index set `{(c, d, e) | c + d + 2 * e + t = n}`.
* `Papers.arxiv_2501_09208.coeff_trinom_product`,
  `Papers.arxiv_2501_09208.coeff_sub_trinom_zpow_div`,
  `Papers.arxiv_2501_09208.coeff_X_mul_trinom_zpow_div_one_add`: general Laurent-series
  coefficient extraction helpers reused in Section 8.
* `Papers.arxiv_2501_09208.beta_alt_sum`, `Papers.arxiv_2501_09208.alt_sum_div_fact`:
  elementary partial-fraction summation identities evaluating the inner sums of Lemma 13.
* `Papers.arxiv_2501_09208.coeff_U0_pow`: Lemma 12 (`\TL`).
* `Papers.arxiv_2501_09208.coeff_straight_term2`: Lemma 13 (`\TM`).
* `Papers.arxiv_2501_09208.coeff_straight_term3`: Lemma 14 (`\TN`).

## Source correspondence

In `main.tex`:
* Section 5, Lemma 12 (`\TL`): `coeff_U0_pow`.
* Section 5, Lemma 13 (`\TM`): `coeff_straight_term2`.
* Section 5, Lemma 14 (`\TN`): `coeff_straight_term3`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Index set `straightTriples` and Laurent/power-series expansion helpers -/

/-- Finite set of triples `(c, d, e)` of natural numbers satisfying `c + d + 2 * e + t = n`. -/
@[expose] def straightTriples (n t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).filter
    (fun p ↦ p.1 + p.2.1 + 2 * p.2.2 + t = n)

/-- Membership in `straightTriples n t` characterizes `c + d + 2 * e + t = n`. -/
@[simp, grind =]
theorem mem_straightTriples {n t : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ straightTriples n t ↔ p.1 + p.2.1 + 2 * p.2.2 + t = n := by
  simp only [straightTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega, by omega⟩, h⟩⟩

private theorem single_one_pow {K : Type*} [Field K] (k : ℕ) :
    (single 1 (1 : K) : K⸨X⸩) ^ k = single (k : ℤ) 1 := by
  induction k with
  | zero => simp [HahnSeries.single_zero_one]
  | succ k ih => rw [pow_succ, ih, single_mul_single, mul_one, Nat.cast_succ]

private theorem one_add_C_mul_single_ne_zero {K : Type*} [Field K] (c : K) :
    (1 + HahnSeries.C c * single 1 1 : K⸨X⸩) ≠ 0 := by
  intro h0; have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0; simp [HahnSeries.C_apply] at hc

private theorem C_add_C_mul_single_ne_zero {K : Type*} [Field K] {y α : K}
    (hyα : y ≠ 0 ∨ α ≠ 0) :
    (HahnSeries.C y + HahnSeries.C α * single 1 1 : K⸨X⸩) ≠ 0 := by
  intro h0
  rcases hyα with hy | hα
  · have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
    exact hy (by simpa [HahnSeries.C_apply] using hc)
  · have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 1) h0
    exact hα (by simpa [HahnSeries.C_apply] using hc)

private theorem subst_sum {R : Type*} [CommRing R] {u : R⟦X⟧} (hsub : PowerSeries.HasSubst u)
    {ι : Type*} (s : Finset ι) (f : ι → R⟦X⟧) :
    (∑ i ∈ s, f i).subst u = ∑ i ∈ s, (f i).subst u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.subst_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PowerSeries.subst_add hsub, ih]

private theorem binomialSeries_subst_coe {K : Type*} [Field K] {u : K⟦X⟧}
    (hu0 : PowerSeries.constantCoeff u = 0) (M : ℤ) :
    (((PowerSeries.binomialSeries K M).subst u : K⟦X⟧) : K⸨X⸩) = (1 + (u : K⸨X⸩)) ^ M := by
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
  have hnat (d : ℕ) :
      ((PowerSeries.binomialSeries K (d : ℤ)).subst u : K⟦X⟧) = (1 + u) ^ d := by
    rw [PowerSeries.binomialSeries_nat, PowerSeries.subst_pow hsub, PowerSeries.subst_add hsub,
      PowerSeries.subst_one, PowerSeries.subst_X hsub]
  cases M with
  | ofNat d =>
    rw [Int.ofNat_eq_natCast, hnat d, PowerSeries.coe_pow, PowerSeries.coe_add,
      PowerSeries.coe_one, zpow_natCast]
  | negSucc d =>
    rw [Int.negSucc_eq, show -(↑d + 1 : ℤ) = -((d + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    have hmul : (PowerSeries.binomialSeries K (-((d + 1 : ℕ) : ℤ))).subst u *
        (1 + u) ^ (d + 1) = 1 := by
      rw [← hnat (d + 1), ← PowerSeries.subst_mul hsub, ← PowerSeries.binomialSeries_add,
        neg_add_cancel, PowerSeries.binomialSeries_zero, PowerSeries.subst_one]
    exact eq_inv_of_mul_eq_one_left (by
      simpa only [map_mul, map_pow, map_add, map_one] using
        congrArg (HahnSeries.ofPowerSeries ℤ K) hmul)

private theorem binomialSeries_subst_trunc {K : Type*} [Field K] {u : K⟦X⟧}
    (hu0 : PowerSeries.constantCoeff u = 0) (M : ℤ) (N : ℕ) :
    ∃ Q : K⟦X⟧,
      (PowerSeries.binomialSeries K M).subst u =
        (∑ k ∈ Finset.range (N + 1), PowerSeries.C ((zchoose M (k : ℤ) : ℤ) : K) * u ^ k) +
          u ^ (N + 1) * Q := by
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
  let tail : K⟦X⟧ := PowerSeries.mk fun j ↦ ((zchoose M ((j + (N + 1) : ℕ) : ℤ) : ℤ) : K)
  have hsplit : PowerSeries.binomialSeries K M =
      (∑ k ∈ Finset.range (N + 1),
        PowerSeries.C ((zchoose M (k : ℤ) : ℤ) : K) * PowerSeries.X ^ k) +
        PowerSeries.X ^ (N + 1) * tail := by
    ext k
    rw [map_add, map_sum, PowerSeries.binomialSeries_coeff, PowerSeries.coeff_X_pow_mul']
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero,
      tail, PowerSeries.coeff_mk, zsmul_eq_mul, mul_one, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h1 h2
    · omega
    · simp [zchoose_def]
    · rw [zero_add, zchoose_def, ite_eq_right (by omega), Int.toNat_natCast]; congr 2; omega
    · omega
  refine ⟨tail.subst u, ?_⟩
  rw [hsplit, PowerSeries.subst_add hsub, subst_sum hsub, PowerSeries.subst_mul hsub,
    PowerSeries.subst_pow hsub, PowerSeries.subst_X hsub]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_C, PowerSeries.subst_pow hsub,
      PowerSeries.subst_X hsub]; rfl

private theorem coeff_pow_one_sub_C_mul_X_sq {K : Type*} [Field K] (α : K) (r : ℕ) :
    (1 - HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) ^ r =
      ∑ e ∈ Finset.range (r + 1),
        HahnSeries.C ((((-1 : ℤ) ^ e * (Nat.choose r e : ℤ) : ℤ) : K) * α ^ e) *
          single (2 * (e : ℤ)) 1 := by
  rw [show (1 - HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) =
      -(HahnSeries.C α * single 1 1 ^ 2) + 1 by ring, add_pow]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, mul_pow, ← pow_mul, single_one_pow,
    show ((2 * e : ℕ) : ℤ) = 2 * (e : ℤ) by push_cast; rfl]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]; ring

/-- Coefficient extraction of `(1 + x z)^p * (1 + y z)^q * (1 - α z^2)^r` as a triple sum over
`(c, d, e)` with `c + d + 2 * e = m`. -/
theorem coeff_trinom_product {K : Type*} [Field K] (p q : ℤ) (r m : ℕ) (x y α : K) :
    (((1 + HahnSeries.C x * single 1 1) ^ p * (1 + HahnSeries.C y * single 1 1) ^ q *
      (1 - HahnSeries.C α * single 1 1 ^ 2) ^ r : K⸨X⸩)).coeff (m : ℤ) =
      ∑ cde ∈ straightTriples m 0,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          ((zchoose p cde.1 * zchoose q cde.2.1 * (-1 : ℤ) ^ cde.2.2 *
            (Nat.choose r cde.2.2 : ℤ) : ℤ) : K) := by
  let Px : K⟦X⟧ := (PowerSeries.binomialSeries K p).subst (PowerSeries.C x * PowerSeries.X)
  let Py : K⟦X⟧ := (PowerSeries.binomialSeries K q).subst (PowerSeries.C y * PowerSeries.X)
  have hPx : (Px : K⸨X⸩) = (1 + HahnSeries.C x * single 1 1 : K⸨X⸩) ^ p := by
    rw [binomialSeries_subst_coe (by simp), PowerSeries.coe_mul, PowerSeries.coe_X,
      HahnSeries.ofPowerSeries_C]
  have hPy : (Py : K⸨X⸩) = (1 + HahnSeries.C y * single 1 1 : K⸨X⸩) ^ q := by
    rw [binomialSeries_subst_coe (by simp), PowerSeries.coe_mul, PowerSeries.coe_X,
      HahnSeries.ofPowerSeries_C]
  let F : K⸨X⸩ := ((Px * Py : K⟦X⟧) : K⸨X⸩)
  have hFcoeff (k : ℕ) : F.coeff (k : ℤ) = ∑ c ∈ Finset.range (k + 1),
      (zchoose p (c : ℤ) : K) * x ^ c * ((zchoose q ((k - c : ℕ) : ℤ) : K) * y ^ (k - c)) := by
    rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_natCast,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc1 := congrArg (fun s : K⸨X⸩ ↦ s.coeff (c : ℤ)) hPx
    have hc2 := congrArg (fun s : K⸨X⸩ ↦ s.coeff ((k - c : ℕ) : ℤ)) hPy
    rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_natCast,
      coeff_one_add_C_mul_X_zpow, ite_eq_right (by omega), Int.toNat_natCast] at hc1 hc2
    rw [hc1, hc2]
  rw [show ((1 + HahnSeries.C x * single 1 1 : K⸨X⸩) ^ p *
      (1 + HahnSeries.C y * single 1 1) ^ q) = F by rw [← hPx, ← hPy, ← PowerSeries.coe_mul],
    coeff_pow_one_sub_C_mul_X_sq, Finset.mul_sum, HahnSeries.coeff_sum]
  simp_rw [mul_left_comm F, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    HahnSeries.coeff_mul_single, mul_one]
  let E := (Finset.range (m + 1)).filter (fun e ↦ 2 * e ≤ m)
  have hEeq : ∑ e ∈ Finset.range (r + 1), ((((-1 : ℤ) ^ e * (Nat.choose r e : ℤ) : ℤ) : K) *
      α ^ e) * F.coeff ((m : ℤ) - 2 * (e : ℤ)) =
      ∑ e ∈ E, ((((-1 : ℤ) ^ e * (Nat.choose r e : ℤ) : ℤ) : K) * α ^ e) *
        F.coeff ((m : ℤ) - 2 * (e : ℤ)) := by
    trans ∑ e ∈ Finset.range (max r m + 1), ((((-1 : ℤ) ^ e * (Nat.choose r e : ℤ) : ℤ) : K) *
        α ^ e) * F.coeff ((m : ℤ) - 2 * (e : ℤ))
    · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left r m)))
        fun e _ hnot ↦ by rw [Finset.mem_range, not_lt] at hnot
                          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · refine (Finset.sum_subset (fun e he ↦ by
        simp only [E, Finset.mem_filter, Finset.mem_range] at he ⊢; omega) fun e _ hnot ↦ ?_).symm
      simp only [E, Finset.mem_filter, Finset.mem_range, not_and] at hnot
      have hgt : m < 2 * e := by by_contra hle; exact hnot (by omega) (by omega)
      rw [PowerSeries.coeff_coe, ite_eq_left (by omega), mul_zero]
  rw [hEeq, show (∑ e ∈ E, ((((-1 : ℤ) ^ e * (Nat.choose r e : ℤ) : ℤ) : K) * α ^ e) *
        F.coeff ((m : ℤ) - 2 * (e : ℤ))) =
      ∑ e ∈ E, ∑ c ∈ Finset.range (m - 2 * e + 1),
        x ^ c * y ^ (m - 2 * e - c) * α ^ e *
          ((zchoose p c * zchoose q ((m - 2 * e - c : ℕ) : ℤ) * (-1 : ℤ) ^ e *
            (Nat.choose r e : ℤ) : ℤ) : K) by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he' : 2 * e ≤ m := (Finset.mem_filter.mp he).2
      rw [show (m : ℤ) - 2 * (e : ℤ) = ((m - 2 * e : ℕ) : ℤ) by omega, hFcoeff, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by push_cast; ring, Finset.sum_sigma']
  refine Finset.sum_bij (fun s _ ↦ (s.2, m - 2 * s.1 - s.2, s.1))
    (fun s hs ↦ by
      simp only [E, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hs
      rw [mem_straightTriples]; dsimp; omega)
    (fun ⟨e₁, c₁⟩ _ ⟨e₂, c₂⟩ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq; exact Sigma.ext heq.2.2 (heq_of_eq heq.1))
    (fun ⟨c, d, e⟩ hmem ↦ by
      rw [mem_straightTriples] at hmem; dsimp at hmem
      refine ⟨⟨e, c⟩, ?_, by simp [show m - 2 * e - c = d by omega]⟩
      simp only [E, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]; omega)
    (fun _ _ ↦ rfl)

private theorem sub_trinom_zpow_div_eq_coe {K : Type*} [Field K] (A B : ℤ) (m : ℕ)
    {y α : K} (hyα : y ≠ 0 ∨ α ≠ 0) :
    ∃ Q : K⟦X⟧,
      ((((1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ A -
        (1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ B) /
        (HahnSeries.C y + HahnSeries.C α * single 1 1) : K⸨X⸩)) =
      (((∑ k ∈ Finset.Icc 1 m,
          PowerSeries.C ((zchoose A (k : ℤ) - zchoose B (k : ℤ) : ℤ) : K) *
            (PowerSeries.X ^ k * (PowerSeries.C y + PowerSeries.C α * PowerSeries.X) ^ (k - 1))) +
        PowerSeries.X ^ (m + 1) * Q : K⟦X⟧) : K⸨X⸩) := by
  let L : K⟦X⟧ := PowerSeries.C y + PowerSeries.C α * PowerSeries.X
  let u : K⟦X⟧ := PowerSeries.X * L
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have h1u : (1 + (u : K⸨X⸩)) =
      1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2 := by
    simp only [u, L, map_mul, map_add, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C, pow_two]; ring
  obtain ⟨QA, hQA⟩ := binomialSeries_subst_trunc (K := K) hu0 A m
  obtain ⟨QB, hQB⟩ := binomialSeries_subst_trunc (K := K) hu0 B m
  let S : K⟦X⟧ := ∑ k ∈ Finset.Icc 1 m,
    PowerSeries.C ((zchoose A (k : ℤ) - zchoose B (k : ℤ) : ℤ) : K) *
      (PowerSeries.X ^ k * L ^ (k - 1))
  refine ⟨L ^ m * (QA - QB), ?_⟩
  have hsum_diff :
      (∑ k ∈ Finset.range (m + 1), PowerSeries.C ((zchoose A (k : ℤ) : ℤ) : K) * u ^ k) -
      (∑ k ∈ Finset.range (m + 1), PowerSeries.C ((zchoose B (k : ℤ) : ℤ) : K) * u ^ k) =
      L * S := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zchoose_zero_right, Int.cast_one, map_one, pow_zero, mul_one,
      sub_self, add_zero, S, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by simp only [Finset.mem_range] at hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hk; omega),
        by simp only [Finset.mem_Icc] at hk; omega⟩)
      (fun j _ ↦ by
        simp only [u, mul_pow, Nat.add_sub_cancel, Int.cast_sub, map_sub, pow_succ L j]; ring)
  have hdiff_ps : (PowerSeries.binomialSeries K A).subst u -
      (PowerSeries.binomialSeries K B).subst u =
      L * (S + PowerSeries.X ^ (m + 1) * (L ^ m * (QA - QB))) := by
    have hu_pow : u ^ (m + 1) = L * (PowerSeries.X ^ (m + 1) * L ^ m) := by
      simp only [u, mul_pow, pow_succ L m]; ring
    rw [hQA, hQB, add_sub_add_comm, hsum_diff, ← mul_sub, hu_pow]; ring
  rw [← h1u, ← binomialSeries_subst_coe hu0 A, ← binomialSeries_subst_coe hu0 B,
    ← map_sub, hdiff_ps, map_mul, show (L : K⸨X⸩) = HahnSeries.C y + HahnSeries.C α * single 1 1 by
      simp [L, HahnSeries.ofPowerSeries_C],
    mul_div_cancel_left₀ _ (C_add_C_mul_single_ne_zero hyα)]

/-- Partial-fraction expansion of `((1 + y z + α z^2)^A - (1 + y z + α z^2)^B) / (y + α z)`:
the `k = 0` terms cancel, so no negative power of `y + α z` appears and the `[z^m]` coefficient
extracts as a finite sum over `k ∈ [1, m]`. -/
theorem coeff_sub_trinom_zpow_div {K : Type*} [Field K] (A B : ℤ) (m : ℕ)
    {y α : K} (hyα : y ≠ 0 ∨ α ≠ 0) :
    ((((1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ A -
      (1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ B) /
      (HahnSeries.C y + HahnSeries.C α * single 1 1) : K⸨X⸩)).coeff (m : ℤ) =
      ∑ k ∈ Finset.Icc 1 m,
        ((zchoose A (k : ℤ) - zchoose B (k : ℤ) : ℤ) : K) *
          ((single 1 1 ^ k *
            (HahnSeries.C y + HahnSeries.C α * single 1 1) ^ (k - 1) : K⸨X⸩)).coeff (m : ℤ) := by
  obtain ⟨Q, hQ⟩ := sub_trinom_zpow_div_eq_coe (K := K) A B m hyα
  rw [hQ, map_add, HahnSeries.coeff_add, map_sum, HahnSeries.coeff_sum, PowerSeries.coeff_coe,
    ite_eq_right (by omega), Int.natAbs_natCast, PowerSeries.coeff_X_pow_mul',
    ite_eq_right (by omega), add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [map_mul, map_pow, map_add, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- Expansion of `[z^m] (z * (1 + y z + α z^2)^M / (1 + y z))` for any integer `M : ℤ` via
`1 + y z + α z^2 = (1 + y z) * (1 + α z^2 / (1 + y z))`. -/
theorem coeff_X_mul_trinom_zpow_div_one_add {K : Type*} [Field K] (M : ℤ) (m : ℕ) (y α : K) :
    ((single 1 1 *
      (1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ M /
      (1 + HahnSeries.C y * single 1 1) : K⸨X⸩)).coeff (m : ℤ) =
      ∑ e ∈ Finset.range (m + 1),
        (zchoose M (e : ℤ) : K) * α ^ e *
          ((single 1 1 ^ (2 * e + 1) *
            (1 + HahnSeries.C y * single 1 1) ^ (M - 1 - e) : K⸨X⸩)).coeff (m : ℤ) := by
  let invY : K⟦X⟧ := invOneSubMulX (-y)
  let Y : K⸨X⸩ := 1 + HahnSeries.C y * single 1 1
  have hY_ne : Y ≠ 0 := one_add_C_mul_single_ne_zero y
  have hinvY_coe : (invY : K⸨X⸩) = Y⁻¹ := by
    simpa [Y, map_neg, neg_mul, sub_neg_eq_add, one_div] using invOneSubMulX_coe (K := K) (-y)
  let v : K⟦X⟧ := PowerSeries.C α * PowerSeries.X ^ 2 * invY
  have hv0 : PowerSeries.constantCoeff v = 0 := by simp [v]
  have hv_coe : (v : K⸨X⸩) = HahnSeries.C α * single 1 1 ^ 2 * Y⁻¹ := by
    simp [v, HahnSeries.ofPowerSeries_C, hinvY_coe]
  have hW : (1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) =
      Y * (1 + (v : K⸨X⸩)) := by
    rw [hv_coe, mul_add, mul_one, mul_comm (HahnSeries.C α * single 1 1 ^ 2), ← mul_assoc,
      mul_inv_cancel₀ hY_ne, one_mul]
  obtain ⟨Q, hQ⟩ := binomialSeries_subst_trunc (K := K) hv0 M m
  have hmain : (single 1 1 *
      (1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ M / Y : K⸨X⸩) =
      (∑ e ∈ Finset.range (m + 1),
        HahnSeries.C ((zchoose M (e : ℤ) : K) * α ^ e) *
          (single 1 1 ^ (2 * e + 1) * Y ^ (M - 1 - e))) +
      single 1 1 * Y ^ (M - 1) * ((v ^ (m + 1) * Q : K⟦X⟧) : K⸨X⸩) := by
    rw [show (single 1 1 * (1 + HahnSeries.C y * single 1 1 +
          HahnSeries.C α * single 1 1 ^ 2) ^ M / Y : K⸨X⸩) =
        single 1 1 * Y ^ (M - 1) * (1 + (v : K⸨X⸩)) ^ M by
      rw [hW, mul_zpow, div_eq_mul_inv, zpow_sub_one₀ hY_ne]; ring,
      ← binomialSeries_subst_coe hv0 M, hQ, map_add, mul_add, map_sum, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_mul, map_pow, HahnSeries.ofPowerSeries_C, hv_coe, mul_pow, mul_pow, ← pow_mul,
      inv_pow, ← zpow_natCast Y e, ← zpow_neg, ← map_pow HahnSeries.C α e, map_mul,
      show Y ^ (M - 1 - e) = Y ^ (M - 1) * Y ^ (-(e : ℤ)) by rw [← zpow_add₀ hY_ne]; rfl,
      pow_succ' (single 1 (1 : K) : K⸨X⸩) (2 * e)]; ring
  change (single 1 1 * (1 + HahnSeries.C y * single 1 1 +
    HahnSeries.C α * single 1 1 ^ 2) ^ M / Y : K⸨X⸩).coeff (m : ℤ) = _
  rw [hmain, HahnSeries.coeff_add]
  have hps_y : ∃ R : K⟦X⟧, Y ^ (M - 1) = (R : K⸨X⸩) := by
    cases M - 1 with
    | ofNat d => exact ⟨(1 + PowerSeries.C y * PowerSeries.X) ^ d, by
        simp [Y, HahnSeries.ofPowerSeries_C]⟩
    | negSucc d =>
      exact ⟨invY ^ (d + 1), by
        rw [Int.negSucc_eq, show -(↑d + 1 : ℤ) = -((d + 1 : ℕ) : ℤ) by omega,
          zpow_neg, zpow_natCast, map_pow, hinvY_coe, inv_pow]⟩
  obtain ⟨R, hR⟩ := hps_y
  rw [hR, ← PowerSeries.coe_X, ← PowerSeries.coe_mul, ← PowerSeries.coe_mul,
    show PowerSeries.X * R * (v ^ (m + 1) * Q) = PowerSeries.X ^ (m + 1) * (PowerSeries.X * R *
        (PowerSeries.X ^ (m + 1) * (PowerSeries.C α * invY) ^ (m + 1) * Q)) by
      simp only [v, mul_pow, ← pow_mul, two_mul, pow_add]; ring,
    PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_natCast,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, PowerSeries.coe_X]

/-! ### Section 5, Lemma 12 (`\TL`) -/

/-- **Lemma 12 (`\TL`)**: for `n ≥ 1` and any `t : ℕ`, `x : K`,
`[z^n] (z / (1 - x z))^t = C(n - 1, t - 1) * x^(n - t)`. -/
theorem coeff_U0_pow {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (t : ℕ) (x : K) :
    (((single 1 1 / (1 - HahnSeries.C x * single 1 1) : K⸨X⸩) ^ t)).coeff (n : ℤ) =
      (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : K) * x ^ (n - t) := by
  cases t with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_sub, zchoose_of_neg (by omega : (-1 : ℤ) < 0),
      Int.cast_zero, zero_mul, HahnSeries.coeff_one]
    rw [ite_eq_right (by omega)]
  | succ t' =>
    have hpow : ((single 1 1 / (1 - HahnSeries.C x * single 1 1) : K⸨X⸩) ^ (t' + 1)) =
        single ((t' + 1 : ℕ) : ℤ) 1 *
          (1 + HahnSeries.C (-x) * single 1 1) ^ (-((t' + 1 : ℕ) : ℤ)) := by
      rw [div_pow, div_eq_mul_inv, single_one_pow, zpow_neg, zpow_natCast]
      simp only [map_neg, neg_mul, sub_eq_add_neg]
    rw [hpow, HahnSeries.coeff_single_mul, one_mul, coeff_one_add_C_mul_X_zpow]
    by_cases hlt : n < t' + 1
    · rw [ite_eq_left (by omega), show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
        show ((t' + 1 : ℕ) : ℤ) - 1 = (t' : ℤ) by omega, zchoose_natCast_natCast,
        Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rw [ite_eq_right (by omega)]
      set k : ℕ := n - (t' + 1)
      have hneg := zchoose_neg_upper t' k
      rw [show -(t' + 1 : ℤ) = -((t' + 1 : ℕ) : ℤ) by push_cast; rfl] at hneg
      rw [show (n : ℤ) - ((t' + 1 : ℕ) : ℤ) = (k : ℤ) by omega, Int.toNat_natCast, hneg,
        show t' + k = n - 1 by omega, Nat.choose_symm_of_eq_add (by omega : n - 1 = k + t'),
        show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
        show ((t' + 1 : ℕ) : ℤ) - 1 = (t' : ℤ) by omega, zchoose_natCast_natCast]
      push_cast; rw [neg_eq_neg_one_mul x, mul_pow]
      have hsq : ((-1 : K) ^ k) * ((-1 : K) ^ k) = 1 := by rw [← mul_pow]; norm_num
      calc ((-1 : K) ^ k * (Nat.choose (n - 1) t' : K)) * ((-1 : K) ^ k * x ^ k)
          = (Nat.choose (n - 1) t' : K) * (((-1 : K) ^ k) * ((-1 : K) ^ k)) * x ^ k := by ring
        _ = (Nat.choose (n - 1) t' : K) * x ^ k := by rw [hsq, mul_one]

/-! ### Elementary partial-fraction inner sums and Section 5, Lemma 13 (`\TM`) -/

private theorem nat_choose_rat_eq {n k : ℕ} (h : k ≤ n) :
    (Nat.choose n k : ℚ) =
      (n.factorial : ℚ) / ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) := by
  have hf : (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  field_simp [(by positivity : (k.factorial : ℚ) ≠ 0),
    (by positivity : ((n - k).factorial : ℚ) ≠ 0)]; linarith [hf]

private theorem fact_eq_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
  have : m = (m - 1) + 1 := by omega
  conv_lhs => rw [this, Nat.factorial_succ]
  push_cast; rw [Nat.cast_sub hm]; ring

private theorem zchoose_sub_one_rat {a : ℕ} (ha : 1 ≤ a) (c : ℕ) :
    (zchoose ((a : ℤ) - 1) (c : ℤ) : ℚ) =
      ((a - 1).factorial : ℚ) * invFact c * invFact ((a : ℤ) - 1 - c) := by
  have hz := zchoose_eq_factorial_mul_invFact (by omega : (0 : ℤ) ≤ (a : ℤ) - 1) (c : ℤ)
  rwa [show ((a : ℤ) - 1).toNat = a - 1 by omega] at hz

private theorem nat_choose_eq_fact_invFact (n k : ℕ) :
    (Nat.choose n k : ℚ) = (n.factorial : ℚ) * invFact k * invFact ((n : ℤ) - k) := by
  simpa only [zchoose_natCast_natCast, Int.toNat_natCast, Int.cast_natCast] using
    zchoose_eq_factorial_mul_invFact (by omega : (0 : ℤ) ≤ (n : ℤ)) (k : ℤ)

private theorem zchoose_neg_one_rat (c : ℕ) : (zchoose (-1) (c : ℤ) : ℚ) = (-1 : ℚ) ^ c := by
  have h0 := zchoose_neg_upper 0 c
  simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one] at h0; exact_mod_cast h0

/-- Beta-integral alternating sum identity:
`∑_{j=0}^{N} (-1)^j / ((c + 1 + j) * j! * (N - j)!) = c! / (c + N + 1)!`. -/
theorem beta_alt_sum (c N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
      (-1 : ℚ) ^ j / (((c + 1 + j : ℕ) : ℚ) * (j.factorial : ℚ) * ((N - j).factorial : ℚ)) =
      (c.factorial : ℚ) / ((c + N + 1).factorial : ℚ) := by
  suffices h : ∀ (N c : ℕ),
      ∑ j ∈ Finset.range (N + 1),
        (-1 : ℚ) ^ j * (Nat.choose N j : ℚ) / ((c + 1 + j : ℕ) : ℚ) =
        (c.factorial : ℚ) * (N.factorial : ℚ) / ((c + N + 1).factorial : ℚ) by
    refine mul_right_cancel₀ (by positivity : (N.factorial : ℚ) ≠ 0) ?_
    rw [Finset.sum_mul, show (c.factorial : ℚ) / ((c + N + 1).factorial : ℚ) * (N.factorial : ℚ) =
      (c.factorial : ℚ) * (N.factorial : ℚ) / ((c + N + 1).factorial : ℚ) by ring, ← h N c]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [nat_choose_rat_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    field_simp [(by positivity : (j.factorial : ℚ) ≠ 0),
      (by positivity : ((N - j).factorial : ℚ) ≠ 0),
      (by positivity : ((c + 1 + j : ℕ) : ℚ) ≠ 0)]
  intro N; induction N with
  | zero =>
    intro c
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_self,
      Nat.cast_one, mul_one, add_zero, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_mul]
    field_simp [(by positivity : (c.factorial : ℚ) ≠ 0),
      (by positivity : ((c + 1 : ℕ) : ℚ) ≠ 0)]
  | succ N ih =>
    intro c
    have hsplit :
        ∑ j ∈ Finset.range (N + 2),
          (-1 : ℚ) ^ j * (Nat.choose (N + 1) j : ℚ) / ((c + 1 + j : ℕ) : ℚ) =
        (∑ j ∈ Finset.range (N + 1),
          (-1 : ℚ) ^ j * (Nat.choose N j : ℚ) / ((c + 1 + j : ℕ) : ℚ)) -
        (∑ j ∈ Finset.range (N + 1),
          (-1 : ℚ) ^ j * (Nat.choose N j : ℚ) / (((c + 1) + 1 + j : ℕ) : ℚ)) := by
      rw [Finset.sum_range_succ' (fun j ↦ (-1 : ℚ) ^ j * (Nat.choose (N + 1) j : ℚ) /
            ((c + 1 + j : ℕ) : ℚ)) (N + 1),
        Finset.sum_range_succ' (fun j ↦ (-1 : ℚ) ^ j * (Nat.choose N j : ℚ) /
            ((c + 1 + j : ℕ) : ℚ)) N,
        Finset.sum_range_succ (fun j ↦ (-1 : ℚ) ^ j * (Nat.choose N j : ℚ) /
            (((c + 1) + 1 + j : ℕ) : ℚ)) N,
        Finset.sum_range_succ (fun j ↦ (-1 : ℚ) ^ (j + 1) * (Nat.choose (N + 1) (j + 1) : ℚ) /
            ((c + 1 + (j + 1) : ℕ) : ℚ)) N]
      simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, Nat.cast_one, add_zero, mul_one]
      rw [show (∑ j ∈ Finset.range N, (-1 : ℚ) ^ (j + 1) * (Nat.choose (N + 1) (j + 1) : ℚ) /
            ((c + 1 + (j + 1) : ℕ) : ℚ)) =
          (∑ j ∈ Finset.range N, (-1 : ℚ) ^ (j + 1) * (Nat.choose N (j + 1) : ℚ) /
            ((c + 1 + (j + 1) : ℕ) : ℚ)) -
          (∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (Nat.choose N j : ℚ) /
            (((c + 1) + 1 + j : ℕ) : ℚ)) by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ,
            show c + 1 + (j + 1) = c + 1 + 1 + j by omega]; ring,
        pow_succ (-1 : ℚ) N, show c + 1 + (N + 1) = c + 1 + 1 + N by omega]; ring
    rw [hsplit, ih c, ih (c + 1), show c + 1 + N + 1 = (c + N + 1) + 1 by omega,
      show c + (N + 1) + 1 = (c + N + 1) + 1 by omega,
      Nat.factorial_succ (c + N + 1), Nat.factorial_succ c, Nat.factorial_succ N]
    push_cast
    field_simp [(by positivity : ((c + N + 1).factorial : ℚ) ≠ 0),
      (by positivity : ((c + N + 1 : ℚ) + 1) ≠ 0)]; ring

/-- Elementary partial-fraction evaluation of the inner `a`-sum and `b`-sum of Lemma 13:
`∑_{j=0}^{N} (-1)^j * (M - j) / ((c + 1 + j) * j! * (N - j)!)` equals
`(M + c + 1) * c! / (c + N + 1)! - (if N = 0 then 1 else 0)`. -/
theorem alt_sum_div_fact (c N : ℕ) (M : ℚ) :
    ∑ j ∈ Finset.range (N + 1),
      (-1 : ℚ) ^ j * ((M - j) / ((c + 1 + j : ℕ) : ℚ)) /
        ((j.factorial : ℚ) * ((N - j).factorial : ℚ)) =
      (M + c + 1) * ((c.factorial : ℚ) / ((c + N + 1).factorial : ℚ)) -
        if N = 0 then 1 else 0 := by
  have hterm (j : ℕ) :
      (-1 : ℚ) ^ j * ((M - j) / ((c + 1 + j : ℕ) : ℚ)) /
        ((j.factorial : ℚ) * ((N - j).factorial : ℚ)) =
      (M + c + 1) * ((-1 : ℚ) ^ j /
        (((c + 1 + j : ℕ) : ℚ) * (j.factorial : ℚ) * ((N - j).factorial : ℚ))) -
      (-1 : ℚ) ^ j / ((j.factorial : ℚ) * ((N - j).factorial : ℚ)) := by
    have hcj : ((c + 1 + j : ℕ) : ℚ) ≠ 0 := by positivity
    rw [show ((c + 1 + j : ℕ) : ℚ) = (c : ℚ) + 1 + j by push_cast; ring] at hcj ⊢
    field_simp [hcj, (by positivity : (j.factorial : ℚ) ≠ 0),
      (by positivity : ((N - j).factorial : ℚ) ≠ 0)]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, beta_alt_sum]
  congr 1
  refine mul_right_cancel₀ (by positivity : (N.factorial : ℚ) ≠ 0) ?_
  rw [Finset.sum_mul, show (∑ j ∈ Finset.range (N + 1),
      (-1 : ℚ) ^ j / ((j.factorial : ℚ) * ((N - j).factorial : ℚ)) * (N.factorial : ℚ)) =
      ((-1 : ℚ) + 1) ^ N by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [one_pow, mul_one, nat_choose_rat_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    field_simp [(by positivity : (j.factorial : ℚ) ≠ 0),
      (by positivity : ((N - j).factorial : ℚ) ≠ 0)], neg_add_cancel]
  cases N <;> simp

private theorem neg_one_zpow_parity {a b : ℤ} (h : Even (a - b)) : (-1 : ℚ) ^ a = (-1 : ℚ) ^ b := by
  obtain ⟨k, hk⟩ := h
  rw [show a = b + 2 * k by omega, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_mul,
    show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]

private theorem neg_one_zpow_odd_diff {a b : ℤ} (h : Odd (a - b)) :
    (-1 : ℚ) ^ a = -(-1 : ℚ) ^ b := by
  obtain ⟨k, hk⟩ := h
  rw [show a = b + (2 * k + 1) by omega, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0),
    zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_mul,
    show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one]; ring

private noncomputable def l13B (n c d e b : ℕ) : ℚ :=
  (-1 : ℚ) ^ ((n : ℤ) - b - c - e) *
    (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
      invFact d * invFact ((b : ℤ) - 1 - d) * invFact e * invFact ((n : ℤ) - b - e))

private noncomputable def l13F (n c d e a b : ℕ) : ℚ :=
  (Nat.choose (n - 1) (a + b) : ℚ) * (Nat.choose (a + b) a : ℚ) *
    (-1 : ℚ) ^ (n - 1 - a - b + e) *
    (zchoose ((a : ℤ) - 1) c : ℚ) * (zchoose ((b : ℤ) - 1) d : ℚ) *
    (Nat.choose (n - a - b) e : ℚ)

private theorem lemma13_full_b_sum {n c d e : ℕ} (h : c + d + 2 * e + 2 ≤ n) :
    ∑ b ∈ Finset.Icc (d + 1) (n - e), l13B n c d e b =
      -(-1 : ℚ) ^ ((n : ℤ) - c - d - e) * (Nat.choose n e : ℚ) := by
  set N : ℕ := n - d - e - 1
  have hbij : ∑ b ∈ Finset.Icc (d + 1) (n - e), l13B n c d e b =
      (-1 : ℚ) ^ ((n : ℤ) - c - d - e - 1) *
        (((n - 1).factorial : ℚ) / ((d.factorial : ℚ) * (e.factorial : ℚ))) *
        ∑ j ∈ Finset.range (N + 1),
          (-1 : ℚ) ^ j * ((((n - d - 1 : ℕ) : ℚ) - j) / ((d + 1 + j : ℕ) : ℚ)) /
            ((j.factorial : ℚ) * ((N - j).factorial : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun b _ ↦ b - (d + 1))
      (fun b hb ↦ by simp only [Finset.mem_Icc] at hb; simp only [Finset.mem_range]; omega)
      (fun b₁ hb₁ b₂ hb₂ heq ↦ by simp only [Finset.mem_Icc] at hb₁ hb₂; omega)
      (fun j hj ↦ ⟨d + 1 + j, Finset.mem_Icc.mpr (by simp only [Finset.mem_range] at hj; omega),
        by omega⟩)
      (fun b hb ↦ ?_)
    simp only [Finset.mem_Icc] at hb; set j := b - (d + 1)
    have hsign : (-1 : ℚ) ^ ((n : ℤ) - b - c - e) =
        (-1 : ℚ) ^ ((n : ℤ) - c - d - e - 1) * (-1 : ℚ) ^ j := by
      rw [← zpow_natCast (-1 : ℚ) j, ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]
      exact neg_one_zpow_parity ⟨-(j : ℤ), by omega⟩
    dsimp only [l13B]
    rw [hsign, invFact_natCast d, invFact_natCast e,
      show (b : ℤ) - 1 - d = (j : ℤ) by omega, invFact_natCast j,
      show (n : ℤ) - b - e = ((N - j : ℕ) : ℤ) by omega, invFact_natCast (N - j),
      show (b : ℚ) = ((d + 1 + j : ℕ) : ℚ) by exact_mod_cast (by omega : b = d + 1 + j),
      show (n : ℚ) - ((d + 1 + j : ℕ) : ℚ) = ((n - d - 1 : ℕ) : ℚ) - j by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]; ring
  rw [hbij, alt_sum_div_fact d N ((n - d - 1 : ℕ) : ℚ), ite_eq_right (by omega : N ≠ 0), sub_zero,
    neg_one_zpow_odd_diff (a := (n : ℤ) - c - d - e - 1) (b := (n : ℤ) - c - d - e) ⟨-1, by omega⟩,
    show ((n - d - 1 : ℕ) : ℚ) + (d : ℚ) + 1 = (n : ℚ) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring,
    show d + N + 1 = n - e by omega, nat_choose_rat_eq (by omega : e ≤ n),
    fact_eq_mul_pred (by omega : 1 ≤ n)]
  field_simp [(by positivity : (d.factorial : ℚ) ≠ 0), (by positivity : (e.factorial : ℚ) ≠ 0),
    (by positivity : ((n - e).factorial : ℚ) ≠ 0)]

private theorem lemma13_boundary_sum {n c d e : ℕ} (h : c + d + 2 * e + 2 ≤ n) :
    ∑ b ∈ Finset.Icc 1 (n - 1), l13F n c d e 0 b =
      (-1 : ℚ) ^ ((n : ℤ) - c - d - e) * (Nat.choose n e : ℚ) := by
  have hterm (b : ℕ) (hb : 1 ≤ b) (hbn : b ≤ n - 1) : l13F n c d e 0 b = -l13B n c d e b := by
    dsimp only [l13F, l13B]
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
      Nat.cast_zero, zero_sub]
    rw [zchoose_neg_one_rat c, zchoose_sub_one_rat hb d, nat_choose_rat_eq hbn,
      nat_choose_eq_fact_invFact (n - b) e, fact_eq_mul_pred hb,
      fact_eq_mul_pred (by omega : 1 ≤ n - b),
      show ((n - b : ℕ) : ℚ) = (n : ℚ) - b by rw [Nat.cast_sub (by omega)],
      show n - b - 1 = n - 1 - b by omega,
      show ((n - b : ℕ) : ℤ) - e = (n : ℤ) - b - e by omega]
    have hsign : (-1 : ℚ) ^ (n - 1 - b + e) * (-1 : ℚ) ^ c =
        -(-1 : ℚ) ^ ((n : ℤ) - b - c - e) := by
      rw [← zpow_natCast (-1 : ℚ), ← zpow_natCast (-1 : ℚ),
        ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]
      exact neg_one_zpow_odd_diff ⟨(c : ℤ) + e - 1, by omega⟩
    calc ((n - 1).factorial : ℚ) / (((b : ℚ) * ((b - 1).factorial : ℚ)) *
            ((n - 1 - b).factorial : ℚ)) * (-1 : ℚ) ^ (n - 1 - b + e) * (-1 : ℚ) ^ c *
            (((b - 1).factorial : ℚ) * invFact d * invFact ((b : ℤ) - 1 - d)) *
            (((n : ℚ) - b) * ((n - 1 - b).factorial : ℚ) * invFact e * invFact ((n : ℤ) - b - e))
        = ((-1 : ℚ) ^ (n - 1 - b + e) * (-1 : ℚ) ^ c) *
            (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
              invFact d * invFact ((b : ℤ) - 1 - d) * invFact e * invFact ((n : ℤ) - b - e)) := by
          field_simp [(by positivity : (b : ℚ) ≠ 0),
            (by positivity : ((b - 1).factorial : ℚ) ≠ 0),
            (by positivity : ((n - 1 - b).factorial : ℚ) ≠ 0)]
      _ = _ := by rw [hsign]; ring
  have heq : ∑ b ∈ Finset.Icc 1 (n - 1), l13F n c d e 0 b =
      -∑ b ∈ Finset.Icc (d + 1) (n - e), l13B n c d e b := by
    rw [← Finset.sum_neg_distrib]
    trans ∑ b ∈ Finset.Icc 1 (n - 1), -l13B n c d e b
    · exact Finset.sum_congr rfl fun b hb ↦ by
        simp only [Finset.mem_Icc] at hb; exact hterm b hb.1 hb.2
    · trans ∑ b ∈ Finset.Icc 1 n, -l13B n c d e b
      · refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun b hb hnot ↦ ?_
        simp only [Finset.mem_Icc] at hb hnot
        have hbn : b = n := by omega
        subst hbn; simp [l13B]
      · refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega))
          fun b hb hnot ↦ ?_).symm
        simp only [Finset.mem_Icc] at hb hnot
        rcases lt_or_ge b (d + 1) with hlt | hge
        · simp [l13B, invFact_of_neg (by omega : (b : ℤ) - 1 - d < 0)]
        · simp [l13B, invFact_of_neg (by omega : (n : ℤ) - b - e < 0)]
  rw [heq, lemma13_full_b_sum h]; ring

private theorem lemma13_interior_sum {n c d e : ℕ} (h : c + d + 2 * e + 2 ≤ n) :
    ∑ ab ∈ ((Finset.range n ×ˢ Finset.range n).filter
        (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ n - 1)), l13F n c d e ab.1 ab.2 =
      (((n - 1).factorial : ℚ) / ((n : ℚ) - c - e - 1) *
        invFact c * invFact d * invFact e * invFact ((n : ℤ) - c - d - e - 2)) +
      ∑ b ∈ Finset.Icc (d + 1) (n - c - e - 1), l13B n c d e b := by
  let S := (Finset.range n ×ˢ Finset.range n).filter
    (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ n - 1)
  let G : ℕ → ℕ → ℚ := fun b a ↦
    (-1 : ℚ) ^ ((n : ℤ) - 1 - a - b + e) * (((n : ℚ) - a - b) / (a : ℚ)) *
      invFact ((a : ℤ) - 1 - c) * invFact ((n : ℤ) - a - b - e)
  let W : ℕ → ℚ := fun b ↦
    ((n - 1).factorial : ℚ) / (b : ℚ) * invFact c * invFact d * invFact e *
      invFact ((b : ℤ) - 1 - d)
  have hab_term (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n - 1) :
      l13F n c d e a b = W b * G b a := by
    dsimp only [l13F, W, G]
    rw [show (-1 : ℚ) ^ (n - 1 - a - b + e) = (-1 : ℚ) ^ ((n : ℤ) - 1 - a - b + e) by
        rw [← zpow_natCast (-1 : ℚ)]; congr 1; omega,
      nat_choose_rat_eq hab, nat_choose_rat_eq (Nat.le_add_right a b), Nat.add_sub_cancel_left,
      show n - 1 - (a + b) = n - 1 - a - b by omega, zchoose_sub_one_rat ha c,
      zchoose_sub_one_rat hb d, nat_choose_eq_fact_invFact (n - a - b) e,
      fact_eq_mul_pred ha, fact_eq_mul_pred hb, fact_eq_mul_pred (by omega : 1 ≤ n - a - b),
      show ((n - a - b : ℕ) : ℚ) = (n : ℚ) - a - b by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)],
      show n - a - b - 1 = n - 1 - a - b by omega,
      show ((n - a - b : ℕ) : ℤ) - e = (n : ℤ) - a - b - e by omega]
    field_simp [(by positivity : (a : ℚ) ≠ 0), (by positivity : (b : ℚ) ≠ 0),
      (by positivity : ((a - 1).factorial : ℚ) ≠ 0), (by positivity : ((b - 1).factorial : ℚ) ≠ 0),
      (by positivity : ((a + b).factorial : ℚ) ≠ 0),
      (by positivity : ((n - 1 - a - b).factorial : ℚ) ≠ 0)]
  have hS_eq : ∑ ab ∈ S, l13F n c d e ab.1 ab.2 =
      ∑ b ∈ Finset.Icc 1 (n - 1), W b * ∑ a ∈ Finset.Icc 1 (n - 1 - b), G b a := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun ab _ ↦ ⟨ab.2, ab.1⟩)
      (fun ab hab ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        simp only [Finset.mem_sigma, Finset.mem_Icc]; omega)
      (fun _ _ _ _ heq ↦ Prod.ext (eq_of_heq (Sigma.mk.inj heq).2) (Sigma.mk.inj heq).1)
      (fun ba hba ↦ by
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hba
        exact ⟨(ba.2, ba.1), by
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩)
      (fun ab hab ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        exact hab_term ab.1 ab.2 hab.2.1 hab.2.2.1 hab.2.2.2)
  rw [hS_eq]
  have houter :
      ∑ b ∈ Finset.Icc 1 (n - 1), W b * ∑ a ∈ Finset.Icc 1 (n - 1 - b), G b a =
      ∑ b ∈ Finset.Icc (d + 1) (n - c - e - 1),
        W b * ∑ a ∈ Finset.Icc (c + 1) (n - b - e), G b a := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega : 1 ≤ d + 1)
          (by omega : n - c - e - 1 ≤ n - 1))]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      simp only [Finset.mem_Icc] at hb; congr 1
      trans ∑ a ∈ Finset.Icc 1 (n - b), G b a
      · refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun a ha hnot ↦ ?_
        simp only [Finset.mem_Icc] at ha hnot
        dsimp only [G]
        rw [show a = n - b by omega,
          show (n : ℚ) - ((n - b : ℕ) : ℚ) - b = 0 by rw [Nat.cast_sub (by omega)]; ring]; simp
      · refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega))
          fun a ha hnot ↦ ?_).symm
        simp only [Finset.mem_Icc] at ha hnot
        rcases lt_or_ge a (c + 1) with hlt | hge
        · simp [G, invFact_of_neg (by omega : (a : ℤ) - 1 - c < 0)]
        · simp [G, invFact_of_neg (by omega : (n : ℤ) - a - b - e < 0)]
    · intro b hb hnot
      simp only [Finset.mem_Icc] at hb hnot
      rcases lt_or_ge b (d + 1) with hlt | hge
      · simp [W, invFact_of_neg (by omega : (b : ℤ) - 1 - d < 0)]
      · rw [Finset.sum_eq_zero fun a ha ↦ by
          simp only [Finset.mem_Icc] at ha
          rcases lt_or_ge a (c + 1) with ha1 | ha2
          · simp [G, invFact_of_neg (by omega : (a : ℤ) - 1 - c < 0)]
          · simp [G, invFact_of_neg (by omega : (n : ℤ) - a - b - e < 0)], mul_zero]
  rw [houter]
  have hinner (b : ℕ) (hb : b ∈ Finset.Icc (d + 1) (n - c - e - 1)) :
      W b * ∑ a ∈ Finset.Icc (c + 1) (n - b - e), G b a =
      l13B n c d e b +
      (if b = n - c - e - 1 then
        ((n - 1).factorial : ℚ) / ((n : ℚ) - c - e - 1) *
          invFact c * invFact d * invFact e * invFact ((n : ℤ) - c - d - e - 2) else 0) := by
    simp only [Finset.mem_Icc] at hb; set N := n - b - c - e - 1
    have ha_sum : ∑ a ∈ Finset.Icc (c + 1) (n - b - e), G b a =
        (-1 : ℚ) ^ ((n : ℤ) - b - c - e) *
          ∑ j ∈ Finset.range (N + 1),
            (-1 : ℚ) ^ j * ((((n - b - c - 1 : ℕ) : ℚ) - j) / ((c + 1 + j : ℕ) : ℚ)) /
              ((j.factorial : ℚ) * ((N - j).factorial : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a _ ↦ a - (c + 1))
        (fun a ha ↦ by simp only [Finset.mem_Icc] at ha; simp only [Finset.mem_range]; omega)
        (fun a₁ ha₁ a₂ ha₂ heq ↦ by simp only [Finset.mem_Icc] at ha₁ ha₂; omega)
        (fun j hj ↦ ⟨c + 1 + j, Finset.mem_Icc.mpr (by simp only [Finset.mem_range] at hj; omega),
          by omega⟩)
        (fun a ha ↦ ?_)
      simp only [Finset.mem_Icc] at ha; set j := a - (c + 1)
      have ha_eq : a = c + 1 + j := by omega
      have hsign : (-1 : ℚ) ^ ((n : ℤ) - 1 - a - b + e) =
          (-1 : ℚ) ^ ((n : ℤ) - b - c - e) * (-1 : ℚ) ^ j := by
        rw [← zpow_natCast (-1 : ℚ) j, ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]
        exact neg_one_zpow_parity ⟨(e : ℤ) - j - 1, by omega⟩
      dsimp only [G]
      rw [hsign, show (a : ℤ) - 1 - c = (j : ℤ) by omega, invFact_natCast j,
        show (n : ℤ) - a - b - e = ((N - j : ℕ) : ℤ) by omega, invFact_natCast (N - j),
        show (a : ℚ) = ((c + 1 + j : ℕ) : ℚ) by exact_mod_cast ha_eq,
        show (n : ℚ) - ((c + 1 + j : ℕ) : ℚ) - b = ((n - b - c - 1 : ℕ) : ℚ) - j by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring]; ring
    rw [ha_sum, alt_sum_div_fact c N ((n - b - c - 1 : ℕ) : ℚ),
      show ((n - b - c - 1 : ℕ) : ℚ) + (c : ℚ) + 1 = (n : ℚ) - b by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring,
      show c + N + 1 = n - b - e by omega]
    have hinvN : invFact ((n : ℤ) - b - e) = (((n - b - e).factorial : ℚ))⁻¹ := by
      rw [show (n : ℤ) - b - e = ((n - b - e : ℕ) : ℤ) by omega, invFact_natCast]
    have hcf : (c.factorial : ℚ) ≠ 0 := by positivity
    dsimp only [W, l13B]; rw [invFact_natCast c, hinvN]
    by_cases hbe : b = n - c - e - 1
    · rw [ite_eq_left (by omega : N = 0), ite_eq_left hbe]; subst hbe
      rw [show (n : ℤ) - ((n - c - e - 1 : ℕ) : ℤ) - c - e = 1 by omega, zpow_one,
        show ((n - c - e - 1 : ℕ) : ℤ) - 1 - d = (n : ℤ) - c - d - e - 2 by omega,
        show ((n - c - e - 1 : ℕ) : ℚ) = (n : ℚ) - c - e - 1 by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; rfl]
      field_simp [hcf]; ring
    · rw [ite_eq_right (by omega : N ≠ 0), ite_eq_right hbe, sub_zero, add_zero]; field_simp [hcf]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), add_comm]

private theorem lemma13_coeff_rat_id {n c d e : ℕ} (h : c + d + 2 * e + 2 ≤ n) :
    ∑ ab ∈ ((Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 ≤ n - 1)),
        l13F n c d e ab.1 ab.2 =
      ((n - 1).factorial : ℚ) / ((n : ℚ) - c - e - 1) *
          invFact c * invFact d * invFact e * invFact ((n : ℤ) - c - d - e - 2) -
        ∑ b ∈ Finset.Icc (n - c - e) (n - e), l13B n c d e b := by
  let U := (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 ≤ n - 1)
  let U00 := U.filter (fun p ↦ p.1 = 0 ∧ p.2 = 0)
  let U01 := U.filter (fun p ↦ p.1 = 0 ∧ 1 ≤ p.2)
  let U10 := U.filter (fun p ↦ 1 ≤ p.1 ∧ p.2 = 0)
  let U11 := (Finset.range n ×ˢ Finset.range n).filter
    (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ n - 1)
  have hpart : ∑ ab ∈ U, l13F n c d e ab.1 ab.2 =
      (∑ ab ∈ U00, l13F n c d e ab.1 ab.2) + (∑ ab ∈ U01, l13F n c d e ab.1 ab.2) +
      (∑ ab ∈ U10, l13F n c d e ab.1 ab.2) + (∑ ab ∈ U11, l13F n c d e ab.1 ab.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not U (fun p ↦ p.1 = 0),
      ← Finset.sum_filter_add_sum_filter_not (U.filter (fun p ↦ p.1 = 0)) (fun p ↦ p.2 = 0),
      ← Finset.sum_filter_add_sum_filter_not (U.filter (fun p ↦ ¬p.1 = 0)) (fun p ↦ p.2 = 0)]
    rw [show (U.filter (fun p ↦ p.1 = 0)).filter (fun p ↦ p.2 = 0) = U00 by
        ext p; simp only [U00, Finset.mem_filter]; tauto,
      show (U.filter (fun p ↦ p.1 = 0)).filter (fun p ↦ ¬p.2 = 0) = U01 by
        ext p; simp only [U01, Finset.mem_filter]
        exact ⟨fun ⟨⟨hU, h1⟩, h2⟩ ↦ ⟨hU, h1, by omega⟩, fun ⟨hU, h1, h2⟩ ↦ ⟨⟨hU, h1⟩, by omega⟩⟩,
      show (U.filter (fun p ↦ ¬p.1 = 0)).filter (fun p ↦ p.2 = 0) = U10 by
        ext p; simp only [U10, Finset.mem_filter]
        exact ⟨fun ⟨⟨hU, h1⟩, h2⟩ ↦ ⟨hU, by omega, h2⟩, fun ⟨hU, h1, h2⟩ ↦ ⟨⟨hU, by omega⟩, h2⟩⟩,
      show (U.filter (fun p ↦ ¬p.1 = 0)).filter (fun p ↦ ¬p.2 = 0) = U11 by
        ext p; simp only [U, U11, Finset.mem_filter]
        exact ⟨fun ⟨⟨⟨hR, hle⟩, h1⟩, h2⟩ ↦ ⟨hR, by omega, by omega, hle⟩,
          fun ⟨hR, h1, h2, hle⟩ ↦ ⟨⟨⟨hR, hle⟩, by omega⟩, by omega⟩⟩]; ring
  have hS00 : ∑ ab ∈ U00, l13F n c d e ab.1 ab.2 =
      -(-1 : ℚ) ^ ((n : ℤ) - c - d - e) * (Nat.choose n e : ℚ) := by
    rw [show U00 = {(0, 0)} by
        ext ⟨a, b⟩; simp only [U00, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton, Prod.mk.injEq]; omega,
      Finset.sum_singleton]
    simp only [l13F, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.cast_zero, zero_sub, zchoose_neg_one_rat]
    rw [show (-1 : ℚ) ^ (n - 1 + e) * (-1 : ℚ) ^ c * (-1 : ℚ) ^ d =
        -(-1 : ℚ) ^ ((n : ℤ) - c - d - e) by
      rw [← zpow_natCast (-1 : ℚ), ← zpow_natCast (-1 : ℚ), ← zpow_natCast (-1 : ℚ),
        ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]
      exact neg_one_zpow_odd_diff ⟨(c : ℤ) + d + e - 1, by omega⟩]
  have hS01 : ∑ ab ∈ U01, l13F n c d e ab.1 ab.2 =
      (-1 : ℚ) ^ ((n : ℤ) - c - d - e) * (Nat.choose n e : ℚ) := by
    rw [← lemma13_boundary_sum h]
    refine Finset.sum_bij (fun ab _ ↦ ab.2)
      (fun ab hab ↦ by
        simp only [U01, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        simp only [Finset.mem_Icc]; omega)
      (fun ab₁ h₁ ab₂ h₂ heq ↦ by simp only [U01, Finset.mem_filter] at h₁ h₂
                                  exact Prod.ext (by omega) heq)
      (fun b hb ↦ ⟨(0, b), by
        simp only [Finset.mem_Icc] at hb
        simp only [U01, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, trivial, hb.1⟩, rfl⟩)
      (fun ab hab ↦ by simp only [U01, Finset.mem_filter] at hab; rw [hab.2.1])
  have hS10 : ∑ ab ∈ U10, l13F n c d e ab.1 ab.2 =
      (-1 : ℚ) ^ ((n : ℤ) - c - d - e) * (Nat.choose n e : ℚ) := by
    have hsym := lemma13_boundary_sum (n := n) (c := d) (d := c) (e := e) (by omega)
    rw [show (n : ℤ) - d - c - e = (n : ℤ) - c - d - e by omega] at hsym; rw [← hsym]
    refine Finset.sum_bij (fun ab _ ↦ ab.1)
      (fun ab hab ↦ by
        simp only [U10, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        simp only [Finset.mem_Icc]; omega)
      (fun ab₁ h₁ ab₂ h₂ heq ↦ by simp only [U10, Finset.mem_filter] at h₁ h₂
                                  exact Prod.ext heq (by omega))
      (fun a ha ↦ ⟨(a, 0), by
        simp only [Finset.mem_Icc] at ha
        simp only [U10, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ha.1, trivial⟩, rfl⟩)
      (fun ab hab ↦ by
        simp only [U10, Finset.mem_filter] at hab; rw [hab.2.2]
        simp only [l13F, add_zero, zero_add, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one,
          mul_one, Nat.sub_zero, Nat.cast_zero, zero_sub]; ring)
  have hsplit_b :
      (∑ b ∈ Finset.Icc (d + 1) (n - c - e - 1), l13B n c d e b) +
      (∑ b ∈ Finset.Icc (n - c - e) (n - e), l13B n c d e b) =
      ∑ b ∈ Finset.Icc (d + 1) (n - e), l13B n c d e b := by
    rw [← Finset.sum_union]
    · congr 1; ext b; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    · rw [Finset.disjoint_left]; intro b h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  change ∑ ab ∈ U, l13F n c d e ab.1 ab.2 = _
  rw [hpart, hS00, hS01, hS10, lemma13_interior_sum h]
  linarith [hsplit_b, lemma13_full_b_sum h]

private theorem trinom_div_mul_step {R : Type*} [Field R] (u v A B C : R)
    (hA : A ≠ 0) (hB : B ≠ 0) (a b r : ℕ) :
    u / (A * B) * (v * (A ^ a * B ^ b * C ^ r)) * C =
      u * (v * (A ^ ((a : ℤ) - 1) * B ^ ((b : ℤ) - 1) * C ^ (r + 1))) := by
  rw [zpow_sub_one₀ hA, zpow_sub_one₀ hB, zpow_natCast, zpow_natCast, pow_succ, div_eq_mul_inv,
    mul_inv]; ring

/-- **Lemma 13 (`\TM`)**: for `n ≥ 1`, `t : ℕ`, and `x y α : K` in a characteristic-zero field,
extracts `[z^n] (α (z M(z))^(t + 2) / ((1 + x z M(z))(1 + y z M(z))))`. -/
theorem coeff_straight_term2 {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (t : ℕ) (x y α : K) :
    ((HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t + 2)) /
      ((1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
        (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)))).coeff (n : ℤ) =
      ∑ cde ∈ straightTriples n t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          (((((n - 1).factorial : ℚ) / ((n : ℚ) - cde.1 - cde.2.2) *
              invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - 1) *
              invFact ((n : ℤ) - cde.1 - cde.2.1 - cde.2.2 - 1) -
            ∑ b ∈ Finset.Icc (n - cde.1 - cde.2.2 + 1) (n - cde.2.2 + 1),
              (-1 : ℚ) ^ ((n : ℤ) - b - cde.1 - cde.2.2 + 1) *
                (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                  invFact cde.2.1 * invFact ((b : ℤ) - 1 - cde.2.1) *
                  invFact ((cde.2.2 : ℤ) - 1) *
                  invFact ((n : ℤ) - b - cde.2.2 + 1)) : ℚ)) : K) := by
  let rhsTerm : ℕ × ℕ × ℕ → K := fun cde ↦
    x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
      (((((n - 1).factorial : ℚ) / ((n : ℚ) - cde.1 - cde.2.2) *
          invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - 1) *
          invFact ((n : ℤ) - cde.1 - cde.2.1 - cde.2.2 - 1) -
        ∑ b ∈ Finset.Icc (n - cde.1 - cde.2.2 + 1) (n - cde.2.2 + 1),
          (-1 : ℚ) ^ ((n : ℤ) - b - cde.1 - cde.2.2 + 1) *
            (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
              invFact cde.2.1 * invFact ((b : ℤ) - 1 - cde.2.1) *
              invFact ((cde.2.2 : ℤ) - 1) *
              invFact ((n : ℤ) - b - cde.2.2 + 1)) : ℚ)) : K)
  change _ = ∑ cde ∈ straightTriples n t, rhsTerm cde
  have hrhs_e0 : ∀ cde : ℕ × ℕ × ℕ, cde.2.2 = 0 → rhsTerm cde = 0 := fun cde h0 ↦ by
    simp [rhsTerm, h0]
  let g : K⸨X⸩ := HahnSeries.C α * single 1 1 ^ (t + 2) /
    ((1 + HahnSeries.C x * single 1 1) * (1 + HahnSeries.C y * single 1 1))
  have hsub : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α) g =
      (HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t + 2)) /
        ((1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
          (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩))) := by
    simp only [g, map_div₀, map_mul, map_pow, map_add, map_one,
      substAlgEquiv_C, motzkinCoord_laurentSubst_single, mul_assoc]
  rw [← hsub, coeff_subst_z_mul_motzkinGF, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
    zpow_natCast]
  by_cases hnt : n < t + 2
  · rw [Finset.sum_eq_zero fun cde hcde ↦ hrhs_e0 cde (by rw [mem_straightTriples] at hcde; omega)]
    have hix : (invOneSubMulX (-x) : K⸨X⸩) = (1 + HahnSeries.C x * single 1 1)⁻¹ := by
      simpa [map_neg, neg_mul, sub_neg_eq_add, one_div] using invOneSubMulX_coe (K := K) (-x)
    have hiy : (invOneSubMulX (-y) : K⸨X⸩) = (1 + HahnSeries.C y * single 1 1)⁻¹ := by
      simpa [map_neg, neg_mul, sub_neg_eq_add, one_div] using invOneSubMulX_coe (K := K) (-y)
    rw [show g * (1 + HahnSeries.C (x + y) * single 1 1 +
          HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2) =
        HahnSeries.C α * single ((t + 2 : ℕ) : ℤ) 1 *
          ((invOneSubMulX (-x) * invOneSubMulX (-y) *
            (1 + PowerSeries.C (x + y) * PowerSeries.X +
              PowerSeries.C α * PowerSeries.X ^ 2) ^ (n - 1) *
            (1 - PowerSeries.C α * PowerSeries.X ^ 2) : K⟦X⟧) : K⸨X⸩) by
      simp only [g, map_mul, map_pow, map_add, map_sub, map_one, PowerSeries.coe_X,
        HahnSeries.ofPowerSeries_C, hix, hiy, div_eq_mul_inv, mul_inv, single_one_pow]; ring,
      mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe, ite_eq_left (by omega), mul_zero]
  · set m : ℕ := n - t - 2
    let A : K⸨X⸩ := 1 + HahnSeries.C x * single 1 1
    let B : K⸨X⸩ := 1 + HahnSeries.C y * single 1 1
    let C : K⸨X⸩ := 1 - HahnSeries.C α * single 1 1 ^ 2
    let U := (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 ≤ n - 1)
    let coef : ℕ × ℕ → K := fun ab ↦
      ((Nat.choose (n - 1) (ab.1 + ab.2) : ℕ) * (Nat.choose (ab.1 + ab.2) ab.1 : ℕ) : K) *
        (-1 : K) ^ (n - 1 - ab.1 - ab.2)
    have htrinom : (1 + HahnSeries.C (x + y) * single 1 1 +
        HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) =
        ∑ ab ∈ U, HahnSeries.C (coef ab) * (A ^ ab.1 * B ^ ab.2 * C ^ (n - 1 - ab.1 - ab.2)) := by
      rw [show (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) =
        (A + B) + (-C) by simp only [A, B, C, map_add]; ring, add_pow]
      have hinner (k : ℕ) :
          (A + B) ^ k * (-C) ^ (n - 1 - k) * (Nat.choose (n - 1) k : K⸨X⸩) =
          ∑ a ∈ Finset.range (k + 1),
            HahnSeries.C (((Nat.choose (n - 1) k : ℕ) * (Nat.choose k a : ℕ) : K) *
              (-1 : K) ^ (n - 1 - k)) * (A ^ a * B ^ (k - a) * C ^ (n - 1 - k)) := by
        rw [add_pow, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [neg_eq_neg_one_mul C, mul_pow,
          show (Nat.choose (n - 1) k : K⸨X⸩) = HahnSeries.C (Nat.choose (n - 1) k : K) by simp,
          show (Nat.choose k a : K⸨X⸩) = HahnSeries.C (Nat.choose k a : K) by simp,
          show ((-1 : K⸨X⸩) ^ (n - 1 - k)) = HahnSeries.C ((-1 : K) ^ (n - 1 - k)) by
            simp [map_pow], map_mul, map_mul]; ring
      simp_rw [hinner]; rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun ka _ ↦ (ka.2, ka.1 - ka.2))
        (fun ka hka ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hka
          simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
        (fun ⟨k₁, a₁⟩ h₁ ⟨k₂, a₂⟩ h₂ heq ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
          dsimp only at heq
          obtain ⟨rfl, hsub⟩ := Prod.mk.inj heq
          have hk : k₁ = k₂ := by omega
          subst hk; rfl)
        (fun ⟨a, b⟩ hab ↦ by
          simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
          exact ⟨⟨a + b, a⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by simp⟩)
        (fun ka hka ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hka; dsimp only [coef]
          rw [show ka.2 + (ka.1 - ka.2) = ka.1 by omega,
            show n - 1 - ka.2 - (ka.1 - ka.2) = n - 1 - ka.1 by omega])
    have hprod_eq :
        g * (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) *
          (1 - HahnSeries.C α * single 1 1 ^ 2) =
        HahnSeries.C α * single ((t + 2 : ℕ) : ℤ) 1 *
          ∑ ab ∈ U, HahnSeries.C (coef ab) *
            (A ^ ((ab.1 : ℤ) - 1) * B ^ ((ab.2 : ℤ) - 1) * C ^ (n - ab.1 - ab.2)) := by
      rw [htrinom, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      have hstep := trinom_div_mul_step (HahnSeries.C α * single ((t + 2 : ℕ) : ℤ) 1)
        (HahnSeries.C (coef ab)) A B C
        (one_add_C_mul_single_ne_zero x) (one_add_C_mul_single_ne_zero y)
        ab.1 ab.2 (n - 1 - ab.1 - ab.2)
      rw [show n - 1 - ab.1 - ab.2 + 1 = n - ab.1 - ab.2 by omega] at hstep
      simpa only [g, A, B, C, single_one_pow] using hstep
    rw [hprod_eq, mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      HahnSeries.coeff_single_mul, one_mul, show (n : ℤ) - ((t + 2 : ℕ) : ℤ) = (m : ℤ) by omega,
      HahnSeries.coeff_sum]
    have hswap :
        ∑ ab ∈ U, (HahnSeries.C (coef ab) *
            (A ^ ((ab.1 : ℤ) - 1) * B ^ ((ab.2 : ℤ) - 1) * C ^ (n - ab.1 - ab.2))).coeff (m : ℤ) =
        ∑ cde ∈ straightTriples m 0,
          x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
            (((∑ ab ∈ U, l13F n cde.1 cde.2.1 cde.2.2 ab.1 ab.2 : ℚ)) : K) := by
      trans ∑ ab ∈ U, ∑ cde ∈ straightTriples m 0,
          coef ab * (x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
            ((zchoose ((ab.1 : ℤ) - 1) cde.1 * zchoose ((ab.2 : ℤ) - 1) cde.2.1 *
              (-1 : ℤ) ^ cde.2.2 * (Nat.choose (n - ab.1 - ab.2) cde.2.2 : ℤ) : ℤ) : K))
      · exact Finset.sum_congr rfl fun ab _ ↦ by
          rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
            coeff_trinom_product, Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cde _ ↦ ?_
        rw [Rat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ab _ ↦ by
          dsimp only [coef, l13F]; rw [pow_add (-1 : ℚ)]; push_cast; ring
    rw [hswap, Finset.mul_sum]
    rw [show ∑ cde ∈ straightTriples n t, rhsTerm cde =
        ∑ cde ∈ (straightTriples n t).filter (fun p ↦ 1 ≤ p.2.2), rhsTerm cde by
      rw [← Finset.sum_subset (Finset.filter_subset (fun p : ℕ × ℕ × ℕ ↦ 1 ≤ p.2.2) _)]
      intro cde hcde hnot; rw [Finset.mem_filter, not_and] at hnot
      exact hrhs_e0 cde (by have := hnot hcde; omega)]
    refine Finset.sum_bij (fun cde _ ↦ (cde.1, cde.2.1, cde.2.2 + 1))
      (fun cde hmem ↦ by
        rw [mem_straightTriples] at hmem; simp only [Finset.mem_filter, mem_straightTriples]; omega)
      (fun ⟨a₁, b₁, e₁⟩ _ ⟨a₂, b₂, e₂⟩ _ heq ↦ by
        simp only [Prod.mk.injEq, add_left_inj] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq; rfl)
      (fun ⟨c, d, e⟩ hmem ↦ by
        simp only [Finset.mem_filter, mem_straightTriples] at hmem
        exact ⟨(c, d, e - 1), by rw [mem_straightTriples]; dsimp; omega,
          by simp [show e - 1 + 1 = e by omega]⟩)
      (fun ⟨c, d, e⟩ hmem ↦ ?_)
    rw [mem_straightTriples] at hmem; dsimp at hmem ⊢
    rw [lemma13_coeff_rat_id (n := n) (c := c) (d := d) (e := e) (by omega)]
    dsimp only [rhsTerm, l13B]
    rw [← mul_assoc, show α * (x ^ c * y ^ d * α ^ e) = x ^ c * y ^ d * α ^ (e + 1) by
      rw [pow_succ]; ring]
    congr 2
    rw [show (n : ℚ) - (c : ℚ) - ((e + 1 : ℕ) : ℚ) = (n : ℚ) - c - e - 1 by push_cast; ring,
      show (((e + 1 : ℕ) : ℤ) - 1) = (e : ℤ) by omega,
      show (n : ℤ) - c - d - ((e + 1 : ℕ) : ℤ) - 1 = (n : ℤ) - c - d - e - 2 by omega,
      show n - c - (e + 1) + 1 = n - c - e by omega, show n - (e + 1) + 1 = n - e by omega]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [show (n : ℤ) - b - c - ((e + 1 : ℕ) : ℤ) + 1 = (n : ℤ) - b - c - e by omega,
        show (n : ℤ) - b - ((e + 1 : ℕ) : ℤ) + 1 = (n : ℤ) - b - e by omega]

/-! ### Section 5, Lemma 14 (`\TN`) -/

private theorem lemma14_coeff_rat_id {n t c d e : ℕ} (h : c + d + 2 * (e + 1) + t = n) :
    (Nat.choose (n - 1) c : ℚ) *
      ((zchoose ((n - 1 - c : ℕ) : ℤ) ((d + e + 1 : ℕ) : ℤ) : ℚ) *
          (Nat.choose (d + e) e : ℚ) -
        (zchoose (((n - 1 - c : ℕ) : ℤ) - t) ((d + e + 1 : ℕ) : ℤ) : ℚ) *
          (Nat.choose (d + e) e : ℚ) -
        (zchoose ((n - 1 - c : ℕ) : ℤ) (e : ℤ) : ℚ) *
          (zchoose (((n - 1 - c : ℕ) : ℤ) - 1 - e) (d : ℤ) : ℚ) +
        (zchoose (((n - 1 - c : ℕ) : ℤ) - t) (e : ℤ) : ℚ) *
          (zchoose ((((n - 1 - c : ℕ) : ℤ) - t) - 1 - e) (d : ℤ) : ℚ)) =
      (t : ℚ) * ((n - 1).factorial : ℚ) /
        (((d : ℚ) + ((e + 1 : ℕ) : ℚ)) * ((n : ℚ) - c - ((e + 1 : ℕ) : ℚ))) *
        invFact ((n : ℤ) - c - d - ((e + 1 : ℕ) : ℤ) - 1) *
        invFact c * invFact d * invFact (((e + 1 : ℕ) : ℤ) - 1) := by
  set A : ℕ := n - 1 - c; set B : ℕ := d + 2 * e + 1
  have hcancel_B :
      (zchoose (B : ℤ) ((d + e + 1 : ℕ) : ℤ) : ℚ) * (Nat.choose (d + e) e : ℚ) =
      (zchoose (B : ℤ) (e : ℤ) : ℚ) * (zchoose ((B : ℤ) - 1 - e) (d : ℤ) : ℚ) := by
    rw [zchoose_natCast_natCast, zchoose_natCast_natCast,
      show (B : ℤ) - 1 - e = ((d + e : ℕ) : ℤ) by omega, zchoose_natCast_natCast,
      Nat.choose_symm_of_eq_add (by omega : B = (d + e + 1) + e),
      Nat.choose_symm_of_eq_add (by omega : d + e = e + d)]; push_cast; rfl
  rw [show ((A : ℤ) - t) = (B : ℤ) by omega,
    show (zchoose (A : ℤ) ((d + e + 1 : ℕ) : ℤ) : ℚ) * (Nat.choose (d + e) e : ℚ) -
        (zchoose (B : ℤ) ((d + e + 1 : ℕ) : ℤ) : ℚ) * (Nat.choose (d + e) e : ℚ) -
        (zchoose (A : ℤ) (e : ℤ) : ℚ) * (zchoose ((A : ℤ) - 1 - e) (d : ℤ) : ℚ) +
        (zchoose (B : ℤ) (e : ℤ) : ℚ) * (zchoose ((B : ℤ) - 1 - e) (d : ℤ) : ℚ) =
      (zchoose (A : ℤ) ((d + e + 1 : ℕ) : ℤ) : ℚ) * (Nat.choose (d + e) e : ℚ) -
        (zchoose (A : ℤ) (e : ℤ) : ℚ) * (zchoose ((A : ℤ) - 1 - e) (d : ℤ) : ℚ) by
      linarith [hcancel_B],
    zchoose_natCast_natCast, zchoose_natCast_natCast,
    show (A : ℤ) - 1 - e = ((d + e + t : ℕ) : ℤ) by omega, zchoose_natCast_natCast,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
    nat_choose_rat_eq (by omega : c ≤ n - 1), nat_choose_rat_eq (by omega : d + e + 1 ≤ A),
    nat_choose_rat_eq (Nat.le_add_left e d), nat_choose_rat_eq (by omega : e ≤ A),
    nat_choose_rat_eq (by omega : d ≤ d + e + t),
    show n - 1 - c = A by rfl, show A - (d + e + 1) = e + t by omega,
    show d + e - e = d by omega, show A - e = d + e + t + 1 by omega,
    show d + e + t - d = e + t by omega,
    fact_eq_mul_pred (by omega : 1 ≤ d + e + 1), fact_eq_mul_pred (by omega : 1 ≤ d + e + t + 1),
    show d + e + 1 - 1 = d + e by omega, show d + e + t + 1 - 1 = d + e + t by omega,
    show (n : ℤ) - c - d - ((e + 1 : ℕ) : ℤ) - 1 = ((e + t : ℕ) : ℤ) by omega,
    show (((e + 1 : ℕ) : ℤ) - 1) = (e : ℤ) by omega,
    invFact_natCast, invFact_natCast, invFact_natCast, invFact_natCast,
    show (d : ℚ) + ((e + 1 : ℕ) : ℚ) = ((d + e + 1 : ℕ) : ℚ) by push_cast; ring,
    show (n : ℚ) - c - ((e + 1 : ℕ) : ℚ) = ((d + e + t + 1 : ℕ) : ℚ) by
      have : (n : ℚ) = (c : ℚ) + d + 2 * (e + 1) + t := by exact_mod_cast h.symm
      push_cast; linarith]
  field_simp [(by positivity : (A.factorial : ℚ) ≠ 0), (by positivity : (c.factorial : ℚ) ≠ 0),
    (by positivity : (d.factorial : ℚ) ≠ 0), (by positivity : (e.factorial : ℚ) ≠ 0),
    (by positivity : ((e + t).factorial : ℚ) ≠ 0), (by positivity : ((d + e).factorial : ℚ) ≠ 0),
    (by positivity : ((d + e + t).factorial : ℚ) ≠ 0),
    (by positivity : ((d + e + 1 : ℕ) : ℚ) ≠ 0), (by positivity : ((d + e + t + 1 : ℕ) : ℚ) ≠ 0)]
  push_cast; ring

private theorem coeff_lemma14_inner {K : Type*} [Field K] (A B : ℤ) (m : ℕ)
    {y α : K} (hyα : y ≠ 0 ∨ α ≠ 0) :
    ((((1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ A -
      (1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ B) *
      (1 / (HahnSeries.C y + HahnSeries.C α * single 1 1) -
        single 1 1 / (1 + HahnSeries.C y * single 1 1)) : K⸨X⸩)).coeff (m : ℤ) =
      ∑ de ∈ ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
          (fun p ↦ p.1 + 2 * p.2 + 1 = m)),
        y ^ de.1 * α ^ de.2 *
          ((zchoose A ((de.1 + de.2 + 1 : ℕ) : ℤ) * (Nat.choose (de.1 + de.2) de.2 : ℤ) -
            zchoose B ((de.1 + de.2 + 1 : ℕ) : ℤ) * (Nat.choose (de.1 + de.2) de.2 : ℤ) -
            zchoose A (de.2 : ℤ) * zchoose (A - 1 - de.2) (de.1 : ℤ) +
            zchoose B (de.2 : ℤ) * zchoose (B - 1 - de.2) (de.1 : ℤ) : ℤ) : K) := by
  let W : K⸨X⸩ := 1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  let DE := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p ↦ p.1 + 2 * p.2 + 1 = m)
  have hDE_iff (p : ℕ × ℕ) : p ∈ DE ↔ p.1 + 2 * p.2 + 1 = m := by
    simp only [DE, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩
  change ((W ^ A - W ^ B) * (1 / (HahnSeries.C y + HahnSeries.C α * single 1 1) -
    single 1 1 / (1 + HahnSeries.C y * single 1 1))).coeff (m : ℤ) = _
  rw [show (W ^ A - W ^ B) * (1 / (HahnSeries.C y + HahnSeries.C α * single 1 1) -
        single 1 1 / (1 + HahnSeries.C y * single 1 1)) =
      (W ^ A - W ^ B) / (HahnSeries.C y + HahnSeries.C α * single 1 1) -
        (single 1 1 * W ^ A / (1 + HahnSeries.C y * single 1 1) -
          single 1 1 * W ^ B / (1 + HahnSeries.C y * single 1 1)) by ring,
    HahnSeries.coeff_sub, HahnSeries.coeff_sub, coeff_sub_trinom_zpow_div A B m hyα,
    coeff_X_mul_trinom_zpow_div_one_add A m y α, coeff_X_mul_trinom_zpow_div_one_add B m y α]
  have hPartA :
      ∑ k ∈ Finset.Icc 1 m, ((zchoose A (k : ℤ) - zchoose B (k : ℤ) : ℤ) : K) *
        ((single 1 1 ^ k *
          (HahnSeries.C y + HahnSeries.C α * single 1 1) ^ (k - 1) : K⸨X⸩)).coeff (m : ℤ) =
      ∑ de ∈ DE, y ^ de.1 * α ^ de.2 *
        (((zchoose A ((de.1 + de.2 + 1 : ℕ) : ℤ) - zchoose B ((de.1 + de.2 + 1 : ℕ) : ℤ)) *
          (Nat.choose (de.1 + de.2) de.2 : ℤ) : ℤ) : K) := by
    have hk_coeff (k : ℕ) (hk : 1 ≤ k) :
        ((single 1 1 ^ k *
          (HahnSeries.C y + HahnSeries.C α * single 1 1) ^ (k - 1) : K⸨X⸩)).coeff (m : ℤ) =
        if k ≤ m ∧ m - k ≤ k - 1 then
          (Nat.choose (k - 1) (m - k) : K) * y ^ (2 * k - 1 - m) * α ^ (m - k)
        else 0 := by
      rw [single_one_pow, HahnSeries.coeff_single_mul, one_mul,
        add_comm (HahnSeries.C y), add_pow, HahnSeries.coeff_sum]
      have hterm (e : ℕ) :
          ((HahnSeries.C α * single 1 1) ^ e * HahnSeries.C y ^ (k - 1 - e) *
            (Nat.choose (k - 1) e : K⸨X⸩)).coeff ((m : ℤ) - k) =
          if (e : ℤ) = (m : ℤ) - k then
            (Nat.choose (k - 1) e : K) * y ^ (k - 1 - e) * α ^ e
          else 0 := by
        rw [mul_pow, single_one_pow, ← map_pow HahnSeries.C α e,
          ← map_pow HahnSeries.C y (k - 1 - e),
          show (Nat.choose (k - 1) e : K⸨X⸩) = HahnSeries.C (Nat.choose (k - 1) e : K) by simp,
          show HahnSeries.C (α ^ e) * single (e : ℤ) 1 * HahnSeries.C (y ^ (k - 1 - e)) *
            HahnSeries.C (Nat.choose (k - 1) e : K) =
            HahnSeries.C ((Nat.choose (k - 1) e : K) * y ^ (k - 1 - e) * α ^ e) *
              single (e : ℤ) 1 by simp only [map_mul]; ring,
          HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_single]
        split_ifs <;> first | omega | simp
      simp_rw [hterm]
      split_ifs with hcond
      · rw [Finset.sum_eq_single (m - k)]
        · rw [ite_eq_left (by omega), show k - 1 - (m - k) = 2 * k - 1 - m by omega]
        · intro e _ hne; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · exact Finset.sum_eq_zero fun e he ↦
          ite_eq_right (by have := Finset.mem_range.mp he; omega)
    rw [show ∑ k ∈ Finset.Icc 1 m, ((zchoose A (k : ℤ) - zchoose B (k : ℤ) : ℤ) : K) *
        ((single 1 1 ^ k *
          (HahnSeries.C y + HahnSeries.C α * single 1 1) ^ (k - 1) : K⸨X⸩)).coeff (m : ℤ) =
        ∑ k ∈ (Finset.Icc 1 m).filter (fun k ↦ m - k ≤ k - 1),
          ((zchoose A (k : ℤ) - zchoose B (k : ℤ) : ℤ) : K) *
            ((Nat.choose (k - 1) (m - k) : K) * y ^ (2 * k - 1 - m) * α ^ (m - k)) by
      rw [← Finset.sum_subset (Finset.filter_subset (fun k ↦ m - k ≤ k - 1) _)]
      · exact Finset.sum_congr rfl fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk
          rw [hk_coeff k hk.1.1, ite_eq_left ⟨hk.1.2, hk.2⟩]
      · intro k hk hnot; rw [Finset.mem_filter, not_and] at hnot
        have hk' := Finset.mem_Icc.mp hk
        rw [hk_coeff k hk'.1, ite_eq_right (by have := hnot hk; omega), mul_zero]]
    refine Finset.sum_bij (fun k _ ↦ (2 * k - 1 - m, m - k))
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk; rw [hDE_iff]; dsimp; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
        have h2 := (Prod.mk.inj heq).2; omega)
      (fun ⟨d, e⟩ hde ↦ by
        rw [hDE_iff] at hde; dsimp at hde
        exact ⟨d + e + 1, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
          by simp [show 2 * (d + e + 1) - 1 - m = d by omega,
            show m - (d + e + 1) = e by omega]⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk; dsimp only
        rw [show 2 * k - 1 - m + (m - k) = k - 1 by omega, show k - 1 + 1 = k by omega]
        push_cast; ring)
  have hPartB (M : ℤ) :
      ∑ e ∈ Finset.range (m + 1), (zchoose M (e : ℤ) : K) * α ^ e *
        ((single 1 1 ^ (2 * e + 1) *
          (1 + HahnSeries.C y * single 1 1) ^ (M - 1 - e) : K⸨X⸩)).coeff (m : ℤ) =
      ∑ de ∈ DE, y ^ de.1 * α ^ de.2 *
        ((zchoose M (de.2 : ℤ) * zchoose (M - 1 - de.2) (de.1 : ℤ) : ℤ) : K) := by
    rw [show ∑ e ∈ Finset.range (m + 1), (zchoose M (e : ℤ) : K) * α ^ e *
        ((single 1 1 ^ (2 * e + 1) *
          (1 + HahnSeries.C y * single 1 1) ^ (M - 1 - e) : K⸨X⸩)).coeff (m : ℤ) =
        ∑ e ∈ (Finset.range (m + 1)).filter (fun e ↦ 2 * e + 1 ≤ m),
          (zchoose M (e : ℤ) : K) * α ^ e *
            ((zchoose (M - 1 - e) ((m - 2 * e - 1 : ℕ) : ℤ) : K) * y ^ (m - 2 * e - 1)) by
      rw [← Finset.sum_subset (Finset.filter_subset (fun e ↦ 2 * e + 1 ≤ m) _)]
      · exact Finset.sum_congr rfl fun e he ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at he
          rw [single_one_pow, HahnSeries.coeff_single_mul, one_mul, coeff_one_add_C_mul_X_zpow,
            ite_eq_right (by omega),
            show (m : ℤ) - ((2 * e + 1 : ℕ) : ℤ) = ((m - 2 * e - 1 : ℕ) : ℤ) by omega,
            Int.toNat_natCast]
      · intro e he hnot; rw [Finset.mem_filter, not_and] at hnot
        rw [single_one_pow, HahnSeries.coeff_single_mul, one_mul, coeff_one_add_C_mul_X_zpow,
          ite_eq_left (by have := hnot he; omega), mul_zero]]
    refine Finset.sum_bij (fun e _ ↦ (m - 2 * e - 1, e))
      (fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at he; rw [hDE_iff]; dsimp; omega)
      (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2)
      (fun ⟨d, e⟩ hde ↦ by
        rw [hDE_iff] at hde; dsimp at hde
        exact ⟨e, by simp only [Finset.mem_filter, Finset.mem_range]; omega,
          by simp [show m - 2 * e - 1 = d by omega]⟩)
      (fun _ _ ↦ by dsimp only; push_cast; ring)
  rw [hPartA, hPartB A, hPartB B, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

/-- **Lemma 14 (`\TN`)**: for `n ≥ 1`, `t : ℕ`, and `x y α : K` with `y ≠ 0 ∨ α ≠ 0` in a
characteristic-zero field, extracts
`[z^n] (α z M(z) ((z M(z))^t - (z / (1 - x z))^t) / ((y + α z M(z))(1 + y z M(z))))`. -/
theorem coeff_straight_term3 {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (t : ℕ) (x y α : K) (hyα : y ≠ 0 ∨ α ≠ 0) :
    ((HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩) *
        ((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ t -
          (single 1 1 / (1 - HahnSeries.C x * single 1 1)) ^ t)) /
      ((HahnSeries.C y + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
        (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)))).coeff (n : ℤ) =
      ∑ cde ∈ straightTriples n t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          ((((t : ℚ) * ((n - 1).factorial : ℚ) /
              (((cde.2.1 : ℚ) + cde.2.2) * ((n : ℚ) - cde.1 - cde.2.2)) *
              invFact ((n : ℤ) - cde.1 - cde.2.1 - cde.2.2 - 1) *
              invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - 1) : ℚ)) : K) := by
  let W : K⸨X⸩ := 1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  have hWne : W ≠ 0 := by
    intro h0; have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
    simp [W, HahnSeries.C_apply, pow_two, single_mul_single] at hc
  let qW : K⸨X⸩ := single 1 1 / W
  let g : K⸨X⸩ := HahnSeries.C α * single 1 1 * (single 1 1 ^ t - qW ^ t) /
    ((HahnSeries.C y + HahnSeries.C α * single 1 1) * (1 + HahnSeries.C y * single 1 1))
  have hsub : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α) g =
      (HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩) *
        ((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ t -
          (single 1 1 / (1 - HahnSeries.C x * single 1 1)) ^ t)) /
        ((HahnSeries.C y + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
          (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩))) := by
    have hq : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α) qW =
        single 1 1 / (1 - HahnSeries.C x * single 1 1) :=
      motzkinCoord_laurentSubst_div_one_sub_x x y α
    simp only [g, map_div₀, map_mul, map_sub, map_pow, map_add,
      map_one (TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α)),
      substAlgEquiv_C, motzkinCoord_laurentSubst_single, hq, mul_assoc]
  rw [← hsub, coeff_subst_z_mul_motzkinGF, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
    zpow_natCast]
  let PF : K⸨X⸩ := 1 / (HahnSeries.C y + HahnSeries.C α * single 1 1) -
    single 1 1 / (1 + HahnSeries.C y * single 1 1)
  have hpf : ((1 - HahnSeries.C α * single 1 1 ^ 2) /
      ((HahnSeries.C y + HahnSeries.C α * single 1 1) *
        (1 + HahnSeries.C y * single 1 1)) : K⸨X⸩) = PF := by
    dsimp only [PF]
    rw [div_sub_div _ _ (C_add_C_mul_single_ne_zero hyα) (one_add_C_mul_single_ne_zero y)]
    congr 1; ring
  have hrew :
      g * (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) *
        (1 - HahnSeries.C α * single 1 1 ^ 2) =
      HahnSeries.C α * single ((t + 1 : ℕ) : ℤ) 1 *
        ∑ c ∈ Finset.range n,
          HahnSeries.C ((Nat.choose (n - 1) c : K) * x ^ c) * single (c : ℤ) 1 *
            ((W ^ ((n - 1 - c : ℕ) : ℤ) - W ^ (((n - 1 - c : ℕ) : ℤ) - t)) * PF) := by
    have hexp :
        (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) =
        ∑ c ∈ Finset.range n,
          HahnSeries.C ((Nat.choose (n - 1) c : K) * x ^ c) * single (c : ℤ) 1 *
            W ^ (n - 1 - c) := by
      rw [show (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) =
            HahnSeries.C x * single 1 1 + W by simp only [W, map_add]; ring,
        add_pow, show n - 1 + 1 = n by omega]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [mul_pow, single_one_pow, ← map_pow HahnSeries.C x c,
        show (Nat.choose (n - 1) c : K⸨X⸩) = HahnSeries.C (Nat.choose (n - 1) c : K) by simp,
        map_mul]; ring
    have hWt : (single 1 1 ^ t - qW ^ t : K⸨X⸩) = single 1 1 ^ t * (1 - W ^ (-(t : ℤ))) := by
      dsimp only [qW]; rw [div_pow, div_eq_mul_inv, ← zpow_natCast W t, ← zpow_neg]; ring
    have hWmul (c : ℕ) : (1 - W ^ (-(t : ℤ))) * W ^ (n - 1 - c) =
        W ^ ((n - 1 - c : ℕ) : ℤ) - W ^ (((n - 1 - c : ℕ) : ℤ) - t) := by
      rw [sub_mul, one_mul, ← zpow_natCast W (n - 1 - c), ← zpow_add₀ hWne]; congr 2; omega
    rw [hexp]; dsimp only [g]
    rw [hWt, show single ((t + 1 : ℕ) : ℤ) (1 : K) = single 1 1 * single 1 1 ^ t by
      rw [← pow_succ', single_one_pow]]
    calc HahnSeries.C α * single 1 1 * (single 1 1 ^ t * (1 - W ^ (-(t : ℤ)))) /
          ((HahnSeries.C y + HahnSeries.C α * single 1 1) * (1 + HahnSeries.C y * single 1 1)) *
          (∑ c ∈ Finset.range n,
            HahnSeries.C ((Nat.choose (n - 1) c : K) * x ^ c) * single (c : ℤ) 1 *
              W ^ (n - 1 - c)) * (1 - HahnSeries.C α * single 1 1 ^ 2)
        = HahnSeries.C α * (single 1 1 * single 1 1 ^ t) *
          ((1 - HahnSeries.C α * single 1 1 ^ 2) /
            ((HahnSeries.C y + HahnSeries.C α * single 1 1) *
              (1 + HahnSeries.C y * single 1 1))) *
          ((1 - W ^ (-(t : ℤ))) * ∑ c ∈ Finset.range n,
            HahnSeries.C ((Nat.choose (n - 1) c : K) * x ^ c) * single (c : ℤ) 1 *
              W ^ (n - 1 - c)) := by ring
      _ = _ := by
        rw [hpf, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [← hWmul c]; ring
  rw [hrew, mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sum]
  have hneg_vanish (A B : ℤ) {r : ℤ} (hr : r < 0) : ((W ^ A - W ^ B) * PF).coeff r = 0 := by
    obtain ⟨Q1, hQ1⟩ := sub_trinom_zpow_div_eq_coe (K := K) A B 0 hyα
    let u : K⟦X⟧ := PowerSeries.X * (PowerSeries.C y + PowerSeries.C α * PowerSeries.X)
    have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
    have h1u : (1 + (u : K⸨X⸩)) = W := by
      simp only [u, W, map_mul, map_add, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C, pow_two]
      ring
    have hps2 : (W ^ A - W ^ B) * (single 1 1 / (1 + HahnSeries.C y * single 1 1)) =
        ((((PowerSeries.binomialSeries K A).subst u - (PowerSeries.binomialSeries K B).subst u) *
          PowerSeries.X * invOneSubMulX (-y) : K⟦X⟧) : K⸨X⸩) := by
      have hiy : (invOneSubMulX (-y) : K⸨X⸩) = (1 + HahnSeries.C y * single 1 1)⁻¹ := by
        simpa [map_neg, neg_mul, sub_neg_eq_add, one_div] using invOneSubMulX_coe (K := K) (-y)
      rw [← h1u, ← binomialSeries_subst_coe hu0 A, ← binomialSeries_subst_coe hu0 B]
      simp only [map_mul, map_sub, PowerSeries.coe_X, hiy, div_eq_mul_inv]; ring
    dsimp only [PF]
    rw [mul_sub, mul_one_div, hQ1, hps2, ← map_sub, PowerSeries.coeff_coe, ite_eq_left hr]
  let Q : ℕ → ℕ → ℕ → ℚ := fun c d e ↦
    (Nat.choose (n - 1) c : ℚ) *
      ((zchoose ((n - 1 - c : ℕ) : ℤ) ((d + e + 1 : ℕ) : ℤ) : ℚ) * (Nat.choose (d + e) e : ℚ) -
        (zchoose (((n - 1 - c : ℕ) : ℤ) - t) ((d + e + 1 : ℕ) : ℤ) : ℚ) *
          (Nat.choose (d + e) e : ℚ) -
        (zchoose ((n - 1 - c : ℕ) : ℤ) (e : ℤ) : ℚ) *
          (zchoose (((n - 1 - c : ℕ) : ℤ) - 1 - e) (d : ℤ) : ℚ) +
        (zchoose (((n - 1 - c : ℕ) : ℤ) - t) (e : ℤ) : ℚ) *
          (zchoose ((((n - 1 - c : ℕ) : ℤ) - t) - 1 - e) (d : ℤ) : ℚ))
  have hterm_c (c : ℕ) (_ : c ∈ Finset.range n) :
      α * (HahnSeries.C ((Nat.choose (n - 1) c : K) * x ^ c) * single (c : ℤ) 1 *
        ((W ^ ((n - 1 - c : ℕ) : ℤ) - W ^ (((n - 1 - c : ℕ) : ℤ) - t)) * PF)).coeff
        ((n : ℤ) - ((t + 1 : ℕ) : ℤ)) =
      if c + t + 1 ≤ n then
        ∑ de ∈ ((Finset.range (n - c - t) ×ˢ Finset.range (n - c - t)).filter
            (fun p ↦ p.1 + 2 * p.2 + 1 = n - c - t - 1)),
          x ^ c * y ^ de.1 * α ^ (de.2 + 1) * (Q c de.1 de.2 : K)
      else 0 := by
    rw [mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      HahnSeries.coeff_single_mul, one_mul]
    split_ifs with hct
    · set m : ℕ := n - c - t - 1
      rw [show (n : ℤ) - ((t + 1 : ℕ) : ℤ) - (c : ℤ) = (m : ℤ) by omega,
        coeff_lemma14_inner ((n - 1 - c : ℕ) : ℤ) (((n - 1 - c : ℕ) : ℤ) - t) m hyα,
        show n - c - t = m + 1 by omega, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun de _ ↦ by dsimp only [Q]; rw [pow_succ α de.2]; push_cast; ring
    · rw [hneg_vanish _ _ (by omega), mul_zero, mul_zero]
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm_c, ← Finset.sum_subset
      (Finset.filter_subset (fun c ↦ c + t + 1 ≤ n) (Finset.range n))]
  · rw [show (∑ c ∈ (Finset.range n).filter (fun c ↦ c + t + 1 ≤ n),
          if c + t + 1 ≤ n then
            ∑ de ∈ ((Finset.range (n - c - t) ×ˢ Finset.range (n - c - t)).filter
                (fun p ↦ p.1 + 2 * p.2 + 1 = n - c - t - 1)),
              x ^ c * y ^ de.1 * α ^ (de.2 + 1) * (Q c de.1 de.2 : K)
          else 0) =
        ∑ c ∈ (Finset.range n).filter (fun c ↦ c + t + 1 ≤ n),
          ∑ de ∈ ((Finset.range (n - c - t) ×ˢ Finset.range (n - c - t)).filter
              (fun p ↦ p.1 + 2 * p.2 + 1 = n - c - t - 1)),
            x ^ c * y ^ de.1 * α ^ (de.2 + 1) * (Q c de.1 de.2 : K) by
      exact Finset.sum_congr rfl fun c hc ↦ ite_eq_left (Finset.mem_filter.mp hc).2,
      Finset.sum_sigma']
    let rhsTerm : ℕ × ℕ × ℕ → K := fun cde ↦
      x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
        ((((t : ℚ) * ((n - 1).factorial : ℚ) /
            (((cde.2.1 : ℚ) + cde.2.2) * ((n : ℚ) - cde.1 - cde.2.2)) *
            invFact ((n : ℤ) - cde.1 - cde.2.1 - cde.2.2 - 1) *
            invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - 1) : ℚ)) : K)
    change _ = ∑ cde ∈ straightTriples n t, rhsTerm cde
    rw [show ∑ cde ∈ straightTriples n t, rhsTerm cde =
        ∑ cde ∈ (straightTriples n t).filter (fun p ↦ 1 ≤ p.2.2), rhsTerm cde by
      rw [← Finset.sum_subset (Finset.filter_subset (fun p : ℕ × ℕ × ℕ ↦ 1 ≤ p.2.2) _)]
      intro cde hcde hnot; rw [Finset.mem_filter, not_and] at hnot
      have he0 : cde.2.2 = 0 := by have := hnot hcde; omega
      simp [rhsTerm, he0]]
    refine Finset.sum_bij (fun s _ ↦ (s.1, s.2.1, s.2.2 + 1))
      (fun s hs ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hs
        simp only [Finset.mem_filter, mem_straightTriples]; omega)
      (fun ⟨c₁, ⟨d₁, e₁⟩⟩ _ ⟨c₂, ⟨d₂, e₂⟩⟩ _ heq ↦ by
        simp only [Prod.mk.injEq, add_left_inj] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq; rfl)
      (fun ⟨c, d, e⟩ hmem ↦ by
        simp only [Finset.mem_filter, mem_straightTriples] at hmem
        refine ⟨⟨c, (d, e - 1)⟩, ?_, by simp [show e - 1 + 1 = e by omega]⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩)
      (fun s hs ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hs
        dsimp only [rhsTerm, Q]
        rw [lemma14_coeff_rat_id (by omega : s.1 + s.2.1 + 2 * (s.2.2 + 1) + t = n)])
  · intro c hc hnot
    rw [Finset.mem_filter, not_and] at hnot
    exact ite_eq_right (hnot hc)

end Papers.arxiv_2501_09208
