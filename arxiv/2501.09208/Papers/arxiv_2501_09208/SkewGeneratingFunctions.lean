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

public import Papers.arxiv_2501_09208.SkewDecompositions

/-!
# Generating Functions for Skew Admissible Motzkin Words (Proposition 10 and Section 9)

This file formalizes Proposition 10 (Eqs. (3.9)–(3.10)) and its `x = y = α = 1` specializations
Eqs. (9.1)–(9.2) from Krattenthaler's *Refined enumeration of two-rowed set-valued standard
tableaux via two-coloured Motzkin paths* (`arXiv:2501.09208v2`).

## Main declarations

* `Papers.arxiv_2501_09208.admissibleMotzkinGF_pos_lt_eq`: Proposition 10, Eq. (3.9) (`t < f`).
* `Papers.arxiv_2501_09208.admissibleMotzkinGF_pos_ge_eq`: Proposition 10, Eq. (3.10) (`f ≤ t`).
* `Papers.arxiv_2501_09208.admissibleMotzkinGF_pos_lt_spec_one`: specialization (9.1) at
  `x = y = α = 1` (`t < f`).
* `Papers.arxiv_2501_09208.admissibleMotzkinGF_pos_ge_spec_one`: specialization (9.2) at
  `x = y = α = 1` (`f ≤ t`).

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`):
* Section 3, Proposition 10 (`\TJ`), Eqs. (3.9)–(3.10) (`\Aff`, `\Agg`):
  `admissibleMotzkinGF_pos_lt_eq`, `admissibleMotzkinGF_pos_ge_eq`.
* Section 9, Eqs. (9.1)–(9.2) (`\AL`, `\AN`):
  `admissibleMotzkinGF_pos_lt_spec_one`, `admissibleMotzkinGF_pos_ge_spec_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Laurent-series shorthand and algebraic evaluation of `S₁, S₂, S₃, S₄, S₅, S₆` -/

private noncomputable def lU0 {K : Type*} [Field K] (c : K) : K⸨X⸩ :=
  single 1 1 / (1 - HahnSeries.C c * single 1 1)

private noncomputable def lU {K : Type*} [Field K] (x y α : K) : K⸨X⸩ :=
  single 1 1 * (motzkinGF x y α : K⸨X⸩)

private noncomputable def lV {K : Type*} [Field K] (x y α : K) : K⸨X⸩ :=
  HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩)

private noncomputable def lQ {K : Type*} [Field K] (x y α : K) : K⸨X⸩ :=
  HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2

private theorem lV_eq_C_mul_lU {K : Type*} [Field K] (x y α : K) :
    lV x y α = HahnSeries.C α * lU x y α := by
  simp only [lV, lU]; ring

private theorem lQ_eq_lV_mul_lU {K : Type*} [Field K] (x y α : K) :
    lQ x y α = lV x y α * lU x y α := by
  simp only [lQ, lV, lU]; ring

private theorem lQ_eq_C_mul_lU_sq {K : Type*} [Field K] (x y α : K) :
    lQ x y α = HahnSeries.C α * lU x y α ^ 2 := by
  simp only [lQ, lU]; ring

private theorem one_add_C_mul_lU_ne_zero {K : Type*} [Field K] (c x y α : K) :
    (1 + HahnSeries.C c * lU x y α : K⸨X⸩) ≠ 0 := by
  simpa only [lU, mul_assoc] using one_add_C_mul_single_mul_motzkinGF_ne_zero c x y α

private theorem C_add_lV_ne_zero {K : Type*} [Field K] {c x y α : K} (h : c ≠ 0 ∨ α ≠ 0) :
    (HahnSeries.C c + lV x y α : K⸨X⸩) ≠ 0 :=
  C_add_C_mul_single_mul_motzkinGF_ne_zero h

private theorem one_sub_lQ_ne_zero {K : Type*} [Field K] (x y α : K) :
    (1 - lQ x y α : K⸨X⸩) ≠ 0 :=
  one_sub_C_mul_single_sq_mul_motzkinGF_sq_ne_zero α x y α

private theorem one_sub_lU0_mul_lV_ne_zero {K : Type*} [Field K] (c x y α : K) :
    (1 - lU0 c * lV x y α : K⸨X⸩) ≠ 0 := by
  intro h0
  have hm := congrArg (· * (1 - HahnSeries.C c * single 1 1)) h0
  have hmul : (1 - lU0 c * lV x y α) * (1 - HahnSeries.C c * single 1 1) =
      1 - HahnSeries.C c * single 1 1 -
        HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) := by
    have hne := one_sub_C_mul_single_ne_zero (K := K) c
    simp only [lU0, lV]
    rw [sub_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hne]; ring
  rw [hmul, zero_mul] at hm
  exact one_sub_C_mul_single_sub_C_mul_single_sq_mul_motzkinGF_ne_zero c α x y α hm

private theorem lU0_div_one_sub_lU0_lV {K : Type*} [Field K] (x y α : K) :
    lU0 x / (1 - lU0 x * lV x y α) = lU x y α / (1 + HahnSeries.C y * lU x y α) := by
  simpa only [lU0, lU, lV, mul_assoc] using one_sub_UV_coe_inv x y α

private theorem lV0_div_one_sub_lV0_lV {K : Type*} [Field K] (x y α : K) :
    lU0 y / (1 - lU0 y * lV x y α) = lU x y α / (1 + HahnSeries.C x * lU x y α) := by
  simpa only [lU0, lU, lV, mul_assoc] using one_sub_VV_coe_inv x y α

private theorem lU_sub_lU0 {K : Type*} [Field K] (x y α : K) :
    lU x y α - lU0 x = lU0 x * lU x y α * (HahnSeries.C y + lV x y α) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (U_sub_U0_eq x y α)
  simp only [map_sub, map_mul, map_add, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C,
    invOneSubCX_coe] at h
  have h' : lU x y α - single 1 1 * (1 / (1 - HahnSeries.C x * single 1 1)) =
      single 1 1 * (1 / (1 - HahnSeries.C x * single 1 1)) * lU x y α *
        (HahnSeries.C y + lV x y α) := by simpa only [lU, lV, mul_assoc] using h
  rwa [mul_div_assoc', mul_one] at h'

private theorem lU_sub_lV0 {K : Type*} [Field K] (x y α : K) :
    lU x y α - lU0 y = lU0 y * lU x y α * (HahnSeries.C x + lV x y α) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (U_sub_V0_eq x y α)
  simp only [map_sub, map_mul, map_add, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C,
    invOneSubCX_coe] at h
  have h' : lU x y α - single 1 1 * (1 / (1 - HahnSeries.C y * single 1 1)) =
      single 1 1 * (1 / (1 - HahnSeries.C y * single 1 1)) * lU x y α *
        (HahnSeries.C x + lV x y α) := by simpa only [lU, lV, mul_assoc] using h
  rwa [mul_div_assoc', mul_one] at h'

private theorem geom_sum_shift_eq {K : Type*} [Field K] {a b d : K} (hd : d ≠ 0)
    (hab : b - a = a * b * d) (m : ℕ) :
    ∑ k ∈ Finset.range m, a ^ (k + 1) * b ^ (m - k) = (b ^ m - a ^ m) / d := by
  have hfac : ∑ k ∈ Finset.range m, a ^ (k + 1) * b ^ (m - k) =
      a * b * ∑ k ∈ Finset.range m, a ^ k * b ^ (m - 1 - k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := Finset.mem_range.mp hk
    rw [pow_succ a k, show m - k = (m - 1 - k) + 1 by omega, pow_succ b]; ring
  rw [hfac]; refine eq_div_of_mul_eq hd ?_
  calc a * b * (∑ k ∈ Finset.range m, a ^ k * b ^ (m - 1 - k)) * d
      = (∑ k ∈ Finset.range m, a ^ k * b ^ (m - 1 - k)) * (a * b * d) := by ring
    _ = (∑ k ∈ Finset.range m, a ^ k * b ^ (m - 1 - k)) * (b - a) := by rw [← hab]
    _ = b ^ m - a ^ m := geom_sum_sub_mul_eq _ _ m

private theorem sum_lU0_lU_eq {K : Type*} [Field K] {x y α : K} (hyα : y ≠ 0 ∨ α ≠ 0) (m : ℕ) :
    ∑ k ∈ Finset.range m, lU0 x ^ (k + 1) * lU x y α ^ (m - k) =
      (lU x y α ^ m - lU0 x ^ m) / (HahnSeries.C y + lV x y α) :=
  geom_sum_shift_eq (C_add_lV_ne_zero hyα) (lU_sub_lU0 x y α) m

private theorem sum_lV0_lU_eq {K : Type*} [Field K] {x y α : K} (hxα : x ≠ 0 ∨ α ≠ 0) (m : ℕ) :
    ∑ k ∈ Finset.range m, lU0 y ^ (k + 1) * lU x y α ^ (m - k) =
      (lU x y α ^ m - lU0 y ^ m) / (HahnSeries.C x + lV x y α) :=
  geom_sum_shift_eq (C_add_lV_ne_zero hxα) (lU_sub_lV0 x y α) m

private theorem geom_sum_lU0_lV {K : Type*} [Field K] (c x y α : K) (m : ℕ) :
    ∑ j ∈ Finset.range m, (lU0 c * lV x y α) ^ j =
      (1 - (lU0 c * lV x y α) ^ m) / (1 - lU0 c * lV x y α) :=
  eq_div_of_mul_eq (one_sub_lU0_mul_lV_ne_zero c x y α) (geom_sum_one_sub_mul_eq _ m)

private theorem sum_Icc_eq_sum_range {α : Type*} [AddCommMonoid α] (a m : ℕ) (g : ℕ → α) :
    ∑ s ∈ Finset.Icc (a + 1) (a + m), g s = ∑ j ∈ Finset.range m, g (a + 1 + j) := by
  have hrng : Finset.Icc (a + 1) (a + m) = (Finset.range m).image (fun j ↦ a + 1 + j) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨s - (a + 1), by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hrng, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

private theorem motzkinNoUmberZeroGF_coe_eq {K : Type*} [Field K] (x y α : K) :
    (motzkinNoUmberZeroGF x y α : K⸨X⸩) =
      (motzkinGF x y α : K⸨X⸩) / (1 + HahnSeries.C x * lU x y α) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (motzkinGF_eq_M0_mul_one_add_xU x y α)
  simp only [map_mul, map_add, map_one, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C] at h
  have h' : (motzkinGF x y α : K⸨X⸩) =
      (motzkinNoUmberZeroGF x y α : K⸨X⸩) * (1 + HahnSeries.C x * lU x y α) := by
    simpa only [lU, mul_assoc] using h
  exact eq_div_of_mul_eq (one_add_C_mul_lU_ne_zero x x y α) h'.symm

private theorem motzkinNoUmberZeroWalkGF_coe_pos {K : Type*} [Field K] (x y α : K)
    {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    (motzkinNoUmberZeroWalkGF a t x y α : K⸨X⸩) =
      lV x y α ^ a * (motzkinNoUmberZeroGF x y α : K⸨X⸩) * lU x y α ^ t +
        (motzkinGF x y α : K⸨X⸩) *
          (if t ≤ a then lV x y α ^ (a - t) * (1 - lQ x y α ^ t)
           else lU x y α ^ (t - a) * (1 - lQ x y α ^ a)) / (1 - lQ x y α) := by
  rw [motzkinNoUmberZeroWalkGF_eq]
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  cases t with
  | zero => simp [lU, lV]
  | succ t' =>
    have hdiv_E : (motzkinWalkGF a' t' x y α : K⸨X⸩) =
        (motzkinGF x y α : K⸨X⸩) *
          (if t' + 1 ≤ a' + 1 then lV x y α ^ (a' + 1 - (t' + 1)) * (1 - lQ x y α ^ (t' + 1))
           else lU x y α ^ (t' + 1 - (a' + 1)) * (1 - lQ x y α ^ (a' + 1))) / (1 - lQ x y α) := by
      refine eq_div_of_mul_eq (one_sub_lQ_ne_zero x y α) ?_
      rw [show (1 - lQ x y α : K⸨X⸩) =
        ((1 - PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2 : K⟦X⟧) : K⸨X⸩) by
          simp [lQ, HahnSeries.ofPowerSeries_C], ← PowerSeries.coe_mul]
      split_ifs with hta
      · rw [congrArg (HahnSeries.ofPowerSeries ℤ K)
          (motzkinWalkGF_mul_one_sub_of_le (by omega : t' ≤ a') x y α),
          show a' + 1 - (t' + 1) = a' - t' by omega]
        simp [lV, lQ, HahnSeries.ofPowerSeries_C]; ring
      · rw [congrArg (HahnSeries.ofPowerSeries ℤ K)
          (motzkinWalkGF_mul_one_sub_of_ge (by omega : a' ≤ t') x y α),
          show t' + 1 - (a' + 1) = t' - a' by omega]
        simp [lU, lQ, HahnSeries.ofPowerSeries_C]; ring
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, ↓reduceIte,
      Nat.add_sub_cancel, map_add, map_mul, map_pow, PowerSeries.coe_X,
      HahnSeries.ofPowerSeries_C]
    rw [hdiv_E]; simp only [lU, lV, lQ]; ring

private theorem sum_S1_eq {K : Type*} [Field K] {x y α : K} (hxα : x ≠ 0 ∨ α ≠ 0) (f t : ℕ) :
    ∑ s ∈ Finset.Icc 1 f,
      (HahnSeries.C α * lU0 y) ^ s * single 1 1 *
        (lV x y α ^ (f - s + 1) * (motzkinNoUmberZeroGF x y α : K⸨X⸩) * lU x y α ^ t) =
      HahnSeries.C α ^ (f + 1) * lU x y α ^ (t + 1) / (1 + HahnSeries.C x * lU x y α) *
        ((lU x y α ^ f - lU0 y ^ f) / (HahnSeries.C x + lV x y α)) := by
  rw [show Finset.Icc 1 f = Finset.Icc (0 + 1) (0 + f) by simp, sum_Icc_eq_sum_range,
    ← sum_lV0_lU_eq hxα f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  have hα : (HahnSeries.C α : K⸨X⸩) ^ (k + 1) * HahnSeries.C α ^ (f - k) =
      HahnSeries.C α ^ (f + 1) := by rw [← pow_add]; congr 1; omega
  have hU : single 1 1 * (motzkinGF x y α : K⸨X⸩) = lU x y α := rfl
  rw [show 0 + 1 + k = k + 1 by omega, show f - (k + 1) + 1 = f - k by omega,
    motzkinNoUmberZeroGF_coe_eq, lV_eq_C_mul_lU, mul_pow, mul_pow, pow_succ' (lU x y α) t]
  calc HahnSeries.C α ^ (k + 1) * lU0 y ^ (k + 1) * single 1 1 *
        (HahnSeries.C α ^ (f - k) * lU x y α ^ (f - k) *
          ((motzkinGF x y α : K⸨X⸩) / (1 + HahnSeries.C x * lU x y α)) * lU x y α ^ t)
      = (HahnSeries.C α ^ (k + 1) * HahnSeries.C α ^ (f - k)) *
          (single 1 1 * (motzkinGF x y α : K⸨X⸩)) * lU x y α ^ t /
          (1 + HahnSeries.C x * lU x y α) * (lU0 y ^ (k + 1) * lU x y α ^ (f - k)) := by ring
    _ = _ := by rw [hα, hU]; ring

private theorem sum_S2_lt_eq {K : Type*} [Field K] {x y α : K} (hxα : x ≠ 0 ∨ α ≠ 0)
    {f t : ℕ} (htf : t < f) :
    ∑ s ∈ Finset.Icc 1 (f - t),
      (HahnSeries.C α * lU0 y) ^ s * single 1 1 *
        ((motzkinGF x y α : K⸨X⸩) *
          (lV x y α ^ (f - s + 1 - t) * (1 - lQ x y α ^ t)) / (1 - lQ x y α)) =
      HahnSeries.C α ^ (f - t + 1) * lU x y α *
        ((lU x y α ^ (f - t) - lU0 y ^ (f - t)) / (HahnSeries.C x + lV x y α)) *
        ((1 - lQ x y α ^ t) / (1 - lQ x y α)) := by
  rw [show Finset.Icc 1 (f - t) = Finset.Icc (0 + 1) (0 + (f - t)) by simp,
    sum_Icc_eq_sum_range, ← sum_lV0_lU_eq hxα (f - t), mul_right_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  have hα : (HahnSeries.C α : K⸨X⸩) ^ (k + 1) * HahnSeries.C α ^ (f - t - k) =
      HahnSeries.C α ^ (f - t + 1) := by rw [← pow_add]; congr 1; omega
  have hU : single 1 1 * (motzkinGF x y α : K⸨X⸩) = lU x y α := rfl
  rw [show 0 + 1 + k = k + 1 by omega, show f - (k + 1) + 1 - t = f - t - k by omega,
    lV_eq_C_mul_lU, mul_pow, mul_pow]
  calc HahnSeries.C α ^ (k + 1) * lU0 y ^ (k + 1) * single 1 1 *
        ((motzkinGF x y α : K⸨X⸩) *
          (HahnSeries.C α ^ (f - t - k) * lU x y α ^ (f - t - k) * (1 - lQ x y α ^ t)) /
            (1 - lQ x y α))
      = (HahnSeries.C α ^ (k + 1) * HahnSeries.C α ^ (f - t - k)) *
          (single 1 1 * (motzkinGF x y α : K⸨X⸩)) * ((1 - lQ x y α ^ t) / (1 - lQ x y α)) *
          (lU0 y ^ (k + 1) * lU x y α ^ (f - t - k)) := by ring
    _ = _ := by rw [hα, hU]

private theorem sum_S3_core {K : Type*} [Field K] {x y α : K} (hxα : x ≠ 0 ∨ α ≠ 0)
    (a b m : ℕ) :
    ∑ j ∈ Finset.range m,
      (HahnSeries.C α * lU0 y) ^ (a + 1 + j) * single 1 1 *
        ((motzkinGF x y α : K⸨X⸩) *
          (lU x y α ^ (b + j) * (1 - lQ x y α ^ (m - j))) / (1 - lQ x y α)) =
      (HahnSeries.C α * lU0 y) ^ a *
        ((1 - (lU0 y * lV x y α) ^ m) / (1 + HahnSeries.C x * lU x y α)) *
        (HahnSeries.C α * lU x y α ^ (b + 2) / (1 - lQ x y α)) -
      HahnSeries.C α ^ (a + m + 1) * lU0 y ^ a *
        ((lU x y α ^ m - lU0 y ^ m) / (HahnSeries.C x + lV x y α)) *
        (lU x y α ^ (b + m + 1) / (1 - lQ x y α)) := by
  have h1 : (HahnSeries.C α * lU0 y) ^ a *
        ((1 - (lU0 y * lV x y α) ^ m) / (1 + HahnSeries.C x * lU x y α)) *
        (HahnSeries.C α * lU x y α ^ (b + 2) / (1 - lQ x y α)) =
      ((HahnSeries.C α * lU0 y) ^ a * (HahnSeries.C α * lU0 y * lU x y α ^ (b + 1)) /
        (1 - lQ x y α)) * ∑ j ∈ Finset.range m, (lU0 y * lV x y α) ^ j := by
    rw [geom_sum_lU0_lV]
    calc _ = (HahnSeries.C α * lU0 y) ^ a * (1 - (lU0 y * lV x y α) ^ m) *
            (HahnSeries.C α * lU x y α ^ (b + 1) / (1 - lQ x y α)) *
            (lU x y α / (1 + HahnSeries.C x * lU x y α)) := by
          rw [show b + 2 = (b + 1) + 1 by omega, pow_succ (lU x y α)]; ring
      _ = _ := by rw [← lV0_div_one_sub_lV0_lV]; ring
  rw [h1, ← sum_lV0_lU_eq hxα m, mul_right_comm _ (∑ _ ∈ _, _), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  have hU : single 1 1 * (motzkinGF x y α : K⸨X⸩) = lU x y α := rfl
  have ht1 : (HahnSeries.C α * lU0 y) ^ (a + 1 + j) * (lU x y α * lU x y α ^ (b + j)) =
      (HahnSeries.C α * lU0 y) ^ a * (HahnSeries.C α * lU0 y * lU x y α ^ (b + 1)) *
        (lU0 y * lV x y α) ^ j := by
    rw [pow_add _ (a + 1) j, pow_succ _ a, pow_add (lU x y α) b j, pow_succ' (lU x y α) b,
      lV_eq_C_mul_lU, mul_pow, mul_pow, mul_pow]; ring
  have ht2 : (HahnSeries.C α * lU0 y) ^ (a + 1 + j) * (lU x y α * lU x y α ^ (b + j)) *
      lQ x y α ^ (m - j) =
      HahnSeries.C α ^ (a + m + 1) * lU0 y ^ a * lU x y α ^ (b + m + 1) *
        (lU0 y ^ (j + 1) * lU x y α ^ (m - j)) := by
    rw [lQ_eq_C_mul_lU_sq, mul_pow, mul_pow, ← pow_mul]
    have hα : (HahnSeries.C α : K⸨X⸩) ^ (a + 1 + j) * HahnSeries.C α ^ (m - j) =
        HahnSeries.C α ^ (a + m + 1) := by rw [← pow_add]; congr 1; omega
    have hV0p : lU0 y ^ (a + 1 + j) = lU0 y ^ a * lU0 y ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    have hUp : lU x y α * lU x y α ^ (b + j) * lU x y α ^ (2 * (m - j)) =
        lU x y α ^ (b + m + 1) * lU x y α ^ (m - j) := by
      rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
    calc HahnSeries.C α ^ (a + 1 + j) * lU0 y ^ (a + 1 + j) * (lU x y α * lU x y α ^ (b + j)) *
          (HahnSeries.C α ^ (m - j) * lU x y α ^ (2 * (m - j)))
        = (HahnSeries.C α ^ (a + 1 + j) * HahnSeries.C α ^ (m - j)) * lU0 y ^ (a + 1 + j) *
            (lU x y α * lU x y α ^ (b + j) * lU x y α ^ (2 * (m - j))) := by ring
      _ = _ := by rw [hα, hV0p, hUp]; ring
  calc (HahnSeries.C α * lU0 y) ^ (a + 1 + j) * single 1 1 *
        ((motzkinGF x y α : K⸨X⸩) * (lU x y α ^ (b + j) * (1 - lQ x y α ^ (m - j))) /
          (1 - lQ x y α))
      = ((HahnSeries.C α * lU0 y) ^ (a + 1 + j) *
          ((single 1 1 * (motzkinGF x y α : K⸨X⸩)) * lU x y α ^ (b + j)) -
          (HahnSeries.C α * lU0 y) ^ (a + 1 + j) *
            ((single 1 1 * (motzkinGF x y α : K⸨X⸩)) * lU x y α ^ (b + j)) *
            lQ x y α ^ (m - j)) / (1 - lQ x y α) := by ring
    _ = _ := by rw [hU, ht2, ht1]; ring

private theorem sum_S3_lt_eq {K : Type*} [Field K] {x y α : K} (hxα : x ≠ 0 ∨ α ≠ 0)
    {f t : ℕ} (htf : t < f) :
    ∑ s ∈ Finset.Icc (f - t + 1) f,
      (HahnSeries.C α * lU0 y) ^ s * single 1 1 *
        ((motzkinGF x y α : K⸨X⸩) *
          (lU x y α ^ (t - (f - s + 1)) * (1 - lQ x y α ^ (f - s + 1))) / (1 - lQ x y α)) =
      (HahnSeries.C α * lU0 y) ^ (f - t) *
        ((1 - (lU0 y * lV x y α) ^ t) / (1 + HahnSeries.C x * lU x y α)) *
        (HahnSeries.C α * lU x y α ^ 2 / (1 - lQ x y α)) -
      HahnSeries.C α ^ (f + 1) * lU0 y ^ (f - t) *
        ((lU x y α ^ t - lU0 y ^ t) / (HahnSeries.C x + lV x y α)) *
        (lU x y α ^ (t + 1) / (1 - lQ x y α)) := by
  rw [show Finset.Icc (f - t + 1) f = Finset.Icc (f - t + 1) (f - t + t) by congr 1; omega,
    sum_Icc_eq_sum_range, Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_range.mp hj
      rw [show f - (f - t + 1 + j) + 1 = t - j by omega, show t - (t - j) = 0 + j by omega],
    sum_S3_core hxα (f - t) 0 t, show f - t + t + 1 = f + 1 by omega, zero_add, zero_add]

private theorem sum_S3_ge_eq {K : Type*} [Field K] {x y α : K} (hxα : x ≠ 0 ∨ α ≠ 0)
    {f t : ℕ} (hft : f ≤ t) :
    ∑ s ∈ Finset.Icc 1 f,
      (HahnSeries.C α * lU0 y) ^ s * single 1 1 *
        ((motzkinGF x y α : K⸨X⸩) *
          (lU x y α ^ (t - (f - s + 1)) * (1 - lQ x y α ^ (f - s + 1))) / (1 - lQ x y α)) =
      (1 - (lU0 y * lV x y α) ^ f) / (1 + HahnSeries.C x * lU x y α) *
        (HahnSeries.C α * lU x y α ^ (t - f + 2) / (1 - lQ x y α)) -
      HahnSeries.C α ^ (f + 1) *
        ((lU x y α ^ f - lU0 y ^ f) / (HahnSeries.C x + lV x y α)) *
        (lU x y α ^ (t + 1) / (1 - lQ x y α)) := by
  rw [show Finset.Icc 1 f = Finset.Icc (0 + 1) (0 + f) by simp, sum_Icc_eq_sum_range,
    Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_range.mp hj
      rw [show f - (0 + 1 + j) + 1 = f - j by omega, show t - (f - j) = t - f + j by omega],
    sum_S3_core hxα 0 (t - f) f, pow_zero, pow_zero, one_mul, zero_add, mul_one,
    show t - f + f + 1 = t + 1 by omega]

private theorem sum_S1_add_S3_ge_eq {K : Type*} [Field K] {x y α : K} (hxα : x ≠ 0 ∨ α ≠ 0)
    {f t : ℕ} (hft : f ≤ t) :
    HahnSeries.C α ^ (f + 1) * lU x y α ^ (t + 1) / (1 + HahnSeries.C x * lU x y α) *
        ((lU x y α ^ f - lU0 y ^ f) / (HahnSeries.C x + lV x y α)) +
      ((1 - (lU0 y * lV x y α) ^ f) / (1 + HahnSeries.C x * lU x y α) *
        (HahnSeries.C α * lU x y α ^ (t - f + 2) / (1 - lQ x y α)) -
      HahnSeries.C α ^ (f + 1) *
        ((lU x y α ^ f - lU0 y ^ f) / (HahnSeries.C x + lV x y α)) *
        (lU x y α ^ (t + 1) / (1 - lQ x y α))) =
      (HahnSeries.C α * lU x y α ^ (t - f + 2) -
        HahnSeries.C α ^ (f + 1) * lU x y α ^ (f + t + 2)) /
        ((1 + HahnSeries.C x * lU x y α) * (1 - lQ x y α)) := by
  have hd1 := one_add_C_mul_lU_ne_zero (K := K) x x y α
  have hd2 := C_add_lV_ne_zero (K := K) (x := x) (y := y) hxα
  have hd3 := one_sub_lQ_ne_zero (K := K) x y α
  have hpow1 : lU x y α ^ (t + 1) * lU x y α * lU x y α ^ f = lU x y α ^ (f + t + 2) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have hpow2 : (lV x y α * lU0 y) ^ f * (HahnSeries.C α * lU x y α ^ (t - f + 2)) =
      HahnSeries.C α ^ (f + 1) * lU0 y ^ f * (lU x y α ^ (t + 1) * lU x y α) := by
    rw [lV_eq_C_mul_lU, mul_pow, mul_pow, pow_succ (HahnSeries.C α) f]
    have hUp : lU x y α ^ f * lU x y α ^ (t - f + 2) = lU x y α ^ (t + 1) * lU x y α := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    calc HahnSeries.C α ^ f * lU x y α ^ f * lU0 y ^ f * (HahnSeries.C α * lU x y α ^ (t - f + 2))
        = (HahnSeries.C α ^ f * HahnSeries.C α) * lU0 y ^ f *
            (lU x y α ^ f * lU x y α ^ (t - f + 2)) := by ring
      _ = _ := by rw [hUp]
  field_simp [hd1, hd2, hd3]
  rw [lQ_eq_lV_mul_lU]
  linear_combination
    -(HahnSeries.C α ^ (f + 1) * (HahnSeries.C x + lV x y α)) * hpow1 -
      (HahnSeries.C x + lV x y α) * hpow2

private theorem sum_S4_exact {K : Type*} [Field K] (x y α : K) (f t N : ℕ) :
    ∑ s ∈ Finset.range (N + 1),
      lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
        (lV x y α ^ (s + f) * (motzkinNoUmberZeroGF x y α : K⸨X⸩) * lU x y α ^ t) =
      (HahnSeries.C α ^ (f + 1) * lU x y α ^ (f + t + 2) /
        ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α))) *
        (1 - (lU0 x * lV x y α) ^ (N + 1)) := by
  have h1 : HahnSeries.C α ^ (f + 1) * lU x y α ^ (f + t + 2) /
      ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α)) *
      (1 - (lU0 x * lV x y α) ^ (N + 1)) =
      (HahnSeries.C α * single 1 1 * (motzkinNoUmberZeroGF x y α : K⸨X⸩) *
        lV x y α ^ f * lU x y α ^ t * lU0 x) *
        ∑ s ∈ Finset.range (N + 1), (lU0 x * lV x y α) ^ s := by
    have hU : single 1 1 * (motzkinGF x y α : K⸨X⸩) = lU x y α := rfl
    have hpow : lU x y α ^ f * lU x y α ^ t * lU x y α * lU x y α = lU x y α ^ (f + t + 2) := by
      rw [← pow_add, ← pow_succ, ← pow_succ]
    have hVf : lV x y α ^ f = HahnSeries.C α ^ f * lU x y α ^ f := by
      rw [lV_eq_C_mul_lU, mul_pow]
    rw [geom_sum_lU0_lV, motzkinNoUmberZeroGF_coe_eq, hVf]
    symm
    calc _ = (HahnSeries.C α * HahnSeries.C α ^ f) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
            lU x y α ^ f * lU x y α ^ t / (1 + HahnSeries.C x * lU x y α) *
            (lU0 x / (1 - lU0 x * lV x y α)) * (1 - (lU0 x * lV x y α) ^ (N + 1)) := by ring
      _ = HahnSeries.C α ^ (f + 1) * (lU x y α ^ f * lU x y α ^ t * lU x y α * lU x y α) /
            ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α)) *
            (1 - (lU0 x * lV x y α) ^ (N + 1)) := by
          rw [← pow_succ', hU, lU0_div_one_sub_lU0_lV]
          field_simp [one_add_C_mul_lU_ne_zero y x y α, one_add_C_mul_lU_ne_zero x x y α]
      _ = _ := by rw [hpow]
  rw [h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [pow_succ', pow_add, mul_pow]; ring

private theorem sum_S5_ge_eq {K : Type*} [Field K] {x y α : K} (hyα : y ≠ 0 ∨ α ≠ 0)
    (f t : ℕ) :
    ∑ s ∈ Finset.range (t - f),
      lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
        ((motzkinGF x y α : K⸨X⸩) *
          (lU x y α ^ (t - (s + f)) * (1 - lQ x y α ^ (s + f))) / (1 - lQ x y α)) =
      (lV x y α * (lU x y α ^ (t - f) - lU0 x ^ (t - f)) / (HahnSeries.C y + lV x y α) -
        lQ x y α ^ (f + 1) * lU x y α ^ (t - f) * (1 - (lU0 x * lV x y α) ^ (t - f)) /
          (1 + HahnSeries.C y * lU x y α)) / (1 - lQ x y α) := by
  have h2 : lQ x y α ^ (f + 1) * lU x y α ^ (t - f) * (1 - (lU0 x * lV x y α) ^ (t - f)) /
        (1 + HahnSeries.C y * lU x y α) =
      lQ x y α ^ f * lU0 x * lV x y α * lU x y α ^ (t - f) *
        ∑ s ∈ Finset.range (t - f), (lU0 x * lV x y α) ^ s := by
    rw [geom_sum_lU0_lV]
    symm
    calc _ = lQ x y α ^ f * lV x y α * lU x y α ^ (t - f) * (1 - (lU0 x * lV x y α) ^ (t - f)) *
            (lU0 x / (1 - lU0 x * lV x y α)) := by ring
      _ = lQ x y α ^ f * (lV x y α * lU x y α) * lU x y α ^ (t - f) *
            (1 - (lU0 x * lV x y α) ^ (t - f)) / (1 + HahnSeries.C y * lU x y α) := by
          rw [lU0_div_one_sub_lU0_lV]; ring
      _ = _ := by rw [← lQ_eq_lV_mul_lU, ← pow_succ]
  rw [mul_div_assoc, ← sum_lU0_lU_eq hyα (t - f), h2, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := Finset.mem_range.mp hs
  have hV1 : (HahnSeries.C α * single 1 1) * (motzkinGF x y α : K⸨X⸩) = lV x y α := rfl
  have hpow : lU0 x ^ (s + 1) * lV x y α * lU x y α ^ (t - f - s) * lQ x y α ^ (s + f) =
      lQ x y α ^ f * lU0 x * lV x y α * lU x y α ^ (t - f) * (lU0 x * lV x y α) ^ s := by
    have hUp : lU x y α ^ (t - f) = lU x y α ^ (t - f - s) * lU x y α ^ s := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [pow_succ', pow_add, hUp, lQ_eq_lV_mul_lU, mul_pow, mul_pow]; ring
  rw [show t - (s + f) = t - f - s by omega]
  calc lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
        ((motzkinGF x y α : K⸨X⸩) * (lU x y α ^ (t - f - s) * (1 - lQ x y α ^ (s + f))) /
          (1 - lQ x y α))
      = (lU0 x ^ (s + 1) * ((HahnSeries.C α * single 1 1) * (motzkinGF x y α : K⸨X⸩)) *
          lU x y α ^ (t - f - s) * (1 - lQ x y α ^ (s + f))) / (1 - lQ x y α) := by ring
    _ = _ := by rw [hV1, mul_sub, mul_one, hpow]; ring

private theorem sum_S6_exact {K : Type*} [Field K] (x y α : K) {f t N : ℕ} (hN : t - f ≤ N) :
    ∑ s ∈ Finset.Icc (t - f) N,
      lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
        ((motzkinGF x y α : K⸨X⸩) *
          (lV x y α ^ (s + f - t) * (1 - lQ x y α ^ t)) / (1 - lQ x y α)) =
      ((1 - lQ x y α ^ t) / (1 - lQ x y α) *
        (lU0 x ^ (t - f) * HahnSeries.C α ^ (f - t + 1) * lU x y α ^ (f - t + 2) /
          (1 + HahnSeries.C y * lU x y α))) *
        (1 - (lU0 x * lV x y α) ^ (N - (t - f) + 1)) := by
  have hrng : Finset.Icc (t - f) N =
      (Finset.range (N - (t - f) + 1)).image (· + (t - f)) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨s - (t - f), by omega, by omega⟩,
      fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
  have h1 : (1 - lQ x y α ^ t) / (1 - lQ x y α) *
        (lU0 x ^ (t - f) * HahnSeries.C α ^ (f - t + 1) * lU x y α ^ (f - t + 2) /
          (1 + HahnSeries.C y * lU x y α)) *
        (1 - (lU0 x * lV x y α) ^ (N - (t - f) + 1)) =
      (lU0 x ^ (t - f + 1) * lV x y α ^ (f - t + 1) * ((1 - lQ x y α ^ t) / (1 - lQ x y α))) *
        ∑ j ∈ Finset.range (N - (t - f) + 1), (lU0 x * lV x y α) ^ j := by
    have hVpow : lV x y α ^ (f - t + 1) =
        HahnSeries.C α ^ (f - t + 1) * lU x y α ^ (f - t + 1) := by
      rw [lV_eq_C_mul_lU, mul_pow]
    rw [geom_sum_lU0_lV, pow_succ (lU0 x) (t - f), hVpow]
    symm
    calc _ = (1 - lQ x y α ^ t) / (1 - lQ x y α) *
            (lU0 x ^ (t - f) * HahnSeries.C α ^ (f - t + 1) * lU x y α ^ (f - t + 1) *
              (lU0 x / (1 - lU0 x * lV x y α))) *
            (1 - (lU0 x * lV x y α) ^ (N - (t - f) + 1)) := by ring
      _ = _ := by
          rw [lU0_div_one_sub_lU0_lV, show f - t + 2 = (f - t + 1) + 1 by omega,
            pow_succ (lU x y α)]
          ring
  rw [hrng, Finset.sum_image (fun _ _ _ _ h ↦ by omega), h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hV1 : (HahnSeries.C α * single 1 1) * (motzkinGF x y α : K⸨X⸩) = lV x y α := rfl
  rw [show j + (t - f) + f - t = j + (f - t) by omega,
    show lU0 x ^ (j + (t - f) + 1) = lU0 x ^ (t - f + 1) * lU0 x ^ j by
      rw [← pow_add]; congr 1; omega,
    pow_add (lV x y α) j (f - t), pow_succ' (lV x y α) (f - t), mul_pow]
  calc _ = lU0 x ^ (t - f + 1) *
          (((HahnSeries.C α * single 1 1) * (motzkinGF x y α : K⸨X⸩)) * lV x y α ^ (f - t)) *
          ((1 - lQ x y α ^ t) / (1 - lQ x y α)) * (lU0 x ^ j * lV x y α ^ j) := by ring
    _ = _ := by rw [hV1]

private theorem sum_S5_add_S6_ge_eq {K : Type*} [Field K] {x y α : K} (hyα : y ≠ 0 ∨ α ≠ 0)
    {f t : ℕ} (hft : f ≤ t) :
    (lV x y α * (lU x y α ^ (t - f) - lU0 x ^ (t - f)) / (HahnSeries.C y + lV x y α) -
        lQ x y α ^ (f + 1) * lU x y α ^ (t - f) * (1 - (lU0 x * lV x y α) ^ (t - f)) /
          (1 + HahnSeries.C y * lU x y α)) / (1 - lQ x y α) +
      (1 - lQ x y α ^ t) / (1 - lQ x y α) *
        (lU0 x ^ (t - f) * HahnSeries.C α ^ (f - t + 1) * lU x y α ^ (f - t + 2) /
          (1 + HahnSeries.C y * lU x y α)) =
      lV x y α * (lU x y α ^ (t - f) - lU0 x ^ (t - f)) /
        ((HahnSeries.C y + lV x y α) * (1 + HahnSeries.C y * lU x y α)) +
      HahnSeries.C α * lU x y α ^ (t - f + 2) / (1 + HahnSeries.C y * lU x y α) *
        ((1 - lQ x y α ^ f) / (1 - lQ x y α)) := by
  have hd1 := C_add_lV_ne_zero (K := K) (x := x) (y := y) hyα
  have hd2 := one_add_C_mul_lU_ne_zero (K := K) y x y α
  have hd3 := one_sub_lQ_ne_zero (K := K) x y α
  have hQpow : lQ x y α ^ (f + 1) * lU x y α ^ (t - f) * (lV x y α * lU0 x) ^ (t - f) =
      lQ x y α * lQ x y α ^ t * lU0 x ^ (t - f) := by
    rw [mul_pow, pow_succ' (lQ x y α) f]
    have hQt : lQ x y α ^ f * lQ x y α ^ (t - f) = lQ x y α ^ t := by
      rw [← pow_add]; congr 1; omega
    calc lQ x y α * lQ x y α ^ f * lU x y α ^ (t - f) * (lV x y α ^ (t - f) * lU0 x ^ (t - f))
        = lQ x y α * (lQ x y α ^ f * (lV x y α * lU x y α) ^ (t - f)) * lU0 x ^ (t - f) := by
          rw [mul_pow]; ring
      _ = _ := by rw [← lQ_eq_lV_mul_lU, hQt]
  have hVQ : lV x y α * (1 + HahnSeries.C y * lU x y α) -
      lQ x y α * (HahnSeries.C y + lV x y α) = lV x y α * (1 - lQ x y α) := by
    rw [lQ_eq_lV_mul_lU]; ring
  rw [show f - t = 0 by omega, zero_add, pow_one, show lU x y α ^ (0 + 2) = lU x y α ^ 2 by rfl,
    show lU0 x ^ (t - f) * HahnSeries.C α * lU x y α ^ 2 = lU0 x ^ (t - f) * lQ x y α by
      rw [lQ_eq_C_mul_lU_sq]; ring,
    show HahnSeries.C α * lU x y α ^ (t - f + 2) = lQ x y α * lU x y α ^ (t - f) by
      rw [lQ_eq_C_mul_lU_sq, pow_add]; ring]
  field_simp [hd1, hd2, hd3]
  rw [pow_succ' (lQ x y α) f] at hQpow ⊢
  linear_combination
    (HahnSeries.C y + lV x y α) * hQpow + (lU x y α ^ (t - f) - lU0 x ^ (t - f)) * hVQ

/-! ### Power-series membership and remainder vanishing helpers -/

private def IsPS {K : Type*} [Field K] (s : K⸨X⸩) : Prop :=
  ∃ P : K⟦X⟧, s = (P : K⸨X⸩)

private theorem isPS_one {K : Type*} [Field K] : IsPS (1 : K⸨X⸩) := ⟨1, by simp⟩

private theorem isPS_C {K : Type*} [Field K] (c : K) : IsPS (HahnSeries.C c : K⸨X⸩) :=
  ⟨PowerSeries.C c, (HahnSeries.ofPowerSeries_C c).symm⟩

private theorem isPS_lU0 {K : Type*} [Field K] (c : K) : IsPS (lU0 c : K⸨X⸩) :=
  ⟨PowerSeries.X * invOneSubCX c, by
    rw [PowerSeries.coe_mul, PowerSeries.coe_X, invOneSubCX_coe, mul_div_assoc', mul_one]; rfl⟩

private theorem isPS_lU {K : Type*} [Field K] (x y α : K) : IsPS (lU x y α : K⸨X⸩) :=
  ⟨PowerSeries.X * motzkinGF x y α, by simp [lU]⟩

private theorem isPS_lV {K : Type*} [Field K] (x y α : K) : IsPS (lV x y α : K⸨X⸩) :=
  ⟨PowerSeries.C α * PowerSeries.X * motzkinGF x y α, by simp [lV, HahnSeries.ofPowerSeries_C]⟩

private theorem isPS_lQ {K : Type*} [Field K] (x y α : K) : IsPS (lQ x y α : K⸨X⸩) :=
  ⟨PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2, by
    simp [lQ, HahnSeries.ofPowerSeries_C]⟩

private theorem IsPS.add {K : Type*} [Field K] {a b : K⸨X⸩} (ha : IsPS a) (hb : IsPS b) :
    IsPS (a + b) := by rcases ha with ⟨P, rfl⟩; rcases hb with ⟨Q, rfl⟩; exact ⟨P + Q, by simp⟩

private theorem IsPS.sub {K : Type*} [Field K] {a b : K⸨X⸩} (ha : IsPS a) (hb : IsPS b) :
    IsPS (a - b) := by rcases ha with ⟨P, rfl⟩; rcases hb with ⟨Q, rfl⟩; exact ⟨P - Q, by simp⟩

private theorem IsPS.mul {K : Type*} [Field K] {a b : K⸨X⸩} (ha : IsPS a) (hb : IsPS b) :
    IsPS (a * b) := by rcases ha with ⟨P, rfl⟩; rcases hb with ⟨Q, rfl⟩; exact ⟨P * Q, by simp⟩

private theorem IsPS.pow {K : Type*} [Field K] {a : K⸨X⸩} (ha : IsPS a) (m : ℕ) :
    IsPS (a ^ m) := by rcases ha with ⟨P, rfl⟩; exact ⟨P ^ m, by simp⟩

private theorem IsPS.div_one_add_C_mul_lU {K : Type*} [Field K] {a : K⸨X⸩} (ha : IsPS a)
    (c x y α : K) : IsPS (a / (1 + HahnSeries.C c * lU x y α)) := by
  rcases ha with ⟨P, rfl⟩
  exact ⟨P * invOneAddCXM c x y α, by rw [PowerSeries.coe_mul, invOneAddCXM_coe, lU]; ring⟩

private theorem IsPS.div_one_sub_lQ {K : Type*} [Field K] {a : K⸨X⸩} (ha : IsPS a)
    (x y α : K) : IsPS (a / (1 - lQ x y α)) := by
  rcases ha with ⟨P, rfl⟩
  exact ⟨P * invOneSubQ x y α, by rw [PowerSeries.coe_mul, invOneSubQ_coe, lQ]; ring⟩

private theorem isPS_div_x_add_lV {K : Type*} [Field K] {x y α : K} (hxα : x ≠ 0 ∨ α ≠ 0)
    (m : ℕ) : IsPS ((lU x y α ^ m - lU0 y ^ m) / (HahnSeries.C x + lV x y α)) :=
  let ⟨P, hP⟩ := pow_U_sub_pow_V0_div_x_add_V hxα m; ⟨PowerSeries.X ^ (m + 1) * P, hP⟩

private theorem isPS_div_y_add_lV {K : Type*} [Field K] {x y α : K} (hyα : y ≠ 0 ∨ α ≠ 0)
    (m : ℕ) : IsPS ((lU x y α ^ m - lU0 x ^ m) / (HahnSeries.C y + lV x y α)) :=
  let ⟨P, hP⟩ := pow_U_sub_pow_U0_div_y_add_V hyα m; ⟨PowerSeries.X ^ (m + 1) * P, hP⟩

private theorem isPS_S4 {K : Type*} [Field K] (x y α : K) (f t : ℕ) :
    IsPS (HahnSeries.C α ^ (f + 1) * lU x y α ^ (f + t + 2) /
      ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α))) := by
  rw [← div_div]
  exact (((isPS_C α).pow _).mul ((isPS_lU x y α).pow _)).div_one_add_C_mul_lU y x y α
    |>.div_one_add_C_mul_lU x x y α

private theorem IsPS.coeff_neg {K : Type*} [Field K] {s : K⸨X⸩} (h : IsPS s)
    {m : ℤ} (hm : m < 0) : s.coeff m = 0 := by
  rcases h with ⟨P, rfl⟩; exact coeff_coe_neg_eq_zero hm

private theorem IsPS.coeff_mul_lU0_lV_pow {K : Type*} [Field K] {x y α : K} {s : K⸨X⸩}
    (h : IsPS s) {n k : ℕ} (hk : n < k) :
    (s * (lU0 x * lV x y α) ^ k).coeff (n : ℤ) = 0 := by
  rcases h with ⟨P, rfl⟩
  have h1 : lU0 x * lV x y α =
      ((PowerSeries.X * (invOneSubCX x * (PowerSeries.C α * PowerSeries.X * motzkinGF x y α)) :
        K⟦X⟧) : K⸨X⸩) := by
    simp only [map_mul, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C, invOneSubCX_coe, lU0, lV]
    ring
  have h2 : (P : K⸨X⸩) * (lU0 x * lV x y α) ^ k =
      ((PowerSeries.X ^ k *
        (P * (invOneSubCX x * (PowerSeries.C α * PowerSeries.X * motzkinGF x y α)) ^ k) :
        K⟦X⟧) : K⸨X⸩) := by
    rw [h1, ← PowerSeries.coe_pow, ← PowerSeries.coe_mul]; congr 1; rw [mul_pow]; ring
  rw [h2]; exact coeff_coe_X_pow_mul_eq_zero hk _

private theorem admissibleMotzkinGF_pos_coeff_extend {K : Type*} [Field K] (x y α : K)
    {f : ℕ} (hf : 1 ≤ f) (t n N : ℕ) (hN : n ≤ N) :
    (admissibleMotzkinGF f t x y α : K⸨X⸩).coeff (n : ℤ) =
      ((if f ≤ t then lU0 x ^ (t - f) else (HahnSeries.C α * lU0 y) ^ (f - t)) +
        ∑ s ∈ Finset.Icc 1 f,
          (HahnSeries.C α * lU0 y) ^ s * single 1 1 *
            (motzkinNoUmberZeroWalkGF (f - s + 1) t x y α : K⸨X⸩) +
        ∑ s ∈ Finset.range (N + 1),
          lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
            (motzkinNoUmberZeroWalkGF (s + f) t x y α : K⸨X⸩)).coeff (n : ℤ) := by
  rw [coeff_coe_nat, admissibleMotzkinGF_pos_coeff_eq_sum hf t x y α n]
  have hsub : (∑ s ∈ Finset.range (N + 1),
        (PowerSeries.X * invOneSubCX x : K⟦X⟧) ^ (s + 1) * (PowerSeries.C α * PowerSeries.X) *
          motzkinNoUmberZeroWalkGF (s + f) t x y α) -
      (∑ s ∈ Finset.range (n + 1),
        (PowerSeries.X * invOneSubCX x : K⟦X⟧) ^ (s + 1) * (PowerSeries.C α * PowerSeries.X) *
          motzkinNoUmberZeroWalkGF (s + f) t x y α) =
      PowerSeries.X ^ (n + 1) *
        ∑ s ∈ Finset.Ico (n + 1) (N + 1),
          PowerSeries.X ^ (s - n) * invOneSubCX x ^ (s + 1) *
            (PowerSeries.C α * PowerSeries.X) * motzkinNoUmberZeroWalkGF (s + f) t x y α := by
    rw [← Finset.sum_Ico_eq_sub _ (by omega : n + 1 ≤ N + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := Finset.mem_Ico.mp hs
    rw [mul_pow, show (PowerSeries.X : K⟦X⟧) ^ (s + 1) =
      PowerSeries.X ^ (n + 1) * PowerSeries.X ^ (s - n) by rw [← pow_add]; congr 1; omega]
    ring
  have hU0_coe (c : K) : ((PowerSeries.X * invOneSubCX c : K⟦X⟧) : K⸨X⸩) = lU0 c := by
    rw [PowerSeries.coe_mul, PowerSeries.coe_X, invOneSubCX_coe, mul_div_assoc', mul_one]; rfl
  have hV0_coe : ((PowerSeries.C α * PowerSeries.X * invOneSubCX y : K⟦X⟧) : K⸨X⸩) =
      HahnSeries.C α * lU0 y := by
    rw [mul_assoc, PowerSeries.coe_mul, HahnSeries.ofPowerSeries_C, hU0_coe]
  rw [map_add, ← coeff_eq_of_sub_eq_X_pow_mul (by omega : n < n + 1) hsub, ← map_add,
    ← coeff_coe_nat]
  congr 1
  simp only [map_add, map_sum, map_mul, map_pow, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C,
    hU0_coe, hV0_coe, apply_ite (HahnSeries.ofPowerSeries ℤ K)]

/-! ### Proposition 10 (Eqs. (3.9)–(3.10)) and Section 9 specializations (Eqs. (9.1)–(9.2)) -/

private theorem sum_down_lt_eq {K : Type*} [Field K] (x y α : K) (hxα : x ≠ 0 ∨ α ≠ 0)
    {f t : ℕ} (htf : t < f) :
    ∑ s ∈ Finset.Icc 1 f, (HahnSeries.C α * lU0 y) ^ s * single 1 1 *
        (motzkinNoUmberZeroWalkGF (f - s + 1) t x y α : K⸨X⸩) =
      HahnSeries.C α ^ (f + 1) * lU x y α ^ (t + 1) / (1 + HahnSeries.C x * lU x y α) *
        ((lU x y α ^ f - lU0 y ^ f) / (HahnSeries.C x + lV x y α)) +
      HahnSeries.C α ^ (f - t + 1) * lU x y α *
        ((lU x y α ^ (f - t) - lU0 y ^ (f - t)) / (HahnSeries.C x + lV x y α)) *
        ((1 - lQ x y α ^ t) / (1 - lQ x y α)) +
      ((HahnSeries.C α * lU0 y) ^ (f - t) *
        ((1 - (lU0 y * lV x y α) ^ t) / (1 + HahnSeries.C x * lU x y α)) *
        (HahnSeries.C α * lU x y α ^ 2 / (1 - lQ x y α)) -
      HahnSeries.C α ^ (f + 1) * lU0 y ^ (f - t) *
        ((lU x y α ^ t - lU0 y ^ t) / (HahnSeries.C x + lV x y α)) *
        (lU x y α ^ (t + 1) / (1 - lQ x y α))) := by
  have hIcc : Finset.Icc 1 f = Finset.Icc 1 (f - t) ∪ Finset.Icc (f - t + 1) f := by
    ext s; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (f - t)) (Finset.Icc (f - t + 1) f) := by
    rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [Finset.sum_congr rfl fun s hs ↦ by
        have := Finset.mem_Icc.mp hs
        rw [motzkinNoUmberZeroWalkGF_coe_pos x y α (by omega) t, mul_add],
      Finset.sum_add_distrib, sum_S1_eq hxα f t, hIcc, Finset.sum_union hdisj, ← add_assoc,
      ← sum_S2_lt_eq hxα htf, ← sum_S3_lt_eq hxα htf]
  have hS2 : ∑ x_1 ∈ Finset.Icc 1 (f - t),
      (HahnSeries.C α * lU0 y) ^ x_1 * single 1 1 *
        ((motzkinGF x y α : K⸨X⸩) *
          (if t ≤ f - x_1 + 1 then lV x y α ^ (f - x_1 + 1 - t) * (1 - lQ x y α ^ t)
           else lU x y α ^ (t - (f - x_1 + 1)) * (1 - lQ x y α ^ (f - x_1 + 1))) /
          (1 - lQ x y α)) =
      ∑ s ∈ Finset.Icc 1 (f - t),
        (HahnSeries.C α * lU0 y) ^ s * single 1 1 *
          ((motzkinGF x y α : K⸨X⸩) *
            (lV x y α ^ (f - s + 1 - t) * (1 - lQ x y α ^ t)) / (1 - lQ x y α)) :=
    Finset.sum_congr rfl fun s hs ↦ by
      simp only [Finset.mem_Icc] at hs; rw [ite_eq_left (by omega)]
  have hS3 : ∑ x_1 ∈ Finset.Icc (f - t + 1) f,
      (HahnSeries.C α * lU0 y) ^ x_1 * single 1 1 *
        ((motzkinGF x y α : K⸨X⸩) *
          (if t ≤ f - x_1 + 1 then lV x y α ^ (f - x_1 + 1 - t) * (1 - lQ x y α ^ t)
           else lU x y α ^ (t - (f - x_1 + 1)) * (1 - lQ x y α ^ (f - x_1 + 1))) /
          (1 - lQ x y α)) =
      ∑ s ∈ Finset.Icc (f - t + 1) f,
        (HahnSeries.C α * lU0 y) ^ s * single 1 1 *
          ((motzkinGF x y α : K⸨X⸩) *
            (lU x y α ^ (t - (f - s + 1)) * (1 - lQ x y α ^ (f - s + 1))) /
            (1 - lQ x y α)) :=
    Finset.sum_congr rfl fun s hs ↦ by
      simp only [Finset.mem_Icc] at hs
      have hite : (if t ≤ f - s + 1 then lV x y α ^ (f - s + 1 - t) * (1 - lQ x y α ^ t)
          else lU x y α ^ (t - (f - s + 1)) * (1 - lQ x y α ^ (f - s + 1))) =
          lU x y α ^ (t - (f - s + 1)) * (1 - lQ x y α ^ (f - s + 1)) := by
        split_ifs with hle
        · simp [show f - s + 1 = t by omega]
        · rfl
      rw [hite]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl hS2) hS3

private theorem isPS_S6_lt {K : Type*} [Field K] (x y α : K) (f t : ℕ) :
    IsPS ((1 - lQ x y α ^ t) / (1 - lQ x y α) *
      (HahnSeries.C α ^ (f - t + 1) * lU x y α ^ (f - t + 2) /
        (1 + HahnSeries.C y * lU x y α))) :=
  ((isPS_one.sub ((isPS_lQ x y α).pow t)).div_one_sub_lQ x y α).mul
    ((((isPS_C α).pow _).mul ((isPS_lU x y α).pow _)).div_one_add_C_mul_lU y x y α)

private theorem isPS_pos_lt_rhs {K : Type*} [Field K] (x y α : K) (hxα : x ≠ 0 ∨ α ≠ 0)
    (f t : ℕ) :
    IsPS ((HahnSeries.C α * lU0 y) ^ (f - t) +
      HahnSeries.C α ^ (f + 1) * lU x y α ^ (t + 1) / (1 + HahnSeries.C x * lU x y α) *
        ((lU x y α ^ f - lU0 y ^ f) / (HahnSeries.C x + lV x y α)) +
      HahnSeries.C α ^ (f - t + 1) * lU x y α *
        ((lU x y α ^ (f - t) - lU0 y ^ (f - t)) / (HahnSeries.C x + lV x y α)) *
        ((1 - lQ x y α ^ t) / (1 - lQ x y α)) +
      (HahnSeries.C α * lU0 y) ^ (f - t) *
        ((1 - (lU0 y * lV x y α) ^ t) / (1 + HahnSeries.C x * lU x y α)) *
        (HahnSeries.C α * lU x y α ^ 2 / (1 - lQ x y α)) -
      HahnSeries.C α ^ (f + 1) * lU0 y ^ (f - t) *
        ((lU x y α ^ t - lU0 y ^ t) / (HahnSeries.C x + lV x y α)) *
        (lU x y α ^ (t + 1) / (1 - lQ x y α)) +
      HahnSeries.C α ^ (f + 1) * lU x y α ^ (f + t + 2) /
        ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α)) +
      (1 - lQ x y α ^ t) / (1 - lQ x y α) *
        (HahnSeries.C α ^ (f - t + 1) * lU x y α ^ (f - t + 2) /
          (1 + HahnSeries.C y * lU x y α))) :=
  ((((((((isPS_C α).mul (isPS_lU0 y)).pow (f - t)).add
    (((((isPS_C α).pow (f + 1)).mul ((isPS_lU x y α).pow (t + 1))).div_one_add_C_mul_lU
        x x y α).mul
      (isPS_div_x_add_lV (y := y) hxα f))).add
    (((((isPS_C α).pow (f - t + 1)).mul (isPS_lU x y α)).mul
        (isPS_div_x_add_lV (y := y) hxα (f - t))).mul
      ((isPS_one.sub ((isPS_lQ x y α).pow t)).div_one_sub_lQ x y α))).add
    (((((isPS_C α).mul (isPS_lU0 y)).pow (f - t)).mul
      ((isPS_one.sub (((isPS_lU0 y).mul (isPS_lV x y α)).pow t)).div_one_add_C_mul_lU
        x x y α)).mul
      (((isPS_C α).mul ((isPS_lU x y α).pow 2)).div_one_sub_lQ x y α))).sub
    (((((isPS_C α).pow (f + 1)).mul ((isPS_lU0 y).pow (f - t))).mul
        (isPS_div_x_add_lV (y := y) hxα t)).mul
      (((isPS_lU x y α).pow (t + 1)).div_one_sub_lQ x y α))).add
    (isPS_S4 x y α f t)).add (isPS_S6_lt x y α f t)

private theorem sum_up_lt_coeff_eq {K : Type*} [Field K] (x y α : K) {f t n N : ℕ}
    (htf : t < f) (hN : n < N + 1) :
    (∑ s ∈ Finset.range (N + 1), lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
        (motzkinNoUmberZeroWalkGF (s + f) t x y α : K⸨X⸩)).coeff (n : ℤ) =
      (HahnSeries.C α ^ (f + 1) * lU x y α ^ (f + t + 2) /
        ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α))).coeff (n : ℤ) +
      ((1 - lQ x y α ^ t) / (1 - lQ x y α) *
        (HahnSeries.C α ^ (f - t + 1) * lU x y α ^ (f - t + 2) /
          (1 + HahnSeries.C y * lU x y α))).coeff (n : ℤ) := by
  have hS4 := isPS_S4 (K := K) x y α f t
  have hS6 := isPS_S6_lt (K := K) x y α f t
  have hS6_sum := sum_S6_exact x y α (f := f) (t := t) (N := N) (by omega)
  rw [show t - f = 0 by omega, pow_zero, one_mul, Nat.sub_zero] at hS6_sum
  have hrng : Finset.Icc 0 N = Finset.range (N + 1) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hrng] at hS6_sum
  have hup : ∑ s ∈ Finset.range (N + 1), lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
      (motzkinNoUmberZeroWalkGF (s + f) t x y α : K⸨X⸩) =
      (HahnSeries.C α ^ (f + 1) * lU x y α ^ (f + t + 2) /
        ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α))) *
        (1 - (lU0 x * lV x y α) ^ (N + 1)) +
      ((1 - lQ x y α ^ t) / (1 - lQ x y α) *
        (HahnSeries.C α ^ (f - t + 1) * lU x y α ^ (f - t + 2) /
          (1 + HahnSeries.C y * lU x y α))) *
        (1 - (lU0 x * lV x y α) ^ (N + 1)) := by
    rw [← sum_S4_exact, ← hS6_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [motzkinNoUmberZeroWalkGF_coe_pos x y α (by omega) t, ite_eq_left (by omega), mul_add]
  rw [hup, mul_sub, mul_one, mul_sub, mul_one, HahnSeries.coeff_add, HahnSeries.coeff_sub,
    HahnSeries.coeff_sub, hS4.coeff_mul_lU0_lV_pow hN, hS6.coeff_mul_lU0_lV_pow hN,
    sub_zero, sub_zero]

/-- **Proposition 10, `t < f` (Eq. (3.9))**: generating function of admissible two-coloured
Motzkin paths starting at height `f ≥ 1` and ending at height `t < f`. -/
theorem admissibleMotzkinGF_pos_lt_eq {K : Type*} [Field K] {x y α : K} (hxα : x ≠ 0 ∨ α ≠ 0)
    {f t : ℕ} (hf : 1 ≤ f) (htf : t < f) :
    (admissibleMotzkinGF f t x y α : K⸨X⸩) =
      (HahnSeries.C α * single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ (f - t) +
        HahnSeries.C α ^ (f + 1) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t + 1) /
          (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
          (((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ f -
            (single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ f) /
            (HahnSeries.C x + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) +
        HahnSeries.C α ^ (f - t + 1) * single 1 1 * (motzkinGF x y α : K⸨X⸩) *
          (((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f - t) -
            (single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ (f - t)) /
            (HahnSeries.C x + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
          ((1 - (HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2) ^ t) /
            (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2)) +
        (HahnSeries.C α * single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ (f - t) *
          ((1 - (HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) /
            (1 - HahnSeries.C y * single 1 1)) ^ t) /
            (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
          (HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ 2 /
            (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2)) -
        HahnSeries.C α ^ (f + 1) * (single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ (f - t) *
          (((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ t -
            (single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ t) /
            (HahnSeries.C x + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
          ((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t + 1) /
            (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2)) +
        HahnSeries.C α ^ (f + 1) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f + t + 2) /
          ((1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
            (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩))) +
        (1 - (HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2) ^ t) /
          (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2) *
          (HahnSeries.C α ^ (f - t + 1) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f - t + 2) /
            (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩))) := by
  have h1 : HahnSeries.C α * lU0 y =
      HahnSeries.C α * single 1 1 / (1 - HahnSeries.C y * single 1 1) := by
    simp only [lU0]; ring
  have h2 : lU0 y * lV x y α =
      HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) /
        (1 - HahnSeries.C y * single 1 1) := by
    simp only [lU0, lV]; ring
  suffices h : (admissibleMotzkinGF f t x y α : K⸨X⸩) =
      (HahnSeries.C α * lU0 y) ^ (f - t) +
        HahnSeries.C α ^ (f + 1) * lU x y α ^ (t + 1) / (1 + HahnSeries.C x * lU x y α) *
          ((lU x y α ^ f - lU0 y ^ f) / (HahnSeries.C x + lV x y α)) +
        HahnSeries.C α ^ (f - t + 1) * lU x y α *
          ((lU x y α ^ (f - t) - lU0 y ^ (f - t)) / (HahnSeries.C x + lV x y α)) *
          ((1 - lQ x y α ^ t) / (1 - lQ x y α)) +
        (HahnSeries.C α * lU0 y) ^ (f - t) *
          ((1 - (lU0 y * lV x y α) ^ t) / (1 + HahnSeries.C x * lU x y α)) *
          (HahnSeries.C α * lU x y α ^ 2 / (1 - lQ x y α)) -
        HahnSeries.C α ^ (f + 1) * lU0 y ^ (f - t) *
          ((lU x y α ^ t - lU0 y ^ t) / (HahnSeries.C x + lV x y α)) *
          (lU x y α ^ (t + 1) / (1 - lQ x y α)) +
        HahnSeries.C α ^ (f + 1) * lU x y α ^ (f + t + 2) /
          ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α)) +
        (1 - lQ x y α ^ t) / (1 - lQ x y α) *
          (HahnSeries.C α ^ (f - t + 1) * lU x y α ^ (f - t + 2) /
            (1 + HahnSeries.C y * lU x y α)) by
    rw [h, h1, h2]; simp only [lU0, lU, lV, lQ, mul_assoc]
  have hps_rhs := isPS_pos_lt_rhs x y α hxα f t
  ext m
  rcases lt_or_ge m 0 with hm_neg | hm_nonneg
  · rw [coeff_coe_neg_eq_zero hm_neg, hps_rhs.coeff_neg hm_neg]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm_nonneg
    let N := n + 1
    rw [admissibleMotzkinGF_pos_coeff_extend x y α hf t n N (by omega),
      ite_eq_right (by omega : ¬(f ≤ t)), HahnSeries.coeff_add, HahnSeries.coeff_add,
      sum_down_lt_eq x y α hxα htf, sum_up_lt_coeff_eq x y α htf (by omega : n < N + 1)]
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub]
    ring

/-- **Proposition 10, `f ≤ t` (Eq. (3.10))**: generating function of admissible two-coloured
Motzkin paths starting at height `f ≥ 1` and ending at height `t ≥ f`. -/
theorem admissibleMotzkinGF_pos_ge_eq {K : Type*} [Field K] {x y α : K}
    (hyα : y ≠ 0 ∨ α ≠ 0) {f t : ℕ} (hf : 1 ≤ f) (hft : f ≤ t) :
    (admissibleMotzkinGF f t x y α : K⸨X⸩) =
      (single 1 1 / (1 - HahnSeries.C x * single 1 1)) ^ (t - f) +
        (HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t - f + 2) -
          HahnSeries.C α ^ (f + 1) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f + t + 2)) /
          ((1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
            (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2)) +
        HahnSeries.C α ^ (f + 1) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f + t + 2) /
          ((1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
            (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩))) +
        HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩) *
          ((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t - f) -
            (single 1 1 / (1 - HahnSeries.C x * single 1 1)) ^ (t - f)) /
          ((HahnSeries.C y + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
            (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩))) +
        HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t - f + 2) /
          (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
          ((1 - (HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2) ^ f) /
            (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2)) := by
  suffices h : (admissibleMotzkinGF f t x y α : K⸨X⸩) =
      lU0 x ^ (t - f) +
        (HahnSeries.C α * lU x y α ^ (t - f + 2) -
          HahnSeries.C α ^ (f + 1) * lU x y α ^ (f + t + 2)) /
          ((1 + HahnSeries.C x * lU x y α) * (1 - lQ x y α)) +
        HahnSeries.C α ^ (f + 1) * lU x y α ^ (f + t + 2) /
          ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α)) +
        lV x y α * (lU x y α ^ (t - f) - lU0 x ^ (t - f)) /
          ((HahnSeries.C y + lV x y α) * (1 + HahnSeries.C y * lU x y α)) +
        HahnSeries.C α * lU x y α ^ (t - f + 2) / (1 + HahnSeries.C y * lU x y α) *
          ((1 - lQ x y α ^ f) / (1 - lQ x y α)) by
    rw [h]; simp only [lU0, lU, lV, lQ, mul_assoc]
  have hps_S4 := isPS_S4 (K := K) x y α f t
  have hps_S6 : IsPS ((1 - lQ x y α ^ t) / (1 - lQ x y α) *
      (lU0 x ^ (t - f) * HahnSeries.C α ^ (f - t + 1) * lU x y α ^ (f - t + 2) /
        (1 + HahnSeries.C y * lU x y α))) :=
    ((isPS_one.sub ((isPS_lQ x y α).pow t)).div_one_sub_lQ x y α).mul
      (((((isPS_lU0 x).pow _).mul ((isPS_C α).pow _)).mul ((isPS_lU x y α).pow _)
        ).div_one_add_C_mul_lU y x y α)
  have hps_T2 : IsPS ((HahnSeries.C α * lU x y α ^ (t - f + 2) -
      HahnSeries.C α ^ (f + 1) * lU x y α ^ (f + t + 2)) /
      ((1 + HahnSeries.C x * lU x y α) * (1 - lQ x y α))) := by
    rw [← div_div]
    exact ((((isPS_C α).mul ((isPS_lU x y α).pow _)).sub
      (((isPS_C α).pow _).mul ((isPS_lU x y α).pow _))).div_one_add_C_mul_lU x x y α
      ).div_one_sub_lQ x y α
  have hps_T4 : IsPS (lV x y α * (lU x y α ^ (t - f) - lU0 x ^ (t - f)) /
      ((HahnSeries.C y + lV x y α) * (1 + HahnSeries.C y * lU x y α))) := by
    rw [← div_div, mul_div_assoc]
    exact ((isPS_lV x y α).mul (isPS_div_y_add_lV hyα (t - f))).div_one_add_C_mul_lU y x y α
  have hps_rhs :=
    (((((isPS_lU0 x).pow (t - f)).add hps_T2).add hps_S4).add hps_T4).add
      ((((isPS_C α).mul ((isPS_lU x y α).pow (t - f + 2))).div_one_add_C_mul_lU y x y α).mul
        ((isPS_one.sub ((isPS_lQ x y α).pow f)).div_one_sub_lQ x y α))
  ext m
  rcases lt_or_ge m 0 with hm_neg | hm_nonneg
  · rw [coeff_coe_neg_eq_zero hm_neg, hps_rhs.coeff_neg hm_neg]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm_nonneg
    let N := n + t + 1
    rw [admissibleMotzkinGF_pos_coeff_extend x y α hf t n N (by omega), ite_eq_left hft]
    have hdown : ∑ s ∈ Finset.Icc 1 f, (HahnSeries.C α * lU0 y) ^ s * single 1 1 *
        (motzkinNoUmberZeroWalkGF (f - s + 1) t x y α : K⸨X⸩) =
        (HahnSeries.C α * lU x y α ^ (t - f + 2) -
          HahnSeries.C α ^ (f + 1) * lU x y α ^ (f + t + 2)) /
          ((1 + HahnSeries.C x * lU x y α) * (1 - lQ x y α)) := by
      by_cases hxα : x ≠ 0 ∨ α ≠ 0
      · rw [← sum_S1_add_S3_ge_eq hxα hft, ← sum_S1_eq hxα f t, ← sum_S3_ge_eq hxα hft,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have := Finset.mem_Icc.mp hs
        have hite : (if t ≤ f - s + 1 then lV x y α ^ (f - s + 1 - t) * (1 - lQ x y α ^ t)
            else lU x y α ^ (t - (f - s + 1)) * (1 - lQ x y α ^ (f - s + 1))) =
            lU x y α ^ (t - (f - s + 1)) * (1 - lQ x y α ^ (f - s + 1)) := by
          split_ifs with hle
          · simp [show f - s + 1 = t by omega]
          · rfl
        rw [motzkinNoUmberZeroWalkGF_coe_pos x y α (by omega) t, hite, mul_add]
      · have hα : α = 0 := not_not.mp (not_or.mp hxα).2
        rw [hα, HahnSeries.C_zero]
        simp only [zero_mul, zero_pow (Nat.succ_ne_zero f), sub_self, zero_div]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hs1 : s ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
        simp only [zero_pow hs1, zero_mul]
    have hup : ∑ s ∈ Finset.range (N + 1), lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
        (motzkinNoUmberZeroWalkGF (s + f) t x y α : K⸨X⸩) =
        (HahnSeries.C α ^ (f + 1) * lU x y α ^ (f + t + 2) /
          ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α))) *
          (1 - (lU0 x * lV x y α) ^ (N + 1)) +
        (lV x y α * (lU x y α ^ (t - f) - lU0 x ^ (t - f)) /
          ((HahnSeries.C y + lV x y α) * (1 + HahnSeries.C y * lU x y α)) +
        HahnSeries.C α * lU x y α ^ (t - f + 2) / (1 + HahnSeries.C y * lU x y α) *
          ((1 - lQ x y α ^ f) / (1 - lQ x y α)) -
        ((1 - lQ x y α ^ t) / (1 - lQ x y α) *
          (lU0 x ^ (t - f) * HahnSeries.C α ^ (f - t + 1) * lU x y α ^ (f - t + 2) /
            (1 + HahnSeries.C y * lU x y α))) *
          (lU0 x * lV x y α) ^ (N - (t - f) + 1)) := by
      have hrng : Finset.range (N + 1) = Finset.range (t - f) ∪ Finset.Icc (t - f) N := by
        ext s; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (t - f)) (Finset.Icc (t - f) N) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
      rw [Finset.sum_congr rfl fun s _ ↦ by
            rw [motzkinNoUmberZeroWalkGF_coe_pos x y α (by omega) t, mul_add],
          Finset.sum_add_distrib, sum_S4_exact]
      refine congrArg₂ (· + ·) rfl ?_
      rw [hrng, Finset.sum_union hdisj, ← sum_S5_add_S6_ge_eq hyα hft, add_sub_assoc,
        ← mul_one_sub, ← sum_S5_ge_eq hyα f t, ← sum_S6_exact x y α (by omega : t - f ≤ N)]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact Finset.sum_congr rfl fun s hs ↦ by
          simp only [Finset.mem_range] at hs; rw [ite_eq_right (by omega)]
      · exact Finset.sum_congr rfl fun s hs ↦ by
          simp only [Finset.mem_Icc] at hs; rw [ite_eq_left (by omega)]
    rw [hdown, hup]
    simp only [mul_sub, mul_one, HahnSeries.coeff_add, HahnSeries.coeff_sub,
      hps_S4.coeff_mul_lU0_lV_pow (by omega : n < N + 1),
      hps_S6.coeff_mul_lU0_lV_pow (by omega : n < N - (t - f) + 1), sub_zero]
    ring

/-- **Equation (9.1)**: specialization of Proposition 10 (`t < f`) at `x = y = α = 1`. -/
theorem admissibleMotzkinGF_pos_lt_spec_one {K : Type*} [Field K] {f t : ℕ}
    (hf : 1 ≤ f) (htf : t < f) :
    (admissibleMotzkinGF f t (1 : K) 1 1 : K⸨X⸩) =
      (single 1 1 / (1 - single 1 1)) ^ (f - t) +
        (single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t + 1) *
          (((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ f -
            (single 1 1 / (1 - single 1 1)) ^ f) /
            (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2) +
        single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) *
          (((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (f - t) -
            (single 1 1 / (1 - single 1 1)) ^ (f - t)) /
            (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩))) *
          ((1 - (single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2) ^ t) /
            (1 - single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2)) +
        (single 1 1 / (1 - single 1 1)) ^ (f - t) *
          ((1 - (single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) /
            (1 - single 1 1)) ^ t) /
            (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩))) *
          ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 /
            (1 - single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2)) -
        (single 1 1 / (1 - single 1 1)) ^ (f - t) *
          (((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ t -
            (single 1 1 / (1 - single 1 1)) ^ t) /
            (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩))) *
          ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t + 1) /
            (1 - single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2)) +
        (single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (f + t + 2) /
          (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 +
        (1 - (single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2) ^ t) /
          (1 - single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2) *
          ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (f - t + 2) /
            (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩))) := by
  have h := admissibleMotzkinGF_pos_lt_eq (K := K) (x := 1) (y := 1) (α := 1)
    (Or.inl one_ne_zero) hf htf
  simp only [HahnSeries.C_one, one_pow, one_mul] at h
  have hsq (a : K⸨X⸩) : (a ^ 2)⁻¹ = a⁻¹ * a⁻¹ := by rw [pow_two, mul_inv]
  have hmul (a : K⸨X⸩) : (a * a)⁻¹ = a⁻¹ * a⁻¹ := mul_inv a a
  rw [h]; simp only [div_eq_mul_inv, hsq, hmul]; ring

/-- **Equation (9.2)**: specialization of Proposition 10 (`f ≤ t`) at `x = y = α = 1`. -/
theorem admissibleMotzkinGF_pos_ge_spec_one {K : Type*} [Field K] {f t : ℕ}
    (hf : 1 ≤ f) (hft : f ≤ t) :
    (admissibleMotzkinGF f t (1 : K) 1 1 : K⸨X⸩) =
      (single 1 1 / (1 - single 1 1)) ^ (t - f) +
        2 / (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) *
          (((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t - f + 2) -
            (single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (f + t + 2)) /
            (1 - single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2)) +
        (single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (f + t + 2) /
          (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 +
        single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) *
          ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t - f) -
            (single 1 1 / (1 - single 1 1)) ^ (t - f)) /
          (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 := by
  have h := admissibleMotzkinGF_pos_ge_eq (K := K) (x := 1) (y := 1) (α := 1)
    (Or.inl one_ne_zero) hf hft
  simp only [HahnSeries.C_one, one_pow, one_mul] at h
  rw [h]
  set U : K⸨X⸩ := single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)
  set Q : K⸨X⸩ := single 1 1 ^ 2 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) ^ 2
  have hpow : U ^ (t - f + 2) * Q ^ f = U ^ (f + t + 2) := by
    rw [show Q = U ^ 2 by simp only [Q, U]; ring, ← pow_mul, ← pow_add]; congr 1; omega
  have hd1 : (1 + U : K⸨X⸩) ≠ 0 := by
    simpa only [U, HahnSeries.C_one, one_mul] using
      one_add_C_mul_single_mul_motzkinGF_ne_zero (K := K) 1 1 1 1
  have hd2 : (1 - Q : K⸨X⸩) ≠ 0 := by
    simpa only [Q, HahnSeries.C_one, one_mul] using
      one_sub_C_mul_single_sq_mul_motzkinGF_sq_ne_zero (K := K) 1 1 1 1
  have hcomb : (U ^ (t - f + 2) - U ^ (f + t + 2)) / ((1 + U) * (1 - Q)) +
      U ^ (t - f + 2) / (1 + U) * ((1 - Q ^ f) / (1 - Q)) =
      2 / (1 + U) * ((U ^ (t - f + 2) - U ^ (f + t + 2)) / (1 - Q)) := by
    field_simp [hd1, hd2]; linear_combination -hpow
  rw [show (1 + U) * (1 + U) = (1 + U) ^ 2 from (pow_two _).symm]
  linear_combination hcomb

end Papers.arxiv_2501_09208

