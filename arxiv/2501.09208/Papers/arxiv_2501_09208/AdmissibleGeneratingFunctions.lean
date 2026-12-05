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

public import Papers.arxiv_2501_09208.AdmissibleDecompositions

/-!
# Generating Functions for Admissible Motzkin Words (Proposition 9 and Specializations)

This file formalizes Proposition 9 (Eq. (3.4)) and its `x = y = α = 1` specialization (6.1) from
Krattenthaler's *Refined enumeration of two-rowed set-valued standard tableaux via two-coloured
Motzkin paths* (`arXiv:2501.09208v2`).

## Main declarations

* `Papers.arxiv_2501_09208.pow_U_sub_pow_U0_div_y_add_V`,
  `Papers.arxiv_2501_09208.pow_U_sub_pow_V0_div_x_add_V`: power-series divisibility of the
  difference quotients `((z M)^t - (z/(1 - x z))^t) / (y + α z M)` and its `x ↔ y` counterpart.
* `Papers.arxiv_2501_09208.admissibleMotzkinGF_zero_eq`: Proposition 9 (Eq. (3.4)), the
  generating function `A(0, t)` in `K⸨X⸩`.
* `Papers.arxiv_2501_09208.admissibleMotzkinGF_zero_spec_one`: specialization (6.1) at
  `x = y = α = 1`.

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`):
* Section 3, Proposition 9 (`\TI`) and Eq. (3.4) (`\AAa`): `admissibleMotzkinGF_zero_eq`.
* Section 6, Eq. (6.1) (`\AG`): `admissibleMotzkinGF_zero_spec_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-- Power-series divisibility of `((z M)^t - (z / (1 - x z))^t) / (y + α z M)` by `z^(t+1)`. -/
theorem pow_U_sub_pow_U0_div_y_add_V {K : Type*} [Field K] {x y α : K}
    (hyα : y ≠ 0 ∨ α ≠ 0) (t : ℕ) :
    ∃ P : K⟦X⟧,
      ((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ t -
        (single 1 1 / (1 - HahnSeries.C x * single 1 1)) ^ t) /
          (HahnSeries.C y + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩)) =
        ((PowerSeries.X ^ (t + 1) * P : K⟦X⟧) : K⸨X⸩) := by
  let U0 : K⟦X⟧ := PowerSeries.X * invOneSubCX x
  let U : K⟦X⟧ := PowerSeries.X * motzkinGF x y α
  let P : K⟦X⟧ := ∑ k ∈ Finset.range t, invOneSubCX x ^ (k + 1) * motzkinGF x y α ^ (t - k)
  have hmul : U ^ t - U0 ^ t = PowerSeries.X ^ (t + 1) * P *
      (PowerSeries.C y + PowerSeries.C α * PowerSeries.X * motzkinGF x y α) := by
    have h1 := geom_sum_sub_mul_eq U0 U t
    have hdiff := U_sub_U0_eq x y α
    have hsum : (∑ k ∈ Finset.range t, U0 ^ k * U ^ (t - 1 - k)) * (U0 * U) =
        PowerSeries.X ^ (t + 1) * P := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      have heq : k + (t - 1 - k) + 2 = t + 1 := by omega
      have heq2 : t - 1 - k + 1 = t - k := by omega
      simp only [U0, U, mul_pow]
      calc PowerSeries.X ^ k * invOneSubCX x ^ k *
              (PowerSeries.X ^ (t - 1 - k) * motzkinGF x y α ^ (t - 1 - k)) *
              (PowerSeries.X * invOneSubCX x * (PowerSeries.X * motzkinGF x y α))
          = PowerSeries.X ^ (k + (t - 1 - k) + 2) *
              (invOneSubCX x ^ (k + 1) * motzkinGF x y α ^ (t - 1 - k + 1)) := by
            rw [pow_add, pow_add, pow_two, pow_succ (invOneSubCX x) k,
              pow_succ (motzkinGF x y α) (t - 1 - k)]
            ring
        _ = PowerSeries.X ^ (t + 1) * (invOneSubCX x ^ (k + 1) * motzkinGF x y α ^ (t - k)) := by
            rw [heq, heq2]
    rw [← h1, hdiff]
    calc (∑ k ∈ Finset.range t, U0 ^ k * U ^ (t - 1 - k)) *
          (U0 * U * (PowerSeries.C y + PowerSeries.C α * PowerSeries.X * motzkinGF x y α))
        = ((∑ k ∈ Finset.range t, U0 ^ k * U ^ (t - 1 - k)) * (U0 * U)) *
            (PowerSeries.C y + PowerSeries.C α * PowerSeries.X * motzkinGF x y α) := by ring
      _ = _ := by rw [hsum]
  refine ⟨P, ?_⟩
  have hcoe := congrArg (HahnSeries.ofPowerSeries ℤ K) hmul
  have hU0 : (U0 : K⸨X⸩) = single 1 1 / (1 - HahnSeries.C x * single 1 1) := by
    simp [U0, invOneSubCX_coe, div_eq_mul_inv]
  have hU : (U : K⸨X⸩) = single 1 1 * (motzkinGF x y α : K⸨X⸩) := by simp [U]
  simp only [map_sub, map_mul, map_add, map_pow, PowerSeries.coe_X,
    HahnSeries.ofPowerSeries_C] at hcoe
  rw [← hU0, ← hU]
  exact (eq_div_of_mul_eq (C_add_C_mul_single_mul_motzkinGF_ne_zero hyα) (by
    rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X, ← hcoe])).symm

/-- Power-series divisibility of `((z M)^t - (z / (1 - y z))^t) / (x + α z M)` by `z^(t+1)`. -/
theorem pow_U_sub_pow_V0_div_x_add_V {K : Type*} [Field K] {x y α : K}
    (hxα : x ≠ 0 ∨ α ≠ 0) (t : ℕ) :
    ∃ P : K⟦X⟧,
      ((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ t -
        (single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ t) /
          (HahnSeries.C x + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩)) =
        ((PowerSeries.X ^ (t + 1) * P : K⟦X⟧) : K⸨X⸩) := by
  let V0 : K⟦X⟧ := PowerSeries.X * invOneSubCX y
  let U : K⟦X⟧ := PowerSeries.X * motzkinGF x y α
  let P : K⟦X⟧ := ∑ k ∈ Finset.range t, invOneSubCX y ^ (k + 1) * motzkinGF x y α ^ (t - k)
  have hmul : U ^ t - V0 ^ t = PowerSeries.X ^ (t + 1) * P *
      (PowerSeries.C x + PowerSeries.C α * PowerSeries.X * motzkinGF x y α) := by
    have h1 := geom_sum_sub_mul_eq V0 U t
    have hdiff := U_sub_V0_eq x y α
    have hsum : (∑ k ∈ Finset.range t, V0 ^ k * U ^ (t - 1 - k)) * (V0 * U) =
        PowerSeries.X ^ (t + 1) * P := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      have heq : k + (t - 1 - k) + 2 = t + 1 := by omega
      have heq2 : t - 1 - k + 1 = t - k := by omega
      simp only [V0, U, mul_pow]
      calc PowerSeries.X ^ k * invOneSubCX y ^ k *
              (PowerSeries.X ^ (t - 1 - k) * motzkinGF x y α ^ (t - 1 - k)) *
              (PowerSeries.X * invOneSubCX y * (PowerSeries.X * motzkinGF x y α))
          = PowerSeries.X ^ (k + (t - 1 - k) + 2) *
              (invOneSubCX y ^ (k + 1) * motzkinGF x y α ^ (t - 1 - k + 1)) := by
            rw [pow_add, pow_add, pow_two, pow_succ (invOneSubCX y) k,
              pow_succ (motzkinGF x y α) (t - 1 - k)]
            ring
        _ = PowerSeries.X ^ (t + 1) * (invOneSubCX y ^ (k + 1) * motzkinGF x y α ^ (t - k)) := by
            rw [heq, heq2]
    rw [← h1, hdiff]
    calc (∑ k ∈ Finset.range t, V0 ^ k * U ^ (t - 1 - k)) *
          (V0 * U * (PowerSeries.C x + PowerSeries.C α * PowerSeries.X * motzkinGF x y α))
        = ((∑ k ∈ Finset.range t, V0 ^ k * U ^ (t - 1 - k)) * (V0 * U)) *
            (PowerSeries.C x + PowerSeries.C α * PowerSeries.X * motzkinGF x y α) := by ring
      _ = _ := by rw [hsum]
  refine ⟨P, ?_⟩
  have hcoe := congrArg (HahnSeries.ofPowerSeries ℤ K) hmul
  have hV0 : (V0 : K⸨X⸩) = single 1 1 / (1 - HahnSeries.C y * single 1 1) := by
    simp [V0, invOneSubCX_coe, div_eq_mul_inv]
  have hU : (U : K⸨X⸩) = single 1 1 * (motzkinGF x y α : K⸨X⸩) := by simp [U]
  simp only [map_sub, map_mul, map_add, map_pow, PowerSeries.coe_X,
    HahnSeries.ofPowerSeries_C] at hcoe
  rw [← hV0, ← hU]
  exact (eq_div_of_mul_eq (C_add_C_mul_single_mul_motzkinGF_ne_zero hxα) (by
    rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X, ← hcoe])).symm

private noncomputable def lU0 {K : Type*} [Field K] (x : K) : K⸨X⸩ :=
  single 1 1 / (1 - HahnSeries.C x * single 1 1)

private noncomputable def lU {K : Type*} [Field K] (x y α : K) : K⸨X⸩ :=
  single 1 1 * (motzkinGF x y α : K⸨X⸩)

private noncomputable def lV {K : Type*} [Field K] (x y α : K) : K⸨X⸩ :=
  HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩)

private noncomputable def lQ {K : Type*} [Field K] (x y α : K) : K⸨X⸩ :=
  HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2

private theorem lQ_eq_lV_mul_lU {K : Type*} [Field K] (x y α : K) :
    lQ x y α = lV x y α * lU x y α := by
  simp only [lQ, lV, lU]; ring

private theorem one_add_C_mul_lU_ne_zero {K : Type*} [Field K] (c x y α : K) :
    (1 + HahnSeries.C c * lU x y α : K⸨X⸩) ≠ 0 := by
  simpa only [lU, mul_assoc] using one_add_C_mul_single_mul_motzkinGF_ne_zero c x y α

private theorem C_add_lV_ne_zero {K : Type*} [Field K] {c x y α : K} (h : c ≠ 0 ∨ α ≠ 0) :
    (HahnSeries.C c + lV x y α : K⸨X⸩) ≠ 0 :=
  C_add_C_mul_single_mul_motzkinGF_ne_zero h

private theorem one_sub_lQ_ne_zero {K : Type*} [Field K] (x y α : K) :
    (1 - lQ x y α : K⸨X⸩) ≠ 0 :=
  one_sub_C_mul_single_sq_mul_motzkinGF_sq_ne_zero α x y α

private theorem lU_mul_one_sub_lU0_lV {K : Type*} [Field K] (x y α : K) :
    lU x y α * (1 - lU0 x * lV x y α) = lU0 x * (1 + HahnSeries.C y * lU x y α) := by
  have hps := congrArg (HahnSeries.ofPowerSeries ℤ K) (U0_mul_one_add_yU x y α)
  simp only [map_mul, map_add, map_sub, map_one, PowerSeries.coe_X,
    HahnSeries.ofPowerSeries_C, invOneSubCX_coe] at hps
  have hps' : (single 1 1 * (1 / (1 - HahnSeries.C x * single 1 1))) *
        (1 + HahnSeries.C y * lU x y α) =
      lU x y α * (1 - (single 1 1 * (1 / (1 - HahnSeries.C x * single 1 1))) * lV x y α) := by
    simpa only [lU, lV, mul_assoc] using hps
  rw [mul_div_assoc', mul_one] at hps'
  exact hps'.symm

private theorem lU_sub_lU0 {K : Type*} [Field K] (x y α : K) :
    lU x y α - lU0 x = lU0 x * lU x y α * (HahnSeries.C y + lV x y α) := by
  have hps := congrArg (HahnSeries.ofPowerSeries ℤ K) (U_sub_U0_eq x y α)
  simp only [map_sub, map_mul, map_add, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C,
    invOneSubCX_coe] at hps
  have hps' : lU x y α - single 1 1 * (1 / (1 - HahnSeries.C x * single 1 1)) =
      (single 1 1 * (1 / (1 - HahnSeries.C x * single 1 1))) * lU x y α *
        (HahnSeries.C y + lV x y α) := by
    simpa only [lU, lV, mul_assoc] using hps
  rw [mul_div_assoc', mul_one] at hps'
  exact hps'

private theorem one_sub_lU0_mul_lV_ne_zero {K : Type*} [Field K] (x y α : K) :
    (1 - lU0 x * lV x y α : K⸨X⸩) ≠ 0 := by
  intro h0
  have hm := congrArg (· * (1 - HahnSeries.C x * single 1 1)) h0
  have hmul : (1 - lU0 x * lV x y α) * (1 - HahnSeries.C x * single 1 1) =
      1 - HahnSeries.C x * single 1 1 -
        HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) := by
    have hne := one_sub_C_mul_single_ne_zero (K := K) x
    simp only [lU0, lV]
    rw [sub_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hne]
    ring
  rw [hmul, zero_mul] at hm
  exact one_sub_C_mul_single_sub_C_mul_single_sq_mul_motzkinGF_ne_zero x α x y α hm

private theorem sum_U0_V_M0_exact {K : Type*} [Field K] (x y α : K) (t N : ℕ) :
    ∑ s ∈ Finset.range (N + 1),
      lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
        (lV x y α ^ s * (motzkinNoUmberZeroGF x y α : K⸨X⸩) * lU x y α ^ t) =
      (HahnSeries.C α * lU x y α ^ (t + 2) /
        ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α))) *
      (1 - (lU0 x * lV x y α) ^ (N + 1)) := by
  let M0 : K⸨X⸩ := (motzkinNoUmberZeroGF x y α : K⸨X⸩)
  have hM0 : (motzkinGF x y α : K⸨X⸩) = M0 * (1 + HahnSeries.C x * lU x y α) := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (motzkinGF_eq_M0_mul_one_add_xU x y α)
    simp only [map_mul, map_add, map_one, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C] at h
    simpa only [M0, lU, mul_assoc] using h
  have hsum_fac : (∑ s ∈ Finset.range (N + 1),
      lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
        (lV x y α ^ s * (motzkinNoUmberZeroGF x y α : K⸨X⸩) * lU x y α ^ t)) =
      (HahnSeries.C α * single 1 1 * M0 * lU x y α ^ t * lU0 x) *
        ∑ s ∈ Finset.range (N + 1), (lU0 x * lV x y α) ^ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [pow_succ', mul_pow]; ring
  rw [hsum_fac]
  have hgeom : (∑ s ∈ Finset.range (N + 1), (lU0 x * lV x y α) ^ s) =
      (1 - (lU0 x * lV x y α) ^ (N + 1)) / (1 - lU0 x * lV x y α) :=
    eq_div_of_mul_eq (one_sub_lU0_mul_lV_ne_zero x y α) (geom_sum_one_sub_mul_eq _ (N + 1))
  rw [hgeom]
  have h1 : lU0 x / (1 - lU0 x * lV x y α) = lU x y α / (1 + HahnSeries.C y * lU x y α) := by
    simpa only [lU0, lU, lV, mul_assoc] using one_sub_UV_coe_inv x y α
  have hM0_div : M0 = (motzkinGF x y α : K⸨X⸩) / (1 + HahnSeries.C x * lU x y α) :=
    eq_div_of_mul_eq (one_add_C_mul_lU_ne_zero x x y α) hM0.symm
  have hden2 := one_add_C_mul_lU_ne_zero y x y α
  have hden3 := one_add_C_mul_lU_ne_zero x x y α
  calc HahnSeries.C α * single 1 1 * M0 * lU x y α ^ t * lU0 x *
          ((1 - (lU0 x * lV x y α) ^ (N + 1)) / (1 - lU0 x * lV x y α))
      = HahnSeries.C α * single 1 1 * M0 * lU x y α ^ t * (lU0 x / (1 - lU0 x * lV x y α)) *
          (1 - (lU0 x * lV x y α) ^ (N + 1)) := by ring
    _ = HahnSeries.C α * single 1 1 * ((motzkinGF x y α : K⸨X⸩) / (1 + HahnSeries.C x * lU x y α)) *
          lU x y α ^ t * (lU x y α / (1 + HahnSeries.C y * lU x y α)) *
          (1 - (lU0 x * lV x y α) ^ (N + 1)) := by
        rw [h1, ← hM0_div]
    _ = (HahnSeries.C α * lU x y α ^ (t + 2) /
          ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α))) *
          (1 - (lU0 x * lV x y α) ^ (N + 1)) := by
        have hU2 : lU x y α ^ (t + 2) =
            lU x y α ^ t * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) * lU x y α := by
          rw [pow_add, pow_two]; simp only [lU]; ring
        rw [hU2]; field_simp [hden2, hden3]

private theorem sum_U0_V_E_zero_part1 {K : Type*} [Field K] {x y α : K} (hyα : y ≠ 0 ∨ α ≠ 0)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Icc 1 (t - 1),
      lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
        ((motzkinGF x y α : K⸨X⸩) * (lU x y α ^ (t - s) * (1 - lQ x y α ^ s)) /
          (1 - lQ x y α)) =
      (lV x y α * (lU x y α ^ t - lU0 x ^ t) / (HahnSeries.C y + lV x y α) -
        lQ x y α * (lU x y α ^ t - lQ x y α ^ t * lU0 x ^ t) /
          (1 + HahnSeries.C y * lU x y α)) /
        (1 - lQ x y α) := by
  have hQ := lQ_eq_lV_mul_lU x y α
  have hshift : (∑ s ∈ Finset.Icc 1 (t - 1),
      lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
        ((motzkinGF x y α : K⸨X⸩) * (lU x y α ^ (t - s) * (1 - lQ x y α ^ s)) /
          (1 - lQ x y α))) =
      (∑ s ∈ Finset.range t,
        (lU0 x ^ (s + 1) * lV x y α * lU x y α ^ (t - s) -
          lU0 x * lV x y α * lU x y α ^ t * (lU0 x * lV x y α) ^ s)) / (1 - lQ x y α) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    have hrng : ∑ s ∈ Finset.range t,
        (lU0 x ^ (s + 1) * lV x y α * lU x y α ^ (t - s) -
          lU0 x * lV x y α * lU x y α ^ t * (lU0 x * lV x y α) ^ s) / (1 - lQ x y α) =
        ∑ s ∈ Finset.Icc 1 (t - 1),
          (lU0 x ^ (s + 1) * lV x y α * lU x y α ^ (t - s) -
            lU0 x * lV x y α * lU x y α ^ t * (lU0 x * lV x y α) ^ s) / (1 - lQ x y α) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rw [Finset.sum_range_succ', show k.succ - 0 = k.succ by omega, pow_zero, mul_one,
        pow_one, sub_self, zero_div, add_zero, show k.succ - 1 = k by omega]
      refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ ?_) (fun i _ ↦ rfl)
      · simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    rw [hrng]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    have hVQs : lU0 x ^ (s + 1) * lV x y α * lU x y α ^ (t - s) * lQ x y α ^ s =
        lU0 x * lV x y α * lU x y α ^ t * (lU0 x * lV x y α) ^ s := by
      have h1 : lU0 x ^ (s + 1) = lU0 x * lU0 x ^ s := by rw [pow_succ']
      have h2 : lU x y α ^ t = lU x y α ^ (t - s) * lU x y α ^ s := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [h1, h2, hQ, mul_pow, mul_pow]; ring
    have hterm : lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
        ((motzkinGF x y α : K⸨X⸩) * (lU x y α ^ (t - s) * (1 - lQ x y α ^ s)) /
          (1 - lQ x y α)) =
        (lU0 x ^ (s + 1) * lV x y α * lU x y α ^ (t - s) * (1 - lQ x y α ^ s)) /
          (1 - lQ x y α) := by
      simp only [lV]; ring
    rw [hterm, mul_sub, mul_one, hVQs]
  rw [hshift, Finset.sum_sub_distrib]
  congr 1
  have hsum1 : (∑ s ∈ Finset.range t, lU0 x ^ (s + 1) * lV x y α * lU x y α ^ (t - s)) =
      lV x y α * (lU x y α ^ t - lU0 x ^ t) / (HahnSeries.C y + lV x y α) := by
    have hfac : (∑ s ∈ Finset.range t, lU0 x ^ (s + 1) * lV x y α * lU x y α ^ (t - s)) =
        (lV x y α * lU0 x * lU x y α) *
          ∑ s ∈ Finset.range t, lU0 x ^ s * lU x y α ^ (t - 1 - s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs' := Finset.mem_range.mp hs
      have hts : t - s = (t - 1 - s) + 1 := by omega
      rw [pow_succ (lU0 x) s, hts, pow_succ (lU x y α) (t - 1 - s)]; ring
    rw [hfac]
    have hgs := geom_sum_sub_mul_eq (lU0 x) (lU x y α) t
    refine eq_div_of_mul_eq (C_add_lV_ne_zero hyα) ?_
    calc (lV x y α * lU0 x * lU x y α *
            ∑ s ∈ Finset.range t, lU0 x ^ s * lU x y α ^ (t - 1 - s)) *
            (HahnSeries.C y + lV x y α)
        = lV x y α * ((∑ s ∈ Finset.range t, lU0 x ^ s * lU x y α ^ (t - 1 - s)) *
            (lU0 x * lU x y α * (HahnSeries.C y + lV x y α))) := by ring
      _ = lV x y α * ((∑ s ∈ Finset.range t, lU0 x ^ s * lU x y α ^ (t - 1 - s)) *
            (lU x y α - lU0 x)) := by rw [← lU_sub_lU0]
      _ = lV x y α * (lU x y α ^ t - lU0 x ^ t) := by rw [hgs]
  have hsum2 : (∑ s ∈ Finset.range t, lU0 x * lV x y α * lU x y α ^ t * (lU0 x * lV x y α) ^ s) =
      lQ x y α * (lU x y α ^ t - lQ x y α ^ t * lU0 x ^ t) / (1 + HahnSeries.C y * lU x y α) := by
    rw [← Finset.mul_sum]
    have hgs := geom_sum_one_sub_mul_eq (lU0 x * lV x y α) t
    have hpow_uv : (lU0 x * lV x y α) ^ t * lU x y α ^ t = lQ x y α ^ t * lU0 x ^ t := by
      rw [mul_pow, hQ, mul_pow]; ring
    refine eq_div_of_mul_eq (one_add_C_mul_lU_ne_zero y x y α) ?_
    calc (lU0 x * lV x y α * lU x y α ^ t * ∑ s ∈ Finset.range t, (lU0 x * lV x y α) ^ s) *
            (1 + HahnSeries.C y * lU x y α)
        = lV x y α * lU x y α ^ t * ((∑ s ∈ Finset.range t, (lU0 x * lV x y α) ^ s) *
            (lU0 x * (1 + HahnSeries.C y * lU x y α))) := by ring
      _ = lV x y α * lU x y α ^ t * ((∑ s ∈ Finset.range t, (lU0 x * lV x y α) ^ s) *
            (lU x y α * (1 - lU0 x * lV x y α))) := by rw [← lU_mul_one_sub_lU0_lV]
      _ = (lV x y α * lU x y α) * lU x y α ^ t *
            ((∑ s ∈ Finset.range t, (lU0 x * lV x y α) ^ s) * (1 - lU0 x * lV x y α)) := by ring
      _ = lQ x y α * (lU x y α ^ t * (1 - (lU0 x * lV x y α) ^ t)) := by
            rw [hgs, ← hQ, mul_assoc]
      _ = lQ x y α * (lU x y α ^ t - lQ x y α ^ t * lU0 x ^ t) := by
            rw [mul_sub, mul_one, ← hpow_uv]; ring
  rw [hsum1, hsum2]

private theorem sum_U0_V_E_zero_part2 {K : Type*} [Field K] {x y α : K} {t N : ℕ} (hN : t ≤ N) :
    ∑ s ∈ Finset.Icc t N,
      lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
        ((motzkinGF x y α : K⸨X⸩) * (lV x y α ^ (s - t) * (1 - lQ x y α ^ t)) /
          (1 - lQ x y α)) =
      (lQ x y α * lU0 x ^ t * (1 - lQ x y α ^ t) * (1 - (lU0 x * lV x y α) ^ (N - t + 1))) /
        ((1 + HahnSeries.C y * lU x y α) * (1 - lQ x y α)) := by
  have hQ := lQ_eq_lV_mul_lU x y α
  have hrng : Finset.Icc t N = (Finset.range (N - t + 1)).image (· + t) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨s - t, by omega, by omega⟩, fun ⟨j, hj, hjs⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hrng, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hterm : ∀ j : ℕ,
      lU0 x ^ (j + t + 1) * (HahnSeries.C α * single 1 1) *
        ((motzkinGF x y α : K⸨X⸩) * (lV x y α ^ (j + t - t) * (1 - lQ x y α ^ t)) /
          (1 - lQ x y α)) =
      (lU0 x ^ (t + 1) * lV x y α * (1 - lQ x y α ^ t) / (1 - lQ x y α)) *
        (lU0 x * lV x y α) ^ j := fun j ↦ by
    have hp1 : lU0 x ^ (j + t + 1) = lU0 x ^ (t + 1) * lU0 x ^ j := by
      rw [← pow_add]; congr 1; omega
    have hV1 : (HahnSeries.C α * single 1 1) * (motzkinGF x y α : K⸨X⸩) = lV x y α := rfl
    rw [Nat.add_sub_cancel, hp1, mul_pow]
    calc lU0 x ^ (t + 1) * lU0 x ^ j * (HahnSeries.C α * single 1 1) *
          ((motzkinGF x y α : K⸨X⸩) * (lV x y α ^ j * (1 - lQ x y α ^ t)) / (1 - lQ x y α))
        = (lU0 x ^ (t + 1) * ((HahnSeries.C α * single 1 1) * (motzkinGF x y α : K⸨X⸩)) *
            (1 - lQ x y α ^ t) / (1 - lQ x y α)) * (lU0 x ^ j * lV x y α ^ j) := by ring
      _ = _ := by rw [hV1]
  simp_rw [hterm, ← Finset.mul_sum]
  have hdiv_gs : (∑ j ∈ Finset.range (N - t + 1), (lU0 x * lV x y α) ^ j) =
      (1 - (lU0 x * lV x y α) ^ (N - t + 1)) / (1 - lU0 x * lV x y α) :=
    eq_div_of_mul_eq (one_sub_lU0_mul_lV_ne_zero x y α) (geom_sum_one_sub_mul_eq _ (N - t + 1))
  have hratio : lU0 x ^ (t + 1) * lV x y α / (1 - lU0 x * lV x y α) =
      lQ x y α * lU0 x ^ t / (1 + HahnSeries.C y * lU x y α) := by
    have h1 : lU0 x / (1 - lU0 x * lV x y α) = lU x y α / (1 + HahnSeries.C y * lU x y α) := by
      simpa only [lU0, lU, lV, mul_assoc] using one_sub_UV_coe_inv x y α
    calc lU0 x ^ (t + 1) * lV x y α / (1 - lU0 x * lV x y α)
        = lU0 x ^ t * lV x y α * (lU0 x / (1 - lU0 x * lV x y α)) := by rw [pow_succ]; ring
      _ = lU0 x ^ t * lV x y α * (lU x y α / (1 + HahnSeries.C y * lU x y α)) := by rw [h1]
      _ = lQ x y α * lU0 x ^ t / (1 + HahnSeries.C y * lU x y α) := by rw [hQ]; ring
  rw [hdiv_gs]
  calc (lU0 x ^ (t + 1) * lV x y α * (1 - lQ x y α ^ t) / (1 - lQ x y α)) *
        ((1 - (lU0 x * lV x y α) ^ (N - t + 1)) / (1 - lU0 x * lV x y α))
      = (lU0 x ^ (t + 1) * lV x y α / (1 - lU0 x * lV x y α)) *
          ((1 - lQ x y α ^ t) * (1 - (lU0 x * lV x y α) ^ (N - t + 1)) / (1 - lQ x y α)) := by ring
    _ = (lQ x y α * lU0 x ^ t / (1 + HahnSeries.C y * lU x y α)) *
          ((1 - lQ x y α ^ t) * (1 - (lU0 x * lV x y α) ^ (N - t + 1)) / (1 - lQ x y α)) := by
        rw [hratio]
    _ = _ := by field_simp [one_add_C_mul_lU_ne_zero y x y α, one_sub_lQ_ne_zero x y α]

private theorem sum_U0_V_E_zero_exact {K : Type*} [Field K] {x y α : K} (hyα : y ≠ 0 ∨ α ≠ 0)
    {t : ℕ} (ht : 1 ≤ t) {N : ℕ} (hN : t ≤ N) :
    ∑ s ∈ Finset.Icc 1 N,
      lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
        ((motzkinGF x y α : K⸨X⸩) *
          (if t - 1 ≤ s - 1 then lV x y α ^ (s - 1 - (t - 1)) * (1 - lQ x y α ^ t)
          else lU x y α ^ (t - 1 - (s - 1)) * (1 - lQ x y α ^ s)) / (1 - lQ x y α)) =
      lV x y α * (lU x y α ^ t - lU0 x ^ t) /
        ((HahnSeries.C y + lV x y α) * (1 + HahnSeries.C y * lU x y α)) -
      (lU0 x * lV x y α) ^ (N - t + 1) *
        (lQ x y α * lU0 x ^ t * (1 - lQ x y α ^ t) /
          ((1 + HahnSeries.C y * lU x y α) * (1 - lQ x y α))) := by
  have hQ := lQ_eq_lV_mul_lU x y α
  have hden_yU := one_add_C_mul_lU_ne_zero y x y α
  have hden_yV := C_add_lV_ne_zero (x := x) (y := y) hyα
  have hden_Q := one_sub_lQ_ne_zero x y α
  have hIcc_split : Finset.Icc 1 N = Finset.Icc 1 (t - 1) ∪ Finset.Icc t N := by
    ext s; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hIcc_disj : Disjoint (Finset.Icc 1 (t - 1)) (Finset.Icc t N) := by
    rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hIcc_split, Finset.sum_union hIcc_disj]
  have hp1 : (∑ s ∈ Finset.Icc 1 (t - 1),
      lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) * ((motzkinGF x y α : K⸨X⸩) *
        (if t - 1 ≤ s - 1 then lV x y α ^ (s - 1 - (t - 1)) * (1 - lQ x y α ^ t)
         else lU x y α ^ (t - 1 - (s - 1)) * (1 - lQ x y α ^ s)) / (1 - lQ x y α))) =
      (lV x y α * (lU x y α ^ t - lU0 x ^ t) / (HahnSeries.C y + lV x y α) -
        lQ x y α * (lU x y α ^ t - lQ x y α ^ t * lU0 x ^ t) /
          (1 + HahnSeries.C y * lU x y α)) / (1 - lQ x y α) := by
    rw [Finset.sum_congr rfl fun s hs ↦ ?_]
    · exact sum_U0_V_E_zero_part1 hyα ht
    · simp only [Finset.mem_Icc] at hs
      rw [ite_eq_right (by omega), show t - 1 - (s - 1) = t - s by omega]
  have hp2 : (∑ s ∈ Finset.Icc t N,
      lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) * ((motzkinGF x y α : K⸨X⸩) *
        (if t - 1 ≤ s - 1 then lV x y α ^ (s - 1 - (t - 1)) * (1 - lQ x y α ^ t)
         else lU x y α ^ (t - 1 - (s - 1)) * (1 - lQ x y α ^ s)) / (1 - lQ x y α))) =
      (lQ x y α * lU0 x ^ t * (1 - lQ x y α ^ t) * (1 - (lU0 x * lV x y α) ^ (N - t + 1))) /
        ((1 + HahnSeries.C y * lU x y α) * (1 - lQ x y α)) := by
    rw [Finset.sum_congr rfl fun s hs ↦ ?_]
    · exact sum_U0_V_E_zero_part2 hN
    · simp only [Finset.mem_Icc] at hs
      rw [ite_eq_left (by omega), show s - 1 - (t - 1) = s - t by omega]
  rw [hp1, hp2]
  have hVQ : lV x y α * (1 + HahnSeries.C y * lU x y α) -
      lQ x y α * (HahnSeries.C y + lV x y α) = lV x y α * (1 - lQ x y α) := by
    rw [hQ]; ring
  field_simp [hden_yV, hden_yU, hden_Q]
  linear_combination (lU x y α ^ t - lU0 x ^ t) * hVQ

private theorem rem_M0_coeff_eq_zero {K : Type*} [Field K] (x y α : K) {t n N : ℕ}
    (hN : n < N + 1) :
    ((HahnSeries.C α * lU x y α ^ (t + 2) /
        ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α))) *
      (lU0 x * lV x y α) ^ (N + 1)).coeff (n : ℤ) = 0 := by
  have hps : (HahnSeries.C α * lU x y α ^ (t + 2) /
        ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α))) *
      (lU0 x * lV x y α) ^ (N + 1) =
      ((PowerSeries.X ^ (N + 1) *
        (PowerSeries.C α * (PowerSeries.X * motzkinGF x y α) ^ (t + 2) *
          invOneAddCXM y x y α * invOneAddCXM x x y α *
          (invOneSubCX x * (PowerSeries.C α * PowerSeries.X * motzkinGF x y α)) ^ (N + 1)) :
        K⟦X⟧) : K⸨X⸩) := by
    have hden_yU := one_add_C_mul_lU_ne_zero y x y α
    have hden_xU := one_add_C_mul_lU_ne_zero x x y α
    have hne_x := one_sub_C_mul_single_ne_zero (K := K) x
    have h1 : (invOneAddCXM y x y α : K⸨X⸩) = 1 / (1 + HahnSeries.C y * lU x y α) := by
      simpa only [lU, mul_assoc] using invOneAddCXM_coe y x y α
    have h2 : (invOneAddCXM x x y α : K⸨X⸩) = 1 / (1 + HahnSeries.C x * lU x y α) := by
      simpa only [lU, mul_assoc] using invOneAddCXM_coe x x y α
    have h3 : ((PowerSeries.X * motzkinGF x y α : K⟦X⟧) : K⸨X⸩) = lU x y α := by
      simp [lU]
    have h4 : ((PowerSeries.C α * PowerSeries.X * motzkinGF x y α : K⟦X⟧) : K⸨X⸩) = lV x y α := by
      simp [lV, HahnSeries.ofPowerSeries_C]
    have h5 : (single 1 1 * (invOneSubCX x : K⸨X⸩) : K⸨X⸩) = lU0 x := by
      rw [invOneSubCX_coe, mul_div_assoc', mul_one]; rfl
    simp only [map_mul, map_pow, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C, h1, h2, h3, h4]
    rw [show single 1 (1 : K) ^ (N + 1) *
        (HahnSeries.C α * lU x y α ^ (t + 2) * (1 / (1 + HahnSeries.C y * lU x y α)) *
          (1 / (1 + HahnSeries.C x * lU x y α)) * ((invOneSubCX x : K⸨X⸩) * lV x y α) ^ (N + 1)) =
        (HahnSeries.C α * lU x y α ^ (t + 2) * (1 / (1 + HahnSeries.C y * lU x y α)) *
          (1 / (1 + HahnSeries.C x * lU x y α))) *
        ((single 1 1 * (invOneSubCX x : K⸨X⸩)) * lV x y α) ^ (N + 1) by
      rw [mul_pow, mul_pow, mul_pow]; ring]
    rw [h5]
    field_simp [hden_yU, hden_xU]
  rw [hps]
  exact coeff_coe_X_pow_mul_eq_zero hN _

private theorem rem_E_zero_coeff_eq_zero {K : Type*} [Field K] (x y α : K) {t n N : ℕ}
    (hN : n < N - t + 1) :
    ((lU0 x * lV x y α) ^ (N - t + 1) *
      (lQ x y α * lU0 x ^ t * (1 - lQ x y α ^ t) /
        ((1 + HahnSeries.C y * lU x y α) * (1 - lQ x y α)))).coeff (n : ℤ) = 0 := by
  have hps : (lU0 x * lV x y α) ^ (N - t + 1) *
      (lQ x y α * lU0 x ^ t * (1 - lQ x y α ^ t) /
        ((1 + HahnSeries.C y * lU x y α) * (1 - lQ x y α))) =
      ((PowerSeries.X ^ (N - t + 1) *
        ((invOneSubCX x * (PowerSeries.C α * PowerSeries.X * motzkinGF x y α)) ^ (N - t + 1) *
          ((PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2) *
            (PowerSeries.X * invOneSubCX x) ^ t *
            (1 - (PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2) ^ t) *
            invOneAddCXM y x y α * invOneSubQ x y α)) : K⟦X⟧) : K⸨X⸩) := by
    have hden_yU := one_add_C_mul_lU_ne_zero y x y α
    have hden_Q := one_sub_lQ_ne_zero x y α
    have h1 : (invOneAddCXM y x y α : K⸨X⸩) = 1 / (1 + HahnSeries.C y * lU x y α) := by
      simpa only [lU, mul_assoc] using invOneAddCXM_coe y x y α
    have h2 : (invOneSubQ x y α : K⸨X⸩) = 1 / (1 - lQ x y α) := invOneSubQ_coe x y α
    have h3 : ((PowerSeries.C α * PowerSeries.X * motzkinGF x y α : K⟦X⟧) : K⸨X⸩) = lV x y α := by
      simp [lV, HahnSeries.ofPowerSeries_C]
    have h4 : ((PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2 : K⟦X⟧) : K⸨X⸩) =
        lQ x y α := by
      simp [lQ, HahnSeries.ofPowerSeries_C]
    have h5 : (single 1 1 * (invOneSubCX x : K⸨X⸩) : K⸨X⸩) = lU0 x := by
      rw [invOneSubCX_coe, mul_div_assoc', mul_one]; rfl
    have h6 : ((PowerSeries.X * invOneSubCX x : K⟦X⟧) : K⸨X⸩) = lU0 x := by
      rw [PowerSeries.coe_mul, PowerSeries.coe_X, h5]
    simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.coe_X, h1, h2, h3, h4, h6]
    rw [show single 1 (1 : K) ^ (N - t + 1) *
        (((invOneSubCX x : K⸨X⸩) * lV x y α) ^ (N - t + 1) *
          (lQ x y α * lU0 x ^ t * (1 - lQ x y α ^ t) *
            (1 / (1 + HahnSeries.C y * lU x y α)) * (1 / (1 - lQ x y α)))) =
        ((single 1 1 * (invOneSubCX x : K⸨X⸩)) * lV x y α) ^ (N - t + 1) *
          (lQ x y α * lU0 x ^ t * (1 - lQ x y α ^ t) *
            (1 / (1 + HahnSeries.C y * lU x y α)) * (1 / (1 - lQ x y α))) by
      rw [mul_pow, mul_pow, mul_pow]; ring]
    rw [h5]
    field_simp [hden_yU, hden_Q]
  rw [hps]
  exact coeff_coe_X_pow_mul_eq_zero hN _

/-- **Proposition 9**: generating function of admissible two-coloured Motzkin paths starting at
height `0` and ending at height `t`. -/
theorem admissibleMotzkinGF_zero_eq {K : Type*} [Field K] {x y α : K} (hyα : y ≠ 0 ∨ α ≠ 0)
    (t : ℕ) :
    (admissibleMotzkinGF 0 t x y α : K⸨X⸩) =
      (single 1 1 / (1 - HahnSeries.C x * single 1 1)) ^ t +
        HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t + 2) /
          ((1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
            (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩))) +
        HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩) *
          ((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ t -
            (single 1 1 / (1 - HahnSeries.C x * single 1 1)) ^ t) /
          ((HahnSeries.C y + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
            (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩))) := by
  have hrhs_norm :
      (single 1 1 / (1 - HahnSeries.C x * single 1 1)) ^ t +
        HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t + 2) /
          ((1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
            (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩))) +
        HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩) *
          ((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ t -
            (single 1 1 / (1 - HahnSeries.C x * single 1 1)) ^ t) /
          ((HahnSeries.C y + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
            (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩))) =
      lU0 x ^ t +
        HahnSeries.C α * lU x y α ^ (t + 2) /
          ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α)) +
        lV x y α * (lU x y α ^ t - lU0 x ^ t) /
          ((HahnSeries.C y + lV x y α) * (1 + HahnSeries.C y * lU x y α)) := by
    simp only [lU0, lU, lV, mul_assoc]
  rw [hrhs_norm]
  obtain ⟨P, hP⟩ := pow_U_sub_pow_U0_div_y_add_V hyα t
  have hrhs_ps : lU0 x ^ t +
      HahnSeries.C α * lU x y α ^ (t + 2) /
        ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α)) +
      lV x y α * (lU x y α ^ t - lU0 x ^ t) /
        ((HahnSeries.C y + lV x y α) * (1 + HahnSeries.C y * lU x y α)) =
      (((PowerSeries.X * invOneSubCX x) ^ t +
        PowerSeries.C α * (PowerSeries.X * motzkinGF x y α) ^ (t + 2) *
          invOneAddCXM y x y α * invOneAddCXM x x y α +
        (PowerSeries.C α * PowerSeries.X * motzkinGF x y α) *
          (PowerSeries.X ^ (t + 1) * P) * invOneAddCXM y x y α : K⟦X⟧) : K⸨X⸩) := by
    have hden_yU := one_add_C_mul_lU_ne_zero y x y α
    have hden_xU := one_add_C_mul_lU_ne_zero x x y α
    have h1 : (invOneAddCXM y x y α : K⸨X⸩) = 1 / (1 + HahnSeries.C y * lU x y α) := by
      simpa only [lU, mul_assoc] using invOneAddCXM_coe y x y α
    have h2 : (invOneAddCXM x x y α : K⸨X⸩) = 1 / (1 + HahnSeries.C x * lU x y α) := by
      simpa only [lU, mul_assoc] using invOneAddCXM_coe x x y α
    have h3 : ((PowerSeries.X * invOneSubCX x : K⟦X⟧) : K⸨X⸩) = lU0 x := by
      rw [PowerSeries.coe_mul, PowerSeries.coe_X, invOneSubCX_coe, mul_div_assoc', mul_one]; rfl
    have h4 : ((PowerSeries.X * motzkinGF x y α : K⟦X⟧) : K⸨X⸩) = lU x y α := by
      simp [lU]
    have h5 : ((PowerSeries.C α * PowerSeries.X * motzkinGF x y α : K⟦X⟧) : K⸨X⸩) = lV x y α := by
      simp [lV, HahnSeries.ofPowerSeries_C]
    have hP' : lV x y α * (lU x y α ^ t - lU0 x ^ t) /
        ((HahnSeries.C y + lV x y α) * (1 + HahnSeries.C y * lU x y α)) =
        lV x y α * ((PowerSeries.X ^ (t + 1) * P : K⟦X⟧) : K⸨X⸩) /
          (1 + HahnSeries.C y * lU x y α) := by
      rw [← hP]; dsimp only [lU0, lU, lV]; rw [mul_div_assoc', div_div]
    rw [hP']
    simp only [map_add, map_mul, map_pow, HahnSeries.ofPowerSeries_C, h1, h2, h3, h4, h5]
    field_simp [hden_yU, hden_xU]
  ext m
  rcases lt_or_ge m 0 with hm_neg | hm_nonneg
  · rw [coeff_coe_neg_eq_zero hm_neg, hrhs_ps, coeff_coe_neg_eq_zero hm_neg]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm_nonneg
    let N := n + t + 1
    have hcoeff_lhs : (admissibleMotzkinGF 0 t x y α : K⸨X⸩).coeff (n : ℤ) =
        ((PowerSeries.X * invOneSubCX x : K⟦X⟧) ^ t +
          ∑ s ∈ Finset.range (n + 1),
            (PowerSeries.X * invOneSubCX x : K⟦X⟧) ^ (s + 1) * (PowerSeries.C α * PowerSeries.X) *
              motzkinNoUmberZeroWalkGF s t x y α : K⟦X⟧).coeff n := by
      rw [coeff_coe_nat]; exact admissibleMotzkinGF_zero_coeff_eq_sum t x y α n
    have hextend :
        ((PowerSeries.X * invOneSubCX x : K⟦X⟧) ^ t +
          ∑ s ∈ Finset.range (n + 1),
            (PowerSeries.X * invOneSubCX x : K⟦X⟧) ^ (s + 1) * (PowerSeries.C α * PowerSeries.X) *
              motzkinNoUmberZeroWalkGF s t x y α : K⟦X⟧).coeff n =
        ((lU0 x ^ t + ∑ s ∈ Finset.range (N + 1),
          lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
            (motzkinNoUmberZeroWalkGF s t x y α : K⸨X⸩))).coeff (n : ℤ) := by
      have hsub : (∑ s ∈ Finset.range (N + 1),
            (PowerSeries.X * invOneSubCX x : K⟦X⟧) ^ (s + 1) * (PowerSeries.C α * PowerSeries.X) *
              motzkinNoUmberZeroWalkGF s t x y α) -
          (∑ s ∈ Finset.range (n + 1),
            (PowerSeries.X * invOneSubCX x : K⟦X⟧) ^ (s + 1) * (PowerSeries.C α * PowerSeries.X) *
              motzkinNoUmberZeroWalkGF s t x y α) =
          PowerSeries.X ^ (n + 1) *
            ∑ s ∈ Finset.Ico (n + 1) (N + 1),
              PowerSeries.X ^ (s - n) * invOneSubCX x ^ (s + 1) *
                (PowerSeries.C α * PowerSeries.X) * motzkinNoUmberZeroWalkGF s t x y α := by
        rw [← Finset.sum_Ico_eq_sub _ (by omega : n + 1 ≤ N + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs' := Finset.mem_Ico.mp hs
        have hXp : (PowerSeries.X : K⟦X⟧) ^ (s + 1) =
            PowerSeries.X ^ (n + 1) * PowerSeries.X ^ (s - n) := by
          rw [← pow_add]; congr 1; omega
        rw [mul_pow, hXp]; ring
      have hce := coeff_eq_of_sub_eq_X_pow_mul (by omega : n < n + 1) hsub
      have hps_eq :
          ((PowerSeries.X * invOneSubCX x : K⟦X⟧) ^ t +
            ∑ s ∈ Finset.range (n + 1),
              (PowerSeries.X * invOneSubCX x : K⟦X⟧) ^ (s + 1) * (PowerSeries.C α * PowerSeries.X) *
                motzkinNoUmberZeroWalkGF s t x y α : K⟦X⟧).coeff n =
          ((PowerSeries.X * invOneSubCX x : K⟦X⟧) ^ t +
            ∑ s ∈ Finset.range (N + 1),
              (PowerSeries.X * invOneSubCX x : K⟦X⟧) ^ (s + 1) * (PowerSeries.C α * PowerSeries.X) *
                motzkinNoUmberZeroWalkGF s t x y α : K⟦X⟧).coeff n := by
        simp only [map_add]; rw [hce]
      rw [hps_eq, ← coeff_coe_nat]
      congr 1
      have hU0_coe : ((PowerSeries.X * invOneSubCX x : K⟦X⟧) : K⸨X⸩) = lU0 x := by
        rw [PowerSeries.coe_mul, PowerSeries.coe_X, invOneSubCX_coe, mul_div_assoc', mul_one]; rfl
      simp only [map_add, map_sum, map_mul, map_pow, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C,
        hU0_coe]
    rw [hcoeff_lhs, hextend]
    have hwalk : ∀ s : ℕ,
        (motzkinNoUmberZeroWalkGF s t x y α : K⸨X⸩) =
          lV x y α ^ s * (motzkinNoUmberZeroGF x y α : K⸨X⸩) * lU x y α ^ t +
            (if s = 0 ∨ t = 0 then 0 else
              (motzkinGF x y α : K⸨X⸩) *
                (if t - 1 ≤ s - 1 then lV x y α ^ (s - 1 - (t - 1)) * (1 - lQ x y α ^ t)
                 else lU x y α ^ (t - 1 - (s - 1)) * (1 - lQ x y α ^ s)) / (1 - lQ x y α)) := by
      intro s
      rw [motzkinNoUmberZeroWalkGF_eq]
      cases s with
      | zero => simp [lU, lV]
      | succ s' =>
        cases t with
        | zero => simp [lU, lV]
        | succ t' =>
          have hQ_ps :
              ((1 - PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2 : K⟦X⟧) : K⸨X⸩) =
                1 - lQ x y α := by
            simp [lQ, HahnSeries.ofPowerSeries_C]
          have hdiv_E : (motzkinWalkGF s' t' x y α : K⸨X⸩) =
              (motzkinGF x y α : K⸨X⸩) *
                (if t' ≤ s' then lV x y α ^ (s' - t') * (1 - lQ x y α ^ (t' + 1))
                 else lU x y α ^ (t' - s') * (1 - lQ x y α ^ (s' + 1))) / (1 - lQ x y α) := by
            refine eq_div_of_mul_eq (one_sub_lQ_ne_zero x y α) ?_
            rw [← hQ_ps, ← PowerSeries.coe_mul]
            split_ifs with hts
            · have hE := congrArg (HahnSeries.ofPowerSeries ℤ K)
                (motzkinWalkGF_mul_one_sub_of_le hts x y α)
              rw [hE]
              simp [lV, lQ, HahnSeries.ofPowerSeries_C]; ring
            · have hts' : s' ≤ t' := by omega
              have hE := congrArg (HahnSeries.ofPowerSeries ℤ K)
                (motzkinWalkGF_mul_one_sub_of_ge hts' x y α)
              rw [hE]
              simp [lU, lQ, HahnSeries.ofPowerSeries_C]; ring
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, ↓reduceIte,
            Nat.add_sub_cancel, map_add, map_mul, map_pow, PowerSeries.coe_X,
            HahnSeries.ofPowerSeries_C]
          rw [hdiv_E]
          simp [lU, lV, lQ]; ring
    have hsplit_sum :
        (∑ s ∈ Finset.range (N + 1),
          lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
            (motzkinNoUmberZeroWalkGF s t x y α : K⸨X⸩)) =
        (∑ s ∈ Finset.range (N + 1),
          lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
            (lV x y α ^ s * (motzkinNoUmberZeroGF x y α : K⸨X⸩) * lU x y α ^ t)) +
        (∑ s ∈ Finset.range (N + 1),
          lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
            (if s = 0 ∨ t = 0 then 0 else
              (motzkinGF x y α : K⸨X⸩) *
                (if t - 1 ≤ s - 1 then lV x y α ^ (s - 1 - (t - 1)) * (1 - lQ x y α ^ t)
                 else lU x y α ^ (t - 1 - (s - 1)) * (1 - lQ x y α ^ s)) / (1 - lQ x y α))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hwalk s, mul_add]
    rw [hsplit_sum]
    have hM0_sum := sum_U0_V_M0_exact x y α t N
    cases t with
    | zero =>
      simp only [pow_zero, ↓reduceIte, mul_zero, add_zero, or_true, Finset.sum_const_zero,
        sub_self, zero_div]
      rw [show (∑ s ∈ Finset.range (N + 1),
          lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
            (lV x y α ^ s * (motzkinNoUmberZeroGF x y α : K⸨X⸩) * 1)) =
          (HahnSeries.C α * lU x y α ^ (0 + 2) /
            ((1 + HahnSeries.C y * lU x y α) * (1 + HahnSeries.C x * lU x y α))) *
            (1 - (lU0 x * lV x y α) ^ (N + 1)) from by simpa only [pow_zero] using hM0_sum]
      rw [mul_sub, mul_one, HahnSeries.coeff_add, HahnSeries.coeff_sub,
        rem_M0_coeff_eq_zero x y α (t := 0) (by omega), sub_zero, HahnSeries.coeff_add]
    | succ t' =>
      have hE_sum : (∑ s ∈ Finset.range (N + 1),
          lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
            if s = 0 ∨ t' + 1 = 0 then 0 else
              (motzkinGF x y α : K⸨X⸩) *
                (if t' + 1 - 1 ≤ s - 1 then
                  lV x y α ^ (s - 1 - (t' + 1 - 1)) * (1 - lQ x y α ^ (t' + 1))
                 else lU x y α ^ (t' + 1 - 1 - (s - 1)) * (1 - lQ x y α ^ s)) / (1 - lQ x y α)) =
          lV x y α * (lU x y α ^ (t' + 1) - lU0 x ^ (t' + 1)) /
            ((HahnSeries.C y + lV x y α) * (1 + HahnSeries.C y * lU x y α)) -
          (lU0 x * lV x y α) ^ (N - (t' + 1) + 1) *
            (lQ x y α * lU0 x ^ (t' + 1) * (1 - lQ x y α ^ (t' + 1)) /
              ((1 + HahnSeries.C y * lU x y α) * (1 - lQ x y α))) := by
        rw [Finset.sum_range_succ', ite_eq_left (Or.inl rfl), mul_zero, add_zero]
        have hIcc : ∑ i ∈ Finset.range N,
            lU0 x ^ (i + 1 + 1) * (HahnSeries.C α * single 1 1) *
              (if i + 1 = 0 ∨ t' + 1 = 0 then 0 else
                (motzkinGF x y α : K⸨X⸩) *
                  (if t' + 1 - 1 ≤ i + 1 - 1 then
                    lV x y α ^ (i + 1 - 1 - (t' + 1 - 1)) * (1 - lQ x y α ^ (t' + 1))
                   else lU x y α ^ (t' + 1 - 1 - (i + 1 - 1)) * (1 - lQ x y α ^ (i + 1))) /
                    (1 - lQ x y α)) =
            ∑ s ∈ Finset.Icc 1 N,
              lU0 x ^ (s + 1) * (HahnSeries.C α * single 1 1) *
                ((motzkinGF x y α : K⸨X⸩) *
                  (if t' + 1 - 1 ≤ s - 1 then
                    lV x y α ^ (s - 1 - (t' + 1 - 1)) * (1 - lQ x y α ^ (t' + 1))
                   else lU x y α ^ (t' + 1 - 1 - (s - 1)) * (1 - lQ x y α ^ s)) /
                    (1 - lQ x y α)) := by
          refine Finset.sum_bij (fun i _ ↦ i + 1)
            (fun i hi ↦ by simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega)
            (fun _ _ _ _ h ↦ by omega)
            (fun b hb ↦ by
              simp only [Finset.mem_Icc] at hb
              exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩)
            (fun i _ ↦ by
              have hne0 : ¬(i + 1 = 0 ∨ t' + 1 = 0) := by omega
              rw [ite_eq_right hne0])
        rw [hIcc]
        exact sum_U0_V_E_zero_exact hyα (Nat.succ_pos t') (by omega : t' + 1 ≤ N)
      rw [hM0_sum, hE_sum, mul_sub, mul_one, HahnSeries.coeff_add, HahnSeries.coeff_add,
        HahnSeries.coeff_sub, HahnSeries.coeff_sub,
        rem_M0_coeff_eq_zero x y α (t := t' + 1) (by omega),
        rem_E_zero_coeff_eq_zero x y α (t := t' + 1) (by omega)]
      simp only [sub_zero, HahnSeries.coeff_add, add_assoc]

/-- **Equation (6.1)**: specialization of Proposition 9 at `x = y = α = 1`. -/
theorem admissibleMotzkinGF_zero_spec_one {K : Type*} [Field K] (t : ℕ) :
    (admissibleMotzkinGF 0 t (1 : K) 1 1 : K⸨X⸩) =
      (single 1 1 / (1 - single 1 1)) ^ t +
        (single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t + 2) /
          (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 +
        single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) *
          ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ t -
            (single 1 1 / (1 - single 1 1)) ^ t) /
          (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 := by
  have h := admissibleMotzkinGF_zero_eq (K := K) (x := 1) (y := 1) (α := 1) (Or.inl one_ne_zero) t
  simpa only [HahnSeries.C_one, one_mul, pow_two] using h

end Papers.arxiv_2501_09208
