module

public import Papers.arxiv_2510_22259.SemiprimitiveWeights

import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Conghui Xie, Cunsheng Ding,
   "Infinitely many families of distance-optimal binary linear codes with respect to the sphere
   packing bound", arXiv:2510.22259 (v1), https://arxiv.org/abs/2510.22259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22259/README.md.
-/

/-!
# Type 1 Dual Weight Enumerator (`n = (2^{2s} + 1)(2^s - 1)`)

This module computes the exact Hamming weight distribution of the irreducible cyclic code
`(C_{(2, n, 3, 1)})^⊥` for `n = (2^{2s} + 1)(2^s - 1)` (`s ≥ 1`), proving unconditionally under
standard Lean axioms that its nonzero weights are `2^{3s - 1} - 2^{2s - 1}` (multiplicity
`2^{4s} - 1 - n`) and `2^{3s - 1}` (multiplicity `n`).

Main result: `weightDistribution_bchCode_typeOne_dual`.
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2510_22259

section TypeOneDualWeights

private lemma coprime_two_pow_two_mul_add_one_sub_one {s : ℕ} (hs : 1 ≤ s) :
    Nat.Coprime (2 ^ (2 * s) + 1) (2 ^ s - 1) := by
  refine Nat.coprime_of_dvd fun p hp hd1 hd2 ↦ ?_
  have hd_sub : p ∣ 2 ^ (2 * s) - 1 := by
    have h := two_pow_sub_one_dvd_pow_mul (a := s) (k := 2)
    rw [show s * 2 = 2 * s by ring] at h
    exact hd2.trans h
  have h1le : 1 ≤ 2 ^ (2 * s) := Nat.one_le_pow _ 2 (by decide)
  have hd2_add : p ∣ (2 ^ (2 * s) + 1) - (2 ^ (2 * s) - 1) := Nat.dvd_sub hd1 hd_sub
  have heq : (2 ^ (2 * s) + 1) - (2 ^ (2 * s) - 1) = 2 := by omega
  rw [heq] at hd2_add
  have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hd2_add |>.resolve_left hp.ne_one
  subst hp2
  have hodd : Odd (2 ^ (2 * s) + 1) := by
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (show 2 * s ≠ 0 by omega)
    exact ⟨k, by omega⟩
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd1)

private lemma pow_two_s_add_one_dvd_four_s_sub_one (s : ℕ) :
    2 ^ (2 * s) + 1 ∣ 2 ^ (4 * s) - 1 := by
  have h1 : 2 ^ (4 * s) - 1 = (2 ^ (2 * s) - 1) * (2 ^ (2 * s) + 1) := by
    zify [Nat.one_le_pow (2 * s) 2 (by decide), Nat.one_le_pow (4 * s) 2 (by decide)]
    have hp4 : (2 : ℤ) ^ (4 * s) = ((2 : ℤ) ^ (2 * s)) ^ 2 := by
      rw [← pow_mul, show 2 * s * 2 = 4 * s by ring]
    rw [hp4]
    ring
  rw [h1]
  exact dvd_mul_left _ _

private lemma pow_s_sub_one_dvd_four_s_sub_one (s : ℕ) :
    2 ^ s - 1 ∣ 2 ^ (4 * s) - 1 := by
  rw [show 4 * s = s * 4 by ring]
  exact two_pow_sub_one_dvd_pow_mul (a := s) (k := 4)

private lemma units_pow_sub_one_eq_self {K : Type*} [Field K] {k : ℕ}
    {w : Kˣ} (hw : w ^ (2 ^ k - 1) = 1) : (w : K) ^ (2 ^ k) = (w : K) := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  rw [← Nat.sub_add_cancel hpow, pow_succ', ← Units.val_pow_eq_pow_val, hw, Units.val_one, mul_one]

private lemma units_pow_add_one_eq_inv {K : Type*} [Field K] {k : ℕ}
    {ζ : Kˣ} (hζ : ζ ^ (2 ^ k + 1) = 1) : (ζ : K) ^ (2 ^ k) = ((ζ⁻¹ : Kˣ) : K) := by
  apply mul_left_cancel₀ ζ.ne_zero
  rw [mul_comm, ← pow_succ, ← Units.val_pow_eq_pow_val, hζ, Units.val_one,
    ← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma units_sq_inj {K : Type*} [Field K] [CharP K 2] :
    Function.Injective (fun w : Kˣ ↦ w ^ 2) := by
  intro w₁ w₂ h
  apply Units.ext
  have hK : (w₁ : K) ^ 2 = (w₂ : K) ^ 2 := congrArg Units.val h
  have hsq : ((w₁ : K) + (w₂ : K)) ^ 2 = 0 := by
    rw [add_pow_char (p := 2), hK, CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma typeOne_zw_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {s : ℕ} (hs : 1 ≤ s) (hcard : Fintype.card K = 2 ^ (4 * s))
    (a w : Kˣ) (hw : w ^ (2 ^ s - 1) = 1) :
    (Finset.univ.filter fun ζ : Kˣ ↦
      ζ ^ (2 ^ (2 * s) + 1) = 1 ∧
      (a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K) = (w : K)).card =
      if (frobTracePoly K (2 * s)).eval ((a : K) ^ (2 ^ (2 * s) + 1) / (w : K) ^ 2) = 1
        then 2 else 0 := by
  have : CharP K 2 := charP_two_of_algebra
  set q2 := 2 ^ (2 * s) + 1
  set Na : K := (a : K) ^ q2
  set μ : K := Na / (w : K) ^ 2
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hpow4s : ∀ x : K, x ^ (2 ^ (4 * s)) = x := fun x ↦ by
    simpa [hcard] using FiniteField.pow_card x
  have hw_s : (w : K) ^ (2 ^ s) = (w : K) := units_pow_sub_one_eq_self hw
  have hw_2s : (w : K) ^ (2 ^ (2 * s)) = (w : K) := by
    rw [show 2 * s = s + s by ring, pow_add, pow_mul, hw_s, hw_s]
  have hw_q2 : (w : K) ^ q2 = (w : K) ^ 2 := by dsimp only [q2]; rw [pow_succ, hw_2s, sq]
  have hNa_ne : Na ≠ 0 := pow_ne_zero _ a.ne_zero
  have hNa_frob : Na ^ (2 ^ (2 * s)) = Na := by
    dsimp only [Na, q2]
    rw [← pow_mul, mul_comm (2 ^ (2 * s) + 1) (2 ^ (2 * s)), pow_mul]
    have h1 : ((a : K) ^ (2 ^ (2 * s))) ^ (2 ^ (2 * s)) = (a : K) := by
      rw [← pow_mul, ← pow_add, show 2 * s + 2 * s = 4 * s by ring, hpow4s]
    rw [pow_succ', h1, ← pow_succ]
  have hμ_ne : μ ≠ 0 := div_ne_zero hNa_ne (pow_ne_zero 2 w.ne_zero)
  have hμ_2s : μ ^ (2 ^ (2 * s)) = μ := by
    dsimp only [μ]
    rw [div_pow, hNa_frob, ← pow_mul, mul_comm 2 (2 ^ (2 * s)), pow_mul, hw_2s]
  have hμ_4s : (frobTracePoly K (4 * s)).eval μ = 0 := by
    rw [show 4 * s = 2 * (2 * s) by ring, frobTracePoly_two_mul, hμ_2s,
      CharTwo.add_self_eq_zero, eval_frobTracePoly_zero]
  have hT_sq := eval_frobTracePoly (2 * s) μ
  rw [hμ_2s, sub_self] at hT_sq
  have hT_cases : (frobTracePoly K (2 * s)).eval μ = 0 ∨
      (frobTracePoly K (2 * s)).eval μ = 1 := by
    have hm : (frobTracePoly K (2 * s)).eval μ * ((frobTracePoly K (2 * s)).eval μ + 1) = 0 := by
      linear_combination hT_sq
    rcases mul_eq_zero.mp hm with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linear_combination h1 - h2)
  have hx_char : ∀ ζ : Kˣ,
      ((a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K) = (w : K) ↔
        ((a : K) * (ζ : K) / (w : K)) ^ 2 + ((a : K) * (ζ : K) / (w : K)) = μ) := by
    intro ζ
    have haz : (a : K) * (ζ : K) *
        ((a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K)) =
        ((a : K) * (ζ : K)) ^ 2 + Na := by
      have hinv : (ζ : K) * ((ζ⁻¹ : Kˣ) : K) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc
        (a : K) * (ζ : K) * ((a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K))
            = ((a : K) * (ζ : K)) ^ 2 +
                ((a : K) * (a : K) ^ (2 ^ (2 * s))) * ((ζ : K) * ((ζ⁻¹ : Kˣ) : K)) := by ring
        _ = ((a : K) * (ζ : K)) ^ 2 + Na := by
              rw [hinv, mul_one, ← pow_succ']
    have hw2_ne : (w : K) ^ 2 ≠ 0 := pow_ne_zero 2 w.ne_zero
    have hdiv : (a : K) * (ζ : K) *
        ((a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K)) / (w : K) ^ 2 =
        ((a : K) * (ζ : K) / (w : K)) ^ 2 + μ := by
      rw [haz, add_div, div_pow]
    have hsimp : (a : K) * (ζ : K) * (w : K) / (w : K) ^ 2 = (a : K) * (ζ : K) / (w : K) := by
      field_simp [w.ne_zero]
    constructor
    · intro hτ
      have h1 : (a : K) * (ζ : K) / (w : K) = ((a : K) * (ζ : K) / (w : K)) ^ 2 + μ := by
        have h1' := hdiv
        rw [hτ, hsimp] at h1'
        exact h1'
      conv_lhs => rhs; rw [h1]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · intro hx
      have h1 : (a : K) * (ζ : K) *
          ((a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K)) / (w : K) ^ 2 =
          (a : K) * (ζ : K) * (w : K) / (w : K) ^ 2 := by
        rw [hdiv, hsimp, ← hx, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      have hmul_w := congrArg (· * (w : K) ^ 2) h1
      rw [div_mul_cancel₀ _ hw2_ne, div_mul_cancel₀ _ hw2_ne] at hmul_w
      exact mul_left_cancel₀ (mul_ne_zero a.ne_zero ζ.ne_zero) hmul_w
  rcases hT_cases with hT0 | hT1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hT0.symm.trans h) zero_ne_one]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun ζ hζ ↦ ?_)
    have hmem := Finset.mem_filter.mp hζ
    have hζq : (ζ : K) ^ q2 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hmem.2.1
    set x := (a : K) * (ζ : K) / (w : K)
    have hx_sq : x ^ 2 + x = μ := (hx_char ζ).mp hmem.2.2
    have hx_tel := frobTracePoly_telescope_sq (2 * s) x
    rw [hx_sq, hT0] at hx_tel
    have hx_2s : x ^ (2 ^ (2 * s)) = x := CharTwo.add_eq_zero.mp hx_tel.symm
    have hx_q2 : x ^ q2 = x ^ 2 := by dsimp only [q2]; rw [pow_succ, hx_2s, sq]
    have hx_q2_μ : x ^ q2 = μ := by
      dsimp only [x, μ, Na]; rw [div_pow, mul_pow, hζq, mul_one, hw_q2]
    have hx2_eq : x ^ 2 = x ^ 2 + x := calc
      x ^ 2 = x ^ q2 := hx_q2.symm
      _ = μ := hx_q2_μ
      _ = x ^ 2 + x := hx_sq.symm
    have hx0 : x = 0 :=
      (add_left_cancel (by rw [add_zero]; exact hx2_eq : x ^ 2 + 0 = x ^ 2 + x)).symm
    exact absurd hx0 (div_ne_zero (mul_ne_zero a.ne_zero ζ.ne_zero) w.ne_zero)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hT1 h]
    obtain ⟨x₀, hx₀⟩ := exists_sq_add_self_eq hs hcard hμ_4s
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ hμ_ne (by rw [h] at hx₀; simpa using hx₀.symm)
    have hx₁_sq : (x₀ + 1) ^ 2 + (x₀ + 1) = μ := by
      rw [add_pow_char (p := 2), one_pow]; linear_combination hx₀ + h2
    have hx₁_ne : x₀ + 1 ≠ 0 := fun h ↦ hμ_ne (by rw [h] at hx₁_sq; simpa using hx₁_sq.symm)
    have hfrob_step : ∀ y : K, y ^ 2 + y = μ → y ^ (2 ^ (2 * s)) = y + 1 := fun y hy ↦ by
      have htel := frobTracePoly_telescope_sq (2 * s) y
      rw [hy, hT1] at htel
      calc
        y ^ (2 ^ (2 * s)) = (y ^ (2 ^ (2 * s)) + y) + y := by
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = 1 + y := by rw [← htel]
        _ = y + 1 := add_comm 1 y
    have hx₀_q2 : x₀ ^ q2 = μ := by
      calc
        x₀ ^ q2 = x₀ * x₀ ^ (2 ^ (2 * s)) := by dsimp only [q2]; rw [pow_succ']
        _ = x₀ * (x₀ + 1) := by rw [hfrob_step x₀ hx₀]
        _ = x₀ ^ 2 + x₀ := by ring
        _ = μ := hx₀
    have hx₁_q2 : (x₀ + 1) ^ q2 = μ := by
      calc
        (x₀ + 1) ^ q2 = (x₀ + 1) * (x₀ + 1) ^ (2 ^ (2 * s)) := by dsimp only [q2]; rw [pow_succ']
        _ = (x₀ + 1) * ((x₀ + 1) + 1) := by rw [hfrob_step (x₀ + 1) hx₁_sq]
        _ = (x₀ + 1) ^ 2 + (x₀ + 1) := by ring
        _ = μ := hx₁_sq
    let ζ₁ : Kˣ := Units.mk0 ((w : K) * x₀ / (a : K))
      (div_ne_zero (mul_ne_zero w.ne_zero hx₀_ne) a.ne_zero)
    let ζ₂ : Kˣ := Units.mk0 ((w : K) * (x₀ + 1) / (a : K))
      (div_ne_zero (mul_ne_zero w.ne_zero hx₁_ne) a.ne_zero)
    have hζ₁_mem : ζ₁ ∈ Finset.univ.filter fun ζ : Kˣ ↦ ζ ^ q2 = 1 ∧
        (a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K) = (w : K) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ext ?_, (hx_char ζ₁).mpr ?_⟩
      · simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ζ₁]
        rw [div_pow, mul_pow, hw_q2, hx₀_q2]
        change (w : K) ^ 2 * μ / Na = 1
        dsimp only [μ]; field_simp [w.ne_zero, hNa_ne]
      · have heq : (a : K) * (ζ₁ : K) / (w : K) = x₀ := by
          simp only [ζ₁, Units.val_mk0]; field_simp [a.ne_zero, w.ne_zero]
        rwa [heq]
    have hζ₂_mem : ζ₂ ∈ Finset.univ.filter fun ζ : Kˣ ↦ ζ ^ q2 = 1 ∧
        (a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K) = (w : K) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ext ?_, (hx_char ζ₂).mpr ?_⟩
      · simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ζ₂]
        rw [div_pow, mul_pow, hw_q2, hx₁_q2]
        change (w : K) ^ 2 * μ / Na = 1
        dsimp only [μ]; field_simp [w.ne_zero, hNa_ne]
      · have heq : (a : K) * (ζ₂ : K) / (w : K) = x₀ + 1 := by
          simp only [ζ₂, Units.val_mk0]; field_simp [a.ne_zero, w.ne_zero]
        rwa [heq]
    have hne12 : ζ₁ ≠ ζ₂ := fun heq ↦ by
      have hval := congrArg (fun u : Kˣ ↦ (a : K) * (u : K) / (w : K)) heq
      have hv1 : (a : K) * (ζ₁ : K) / (w : K) = x₀ := by
        simp only [ζ₁, Units.val_mk0]; field_simp [a.ne_zero, w.ne_zero]
      have hv2 : (a : K) * (ζ₂ : K) / (w : K) = x₀ + 1 := by
        simp only [ζ₂, Units.val_mk0]; field_simp [a.ne_zero, w.ne_zero]
      rw [hv1, hv2] at hval
      exact one_ne_zero (by linear_combination -hval : (1 : K) = 0)
    have hset : (Finset.univ.filter fun ζ : Kˣ ↦ ζ ^ q2 = 1 ∧
        (a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K) = (w : K)) =
        {ζ₁, ζ₂} := by
      ext ζ
      refine ⟨fun hζ ↦ ?_, fun hζ ↦ ?_⟩
      · have hx := (hx_char ζ).mp (Finset.mem_filter.mp hζ).2.2
        set x := (a : K) * (ζ : K) / (w : K)
        have hfac : (x + x₀) * (x + x₀ + 1) = 0 := by
          linear_combination hx - hx₀ + (x * x₀ + x₀ * x₀ + x₀) * h2
        rcases mul_eq_zero.mp hfac with hc0 | hc1
        · have hx_eq : x = x₀ := by linear_combination hc0 - x₀ * h2
          have hζ_eq : ζ = ζ₁ := Units.ext (by
            have hfin : (ζ : K) = (w : K) * x₀ / (a : K) := by
              dsimp only [x] at hx_eq; rw [← hx_eq]; field_simp [a.ne_zero, w.ne_zero]
            simpa [ζ₁, Units.val_mk0] using hfin)
          rw [hζ_eq]; exact Finset.mem_insert_self ζ₁ _
        · have hx_eq : x = x₀ + 1 := by linear_combination hc1 - (x₀ + 1) * h2
          have hζ_eq : ζ = ζ₂ := Units.ext (by
            have hfin : (ζ : K) = (w : K) * (x₀ + 1) / (a : K) := by
              dsimp only [x] at hx_eq; rw [← hx_eq]; field_simp [a.ne_zero, w.ne_zero]
            simpa [ζ₂, Units.val_mk0] using hfin)
          rw [hζ_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
      · rcases Finset.mem_insert.mp hζ with rfl | hζ'
        · exact hζ₁_mem
        · rw [Finset.mem_singleton.mp hζ']; exact hζ₂_mem
    rw [hset, Finset.card_pair hne12]

private lemma typeOne_card_zero_fibers {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {s : ℕ} (hs : 1 ≤ s) (hcard : Fintype.card K = 2 ^ (4 * s)) (a : Kˣ) :
    (Finset.univ.filter fun ζ : Kˣ ↦
      ζ ^ (2 ^ (2 * s) + 1) = 1 ∧
      ((a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K)) +
        ((a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K)) ^ (2 ^ s) = 0).card =
      if a ^ ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) = 1 then 1 else 2 ^ s + 1 := by
  have : CharP K 2 := charP_two_of_algebra
  set q2 := 2 ^ (2 * s) + 1
  set q1 := 2 ^ s - 1
  let U1 : Finset Kˣ := Finset.univ.filter fun ζ : Kˣ ↦ ζ ^ q2 = 1
  let FsU : Finset Kˣ := Finset.univ.filter fun w : Kˣ ↦ w ^ q1 = 1
  let τ : Kˣ → K := fun ζ ↦ (a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K)
  have hpow4s : ∀ x : K, x ^ (2 ^ (4 * s)) = x := fun x ↦ by
    simpa [hcard] using FiniteField.pow_card x
  have hcardU : Fintype.card Kˣ = 2 ^ (4 * s) - 1 := by rw [Fintype.card_units, hcard]
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  let Z0 : Finset Kˣ := U1.filter fun ζ ↦ τ ζ = 0
  let Zw : Kˣ → Finset Kˣ := fun w ↦ U1.filter fun ζ ↦ τ ζ = (w : K)
  have hZ0_card : Z0.card = 1 := by
    have huniq : ∀ ζ₁ ∈ Z0, ∀ ζ₂ ∈ Z0, ζ₁ = ζ₂ := fun ζ₁ h1 ζ₂ h2' ↦ by
      have hz1 : τ ζ₁ = 0 := (Finset.mem_filter.mp h1).2
      have hz2 : τ ζ₂ = 0 := (Finset.mem_filter.mp h2').2
      have hsq : ∀ ζ : Kˣ, τ ζ = 0 → (ζ : K) ^ 2 = (a : K) ^ (2 ^ (2 * s)) / (a : K) := by
        intro ζ hz
        have hmul : (a : K) * (ζ : K) ^ 2 + (a : K) ^ (2 ^ (2 * s)) = 0 := by
          calc
            (a : K) * (ζ : K) ^ 2 + (a : K) ^ (2 ^ (2 * s))
                = (a : K) * (ζ : K) * (ζ : K) +
                    (a : K) ^ (2 ^ (2 * s)) * (((ζ⁻¹ * ζ : Kˣ) : K)) := by
                  rw [inv_mul_cancel, Units.val_one, mul_one]; ring
            _ = τ ζ * (ζ : K) := by
                  dsimp only [τ]; rw [add_mul, Units.val_mul]; ring
            _ = 0 := by rw [hz, zero_mul]
        exact eq_div_of_mul_eq a.ne_zero (by rw [mul_comm]; exact CharTwo.add_eq_zero.mp hmul)
      exact units_sq_inj (Units.ext ((hsq ζ₁ hz1).trans (hsq ζ₂ hz2).symm))
    let b : Kˣ := a ^ (2 ^ (2 * s) - 1)
    have hb_q2 : b ^ q2 = 1 := by
      dsimp only [b, q2]
      rw [← pow_mul]
      have hmul : (2 ^ (2 * s) - 1) * (2 ^ (2 * s) + 1) = 2 ^ (4 * s) - 1 := by
        zify [Nat.one_le_pow (2 * s) 2 (by decide), Nat.one_le_pow (4 * s) 2 (by decide)]
        have hp4 : (2 : ℤ) ^ (4 * s) = ((2 : ℤ) ^ (2 * s)) ^ 2 := by
          rw [← pow_mul, show 2 * s * 2 = 4 * s by ring]
        rw [hp4]
        ring
      rw [hmul, ← hcardU]; exact pow_card_eq_one
    let ζ₀ : Kˣ := b ^ (2 ^ (2 * s - 1) + 1)
    have hζ₀_U1 : ζ₀ ∈ U1 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [ζ₀]; rw [← pow_mul, mul_comm, pow_mul, hb_q2, one_pow]
    have hζ₀_sq : ζ₀ ^ 2 = b := by
      dsimp only [ζ₀]; rw [← pow_mul]
      have hexp : (2 ^ (2 * s - 1) + 1) * 2 = q2 + 1 := by
        have hpow : 2 ^ (2 * s) = 2 ^ (2 * s - 1) * 2 := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ 2 * s by omega), pow_add, pow_one]
        dsimp only [q2]; omega
      rw [hexp, pow_succ, hb_q2, one_mul]
    have hζ₀_mem : ζ₀ ∈ Z0 := by
      refine Finset.mem_filter.mpr ⟨hζ₀_U1, ?_⟩
      have hsq_K : ((ζ₀ : K) ^ 2) = (a : K) ^ (2 ^ (2 * s) - 1) := by
        simpa [b] using congrArg Units.val hζ₀_sq
      have hmul0 : (a : K) * (ζ₀ : K) ^ 2 + (a : K) ^ (2 ^ (2 * s)) = 0 := by
        rw [hsq_K, mul_comm, ← pow_succ,
          Nat.sub_add_cancel (Nat.one_le_pow (2 * s) 2 (by decide)), CharTwo.add_self_eq_zero]
      apply mul_right_cancel₀ ζ₀.ne_zero
      calc
        τ ζ₀ * (ζ₀ : K)
            = (a : K) * (ζ₀ : K) ^ 2 +
                (a : K) ^ (2 ^ (2 * s)) * (((ζ₀⁻¹ * ζ₀ : Kˣ) : K)) := by
              dsimp only [τ]; rw [add_mul, Units.val_mul]; ring
        _ = (a : K) * (ζ₀ : K) ^ 2 + (a : K) ^ (2 ^ (2 * s)) := by simp
        _ = 0 := hmul0
        _ = 0 * (ζ₀ : K) := (zero_mul _).symm
    exact Finset.card_eq_one.mpr ⟨ζ₀, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hζ₀_mem, fun ζ hζ ↦ huniq ζ hζ ζ₀ hζ₀_mem⟩⟩
  let Na : K := (a : K) ^ q2
  have hNa_ne : Na ≠ 0 := pow_ne_zero _ a.ne_zero
  have hNa_frob : Na ^ (2 ^ (2 * s)) = Na := by
    dsimp only [Na, q2]
    rw [← pow_mul, mul_comm (2 ^ (2 * s) + 1) (2 ^ (2 * s)), pow_mul]
    have h1 : ((a : K) ^ (2 ^ (2 * s))) ^ (2 ^ (2 * s)) = (a : K) := by
      rw [← pow_mul, ← pow_add, show 2 * s + 2 * s = 4 * s by ring, hpow4s]
    rw [pow_succ', h1, ← pow_succ]
  have hZw_card : ∀ w ∈ FsU,
      (Zw w).card = if (frobTracePoly K (2 * s)).eval (Na / (w : K) ^ 2) = 1 then 2 else 0 := by
    intro w hw
    have heq : Zw w = Finset.univ.filter fun ζ : Kˣ ↦ ζ ^ q2 = 1 ∧ τ ζ = (w : K) := by
      ext ζ; simp [Zw, U1]
    rw [heq]
    exact typeOne_zw_card hs hcard a w (Finset.mem_filter.mp hw).2
  have hpart :
      (Finset.univ.filter fun ζ : Kˣ ↦
        ζ ^ q2 = 1 ∧ τ ζ + (τ ζ) ^ (2 ^ s) = 0) = Z0 ∪ FsU.biUnion Zw := by
    ext ζ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion,
      Z0, Zw, U1, FsU]
    constructor
    · rintro ⟨hζ, hc0⟩
      by_cases hτ0 : τ ζ = 0
      · exact Or.inl ⟨hζ, hτ0⟩
      · refine Or.inr ⟨Units.mk0 (τ ζ) hτ0, Units.ext ?_, hζ, rfl⟩
        simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        apply mul_left_cancel₀ hτ0
        have hf : (τ ζ) ^ (2 ^ s) = τ ζ := by linear_combination -hc0 + (τ ζ) ^ (2 ^ s) * h2
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow s 2 (by decide)), hf, mul_one]
    · rintro (⟨hζ, hτ0⟩ | ⟨w, hw, hζ, hτw⟩)
      · exact ⟨hζ, by simp [hτ0]⟩
      · refine ⟨hζ, ?_⟩
        rw [hτw, units_pow_sub_one_eq_self hw, CharTwo.add_self_eq_zero]
  have hdisj_Z0 : Disjoint Z0 (FsU.biUnion Zw) := by
    rw [Finset.disjoint_left]
    intro ζ h1 h2'
    rcases Finset.mem_biUnion.mp h2' with ⟨w, _, hζw⟩
    exact w.ne_zero ((Finset.mem_filter.mp hζw).2.symm.trans (Finset.mem_filter.mp h1).2)
  have hdisj_Zw : (FsU : Set Kˣ).PairwiseDisjoint Zw := fun w₁ _ w₂ _ hne ↦ by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ζ h1 h2'
    exact hne (Units.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2').2))
  have hsum_Zw : (FsU.biUnion Zw).card =
      2 * (FsU.filter fun w : Kˣ ↦ (frobTracePoly K (2 * s)).eval (Na / (w : K) ^ 2) = 1).card := by
    rw [Finset.card_biUnion hdisj_Zw, Finset.sum_congr rfl hZw_card, Finset.sum_ite,
      Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
  have hT2s_eval : ∀ w ∈ FsU,
      (frobTracePoly K (2 * s)).eval (Na / (w : K) ^ 2) =
        (frobTracePoly K s).eval ((Na + Na ^ (2 ^ s)) / (w : K) ^ 2) := fun w hw ↦ by
    have hw_s : (w : K) ^ (2 ^ s) = (w : K) :=
      units_pow_sub_one_eq_self (Finset.mem_filter.mp hw).2
    have hw_sq : ((w : K) ^ 2) ^ (2 ^ s) = (w : K) ^ 2 := by
      rw [← pow_mul, mul_comm 2 (2 ^ s), pow_mul, hw_s]
    rw [frobTracePoly_two_mul, div_pow, hw_sq, ← add_div]
  have hsum_val : (FsU.filter fun w : Kˣ ↦
      (frobTracePoly K (2 * s)).eval (Na / (w : K) ^ 2) = 1).card =
      if a ^ (q2 * q1) = 1 then 0 else 2 ^ (s - 1) := by
    have heq_f : FsU.filter (fun w : Kˣ ↦
        (frobTracePoly K (2 * s)).eval (Na / (w : K) ^ 2) = 1) =
        FsU.filter (fun w : Kˣ ↦
          (frobTracePoly K s).eval ((Na + Na ^ (2 ^ s)) / (w : K) ^ 2) = 1) := by
      ext w
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hw, h⟩ ↦ ⟨hw, hT2s_eval w hw ▸ h⟩,
        fun ⟨hw, h⟩ ↦ ⟨hw, (hT2s_eval w hw).symm ▸ h⟩⟩
    rw [heq_f]
    by_cases ha_n : a ^ (q2 * q1) = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha_n h]
      have hNa_q1 : Na ^ q1 = 1 := by
        dsimp only [Na]; rw [← pow_mul]; exact congrArg Units.val ha_n
      have hNa_s : Na ^ (2 ^ s) = Na := by
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
        rw [← Nat.sub_add_cancel h1, pow_succ', hNa_q1, mul_one]
      rw [hNa_s, CharTwo.add_self_eq_zero]
      simp only [zero_div, eval_frobTracePoly_zero, zero_ne_one, Finset.filter_false,
        Finset.card_empty]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha_n]
      let c0 : K := Na + Na ^ (2 ^ s)
      have hc0_ne : c0 ≠ 0 := by
        intro hc0
        have hNa_s : Na ^ (2 ^ s) = Na := by linear_combination -hc0 + Na ^ (2 ^ s) * h2
        have hNa_q1 : Na ^ q1 = 1 := by
          apply mul_left_cancel₀ hNa_ne
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow s 2 (by decide)), hNa_s,
            mul_one]
        apply ha_n; apply Units.ext
        rw [Units.val_pow_eq_pow_val, pow_mul, Units.val_one]
        exact hNa_q1
      have hNa_2s_s : (Na ^ (2 ^ s)) ^ (2 ^ s) = Na := by
        rw [← pow_mul, ← pow_add, show s + s = 2 * s by ring, hNa_frob]
      have hc0_s : c0 ^ (2 ^ s) = c0 := by
        dsimp only [c0]; rw [add_pow_char_pow, hNa_2s_s, add_comm]
      let cu : Kˣ := Units.mk0 c0 hc0_ne
      have hcu_FsU : cu ∈ FsU := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ext ?_⟩
        simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, cu]
        apply mul_left_cancel₀ hc0_ne
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow s 2 (by decide)), hc0_s,
          mul_one]
      let φ : Kˣ → Kˣ := fun w ↦ cu * (w ^ 2)⁻¹
      have hφ_inj : Set.InjOn φ (FsU : Set Kˣ) := fun w₁ _ w₂ _ h ↦
        units_sq_inj (inv_inj.mp (mul_left_cancel h))
      have hφ_maps : ∀ w ∈ FsU, φ w ∈ FsU := fun w hw ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [φ]
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm 2 q1, pow_mul,
          (Finset.mem_filter.mp hcu_FsU).2, (Finset.mem_filter.mp hw).2]
        simp
      have hφ_img : FsU.image φ = FsU := Finset.eq_of_subset_of_card_le
        (fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩; exact hφ_maps w hw)
        (by rw [Finset.card_image_of_injOn hφ_inj])
      have hcard_bij :
          (FsU.filter fun w : Kˣ ↦ (frobTracePoly K s).eval (c0 / (w : K) ^ 2) = 1).card =
          (FsU.filter fun w' : Kˣ ↦ (frobTracePoly K s).eval (w' : K) = 1).card := by
        refine Finset.card_bij (fun w _ ↦ φ w) (fun w hw ↦ ?_)
          (fun w₁ hw₁ w₂ hw₂ h ↦ hφ_inj (Finset.mem_filter.mp hw₁).1
            (Finset.mem_filter.mp hw₂).1 h) (fun w' hw' ↦ ?_)
        · have hw' := Finset.mem_filter.mp hw
          refine Finset.mem_filter.mpr ⟨hφ_maps w hw'.1, ?_⟩
          have hval : (φ w : K) = c0 / (w : K) ^ 2 := by
            simp only [φ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
              Units.val_mk0, div_eq_mul_inv, cu]
          rw [hval]; exact hw'.2
        · have hw'' := Finset.mem_filter.mp hw'
          have himg : w' ∈ FsU.image φ := hφ_img.symm ▸ hw''.1
          rcases Finset.mem_image.mp himg with ⟨w, hwFsU, rfl⟩
          refine ⟨w, Finset.mem_filter.mpr ⟨hwFsU, ?_⟩, rfl⟩
          have hval : (φ w : K) = c0 / (w : K) ^ 2 := by
            simp only [φ, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
              Units.val_mk0, div_eq_mul_inv, cu]
          rw [← hval]; exact hw''.2
      have heq_f' :
          FsU.filter (fun w' : Kˣ ↦ (frobTracePoly K s).eval (w' : K) = 1) =
          Finset.univ.filter fun w : Kˣ ↦
            w ^ (2 ^ s - 1) = 1 ∧ (frobTracePoly K s).eval (w : K) = 1 := by
        ext w; simp [FsU, q1]
      rw [hcard_bij, heq_f']
      exact card_filter_frobTracePoly_eq_one_units hs (hcard ▸ pow_s_sub_one_dvd_four_s_sub_one s)
  rw [hpart, Finset.card_union_of_disjoint hdisj_Z0, hZ0_card, hsum_Zw, hsum_val]
  split_ifs
  · rfl
  · have h2s : 2 * 2 ^ (s - 1) = 2 ^ s := by
      conv_rhs => rw [← Nat.sub_add_cancel hs, pow_add, pow_one, mul_comm]
    omega

private lemma typeOne_card_unit_solutions {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {s : ℕ} (hs : 1 ≤ s) (hcard : Fintype.card K = 2 ^ (4 * s)) (a : Kˣ) :
    (Finset.univ.filter fun u : Kˣ ↦
      u ^ ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) = 1 ∧
      (frobTracePoly K (4 * s)).eval ((a : K) * (u : K)) = 1).card =
      if a ^ ((2 ^ (2 * s) + 1) * (2 ^ s - 1)) = 1 then 2 ^ (3 * s - 1)
      else 2 ^ (3 * s - 1) - 2 ^ (2 * s - 1) := by
  have : CharP K 2 := charP_two_of_algebra
  set q2 := 2 ^ (2 * s) + 1
  set q1 := 2 ^ s - 1
  set n := q2 * q1
  let H : Finset Kˣ := Finset.univ.filter fun u : Kˣ ↦ u ^ n = 1
  let U1 : Finset Kˣ := Finset.univ.filter fun ζ : Kˣ ↦ ζ ^ q2 = 1
  let FsU : Finset Kˣ := Finset.univ.filter fun w : Kˣ ↦ w ^ q1 = 1
  have hU1_card : U1.card = q2 :=
    card_ker_pow_units (hcard ▸ pow_two_s_add_one_dvd_four_s_sub_one s)
  have hFsU_card : FsU.card = q1 :=
    card_ker_pow_units (hcard ▸ pow_s_sub_one_dvd_four_s_sub_one s)
  have hH_card : H.card = n :=
    card_ker_pow_units (hcard ▸ typeOne_n_dvd (s := s))
  have hprod_bij : ∀ f : Kˣ → ℕ,
      ∑ u ∈ H, f u = ∑ ζ ∈ U1, ∑ w ∈ FsU, f (ζ * w) := by
    intro f
    have hinj : Set.InjOn (fun p : Kˣ × Kˣ ↦ p.1 * p.2) (U1 ×ˢ FsU : Finset (Kˣ × Kˣ)) := by
      rintro ⟨ζ₁, w₁⟩ h1 ⟨ζ₂, w₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product, U1, FsU, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      dsimp only at heq
      set z : Kˣ := ζ₁ * ζ₂⁻¹
      have hz_eq : z = w₂ * w₁⁻¹ := by
        have hmul : z * w₁ = w₂ := by
          calc
            ζ₁ * ζ₂⁻¹ * w₁ = ζ₁ * w₁ * ζ₂⁻¹ := mul_right_comm ζ₁ ζ₂⁻¹ w₁
            _ = ζ₂ * w₂ * ζ₂⁻¹ := by rw [heq]
            _ = w₂ := by rw [mul_comm ζ₂ w₂, mul_assoc, mul_inv_cancel, mul_one]
        exact eq_mul_inv_of_mul_eq hmul
      have hz2 : z ^ q2 = 1 := by simp [z, mul_pow, h1.1, h2.1]
      have hz1 : z ^ q1 = 1 := by simp [hz_eq, mul_pow, h1.2, h2.2]
      have hord_eq1 : orderOf z = 1 :=
        Nat.dvd_one.mp ((coprime_two_pow_two_mul_add_one_sub_one hs).gcd_eq_one ▸
          Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz2) (orderOf_dvd_of_pow_eq_one hz1))
      have hz1_eq : z = 1 := orderOf_eq_one_iff.mp hord_eq1
      exact Prod.ext (mul_inv_eq_one.mp hz1_eq)
        (mul_inv_eq_one.mp (hz_eq.symm.trans hz1_eq)).symm
    have himg_sub : (U1 ×ˢ FsU).image (fun p : Kˣ × Kˣ ↦ p.1 * p.2) ⊆ H := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨ζ, w⟩, hp, rfl⟩
      simp only [Finset.mem_product, U1, FsU, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [mul_pow, show n = q2 * q1 from rfl, pow_mul, hp.1, one_pow, one_mul,
        mul_comm q2 q1, pow_mul, hp.2, one_pow]
    have himg_eq : (U1 ×ˢ FsU).image (fun p : Kˣ × Kˣ ↦ p.1 * p.2) = H :=
      Finset.eq_of_subset_of_card_le himg_sub
        (by rw [Finset.card_image_of_injOn hinj, Finset.card_product, hU1_card, hFsU_card, hH_card])
    rw [← himg_eq, Finset.sum_image hinj, Finset.sum_product]
  have hcount_split :
      (Finset.univ.filter fun u : Kˣ ↦
        u ^ n = 1 ∧ (frobTracePoly K (4 * s)).eval ((a : K) * (u : K)) = 1).card =
      ∑ ζ ∈ U1, (FsU.filter fun w : Kˣ ↦
        (frobTracePoly K (4 * s)).eval ((a : K) * ((ζ * w : Kˣ) : K)) = 1).card := by
    have hfilt_H :
        (Finset.univ.filter fun u : Kˣ ↦
          u ^ n = 1 ∧ (frobTracePoly K (4 * s)).eval ((a : K) * (u : K)) = 1) =
        H.filter fun u : Kˣ ↦ (frobTracePoly K (4 * s)).eval ((a : K) * (u : K)) = 1 := by
      ext u; simp [H]
    rw [hfilt_H, Finset.card_filter, hprod_bij]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [Finset.card_filter]
  let τ : Kˣ → K := fun ζ ↦ (a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K)
  have hpow4s : ∀ x : K, x ^ (2 ^ (4 * s)) = x := fun x ↦ by
    simpa [hcard] using FiniteField.pow_card x
  have hU1_frob : ∀ ζ ∈ U1, (τ ζ) ^ (2 ^ (2 * s)) = τ ζ := fun ζ hζ ↦ by
    have hζq : ζ ^ q2 = 1 := (Finset.mem_filter.mp hζ).2
    have hζ2 : (ζ : K) ^ (2 ^ (2 * s)) = ((ζ⁻¹ : Kˣ) : K) := units_pow_add_one_eq_inv hζq
    have hζinv2 : ((ζ⁻¹ : Kˣ) : K) ^ (2 ^ (2 * s)) = (ζ : K) :=
      units_pow_add_one_eq_inv (by rw [inv_pow, hζq, inv_one])
    dsimp only [τ]
    rw [add_pow_char_pow, mul_pow, mul_pow, hζ2, hζinv2, ← pow_mul, ← pow_add,
      show 2 * s + 2 * s = 4 * s by ring, hpow4s (a : K), add_comm]
  let c : Kˣ → K := fun ζ ↦ τ ζ + (τ ζ) ^ (2 ^ s)
  have hfiber : ∀ ζ ∈ U1,
      (FsU.filter fun w : Kˣ ↦
        (frobTracePoly K (4 * s)).eval ((a : K) * ((ζ * w : Kˣ) : K)) = 1).card =
      if c ζ = 0 then 0 else 2 ^ (s - 1) := fun ζ hζ ↦ by
    have hζq : ζ ^ q2 = 1 := (Finset.mem_filter.mp hζ).2
    have hζ2 : (ζ : K) ^ (2 ^ (2 * s)) = ((ζ⁻¹ : Kˣ) : K) := units_pow_add_one_eq_inv hζq
    have hev_eq : ∀ w ∈ FsU,
        (frobTracePoly K (4 * s)).eval ((a : K) * ((ζ * w : Kˣ) : K)) =
          (frobTracePoly K s).eval ((w : K) * c ζ) := fun w hw ↦ by
      have hw_eq : w ^ q1 = 1 := (Finset.mem_filter.mp hw).2
      have hw_s : (w : K) ^ (2 ^ s) = (w : K) := units_pow_sub_one_eq_self hw_eq
      have hw_2s : (w : K) ^ (2 ^ (2 * s)) = (w : K) := by
        rw [show 2 * s = s + s by ring, pow_add, pow_mul, hw_s, hw_s]
      rw [show 4 * s = 2 * (2 * s) by ring, frobTracePoly_two_mul]
      have harg1 : (a : K) * ((ζ * w : Kˣ) : K) +
          ((a : K) * ((ζ * w : Kˣ) : K)) ^ (2 ^ (2 * s)) = (w : K) * τ ζ := by
        rw [Units.val_mul, mul_pow, mul_pow, hζ2, hw_2s]
        dsimp only [τ]; ring
      rw [harg1, frobTracePoly_two_mul, mul_pow, hw_s]
      dsimp only [c]; rw [← mul_add]
    have hfilt : (FsU.filter fun w : Kˣ ↦
        (frobTracePoly K (4 * s)).eval ((a : K) * ((ζ * w : Kˣ) : K)) = 1) =
        FsU.filter fun w : Kˣ ↦ (frobTracePoly K s).eval ((w : K) * c ζ) = 1 := by
      ext w; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hw, h⟩ ↦ ⟨hw, hev_eq w hw ▸ h⟩, fun ⟨hw, h⟩ ↦ ⟨hw, (hev_eq w hw).symm ▸ h⟩⟩
    rw [hfilt]
    by_cases hc0 : c ζ = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc0 h]; simp [hc0]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc0]
      have hc_s : (c ζ) ^ (2 ^ s) = c ζ := by
        dsimp only [c]
        rw [add_pow_char_pow, ← pow_mul, ← pow_add, show s + s = 2 * s by ring, hU1_frob ζ hζ,
          add_comm]
      let cu : Kˣ := Units.mk0 (c ζ) hc0
      have hcu_FsU : cu ∈ FsU := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ext ?_⟩
        simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, cu]
        apply mul_left_cancel₀ hc0
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow s 2 (by decide)), hc_s,
          mul_one]
      have hcard_bij :
          (FsU.filter fun w : Kˣ ↦ (frobTracePoly K s).eval ((w : K) * c ζ) = 1).card =
          (FsU.filter fun w' : Kˣ ↦ (frobTracePoly K s).eval (w' : K) = 1).card := by
        refine Finset.card_bij (fun w _ ↦ w * cu) (fun w hw ↦ ?_)
          (fun _ _ _ _ h ↦ mul_right_cancel h) (fun w' hw' ↦ ?_)
        · have hw' := Finset.mem_filter.mp hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [mul_pow, (Finset.mem_filter.mp hw'.1).2, (Finset.mem_filter.mp hcu_FsU).2, one_mul]
          · simpa [cu] using hw'.2
        · have hw'' := Finset.mem_filter.mp hw'
          refine ⟨w' * cu⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            ?_⟩, by simp⟩
          · rw [mul_pow, inv_pow, (Finset.mem_filter.mp hw''.1).2,
              (Finset.mem_filter.mp hcu_FsU).2, inv_one, mul_one]
          · have hmul : ((w' * cu⁻¹ : Kˣ) : K) * c ζ = (w' : K) := by
              simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, cu]
              rw [mul_assoc, inv_mul_cancel₀ hc0, mul_one]
            rw [hmul]; exact hw''.2
      have heq_f' :
          FsU.filter (fun w' : Kˣ ↦ (frobTracePoly K s).eval (w' : K) = 1) =
          Finset.univ.filter fun w : Kˣ ↦
            w ^ (2 ^ s - 1) = 1 ∧ (frobTracePoly K s).eval (w : K) = 1 := by
        ext w; simp [FsU, q1]
      rw [hcard_bij, heq_f']
      exact card_filter_frobTracePoly_eq_one_units hs (hcard ▸ pow_s_sub_one_dvd_four_s_sub_one s)
  rw [hcount_split, Finset.sum_congr rfl hfiber, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, smul_eq_mul, mul_comm]
  have hsplit_U1 : (U1.filter fun ζ ↦ ¬ c ζ = 0).card + (U1.filter fun ζ ↦ c ζ = 0).card =
      U1.card := (add_comm _ _).trans
        (Finset.card_filter_add_card_filter_not (s := U1) (fun ζ ↦ c ζ = 0))
  have hzero_count : (U1.filter fun ζ ↦ c ζ = 0).card = if a ^ n = 1 then 1 else 2 ^ s + 1 := by
    have heq : U1.filter (fun ζ ↦ c ζ = 0) =
        Finset.univ.filter fun ζ : Kˣ ↦ ζ ^ (2 ^ (2 * s) + 1) = 1 ∧
          ((a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K)) +
            ((a : K) * (ζ : K) + (a : K) ^ (2 ^ (2 * s)) * ((ζ⁻¹ : Kˣ) : K)) ^ (2 ^ s) = 0 := by
      ext ζ; simp [U1, c, τ, q2]
    rw [heq]; exact typeOne_card_zero_fibers hs hcard a
  have hne_card : (U1.filter fun ζ ↦ ¬ c ζ = 0).card =
      q2 - if a ^ n = 1 then 1 else 2 ^ s + 1 := by omega
  rw [hne_card]
  split_ifs
  · have hq2_sub : q2 - 1 = 2 ^ (2 * s) := Nat.add_sub_cancel (2 ^ (2 * s)) 1
    rw [hq2_sub, ← pow_add, show s - 1 + 2 * s = 3 * s - 1 by omega]
  · have hle : 2 ^ s + 1 ≤ q2 := by
      dsimp only [q2]
      have h1 : 2 ^ s ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsub : q2 - (2 ^ s + 1) = 2 ^ (2 * s) - 2 ^ s := by dsimp only [q2]; omega
    rw [hsub, Nat.mul_sub_left_distrib, ← pow_add, ← pow_add,
      show s - 1 + 2 * s = 3 * s - 1 by omega, show s - 1 + s = 2 * s - 1 by omega]

/-- Exact dual weight enumerator for `n = (2^{2s} + 1)(2^s - 1)` (`s ≥ 1`): for a primitive
`n`-th root of unity `β : K` (`|K| = 2^{4s}`), the dual code `(C_{(2, n, 3, 1)})^⊥` has weight
distribution `B_0 = 1`, `B_{2^{3s - 1} - 2^{2s - 1}} = 2^{4s} - 1 - n`, `B_{2^{3s - 1}} = n`, and
`0` elsewhere. -/
theorem weightDistribution_bchCode_typeOne_dual {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {s : ℕ} (hs : 1 ≤ s) (hcard : Fintype.card K = 2 ^ (4 * s))
    {β : K} (hβ : IsPrimitiveRoot β ((2 ^ (2 * s) + 1) * (2 ^ s - 1))) (w : ℕ) :
    let n := (2 ^ (2 * s) + 1) * (2 ^ s - 1)
    let _ : NeZero n := ⟨(typeOne_n_pos hs).ne'⟩
    (Submodule.euclideanDual (Coding.bchCode (ZMod 2) n β 3 1) :
      Set (Fin n → ZMod 2)).weightDistribution w =
      if w = 0 then 1
      else if w = 2 ^ (3 * s - 1) - 2 ^ (2 * s - 1) then 2 ^ (4 * s) - 1 - n
      else if w = 2 ^ (3 * s - 1) then n
      else 0 := by
  classical
  intro n inst
  have h5_le_n : 5 ≤ n := by
    have h2s : 2 ≤ 2 ^ s :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
    have h4s : 4 ≤ 2 ^ (2 * s) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    exact le_trans (by decide : 5 ≤ 5 * 1)
      (Nat.mul_le_mul (by omega : 5 ≤ 2 ^ (2 * s) + 1) (by omega : 1 ≤ 2 ^ s - 1))
  have hn2 : 2 ≤ n := by omega
  have : CharP K 2 := charP_two_of_algebra
  have hrank : Module.finrank (ZMod 2) K = 4 * s := card_finrank_eq_of_card_two_pow hcard
  have hinj : Function.Injective (cyclicEvalMap n β (Algebra.trace (ZMod 2) K)) :=
    cyclicEvalMap_trace_injective_of_finrank hn2 hβ
      (hrank.symm ▸ orderOf_two_typeOne hs) (typeOne_n_odd hs)
  rw [euclideanDual_bchCode_three_one hn2 hβ, cyclicEvalCode_def,
    weightDistribution_cyclicEvalCode_eq_card_filter _ hinj w]
  have hwt_a : ∀ a : Kˣ,
      hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) =
        if a ^ n = 1 then 2 ^ (3 * s - 1) else 2 ^ (3 * s - 1) - 2 ^ (2 * s - 1) := by
    intro a
    let βu : Kˣ := Units.mk0 β (hβ.ne_zero (NeZero.ne n))
    have hβu : IsPrimitiveRoot βu n := IsPrimitiveRoot.coe_units_iff.mp hβ
    have hβu_ord : orderOf βu = n := hβu.eq_orderOf.symm
    let H : Finset Kˣ := Finset.univ.filter fun u : Kˣ ↦ u ^ n = 1
    have hH_card : H.card = n := card_ker_pow_units (hcard ▸ typeOne_n_dvd (s := s))
    have hpow_inj : Set.InjOn (fun i : Fin n ↦ βu ^ i.val) (Finset.univ : Finset (Fin n)) := by
      intro i _ j _ heq
      exact Fin.ext ((pow_injOn_Iio_orderOf (hβu_ord.symm ▸ i.isLt)
        (hβu_ord.symm ▸ j.isLt)) heq)
    have himg_H : (Finset.univ : Finset (Fin n)).image (fun i : Fin n ↦ βu ^ i.val) = H := by
      refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
      · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← pow_mul, mul_comm, pow_mul, hβu.pow_eq_one, one_pow]
      · rw [Finset.card_image_of_injOn hpow_inj, Finset.card_univ, Fintype.card_fin, hH_card]
    have hnorm_bij :
        hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) =
        (Finset.univ.filter fun u : Kˣ ↦
          u ^ n = 1 ∧ (frobTracePoly K (4 * s)).eval ((a : K) * (u : K)) = 1).card := by
      rw [hammingNorm]
      refine Finset.card_bij (fun i _ ↦ βu ^ i.val) (fun i hi ↦ ?_)
        (fun i _ j _ heq ↦ hpow_inj (Finset.mem_coe.mpr (Finset.mem_univ i))
          (Finset.mem_coe.mpr (Finset.mem_univ j)) heq)
        (fun u hu ↦ ?_)
      · have hne0 : Algebra.trace (ZMod 2) K ((a : K) * β ^ i.val) ≠ 0 := by
          simpa [cyclicEvalMap_apply] using (Finset.mem_filter.mp hi).2
        have htr1 : Algebra.trace (ZMod 2) K ((a : K) * β ^ i.val) = 1 := by
          have hlt := ZMod.val_lt (Algebra.trace (ZMod 2) K ((a : K) * β ^ i.val))
          rcases (show (Algebra.trace (ZMod 2) K ((a : K) * β ^ i.val)).val = 0 ∨
              (Algebra.trace (ZMod 2) K ((a : K) * β ^ i.val)).val = 1 by omega) with h0 | h1
          · exact absurd (ZMod.val_injective 2 (by simpa using h0)) hne0
          · exact ZMod.val_injective 2 (h1.trans (by decide))
        have hev1 : (frobTracePoly K (4 * s)).eval ((a : K) * ((βu ^ i.val : Kˣ) : K)) = 1 := by
          have hpowK : ((βu ^ i.val : Kˣ) : K) = β ^ i.val := by
            simp [βu, Units.val_pow_eq_pow_val]
          rw [hpowK, eval_frobTracePoly_eq_algebraMap_trace hrank, htr1, map_one]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hev1⟩
        rw [← pow_mul, mul_comm, pow_mul, hβu.pow_eq_one, one_pow]
      · have hu_H : u ∈ H :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
        rcases Finset.mem_image.mp (himg_H.symm ▸ hu_H) with ⟨i, _, rfl⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hpowK : ((βu ^ i.val : Kˣ) : K) = β ^ i.val := by
          simp [βu, Units.val_pow_eq_pow_val]
        have hev1 : (frobTracePoly K (4 * s)).eval ((a : K) * β ^ i.val) = 1 := by
          rw [← hpowK]; exact (Finset.mem_filter.mp hu).2.2
        rw [eval_frobTracePoly_eq_algebraMap_trace hrank] at hev1
        simp only [cyclicEvalMap_apply, ne_eq]
        intro h0
        rw [h0, map_zero] at hev1
        exact zero_ne_one hev1
    rw [hnorm_bij]
    exact typeOne_card_unit_solutions hs hcard a
  have hw1_pos : 0 < 2 ^ (3 * s - 1) - 2 ^ (2 * s - 1) := by
    have hlt : 2 ^ (2 * s - 1) < 2 ^ (3 * s - 1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hw1_lt_w2 : 2 ^ (3 * s - 1) - 2 ^ (2 * s - 1) < 2 ^ (3 * s - 1) := by
    have hpos : 0 < 2 ^ (2 * s - 1) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hfilt0 : (Finset.univ.filter fun a : K ↦
      hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) = 0) = {0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hnorm
      by_contra ha0
      have hwt := hwt_a (Units.mk0 a ha0)
      change hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) = _ at hwt
      rw [hnorm] at hwt
      split_ifs at hwt with h
      · have : 0 < 2 ^ (3 * s - 1) := Nat.one_le_pow _ 2 (by decide)
        omega
      · omega
    · rintro rfl; simp
  have hH_card : (Finset.univ.filter fun u : Kˣ ↦ u ^ n = 1).card = n :=
    card_ker_pow_units (hcard ▸ typeOne_n_dvd (s := s))
  have hH_compl : (Finset.univ.filter fun u : Kˣ ↦ u ^ n ≠ 1).card = 2 ^ (4 * s) - 1 - n := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Kˣ))
      (fun u : Kˣ ↦ u ^ n = 1)
    rw [Finset.card_univ, Fintype.card_units, hcard, hH_card] at hsum
    exact Nat.eq_sub_of_add_eq' hsum
  split_ifs with hw0 hw1 hw2
  · subst hw0; rw [hfilt0, Finset.card_singleton]
  · subst hw1
    have hbij : (Finset.univ.filter fun a : K ↦
        hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) =
          2 ^ (3 * s - 1) - 2 ^ (2 * s - 1)).card =
        (Finset.univ.filter fun u : Kˣ ↦ u ^ n ≠ 1).card := by
      refine Finset.card_bij (fun a ha ↦ Units.mk0 a fun ha0 ↦ ?_)
        (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ congrArg Units.val h) (fun u hu ↦ ?_)
      · subst ha0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_zero,
          hammingNorm_zero] at ha
        omega
      · have ha' := (Finset.mem_filter.mp ha).2
        have ha0 : a ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero, hammingNorm_zero] at ha'
          omega
        have hwt := hwt_a (Units.mk0 a ha0)
        change hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) = _ at hwt
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h] at hwt
        omega
      · refine ⟨(u : K), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Units.ext rfl⟩
        rw [hwt_a u, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hu).2]
    exact hbij.trans hH_compl
  · subst hw2
    have hbij : (Finset.univ.filter fun a : K ↦
        hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) = 2 ^ (3 * s - 1)).card =
        (Finset.univ.filter fun u : Kˣ ↦ u ^ n = 1).card := by
      refine Finset.card_bij (fun a ha ↦ Units.mk0 a fun ha0 ↦ ?_)
        (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ congrArg Units.val h) (fun u hu ↦ ?_)
      · subst ha0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_zero,
          hammingNorm_zero] at ha
        have hpos : 0 < 2 ^ (3 * s - 1) := Nat.one_le_pow _ 2 (by decide)
        omega
      · have ha' := (Finset.mem_filter.mp ha).2
        have ha0 : a ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero, hammingNorm_zero] at ha'
          have hpos : 0 < 2 ^ (3 * s - 1) := Nat.one_le_pow _ 2 (by decide)
          omega
        have hwt := hwt_a (Units.mk0 a ha0)
        change hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) = _ at hwt
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hne
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hwt
        omega
      · refine ⟨(u : K), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Units.ext rfl⟩
        rw [hwt_a u, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hu).2 h]
    exact hbij.trans hH_card
  · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_)
    have hwt := (Finset.mem_filter.mp ha).2
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, hammingNorm_zero] at hwt
      exact hw0 hwt.symm
    · have ha' := hwt_a (Units.mk0 a ha0)
      change hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) = _ at ha'
      split_ifs at ha'
      · exact hw2 (hwt.symm.trans ha')
      · exact hw1 (hwt.symm.trans ha')

end TypeOneDualWeights

end Papers.arxiv_2510_22259
