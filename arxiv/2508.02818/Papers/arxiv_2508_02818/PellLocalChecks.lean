module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsz Ho Chan, Laura Holmes, Michael Liu,
   Jose Villarreal, "Numbers with Four Close Factorizations", arXiv:2508.02818,
   https://arxiv.org/abs/2508.02818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# Generalized Pell Modular Obstructions and Parameter Classification

This module formalizes the local $p$-adic and modular obstructions for generalized Pell equations
$K x^2 - M y^2 = \tau$ used in the study of integers with four close factorizations, together with
the finite classification of admissible parameter tuples $(D_{21}, D_{31}, D_{32}, d_a, d_b, k, m)$
that are not ruled out locally.

## Main declarations

- `Papers.arxiv_2508_02818.lem_pell_check_1`: Odd-exponent $p$-adic valuation obstruction when
  $p^b \parallel \tau$, $p^{b+1} \mid K$, and $p \nmid M$.
- `Papers.arxiv_2508_02818.lem_pell_check_2`: Quadratic non-residue obstruction modulo $p$ when
  $p \parallel K$, $p \mid \tau$, $p \nmid M$, and $(K/p)^{-1} (\tau/p)$ is not a square modulo $p$.
- `Papers.arxiv_2508_02818.lem_pell_check_2_of_dvd`: Divisibility-form variant of
  `lem_pell_check_2` expressed via integer quotients $K / p$ and $\tau / p$.
- `Papers.arxiv_2508_02818.no_int_sol_of_not_mod_sol`: General modular obstruction lifting
  absence of solutions in $\mathbb{Z}/q\mathbb{Z}$ to $\mathbb{Z}$.
- `Papers.arxiv_2508_02818.solvablePellParams`: The exact list of $24$ admissible parameter
  $7$-tuples $(D_{21}, D_{31}, D_{32}, d_a, d_b, k, m)$.
- `Papers.arxiv_2508_02818.mem_solvablePellParams`: Explicit disjunction characterizing
  membership in `solvablePellParams`.
- `Papers.arxiv_2508_02818.pell_params_mem_solvable`: Classification theorem showing every
  parameter tuple satisfying the structural constraints and admitting an integer solution to
  $d_b k x^2 - d_a m y^2 = D_{31}(D_{31} - D_{21})$ belongs to `solvablePellParams`.

## Source correspondence

- `\label{lem-Pell-check-1}` in `4CloseFactors.tex`:
  formalized as `lem_pell_check_1`.
- `\label{lem-Pell-check-2}` in `4CloseFactors.tex`:
  formalized as `lem_pell_check_2` and `lem_pell_check_2_of_dvd`.
- Parameter elimination tables (Tables 1--17) in `4CloseFactors.tex`:
  formalized via `no_int_sol_of_not_mod_sol`, `solvablePellParams`, and
  `pell_params_mem_solvable`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_02818

/-- Odd-exponent $p$-adic obstruction for generalized Pell equations: if $p$ is prime, $b$ is
odd, $p^b \mid \tau$, $p^{b+1} \mid K$, $p \nmid M$, and $p^{b+1} \nmid \tau$, then
$K x^2 - M y^2 = \tau$ has no integer solution $(x, y)$. -/
theorem lem_pell_check_1 (K M tau : ℤ) (p : ℕ) [Fact p.Prime] (b : ℕ) (hb : Odd b)
    (htau1 : (p : ℤ) ^ b ∣ tau) (hK : (p : ℤ) ^ (b + 1) ∣ K)
    (hpM : ¬ (p : ℤ) ∣ M) (htau2 : ¬ (p : ℤ) ^ (b + 1) ∣ tau) :
    ¬ ∃ x y : ℤ, K * x ^ 2 - M * y ^ 2 = tau := by
  rintro ⟨x, y, hxy⟩
  have hp : p.Prime := Fact.out
  have hpb_dvd_K : (p : ℤ) ^ b ∣ K :=
    dvd_trans ⟨(p : ℤ), by rw [pow_succ]⟩ hK
  have hpb_dvd_My2 : (p : ℤ) ^ b ∣ M * y ^ 2 := by
    have hsub : M * y ^ 2 = K * x ^ 2 - tau := by linear_combination -hxy
    rw [hsub]
    exact dvd_sub (dvd_mul_of_dvd_left hpb_dvd_K _) htau1
  have hcop : IsCoprime ((p : ℤ) ^ b) M := by
    refine IsCoprime.pow_left ?_
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hpM
  have hpb_dvd_y2 : (p : ℤ) ^ b ∣ y ^ 2 := hcop.dvd_of_dvd_mul_left hpb_dvd_My2
  have hpb1_dvd_y2 : (p : ℤ) ^ (b + 1) ∣ y ^ 2 := by
    rw [← Int.natAbs_dvd_natAbs] at hpb_dvd_y2 ⊢
    simp only [Int.natAbs_pow, Int.natAbs_natCast] at hpb_dvd_y2 ⊢
    rcases eq_or_ne y.natAbs 0 with hy0 | hy0
    · simp [hy0]
    · have hy2_ne : y.natAbs ^ 2 ≠ 0 := pow_ne_zero 2 hy0
      rw [hp.pow_dvd_iff_le_factorization hy2_ne] at hpb_dvd_y2 ⊢
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hpb_dvd_y2 ⊢
      rcases hb with ⟨k, rfl⟩
      omega
  have hpb1_dvd_tau : (p : ℤ) ^ (b + 1) ∣ tau := by
    rw [← hxy]
    exact dvd_sub (dvd_mul_of_dvd_left hK _) (dvd_mul_of_dvd_right hpb1_dvd_y2 _)
  exact htau2 hpb1_dvd_tau

/-- Quadratic non-residue obstruction modulo a prime $p$ for generalized Pell equations: if
$K = p K'$ with $p \nmid K'$, $\tau = p \tau'$, $p \nmid M$, and $(K')^{-1} \tau'$ is not a
square modulo $p$, then $K x^2 - M y^2 = \tau$ has no integer solution $(x, y)$. -/
theorem lem_pell_check_2 (K M tau K' tau' : ℤ) (p : ℕ) [Fact p.Prime]
    (hK : K = p * K') (hpK' : ¬ (p : ℤ) ∣ K') (htau : tau = p * tau')
    (hpM : ¬ (p : ℤ) ∣ M) (hnr : ¬ IsSquare ((K' : ZMod p)⁻¹ * (tau' : ZMod p))) :
    ¬ ∃ x y : ℤ, K * x ^ 2 - M * y ^ 2 = tau := by
  rintro ⟨x, y, hxy⟩
  have hp : p.Prime := Fact.out
  have hp_prime_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp_dvd_My2 : (p : ℤ) ∣ M * y ^ 2 := by
    have hsub : M * y ^ 2 = (p : ℤ) * (K' * x ^ 2 - tau') := by
      rw [hK, htau] at hxy
      linear_combination -hxy
    exact ⟨K' * x ^ 2 - tau', hsub⟩
  have hp_dvd_y : (p : ℤ) ∣ y := by
    rcases hp_prime_int.dvd_mul.mp hp_dvd_My2 with hpM' | hpy2
    · exact absurd hpM' hpM
    · exact hp_prime_int.dvd_of_dvd_pow hpy2
  rcases hp_dvd_y with ⟨y', rfl⟩
  have hred : K' * x ^ 2 - M * (p : ℤ) * y' ^ 2 = tau' := by
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    apply mul_left_cancel₀ hp_ne
    rw [hK, htau] at hxy
    linear_combination hxy
  have hmod : (K' : ZMod p) * (x : ZMod p) ^ 2 = (tau' : ZMod p) := by
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hred
    push_cast at hcast
    rw [ZMod.natCast_self, mul_zero, zero_mul, sub_zero] at hcast
    exact hcast
  have hK'_ne : (K' : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsq : IsSquare ((K' : ZMod p)⁻¹ * (tau' : ZMod p)) := by
    refine ⟨(x : ZMod p), ?_⟩
    rw [← sq, ← hmod, ← mul_assoc, inv_mul_cancel₀ hK'_ne, one_mul]
  exact hnr hsq

/-- Divisibility-form variant of `lem_pell_check_2`: if $p \mid K$, $p^2 \nmid K$, $p \mid \tau$,
$p \nmid M$, and $(K / p)^{-1} (\tau / p)$ is not a square modulo $p$, then $K x^2 - M y^2 = \tau$
has no integer solution $(x, y)$. -/
theorem lem_pell_check_2_of_dvd (K M tau : ℤ) (p : ℕ) [Fact p.Prime]
    (hK1 : (p : ℤ) ∣ K) (hK2 : ¬ (p : ℤ) ^ 2 ∣ K) (htau : (p : ℤ) ∣ tau)
    (hpM : ¬ (p : ℤ) ∣ M)
    (hnr : ¬ IsSquare (((K / p : ℤ) : ZMod p)⁻¹ * ((tau / p : ℤ) : ZMod p))) :
    ¬ ∃ x y : ℤ, K * x ^ 2 - M * y ^ 2 = tau := by
  refine lem_pell_check_2 K M tau (K / p) (tau / p) p
    (Int.mul_ediv_cancel' hK1).symm ?_ (Int.mul_ediv_cancel' htau).symm hpM hnr
  rintro ⟨q, hq⟩
  apply hK2
  refine ⟨q, ?_⟩
  have hK_eq : K = (p : ℤ) * (K / p) := (Int.mul_ediv_cancel' hK1).symm
  rw [hK_eq, hq]
  ring

/-- Congruence obstruction modulo $q$: if $K x^2 - M y^2 \equiv \tau \pmod{q}$ has no solution in
$\mathbb{Z}/q\mathbb{Z}$, then $K x^2 - M y^2 = \tau$ has no integer solution $(x, y)$. -/
theorem no_int_sol_of_not_mod_sol (q : ℕ) (K M tau : ℤ)
    (hmod : ∀ x y : ZMod q, (K : ZMod q) * x ^ 2 - (M : ZMod q) * y ^ 2 ≠ tau) :
    ¬ ∃ x y : ℤ, K * x ^ 2 - M * y ^ 2 = tau := by
  rintro ⟨x, y, hxy⟩
  have hcast := congrArg (Int.cast : ℤ → ZMod q) hxy
  push_cast at hcast
  exact hmod (x : ZMod q) (y : ZMod q) hcast

/-- Exact list of the $24$ admissible parameter $7$-tuples
$(D_{21}, D_{31}, D_{32}, d_a, d_b, k, m)$ whose associated generalized Pell equations are not
obstructed locally. -/
def solvablePellParams : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [ (1, 2, 4, 1, 1, 6, 4)
  , (1, 2, 5, 1, 1, 20, 2)
  , (1, 3, 4, 1, 1, 6, 4)
  , (1, 4, 5, 1, 1, 8, 5)
  , (1, 4, 5, 1, 1, 20, 2)
  , (2, 3, 2, 1, 1, 3, 1)
  , (2, 3, 2, 1, 2, 6, 1)
  , (2, 3, 2, 2, 1, 3, 2)
  , (2, 3, 4, 1, 1, 6, 3)
  , (2, 4, 3, 1, 1, 6, 1)
  , (2, 4, 3, 1, 2, 12, 1)
  , (2, 4, 3, 2, 1, 6, 2)
  , (2, 4, 5, 2, 1, 12, 5)
  , (3, 4, 2, 3, 1, 4, 2)
  , (3, 4, 3, 1, 1, 4, 2)
  , (3, 4, 3, 1, 1, 8, 1)
  , (3, 4, 3, 1, 3, 12, 2)
  , (3, 4, 3, 3, 1, 4, 6)
  , (3, 4, 5, 3, 1, 16, 5)
  , (4, 5, 2, 2, 1, 5, 1)
  , (4, 5, 2, 4, 1, 5, 2)
  , (4, 5, 3, 1, 2, 15, 1)
  , (4, 5, 3, 2, 1, 5, 3)
  , (4, 5, 3, 4, 1, 5, 6)
  ]

/-- Explicit disjunction characterizing membership in `solvablePellParams`. -/
theorem mem_solvablePellParams (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :
    t ∈ solvablePellParams ↔
      t = (1, 2, 4, 1, 1, 6, 4) ∨ t = (1, 2, 5, 1, 1, 20, 2) ∨
      t = (1, 3, 4, 1, 1, 6, 4) ∨ t = (1, 4, 5, 1, 1, 8, 5) ∨
      t = (1, 4, 5, 1, 1, 20, 2) ∨ t = (2, 3, 2, 1, 1, 3, 1) ∨
      t = (2, 3, 2, 1, 2, 6, 1) ∨ t = (2, 3, 2, 2, 1, 3, 2) ∨
      t = (2, 3, 4, 1, 1, 6, 3) ∨ t = (2, 4, 3, 1, 1, 6, 1) ∨
      t = (2, 4, 3, 1, 2, 12, 1) ∨ t = (2, 4, 3, 2, 1, 6, 2) ∨
      t = (2, 4, 5, 2, 1, 12, 5) ∨ t = (3, 4, 2, 3, 1, 4, 2) ∨
      t = (3, 4, 3, 1, 1, 4, 2) ∨ t = (3, 4, 3, 1, 1, 8, 1) ∨
      t = (3, 4, 3, 1, 3, 12, 2) ∨ t = (3, 4, 3, 3, 1, 4, 6) ∨
      t = (3, 4, 5, 3, 1, 16, 5) ∨ t = (4, 5, 2, 2, 1, 5, 1) ∨
      t = (4, 5, 2, 4, 1, 5, 2) ∨ t = (4, 5, 3, 1, 2, 15, 1) ∨
      t = (4, 5, 3, 2, 1, 5, 3) ∨ t = (4, 5, 3, 4, 1, 5, 6) := by
  simp only [solvablePellParams, List.mem_cons, List.not_mem_nil, or_false]

private def hasModSol (q : ℕ) (K M tau : ℤ) : Bool :=
  (List.range q).any fun x ↦
    (List.range q).any fun y ↦
      ((K * x * x - M * y * y - tau) % q == 0)

private theorem exists_int_sol_imp_hasModSol (q : ℕ) (hq : 0 < q) (K M tau : ℤ)
    (h : ∃ x y : ℤ, K * x ^ 2 - M * y ^ 2 = tau) :
    hasModSol q K M tau = true := by
  rcases h with ⟨x, y, hxy⟩
  have hqz : (0 : ℤ) < q := Int.natCast_pos.mpr hq
  let rx : ℕ := (x % (q : ℤ)).toNat
  let ry : ℕ := (y % (q : ℤ)).toNat
  have hrx_lt : rx < q := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg x hqz.ne')]
    exact Int.emod_lt_of_pos x hqz
  have hry_lt : ry < q := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg y hqz.ne')]
    exact Int.emod_lt_of_pos y hqz
  have hrx_mod : ((rx : ℤ)) ≡ x [ZMOD q] := by
    rw [Int.ModEq, Int.toNat_of_nonneg (Int.emod_nonneg x hqz.ne'), Int.emod_emod]
  have hry_mod : ((ry : ℤ)) ≡ y [ZMOD q] := by
    rw [Int.ModEq, Int.toNat_of_nonneg (Int.emod_nonneg y hqz.ne'), Int.emod_emod]
  have hcong :
      K * (rx : ℤ) * (rx : ℤ) - M * (ry : ℤ) * (ry : ℤ) - tau ≡
        K * x * x - M * y * y - tau [ZMOD q] := by
    gcongr
  have hzero : K * x * x - M * y * y - tau = 0 := by linear_combination hxy
  have hrem : (K * (rx : ℤ) * (rx : ℤ) - M * (ry : ℤ) * (ry : ℤ) - tau) % q = 0 := by
    change (K * (rx : ℤ) * (rx : ℤ) - M * (ry : ℤ) * (ry : ℤ) - tau) ≡ 0 [ZMOD q]
    rw [← hzero]
    exact hcong
  refine List.any_eq_true.mpr ⟨rx, List.mem_range.mpr hrx_lt, ?_⟩
  refine List.any_eq_true.mpr ⟨ry, List.mem_range.mpr hry_lt, ?_⟩
  simp [hrem]

private def checkTuple (D21 D31 D32 da db : ℕ) : Bool :=
  if D21 < D31 && D31 < D32 + D21 && D31 != D32 &&
      !(D31 == 5 && D32 == 4) && D21 % (da * db) == 0 then
    let rhs := da * db * D32 * D31 * (D32 + D21 - D31)
    if rhs % D21 == 0 then
      let km := rhs / D21
      (List.range (km + 1)).all fun k ↦
        if k > 0 && km % k == 0 then
          let m := km / k
          if m * db < k * da then
            if ([2, 3, 4, 5, 8, 9] : List ℕ).all (fun q ↦
                hasModSol q (db * k : ℕ) (da * m : ℕ)
                  ((D31 : ℤ) * ((D31 : ℤ) - (D21 : ℤ)))) then
              solvablePellParams.contains
                ((D21 : ℤ), (D31 : ℤ), (D32 : ℤ), (da : ℤ), (db : ℤ),
                  (k : ℤ), (m : ℤ))
            else true
          else true
        else true
    else true
  else true

private def checkParamsValid : Bool :=
  ([1, 2, 3, 4] : List ℕ).all fun D21 ↦
    ([2, 3, 4, 5] : List ℕ).all fun D31 ↦
      ([1, 2, 3, 4, 5] : List ℕ).all fun D32 ↦
        ([1, 2, 3, 4] : List ℕ).all fun da ↦
          ([1, 2, 3, 4] : List ℕ).all fun db ↦
            checkTuple D21 D31 D32 da db

private theorem checkParamsValid_eq_true : checkParamsValid = true := by decide

/-- Exhaustive finite classification of admissible Pell parameter $7$-tuples: any
$(D_{21}, D_{31}, D_{32}, d_a, d_b, k, m)$ satisfying the structural inequalities, divisibility
conditions, and admitting an integer solution to $d_b k x^2 - d_a m y^2 = D_{31}(D_{31} - D_{21})$
must belong to `solvablePellParams`. -/
theorem pell_params_mem_solvable (D21 D31 D32 da db k m : ℤ)
    (hD21 : 1 ≤ D21) (hD21_lt : D21 < D31) (hD31_le : D31 ≤ 5)
    (hD32_ge : 1 ≤ D32) (hD32_le : D32 ≤ 5)
    (h_tri : D31 < D32 + D21) (h_ne : D31 ≠ D32) (h_not54 : ¬ (D31 = 5 ∧ D32 = 4))
    (hda : 1 ≤ da) (hdb : 1 ≤ db) (hdab : da * db ∣ D21)
    (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hkm : D21 * k * m = da * db * D32 * D31 * (D32 + D21 - D31))
    (hm_lt : m * db < k * da)
    (hsol : ∃ x y : ℤ, db * k * x ^ 2 - da * m * y ^ 2 = D31 * (D31 - D21)) :
    (D21, D31, D32, da, db, k, m) ∈ solvablePellParams := by
  have hdab_le : da * db ≤ D21 := Int.le_of_dvd (by omega) hdab
  have hda_le : da ≤ 4 := by nlinarith
  have hdb_le : db ≤ 4 := by nlinarith
  set nD21 : ℕ := D21.toNat
  set nD31 : ℕ := D31.toNat
  set nD32 : ℕ := D32.toNat
  set nda : ℕ := da.toNat
  set ndb : ℕ := db.toNat
  set nk : ℕ := k.toNat
  set nm : ℕ := m.toNat
  have eD21 : (nD21 : ℤ) = D21 := Int.toNat_of_nonneg (by omega)
  have eD31 : (nD31 : ℤ) = D31 := Int.toNat_of_nonneg (by omega)
  have eD32 : (nD32 : ℤ) = D32 := Int.toNat_of_nonneg (by omega)
  have eda : (nda : ℤ) = da := Int.toNat_of_nonneg (by omega)
  have edb : (ndb : ℤ) = db := Int.toNat_of_nonneg (by omega)
  have ek : (nk : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have em : (nm : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hnD21_mem : nD21 ∈ ([1, 2, 3, 4] : List ℕ) := by
    rcases (by omega : nD21 = 1 ∨ nD21 = 2 ∨ nD21 = 3 ∨ nD21 = 4) with
      h | h | h | h <;> simp [h]
  have hnD31_mem : nD31 ∈ ([2, 3, 4, 5] : List ℕ) := by
    rcases (by omega : nD31 = 2 ∨ nD31 = 3 ∨ nD31 = 4 ∨ nD31 = 5) with
      h | h | h | h <;> simp [h]
  have hnD32_mem : nD32 ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
    rcases (by omega : nD32 = 1 ∨ nD32 = 2 ∨ nD32 = 3 ∨ nD32 = 4 ∨ nD32 = 5) with
      h | h | h | h | h <;> simp [h]
  have hnda_mem : nda ∈ ([1, 2, 3, 4] : List ℕ) := by
    rcases (by omega : nda = 1 ∨ nda = 2 ∨ nda = 3 ∨ nda = 4) with
      h | h | h | h <;> simp [h]
  have hndb_mem : ndb ∈ ([1, 2, 3, 4] : List ℕ) := by
    rcases (by omega : ndb = 1 ∨ ndb = 2 ∨ ndb = 3 ∨ ndb = 4) with
      h | h | h | h <;> simp [h]
  have hct : checkTuple nD21 nD31 nD32 nda ndb = true := by
    have h1 := List.all_eq_true.mp checkParamsValid_eq_true nD21 hnD21_mem
    have h2 := List.all_eq_true.mp h1 nD31 hnD31_mem
    have h3 := List.all_eq_true.mp h2 nD32 hnD32_mem
    have h4 := List.all_eq_true.mp h3 nda hnda_mem
    exact List.all_eq_true.mp h4 ndb hndb_mem
  have hndab : nda * ndb ∣ nD21 := by
    rw [← Int.ofNat_dvd, Nat.cast_mul, eda, edb, eD21]
    exact hdab
  have hnkm : nD21 * nk * nm = nda * ndb * nD32 * nD31 * (nD32 + nD21 - nD31) := by
    zify
    rw [Int.ofNat_sub (by omega), Nat.cast_add, eD21, eD31, eD32, eda, edb, ek, em]
    exact hkm
  have hnm_lt : nm * ndb < nk * nda := by
    zify
    rw [eda, edb, ek, em]
    exact hm_lt
  have hn_54 : ¬ (nD31 = 5 ∧ nD32 = 4) := by
    rintro ⟨h1, h2⟩
    apply h_not54
    omega
  have hcond : (nD21 < nD31 && nD31 < nD32 + nD21 && nD31 != nD32 &&
      !(nD31 == 5 && nD32 == 4) && nD21 % (nda * ndb) == 0) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
    refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩, Nat.mod_eq_zero_of_dvd hndab⟩
    simp only [beq_eq_false_iff_ne, ne_eq, ← not_and_or]
    exact hn_54
  rw [checkTuple] at hct
  simp only [hcond, ↓reduceIte] at hct
  set rhs : ℕ := nda * ndb * nD32 * nD31 * (nD32 + nD21 - nD31)
  have hrhs : (rhs % nD21 == 0) = true := by
    have hrhs_eq : rhs = nD21 * (nk * nm) := by
      rw [← hnkm, mul_assoc]
    simp [hrhs_eq]
  simp only [hrhs, ↓reduceIte] at hct
  set km : ℕ := rhs / nD21
  have hkm_eq : km = nk * nm := by
    change rhs / nD21 = nk * nm
    rw [← hnkm, mul_assoc]
    exact Nat.mul_div_cancel_left (nk * nm) (by omega)
  have hnk_mem : nk ∈ List.range (km + 1) := by
    rw [List.mem_range, hkm_eq]
    have hnk_le : nk ≤ nk * nm := Nat.le_mul_of_pos_right nk (by omega)
    omega
  have hct_k := List.all_eq_true.mp hct nk hnk_mem
  have hnk_dvd : (nk > 0 && km % nk == 0) = true := by
    simp [hkm_eq, (by omega : 0 < nk)]
  simp only [hnk_dvd, ↓reduceIte] at hct_k
  have hdiv_eq : km / nk = nm := by
    rw [hkm_eq]
    exact Nat.mul_div_cancel_left nm (by omega)
  rw [hdiv_eq] at hct_k
  simp only [hnm_lt, ↓reduceIte] at hct_k
  have hmod_all : ([2, 3, 4, 5, 8, 9] : List ℕ).all (fun q ↦
      hasModSol q (ndb * nk : ℕ) (nda * nm : ℕ)
        ((nD31 : ℤ) * ((nD31 : ℤ) - (nD21 : ℤ)))) = true := by
    refine List.all_eq_true.mpr fun q hq ↦ ?_
    have hq_pos : 0 < q := by
      rcases (by simpa using hq : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 8 ∨ q = 9) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    refine exists_int_sol_imp_hasModSol q hq_pos _ _ _ ?_
    push_cast
    rw [eD21, eD31, eda, edb, ek, em]
    exact hsol
  simp only [hmod_all, ↓reduceIte] at hct_k
  have hmem := List.contains_iff_mem.mp hct_k
  rwa [eD21, eD31, eD32, eda, edb, ek, em] at hmem

end Papers.arxiv_2508_02818

end
