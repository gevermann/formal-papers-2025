module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erick Ross, "Dimension sequences of modular
   forms", arXiv:2507.12340 (v1), https://arxiv.org/abs/2507.12340, DOI:
   https://doi.org/10.1007/s40993-025-00659-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12340.MultiplicativeBounds
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Integer-Scaled Newspace Dimension Certificates and Small-Prime Tree Verification

Formalizes the integer-scaled $12 \cdot \dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))$
formula, multiplicative bounds on $\psi'(N)$ from an attained dimension, computable prime-power
newspace invariants, and the small-prime-power finite-range omission tree checker used in Section 3
(Theorem 1.1) of Erick Ross, *Dimension sequences of modular forms*
(`arXiv:2507.12340v1`, `main.tex`, lines 358–371).

## Main declarations

- **Signed-integer invariant encoding and $12$-scaled newspace formula**:
  `sToInt`, `c2Int12`, `c3Int12`, `twelve_mul_newCuspDimNat_eq`,
  `lt_newDimLowerBound_of_pow_bounds`, `gamma0PsiNew_le_of_newCuspDimNat_eq`.
- **Computable prime tests, prime-power invariants, and `ordCompl` induction step**:
  `isPrimeBool`, `primesUpTo`, `psiPP`, `cuspPP`, `e2Sign`, `e2Mag`, `e3Sign`, `e3Mag`, `muSign`,
  `muMag`, `prime_pow_invariants`, `sq_sub_self_sub_one_le_gamma0PsiNew`, `ordCompl_step`.
- **Small-prime-power omission certificate**:
  `checkSmallLeaf`, `foldSmall`, `checkSmall`, `checkSmallLeaf_sound`, `checkSmall_sound`.

## Source correspondence

- Newspace lower bound and finite-range verification (`arXiv:2507.12340v1`, lines 361–371):
  `twelve_mul_newCuspDimNat_eq`, `lt_newDimLowerBound_of_pow_bounds`,
  `gamma0PsiNew_le_of_newCuspDimNat_eq`, `checkSmall_sound`.
-/

public section

namespace Papers.arxiv_2507_12340

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm PaperLib.ModularForm
  UpperHalfPlane
open scoped MatrixGroups ModularForm

/-! ### 1. Signed-integer invariant encoding and $12$-scaled newspace formula -/

section ScaledFormula

private lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

private lemma nat_ble_false_iff {a b : ℕ} : Nat.ble a b = false ↔ ¬ a ≤ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]

/-- Signed integer encoded as a boolean sign (`true` for negative) and natural magnitude. -/
@[expose] def sToInt (neg : Bool) (mag : ℕ) : ℤ := cond neg (-(mag : ℤ)) (mag : ℤ)

/-- Defining equation for `sToInt`. -/
theorem sToInt_def (neg : Bool) (mag : ℕ) :
    sToInt neg mag = cond neg (-(mag : ℤ)) (mag : ℤ) := rfl

/-- Multiplication of `sToInt` values combines signs by `bne` and multiplies magnitudes. -/
theorem sToInt_mul (n1 n2 : Bool) (a1 a2 : ℕ) :
    sToInt (bne n1 n2) (a1 * a2) = sToInt n1 a1 * sToInt n2 a2 := by
  cases n1 <;> cases n2 <;> simp [sToInt]

/-- Difference of conditional natural embeddings recovering `sToInt neg mag`. -/
theorem sToInt_split (neg : Bool) (mag : ℕ) :
    ((cond neg 0 mag : ℕ) : ℤ) - ((cond neg mag 0 : ℕ) : ℤ) = sToInt neg mag := by
  cases neg <;> simp [sToInt]

/-- Sign bit of $12 c_2(k)$. -/
@[expose] def c2Neg (k : ℕ) : Bool := !(Nat.beq (k % 2) 0)

/-- Sign bit of $12 c_3(k)$. -/
@[expose] def c3Neg (k : ℕ) : Bool := Nat.beq (k % 3) 1

/-- Absolute magnitude of $12 c_3(k)$. -/
@[expose] def c3Mag (k : ℕ) : ℕ := cond (Nat.beq (k % 3) 2) 0 4

/-- Integer $12 c_2(k)$. -/
@[expose] def c2Int12 (k : ℕ) : ℤ := sToInt (c2Neg k) 3

/-- Integer $12 c_3(k)$. -/
@[expose] def c3Int12 (k : ℕ) : ℤ := sToInt (c3Neg k) (c3Mag k)

/-- Defining equation for `c2Neg`. -/
theorem c2Neg_def (k : ℕ) : c2Neg k = !(Nat.beq (k % 2) 0) := rfl

/-- Defining equation for `c3Neg`. -/
theorem c3Neg_def (k : ℕ) : c3Neg k = Nat.beq (k % 3) 1 := rfl

/-- Defining equation for `c3Mag`. -/
theorem c3Mag_def (k : ℕ) : c3Mag k = cond (Nat.beq (k % 3) 2) 0 4 := rfl

/-- Defining equation for `c2Int12`. -/
theorem c2Int12_def (k : ℕ) : c2Int12 k = sToInt (c2Neg k) 3 := rfl

/-- Defining equation for `c3Int12`. -/
theorem c3Int12_def (k : ℕ) : c3Int12 k = sToInt (c3Neg k) (c3Mag k) := rfl

/-- Bound $|12 c_2(k)| \le 3$. -/
theorem abs_c2Int12_le (k : ℕ) : |c2Int12 k| ≤ 3 := by
  dsimp only [c2Int12, c2Neg, sToInt]
  cases Nat.beq (k % 2) 0 <;> decide

/-- Bound $|12 c_3(k)| \le 4$. -/
theorem abs_c3Int12_le (k : ℕ) : |c3Int12 k| ≤ 4 := by
  dsimp only [c3Int12, c3Neg, c3Mag, sToInt]
  cases Nat.beq (k % 3) 1 <;> cases Nat.beq (k % 3) 2 <;> decide

private lemma twelve_mul_cuspDimCoeff2 (k : ℕ) : 12 * cuspDimCoeff2 k = (c2Int12 k : ℚ) := by
  rw [cuspDimCoeff2_def]; dsimp only [c2Int12, c2Neg, sToInt]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h]
  · have hk : k = 2 * (k / 2) := by omega
    have hq : (2 * k / 4 : ℕ) = k / 2 := by omega
    have hcast : (k : ℚ) = 2 * ((k / 2 : ℕ) : ℚ) := by exact_mod_cast hk
    rw [hq, hcast, (show (!Nat.beq 0 0) = false by decide), Bool.cond_false]
    push_cast; ring
  · have hk : k = 2 * (k / 2) + 1 := by omega
    have hq : (2 * k / 4 : ℕ) = k / 2 := by omega
    have hcast : (k : ℚ) = 2 * ((k / 2 : ℕ) : ℚ) + 1 := by exact_mod_cast hk
    rw [hq, hcast, (show (!Nat.beq 1 0) = true by decide), Bool.cond_true]
    push_cast; ring

private lemma twelve_mul_cuspDimCoeff3 (k : ℕ) : 12 * cuspDimCoeff3 k = (c3Int12 k : ℚ) := by
  rw [cuspDimCoeff3_def]; dsimp only [c3Int12, c3Neg, c3Mag, sToInt]
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> rw [h]
  · have hk : k = 3 * (k / 3) := by omega
    have hq : (2 * k / 3 : ℕ) = 2 * (k / 3) := by omega
    have hcast : (k : ℚ) = 3 * ((k / 3 : ℕ) : ℚ) := by exact_mod_cast hk
    rw [hq, hcast, show Nat.beq 0 1 = false by decide, show Nat.beq 0 2 = false by decide,
      Bool.cond_false, Bool.cond_false]
    push_cast; ring
  · have hk : k = 3 * (k / 3) + 1 := by omega
    have hq : (2 * k / 3 : ℕ) = 2 * (k / 3) := by omega
    have hcast : (k : ℚ) = 3 * ((k / 3 : ℕ) : ℚ) + 1 := by exact_mod_cast hk
    rw [hq, hcast, show Nat.beq 1 1 = true by decide, show Nat.beq 1 2 = false by decide,
      Bool.cond_false, Bool.cond_true]
    push_cast; ring
  · have hk : k = 3 * (k / 3) + 2 := by omega
    have hq : (2 * k / 3 : ℕ) = 2 * (k / 3) + 1 := by omega
    have hcast : (k : ℚ) = 3 * ((k / 3 : ℕ) : ℚ) + 2 := by exact_mod_cast hk
    rw [hq, hcast, show Nat.beq 2 1 = false by decide, show Nat.beq 2 2 = true by decide,
      Bool.cond_true, Bool.cond_false]
    push_cast; ring

/-- Exact integer identity for $12 \cdot \mathrm{newCuspDimNat}(N, k)$ for $N, k \ge 1$. -/
theorem twelve_mul_newCuspDimNat_eq (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    (12 : ℤ) * (newCuspDimNat N k : ℤ) =
      (2 * (k : ℤ) - 1) * (gamma0PsiNew N : ℤ) - 6 * (gamma0CuspNew N : ℤ) +
        c2Int12 k * gamma0Elliptic2New N + c3Int12 k * gamma0Elliptic3New N +
        if k = 1 then 12 * ArithmeticFunction.moebius N else 0 := by
  refine Int.cast_injective (α := ℚ) ?_
  have hrat := congr_arg ((12 : ℚ) * ·) (newCuspDimNat_cast_rat hN hk)
  rw [martinNewCuspDimRat_def, gamma0Mobius_eq_moebius] at hrat
  have hc2 := twelve_mul_cuspDimCoeff2 k; have hc3 := twelve_mul_cuspDimCoeff3 k
  push_cast
  split_ifs at hrat ⊢ <;> linear_combination hrat + (gamma0Elliptic2New N : ℚ) * hc2 +
    (gamma0Elliptic3New N : ℚ) * hc3

/-- Lower-bound threshold comparison $B < B'_k(N_0)$ from rational power approximations. -/
theorem lt_newDimLowerBound_of_pow_bounds {k N₀ B : ℕ} {q s2 s4 : ℝ}
    (hk : 1 ≤ k) (hq0 : 0 ≤ q) (hs2 : 0 ≤ s2) (hs4 : 0 ≤ s4)
    (hq32 : q ^ 32 ≤ (N₀ : ℝ)) (hs2_sq : (N₀ : ℝ) ≤ s2 ^ 2) (hs4_pow : (N₀ : ℝ) ≤ s4 ^ 4)
    (hval : (B : ℝ) < ((2 * (k : ℝ) - 1) / 12) * (1 / 9.930) * q ^ 31 -
      (1 / 2 : ℝ) * s2 - (5 / 6 : ℝ) * 4.862 * s4 - 1) :
    (B : ℝ) < newDimLowerBound k N₀ := by
  rw [newDimLowerBound_def]
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq_le : q ≤ (N₀ : ℝ) ^ (1 / 32 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 32 ≠ 0) (Real.rpow_nonneg hN0 _) ?_
    rw [← Real.rpow_natCast ((N₀ : ℝ) ^ (1 / 32 : ℝ)) 32, ← Real.rpow_mul hN0]
    norm_num; exact hq32
  have hq31 : q ^ 31 ≤ (N₀ : ℝ) ^ (31 / 32 : ℝ) := by
    have h := pow_le_pow_left₀ hq0 hq_le 31
    rw [← Real.rpow_natCast ((N₀ : ℝ) ^ (1 / 32 : ℝ)) 31, ← Real.rpow_mul hN0] at h
    norm_num at h; exact h
  have hr2 : (N₀ : ℝ) ^ (1 / 2 : ℝ) ≤ s2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hs2 ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num; exact hs2_sq
  have hr4 : (N₀ : ℝ) ^ (1 / 4 : ℝ) ≤ s4 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hs4 ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num; exact hs4_pow
  linarith [mul_le_mul_of_nonneg_left hq31
    (by linarith : 0 ≤ ((2 * (k : ℝ) - 1) / 12) * (1 / 9.930))]

/-- Upper bound on $\psi'(N)$ whenever $1 \le N \le N_0$ and $\mathrm{newCuspDimNat}(N, k) = B$.
-/
theorem gamma0PsiNew_le_of_newCuspDimNat_eq {N k N₀ B s2 s4 wMax psiMax : ℕ}
    (hN : 1 ≤ N) (hN₀ : N ≤ N₀) (hk : 1 ≤ k) (hdim : newCuspDimNat N k = B)
    (hs2 : N₀ < (s2 + 1) ^ 2) (hs4 : N₀ ≤ s4 ^ 4)
    (hw : (4.862 : ℝ) * (s4 : ℝ) < (wMax : ℝ) + 1)
    (hpsi : 12 * B + 6 * s2 + 7 * wMax + (if k = 1 then 12 else 0) ≤ (2 * k - 1) * psiMax) :
    gamma0PsiNew N ≤ psiMax := by
  have hcusp : gamma0CuspNew N ≤ s2 := by
    have hsq := (gamma0CuspNew_sq_le N).trans hN₀
    by_contra! hlt; nlinarith [Nat.pow_le_pow_left hlt 2]
  have hw_le : 2 ^ N.primeFactors.card ≤ wMax := by
    have hr4 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (s4 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Nat.cast_nonneg s4) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num
      rw [← Nat.cast_pow]; exact Nat.cast_le.mpr (hN₀.trans hs4)
    have hcard_r : ((2 ^ N.primeFactors.card : ℕ) : ℝ) < ((wMax + 1 : ℕ) : ℝ) := by
      push_cast; exact (two_pow_primeFactors_card_le hN).trans_lt
        ((mul_le_mul_of_nonneg_left hr4 (by norm_num)).trans_lt hw)
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hcard_r)
  have h12 := twelve_mul_newCuspDimNat_eq N k hN hk; rw [hdim] at h12
  have he2 : -(3 * (wMax : ℤ)) ≤ c2Int12 k * gamma0Elliptic2New N := by
    have hwz : |(gamma0Elliptic2New N : ℤ)| ≤ wMax :=
      (abs_gamma0Elliptic2New_le N).trans (by exact_mod_cast hw_le)
    linarith [mul_le_mul (abs_c2Int12_le k) hwz (abs_nonneg _) (by omega),
      abs_mul (c2Int12 k) (gamma0Elliptic2New N), neg_abs_le (c2Int12 k * gamma0Elliptic2New N)]
  have he3 : -(4 * (wMax : ℤ)) ≤ c3Int12 k * gamma0Elliptic3New N := by
    have hwz : |(gamma0Elliptic3New N : ℤ)| ≤ wMax :=
      (abs_gamma0Elliptic3New_le N).trans (by exact_mod_cast hw_le)
    linarith [mul_le_mul (abs_c3Int12_le k) hwz (abs_nonneg _) (by omega),
      abs_mul (c3Int12 k) (gamma0Elliptic3New N), neg_abs_le (c3Int12 k * gamma0Elliptic3New N)]
  have hmoeb : -((if k = 1 then (12 : ℤ) else 0)) ≤
      if k = 1 then 12 * ArithmeticFunction.moebius N else 0 := by
    split_ifs <;> [linarith [neg_le_of_abs_le (abs_moebius_le_one N)]; omega]
  have hcusp_z : (gamma0CuspNew N : ℤ) ≤ s2 := by exact_mod_cast hcusp
  have hpsi_z : ((2 * k - 1 : ℕ) : ℤ) * (gamma0PsiNew N : ℤ) ≤
      ((2 * k - 1 : ℕ) : ℤ) * (psiMax : ℤ) := by
    have hpsi_cast : (12 * (B : ℤ) + 6 * (s2 : ℤ) + 7 * (wMax : ℤ) +
        if k = 1 then 12 else 0) ≤ ((2 * k - 1 : ℕ) : ℤ) * (psiMax : ℤ) := by exact_mod_cast hpsi
    have hk_sub : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
    rw [hk_sub] at hpsi_cast ⊢; linarith
  exact le_of_mul_le_mul_left (by exact_mod_cast hpsi_z) (by omega : 0 < 2 * k - 1)

end ScaledFormula

/-! ### 2. Computable prime checks, prime-power invariants, and `ordCompl` steps -/

section PrimePowerInvariants

/-- Trial-division primality loop helper checking divisors `d` with `d * d ≤ n`. -/
@[expose] def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    cond (Nat.ble (n + 1) (d * d)) true
      (!(Nat.beq (n % d) 0) && noDivFrom n (d + 1) fuel)

/-- Fast boolean primality checker verified equivalent to `Nat.Prime`. -/
@[expose] def isPrimeBool (n : ℕ) : Bool := Nat.ble 2 n && noDivFrom n 2 n

private lemma noDivFrom_iff {n : ℕ} (hn : 2 ≤ n) :
    ∀ fuel d : ℕ, 2 ≤ d → d + fuel = n + 2 →
      (noDivFrom n d fuel = true ↔ ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n)
  | 0, d, _, hdf => ⟨fun _ m hm hmsq ↦ by nlinarith, fun _ ↦ rfl⟩
  | fuel + 1, d, _, hdf => by
    simp only [noDivFrom]
    cases hle : Nat.ble (n + 1) (d * d)
    · have hdd : d * d ≤ n := by have := Nat.not_le.mp (nat_ble_false_iff.mp hle); omega
      simp only [Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true', nat_beq_false_iff,
        noDivFrom_iff hn fuel (d + 1) (by omega) (by omega)]
      constructor
      · rintro ⟨hd, hr⟩ m hm hmsq
        rcases eq_or_lt_of_le hm with rfl | hgt
        · exact fun hdvd ↦ hd (Nat.dvd_iff_mod_eq_zero.mp hdvd)
        · exact hr m hgt hmsq
      · intro hall
        exact ⟨fun hmod ↦ hall d le_rfl hdd (Nat.dvd_iff_mod_eq_zero.mpr hmod),
          fun m hm hmsq ↦ hall m (by omega) hmsq⟩
    · have hgt : n < d * d := Nat.ble_eq.mp hle
      exact ⟨fun _ m hm hmsq ↦ by nlinarith, fun _ ↦ rfl⟩

/-- Boolean primality predicate `isPrimeBool n = true` is equivalent to `n.Prime`. -/
theorem isPrimeBool_eq_true_iff {n : ℕ} : isPrimeBool n = true ↔ n.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, Nat.ble_eq]
  constructor
  · rintro ⟨hn2, hnd⟩
    rw [noDivFrom_iff hn2 n 2 le_rfl (by omega)] at hnd; by_contra hnp
    exact hnd n.minFac (Nat.minFac_prime (by omega)).two_le
      (by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, (noDivFrom_iff hp.two_le n 2 le_rfl (by omega)).mpr fun m _ _ hm_dvd ↦ ?_⟩
    rcases hp.eq_one_or_self_of_dvd m hm_dvd with rfl | rfl <;> nlinarith

/-- Sorted list of all primes `q ≤ P`. -/
@[expose] def primesUpTo (P : ℕ) : List ℕ := (List.range (P + 1)).filter isPrimeBool

/-- Every prime `q ≤ P` belongs to `primesUpTo P`. -/
theorem mem_primesUpTo_of_prime {P q : ℕ} (hq : q.Prime) (hle : q ≤ P) :
    q ∈ primesUpTo P :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), isPrimeBool_eq_true_iff.mpr hq⟩

/-- `primesUpTo P` is strictly increasing. -/
theorem pairwise_lt_primesUpTo (P : ℕ) : (primesUpTo P).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- Computable prime-power formula for $\psi'(p^r)$ ($r \ge 1$). -/
@[expose] def psiPP (p r : ℕ) : ℕ :=
  cond (Nat.beq r 1) (p - 1)
    (cond (Nat.beq r 2) (p * p - p - 1) ((p * p - 1) * (p - 1) * p ^ (r - 3)))

/-- Defining equation for `psiPP`. -/
theorem psiPP_def (p r : ℕ) :
    psiPP p r = cond (Nat.beq r 1) (p - 1)
      (cond (Nat.beq r 2) (p * p - p - 1) ((p * p - 1) * (p - 1) * p ^ (r - 3))) := rfl

/-- At exponent `r = 1`, `psiPP p 1 = p - 1`. -/
@[simp]
theorem psiPP_one (p : ℕ) : psiPP p 1 = p - 1 := rfl

/-- Computable prime-power formula for $\nu'_\infty(p^r)$ ($r \ge 1$). -/
@[expose] def cuspPP (p r : ℕ) : ℕ :=
  cond (Nat.beq (r % 2) 1) 0 (cond (Nat.beq r 2) (p - 2) ((p - 1) * (p - 1) * p ^ (r / 2 - 2)))

/-- Defining equation for `cuspPP`. -/
theorem cuspPP_def (p r : ℕ) :
    cuspPP p r = cond (Nat.beq (r % 2) 1) 0
      (cond (Nat.beq r 2) (p - 2) ((p - 1) * (p - 1) * p ^ (r / 2 - 2))) := rfl

/-- At exponent `r = 1`, `cuspPP p 1 = 0`. -/
@[simp]
theorem cuspPP_one (p : ℕ) : cuspPP p 1 = 0 := rfl

/-- Sign bit of $\nu'_2(p^r)$ (`true` when negative). -/
@[expose] def e2Sign (p r : ℕ) : Bool :=
  cond (Nat.beq p 2) (Nat.beq r 1 || Nat.beq r 2)
    (cond (Nat.beq (p % 4) 1) (Nat.beq r 2) (Nat.beq r 1))

/-- Magnitude of $\nu'_2(p^r)$. -/
@[expose] def e2Mag (p r : ℕ) : ℕ :=
  cond (Nat.beq p 2) (cond (Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 3) 1 0)
    (cond (Nat.beq (p % 4) 1) (cond (Nat.beq r 2) 1 0)
      (cond (Nat.beq r 1) 2 (cond (Nat.beq r 2) 1 0)))

/-- Sign bit of $\nu'_3(p^r)$ (`true` when negative). -/
@[expose] def e3Sign (p r : ℕ) : Bool :=
  cond (Nat.beq p 3) (Nat.beq r 1 || Nat.beq r 2)
    (cond (Nat.beq (p % 3) 1) (Nat.beq r 2) (Nat.beq r 1))

/-- Magnitude of $\nu'_3(p^r)$. -/
@[expose] def e3Mag (p r : ℕ) : ℕ :=
  cond (Nat.beq p 3) (cond (Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 3) 1 0)
    (cond (Nat.beq (p % 3) 1) (cond (Nat.beq r 2) 1 0)
      (cond (Nat.beq r 1) 2 (cond (Nat.beq r 2) 1 0)))

/-- Sign bit of $\mu(p^r)$ (`true` when $r = 1$). -/
@[expose] def muSign (r : ℕ) : Bool := Nat.beq r 1

/-- Magnitude of $\mu(p^r)$. -/
@[expose] def muMag (r : ℕ) : ℕ := cond (Nat.beq r 1) 1 0

/-- Identification of all five newspace invariants at prime powers `p ^ r` ($r \ge 1$). -/
theorem prime_pow_invariants {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    gamma0PsiNew (p ^ r) = psiPP p r ∧ gamma0CuspNew (p ^ r) = cuspPP p r ∧
      gamma0Elliptic2New (p ^ r) = sToInt (e2Sign p r) (e2Mag p r) ∧
      gamma0Elliptic3New (p ^ r) = sToInt (e3Sign p r) (e3Mag p r) ∧
      ArithmeticFunction.moebius (p ^ r) = sToInt (muSign r) (muMag r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [gamma0PsiNew_prime_pow hp hr]; dsimp only [psiPP]
    rcases (by omega : r = 1 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | hr3
    · simp
    · simp [sq]
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      have h1 : Nat.beq r 1 = false := nat_beq_false_iff.mpr (by omega)
      have h2 : Nat.beq r 2 = false := nat_beq_false_iff.mpr (by omega)
      simp [h1, h2, sq]
  · rw [gamma0CuspNew_prime_pow hp hr]; dsimp only [cuspPP]
    by_cases hodd : r % 2 = 1
    · simp [hodd]
    · have hb_odd : Nat.beq (r % 2) 1 = false := nat_beq_false_iff.mpr hodd
      rcases eq_or_ne r 2 with rfl | hr2
      · simp [hb_odd]
      · have hb2 : Nat.beq r 2 = false := nat_beq_false_iff.mpr hr2
        simp [hodd, hr2, hb_odd, hb2, sq]
  · rw [gamma0Elliptic2New_prime_pow hp hr]; dsimp only [e2Sign, e2Mag, sToInt]
    by_cases hp2 : p = 2
    · subst hp2
      rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | rfl | hr4
      · rfl
      · rfl
      · rfl
      · have h1 : Nat.beq r 1 = false := nat_beq_false_iff.mpr (by omega)
        have h2 : Nat.beq r 2 = false := nat_beq_false_iff.mpr (by omega)
        have h3 : Nat.beq r 3 = false := nat_beq_false_iff.mpr (by omega)
        rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp [h1, h2, h3]
    · have hbp2 : Nat.beq p 2 = false := nat_beq_false_iff.mpr hp2
      by_cases hp4 : p % 4 = 1 <;>
        [have hbp4 : Nat.beq (p % 4) 1 = true := Nat.beq_eq.mpr hp4;
         have hbp4 : Nat.beq (p % 4) 1 = false := nat_beq_false_iff.mpr hp4]
      · rcases eq_or_ne r 2 with rfl | hr2
        · simp [hp2, hbp2, hp4]
        · have hbr2 : Nat.beq r 2 = false := nat_beq_false_iff.mpr hr2
          simp [hp2, hbp2, hp4, hr2, hbr2]
      · rcases (by omega : r = 1 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | hr3
        · simp [hp2, hbp2, hp4, hbp4]
        · simp [hp2, hbp2, hp4, hbp4]
        · have hbr1 : Nat.beq r 1 = false := nat_beq_false_iff.mpr (by omega)
          have hbr2 : Nat.beq r 2 = false := nat_beq_false_iff.mpr (by omega)
          rw [ite_eq_right hp2, ite_eq_right hp4, ite_eq_right (by omega), ite_eq_right (by omega)]
          simp [hbp2, hbp4, hbr1, hbr2]
  · rw [gamma0Elliptic3New_prime_pow hp hr]; dsimp only [e3Sign, e3Mag, sToInt]
    by_cases hp3 : p = 3
    · subst hp3
      rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | rfl | hr4
      · rfl
      · rfl
      · rfl
      · have h1 : Nat.beq r 1 = false := nat_beq_false_iff.mpr (by omega)
        have h2 : Nat.beq r 2 = false := nat_beq_false_iff.mpr (by omega)
        have h3 : Nat.beq r 3 = false := nat_beq_false_iff.mpr (by omega)
        rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp [h1, h2, h3]
    · have hbp3 : Nat.beq p 3 = false := nat_beq_false_iff.mpr hp3
      by_cases hm3 : p % 3 = 1 <;>
        [have hbm3 : Nat.beq (p % 3) 1 = true := Nat.beq_eq.mpr hm3;
         have hbm3 : Nat.beq (p % 3) 1 = false := nat_beq_false_iff.mpr hm3]
      · rcases eq_or_ne r 2 with rfl | hr2
        · simp [hp3, hbp3, hm3]
        · have hbr2 : Nat.beq r 2 = false := nat_beq_false_iff.mpr hr2
          simp [hp3, hbp3, hm3, hr2, hbr2]
      · rcases (by omega : r = 1 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | hr3
        · simp [hp3, hbp3, hm3, hbm3]
        · simp [hp3, hbp3, hm3, hbm3]
        · have hbr1 : Nat.beq r 1 = false := nat_beq_false_iff.mpr (by omega)
          have hbr2 : Nat.beq r 2 = false := nat_beq_false_iff.mpr (by omega)
          rw [ite_eq_right hp3, ite_eq_right hm3, ite_eq_right (by omega), ite_eq_right (by omega)]
          simp [hbp3, hbm3, hbr1, hbr2]
  · rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    dsimp only [muSign, muMag, sToInt]
    rcases eq_or_ne r 1 with rfl | hr1
    · rfl
    · have hbr1 : Nat.beq r 1 = false := nat_beq_false_iff.mpr hr1
      simp [hr1, hbr1]

/-- For prime $p$ and $r \ge 2$, $p^2 - p - 1 \le \psi'(p^r)$. -/
theorem sq_sub_self_sub_one_le_gamma0PsiNew {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    p * p - p - 1 ≤ gamma0PsiNew (p ^ r) := by
  rw [gamma0PsiNew_prime_pow hp (by omega)]
  rcases eq_or_lt_of_le hr with rfl | hr3
  · simp [sq]
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    have hp2 := hp.two_le
    have h1 : p * p - p - 1 ≤ (p ^ 2 - 1) * (p - 1) := by
      rw [sq]
      exact (by omega : p * p - p - 1 ≤ p * p - 1).trans (Nat.le_mul_of_pos_right _ (by omega))
    exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hp.pos))

/-- Prime-factor peeling step extracting `p ^ (K.factorization p)` and updating all five
newspace invariants multiplicatively. -/
theorem ordCompl_step {m K p : ℕ} (hcop : Nat.Coprime m K) (hpK : p ∈ K.primeFactors) :
    ∃ K' : ℕ,
      p.Prime ∧ 1 ≤ K.factorization p ∧ 1 ≤ K' ∧ m * p ^ K.factorization p * K' = m * K ∧
      Nat.Coprime (m * p ^ K.factorization p) K' ∧
      gamma0PsiNew (m * K) = gamma0PsiNew m * psiPP p (K.factorization p) * gamma0PsiNew K' ∧
      gamma0PsiNew (m * p ^ K.factorization p) = gamma0PsiNew m * psiPP p (K.factorization p) ∧
      gamma0CuspNew (m * p ^ K.factorization p) = gamma0CuspNew m * cuspPP p (K.factorization p) ∧
      gamma0Elliptic2New (m * p ^ K.factorization p) =
        gamma0Elliptic2New m * sToInt (e2Sign p (K.factorization p)) (e2Mag p (K.factorization p)) ∧
      gamma0Elliptic3New (m * p ^ K.factorization p) =
        gamma0Elliptic3New m * sToInt (e3Sign p (K.factorization p)) (e3Mag p (K.factorization p)) ∧
      ArithmeticFunction.moebius (m * p ^ K.factorization p) =
        ArithmeticFunction.moebius m * sToInt (muSign (K.factorization p))
          (muMag (K.factorization p)) ∧
      (∀ q ∈ K'.primeFactors,
        q ≠ p ∧ q ∈ K.primeFactors ∧ K'.factorization q = K.factorization q) := by
  have hp := Nat.prime_of_mem_primeFactors hpK
  have hK0 : K ≠ 0 := (Nat.mem_primeFactors.mp hpK).2.2
  set s := K.factorization p
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr
    (Finsupp.mem_support_iff.mp (Nat.support_factorization K ▸ hpK))
  refine ⟨ordCompl[p] K, hp, hs1, Nat.ordCompl_pos p hK0, ?_⟩
  have hord : p ^ s * ordCompl[p] K = K := Nat.ordProj_mul_ordCompl_eq_self K p
  have hcop_pK' := (Nat.coprime_ordCompl hp hK0).pow_left s
  have hcop_mp := hcop.coprime_dvd_right ⟨ordCompl[p] K, hord.symm⟩
  have hcop_mp_K' :=
    (hcop.coprime_dvd_right ⟨p ^ s, by rw [mul_comm, hord]⟩).mul_left hcop_pK'
  have hmul : m * p ^ s * ordCompl[p] K = m * K := by rw [mul_assoc, hord]
  obtain ⟨p1, p2, p3, p4, p5⟩ := prime_pow_invariants hp hs1
  refine ⟨hmul, hcop_mp_K', ?_, ?_, ?_, ?_, ?_, ?_, fun q hq ↦ ?_⟩
  · rw [← hmul, gamma0PsiNew_mul_of_coprime hcop_mp_K', gamma0PsiNew_mul_of_coprime hcop_mp, p1]
  · rw [gamma0PsiNew_mul_of_coprime hcop_mp, p1]
  · rw [gamma0CuspNew_mul_of_coprime hcop_mp, p2]
  · rw [gamma0Elliptic2New_mul_of_coprime hcop_mp, p3]
  · rw [gamma0Elliptic3New_mul_of_coprime hcop_mp, p4]
  · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_mp, p5]
  · have hq_ne : q ≠ p := fun hqp ↦ by
      have h0 : (ordCompl[p] K).factorization q = 0 := by
        rw [hqp, Nat.factorization_ordCompl, Finsupp.erase_same]
      exact Finsupp.mem_support_iff.mp (Nat.support_factorization (ordCompl[p] K) ▸ hq) h0
    exact ⟨hq_ne, Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans (Nat.ordCompl_dvd K p), hK0⟩,
      by rw [Nat.factorization_ordCompl, Finsupp.erase_ne hq_ne]⟩

end PrimePowerInvariants

/-! ### 3. Small-prime-power omission certificate -/

section SmallPrimeCertificate

/-- Leaf check testing whether a $12$-scaled newspace dimension equation fails to equal `12 * B`. -/
@[expose] def checkSmallLeaf (k B psi cusp : ℕ) (se2 : Bool) (ae2 : ℕ) (se3 : Bool) (ae3 : ℕ)
    (smu : Bool) (amu : ℕ) : Bool :=
  let t2Neg := bne (c2Neg k) se2; let t2Mag := 3 * ae2
  let t3Neg := bne (c3Neg k) se3; let t3Mag := c3Mag k * ae3
  let d1Mag := cond (Nat.beq k 1) (12 * amu) 0
  let lhs := (2 * k - 1) * psi + cond t2Neg 0 t2Mag + cond t3Neg 0 t3Mag + cond smu 0 d1Mag
  let rhs := 12 * B + 6 * cusp + cond t2Neg t2Mag 0 + cond t3Neg t3Mag 0 + cond smu d1Mag 0
  !(Nat.beq lhs rhs)

/-- Soundness of `checkSmallLeaf`: returning `true` implies the $12$-scaled equation differs from
`12 * B`. -/
theorem checkSmallLeaf_sound {k B psi cusp : ℕ} {se2 : Bool} {ae2 : ℕ} {se3 : Bool}
    {ae3 : ℕ} {smu : Bool} {amu : ℕ} (hk : 1 ≤ k)
    (hok : checkSmallLeaf k B psi cusp se2 ae2 se3 ae3 smu amu = true) :
    (2 * (k : ℤ) - 1) * (psi : ℤ) - 6 * (cusp : ℤ) + c2Int12 k * sToInt se2 ae2 +
      c3Int12 k * sToInt se3 ae3 +
      (if k = 1 then 12 * sToInt smu amu else 0) ≠ 12 * (B : ℤ) := by
  simp only [checkSmallLeaf, Bool.not_eq_true', nat_beq_false_iff] at hok
  intro heq; apply hok
  have ht2 : c2Int12 k * sToInt se2 ae2 = sToInt (bne (c2Neg k) se2) (3 * ae2) :=
    (sToInt_mul _ _ _ _).symm
  have ht3 : c3Int12 k * sToInt se3 ae3 = sToInt (bne (c3Neg k) se3) (c3Mag k * ae3) :=
    (sToInt_mul _ _ _ _).symm
  have hd1 : (if k = 1 then 12 * sToInt smu amu else 0) =
      sToInt smu (cond (Nat.beq k 1) (12 * amu) 0) := by
    rcases eq_or_ne k 1 with rfl | hk1
    · cases smu <;> simp [sToInt]
    · have hb : Nat.beq k 1 = false := nat_beq_false_iff.mpr hk1
      cases smu <;> simp [hk1, hb, sToInt]
  rw [ht2, ht3, hd1, ← sToInt_split (bne (c2Neg k) se2), ← sToInt_split (bne (c3Neg k) se3),
    ← sToInt_split smu] at heq
  have hk_cast : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
  refine Int.natCast_inj.mp ?_
  push_cast [hk_cast]; linarith

/-- Completeness of `checkSmallLeaf`: returning `false` implies the $12$-scaled equation equals
`12 * B`. -/
theorem checkSmallLeaf_eq_false {k B psi cusp : ℕ} {se2 : Bool} {ae2 : ℕ} {se3 : Bool}
    {ae3 : ℕ} {smu : Bool} {amu : ℕ} (hk : 1 ≤ k)
    (hfalse : checkSmallLeaf k B psi cusp se2 ae2 se3 ae3 smu amu = false) :
    (2 * (k : ℤ) - 1) * (psi : ℤ) - 6 * (cusp : ℤ) + c2Int12 k * sToInt se2 ae2 +
      c3Int12 k * sToInt se3 ae3 +
      (if k = 1 then 12 * sToInt smu amu else 0) = 12 * (B : ℤ) := by
  simp only [checkSmallLeaf, Bool.not_eq_false', Nat.beq_eq] at hfalse
  have hsp := Int.natCast_inj.mpr hfalse
  have ht2 : c2Int12 k * sToInt se2 ae2 = sToInt (bne (c2Neg k) se2) (3 * ae2) :=
    (sToInt_mul _ _ _ _).symm
  have ht3 : c3Int12 k * sToInt se3 ae3 = sToInt (bne (c3Neg k) se3) (c3Mag k * ae3) :=
    (sToInt_mul _ _ _ _).symm
  have hd1 : (if k = 1 then 12 * sToInt smu amu else 0) =
      sToInt smu (cond (Nat.beq k 1) (12 * amu) 0) := by
    rcases eq_or_ne k 1 with rfl | hk1
    · cases smu <;> simp [sToInt]
    · have hb : Nat.beq k 1 = false := nat_beq_false_iff.mpr hk1
      cases smu <;> simp [hk1, hb, sToInt]
  rw [ht2, ht3, hd1, ← sToInt_split (bne (c2Neg k) se2), ← sToInt_split (bne (c3Neg k) se3),
    ← sToInt_split smu]
  have hk_cast : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
  push_cast [hk_cast] at hsp
  linarith

/-- Prime-power branching loop over exponents `r` for `checkSmall`. -/
@[expose] def foldSmall (N₀ psiMax : ℕ)
    (go : ℕ → ℕ → ℕ → Bool → ℕ → Bool → ℕ → Bool → ℕ → Bool)
    (p m psi cusp : ℕ) (se2 : Bool) (ae2 : ℕ) (se3 : Bool) (ae3 : ℕ) (smu : Bool) (amu : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, r, pr =>
    cond (Nat.ble (N₀ + 1) (m * pr)) true
      (let npsi := psi * psiPP p r
       cond (Nat.ble npsi psiMax)
         (go (m * pr) npsi (cusp * cuspPP p r)
           (bne se2 (e2Sign p r)) (ae2 * e2Mag p r)
           (bne se3 (e3Sign p r)) (ae3 * e3Mag p r)
           (bne smu (muSign r)) (amu * muMag r))
         true &&
       foldSmall N₀ psiMax go p m psi cusp se2 ae2 se3 ae3 smu amu fuel (r + 1) (pr * p))

/-- Branch-and-bound checker over integers whose prime factors `q ≥ 5` appear with multiplicity
at least `2`. -/
@[expose] def checkSmall (k B N₀ psiMax : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → Bool → ℕ → Bool → ℕ → Bool → ℕ → Bool
  | [], _, psi, cusp, se2, ae2, se3, ae3, smu, amu =>
    checkSmallLeaf k B psi cusp se2 ae2 se3 ae3 smu amu
  | p :: rest, m, psi, cusp, se2, ae2, se3, ae3, smu, amu =>
    cond (Nat.ble 5 p &&
        (Nat.ble (N₀ + 1) (m * (p * p)) || Nat.ble (psiMax + 1) (psi * (p * p - p - 1))))
      (checkSmallLeaf k B psi cusp se2 ae2 se3 ae3 smu amu)
      (checkSmall k B N₀ psiMax rest m psi cusp se2 ae2 se3 ae3 smu amu &&
       let r₀ := cond (Nat.ble p 3) 1 2
       let pr₀ := cond (Nat.ble p 3) p (p * p)
       foldSmall N₀ psiMax (checkSmall k B N₀ psiMax rest)
         p m psi cusp se2 ae2 se3 ae3 smu amu 25 r₀ pr₀)

private lemma foldSmall_sound {N₀ psiMax : ℕ}
    {go : ℕ → ℕ → ℕ → Bool → ℕ → Bool → ℕ → Bool → ℕ → Bool}
    {p m psi cusp : ℕ} {se2 : Bool} {ae2 : ℕ} {se3 : Bool} {ae3 : ℕ} {smu : Bool} {amu s : ℕ}
    (hp : p.Prime) :
    ∀ fuel r pr : ℕ, pr = p ^ r → r ≤ s → m * p ^ s ≤ N₀ → psi * psiPP p s ≤ psiMax →
      foldSmall N₀ psiMax go p m psi cusp se2 ae2 se3 ae3 smu amu fuel r pr = true →
      go (m * p ^ s) (psi * psiPP p s) (cusp * cuspPP p s)
        (bne se2 (e2Sign p s)) (ae2 * e2Mag p s)
        (bne se3 (e3Sign p s)) (ae3 * e3Mag p s)
        (bne smu (muSign s)) (amu * muMag s) = true
  | 0, _, _, _, _, _, _, hok => by simp [foldSmall] at hok
  | fuel + 1, r, pr, hpr, hrs, hm_le, hpsi_le, hok => by
    simp only [foldSmall] at hok
    have hpr_le : m * pr ≤ N₀ :=
      hpr ▸ (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hrs)).trans hm_le
    have hble_f : Nat.ble (N₀ + 1) (m * pr) = false :=
      nat_ble_false_iff.mpr (by omega)
    rw [hble_f, Bool.cond_false, Bool.and_eq_true] at hok
    rcases eq_or_lt_of_le hrs with rfl | hr_lt
    · have hb_psi : Nat.ble (psi * psiPP p r) psiMax = true := Nat.ble_eq.mpr hpsi_le
      have h1 := hok.1; rw [hb_psi, Bool.cond_true, hpr] at h1; exact h1
    · exact foldSmall_sound hp fuel (r + 1) (pr * p) (by rw [hpr, pow_succ]) hr_lt
        hm_le hpsi_le hok.2

/-- Soundness of `checkSmall`: if `checkSmall` returns `true`, then `m * K` cannot attain the
$12$-scaled equation for `B`. -/
theorem checkSmall_sound {k B N₀ psiMax : ℕ} (hk : 1 ≤ k) :
    ∀ (ps : List ℕ), ps.Pairwise (· < ·) →
      ∀ {m K : ℕ} {se2 : Bool} {ae2 : ℕ} {se3 : Bool} {ae3 : ℕ} {smu : Bool} {amu : ℕ},
        1 ≤ m → 1 ≤ K → Nat.Coprime m K → m * K ≤ N₀ → gamma0PsiNew (m * K) ≤ psiMax →
        gamma0Elliptic2New m = sToInt se2 ae2 →
        gamma0Elliptic3New m = sToInt se3 ae3 →
        ArithmeticFunction.moebius m = sToInt smu amu →
        (∀ q ∈ K.primeFactors, q ∈ ps ∧ (if q ≤ 3 then 1 else 2) ≤ K.factorization q) →
        checkSmall k B N₀ psiMax ps m (gamma0PsiNew m) (gamma0CuspNew m)
          se2 ae2 se3 ae3 smu amu = true →
        (2 * (k : ℤ) - 1) * (gamma0PsiNew (m * K) : ℤ) - 6 * (gamma0CuspNew (m * K) : ℤ) +
          c2Int12 k * gamma0Elliptic2New (m * K) + c3Int12 k * gamma0Elliptic3New (m * K) +
          (if k = 1 then 12 * ArithmeticFunction.moebius (m * K) else 0) ≠ 12 * (B : ℤ)
  | [], _, _, K, _, _, _, _, _, _, _, _, _, _, _, he2, he3, hmu, hsub, hok => by
    have hK1 : K = 1 := by
      by_contra hne; obtain ⟨q, hq⟩ := Nat.exists_prime_and_dvd hne
      exact List.not_mem_nil (hsub q (Nat.mem_primeFactors.mpr ⟨hq.1, hq.2, by omega⟩)).1
    subst hK1; simp only [mul_one, he2, he3, hmu]
    exact checkSmallLeaf_sound hk hok
  | p :: rest, hpair, m, K, se2, ae2, se3, ae3, smu, amu, hm, hK, hcop, hmK_le, hpsi_le,
      he2, he3, hmu, hsub, hok => by
    rw [List.pairwise_cons] at hpair; simp only [checkSmall] at hok
    cases hcut : (Nat.ble 5 p && (Nat.ble (N₀ + 1) (m * (p * p)) ||
        Nat.ble (psiMax + 1) (gamma0PsiNew m * (p * p - p - 1)))) <;>
      rw [hcut] at hok
    · simp only [Bool.cond_false, Bool.and_eq_true] at hok
      by_cases hpK : p ∈ K.primeFactors
      · obtain ⟨K', hp, hs1, hK'1, hmul, hcop', hpsi_sp, i1, i2, i3, i4, i5, hpf'⟩ :=
          ordCompl_step hcop hpK
        set s := K.factorization p
        have hs_lb : (if p ≤ 3 then 1 else 2) ≤ s := (hsub p hpK).2
        have hmps_le : m * p ^ s ≤ N₀ := (Nat.le_mul_of_pos_right _ hK'1).trans (hmul ▸ hmK_le)
        have hpsi_mps : gamma0PsiNew m * psiPP p s ≤ psiMax :=
          (Nat.le_mul_of_pos_right _ (gamma0PsiNew_pos hK'1)).trans (hpsi_sp ▸ hpsi_le)
        have hr0_eq : cond (Nat.ble p 3) p (p * p) = p ^ cond (Nat.ble p 3) 1 2 := by
          cases Nat.ble p 3 <;> simp [sq]
        have hr0_le : cond (Nat.ble p 3) 1 2 ≤ s := by
          by_cases hp3 : p ≤ 3
          · rw [Nat.ble_eq.mpr hp3, Bool.cond_true]
            rw [ite_eq_left hp3] at hs_lb; exact hs_lb
          · rw [nat_ble_false_iff.mpr hp3, Bool.cond_false]
            rw [ite_eq_right hp3] at hs_lb; exact hs_lb
        have hstep := foldSmall_sound hp 25 _ _ hr0_eq hr0_le hmps_le hpsi_mps hok.2
        rw [← i1, ← i2] at hstep; rw [← hmul]
        refine checkSmall_sound hk rest hpair.2 (Nat.mul_pos hm (Nat.pow_pos hp.pos)) hK'1 hcop'
          (hmul.symm ▸ hmK_le) (hmul.symm ▸ hpsi_le)
          (by rw [i3, he2, sToInt_mul]) (by rw [i4, he3, sToInt_mul])
          (by rw [i5, hmu, sToInt_mul]) (fun q hq ↦ ?_) hstep
        obtain ⟨hq_ne, hqK, hqf⟩ := hpf' q hq
        exact ⟨(List.mem_cons.mp (hsub q hqK).1).resolve_left hq_ne, hqf ▸ (hsub q hqK).2⟩
      · refine checkSmall_sound hk rest hpair.2 hm hK hcop hmK_le hpsi_le he2 he3 hmu
          (fun q hq ↦ ?_) hok.1
        exact ⟨(List.mem_cons.mp (hsub q hq).1).resolve_left fun hqp ↦ hpK (hqp ▸ hq),
          (hsub q hq).2⟩
    · simp only [Bool.cond_true] at hok
      have hK1 : K = 1 := by
        by_contra hne
        obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
        have hqK : q ∈ K.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, by omega⟩
        have hpq : p ≤ q := by
          rcases List.mem_cons.mp (hsub q hqK).1 with rfl | hmem
          · exact le_rfl
          · exact (hpair.1 q hmem).le
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hcut
        have hq5 : 5 ≤ q := hcut.1.trans hpq
        have hs2 : 2 ≤ K.factorization q := by
          have := (hsub q hqK).2; split_ifs at this <;> omega
        obtain ⟨K', _, hs1, hK'1, hmul, _, hpsi_sp, _, _, _, _, _, _⟩ := ordCompl_step hcop hqK
        have hmq_le : m * (p * p) ≤ N₀ := by
          calc m * (p * p) ≤ m * q ^ 2 := by
                rw [sq]; exact Nat.mul_le_mul_left m (Nat.mul_le_mul hpq hpq)
            _ ≤ m * q ^ K.factorization q :=
                Nat.mul_le_mul_left m (Nat.pow_le_pow_right hq_pr.pos hs2)
            _ ≤ m * q ^ K.factorization q * K' := Nat.le_mul_of_pos_right _ hK'1
            _ ≤ N₀ := hmul ▸ hmK_le
        have hpsq_le : p * p - p - 1 ≤ q * q - q - 1 := by
          have : (p - 1) * p ≤ (q - 1) * q := Nat.mul_le_mul (by omega) hpq
          rw [Nat.sub_mul, one_mul, Nat.sub_mul, one_mul] at this
          exact Nat.sub_le_sub_right this 1
        have hpsi_mp : gamma0PsiNew m * (p * p - p - 1) ≤ psiMax := by
          calc gamma0PsiNew m * (p * p - p - 1)
              ≤ gamma0PsiNew m * psiPP q (K.factorization q) :=
                Nat.mul_le_mul_left _ (hpsq_le.trans
                  ((prime_pow_invariants hq_pr hs1).1 ▸
                    sq_sub_self_sub_one_le_gamma0PsiNew hq_pr hs2))
            _ ≤ gamma0PsiNew m * psiPP q (K.factorization q) * gamma0PsiNew K' :=
                Nat.le_mul_of_pos_right _ (gamma0PsiNew_pos hK'1)
            _ ≤ psiMax := hpsi_sp ▸ hpsi_le
        rcases hcut.2 with hc1 | hc2 <;> omega
      subst hK1; simp only [mul_one, he2, he3, hmu]
      exact checkSmallLeaf_sound hk hok

end SmallPrimeCertificate

end Papers.arxiv_2507_12340
