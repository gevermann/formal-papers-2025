module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nojan Sheybani, Tengkai Gong, Anees Ahmed,
   Nges Brian Njungle, Michel Kinsy, Farinaz Koushanfar, "Gotta Hash 'Em All! Speeding Up Hash
   Functions for Zero-Knowledge Proof Applications", arXiv:2501.18780,
   https://arxiv.org/abs/2501.18780. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-Field Power Maps, Low-Degree Equivalence, and Modular Exponentiation

Formalizes the finite-field power maps, low-degree equivalence (`Section 2.2`,
`main.tex:134-140`), BN254 prime-field parameters (`Section 1, 3, 5`, `main.tex:110, 170, 347`),
and Algorithm 1 (`alg:GFp_exp_square_multiply`, `Section 5.3`, `main.tex:346-364`) from
`arXiv:2501.18780`.

## Main definitions

* `Papers.arxiv_2501_18780.bn254Prime`: the 254-bit BN254 scalar prime field modulus.
* `Papers.arxiv_2501_18780.invExp`: modular inverse exponent `d⁻¹ mod (p - 1)` normalized to
  be positive.
* `Papers.arxiv_2501_18780.powerMapPerm`: bijection `x ↦ x ^ d` on `ZMod p` with inverse
  `x ↦ x ^ invExp p d`.
* `Papers.arxiv_2501_18780.squareAndMultiply`: right-to-left square-and-multiply modular
  exponentiation over `ZMod p` (repaired LSB test on line 4 of Algorithm 1).
* `Papers.arxiv_2501_18780.squareAndMultiplyMsb`,
  `Papers.arxiv_2501_18780.squareAndMultiplyFixedMsb`: literal `MSB`-testing versions of
  Algorithm 1 (`main.tex:358`) for formalizing counterexamples.
* `Papers.arxiv_2501_18780.squareAndMultiplyRounds`,
  `Papers.arxiv_2501_18780.squareAndMultiplyPopcount`,
  `Papers.arxiv_2501_18780.squareAndMultiplySeqMuls`,
  `Papers.arxiv_2501_18780.squareAndMultiplyIdleRounds`: iteration and multiplier-utilization
  counts for 1-multiplier and 2-multiplier hardware instantiations (`main.tex:347, 389, 395`).

## Main results

* `Papers.arxiv_2501_18780.lowDegreeEquiv_iff`: `y = x ^ invExp p d ↔ y ^ d = x`.
* `Papers.arxiv_2501_18780.bijective_pow_iff`: `x ↦ x ^ d` is bijective on `ZMod p` iff
  `d.Coprime (p - 1)`.
* `Papers.arxiv_2501_18780.squareAndMultiply_eq_pow`: exact correctness of repaired
  Algorithm 1 over `ZMod p`.
* `Papers.arxiv_2501_18780.squareAndMultiplyNat_eq_powMod`: equivalence with
  `Turing.MultiTapeTM.powMod`.
* `Papers.arxiv_2501_18780.squareAndMultiplyMsb_counterexample`,
  `Papers.arxiv_2501_18780.squareAndMultiplyFixedMsb_counterexample`: counterexamples showing
  that the literal `MSB` test in `main.tex:358` fails `y = x ^ d_inv mod p`.
-/

public section

namespace Papers.arxiv_2501_18780

/-! ### BN254 Prime Field Parameters -/

/-- The 254-bit scalar prime modulus of the BN254 (alt_bn128) elliptic curve referenced in
`main.tex:110, 170, 327, 347`. -/
def bn254Prime : ℕ :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

/-- The inverse of exponent `d = 5` modulo `bn254Prime - 1`, used for `x ↦ x ^ (1 / 5)` over
the BN254 scalar field. -/
def bn254InvExp5 : ℕ :=
  17510594297471420177797124596205820070838691520332827474958563349260646796493

/-- `bn254Prime` is strictly a 254-bit integer (`2^253 ≤ bn254Prime < 2^254`). -/
theorem bn254Prime_bitwidth : 2 ^ 253 ≤ bn254Prime ∧ bn254Prime < 2 ^ 254 := by
  unfold bn254Prime
  constructor <;> norm_num

/-- `5` is coprime to `bn254Prime - 1`, so `x ↦ x ^ 5` is a valid Rescue-Prime / Griffin / RC
power map exponent over the BN254 scalar field. -/
theorem bn254Prime_coprime_five : Nat.Coprime 5 (bn254Prime - 1) := by
  unfold bn254Prime
  norm_num

/-- `5 * bn254InvExp5 ≡ 1 [MOD bn254Prime - 1]`. -/
theorem bn254InvExp5_mul_five_modEq :
    5 * bn254InvExp5 ≡ 1 [MOD bn254Prime - 1] := by
  unfold bn254Prime bn254InvExp5
  rw [Nat.ModEq]

/-- `bn254InvExp5` is a 254-bit positive exponent (`0 < bn254InvExp5 < 2^254`). -/
theorem bn254InvExp5_bounds : 0 < bn254InvExp5 ∧ bn254InvExp5 < 2 ^ 254 := by
  unfold bn254InvExp5
  constructor <;> norm_num

/-! ### Power Maps and Low-Degree Equivalence over Prime Fields -/

/-- The modular inverse exponent `d⁻¹ mod (p - 1)`, normalized to `1` when `p ≤ 2` so that
`0 < invExp p d` holds for every `p` and `d` coprime to `p - 1`. -/
def invExp (p d : ℕ) : ℕ :=
  if p ≤ 2 then 1 else ZMod.val ((d : ZMod (p - 1))⁻¹)

/-- When `d` is coprime to `p - 1`, `invExp p d` is strictly positive. -/
theorem invExp_pos {p d : ℕ} (hcop : d.Coprime (p - 1)) :
    0 < invExp p d := by
  unfold invExp
  split_ifs with hle
  · exact Nat.one_pos
  · have hpm1 : 1 < p - 1 := by omega
    have : Fact (1 < p - 1) := ⟨hpm1⟩
    have : NeZero (p - 1) := ⟨by omega⟩
    have hu : IsUnit (d : ZMod (p - 1)) := (ZMod.isUnit_iff_coprime d (p - 1)).2 hcop
    have hinv_ne : (d : ZMod (p - 1))⁻¹ ≠ 0 := by
      intro h0
      have h1 : (d : ZMod (p - 1)) * (d : ZMod (p - 1))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ hu
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    exact Nat.pos_of_ne_zero fun hz => hinv_ne (by
      rw [← ZMod.natCast_zmod_val ((d : ZMod (p - 1))⁻¹), hz, Nat.cast_zero])

/-- `invExp p d` satisfies `d * invExp p d ≡ 1 [MOD p - 1]` for every prime `p` and `d`
coprime to `p - 1`. -/
theorem mul_invExp_modEq {p d : ℕ} (hp : p.Prime) (hcop : d.Coprime (p - 1)) :
    d * invExp p d ≡ 1 [MOD p - 1] := by
  unfold invExp
  split_ifs with hle
  · have hp2 : p = 2 := le_antisymm hle hp.two_le
    subst hp2
    simp [Nat.ModEq, Nat.mod_one]
  · have : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
    have hu : IsUnit (d : ZMod (p - 1)) := (ZMod.isUnit_iff_coprime d (p - 1)).2 hcop
    have h1 : ((d * ZMod.val ((d : ZMod (p - 1))⁻¹) : ℕ) : ZMod (p - 1)) = (1 : ℕ) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hu]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h1

/-- When `p` is prime, `0 < d`, and `d.Coprime (p - 1)`, applying `invExp p d` inverts `x ↦ x ^ d`
on `ZMod p`. -/
theorem pow_pow_invExp {p d : ℕ} [Fact p.Prime] (hd : 0 < d) (hcop : d.Coprime (p - 1))
    (x : ZMod p) : (x ^ d) ^ invExp p d = x := by
  have hp : p.Prime := Fact.out
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow (Nat.ne_of_gt hd), zero_pow (Nat.ne_of_gt (invExp_pos hcop))]
  · have hmod := mul_invExp_modEq hp hcop
    have hpos : 0 < d * invExp p d := Nat.mul_pos hd (invExp_pos hcop)
    have hq : ∃ k, d * invExp p d = 1 + k * (p - 1) := by
      have hdiv : (p - 1) ∣ (d * invExp p d - 1) := by
        have h1le : 1 ≤ d * invExp p d := hpos
        exact (Nat.modEq_iff_dvd' h1le).1 hmod.symm
      obtain ⟨k, hk⟩ := hdiv
      refine ⟨k, ?_⟩
      rw [mul_comm (p - 1) k] at hk
      omega
    obtain ⟨k, hk⟩ := hq
    rw [← pow_mul, hk, pow_add, pow_one, mul_comm k (p - 1), pow_mul,
      ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]

/-- Commuted inverse identity: `(x ^ invExp p d) ^ d = x` for all `x : ZMod p`. -/
theorem pow_invExp_pow {p d : ℕ} [Fact p.Prime] (hd : 0 < d) (hcop : d.Coprime (p - 1))
    (x : ZMod p) : (x ^ invExp p d) ^ d = x := by
  rw [← pow_mul, mul_comm, pow_mul, pow_pow_invExp hd hcop]

/-- **Low-degree equivalence** (`Section 2.2`, `main.tex:136`): over a prime field `ZMod p` with
`0 < d` and `d.Coprime (p - 1)`, evaluating the inverse power map `y = x ^ (1 / d)` is
logically equivalent to the low-degree polynomial constraint `y ^ d = x`. -/
theorem lowDegreeEquiv_iff {p d : ℕ} [Fact p.Prime] (hd : 0 < d) (hcop : d.Coprime (p - 1))
    (x y : ZMod p) : y = x ^ invExp p d ↔ y ^ d = x := by
  constructor
  · rintro rfl
    exact pow_invExp_pow hd hcop x
  · rintro rfl
    exact (pow_pow_invExp hd hcop y).symm

/-- The power-map permutation `x ↦ x ^ d` on `ZMod p`, with explicit inverse
`y ↦ y ^ invExp p d`. -/
def powerMapPerm {p d : ℕ} [Fact p.Prime] (hd : 0 < d) (hcop : d.Coprime (p - 1)) :
    Equiv.Perm (ZMod p) where
  toFun x := x ^ d
  invFun y := y ^ invExp p d
  left_inv := pow_pow_invExp hd hcop
  right_inv := pow_invExp_pow hd hcop

@[simp]
theorem powerMapPerm_apply {p d : ℕ} [Fact p.Prime] (hd : 0 < d) (hcop : d.Coprime (p - 1))
    (x : ZMod p) : powerMapPerm hd hcop x = x ^ d := by
  rfl

@[simp]
theorem powerMapPerm_symm_apply {p d : ℕ} [Fact p.Prime] (hd : 0 < d) (hcop : d.Coprime (p - 1))
    (y : ZMod p) : (powerMapPerm hd hcop).symm y = y ^ invExp p d := by
  rfl

/-- Exact bijectivity characterization for prime-field power maps: for prime `p` and `0 < d`,
`x ↦ x ^ d` is bijective on `ZMod p` if and only if `d` is coprime to `p - 1`. -/
theorem bijective_pow_iff {p d : ℕ} [Fact p.Prime] (hd : 0 < d) :
    Function.Bijective (fun x : ZMod p ↦ x ^ d) ↔ d.Coprime (p - 1) := by
  have hp : p.Prime := Fact.out
  constructor
  · intro hbij
    by_contra hncop
    set g := Nat.gcd d (p - 1) with hg_def
    have hg_ne1 : g ≠ 1 := hncop
    have hg_dvd_pm1 : g ∣ p - 1 := Nat.gcd_dvd_right d (p - 1)
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d (p - 1)
    have hpm1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_pm1 hpm1_pos
    have hg_gt1 : 1 < g := Nat.lt_of_le_of_ne hg_pos (Ne.symm hg_ne1)
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord_ζ : orderOf ζ = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]
    set u : (ZMod p)ˣ := ζ ^ ((p - 1) / g)
    have hu_ne1 : u ≠ 1 := by
      intro hu1
      have hdvd := orderOf_dvd_of_pow_eq_one hu1
      rw [hord_ζ] at hdvd
      have hlt : (p - 1) / g < p - 1 := Nat.div_lt_self hpm1_pos hg_gt1
      have hpos_div : 0 < (p - 1) / g :=
        Nat.div_pos (Nat.le_of_dvd hpm1_pos hg_dvd_pm1) hg_pos
      exact absurd (Nat.le_of_dvd hpos_div hdvd) (not_le_of_gt hlt)
    have hu_pow : (u : ZMod p) ^ d = (1 : ZMod p) ^ d := by
      rw [one_pow]
      obtain ⟨k, hk⟩ := hg_dvd_d
      have hval : (u : ZMod p) ^ d = ((u ^ d : (ZMod p)ˣ) : ZMod p) := by
        exact_mod_cast (Units.val_pow_eq_pow_val u d).symm
      rw [hval]
      have hud : u ^ d = 1 := by
        change (ζ ^ ((p - 1) / g)) ^ d = 1
        rw [← pow_mul, hk, ← mul_assoc, Nat.div_mul_cancel hg_dvd_pm1, pow_mul,
          ← hord_ζ, pow_orderOf_eq_one, one_pow]
      rw [hud, Units.val_one]
    have hu_eq : (u : ZMod p) = 1 := hbij.1 hu_pow
    exact hu_ne1 (Units.ext hu_eq)
  · intro hcop
    exact (powerMapPerm hd hcop).bijective

/-! ### Algorithm 1: Square-and-Multiply Modular Exponentiation (`main.tex:349-364`) -/

private theorem size_eq_succ_div_two {e : ℕ} (he : e ≠ 0) :
    Nat.size e = Nat.size (e / 2) + 1 := by
  have h1 : Nat.size e ≤ Nat.size (e / 2) + 1 := by
    apply Nat.size_le.2
    have hlt := Nat.lt_size_self (e / 2)
    rw [pow_succ]
    omega
  have h2 : Nat.size (e / 2) + 1 ≤ Nat.size e := by
    have hpos : 0 < Nat.size e := Nat.size_pos.2 (Nat.pos_of_ne_zero he)
    have hle : Nat.size (e / 2) ≤ Nat.size e - 1 := by
      apply Nat.size_le.2
      have hlt := Nat.lt_size_self e
      have hpow : 2 ^ Nat.size e = 2 ^ (Nat.size e - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      rw [hpow] at hlt
      omega
    omega
  omega

/-- Tail-recursive loop for the repaired (LSB-testing) right-to-left square-and-multiply
algorithm over `ZMod p` (Algorithm 1, `main.tex:349-364`, replacing `MSB` with `LSB` on
line 4). -/
def squareAndMultiplyLoop {p : ℕ} (result base : ZMod p) : ℕ → ZMod p
  | 0 => result
  | e + 1 =>
    squareAndMultiplyLoop
      (if (e + 1) % 2 = 1 then result * base else result)
      (base * base)
      ((e + 1) >>> 1)
termination_by e => e
decreasing_by
  rw [Nat.shiftRight_eq_div_pow, pow_one]
  exact Nat.div_lt_self (Nat.succ_pos e) (by decide)

/-- Repaired Algorithm 1 (`alg:GFp_exp_square_multiply`, `main.tex:349-364`) over `ZMod p`,
testing the least significant bit `e % 2 = 1` on each right shift `e >>> 1`. -/
def squareAndMultiply {p : ℕ} (x : ZMod p) (e : ℕ) : ZMod p :=
  squareAndMultiplyLoop 1 x e

/-- Loop invariant for `squareAndMultiplyLoop`: it evaluates `result * base ^ e`. -/
theorem squareAndMultiplyLoop_eq {p : ℕ} (result base : ZMod p) (e : ℕ) :
    squareAndMultiplyLoop result base e = result * base ^ e := by
  induction e using Nat.strongRecOn generalizing result base with
  | ind e ih =>
    cases e with
    | zero =>
      simp [squareAndMultiplyLoop]
    | succ e' =>
      rw [squareAndMultiplyLoop]
      have hlt : (e' + 1) >>> 1 < e' + 1 := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        exact Nat.div_lt_self (Nat.succ_pos e') (by decide)
      rw [ih _ hlt, Nat.shiftRight_eq_div_pow, pow_one]
      have hdiv : e' + 1 = 2 * ((e' + 1) / 2) + (e' + 1) % 2 := (Nat.div_add_mod _ 2).symm
      by_cases hodd : (e' + 1) % 2 = 1
      · simp only [hodd, ↓reduceIte]
        conv_rhs => rw [hdiv, hodd, pow_add, pow_one, pow_mul]
        rw [sq]
        ring
      · have heven : (e' + 1) % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte]
        conv_rhs => rw [hdiv, heven, add_zero, pow_mul]
        rw [sq]

/-- **Correctness of repaired Algorithm 1** (`alg:GFp_exp_square_multiply`, `main.tex:349-364`):
for every modulus `p`, base `x : ZMod p`, and exponent `e : ℕ`, `squareAndMultiply x e = x ^ e`. -/
theorem squareAndMultiply_eq_pow {p : ℕ} (x : ZMod p) (e : ℕ) :
    squareAndMultiply x e = x ^ e := by
  unfold squareAndMultiply
  rw [squareAndMultiplyLoop_eq, one_mul]

/-- Evaluating the inverse power map via repaired Algorithm 1 matches `(powerMapPerm hd hcop).symm`.
-/
theorem squareAndMultiply_invExp_eq_symm {p d : ℕ} [Fact p.Prime]
    (hd : 0 < d) (hcop : d.Coprime (p - 1)) (x : ZMod p) :
    squareAndMultiply x (invExp p d) = (powerMapPerm hd hcop).symm x := by
  rw [squareAndMultiply_eq_pow, powerMapPerm_symm_apply]

/-- Natural-number modular version of repaired Algorithm 1, directly matching the `\Ensure`
postcondition `y = x ^ e mod p` of Algorithm 1 (`main.tex:354`). -/
def squareAndMultiplyNat (p x e : ℕ) : ℕ :=
  ZMod.val (squareAndMultiply (x : ZMod p) e)

/-- Exact equivalence between `squareAndMultiplyNat` and both `x ^ e % p` and upstream
`Turing.MultiTapeTM.powMod` from `CslibFrontier`. -/
theorem squareAndMultiplyNat_eq_powMod {p : ℕ} (hp : p ≠ 0) (x e : ℕ) :
    squareAndMultiplyNat p x e = Turing.MultiTapeTM.powMod p x e := by
  have : NeZero p := ⟨hp⟩
  unfold squareAndMultiplyNat
  rw [squareAndMultiply_eq_pow, ← Nat.cast_pow, ZMod.val_natCast,
    Turing.MultiTapeTM.powMod_of_ne_zero hp]

/-! ### Iteration and Multiplier Utilization Counts (`main.tex:347, 389, 395`) -/

/-- Number of while-loop iterations executed by Algorithm 1 on exponent `e`. -/
def squareAndMultiplyRounds : ℕ → ℕ
  | 0 => 0
  | e + 1 => 1 + squareAndMultiplyRounds ((e + 1) >>> 1)
termination_by e => e
decreasing_by
  rw [Nat.shiftRight_eq_div_pow, pow_one]
  exact Nat.div_lt_self (Nat.succ_pos e) (by decide)

/-- Number of active `result ← result * base` multiplications (Hamming weight / popcount of `e`)
executed by repaired Algorithm 1. -/
def squareAndMultiplyPopcount : ℕ → ℕ
  | 0 => 0
  | e + 1 => (if (e + 1) % 2 = 1 then 1 else 0) + squareAndMultiplyPopcount ((e + 1) >>> 1)
termination_by e => e
decreasing_by
  rw [Nat.shiftRight_eq_div_pow, pow_one]
  exact Nat.div_lt_self (Nat.succ_pos e) (by decide)

/-- Total modular multiplications in the 1-multiplier area-optimized realization of Algorithm 1
(`main.tex:347`): one squaring per round plus one multiplication per `1`-bit of `e`. -/
def squareAndMultiplySeqMuls (e : ℕ) : ℕ :=
  squareAndMultiplyRounds e + squareAndMultiplyPopcount e

/-- Number of rounds in which the `result * base` multiplier is idle in the 2-multiplier
latency-optimized realization of Algorithm 1 (`main.tex:347, 395`). -/
def squareAndMultiplyIdleRounds (e : ℕ) : ℕ :=
  squareAndMultiplyRounds e - squareAndMultiplyPopcount e

/-- The while-loop iteration count equals `Nat.size e` (the bit-length of `e`). -/
theorem squareAndMultiplyRounds_eq_size (e : ℕ) :
    squareAndMultiplyRounds e = Nat.size e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    cases e with
    | zero => simp [squareAndMultiplyRounds]
    | succ e' =>
      rw [squareAndMultiplyRounds]
      have hlt : (e' + 1) >>> 1 < e' + 1 := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        exact Nat.div_lt_self (Nat.succ_pos e') (by decide)
      rw [ih _ hlt, Nat.shiftRight_eq_div_pow, pow_one,
        size_eq_succ_div_two (Nat.succ_ne_zero e'), Nat.add_comm]

/-- **Round-count bound** (`main.tex:347`): for any `n`-bit exponent `e < 2 ^ n`, Algorithm 1
terminates in at most `n` rounds (`O(n)`). -/
theorem squareAndMultiplyRounds_le_of_lt_two_pow {e n : ℕ} (he : e < 2 ^ n) :
    squareAndMultiplyRounds e ≤ n := by
  rw [squareAndMultiplyRounds_eq_size]
  exact Nat.size_le.2 he

/-- The number of active multiplications never exceeds the number of rounds. -/
theorem squareAndMultiplyPopcount_le_rounds (e : ℕ) :
    squareAndMultiplyPopcount e ≤ squareAndMultiplyRounds e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    cases e with
    | zero => simp [squareAndMultiplyPopcount, squareAndMultiplyRounds]
    | succ e' =>
      rw [squareAndMultiplyPopcount, squareAndMultiplyRounds]
      have hlt : (e' + 1) >>> 1 < e' + 1 := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        exact Nat.div_lt_self (Nat.succ_pos e') (by decide)
      have := ih _ hlt
      split_ifs <;> omega

/-- Exact partition of 2-multiplier rounds into active multiply rounds and idle rounds
(`main.tex:395`). -/
theorem squareAndMultiplyPopcount_add_idle (e : ℕ) :
    squareAndMultiplyPopcount e + squareAndMultiplyIdleRounds e =
      squareAndMultiplyRounds e := by
  unfold squareAndMultiplyIdleRounds
  exact Nat.add_sub_of_le (squareAndMultiplyPopcount_le_rounds e)

/-- The 1-multiplier area-optimized realization uses at most `2 * n` modular multiplications for
any `n`-bit exponent `e < 2 ^ n` (`main.tex:347`). -/
theorem squareAndMultiplySeqMuls_le_two_mul {e n : ℕ} (he : e < 2 ^ n) :
    squareAndMultiplySeqMuls e ≤ 2 * n := by
  unfold squareAndMultiplySeqMuls
  have h1 := squareAndMultiplyRounds_le_of_lt_two_pow he
  have h2 := squareAndMultiplyPopcount_le_rounds e
  omega

/-! ### Formalization Note 1: Counterexamples to Literal `MSB` Test (`main.tex:358`) -/

/-- Literal dynamic-width `MSB` interpretation of Algorithm 1 (`main.tex:358`): for any positive
integer `e > 0`, its most significant bit at position `Nat.size e - 1` is always `1` (`true`),
so the branch always multiplies `result` by `base`. -/
def squareAndMultiplyMsbLoop {p : ℕ} (result base : ZMod p) : ℕ → ZMod p
  | 0 => result
  | e + 1 =>
    squareAndMultiplyMsbLoop
      (if (e + 1).testBit (Nat.size (e + 1) - 1) then result * base else result)
      (base * base)
      ((e + 1) >>> 1)
termination_by e => e
decreasing_by
  rw [Nat.shiftRight_eq_div_pow, pow_one]
  exact Nat.div_lt_self (Nat.succ_pos e) (by decide)

/-- Literal dynamic-width `MSB` version of Algorithm 1 (`main.tex:349-364`). -/
def squareAndMultiplyMsb {p : ℕ} (x : ZMod p) (e : ℕ) : ZMod p :=
  squareAndMultiplyMsbLoop 1 x e

private theorem testBit_size_sub_one {e : ℕ} (he : e ≠ 0) :
    e.testBit (Nat.size e - 1) = true := by
  have hpos : 0 < Nat.size e := Nat.size_pos.2 (Nat.pos_of_ne_zero he)
  have hge : 2 ^ (Nat.size e - 1) ≤ e := by
    by_contra hlt
    push Not at hlt
    have hle := Nat.size_le.2 hlt
    omega
  have hlt2 : e < 2 ^ Nat.size e := Nat.lt_size_self e
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdiv : e / 2 ^ (Nat.size e - 1) = 1 := by
    have h2 : 2 ^ Nat.size e = 2 ^ (Nat.size e - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    have hpos_pow : 0 < 2 ^ (Nat.size e - 1) := Nat.two_pow_pos _
    have hge1 : 1 ≤ e / 2 ^ (Nat.size e - 1) := (Nat.le_div_iff_mul_le hpos_pow).2 (by simpa)
    have hlt2' : e / 2 ^ (Nat.size e - 1) < 2 := (Nat.div_lt_iff_lt_mul hpos_pow).2 (by
      rw [mul_comm, ← h2]; exact hlt2)
    omega
  rw [hdiv]
  rfl

/-- Closed form of the dynamic-width `MSB` loop: because the highest set bit of every `e > 0`
is `1`, the loop computes `result * base ^ (2 ^ Nat.size e - 1)`. -/
theorem squareAndMultiplyMsbLoop_eq {p : ℕ} (result base : ZMod p) (e : ℕ) :
    squareAndMultiplyMsbLoop result base e = result * base ^ (2 ^ Nat.size e - 1) := by
  induction e using Nat.strongRecOn generalizing result base with
  | ind e ih =>
    cases e with
    | zero => simp [squareAndMultiplyMsbLoop]
    | succ e' =>
      rw [squareAndMultiplyMsbLoop]
      have hlt : (e' + 1) >>> 1 < e' + 1 := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        exact Nat.div_lt_self (Nat.succ_pos e') (by decide)
      simp only [testBit_size_sub_one (Nat.succ_ne_zero e'), ↓reduceIte]
      rw [ih _ hlt, Nat.shiftRight_eq_div_pow, pow_one]
      have hsz : Nat.size (e' + 1) = Nat.size ((e' + 1) / 2) + 1 :=
        size_eq_succ_div_two (Nat.succ_ne_zero e')
      have hexp : 2 ^ Nat.size (e' + 1) - 1 = 1 + 2 * (2 ^ Nat.size ((e' + 1) / 2) - 1) := by
        rw [hsz, pow_succ]
        have h1 : 1 ≤ 2 ^ Nat.size ((e' + 1) / 2) := Nat.one_le_two_pow
        omega
      rw [hexp, pow_add, pow_one, pow_mul, sq]
      ring

/-- Closed form of literal dynamic-width `MSB` Algorithm 1: it returns `x ^ (2 ^ Nat.size e - 1)`
instead of `x ^ e`. -/
theorem squareAndMultiplyMsb_eq {p : ℕ} (x : ZMod p) (e : ℕ) :
    squareAndMultiplyMsb x e = x ^ (2 ^ Nat.size e - 1) := by
  unfold squareAndMultiplyMsb
  rw [squareAndMultiplyMsbLoop_eq, one_mul]

/-- **Counterexample 1a (`main.tex:358`, dynamic-width `MSB`)**: over `ZMod 5` (prime), with
`x = 2` and `d_inv = 2`, literal Algorithm 1 with dynamic-width `MSB` outputs `3` instead of
`2 ^ 2 = 4`. -/
theorem squareAndMultiplyMsb_counterexample :
    Nat.Prime 5 ∧ squareAndMultiplyMsb (2 : ZMod 5) 2 ≠ (2 : ZMod 5) ^ 2 := by
  refine ⟨by decide, ?_⟩
  rw [squareAndMultiplyMsb_eq]
  have hsz : Nat.size 2 = 2 := by decide
  rw [hsz]
  decide

/-- Literal fixed-`n`-bit register `MSB` interpretation of Algorithm 1 (`main.tex:358`): tests
bit `n - 1` of the `n`-bit register holding `e` while shifting `e` right by 1. -/
def squareAndMultiplyFixedMsbLoop {p : ℕ} (n : ℕ) (result base : ZMod p) : ℕ → ZMod p
  | 0 => result
  | e + 1 =>
    squareAndMultiplyFixedMsbLoop n
      (if (e + 1).testBit (n - 1) then result * base else result)
      (base * base)
      ((e + 1) >>> 1)
termination_by e => e
decreasing_by
  rw [Nat.shiftRight_eq_div_pow, pow_one]
  exact Nat.div_lt_self (Nat.succ_pos e) (by decide)

/-- Literal fixed-`n`-bit register `MSB` version of Algorithm 1 (`main.tex:349-364`). -/
def squareAndMultiplyFixedMsb {p : ℕ} (n : ℕ) (x : ZMod p) (e : ℕ) : ZMod p :=
  squareAndMultiplyFixedMsbLoop n 1 x e

private theorem squareAndMultiplyFixedMsbLoop_of_lt {p : ℕ} {n : ℕ}
    (result base : ZMod p) {e : ℕ} (he : e < 2 ^ (n - 1)) :
    squareAndMultiplyFixedMsbLoop n result base e = result := by
  induction e using Nat.strongRecOn generalizing result base with
  | ind e ih =>
    cases e with
    | zero => rw [squareAndMultiplyFixedMsbLoop]
    | succ e' =>
      rw [squareAndMultiplyFixedMsbLoop]
      have hbit : (e' + 1).testBit (n - 1) = false := Nat.testBit_lt_two_pow he
      simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      have hlt : (e' + 1) >>> 1 < e' + 1 := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        exact Nat.div_lt_self (Nat.succ_pos e') (by decide)
      exact ih _ hlt result (base * base) (lt_trans hlt he)

/-- Closed form of fixed-`n`-bit register `MSB` Algorithm 1: for any positive bitwidth `n` and
`0 < e < 2 ^ n`, right-shifting forces bit `n - 1` to `false` on all iterations after the
first, so the algorithm returns either `x` or `1`. -/
theorem squareAndMultiplyFixedMsb_eq {p : ℕ} {n : ℕ} (hn : 0 < n) (x : ZMod p)
    {e : ℕ} (he0 : e ≠ 0) (he : e < 2 ^ n) :
    squareAndMultiplyFixedMsb n x e = if e.testBit (n - 1) then x else 1 := by
  cases e with
  | zero => exact absurd rfl he0
  | succ e' =>
    unfold squareAndMultiplyFixedMsb
    rw [squareAndMultiplyFixedMsbLoop]
    have hshift : (e' + 1) >>> 1 < 2 ^ (n - 1) := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
      have h2 : 2 ^ n = 2 ^ (n - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 (by rw [← h2]; exact he)
    rw [squareAndMultiplyFixedMsbLoop_of_lt _ _ hshift]
    split_ifs <;> simp

/-- **Counterexample 1b (`main.tex:358`, fixed-`n`-bit `MSB`)**: over `ZMod 5` (prime), for
every register bitwidth `n ≥ 2`, with `x = 2` and `d_inv = 2 < 2 ^ n`, literal Algorithm 1
with fixed-width `MSB` fails to compute `2 ^ 2 = 4`. -/
theorem squareAndMultiplyFixedMsb_counterexample {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime 5 ∧ squareAndMultiplyFixedMsb n (2 : ZMod 5) 2 ≠ (2 : ZMod 5) ^ 2 := by
  refine ⟨by decide, ?_⟩
  have hlt : 2 < 2 ^ n := by
    calc 2 < 4 := by decide
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  rw [squareAndMultiplyFixedMsb_eq (by omega) (2 : ZMod 5) (by decide) hlt]
  split_ifs <;> decide

end Papers.arxiv_2501_18780
