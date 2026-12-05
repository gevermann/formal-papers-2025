module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mućka, A. B. Romanowska, "Geometry of
   dyadic polygons I: the structure of dyadic triangles", arXiv:2510.05467v1,
   https://arxiv.org/abs/2510.05467v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dyadic Rationals, Dyadic Planes, and the Affine Group

This module sets up the foundational algebraic and geometric carriers used throughout the
formalization of *Geometry of dyadic polygons I: the structure of dyadic triangles*
(`arXiv:2510.05467v1`) under standard Lean axioms.

## Main declarations

- `DyadicRat`, `dyadicSubring`: the ring $\mathbb{D} = \mathbb{Z}[1/2] \le \mathbb{Q}$ of dyadic
  rationals realized via `Rat.subringInvPrime 2`, with `Invertible (2 : DyadicRat)`,
  `Archimedean DyadicRat`, embeddings `toRatHom` and `toRealHom`, dyadic powers `twoZpow`, and the
  unit characterization `isUnit_dyadicRat_iff` ($\pm 2^k$).
- `oddPartNat`, `oddPartInt`: the $2$-adic odd part on $\mathbb{N}$ and $\mathbb{Z}$, together with
  its multiplicativity and gcd invariance under $2$-power scaling.
- `DyadicVec`, `DyadicPlane`, `embedRat`, `embedReal`, `embedEuclid`: $n$-dimensional dyadic
  spaces $\mathbb{D}^n$, the dyadic plane $\mathbb{D}^2$, integral vectors (`IsIntegralVec`,
  `intVec`), and embeddings into $\mathbb{Q}^n$, $\mathbb{R}^n$, and Euclidean $\mathbb{R}^2$.
- `vecMulLinear`, `glToLinearEquiv`, `dyadicAffineOfMatrix`, `exists_gl_add_of_affineEquiv`:
  row-vector matrix action (`Matrix.vecMul`), equivalence with $\mathrm{GL}(n, \mathbb{D})$,
  description of the affine automorphism group $\mathrm{GA}(n, \mathbb{D})$ as $x \mapsto x M + b$
  with $\det M = \pm 2^k$, and helpers `mkMat2` and `mkGL2`.

## Source correspondence

- `AMAR1_GDPI_ArXiv.tex` (`S:2`, `S:2.1`, `S:Triangles`):
  ring $\mathbb{D} = \mathbb{Z}[1/2]$, dyadic spaces $\mathbb{D}^n$, $\mathrm{GL}(n, \mathbb{D})$
  determinant characterization $\pm 2^k$, and row-vector affine group $\mathrm{GA}(n, \mathbb{D})$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_05467

/-! ## The Dyadic Ring $\mathbb{D} = \mathbb{Z}[1/2]$ -/

/-- The subring $\mathbb{D} = \mathbb{Z}[1/2] \le \mathbb{Q}$ of dyadic rational numbers. -/
abbrev dyadicSubring : Subring ℚ := Rat.subringInvPrime 2

/-- The ring $\mathbb{D} = \mathbb{Z}[1/2]$ of dyadic rational numbers. -/
abbrev DyadicRat : Type := ↥(Rat.subringInvPrime 2)

/-- The element $2 \in \mathbb{D}$ is invertible in `DyadicRat`, with inverse $1/2$. -/
scoped instance instInvertibleTwoDyadicRat : Invertible (2 : DyadicRat) where
  invOf := ⟨1 / 2, Rat.half_mem_subringInvPrime_two⟩
  invOf_mul_self := Subtype.ext (by change (1 / 2 : ℚ) * (2 : ℚ) = 1; norm_num)
  mul_invOf_self := Subtype.ext (by change (2 : ℚ) * (1 / 2 : ℚ) = 1; norm_num)

/-- The dyadic ring `DyadicRat` is Archimedean as an ordered subring of $\mathbb{Q}$. -/
scoped instance instArchimedeanDyadicRat : Archimedean DyadicRat where
  arch x _ hy := by
    obtain ⟨n, hn⟩ := Archimedean.arch (x : ℚ) hy
    exact ⟨n, hn⟩

/-- Canonical ring embedding `DyadicRat →+* ℚ`. -/
def toRatHom : DyadicRat →+* ℚ := (Rat.subringInvPrime 2).subtype

/-- Definitional formula for `toRatHom`. -/
theorem toRatHom_def : toRatHom = (Rat.subringInvPrime 2).subtype := rfl

/-- Applying `toRatHom` coincides with subtype coercion to $\mathbb{Q}$. -/
@[simp] theorem coe_toRatHom (d : DyadicRat) : toRatHom d = (d : ℚ) := rfl

/-- Coercion from `DyadicRat` to $\mathbb{Q}$ is injective. -/
theorem toRat_injective : Function.Injective (fun d : DyadicRat ↦ (d : ℚ)) := Subtype.coe_injective

/-- Coercion from `DyadicRat` to $\mathbb{Q}$ is strictly monotone. -/
theorem toRat_strictMono : StrictMono (fun d : DyadicRat ↦ (d : ℚ)) := fun _ _ h ↦ h

/-- Canonical ring homomorphism `DyadicRat →+* ℝ`. -/
noncomputable def toRealHom : DyadicRat →+* ℝ := (Rat.castHom ℝ).comp toRatHom

/-- Definitional formula for `toRealHom`. -/
theorem toRealHom_def : toRealHom = (Rat.castHom ℝ).comp toRatHom := rfl

/-- Evaluating `toRealHom` casts the underlying rational number to $\mathbb{R}$. -/
@[simp] theorem toRealHom_apply (d : DyadicRat) : toRealHom d = ((d : ℚ) : ℝ) := rfl

/-- The ring homomorphism `toRealHom` is injective. -/
theorem toRealHom_injective : Function.Injective toRealHom :=
  Rat.cast_injective.comp toRat_injective

/-- The ring homomorphism `toRealHom` is strictly monotone. -/
theorem toRealHom_strictMono : StrictMono toRealHom := fun _ _ h ↦ Rat.cast_strictMono h

/-- The element $1/2 \in \mathbb{D}$. -/
def half : DyadicRat := ⟨1 / 2, Rat.half_mem_subringInvPrime_two⟩

/-- Definitional formula for `half`. -/
theorem half_def : half = ⟨1 / 2, Rat.half_mem_subringInvPrime_two⟩ := rfl

/-- Underlying rational value of `half`. -/
@[simp] theorem half_coe : (half : ℚ) = 1 / 2 := rfl

/-- Image of `half` in $\mathbb{R}$ under `toRealHom`. -/
theorem toRealHom_half : toRealHom half = (1 / 2 : ℝ) := by norm_num

/-- Product of `2` and `half` in `DyadicRat`. -/
@[simp] theorem two_mul_half : (2 : DyadicRat) * half = 1 :=
  Subtype.ext (by change (2 : ℚ) * (1 / 2 : ℚ) = 1; norm_num)

/-- Product of `half` and `2` in `DyadicRat`. -/
@[simp] theorem half_mul_two : half * (2 : DyadicRat) = 1 :=
  Subtype.ext (by change (1 / 2 : ℚ) * (2 : ℚ) = 1; norm_num)

/-- Sum of `half` and `half` in `DyadicRat`. -/
@[simp] theorem half_add_half : half + half = 1 :=
  Subtype.ext (by change (1 / 2 : ℚ) + (1 / 2 : ℚ) = 1; norm_num)

/-- Every integer power $2^k$ ($k \in \mathbb{Z}$) lies in `Rat.subringInvPrime 2`. -/
theorem two_zpow_mem_dyadicRat (k : ℤ) : (2 : ℚ) ^ k ∈ Rat.subringInvPrime 2 := by
  cases k with
  | ofNat n =>
    change (2 : ℚ) ^ (n : ℤ) ∈ Rat.subringInvPrime 2
    rw [zpow_natCast, show (2 : ℚ) ^ n = ((2 ^ n : ℕ) : ℚ) by norm_cast]
    exact natCast_mem (Rat.subringInvPrime 2) (2 ^ n)
  | negSucc n =>
    rw [zpow_negSucc]
    have hmem := Rat.inv_natCast_pow_mem_addSubgroupInvPrime Nat.prime_two (n + 1)
    rw [Rat.mem_addSubgroupInvPrimes] at hmem
    simpa [Rat.mem_subringInvPrimes] using hmem

/-- The dyadic power $2^k \in \mathbb{D}$ for $k \in \mathbb{Z}$. -/
def twoZpow (k : ℤ) : DyadicRat := ⟨(2 : ℚ) ^ k, two_zpow_mem_dyadicRat k⟩

/-- Definitional formula for `twoZpow`. -/
theorem twoZpow_def (k : ℤ) : twoZpow k = ⟨(2 : ℚ) ^ k, two_zpow_mem_dyadicRat k⟩ := rfl

/-- Underlying rational value of `twoZpow k`. -/
@[simp, grind =] theorem twoZpow_coe (k : ℤ) : (twoZpow k : ℚ) = (2 : ℚ) ^ k := rfl

/-- Image of `twoZpow k` in $\mathbb{R}$ under `toRealHom`. -/
theorem toRealHom_twoZpow (k : ℤ) : toRealHom (twoZpow k) = (2 : ℝ) ^ k := by
  simp [toRealHom_apply]

/-- `twoZpow 0 = 1`. -/
@[simp] theorem twoZpow_zero : twoZpow 0 = 1 :=
  Subtype.ext (by change (2 : ℚ) ^ (0 : ℤ) = 1; norm_num)

/-- `twoZpow 1 = 2`. -/
@[simp] theorem twoZpow_one : twoZpow 1 = 2 :=
  Subtype.ext (by change (2 : ℚ) ^ (1 : ℤ) = 2; norm_num)

/-- `twoZpow (-1) = half`. -/
@[simp] theorem twoZpow_neg_one : twoZpow (-1) = half :=
  Subtype.ext (by change (2 : ℚ) ^ (-1 : ℤ) = 1 / 2; norm_num)

/-- `twoZpow` on a natural number exponent agrees with `(2 : DyadicRat) ^ n`. -/
theorem twoZpow_natCast (n : ℕ) : twoZpow (n : ℤ) = (2 : DyadicRat) ^ n :=
  Subtype.ext (by change (2 : ℚ) ^ (n : ℤ) = (2 : ℚ) ^ n; rw [zpow_natCast])

/-- `twoZpow` converts integer addition into multiplication in `DyadicRat`. -/
theorem twoZpow_add (m n : ℤ) : twoZpow (m + n) = twoZpow m * twoZpow n :=
  Subtype.ext (by simp [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)])

/-- Multiplying `twoZpow (-k)` by `twoZpow k` yields `1`. -/
@[simp] theorem twoZpow_neg_mul_self (k : ℤ) : twoZpow (-k) * twoZpow k = 1 :=
  Subtype.ext (by simp [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero k (by norm_num : (2 : ℚ) ≠ 0))])

/-- Multiplying `twoZpow k` by `twoZpow (-k)` yields `1`. -/
@[simp] theorem twoZpow_self_mul_neg (k : ℤ) : twoZpow k * twoZpow (-k) = 1 := by
  rw [mul_comm, twoZpow_neg_mul_self]

/-- Every integer power `twoZpow k` is a unit in `DyadicRat`. -/
theorem isUnit_twoZpow (k : ℤ) : IsUnit (twoZpow k) :=
  ⟨⟨twoZpow k, twoZpow (-k), twoZpow_self_mul_neg k, twoZpow_neg_mul_self k⟩, rfl⟩

/-- Every integer power `twoZpow k` is strictly positive in `DyadicRat`. -/
theorem twoZpow_pos (k : ℤ) : (0 : DyadicRat) < twoZpow k :=
  zpow_pos (by norm_num : (0 : ℚ) < 2) k

/-- A rational number $q \in \mathbb{Q}$ belongs to $\mathbb{D}$ if and only if $q = a / 2^k$
for some $a \in \mathbb{Z}$ and $k \in \mathbb{N}$. -/
theorem mem_dyadicRat_iff_exists_div_pow {q : ℚ} :
    q ∈ Rat.subringInvPrime 2 ↔ ∃ (a : ℤ) (k : ℕ), q = (a : ℚ) / (2 : ℚ) ^ k := by
  change q ∈ Rat.addSubgroupInvPrime 2 ↔ _
  rw [Rat.mem_addSubgroupInvPrime_iff_exists_div_pow Nat.prime_two]
  norm_num

/-- Every element of `DyadicRat` can be written in $\mathbb{Q}$ as $a / 2^k$ for some
$a \in \mathbb{Z}$ and $k \in \mathbb{N}$. -/
theorem exists_int_div_two_pow (d : DyadicRat) :
    ∃ (a : ℤ) (k : ℕ), (d : ℚ) = (a : ℚ) / (2 : ℚ) ^ k :=
  mem_dyadicRat_iff_exists_div_pow.mp d.2

/-- Every element of `DyadicRat` clears its denominator to an integer after multiplication by
$2^k$ for some $k \in \mathbb{N}$. -/
theorem exists_int_mul_two_pow (d : DyadicRat) :
    ∃ (k : ℕ) (a : ℤ), d * (2 : DyadicRat) ^ k = (a : DyadicRat) := by
  obtain ⟨a, k, hd⟩ := exists_int_div_two_pow d
  refine ⟨k, a, Subtype.ext ?_⟩
  change (d : ℚ) * (2 : ℚ) ^ k = (a : ℚ)
  rw [hd, div_mul_cancel₀ _ (pow_ne_zero k (by norm_num : (2 : ℚ) ≠ 0))]

/-- An element $d \in \mathbb{D}$ is a unit if and only if $d = \pm 2^k$ for some
$k \in \mathbb{Z}$. -/
theorem isUnit_dyadicRat_iff (d : DyadicRat) :
    IsUnit d ↔ ∃ k : ℤ, (d : ℚ) = (2 : ℚ) ^ k ∨ (d : ℚ) = -((2 : ℚ) ^ k) := by
  constructor
  · rintro ⟨u, hu⟩
    have hmul : (d : ℚ) * (↑(u⁻¹) : DyadicRat) = 1 :=
      congrArg (fun x : DyadicRat ↦ (x : ℚ)) (show d * (↑(u⁻¹) : DyadicRat) = 1 by
        rw [← hu]; exact u.mul_inv)
    obtain ⟨a, k, ha⟩ := exists_int_div_two_pow d
    obtain ⟨b, l, hb⟩ := exists_int_div_two_pow (↑(u⁻¹) : DyadicRat)
    have hrat : (a : ℚ) * (b : ℚ) = (2 : ℚ) ^ (k + l) := by
      rw [ha, hb, div_mul_div_comm, ← pow_add] at hmul
      exact (div_eq_one_iff_eq (pow_ne_zero (k + l) (by norm_num))).mp hmul
    have hint : a * b = (2 : ℤ) ^ (k + l) := by exact_mod_cast hrat
    have hnat : a.natAbs * b.natAbs = 2 ^ (k + l) := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hint
    obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨b.natAbs, hnat.symm⟩
    refine ⟨(r : ℤ) - (k : ℤ), ?_⟩
    rcases Int.natAbs_eq a with ha_pos | ha_neg
    · left
      have ha2 : a = (2 : ℤ) ^ r := by rw [ha_pos, hr]; norm_cast
      rw [ha, ha2]; push_cast
      rw [← zpow_natCast (2 : ℚ) r, ← zpow_natCast (2 : ℚ) k,
        zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
    · right
      have ha2 : a = -((2 : ℤ) ^ r) := by
        have hneg : -a = (a.natAbs : ℤ) := by linarith
        rw [← neg_neg a, hneg, hr]; norm_cast
      rw [ha, ha2]; push_cast
      rw [neg_div, ← zpow_natCast (2 : ℚ) r, ← zpow_natCast (2 : ℚ) k,
        zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
  · rintro ⟨k, hk | hk⟩
    · rw [show d = twoZpow k from Subtype.ext hk]; exact isUnit_twoZpow k
    · rw [show d = -twoZpow k from Subtype.ext hk]; exact (isUnit_twoZpow k).neg

private theorem two_zpow_lt_one_of_neg {k : ℤ} (hk : k < 0) : (2 : ℚ) ^ k < 1 := by
  cases k with
  | ofNat n => exact absurd hk (Int.natCast_nonneg n).not_gt
  | negSucc n =>
    rw [zpow_negSucc]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n))

/-- An integer $z \in \mathbb{Z}$ is a unit in `DyadicRat` if and only if $|z| = 2^k$ for some
$k \in \mathbb{N}$. -/
theorem isUnit_intCast_dyadicRat_iff (z : ℤ) :
    IsUnit (z : DyadicRat) ↔ ∃ k : ℕ, z.natAbs = 2 ^ k := by
  constructor
  · intro hz
    obtain ⟨k, hk⟩ := (isUnit_dyadicRat_iff (z : DyadicRat)).mp hz
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ k := zpow_pos (by norm_num) k
    have habs : (z.natAbs : ℚ) = (2 : ℚ) ^ k := by
      rcases hk with hk | hk
      · have hq : (z : ℚ) = (2 : ℚ) ^ k := by simpa using hk
        have hzn : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (by exact_mod_cast (hq ▸ h2pos).le)
        rw [← Int.cast_natCast, hzn, hq]
      · have hq : (z : ℚ) = -((2 : ℚ) ^ k) := by simpa using hk
        have hzn : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (by
          exact_mod_cast show (z : ℚ) ≤ 0 by linarith)
        rw [← Int.cast_natCast, hzn, Int.cast_neg, hq, neg_neg]
    have hne : z.natAbs ≠ 0 := fun h0 ↦ by
      simp only [h0, Nat.cast_zero] at habs; exact (zpow_ne_zero k (by norm_num)) habs.symm
    have hk0 : 0 ≤ k := by
      by_contra hlt
      have hlt1 : (2 : ℚ) ^ k < 1 := two_zpow_lt_one_of_neg (not_le.mp hlt)
      have hge1 : (1 : ℚ) ≤ (z.natAbs : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      linarith
    refine ⟨k.toNat, ?_⟩
    exact_mod_cast (show (z.natAbs : ℚ) = ((2 ^ k.toNat : ℕ) : ℚ) by
      rw [habs, ← Int.toNat_of_nonneg hk0, zpow_natCast]; norm_cast)
  · rintro ⟨k, hk⟩
    refine (isUnit_dyadicRat_iff (z : DyadicRat)).mpr ⟨(k : ℤ), ?_⟩
    rcases Int.natAbs_eq z with hz | hz
    · left; change (z : ℚ) = (2 : ℚ) ^ (k : ℤ); rw [hz, hk]; norm_cast
    · right
      have hz' : z = -((2 ^ k : ℕ) : ℤ) := by omega
      change (z : ℚ) = -((2 : ℚ) ^ (k : ℤ)); rw [hz']; norm_cast

/-! ## 2-Adic Odd Parts on $\mathbb{N}$ and $\mathbb{Z}$ -/

/-- The $2$-adic odd part of a natural number $n$, obtained by dividing out all factors of $2$
when $n \neq 0$, and returning $0$ for $n = 0$. -/
def oddPartNat (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else if 2 ∣ n then oddPartNat (n / 2) else n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- The $2$-adic odd part of $0$ is $0$. -/
@[simp] theorem oddPartNat_zero : oddPartNat 0 = 0 := by simp [oddPartNat]

private theorem oddPartNat_of_ne_zero_of_dvd {n : ℕ} (hn : n ≠ 0) (hd : 2 ∣ n) :
    oddPartNat n = oddPartNat (n / 2) := by
  rw [oddPartNat]; split_ifs <;> first | contradiction | rfl

private theorem oddPartNat_of_not_dvd {n : ℕ} (hd : ¬ 2 ∣ n) : oddPartNat n = n := by
  have hn : n ≠ 0 := fun h ↦ hd (by simp [h])
  rw [oddPartNat]; split_ifs <;> first | contradiction | rfl

/-- For every $n > 0$, `oddPartNat n` is strictly positive. -/
theorem oddPartNat_pos {n : ℕ} (hn : 0 < n) : 0 < oddPartNat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : 2 ∣ n
    · rw [oddPartNat_of_ne_zero_of_dvd hn.ne' hd]
      exact ih (n / 2) (Nat.div_lt_self hn (by decide))
        (Nat.div_pos (Nat.le_of_dvd hn hd) (by decide))
    · rw [oddPartNat_of_not_dvd hd]; exact hn

/-- For every $n > 0$, `oddPartNat n` is odd. -/
theorem oddPartNat_odd {n : ℕ} (hn : 0 < n) : Odd (oddPartNat n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : 2 ∣ n
    · rw [oddPartNat_of_ne_zero_of_dvd hn.ne' hd]
      exact ih (n / 2) (Nat.div_lt_self hn (by decide))
        (Nat.div_pos (Nat.le_of_dvd hn hd) (by decide))
    · rw [oddPartNat_of_not_dvd hd]; exact Nat.odd_iff.mpr (by omega)

/-- For every $n \in \mathbb{N}$, `oddPartNat n` divides $n$. -/
theorem oddPartNat_dvd (n : ℕ) : oddPartNat n ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn; · simp
    by_cases hd : 2 ∣ n
    · rw [oddPartNat_of_ne_zero_of_dvd hn hd]
      exact dvd_trans (ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)))
        (Nat.div_dvd_of_dvd hd)
    · rw [oddPartNat_of_not_dvd hd]

/-- Every $n \in \mathbb{N}$ factors as $2^k \cdot \mathrm{oddPartNat}(n)$ for some
$k \in \mathbb{N}$. -/
theorem exists_two_pow_mul_oddPartNat (n : ℕ) : ∃ k : ℕ, n = 2 ^ k * oddPartNat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn; · exact ⟨0, by simp⟩
    by_cases hd : 2 ∣ n
    · obtain ⟨k, hk⟩ := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      refine ⟨k + 1, ?_⟩
      rw [oddPartNat_of_ne_zero_of_dvd hn hd, pow_succ', mul_assoc, ← hk, Nat.mul_div_cancel' hd]
    · exact ⟨0, by rw [oddPartNat_of_not_dvd hd, pow_zero, one_mul]⟩

/-- `oddPartNat` is invariant under multiplication by $2$. -/
@[simp] theorem oddPartNat_two_mul {n : ℕ} : oddPartNat (2 * n) = oddPartNat n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [oddPartNat_of_ne_zero_of_dvd (by positivity) (dvd_mul_right 2 n),
    Nat.mul_div_cancel_left n (by decide)]

/-- `oddPartNat` is invariant under multiplication by $2^k$. -/
@[simp] theorem oddPartNat_two_pow_mul (k n : ℕ) : oddPartNat (2 ^ k * n) = oddPartNat n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, oddPartNat_two_mul, ih]

/-- For an odd natural number $n$, `oddPartNat n = n`. -/
theorem oddPartNat_eq_self_of_odd {n : ℕ} (hn : Odd n) : oddPartNat n = n :=
  oddPartNat_of_not_dvd (by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hn)

/-- `oddPartNat` is multiplicative on $\mathbb{N}$. -/
theorem oddPartNat_mul (a b : ℕ) : oddPartNat (a * b) = oddPartNat a * oddPartNat b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  obtain ⟨k, hk⟩ := exists_two_pow_mul_oddPartNat a
  obtain ⟨l, hl⟩ := exists_two_pow_mul_oddPartNat b
  have hmul : a * b = 2 ^ (k + l) * (oddPartNat a * oddPartNat b) := by
    calc a * b = (2 ^ k * oddPartNat a) * (2 ^ l * oddPartNat b) := by rw [← hk, ← hl]
      _ = 2 ^ (k + l) * (oddPartNat a * oddPartNat b) := by rw [pow_add]; ring
  rw [hmul, oddPartNat_two_pow_mul]
  exact oddPartNat_eq_self_of_odd
    ((oddPartNat_odd (Nat.pos_of_ne_zero ha)).mul (oddPartNat_odd (Nat.pos_of_ne_zero hb)))

/-- `oddPartNat` commutes with `Nat.gcd`. -/
theorem oddPartNat_gcd_eq_gcd_oddPartNat (a b : ℕ) :
    oddPartNat (Nat.gcd a b) = Nat.gcd (oddPartNat a) (oddPartNat b) := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  have hodd_g : Odd (oddPartNat (Nat.gcd a b)) := oddPartNat_odd hg_pos
  have hodd_d : Odd (Nat.gcd (oddPartNat a) (oddPartNat b)) :=
    (oddPartNat_odd (Nat.pos_of_ne_zero ha)).of_dvd_nat (Nat.gcd_dvd_left _ _)
  obtain ⟨k, hk⟩ := exists_two_pow_mul_oddPartNat a
  obtain ⟨l, hl⟩ := exists_two_pow_mul_oddPartNat b
  obtain ⟨r, hr⟩ := exists_two_pow_mul_oddPartNat (Nat.gcd a b)
  have hga : oddPartNat (Nat.gcd a b) ∣ oddPartNat a := by
    have h1 : oddPartNat (Nat.gcd a b) ∣ 2 ^ k * oddPartNat a := by
      rw [← hk]; exact dvd_trans (oddPartNat_dvd _) (Nat.gcd_dvd_left a b)
    exact ((Nat.coprime_two_right.mpr hodd_g).pow_right k).dvd_of_dvd_mul_left h1
  have hgb : oddPartNat (Nat.gcd a b) ∣ oddPartNat b := by
    have h1 : oddPartNat (Nat.gcd a b) ∣ 2 ^ l * oddPartNat b := by
      rw [← hl]; exact dvd_trans (oddPartNat_dvd _) (Nat.gcd_dvd_right a b)
    exact ((Nat.coprime_two_right.mpr hodd_g).pow_right l).dvd_of_dvd_mul_left h1
  have hdg : Nat.gcd (oddPartNat a) (oddPartNat b) ∣ oddPartNat (Nat.gcd a b) := by
    have hd1 : Nat.gcd (oddPartNat a) (oddPartNat b) ∣ Nat.gcd a b :=
      Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (oddPartNat_dvd a))
        (dvd_trans (Nat.gcd_dvd_right _ _) (oddPartNat_dvd b))
    rw [hr] at hd1
    exact ((Nat.coprime_two_right.mpr hodd_d).pow_right r).dvd_of_dvd_mul_left hd1
  exact Nat.dvd_antisymm (Nat.dvd_gcd hga hgb) hdg

/-- The $2$-adic odd part of an integer $z \in \mathbb{Z}$, defined as `oddPartNat z.natAbs`. -/
def oddPartInt (z : ℤ) : ℕ := oddPartNat z.natAbs

/-- Definitional formula for `oddPartInt`. -/
theorem oddPartInt_def (z : ℤ) : oddPartInt z = oddPartNat z.natAbs := rfl

/-- `oddPartInt 0 = 0`. -/
@[simp] theorem oddPartInt_zero : oddPartInt 0 = 0 := by simp [oddPartInt]

/-- For $z \neq 0$, `oddPartInt z` is strictly positive. -/
theorem oddPartInt_pos {z : ℤ} (hz : z ≠ 0) : 0 < oddPartInt z :=
  oddPartNat_pos (Int.natAbs_pos.mpr hz)

/-- For $z \neq 0$, `oddPartInt z` is odd. -/
theorem oddPartInt_odd {z : ℤ} (hz : z ≠ 0) : Odd (oddPartInt z) :=
  oddPartNat_odd (Int.natAbs_pos.mpr hz)

/-- `oddPartInt` is invariant under negation. -/
@[simp] theorem oddPartInt_neg (z : ℤ) : oddPartInt (-z) = oddPartInt z := by simp [oddPartInt]

/-- `oddPartInt` is invariant under multiplication by $2$. -/
@[simp] theorem oddPartInt_two_mul (z : ℤ) : oddPartInt (2 * z) = oddPartInt z := by
  rw [oddPartInt, Int.natAbs_mul]
  change oddPartNat (2 * z.natAbs) = oddPartNat z.natAbs
  exact oddPartNat_two_mul

/-- `oddPartInt` is invariant under multiplication by $2^k$. -/
@[simp] theorem oddPartInt_two_pow_mul (k : ℕ) (z : ℤ) :
    oddPartInt ((2 : ℤ) ^ k * z) = oddPartInt z := by
  rw [oddPartInt, Int.natAbs_mul, Int.natAbs_pow]
  change oddPartNat (2 ^ k * z.natAbs) = oddPartNat z.natAbs
  exact oddPartNat_two_pow_mul k z.natAbs

/-- Every $z \in \mathbb{Z}$ equals $\pm 2^k \cdot \mathrm{oddPartInt}(z)$ for some
$k \in \mathbb{N}$. -/
theorem exists_pm_two_pow_mul_oddPartInt (z : ℤ) :
    ∃ k : ℕ, z = (2 : ℤ) ^ k * (oddPartInt z : ℤ) ∨ z = -((2 : ℤ) ^ k * (oddPartInt z : ℤ)) := by
  obtain ⟨k, hk⟩ := exists_two_pow_mul_oddPartNat z.natAbs
  refine ⟨k, ?_⟩
  have hk_int : (z.natAbs : ℤ) = (2 : ℤ) ^ k * (oddPartInt z : ℤ) := by exact_mod_cast hk
  rcases Int.natAbs_eq z with h | h
  · exact Or.inl (h.trans hk_int)
  · exact Or.inr (h.trans (congrArg Neg.neg hk_int))

/-- The odd part of `Int.gcd a b` is invariant under scaling $a$ and $b$ independently by
powers of $2$. -/
theorem oddPartNat_intGcd_two_pow_mul (k l : ℕ) (a b : ℤ) :
    oddPartNat (Int.gcd ((2 : ℤ) ^ k * a) ((2 : ℤ) ^ l * b)) = oddPartNat (Int.gcd a b) := by
  simp only [Int.gcd, oddPartNat_gcd_eq_gcd_oddPartNat]
  rw [← oddPartInt_def, ← oddPartInt_def, oddPartInt_two_pow_mul, oddPartInt_two_pow_mul]
  rfl

/-- The odd part of `Int.gcd a b` is invariant under scaling both $a$ and $b$ by $2^k$. -/
theorem oddPartNat_intGcd_two_pow_mul_same (k : ℕ) (a b : ℤ) :
    oddPartNat (Int.gcd ((2 : ℤ) ^ k * a) ((2 : ℤ) ^ k * b)) = oddPartNat (Int.gcd a b) :=
  oddPartNat_intGcd_two_pow_mul k k a b

/-! ## Dyadic Spaces, Embeddings, and the Affine Group $\mathrm{GA}(n, \mathbb{D})$ -/

/-- The $n$-dimensional dyadic space $\mathbb{D}^n$. -/
abbrev DyadicVec (n : ℕ) : Type := Fin n → DyadicRat

/-- The dyadic plane $\mathbb{D}^2$. -/
abbrev DyadicPlane : Type := Fin 2 → DyadicRat

/-- Construct a point $(x, y) \in \mathbb{D}^2$ in the dyadic plane. -/
def mkVec2 (x y : DyadicRat) : DyadicPlane := fun i ↦ if i = 0 then x else y

/-- Definitional formula for `mkVec2`. -/
theorem mkVec2_def (x y : DyadicRat) : mkVec2 x y = fun i ↦ if i = 0 then x else y := rfl

/-- First coordinate of `mkVec2 x y`. -/
@[simp] theorem mkVec2_zero (x y : DyadicRat) : mkVec2 x y 0 = x := rfl

/-- Second coordinate of `mkVec2 x y`. -/
@[simp] theorem mkVec2_one (x y : DyadicRat) : mkVec2 x y 1 = y := rfl

/-- Canonical embedding $\mathbb{D}^n \hookrightarrow \mathbb{Q}^n$. -/
def embedRat (n : ℕ) (x : DyadicVec n) : Fin n → ℚ := fun i ↦ (x i : ℚ)

/-- Definitional formula for `embedRat`. -/
theorem embedRat_def (n : ℕ) (x : DyadicVec n) : embedRat n x = fun i ↦ (x i : ℚ) := rfl

/-- Coordinatewise evaluation of `embedRat`. -/
@[simp] theorem embedRat_apply (n : ℕ) (x : DyadicVec n) (i : Fin n) :
    embedRat n x i = (x i : ℚ) := rfl

/-- `embedRat n` is injective. -/
theorem embedRat_injective (n : ℕ) : Function.Injective (embedRat n) := fun _ _ h ↦ by
  ext i; exact congrFun h i

/-- `embedRat n` preserves zero. -/
@[simp] theorem embedRat_zero (n : ℕ) : embedRat n 0 = 0 := rfl

/-- `embedRat n` is additive. -/
@[simp] theorem embedRat_add (n : ℕ) (x y : DyadicVec n) :
    embedRat n (x + y) = embedRat n x + embedRat n y := rfl

/-- `embedRat n` preserves subtraction. -/
@[simp] theorem embedRat_sub (n : ℕ) (x y : DyadicVec n) :
    embedRat n (x - y) = embedRat n x - embedRat n y := rfl

/-- `embedRat n` preserves negation. -/
@[simp] theorem embedRat_neg (n : ℕ) (x : DyadicVec n) : embedRat n (-x) = -embedRat n x := rfl

/-- `embedRat n` preserves scalar multiplication. -/
@[simp] theorem embedRat_smul (n : ℕ) (c : DyadicRat) (x : DyadicVec n) :
    embedRat n (c • x) = (c : ℚ) • embedRat n x := rfl

/-- `embedRat n` preserves `AffineMap.lineMap`. -/
@[simp] theorem embedRat_lineMap (n : ℕ) (x y : DyadicVec n) (c : DyadicRat) :
    embedRat n (AffineMap.lineMap x y c) =
      AffineMap.lineMap (embedRat n x) (embedRat n y) (c : ℚ) := by
  ext i; simp [AffineMap.lineMap_apply_module]

/-- Canonical embedding $\mathbb{D}^n \hookrightarrow \mathbb{R}^n$. -/
noncomputable def embedReal (n : ℕ) (x : DyadicVec n) : Fin n → ℝ := fun i ↦ toRealHom (x i)

/-- Definitional formula for `embedReal`. -/
theorem embedReal_def (n : ℕ) (x : DyadicVec n) : embedReal n x = fun i ↦ toRealHom (x i) := rfl

/-- Coordinatewise evaluation of `embedReal`. -/
@[simp] theorem embedReal_apply (n : ℕ) (x : DyadicVec n) (i : Fin n) :
    embedReal n x i = toRealHom (x i) := rfl

/-- `embedReal n` is injective. -/
theorem embedReal_injective (n : ℕ) : Function.Injective (embedReal n) := fun _ _ h ↦ by
  ext i; exact Rat.cast_injective (congrFun h i)

/-- `embedReal n` preserves zero. -/
@[simp] theorem embedReal_zero (n : ℕ) : embedReal n 0 = 0 := by ext i; simp

/-- `embedReal n` is additive. -/
@[simp] theorem embedReal_add (n : ℕ) (x y : DyadicVec n) :
    embedReal n (x + y) = embedReal n x + embedReal n y := by ext i; simp

/-- `embedReal n` preserves subtraction. -/
@[simp] theorem embedReal_sub (n : ℕ) (x y : DyadicVec n) :
    embedReal n (x - y) = embedReal n x - embedReal n y := by ext i; simp

/-- `embedReal n` preserves negation. -/
@[simp] theorem embedReal_neg (n : ℕ) (x : DyadicVec n) : embedReal n (-x) = -embedReal n x := by
  ext i; simp

/-- `embedReal n` preserves scalar multiplication. -/
@[simp] theorem embedReal_smul (n : ℕ) (c : DyadicRat) (x : DyadicVec n) :
    embedReal n (c • x) = toRealHom c • embedReal n x := by ext i; simp

/-- `embedReal n` preserves `AffineMap.lineMap`. -/
@[simp] theorem embedReal_lineMap (n : ℕ) (x y : DyadicVec n) (c : DyadicRat) :
    embedReal n (AffineMap.lineMap x y c) =
      AffineMap.lineMap (embedReal n x) (embedReal n y) (toRealHom c) := by
  ext i; simp [AffineMap.lineMap_apply_module]

/-- Canonical embedding of `DyadicPlane` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def embedEuclid (x : DyadicPlane) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (embedReal 2 x)

/-- Definitional formula for `embedEuclid`. -/
theorem embedEuclid_def (x : DyadicPlane) :
    embedEuclid x = (WithLp.equiv 2 (Fin 2 → ℝ)).symm (embedReal 2 x) := rfl

/-- Coordinatewise evaluation of `embedEuclid`. -/
@[simp] theorem embedEuclid_apply (x : DyadicPlane) (i : Fin 2) :
    embedEuclid x i = toRealHom (x i) := rfl

/-- `embedEuclid` is injective. -/
theorem embedEuclid_injective : Function.Injective embedEuclid := fun _ _ h ↦
  embedReal_injective 2 ((WithLp.equiv 2 (Fin 2 → ℝ)).symm.injective h)

/-- `embedEuclid` preserves zero. -/
@[simp] theorem embedEuclid_zero : embedEuclid 0 = 0 := by ext i; simp

/-- `embedEuclid` is additive. -/
@[simp] theorem embedEuclid_add (x y : DyadicPlane) :
    embedEuclid (x + y) = embedEuclid x + embedEuclid y := by ext i; simp

/-- `embedEuclid` preserves subtraction. -/
@[simp] theorem embedEuclid_sub (x y : DyadicPlane) :
    embedEuclid (x - y) = embedEuclid x - embedEuclid y := by ext i; simp

/-- `embedEuclid` preserves negation. -/
@[simp] theorem embedEuclid_neg (x : DyadicPlane) : embedEuclid (-x) = -embedEuclid x := by
  ext i; simp

/-- `embedEuclid` preserves scalar multiplication. -/
@[simp] theorem embedEuclid_smul (c : DyadicRat) (x : DyadicPlane) :
    embedEuclid (c • x) = toRealHom c • embedEuclid x := by ext i; simp

/-- `embedEuclid` preserves `AffineMap.lineMap`. -/
@[simp] theorem embedEuclid_lineMap (x y : DyadicPlane) (c : DyadicRat) :
    embedEuclid (AffineMap.lineMap x y c) =
      AffineMap.lineMap (embedEuclid x) (embedEuclid y) (toRealHom c) := by
  ext i; simp [AffineMap.lineMap_apply_module]

/-- A vector $x \in \mathbb{D}^n$ is integral if every coordinate lies in $\mathbb{Z}$. -/
def IsIntegralVec {n : ℕ} (x : DyadicVec n) : Prop := ∀ i, ∃ z : ℤ, x i = (z : DyadicRat)

/-- Definitional formula for `IsIntegralVec`. -/
theorem isIntegralVec_def {n : ℕ} (x : DyadicVec n) :
    IsIntegralVec x ↔ ∀ i, ∃ z : ℤ, x i = (z : DyadicRat) := Iff.rfl

/-- Canonical coercion of an integer vector $\mathbb{Z}^n$ into $\mathbb{D}^n$. -/
def intVec {n : ℕ} (z : Fin n → ℤ) : DyadicVec n := fun i ↦ (z i : DyadicRat)

/-- Definitional formula for `intVec`. -/
theorem intVec_def {n : ℕ} (z : Fin n → ℤ) : intVec z = fun i ↦ (z i : DyadicRat) := rfl

/-- Coordinatewise evaluation of `intVec`. -/
@[simp] theorem intVec_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    intVec z i = (z i : DyadicRat) := rfl

/-- `intVec` is injective. -/
theorem intVec_injective {n : ℕ} : Function.Injective (@intVec n) := fun _ _ h ↦ by
  ext i
  exact Int.cast_injective (congrArg (fun d : DyadicRat ↦ (d : ℚ)) (congrFun h i))

/-- Every `intVec z` is an integral vector. -/
theorem isIntegralVec_intVec {n : ℕ} (z : Fin n → ℤ) : IsIntegralVec (intVec z) :=
  fun i ↦ ⟨z i, rfl⟩

/-- A dyadic vector is integral if and only if it equals `intVec z` for some
$z : \mathrm{Fin}\ n \to \mathbb{Z}$. -/
theorem isIntegralVec_iff_exists_intVec {n : ℕ} (x : DyadicVec n) :
    IsIntegralVec x ↔ ∃ z : Fin n → ℤ, x = intVec z := by
  constructor
  · intro hx; choose z hz using hx; exact ⟨z, funext hz⟩
  · rintro ⟨z, rfl⟩; exact isIntegralVec_intVec z

/-- `IsIntegralVec` is closed under addition. -/
theorem isIntegralVec_add {n : ℕ} {x y : DyadicVec n} (hx : IsIntegralVec x)
    (hy : IsIntegralVec y) : IsIntegralVec (x + y) := fun i ↦ by
  obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i; exact ⟨a + b, by simp [ha, hb]⟩

/-- `IsIntegralVec` is closed under subtraction. -/
theorem isIntegralVec_sub {n : ℕ} {x y : DyadicVec n} (hx : IsIntegralVec x)
    (hy : IsIntegralVec y) : IsIntegralVec (x - y) := fun i ↦ by
  obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i; exact ⟨a - b, by simp [ha, hb]⟩

/-- `IsIntegralVec` is closed under negation. -/
theorem isIntegralVec_neg {n : ℕ} {x : DyadicVec n} (hx : IsIntegralVec x) :
    IsIntegralVec (-x) := fun i ↦ by
  obtain ⟨a, ha⟩ := hx i; exact ⟨-a, by simp [ha]⟩

/-- `IsIntegralVec` is closed under $\mathbb{Z}$-scalar multiplication. -/
theorem isIntegralVec_zsmul {n : ℕ} (k : ℤ) {x : DyadicVec n} (hx : IsIntegralVec x) :
    IsIntegralVec (k • x) := fun i ↦ by
  obtain ⟨a, ha⟩ := hx i; exact ⟨k * a, by simp [zsmul_eq_mul, ha]⟩

/-- Right action of an $n \times n$ matrix over $\mathbb{D}$ on row vectors `DyadicVec n`, as a
$\mathbb{D}$-linear map $v \mapsto v M$. -/
def vecMulLinear {n : ℕ} (M : Matrix (Fin n) (Fin n) DyadicRat) :
    DyadicVec n →ₗ[DyadicRat] DyadicVec n := Matrix.vecMulLinear M

/-- Definitional formula for `vecMulLinear`. -/
theorem vecMulLinear_def {n : ℕ} (M : Matrix (Fin n) (Fin n) DyadicRat) :
    vecMulLinear M = Matrix.vecMulLinear M := rfl

/-- Applying `vecMulLinear M` to a row vector $v$ computes `Matrix.vecMul v M`. -/
@[simp] theorem vecMulLinear_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) DyadicRat)
    (v : DyadicVec n) : vecMulLinear M v = Matrix.vecMul v M := rfl

/-- `vecMulLinear` sends the identity matrix to `LinearMap.id`. -/
@[simp] theorem vecMulLinear_id {n : ℕ} :
    vecMulLinear (1 : Matrix (Fin n) (Fin n) DyadicRat) = LinearMap.id := by ext v j; simp

/-- `vecMulLinear` is contravariant with respect to composition: applying $M_1 M_2$ on the right
equals applying $M_1$ first and then $M_2$. -/
theorem vecMulLinear_mul {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) DyadicRat) :
    vecMulLinear (M₁ * M₂) = (vecMulLinear M₂).comp (vecMulLinear M₁) :=
  LinearMap.ext fun v ↦ (Matrix.vecMul_vecMul v M₁ M₂).symm

/-- `embedRat n` intertwines right matrix multiplication with `toRatHom.mapMatrix`. -/
theorem embedRat_vecMul {n : ℕ} (x : DyadicVec n) (M : Matrix (Fin n) (Fin n) DyadicRat) :
    embedRat n (Matrix.vecMul x M) = Matrix.vecMul (embedRat n x) (toRatHom.mapMatrix M) := by
  ext j; simp [Matrix.vecMul, dotProduct]

/-- `embedReal n` intertwines right matrix multiplication with `toRealHom.mapMatrix`. -/
theorem embedReal_vecMul {n : ℕ} (x : DyadicVec n) (M : Matrix (Fin n) (Fin n) DyadicRat) :
    embedReal n (Matrix.vecMul x M) = Matrix.vecMul (embedReal n x) (toRealHom.mapMatrix M) := by
  ext j; simp [Matrix.vecMul, dotProduct]

/-- Convert an invertible dyadic matrix $M \in \mathrm{GL}(n, \mathbb{D})$ into the linear
equivalence $v \mapsto v M$ on `DyadicVec n`. -/
def glToLinearEquiv {n : ℕ} (M : GL (Fin n) DyadicRat) :
    DyadicVec n ≃ₗ[DyadicRat] DyadicVec n where
  toLinearMap := vecMulLinear (M : Matrix (Fin n) (Fin n) DyadicRat)
  invFun := vecMulLinear ((M⁻¹ : GL (Fin n) DyadicRat) : Matrix (Fin n) (Fin n) DyadicRat)
  left_inv v := by
    change Matrix.vecMul (Matrix.vecMul v (M : Matrix (Fin n) (Fin n) DyadicRat))
      ((M⁻¹ : GL (Fin n) DyadicRat) : Matrix (Fin n) (Fin n) DyadicRat) = v
    rw [Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]
  right_inv v := by
    change Matrix.vecMul (Matrix.vecMul v
      ((M⁻¹ : GL (Fin n) DyadicRat) : Matrix (Fin n) (Fin n) DyadicRat))
      (M : Matrix (Fin n) (Fin n) DyadicRat) = v
    rw [Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]

/-- Applying `glToLinearEquiv M` computes `Matrix.vecMul v M`. -/
@[simp] theorem glToLinearEquiv_apply {n : ℕ} (M : GL (Fin n) DyadicRat) (v : DyadicVec n) :
    glToLinearEquiv M v = Matrix.vecMul v (M : Matrix (Fin n) (Fin n) DyadicRat) := rfl

/-- Applying the inverse of `glToLinearEquiv M` computes `Matrix.vecMul v M⁻¹`. -/
@[simp] theorem glToLinearEquiv_symm_apply {n : ℕ} (M : GL (Fin n) DyadicRat) (v : DyadicVec n) :
    (glToLinearEquiv M).symm v =
      Matrix.vecMul v ((M⁻¹ : GL (Fin n) DyadicRat) : Matrix (Fin n) (Fin n) DyadicRat) := rfl

/-- `glToLinearEquiv` maps `1` to `LinearEquiv.refl`. -/
@[simp] theorem glToLinearEquiv_one {n : ℕ} :
    glToLinearEquiv (1 : GL (Fin n) DyadicRat) = LinearEquiv.refl DyadicRat (DyadicVec n) := by
  ext v j; simp

/-- `glToLinearEquiv` sends matrix products $M_1 M_2$ to left-to-right composition `.trans`. -/
theorem glToLinearEquiv_mul {n : ℕ} (M₁ M₂ : GL (Fin n) DyadicRat) :
    glToLinearEquiv (M₁ * M₂) = (glToLinearEquiv M₁).trans (glToLinearEquiv M₂) := by
  ext v j; simp [Matrix.vecMul_vecMul]

/-- The matrix representing a linear automorphism $e$ of `DyadicVec n` for right multiplication. -/
def linearEquivToMatrix {n : ℕ} (e : DyadicVec n ≃ₗ[DyadicRat] DyadicVec n) :
    Matrix (Fin n) (Fin n) DyadicRat :=
  LinearMap.toMatrixRight' (e : DyadicVec n →ₗ[DyadicRat] DyadicVec n)

private theorem toMatrixRight'_mul_of_comp_eq_id {n : ℕ}
    {f g : DyadicVec n →ₗ[DyadicRat] DyadicVec n} (h : g.comp f = LinearMap.id) :
    LinearMap.toMatrixRight' f * LinearMap.toMatrixRight' g = 1 := by
  rw [← LinearMap.toMatrixRight'_comp, h, LinearMap.toMatrixRight'_id]

/-- Convert any linear automorphism $e$ of `DyadicVec n` into `GL (Fin n) DyadicRat`. -/
def linearEquivToGL {n : ℕ} (e : DyadicVec n ≃ₗ[DyadicRat] DyadicVec n) : GL (Fin n) DyadicRat where
  val := linearEquivToMatrix e
  inv := linearEquivToMatrix e.symm
  val_inv := by exact toMatrixRight'_mul_of_comp_eq_id (by ext v j; simp)
  inv_val := by exact toMatrixRight'_mul_of_comp_eq_id (by ext v j; simp)

/-- Evaluating `glToLinearEquiv (linearEquivToGL e)` recovers $e$. -/
@[simp] theorem glToLinearEquiv_linearEquivToGL {n : ℕ}
    (e : DyadicVec n ≃ₗ[DyadicRat] DyadicVec n) :
    glToLinearEquiv (linearEquivToGL e) = e := by
  refine LinearEquiv.ext fun v ↦ ?_
  have h :
      vecMulLinear (LinearMap.toMatrixRight' (e : DyadicVec n →ₗ[DyadicRat] DyadicVec n)) =
        (e : DyadicVec n →ₗ[DyadicRat] DyadicVec n) :=
    LinearMap.toMatrixRight'.symm_apply_apply (e : DyadicVec n →ₗ[DyadicRat] DyadicVec n)
  exact DFunLike.congr_fun h v

/-- Every $\mathbb{D}$-linear automorphism of `DyadicVec n` is realized by right multiplication by
a matrix $M \in \mathrm{GL}(n, \mathbb{D})$. -/
theorem linearEquiv_toMatrix {n : ℕ} (e : DyadicVec n ≃ₗ[DyadicRat] DyadicVec n) :
    ∃ M : GL (Fin n) DyadicRat, e = glToLinearEquiv M :=
  ⟨linearEquivToGL e, (glToLinearEquiv_linearEquivToGL e).symm⟩

/-- `glToLinearEquiv` is injective. -/
theorem glToLinearEquiv_injective {n : ℕ} : Function.Injective (@glToLinearEquiv n) := by
  intro M₁ M₂ h; ext i j
  have hv :
      Matrix.vecMul (LinearMap.single DyadicRat (fun _ ↦ DyadicRat) i 1)
        (M₁ : Matrix (Fin n) (Fin n) DyadicRat) j =
      Matrix.vecMul (LinearMap.single DyadicRat (fun _ ↦ DyadicRat) i 1)
        (M₂ : Matrix (Fin n) (Fin n) DyadicRat) j :=
    congrFun (congrArg (fun f : DyadicVec n ≃ₗ[DyadicRat] DyadicVec n ↦
      f (LinearMap.single DyadicRat (fun _ ↦ DyadicRat) i 1)) h) j
  simpa using hv

/-- The affine automorphism of $\mathbb{D}^n$ given by $x \mapsto x M + b$ for
$M \in \mathrm{GL}(n, \mathbb{D})$ and $b \in \mathbb{D}^n$. -/
def dyadicAffineOfMatrix {n : ℕ} (M : GL (Fin n) DyadicRat) (b : DyadicVec n) :
    DyadicVec n ≃ᵃ[DyadicRat] DyadicVec n where
  toFun x := Matrix.vecMul x (M : Matrix (Fin n) (Fin n) DyadicRat) + b
  invFun y :=
    Matrix.vecMul (y - b) ((M⁻¹ : GL (Fin n) DyadicRat) : Matrix (Fin n) (Fin n) DyadicRat)
  left_inv x := by
    dsimp only
    rw [add_sub_cancel_right, Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]
  right_inv y := by
    dsimp only
    rw [Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one, sub_add_cancel]
  linear := glToLinearEquiv M
  map_vadd' p v := by
    change Matrix.vecMul (v + p) (M : Matrix (Fin n) (Fin n) DyadicRat) + b =
      Matrix.vecMul v (M : Matrix (Fin n) (Fin n) DyadicRat) +
        (Matrix.vecMul p (M : Matrix (Fin n) (Fin n) DyadicRat) + b)
    rw [Matrix.add_vecMul, add_assoc]

/-- Applying `dyadicAffineOfMatrix M b` computes $x M + b$. -/
@[simp] theorem dyadicAffineOfMatrix_apply {n : ℕ} (M : GL (Fin n) DyadicRat) (b x : DyadicVec n) :
    dyadicAffineOfMatrix M b x = Matrix.vecMul x (M : Matrix (Fin n) (Fin n) DyadicRat) + b := rfl

/-- Applying `(dyadicAffineOfMatrix M b).symm` computes $(y - b) M^{-1}$. -/
@[simp] theorem dyadicAffineOfMatrix_symm_apply {n : ℕ} (M : GL (Fin n) DyadicRat)
    (b y : DyadicVec n) :
    (dyadicAffineOfMatrix M b).symm y =
      Matrix.vecMul (y - b) ((M⁻¹ : GL (Fin n) DyadicRat) : Matrix (Fin n) (Fin n) DyadicRat) :=
  rfl

/-- The linear part of `dyadicAffineOfMatrix M b` is `glToLinearEquiv M`. -/
@[simp] theorem dyadicAffineOfMatrix_linear {n : ℕ} (M : GL (Fin n) DyadicRat) (b : DyadicVec n) :
    (dyadicAffineOfMatrix M b).linear = glToLinearEquiv M := rfl

/-- Composition of `dyadicAffineOfMatrix` maps. -/
theorem dyadicAffineOfMatrix_trans {n : ℕ} (M₁ M₂ : GL (Fin n) DyadicRat) (b₁ b₂ : DyadicVec n) :
    (dyadicAffineOfMatrix M₁ b₁).trans (dyadicAffineOfMatrix M₂ b₂) =
      dyadicAffineOfMatrix (M₁ * M₂)
        (Matrix.vecMul b₁ (M₂ : Matrix (Fin n) (Fin n) DyadicRat) + b₂) := by
  ext x j; simp [Matrix.add_vecMul, Matrix.vecMul_vecMul, add_assoc]

/-- Every affine automorphism $\varphi \in \mathrm{GA}(n, \mathbb{D})$ has the form
$x \mapsto x M + b$ for some $M \in \mathrm{GL}(n, \mathbb{D})$ and $b \in \mathbb{D}^n$. -/
theorem exists_gl_add_of_affineEquiv {n : ℕ} (φ : DyadicVec n ≃ᵃ[DyadicRat] DyadicVec n) :
    ∃ (M : GL (Fin n) DyadicRat) (b : DyadicVec n), φ = dyadicAffineOfMatrix M b := by
  refine ⟨linearEquivToGL φ.linear, φ 0, AffineEquiv.ext fun x ↦ ?_⟩
  have h : φ x = φ.linear x + φ 0 := by simpa [vadd_eq_add] using φ.map_vadd 0 x
  rw [h, dyadicAffineOfMatrix_apply, ← glToLinearEquiv_apply, glToLinearEquiv_linearEquivToGL]

/-- A matrix $M \in M_n(\mathbb{D})$ has unit determinant if and only if $\det M = \pm 2^k$
for some $k \in \mathbb{Z}$. -/
theorem isUnit_det_dyadicMatrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) DyadicRat) :
    IsUnit M.det ↔ ∃ k : ℤ, (M.det : ℚ) = (2 : ℚ) ^ k ∨ (M.det : ℚ) = -((2 : ℚ) ^ k) :=
  isUnit_dyadicRat_iff M.det

/-- Every matrix $M \in \mathrm{GL}(n, \mathbb{D})$ has determinant $\pm 2^k$ for some
$k \in \mathbb{Z}$. -/
theorem gl_det_eq_pm_two_zpow {n : ℕ} (M : GL (Fin n) DyadicRat) :
    ∃ k : ℤ, ((M : Matrix (Fin n) (Fin n) DyadicRat).det : ℚ) = (2 : ℚ) ^ k ∨
      ((M : Matrix (Fin n) (Fin n) DyadicRat).det : ℚ) = -((2 : ℚ) ^ k) :=
  (isUnit_det_dyadicMatrix_iff (M : Matrix (Fin n) (Fin n) DyadicRat)).mp M.det.isUnit

/-- Construct a $2 \times 2$ matrix over `DyadicRat` from its four entries `a b c d`. -/
def mkMat2 (a b c d : DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Definitional formula for `mkMat2`. -/
theorem mkMat2_def (a b c d : DyadicRat) :
    mkMat2 a b c d =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) :=
  rfl

/-- Top-left entry of `mkMat2 a b c d`. -/
@[simp] theorem mkMat2_zero_zero (a b c d : DyadicRat) : mkMat2 a b c d 0 0 = a := rfl

/-- Top-right entry of `mkMat2 a b c d`. -/
@[simp] theorem mkMat2_zero_one (a b c d : DyadicRat) : mkMat2 a b c d 0 1 = b := rfl

/-- Bottom-left entry of `mkMat2 a b c d`. -/
@[simp] theorem mkMat2_one_zero (a b c d : DyadicRat) : mkMat2 a b c d 1 0 = c := rfl

/-- Bottom-right entry of `mkMat2 a b c d`. -/
@[simp] theorem mkMat2_one_one (a b c d : DyadicRat) : mkMat2 a b c d 1 1 = d := rfl

/-- Determinant of `mkMat2 a b c d`. -/
@[simp] theorem det_mkMat2 (a b c d : DyadicRat) : (mkMat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]; rfl

/-- First coordinate of `Matrix.vecMul v (mkMat2 a b c d)`. -/
@[simp] theorem vecMul_mkMat2_zero (v : DyadicPlane) (a b c d : DyadicRat) :
    Matrix.vecMul v (mkMat2 a b c d) 0 = v 0 * a + v 1 * c := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Second coordinate of `Matrix.vecMul v (mkMat2 a b c d)`. -/
@[simp] theorem vecMul_mkMat2_one (v : DyadicPlane) (a b c d : DyadicRat) :
    Matrix.vecMul v (mkMat2 a b c d) 1 = v 0 * b + v 1 * d := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Construct an element of `GL (Fin 2) DyadicRat` from entries `a b c d` with unit determinant. -/
noncomputable def mkGL2 (a b c d : DyadicRat) (h : IsUnit (a * d - b * c)) :
    GL (Fin 2) DyadicRat :=
  Matrix.GeneralLinearGroup.mk'' (mkMat2 a b c d) (by simpa [det_mkMat2] using h)

/-- Underlying matrix of `mkGL2 a b c d h`. -/
@[simp] theorem mkGL2_val (a b c d : DyadicRat) (h : IsUnit (a * d - b * c)) :
    ((mkGL2 a b c d h : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat) =
      mkMat2 a b c d := rfl

end Papers.arxiv_2510_05467
