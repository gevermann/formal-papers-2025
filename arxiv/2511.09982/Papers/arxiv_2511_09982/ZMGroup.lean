module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "The Reidemeister
   spectrum of ZM-groups", arXiv:2511.09982, https://arxiv.org/abs/2511.09982, DOI:
   https://doi.org/10.1017/S0004972725100798. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.Data.ZMod.Basic

import PaperLib.GroupTheory.SpecificGroups.MetacyclicFaithfulness
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement

/-!
# ZM-Groups, Normal Forms, Universal Property, and Center

This module formalizes the core definitions and structural properties of ZM-groups from
Section 1 of `arXiv:2511.09982` (dated November 13, 2025; DOI `10.1017/S0004972725100798`):

1. **Geometric-sum bracket `[u]_r` and multiplicative order `o_m(r)`**: `rBracket`, `rUnit`,
   telescoping identities relating `rBracket r u` to `r^u - 1`, `n`-periodicity modulo `m`,
   `gcd(m, r^u - 1) = gcd(m, [u]_r)`, and divisibility properties of `orderOf (r : ZMod m)`.
2. **Canonical ZM-group carrier**: `ZMGroup m n r hn hpow`, realized directly on the shared
   carrier `SplitMetacyclicGroup m n (rUnit m n r hn hpow)⁻¹ _` so that its generators `zmA`
   and `zmB` satisfy $a^m = b^n = 1$ and $b^{-1} a b = a^r$, together with the unique normal
   form $b^u a^v$ (`zmElem`, `zmElemEquiv`), multiplication and conjugation laws, power formula
   $(b^y a^{x_2})^u = b^{y u} a^{x_2 [u]_r}$, and the presentation universal property
   `zmGroupLiftHom`.
3. **Order, derived subgroup, and center**: $|{\rm ZM}(m, n, r)| = m n$,
   $[{\rm ZM}(m, n, r), {\rm ZM}(m, n, r)] = \langle a \rangle$, and
   $Z({\rm ZM}(m, n, r)) = \langle b^{o_m(r)} \rangle$.

## Main declarations

* `rBracket`, `rUnit`, `ZMGroup`, `zmA`, `zmB`, `zmElem`, `zmElemEquiv`
* `zmA_pow_m`, `zmB_pow_n`, `zmB_inv_mul_zmA_mul_zmB`, `natCard_zmGroup`
* `zmElem_mul_nat`, `zmElem_conj`, `zmElem_pow_of_modEq_one`, `zmGroupLiftHom`
* `commutator_zmGroup`, `center_zmGroup`

## Source correspondence

* `paper.tex` (`arXiv:2511.09982`, Section 1):
  * Lines 60–68 (presentation of ${\rm ZM}(m, n, r)$, order $mn$, center $\langle b^{o_m(r)}
    \rangle$): `ZMGroup`, `zmA`, `zmB`, `zmA_pow_m`, `zmB_pow_n`, `zmB_inv_mul_zmA_mul_zmB`,
    `zmGroupLiftHom`, `natCard_zmGroup`, `center_zmGroup`.
  * Lines 69–76 (multiplicative order $o_m(r)$ and $[u]_r$): `orderOf_r_pos`,
    `orderOf_r_dvd_n`, `orderOf_r_eq_one_iff`, `orderOf_r_eq_n_of_prime`, `rBracket`.

## Formalization Notes

None for the structural identities in this file (see `README.md#formalization-notes` for
discrepancies in Theorem 1.1, Corollary 1.3, Example 1.4, and Theorem 2.1).
-/

public section

namespace Papers.arxiv_2511_09982

/-! ### 1. Geometric-Sum Bracket `[u]_r` -/

/-- The geometric sum $[u]_r = 1 + r + \dots + r^{u-1}$ for $u > 0$ and $[0]_r = 0$. -/
def rBracket (r u : ℕ) : ℕ :=
  ∑ i ∈ Finset.range u, r ^ i

/-- Unfolding equation for `rBracket`. -/
theorem rBracket_def (r u : ℕ) : rBracket r u = ∑ i ∈ Finset.range u, r ^ i := by
  rfl

/-- `[0]_r = 0`. -/
@[simp]
theorem rBracket_zero (r : ℕ) : rBracket r 0 = 0 := by
  simp [rBracket_def]

/-- `[1]_r = 1`. -/
@[simp]
theorem rBracket_one (r : ℕ) : rBracket r 1 = 1 := by
  simp [rBracket_def]

/-- Recurrence `[u + 1]_r = [u]_r + r^u`. -/
theorem rBracket_succ (r u : ℕ) : rBracket r (u + 1) = rBracket r u + r ^ u := by
  simp [rBracket_def, Finset.sum_range_succ]

/-- Alternative recurrence `[u + 1]_r = 1 + r * [u]_r`. -/
theorem rBracket_succ' (r u : ℕ) : rBracket r (u + 1) = 1 + r * rBracket r u := by
  simp only [rBracket_def, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ']

/-- Additive splitting `[u₁ + u₂]_r = [u₁]_r * r^u₂ + [u₂]_r`. -/
theorem rBracket_add (r u₁ u₂ : ℕ) :
    rBracket r (u₁ + u₂) = rBracket r u₁ * r ^ u₂ + rBracket r u₂ := by
  induction u₂ with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, rBracket_succ', ih, rBracket_succ']
    ring

/-- Integer telescoping identity `[u]_r * (r - 1) = r^u - 1`. -/
theorem rBracket_mul_sub_one_int (r u : ℕ) :
    (rBracket r u : ℤ) * ((r : ℤ) - 1) = (r : ℤ) ^ u - 1 := by
  induction u with
  | zero => simp
  | succ k ih =>
    rw [rBracket_succ, Nat.cast_add, add_mul, ih, Nat.cast_pow]
    ring

/-- Modular telescoping identity `[u]_r * (r - 1) = r^u - 1` in `ZMod m`. -/
theorem rBracket_mul_sub_one_zmod (m r u : ℕ) :
    (rBracket r u : ZMod m) * ((r : ZMod m) - 1) = (r : ZMod m) ^ u - 1 := by
  induction u with
  | zero => simp
  | succ k ih =>
    rw [rBracket_succ, Nat.cast_add, add_mul, ih, Nat.cast_pow]
    ring

/-- If `r^n ≡ 1 [MOD m]` with `0 < n` and `1 < m`, then `1 ≤ r`. -/
theorem one_le_of_pow_modEq_one {m n r : ℕ} (hm : 1 < m) (hn : 0 < n)
    (hpow : r ^ n ≡ 1 [MOD m]) : 1 ≤ r := by
  by_contra h
  have hr0 : r = 0 := by omega
  rw [hr0, zero_pow hn.ne'] at hpow
  have h1 : 0 % m = 1 % m := hpow
  rw [Nat.zero_mod, Nat.mod_eq_of_lt hm] at h1
  omega

/-- Under `(m, r - 1) = 1` and `r^n ≡ 1 [MOD m]` (`0 < n`), `(r : ZMod m) - 1` is a unit. -/
theorem isUnit_sub_one_zmod {m n r : ℕ} (hn : 0 < n) (hr1 : m.Coprime (r - 1))
    (hpow : r ^ n ≡ 1 [MOD m]) : IsUnit ((r : ZMod m) - 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have : r - 1 = 1 := by simpa using hr1
    have hr : r = 2 := by omega
    subst hr
    norm_num
  · rcases eq_or_ne m 1 with rfl | hm1
    · exact isUnit_of_subsingleton _
    · have hmgt : 1 < m := by omega
      have hrpos : 1 ≤ r := one_le_of_pow_modEq_one hmgt hn hpow
      have hcast : ((r - 1 : ℕ) : ZMod m) = (r : ZMod m) - 1 := by
        rw [Nat.cast_sub hrpos, Nat.cast_one]
      rw [← hcast]
      exact (ZMod.isUnit_iff_coprime (r - 1) m).mpr hr1.symm

/-- Under `(m, r - 1) = 1` and `r^n ≡ 1 [MOD m]` (`0 < n`), `[n]_r ≡ 0 [MOD m]`. -/
theorem rBracket_n_zmod {m n r : ℕ} (hn : 0 < n) (hr1 : m.Coprime (r - 1))
    (hpow : r ^ n ≡ 1 [MOD m]) : (rBracket r n : ZMod m) = 0 := by
  have hu := isUnit_sub_one_zmod hn hr1 hpow
  have hmul : (rBracket r n : ZMod m) * ((r : ZMod m) - 1) = 0 := by
    rw [rBracket_mul_sub_one_zmod, ← Nat.cast_pow,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow, Nat.cast_one, sub_self]
  exact hu.mul_left_eq_zero.mp hmul

/-- Under `(m, r - 1) = 1` and `r^n ≡ 1 [MOD m]` (`0 < n`), `[u]_r` mod `m` is `n`-periodic. -/
theorem rBracket_mod_n_zmod {m n r : ℕ} (hn : 0 < n) (hr1 : m.Coprime (r - 1))
    (hpow : r ^ n ≡ 1 [MOD m]) (u : ℕ) :
    (rBracket r (u % n) : ZMod m) = (rBracket r u : ZMod m) := by
  have hrn : (r : ZMod m) ^ n = 1 := by
    rw [← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow
  have hadd : ∀ q : ℕ, (rBracket r (u % n + n * q) : ZMod m) = (rBracket r (u % n) : ZMod m) := by
    intro q
    induction q with
    | zero => simp
    | succ k ih =>
      have heq : u % n + n * (k + 1) = (u % n + n * k) + n := by ring
      rw [heq, rBracket_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hrn, mul_one,
        rBracket_n_zmod hn hr1 hpow, add_zero, ih]
  have hdiv : u % n + n * (u / n) = u := by
    rw [add_comm]
    exact Nat.div_add_mod u n
  rw [← hadd (u / n), hdiv]

/-- Under `(m, r - 1) = 1` and `r^n ≡ 1 [MOD m]` (`0 < n`),
`gcd(m, r^u - 1) = gcd(m, [u]_r)`. -/
theorem int_gcd_pow_sub_one_eq_nat_gcd_rBracket {m n r : ℕ} (hn : 0 < n)
    (hr1 : m.Coprime (r - 1)) (hpow : r ^ n ≡ 1 [MOD m]) (u : ℕ) :
    (m : ℤ).gcd ((r : ℤ) ^ u - 1) = m.gcd (rBracket r u) := by
  rcases eq_or_ne m 1 with rfl | hm1
  · simp
  · rcases eq_or_ne m 0 with rfl | hm0
    · have : r - 1 = 1 := by simpa using hr1
      have hr : r = 2 := by omega
      subst hr
      have : (2 : ℕ) ^ n = 1 := by simpa [Nat.ModEq] using hpow
      have h2 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      omega
    · have hmgt : 1 < m := by omega
      have hrpos : 1 ≤ r := one_le_of_pow_modEq_one hmgt hn hpow
      rw [← rBracket_mul_sub_one_int]
      have hcast : ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by omega
      rw [hcast, ← Nat.cast_mul, Int.gcd_natCast_natCast, mul_comm,
        Nat.gcd_comm m, hr1.symm.gcd_mul_left_cancel (rBracket r u), Nat.gcd_comm]

/-! ### 2. Canonical Unit `rUnit` and Multiplicative Order `o_m(r)` -/

/-- The canonical unit `r ∈ (ZMod m)ˣ` arising from `r^n ≡ 1 [MOD m]` with `0 < n`. -/
def rUnit (m n r : ℕ) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) : (ZMod m)ˣ where
  val := (r : ZMod m)
  inv := (r : ZMod m) ^ (n - 1)
  val_inv := by
    rw [← pow_succ', Nat.sub_add_cancel hn, ← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow
  inv_val := by
    rw [← pow_succ, Nat.sub_add_cancel hn, ← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow

/-- Coercion of `rUnit` to `ZMod m`. -/
@[simp]
theorem coe_rUnit (m n r : ℕ) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    ((rUnit m n r hn hpow : (ZMod m)ˣ) : ZMod m) = (r : ZMod m) := by
  rfl

/-- `(rUnit m n r hn hpow) ^ n = 1`. -/
theorem rUnit_pow (m n r : ℕ) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    (rUnit m n r hn hpow) ^ n = 1 := by
  ext
  simp only [Units.val_pow_eq_pow_val, coe_rUnit, Units.val_one, ← Nat.cast_pow]
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow

/-- `((rUnit m n r hn hpow)⁻¹) ^ n = 1`. -/
theorem rUnit_inv_pow (m n r : ℕ) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    ((rUnit m n r hn hpow)⁻¹) ^ n = 1 := by
  rw [inv_pow, rUnit_pow, inv_one]

/-- The order of `rUnit` in `(ZMod m)ˣ` equals `orderOf (r : ZMod m)`. -/
theorem orderOf_rUnit_eq (m n r : ℕ) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    orderOf (rUnit m n r hn hpow) = orderOf (r : ZMod m) := by
  have h := orderOf_injective (Units.coeHom (ZMod m)) Units.val_injective (rUnit m n r hn hpow)
  simpa using h.symm

/-- `0 < orderOf (r : ZMod m)` whenever `r^n ≡ 1 [MOD m]` with `0 < n`. -/
theorem orderOf_r_pos {m n r : ℕ} (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    0 < orderOf (r : ZMod m) := by
  rw [← orderOf_rUnit_eq m n r hn hpow]
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, rUnit_pow m n r hn hpow⟩)

/-- `orderOf (r : ZMod m) ∣ n` whenever `r^n ≡ 1 [MOD m]` with `0 < n`. -/
theorem orderOf_r_dvd_n {m n r : ℕ} (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    orderOf (r : ZMod m) ∣ n := by
  rw [← orderOf_rUnit_eq m n r hn hpow]
  exact orderOf_dvd_of_pow_eq_one (rUnit_pow m n r hn hpow)

/-- For `0 < m`, `orderOf (r : ZMod m) ∣ Nat.totient m`. -/
theorem orderOf_r_dvd_totient {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hpow : r ^ n ≡ 1 [MOD m]) : orderOf (r : ZMod m) ∣ Nat.totient m := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [← orderOf_rUnit_eq m n r hn hpow, ← ZMod.card_units_eq_totient m]
  exact orderOf_dvd_card

/-- Under `(m, r - 1) = 1` and `r^n ≡ 1 [MOD m]` (`0 < m, 0 < n`),
`orderOf (r : ZMod m) = 1 ↔ m = 1`. -/
theorem orderOf_r_eq_one_iff {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr1 : m.Coprime (r - 1)) (hpow : r ^ n ≡ 1 [MOD m]) :
    orderOf (r : ZMod m) = 1 ↔ m = 1 := by
  constructor
  · intro h1
    have : NeZero m := ⟨hm.ne'⟩
    have hr_eq : (r : ZMod m) = 1 := by simpa using orderOf_eq_one_iff.mp h1
    have hu := isUnit_sub_one_zmod hn hr1 hpow
    rw [hr_eq, sub_self] at hu
    have : Subsingleton (ZMod m) := subsingleton_of_zero_eq_one (by
      obtain ⟨u, hu'⟩ := hu
      have h0 : (0 : ZMod m) * (u⁻¹ : (ZMod m)ˣ) = 1 := by
        rw [← hu']
        exact Units.mul_inv u
      simpa using h0)
    have : Unique (ZMod m) := uniqueOfSubsingleton 0
    have hcard : Fintype.card (ZMod m) = 1 := Fintype.card_unique
    rwa [ZMod.card] at hcard
  · rintro rfl
    exact orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)

/-- If `n` is prime and `1 < m`, then `orderOf (r : ZMod m) = n`. -/
theorem orderOf_r_eq_n_of_prime {m n r : ℕ} (hm : 1 < m) (hp : n.Prime)
    (hr1 : m.Coprime (r - 1)) (hpow : r ^ n ≡ 1 [MOD m]) :
    orderOf (r : ZMod m) = n := by
  have hdvd := orderOf_r_dvd_n hp.pos hpow
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hEq
  · exfalso
    have := (orderOf_r_eq_one_iff (by omega) hp.pos hr1 hpow).mp h1
    omega
  · exact hEq

/-- For any divisor `k ∣ m`, `r^n ≡ 1 [MOD k]`, so `0 < orderOf (r : ZMod k)`,
`orderOf (r : ZMod k) ∣ n`, and `orderOf (r : ZMod k) ∣ Nat.totient k`. -/
theorem orderOf_r_dvd_of_dvd {m n r k : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hpow : r ^ n ≡ 1 [MOD m]) (hk : k ∣ m) :
    0 < orderOf (r : ZMod k) ∧ orderOf (r : ZMod k) ∣ n ∧
      orderOf (r : ZMod k) ∣ Nat.totient k := by
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk hm
  have hpowk : r ^ n ≡ 1 [MOD k] := hpow.of_dvd hk
  exact ⟨orderOf_r_pos hn hpowk, orderOf_r_dvd_n hn hpowk, orderOf_r_dvd_totient hkpos hn hpowk⟩

/-- If `y ≡ 1 [MOD orderOf (r : ZMod m)]` and `r^n ≡ 1 [MOD m]` (`0 < n`), then
`(r : ZMod m) ^ y = (r : ZMod m)`. -/
theorem zmod_r_pow_eq_of_modEq_one {m n r y : ℕ} (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m])
    (hy : y ≡ 1 [MOD orderOf (r : ZMod m)]) : (r : ZMod m) ^ y = (r : ZMod m) := by
  have h1 : (rUnit m n r hn hpow) ^ y = (rUnit m n r hn hpow) ^ 1 := by
    rw [pow_eq_pow_iff_modEq, orderOf_rUnit_eq]
    exact hy
  have h2 := congrArg (fun u : (ZMod m)ˣ ↦ (u : ZMod m)) h1
  simpa using h2

/-! ### 3. Canonical ZM-Group Carrier and Normal Form -/

/-- The ZM-group $\mathrm{ZM}(m, n, r) = \langle a, b \mid a^m = b^n = 1,\; b^{-1} a b = a^r
\rangle$, realized on the canonical shared carrier `SplitMetacyclicGroup`. -/
abbrev ZMGroup (m n r : ℕ) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) : Type :=
  SplitMetacyclicGroup m n (rUnit m n r hn hpow)⁻¹ (rUnit_inv_pow m n r hn hpow)

/-- The generator $a$ of order $m$ in `ZMGroup m n r hn hpow`. -/
def zmA (m n r : ℕ) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) : ZMGroup m n r hn hpow :=
  SplitMetacyclicGroup.a m n (rUnit m n r hn hpow)⁻¹ (rUnit_inv_pow m n r hn hpow)

/-- The generator $b$ of order $n$ in `ZMGroup m n r hn hpow`. -/
def zmB (m n r : ℕ) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) : ZMGroup m n r hn hpow :=
  SplitMetacyclicGroup.s m n (rUnit m n r hn hpow)⁻¹ (rUnit_inv_pow m n r hn hpow)

/-- Normal-form element $b^u a^v$ indexed by `(u : ZMod n)` and `(v : ZMod m)`. -/
def zmElem (m n r : ℕ) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) (u : ZMod n) (v : ZMod m) :
    ZMGroup m n r hn hpow :=
  SemidirectProduct.inr (Multiplicative.ofAdd u) * SemidirectProduct.inl (Multiplicative.ofAdd v)

section ZMGroupAPI

variable {m n r : ℕ} {hn : 0 < n} {hpow : r ^ n ≡ 1 [MOD m]}

/-- Unfolding equation for `zmA`. -/
theorem zmA_def : zmA m n r hn hpow =
    SplitMetacyclicGroup.a m n (rUnit m n r hn hpow)⁻¹ (rUnit_inv_pow m n r hn hpow) := by
  rfl

/-- Unfolding equation for `zmB`. -/
theorem zmB_def : zmB m n r hn hpow =
    SplitMetacyclicGroup.s m n (rUnit m n r hn hpow)⁻¹ (rUnit_inv_pow m n r hn hpow) := by
  rfl

/-- Unfolding equation for `zmElem`. -/
theorem zmElem_def (u : ZMod n) (v : ZMod m) :
    zmElem m n r hn hpow u v =
      SemidirectProduct.inr (Multiplicative.ofAdd u) *
        SemidirectProduct.inl (Multiplicative.ofAdd v) := by
  rfl

/-- The order of `zmA` is `m`. -/
@[simp]
theorem orderOf_zmA : orderOf (zmA m n r hn hpow) = m :=
  SplitMetacyclicGroup.orderOf_a m n (rUnit m n r hn hpow)⁻¹ (rUnit_inv_pow m n r hn hpow)

/-- The order of `zmB` is `n`. -/
@[simp]
theorem orderOf_zmB : orderOf (zmB m n r hn hpow) = n :=
  SplitMetacyclicGroup.orderOf_s m n (rUnit m n r hn hpow)⁻¹ (rUnit_inv_pow m n r hn hpow)

/-- The defining relation $a^m = 1$. -/
@[simp]
theorem zmA_pow_m : (zmA m n r hn hpow) ^ m = 1 := by
  have h := pow_orderOf_eq_one (zmA m n r hn hpow)
  rwa [orderOf_zmA] at h

/-- The defining relation $b^n = 1$. -/
@[simp]
theorem zmB_pow_n : (zmB m n r hn hpow) ^ n = 1 := by
  have h := pow_orderOf_eq_one (zmB m n r hn hpow)
  rwa [orderOf_zmB] at h

/-- Cardinality $|{\rm ZM}(m, n, r)| = m n$. -/
theorem natCard_zmGroup : Nat.card (ZMGroup m n r hn hpow) = m * n :=
  SplitMetacyclicGroup.nat_card m n (rUnit m n r hn hpow)⁻¹ (rUnit_inv_pow m n r hn hpow)

/-- `zmA ^ v = inl (ofAdd v)` for `v : ℕ`. -/
theorem zmA_pow (v : ℕ) :
    (zmA m n r hn hpow) ^ v = SemidirectProduct.inl (Multiplicative.ofAdd (v : ZMod m)) := by
  rw [zmA_def, SplitMetacyclicGroup.a_def, ← map_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

/-- `zmB ^ u = inr (ofAdd u)` for `u : ℕ`. -/
theorem zmB_pow (u : ℕ) :
    (zmB m n r hn hpow) ^ u = SemidirectProduct.inr (Multiplicative.ofAdd (u : ZMod n)) := by
  rw [zmB_def, SplitMetacyclicGroup.s_def, ← map_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

/-- `zmA ^ z = inl (ofAdd z)` for `z : ℤ`. -/
theorem zmA_zpow (z : ℤ) :
    (zmA m n r hn hpow) ^ z = SemidirectProduct.inl (Multiplicative.ofAdd (z : ZMod m)) := by
  rw [zmA_def, SplitMetacyclicGroup.a_def, ← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

/-- `zmB ^ z = inr (ofAdd z)` for `z : ℤ`. -/
theorem zmB_zpow (z : ℤ) :
    (zmB m n r hn hpow) ^ z = SemidirectProduct.inr (Multiplicative.ofAdd (z : ZMod n)) := by
  rw [zmB_def, SplitMetacyclicGroup.s_def, ← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

/-- For natural exponents `u, v`, `zmElem u v = zmB ^ u * zmA ^ v`. -/
theorem zmElem_natCast (u v : ℕ) :
    zmElem m n r hn hpow (u : ZMod n) (v : ZMod m) =
      (zmB m n r hn hpow) ^ u * (zmA m n r hn hpow) ^ v := by
  rw [zmElem_def, zmB_pow, zmA_pow]

/-- `zmElem 0 0 = 1`. -/
@[simp]
theorem zmElem_zero_zero : zmElem m n r hn hpow 0 0 = 1 := by
  simp [zmElem_def]

/-- `zmElem 0 1 = zmA`. -/
@[simp]
theorem zmElem_zero_one : zmElem m n r hn hpow 0 1 = zmA m n r hn hpow := by
  simp [zmElem_def, zmA_def, SplitMetacyclicGroup.a_def]

/-- `zmElem 1 0 = zmB`. -/
@[simp]
theorem zmElem_one_zero : zmElem m n r hn hpow 1 0 = zmB m n r hn hpow := by
  simp [zmElem_def, zmB_def, SplitMetacyclicGroup.s_def]

/-- Conjugation by `zmB⁻¹` scales the `zmA`-coordinate by `r`. -/
theorem conj_zmB_inv_inl (i : ZMod m) :
    (zmB m n r hn hpow)⁻¹ * SemidirectProduct.inl (Multiplicative.ofAdd i) * zmB m n r hn hpow =
      SemidirectProduct.inl (Multiplicative.ofAdd ((r : ZMod m) * i)) := by
  have h1 := SplitMetacyclicGroup.conj_s_inl m n (rUnit m n r hn hpow)⁻¹
    (rUnit_inv_pow m n r hn hpow) ((r : ZMod m) * i)
  have hmul : (((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) * ((r : ZMod m) * i) = i := by
    rw [← mul_assoc]
    have hinv : (((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) * (r : ZMod m) = 1 := by
      rw [← coe_rUnit m n r hn hpow]
      exact Units.inv_mul (rUnit m n r hn hpow)
    rw [hinv, one_mul]
  rw [hmul] at h1
  rw [zmB_def, ← h1]
  group

/-- The defining conjugation relation $b^{-1} a b = a^r$. -/
@[simp]
theorem zmB_inv_mul_zmA_mul_zmB :
    (zmB m n r hn hpow)⁻¹ * zmA m n r hn hpow * zmB m n r hn hpow =
      (zmA m n r hn hpow) ^ r := by
  rw [zmA_pow, zmA_def, SplitMetacyclicGroup.a_def, conj_zmB_inv_inl, mul_one]

/-- Iterated conjugation `b^(-u) * inl (ofAdd i) * b^u = inl (ofAdd (r^u * i))`. -/
theorem conj_zmB_inv_pow_inl (u : ℕ) (i : ZMod m) :
    ((zmB m n r hn hpow) ^ u)⁻¹ * SemidirectProduct.inl (Multiplicative.ofAdd i) *
        (zmB m n r hn hpow) ^ u =
      SemidirectProduct.inl (Multiplicative.ofAdd ((r : ZMod m) ^ u * i)) := by
  induction u with
  | zero => simp
  | succ k ih =>
    have hstep : ((zmB m n r hn hpow) ^ (k + 1))⁻¹ *
        SemidirectProduct.inl (Multiplicative.ofAdd i) * (zmB m n r hn hpow) ^ (k + 1) =
        (zmB m n r hn hpow)⁻¹ *
          (((zmB m n r hn hpow) ^ k)⁻¹ * SemidirectProduct.inl (Multiplicative.ofAdd i) *
            (zmB m n r hn hpow) ^ k) * zmB m n r hn hpow := by
      rw [pow_succ, mul_inv_rev]
      group
    rw [hstep, ih, conj_zmB_inv_inl, ← mul_assoc, ← pow_succ']

/-- Commutation law `inl (ofAdd v) * b^u = b^u * inl (ofAdd (r^u * v))`. -/
theorem inl_mul_zmB_pow (v : ZMod m) (u : ℕ) :
    SemidirectProduct.inl (Multiplicative.ofAdd v) * (zmB m n r hn hpow) ^ u =
      (zmB m n r hn hpow) ^ u *
        SemidirectProduct.inl (Multiplicative.ofAdd ((r : ZMod m) ^ u * v)) := by
  have h := conj_zmB_inv_pow_inl (m := m) (n := n) (r := r) (hn := hn) (hpow := hpow) u v
  calc
    SemidirectProduct.inl (Multiplicative.ofAdd v) * (zmB m n r hn hpow) ^ u =
        (zmB m n r hn hpow) ^ u * (((zmB m n r hn hpow) ^ u)⁻¹ *
          SemidirectProduct.inl (Multiplicative.ofAdd v) * (zmB m n r hn hpow) ^ u) := by
      group
    _ = (zmB m n r hn hpow) ^ u *
        SemidirectProduct.inl (Multiplicative.ofAdd ((r : ZMod m) ^ u * v)) := by
      rw [h]

/-- Multiplication in normal form: `(b^u₁ a^v₁)(b^u₂ a^v₂) = b^(u₁+u₂) a^(r^u₂ * v₁ + v₂)`. -/
theorem zmElem_mul_nat (u₁ u₂ : ℕ) (v₁ v₂ : ZMod m) :
    zmElem m n r hn hpow (u₁ : ZMod n) v₁ * zmElem m n r hn hpow (u₂ : ZMod n) v₂ =
      zmElem m n r hn hpow ((u₁ + u₂ : ℕ) : ZMod n) ((r : ZMod m) ^ u₂ * v₁ + v₂) := by
  rw [zmElem_def, zmElem_def, zmElem_def, ← zmB_pow, ← zmB_pow, ← zmB_pow]
  calc
    (zmB m n r hn hpow) ^ u₁ * SemidirectProduct.inl (Multiplicative.ofAdd v₁) *
        ((zmB m n r hn hpow) ^ u₂ * SemidirectProduct.inl (Multiplicative.ofAdd v₂)) =
        (zmB m n r hn hpow) ^ u₁ *
          (SemidirectProduct.inl (Multiplicative.ofAdd v₁) * (zmB m n r hn hpow) ^ u₂) *
          SemidirectProduct.inl (Multiplicative.ofAdd v₂) := by
      group
    _ = (zmB m n r hn hpow) ^ u₁ * ((zmB m n r hn hpow) ^ u₂ *
          SemidirectProduct.inl (Multiplicative.ofAdd ((r : ZMod m) ^ u₂ * v₁))) *
          SemidirectProduct.inl (Multiplicative.ofAdd v₂) := by
      rw [inl_mul_zmB_pow]
    _ = (zmB m n r hn hpow) ^ (u₁ + u₂) *
          (SemidirectProduct.inl (Multiplicative.ofAdd ((r : ZMod m) ^ u₂ * v₁)) *
            SemidirectProduct.inl (Multiplicative.ofAdd v₂)) := by
      rw [pow_add]
      group
    _ = (zmB m n r hn hpow) ^ (u₁ + u₂) *
          SemidirectProduct.inl (Multiplicative.ofAdd ((r : ZMod m) ^ u₂ * v₁ + v₂)) := by
      rw [← map_mul, ← ofAdd_add]

/-- Left and right coordinates of `zmElem u v` in `SplitMetacyclicGroup`. -/
theorem right_zmElem (u : ZMod n) (v : ZMod m) :
    (zmElem m n r hn hpow u v).right = Multiplicative.ofAdd u := by
  simp [zmElem_def]

/-- Left coordinate of `zmElem u v` in `SplitMetacyclicGroup`. -/
theorem left_zmElem (u : ZMod n) (v : ZMod m) :
    Multiplicative.toAdd (zmElem m n r hn hpow u v).left =
      ((((rUnit m n r hn hpow)⁻¹ ^ (ZMod.cast u : ℤ) : (ZMod m)ˣ) : ZMod m)) * v := by
  rw [zmElem_def, SemidirectProduct.mul_left, SemidirectProduct.right_inr,
    SemidirectProduct.left_inr, SemidirectProduct.left_inl, one_mul,
    SplitMetacyclicGroup.action_apply_toAdd, toAdd_ofAdd, toAdd_ofAdd]

end ZMGroupAPI

/-- Bijection between `ZMod n × ZMod m` and `ZMGroup m n r hn hpow` given by `(u, v) ↦ b^u a^v`. -/
def zmElemEquiv (m n r : ℕ) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    ZMod n × ZMod m ≃ ZMGroup m n r hn hpow where
  toFun p := zmElem m n r hn hpow p.1 p.2
  invFun g :=
    (Multiplicative.toAdd g.right,
      (((rUnit m n r hn hpow) ^ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) : (ZMod m)ˣ) :
        ZMod m) * Multiplicative.toAdd g.left)
  left_inv p := by
    rcases p with ⟨u, v⟩
    apply Prod.ext
    · simp [right_zmElem]
    · simp only [right_zmElem, toAdd_ofAdd, left_zmElem, inv_zpow, ← mul_assoc]
      have hmul : (((rUnit m n r hn hpow) ^ (ZMod.cast u : ℤ) : (ZMod m)ˣ) : ZMod m) *
          ((((rUnit m n r hn hpow) ^ (ZMod.cast u : ℤ))⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 :=
        Units.mul_inv _
      rw [hmul, one_mul]
  right_inv g := by
    ext
    · apply Multiplicative.toAdd.injective
      rw [left_zmElem, inv_zpow, ← mul_assoc]
      have hmul : ((((rUnit m n r hn hpow) ^ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ))⁻¹ :
          (ZMod m)ˣ) : ZMod m) *
          (((rUnit m n r hn hpow) ^ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) :
          (ZMod m)ˣ) : ZMod m) = 1 :=
        Units.inv_mul _
      rw [hmul, one_mul]
    · rw [right_zmElem, ofAdd_toAdd]

section ZMGroupStructure

variable {m n r : ℕ} {hn : 0 < n} {hpow : r ^ n ≡ 1 [MOD m]}

/-- Evaluation of `zmElemEquiv`. -/
@[simp]
theorem zmElemEquiv_apply (p : ZMod n × ZMod m) :
    zmElemEquiv m n r hn hpow p = zmElem m n r hn hpow p.1 p.2 := by
  rfl

/-- Uniqueness of the normal form $b^u a^v$. -/
theorem zmElem_eq_iff (u₁ u₂ : ZMod n) (v₁ v₂ : ZMod m) :
    zmElem m n r hn hpow u₁ v₁ = zmElem m n r hn hpow u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    have h' : zmElemEquiv m n r hn hpow (u₁, v₁) = zmElemEquiv m n r hn hpow (u₂, v₂) := h
    exact Prod.mk.inj ((zmElemEquiv m n r hn hpow).injective h')
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Conjugation in normal form:
`(b^α a^β)⁻¹ (b^u a^v) (b^α a^β) = b^u a^(r^α * v - β * (r^u - 1))`. -/
theorem zmElem_conj (u α : ℕ) (v β : ZMod m) :
    (zmElem m n r hn hpow (α : ZMod n) β)⁻¹ * zmElem m n r hn hpow (u : ZMod n) v *
        zmElem m n r hn hpow (α : ZMod n) β =
      zmElem m n r hn hpow (u : ZMod n)
        ((r : ZMod m) ^ α * v - β * ((r : ZMod m) ^ u - 1)) := by
  have hlhs : zmElem m n r hn hpow (α : ZMod n) β *
      zmElem m n r hn hpow (u : ZMod n)
        ((r : ZMod m) ^ α * v - β * ((r : ZMod m) ^ u - 1)) =
      zmElem m n r hn hpow ((α + u : ℕ) : ZMod n)
        ((r : ZMod m) ^ u * β + ((r : ZMod m) ^ α * v - β * ((r : ZMod m) ^ u - 1))) :=
    zmElem_mul_nat α u β _
  have hrhs : zmElem m n r hn hpow (u : ZMod n) v * zmElem m n r hn hpow (α : ZMod n) β =
      zmElem m n r hn hpow ((u + α : ℕ) : ZMod n) ((r : ZMod m) ^ α * v + β) :=
    zmElem_mul_nat u α v β
  have hgoal : zmElem m n r hn hpow (u : ZMod n) v * zmElem m n r hn hpow (α : ZMod n) β =
      zmElem m n r hn hpow (α : ZMod n) β *
        zmElem m n r hn hpow (u : ZMod n)
          ((r : ZMod m) ^ α * v - β * ((r : ZMod m) ^ u - 1)) := by
    rw [hlhs, hrhs, add_comm α u]
    congr 1
    ring
  calc
    (zmElem m n r hn hpow (α : ZMod n) β)⁻¹ * zmElem m n r hn hpow (u : ZMod n) v *
        zmElem m n r hn hpow (α : ZMod n) β =
        (zmElem m n r hn hpow (α : ZMod n) β)⁻¹ *
          (zmElem m n r hn hpow (u : ZMod n) v * zmElem m n r hn hpow (α : ZMod n) β) := by
      rw [mul_assoc]
    _ = (zmElem m n r hn hpow (α : ZMod n) β)⁻¹ *
          (zmElem m n r hn hpow (α : ZMod n) β *
            zmElem m n r hn hpow (u : ZMod n)
              ((r : ZMod m) ^ α * v - β * ((r : ZMod m) ^ u - 1))) := by
      rw [hgoal]
    _ = zmElem m n r hn hpow (u : ZMod n)
          ((r : ZMod m) ^ α * v - β * ((r : ZMod m) ^ u - 1)) := by
      group

/-- Power formula `(b^y a^x₂)^u = b^(y*u) a^(x₂ * [u]_r)` whenever `y ≡ 1 [MOD o_m(r)]`. -/
theorem zmElem_pow_of_modEq_one {y : ℕ} (hy : y ≡ 1 [MOD orderOf (r : ZMod m)])
    (x₂ : ZMod m) (u : ℕ) :
    (zmElem m n r hn hpow (y : ZMod n) x₂) ^ u =
      zmElem m n r hn hpow ((y * u : ℕ) : ZMod n) (x₂ * (rBracket r u : ZMod m)) := by
  have hry : (r : ZMod m) ^ y = (r : ZMod m) := zmod_r_pow_eq_of_modEq_one hn hpow hy
  induction u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, zmElem_mul_nat, hry, rBracket_succ']
    congr 1; push_cast; ring

/-! ### 4. Universal Property of the Presentation -/

private lemma conj_inv_pow {G : Type*} [Group G] (y x : G) (v : ℕ) :
    y⁻¹ * x ^ v * y = (y⁻¹ * x * y) ^ v := by
  induction v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    group

/-- Universal property of $\mathrm{ZM}(m, n, r) = \langle a, b \mid a^m = b^n = 1,\;
b^{-1} a b = a^r \rangle$: any `x, y : G` satisfying the defining relations determine a unique
homomorphism `ZMGroup m n r hn hpow →* G` sending `zmA ↦ x` and `zmB ↦ y`. -/
def zmGroupLiftHom {G : Type*} [Group G] (hm : 0 < m) {x y : G}
    (hx : x ^ m = 1) (hy : y ^ n = 1) (hconj : y⁻¹ * x * y = x ^ r) :
    ZMGroup m n r hn hpow →* G where
  toFun g :=
    let p := (zmElemEquiv m n r hn hpow).symm g
    y ^ p.1.val * x ^ p.2.val
  map_one' := by
    have h0 : (zmElemEquiv m n r hn hpow).symm 1 = (0, 0) :=
      (zmElemEquiv m n r hn hpow).symm_apply_eq.mpr zmElem_zero_zero.symm
    have : NeZero n := ⟨hn.ne'⟩
    have : NeZero m := ⟨hm.ne'⟩
    simp [h0]
  map_mul' g₁ g₂ := by
    have : NeZero n := ⟨hn.ne'⟩
    have : NeZero m := ⟨hm.ne'⟩
    have hxpow : ∀ k : ℕ, x ^ (k % m) = x ^ k := by
      intro k
      have hk := Nat.div_add_mod k m
      calc
        x ^ (k % m) = (x ^ m) ^ (k / m) * x ^ (k % m) := by rw [hx, one_pow, one_mul]
        _ = x ^ (m * (k / m) + k % m) := by rw [← pow_mul, ← pow_add]
        _ = x ^ k := by rw [hk]
    have hypow : ∀ k : ℕ, y ^ (k % n) = y ^ k := by
      intro k
      have hk := Nat.div_add_mod k n
      calc
        y ^ (k % n) = (y ^ n) ^ (k / n) * y ^ (k % n) := by rw [hy, one_pow, one_mul]
        _ = y ^ (n * (k / n) + k % n) := by rw [← pow_mul, ← pow_add]
        _ = y ^ k := by rw [hk]
    have hconj_pow : ∀ u v : ℕ, x ^ v * y ^ u = y ^ u * x ^ (r ^ u * v) := by
      intro u
      induction u with
      | zero => intro v; simp
      | succ k ih =>
        intro v
        have h1 : x ^ v * y = y * x ^ (r * v) := by
          have hc : y⁻¹ * x ^ v * y = x ^ (r * v) := by
            rw [conj_inv_pow, hconj, ← pow_mul]
          calc
            x ^ v * y = y * (y⁻¹ * x ^ v * y) := by group
            _ = y * x ^ (r * v) := by rw [hc]
        calc
          x ^ v * y ^ (k + 1) = (x ^ v * y) * y ^ k := by rw [pow_succ']; group
          _ = y * (x ^ (r * v) * y ^ k) := by rw [h1]; group
          _ = y * (y ^ k * x ^ (r ^ k * (r * v))) := by rw [ih]
          _ = y ^ (k + 1) * x ^ (r ^ (k + 1) * v) := by
            rw [pow_succ', mul_assoc, ← mul_assoc (r ^ k), mul_comm (r ^ k) r, ← pow_succ']
    set p₁ := (zmElemEquiv m n r hn hpow).symm g₁ with hp₁
    set p₂ := (zmElemEquiv m n r hn hpow).symm g₂ with hp₂
    have hg₁ : g₁ = zmElem m n r hn hpow (p₁.1.val : ZMod n) (p₁.2.val : ZMod m) := by
      have h := (zmElemEquiv m n r hn hpow).apply_symm_apply g₁
      rw [← hp₁, zmElemEquiv_apply] at h
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact h.symm
    have hg₂ : g₂ = zmElem m n r hn hpow (p₂.1.val : ZMod n) (p₂.2.val : ZMod m) := by
      have h := (zmElemEquiv m n r hn hpow).apply_symm_apply g₂
      rw [← hp₂, zmElemEquiv_apply] at h
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact h.symm
    have hmul : g₁ * g₂ = zmElem m n r hn hpow ((p₁.1.val + p₂.1.val : ℕ) : ZMod n)
        ((r ^ p₂.1.val * p₁.2.val + p₂.2.val : ℕ) : ZMod m) := by
      rw [hg₁, hg₂, zmElem_mul_nat]
      congr 1
      push_cast
      rfl
    have hsymm : (zmElemEquiv m n r hn hpow).symm (g₁ * g₂) =
        (((p₁.1.val + p₂.1.val : ℕ) : ZMod n),
          ((r ^ p₂.1.val * p₁.2.val + p₂.2.val : ℕ) : ZMod m)) :=
      (zmElemEquiv m n r hn hpow).symm_apply_eq.mpr hmul
    change y ^ ((zmElemEquiv m n r hn hpow).symm (g₁ * g₂)).1.val *
        x ^ ((zmElemEquiv m n r hn hpow).symm (g₁ * g₂)).2.val =
      (y ^ p₁.1.val * x ^ p₁.2.val) * (y ^ p₂.1.val * x ^ p₂.2.val)
    rw [hsymm, ZMod.val_natCast, ZMod.val_natCast, hypow, hxpow]
    calc
      y ^ (p₁.1.val + p₂.1.val) * x ^ (r ^ p₂.1.val * p₁.2.val + p₂.2.val) =
          y ^ p₁.1.val * (y ^ p₂.1.val * x ^ (r ^ p₂.1.val * p₁.2.val)) * x ^ p₂.2.val := by
        rw [pow_add, pow_add]
        group
      _ = y ^ p₁.1.val * (x ^ p₁.2.val * y ^ p₂.1.val) * x ^ p₂.2.val := by
        rw [← hconj_pow]
      _ = (y ^ p₁.1.val * x ^ p₁.2.val) * (y ^ p₂.1.val * x ^ p₂.2.val) := by
        group

/-- `zmGroupLiftHom` maps `zmA` to `x`. -/
@[simp]
theorem zmGroupLiftHom_zmA {G : Type*} [Group G] (hm : 0 < m) {x y : G}
    (hx : x ^ m = 1) (hy : y ^ n = 1) (hconj : y⁻¹ * x * y = x ^ r) :
    zmGroupLiftHom (m := m) (n := n) (r := r) (hn := hn) (hpow := hpow) hm hx hy hconj
      (zmA m n r hn hpow) = x := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hsymm : (zmElemEquiv m n r hn hpow).symm (zmA m n r hn hpow) = (0, 1) :=
    (zmElemEquiv m n r hn hpow).symm_apply_eq.mpr zmElem_zero_one.symm
  change y ^ ((zmElemEquiv m n r hn hpow).symm (zmA m n r hn hpow)).1.val *
      x ^ ((zmElemEquiv m n r hn hpow).symm (zmA m n r hn hpow)).2.val = x
  rw [hsymm]
  rcases eq_or_ne m 1 with rfl | hm1
  · have hx1 : x = 1 := by simpa using hx
    simp [hx1]
  · have : Fact (1 < m) := ⟨by omega⟩
    simp [ZMod.val_one]

/-- `zmGroupLiftHom` maps `zmB` to `y`. -/
@[simp]
theorem zmGroupLiftHom_zmB {G : Type*} [Group G] (hm : 0 < m) {x y : G}
    (hx : x ^ m = 1) (hy : y ^ n = 1) (hconj : y⁻¹ * x * y = x ^ r) :
    zmGroupLiftHom (m := m) (n := n) (r := r) (hn := hn) (hpow := hpow) hm hx hy hconj
      (zmB m n r hn hpow) = y := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hsymm : (zmElemEquiv m n r hn hpow).symm (zmB m n r hn hpow) = (1, 0) :=
    (zmElemEquiv m n r hn hpow).symm_apply_eq.mpr zmElem_one_zero.symm
  change y ^ ((zmElemEquiv m n r hn hpow).symm (zmB m n r hn hpow)).1.val *
      x ^ ((zmElemEquiv m n r hn hpow).symm (zmB m n r hn hpow)).2.val = y
  rw [hsymm]
  rcases eq_or_ne n 1 with rfl | hn1
  · have hy1 : y = 1 := by simpa using hy
    simp [hy1]
  · have : Fact (1 < n) := ⟨by omega⟩
    simp [ZMod.val_one]

/-- Two homomorphisms out of `ZMGroup m n r hn hpow` agree iff they agree on `zmA` and `zmB`. -/
theorem zmGroup_hom_ext {G : Type*} [Group G]
    {φ ψ : ZMGroup m n r hn hpow →* G}
    (ha : φ (zmA m n r hn hpow) = ψ (zmA m n r hn hpow))
    (hb : φ (zmB m n r hn hpow) = ψ (zmB m n r hn hpow)) : φ = ψ := by
  have : NeZero n := ⟨hn.ne'⟩
  ext g
  obtain ⟨⟨u, v⟩, rfl⟩ := (zmElemEquiv m n r hn hpow).surjective g
  change φ (zmElem m n r hn hpow u v) = ψ (zmElem m n r hn hpow u v)
  have hu : u = (u.val : ZMod n) := (ZMod.natCast_zmod_val u).symm
  obtain ⟨z, hvz⟩ := ZMod.intCast_surjective v
  rw [zmElem_def, hu, ← hvz, ← zmB_pow, ← zmA_zpow, map_mul, map_mul, map_pow, map_pow,
    map_zpow, map_zpow, ha, hb]

/-! ### 5. Derived Subgroup and Center of `ZM(m, n, r)` -/

/-- Under `(m, r - 1) = 1`, the derived subgroup of `ZM(m, n, r)` is `⟨a⟩`. -/
theorem commutator_zmGroup (hr1 : m.Coprime (r - 1)) :
    commutator (ZMGroup m n r hn hpow) = Subgroup.zpowers (zmA m n r hn hpow) := by
  rw [SplitMetacyclicGroup.commutator_eq_zpowers]
  have hu : IsUnit (((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) - (1 : ZMod m)) := by
    have hsub : (((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) - 1 =
        -((((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) * ((r : ZMod m) - 1)) := by
      have hmul : (((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) * (r : ZMod m) = 1 := by
        rw [← coe_rUnit m n r hn hpow]
        exact Units.inv_mul _
      calc
        (((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) - 1 =
            (((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) -
              (((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) * (r : ZMod m) := by
          rw [hmul]
        _ = -((((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) * ((r : ZMod m) - 1)) := by
          ring
    rw [hsub]
    exact ((Units.isUnit _).mul (isUnit_sub_one_zmod hn hr1 hpow)).neg
  obtain ⟨w, hw⟩ := hu
  ext g
  rw [SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff, zmA_def, SplitMetacyclicGroup.a_def,
    SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨((((rUnit m n r hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) - 1) * i, by simp⟩
  · rintro ⟨i, rfl⟩
    refine ⟨((w⁻¹ : (ZMod m)ˣ) : ZMod m) * i, ?_⟩
    congr 2
    rw [← hw, ← mul_assoc, Units.mul_inv, one_mul]

/-- The center of `ZM(m, n, r)` is the cyclic subgroup generated by `b^{o_m(r)}`. -/
theorem center_zmGroup (hm : 0 < m) (hr1 : m.Coprime (r - 1)) :
    Subgroup.center (ZMGroup m n r hn hpow) =
      Subgroup.zpowers ((zmB m n r hn hpow) ^ orderOf (r : ZMod m)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  ext g
  obtain ⟨⟨u, v⟩, rfl⟩ := (zmElemEquiv m n r hn hpow).surjective g
  change zmElem m n r hn hpow u v ∈ Subgroup.center _ ↔
    zmElem m n r hn hpow u v ∈ Subgroup.zpowers ((zmB m n r hn hpow) ^ orderOf (r : ZMod m))
  have hu_cast : u = (u.val : ZMod n) := (ZMod.natCast_zmod_val u).symm
  constructor
  · intro hg
    have hcommA : zmElem m n r hn hpow u v * zmA m n r hn hpow =
        zmA m n r hn hpow * zmElem m n r hn hpow u v :=
      (Subgroup.mem_center_iff.mp hg (zmA m n r hn hpow)).symm
    have hcommB : zmElem m n r hn hpow u v * zmB m n r hn hpow =
        zmB m n r hn hpow * zmElem m n r hn hpow u v :=
      (Subgroup.mem_center_iff.mp hg (zmB m n r hn hpow)).symm
    have hA : zmA m n r hn hpow = zmElem m n r hn hpow ((0 : ℕ) : ZMod n) 1 := by
      simp [zmElem_zero_one]
    have hB : zmB m n r hn hpow = zmElem m n r hn hpow ((1 : ℕ) : ZMod n) 0 := by
      simp [zmElem_one_zero]
    rw [hu_cast, hA, zmElem_mul_nat, zmElem_mul_nat, zmElem_eq_iff] at hcommA
    rw [hu_cast, hB, zmElem_mul_nat, zmElem_mul_nat, zmElem_eq_iff] at hcommB
    have hru : (r : ZMod m) ^ u.val = 1 := by
      have h := hcommA.2
      simp only [pow_zero, one_mul, mul_one] at h
      have h' : (r : ZMod m) ^ u.val + v = 1 + v := by simpa [add_comm] using h.symm
      exact add_right_cancel h'
    have hv0 : v = 0 := by
      have h := hcommB.2
      simp only [pow_one, add_zero, mul_zero, zero_add] at h
      have hmul : v * ((r : ZMod m) - 1) = 0 := by
        calc
          v * ((r : ZMod m) - 1) = (r : ZMod m) * v - v := by ring
          _ = 0 := sub_eq_zero.mpr h
      exact (isUnit_sub_one_zmod hn hr1 hpow).mul_left_eq_zero.mp hmul
    have hd_dvd : orderOf (r : ZMod m) ∣ u.val := orderOf_dvd_of_pow_eq_one hru
    obtain ⟨k, hk⟩ := hd_dvd
    refine ⟨(k : ℤ), ?_⟩
    dsimp only
    rw [zpow_natCast, ← pow_mul, ← hk, hv0, hu_cast, zmElem_def, ← zmB_pow]
    simp
  · rintro ⟨k, hk⟩
    rw [← hk]
    refine Subgroup.zpow_mem (Subgroup.center _) ?_ k
    rw [Subgroup.mem_center_iff]
    intro x
    obtain ⟨⟨α, β⟩, rfl⟩ := (zmElemEquiv m n r hn hpow).surjective x
    change zmElem m n r hn hpow α β * (zmB m n r hn hpow) ^ orderOf (r : ZMod m) =
      (zmB m n r hn hpow) ^ orderOf (r : ZMod m) * zmElem m n r hn hpow α β
    have hα : α = (α.val : ZMod n) := (ZMod.natCast_zmod_val α).symm
    have hbd : (zmB m n r hn hpow) ^ orderOf (r : ZMod m) =
        zmElem m n r hn hpow (orderOf (r : ZMod m) : ZMod n) 0 := by
      rw [zmElem_def, ← zmB_pow]
      simp
    rw [hα, hbd, zmElem_mul_nat, zmElem_mul_nat, add_comm α.val]
    congr 1
    rw [pow_orderOf_eq_one, one_mul, add_zero, mul_zero, zero_add]

end ZMGroupStructure

end Papers.arxiv_2511_09982
