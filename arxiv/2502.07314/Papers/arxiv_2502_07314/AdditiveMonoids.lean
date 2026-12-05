module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranshu Gaba, Arnab Sur, "Recognizing
   Numbers", arXiv:2502.07314, https://arxiv.org/abs/2502.07314. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_07314/README.md.
-/

public import Papers.arxiv_2502_07314.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.NNRat.Defs

import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recognizing Numbers: Additive Monoids (Section 3)

Formalization of Section 3 (`sec:additive-monoids`, `main.tex:121-246`) of Pranshu Gaba and
Arnab Sur, *"Recognizing Numbers"* (`arXiv:2502.07314`), characterizing the recognizable
subsets of all additive monoids in Table 1 (`tab:additive-monoids-results`):
`(ℕ, +, 0)`, `(ℤ, +, 0)`, `(ℚ≥0, +, 0)`, `(ℚ, +, 0)`, `(ℝ, +, 0)`, `(ℂ, +, 0)`, and
`(ℝ≥0, +, 0)`.

## Main results

- `isAddRecognizable_nat_iff_isUltimatelyPeriodic` (§3.1, `main.tex:142-149`):
  `Rec(ℕ, +, 0)` consists precisely of the ultimately periodic subsets (also linked to
  `Cslib`'s unary regular languages via `freeMonoidUnitMulEquivNat`).
- `isAddRecognizable_int_iff_isPeriodic` (§3.2, `main.tex:151-163`):
  `Rec(ℤ, +, 0)` consists precisely of the periodic subsets.
- `isIdempotentElem_map_of_isArbitrarilyDivisible` (Proposition
  `prop:arbitrarily-divisible-monoid`, `main.tex:180-196`): the image of an arbitrarily
  divisible monoid under a morphism into a finite monoid is idempotent.
- `map_pow_eq_of_isArbitrarilyDivisible`, `map_root_eq_of_isArbitrarilyDivisible`,
  `map_root_pow_eq_of_isArbitrarilyDivisible` (Remark
  `rem:arbitrarily-divisible-monoid-rationals`, `main.tex:198-207`).
- `addRecSet_nnrat` (§3.3, `main.tex:209-215`):
  `Rec(ℚ≥0, +, 0) = {∅, {0}, {r | 0 < r}, Set.univ}`.
- `recSet_of_isArbitrarilyDivisible_group` (Proposition
  `prop:Rec-arbitrarily-divisible-group-trivial`, `main.tex:224-237`):
  an arbitrarily divisible group has only trivial recognizable subsets `{∅, Set.univ}`,
  yielding `addRecSet_rat`, `addRecSet_real`, and `addRecSet_complex`.
- `addRecSet_nnreal` (§3.5, `main.tex:239-245`):
  `Rec(ℝ≥0, +, 0) = {∅, {0}, {r | 0 < r}, Set.univ}`.
-/

public section

namespace Papers.arxiv_2502_07314

open scoped NNReal

/-! ### Section 3.1: Non-negative integers `(ℕ, +, 0)` -/

/-- The free monoid on a unary alphabet `Unit` is isomorphic to `Multiplicative ℕ`
(`main.tex:146`). -/
def freeMonoidUnitMulEquivNat : FreeMonoid Unit ≃* Multiplicative ℕ where
  toFun w := Multiplicative.ofAdd (FreeMonoid.toList w).length
  invFun n := FreeMonoid.ofList (List.replicate (Multiplicative.toAdd n) ())
  left_inv w := by
    change FreeMonoid.ofList (List.replicate (FreeMonoid.toList w).length ()) = w
    have hlist : List.replicate (FreeMonoid.toList w).length () = FreeMonoid.toList w := by
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
      simp
    simp [hlist]
  right_inv n := by
    simp
  map_mul' w₁ w₂ := by
    rw [← ofAdd_add]
    simp

/-- Recognizable subsets of `(ℕ, +, 0)` correspond to unary regular languages in `Cslib`
(`main.tex:147`). -/
theorem isAddRecognizable_nat_iff_isRegular_unary (X : Set ℕ) :
    IsAddRecognizable X ↔
      Language.IsRegular (({w : List Unit | w.length ∈ X}) : Language Unit) := by
  rw [isAddRecognizable_iff_multiplicative,
    ← isRecognizable_mulEquiv_preimage_iff freeMonoidUnitMulEquivNat,
    isRecognizable_freeMonoid_iff_isRegular]
  rfl

private lemma mem_iff_add_mul_of_ultimatelyPeriodic {X : Set ℕ} {p n₀ : ℕ}
    (hper : ∀ n, n₀ < n → (n ∈ X ↔ n + p ∈ X)) :
    ∀ k n, n₀ < n → (n ∈ X ↔ n + k * p ∈ X) := by
  intro k
  induction k with
  | zero =>
    intro n _
    simp
  | succ k ih =>
    intro n hn
    have h1 := ih n hn
    have h2 := hper (n + k * p) (by omega)
    have heq : n + (k + 1) * p = n + k * p + p := by ring
    rw [heq]
    exact h1.trans h2

/-- Section 3.1 (`main.tex:144`): a subset of `(ℕ, +, 0)` is additively recognizable if and
only if it is ultimately periodic. -/
theorem isAddRecognizable_nat_iff_isUltimatelyPeriodic (X : Set ℕ) :
    IsAddRecognizable X ↔ IsUltimatelyPeriodic X := by
  rw [isAddRecognizable_iff_exists_addMonoid, isUltimatelyPeriodic_iff]
  constructor
  · rintro ⟨N, _, _, φ, T, rfl⟩
    obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ φ n)
    wlog hlt : a < b generalizing a b
    · exact this b a hne.symm hab.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, max a 1, by positivity, fun n hn ↦ ?_⟩
    have ha : a ≤ n := le_trans (le_max_left a 1) hn.le
    have hφ : φ (n + (b - a)) = φ n := by
      have hdecomp : n = a + (n - a) := (Nat.add_sub_cancel' ha).symm
      calc
        φ (n + (b - a)) = φ (a + (n - a) + (b - a)) := by rw [← hdecomp]
        _ = φ (b + (n - a)) := by congr 1; omega
        _ = φ b + φ (n - a) := map_add φ b (n - a)
        _ = φ a + φ (n - a) := by rw [← hab]
        _ = φ (a + (n - a)) := (map_add φ a (n - a)).symm
        _ = φ n := by rw [← hdecomp]
    simp only [Set.mem_preimage, hφ]
  · rintro ⟨p, hp, n₀, _, hper⟩
    rw [← isAddRecognizable_iff_exists_addMonoid]
    let c : AddCon ℕ :=
      { r := fun x y ↦ x = y ∨ (n₀ < x ∧ n₀ < y ∧ x % p = y % p)
        iseqv :=
          { refl := fun _ ↦ Or.inl rfl
            symm := by
              rintro x y (rfl | ⟨hx, hy, hmod⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨hy, hx, hmod.symm⟩
            trans := by
              rintro x y z (rfl | ⟨hx, hy, hxy⟩) (rfl | ⟨hy', hz, hyz⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨hy', hz, hyz⟩
              · exact Or.inr ⟨hx, hy, hxy⟩
              · exact Or.inr ⟨hx, hz, hxy.trans hyz⟩ }
        add' := by
          intro x₁ y₁ x₂ y₂ h₁ h₂
          have hmod1 : x₁ % p = y₁ % p := by
            rcases h₁ with rfl | ⟨_, _, h⟩ <;> [rfl; exact h]
          have hmod2 : x₂ % p = y₂ % p := by
            rcases h₂ with rfl | ⟨_, _, h⟩ <;> [rfl; exact h]
          have hmod : (x₁ + x₂) % p = (y₁ + y₂) % p := by
            rw [Nat.add_mod, hmod1, hmod2, ← Nat.add_mod]
          rcases h₁ with rfl | ⟨hx₁, hy₁, _⟩
          · rcases h₂ with rfl | ⟨hx₂, hy₂, _⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨by omega, by omega, hmod⟩
          · exact Or.inr ⟨by omega, by omega, hmod⟩ }
    have hsurj : Function.Surjective (fun i : Fin (n₀ + 1 + p) ↦ c.mk' (i : ℕ)) := by
      intro q
      obtain ⟨n, rfl⟩ := c.mk'_surjective q
      by_cases hn : n ≤ n₀
      · exact ⟨⟨n, by omega⟩, rfl⟩
      · have hgt : n₀ < n := Nat.lt_of_not_ge hn
        let r : ℕ := (n - (n₀ + 1)) % p
        have hr : r < p := Nat.mod_lt _ hp
        refine ⟨⟨n₀ + 1 + r, by omega⟩, ?_⟩
        apply Quotient.sound
        right
        refine ⟨?_, hgt, ?_⟩
        · change n₀ < n₀ + 1 + r
          omega
        · change (n₀ + 1 + r) % p = n % p
          have hdecomp : n = (n₀ + 1) + (n - (n₀ + 1)) := by omega
          calc
            (n₀ + 1 + r) % p = ((n₀ + 1) % p + r % p) % p := Nat.add_mod _ _ _
            _ = ((n₀ + 1) % p + (n - (n₀ + 1)) % p) % p := by simp [r]
            _ = ((n₀ + 1) + (n - (n₀ + 1))) % p := (Nat.add_mod _ _ _).symm
            _ = n % p := by rw [← hdecomp]
    have _instFin : Finite c.Quotient := Finite.of_surjective _ hsurj
    have hrec := isAddRecognizable_of_finite_addMonoid c.mk' (c.mk' '' X)
    convert hrec using 1
    ext x
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      have hrel : c.r y x := Quotient.exact hxy
      rcases hrel with rfl | ⟨hy₀, hx₀, hmod⟩
      · exact hy
      · rcases le_total y x with hyx | hxy_le
        · have hxdiv := Nat.div_add_mod x p
          have hydiv := Nat.div_add_mod y p
          have hq : y / p ≤ x / p := Nat.div_le_div_right hyx
          have heq : x = y + (x / p - y / p) * p := by
            have hmul : (x / p - y / p) * p = p * (x / p) - p * (y / p) := by
              rw [Nat.sub_mul, mul_comm (x / p) p, mul_comm (y / p) p]
            have hle : p * (y / p) ≤ p * (x / p) := Nat.mul_le_mul_left p hq
            omega
          rw [heq]
          exact (mem_iff_add_mul_of_ultimatelyPeriodic hper (x / p - y / p) y hy₀).mp hy
        · have hxdiv := Nat.div_add_mod x p
          have hydiv := Nat.div_add_mod y p
          have hq : x / p ≤ y / p := Nat.div_le_div_right hxy_le
          have heq : y = x + (y / p - x / p) * p := by
            have hmul : (y / p - x / p) * p = p * (y / p) - p * (x / p) := by
              rw [Nat.sub_mul, mul_comm (y / p) p, mul_comm (x / p) p]
            have hle : p * (x / p) ≤ p * (y / p) := Nat.mul_le_mul_left p hq
            omega
          rw [heq] at hy
          exact (mem_iff_add_mul_of_ultimatelyPeriodic hper (y / p - x / p) x hx₀).mpr hy

/-! ### Section 3.2: Integers `(ℤ, +, 0)` -/

private lemma mem_iff_add_mul_int_of_periodic {X : Set ℤ} {p : ℕ}
    (hper : ∀ n : ℤ, n ∈ X ↔ n + (p : ℤ) ∈ X) (k : ℤ) (n : ℤ) :
    n ∈ X ↔ n + k * (p : ℤ) ∈ X := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have heq : n + ((k : ℤ) + 1) * (p : ℤ) = n + (k : ℤ) * (p : ℤ) + (p : ℤ) := by ring
    rw [heq]
    exact ih.trans (hper _)
  | pred k ih =>
    have heq : n + (-(k : ℤ) - 1) * (p : ℤ) + (p : ℤ) = n + (-(k : ℤ)) * (p : ℤ) := by ring
    exact ih.trans (by rw [← heq]; exact (hper _).symm)

/-- Section 3.2 (`main.tex:153`): a subset of `(ℤ, +, 0)` is additively recognizable if and
only if it is periodic. -/
theorem isAddRecognizable_int_iff_isPeriodic (X : Set ℤ) :
    IsAddRecognizable X ↔ IsPeriodic X := by
  rw [isAddRecognizable_iff_exists_addMonoid, isPeriodic_iff]
  constructor
  · rintro ⟨N, _, _, φ, T, rfl⟩
    obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ φ (n : ℤ))
    wlog hlt : a < b generalizing a b
    · exact this b a hne.symm hab.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, fun n ↦ ?_⟩
    have hzero : φ ((b - a : ℕ) : ℤ) = 0 := by
      have hcast : ((b - a : ℕ) : ℤ) = (b : ℤ) + -(a : ℤ) := by omega
      calc
        φ ((b - a : ℕ) : ℤ) = φ ((b : ℤ) + -(a : ℤ)) := by rw [hcast]
        _ = φ (b : ℤ) + φ (-(a : ℤ)) := map_add φ _ _
        _ = φ (a : ℤ) + φ (-(a : ℤ)) := by rw [← hab]
        _ = φ ((a : ℤ) + -(a : ℤ)) := (map_add φ _ _).symm
        _ = 0 := by simp
    have hφ : φ (n + ((b - a : ℕ) : ℤ)) = φ n := by
      rw [map_add, hzero, add_zero]
    simp only [Set.mem_preimage, hφ]
  · rintro ⟨p, hp, hper⟩
    rw [← isAddRecognizable_iff_exists_addMonoid]
    have _instNeZero : NeZero p := ⟨hp.ne'⟩
    let φ : ℤ →+ ZMod p := Int.castAddHom (ZMod p)
    have hrec := isAddRecognizable_of_finite_addMonoid φ (φ '' X)
    convert hrec using 1
    ext x
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      have hdvd : (p : ℤ) ∣ x - y := by
        have hcast : (y : ZMod p) = (x : ZMod p) := hxy
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub y x p).mp hcast
      obtain ⟨k, hk⟩ := hdvd
      have heq : x = y + k * (p : ℤ) := by linarith
      rw [heq]
      exact (mem_iff_add_mul_int_of_periodic hper k y).mp hy

/-! ### Section 3.3: Arbitrarily Divisible Monoids and `(ℚ≥0, +, 0)` -/

private lemma pow_add_mul_eq_of_pow_eq {N : Type*} [Monoid N] {n : N} {a d : ℕ}
    (h : n ^ a = n ^ (a + d)) : ∀ t s, a ≤ s → n ^ (s + t * d) = n ^ s := by
  intro t
  induction t with
  | zero =>
    intro s _
    simp
  | succ t ih =>
    intro s hs
    have hstep : n ^ (s + d) = n ^ s := by
      have hs' : s = (s - a) + a := (Nat.sub_add_cancel hs).symm
      calc
        n ^ (s + d) = n ^ ((s - a) + (a + d)) := by congr 1; omega
        _ = n ^ (s - a) * n ^ (a + d) := pow_add n _ _
        _ = n ^ (s - a) * n ^ a := by rw [← h]
        _ = n ^ ((s - a) + a) := (pow_add n _ _).symm
        _ = n ^ s := by rw [← hs']
    calc
      n ^ (s + (t + 1) * d) = n ^ (s + d + t * d) := by congr 1; ring
      _ = n ^ (s + d) := ih (s + d) (by omega)
      _ = n ^ s := hstep

private lemma idempotent_pow_eq_self {N : Type*} [Monoid N] {e : N}
    (he : IsIdempotentElem e) {k : ℕ} (hk : 0 < k) : e ^ k = e := by
  cases k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ m =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih (Nat.succ_pos m)]
      exact he

/-- Proposition `prop:arbitrarily-divisible-monoid` (`main.tex:180-196`):
if `M` is an arbitrarily divisible monoid, `N` is a finite monoid, and `φ : M →* N`, then
every element in the image `φ(M)` is idempotent. -/
theorem isIdempotentElem_map_of_isArbitrarilyDivisible {M N : Type*} [Monoid M] [Monoid N]
    [Finite N] (hM : IsArbitrarilyDivisible M) (φ : M →* N) (m : M) :
    IsIdempotentElem (φ m) := by
  classical
  have _instFintype : Fintype N := Fintype.ofFinite N
  let c : ℕ := Nat.card N
  have hc_pos : 0 < c := Nat.card_pos_iff.mpr ⟨⟨1⟩, inferInstance⟩
  obtain ⟨r, hr⟩ := isArbitrarilyDivisible_iff.mp hM m c.factorial (Nat.factorial_pos c)
  let n : N := φ r
  have hcard : Fintype.card N < Fintype.card (Fin (c + 1)) := by
    have : Fintype.card N = c := (Nat.card_eq_fintype_card (α := N)).symm
    simp [this]
  obtain ⟨i, j, hij, hpow⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun idx : Fin (c + 1) ↦ n ^ (idx.val + 1)) hcard
  have hab : ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ c + 1 ∧ n ^ a = n ^ b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i.val + 1, j.val + 1, by omega, by omega, by omega, hpow⟩
    · exact ⟨j.val + 1, i.val + 1, by omega, by omega, by omega, hpow.symm⟩
  obtain ⟨a, b, ha_pos, hab_lt, hb_le, hnab⟩ := hab
  let d : ℕ := b - a
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hab_lt
  let q : ℕ := (a + d - 1) / d
  let k : ℕ := d * q
  have hdiv : k + (a + d - 1) % d = a + d - 1 := Nat.div_add_mod (a + d - 1) d
  have hmod : (a + d - 1) % d < d := Nat.mod_lt (a + d - 1) hd_pos
  have hk_ge : a ≤ k := by omega
  have hk_lt : k < b := by omega
  have hk_pos : 0 < k := lt_of_lt_of_le ha_pos hk_ge
  have hk_le : k ≤ c := by omega
  have hnab' : n ^ a = n ^ (a + d) := by
    have : a + d = b := by omega
    rw [this]
    exact hnab
  have hidem : IsIdempotentElem (n ^ k) := by
    change n ^ k * n ^ k = n ^ k
    rw [← pow_add]
    have hkq : k + k = k + q * d := by ring
    rw [hkq]
    exact pow_add_mul_eq_of_pow_eq hnab' q k hk_ge
  have hdvd : k ∣ c.factorial := Nat.dvd_factorial hk_pos hk_le
  obtain ⟨k', hk'⟩ := hdvd
  have hk'_pos : 0 < k' := by
    by_contra h0
    have hk'0 : k' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk'0, mul_zero] at hk'
    exact (Nat.factorial_pos c).ne' hk'
  have hφm : φ m = n ^ k := by
    calc
      φ m = φ (r ^ c.factorial) := by rw [hr]
      _ = n ^ c.factorial := map_pow φ r c.factorial
      _ = n ^ (k * k') := by rw [hk']
      _ = (n ^ k) ^ k' := pow_mul n k k'
      _ = n ^ k := idempotent_pow_eq_self hidem hk'_pos
  rw [hφm]
  exact hidem

/-- Proposition `prop:arbitrarily-divisible-monoid` (submonoid form, `main.tex:181`):
the image submonoid `φ(M)` is an idempotent monoid. -/
theorem isIdempotentMonoid_mrange_of_isArbitrarilyDivisible {M N : Type*} [Monoid M] [Monoid N]
    [Finite N] (hM : IsArbitrarilyDivisible M) (φ : M →* N) :
    IsIdempotentMonoid (MonoidHom.mrange φ) := by
  rw [isIdempotentMonoid_iff]
  rintro ⟨_, m, rfl⟩
  apply Subtype.ext
  exact isIdempotentElem_map_of_isArbitrarilyDivisible hM φ m

/-- Additive form of Proposition `prop:arbitrarily-divisible-monoid`:
if `M` is an additively arbitrarily divisible monoid and `φ : M →+ N` into a finite additive
monoid `N`, then `φ m + φ m = φ m` for all `m : M`. -/
theorem add_self_map_of_isAddArbitrarilyDivisible {M N : Type*} [AddMonoid M] [AddMonoid N]
    [Finite N] (hM : IsAddArbitrarilyDivisible M) (φ : M →+ N) (m : M) :
    φ m + φ m = φ m := by
  have hM' : IsArbitrarilyDivisible (Multiplicative M) :=
    (isAddArbitrarilyDivisible_iff_multiplicative M).mp hM
  have _instFin : Finite (Multiplicative N) := Finite.of_equiv N Multiplicative.ofAdd
  have hid := isIdempotentElem_map_of_isArbitrarilyDivisible hM'
    (AddMonoidHom.toMultiplicative φ) (Multiplicative.ofAdd m)
  exact congrArg Multiplicative.toAdd hid

/-- Remark `rem:arbitrarily-divisible-monoid-rationals` (part 1, `main.tex:202`):
for an arbitrarily divisible monoid `M`, finite monoid `N`, and `φ : M →* N`,
`φ (m ^ p) = φ m` for every positive integer `p`. -/
theorem map_pow_eq_of_isArbitrarilyDivisible {M N : Type*} [Monoid M] [Monoid N] [Finite N]
    (hM : IsArbitrarilyDivisible M) (φ : M →* N) (m : M) {p : ℕ} (hp : 0 < p) :
    φ (m ^ p) = φ m := by
  rw [map_pow]
  exact idempotent_pow_eq_self (isIdempotentElem_map_of_isArbitrarilyDivisible hM φ m) hp

/-- Remark `rem:arbitrarily-divisible-monoid-rationals` (part 2, `main.tex:204`):
if `r ^ q = m` with `q > 0`, then `φ r = φ m`. -/
theorem map_root_eq_of_isArbitrarilyDivisible {M N : Type*} [Monoid M] [Monoid N] [Finite N]
    (hM : IsArbitrarilyDivisible M) (φ : M →* N) {m r : M} {q : ℕ} (hq : 0 < q)
    (hr : r ^ q = m) : φ r = φ m := by
  rw [← hr, map_pow_eq_of_isArbitrarilyDivisible hM φ r hq]

/-- Remark `rem:arbitrarily-divisible-monoid-rationals` (part 3, `main.tex:205`):
if `r ^ q = m` with `p, q > 0`, then `φ (r ^ p) = φ m`. -/
theorem map_root_pow_eq_of_isArbitrarilyDivisible {M N : Type*} [Monoid M] [Monoid N] [Finite N]
    (hM : IsArbitrarilyDivisible M) (φ : M →* N) {m r : M} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hr : r ^ q = m) : φ (r ^ p) = φ m := by
  rw [map_pow_eq_of_isArbitrarilyDivisible hM φ r hp,
    map_root_eq_of_isArbitrarilyDivisible hM φ hq hr]

/-- Additive form of Remark `rem:arbitrarily-divisible-monoid-rationals`:
for `p, q > 0` and `q • r = m`, `φ (p • r) = φ m`. -/
theorem map_addRoot_nsmul_eq_of_isAddArbitrarilyDivisible {M N : Type*} [AddMonoid M]
    [AddMonoid N] [Finite N] (hM : IsAddArbitrarilyDivisible M) (φ : M →+ N) {m r : M}
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : q • r = m) : φ (p • r) = φ m := by
  have hM' : IsArbitrarilyDivisible (Multiplicative M) :=
    (isAddArbitrarilyDivisible_iff_multiplicative M).mp hM
  have _instFin : Finite (Multiplicative N) := Finite.of_equiv N Multiplicative.ofAdd
  have hr' : (Multiplicative.ofAdd r) ^ q = Multiplicative.ofAdd m := by
    simpa [← ofAdd_nsmul] using congrArg Multiplicative.ofAdd hr
  have h := map_root_pow_eq_of_isArbitrarilyDivisible hM'
    (AddMonoidHom.toMultiplicative φ) hp hq hr'
  exact congrArg Multiplicative.toAdd h

/-- `(ℚ≥0, +, 0)` is additively arbitrarily divisible (`main.tex:209`). -/
theorem isAddArbitrarilyDivisible_nnrat : IsAddArbitrarilyDivisible ℚ≥0 := by
  rw [isAddArbitrarilyDivisible_iff]
  intro r k hk
  refine ⟨r / (k : ℚ≥0), ?_⟩
  rw [nsmul_eq_mul, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr hk.ne'

/-- Every additive morphism from `(ℚ≥0, +, 0)` to a finite additive monoid is constant on
positive rationals (`main.tex:210`). -/
theorem map_pos_eq_map_one_nnrat {N : Type*} [AddMonoid N] [Finite N] (φ : ℚ≥0 →+ N)
    {r : ℚ≥0} (hr : 0 < r) : φ r = φ 1 := by
  have hnum : 0 < r.num := NNRat.num_pos.mpr hr
  have hden : 0 < r.den := r.den_pos
  let u : ℚ≥0 := (1 : ℚ≥0) / (r.den : ℚ≥0)
  have hq : r.den • u = (1 : ℚ≥0) := by
    rw [nsmul_eq_mul]
    exact mul_div_cancel₀ (1 : ℚ≥0) (Nat.cast_ne_zero.mpr hden.ne')
  have hp : r.num • u = r := by
    rw [nsmul_eq_mul, mul_one_div]
    exact NNRat.num_div_den r
  rw [← hp]
  exact map_addRoot_nsmul_eq_of_isAddArbitrarilyDivisible
    isAddArbitrarilyDivisible_nnrat φ hnum hden hq

private lemma addRecSet_eq_four_of_pos_const {M : Type*} [AddCommMonoid M] [One M]
    [PartialOrder M] [CanonicallyOrderedAdd M]
    (hconst : ∀ {N : Type} [AddMonoid N] [Finite N] (φ : M →+ N) (r : M), 0 < r → φ r = φ 1) :
    addRecSet M = {∅, {0}, {r : M | 0 < r}, Set.univ} := by
  classical
  ext S
  simp only [mem_addRecSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hS
    rcases isAddRecognizable_iff_exists_addMonoid.mp hS with ⟨N, _, _, φ, T, rfl⟩
    by_cases h0 : (0 : N) ∈ T <;> by_cases h1 : φ 1 ∈ T
    · right; right; right
      ext r
      rcases eq_or_lt_of_le (zero_le (a := r)) with rfl | hr
      · simp [h0]
      · simp [hconst φ r hr, h1]
    · right; left
      ext r
      rcases eq_or_lt_of_le (zero_le (a := r)) with rfl | hr
      · simp [h0]
      · simp [hconst φ r hr, h1, hr.ne']
    · right; right; left
      ext r
      rcases eq_or_lt_of_le (zero_le (a := r)) with rfl | hr
      · simp [h0]
      · simp [hconst φ r hr, h1, hr]
    · left
      ext r
      rcases eq_or_lt_of_le (zero_le (a := r)) with rfl | hr
      · simp [h0]
      · simp [hconst φ r hr, h1]
  · have _instFinW : Finite (WithZero Unit) := inferInstanceAs (Finite (Option Unit))
    have _instFin : Finite (Additive (WithZero Unit)) :=
      Finite.of_equiv (WithZero Unit) Additive.ofMul
    let ind : M →+ Additive (WithZero Unit) :=
      { toFun := fun r ↦
          if r = 0 then Additive.ofMul (1 : WithZero Unit) else Additive.ofMul (0 : WithZero Unit)
        map_zero' := by simp
        map_add' := fun x y ↦ by
          by_cases hx : x = 0 <;> by_cases hy : y = 0
          · subst hx hy
            simp
          · subst hx
            simp [hy]
          · subst hy
            simp [hx]
          · have hxy : x + y ≠ 0 := fun h ↦ hx (add_eq_zero.mp h).1
            simp [hx, hy, hxy, ← ofMul_mul] }
    have hne0 : (0 : Additive (WithZero Unit)) ≠ Additive.ofMul (0 : WithZero Unit) := by
      intro h
      exact one_ne_zero (Additive.ofMul.injective (by simpa [ofMul_one] using h))
    rintro (rfl | rfl | rfl | rfl)
    · exact isAddRecognizable_empty
    · have h := isAddRecognizable_of_finite_addMonoid ind {Additive.ofMul (1 : WithZero Unit)}
      convert h using 1
      ext r
      by_cases hr : r = 0 <;> simp [ind, hr]
    · have h := isAddRecognizable_of_finite_addMonoid ind {Additive.ofMul (0 : WithZero Unit)}
      convert h using 1
      ext r
      rcases eq_or_lt_of_le (zero_le (a := r)) with rfl | hr
      · simp [ind, hne0]
      · simp [ind, hr, hr.ne']
    · exact isAddRecognizable_univ

/-- Section 3.3 (`main.tex:211`): the recognizable subsets of `(ℚ≥0, +, 0)` are precisely
`∅`, `{0}`, `ℚ_{>0}`, and `ℚ≥0`. -/
theorem addRecSet_nnrat :
    addRecSet ℚ≥0 = {∅, {0}, {r : ℚ≥0 | 0 < r}, Set.univ} :=
  addRecSet_eq_four_of_pos_const (fun φ _ hr ↦ map_pos_eq_map_one_nnrat φ hr)

/-! ### Section 3.4: Arbitrarily Divisible Groups and `(ℚ, +, 0)`, `(ℝ, +, 0)`, `(ℂ, +, 0)` -/

/-- Every monoid homomorphism from an arbitrarily divisible group `G` into a finite monoid `N`
maps every element to `1` (`main.tex:230-236`). -/
theorem map_eq_one_of_isArbitrarilyDivisible_group {G N : Type*} [Group G] [Monoid N] [Finite N]
    (hG : IsArbitrarilyDivisible G) (φ : G →* N) (g : G) : φ g = 1 := by
  have hid := isIdempotentElem_map_of_isArbitrarilyDivisible hG φ g
  calc
    φ g = φ g * 1 := (mul_one _).symm
    _ = φ g * (φ g * φ g⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one]
    _ = (φ g * φ g) * φ g⁻¹ := (mul_assoc _ _ _).symm
    _ = φ g * φ g⁻¹ := by rw [hid]
    _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

/-- Proposition `prop:Rec-arbitrarily-divisible-group-trivial` (`main.tex:224-237`):
if `G` is an arbitrarily divisible group, then `Rec(G) = {∅, G}`. -/
theorem recSet_of_isArbitrarilyDivisible_group {G : Type*} [Group G]
    (hG : IsArbitrarilyDivisible G) : recSet G = {∅, Set.univ} := by
  ext S
  simp only [mem_recSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hS
    rcases isRecognizable_iff_exists_monoid.mp hS with ⟨N, _, _, φ, T, rfl⟩
    by_cases h1 : (1 : N) ∈ T
    · right
      ext g
      simp [map_eq_one_of_isArbitrarilyDivisible_group hG φ g, h1]
    · left
      ext g
      simp [map_eq_one_of_isArbitrarilyDivisible_group hG φ g, h1]
  · rintro (rfl | rfl)
    · exact isRecognizable_empty
    · exact isRecognizable_univ

/-- Additive form of Proposition `prop:Rec-arbitrarily-divisible-group-trivial`:
if `G` is an additively arbitrarily divisible group, then `Rec(G, +, 0) = {∅, G}`. -/
theorem addRecSet_of_isAddArbitrarilyDivisible_group {G : Type*} [AddGroup G]
    (hG : IsAddArbitrarilyDivisible G) : addRecSet G = {∅, Set.univ} := by
  have hG' : IsArbitrarilyDivisible (Multiplicative G) :=
    (isAddArbitrarilyDivisible_iff_multiplicative G).mp hG
  have hrec := recSet_of_isArbitrarilyDivisible_group hG'
  ext S
  simp only [mem_addRecSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [isAddRecognizable_iff_multiplicative]
  have hmem : ((Multiplicative.toAdd : Multiplicative G → G) ⁻¹' S) ∈ recSet (Multiplicative G) ↔
      ((Multiplicative.toAdd : Multiplicative G → G) ⁻¹' S) ∈ ({∅, Set.univ} : Set _) := by
    rw [hrec]
  simp only [mem_recSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rw [hmem]
  constructor
  · rintro (h | h)
    · left
      ext x
      have hx : Multiplicative.ofAdd x ∈ (Multiplicative.toAdd ⁻¹' S) ↔
          Multiplicative.ofAdd x ∈ (∅ : Set (Multiplicative G)) := by rw [h]
      simpa using hx
    · right
      ext x
      have hx : Multiplicative.ofAdd x ∈ (Multiplicative.toAdd ⁻¹' S) ↔
          Multiplicative.ofAdd x ∈ (Set.univ : Set (Multiplicative G)) := by rw [h]
      simpa using hx
  · rintro (rfl | rfl)
    · left; rfl
    · right; rfl

/-- `(ℚ, +, 0)` is additively arbitrarily divisible (`main.tex:219-221`). -/
theorem isAddArbitrarilyDivisible_rat : IsAddArbitrarilyDivisible ℚ := by
  rw [isAddArbitrarilyDivisible_iff]
  intro q k hk
  refine ⟨q / (k : ℚ), ?_⟩
  rw [nsmul_eq_mul, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr hk.ne'

/-- `(ℝ, +, 0)` is additively arbitrarily divisible (`main.tex:219-221`). -/
theorem isAddArbitrarilyDivisible_real : IsAddArbitrarilyDivisible ℝ := by
  rw [isAddArbitrarilyDivisible_iff]
  intro r k hk
  refine ⟨r / (k : ℝ), ?_⟩
  rw [nsmul_eq_mul, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr hk.ne'

/-- `(ℂ, +, 0)` is additively arbitrarily divisible (`main.tex:219-221`). -/
theorem isAddArbitrarilyDivisible_complex : IsAddArbitrarilyDivisible ℂ := by
  rw [isAddArbitrarilyDivisible_iff]
  intro z k hk
  refine ⟨z / (k : ℂ), ?_⟩
  rw [nsmul_eq_mul, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr hk.ne'

/-- Section 3.4 / Table 1 (`main.tex:134, 219-227`): `Rec(ℚ, +, 0) = {∅, ℚ}`. -/
theorem addRecSet_rat : addRecSet ℚ = {∅, Set.univ} :=
  addRecSet_of_isAddArbitrarilyDivisible_group isAddArbitrarilyDivisible_rat

/-- Section 3.4 / Table 1 (`main.tex:135, 219-227`): `Rec(ℝ, +, 0) = {∅, ℝ}`. -/
theorem addRecSet_real : addRecSet ℝ = {∅, Set.univ} :=
  addRecSet_of_isAddArbitrarilyDivisible_group isAddArbitrarilyDivisible_real

/-- Section 3.4 / Table 1 (`main.tex:136, 219-227`): `Rec(ℂ, +, 0) = {∅, ℂ}`. -/
theorem addRecSet_complex : addRecSet ℂ = {∅, Set.univ} :=
  addRecSet_of_isAddArbitrarilyDivisible_group isAddArbitrarilyDivisible_complex

/-! ### Section 3.5: Non-negative reals `(ℝ≥0, +, 0)` -/

/-- `(ℝ≥0, +, 0)` is additively arbitrarily divisible (`main.tex:241`). -/
theorem isAddArbitrarilyDivisible_nnreal : IsAddArbitrarilyDivisible ℝ≥0 := by
  rw [isAddArbitrarilyDivisible_iff]
  intro r k hk
  refine ⟨r / (k : ℝ≥0), ?_⟩
  rw [nsmul_eq_mul, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr hk.ne'

/-- Every additive morphism from `(ℝ≥0, +, 0)` to a finite additive monoid is constant on
positive reals (`main.tex:241-245`). -/
theorem map_pos_eq_map_one_nnreal {N : Type*} [AddMonoid N] [Finite N] (φ : ℝ≥0 →+ N)
    {r : ℝ≥0} (hr : 0 < r) : φ r = φ 1 := by
  have hrat : ∀ q : ℚ≥0, 0 < q → φ (q : ℝ≥0) = φ 1 := by
    intro q hq
    let ι : ℚ≥0 →+ ℝ≥0 := NNRat.castHom ℝ≥0
    have hcomp := map_pos_eq_map_one_nnrat (φ.comp ι) hq
    simpa [ι] using hcomp
  obtain ⟨p, hp0, hp_pos, hp_lt⟩ := (NNReal.lt_iff_exists_rat_btwn 0 r).mp hr
  obtain ⟨q, hq0, hq_gt, _⟩ := (NNReal.lt_iff_exists_rat_btwn r (r + 1)).mp (lt_add_one r)
  let pnn : ℚ≥0 := ⟨p, hp0⟩
  let qnn : ℚ≥0 := ⟨q, hq0⟩
  have hp_coe : (pnn : ℝ≥0) = Real.toNNReal p := by
    apply Subtype.ext
    change (p : ℝ) = max (p : ℝ) 0
    have : (0 : ℝ) ≤ (p : ℝ) := Rat.cast_nonneg.mpr hp0
    exact (max_eq_left this).symm
  have hq_coe : (qnn : ℝ≥0) = Real.toNNReal q := by
    apply Subtype.ext
    change (q : ℝ) = max (q : ℝ) 0
    have : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq0
    exact (max_eq_left this).symm
  have hp_nnpos : 0 < pnn := by
    have : (0 : ℝ≥0) < (pnn : ℝ≥0) := by rw [hp_coe]; exact hp_pos
    exact_mod_cast this
  have hq_nnpos : 0 < qnn := by
    have : (0 : ℝ≥0) < (qnn : ℝ≥0) := by rw [hq_coe]; exact lt_trans hr hq_gt
    exact_mod_cast this
  have hp_le : (pnn : ℝ≥0) ≤ r := by rw [hp_coe]; exact hp_lt.le
  have hr_le : r ≤ (qnn : ℝ≥0) := by rw [hq_coe]; exact hq_gt.le
  have hφp : φ (pnn : ℝ≥0) = φ 1 := hrat pnn hp_nnpos
  have hφq : φ (qnn : ℝ≥0) = φ 1 := hrat qnn hq_nnpos
  have h1 : φ (qnn : ℝ≥0) = φ r + φ (qnn : ℝ≥0) := by
    have hqeq : r + ((qnn : ℝ≥0) - r) = (qnn : ℝ≥0) := add_tsub_cancel_of_le hr_le
    calc
      φ (qnn : ℝ≥0) = φ (r + ((qnn : ℝ≥0) - r)) := by rw [hqeq]
      _ = φ r + φ ((qnn : ℝ≥0) - r) := map_add φ _ _
      _ = (φ r + φ r) + φ ((qnn : ℝ≥0) - r) := by
        rw [add_self_map_of_isAddArbitrarilyDivisible isAddArbitrarilyDivisible_nnreal φ r]
      _ = φ r + (φ r + φ ((qnn : ℝ≥0) - r)) := add_assoc _ _ _
      _ = φ r + φ (r + ((qnn : ℝ≥0) - r)) := by rw [← map_add]
      _ = φ r + φ (qnn : ℝ≥0) := by rw [hqeq]
  have h2 : φ r = φ r + φ (pnn : ℝ≥0) := by
    have hpeq : (pnn : ℝ≥0) + (r - (pnn : ℝ≥0)) = r := add_tsub_cancel_of_le hp_le
    calc
      φ r = φ ((pnn : ℝ≥0) + (r - (pnn : ℝ≥0))) := by rw [hpeq]
      _ = φ (pnn : ℝ≥0) + φ (r - (pnn : ℝ≥0)) := map_add φ _ _
      _ = (φ (pnn : ℝ≥0) + φ (pnn : ℝ≥0)) + φ (r - (pnn : ℝ≥0)) := by
        rw [add_self_map_of_isAddArbitrarilyDivisible isAddArbitrarilyDivisible_nnreal φ _]
      _ = φ (pnn : ℝ≥0) + (φ (pnn : ℝ≥0) + φ (r - (pnn : ℝ≥0))) := add_assoc _ _ _
      _ = φ (pnn : ℝ≥0) + φ ((pnn : ℝ≥0) + (r - (pnn : ℝ≥0))) := by rw [← map_add]
      _ = φ (pnn : ℝ≥0) + φ r := by rw [hpeq]
      _ = φ ((pnn : ℝ≥0) + r) := (map_add φ _ _).symm
      _ = φ (r + (pnn : ℝ≥0)) := by rw [add_comm]
      _ = φ r + φ (pnn : ℝ≥0) := map_add φ _ _
  calc
    φ r = φ r + φ (pnn : ℝ≥0) := h2
    _ = φ r + φ (qnn : ℝ≥0) := by rw [hφp, hφq]
    _ = φ (qnn : ℝ≥0) := h1.symm
    _ = φ 1 := hφq

/-- Section 3.5 / Table 1 (`main.tex:135, 245`): the recognizable subsets of `(ℝ≥0, +, 0)` are
precisely `∅`, `{0}`, `ℝ_{>0}`, and `ℝ≥0`. -/
theorem addRecSet_nnreal :
    addRecSet ℝ≥0 = {∅, {0}, {r : ℝ≥0 | 0 < r}, Set.univ} :=
  addRecSet_eq_four_of_pos_const (fun φ _ hr ↦ map_pos_eq_map_one_nnreal φ hr)

end Papers.arxiv_2502_07314
