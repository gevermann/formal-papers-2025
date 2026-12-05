module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "Secured
   Encryption scheme based on the Ree groups", arXiv:2504.17919,
   https://arxiv.org/abs/2504.17919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Sylow 3-Subgroup `Q(q)` of the Small Ree Group

This module formalizes the 3-parameter unipotent Sylow 3-subgroup `Q(q)` of the small Ree group
`Ree(q)` over a characteristic-3 finite field `F_q` with `q = 3^(2n + 1)` (`n > 0`, `p = 3^n`),
following `paper.md` (arXiv:2504.17919, Section "GENETAL ENCRYPTION
SCHEME BASED ON REE GROUPS", lines 27–50 and 117).

## Main definitions

- `Papers.arxiv_2504_17919.ReeSylow`: carrier `U(v, w, σ)` over a commutative ring `F` of
  characteristic 3 with parameter `n : ℕ` (where `3 * p = 3 ^ (n + 1)`), equipped with its exact
  `Group` instance.
- `Papers.arxiv_2504_17919.ReeSylow.alpha`, `beta`, `gamma`: the three coordinate embeddings
  `α(x) = U(x, 0, 0)`, `β(y) = U(0, y, 0)`, `γ(z) = U(0, 0, z)`.
- `Papers.arxiv_2504_17919.ReeSylow.derivedSubgroupQ1`: the abelian normal subgroup
  `Q₁(q) = {U(0, w, σ)}`.
- `Papers.arxiv_2504_17919.ReeSylow.projWS`, `projS`, `projV`, `projW`: the four coordinate
  projection maps used across the general and proposed encryption schemes.

## Main results

- `ReeSylow.eq_alpha_mul_beta_mul_gamma` and `ReeSylow.closure_generators_eq_top`: unique
  factorization `U(x, y, z) = α(x) * β(y) * γ(z)` and generation of `Q(q)`.
- `ReeSylow.card_eq_cube` and `ReeSylow.isPGroup_three`: `|Q(q)| = q^3` and `Q(q)` is a 3-group
  of exponent dividing 9 (`ReeSylow.pow_three_eq`, `ReeSylow.pow_nine_eq_one`).
- `ReeSylow.center_eq_range_gamma` and `ReeSylow.card_center`: `Z(Q(q)) = {U(0, 0, β)}` of size `q`.
- `ReeSylow.conj_of_v_eq_zero`: conjugation on `Q₁(q)` preserves the second coordinate and shifts
  the third coordinate by `ρ.v * y`.
- `ReeSylow.commutator_eq_derivedSubgroupQ1`: for `|F| = 3^(2n + 1)` with `0 < n`,
  `[Q(q), Q(q)] = Q₁(q)` of size `q^2`.
- `ReeSylow.paper_inverse_formula_counterexample`: refutation of the literal printed inverse
  formula `U(-x, -y - z^(3p+1), -z - xy + x^(3p+2))` (`paper.md:45`), alongside the verified
  repaired inverse replacing `z^(3p+1)` with `x^(3p+1)`.
- `ReeSylow.projWS_not_mulHom` and `ReeSylow.projS_not_mulHom`: counterexamples showing `φ₁` and
  `φ₂` (`paper.md:72, 134`) are not group homomorphisms on `Q(q)` (though they are homomorphisms
  on `Q₁(q)`).
-/

public section

namespace Papers.arxiv_2504_17919

/-- An element `U(v, w, σ)` of the 3-parameter Sylow 3-subgroup `Q(q)` of the small Ree group
`Ree(q)` over `F` with parameter `n : ℕ` (so `p = 3^n` and `3p = 3^(n + 1)`). -/
@[ext]
structure ReeSylow (F : Type*) (n : ℕ) where
  /-- First coordinate `v` (or `x`). -/
  v : F
  /-- Second coordinate `w` (or `y`). -/
  w : F
  /-- Third coordinate `σ` (or `z`). -/
  σ : F
  deriving DecidableEq

namespace ReeSylow

open scoped commutatorElement

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The Ree Frobenius exponent `3 * p = 3 ^ (n + 1)` where `p = 3 ^ n`. -/
abbrev reeExp (n : ℕ) : ℕ := 3 ^ (n + 1)

/-- The Ree Frobenius exponent `3 * p = 3 ^ (n + 1)` is always odd. -/
theorem odd_reeExp (n : ℕ) : Odd (reeExp n) :=
  Odd.pow (by decide : Odd 3)

section Carrier

variable {F : Type*} {n : ℕ}

/-- The canonical equivalence between `ReeSylow F n` and `F × F × F`. -/
def equivProd (F : Type*) (n : ℕ) : ReeSylow F n ≃ F × F × F where
  toFun u := (u.v, u.w, u.σ)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv u := by cases u; rfl
  right_inv t := by rcases t with ⟨x, y, z⟩; rfl

instance [Fintype F] : Fintype (ReeSylow F n) :=
  Fintype.ofEquiv (F × F × F) (equivProd F n).symm

/-- The cardinality of `Q(q)` is `|F|^3` (`paper.md:41, 50, 121`). -/
theorem card_eq_cube [Fintype F] :
    Fintype.card (ReeSylow F n) = Fintype.card F ^ 3 := by
  rw [Fintype.card_congr (equivProd F n), Fintype.card_prod, Fintype.card_prod]
  ring

end Carrier

section Coordinates

variable {F : Type*} {n : ℕ} [Zero F]

/-- First generator embedding `α(x) = U(x, 0, 0)` (`paper.md:39`). -/
def alpha (x : F) : ReeSylow F n := ⟨x, 0, 0⟩

/-- Second generator embedding `β(y) = U(0, y, 0)` (`paper.md:39`). -/
def beta (y : F) : ReeSylow F n := ⟨0, y, 0⟩

/-- Third generator embedding `γ(z) = U(0, 0, z)` (`paper.md:39`). -/
def gamma (z : F) : ReeSylow F n := ⟨0, 0, z⟩

@[simp] theorem alpha_v (x : F) : (alpha (n := n) x).v = x := by rfl
@[simp] theorem alpha_w (x : F) : (alpha (n := n) x).w = 0 := by rfl
@[simp] theorem alpha_σ (x : F) : (alpha (n := n) x).σ = 0 := by rfl

@[simp] theorem beta_v (y : F) : (beta (n := n) y).v = 0 := by rfl
@[simp] theorem beta_w (y : F) : (beta (n := n) y).w = y := by rfl
@[simp] theorem beta_σ (y : F) : (beta (n := n) y).σ = 0 := by rfl

@[simp] theorem gamma_v (z : F) : (gamma (n := n) z).v = 0 := by rfl
@[simp] theorem gamma_w (z : F) : (gamma (n := n) z).w = 0 := by rfl
@[simp] theorem gamma_σ (z : F) : (gamma (n := n) z).σ = z := by rfl

/-- Coordinate projection `φ₁(U(v, w, σ)) = U(0, w, σ)` (`paper.md:72, 134, 186`). -/
def projWS (u : ReeSylow F n) : ReeSylow F n := ⟨0, u.w, u.σ⟩

/-- Coordinate projection `φ₂(U(v, w, σ)) = U(0, 0, σ)` (`paper.md:134`). -/
def projS (u : ReeSylow F n) : ReeSylow F n := ⟨0, 0, u.σ⟩

/-- First-coordinate projection `U(v, w, σ) ↦ U(v, 0, 0)` (overloaded as `φ₁` in `paper.md:169`). -/
def projV (u : ReeSylow F n) : ReeSylow F n := ⟨u.v, 0, 0⟩

/-- Second-coordinate projection `U(v, w, σ) ↦ U(0, w, 0)` (overloaded as `φ₂` in
`paper.md:170`). -/
def projW (u : ReeSylow F n) : ReeSylow F n := ⟨0, u.w, 0⟩

@[simp] theorem projWS_v (u : ReeSylow F n) : (projWS u).v = 0 := by rfl
@[simp] theorem projWS_w (u : ReeSylow F n) : (projWS u).w = u.w := by rfl
@[simp] theorem projWS_σ (u : ReeSylow F n) : (projWS u).σ = u.σ := by rfl

@[simp] theorem projS_v (u : ReeSylow F n) : (projS u).v = 0 := by rfl
@[simp] theorem projS_w (u : ReeSylow F n) : (projS u).w = 0 := by rfl
@[simp] theorem projS_σ (u : ReeSylow F n) : (projS u).σ = u.σ := by rfl

@[simp] theorem projV_v (u : ReeSylow F n) : (projV u).v = u.v := by rfl
@[simp] theorem projV_w (u : ReeSylow F n) : (projV u).w = 0 := by rfl
@[simp] theorem projV_σ (u : ReeSylow F n) : (projV u).σ = 0 := by rfl

@[simp] theorem projW_v (u : ReeSylow F n) : (projW u).v = 0 := by rfl
@[simp] theorem projW_w (u : ReeSylow F n) : (projW u).w = u.w := by rfl
@[simp] theorem projW_σ (u : ReeSylow F n) : (projW u).σ = 0 := by rfl

/-- On elements with `v = 0`, `projWS` is the identity. -/
theorem projWS_of_v_eq_zero {u : ReeSylow F n} (hu : u.v = 0) : projWS u = u := by
  ext
  · exact hu.symm
  · rfl
  · rfl

end Coordinates

section GroupOperations

variable {F : Type*} {n : ℕ} [CommRing F]

/-- Identity element `U(0, 0, 0)` of `Q(q)`. -/
def one : ReeSylow F n := ⟨0, 0, 0⟩

/-- Group multiplication on `Q(q)` (`paper.md:44`):
`U(x₁, y₁, z₁) * U(x₂, y₂, z₂) =
 U(x₁ + x₂, y₁ + y₂ - x₁ x₂^(3p), z₁ + z₂ - x₂ y₁ + x₁ x₂^(3p+1) - x₁² x₂^(3p))`. -/
def mul (a b : ReeSylow F n) : ReeSylow F n :=
  ⟨a.v + b.v,
   a.w + b.w - a.v * b.v ^ reeExp n,
   a.σ + b.σ - b.v * a.w + a.v * b.v ^ (reeExp n + 1) - a.v ^ 2 * b.v ^ reeExp n⟩

/-- Repaired exact group inverse on `Q(q)`:
`U(x, y, z)⁻¹ = U(-x, -y - x^(3p+1), -z - xy + x^(3p+2))` (correcting the typo `z^(3p+1)` in
`paper.md:45` to `x^(3p+1)`). -/
def inv (a : ReeSylow F n) : ReeSylow F n :=
  ⟨-a.v,
   -a.w - a.v ^ (reeExp n + 1),
   -a.σ - a.v * a.w + a.v ^ (reeExp n + 2)⟩

/-- The literal inverse formula printed in `paper.md:45`:
`U(-x, -y - z^(3p + 1), -z - xy + x^(3p + 2))`. -/
def paperPrintedInv (a : ReeSylow F n) : ReeSylow F n :=
  ⟨-a.v,
   -a.w - a.σ ^ (reeExp n + 1),
   -a.σ - a.v * a.w + a.v ^ (reeExp n + 2)⟩

/-- `(-1) ^ (3 * p) = -1` in any commutative ring, since `3 * p` is odd. -/
theorem neg_one_pow_reeExp (n : ℕ) : (-1 : F) ^ reeExp n = -1 := by
  simpa using (odd_reeExp n).neg_pow (1 : F)

private lemma reeExp_pos (n : ℕ) : 0 < reeExp n :=
  Nat.pow_pos (by decide : 0 < 3)

private lemma zero_pow_reeExp (n : ℕ) : (0 : F) ^ reeExp n = 0 :=
  zero_pow (Nat.ne_of_gt (reeExp_pos n))

private lemma neg_pow_reeExp (x : F) : (-x) ^ reeExp n = -(x ^ reeExp n) :=
  (odd_reeExp n).neg_pow x

private lemma neg_pow_reeExp_succ (x : F) : (-x) ^ (reeExp n + 1) = x ^ (reeExp n + 1) := by
  rw [pow_succ, neg_pow_reeExp]
  ring

private lemma add_pow_reeExp [CharP F 3] (x y : F) :
    (x + y) ^ reeExp n = x ^ reeExp n + y ^ reeExp n :=
  add_pow_char_pow x y 3 (n + 1)

private lemma three_eq_zero [CharP F 3] : (3 : F) = 0 := by
  exact_mod_cast CharP.cast_eq_zero F 3

private lemma mul_assoc_aux [CharP F 3] (a b c : ReeSylow F n) :
    mul (mul a b) c = mul a (mul b c) := by
  have h3 : (3 : F) = 0 := three_eq_zero
  ext
  · change (a.v + b.v) + c.v = a.v + (b.v + c.v)
    ring
  · change (a.w + b.w - a.v * b.v ^ reeExp n) + c.w - (a.v + b.v) * c.v ^ reeExp n =
      a.w + (b.w + c.w - b.v * c.v ^ reeExp n) - a.v * (b.v + c.v) ^ reeExp n
    rw [add_pow_reeExp]
    ring
  · change (a.σ + b.σ - b.v * a.w + a.v * b.v ^ (reeExp n + 1) - a.v ^ 2 * b.v ^ reeExp n) +
        c.σ - c.v * (a.w + b.w - a.v * b.v ^ reeExp n) +
        (a.v + b.v) * c.v ^ (reeExp n + 1) - (a.v + b.v) ^ 2 * c.v ^ reeExp n =
      a.σ + (b.σ + c.σ - c.v * b.w + b.v * c.v ^ (reeExp n + 1) - b.v ^ 2 * c.v ^ reeExp n) -
        (b.v + c.v) * a.w + a.v * (b.v + c.v) ^ (reeExp n + 1) -
        a.v ^ 2 * (b.v + c.v) ^ reeExp n
    have hpow : (b.v + c.v) ^ (reeExp n + 1) =
        (b.v + c.v) * (b.v ^ reeExp n + c.v ^ reeExp n) := by
      rw [pow_succ', add_pow_reeExp]
    have hbp : b.v ^ (reeExp n + 1) = b.v * b.v ^ reeExp n := pow_succ' b.v (reeExp n)
    have hcp : c.v ^ (reeExp n + 1) = c.v * c.v ^ reeExp n := pow_succ' c.v (reeExp n)
    rw [hpow, add_pow_reeExp, hbp, hcp]
    linear_combination -a.v * b.v * c.v ^ reeExp n * h3

private lemma one_mul_aux (a : ReeSylow F n) : mul one a = a := by
  ext <;> dsimp [one, mul] <;> ring

private lemma mul_one_aux (a : ReeSylow F n) : mul a one = a := by
  ext
  · dsimp [one, mul]; ring
  · dsimp [one, mul]; rw [zero_pow_reeExp]; ring
  · dsimp [one, mul]; rw [pow_succ, zero_pow_reeExp]; ring

private lemma inv_mul_cancel_aux (a : ReeSylow F n) : mul (inv a) a = one := by
  ext
  · dsimp [one, mul, inv]; ring
  · dsimp [one, mul, inv]; rw [pow_succ']; ring
  · dsimp [one, mul, inv]
    have h1 : a.v ^ (reeExp n + 1) = a.v * a.v ^ reeExp n := pow_succ' a.v (reeExp n)
    have h2 : a.v ^ (reeExp n + 2) = a.v ^ 2 * a.v ^ reeExp n := by
      rw [pow_add, pow_two]; ring
    rw [h1, h2]
    ring

variable [CharP F 3]

/-- Group instance on `ReeSylow F n` over any characteristic-3 commutative ring `F`. -/
instance : Group (ReeSylow F n) where
  one := one
  mul := mul
  inv := inv
  mul_assoc := by intro a b c; exact mul_assoc_aux a b c
  one_mul := by intro a; exact one_mul_aux a
  mul_one := by intro a; exact mul_one_aux a
  inv_mul_cancel := by intro a; exact inv_mul_cancel_aux a

@[simp] theorem one_v : (1 : ReeSylow F n).v = 0 := by rfl
@[simp] theorem one_w : (1 : ReeSylow F n).w = 0 := by rfl
@[simp] theorem one_σ : (1 : ReeSylow F n).σ = 0 := by rfl

@[simp] theorem mul_v (a b : ReeSylow F n) : (a * b).v = a.v + b.v := by rfl

@[simp] theorem mul_w (a b : ReeSylow F n) :
    (a * b).w = a.w + b.w - a.v * b.v ^ reeExp n := by rfl

@[simp] theorem mul_σ (a b : ReeSylow F n) :
    (a * b).σ = a.σ + b.σ - b.v * a.w + a.v * b.v ^ (reeExp n + 1) -
      a.v ^ 2 * b.v ^ reeExp n := by rfl

@[simp] theorem inv_v (a : ReeSylow F n) : a⁻¹.v = -a.v := by rfl

@[simp] theorem inv_w (a : ReeSylow F n) : a⁻¹.w = -a.w - a.v ^ (reeExp n + 1) := by rfl

@[simp] theorem inv_σ (a : ReeSylow F n) :
    a⁻¹.σ = -a.σ - a.v * a.w + a.v ^ (reeExp n + 2) := by rfl

/-- The first-coordinate projection `U(v, w, σ) ↦ v` as a group homomorphism into
`Multiplicative F`. -/
def vHom : ReeSylow F n →* Multiplicative F where
  toFun u := Multiplicative.ofAdd u.v
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The `v`-coordinate of a list product is the sum of the `v`-coordinates. -/
theorem listProd_v (l : List (ReeSylow F n)) :
    l.prod.v = (l.map ReeSylow.v).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- Unique factorization `U(x, y, z) = α(x) * β(y) * γ(z)` (`paper.md:39`). -/
theorem eq_alpha_mul_beta_mul_gamma (u : ReeSylow F n) :
    u = alpha u.v * beta u.w * gamma u.σ := by
  ext <;> simp [pow_succ]

/-- Uniqueness of the `α(x) * β(y) * γ(z)` representation (`paper.md:37-40`). -/
theorem alpha_mul_beta_mul_gamma_injective {x₁ y₁ z₁ x₂ y₂ z₂ : F}
    (h : alpha (n := n) x₁ * beta y₁ * gamma z₁ = alpha x₂ * beta y₂ * gamma z₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have h1 : (⟨x₁, y₁, z₁⟩ : ReeSylow F n) = ⟨x₂, y₂, z₂⟩ := by
    rw [eq_alpha_mul_beta_mul_gamma ⟨x₁, y₁, z₁⟩, eq_alpha_mul_beta_mul_gamma ⟨x₂, y₂, z₂⟩]
    exact h
  exact ⟨congrArg ReeSylow.v h1, congrArg ReeSylow.w h1, congrArg ReeSylow.σ h1⟩

/-- The generators `α(x), β(y), γ(z)` generate `Q(q)` (`paper.md:34`). -/
theorem closure_generators_eq_top :
    Subgroup.closure
      (Set.range (alpha (F := F) (n := n)) ∪
       Set.range (beta (F := F) (n := n)) ∪
       Set.range (gamma (F := F) (n := n))) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  rw [eq_alpha_mul_beta_mul_gamma u]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
  · exact Subgroup.subset_closure (Or.inl (Or.inl ⟨u.v, rfl⟩))
  · exact Subgroup.subset_closure (Or.inl (Or.inr ⟨u.w, rfl⟩))
  · exact Subgroup.subset_closure (Or.inr ⟨u.σ, rfl⟩)

/-- Every cube in `Q(q)` is central: `U(x, y, z) ^ 3 = U(0, 0, -x^(3p + 2))`. -/
theorem pow_three_eq (u : ReeSylow F n) :
    u ^ 3 = gamma (-(u.v ^ (reeExp n + 2))) := by
  have h3 : (3 : F) = 0 := three_eq_zero
  rw [pow_succ, pow_two]
  ext
  · simp only [mul_v, gamma_v]
    linear_combination u.v * h3
  · simp only [mul_w, mul_v, gamma_w]
    linear_combination u.w * h3 - u.v * u.v ^ reeExp n * h3
  · simp only [mul_σ, mul_w, mul_v, gamma_σ]
    have h1 : u.v ^ (reeExp n + 1) = u.v * u.v ^ reeExp n := pow_succ' u.v (reeExp n)
    have h2 : u.v ^ (reeExp n + 2) = u.v ^ 2 * u.v ^ reeExp n := by
      rw [pow_add, pow_two]
      ring
    rw [h1, h2]
    linear_combination (u.σ - u.v * u.w) * h3

/-- Every element of `Q(q)` satisfies `u ^ 9 = 1`. -/
theorem pow_nine_eq_one (u : ReeSylow F n) : u ^ 9 = 1 := by
  have h9 : (9 : ℕ) = 3 * 3 := rfl
  rw [h9, pow_mul, pow_three_eq, pow_three_eq]
  ext <;> simp [pow_succ]

/-- `Q(q)` is a 3-group whenever `|F| = 3 ^ (2 * n + 1)`. -/
theorem isPGroup_three [Fintype F] (hcard : Fintype.card F = 3 ^ (2 * n + 1)) :
    IsPGroup 3 (ReeSylow F n) := by
  apply IsPGroup.of_card (n := 3 * (2 * n + 1))
  rw [Nat.card_eq_fintype_card, card_eq_cube, hcard, ← pow_mul, mul_comm]

/-- Membership in the center `Z(Q(q))`: `u ∈ Z(Q(q)) ↔ u.v = 0 ∧ u.w = 0` (`paper.md:49`). -/
theorem mem_center_iff (u : ReeSylow F n) :
    u ∈ Subgroup.center (ReeSylow F n) ↔ u.v = 0 ∧ u.w = 0 := by
  constructor
  · intro hu
    rw [Subgroup.mem_center_iff] at hu
    have h1 := congrArg ReeSylow.σ (hu (beta 1))
    simp only [mul_σ, beta_v, beta_w, beta_σ, pow_succ, mul_zero, zero_mul, sub_zero, add_zero,
      zero_add, mul_one] at h1
    have hv : u.v = 0 := by
      have : -u.v = 0 := by linear_combination h1
      exact neg_eq_zero.mp this
    have h2 := congrArg ReeSylow.σ (hu (alpha 1))
    simp only [mul_σ, alpha_v, alpha_w, alpha_σ, hv, zero_mul, zero_add, add_zero,
      sub_zero, one_mul, mul_zero, one_pow, zero_pow (by decide : 2 ≠ 0)] at h2
    have hw : u.w = 0 := by
      have : -u.w = 0 := by linear_combination -h2
      exact neg_eq_zero.mp this
    exact ⟨hv, hw⟩
  · rintro ⟨hv, hw⟩
    rw [Subgroup.mem_center_iff]
    intro g
    ext <;> simp [hv, hw, pow_succ]
    ring

instance [DecidableEq F] : DecidablePred (· ∈ Subgroup.center (ReeSylow F n)) :=
  fun u ↦ decidable_of_iff (u.v = 0 ∧ u.w = 0) (mem_center_iff u).symm

/-- The center `Z(Q(q))` is precisely `{U(0, 0, β) | β ∈ F}` (`paper.md:49`). -/
theorem center_eq_range_gamma :
    (Subgroup.center (ReeSylow F n) : Set (ReeSylow F n)) =
      Set.range (gamma (F := F) (n := n)) := by
  ext u
  simp only [SetLike.mem_coe, mem_center_iff, Set.mem_range]
  constructor
  · rintro ⟨hv, hw⟩
    exact ⟨u.σ, by ext <;> simp [hv, hw]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨rfl, rfl⟩

/-- The center `Z(Q(q))` is equivalent to `F`. -/
def centerEquiv : Subgroup.center (ReeSylow F n) ≃ F where
  toFun u := u.1.σ
  invFun z := ⟨gamma z, (mem_center_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv u := by
    rcases u with ⟨⟨v, w, σ⟩, hu⟩
    rw [mem_center_iff] at hu
    rcases hu with ⟨rfl, rfl⟩
    ext <;> rfl
  right_inv _ := rfl

/-- Cardinality of the center `Z(Q(q))` is `|F|` (`paper.md:49, 270`). -/
theorem card_center [Fintype F] [DecidableEq F] :
    Fintype.card (Subgroup.center (ReeSylow F n)) = Fintype.card F :=
  Fintype.card_congr centerEquiv

/-- Cardinality of the non-central set `Q(q) \ Z(Q(q))` is `|F|^3 - |F|`. -/
theorem card_compl_center [Fintype F] [DecidableEq F] :
    Fintype.card { u : ReeSylow F n // u ∉ Subgroup.center (ReeSylow F n) } =
      Fintype.card F ^ 3 - Fintype.card F := by
  have h := Fintype.card_subtype_compl (fun u : ReeSylow F n ↦ u ∈ Subgroup.center (ReeSylow F n))
  rw [card_eq_cube] at h
  have hcen : Fintype.card { u : ReeSylow F n // u ∈ Subgroup.center (ReeSylow F n) } =
      Fintype.card F := card_center (n := n)
  omega

end GroupOperations

/-- The subgroup `Q₁(q) = {U(0, w, σ) | w, σ ∈ F}` (`paper.md:117`). -/
def derivedSubgroupQ1 (F : Type*) (n : ℕ) [CommRing F] [CharP F 3] :
    Subgroup (ReeSylow F n) where
  carrier := { u | u.v = 0 }
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change (a * b).v = 0
    change a.v = 0 at ha
    change b.v = 0 at hb
    simp [ha, hb]
  inv_mem' {a} ha := by
    change a⁻¹.v = 0
    change a.v = 0 at ha
    simp [ha]

section DerivedSubgroupAndProjections

variable {F : Type*} {n : ℕ} [CommRing F] [CharP F 3]

/-- Membership in `Q₁(q)` holds iff the first coordinate `v` is zero. -/
theorem mem_derivedSubgroupQ1_iff (u : ReeSylow F n) :
    u ∈ derivedSubgroupQ1 F n ↔ u.v = 0 := Iff.rfl

instance [DecidableEq F] : DecidablePred (· ∈ derivedSubgroupQ1 F n) :=
  fun u ↦ decidable_of_iff (u.v = 0) (mem_derivedSubgroupQ1_iff u).symm

/-- `Q₁(q)` is normal in `Q(q)` (it is the kernel of `vHom`). -/
instance derivedSubgroupQ1_normal : (derivedSubgroupQ1 F n).Normal where
  conj_mem u hu g := by
    rw [mem_derivedSubgroupQ1_iff] at hu ⊢
    simp [hu]

/-- Multiplication on `Q₁(q)` (elements with `v = 0`) is componentwise addition. -/
theorem mul_of_v_eq_zero {a b : ReeSylow F n} (ha : a.v = 0) (hb : b.v = 0) :
    a * b = ⟨0, a.w + b.w, a.σ + b.σ⟩ := by
  ext <;> simp [ha, hb, pow_succ]

/-- Multiplication on the right by an element of `Q₁(q)` simply adds `w` and `σ`. -/
theorem mul_right_of_v_eq_zero (a : ReeSylow F n) {b : ReeSylow F n} (hb : b.v = 0) :
    a * b = ⟨a.v, a.w + b.w, a.σ + b.σ⟩ := by
  ext <;> simp [hb, pow_succ]

/-- Inverse of an element of `Q₁(q)` is componentwise negation. -/
theorem inv_of_v_eq_zero {a : ReeSylow F n} (ha : a.v = 0) :
    a⁻¹ = ⟨0, -a.w, -a.σ⟩ := by
  ext <;> simp [ha, pow_succ]

/-- Key conjugation law on `Q₁(q)`: conjugating `U(0, y, z)` by `ρ` preserves the `w`-coordinate
and shifts the `σ`-coordinate by `ρ.v * y`. This identity drives Step 2 of the proposed
decryption algorithm (`paper.md:221`). -/
theorem conj_of_v_eq_zero (ρ : ReeSylow F n) {u : ReeSylow F n} (hu : u.v = 0) :
    ρ * u * ρ⁻¹ = ⟨0, u.w, u.σ + ρ.v * u.w⟩ := by
  have h3 : (3 : F) = 0 := three_eq_zero
  rw [mul_right_of_v_eq_zero ρ hu]
  ext
  · simp
  · simp only [mul_w, inv_w, inv_v, neg_pow_reeExp]
    rw [pow_succ']
    ring
  · simp only [mul_σ, inv_σ, inv_v, neg_pow_reeExp, neg_pow_reeExp_succ]
    have h1 : ρ.v ^ (reeExp n + 1) = ρ.v * ρ.v ^ reeExp n := pow_succ' ρ.v (reeExp n)
    have h2 : ρ.v ^ (reeExp n + 2) = ρ.v ^ 2 * ρ.v ^ reeExp n := by
      rw [pow_add, pow_two]
      ring
    rw [h1, h2]
    linear_combination ρ.v ^ 2 * ρ.v ^ reeExp n * h3

/-- Central elements `U(0, 0, z)` commute with every element of `Q(q)`. -/
theorem conj_gamma (ρ : ReeSylow F n) (z : F) :
    ρ * gamma z * ρ⁻¹ = gamma z := by
  rw [conj_of_v_eq_zero ρ rfl]
  simp [gamma]

/-- `Q₁(q)` is equivalent to `F × F`. -/
def derivedSubgroupQ1Equiv : derivedSubgroupQ1 F n ≃ F × F where
  toFun u := (u.1.w, u.1.σ)
  invFun t := ⟨⟨0, t.1, t.2⟩, rfl⟩
  left_inv u := by
    rcases u with ⟨⟨v, w, σ⟩, hu⟩
    rw [mem_derivedSubgroupQ1_iff] at hu
    rcases hu with rfl
    ext <;> rfl
  right_inv _ := rfl

/-- Cardinality of `Q₁(q)` is `|F|^2` (`paper.md:117`). -/
theorem card_derivedSubgroupQ1 [Fintype F] [DecidableEq F] :
    Fintype.card (derivedSubgroupQ1 F n) = Fintype.card F ^ 2 := by
  rw [Fintype.card_congr derivedSubgroupQ1Equiv, Fintype.card_prod, sq]

/-- List product of elements in `Q₁(q)` sums their `w` and `σ` coordinates. -/
theorem listProd_of_v_eq_zero (l : List (ReeSylow F n)) (hl : ∀ u ∈ l, u.v = 0) :
    l.prod = ⟨0, (l.map ReeSylow.w).sum, (l.map ReeSylow.σ).sum⟩ := by
  induction l with
  | nil => ext <;> simp
  | cons a t ih =>
    have ha : a.v = 0 := hl a List.mem_cons_self
    have ht : ∀ u ∈ t, u.v = 0 := fun u hu ↦ hl u (List.mem_cons_of_mem a hu)
    rw [List.prod_cons, ih ht, mul_of_v_eq_zero ha rfl]
    simp

/-- First commutator identity: `⁅α(x), β(y)⁆ = γ(x * y)`. -/
theorem commutator_alpha_beta (x y : F) :
    ⁅alpha (n := n) x, beta (n := n) y⁆ = gamma (x * y) := by
  have h3 : (3 : F) = 0 := three_eq_zero
  rw [commutatorElement_def]
  have h1 : alpha (n := n) x * beta (n := n) y = ⟨x, y, 0⟩ := by
    ext <;> simp [pow_succ]
  rw [h1]
  have h2 : (⟨x, y, 0⟩ : ReeSylow F n) * (alpha x)⁻¹ = ⟨0, y, x * y⟩ := by
    ext
    · simp
    · simp only [mul_w, inv_w, inv_v, alpha_v, alpha_w, neg_pow_reeExp]
      rw [pow_succ']
      ring
    · simp only [mul_σ, inv_σ, inv_v, alpha_v, alpha_w, alpha_σ, neg_pow_reeExp,
        neg_pow_reeExp_succ]
      have hp1 : x ^ (reeExp n + 1) = x * x ^ reeExp n := pow_succ' x (reeExp n)
      have hp2 : x ^ (reeExp n + 2) = x ^ 2 * x ^ reeExp n := by
        rw [pow_add, pow_two]
        ring
      rw [hp1, hp2]
      linear_combination x ^ 2 * x ^ reeExp n * h3
  rw [h2, inv_of_v_eq_zero (beta_v y), mul_of_v_eq_zero rfl rfl]
  ext <;> simp

/-- Second commutator identity: `⁅α(x₁), α(x₂)⁆` has `v = 0` and
`w = x₂ * x₁^(3p) - x₁ * x₂^(3p)`. -/
theorem commutator_alpha_alpha_w (x₁ x₂ : F) :
    (⁅alpha (n := n) x₁, alpha (n := n) x₂⁆).v = 0 ∧
    (⁅alpha (n := n) x₁, alpha (n := n) x₂⁆).w = x₂ * x₁ ^ reeExp n - x₁ * x₂ ^ reeExp n := by
  rw [commutatorElement_def]
  constructor
  · simp
  · simp only [mul_w, mul_v, inv_w, inv_v, alpha_v, alpha_w, neg_pow_reeExp]
    have h1 : x₁ ^ (reeExp n + 1) = x₁ * x₁ ^ reeExp n := pow_succ' x₁ (reeExp n)
    have h2 : x₂ ^ (reeExp n + 1) = x₂ * x₂ ^ reeExp n := pow_succ' x₂ (reeExp n)
    rw [h1, h2]
    ring

/-- On `Q₁(q)` (elements with `v = 0`), `projWS` is the identity and hence a homomorphism. -/
theorem projWS_mul_of_v_eq_zero {a b : ReeSylow F n} (ha : a.v = 0) (hb : b.v = 0) :
    projWS (a * b) = projWS a * projWS b := by
  rw [mul_of_v_eq_zero ha hb, mul_of_v_eq_zero rfl rfl]
  rfl

/-- On `Q₁(q)` (elements with `v = 0`), `projS` is a group homomorphism. -/
theorem projS_mul_of_v_eq_zero {a b : ReeSylow F n} (ha : a.v = 0) (hb : b.v = 0) :
    projS (a * b) = projS a * projS b := by
  rw [mul_of_v_eq_zero ha hb, mul_of_v_eq_zero rfl rfl]
  ext <;> simp

/-- On `Q₁(q)` (elements with `v = 0`), `projW` is a group homomorphism. -/
theorem projW_mul_of_v_eq_zero {a b : ReeSylow F n} (ha : a.v = 0) (hb : b.v = 0) :
    projW (a * b) = projW a * projW b := by
  rw [mul_of_v_eq_zero ha hb, mul_of_v_eq_zero rfl rfl]
  ext <;> simp

/-- Counterexample to the literal inverse formula printed in `paper.md:45` (which writes
`-y - z^(3p + 1)` instead of `-y - x^(3p + 1)`): over any nontrivial characteristic-3 commutative
ring (including `GaloisField 3 (2 * n + 1)` for every `n > 0`), `U(0, 0, 1)` fails both left and
right inverse laws under `paperPrintedInv`. -/
theorem paper_inverse_formula_counterexample [Nontrivial F] :
    ∃ a : ReeSylow F n, a * paperPrintedInv a ≠ 1 ∧ paperPrintedInv a * a ≠ 1 := by
  refine ⟨gamma 1, ?_, ?_⟩
  · intro h
    have hw := congrArg ReeSylow.w h
    simp only [mul_w, paperPrintedInv, gamma_v, gamma_w, gamma_σ, one_pow, zero_mul, sub_zero,
      neg_zero, zero_sub, zero_add, one_w, neg_eq_zero] at hw
    exact one_ne_zero hw
  · intro h
    have hw := congrArg ReeSylow.w h
    simp only [mul_w, paperPrintedInv, gamma_v, gamma_w, gamma_σ, one_pow, neg_zero, zero_sub,
      zero_mul, sub_zero, add_zero, one_w, neg_eq_zero] at hw
    exact one_ne_zero hw

/-- Counterexample to the claim (`paper.md:72, 132–135`) that `φ₁(U(v, w, σ)) = U(0, w, σ)` is
a group homomorphism on `Q(q)`: for any nontrivial characteristic-3 ring (including `F_q`),
`projWS (α(1) * α(1)) ≠ projWS (α(1)) * projWS (α(1))`. -/
theorem projWS_not_mulHom [Nontrivial F] :
    ∃ a b : ReeSylow F n, projWS (a * b) ≠ projWS a * projWS b := by
  refine ⟨alpha 1, alpha 1, ?_⟩
  intro h
  have hw := congrArg ReeSylow.w h
  simp only [projWS_w, mul_w, alpha_v, alpha_w, projWS_v, zero_add, one_pow, mul_one,
    zero_sub, zero_mul, sub_zero, neg_eq_zero] at hw
  exact one_ne_zero hw

/-- Counterexample to the claim (`paper.md:132–135`) that `φ₂(U(v, w, σ)) = U(0, 0, σ)` is a
group homomorphism on `Q(q)`: `projS (β(1) * α(1)) ≠ projS (β(1)) * projS (α(1))`. -/
theorem projS_not_mulHom [Nontrivial F] :
    ∃ a b : ReeSylow F n, projS (a * b) ≠ projS a * projS b := by
  refine ⟨beta 1, alpha 1, ?_⟩
  intro h
  have hσ := congrArg ReeSylow.σ h
  simp only [projS_σ, mul_σ, beta_v, beta_w, beta_σ, alpha_v, alpha_σ, projS_v,
    projS_w, add_zero, mul_one, zero_mul, sub_zero, zero_sub,
    zero_pow (by decide : 2 ≠ 0), neg_eq_zero] at hσ
  exact one_ne_zero hσ

end DerivedSubgroupAndProjections

section DerivedSubgroupEquality

/-- In a finite field of order `3^(2n + 1)` with `0 < n`, the derived subgroup `[Q(q), Q(q)]`
equals `Q₁(q) = {U(0, w, σ)}` (`paper.md:117`). -/
theorem commutator_eq_derivedSubgroupQ1 {K : Type*} [Field K] [Fintype K] [CharP K 3]
    {n : ℕ} (hn : 0 < n) (hcard : Fintype.card K = 3 ^ (2 * n + 1)) :
    commutator (ReeSylow K n) = derivedSubgroupQ1 K n := by
  classical
  have hle : commutator (ReeSylow K n) ≤ derivedSubgroupQ1 K n := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, mem_derivedSubgroupQ1_iff, commutatorElement_def]
    simp
  apply le_antisymm hle
  have hgamma_mem : ∀ z : K, gamma (n := n) z ∈ commutator (ReeSylow K n) := fun z ↦ by
    have h := commutator_alpha_beta (n := n) (1 : K) z
    rw [one_mul] at h
    rw [← h]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  let S : AddSubgroup K :=
    { carrier := { y | beta (n := n) y ∈ commutator (ReeSylow K n) }
      zero_mem' := by
        change beta (n := n) (0 : K) ∈ commutator (ReeSylow K n)
        have : beta (n := n) (0 : K) = 1 := rfl
        rw [this]
        exact Subgroup.one_mem _
      add_mem' := fun {a b} ha hb ↦ by
        change beta (n := n) (a + b) ∈ commutator (ReeSylow K n)
        have : beta (n := n) (a + b) = beta a * beta b := by
          rw [mul_of_v_eq_zero rfl rfl]
          ext <;> simp
        rw [this]
        exact Subgroup.mul_mem _ ha hb
      neg_mem' := fun {a} ha ↦ by
        change beta (n := n) (-a) ∈ commutator (ReeSylow K n)
        have : beta (n := n) (-a) = (beta a)⁻¹ := by
          rw [inv_of_v_eq_zero rfl]
          ext <;> simp
        rw [this]
        exact Subgroup.inv_mem _ ha }
  have hS_mem : ∀ a t : K, a ^ (reeExp n + 1) * (t ^ reeExp n - t) ∈ S := fun a t ↦ by
    change beta (n := n) (a ^ (reeExp n + 1) * (t ^ reeExp n - t)) ∈ commutator (ReeSylow K n)
    set c := ⁅alpha (n := n) (a * t), alpha (n := n) a⁆
    have hc_mem : c ∈ commutator (ReeSylow K n) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    obtain ⟨hcv, hcw⟩ := commutator_alpha_alpha_w (n := n) (a * t) a
    have hw_eq : c.w = a ^ (reeExp n + 1) * (t ^ reeExp n - t) := by
      rw [hcw, mul_pow, pow_succ']
      ring
    have hbeta_eq : beta (n := n) c.w = c * gamma (-c.σ) := by
      rw [mul_of_v_eq_zero hcv rfl]
      ext <;> simp [c]
    rw [← hw_eq, hbeta_eq]
    exact Subgroup.mul_mem _ hc_mem (hgamma_mem (-c.σ))
  let φ : K →+ K :=
    { toFun := fun t ↦ t ^ reeExp n - t
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [add_pow_reeExp]; ring }
  let T : AddSubgroup K := φ.range
  have hTS : T ≤ S := by
    rintro y ⟨t, rfl⟩
    have h := hS_mem 1 t
    simpa [φ] using h
  have hpow_q : ∀ x : K, x ^ (3 ^ (2 * n + 1)) = x := fun x ↦ by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hker_le : Fintype.card φ.ker ≤ 3 := by
    have hsub : ∀ t ∈ φ.ker, t ∈ ({0, 1, -1} : Finset K) := by
      intro t ht
      rw [AddMonoidHom.mem_ker] at ht
      have ht1 : t ^ reeExp n = t := sub_eq_zero.mp ht
      have ht2 : t ^ (3 ^ (2 * n + 2)) = t := by
        have hexp : 3 ^ (2 * n + 2) = reeExp n * reeExp n := by
          dsimp [reeExp]
          rw [← pow_add]
          congr 1
          omega
        rw [hexp, pow_mul, ht1, ht1]
      have ht3 : t ^ 3 = t := by
        have hexp : 3 ^ (2 * n + 2) = 3 ^ (2 * n + 1) * 3 := by
          rw [← pow_succ]
        rw [hexp, pow_mul, hpow_q] at ht2
        exact ht2
      have hfac : t * (t - 1) * (t + 1) = 0 := by
        linear_combination ht3
      rcases mul_eq_zero.mp hfac with h01 | hneg
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · simp [h0]
        · simp [sub_eq_zero.mp h1]
      · simp [eq_neg_of_add_eq_zero_left hneg]
    have hcard_le : Fintype.card φ.ker ≤ ({0, 1, -1} : Finset K).card := by
      let f : φ.ker → ({0, 1, -1} : Finset K) := fun x ↦ ⟨x.1, hsub x.1 x.2⟩
      have hf : Function.Injective f := fun a b hab ↦
        Subtype.ext (congrArg (fun z : ({0, 1, -1} : Finset K) ↦ z.1) hab)
      exact (Fintype.card_le_of_injective f hf).trans (Fintype.card_coe _).le
    exact hcard_le.trans Finset.card_le_three
  have hker_mul_range : Fintype.card φ.ker * Fintype.card T = Fintype.card K := by
    have h1 := AddSubgroup.card_mul_index φ.ker
    have h2 : Fintype.card (K ⧸ φ.ker) = Fintype.card T :=
      Fintype.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, h2] at h1
    exact h1
  have hS_top : S = ⊤ := by
    by_contra hne
    have hS_lt : Fintype.card S < Fintype.card K := by
      have hsub_ne : (S : Set K) ≠ Set.univ := fun h ↦ hne (SetLike.ext' h)
      have hfin : (Finset.univ.filter (fun x : K ↦ x ∈ S)).card < Fintype.card K := by
        rw [← Finset.card_univ]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun h ↦ hsub_ne ?_⟩
        ext x
        simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
        have hx : x ∈ Finset.univ.filter (fun y : K ↦ y ∈ S) := by rw [h]; exact Finset.mem_univ x
        exact (Finset.mem_filter.mp hx).2
      simpa [Fintype.card_subtype] using hfin
    have hT_dvd_S : Fintype.card T ∣ Fintype.card S := by
      have h1 := AddSubgroup.card_mul_index (T.comap S.subtype)
      have heq : Fintype.card (T.comap S.subtype) = Fintype.card T := by
        refine Fintype.card_congr
          { toFun := fun x ↦ ⟨x.1.1, x.2⟩
            invFun := fun y ↦ ⟨⟨y.1, hTS y.2⟩, y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, heq] at h1
      exact ⟨(T.comap S.subtype).index, h1.symm⟩
    have hS_dvd_K : Fintype.card S ∣ Fintype.card K := by
      have h1 := AddSubgroup.card_mul_index S
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
      exact ⟨S.index, h1.symm⟩
    have hT_pos : 0 < Fintype.card T := Fintype.card_pos
    have h3T : Fintype.card K ≤ 3 * Fintype.card T := by
      calc Fintype.card K = Fintype.card φ.ker * Fintype.card T := hker_mul_range.symm
        _ ≤ 3 * Fintype.card T := Nat.mul_le_mul_right _ hker_le
    obtain ⟨m, hm⟩ := hT_dvd_S
    obtain ⟨k, hk⟩ := hS_dvd_K
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k ≤ 1 := by omega
      have hK_le : Fintype.card K ≤ Fintype.card S := by
        calc Fintype.card K = Fintype.card S * k := hk
          _ ≤ Fintype.card S * 1 := Nat.mul_le_mul_left _ hk1
          _ = Fintype.card S := mul_one _
      omega
    have hm_eq1 : m = 1 := by
      have hprod : m * k ≤ 3 := by
        have : Fintype.card T * (m * k) ≤ Fintype.card T * 3 := by
          calc Fintype.card T * (m * k) = Fintype.card S * k := by rw [hm]; ring
            _ = Fintype.card K := hk.symm
            _ ≤ 3 * Fintype.card T := h3T
            _ = Fintype.card T * 3 := by ring
        exact Nat.le_of_mul_le_mul_left this hT_pos
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm
        · exact hpos
      nlinarith
    have hcard_ST : Fintype.card S = Fintype.card T := by rw [hm, hm_eq1, mul_one]
    have hST : S = T := by
      ext x
      constructor
      · intro hx
        have hcard_eq : (Finset.univ.filter (fun y : K ↦ y ∈ T)).card =
            (Finset.univ.filter (fun y : K ↦ y ∈ S)).card := by
          simpa [Fintype.card_subtype] using hcard_ST.symm
        have hsub : Finset.univ.filter (fun y : K ↦ y ∈ T) ⊆
            Finset.univ.filter (fun y : K ↦ y ∈ S) := fun y hy ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact hTS hy
        have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
        have hx' : x ∈ Finset.univ.filter (fun y : K ↦ y ∈ T) := by
          rw [heq]; simp [hx]
        exact (Finset.mem_filter.mp hx').2
      · exact fun hx ↦ hTS hx
    have hT_gt1 : 1 < Fintype.card T := by
      have hK_ge : 27 ≤ Fintype.card K := by
        rw [hcard]
        have : 3 ≤ 2 * n + 1 := by omega
        calc (27 : ℕ) = 3 ^ 3 := by norm_num
          _ ≤ 3 ^ (2 * n + 1) := Nat.pow_le_pow_right (by decide) this
      omega
    obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ : ∃ t₀ : K, t₀ ∈ T ∧ t₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have : Fintype.card T ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        ext
        rw [hall a.1 a.2, hall b.1 b.2]
      omega
    have hpow_mem_T : ∀ a : K, a ^ (reeExp n + 1) * t₀ ∈ T := fun a ↦ by
      rcases ht₀_mem with ⟨s, rfl⟩
      rw [← hST]
      exact hS_mem a s
    have hpow_two_to_one : ∀ a b : K, a ^ (reeExp n + 1) = b ^ (reeExp n + 1) →
        a = b ∨ a = -b := by
      intro a b hab
      by_cases hb : b = 0
      · subst hb
        rw [zero_pow (Nat.succ_ne_zero _)] at hab
        exact Or.inl (eq_zero_of_pow_eq_zero hab)
      · set u := a / b
        have hu1 : u ^ (reeExp n + 1) = 1 := by
          dsimp [u]
          rw [div_pow, hab, div_self (pow_ne_zero _ hb)]
        have hu_p : u ^ (3 ^ n + 1) = 1 := by
          have h1 : u ^ ((reeExp n + 1) * 3 ^ n) = 1 := by
            rw [pow_mul, hu1, one_pow]
          have hexp : (reeExp n + 1) * 3 ^ n = 3 ^ (2 * n + 1) + 3 ^ n := by
            dsimp [reeExp]
            rw [add_mul, one_mul, ← pow_add]
            have hadd : n + 1 + n = 2 * n + 1 := by omega
            rw [hadd]
          rw [hexp, pow_add, hpow_q] at h1
          rwa [← pow_succ'] at h1
        have hu_sq : u ^ 2 = 1 := by
          have h3p3 : u ^ (reeExp n + 3) = 1 := by
            have hexp : reeExp n + 3 = (3 ^ n + 1) * 3 := by
              dsimp [reeExp]
              rw [add_mul, one_mul, pow_succ]
            rw [hexp, pow_mul, hu_p, one_pow]
          have hsplit : u ^ (reeExp n + 3) = u ^ (reeExp n + 1) * u ^ 2 := by
            rw [← pow_add]
          rw [hsplit, hu1, one_mul] at h3p3
          exact h3p3
        have hfac : (u - 1) * (u + 1) = 0 := by linear_combination hu_sq
        rcases mul_eq_zero.mp hfac with hpos | hneg
        · left
          have hu : u = 1 := sub_eq_zero.mp hpos
          exact (div_eq_one_iff_eq hb).mp hu
        · right
          have hu : u = -1 := eq_neg_of_add_eq_zero_left hneg
          have : a / b = -1 := hu
          rw [div_eq_iff hb] at this
          linear_combination this
    let img : Finset K := Finset.univ.image (fun a : K ↦ a ^ (reeExp n + 1) * t₀)
    have himg_sub : img ⊆ Finset.univ.filter (fun y : K ↦ y ∈ T) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
      simp [hpow_mem_T a]
    have hK_le_2img : Fintype.card K ≤ 2 * img.card := by
      have hcard_eq : Fintype.card K = ∑ y ∈ img,
          (Finset.univ.filter (fun a : K ↦ a ^ (reeExp n + 1) * t₀ = y)).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_image
          (fun a : K ↦ a ^ (reeExp n + 1) * t₀) Finset.univ]
      rw [hcard_eq]
      calc ∑ y ∈ img, (Finset.univ.filter (fun a : K ↦ a ^ (reeExp n + 1) * t₀ = y)).card
          ≤ ∑ _y ∈ img, 2 := by
            apply Finset.sum_le_sum
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
            have hsub : Finset.univ.filter
                (fun a : K ↦ a ^ (reeExp n + 1) * t₀ = b ^ (reeExp n + 1) * t₀) ⊆ {b, -b} := by
              intro a ha
              have hmul := (Finset.mem_filter.mp ha).2
              have hab := mul_right_cancel₀ ht₀_ne hmul
              rcases hpow_two_to_one a b hab with rfl | rfl <;> simp
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
        _ = 2 * img.card := by simp [mul_comm]
    have himg_le_T : img.card ≤ Fintype.card T := by
      simpa [Fintype.card_subtype] using Finset.card_le_card himg_sub
    have hK_le_2T : Fintype.card K ≤ 2 * Fintype.card T := by omega
    have hk_eq : Fintype.card K = k * Fintype.card T := by rw [hk, hcard_ST, mul_comm]
    have hk_odd : Odd k := by
      have hK_odd : Odd (Fintype.card K) := by
        rw [hcard]
        exact Odd.pow (by decide : Odd 3)
      rw [hk_eq] at hK_odd
      exact (Nat.odd_mul.mp hK_odd).1
    have hk_ge3 : 3 ≤ k := by
      rcases hk_odd with ⟨r, hr⟩
      omega
    have h3T_le : 3 * Fintype.card T ≤ Fintype.card K := by
      rw [hk_eq]
      exact Nat.mul_le_mul_right _ hk_ge3
    omega
  intro u hu
  rw [mem_derivedSubgroupQ1_iff] at hu
  have hu_eq : u = beta u.w * gamma u.σ := by
    rw [mul_of_v_eq_zero rfl rfl]
    ext <;> simp [hu]
  rw [hu_eq]
  have hbw : beta (n := n) u.w ∈ commutator (ReeSylow K n) := by
    have : u.w ∈ S := by rw [hS_top]; trivial
    exact this
  exact Subgroup.mul_mem _ hbw (hgamma_mem u.σ)

/-- Concrete finite-field specialization of `paper_inverse_formula_counterexample` over
`F_27 = GaloisField 3 3` (`n = 1`, `q = 27`, `p = 3`). -/
theorem paper_inverse_formula_counterexample_F27 :
    ∃ a : ReeSylow (GaloisField 3 3) 1,
      a * paperPrintedInv a ≠ 1 ∧ paperPrintedInv a * a ≠ 1 :=
  paper_inverse_formula_counterexample

/-- Concrete finite-field specializations over `F_27 = GaloisField 3 3` (`n = 1`) showing `φ₁` and
`φ₂` are not group homomorphisms on `Q(27)`. -/
theorem projWS_and_projS_not_mulHom_F27 :
    (∃ a b : ReeSylow (GaloisField 3 3) 1, projWS (a * b) ≠ projWS a * projWS b) ∧
    (∃ a b : ReeSylow (GaloisField 3 3) 1, projS (a * b) ≠ projS a * projS b) :=
  ⟨projWS_not_mulHom, projS_not_mulHom⟩

end DerivedSubgroupEquality

end ReeSylow

end Papers.arxiv_2504_17919
