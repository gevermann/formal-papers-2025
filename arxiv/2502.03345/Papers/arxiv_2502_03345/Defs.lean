module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis and Shannon M. Tefft,
   "Examining $H$-Closed Ducci Sequences on $\mathbb{Z}_m^n$", arXiv:2502.03345 (v1),
   https://arxiv.org/abs/2502.03345. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Cyclic Shift and Ducci Map Definitions on $\mathbb{Z}_m^n$

This module defines the cyclic shift $H$ (`Papers.arxiv_2502_03345.shift`), its permutation
bundling (`Papers.arxiv_2502_03345.shiftPerm`), its integer powers $H^\beta$
(`Papers.arxiv_2502_03345.shiftZPow`), the Ducci endomorphism $D = I + H$
(`Papers.arxiv_2502_03345.map`), and Ducci sequences (`Papers.arxiv_2502_03345.seq`), along
with their algebraic, iteration, and commutation APIs.

## Main declarations

- `Papers.arxiv_2502_03345.shift`, `Papers.arxiv_2502_03345.shiftPerm`,
  `Papers.arxiv_2502_03345.shiftZPow`: the cyclic shift
  $H(x_0, \dots, x_{n-1}) = (x_1, \dots, x_{n-1}, x_0)$ and its integer powers $H^\beta$ for
  $\beta \in \mathbb{Z}$.
- `Papers.arxiv_2502_03345.shiftAddMonoidHom`, `Papers.arxiv_2502_03345.shiftAddEquiv`,
  `Papers.arxiv_2502_03345.shiftLinear`: algebraic homomorphisms for $H$.
- `Papers.arxiv_2502_03345.map`, `Papers.arxiv_2502_03345.seq`,
  `Papers.arxiv_2502_03345.mapAddMonoidHom`, `Papers.arxiv_2502_03345.mapLinear`: the Ducci
  function $D = I + H$ and Ducci sequences $\{D^\alpha(\mathbf{u})\}_{\alpha=0}^\infty$.

## Source correspondence

- Abstract & Section 1, lines 47–58: `Papers.arxiv_2502_03345.map`,
  `Papers.arxiv_2502_03345.seq`
- Section 1, lines 76–79: `Papers.arxiv_2502_03345.shift`,
  `Papers.arxiv_2502_03345.map_eq_add_shift`
- Section 2, lines 153–155: `Papers.arxiv_2502_03345.map_shift`,
  `Papers.arxiv_2502_03345.map_shiftZPow`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_03345

section Shift

variable {n : ℕ} {R S : Type*}

/-- Cyclic shift operator $H$ on $n$-tuples, sending
$(x_0, x_1, \dots, x_{n-1})$ to $(x_1, x_2, \dots, x_{n-1}, x_0)$. -/
def shift (u : Fin n → R) (i : Fin n) : R :=
  u ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

lemma shift_apply_mk (u : Fin n → R) (i : Fin n) :
    shift u i = u ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ :=
  rfl

@[simp]
lemma shift_apply [NeZero n] (u : Fin n → R) (i : Fin n) :
    shift u i = u (i + 1) := by
  rw [shift_apply_mk]
  congr 1
  ext
  simp [Fin.add_def]

@[simp]
lemma shift_zero [Zero R] : shift (0 : Fin n → R) = 0 := rfl

@[simp]
lemma shift_add [Add R] (u v : Fin n → R) : shift (u + v) = shift u + shift v := rfl

@[simp]
lemma shift_neg [Neg R] (u : Fin n → R) : shift (-u) = -shift u := rfl

@[simp]
lemma shift_sub [Sub R] (u v : Fin n → R) : shift (u - v) = shift u - shift v := rfl

@[simp]
lemma shift_smul {M : Type*} [SMul M R] (c : M) (u : Fin n → R) :
    shift (c • u) = c • shift u :=
  rfl

@[simp]
lemma shift_const (x : R) : shift (fun _ : Fin n ↦ x) = fun _ ↦ x := rfl

lemma comp_shift (f : R → S) (u : Fin n → R) : f ∘ shift u = shift (f ∘ u) := rfl

/-- Explicit formula for the $r$-th iterate of `Papers.arxiv_2502_03345.shift` evaluated at index
`i`. -/
lemma shift_iterate_apply_mk (r : ℕ) (u : Fin n → R) (i : Fin n) :
    (shift^[r] u) i = u ⟨(i.val + r) % n, Nat.mod_lt _ i.pos⟩ := by
  induction r generalizing i with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ r ih =>
    rw [Function.iterate_succ_apply', shift_apply_mk, ih]
    congr 1
    ext
    simp [Nat.add_assoc, Nat.add_comm 1 r]

/-- For `n > 0`, `(shift^[r] u) i = u (i + Fin.ofNat n r)`. -/
lemma shift_iterate_apply [NeZero n] (r : ℕ) (u : Fin n → R) (i : Fin n) :
    (shift^[r] u) i = u (i + Fin.ofNat n r) := by
  rw [shift_iterate_apply_mk]
  congr 1
  ext
  simp [Fin.add_def]

/-- The $n$-th iterate of `Papers.arxiv_2502_03345.shift` on `Fin n → R` is the identity:
$H^n(\mathbf{u}) = \mathbf{u}$. -/
@[simp]
lemma shift_iterate_self (u : Fin n → R) : (shift^[n]) u = u := by
  ext i
  rw [shift_iterate_apply_mk]
  congr 1
  ext
  simp [Nat.mod_eq_of_lt i.isLt]

lemma shift_iterate_add [Add R] (r : ℕ) (u v : Fin n → R) :
    (shift^[r]) (u + v) = (shift^[r]) u + (shift^[r]) v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, shift_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

lemma shift_iterate_smul {M : Type*} [SMul M R] (r : ℕ) (c : M) (u : Fin n → R) :
    (shift^[r]) (c • u) = c • (shift^[r]) u := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, shift_smul, Function.iterate_succ_apply']

/-- The cyclic shift `Papers.arxiv_2502_03345.shift` on `Fin n → R` is bijective. -/
lemma shift_bijective : Function.Bijective (shift : (Fin n → R) → (Fin n → R)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun u v _ ↦ Subsingleton.elim u v, fun u ↦ ⟨u, Subsingleton.elim _ _⟩⟩
  · refine Function.bijective_iff_has_inverse.mpr ⟨shift^[n - 1], ?_, ?_⟩
    · intro u
      rw [← Function.iterate_succ_apply shift (n - 1) u, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hn, shift_iterate_self]
    · intro u
      rw [← Function.iterate_succ_apply' shift (n - 1) u, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hn, shift_iterate_self]

lemma shift_injective : Function.Injective (shift : (Fin n → R) → (Fin n → R)) :=
  shift_bijective.injective

lemma shift_surjective : Function.Surjective (shift : (Fin n → R) → (Fin n → R)) :=
  shift_bijective.surjective

/-- The cyclic shift bundled as an element of `Equiv.Perm (Fin n → R)`. -/
def shiftPerm : Equiv.Perm (Fin n → R) where
  toFun := shift
  invFun := if n = 0 then id else shift^[n - 1]
  left_inv u := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Subsingleton.elim _ _
    · simp only [hn.ne', ↓reduceIte]
      rw [← Function.iterate_succ_apply shift (n - 1) u, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hn, shift_iterate_self]
  right_inv u := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Subsingleton.elim _ _
    · simp only [hn.ne', ↓reduceIte]
      rw [← Function.iterate_succ_apply' shift (n - 1) u, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hn, shift_iterate_self]

@[simp]
lemma shiftPerm_apply (u : Fin n → R) : shiftPerm u = shift u := rfl

@[simp]
lemma shiftPerm_symm_apply [NeZero n] (u : Fin n → R) (i : Fin n) :
    shiftPerm.symm u i = u (i - 1) := by
  have h : shiftPerm (fun j ↦ u (j - 1)) = u := by
    ext j
    rw [shiftPerm_apply, shift_apply, add_sub_cancel_right]
  have heq : shiftPerm.symm u = fun j ↦ u (j - 1) :=
    shiftPerm.symm_apply_eq.mpr h.symm
  exact congrFun heq i

/-- Integer powers $H^\beta(\mathbf{u})$ of the cyclic shift for $\beta \in \mathbb{Z}$. -/
def shiftZPow (β : ℤ) (u : Fin n → R) : Fin n → R :=
  (shiftPerm ^ β) u

lemma shiftZPow_def (β : ℤ) (u : Fin n → R) : shiftZPow β u = (shiftPerm ^ β) u := rfl

@[simp]
lemma shiftZPow_zero (u : Fin n → R) : shiftZPow 0 u = u := by
  simp [shiftZPow]

@[simp]
lemma shiftZPow_one (u : Fin n → R) : shiftZPow 1 u = shift u := by
  simp [shiftZPow]

lemma shiftZPow_neg_one (u : Fin n → R) : shiftZPow (-1) u = shiftPerm.symm u := by
  simp [shiftZPow]

@[simp]
lemma shiftZPow_ofNat (k : ℕ) (u : Fin n → R) :
    shiftZPow (k : ℤ) u = (shift^[k]) u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_comm (k : ℤ) 1, shiftZPow_def, zpow_add, zpow_one,
      Equiv.Perm.mul_apply, ← shiftZPow_def, ih, shiftPerm_apply, Function.iterate_succ_apply']

lemma shiftZPow_add (a b : ℤ) (u : Fin n → R) :
    shiftZPow (a + b) u = shiftZPow a (shiftZPow b u) := by
  simp [shiftZPow, zpow_add]

lemma shiftZPow_comm (a b : ℤ) (u : Fin n → R) :
    shiftZPow a (shiftZPow b u) = shiftZPow b (shiftZPow a u) := by
  rw [← shiftZPow_add, add_comm, shiftZPow_add]

@[simp]
lemma shiftZPow_neg_cancel (a : ℤ) (u : Fin n → R) :
    shiftZPow (-a) (shiftZPow a u) = u := by
  rw [← shiftZPow_add, neg_add_cancel, shiftZPow_zero]

@[simp]
lemma shiftZPow_cancel_neg (a : ℤ) (u : Fin n → R) :
    shiftZPow a (shiftZPow (-a) u) = u := by
  rw [← shiftZPow_add, add_neg_cancel, shiftZPow_zero]

lemma shiftZPow_bijective (a : ℤ) :
    Function.Bijective (shiftZPow a : (Fin n → R) → (Fin n → R)) :=
  (shiftPerm ^ a).bijective

lemma shiftZPow_injective (a : ℤ) :
    Function.Injective (shiftZPow a : (Fin n → R) → (Fin n → R)) :=
  (shiftZPow_bijective a).injective

lemma shiftZPow_self_n (u : Fin n → R) : shiftZPow (n : ℤ) u = u := by
  rw [shiftZPow_ofNat, shift_iterate_self]

lemma shiftZPow_add_mul_n (β k : ℤ) (u : Fin n → R) :
    shiftZPow (β + k * (n : ℤ)) u = shiftZPow β u := by
  have hn : shiftPerm ^ (n : ℤ) = (1 : Equiv.Perm (Fin n → R)) := by
    ext v i
    change shiftZPow (n : ℤ) v i = v i
    rw [shiftZPow_self_n]
  rw [shiftZPow_def, zpow_add, Equiv.Perm.mul_apply, mul_comm k (n : ℤ), zpow_mul, hn,
    one_zpow, Equiv.Perm.one_apply, ← shiftZPow_def]

lemma shiftZPow_eq_of_modEq {a b : ℤ} (h : a ≡ b [ZMOD n]) (u : Fin n → R) :
    shiftZPow a u = shiftZPow b u := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  have ha : a = b + k * (n : ℤ) := by linarith
  rw [ha, shiftZPow_add_mul_n]

lemma shiftZPow_eq_iterate_mod (hn : 0 < n) (β : ℤ) (u : Fin n → R) :
    shiftZPow β u = (shift^[((β % (n : ℤ)).toNat)]) u := by
  have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
  have hr : (((β % (n : ℤ)).toNat : ℤ)) = β % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg β hn0)
  have hdiv : β % (n : ℤ) + (β / (n : ℤ)) * (n : ℤ) = β := by
    have h := Int.mul_ediv_add_emod β n
    linarith
  calc
    shiftZPow β u = shiftZPow (β % (n : ℤ) + (β / (n : ℤ)) * (n : ℤ)) u := by rw [hdiv]
    _ = shiftZPow (β % (n : ℤ)) u := shiftZPow_add_mul_n _ _ _
    _ = shiftZPow (((β % (n : ℤ)).toNat : ℤ)) u := by rw [hr]
    _ = (shift^[((β % (n : ℤ)).toNat)]) u := shiftZPow_ofNat _ _

lemma shiftZPow_apply_mk (β : ℤ) (u : Fin n → R) (i : Fin n) :
    shiftZPow β u i = u ⟨(((i.val : ℤ) + β) % (n : ℤ)).toNat, by
      have hn : (0 : ℤ) < n := Int.natCast_pos.mpr i.pos
      have h1 := Int.emod_nonneg ((i.val : ℤ) + β) hn.ne'
      have h2 := Int.emod_lt_of_pos ((i.val : ℤ) + β) hn
      omega⟩ := by
  have hn : (0 : ℤ) < n := Int.natCast_pos.mpr i.pos
  have hr : (((β % (n : ℤ)).toNat : ℤ)) = β % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg β hn.ne')
  rw [shiftZPow_eq_iterate_mod i.pos, shift_iterate_apply_mk]
  congr 1
  ext
  have hnonneg : 0 ≤ ((i.val : ℤ) + β) % (n : ℤ) := Int.emod_nonneg _ hn.ne'
  have heq : (((i.val + (β % (n : ℤ)).toNat : ℕ) : ℤ)) % (n : ℤ) =
      ((i.val : ℤ) + β) % (n : ℤ) := by
    rw [Nat.cast_add, hr, Int.add_emod_emod]
  have hz : (((i.val + (β % (n : ℤ)).toNat) % n : ℕ) : ℤ) =
      ((((i.val : ℤ) + β) % (n : ℤ)).toNat : ℤ) := by
    rw [Int.natCast_emod, Nat.cast_add, hr, Int.add_emod_emod, Int.toNat_of_nonneg hnonneg]
  exact Int.ofNat.inj hz

@[simp]
lemma shiftZPow_zero_vec [Zero R] (β : ℤ) : shiftZPow β (0 : Fin n → R) = 0 := by
  ext i
  rw [shiftZPow_apply_mk]
  rfl

@[simp]
lemma shiftZPow_add_vec [Add R] (β : ℤ) (u v : Fin n → R) :
    shiftZPow β (u + v) = shiftZPow β u + shiftZPow β v := by
  ext i
  simp only [Pi.add_apply, shiftZPow_apply_mk]

@[simp]
lemma shiftZPow_neg_vec [Neg R] (β : ℤ) (u : Fin n → R) :
    shiftZPow β (-u) = -shiftZPow β u := by
  ext i
  simp only [Pi.neg_apply, shiftZPow_apply_mk]

@[simp]
lemma shiftZPow_sub_vec [Sub R] (β : ℤ) (u v : Fin n → R) :
    shiftZPow β (u - v) = shiftZPow β u - shiftZPow β v := by
  ext i
  simp only [Pi.sub_apply, shiftZPow_apply_mk]

@[simp]
lemma shiftZPow_smul {M : Type*} [SMul M R] (β : ℤ) (c : M) (u : Fin n → R) :
    shiftZPow β (c • u) = c • shiftZPow β u := by
  ext i
  simp only [Pi.smul_apply, shiftZPow_apply_mk]

@[simp]
lemma shiftZPow_const (β : ℤ) (x : R) :
    shiftZPow β (fun _ : Fin n ↦ x) = fun _ ↦ x := by
  ext i
  rw [shiftZPow_apply_mk]

lemma comp_shiftZPow (f : R → S) (β : ℤ) (u : Fin n → R) :
    f ∘ shiftZPow β u = shiftZPow β (f ∘ u) := by
  ext i
  simp only [Function.comp_apply, shiftZPow_apply_mk]

@[simp]
lemma sum_shift [AddCommMonoid R] (u : Fin n → R) :
    ∑ i : Fin n, shift u i = ∑ i : Fin n, u i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    simp only [shift_apply]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin n)) u

@[simp]
lemma sum_shift_iterate [AddCommMonoid R] (r : ℕ) (u : Fin n → R) :
    ∑ i : Fin n, (shift^[r] u) i = ∑ i : Fin n, u i := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', sum_shift, ih]

@[simp]
lemma sum_shiftZPow [AddCommMonoid R] (β : ℤ) (u : Fin n → R) :
    ∑ i : Fin n, shiftZPow β u i = ∑ i : Fin n, u i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [shiftZPow_eq_iterate_mod hn, sum_shift_iterate]

/-- The cyclic shift bundled as an additive monoid endomorphism of `Fin n → R`. -/
def shiftAddMonoidHom [AddMonoid R] : (Fin n → R) →+ (Fin n → R) where
  toFun := shift
  map_zero' := shift_zero
  map_add' := shift_add

@[simp]
lemma shiftAddMonoidHom_apply [AddMonoid R] (u : Fin n → R) :
    shiftAddMonoidHom u = shift u :=
  rfl

/-- The cyclic shift bundled as an additive equivalence of `Fin n → R`. -/
def shiftAddEquiv [Add R] : (Fin n → R) ≃+ (Fin n → R) where
  toEquiv := shiftPerm
  map_add' := shift_add

/-- The cyclic shift bundled as an $R$-linear endomorphism of `Fin n → M`. -/
def shiftLinear {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    (Fin n → M) →ₗ[R] (Fin n → M) where
  toFun := shift
  map_add' := shift_add
  map_smul' := shift_smul

@[simp]
lemma shiftLinear_apply {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (u : Fin n → M) :
    shiftLinear (R := R) u = shift u :=
  rfl

end Shift

section MapAndSeq

variable {n : ℕ} {R S : Type*}

/-- The Ducci function $D$ on $n$-tuples, sending $(x_0, \dots, x_{n-1})$ to
$(x_0 + x_1, x_1 + x_2, \dots, x_{n-1} + x_0)$. -/
def map [Add R] (u : Fin n → R) (i : Fin n) : R :=
  u i + shift u i

/-- Decomposition $D = I + H$ of the Ducci endomorphism. -/
lemma map_eq_add_shift [Add R] (u : Fin n → R) : map u = u + shift u := rfl

lemma map_apply_eq_add_shift [Add R] (u : Fin n → R) (i : Fin n) :
    map u i = u i + shift u i :=
  rfl

@[simp]
lemma map_apply [Add R] [NeZero n] (u : Fin n → R) (i : Fin n) :
    map u i = u i + u (i + 1) := by
  rw [map_apply_eq_add_shift, shift_apply]

@[simp]
lemma map_zero [AddZeroClass R] : map (0 : Fin n → R) = 0 := by
  ext i
  exact add_zero 0

@[simp]
lemma map_iterate_zero [AddZeroClass R] (r : ℕ) : (map^[r]) (0 : Fin n → R) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, map_zero]

@[simp]
lemma map_add [AddCommSemigroup R] (u v : Fin n → R) :
    map (u + v) = map u + map v := by
  ext i
  exact add_add_add_comm (u i) (v i) (shift u i) (shift v i)

lemma map_iterate_add [AddCommSemigroup R] (r : ℕ) (u v : Fin n → R) :
    (map^[r]) (u + v) = (map^[r]) u + (map^[r]) v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

@[simp]
lemma map_neg [SubtractionCommMonoid R] (u : Fin n → R) : map (-u) = -map u := by
  ext i
  exact (neg_add (u i) (shift u i)).symm

lemma map_iterate_neg [SubtractionCommMonoid R] (r : ℕ) (u : Fin n → R) :
    (map^[r]) (-u) = -(map^[r]) u := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, map_neg, Function.iterate_succ_apply']

@[simp]
lemma map_sub [SubtractionCommMonoid R] (u v : Fin n → R) :
    map (u - v) = map u - map v := by
  ext i
  exact sub_add_sub_comm (u i) (v i) (shift u i) (shift v i)

lemma map_iterate_sub [SubtractionCommMonoid R] (r : ℕ) (u v : Fin n → R) :
    (map^[r]) (u - v) = (map^[r]) u - (map^[r]) v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_sub, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

@[simp]
lemma map_smul {M : Type*} [AddZeroClass R] [DistribSMul M R] (c : M) (u : Fin n → R) :
    map (c • u) = c • map u := by
  ext i
  exact (smul_add c (u i) (shift u i)).symm

lemma map_iterate_smul {M : Type*} [AddZeroClass R] [DistribSMul M R] (r : ℕ)
    (c : M) (u : Fin n → R) :
    (map^[r]) (c • u) = c • (map^[r]) u := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

lemma comp_map {F : Type*} [Add R] [Add S] [FunLike F R S] [AddHomClass F R S]
    (f : F) (u : Fin n → R) :
    f ∘ map u = map (f ∘ u) := by
  ext i
  exact _root_.map_add f (u i) (shift u i)

lemma comp_map_iterate {F : Type*} [Add R] [Add S] [FunLike F R S] [AddHomClass F R S]
    (f : F) (r : ℕ) (u : Fin n → R) :
    f ∘ (map^[r]) u = (map^[r]) (f ∘ u) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, comp_map]

/-- The Ducci map bundled as an additive monoid endomorphism of `Fin n → R`. -/
def mapAddMonoidHom [AddCommMonoid R] : (Fin n → R) →+ (Fin n → R) where
  toFun := map
  map_zero' := map_zero
  map_add' := map_add

@[simp]
lemma mapAddMonoidHom_apply [AddCommMonoid R] (u : Fin n → R) :
    mapAddMonoidHom u = map u :=
  rfl

/-- The Ducci map bundled as an $R$-linear endomorphism of `Fin n → M`. -/
def mapLinear {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    (Fin n → M) →ₗ[R] (Fin n → M) where
  toFun := map
  map_add' := map_add
  map_smul' := map_smul

@[simp]
lemma mapLinear_apply {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (u : Fin n → M) :
    mapLinear (R := R) u = map u :=
  rfl

lemma map_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι) (f : ι → Fin n → R) :
    map (∑ a ∈ s, f a) = ∑ a ∈ s, map (f a) :=
  _root_.map_sum (mapAddMonoidHom : (Fin n → R) →+ (Fin n → R)) f s

lemma map_iterate_sum {ι : Type*} [AddCommMonoid R] (r : ℕ) (s : Finset ι)
    (f : ι → Fin n → R) :
    (map^[r]) (∑ a ∈ s, f a) = ∑ a ∈ s, (map^[r]) (f a) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp [Function.iterate_succ_apply']

/-- The Ducci map commutes with the cyclic shift: $D(H(\mathbf{u})) = H(D(\mathbf{u}))$. -/
lemma map_shift [Add R] (u : Fin n → R) : map (shift u) = shift (map u) := rfl

lemma map_iterate_shift [Add R] (r : ℕ) (u : Fin n → R) :
    (map^[r]) (shift u) = shift ((map^[r]) u) :=
  (Function.Commute.iterate_left (map_shift (n := n) (R := R)) r) u

/-- The Ducci map commutes with arbitrary integer powers of the cyclic shift:
$D(H^\beta(\mathbf{u})) = H^\beta(D(\mathbf{u}))$. -/
lemma map_shiftZPow [Add R] (β : ℤ) (u : Fin n → R) :
    map (shiftZPow β u) = shiftZPow β (map u) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  · rw [shiftZPow_eq_iterate_mod hn, shiftZPow_eq_iterate_mod hn]
    exact Function.Commute.iterate_right (map_shift (n := n) (R := R)) _ u

lemma map_iterate_shiftZPow [Add R] (r : ℕ) (β : ℤ) (u : Fin n → R) :
    (map^[r]) (shiftZPow β u) = shiftZPow β ((map^[r]) u) :=
  (Function.Commute.iterate_left (map_shiftZPow (n := n) (R := R) β) r) u

lemma sum_map [AddCommMonoid R] (u : Fin n → R) :
    ∑ i : Fin n, map u i = 2 • ∑ i : Fin n, u i := by
  simp only [map_apply_eq_add_shift, Finset.sum_add_distrib, sum_shift, two_nsmul]

lemma sum_map_iterate [AddCommMonoid R] (r : ℕ) (u : Fin n → R) :
    ∑ i : Fin n, (map^[r] u) i = (2 ^ r : ℕ) • ∑ i : Fin n, u i := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', sum_map, ih, pow_succ, mul_nsmul]

/-- The Ducci sequence $\{D^\alpha(\mathbf{u})\}_{\alpha = 0}^\infty$ of $\mathbf{u}$. -/
def seq [Add R] (u : Fin n → R) (α : ℕ) : Fin n → R :=
  (map^[α]) u

lemma seq_def [Add R] (u : Fin n → R) (α : ℕ) : seq u α = (map^[α]) u := rfl

@[simp]
lemma seq_zero [Add R] (u : Fin n → R) : seq u 0 = u := rfl

lemma seq_succ [Add R] (u : Fin n → R) (α : ℕ) : seq u (α + 1) = map (seq u α) :=
  Function.iterate_succ_apply' map α u

end MapAndSeq

end Papers.arxiv_2502_03345
