module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic.Ring

/-!
# Pfaffian of Skew-Symmetric Matrices and Cayley's Theorem

Defines the Pfaffian `pfaffian A` of a `2m × 2m` skew-symmetric matrix `A` over an arbitrary
commutative ring `R` via perfect matchings `TauCeti.PerfectMatching (Fin (2 * m))`, and proves
Cayley's theorem `(pfaffian A) ^ 2 = A.det` via odd-cycle reversal cancellation and the
even-cycle pairing bijection.

## Main definitions

* `Papers.arxiv_2512_09374.IsSkewSymm`: skew-symmetry with zero diagonal (`A i i = 0`,
  `A j i = -A i j`), valid over every commutative ring including characteristic 2.
* `Papers.arxiv_2512_09374.pfaffianTerm`: signed matching monomial of `A` on a perfect matching.
* `Papers.arxiv_2512_09374.pfaffian`: Pfaffian of a `2m × 2m` matrix over any `CommRing R`.

## Main results

* `Papers.arxiv_2512_09374.pfaffianTerm_eq_dirTerm`: independence of matching ordering/direction.
* `Papers.arxiv_2512_09374.pfaffian_sq_eq_det`: Cayley's identity `(pfaffian A) ^ 2 = A.det`.
-/

public section

namespace Papers.arxiv_2512_09374

open Equiv Equiv.Perm Matrix TauCeti

section PfaffianDefs

variable {R : Type*} [CommRing R]

/-- Skew-symmetric matrix over an arbitrary commutative ring `R` (zero diagonal included so the
predicate behaves uniformly in characteristic 2). -/
@[expose] def IsSkewSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i, A i i = 0) ∧ ∀ i j, A j i = -A i j

/-- Standard perfect matching of `Fin (2 * m)` pairing `2r` with `2r + 1`. -/
@[expose] def stdMatching (m : ℕ) : PerfectMatching (Fin (2 * m)) :=
  PerfectMatching.ofInvolutive
    (f := fun i => if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩)
    (fun i => by
      by_cases h : i.val % 2 = 0
      · have h1 : (i.val + 1) % 2 ≠ 0 := by omega
        ext; simp [h, h1]
      · have h1 : (i.val - 1) % 2 = 0 := by omega
        ext; simp only [h, ↓reduceDIte, h1]; omega)
    (fun i h => by
      have hv := congrArg Fin.val h
      by_cases h0 : i.val % 2 = 0
      · simp only [h0, ↓reduceDIte] at hv; omega
      · simp only [h0, ↓reduceDIte] at hv; omega)

private theorem perm_apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

private theorem perm_inv_apply {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private theorem perm_mem_periodicPts {α : Type*} [Finite α] (σ : Perm α) (x : α) :
    x ∈ Function.periodicPts σ := by
  obtain ⟨k, hk0, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ)
  refine ⟨k, hk0, ?_⟩
  simpa [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow] using
    congrArg (fun f : Perm α => f x) hk

theorem stdMatching_apply (m : ℕ) (i : Fin (2 * m)) :
    (stdMatching m).val i =
      if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩ :=
  PerfectMatching.ofInvolutive_apply _ _ i

theorem stdMatching_even (m : ℕ) (r : Fin m) :
    (stdMatching m).val ⟨2 * r.val, by omega⟩ = ⟨2 * r.val + 1, by omega⟩ := by
  ext; rw [stdMatching_apply]
  have hev : (2 * r.val) % 2 = 0 := by omega
  simp only [hev, ↓reduceDIte]

theorem stdMatching_odd (m : ℕ) (r : Fin m) :
    (stdMatching m).val ⟨2 * r.val + 1, by omega⟩ = ⟨2 * r.val, by omega⟩ := by
  ext; rw [stdMatching_apply]
  have hodd : ¬ (2 * r.val + 1) % 2 = 0 := by omega
  simp only [hodd, ↓reduceDIte]; omega

/-- Perfect matching of `Fin (2 * m)` induced by transporting `stdMatching m` along `π`. -/
@[expose] def matchingOfPerm {m : ℕ} (π : Perm (Fin (2 * m))) : PerfectMatching (Fin (2 * m)) :=
  PerfectMatching.congr π (stdMatching m)

theorem matchingOfPerm_eq {m : ℕ} (π : Perm (Fin (2 * m))) :
    matchingOfPerm π = PerfectMatching.congr π (stdMatching m) := rfl

theorem matchingOfPerm_apply_even {m : ℕ} (π : Perm (Fin (2 * m))) (r : Fin m) :
    (matchingOfPerm π).val (π ⟨2 * r.val, by omega⟩) = π ⟨2 * r.val + 1, by omega⟩ := by
  rw [matchingOfPerm, PerfectMatching.congr_val_apply_apply, stdMatching_even]

theorem matchingOfPerm_apply_odd {m : ℕ} (π : Perm (Fin (2 * m))) (r : Fin m) :
    (matchingOfPerm π).val (π ⟨2 * r.val + 1, by omega⟩) = π ⟨2 * r.val, by omega⟩ := by
  rw [matchingOfPerm, PerfectMatching.congr_val_apply_apply, stdMatching_odd]

/-- Directed Pfaffian monomial associated to a permutation `π` of `Fin (2 * m)`. -/
@[expose] def dirTerm {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (π : Perm (Fin (2 * m))) : R :=
  (Perm.sign π : ℤ) • ∏ r : Fin m, A (π ⟨2 * r.val, by omega⟩) (π ⟨2 * r.val + 1, by omega⟩)

theorem dirTerm_eq {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (π : Perm (Fin (2 * m))) :
    dirTerm A π = (Perm.sign π : ℤ) •
      ∏ r : Fin m, A (π ⟨2 * r.val, by omega⟩) (π ⟨2 * r.val + 1, by omega⟩) := rfl

/-- Permutation of `Fin (2 * m)` that permutes adjacent 2-blocks `(2r, 2r+1)` according to `q`. -/
private def blockPerm {m : ℕ} (q : Perm (Fin m)) : Perm (Fin (2 * m)) where
  toFun i := ⟨2 * (q ⟨i.val / 2, by omega⟩).val + i.val % 2, by
    have := (q ⟨i.val / 2, by omega⟩).isLt; omega⟩
  invFun i := ⟨2 * (q.symm ⟨i.val / 2, by omega⟩).val + i.val % 2, by
    have := (q.symm ⟨i.val / 2, by omega⟩).isLt; omega⟩
  left_inv i := by
    ext; dsimp only
    have hdiv : (2 * (q ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2 =
        (q ⟨i.val / 2, by omega⟩).val := by omega
    have hmod : (2 * (q ⟨i.val / 2, by omega⟩).val + i.val % 2) % 2 = i.val % 2 := by omega
    have hfin : (⟨(2 * (q ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2, by
        have := (q ⟨i.val / 2, by omega⟩).isLt; omega⟩ : Fin m) =
        q ⟨i.val / 2, by omega⟩ := Fin.ext hdiv
    rw [hfin, q.symm_apply_apply, hmod]; dsimp only; omega
  right_inv i := by
    ext; dsimp only
    have hdiv : (2 * (q.symm ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2 =
        (q.symm ⟨i.val / 2, by omega⟩).val := by omega
    have hmod : (2 * (q.symm ⟨i.val / 2, by omega⟩).val + i.val % 2) % 2 = i.val % 2 := by omega
    have hfin : (⟨(2 * (q.symm ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2, by
        have := (q.symm ⟨i.val / 2, by omega⟩).isLt; omega⟩ : Fin m) =
        q.symm ⟨i.val / 2, by omega⟩ := Fin.ext hdiv
    rw [hfin, q.apply_symm_apply, hmod]; dsimp only; omega

private theorem blockPerm_one {m : ℕ} : blockPerm (1 : Perm (Fin m)) = 1 := by
  ext i
  change 2 * ((1 : Perm (Fin m)) ⟨i.val / 2, by omega⟩).val + i.val % 2 = i.val
  simp only [Perm.coe_one, id_eq]; omega

private theorem blockPerm_mul {m : ℕ} (q₁ q₂ : Perm (Fin m)) :
    blockPerm (q₁ * q₂) = blockPerm q₁ * blockPerm q₂ := by
  ext i
  have hdiv : (2 * (q₂ ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2 =
      (q₂ ⟨i.val / 2, by omega⟩).val := by omega
  have hmod : (2 * (q₂ ⟨i.val / 2, by omega⟩).val + i.val % 2) % 2 = i.val % 2 := by omega
  have hfin : (⟨(2 * (q₂ ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2, by
      have := (q₂ ⟨i.val / 2, by omega⟩).isLt; omega⟩ : Fin m) =
      q₂ ⟨i.val / 2, by omega⟩ := Fin.ext hdiv
  change 2 * ((q₁ * q₂) ⟨i.val / 2, by omega⟩).val + i.val % 2 =
    2 * (q₁ ⟨(2 * (q₂ ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2, _⟩).val +
      (2 * (q₂ ⟨i.val / 2, by omega⟩).val + i.val % 2) % 2
  rw [hfin, hmod, Perm.mul_apply]

private theorem sign_blockPerm {m : ℕ} (q : Perm (Fin m)) : Perm.sign (blockPerm q) = 1 := by
  induction q using Perm.swap_induction_on with
  | one => rw [blockPerm_one, map_one]
  | swap_mul f x y hxy ih =>
    rw [blockPerm_mul, map_mul, ih, mul_one]
    have hxLt := x.isLt; have hyLt := y.isLt
    let x0 : Fin (2 * m) := ⟨2 * x.val, by omega⟩
    let y0 : Fin (2 * m) := ⟨2 * y.val, by omega⟩
    let x1 : Fin (2 * m) := ⟨2 * x.val + 1, by omega⟩
    let y1 : Fin (2 * m) := ⟨2 * y.val + 1, by omega⟩
    have hswap : blockPerm (Equiv.swap x y) = Equiv.swap x0 y0 * Equiv.swap x1 y1 := by
      refine Equiv.ext fun i => ?_
      have hiLt := i.isLt
      rw [Perm.mul_apply]
      have hneOf (a b : Fin (2 * m)) (h : a.val ≠ b.val) : a ≠ b := fun e => h (congrArg Fin.val e)
      by_cases hx : i.val / 2 = x.val
      · by_cases hm : i.val % 2 = 0
        · have hi0 : i = x0 := Fin.ext (by dsimp only [x0]; omega)
          rw [hi0, Equiv.swap_apply_of_ne_of_ne (hneOf x0 x1 (by dsimp only [x0, x1]; omega))
            (hneOf x0 y1 (by dsimp only [x0, y1]; omega)), Equiv.swap_apply_left]
          apply Fin.ext
          change 2 * (Equiv.swap x y ⟨(2 * x.val) / 2, _⟩).val + (2 * x.val) % 2 = 2 * y.val
          have hfx' : (⟨(2 * x.val) / 2, by omega⟩ : Fin m) = x := Fin.ext (by dsimp only; omega)
          rw [hfx', Equiv.swap_apply_left]; omega
        · have hi1 : i = x1 := Fin.ext (by dsimp only [x1]; omega)
          rw [hi1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
            (hneOf y1 x0 (by dsimp only [y1, x0]; omega))
            (hneOf y1 y0 (by dsimp only [y1, y0]; omega))]
          apply Fin.ext
          change 2 * (Equiv.swap x y ⟨(2 * x.val + 1) / 2, _⟩).val + (2 * x.val + 1) % 2 =
            2 * y.val + 1
          have hfx' : (⟨(2 * x.val + 1) / 2, by omega⟩ : Fin m) = x :=
            Fin.ext (by dsimp only; omega)
          rw [hfx', Equiv.swap_apply_left]; omega
      · by_cases hy : i.val / 2 = y.val
        · by_cases hm : i.val % 2 = 0
          · have hi0 : i = y0 := Fin.ext (by dsimp only [y0]; omega)
            rw [hi0, Equiv.swap_apply_of_ne_of_ne (hneOf y0 x1 (by dsimp only [y0, x1]; omega))
              (hneOf y0 y1 (by dsimp only [y0, y1]; omega)), Equiv.swap_apply_right]
            apply Fin.ext
            change 2 * (Equiv.swap x y ⟨(2 * y.val) / 2, _⟩).val + (2 * y.val) % 2 = 2 * x.val
            have hfy' : (⟨(2 * y.val) / 2, by omega⟩ : Fin m) = y := Fin.ext (by dsimp only; omega)
            rw [hfy', Equiv.swap_apply_right]; omega
          · have hi1 : i = y1 := Fin.ext (by dsimp only [y1]; omega)
            rw [hi1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
              (hneOf x1 x0 (by dsimp only [x1, x0]; omega))
              (hneOf x1 y0 (by dsimp only [x1, y0]; omega))]
            apply Fin.ext
            change 2 * (Equiv.swap x y ⟨(2 * y.val + 1) / 2, _⟩).val + (2 * y.val + 1) % 2 =
              2 * x.val + 1
            have hfy' : (⟨(2 * y.val + 1) / 2, by omega⟩ : Fin m) = y :=
              Fin.ext (by dsimp only; omega)
            rw [hfy', Equiv.swap_apply_right]; omega
        · have hnx : (⟨i.val / 2, by omega⟩ : Fin m) ≠ x := fun h => hx (congrArg Fin.val h)
          have hny : (⟨i.val / 2, by omega⟩ : Fin m) ≠ y := fun h => hy (congrArg Fin.val h)
          have hix1 : i ≠ x1 := fun h => hx (by rw [h]; dsimp only [x1]; omega)
          have hiy1 : i ≠ y1 := fun h => hy (by rw [h]; dsimp only [y1]; omega)
          have hix0 : i ≠ x0 := fun h => hx (by rw [h]; dsimp only [x0]; omega)
          have hiy0 : i ≠ y0 := fun h => hy (by rw [h]; dsimp only [y0]; omega)
          rw [Equiv.swap_apply_of_ne_of_ne hix1 hiy1, Equiv.swap_apply_of_ne_of_ne hix0 hiy0]
          apply Fin.ext
          change 2 * (Equiv.swap x y ⟨i.val / 2, _⟩).val + i.val % 2 = i.val
          rw [Equiv.swap_apply_of_ne_of_ne hnx hny]; dsimp only; omega
    have hne0 : x0 ≠ y0 := fun h =>
      hxy (Fin.ext (by have hv := congrArg Fin.val h; dsimp only [x0, y0] at hv; omega))
    have hne1 : x1 ≠ y1 := fun h =>
      hxy (Fin.ext (by have hv := congrArg Fin.val h; dsimp only [x1, y1] at hv; omega))
    rw [hswap, map_mul, Perm.sign_swap hne0, Perm.sign_swap hne1]; rfl

private theorem flipPerm_inv {m : ℕ} (b : Fin m → Bool) (i : Fin (2 * m)) :
    let f := fun x : Fin (2 * m) => if b ⟨x.val / 2, by omega⟩ then (stdMatching m).val x else x
    f (f i) = i := by
  dsimp only
  have hdiv : ((stdMatching m).val i).val / 2 = i.val / 2 := by
    rw [stdMatching_apply]; split_ifs <;> dsimp only <;> omega
  by_cases hb : b ⟨i.val / 2, by omega⟩ = true
  · have hfin : (⟨((stdMatching m).val i).val / 2, by omega⟩ : Fin m) =
        ⟨i.val / 2, by omega⟩ := Fin.ext hdiv
    simp only [hb, ↓reduceIte, hfin, (stdMatching m).apply_apply]
  · simp [hb]

/-- Permutation of `Fin (2 * m)` that swaps `2r ↔ 2r + 1` on each block `r` with `b r = true`. -/
private def flipPerm {m : ℕ} (b : Fin m → Bool) : Perm (Fin (2 * m)) where
  toFun i := if b ⟨i.val / 2, by omega⟩ then (stdMatching m).val i else i
  invFun i := if b ⟨i.val / 2, by omega⟩ then (stdMatching m).val i else i
  left_inv := flipPerm_inv b
  right_inv := flipPerm_inv b

private theorem sign_flipPerm {m : ℕ} (b : Fin m → Bool) :
    Perm.sign (flipPerm b) = ∏ r : Fin m, if b r then (-1 : ℤˣ) else 1 := by
  suffices h : ∀ k (hk : k ≤ m),
      Perm.sign (flipPerm (fun r : Fin m => if r.val < k then b r else false)) =
      ∏ r : Fin m, if r.val < k ∧ b r = true then (-1 : ℤˣ) else 1 by
    simpa [Fin.isLt] using h m le_rfl
  intro k; induction k with
  | zero =>
    intro _
    have h1 : flipPerm (fun r : Fin m => if r.val < 0 then b r else false) = 1 := by
      ext i; simp [flipPerm]
    rw [h1, map_one]
    symm; exact Finset.prod_eq_one fun r _ => by simp
  | succ k ih =>
    intro hk
    have hkl : k < m := by omega
    let bPrev : Fin m → Bool := fun r => if r.val < k then b r else false
    let bNext : Fin m → Bool := fun r => if r.val < k + 1 then b r else false
    by_cases hbk : b ⟨k, hkl⟩ = true
    · have hmul : flipPerm bNext = flipPerm bPrev *
          Equiv.swap (⟨2 * k, by omega⟩ : Fin (2 * m)) ⟨2 * k + 1, by omega⟩ := by
        ext i
        dsimp only [flipPerm, Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk, bNext, bPrev]
        by_cases hik : i.val / 2 = k
        · have hfi : (⟨i.val / 2, by omega⟩ : Fin m) = ⟨k, hkl⟩ := Fin.ext hik
          have hlt1 : i.val / 2 < k + 1 := by omega
          simp only [hlt1, ↓reduceIte, hfi, hbk]
          by_cases hm : i.val % 2 = 0
          · have hi0 : i = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hi0, Equiv.swap_apply_left, stdMatching_even m ⟨k, hkl⟩]
            have hdiv1 : (2 * k + 1) / 2 = k := by omega
            simp [hdiv1]
          · have hi1 : i = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hi1, Equiv.swap_apply_right, stdMatching_odd m ⟨k, hkl⟩]
            have hdiv0 : (2 * k) / 2 = k := by omega
            simp [hdiv0]
        · have hne0 : i ≠ ⟨2 * k, by omega⟩ := fun h => hik (by rw [h]; dsimp only; omega)
          have hne1 : i ≠ ⟨2 * k + 1, by omega⟩ := fun h => hik (by rw [h]; dsimp only; omega)
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          have hiff : i.val / 2 < k + 1 ↔ i.val / 2 < k := by omega
          simp only [hiff]
      have hne : (⟨2 * k, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * k + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      rw [hmul, map_mul, ih hkl.le, Perm.sign_swap hne]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k, hkl⟩)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k, hkl⟩)]
      simp only [Nat.lt_succ_self, hbk, and_self, ↓reduceIte, lt_self_iff_false, false_and, one_mul]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrne : r.val ≠ k := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      have hiff : r.val < k + 1 ↔ r.val < k := by omega
      simp only [hiff]
    · have heq : bNext = bPrev := by
        funext r; dsimp only [bNext, bPrev]
        by_cases hrk : r.val = k
        · have hfr : r = ⟨k, hkl⟩ := Fin.ext hrk
          subst hfr; simp [hbk]
        · have hiff : r.val < k + 1 ↔ r.val < k := by omega
          simp only [hiff]
      change Perm.sign (flipPerm bNext) = _
      rw [heq, ih hkl.le]
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hrk : r.val = k
      · have hfr : r = ⟨k, hkl⟩ := Fin.ext hrk
        subst hfr; simp [hbk]
      · have hiff : r.val < k + 1 ↔ r.val < k := by omega
        simp only [hiff]

/-- Two permutations inducing the same perfect matching yield the exact same `dirTerm` on any
skew-symmetric matrix `A`. -/
theorem dirTerm_eq_of_matchingOfPerm_eq {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : IsSkewSymm A) {π₁ π₂ : Perm (Fin (2 * m))}
    (hM : matchingOfPerm π₁ = matchingOfPerm π₂) : dirTerm A π₁ = dirTerm A π₂ := by
  let γ : Perm (Fin (2 * m)) := π₁⁻¹ * π₂
  have hγ_comm : ∀ i, γ ((stdMatching m).val i) = (stdMatching m).val (γ i) := by
    intro i
    have h1 := congrArg (fun M => M.val (π₂ i)) hM
    simp only [matchingOfPerm, PerfectMatching.congr_val_apply] at h1
    have h2 : π₁⁻¹ (π₂ ((stdMatching m).val i)) = (stdMatching m).val (π₁⁻¹ (π₂ i)) := by
      apply π₁.injective
      have := h1.symm
      simpa [perm_apply_inv, Equiv.symm_apply_apply] using this
    exact h2
  let qFun : Fin m → Fin m := fun r => ⟨(γ ⟨2 * r.val, by omega⟩).val / 2, by omega⟩
  let b : Fin m → Bool := fun r => decide ((γ ⟨2 * r.val, by omega⟩).val % 2 = 1)
  have hqInj : Function.Injective qFun := by
    intro r₁ r₂ hq
    have hdiv : (γ ⟨2 * r₁.val, by omega⟩).val / 2 = (γ ⟨2 * r₂.val, by omega⟩).val / 2 :=
      congrArg Fin.val hq
    have hpair : γ ⟨2 * r₁.val, by omega⟩ = γ ⟨2 * r₂.val, by omega⟩ ∨
        γ ⟨2 * r₁.val, by omega⟩ = (stdMatching m).val (γ ⟨2 * r₂.val, by omega⟩) := by
      by_cases hm : (γ ⟨2 * r₁.val, by omega⟩).val % 2 = (γ ⟨2 * r₂.val, by omega⟩).val % 2
      · left; ext; omega
      · right; ext
        rw [stdMatching_apply]; split_ifs <;> dsimp only <;> omega
    rcases hpair with h | h
    · exact Fin.ext (by have := congrArg Fin.val (γ.injective h); dsimp only at this; omega)
    · rw [← hγ_comm] at h
      have := congrArg Fin.val (γ.injective h)
      rw [stdMatching_even] at this; dsimp only at this; omega
  let q : Perm (Fin m) := Equiv.ofBijective qFun (Finite.injective_iff_bijective.mp hqInj)
  have hγ_eq : γ = blockPerm q * flipPerm b := by
    ext i
    let r : Fin m := ⟨i.val / 2, by omega⟩
    have hqe : (q r).val = (γ ⟨2 * r.val, by omega⟩).val / 2 := rfl
    by_cases hm : i.val % 2 = 0
    · have hi : i = ⟨2 * r.val, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
      rw [hi]; dsimp only [Perm.coe_mul, Function.comp_apply, flipPerm, blockPerm, Equiv.coe_fn_mk]
      have hdiv : (2 * r.val) / 2 = r.val := by omega
      have hfr : (⟨(2 * r.val) / 2, by omega⟩ : Fin m) = r := Fin.ext hdiv
      rw [hfr]
      by_cases hbr : b r = true
      · simp only [hbr, ↓reduceIte, stdMatching_even]
        have hdiv1 : (2 * r.val + 1) / 2 = r.val := by omega
        have hfr1 : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin m) = r := Fin.ext hdiv1
        rw [hfr1, hqe]
        have hmod1 : (γ ⟨2 * r.val, by omega⟩).val % 2 = 1 := of_decide_eq_true hbr
        omega
      · have hbrF : b r = false := Bool.eq_false_iff.mpr hbr
        simp only [hbrF, Bool.false_eq_true, ↓reduceIte]
        rw [hfr, hqe]
        have hmod0 : (γ ⟨2 * r.val, by omega⟩).val % 2 ≠ 1 := fun h => hbr (decide_eq_true h)
        omega
    · have hi : i = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
      rw [hi]; nth_rw 1 [← stdMatching_even m r]; rw [hγ_comm]
      dsimp only [Perm.coe_mul, Function.comp_apply, flipPerm, blockPerm, Equiv.coe_fn_mk]
      have hdiv : (2 * r.val + 1) / 2 = r.val := by omega
      have hfr : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin m) = r := Fin.ext hdiv
      rw [hfr]
      by_cases hbr : b r = true
      · simp only [hbr, ↓reduceIte, stdMatching_odd]
        have hdiv0 : (2 * r.val) / 2 = r.val := by omega
        have hfr0 : (⟨(2 * r.val) / 2, by omega⟩ : Fin m) = r := Fin.ext hdiv0
        rw [hfr0, hqe]
        have hmod1 : (γ ⟨2 * r.val, by omega⟩).val % 2 = 1 := of_decide_eq_true hbr
        rw [stdMatching_apply]
        have hne0 : ¬ (γ ⟨2 * r.val, by omega⟩).val % 2 = 0 := by omega
        simp only [hne0, ↓reduceDIte]; omega
      · have hbrF : b r = false := Bool.eq_false_iff.mpr hbr
        simp only [hbrF, Bool.false_eq_true, ↓reduceIte]
        rw [hfr, hqe]
        have hmod0 : (γ ⟨2 * r.val, by omega⟩).val % 2 = 0 := by
          have : (γ ⟨2 * r.val, by omega⟩).val % 2 ≠ 1 := fun h => hbr (decide_eq_true h)
          omega
        rw [stdMatching_apply]
        simp only [hmod0, ↓reduceDIte]; omega
  have hπ₂ : π₂ = π₁ * (blockPerm q * flipPerm b) := by
    rw [← hγ_eq]; simp [γ]
  have hprod : ∏ r : Fin m, A (π₂ ⟨2 * r.val, by omega⟩) (π₂ ⟨2 * r.val + 1, by omega⟩) =
      (∏ r : Fin m, (if b r then (-1 : ℤ) else 1)) •
      ∏ r : Fin m, A (π₁ ⟨2 * r.val, by omega⟩) (π₁ ⟨2 * r.val + 1, by omega⟩) := by
    have hterm : ∀ r : Fin m,
        A (π₂ ⟨2 * r.val, by omega⟩) (π₂ ⟨2 * r.val + 1, by omega⟩) =
        (if b r then (-1 : ℤ) else 1) •
          A (π₁ ⟨2 * (q r).val, by omega⟩) (π₁ ⟨2 * (q r).val + 1, by omega⟩) := by
      intro r
      have hfr0 : (⟨(2 * r.val) / 2, by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
      have hfr1 : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
      have h0 : (blockPerm q * flipPerm b) ⟨2 * r.val, by omega⟩ =
          if b r then ⟨2 * (q r).val + 1, by omega⟩ else ⟨2 * (q r).val, by omega⟩ := by
        rw [Perm.mul_apply]
        have hf : flipPerm b ⟨2 * r.val, by omega⟩ =
            if b r then ⟨2 * r.val + 1, by omega⟩ else ⟨2 * r.val, by omega⟩ := by
          dsimp only [flipPerm, Equiv.coe_fn_mk]; rw [hfr0]; cases b r <;> simp [stdMatching_even]
        rw [hf]; cases b r with
        | false =>
          ext; dsimp only [blockPerm, Equiv.coe_fn_mk]
          simp only [Bool.false_eq_true, ↓reduceIte, hfr0]; omega
        | true =>
          ext; dsimp only [blockPerm, Equiv.coe_fn_mk]
          simp only [↓reduceIte, hfr1]; omega
      have h1 : (blockPerm q * flipPerm b) ⟨2 * r.val + 1, by omega⟩ =
          if b r then ⟨2 * (q r).val, by omega⟩ else ⟨2 * (q r).val + 1, by omega⟩ := by
        rw [Perm.mul_apply]
        have hf : flipPerm b ⟨2 * r.val + 1, by omega⟩ =
            if b r then ⟨2 * r.val, by omega⟩ else ⟨2 * r.val + 1, by omega⟩ := by
          dsimp only [flipPerm, Equiv.coe_fn_mk]; rw [hfr1]; cases b r <;> simp [stdMatching_odd]
        rw [hf]; cases b r with
        | false =>
          ext; dsimp only [blockPerm, Equiv.coe_fn_mk]
          simp only [Bool.false_eq_true, ↓reduceIte, hfr1]; omega
        | true =>
          ext; dsimp only [blockPerm, Equiv.coe_fn_mk]
          simp only [↓reduceIte, hfr0]; omega
      have hπ₂_app : ∀ i, π₂ i = π₁ ((blockPerm q * flipPerm b) i) := fun i =>
        congrArg (fun f : Perm _ => f i) hπ₂
      rw [hπ₂_app, hπ₂_app, h0, h1]
      cases b r with
      | false => simp
      | true => simp only [↓reduceIte, neg_smul, one_smul]; exact hA.2 _ _
    simp_rw [hterm, zsmul_eq_mul, Finset.prod_mul_distrib]
    congr 1
    · rw [← Int.cast_prod]
    · exact Equiv.prod_comp q (fun s : Fin m =>
        A (π₁ ⟨2 * s.val, by omega⟩) (π₁ ⟨2 * s.val + 1, by omega⟩))
  unfold dirTerm
  rw [hprod]
  have hsign : (Perm.sign π₂ : ℤ) =
      (Perm.sign π₁ : ℤ) * ∏ r : Fin m, (if b r then (-1 : ℤ) else 1) := by
    rw [hπ₂, map_mul, map_mul, sign_blockPerm, one_mul, sign_flipPerm, Units.val_mul]
    congr 1
    change Units.coeHom ℤ (∏ r : Fin m, if b r = true then (-1 : ℤˣ) else 1) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    cases b r <;> rfl
  rw [hsign, smul_smul, mul_assoc]
  have hsq : (∏ r : Fin m, (if b r then (-1 : ℤ) else 1)) *
      (∏ r : Fin m, (if b r then (-1 : ℤ) else 1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun r _ => by cases b r <;> norm_num
  rw [hsq, mul_one]

/-- Every perfect matching of `Fin (2 * m)` is realized by some permutation `π`. -/
theorem matchingOfPerm_surjective {m : ℕ} (M : PerfectMatching (Fin (2 * m))) :
    ∃ π : Perm (Fin (2 * m)), matchingOfPerm π = M := by
  let U : Finset (Fin (2 * m)) := Finset.univ.filter fun i => i < M.val i
  let V : Finset (Fin (2 * m)) := Finset.univ.filter fun i => ¬ i < M.val i
  have hcardUV : U.card = V.card := by
    refine Finset.card_bij (fun i _ => M.val i) ?_ ?_ ?_
    · intro i hi
      have hlt : i < M.val i := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [M.apply_apply]; exact not_lt.mpr hlt.le
    · intro i _ j _ h; exact M.val.injective h
    · intro j hj
      have hge : ¬ j < M.val j := (Finset.mem_filter.mp hj).2
      have hlt : M.val j < j := lt_of_le_of_ne (not_lt.mp hge) (M.apply_ne j)
      exact ⟨M.val j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [M.apply_apply]; exact hlt⟩,
        M.apply_apply j⟩
  have hsum : U.card + V.card = 2 * m := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * m)))) (p := fun i => i < M.val i)
    simpa [U, V] using h1
  have hcardU : Fintype.card U = m := by rw [Fintype.card_coe]; omega
  let e : Fin m ≃ U := Fintype.equivOfCardEq (by simp [hcardU])
  let πFun : Fin (2 * m) → Fin (2 * m) := fun i =>
    if i.val % 2 = 0 then (e ⟨i.val / 2, by omega⟩).val else M.val (e ⟨i.val / 2, by omega⟩).val
  have hπInj : Function.Injective πFun := by
    intro i j hij
    dsimp only [πFun] at hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · simp only [hi, hj, ↓reduceIte] at hij
      have heq := e.injective (Subtype.ext hij)
      ext; have := congrArg Fin.val heq; dsimp only at this; omega
    · simp only [hi, hj, ↓reduceIte] at hij
      have h1 : (e ⟨i.val / 2, by omega⟩).val < M.val (e ⟨i.val / 2, by omega⟩).val :=
        (Finset.mem_filter.mp (e ⟨i.val / 2, by omega⟩).2).2
      have h2 : (e ⟨j.val / 2, by omega⟩).val < M.val (e ⟨j.val / 2, by omega⟩).val :=
        (Finset.mem_filter.mp (e ⟨j.val / 2, by omega⟩).2).2
      rw [hij, M.apply_apply] at h1
      exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · simp only [hi, hj, ↓reduceIte] at hij
      have h1 : (e ⟨i.val / 2, by omega⟩).val < M.val (e ⟨i.val / 2, by omega⟩).val :=
        (Finset.mem_filter.mp (e ⟨i.val / 2, by omega⟩).2).2
      have h2 : (e ⟨j.val / 2, by omega⟩).val < M.val (e ⟨j.val / 2, by omega⟩).val :=
        (Finset.mem_filter.mp (e ⟨j.val / 2, by omega⟩).2).2
      rw [← hij, M.apply_apply] at h2
      exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · simp only [hi, hj, ↓reduceIte] at hij
      have heq := e.injective (Subtype.ext (M.val.injective hij))
      ext; have := congrArg Fin.val heq; dsimp only at this; omega
  let π : Perm (Fin (2 * m)) := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπInj)
  refine ⟨π, PerfectMatching.ext fun x => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective x
  rw [matchingOfPerm, PerfectMatching.congr_val_apply_apply]
  change πFun ((stdMatching m).val i) = M.val (πFun i)
  rw [stdMatching_apply]
  dsimp only [πFun]
  by_cases hi : i.val % 2 = 0
  · have h1 : ¬ (i.val + 1) % 2 = 0 := by omega
    have hdiv : (i.val + 1) / 2 = i.val / 2 := by omega
    have hfin : (⟨(i.val + 1) / 2, by omega⟩ : Fin m) = ⟨i.val / 2, by omega⟩ := Fin.ext hdiv
    simp [hi, h1, hfin]
  · have h1 : (i.val - 1) % 2 = 0 := by omega
    have hdiv : (i.val - 1) / 2 = i.val / 2 := by omega
    have hfin : (⟨(i.val - 1) / 2, by omega⟩ : Fin m) = ⟨i.val / 2, by omega⟩ := Fin.ext hdiv
    simp [hi, h1, hfin, M.apply_apply]

/-- Signed matching monomial of `A` on a perfect matching `M`. -/
noncomputable def pfaffianTerm {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (M : PerfectMatching (Fin (2 * m))) : R :=
  dirTerm A (Classical.choose (matchingOfPerm_surjective M))

theorem pfaffianTerm_eq_dirTerm {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : IsSkewSymm A) {π : Perm (Fin (2 * m))} {M : PerfectMatching (Fin (2 * m))}
    (hM : matchingOfPerm π = M) : pfaffianTerm A M = dirTerm A π :=
  dirTerm_eq_of_matchingOfPerm_eq hA
    ((Classical.choose_spec (matchingOfPerm_surjective M)).trans hM.symm)

/-- **Pfaffian** of a `2m × 2m` matrix `A` over a commutative ring `R`. -/
noncomputable def pfaffian {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : R :=
  ∑ M : PerfectMatching (Fin (2 * m)), pfaffianTerm A M

theorem pfaffian_eq_sum {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    pfaffian A = ∑ M : PerfectMatching (Fin (2 * m)), pfaffianTerm A M := by rfl

end PfaffianDefs

/-! ### Cayley's Theorem: `(pfaffian A) ^ 2 = A.det` -/

section Cayley

variable {R : Type*} [CommRing R]

private theorem minimalPeriod_eq_card_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (x : α) :
    Function.minimalPeriod σ x = (Finset.univ.filter (σ.SameCycle x)).card := by
  let S := Finset.univ.filter (σ.SameCycle x)
  let p := Function.minimalPeriod σ x
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (perm_mem_periodicPts σ x)
  have hbij : Finset.card (Finset.range p) = S.card := by
    refine Finset.card_bij (fun k _ => (σ ^ k) x) ?_ ?_ ?_
    · intro k _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(k : ℤ), by simp⟩⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ < p := Finset.mem_range.mp hk₁
      have h2 : k₂ < p := Finset.mem_range.mp hk₂
      simp only [Perm.coe_pow] at heq
      exact Function.iterate_injOn_Iio_minimalPeriod h1 h2 heq
    · intro y hy
      obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hy).2
      let r : ℕ := (z % (p : ℤ)).toNat
      have hrlt : r < p := by
        have hpos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
        have h0 := Int.emod_nonneg z hpos.ne'
        have hlt := Int.emod_lt_of_pos z hpos
        omega
      refine ⟨r, Finset.mem_range.mpr hrlt, ?_⟩
      have hmod : (r : ℤ) = z % (p : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_pos.mpr hp).ne')
      have hdiv : z = (r : ℤ) + (p : ℤ) * (z / (p : ℤ)) := by
        rw [hmod, add_comm]; exact (Int.mul_ediv_add_emod z (p : ℤ)).symm
      rw [← hz, hdiv, zpow_add, Perm.mul_apply, zpow_natCast]
      have hpfix : ∀ t : ℤ, (σ ^ ((p : ℤ) * t)) x = x := by
        intro t
        have hp1 : (σ ^ (p : ℤ)) x = x := by
          rw [zpow_natCast, Perm.coe_pow, Function.iterate_minimalPeriod]
        rw [zpow_mul]
        induction t using Int.induction_on with
        | zero => simp
        | succ n ih => rw [zpow_add_one, Perm.mul_apply, hp1, ih]
        | pred n ih =>
          have hp_inv : (σ ^ (p : ℤ))⁻¹ x = x := (σ ^ (p : ℤ)).symm_apply_eq.mpr hp1.symm
          rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, zpow_neg_one, hp_inv, ih]
      rw [hpfix]
  rw [← hbij, Finset.card_range]

/-- Reversing the cycle of `v₀` in `σ` while keeping all other cycles unchanged. -/
private def revCycle {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (v₀ : α) : Perm α :=
  σ * ((σ.cycleOf v₀) ^ 2)⁻¹

private theorem sign_revCycle {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (v₀ : α) :
    Perm.sign (revCycle σ v₀) = Perm.sign σ := by
  unfold revCycle
  rw [map_mul, map_inv, map_pow]
  rcases Int.units_eq_one_or (Perm.sign (σ.cycleOf v₀)) with h | h <;> simp [h]

private theorem revCycle_apply_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) {v₀ x : α} (h : σ.SameCycle v₀ x) : revCycle σ v₀ x = σ⁻¹ x := by
  have h1 : (σ.cycleOf v₀)⁻¹ x = σ⁻¹ x := by
    apply (σ.cycleOf v₀).injective
    rw [perm_apply_inv]
    have hx : σ.SameCycle v₀ (σ⁻¹ x) := h.trans ⟨-1, by simp⟩
    rw [hx.cycleOf_apply, perm_apply_inv]
  have h2 : (σ.cycleOf v₀)⁻¹ (σ⁻¹ x) = σ⁻¹ (σ⁻¹ x) := by
    apply (σ.cycleOf v₀).injective
    rw [perm_apply_inv]
    have hx : σ.SameCycle v₀ (σ⁻¹ (σ⁻¹ x)) := h.trans ⟨-2, by simp [zpow_neg, sq]⟩
    rw [hx.cycleOf_apply, perm_apply_inv]
  unfold revCycle
  rw [Perm.mul_apply, sq, mul_inv_rev, Perm.mul_apply, h1, h2, perm_apply_inv]

private theorem revCycle_apply_of_not_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) {v₀ x : α} (h : ¬ σ.SameCycle v₀ x) : revCycle σ v₀ x = σ x := by
  have hfix : (σ.cycleOf v₀)⁻¹ x = x := by
    apply (σ.cycleOf v₀).injective
    rw [perm_apply_inv, Perm.cycleOf_apply_of_not_sameCycle h]
  unfold revCycle
  rw [Perm.mul_apply, sq, mul_inv_rev, Perm.mul_apply, hfix, hfix]

private theorem revCycle_sameCycle_iff {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (v₀ x y : α) :
    (revCycle σ v₀).SameCycle x y ↔ σ.SameCycle x y := by
  have hfwd : ∀ a b, (revCycle σ v₀) a = b → σ.SameCycle a b := by
    intro a b hab
    by_cases h : σ.SameCycle v₀ a
    · rw [revCycle_apply_of_sameCycle σ h] at hab
      rw [← hab]; exact ⟨-1, by simp⟩
    · rw [revCycle_apply_of_not_sameCycle σ h] at hab
      rw [← hab]; exact ⟨1, by simp⟩
  have hbwd : ∀ a b, σ a = b → (revCycle σ v₀).SameCycle a b := by
    intro a b hab
    by_cases h : σ.SameCycle v₀ a
    · have hb : σ.SameCycle v₀ b := hab ▸ h.trans ⟨1, by simp⟩
      have hr : (revCycle σ v₀) b = a := by
        rw [revCycle_apply_of_sameCycle σ hb, ← hab, perm_inv_apply]
      have hba : (revCycle σ v₀).SameCycle b a := ⟨1, by simpa using hr⟩
      exact hba.symm
    · have hr : (revCycle σ v₀) a = b := by rw [revCycle_apply_of_not_sameCycle σ h, hab]
      exact ⟨1, by simpa using hr⟩
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => exact .rfl
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_add, Perm.mul_apply, zpow_one]
      exact ih.trans (hfwd _ _ rfl)
    | pred n ih =>
      rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, zpow_neg_one]
      exact ih.trans (hfwd _ _ (perm_apply_inv _ _)).symm
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => exact .rfl
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_add, Perm.mul_apply, zpow_one]
      exact ih.trans (hbwd _ _ rfl)
    | pred n ih =>
      rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, zpow_neg_one]
      exact ih.trans (hbwd _ _ (perm_apply_inv _ _)).symm

private theorem revCycle_minimalPeriod {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (v₀ x : α) :
    Function.minimalPeriod (revCycle σ v₀) x = Function.minimalPeriod σ x := by
  rw [minimalPeriod_eq_card_sameCycle, minimalPeriod_eq_card_sameCycle]
  congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, revCycle_sameCycle_iff]

private theorem revCycle_involutive {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (v₀ : α) : revCycle (revCycle σ v₀) v₀ = σ := by
  ext x
  by_cases h : σ.SameCycle v₀ x
  · have h' : (revCycle σ v₀).SameCycle v₀ x := (revCycle_sameCycle_iff σ v₀ v₀ x).mpr h
    rw [revCycle_apply_of_sameCycle (revCycle σ v₀) h']
    apply (revCycle σ v₀).injective
    rw [perm_apply_inv,
      revCycle_apply_of_sameCycle σ (h.trans ⟨1, by simp⟩), perm_inv_apply]
  · have h' : ¬ (revCycle σ v₀).SameCycle v₀ x := fun hc =>
      h ((revCycle_sameCycle_iff σ v₀ v₀ x).mp hc)
    rw [revCycle_apply_of_not_sameCycle (revCycle σ v₀) h',
      revCycle_apply_of_not_sameCycle σ h]

/-- Predicate that every cycle of `σ` has even length. -/
private def AllEvenCycles {m : ℕ} (σ : Perm (Fin (2 * m))) : Prop :=
  ∀ x, Even (Function.minimalPeriod σ x)

private noncomputable instance {m : ℕ} : DecidablePred (@AllEvenCycles m) := by
  intro σ; unfold AllEvenCycles; infer_instance

/-- Odd-cycle permutations cancel in the determinant of a skew-symmetric matrix. -/
private theorem sum_not_allEvenCycles_eq_zero {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsSkewSymm A) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (2 * m)) => ¬ AllEvenCycles σ),
      (Perm.sign σ : ℤ) • ∏ i : Fin (2 * m), A i (σ i) = 0 := by
  classical
  let oddSet (σ : Perm (Fin (2 * m))) : Finset (Fin (2 * m)) :=
    Finset.univ.filter fun x => Odd (Function.minimalPeriod σ x)
  have hoddNe : ∀ σ, ¬ AllEvenCycles σ → (oddSet σ).Nonempty := by
    intro σ hnot
    unfold AllEvenCycles at hnot; push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  let g : ∀ σ, ¬ AllEvenCycles σ → Perm (Fin (2 * m)) := fun σ hσ =>
    revCycle σ ((oddSet σ).min' (hoddNe σ hσ))
  refine Finset.sum_involution
    (g := fun σ hmem => g σ (Finset.mem_filter.mp hmem).2) ?_ ?_ ?_ ?_
  · intro σ hmem
    have hσ : ¬ AllEvenCycles σ := (Finset.mem_filter.mp hmem).2
    let v₀ := (oddSet σ).min' (hoddNe σ hσ)
    have hv₀_odd : Odd (Function.minimalPeriod σ v₀) :=
      (Finset.mem_filter.mp (Finset.min'_mem (oddSet σ) (hoddNe σ hσ))).2
    by_cases hfix : σ v₀ = v₀
    · have h0 : ∏ i : Fin (2 * m), A i (σ i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v₀) (by rw [hfix, hA.1])
      have h0' : ∏ i : Fin (2 * m), A i (revCycle σ v₀ i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v₀) (by
          rw [revCycle_apply_of_sameCycle σ .rfl, Perm.inv_eq_iff_eq.mpr hfix.symm, hA.1])
      simp [g, v₀, h0, h0']
    · let S : Finset (Fin (2 * m)) := Finset.univ.filter (σ.SameCycle v₀)
      have hScard : Odd S.card := by
        simpa [S, minimalPeriod_eq_card_sameCycle] using hv₀_odd
      have hprodS : (∏ i ∈ S, A i (revCycle σ v₀ i)) = -(∏ i ∈ S, A i (σ i)) := by
        have h1 : ∏ i ∈ S, A i (revCycle σ v₀ i) = ∏ i ∈ S, A i (σ⁻¹ i) :=
          Finset.prod_congr rfl fun i hi => by
            rw [revCycle_apply_of_sameCycle σ (Finset.mem_filter.mp hi).2]
        have h2 : ∏ i ∈ S, A i (σ⁻¹ i) = ∏ j ∈ S, A (σ j) j := by
          refine Finset.prod_bij (fun i _ => σ⁻¹ i) ?_ ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hi).2.trans ⟨-1, by simp⟩⟩
          · intro i₁ _ i₂ _ h; exact σ⁻¹.injective h
          · intro j hj
            exact ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hj).2.trans ⟨1, by simp⟩⟩, by simp⟩
          · intro i _; simp
        have h3 : ∏ j ∈ S, A (σ j) j = ∏ j ∈ S, -A j (σ j) :=
          Finset.prod_congr rfl fun j _ => hA.2 _ _
        rw [h1, h2, h3, Finset.prod_neg, hScard.neg_one_pow, neg_one_mul]
      have hprodC : (∏ i ∈ Sᶜ, A i (revCycle σ v₀ i)) = ∏ i ∈ Sᶜ, A i (σ i) :=
        Finset.prod_congr rfl fun i hi => by
          have hnot : ¬ σ.SameCycle v₀ i := by simpa [S] using hi
          rw [revCycle_apply_of_not_sameCycle σ hnot]
      have hprod : (∏ i : Fin (2 * m), A i (revCycle σ v₀ i)) =
          -(∏ i : Fin (2 * m), A i (σ i)) := by
        rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S, hprodS, hprodC, neg_mul]
      dsimp only [g]
      rw [sign_revCycle, hprod, smul_neg, add_neg_cancel]
  · intro σ hmem hne
    have hσ : ¬ AllEvenCycles σ := (Finset.mem_filter.mp hmem).2
    let v₀ := (oddSet σ).min' (hoddNe σ hσ)
    have hv₀_odd : Odd (Function.minimalPeriod σ v₀) :=
      (Finset.mem_filter.mp (Finset.min'_mem (oddSet σ) (hoddNe σ hσ))).2
    have hfix : σ v₀ ≠ v₀ := by
      intro hfix
      apply hne
      have h0 : ∏ i : Fin (2 * m), A i (σ i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v₀) (by rw [hfix, hA.1])
      simp [h0]
    intro heq
    have hv := congrArg (fun τ : Perm (Fin (2 * m)) => τ v₀) heq
    dsimp only [g] at hv
    rw [revCycle_apply_of_sameCycle σ .rfl] at hv
    have hsq : σ (σ v₀) = v₀ := by
      have := congrArg σ hv; simpa using this.symm
    have hdvd : Function.minimalPeriod σ v₀ ∣ 2 :=
      Function.IsPeriodicPt.minimalPeriod_dvd (by simpa [Function.IsPeriodicPt,
        Function.IsFixedPt, Function.iterate_succ_apply] using hsq)
    have hgt1 : 1 < Function.minimalPeriod σ v₀ := by
      have hpos : 0 < Function.minimalPeriod σ v₀ :=
        Function.minimalPeriod_pos_of_mem_periodicPts (perm_mem_periodicPts σ v₀)
      by_contra hle
      have h1 : Function.minimalPeriod σ v₀ = 1 := by omega
      exact hfix (by simpa [h1] using Function.iterate_minimalPeriod (f := σ) (x := v₀))
    have heq2 : Function.minimalPeriod σ v₀ = 2 :=
      le_antisymm (Nat.le_of_dvd (by omega) hdvd) hgt1
    rw [heq2] at hv₀_odd
    exact absurd hv₀_odd (by decide)
  · intro σ hmem
    have hσ : ¬ AllEvenCycles σ := (Finset.mem_filter.mp hmem).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hall; apply hσ; intro x
    simpa [g, revCycle_minimalPeriod] using hall x
  · intro σ hmem
    have hσ : ¬ AllEvenCycles σ := (Finset.mem_filter.mp hmem).2
    have hset : oddSet (g σ hσ) = oddSet σ := by
      ext x; simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and, g,
        revCycle_minimalPeriod]
    have hσ' : ¬ AllEvenCycles (g σ hσ) := fun hall =>
      hσ fun x => by simpa [g, revCycle_minimalPeriod] using hall x
    have hmin : (oddSet (g σ hσ)).min' (hoddNe _ hσ') = (oddSet σ).min' (hoddNe σ hσ) := by
      congr 1
    dsimp only [g]; rw [hmin, revCycle_involutive]

/-- Minimum element in the `σ`-orbit of `x`. -/
private noncomputable def orbitMin {m : ℕ} (σ : Perm (Fin (2 * m))) (x : Fin (2 * m)) :
    Fin (2 * m) := by
  classical
  exact (Finset.univ.filter (σ.SameCycle x)).min'
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩⟩

private theorem orbitMin_sameCycle {m : ℕ} (σ : Perm (Fin (2 * m))) (x : Fin (2 * m)) :
    σ.SameCycle x (orbitMin σ x) := by
  classical
  unfold orbitMin
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

private theorem orbitMin_eq_of_sameCycle {m : ℕ} (σ : Perm (Fin (2 * m)))
    {x y : Fin (2 * m)} (h : σ.SameCycle x y) : orbitMin σ x = orbitMin σ y := by
  classical
  unfold orbitMin; congr 1; ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨h.symm.trans, h.trans⟩

private theorem exists_nat_pow_orbitMin {m : ℕ} (σ : Perm (Fin (2 * m))) (x : Fin (2 * m)) :
    ∃ k : ℕ, (σ ^ k) (orbitMin σ x) = x := by
  obtain ⟨z, hz⟩ := (orbitMin_sameCycle σ x).symm
  let p := Function.minimalPeriod σ (orbitMin σ x)
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts
    (perm_mem_periodicPts σ _)
  let r : ℕ := (z % (p : ℤ)).toNat
  refine ⟨r, ?_⟩
  have hmod : (r : ℤ) = z % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_pos.mpr hp).ne')
  have hdiv : z = (r : ℤ) + (p : ℤ) * (z / (p : ℤ)) := by
    rw [hmod, add_comm]; exact (Int.mul_ediv_add_emod z (p : ℤ)).symm
  have hpfix : ∀ t : ℤ, (σ ^ ((p : ℤ) * t)) (orbitMin σ x) = orbitMin σ x := by
    intro t
    have hp1 : (σ ^ (p : ℤ)) (orbitMin σ x) = orbitMin σ x := by
      rw [zpow_natCast, Perm.coe_pow, Function.iterate_minimalPeriod]
    rw [zpow_mul]
    induction t using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, Perm.mul_apply, hp1, ih]
    | pred n ih =>
      have hp_inv : (σ ^ (p : ℤ))⁻¹ (orbitMin σ x) = orbitMin σ x :=
        (σ ^ (p : ℤ)).symm_apply_eq.mpr hp1.symm
      rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, zpow_neg_one, hp_inv, ih]
  have hz_split : (σ ^ z) (orbitMin σ x) =
      (σ ^ r) ((σ ^ ((p : ℤ) * (z / (p : ℤ)))) (orbitMin σ x)) := by
    conv_lhs => rw [hdiv]
    rw [zpow_add, Perm.mul_apply, zpow_natCast]
  rw [hz_split, hpfix] at hz
  exact hz

/-- Parity of the step index from `orbitMin σ x` to `x` along `σ`. -/
private noncomputable def isEvenPos {m : ℕ} (σ : Perm (Fin (2 * m))) (x : Fin (2 * m)) : Bool :=
  decide (Nat.find (exists_nat_pow_orbitMin σ x) % 2 = 0)

private theorem isEvenPos_apply {m : ℕ} {σ : Perm (Fin (2 * m))} (hσ : AllEvenCycles σ)
    (x : Fin (2 * m)) : isEvenPos σ (σ x) = !(isEvenPos σ x) := by
  let u := orbitMin σ x
  have hu : orbitMin σ (σ x) = u :=
    (orbitMin_eq_of_sameCycle σ ⟨1, by simp⟩).symm
  let p := Function.minimalPeriod σ u
  have hp_even : Even p := hσ u
  have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts
    (perm_mem_periodicPts σ u)
  let k := Nat.find (exists_nat_pow_orbitMin σ x)
  let k' := Nat.find (exists_nat_pow_orbitMin σ (σ x))
  have hk_spec : (σ ^ k) u = x := Nat.find_spec (exists_nat_pow_orbitMin σ x)
  have hk'_spec : (σ ^ k') u = σ x := by
    rw [← hu]; exact Nat.find_spec (exists_nat_pow_orbitMin σ (σ x))
  have hsucc : (σ ^ (k + 1)) u = (σ ^ k') u := by
    rw [pow_succ', Perm.mul_apply, hk_spec, hk'_spec]
  have hmod : (k + 1) % p = k' % p := by
    have h1 := Function.iterate_mod_minimalPeriod_eq (f := σ) (x := u) (n := k + 1)
    have h2 := Function.iterate_mod_minimalPeriod_eq (f := σ) (x := u) (n := k')
    have heq : σ^[((k + 1) % p)] u = σ^[(k' % p)] u := by
      rw [h1, h2, ← Perm.coe_pow, ← Perm.coe_pow, hsucc]
    exact Function.iterate_injOn_Iio_minimalPeriod (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) heq
  have h2p : 2 ∣ p := even_iff_two_dvd.mp hp_even
  have hmod2 : (k + 1) % 2 = k' % 2 := by
    rw [← Nat.mod_mod_of_dvd (k + 1) h2p, hmod, Nat.mod_mod_of_dvd k' h2p]
  unfold isEvenPos
  change decide (k' % 2 = 0) = !(decide (k % 2 = 0))
  rw [← hmod2]
  cases hk2 : k % 2 with
  | zero => simp [Nat.add_mod, hk2]
  | succ r =>
    have hr : r = 0 := by omega
    subst hr; simp [Nat.add_mod, hk2]

private theorem isEvenPos_orbitMin {m : ℕ} (σ : Perm (Fin (2 * m))) (x : Fin (2 * m)) :
    isEvenPos σ (orbitMin σ x) = true := by
  have hu : orbitMin σ (orbitMin σ x) = orbitMin σ x :=
    (orbitMin_eq_of_sameCycle σ (orbitMin_sameCycle σ x)).symm
  have h0 : Nat.find (exists_nat_pow_orbitMin σ (orbitMin σ x)) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' _ (by rw [hu]; simp))
  unfold isEvenPos; rw [h0]; rfl

private theorem perm_ne_self_of_allEvenCycles {m : ℕ} {σ : Perm (Fin (2 * m))}
    (hσ : AllEvenCycles σ) (x : Fin (2 * m)) : σ x ≠ x := by
  intro hfix
  have h1 : Function.minimalPeriod σ x = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  have he := hσ x; rw [h1] at he; exact absurd he (by decide)

/-- First perfect matching extracted from an even-cycle permutation `σ`. -/
private noncomputable def splitM1 {m : ℕ} (σ : Perm (Fin (2 * m))) (hσ : AllEvenCycles σ) :
    PerfectMatching (Fin (2 * m)) :=
  PerfectMatching.ofInvolutive
    (f := fun x => if isEvenPos σ x then σ x else σ⁻¹ x)
    (fun x => by
      cases hx : isEvenPos σ x with
      | true =>
        have h1 : isEvenPos σ (σ x) = false := by rw [isEvenPos_apply hσ x, hx]; rfl
        simp only [hx, ↓reduceIte, h1, Bool.false_eq_true, perm_inv_apply]
      | false =>
        have h1 : isEvenPos σ (σ⁻¹ x) = true := by
          have := isEvenPos_apply hσ (σ⁻¹ x)
          rw [perm_apply_inv, hx] at this
          cases h : isEvenPos σ (σ⁻¹ x) <;> simp_all
        simp only [hx, Bool.false_eq_true, ↓reduceIte, h1, perm_apply_inv])
    (fun x => by
      cases hx : isEvenPos σ x with
      | true =>
        simp only [↓reduceIte]
        exact perm_ne_self_of_allEvenCycles hσ x
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro h
        exact perm_ne_self_of_allEvenCycles hσ x (by simpa using (congrArg σ h).symm))

private theorem splitM1_apply {m : ℕ} (σ : Perm (Fin (2 * m))) (hσ : AllEvenCycles σ)
    (x : Fin (2 * m)) :
    (splitM1 σ hσ).val x = if isEvenPos σ x then σ x else σ⁻¹ x :=
  PerfectMatching.ofInvolutive_apply _ _ x

/-- Second perfect matching extracted from an even-cycle permutation `σ`. -/
private noncomputable def splitM2 {m : ℕ} (σ : Perm (Fin (2 * m))) (hσ : AllEvenCycles σ) :
    PerfectMatching (Fin (2 * m)) :=
  PerfectMatching.ofInvolutive
    (f := fun x => if isEvenPos σ x then σ⁻¹ x else σ x)
    (fun x => by
      cases hx : isEvenPos σ x with
      | true =>
        have h1 : isEvenPos σ (σ⁻¹ x) = false := by
          have := isEvenPos_apply hσ (σ⁻¹ x)
          rw [perm_apply_inv, hx] at this
          cases h : isEvenPos σ (σ⁻¹ x) <;> simp_all
        simp only [hx, ↓reduceIte, h1, Bool.false_eq_true, perm_apply_inv]
      | false =>
        have h1 : isEvenPos σ (σ x) = true := by rw [isEvenPos_apply hσ x, hx]; rfl
        simp only [hx, Bool.false_eq_true, ↓reduceIte, h1, perm_inv_apply])
    (fun x => by
      cases hx : isEvenPos σ x with
      | true =>
        simp only [↓reduceIte]
        intro h
        exact perm_ne_self_of_allEvenCycles hσ x (by simpa using (congrArg σ h).symm)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact perm_ne_self_of_allEvenCycles hσ x)

private theorem splitM2_apply {m : ℕ} (σ : Perm (Fin (2 * m))) (hσ : AllEvenCycles σ)
    (x : Fin (2 * m)) :
    (splitM2 σ hσ).val x = if isEvenPos σ x then σ⁻¹ x else σ x :=
  PerfectMatching.ofInvolutive_apply _ _ x

/-- Minimum vertex in the alternating cycle component of `x` under `(M₁, M₂)`. -/
private noncomputable def compMin {m : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * m)))
    (x : Fin (2 * m)) : Fin (2 * m) := by
  classical
  exact (Finset.univ.filter fun y =>
    (M₁.val * M₂.val).SameCycle x y ∨ (M₁.val * M₂.val).SameCycle (M₂.val x) y).min'
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl .rfl⟩⟩

private theorem compMin_eq_of_mem {m : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * m)))
    {x y : Fin (2 * m)}
    (h : (M₁.val * M₂.val).SameCycle x y ∨ (M₁.val * M₂.val).SameCycle (M₂.val x) y) :
    compMin M₁ M₂ x = compMin M₁ M₂ y := by
  classical
  have hiff : ∀ z, ((M₁.val * M₂.val).SameCycle x z ∨ (M₁.val * M₂.val).SameCycle (M₂.val x) z) ↔
      ((M₁.val * M₂.val).SameCycle y z ∨ (M₁.val * M₂.val).SameCycle (M₂.val y) z) := by
    intro z
    rw [← M₁.2.involutive.eqvGen_iff_sameCycle M₂.2.involutive,
      ← M₁.2.involutive.eqvGen_iff_sameCycle M₂.2.involutive]
    have hxy := (M₁.2.involutive.eqvGen_iff_sameCycle M₂.2.involutive).mpr h
    exact ⟨fun hxz => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) hxz,
      fun hyz => Relation.EqvGen.trans _ _ _ hxy hyz⟩
  unfold compMin; congr 1; ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]

private theorem compMin_M1 {m : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * m))) (x : Fin (2 * m)) :
    compMin M₁ M₂ (M₁.val x) = compMin M₁ M₂ x :=
  (compMin_eq_of_mem M₁ M₂ ((M₁.2.involutive.eqvGen_iff_sameCycle M₂.2.involutive).mp
    (Relation.EqvGen.rel _ _ (Or.inr rfl)))).symm

private theorem compMin_M2 {m : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * m))) (x : Fin (2 * m)) :
    compMin M₁ M₂ (M₂.val x) = compMin M₁ M₂ x :=
  (compMin_eq_of_mem M₁ M₂ (Or.inr .rfl)).symm

private theorem not_sameCycle_M1_M2_of_sameCycle {m : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * m)))
    {u x : Fin (2 * m)} (h : (M₁.val * M₂.val).SameCycle u x) :
    ¬ (M₁.val * M₂.val).SameCycle u (M₁.val x) ∧ ¬ (M₁.val * M₂.val).SameCycle u (M₂.val x) := by
  have hsc : (M₁.val * M₂.val).SameCycle (M₂.val x) (M₁.val x) := by
    refine ⟨1, ?_⟩
    simp [M₂.apply_apply]
  have h2 : ¬ (M₁.val * M₂.val).SameCycle u (M₂.val x) := by
    intro hc
    exact M₁.2.not_sameCycle_self_apply M₂.2 x (h.symm.trans hc)
  exact ⟨fun hc => h2 (hc.trans hsc.symm), h2⟩

private theorem compMin_mem {m : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * m))) (x : Fin (2 * m)) :
    (M₁.val * M₂.val).SameCycle x (compMin M₁ M₂ x) ∨
    (M₁.val * M₂.val).SameCycle (M₂.val x) (compMin M₁ M₂ x) := by
  classical
  let S : Finset (Fin (2 * m)) := Finset.univ.filter fun y =>
    (M₁.val * M₂.val).SameCycle x y ∨ (M₁.val * M₂.val).SameCycle (M₂.val x) y
  have hS : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl .rfl⟩⟩
  have hmem := Finset.min'_mem S hS
  have heq : S.min' hS = compMin M₁ M₂ x := rfl
  rw [heq] at hmem
  exact (Finset.mem_filter.mp hmem).2

private theorem sameCycle_M1_M2_of_not {m : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * m)))
    (x : Fin (2 * m)) (h : ¬ (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x) :
    (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) (M₁.val x) ∧
    (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) (M₂.val x) := by
  let u := compMin M₁ M₂ x
  have hu := compMin_mem M₁ M₂ x
  have h2 : (M₁.val * M₂.val).SameCycle u (M₂.val x) := by
    rcases hu with h1 | h1
    · exact absurd h1.symm h
    · exact h1.symm
  have hsc : (M₁.val * M₂.val).SameCycle (M₂.val x) (M₁.val x) := ⟨1, by simp [M₂.apply_apply]⟩
  exact ⟨h2.trans hsc, h2⟩

/-- Combine two perfect matchings into an even-cycle permutation. -/
private noncomputable def combineMatchings {m : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * m))) :
    Perm (Fin (2 * m)) := by
  classical
  exact
    { toFun := fun x =>
        if (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x then M₁.val x else M₂.val x
      invFun := fun x =>
        if (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x then M₂.val x else M₁.val x
      left_inv := fun x => by
        by_cases h : (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x
        · have hnot := (not_sameCycle_M1_M2_of_sameCycle M₁ M₂ h).1
          simp only [h, ↓reduceIte, compMin_M1, hnot, M₁.apply_apply]
        · have hpos := (sameCycle_M1_M2_of_not M₁ M₂ x h).2
          simp only [h, ↓reduceIte, compMin_M2, hpos, M₂.apply_apply]
      right_inv := fun x => by
        by_cases h : (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x
        · have hnot := (not_sameCycle_M1_M2_of_sameCycle M₁ M₂ h).2
          simp only [h, ↓reduceIte, compMin_M2, hnot, M₂.apply_apply]
        · have hpos := (sameCycle_M1_M2_of_not M₁ M₂ x h).1
          simp only [h, ↓reduceIte, compMin_M1, hpos, M₁.apply_apply] }

private theorem combineMatchings_apply {m : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * m)))
    (x : Fin (2 * m)) [Decidable ((M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x)] :
    combineMatchings M₁ M₂ x =
      if (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x then M₁.val x else M₂.val x := by
  classical
  unfold combineMatchings
  simp only [Equiv.coe_fn_mk]
  by_cases h : (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x <;> simp [h]

private theorem combineMatchings_inv_apply {m : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * m)))
    (x : Fin (2 * m)) [Decidable ((M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x)] :
    (combineMatchings M₁ M₂)⁻¹ x =
      if (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x then M₂.val x else M₁.val x := by
  classical
  unfold combineMatchings
  simp only [Perm.inv_def, Equiv.coe_fn_symm_mk]
  by_cases h : (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x <;> simp [h]

private theorem combineMatchings_allEvenCycles {m : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * m))) :
    AllEvenCycles (combineMatchings M₁ M₂) := by
  classical
  let σ := combineMatchings M₁ M₂
  let side (x : Fin (2 * m)) : Bool :=
    decide ((M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x)
  have hflip : ∀ x, side (σ x) = !(side x) := by
    intro x; dsimp only [side, σ]; rw [combineMatchings_apply]
    by_cases h : (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x
    · have hnot := (not_sameCycle_M1_M2_of_sameCycle M₁ M₂ h).1
      simp only [h, ↓reduceIte, compMin_M1, decide_true, Bool.not_true, decide_eq_false_iff_not]
      exact hnot
    · have hpos := (sameCycle_M1_M2_of_not M₁ M₂ x h).2
      simp only [h, ↓reduceIte, compMin_M2, decide_false, Bool.not_false, decide_eq_true_eq]
      exact hpos
  have hpow : ∀ k x, side ((σ ^ k) x) = if k % 2 = 0 then side x else !(side x) := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [pow_succ', Perm.mul_apply, hflip, ih]
      by_cases h : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp [h, h1]
  intro x
  have hp := hpow (Function.minimalPeriod σ x) x
  rw [Perm.coe_pow, Function.iterate_minimalPeriod] at hp
  by_contra hodd
  have hmod : Function.minimalPeriod σ x % 2 ≠ 0 := fun hm =>
    hodd (Nat.even_iff.mpr hm)
  simp only [hmod, ↓reduceIte] at hp
  exact Bool.not_ne_self (side x) hp.symm

private theorem split_combine {m : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * m))) :
    let σ := combineMatchings M₁ M₂
    let hσ := combineMatchings_allEvenCycles M₁ M₂
    splitM1 σ hσ = M₁ ∧ splitM2 σ hσ = M₂ := by
  classical
  intro σ hσ
  let side (x : Fin (2 * m)) : Bool :=
    decide ((M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x)
  have hflip : ∀ x, side (σ x) = !(side x) := by
    intro x; dsimp only [side, σ]; rw [combineMatchings_apply]
    by_cases h : (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x
    · simp only [h, ↓reduceIte, compMin_M1, decide_true, Bool.not_true, decide_eq_false_iff_not]
      exact (not_sameCycle_M1_M2_of_sameCycle M₁ M₂ h).1
    · simp only [h, ↓reduceIte, compMin_M2, decide_false, Bool.not_false, decide_eq_true_eq]
      exact (sameCycle_M1_M2_of_not M₁ M₂ x h).2
  have hsc_eq : ∀ x y, σ.SameCycle x y ↔
      ((M₁.val * M₂.val).SameCycle x y ∨ (M₁.val * M₂.val).SameCycle (M₂.val x) y) := by
    intro x y
    rw [← M₁.2.involutive.eqvGen_iff_sameCycle M₂.2.involutive]
    constructor
    · rintro ⟨k, rfl⟩
      have hstep : ∀ a, Relation.EqvGen (fun u v => v = M₂.val u ∨ v = M₁.val u) a (σ a) := by
        intro a; dsimp only [σ]; rw [combineMatchings_apply]; split_ifs
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      induction k using Int.induction_on with
      | zero => exact Relation.EqvGen.refl _
      | succ n ih =>
        rw [add_comm (n : ℤ) 1, zpow_add, Perm.mul_apply, zpow_one]
        exact Relation.EqvGen.trans _ _ _ ih (hstep _)
      | pred n ih =>
        rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, zpow_neg_one]
        exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ (by
          simpa [perm_apply_inv] using hstep (σ⁻¹ ((σ ^ (-(n : ℤ))) x))))
    · intro heqv
      induction heqv with
      | refl _ => exact .rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel a b hab =>
        rcases hab with rfl | rfl
        · by_cases h : (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ a) a
          · have hinv : σ⁻¹ a = M₂.val a := by
              dsimp only [σ]; rw [combineMatchings_inv_apply]; simp [h]
            exact ⟨-1, by simpa using hinv⟩
          · have hf : σ a = M₂.val a := by dsimp only [σ]; rw [combineMatchings_apply]; simp [h]
            exact ⟨1, by simpa using hf⟩
        · by_cases h : (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ a) a
          · have hf : σ a = M₁.val a := by dsimp only [σ]; rw [combineMatchings_apply]; simp [h]
            exact ⟨1, by simpa using hf⟩
          · have hinv : σ⁻¹ a = M₁.val a := by
              dsimp only [σ]; rw [combineMatchings_inv_apply]; simp [h]
            exact ⟨-1, by simpa using hinv⟩
  have hmin_eq : ∀ x, orbitMin σ x = compMin M₁ M₂ x := by
    intro x; unfold orbitMin compMin; congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsc_eq]
  have hside_eq : ∀ x, isEvenPos σ x = side x := by
    intro x
    let k := Nat.find (exists_nat_pow_orbitMin σ x)
    have hk : (σ ^ k) (orbitMin σ x) = x := Nat.find_spec (exists_nat_pow_orbitMin σ x)
    have hpow : ∀ n y, side ((σ ^ n) y) = if n % 2 = 0 then side y else !(side y) := by
      intro n; induction n with
      | zero => intro y; simp
      | succ n ih =>
        intro y; rw [pow_succ', Perm.mul_apply, hflip, ih]
        by_cases h : n % 2 = 0
        · simp [h, show (n + 1) % 2 ≠ 0 by omega]
        · simp [h, show (n + 1) % 2 = 0 by omega]
    have hsideU : side (orbitMin σ x) = true := by
      rw [hmin_eq]
      have hcc : compMin M₁ M₂ (compMin M₁ M₂ x) = compMin M₁ M₂ x :=
        (compMin_eq_of_mem M₁ M₂ (compMin_mem M₁ M₂ x)).symm
      dsimp only [side]; rw [hcc]; exact decide_eq_true .rfl
    have hx := hpow k (orbitMin σ x)
    rw [hk, hsideU] at hx
    unfold isEvenPos
    change decide (k % 2 = 0) = side x
    rw [hx]; by_cases h : k % 2 = 0 <;> simp [h]
  constructor
  · refine PerfectMatching.ext fun x => ?_
    rw [splitM1_apply, hside_eq]
    dsimp only [side, σ]; rw [combineMatchings_apply, combineMatchings_inv_apply]
    by_cases h : (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x <;> simp [h]
  · refine PerfectMatching.ext fun x => ?_
    rw [splitM2_apply, hside_eq]
    dsimp only [side, σ]; rw [combineMatchings_apply, combineMatchings_inv_apply]
    by_cases h : (M₁.val * M₂.val).SameCycle (compMin M₁ M₂ x) x <;> simp [h]

private theorem combine_split {m : ℕ} (σ : Perm (Fin (2 * m))) (hσ : AllEvenCycles σ) :
    combineMatchings (splitM1 σ hσ) (splitM2 σ hσ) = σ := by
  classical
  let M₁ := splitM1 σ hσ
  let M₂ := splitM2 σ hσ
  have hmul : ∀ x, (M₁.val * M₂.val) x = if isEvenPos σ x then (σ ^ 2)⁻¹ x else (σ ^ 2) x := by
    intro x
    rw [Perm.mul_apply]
    dsimp only [M₁, M₂]; rw [splitM1_apply, splitM2_apply]
    cases hx : isEvenPos σ x with
    | true =>
      have h1 : isEvenPos σ (σ⁻¹ x) = false := by
        have := isEvenPos_apply hσ (σ⁻¹ x); rw [perm_apply_inv, hx] at this
        cases h : isEvenPos σ (σ⁻¹ x) <;> simp_all
      simp only [↓reduceIte, h1, Bool.false_eq_true, sq, mul_inv_rev, Perm.mul_apply]
    | false =>
      have h1 : isEvenPos σ (σ x) = true := by rw [isEvenPos_apply hσ x, hx]; rfl
      simp [h1, sq]
  have hsc_eq : ∀ x y, σ.SameCycle x y ↔
      ((M₁.val * M₂.val).SameCycle x y ∨ (M₁.val * M₂.val).SameCycle (M₂.val x) y) := by
    intro x y
    rw [← M₁.2.involutive.eqvGen_iff_sameCycle M₂.2.involutive]
    constructor
    · rintro ⟨k, rfl⟩
      have hstep : ∀ a, Relation.EqvGen (fun u v => v = M₂.val u ∨ v = M₁.val u) a (σ a) := by
        intro a; cases ha : isEvenPos σ a with
        | true =>
          exact Relation.EqvGen.rel _ _ (Or.inr (by simp [M₁, splitM1_apply, ha]))
        | false =>
          exact Relation.EqvGen.rel _ _ (Or.inl (by simp [M₂, splitM2_apply, ha]))
      induction k using Int.induction_on with
      | zero => exact Relation.EqvGen.refl _
      | succ n ih =>
        rw [add_comm (n : ℤ) 1, zpow_add, Perm.mul_apply, zpow_one]
        exact Relation.EqvGen.trans _ _ _ ih (hstep _)
      | pred n ih =>
        rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, zpow_neg_one]
        exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ (by
          simpa [perm_apply_inv] using hstep (σ⁻¹ ((σ ^ (-(n : ℤ))) x))))
    · intro heqv
      induction heqv with
      | refl _ => exact .rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel a b hab =>
        rcases hab with rfl | rfl
        · dsimp only [M₂]; rw [splitM2_apply]
          split_ifs
          · exact ⟨-1, by simp⟩
          · exact ⟨1, by simp⟩
        · dsimp only [M₁]; rw [splitM1_apply]
          split_ifs
          · exact ⟨1, by simp⟩
          · exact ⟨-1, by simp⟩
  have hmin_eq : ∀ x, compMin M₁ M₂ x = orbitMin σ x := by
    intro x; unfold compMin orbitMin; congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsc_eq]
  have hpres : ∀ x y, (M₁.val * M₂.val).SameCycle x y → isEvenPos σ x = isEvenPos σ y := by
    intro x y ⟨k, hk⟩; subst hk
    have hstep : ∀ a, isEvenPos σ ((M₁.val * M₂.val) a) = isEvenPos σ a := by
      intro a; rw [hmul]
      cases ha : isEvenPos σ a with
      | true =>
        have h1 : isEvenPos σ (σ⁻¹ a) = false := by
          have := isEvenPos_apply hσ (σ⁻¹ a); rw [perm_apply_inv, ha] at this
          cases h : isEvenPos σ (σ⁻¹ a) <;> simp_all
        have h2 : isEvenPos σ (σ⁻¹ (σ⁻¹ a)) = true := by
          have := isEvenPos_apply hσ (σ⁻¹ (σ⁻¹ a)); rw [perm_apply_inv, h1] at this
          cases h : isEvenPos σ (σ⁻¹ (σ⁻¹ a)) <;> simp_all
        simpa [sq] using h2
      | false =>
        simp [sq, isEvenPos_apply hσ, ha]
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_add, Perm.mul_apply, zpow_one, hstep, ih]
    | pred n ih =>
      rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, zpow_neg_one]
      have := hstep ((M₁.val * M₂.val)⁻¹ (((M₁.val * M₂.val) ^ (-(n : ℤ))) x))
      rw [perm_apply_inv] at this; rw [← this, ih]
  ext x
  rw [combineMatchings_apply, hmin_eq]
  by_cases hx : isEvenPos σ x = true
  · have hsc : (M₁.val * M₂.val).SameCycle (orbitMin σ x) x := by
      have hor := (hsc_eq (orbitMin σ x) x).mp (orbitMin_sameCycle σ x).symm
      rcases hor with h | h
      · exact h
      · exfalso
        have hp := hpres _ _ h
        have hm2 : isEvenPos σ (M₂.val (orbitMin σ x)) = false := by
          have hu := isEvenPos_orbitMin σ x
          dsimp only [M₂]; rw [splitM2_apply]
          simp only [hu, ↓reduceIte]
          have := isEvenPos_apply hσ (σ⁻¹ (orbitMin σ x))
          rw [perm_apply_inv, hu] at this
          cases h' : isEvenPos σ (σ⁻¹ (orbitMin σ x)) <;> simp_all
        rw [hm2, hx] at hp; cases hp
    simp only [M₁, M₂] at hsc
    simp [hsc, splitM1_apply, hx]
  · have hsc : ¬ (M₁.val * M₂.val).SameCycle (orbitMin σ x) x := by
      intro h
      have hp := hpres _ _ h
      rw [isEvenPos_orbitMin] at hp
      exact hx hp.symm
    have hxf : isEvenPos σ x = false := Bool.eq_false_iff.mpr hx
    simp only [M₁, M₂] at hsc
    simp [hsc, splitM2_apply, hxf]

/-- For an even-cycle permutation `σ`, the product of its two Pfaffian monomials equals its signed
determinant monomial. -/
private theorem pfaffianTerm_split_mul {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : IsSkewSymm A) (σ : Perm (Fin (2 * m))) (hσ : AllEvenCycles σ) :
    pfaffianTerm A (splitM1 σ hσ) * pfaffianTerm A (splitM2 σ hσ) =
      (Perm.sign σ : ℤ) • ∏ x : Fin (2 * m), A x (σ x) := by
  let U : Finset (Fin (2 * m)) := Finset.univ.filter fun x => isEvenPos σ x = true
  let V : Finset (Fin (2 * m)) := Finset.univ.filter fun x => isEvenPos σ x = false
  have hUV_card : U.card = V.card := by
    refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [isEvenPos_apply hσ x, (Finset.mem_filter.mp hx).2]; rfl
    · intro x _ y _ h; exact σ.injective h
    · intro y hy
      have hyf : isEvenPos σ y = false := (Finset.mem_filter.mp hy).2
      have hpre : isEvenPos σ (σ⁻¹ y) = true := by
        have := isEvenPos_apply hσ (σ⁻¹ y); rw [perm_apply_inv, hyf] at this
        cases h : isEvenPos σ (σ⁻¹ y) <;> simp_all
      exact ⟨σ⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpre⟩, perm_apply_inv σ y⟩
  have hsum : U.card + V.card = 2 * m := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * m)))) (p := fun x => isEvenPos σ x = true)
    have hVeq : Finset.univ.filter (fun x => ¬ isEvenPos σ x = true) = V := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, V]
      cases isEvenPos σ x <;> simp
    rw [hVeq] at h1; simpa [U] using h1
  have hcardU : Fintype.card U = m := by rw [Fintype.card_coe]; omega
  let e : Fin m ≃ U := Fintype.equivOfCardEq (by simp [hcardU])
  let π₁Fun : Fin (2 * m) → Fin (2 * m) := fun i =>
    if i.val % 2 = 0 then (e ⟨i.val / 2, by omega⟩).val else σ (e ⟨i.val / 2, by omega⟩).val
  have hπ₁Inj : Function.Injective π₁Fun := by
    intro i j hij; dsimp only [π₁Fun] at hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · simp only [hi, hj, ↓reduceIte] at hij
      have := congrArg Fin.val (e.injective (Subtype.ext hij)); dsimp only at this; ext; omega
    · simp only [hi, hj, ↓reduceIte] at hij
      have h1 := (Finset.mem_filter.mp (e ⟨i.val / 2, by omega⟩).2).2
      have h2 := (Finset.mem_filter.mp (e ⟨j.val / 2, by omega⟩).2).2
      rw [hij, isEvenPos_apply hσ, h2] at h1; cases h1
    · simp only [hi, hj, ↓reduceIte] at hij
      have h1 := (Finset.mem_filter.mp (e ⟨i.val / 2, by omega⟩).2).2
      have h2 := (Finset.mem_filter.mp (e ⟨j.val / 2, by omega⟩).2).2
      rw [← hij, isEvenPos_apply hσ, h1] at h2; cases h2
    · simp only [hi, hj, ↓reduceIte] at hij
      have := congrArg Fin.val (e.injective (Subtype.ext (σ.injective hij)))
      dsimp only at this; ext; omega
  let π₁ : Perm (Fin (2 * m)) := Equiv.ofBijective π₁Fun (Finite.injective_iff_bijective.mp hπ₁Inj)
  let π₂ : Perm (Fin (2 * m)) := σ * π₁
  have hM1 : matchingOfPerm π₁ = splitM1 σ hσ := by
    refine PerfectMatching.ext fun x => ?_
    obtain ⟨i, rfl⟩ := π₁.surjective x
    rw [matchingOfPerm, PerfectMatching.congr_val_apply_apply, splitM1_apply]
    change π₁Fun ((stdMatching m).val i) =
      if isEvenPos σ (π₁Fun i) then σ (π₁Fun i) else σ⁻¹ (π₁Fun i)
    rw [stdMatching_apply]
    dsimp only [π₁Fun]
    by_cases hi : i.val % 2 = 0
    · have h1 : ¬ (i.val + 1) % 2 = 0 := by omega
      have hfin : (⟨(i.val + 1) / 2, by omega⟩ : Fin m) = ⟨i.val / 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hev := (Finset.mem_filter.mp (e ⟨i.val / 2, by omega⟩).2).2
      simp [hi, h1, hfin, hev]
    · have h1 : (i.val - 1) % 2 = 0 := by omega
      have hfin : (⟨(i.val - 1) / 2, by omega⟩ : Fin m) = ⟨i.val / 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hev := (Finset.mem_filter.mp (e ⟨i.val / 2, by omega⟩).2).2
      have hodd : isEvenPos σ (σ (e ⟨i.val / 2, by omega⟩).val) = false := by
        rw [isEvenPos_apply hσ, hev]; rfl
      simp [hi, h1, hfin, hodd]
  have hM2 : matchingOfPerm π₂ = splitM2 σ hσ := by
    refine PerfectMatching.ext fun x => ?_
    obtain ⟨i, rfl⟩ := π₂.surjective x
    rw [matchingOfPerm, PerfectMatching.congr_val_apply_apply, splitM2_apply]
    change σ (π₁Fun ((stdMatching m).val i)) =
      if isEvenPos σ (σ (π₁Fun i)) then σ⁻¹ (σ (π₁Fun i)) else σ (σ (π₁Fun i))
    rw [stdMatching_apply]
    dsimp only [π₁Fun]
    by_cases hi : i.val % 2 = 0
    · have h1 : ¬ (i.val + 1) % 2 = 0 := by omega
      have hfin : (⟨(i.val + 1) / 2, by omega⟩ : Fin m) = ⟨i.val / 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hev := (Finset.mem_filter.mp (e ⟨i.val / 2, by omega⟩).2).2
      have hodd : isEvenPos σ (σ (e ⟨i.val / 2, by omega⟩).val) = false := by
        rw [isEvenPos_apply hσ, hev]; rfl
      simp [hi, h1, hfin, hodd]
    · have h1 : (i.val - 1) % 2 = 0 := by omega
      have hfin : (⟨(i.val - 1) / 2, by omega⟩ : Fin m) = ⟨i.val / 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hev := (Finset.mem_filter.mp (e ⟨i.val / 2, by omega⟩).2).2
      have h2ev : isEvenPos σ (σ (σ (e ⟨i.val / 2, by omega⟩).val)) = true := by
        rw [isEvenPos_apply hσ, isEvenPos_apply hσ, hev]; rfl
      simp [hi, h1, hfin, h2ev]
  rw [pfaffianTerm_eq_dirTerm hA hM1, pfaffianTerm_eq_dirTerm hA hM2]
  unfold dirTerm
  rw [smul_mul_smul_comm]
  have hsign : (Perm.sign π₁ : ℤ) * (Perm.sign π₂ : ℤ) = (Perm.sign σ : ℤ) := by
    dsimp only [π₂]
    rw [map_mul, Units.val_mul]
    rcases Int.units_eq_one_or (Perm.sign π₁) with h | h <;> simp [h, mul_comm]
  rw [hsign]
  congr 1
  have hp1 : (∏ r : Fin m, A (π₁ ⟨2 * r.val, by omega⟩) (π₁ ⟨2 * r.val + 1, by omega⟩)) =
      ∏ x ∈ U, A x (σ x) := by
    refine Finset.prod_bij (fun r _ => (e r).val) (fun r _ => (e r).2)
      (fun r₁ _ r₂ _ h => e.injective (Subtype.ext h))
      (fun x hx => ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩) (fun r _ => ?_)
    have hfr0 : (⟨(2 * r.val) / 2, by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
    have hfr1 : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
    have hodd : ¬ (2 * r.val + 1) % 2 = 0 := by omega
    have hev : (2 * r.val) % 2 = 0 := by omega
    change A (π₁Fun ⟨2 * r.val, by omega⟩) (π₁Fun ⟨2 * r.val + 1, by omega⟩) = _
    simp only [π₁Fun, hev, hodd, ↓reduceIte, hfr0, hfr1]
  have hp2 : (∏ r : Fin m, A (π₂ ⟨2 * r.val, by omega⟩) (π₂ ⟨2 * r.val + 1, by omega⟩)) =
      ∏ y ∈ V, A y (σ y) := by
    refine Finset.prod_bij (fun r _ => σ (e r).val) ?_ ?_ ?_ ?_
    · intro r _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [isEvenPos_apply hσ, (Finset.mem_filter.mp (e r).2).2]; rfl
    · intro r₁ _ r₂ _ h; exact e.injective (Subtype.ext (σ.injective h))
    · intro y hy
      have hyf : isEvenPos σ y = false := (Finset.mem_filter.mp hy).2
      have hpre : isEvenPos σ (σ⁻¹ y) = true := by
        have := isEvenPos_apply hσ (σ⁻¹ y); rw [perm_apply_inv, hyf] at this
        cases h : isEvenPos σ (σ⁻¹ y) <;> simp_all
      exact ⟨e.symm ⟨σ⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpre⟩⟩, Finset.mem_univ _,
        by simp⟩
    · intro r _
      have hfr0 : (⟨(2 * r.val) / 2, by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
      have hfr1 : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
      have hodd : ¬ (2 * r.val + 1) % 2 = 0 := by omega
      have hev : (2 * r.val) % 2 = 0 := by omega
      change A (σ (π₁Fun ⟨2 * r.val, by omega⟩)) (σ (π₁Fun ⟨2 * r.val + 1, by omega⟩)) = _
      simp only [π₁Fun, hev, hodd, ↓reduceIte, hfr0, hfr1]
  rw [hp1, hp2]
  have hdisj : Disjoint U V :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 => by rw [h1] at h2; cases h2
  have hunion : U ∪ V = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, U,
      V]
    cases isEvenPos σ x <;> simp
  rw [← Finset.prod_union hdisj, hunion]

/-- **Cayley's Theorem**: for any `2m × 2m` skew-symmetric matrix `A` over a commutative ring `R`,
`(pfaffian A) ^ 2 = A.det`. -/
theorem pfaffian_sq_eq_det {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hA : IsSkewSymm A) : (pfaffian A) ^ 2 = A.det := by
  have hdet : A.det = ∑ σ : Perm (Fin (2 * m)),
      (Perm.sign σ : ℤ) • ∏ i : Fin (2 * m), A i (σ i) := by
    rw [Matrix.det_apply]
    have hcomp := Equiv.sum_comp (Equiv.inv (Perm (Fin (2 * m))))
      (fun σ : Perm (Fin (2 * m)) => Perm.sign σ • ∏ i : Fin (2 * m), A (σ i) i)
    rw [← hcomp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.inv_apply, map_inv, Units.smul_def]
    congr 1
    · rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    · exact (Equiv.prod_comp σ (fun i => A (σ⁻¹ i) i)).symm.trans
        (Finset.prod_congr rfl fun i _ => by simp)
  rw [hdet, ← Finset.sum_filter_add_sum_filter_not Finset.univ (@AllEvenCycles m),
    sum_not_allEvenCycles_eq_zero hA, add_zero]
  rw [sq, pfaffian, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => combineMatchings p.1 p.2) ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, combineMatchings_allEvenCycles p.1 p.2⟩
  · intro p₁ _ p₂ _ heq
    have h1 := split_combine p₁.1 p₁.2; have h2 := split_combine p₂.1 p₂.2
    exact Prod.ext (by rw [← h1.1, ← h2.1]; congr 1) (by rw [← h1.2, ← h2.2]; congr 1)
  · intro σ hσ
    have hev : AllEvenCycles σ := (Finset.mem_filter.mp hσ).2
    exact ⟨(splitM1 σ hev, splitM2 σ hev), Finset.mem_univ _, combine_split σ hev⟩
  · intro p _
    have hsc := split_combine p.1 p.2
    have hpm := pfaffianTerm_split_mul hA (combineMatchings p.1 p.2)
      (combineMatchings_allEvenCycles p.1 p.2)
    rwa [hsc.1, hsc.2] at hpm

end Cayley

end Papers.arxiv_2512_09374
