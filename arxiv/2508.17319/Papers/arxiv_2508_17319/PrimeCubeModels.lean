module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Kurdachenko, O. O. Pypka, M. M.
   Semko, "Leibniz rings: some basic and structural results", arXiv:2508.17319,
   https://arxiv.org/abs/2508.17319v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17319.Basic
public import Papers.arxiv_2508_17319.IdealsAndSeries
public import Papers.arxiv_2508_17319.TorsionIdeals
public import Papers.arxiv_2508_17319.CyclicAndPrimeSq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup

/-!
# Concrete Models of Leibniz Rings on `ZMod (p ^ 2) × ZMod p`

This module defines the five concrete families of non-Lie left Leibniz rings on
`ZMod (p ^ 2) × ZMod p` from Section 4 of Kurdachenko, Pypka, and Semko (`arXiv:2508.17319v1`),
computes their kernels, derived ideals, and centers, and proves the non-isomorphism results
separating the families, under standard Lean axioms.

## Main declarations

- `zmodSqToZMod`: canonical ring reduction `ZMod (p ^ 2) →+* ZMod p` plus modular arithmetic
  lemmas.
- `L₄`, `L₄.instLeftLeibnizRing`, `L₄.isSymmetricLeibniz`, `L₄.not_lie`, `L₄.leibnizKernel_eq`,
  `L₄.derivedIdeal_eq`, `L₄.leftCenter_eq`, `L₄.rightCenter_eq`, `L₄.center_eq`,
  `L₄.pa_mem_center_and_ne_zero`: symmetric order-`p` kernel model `[a, a] = b`.
- `L₅`, `L₅.instLeftLeibnizRing`, `L₅.not_isSymmetricLeibniz`, `L₅.not_lie`,
  `L₅.leibnizKernel_eq`, `L₅.derivedIdeal_eq`, `L₅.leftCenter_eq`, `L₅.rightCenter_eq`,
  `L₅.center_eq`, `L₅.center_and_rightCenter_witnesses`: non-symmetric order-`p` kernel model
  `[c, c] = [c, d] = d`.
- `LpK`, `LpK.instLeftLeibnizRing`, `LpK.not_lie`, `LpK.leibnizKernel_eq_pa`,
  `LpK.nsmulSubgroup_eq_pa`, `LpK_zero_not_equiv_L₄_and_L₅`, `LpK_one_not_equiv_L₄_and_L₅`:
  omitted `|K| = p`, `K = pL = ⟨pa⟩` family and non-isomorphism witnesses against `L₄` and `L₅`.
- `Lnilp`, `Lnilp.instLeftLeibnizRing`, `Lnilp.leibnizKernel_eq`, `Lnilp.not_nilpotent_two`,
  `Lnilp.bracket_four_eq_zero`, `Lnilp.not_equiv_L₆`: omitted `|K| = p^2`, `β = 0` nilpotent
  class-3 family `[a, a] = b`, `[a, b] = α (pa)`.
- `L₆`, `L₆.instLeftLeibnizRing`, `L₆.leibnizKernel_eq`, `L₆.not_equiv_iff`,
  `L₆_three_two_not_equiv_L₆_three_one`: parameterized `|K| = p^2` family `[a₁, a₁] = p a₁`,
  `[a₁, a₂] = k a₂` (`1 ≤ k < p`) and eigenvalue isomorphism invariant.

## Source correspondence

- `LRings.tex` lines 517-580: `L₄`, `L₅`, and the omitted `K = ⟨pa⟩` family `LpK`.
- `LRings.tex` lines 608-621: omitted `β = 0` family `Lnilp` and parameterized `L₆ p k`.

## Formalization Notes

- Lines 536 and 551 understate the centers of `L₄` and `L₅`: `⟨p, 0⟩` belongs to `center (L₄ p)`
  and `center (L₅ p)` (and `⟨1, -1⟩` belongs to `rightCenter (L₅ p)`).
- Lines 523-530 omit `K = ⟨pa⟩ = pL`, realized by `LpK`.
- Lines 608-621 omit `β = 0`, realized by `Lnilp`, and identify `L₆ p k` for distinct
  `k ∈ (ZMod p)ˣ`, refuted by `L₆_three_two_not_equiv_L₆_three_one`.
-/

public section

namespace Papers.arxiv_2508_17319

/-! ### Modular arithmetic helpers on `ZMod (p ^ 2)` and `ZMod p` -/

section ModHelpers

/-- Canonical ring homomorphism `ZMod (p ^ 2) →+* ZMod p` reducing modulo `p`. -/
abbrev zmodSqToZMod (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)

/-- In `ZMod (p ^ 2)`, `p * p = 0`. -/
theorem p_mul_p_eq_zero (p : ℕ) : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
  have h : ((p * p : ℕ) : ZMod (p ^ 2)) = 0 := by rw [← sq]; exact ZMod.natCast_self (p ^ 2)
  simpa only [Nat.cast_mul] using h

/-- Reducing a multiple of `p` in `ZMod (p ^ 2)` modulo `p` yields `0`. -/
theorem zmodSqToZMod_mul_p (p : ℕ) (x : ZMod (p ^ 2)) :
    zmodSqToZMod p ((p : ZMod (p ^ 2)) * x) = 0 := by
  rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

/-- Multiplying by `p` in `ZMod (p ^ 2)` depends only on the residue class modulo `p`. -/
theorem p_mul_val_zmodSqToZMod (p : ℕ) (x : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * ((zmodSqToZMod p x).val : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * x := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have _ : NeZero p := ⟨hp0⟩
    have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp0⟩
    have hcast : zmodSqToZMod p x = (x.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact map_natCast (zmodSqToZMod p) x.val
    rw [hcast, ZMod.val_natCast]
    have hdiv : x.val % p + p * (x.val / p) = x.val := Nat.mod_add_div x.val p
    calc
      (p : ZMod (p ^ 2)) * ((x.val % p : ℕ) : ZMod (p ^ 2))
          = (p : ZMod (p ^ 2)) * ((x.val % p : ℕ) : ZMod (p ^ 2)) +
              ((p * p : ℕ) : ZMod (p ^ 2)) * ((x.val / p : ℕ) : ZMod (p ^ 2)) := by
            rw [Nat.cast_mul, p_mul_p_eq_zero, zero_mul, add_zero]
      _ = (p : ZMod (p ^ 2)) * ((x.val % p + p * (x.val / p) : ℕ) : ZMod (p ^ 2)) := by
            push_cast; ring
      _ = (p : ZMod (p ^ 2)) * x := by rw [hdiv, ZMod.natCast_zmod_val]

/-- The map `a ↦ p * a.val` from `ZMod p` to `ZMod (p ^ 2)` is additive. -/
theorem p_mul_zmod_val_add (p : ℕ) (a b : ZMod p) :
    (p : ZMod (p ^ 2)) * ((a + b).val : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * (a.val : ZMod (p ^ 2)) +
        (p : ZMod (p ^ 2)) * (b.val : ZMod (p ^ 2)) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have _ : NeZero p := ⟨hp0⟩
    rw [ZMod.val_add]
    have hdiv : (a.val + b.val) % p + p * ((a.val + b.val) / p) = a.val + b.val :=
      Nat.mod_add_div (a.val + b.val) p
    calc
      (p : ZMod (p ^ 2)) * (((a.val + b.val) % p : ℕ) : ZMod (p ^ 2))
          = (p : ZMod (p ^ 2)) * (((a.val + b.val) % p : ℕ) : ZMod (p ^ 2)) +
              ((p * p : ℕ) : ZMod (p ^ 2)) * (((a.val + b.val) / p : ℕ) : ZMod (p ^ 2)) := by
            rw [Nat.cast_mul, p_mul_p_eq_zero, zero_mul, add_zero]
      _ = (p : ZMod (p ^ 2)) * (((a.val + b.val) % p + p * ((a.val + b.val) / p) : ℕ) :
            ZMod (p ^ 2)) := by push_cast; ring
      _ = (p : ZMod (p ^ 2)) * (a.val : ZMod (p ^ 2)) +
            (p : ZMod (p ^ 2)) * (b.val : ZMod (p ^ 2)) := by
            rw [hdiv]; push_cast; ring

/-- The map `a ↦ p * a.val` is compatible with multiplication in `ZMod p`. -/
theorem p_mul_zmod_val_mul (p : ℕ) (a b : ZMod p) :
    (p : ZMod (p ^ 2)) * ((a * b).val : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * (a.val : ZMod (p ^ 2)) * (b.val : ZMod (p ^ 2)) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have _ : NeZero p := ⟨hp0⟩
    rw [ZMod.val_mul]
    have hdiv : (a.val * b.val) % p + p * ((a.val * b.val) / p) = a.val * b.val :=
      Nat.mod_add_div (a.val * b.val) p
    calc
      (p : ZMod (p ^ 2)) * (((a.val * b.val) % p : ℕ) : ZMod (p ^ 2))
          = (p : ZMod (p ^ 2)) * (((a.val * b.val) % p : ℕ) : ZMod (p ^ 2)) +
              ((p * p : ℕ) : ZMod (p ^ 2)) * (((a.val * b.val) / p : ℕ) : ZMod (p ^ 2)) := by
            rw [Nat.cast_mul, p_mul_p_eq_zero, zero_mul, add_zero]
      _ = (p : ZMod (p ^ 2)) * (((a.val * b.val) % p + p * ((a.val * b.val) / p) : ℕ) :
            ZMod (p ^ 2)) := by push_cast; ring
      _ = (p : ZMod (p ^ 2)) * (a.val : ZMod (p ^ 2)) * (b.val : ZMod (p ^ 2)) := by
            rw [hdiv]; push_cast; ring

/-- For prime `p`, `p * a.val = 0` in `ZMod (p ^ 2)` iff `a = 0` in `ZMod p`. -/
theorem p_mul_val_eq_zero_iff {p : ℕ} (hp : p.Prime) (a : ZMod p) :
    (p : ZMod (p ^ 2)) * (a.val : ZMod (p ^ 2)) = 0 ↔ a = 0 := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro h
    have hnat : ((p * a.val : ℕ) : ZMod (p ^ 2)) = 0 := by simpa [Nat.cast_mul] using h
    have hdvd : p ^ 2 ∣ p * a.val := (ZMod.natCast_eq_zero_iff _ _).mp hnat
    rw [sq] at hdvd
    exact (ZMod.val_eq_zero a).mp
      (Nat.eq_zero_of_dvd_of_lt ((Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd) a.val_lt)
  · rintro rfl; simp

/-- For prime `p`, `x : ZMod (p ^ 2)` reduces to `0` modulo `p` iff `x = p * u.val`. -/
theorem zmodSqToZMod_eq_zero_iff_exists {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 2)) :
    zmodSqToZMod p x = 0 ↔ ∃ u : ZMod p, x = (p : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2)) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  constructor
  · intro hx
    have hcast : (x.val : ZMod p) = 0 := by
      rw [← map_natCast (zmodSqToZMod p) x.val, ZMod.natCast_zmod_val, hx]
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hcast
    have hq_lt : q < p := by
      have hlt : x.val < p ^ 2 := x.val_lt
      rw [hq, sq] at hlt
      exact (Nat.mul_lt_mul_left hp.pos).mp hlt
    refine ⟨(q : ZMod p), ?_⟩
    rw [ZMod.val_natCast_of_lt hq_lt]
    conv_lhs => rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]
  · rintro ⟨u, rfl⟩
    exact zmodSqToZMod_mul_p p _

/-- For prime `p`, `p ≠ 0` in `ZMod (p ^ 2)`. -/
theorem p_ne_zero_zmod_sq {p : ℕ} (hp : p.Prime) : (p : ZMod (p ^ 2)) ≠ 0 := by
  have h1 : (1 : ZMod p) ≠ 0 := fun h ↦ hp.ne_one (ZMod.one_eq_zero_iff.mp h)
  intro hp0
  exact h1 ((p_mul_val_eq_zero_iff hp 1).mp (by rw [hp0, zero_mul]))

private lemma zmodSqToZMod_intCast (p : ℕ) (z : ℤ) :
    zmodSqToZMod p (z : ZMod (p ^ 2)) = (z : ZMod p) :=
  map_intCast (zmodSqToZMod p) z

private lemma p_mul_intCast_eq_val (p : ℕ) (z : ℤ) :
    (z : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
      (((z : ZMod p).val : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  rw [mul_comm (z : ZMod (p ^ 2)), mul_comm (((z : ZMod p).val : ℕ) : ZMod (p ^ 2)),
    ← zmodSqToZMod_intCast p z, p_mul_val_zmodSqToZMod]

end ModHelpers

/-! ### Model 1: `L₄ p` -/

/-- Symmetric non-Lie Leibniz ring `L₄ p` on `ZMod (p ^ 2) × ZMod p` with `[a, a] = b` and
`[a, b] = [b, a] = [b, b] = 0`. -/
@[ext]
structure L₄ (p : ℕ) where
  /-- Cyclic order-`p^2` coordinate (`a`-component). -/
  fst : ZMod (p ^ 2)
  /-- Cyclic order-`p` coordinate (`b`-component). -/
  snd : ZMod p

namespace L₄

variable {p : ℕ}

@[simp] theorem mk_fst_snd (x : L₄ p) : mk x.fst x.snd = x := rfl
instance instZero : Zero (L₄ p) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (L₄ p) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (L₄ p) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (L₄ p) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
@[simp] theorem fst_zero : (0 : L₄ p).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : L₄ p).snd = 0 := rfl
@[simp] theorem fst_add (x y : L₄ p) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : L₄ p) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : L₄ p) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : L₄ p) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_sub (x y : L₄ p) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem snd_sub (x y : L₄ p) : (x - y).snd = x.snd - y.snd := rfl

/-- Additive commutative group structure on `L₄ p`. -/
instance instAddCommGroup : AddCommGroup (L₄ p) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Additive equivalence between `L₄ p` and `ZMod (p ^ 2) × ZMod p`. -/
def addEquiv : L₄ p ≃+ ZMod (p ^ 2) × ZMod p where
  toFun x := (x.fst, x.snd)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem addEquiv_apply (x : L₄ p) : addEquiv x = (x.fst, x.snd) := by rfl
@[simp] theorem addEquiv_symm_apply (v : ZMod (p ^ 2) × ZMod p) :
    addEquiv.symm v = ⟨v.1, v.2⟩ := by rfl

@[simp] theorem fst_nsmul (n : ℕ) (x : L₄ p) : (n • x).fst = n • x.fst :=
  congrArg Prod.fst (map_nsmul (addEquiv : L₄ p ≃+ _).toAddMonoidHom n x)
@[simp] theorem snd_nsmul (n : ℕ) (x : L₄ p) : (n • x).snd = n • x.snd :=
  congrArg Prod.snd (map_nsmul (addEquiv : L₄ p ≃+ _).toAddMonoidHom n x)
@[simp] theorem fst_zsmul (z : ℤ) (x : L₄ p) : (z • x).fst = z • x.fst :=
  congrArg Prod.fst (map_zsmul (addEquiv : L₄ p ≃+ _).toAddMonoidHom z x)
@[simp] theorem snd_zsmul (z : ℤ) (x : L₄ p) : (z • x).snd = z • x.snd :=
  congrArg Prod.snd (map_zsmul (addEquiv : L₄ p ≃+ _).toAddMonoidHom z x)

/-- Bracket on `L₄ p`: `⁅x, y⁆ = ⟨0, zmodSqToZMod p x.fst * zmodSqToZMod p y.fst⟩`. -/
instance instBracket : Bracket (L₄ p) (L₄ p) :=
  ⟨fun x y ↦ ⟨0, zmodSqToZMod p x.fst * zmodSqToZMod p y.fst⟩⟩

@[simp] theorem fst_bracket (x y : L₄ p) : ⁅x, y⁆.fst = 0 := rfl
@[simp] theorem snd_bracket (x y : L₄ p) :
    ⁅x, y⁆.snd = zmodSqToZMod p x.fst * zmodSqToZMod p y.fst := rfl

/-- Left Leibniz ring instance on `L₄ p`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (L₄ p) where
  add_lie x y z := by ext <;> simp [map_add, add_mul]
  lie_add x y z := by ext <;> simp [map_add, mul_add]
  leibniz_lie x y z := by ext <;> simp [map_zero]

/-- `L₄ p` is a symmetric Leibniz ring. -/
theorem isSymmetricLeibniz : IsSymmetricLeibniz (L₄ p) := by
  rw [isSymmetricLeibniz_iff]
  intro x y z
  ext <;> simp [map_zero]

/-- For prime `p`, `L₄ p` is not a Lie ring. -/
theorem not_lie (hp : p.Prime) : ∃ x : L₄ p, ⁅x, x⁆ ≠ 0 := by
  refine ⟨⟨1, 0⟩, fun h ↦ ?_⟩
  have h1 : (1 : ZMod p) = 0 := by simpa [map_one] using congrArg snd h
  exact hp.ne_one (ZMod.one_eq_zero_iff.mp h1)

/-- The Leibniz kernel of `L₄ p` is `⟨0, 1⟩`. -/
theorem leibnizKernel_eq (hp : p.Prime) :
    leibnizKernel (L₄ p) = AddSubgroup.zmultiples ⟨0, 1⟩ := by
  let _ := hp
  refine le_antisymm ?_ ?_
  · refine (leibnizKernel_le_derivedIdeal (L₄ p)).trans ?_
    rw [derivedIdeal_def, subgroupBracket_le_iff]
    intro x _ y _
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (zmodSqToZMod p x.fst * zmodSqToZMod p y.fst)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    ext
    · simp
    · rw [snd_zsmul, snd_bracket, zsmul_eq_mul, mul_one, hk]
  · rw [AddSubgroup.zmultiples_le]
    have hgen : (⟨0, 1⟩ : L₄ p) = ⁅(⟨1, 0⟩ : L₄ p), (⟨1, 0⟩ : L₄ p)⁆ := by
      ext <;> simp [map_one]
    rw [hgen]
    exact lie_self_mem_leibnizKernel (⟨1, 0⟩ : L₄ p)

/-- The derived ideal of `L₄ p` is `⟨0, 1⟩`. -/
theorem derivedIdeal_eq (hp : p.Prime) :
    derivedIdeal (L₄ p) = AddSubgroup.zmultiples ⟨0, 1⟩ := by
  refine le_antisymm ?_ ?_
  · rw [derivedIdeal_def, subgroupBracket_le_iff]
    intro x _ y _
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (zmodSqToZMod p x.fst * zmodSqToZMod p y.fst)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    ext
    · simp
    · rw [snd_zsmul, snd_bracket, zsmul_eq_mul, mul_one, hk]
  · rw [← leibnizKernel_eq hp]
    exact leibnizKernel_le_derivedIdeal (L₄ p)

private lemma mem_closure_pa_b_iff (hp : p.Prime) (x : L₄ p) :
    x ∈ AddSubgroup.closure ({(⟨p, 0⟩ : L₄ p), ⟨0, 1⟩} : Set (L₄ p)) ↔
      zmodSqToZMod p x.fst = 0 := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with rfl | rfl
      · exact (map_natCast (zmodSqToZMod p) p).trans (ZMod.natCast_self p)
      · exact map_zero (zmodSqToZMod p)
    | zero => exact map_zero (zmodSqToZMod p)
    | add _ _ _ _ h1 h2 => rw [fst_add, map_add, h1, h2, add_zero]
    | neg _ _ h1 => rw [fst_neg, map_neg, h1, neg_zero]
  · intro hx
    obtain ⟨u, hu⟩ := (zmodSqToZMod_eq_zero_iff_exists hp x.fst).mp hx
    have hsplit : x = u.val • (⟨p, 0⟩ : L₄ p) + x.snd.val • (⟨0, 1⟩ : L₄ p) := by
      ext
      · simp [hu, nsmul_eq_mul, mul_comm]
      · simp [nsmul_eq_mul]
    rw [hsplit]
    exact AddSubgroup.add_mem _
      (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) u.val)
      (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) x.snd.val)

/-- `⟨p, 0⟩` is a nonzero element of `center (L₄ p)` outside `⟨⟨0, 1⟩⟩` (repairing line 536). -/
theorem pa_mem_center_and_ne_zero (hp : p.Prime) :
    (⟨p, 0⟩ : L₄ p) ∈ center (L₄ p) ∧ (⟨p, 0⟩ : L₄ p) ≠ 0 ∧
      (⟨p, 0⟩ : L₄ p) ∉ AddSubgroup.zmultiples (⟨0, 1⟩ : L₄ p) := by
  have hp0 : zmodSqToZMod p (p : ZMod (p ^ 2)) = 0 :=
    (map_natCast (zmodSqToZMod p) p).trans (ZMod.natCast_self p)
  refine ⟨?_, fun h ↦ p_ne_zero_zmod_sq hp (congrArg fst h), ?_⟩
  · rw [mem_center_iff]
    intro y
    refine ⟨L₄.ext rfl (by simp only [snd_bracket, snd_zero, hp0, zero_mul]),
      L₄.ext rfl (by simp only [snd_bracket, snd_zero, hp0, mul_zero])⟩
  · rintro ⟨k, hk⟩
    exact p_ne_zero_zmod_sq hp (by simpa using (congrArg fst hk).symm)

/-- The left center of `L₄ p` is `AddSubgroup.closure {⟨p, 0⟩, ⟨0, 1⟩}` (order `p^2`). -/
theorem leftCenter_eq (hp : p.Prime) :
    leftCenter (L₄ p) = AddSubgroup.closure {⟨p, 0⟩, ⟨0, 1⟩} := by
  ext x
  rw [mem_leftCenter_iff, mem_closure_pa_b_iff hp]
  exact ⟨fun hx ↦ by simpa [snd_bracket, map_one] using congrArg snd (hx ⟨1, 0⟩),
    fun hx y ↦ L₄.ext rfl (by simp only [snd_bracket, snd_zero, hx, zero_mul])⟩

/-- The right center of `L₄ p` is `AddSubgroup.closure {⟨p, 0⟩, ⟨0, 1⟩}` (order `p^2`). -/
theorem rightCenter_eq (hp : p.Prime) :
    rightCenter (L₄ p) = AddSubgroup.closure {⟨p, 0⟩, ⟨0, 1⟩} := by
  ext x
  rw [mem_rightCenter_iff, mem_closure_pa_b_iff hp]
  exact ⟨fun hx ↦ by simpa [snd_bracket, map_one] using congrArg snd (hx ⟨1, 0⟩),
    fun hx y ↦ L₄.ext rfl (by simp only [snd_bracket, snd_zero, hx, mul_zero])⟩

/-- The two-sided center of `L₄ p` is `AddSubgroup.closure {⟨p, 0⟩, ⟨0, 1⟩}` (order `p^2`). -/
theorem center_eq (hp : p.Prime) :
    center (L₄ p) = AddSubgroup.closure {⟨p, 0⟩, ⟨0, 1⟩} := by
  rw [center_eq_leftCenter_inf_rightCenter, leftCenter_eq hp, rightCenter_eq hp, inf_idem]

end L₄

/-! ### Model 2: `L₅ p` -/

/-- Non-symmetric left Leibniz ring `L₅ p` on `ZMod (p ^ 2) × ZMod p` with `[c, c] = [c, d] = d`
and `[d, c] = [d, d] = 0`. -/
@[ext]
structure L₅ (p : ℕ) where
  /-- Cyclic order-`p^2` coordinate (`c`-component). -/
  fst : ZMod (p ^ 2)
  /-- Cyclic order-`p` coordinate (`d`-component). -/
  snd : ZMod p

namespace L₅

variable {p : ℕ}

@[simp] theorem mk_fst_snd (x : L₅ p) : mk x.fst x.snd = x := rfl
instance instZero : Zero (L₅ p) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (L₅ p) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (L₅ p) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (L₅ p) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
@[simp] theorem fst_zero : (0 : L₅ p).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : L₅ p).snd = 0 := rfl
@[simp] theorem fst_add (x y : L₅ p) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : L₅ p) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : L₅ p) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : L₅ p) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_sub (x y : L₅ p) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem snd_sub (x y : L₅ p) : (x - y).snd = x.snd - y.snd := rfl

/-- Additive commutative group structure on `L₅ p`. -/
instance instAddCommGroup : AddCommGroup (L₅ p) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Additive equivalence between `L₅ p` and `ZMod (p ^ 2) × ZMod p`. -/
def addEquiv : L₅ p ≃+ ZMod (p ^ 2) × ZMod p where
  toFun x := (x.fst, x.snd)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem addEquiv_apply (x : L₅ p) : addEquiv x = (x.fst, x.snd) := by rfl
@[simp] theorem addEquiv_symm_apply (v : ZMod (p ^ 2) × ZMod p) :
    addEquiv.symm v = ⟨v.1, v.2⟩ := by rfl

@[simp] theorem fst_nsmul (n : ℕ) (x : L₅ p) : (n • x).fst = n • x.fst :=
  congrArg Prod.fst (map_nsmul (addEquiv : L₅ p ≃+ _).toAddMonoidHom n x)
@[simp] theorem snd_nsmul (n : ℕ) (x : L₅ p) : (n • x).snd = n • x.snd :=
  congrArg Prod.snd (map_nsmul (addEquiv : L₅ p ≃+ _).toAddMonoidHom n x)
@[simp] theorem fst_zsmul (z : ℤ) (x : L₅ p) : (z • x).fst = z • x.fst :=
  congrArg Prod.fst (map_zsmul (addEquiv : L₅ p ≃+ _).toAddMonoidHom z x)
@[simp] theorem snd_zsmul (z : ℤ) (x : L₅ p) : (z • x).snd = z • x.snd :=
  congrArg Prod.snd (map_zsmul (addEquiv : L₅ p ≃+ _).toAddMonoidHom z x)

/-- Bracket on `L₅ p`: `⁅x, y⁆ = ⟨0, zmodSqToZMod p x.fst * (zmodSqToZMod p y.fst + y.snd)⟩`. -/
instance instBracket : Bracket (L₅ p) (L₅ p) :=
  ⟨fun x y ↦ ⟨0, zmodSqToZMod p x.fst * (zmodSqToZMod p y.fst + y.snd)⟩⟩

@[simp] theorem fst_bracket (x y : L₅ p) : ⁅x, y⁆.fst = 0 := rfl
@[simp] theorem snd_bracket (x y : L₅ p) :
    ⁅x, y⁆.snd = zmodSqToZMod p x.fst * (zmodSqToZMod p y.fst + y.snd) := rfl

/-- Left Leibniz ring instance on `L₅ p`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (L₅ p) where
  add_lie x y z := by ext <;> simp [map_add, add_mul]
  lie_add x y z := by ext <;> simp [map_add]; ring
  leibniz_lie x y z := by ext <;> simp [map_zero]; ring

/-- For prime `p`, `L₅ p` is not a Lie ring. -/
theorem not_lie (hp : p.Prime) : ∃ x : L₅ p, ⁅x, x⁆ ≠ 0 := by
  refine ⟨⟨1, 0⟩, fun h ↦ ?_⟩
  have h1 : (1 : ZMod p) = 0 := by simpa [map_one] using congrArg snd h
  exact hp.ne_one (ZMod.one_eq_zero_iff.mp h1)

/-- For prime `p`, `L₅ p` is not a symmetric Leibniz ring. -/
theorem not_isSymmetricLeibniz (hp : p.Prime) : ¬ IsSymmetricLeibniz (L₅ p) := by
  rw [isSymmetricLeibniz_iff]
  intro hsym
  have h := hsym ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩
  have h1 : (1 : ZMod p) = 0 := by simpa [map_one, map_zero] using congrArg snd h
  exact hp.ne_one (ZMod.one_eq_zero_iff.mp h1)

/-- The Leibniz kernel of `L₅ p` is `⟨0, 1⟩`. -/
theorem leibnizKernel_eq (hp : p.Prime) :
    leibnizKernel (L₅ p) = AddSubgroup.zmultiples ⟨0, 1⟩ := by
  let _ := hp
  refine le_antisymm ?_ ?_
  · refine (leibnizKernel_le_derivedIdeal (L₅ p)).trans ?_
    rw [derivedIdeal_def, subgroupBracket_le_iff]
    intro x _ y _
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective
      (zmodSqToZMod p x.fst * (zmodSqToZMod p y.fst + y.snd))
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    ext
    · simp
    · rw [snd_zsmul, snd_bracket, zsmul_eq_mul, mul_one, hk]
  · rw [AddSubgroup.zmultiples_le]
    have hgen : (⟨0, 1⟩ : L₅ p) = ⁅(⟨1, 0⟩ : L₅ p), (⟨1, 0⟩ : L₅ p)⁆ := by
      ext <;> simp [map_one]
    rw [hgen]
    exact lie_self_mem_leibnizKernel (⟨1, 0⟩ : L₅ p)

/-- The derived ideal of `L₅ p` is `⟨0, 1⟩`. -/
theorem derivedIdeal_eq (hp : p.Prime) :
    derivedIdeal (L₅ p) = AddSubgroup.zmultiples ⟨0, 1⟩ := by
  refine le_antisymm ?_ ?_
  · rw [derivedIdeal_def, subgroupBracket_le_iff]
    intro x _ y _
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective
      (zmodSqToZMod p x.fst * (zmodSqToZMod p y.fst + y.snd))
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    ext
    · simp
    · rw [snd_zsmul, snd_bracket, zsmul_eq_mul, mul_one, hk]
  · rw [← leibnizKernel_eq hp]
    exact leibnizKernel_le_derivedIdeal (L₅ p)

private lemma mem_closure_pa_b_iff (hp : p.Prime) (x : L₅ p) :
    x ∈ AddSubgroup.closure ({(⟨p, 0⟩ : L₅ p), ⟨0, 1⟩} : Set (L₅ p)) ↔
      zmodSqToZMod p x.fst = 0 := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with rfl | rfl
      · exact (map_natCast (zmodSqToZMod p) p).trans (ZMod.natCast_self p)
      · exact map_zero (zmodSqToZMod p)
    | zero => exact map_zero (zmodSqToZMod p)
    | add _ _ _ _ h1 h2 => rw [fst_add, map_add, h1, h2, add_zero]
    | neg _ _ h1 => rw [fst_neg, map_neg, h1, neg_zero]
  · intro hx
    obtain ⟨u, hu⟩ := (zmodSqToZMod_eq_zero_iff_exists hp x.fst).mp hx
    have hsplit : x = u.val • (⟨p, 0⟩ : L₅ p) + x.snd.val • (⟨0, 1⟩ : L₅ p) := by
      ext
      · simp [hu, nsmul_eq_mul, mul_comm]
      · simp [nsmul_eq_mul]
    rw [hsplit]
    exact AddSubgroup.add_mem _
      (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) u.val)
      (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) x.snd.val)

/-- The left center of `L₅ p` is `AddSubgroup.closure {⟨p, 0⟩, ⟨0, 1⟩}` (order `p^2`,
repairing line 551). -/
theorem leftCenter_eq (hp : p.Prime) :
    leftCenter (L₅ p) = AddSubgroup.closure {⟨p, 0⟩, ⟨0, 1⟩} := by
  ext x
  rw [mem_leftCenter_iff, mem_closure_pa_b_iff hp]
  exact ⟨fun hx ↦ by simpa [snd_bracket, map_one] using congrArg snd (hx ⟨1, 0⟩),
    fun hx y ↦ L₅.ext rfl (by simp only [snd_bracket, snd_zero, hx, zero_mul])⟩

/-- The right center of `L₅ p` is `AddSubgroup.zmultiples ⟨1, -1⟩` (order `p^2`,
repairing line 551). -/
theorem rightCenter_eq (hp : p.Prime) :
    rightCenter (L₅ p) = AddSubgroup.zmultiples ⟨1, -1⟩ := by
  let _ := hp
  ext x
  rw [mem_rightCenter_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hx
    have hsum : zmodSqToZMod p x.fst + x.snd = 0 := by
      simpa [snd_bracket, map_one] using congrArg snd (hx ⟨1, 0⟩)
    have hsnd : x.snd = -zmodSqToZMod p x.fst := eq_neg_of_add_eq_zero_right hsum
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.fst
    refine ⟨k, ?_⟩
    ext
    · simp [zsmul_eq_mul, hk]
    · rw [snd_zsmul, zsmul_eq_mul, mul_neg, mul_one, hsnd, ← hk, map_intCast]
  · rintro ⟨k, rfl⟩ y
    ext
    · rfl
    · simp only [snd_bracket, fst_zsmul, snd_zsmul, snd_zero, zsmul_eq_mul, mul_one, mul_neg,
        map_intCast, add_neg_cancel, mul_zero]

/-- The two-sided center of `L₅ p` is `AddSubgroup.zmultiples ⟨p, 0⟩` (order `p`,
repairing line 551). -/
theorem center_eq (hp : p.Prime) :
    center (L₅ p) = AddSubgroup.zmultiples ⟨p, 0⟩ := by
  rw [center_eq_leftCenter_inf_rightCenter, leftCenter_eq hp]
  ext x
  rw [AddSubgroup.mem_inf, mem_closure_pa_b_iff hp, mem_rightCenter_iff,
    AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨hx1, hx2⟩
    have hsum : zmodSqToZMod p x.fst + x.snd = 0 := by
      simpa [snd_bracket, map_one] using congrArg snd (hx2 ⟨1, 0⟩)
    rw [hx1, zero_add] at hsum
    obtain ⟨u, hu⟩ := (zmodSqToZMod_eq_zero_iff_exists hp x.fst).mp hx1
    refine ⟨(u.val : ℤ), ?_⟩
    ext
    · simp [hu, mul_comm]
    · simp [hsum]
  · rintro ⟨k, rfl⟩
    have hp0 : zmodSqToZMod p (p : ZMod (p ^ 2)) = 0 :=
      (map_natCast (zmodSqToZMod p) p).trans (ZMod.natCast_self p)
    refine ⟨by simp [zsmul_eq_mul, map_mul, hp0], fun y ↦ ?_⟩
    ext
    · rfl
    · simp [hp0]

/-- Nonzero witnesses refuting line 551's claims on `leftCenter`, `rightCenter`, and `center`
of `L₅ p`. -/
theorem center_and_rightCenter_witnesses (hp : p.Prime) :
    (⟨p, 0⟩ : L₅ p) ∈ center (L₅ p) ∧ (⟨p, 0⟩ : L₅ p) ≠ 0 ∧
      (⟨1, -1⟩ : L₅ p) ∈ rightCenter (L₅ p) ∧ (⟨1, -1⟩ : L₅ p) ≠ 0 := by
  refine ⟨by rw [center_eq hp]; exact AddSubgroup.mem_zmultiples (⟨p, 0⟩ : L₅ p),
    fun h ↦ p_ne_zero_zmod_sq hp (congrArg fst h),
    by rw [rightCenter_eq hp]; exact AddSubgroup.mem_zmultiples (⟨1, -1⟩ : L₅ p),
    fun h ↦ ?_⟩
  have h1 : (1 : ZMod (p ^ 2)) = 0 := congrArg fst h
  have hcast : (1 : ZMod p) = 0 := by
    simpa [map_one, map_zero] using congrArg (zmodSqToZMod p) h1
  exact hp.ne_one (ZMod.one_eq_zero_iff.mp hcast)

end L₅

/-! ### Model 3: `LpK` (omitted `|K| = p`, `K = ⟨pa⟩` family) -/

/-- Parameterized family `LpK p u r₁ r₂ w s hs hw` of left Leibniz rings on
`ZMod (p ^ 2) × ZMod p` whose brackets modulo `pL = ⟨(p, 0)⟩` induce `s * (x₁ y₂ - x₂ y₁)`
and whose `pL`-valued central extension components are controlled by `(u, r₁, r₂, w)`. -/
@[ext]
structure LpK (p : ℕ) (u r₁ r₂ w s : ZMod p)
    (hs : s * (r₁ + r₂) = 0) (hw : 2 * s * w = 0) where
  /-- Cyclic order-`p^2` coordinate (`a`-component). -/
  fst : ZMod (p ^ 2)
  /-- Cyclic order-`p` coordinate (`b`-component). -/
  snd : ZMod p

namespace LpK

variable {p : ℕ} {u r₁ r₂ w s : ZMod p} {hs : s * (r₁ + r₂) = 0} {hw : 2 * s * w = 0}

@[simp] theorem mk_fst_snd (x : LpK p u r₁ r₂ w s hs hw) : mk x.fst x.snd = x := rfl
instance instZero : Zero (LpK p u r₁ r₂ w s hs hw) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (LpK p u r₁ r₂ w s hs hw) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (LpK p u r₁ r₂ w s hs hw) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (LpK p u r₁ r₂ w s hs hw) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
@[simp] theorem fst_zero : (0 : LpK p u r₁ r₂ w s hs hw).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : LpK p u r₁ r₂ w s hs hw).snd = 0 := rfl
@[simp] theorem fst_add (x y : LpK p u r₁ r₂ w s hs hw) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : LpK p u r₁ r₂ w s hs hw) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : LpK p u r₁ r₂ w s hs hw) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : LpK p u r₁ r₂ w s hs hw) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_sub (x y : LpK p u r₁ r₂ w s hs hw) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem snd_sub (x y : LpK p u r₁ r₂ w s hs hw) : (x - y).snd = x.snd - y.snd := rfl

/-- Additive commutative group structure on `LpK p u r₁ r₂ w s hs hw`. -/
instance instAddCommGroup : AddCommGroup (LpK p u r₁ r₂ w s hs hw) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Additive equivalence between `LpK p u r₁ r₂ w s hs hw` and `ZMod (p ^ 2) × ZMod p`. -/
def addEquiv : LpK p u r₁ r₂ w s hs hw ≃+ ZMod (p ^ 2) × ZMod p where
  toFun x := (x.fst, x.snd)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem addEquiv_apply (x : LpK p u r₁ r₂ w s hs hw) :
    addEquiv x = (x.fst, x.snd) := by rfl
@[simp] theorem addEquiv_symm_apply (v : ZMod (p ^ 2) × ZMod p) :
    (addEquiv : LpK p u r₁ r₂ w s hs hw ≃+ _).symm v = ⟨v.1, v.2⟩ := by rfl

@[simp] theorem fst_nsmul (n : ℕ) (x : LpK p u r₁ r₂ w s hs hw) : (n • x).fst = n • x.fst :=
  congrArg Prod.fst (map_nsmul (addEquiv : LpK p u r₁ r₂ w s hs hw ≃+ _).toAddMonoidHom n x)
@[simp] theorem snd_nsmul (n : ℕ) (x : LpK p u r₁ r₂ w s hs hw) : (n • x).snd = n • x.snd :=
  congrArg Prod.snd (map_nsmul (addEquiv : LpK p u r₁ r₂ w s hs hw ≃+ _).toAddMonoidHom n x)
@[simp] theorem fst_zsmul (z : ℤ) (x : LpK p u r₁ r₂ w s hs hw) : (z • x).fst = z • x.fst :=
  congrArg Prod.fst (map_zsmul (addEquiv : LpK p u r₁ r₂ w s hs hw ≃+ _).toAddMonoidHom z x)
@[simp] theorem snd_zsmul (z : ℤ) (x : LpK p u r₁ r₂ w s hs hw) : (z • x).snd = z • x.snd :=
  congrArg Prod.snd (map_zsmul (addEquiv : LpK p u r₁ r₂ w s hs hw ≃+ _).toAddMonoidHom z x)

/-- Bracket on `LpK p u r₁ r₂ w s hs hw`. -/
instance instBracket : Bracket (LpK p u r₁ r₂ w s hs hw) (LpK p u r₁ r₂ w s hs hw) :=
  ⟨fun x y ↦
    ⟨(p : ZMod (p ^ 2)) *
        ((u.val : ZMod (p ^ 2)) * x.fst * y.fst +
          (r₁.val : ZMod (p ^ 2)) * x.fst * (y.snd.val : ZMod (p ^ 2)) +
          (r₂.val : ZMod (p ^ 2)) * (x.snd.val : ZMod (p ^ 2)) * y.fst +
          (w.val : ZMod (p ^ 2)) * (x.snd.val : ZMod (p ^ 2)) * (y.snd.val : ZMod (p ^ 2))),
      s * (zmodSqToZMod p x.fst * y.snd - x.snd * zmodSqToZMod p y.fst)⟩⟩

@[simp] theorem fst_bracket (x y : LpK p u r₁ r₂ w s hs hw) :
    ⁅x, y⁆.fst = (p : ZMod (p ^ 2)) *
      ((u.val : ZMod (p ^ 2)) * x.fst * y.fst +
        (r₁.val : ZMod (p ^ 2)) * x.fst * (y.snd.val : ZMod (p ^ 2)) +
        (r₂.val : ZMod (p ^ 2)) * (x.snd.val : ZMod (p ^ 2)) * y.fst +
        (w.val : ZMod (p ^ 2)) * (x.snd.val : ZMod (p ^ 2)) * (y.snd.val : ZMod (p ^ 2))) := rfl

@[simp] theorem snd_bracket (x y : LpK p u r₁ r₂ w s hs hw) :
    ⁅x, y⁆.snd = s * (zmodSqToZMod p x.fst * y.snd - x.snd * zmodSqToZMod p y.fst) := rfl

private lemma fst_bracket_eq_val (x y : LpK p u r₁ r₂ w s hs hw) :
    ⁅x, y⁆.fst = (p : ZMod (p ^ 2)) *
      (((u * zmodSqToZMod p x.fst * zmodSqToZMod p y.fst +
          r₁ * zmodSqToZMod p x.fst * y.snd +
          r₂ * x.snd * zmodSqToZMod p y.fst +
          w * x.snd * y.snd : ZMod p).val : ZMod (p ^ 2))) := by
  simp only [p_mul_zmod_val_add, p_mul_zmod_val_mul, fst_bracket]
  have hx := p_mul_val_zmodSqToZMod p x.fst
  have hy := p_mul_val_zmodSqToZMod p y.fst
  have h1 : (p : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2)) *
      ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2)) *
      ((zmodSqToZMod p y.fst).val : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * ((u.val : ZMod (p ^ 2)) * x.fst * y.fst) := by
    calc
      _ = (u.val : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) *
            ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2))) *
            ((zmodSqToZMod p y.fst).val : ZMod (p ^ 2)) := by ring
      _ = (u.val : ZMod (p ^ 2)) * x.fst *
            ((p : ZMod (p ^ 2)) * ((zmodSqToZMod p y.fst).val : ZMod (p ^ 2))) := by
            rw [hx]; ring
      _ = _ := by rw [hy]; ring
  have h2 : (p : ZMod (p ^ 2)) * (r₁.val : ZMod (p ^ 2)) *
      ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2)) * (y.snd.val : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * ((r₁.val : ZMod (p ^ 2)) * x.fst * (y.snd.val : ZMod (p ^ 2))) := by
    calc
      _ = (r₁.val : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) *
            ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2))) * (y.snd.val : ZMod (p ^ 2)) := by ring
      _ = _ := by rw [hx]; ring
  have h3 : (p : ZMod (p ^ 2)) * (r₂.val : ZMod (p ^ 2)) *
      (x.snd.val : ZMod (p ^ 2)) * ((zmodSqToZMod p y.fst).val : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * ((r₂.val : ZMod (p ^ 2)) * (x.snd.val : ZMod (p ^ 2)) * y.fst) := by
    calc
      _ = (r₂.val : ZMod (p ^ 2)) * (x.snd.val : ZMod (p ^ 2)) *
            ((p : ZMod (p ^ 2)) * ((zmodSqToZMod p y.fst).val : ZMod (p ^ 2))) := by ring
      _ = _ := by rw [hy]; ring
  rw [h1, h2, h3]; ring

/-- Left Leibniz ring instance on `LpK p u r₁ r₂ w s hs hw`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (LpK p u r₁ r₂ w s hs hw) where
  add_lie x y z := by
    ext
    · rw [fst_add ⁅x, z⁆ ⁅y, z⁆, fst_bracket_eq_val (x + y) z, fst_bracket_eq_val x z,
        fst_bracket_eq_val y z, ← p_mul_zmod_val_add]
      congr 3; simp only [fst_add, snd_add, map_add]; ring
    · simp only [snd_bracket, fst_add, snd_add, map_add]; ring
  lie_add x y z := by
    ext
    · rw [fst_add ⁅x, y⁆ ⁅x, z⁆, fst_bracket_eq_val x (y + z), fst_bracket_eq_val x y,
        fst_bracket_eq_val x z, ← p_mul_zmod_val_add]
      congr 3; simp only [fst_add, snd_add, map_add]; ring
    · simp only [snd_bracket, fst_add, snd_add, map_add]; ring
  leibniz_lie x y z := by
    ext
    · rw [fst_add ⁅⁅x, y⁆, z⁆ ⁅y, ⁅x, z⁆⁆, fst_bracket_eq_val x ⁅y, z⁆,
        fst_bracket_eq_val ⁅x, y⁆ z, fst_bracket_eq_val y ⁅x, z⁆, ← p_mul_zmod_val_add]
      congr 3
      simp only [fst_bracket, snd_bracket, zmodSqToZMod_mul_p, zero_mul, mul_zero, zero_add,
        add_zero]
      have hcalc :
          r₁ * zmodSqToZMod p x.fst * (s * (zmodSqToZMod p y.fst * z.snd -
              y.snd * zmodSqToZMod p z.fst)) +
            w * x.snd * (s * (zmodSqToZMod p y.fst * z.snd -
              y.snd * zmodSqToZMod p z.fst)) -
          (r₂ * (s * (zmodSqToZMod p x.fst * y.snd - x.snd * zmodSqToZMod p y.fst)) *
              zmodSqToZMod p z.fst +
            w * (s * (zmodSqToZMod p x.fst * y.snd - x.snd * zmodSqToZMod p y.fst)) * z.snd +
            (r₁ * zmodSqToZMod p y.fst * (s * (zmodSqToZMod p x.fst * z.snd -
                x.snd * zmodSqToZMod p z.fst)) +
              w * y.snd * (s * (zmodSqToZMod p x.fst * z.snd -
                x.snd * zmodSqToZMod p z.fst)))) =
          (s * (r₁ + r₂)) *
              (x.snd * zmodSqToZMod p y.fst * zmodSqToZMod p z.fst -
                zmodSqToZMod p x.fst * y.snd * zmodSqToZMod p z.fst) +
            (2 * s * w) * (x.snd * zmodSqToZMod p y.fst * z.snd -
              zmodSqToZMod p x.fst * y.snd * z.snd) := by ring
      rw [hs, hw, zero_mul, zero_mul, add_zero] at hcalc
      exact sub_eq_zero.mp hcalc
    · simp only [snd_bracket, fst_bracket, snd_add, zmodSqToZMod_mul_p]; ring

/-- When `p` is prime and `u ≠ 0 ∨ r₁ + r₂ ≠ 0 ∨ w ≠ 0`, `LpK` is not a Lie ring. -/
theorem not_lie (hp : p.Prime) (h : u ≠ 0 ∨ r₁ + r₂ ≠ 0 ∨ w ≠ 0) :
    ∃ x : LpK p u r₁ r₂ w s hs hw, ⁅x, x⁆ ≠ 0 := by
  have hdiag : ∀ x : LpK p u r₁ r₂ w s hs hw,
      ⁅x, x⁆.fst = (p : ZMod (p ^ 2)) *
        ((u * zmodSqToZMod p x.fst * zmodSqToZMod p x.fst +
          (r₁ + r₂) * zmodSqToZMod p x.fst * x.snd +
          w * x.snd * x.snd : ZMod p).val : ZMod (p ^ 2)) := fun x ↦ by
    rw [fst_bracket_eq_val]; congr 3; ring
  by_cases hu : u ≠ 0
  · refine ⟨⟨1, 0⟩, fun h0 ↦ hu ?_⟩
    have hf : ⁅(⟨1, 0⟩ : LpK p u r₁ r₂ w s hs hw), (⟨1, 0⟩ : LpK p u r₁ r₂ w s hs hw)⁆.fst = 0 :=
      congrArg fst h0
    rw [hdiag ⟨1, 0⟩] at hf
    simpa [map_one] using (p_mul_val_eq_zero_iff hp _).mp hf
  · push Not at hu
    by_cases hw0 : w ≠ 0
    · refine ⟨⟨0, 1⟩, fun h0 ↦ hw0 ?_⟩
      have hf : ⁅(⟨0, 1⟩ : LpK p u r₁ r₂ w s hs hw), (⟨0, 1⟩ : LpK p u r₁ r₂ w s hs hw)⁆.fst = 0 :=
        congrArg fst h0
      rw [hdiag ⟨0, 1⟩] at hf
      simpa [hu, map_zero] using (p_mul_val_eq_zero_iff hp _).mp hf
    · push Not at hw0
      have hr : r₁ + r₂ ≠ 0 := by
        rcases h with h1 | h2 | h3
        · exact (h1 hu).elim
        · exact h2
        · exact (h3 hw0).elim
      refine ⟨⟨1, 1⟩, fun h0 ↦ hr ?_⟩
      have hf : ⁅(⟨1, 1⟩ : LpK p u r₁ r₂ w s hs hw), (⟨1, 1⟩ : LpK p u r₁ r₂ w s hs hw)⁆.fst = 0 :=
        congrArg fst h0
      rw [hdiag ⟨1, 1⟩] at hf
      simpa [hu, hw0, map_one] using (p_mul_val_eq_zero_iff hp _).mp hf

/-- When `p` is prime and `u ≠ 0 ∨ r₁ + r₂ ≠ 0 ∨ w ≠ 0`, `leibnizKernel (LpK ...)` equals
`AddSubgroup.zmultiples ⟨p, 0⟩` (`= pL`, order `p`). -/
theorem leibnizKernel_eq_pa (hp : p.Prime) (h : u ≠ 0 ∨ r₁ + r₂ ≠ 0 ∨ w ≠ 0) :
    leibnizKernel (LpK p u r₁ r₂ w s hs hw) = AddSubgroup.zmultiples ⟨p, 0⟩ := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hle : leibnizKernel (LpK p u r₁ r₂ w s hs hw) ≤ AddSubgroup.zmultiples ⟨p, 0⟩ := by
    rw [leibnizKernel_eq_closure, AddSubgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    refine AddSubgroup.mem_zmultiples_iff.mpr ?_
    let c : ZMod p := u * zmodSqToZMod p x.fst * zmodSqToZMod p x.fst +
      (r₁ + r₂) * zmodSqToZMod p x.fst * x.snd + w * x.snd * x.snd
    refine ⟨(c.val : ℤ), ?_⟩
    ext
    · rw [fst_zsmul, zsmul_eq_mul, fst_bracket_eq_val, Int.cast_natCast, mul_comm]
      congr 3; dsimp [c]; ring
    · simp [snd_bracket, mul_comm]
  obtain ⟨x₀, hx₀⟩ := not_lie hp h
  have hmem : ⁅x₀, x₀⁆ ∈ AddSubgroup.zmultiples (⟨p, 0⟩ : LpK p u r₁ r₂ w s hs hw) :=
    hle (lie_self_mem_leibnizKernel x₀)
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  let q : ZMod p := (z : ZMod p)
  have hzfst : ⁅x₀, x₀⁆ = q.val • (⟨p, 0⟩ : LpK p u r₁ r₂ w s hs hw) := by
    ext
    · have hf := congrArg fst hz
      simp only [fst_zsmul, zsmul_eq_mul] at hf
      rw [← hf, fst_nsmul, nsmul_eq_mul]
      exact p_mul_intCast_eq_val p z
    · have hsnd := congrArg snd hz
      simp only [snd_zsmul, smul_zero] at hsnd
      simp [← hsnd]
  have hq0 : q ≠ 0 := fun hq0 ↦ hx₀ (by rw [hzfst, hq0, ZMod.val_zero, zero_nsmul])
  refine le_antisymm hle ?_
  rw [AddSubgroup.zmultiples_le]
  have hgen : (⟨p, 0⟩ : LpK p u r₁ r₂ w s hs hw) = (q⁻¹.val : ℕ) • ⁅x₀, x₀⁆ := by
    rw [hzfst, ← mul_nsmul']
    ext
    · simp only [fst_nsmul, nsmul_eq_mul]
      rw [mul_comm ((q⁻¹.val * q.val : ℕ) : ZMod (p ^ 2)), Nat.cast_mul,
        ← mul_assoc (p : ZMod (p ^ 2)), ← p_mul_zmod_val_mul, inv_mul_cancel₀ hq0,
        ZMod.val_one, Nat.cast_one, mul_one]
    · simp
  rw [hgen]
  exact AddSubgroup.nsmul_mem _ (lie_self_mem_leibnizKernel x₀) _

/-- `nsmulSubgroup (LpK ...) p = AddSubgroup.zmultiples ⟨p, 0⟩`. -/
theorem nsmulSubgroup_eq_pa (hp : p.Prime) :
    nsmulSubgroup (LpK p u r₁ r₂ w s hs hw) p = AddSubgroup.zmultiples ⟨p, 0⟩ := by
  ext x
  rw [mem_nsmulSubgroup_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective y.fst
    refine ⟨k, ?_⟩
    ext
    · simp [zsmul_eq_mul, nsmul_eq_mul, hk, mul_comm]
    · simp [nsmul_eq_mul]
  · rintro ⟨k, rfl⟩
    refine ⟨⟨(k : ZMod (p ^ 2)), 0⟩, ?_⟩
    let _ := hp
    ext <;> simp [zsmul_eq_mul, nsmul_eq_mul, mul_comm]

end LpK

section LpKNonEquiv

private lemma lie_mem_nsmulSubgroup_of_equiv {L₁' L₂' : Type*} [LeftLeibnizRing L₁']
    [LeftLeibnizRing L₂'] (φ : LeibnizEquiv ℤ L₁' L₂') (p : ℕ)
    (h : ∀ x y : L₁', ⁅x, y⁆ ∈ nsmulSubgroup L₁' p) :
    ∀ x y : L₂', ⁅x, y⁆ ∈ nsmulSubgroup L₂' p := by
  intro x y
  obtain ⟨a, ha⟩ := φ.surjective x
  obtain ⟨b, hb⟩ := φ.surjective y
  have ha' : φ a = x := ha
  have hb' : φ b = y := hb
  obtain ⟨c, hc⟩ := mem_nsmulSubgroup_iff.mp (h a b)
  rw [← ha', ← hb', ← φ.map_lie, ← hc, map_nsmul]
  exact mem_nsmulSubgroup_iff.mpr ⟨φ c, rfl⟩

private lemma not_lie_mem_nsmulSubgroup_L₄ {p : ℕ} (hp : p.Prime) :
    ¬ ∀ x y : L₄ p, ⁅x, y⁆ ∈ nsmulSubgroup (L₄ p) p := by
  intro h
  obtain ⟨c, hc⟩ := mem_nsmulSubgroup_iff.mp (h ⟨1, 0⟩ ⟨1, 0⟩)
  have hs := congrArg L₄.snd hc
  simp only [L₄.snd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, L₄.snd_bracket,
    map_one, mul_one] at hs
  exact hp.ne_one (ZMod.one_eq_zero_iff.mp hs.symm)

private lemma not_lie_mem_nsmulSubgroup_L₅ {p : ℕ} (hp : p.Prime) :
    ¬ ∀ x y : L₅ p, ⁅x, y⁆ ∈ nsmulSubgroup (L₅ p) p := by
  intro h
  obtain ⟨c, hc⟩ := mem_nsmulSubgroup_iff.mp (h ⟨1, 0⟩ ⟨1, 0⟩)
  have hs := congrArg L₅.snd hc
  simp only [L₅.snd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, L₅.snd_bracket,
    map_one, add_zero, mul_one] at hs
  exact hp.ne_one (ZMod.one_eq_zero_iff.mp hs.symm)

/-- When `s = 0`, `LpK p u r₁ r₂ w 0` is isomorphic to neither `L₄ p` nor `L₅ p`. -/
theorem LpK_zero_not_equiv_L₄_and_L₅ {p : ℕ} (hp : p.Prime) (u r₁ r₂ w : ZMod p)
    (hs : (0 : ZMod p) * (r₁ + r₂) = 0 := zero_mul _)
    (hw : 2 * (0 : ZMod p) * w = 0 := by rw [mul_zero, zero_mul]) :
    IsEmpty (LeibnizEquiv ℤ (LpK p u r₁ r₂ w 0 hs hw) (L₄ p)) ∧
      IsEmpty (LeibnizEquiv ℤ (LpK p u r₁ r₂ w 0 hs hw) (L₅ p)) := by
  have hmem : ∀ x y : LpK p u r₁ r₂ w 0 hs hw,
      ⁅x, y⁆ ∈ nsmulSubgroup (LpK p u r₁ r₂ w 0 hs hw) p := fun x y ↦ by
    rw [LpK.nsmulSubgroup_eq_pa hp, AddSubgroup.mem_zmultiples_iff]
    let c := (u.val : ZMod (p ^ 2)) * x.fst * y.fst +
      (r₁.val : ZMod (p ^ 2)) * x.fst * (y.snd.val : ZMod (p ^ 2)) +
      (r₂.val : ZMod (p ^ 2)) * (x.snd.val : ZMod (p ^ 2)) * y.fst +
      (w.val : ZMod (p ^ 2)) * (x.snd.val : ZMod (p ^ 2)) * (y.snd.val : ZMod (p ^ 2))
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective c
    refine ⟨k, ?_⟩
    ext
    · simp [zsmul_eq_mul, hk, c, mul_comm]
    · simp
  exact ⟨⟨fun φ ↦ not_lie_mem_nsmulSubgroup_L₄ hp (lie_mem_nsmulSubgroup_of_equiv φ p hmem)⟩,
    ⟨fun φ ↦ not_lie_mem_nsmulSubgroup_L₅ hp (lie_mem_nsmulSubgroup_of_equiv φ p hmem)⟩⟩

private lemma map_mem_leibnizKernel_of_equiv {L₁' L₂' : Type*} [LeftLeibnizRing L₁']
    [LeftLeibnizRing L₂'] (φ : LeibnizEquiv ℤ L₁' L₂') {z : L₁'}
    (hz : z ∈ leibnizKernel L₁') : φ z ∈ leibnizKernel L₂' := by
  rw [leibnizKernel_eq_closure] at hz ⊢
  induction hz using AddSubgroup.closure_induction with
  | mem _ hx =>
    rcases hx with ⟨x, rfl⟩
    rw [φ.map_lie]
    exact AddSubgroup.subset_closure ⟨φ x, rfl⟩
  | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact AddSubgroup.add_mem _ h1 h2
  | neg _ _ h1 => rw [map_neg]; exact AddSubgroup.neg_mem _ h1

private lemma lie_sub_mem_leibnizKernel_of_equiv {L₁' L₂' : Type*} [LeftLeibnizRing L₁']
    [LeftLeibnizRing L₂'] (φ : LeibnizEquiv ℤ L₁' L₂')
    (h : ∀ x y : L₂', ⁅x, y⁆ ∈ leibnizKernel L₂') :
    ∀ a b : L₁', ⁅a, b⁆ ∈ leibnizKernel L₁' := by
  intro a b
  have hmem : φ ⁅a, b⁆ ∈ leibnizKernel L₂' := by rw [φ.map_lie]; exact h (φ a) (φ b)
  simpa using map_mem_leibnizKernel_of_equiv φ.symm hmem

/-- Concrete non-Lie witness `LpK p 1 0 0 0 1` with `|K| = p`, `K = pL`, and non-abelian
quotient `L / K` is isomorphic to neither `L₄ p` nor `L₅ p`. -/
theorem LpK_one_not_equiv_L₄_and_L₅ {p : ℕ} (hp : p.Prime)
    (hs : (1 : ZMod p) * (0 + 0) = 0 := by rw [add_zero, mul_zero])
    (hw : 2 * (1 : ZMod p) * 0 = 0 := mul_zero _) :
    IsEmpty (LeibnizEquiv ℤ (LpK p 1 0 0 0 1 hs hw) (L₄ p)) ∧
      IsEmpty (LeibnizEquiv ℤ (LpK p 1 0 0 0 1 hs hw) (L₅ p)) := by
  have h1 : (1 : ZMod p) ≠ 0 := fun h ↦ hp.ne_one (ZMod.one_eq_zero_iff.mp h)
  have hK := LpK.leibnizKernel_eq_pa (p := p) (u := 1) (r₁ := 0) (r₂ := 0) (w := 0) (s := 1)
    (hs := hs) (hw := hw) hp (Or.inl h1)
  have hnot : ¬ ∀ a b : LpK p 1 0 0 0 1 hs hw,
      ⁅a, b⁆ ∈ leibnizKernel (LpK p 1 0 0 0 1 hs hw) := by
    intro hall
    have hm := hall ⟨1, 0⟩ ⟨0, 1⟩
    rw [hK, AddSubgroup.mem_zmultiples_iff] at hm
    rcases hm with ⟨k, hk⟩
    have hsnd := congrArg LpK.snd hk
    simp only [LpK.snd_zsmul, smul_zero, LpK.snd_bracket, map_one, map_zero, mul_one,
      zero_mul, sub_zero] at hsnd
    exact h1 hsnd.symm
  have hL₄ : ∀ x y : L₄ p, ⁅x, y⁆ ∈ leibnizKernel (L₄ p) := fun x y ↦ by
    rw [L₄.leibnizKernel_eq hp, ← L₄.derivedIdeal_eq hp, derivedIdeal_def]
    exact lie_mem_subgroupBracket trivial trivial
  have hL₅ : ∀ x y : L₅ p, ⁅x, y⁆ ∈ leibnizKernel (L₅ p) := fun x y ↦ by
    rw [L₅.leibnizKernel_eq hp, ← L₅.derivedIdeal_eq hp, derivedIdeal_def]
    exact lie_mem_subgroupBracket trivial trivial
  exact ⟨⟨fun φ ↦ hnot (lie_sub_mem_leibnizKernel_of_equiv φ hL₄)⟩,
    ⟨fun φ ↦ hnot (lie_sub_mem_leibnizKernel_of_equiv φ hL₅)⟩⟩

end LpKNonEquiv

/-! ### Model 4: `Lnilp p α` (omitted `|K| = p^2`, `β = 0` nilpotent class-3 family) -/

/-- Nilpotent class-3 left Leibniz ring `Lnilp p α` on `ZMod (p ^ 2) × ZMod p` with
`[a, a] = b`, `[a, b] = α (pa)`, and `[b, a] = [b, b] = 0`. -/
@[ext]
structure Lnilp (p : ℕ) (α : ZMod p) where
  /-- Cyclic order-`p^2` coordinate (`a`-component). -/
  fst : ZMod (p ^ 2)
  /-- Cyclic order-`p` coordinate (`b`-component). -/
  snd : ZMod p

namespace Lnilp

variable {p : ℕ} {α : ZMod p}

@[simp] theorem mk_fst_snd (x : Lnilp p α) : mk x.fst x.snd = x := rfl
instance instZero : Zero (Lnilp p α) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (Lnilp p α) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (Lnilp p α) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (Lnilp p α) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
@[simp] theorem fst_zero : (0 : Lnilp p α).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : Lnilp p α).snd = 0 := rfl
@[simp] theorem fst_add (x y : Lnilp p α) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : Lnilp p α) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : Lnilp p α) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : Lnilp p α) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_sub (x y : Lnilp p α) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem snd_sub (x y : Lnilp p α) : (x - y).snd = x.snd - y.snd := rfl

/-- Additive commutative group structure on `Lnilp p α`. -/
instance instAddCommGroup : AddCommGroup (Lnilp p α) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Additive equivalence between `Lnilp p α` and `ZMod (p ^ 2) × ZMod p`. -/
def addEquiv : Lnilp p α ≃+ ZMod (p ^ 2) × ZMod p where
  toFun x := (x.fst, x.snd)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem addEquiv_apply (x : Lnilp p α) : addEquiv x = (x.fst, x.snd) := by rfl
@[simp] theorem addEquiv_symm_apply (v : ZMod (p ^ 2) × ZMod p) :
    (addEquiv : Lnilp p α ≃+ _).symm v = ⟨v.1, v.2⟩ := by rfl

@[simp] theorem fst_nsmul (n : ℕ) (x : Lnilp p α) : (n • x).fst = n • x.fst :=
  congrArg Prod.fst (map_nsmul (addEquiv : Lnilp p α ≃+ _).toAddMonoidHom n x)
@[simp] theorem snd_nsmul (n : ℕ) (x : Lnilp p α) : (n • x).snd = n • x.snd :=
  congrArg Prod.snd (map_nsmul (addEquiv : Lnilp p α ≃+ _).toAddMonoidHom n x)
@[simp] theorem fst_zsmul (z : ℤ) (x : Lnilp p α) : (z • x).fst = z • x.fst :=
  congrArg Prod.fst (map_zsmul (addEquiv : Lnilp p α ≃+ _).toAddMonoidHom z x)
@[simp] theorem snd_zsmul (z : ℤ) (x : Lnilp p α) : (z • x).snd = z • x.snd :=
  congrArg Prod.snd (map_zsmul (addEquiv : Lnilp p α ≃+ _).toAddMonoidHom z x)

/-- Bracket on `Lnilp p α`. -/
instance instBracket : Bracket (Lnilp p α) (Lnilp p α) :=
  ⟨fun x y ↦ ⟨(p : ZMod (p ^ 2)) * (α.val : ZMod (p ^ 2)) * x.fst * (y.snd.val : ZMod (p ^ 2)),
    zmodSqToZMod p x.fst * zmodSqToZMod p y.fst⟩⟩

@[simp] theorem fst_bracket (x y : Lnilp p α) :
    ⁅x, y⁆.fst =
      (p : ZMod (p ^ 2)) * (α.val : ZMod (p ^ 2)) * x.fst * (y.snd.val : ZMod (p ^ 2)) := rfl

@[simp] theorem snd_bracket (x y : Lnilp p α) :
    ⁅x, y⁆.snd = zmodSqToZMod p x.fst * zmodSqToZMod p y.fst := rfl

private lemma fst_bracket_eq_val (x y : Lnilp p α) :
    ⁅x, y⁆.fst =
      (p : ZMod (p ^ 2)) * ((α * zmodSqToZMod p x.fst * y.snd : ZMod p).val : ZMod (p ^ 2)) := by
  simp only [p_mul_zmod_val_mul, fst_bracket]
  calc
    (p : ZMod (p ^ 2)) * (α.val : ZMod (p ^ 2)) * x.fst * (y.snd.val : ZMod (p ^ 2))
        = (α.val : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * x.fst) *
            (y.snd.val : ZMod (p ^ 2)) := by ring
    _ = (α.val : ZMod (p ^ 2)) *
          ((p : ZMod (p ^ 2)) * ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2))) *
          (y.snd.val : ZMod (p ^ 2)) := by rw [p_mul_val_zmodSqToZMod]
    _ = (p : ZMod (p ^ 2)) * (α.val : ZMod (p ^ 2)) *
          ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2)) * (y.snd.val : ZMod (p ^ 2)) := by ring

/-- Left Leibniz ring instance on `Lnilp p α`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (Lnilp p α) where
  add_lie x y z := by
    ext
    · simp only [fst_bracket, fst_add]; ring
    · simp only [snd_bracket, fst_add, snd_add, map_add, add_mul]
  lie_add x y z := by
    ext
    · rw [fst_add ⁅x, y⁆ ⁅x, z⁆, fst_bracket_eq_val x (y + z), fst_bracket_eq_val x y,
        fst_bracket_eq_val x z, ← p_mul_zmod_val_add]
      congr 3; simp only [snd_add]; ring
    · simp only [snd_bracket, fst_add, snd_add, map_add, mul_add]
  leibniz_lie x y z := by
    ext
    · rw [fst_add ⁅⁅x, y⁆, z⁆ ⁅y, ⁅x, z⁆⁆, fst_bracket_eq_val x ⁅y, z⁆,
        fst_bracket_eq_val ⁅x, y⁆ z, fst_bracket_eq_val y ⁅x, z⁆, ← p_mul_zmod_val_add]
      congr 3
      simp only [fst_bracket, snd_bracket, mul_assoc (p : ZMod (p ^ 2)), zmodSqToZMod_mul_p,
        mul_zero, zero_mul, zero_add]
      ring
    · simp only [snd_bracket, fst_bracket, snd_add, mul_assoc (p : ZMod (p ^ 2)),
        zmodSqToZMod_mul_p, zero_mul, mul_zero, add_zero]

/-- For prime `p` and `α ≠ 0`, `leibnizKernel (Lnilp p α) = AddSubgroup.closure {⟨p, 0⟩, ⟨0, 1⟩}`.
-/
theorem leibnizKernel_eq (hp : p.Prime) (hα : α ≠ 0) :
    leibnizKernel (Lnilp p α) = AddSubgroup.closure {⟨p, 0⟩, ⟨0, 1⟩} := by
  have _ : Fact p.Prime := ⟨hp⟩
  let pa : Lnilp p α := ⟨p, 0⟩
  let b : Lnilp p α := ⟨0, 1⟩
  have hpa_mem : pa ∈ AddSubgroup.closure ({pa, b} : Set (Lnilp p α)) :=
    AddSubgroup.subset_closure (Set.mem_insert _ _)
  have hb_mem : b ∈ AddSubgroup.closure ({pa, b} : Set (Lnilp p α)) :=
    AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  refine le_antisymm ?_ ?_
  · rw [leibnizKernel_eq_closure, AddSubgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    let c : ZMod p := α * zmodSqToZMod p x.fst * x.snd
    let d : ZMod p := zmodSqToZMod p x.fst * zmodSqToZMod p x.fst
    have hsplit : ⁅x, x⁆ = c.val • pa + d.val • b := by
      ext
      · rw [fst_bracket_eq_val, fst_add, fst_nsmul, fst_nsmul]
        simp [pa, b, c, nsmul_eq_mul, mul_comm]
      · simp [pa, b, d, nsmul_eq_mul]
    change ⁅x, x⁆ ∈ AddSubgroup.closure ({pa, b} : Set (Lnilp p α))
    rw [hsplit]
    exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ hpa_mem c.val)
      (AddSubgroup.nsmul_mem _ hb_mem d.val)
  · rw [AddSubgroup.closure_le]
    rintro x (rfl | rfl)
    · have hb : (⟨0, 1⟩ : Lnilp p α) = ⁅(⟨1, 0⟩ : Lnilp p α), ⟨1, 0⟩⁆ := by
        ext <;> simp [map_one]
      have hab : ⁅(⟨1, 0⟩ : Lnilp p α), ⟨0, 1⟩⁆ ∈ leibnizKernel (Lnilp p α) := by
        rw [hb]
        exact prop5_isIdeal_leibnizKernel.lie_mem_left (⟨1, 0⟩ : Lnilp p α)
          (lie_self_mem_leibnizKernel _)
      have hpa : (⟨p, 0⟩ : Lnilp p α) = α⁻¹.val • ⁅(⟨1, 0⟩ : Lnilp p α), ⟨0, 1⟩⁆ := by
        ext
        · rw [fst_nsmul, nsmul_eq_mul, fst_bracket_eq_val]
          simp only [map_one, mul_one]
          rw [mul_comm (α⁻¹.val : ZMod (p ^ 2)), ← p_mul_zmod_val_mul, mul_inv_cancel₀ hα,
            ZMod.val_one, Nat.cast_one, mul_one]
        · simp [snd_bracket, map_zero]
      rw [hpa]
      exact AddSubgroup.nsmul_mem _ hab _
    · have hb : (⟨0, 1⟩ : Lnilp p α) = ⁅(⟨1, 0⟩ : Lnilp p α), ⟨1, 0⟩⁆ := by
        ext <;> simp [map_one]
      rw [hb]
      exact lie_self_mem_leibnizKernel (⟨1, 0⟩ : Lnilp p α)

/-- For prime `p` and `α ≠ 0`, `Lnilp p α` is not nilpotent of class 2 (`⁅a, ⁅a, a⁆⁆ ≠ 0`). -/
theorem not_nilpotent_two (hp : p.Prime) (hα : α ≠ 0) :
    ⁅(⟨1, 0⟩ : Lnilp p α), ⁅(⟨1, 0⟩ : Lnilp p α), (⟨1, 0⟩ : Lnilp p α)⁆⁆ ≠ 0 := by
  intro h0
  have hf := congrArg fst h0
  rw [fst_bracket_eq_val] at hf
  simp only [snd_bracket, map_one, mul_one, fst_zero] at hf
  exact hα ((p_mul_val_eq_zero_iff hp α).mp hf)

/-- Every 4-fold right-normed bracket `⁅x, ⁅y, ⁅z, w⁆⁆⁆` vanishes in `Lnilp p α` (class 3). -/
theorem bracket_four_eq_zero (x y z w : Lnilp p α) : ⁅x, ⁅y, ⁅z, w⁆⁆⁆ = 0 := by
  have hyzw_snd : ⁅y, ⁅z, w⁆⁆.snd = 0 := by
    simp [snd_bracket, fst_bracket, mul_assoc (p : ZMod (p ^ 2))]
  ext
  · simp [fst_bracket, hyzw_snd]
  · simp [snd_bracket, fst_bracket, mul_assoc (p : ZMod (p ^ 2))]

end Lnilp

/-! ### Model 5: `L₆ p k` (`[a₁, a₁] = p a₁`, `[a₁, a₂] = k a₂`) -/

/-- Left Leibniz ring `L₆ p k` on `ZMod (p ^ 2) × ZMod p` with `[a₁, a₁] = p a₁`,
`[a₁, a₂] = k a₂`, and `[a₂, a₁] = [a₂, a₂] = 0` (`k = 1` is `L₆` in `LRings.tex`). -/
@[ext]
structure L₆ (p k : ℕ) where
  /-- Cyclic order-`p^2` coordinate (`a₁`-component). -/
  fst : ZMod (p ^ 2)
  /-- Cyclic order-`p` coordinate (`a₂`-component). -/
  snd : ZMod p

namespace L₆

variable {p k : ℕ}

@[simp] theorem mk_fst_snd (x : L₆ p k) : mk x.fst x.snd = x := rfl
instance instZero : Zero (L₆ p k) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (L₆ p k) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (L₆ p k) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (L₆ p k) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
@[simp] theorem fst_zero : (0 : L₆ p k).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : L₆ p k).snd = 0 := rfl
@[simp] theorem fst_add (x y : L₆ p k) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : L₆ p k) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : L₆ p k) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : L₆ p k) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_sub (x y : L₆ p k) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem snd_sub (x y : L₆ p k) : (x - y).snd = x.snd - y.snd := rfl

/-- Additive commutative group structure on `L₆ p k`. -/
instance instAddCommGroup : AddCommGroup (L₆ p k) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Additive equivalence between `L₆ p k` and `ZMod (p ^ 2) × ZMod p`. -/
def addEquiv : L₆ p k ≃+ ZMod (p ^ 2) × ZMod p where
  toFun x := (x.fst, x.snd)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem addEquiv_apply (x : L₆ p k) : addEquiv x = (x.fst, x.snd) := by rfl
@[simp] theorem addEquiv_symm_apply (v : ZMod (p ^ 2) × ZMod p) :
    (addEquiv : L₆ p k ≃+ _).symm v = ⟨v.1, v.2⟩ := by rfl

@[simp] theorem fst_nsmul (n : ℕ) (x : L₆ p k) : (n • x).fst = n • x.fst :=
  congrArg Prod.fst (map_nsmul (addEquiv : L₆ p k ≃+ _).toAddMonoidHom n x)
@[simp] theorem snd_nsmul (n : ℕ) (x : L₆ p k) : (n • x).snd = n • x.snd :=
  congrArg Prod.snd (map_nsmul (addEquiv : L₆ p k ≃+ _).toAddMonoidHom n x)
@[simp] theorem fst_zsmul (z : ℤ) (x : L₆ p k) : (z • x).fst = z • x.fst :=
  congrArg Prod.fst (map_zsmul (addEquiv : L₆ p k ≃+ _).toAddMonoidHom z x)
@[simp] theorem snd_zsmul (z : ℤ) (x : L₆ p k) : (z • x).snd = z • x.snd :=
  congrArg Prod.snd (map_zsmul (addEquiv : L₆ p k ≃+ _).toAddMonoidHom z x)

/-- Bracket on `L₆ p k`: `⁅x, y⁆ = ⟨p * x.fst * y.fst, k * zmodSqToZMod p x.fst * y.snd⟩`. -/
instance instBracket : Bracket (L₆ p k) (L₆ p k) :=
  ⟨fun x y ↦ ⟨(p : ZMod (p ^ 2)) * x.fst * y.fst, (k : ZMod p) * zmodSqToZMod p x.fst * y.snd⟩⟩

@[simp] theorem fst_bracket (x y : L₆ p k) :
    ⁅x, y⁆.fst = (p : ZMod (p ^ 2)) * x.fst * y.fst := rfl
@[simp] theorem snd_bracket (x y : L₆ p k) :
    ⁅x, y⁆.snd = (k : ZMod p) * zmodSqToZMod p x.fst * y.snd := rfl

/-- Left Leibniz ring instance on `L₆ p k`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (L₆ p k) where
  add_lie x y z := by
    ext
    · simp only [fst_bracket, fst_add]; ring
    · simp only [snd_bracket, fst_add, snd_add, map_add]; ring
  lie_add x y z := by
    ext
    · simp only [fst_bracket, fst_add]; ring
    · simp only [snd_bracket, snd_add]; ring
  leibniz_lie x y z := by
    ext
    · simp only [fst_bracket, fst_add]
      have hpp : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := p_mul_p_eq_zero p
      have h1 : (p : ZMod (p ^ 2)) * x.fst * ((p : ZMod (p ^ 2)) * y.fst * z.fst) =
          ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (x.fst * y.fst * z.fst) := by ring
      have h2 : (p : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * x.fst * y.fst) * z.fst =
          ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (x.fst * y.fst * z.fst) := by ring
      have h3 : (p : ZMod (p ^ 2)) * y.fst * ((p : ZMod (p ^ 2)) * x.fst * z.fst) =
          ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (x.fst * y.fst * z.fst) := by ring
      rw [h1, h2, h3, hpp, zero_mul, add_zero]
    · simp only [snd_bracket, fst_bracket, snd_add, mul_assoc (p : ZMod (p ^ 2)),
        zmodSqToZMod_mul_p, mul_zero, zero_mul, zero_add]
      ring

/-- For prime `p` and `(k : ZMod p) ≠ 0`,
`leibnizKernel (L₆ p k) = AddSubgroup.closure {⟨p, 0⟩, ⟨0, 1⟩}`. -/
theorem leibnizKernel_eq (hp : p.Prime) (hk : (k : ZMod p) ≠ 0) :
    leibnizKernel (L₆ p k) = AddSubgroup.closure {⟨p, 0⟩, ⟨0, 1⟩} := by
  have _ : Fact p.Prime := ⟨hp⟩
  let pa : L₆ p k := ⟨p, 0⟩
  let b : L₆ p k := ⟨0, 1⟩
  have hpa_mem : pa ∈ AddSubgroup.closure ({pa, b} : Set (L₆ p k)) :=
    AddSubgroup.subset_closure (Set.mem_insert _ _)
  have hb_mem : b ∈ AddSubgroup.closure ({pa, b} : Set (L₆ p k)) :=
    AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  refine le_antisymm ?_ ?_
  · rw [leibnizKernel_eq_closure, AddSubgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    let c : ZMod p := zmodSqToZMod p x.fst * zmodSqToZMod p x.fst
    let d : ZMod p := (k : ZMod p) * zmodSqToZMod p x.fst * x.snd
    have hsplit : ⁅x, x⁆ = c.val • pa + d.val • b := by
      ext
      · simp only [pa, b, fst_bracket, fst_add, fst_nsmul, nsmul_eq_mul, mul_zero, add_zero]
        rw [mul_comm (c.val : ZMod (p ^ 2)), p_mul_zmod_val_mul, p_mul_val_zmodSqToZMod]
        calc
          (p : ZMod (p ^ 2)) * x.fst * x.fst
              = x.fst * ((p : ZMod (p ^ 2)) * x.fst) := by ring
          _ = x.fst * ((p : ZMod (p ^ 2)) * ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2))) := by
                rw [p_mul_val_zmodSqToZMod]
          _ = (p : ZMod (p ^ 2)) * x.fst * ((zmodSqToZMod p x.fst).val : ZMod (p ^ 2)) := by ring
      · simp [pa, b, d, nsmul_eq_mul]
    change ⁅x, x⁆ ∈ AddSubgroup.closure ({pa, b} : Set (L₆ p k))
    rw [hsplit]
    exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ hpa_mem c.val)
      (AddSubgroup.nsmul_mem _ hb_mem d.val)
  · rw [AddSubgroup.closure_le]
    rintro x (rfl | rfl)
    · have hpa : (⟨p, 0⟩ : L₆ p k) = ⁅(⟨1, 0⟩ : L₆ p k), ⟨1, 0⟩⁆ := by ext <;> simp
      rw [hpa]
      exact lie_self_mem_leibnizKernel (⟨1, 0⟩ : L₆ p k)
    · have hdiff : ⁅(⟨1, 1⟩ : L₆ p k), ⟨1, 1⟩⁆ - ⁅(⟨1, 0⟩ : L₆ p k), ⟨1, 0⟩⁆ ∈
          leibnizKernel (L₆ p k) :=
        AddSubgroup.sub_mem _ (lie_self_mem_leibnizKernel _) (lie_self_mem_leibnizKernel _)
      have heq : (⟨0, 1⟩ : L₆ p k) = ((k : ZMod p)⁻¹.val : ℕ) •
          (⁅(⟨1, 1⟩ : L₆ p k), ⟨1, 1⟩⁆ - ⁅(⟨1, 0⟩ : L₆ p k), ⟨1, 0⟩⁆) := by
        ext
        · simp
        · simp only [snd_nsmul, snd_sub, snd_bracket, map_one, mul_one, mul_zero, sub_zero,
            nsmul_eq_mul]
          rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hk]
      rw [heq]
      exact AddSubgroup.nsmul_mem _ hdiff _

/-- Isomorphism invariance of the eigenvalue `(k : ZMod p)` on `L₆ p k`. -/
theorem not_equiv_iff {p k₁ k₂ : ℕ} (hp : p.Prime) (hk₁ : (k₁ : ZMod p) ≠ 0)
    (hk₂ : (k₂ : ZMod p) ≠ 0) :
    Nonempty (LeibnizEquiv ℤ (L₆ p k₁) (L₆ p k₂)) ↔ (k₁ : ZMod p) = (k₂ : ZMod p) := by
  have _ : Fact p.Prime := ⟨hp⟩
  let _ := hk₂
  constructor
  · rintro ⟨φ⟩
    let y : L₆ p k₂ := φ ⟨1, 0⟩
    let z : L₆ p k₂ := φ ⟨0, 1⟩
    have hz_ne : z ≠ 0 := fun h ↦ by
      have h0 : (⟨0, 1⟩ : L₆ p k₁) = 0 := φ.injective (h.trans (map_zero φ).symm)
      exact hp.ne_one (ZMod.one_eq_zero_iff.mp (congrArg snd h0))
    have hpy_eq : p • y = ⁅y, y⁆ := by
      have hpa : p • (⟨1, 0⟩ : L₆ p k₁) = ⁅(⟨1, 0⟩ : L₆ p k₁), (⟨1, 0⟩ : L₆ p k₁)⁆ := by
        ext <;> simp [nsmul_eq_mul]
      calc
        p • y = φ (p • (⟨1, 0⟩ : L₆ p k₁)) := (map_nsmul φ p ⟨1, 0⟩).symm
        _ = φ ⁅(⟨1, 0⟩ : L₆ p k₁), (⟨1, 0⟩ : L₆ p k₁)⁆ := by rw [hpa]
        _ = ⁅y, y⁆ := φ.map_lie _ _
    have hy_fst : zmodSqToZMod p y.fst = 1 := by
      have hf := congrArg fst hpy_eq
      simp only [fst_nsmul, nsmul_eq_mul, fst_bracket] at hf
      have hsub : (p : ZMod (p ^ 2)) * (y.fst - y.fst * y.fst) = 0 := by
        calc
          (p : ZMod (p ^ 2)) * (y.fst - y.fst * y.fst)
              = (p : ZMod (p ^ 2)) * y.fst - (p : ZMod (p ^ 2)) * y.fst * y.fst := by ring
          _ = 0 := sub_eq_zero.mpr hf
      rw [← p_mul_val_zmodSqToZMod, map_sub, map_mul] at hsub
      have hsub0 : zmodSqToZMod p y.fst - zmodSqToZMod p y.fst * zmodSqToZMod p y.fst = 0 :=
        (p_mul_val_eq_zero_iff hp _).mp hsub
      have hfac : zmodSqToZMod p y.fst * (1 - zmodSqToZMod p y.fst) = 0 := by
        calc
          zmodSqToZMod p y.fst * (1 - zmodSqToZMod p y.fst)
              = zmodSqToZMod p y.fst - zmodSqToZMod p y.fst * zmodSqToZMod p y.fst := by ring
          _ = 0 := hsub0
      rcases mul_eq_zero.mp hfac with hy0 | hy1
      · exfalso
        have hpy0 : p • y = 0 := by
          obtain ⟨u, hu⟩ := (zmodSqToZMod_eq_zero_iff_exists hp y.fst).mp hy0
          ext
          · simp only [fst_nsmul, nsmul_eq_mul, hu, ← mul_assoc, p_mul_p_eq_zero, zero_mul,
              fst_zero]
          · simp [nsmul_eq_mul]
        have hp10 : p • (⟨1, 0⟩ : L₆ p k₁) = 0 := by
          apply φ.injective
          change φ (p • (⟨1, 0⟩ : L₆ p k₁)) = φ 0
          rw [map_nsmul, map_zero]
          exact hpy0
        have hp_zero : (p : ZMod (p ^ 2)) = 0 := by
          simpa [nsmul_eq_mul] using congrArg fst hp10
        exact p_ne_zero_zmod_sq hp hp_zero
      · exact (sub_eq_zero.mp hy1).symm
    have hyz : ⁅y, z⁆ = (k₁ : ZMod p).val • z := by
      have h12 : ⁅(⟨1, 0⟩ : L₆ p k₁), (⟨0, 1⟩ : L₆ p k₁)⁆ =
          (k₁ : ZMod p).val • (⟨0, 1⟩ : L₆ p k₁) := by
        ext <;> simp [nsmul_eq_mul]
      calc
        ⁅y, z⁆ = φ ⁅(⟨1, 0⟩ : L₆ p k₁), (⟨0, 1⟩ : L₆ p k₁)⁆ := (φ.map_lie _ _).symm
        _ = φ ((k₁ : ZMod p).val • (⟨0, 1⟩ : L₆ p k₁)) := by rw [h12]
        _ = (k₁ : ZMod p).val • z := map_nsmul φ _ _
    have hzfst : z.fst = 0 := by
      have hf := congrArg fst hyz
      simp only [fst_bracket, fst_nsmul, nsmul_eq_mul] at hf
      have hpz : p • (⟨0, 1⟩ : L₆ p k₁) = 0 := by ext <;> simp [nsmul_eq_mul]
      have hpz' : (p : ZMod (p ^ 2)) * z.fst = 0 := by
        have h := congrArg fst (show p • z = 0 by rw [← map_nsmul, hpz, map_zero])
        simpa [nsmul_eq_mul] using h
      have h1 : (p : ZMod (p ^ 2)) * y.fst * z.fst = 0 := by
        calc
          (p : ZMod (p ^ 2)) * y.fst * z.fst = y.fst * ((p : ZMod (p ^ 2)) * z.fst) := by ring
          _ = 0 := by rw [hpz', mul_zero]
      rw [h1] at hf
      obtain ⟨u, hu⟩ := (zmodSqToZMod_eq_zero_iff_exists hp z.fst).mp (by
        have hc := congrArg (zmodSqToZMod p) hf.symm
        simp only [map_mul, map_natCast, ZMod.natCast_zmod_val, map_zero] at hc
        exact (mul_eq_zero.mp hc).resolve_left hk₁)
      have hu0 : (p : ZMod (p ^ 2)) * (((k₁ : ZMod p) * u).val : ZMod (p ^ 2)) = 0 := by
        rw [p_mul_zmod_val_mul]
        calc
          (p : ZMod (p ^ 2)) * ((k₁ : ZMod p).val : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2))
              = ((k₁ : ZMod p).val : ZMod (p ^ 2)) *
                  ((p : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2))) := by ring
          _ = ((k₁ : ZMod p).val : ZMod (p ^ 2)) * z.fst := by rw [← hu]
          _ = 0 := hf.symm
      have hk1u : (k₁ : ZMod p) * u = 0 := (p_mul_val_eq_zero_iff hp _).mp hu0
      have hu_eq : u = 0 := (mul_eq_zero.mp hk1u).resolve_left hk₁
      simp [hu, hu_eq]
    have hzsnd_ne : z.snd ≠ 0 := fun hs0 ↦ hz_ne (L₆.ext hzfst hs0)
    have hsnd := congrArg snd hyz
    simp only [snd_bracket, hy_fst, mul_one, snd_nsmul, nsmul_eq_mul,
      ZMod.natCast_zmod_val] at hsnd
    exact mul_right_cancel₀ hzsnd_ne hsnd.symm
  · intro heq
    let φAdd : L₆ p k₁ ≃+ L₆ p k₂ :=
      { toFun := fun x ↦ ⟨x.fst, x.snd⟩
        invFun := fun x ↦ ⟨x.fst, x.snd⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    refine ⟨{ toLinearEquiv := φAdd.toIntLinearEquiv, map_lie' := fun x y ↦ ?_ }⟩
    ext
    · rfl
    · change (k₁ : ZMod p) * zmodSqToZMod p x.fst * y.snd =
        (k₂ : ZMod p) * zmodSqToZMod p x.fst * y.snd
      rw [heq]

end L₆

/-- Explicit counterexample at `p = 3`: `L₆ 3 2` is not isomorphic to `L₆ 3 1`. -/
theorem L₆_three_two_not_equiv_L₆_three_one :
    IsEmpty (LeibnizEquiv ℤ (L₆ 3 2) (L₆ 3 1)) := by
  have hp : Nat.Prime 3 := by decide
  have hk2 : ((2 : ℕ) : ZMod 3) ≠ 0 := by decide
  have hk1 : ((1 : ℕ) : ZMod 3) ≠ 0 := by decide
  have hne : ((2 : ℕ) : ZMod 3) ≠ ((1 : ℕ) : ZMod 3) := by decide
  exact ⟨fun φ ↦ hne ((L₆.not_equiv_iff hp hk2 hk1).mp ⟨φ⟩)⟩

/-- `Lnilp p α` (`α ≠ 0`) is never isomorphic to `L₆ p k`. -/
theorem Lnilp.not_equiv_L₆ {p : ℕ} (hp : p.Prime) {α : ZMod p} (hα : α ≠ 0) (k : ℕ) :
    IsEmpty (LeibnizEquiv ℤ (Lnilp p α) (L₆ p k)) := by
  have _ : Fact p.Prime := ⟨hp⟩
  refine ⟨fun φ ↦ ?_⟩
  by_cases hk : (k : ZMod p) = 0
  · let z : L₆ p k := φ ⟨0, 1⟩
    let w : L₆ p k := φ ⟨p, 0⟩
    have hz_mem : z ∈ leibnizKernel (L₆ p k) :=
      map_mem_leibnizKernel_of_equiv φ (by
        rw [Lnilp.leibnizKernel_eq hp hα]
        exact AddSubgroup.subset_closure (by simp))
    have hw_mem : w ∈ leibnizKernel (L₆ p k) :=
      map_mem_leibnizKernel_of_equiv φ (by
        rw [Lnilp.leibnizKernel_eq hp hα]
        exact AddSubgroup.subset_closure (by simp))
    have hle_pa : leibnizKernel (L₆ p k) ≤ AddSubgroup.zmultiples ⟨p, 0⟩ := by
      rw [leibnizKernel_eq_closure, AddSubgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective (x.fst * x.fst)
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨m, ?_⟩
      ext
      · rw [L₆.fst_zsmul, zsmul_eq_mul, hm, L₆.fst_bracket]; ring
      · simp [hk]
    obtain ⟨m₁, hm₁⟩ := AddSubgroup.mem_zmultiples_iff.mp (hle_pa hz_mem)
    obtain ⟨m₂, hm₂⟩ := AddSubgroup.mem_zmultiples_iff.mp (hle_pa hw_mem)
    let c₁ : ZMod p := (m₁ : ZMod p)
    let c₂ : ZMod p := (m₂ : ZMod p)
    have hz_eq : z = c₁.val • (⟨p, 0⟩ : L₆ p k) := by
      ext
      · have hf := (congrArg L₆.fst hm₁).symm
        simp only [L₆.fst_zsmul, zsmul_eq_mul] at hf
        rw [hf, L₆.fst_nsmul, nsmul_eq_mul]
        exact p_mul_intCast_eq_val p m₁
      · simpa using (congrArg L₆.snd hm₁).symm
    have hw_eq : w = c₂.val • (⟨p, 0⟩ : L₆ p k) := by
      ext
      · have hf := (congrArg L₆.fst hm₂).symm
        simp only [L₆.fst_zsmul, zsmul_eq_mul] at hf
        rw [hf, L₆.fst_nsmul, nsmul_eq_mul]
        exact p_mul_intCast_eq_val p m₂
      · simpa using (congrArg L₆.snd hm₂).symm
    have hc₁_ne : c₁ ≠ 0 := by
      intro hc0
      have hz0 : z = 0 := by rw [hz_eq, hc0, ZMod.val_zero, zero_nsmul]
      have h01 : (⟨0, 1⟩ : Lnilp p α) = 0 := φ.injective (hz0.trans (map_zero φ).symm)
      exact hp.ne_one (ZMod.one_eq_zero_iff.mp (congrArg Lnilp.snd h01))
    have hrel : c₂.val • z - c₁.val • w = 0 := by
      rw [hz_eq, hw_eq, ← mul_nsmul', ← mul_nsmul', mul_comm c₂.val c₁.val, sub_self]
    have hpre : c₂.val • (⟨0, 1⟩ : Lnilp p α) - c₁.val • (⟨p, 0⟩ : Lnilp p α) = 0 := by
      apply φ.injective
      change φ (c₂.val • (⟨0, 1⟩ : Lnilp p α) - c₁.val • (⟨p, 0⟩ : Lnilp p α)) = φ 0
      rw [map_sub, map_nsmul, map_nsmul, map_zero]
      exact hrel
    have hfst := congrArg Lnilp.fst hpre
    simp only [Lnilp.fst_sub, Lnilp.fst_nsmul, nsmul_eq_mul, mul_zero, zero_sub,
      Lnilp.fst_zero, neg_eq_zero] at hfst
    rw [mul_comm] at hfst
    exact hc₁_ne ((p_mul_val_eq_zero_iff hp c₁).mp hfst)
  · obtain ⟨a, ha⟩ := φ.surjective ⟨1, 0⟩
    obtain ⟨b, hb⟩ := φ.surjective ⟨0, 1⟩
    have ha' : φ a = ⟨1, 0⟩ := ha
    have hb' : φ b = ⟨0, 1⟩ := hb
    have hzero := congrArg φ (Lnilp.bracket_four_eq_zero a a a b)
    rw [map_zero, φ.map_lie, φ.map_lie, φ.map_lie, ha', hb'] at hzero
    have hsnd := congrArg L₆.snd hzero
    simp only [L₆.snd_bracket, map_one, mul_one, L₆.snd_zero] at hsnd
    have hk3 : (k : ZMod p) * ((k : ZMod p) * (k : ZMod p)) = 0 := hsnd
    rcases mul_eq_zero.mp hk3 with h1 | h2
    · exact hk h1
    · exact hk (mul_self_eq_zero.mp h2)

end Papers.arxiv_2508_17319
