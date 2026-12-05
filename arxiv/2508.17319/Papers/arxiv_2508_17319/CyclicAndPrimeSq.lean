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
public import PaperLib.GroupTheory.Torsion.PrimaryDecomposition
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Leibniz Rings with Cyclic or Order-`p^2` Elementary Abelian Additive Groups

This module formalizes the structural classification of Leibniz rings with cyclic additive group
and with elementary abelian additive group of order `p^2` from `arXiv:2508.17319v1`
(`LRings.tex`), together with the two motivating `p^2`-order examples from the Introduction and
Section 1.

## Main declarations

- `lieRing_isAbelianLeibniz_of_isAddCyclic`, `isAbelianLeibniz_of_isAddCyclic_of_infinite`,
  `isAbelianLeibniz_of_addEquiv_int`: cyclic Lie rings and infinite cyclic Leibniz rings are
  abelian.
- `L₁`, `L₁.instLeftLeibnizRing`, `L₁.isSymmetricLeibniz`, `L₁.not_lie`,
  `L₁.leibnizKernel_eq`, `L₁.derivedIdeal_eq`, `L₁.leftCenter_eq`, `L₁.rightCenter_eq`,
  `L₁.center_eq`: the cyclic `p`-group Leibniz ring model of order `p^m` with `[g, g] = p^(m-s)g`
  (`2 * s ≤ m`).
- `cyclic_pGroup_classification`, `cyclic_finite_primary_decomposition`: classification of
  finite cyclic `p`-group and general finite cyclic Leibniz rings.
- `L₂`, `L₂.instLeftLeibnizRing`, `L₂.isSymmetricLeibniz`, `L₂.not_lie`, `L₂.leibnizKernel_eq`,
  `L₂.derivedIdeal_eq`, `L₂.leftCenter_eq`, `L₂.rightCenter_eq`, `L₂.center_eq`: symmetric
  non-Lie elementary abelian Leibniz ring of order `p^2`.
- `L₃`, `L₃.instLeftLeibnizRing`, `L₃.not_isSymmetricLeibniz`, `L₃.leibnizKernel_eq`,
  `L₃.derivedIdeal_eq`, `L₃.leftCenter_eq`, `L₃.rightCenter_eq`, `L₃.rightCenter_ne_bot`,
  `L₃.center_eq`: left non-symmetric elementary abelian Leibniz ring of order `p^2`.
- `L₂_not_equiv_L₃`, `elemAbelian_pSq_classification`: non-equivalence of `L₂` and `L₃` and
  complete classification of non-Lie Leibniz rings of order `p^2` with exponent `p`.

## Source correspondence

- `LRings.tex` lines 64-67: left-but-not-right Leibniz ring example `L₃`.
- `LRings.tex` lines 131-146: symmetric non-Lie Leibniz ring example `L₂`.
- `LRings.tex` lines 434-488 (Section 2): cyclic Leibniz rings and `L₁`.
- `LRings.tex` lines 489-516 (Section 3): elementary abelian Leibniz rings of order `p^2`.

## Formalization Notes

- `LRings.tex` line 515 states `\zeta^{\mathrm{right}}(L_3) = \langle 0 \rangle`, whereas for
  `[c, c] = [c, d] = d` and `[d, c] = [d, d] = 0`, every `y = u c + v d` satisfies
  `[y, c - d] = u ([c, c] - [c, d]) = 0`. Thus `rightCenter (L₃ p)` equals
  `AddSubgroup.zmultiples ⟨1, -1⟩` (nonzero of order `p`), while `center (L₃ p) = ⊥` still holds.
  Verified by `L₃.rightCenter_eq`, `L₃.rightCenter_ne_bot`, and `L₃.center_eq`.
-/

public section

namespace Papers.arxiv_2508_17319

universe u

/-! ### Section 2: Cyclic Leibniz rings -/

section CyclicLeibnizRings

/-- Every Lie ring whose additive group is cyclic is abelian (`⁅x, y⁆ = 0` for all `x, y`). -/
theorem lieRing_isAbelianLeibniz_of_isAddCyclic {L : Type u} [LieRing L] [IsAddCyclic L] :
    IsAbelianLeibniz L := by
  rw [isAbelianLeibniz_iff]
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := L)
  intro x y
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg x)
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg y)
  rw [LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.lie_zsmul, lie_self, zsmul_zero, zsmul_zero]

/-- Every infinite cyclic left Leibniz ring is abelian (`⁅x, y⁆ = 0` for all `x, y`). -/
theorem isAbelianLeibniz_of_isAddCyclic_of_infinite {L : Type u} [LeftLeibnizRing L]
    [IsAddCyclic L] [Infinite L] : IsAbelianLeibniz L := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := L)
  have htop : AddSubgroup.zmultiples g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  let e : ℤ ≃+ L := intEquivOfZMultiplesEqTop g htop
  have hgg : ⁅g, g⁆ = 0 := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⁅g, g⁆)
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hk.symm
    · have hzero : k • ⁅g, g⁆ = 0 := by
        rw [← LeftLeibnizRing.zsmul_lie, hk, LeftLeibnizRing.lie_self_lie]
      have hmul : k * e.symm ⁅g, g⁆ = 0 := by
        have hs := congrArg e.symm hzero
        simpa [map_zsmul] using hs
      have he0 : e.symm ⁅g, g⁆ = 0 := (mul_eq_zero.mp hmul).resolve_left hk0
      simpa using congrArg e he0
  rw [isAbelianLeibniz_iff]
  intro x y
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg x)
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg y)
  rw [LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.lie_zsmul, hgg, zsmul_zero, zsmul_zero]

/-- Every element of an infinite cyclic left Leibniz ring satisfies `⁅a, a⁆ = 0`. -/
theorem lie_self_eq_zero_of_isAddCyclic_of_infinite {L : Type u} [LeftLeibnizRing L]
    [IsAddCyclic L] [Infinite L] (a : L) : ⁅a, a⁆ = 0 :=
  isAbelianLeibniz_of_isAddCyclic_of_infinite.lie_self a

/-- Every left Leibniz ring additively isomorphic to `ℤ` is abelian. -/
theorem isAbelianLeibniz_of_addEquiv_int {L : Type u} [LeftLeibnizRing L] (e : L ≃+ ℤ) :
    IsAbelianLeibniz L := by
  have _ : IsAddCyclic L := isAddCyclic_of_surjective e.symm.toAddMonoidHom e.symm.surjective
  have _ : Infinite L := e.symm.toEquiv.infinite_iff.mp inferInstance
  exact isAbelianLeibniz_of_isAddCyclic_of_infinite

end CyclicLeibnizRings

/-! ### Concrete cyclic `p`-group model `L₁` -/

/-- Cyclic `p`-group Leibniz ring of order `p ^ m` with generator bracket `[g, g] = p ^ (m - s) g`
and `2 * s ≤ m`. -/
@[ext]
structure L₁ (p m s : ℕ) (hsm : 2 * s ≤ m) where
  /-- Underlying residue class in `ZMod (p ^ m)`. -/
  val : ZMod (p ^ m)

namespace L₁

section BasicOps

variable {p m s : ℕ} {hsm : 2 * s ≤ m}

@[simp] theorem mk_val (x : L₁ p m s hsm) : mk x.val = x := rfl

instance instZero : Zero (L₁ p m s hsm) := ⟨⟨0⟩⟩
instance instAdd : Add (L₁ p m s hsm) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (L₁ p m s hsm) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (L₁ p m s hsm) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[simp] theorem val_zero : (0 : L₁ p m s hsm).val = 0 := rfl
@[simp] theorem val_add (x y : L₁ p m s hsm) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : L₁ p m s hsm) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : L₁ p m s hsm) : (x - y).val = x.val - y.val := rfl

/-- Additive commutative group structure on `L₁ p m s hsm`. -/
instance instAddCommGroup : AddCommGroup (L₁ p m s hsm) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

/-- Additive equivalence between `L₁ p m s hsm` and `ZMod (p ^ m)`. -/
def addEquiv : L₁ p m s hsm ≃+ ZMod (p ^ m) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Definitional formula for `L₁.addEquiv`. -/
theorem addEquiv_def :
    (addEquiv : L₁ p m s hsm ≃+ ZMod (p ^ m)) =
      { toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl } := by
  rfl

@[simp] theorem addEquiv_apply (x : L₁ p m s hsm) : addEquiv x = x.val := by rfl
@[simp] theorem addEquiv_symm_apply (a : ZMod (p ^ m)) :
    (addEquiv : L₁ p m s hsm ≃+ ZMod (p ^ m)).symm a = ⟨a⟩ := by rfl

@[simp] theorem val_nsmul (n : ℕ) (x : L₁ p m s hsm) : (n • x).val = n • x.val :=
  map_nsmul (addEquiv : L₁ p m s hsm ≃+ ZMod (p ^ m)).toAddMonoidHom n x

@[simp] theorem val_zsmul (z : ℤ) (x : L₁ p m s hsm) : (z • x).val = z • x.val :=
  map_zsmul (addEquiv : L₁ p m s hsm ≃+ ZMod (p ^ m)).toAddMonoidHom z x

/-- Finite type instance on `L₁ p m s hsm` when `p ^ m ≠ 0`. -/
instance instFintype [NeZero (p ^ m)] : Fintype (L₁ p m s hsm) :=
  Fintype.ofEquiv (ZMod (p ^ m)) addEquiv.symm.toEquiv

/-- Cardinality of `L₁ p m s hsm`. -/
theorem card_eq : Nat.card (L₁ p m s hsm) = p ^ m := by
  rw [Nat.card_congr addEquiv.toEquiv, Nat.card_zmod]

end BasicOps

section LeibnizStructure

variable {p m s : ℕ} {hsm : 2 * s ≤ m}

/-- Leibniz bracket on `L₁ p m s hsm` given by `[x, y] = x.val * y.val * p ^ (m - s)`. -/
instance instBracket : Bracket (L₁ p m s hsm) (L₁ p m s hsm) :=
  ⟨fun x y ↦ ⟨((x.val.val * y.val.val * p ^ (m - s) : ℕ) : ZMod (p ^ m))⟩⟩

/-- Formula for the underlying residue of a bracket in `L₁ p m s hsm`. -/
@[simp] theorem val_bracket (x y : L₁ p m s hsm) :
    ⁅x, y⁆.val = x.val * y.val * (p ^ (m - s) : ZMod (p ^ m)) := by
  change ((x.val.val * y.val.val * p ^ (m - s) : ℕ) : ZMod (p ^ m)) = _
  rcases eq_or_ne p 0 with rfl | hp0
  · rcases eq_or_ne m 0 with rfl | hm0
    · have _ : Subsingleton (ZMod (0 ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    · have hms : m - s ≠ 0 := by omega
      simp [zero_pow hms]
  · have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp0⟩
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private lemma pow_sub_sq_eq_zero (p m s : ℕ) (hsm : 2 * s ≤ m) :
    ((p ^ (m - s) : ℕ) : ZMod (p ^ m)) ^ 2 = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rcases eq_or_ne m 0 with rfl | hm0
    · have _ : Subsingleton (ZMod (0 ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    · have hms : m - s ≠ 0 := by omega
      simp [zero_pow hms]
  · have hle : m ≤ 2 * (m - s) := by omega
    have hdvd : p ^ m ∣ (p ^ (m - s)) ^ 2 := by
      rw [← pow_mul, mul_comm (m - s) 2]
      exact Nat.pow_dvd_pow p hle
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd

private lemma bracket_bracket_left (x y z : L₁ p m s hsm) : ⁅⁅x, y⁆, z⁆ = 0 := by
  ext
  simp only [val_bracket, val_zero]
  calc
    x.val * y.val * (p ^ (m - s) : ZMod (p ^ m)) * z.val * (p ^ (m - s) : ZMod (p ^ m))
        = x.val * y.val * z.val * (((p ^ (m - s) : ℕ) : ZMod (p ^ m)) ^ 2) := by
          push_cast; ring
    _ = 0 := by rw [pow_sub_sq_eq_zero p m s hsm, mul_zero]

private lemma bracket_bracket_right (x y z : L₁ p m s hsm) : ⁅x, ⁅y, z⁆⁆ = 0 := by
  ext
  simp only [val_bracket, val_zero]
  calc
    x.val * (y.val * z.val * (p ^ (m - s) : ZMod (p ^ m))) * (p ^ (m - s) : ZMod (p ^ m))
        = x.val * y.val * z.val * (((p ^ (m - s) : ℕ) : ZMod (p ^ m)) ^ 2) := by
          push_cast; ring
    _ = 0 := by rw [pow_sub_sq_eq_zero p m s hsm, mul_zero]

/-- Left Leibniz ring instance on `L₁ p m s hsm`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (L₁ p m s hsm) where
  add_lie x y z := by
    ext
    simp only [val_bracket, val_add]
    ring
  lie_add x y z := by
    ext
    simp only [val_bracket, val_add]
    ring
  leibniz_lie x y z := by
    rw [bracket_bracket_right, bracket_bracket_left, bracket_bracket_right, add_zero]

/-- Every `L₁ p m s hsm` is a symmetric Leibniz ring. -/
theorem isSymmetricLeibniz : IsSymmetricLeibniz (L₁ p m s hsm) := by
  rw [isSymmetricLeibniz_iff]
  intro x y z
  rw [bracket_bracket_right, bracket_bracket_left, bracket_bracket_left, sub_zero]

/-- For `1 < p` and `1 ≤ s`, `L₁ p m s hsm` is not a Lie ring. -/
theorem not_lie (hp : 1 < p) (hs : 1 ≤ s) : ∃ a : L₁ p m s hsm, ⁅a, a⁆ ≠ 0 := by
  refine ⟨⟨1⟩, fun h ↦ ?_⟩
  have hval : ((p ^ (m - s) : ℕ) : ZMod (p ^ m)) = 0 := by
    simpa [val_bracket] using congrArg val h
  have hdvd : p ^ m ∣ p ^ (m - s) := (ZMod.natCast_eq_zero_iff _ _).mp hval
  have hpos : 0 < p ^ (m - s) := pow_pos (lt_trans zero_lt_one hp) _
  have hle : p ^ m ≤ p ^ (m - s) := Nat.le_of_dvd hpos hdvd
  have hml : m ≤ m - s := (Nat.pow_le_pow_iff_right hp).mp hle
  omega

/-- The Leibniz kernel of `L₁ p m s hsm` is generated by `p ^ (m - s)`. -/
theorem leibnizKernel_eq :
    leibnizKernel (L₁ p m s hsm) = AddSubgroup.zmultiples ⟨(p ^ (m - s) : ZMod (p ^ m))⟩ := by
  refine le_antisymm ?_ ?_
  · refine leibnizKernel_le_derivedIdeal (L₁ p m s hsm) |>.trans ?_
    rw [derivedIdeal_def, subgroupBracket_le_iff]
    intro x _ y _
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (x.val * y.val)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    ext
    simp only [val_zsmul, zsmul_eq_mul, hk, val_bracket]
  · rw [AddSubgroup.zmultiples_le]
    have hgen :
        (⟨(p ^ (m - s) : ZMod (p ^ m))⟩ : L₁ p m s hsm) =
          ⁅(⟨1⟩ : L₁ p m s hsm), (⟨1⟩ : L₁ p m s hsm)⁆ := by
      ext
      simp [val_bracket]
    rw [hgen]
    exact lie_self_mem_leibnizKernel (⟨1⟩ : L₁ p m s hsm)

/-- The derived ideal of `L₁ p m s hsm` equals its Leibniz kernel, generated by `p ^ (m - s)`. -/
theorem derivedIdeal_eq :
    derivedIdeal (L₁ p m s hsm) = AddSubgroup.zmultiples ⟨(p ^ (m - s) : ZMod (p ^ m))⟩ := by
  refine le_antisymm ?_ ?_
  · rw [derivedIdeal_def, subgroupBracket_le_iff]
    intro x _ y _
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (x.val * y.val)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    ext
    simp only [val_zsmul, zsmul_eq_mul, hk, val_bracket]
  · rw [← leibnizKernel_eq]
    exact leibnizKernel_le_derivedIdeal (L₁ p m s hsm)

private lemma mem_leftCenter_iff_zmultiples (hp : p ≠ 0) (x : L₁ p m s hsm) :
    x ∈ leftCenter (L₁ p m s hsm) ↔ x ∈ AddSubgroup.zmultiples ⟨(p ^ s : ZMod (p ^ m))⟩ := by
  have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp⟩
  rw [mem_leftCenter_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hx
    have hx1 : x.val * (p ^ (m - s) : ZMod (p ^ m)) = 0 := by
      have h := congrArg val (hx ⟨1⟩)
      simpa [val_bracket] using h
    have hnat : ((x.val.val * p ^ (m - s) : ℕ) : ZMod (p ^ m)) = 0 := by
      push_cast
      rwa [ZMod.natCast_zmod_val]
    have hdvd : p ^ m ∣ x.val.val * p ^ (m - s) := (ZMod.natCast_eq_zero_iff _ _).mp hnat
    have hsplit : p ^ m = p ^ s * p ^ (m - s) := by
      rw [← pow_add, add_tsub_cancel_of_le (by omega)]
    have hdvd' : p ^ s * p ^ (m - s) ∣ x.val.val * p ^ (m - s) := hsplit ▸ hdvd
    have hps_dvd : p ^ s ∣ x.val.val :=
      (Nat.mul_dvd_mul_iff_right (pow_pos (Nat.pos_of_ne_zero hp) (m - s))).mp hdvd'
    obtain ⟨k, hk⟩ := hps_dvd
    refine ⟨(k : ℤ), ?_⟩
    ext
    simp only [val_zsmul, zsmul_eq_mul, Int.cast_natCast]
    rw [← ZMod.natCast_zmod_val x.val, hk]
    push_cast
    ring
  · rintro ⟨k, rfl⟩ y
    ext
    simp only [val_bracket, val_zsmul, zsmul_eq_mul, val_zero]
    have hpm : ((p ^ s : ZMod (p ^ m)) * (p ^ (m - s) : ZMod (p ^ m))) = 0 := by
      have hsplit : p ^ s * p ^ (m - s) = p ^ m := by
        rw [← pow_add, add_tsub_cancel_of_le (by omega)]
      have hnat : ((p ^ s * p ^ (m - s) : ℕ) : ZMod (p ^ m)) = 0 := by
        rw [hsplit]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
      push_cast at hnat
      exact hnat
    calc
      (k : ZMod (p ^ m)) * (p ^ s : ZMod (p ^ m)) * y.val * (p ^ (m - s) : ZMod (p ^ m))
          = (k : ZMod (p ^ m)) * y.val *
              ((p ^ s : ZMod (p ^ m)) * (p ^ (m - s) : ZMod (p ^ m))) := by
            ring
      _ = 0 := by rw [hpm, mul_zero]

/-- For `p ≠ 0`, the left center of `L₁ p m s hsm` is generated by `p ^ s`. -/
theorem leftCenter_eq (hp : p ≠ 0) :
    leftCenter (L₁ p m s hsm) = AddSubgroup.zmultiples ⟨(p ^ s : ZMod (p ^ m))⟩ := by
  ext x
  exact mem_leftCenter_iff_zmultiples hp x

/-- For `p ≠ 0`, the right center of `L₁ p m s hsm` equals its left center, generated by
`p ^ s`. -/
theorem rightCenter_eq (hp : p ≠ 0) :
    rightCenter (L₁ p m s hsm) = AddSubgroup.zmultiples ⟨(p ^ s : ZMod (p ^ m))⟩ := by
  rw [← leftCenter_eq hp]
  ext x
  simp only [mem_rightCenter_iff, mem_leftCenter_iff]
  constructor
  · intro hx y
    have hy := hx y
    ext
    simpa [val_bracket, mul_comm x.val y.val] using congrArg val hy
  · intro hx y
    have hy := hx y
    ext
    simpa [val_bracket, mul_comm y.val x.val] using congrArg val hy

/-- For `p ≠ 0`, the two-sided center of `L₁ p m s hsm` is generated by `p ^ s`. -/
theorem center_eq (hp : p ≠ 0) :
    center (L₁ p m s hsm) = AddSubgroup.zmultiples ⟨(p ^ s : ZMod (p ^ m))⟩ := by
  rw [center_eq_leftCenter_inf_rightCenter, leftCenter_eq hp, rightCenter_eq hp, inf_idem]

end LeibnizStructure

end L₁

/-! ### Classification of finite cyclic `p`-group and finite cyclic Leibniz rings -/

section CyclicClassification

/-- Every non-Lie left Leibniz ring whose additive group is cyclic of prime-power order `p ^ m`
is isomorphic to `L₁ p m s hsm` for some `1 ≤ s` with `2 * s ≤ m`. -/
theorem cyclic_pGroup_classification {L : Type u} [LeftLeibnizRing L] {p m : ℕ}
    (hp : p.Prime) (e : L ≃+ ZMod (p ^ m)) (hnonlie : ∃ x : L, ⁅x, x⁆ ≠ 0) :
    ∃ (s : ℕ) (_ : 1 ≤ s) (hsm : 2 * s ≤ m), Nonempty (LeibnizEquiv ℤ L (L₁ p m s hsm)) := by
  have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let g : L := e.symm 1
  have hg_gen : ∀ x : L, x = (e x).val • g := fun x ↦ by
    apply e.injective
    simp only [g, map_nsmul, e.apply_symm_apply, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hgg_ne : ⁅g, g⁆ ≠ 0 := by
    intro h0
    rcases hnonlie with ⟨x, hx⟩
    rw [hg_gen x, LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul, h0, nsmul_zero,
      nsmul_zero] at hx
    exact hx rfl
  have hpm_smul : (p ^ m) • ⁅g, g⁆ = 0 := by
    apply e.injective
    simp only [map_nsmul, map_zero, nsmul_eq_mul]
    rw [ZMod.natCast_self, zero_mul]
  have hord_dvd : addOrderOf ⁅g, g⁆ ∣ p ^ m := addOrderOf_dvd_of_nsmul_eq_zero hpm_smul
  obtain ⟨s, hsm_le, hs_ord⟩ := (Nat.dvd_prime_pow hp).mp hord_dvd
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    rw [hs_eq, pow_zero] at hs_ord
    exact hgg_ne (AddMonoid.addOrderOf_eq_one_iff.mp hs_ord)
  let c : ℕ := (e ⁅g, g⁆).val
  have hgg_c : ⁅g, g⁆ = c • g := hg_gen ⁅g, g⁆
  have hps_c : (p ^ s) • e ⁅g, g⁆ = 0 := by
    rw [← map_nsmul, ← hs_ord, addOrderOf_nsmul_eq_zero, map_zero]
  have hpm_dvd_psc : p ^ m ∣ p ^ s * c := by
    have hnat : ((p ^ s * c : ℕ) : ZMod (p ^ m)) = 0 := by
      push_cast
      simpa [c, nsmul_eq_mul, ZMod.natCast_zmod_val] using hps_c
    exact (ZMod.natCast_eq_zero_iff _ _).mp hnat
  have hsplit : p ^ m = p ^ s * p ^ (m - s) := by
    rw [← pow_add, add_tsub_cancel_of_le hsm_le]
  have hpms_dvd_c : p ^ (m - s) ∣ c := by
    rw [hsplit] at hpm_dvd_psc
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos s)).mp hpm_dvd_psc
  obtain ⟨u, hu⟩ := hpms_dvd_c
  have hpu_ndvd : ¬ p ∣ u := by
    rintro ⟨u', rfl⟩
    have hpow_mul : p ^ (s - 1) * c = p ^ m * u' := by
      calc
        p ^ (s - 1) * c = p ^ (s - 1) * (p ^ (m - s) * (p * u')) := by rw [hu]
        _ = (p ^ (s - 1) * p * p ^ (m - s)) * u' := by ring
        _ = (p ^ s * p ^ (m - s)) * u' := by
          have : p ^ (s - 1) * p = p ^ s := by
            rw [← pow_succ, Nat.sub_add_cancel hs_pos]
          rw [this]
        _ = p ^ m * u' := by rw [hsplit]
    have hzero : (p ^ (s - 1)) • ⁅g, g⁆ = 0 := by
      apply e.injective
      simp only [map_nsmul, map_zero, nsmul_eq_mul]
      have hc_eq : e ⁅g, g⁆ = (c : ZMod (p ^ m)) := (ZMod.natCast_zmod_val (e ⁅g, g⁆)).symm
      rw [hc_eq, ← Nat.cast_mul, hpow_mul]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _)
    have hdvd_prev : p ^ s ∣ p ^ (s - 1) := by
      rw [← hs_ord]
      exact addOrderOf_dvd_of_nsmul_eq_zero hzero
    have hle_prev : s ≤ s - 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd_prev
    omega
  have hcop_u : Nat.Coprime u (p ^ s) := (hp.coprime_iff_not_dvd.mpr hpu_ndvd).symm.pow_right s
  have hc_zero : c • ⁅g, g⁆ = 0 := by
    rw [← LeftLeibnizRing.nsmul_lie, ← hgg_c, LeftLeibnizRing.lie_self_lie]
  have hps_dvd_c : p ^ s ∣ c := by
    rw [← hs_ord]
    exact addOrderOf_dvd_of_nsmul_eq_zero hc_zero
  have hps_dvd_pms : p ^ s ∣ p ^ (m - s) := by
    rw [hu] at hps_dvd_c
    exact hcop_u.symm.dvd_of_dvd_mul_right hps_dvd_c
  have hsm : 2 * s ≤ m := by
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hps_dvd_pms
    omega
  have _ : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  let uInv : (ZMod (p ^ s))ˣ := (ZMod.unitOfCoprime u hcop_u)⁻¹
  let r : ℕ := (uInv : ZMod (p ^ s)).val
  have hru_mod : ((r * u : ℕ) : ZMod (p ^ s)) = 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    have hmul : (uInv : ZMod (p ^ s)) * (ZMod.unitOfCoprime u hcop_u : ZMod (p ^ s)) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simpa [ZMod.coe_unitOfCoprime] using hmul
  have hp_ndvd_r : ¬ p ∣ r := by
    intro hpr
    have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by omega : s ≠ 0)) (ZMod p)) hru_mod
    simp only [map_natCast, map_one] at hcast
    have hzero : ((r * u : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_left hpr u)
    rw [hzero] at hcast
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp hcast.symm)
  have hcop_r : Nat.Coprime r (p ^ m) := (hp.coprime_iff_not_dvd.mpr hp_ndvd_r).symm.pow_right m
  let ur : (ZMod (p ^ m))ˣ := ZMod.unitOfCoprime r hcop_r
  have hcong : ((r * r * u * p ^ (m - s) : ℕ) : ZMod (p ^ m)) =
      ((r * p ^ (m - s) : ℕ) : ZMod (p ^ m)) := by
    have hps_dvd_int : (p ^ s : ℤ) ∣ ((r : ℤ) * u - 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [← Nat.cast_mul, hru_mod, sub_self]
    have hpm_dvd_int : (p ^ m : ℤ) ∣ ((r : ℤ) * r * u * p ^ (m - s) - r * p ^ (m - s)) := by
      have hid : (r : ℤ) * r * u * p ^ (m - s) - r * p ^ (m - s) =
          (r : ℤ) * p ^ (m - s) * ((r : ℤ) * u - 1) := by ring
      have hsplit_int : (p ^ m : ℤ) = (p ^ s : ℤ) * (p ^ (m - s) : ℤ) := by
        exact_mod_cast hsplit
      rw [hid, hsplit_int]
      rw [mul_comm (p ^ s : ℤ) (p ^ (m - s) : ℤ)]
      exact mul_dvd_mul (dvd_mul_left _ _) hps_dvd_int
    have hsub0 : (((r * r * u * p ^ (m - s) : ℕ) : ZMod (p ^ m)) -
        ((r * p ^ (m - s) : ℕ) : ZMod (p ^ m))) = 0 := by
      have hz : (((r : ℤ) * r * u * p ^ (m - s) - r * p ^ (m - s) : ℤ) : ZMod (p ^ m)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpm_dvd_int
      push_cast at hz ⊢
      exact hz
    exact sub_eq_zero.mp hsub0
  let ψAdd : L₁ p m s hsm ≃+ L :=
    { toFun := fun x ↦ e.symm (x.val * (ur : ZMod (p ^ m)))
      invFun := fun y ↦ ⟨e y * ((ur⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))⟩
      left_inv := fun x ↦ by
        ext
        simp [mul_assoc, ← Units.val_mul]
      right_inv := fun y ↦ by
        apply e.injective
        simp [mul_assoc, ← Units.val_mul]
      map_add' := fun x₁ x₂ ↦ by
        simp [add_mul] }
  have hψ_nat : ∀ n : ℕ, ψAdd ⟨(n : ZMod (p ^ m))⟩ = n • (r • g) := fun n ↦ by
    apply e.injective
    simp only [ψAdd, AddEquiv.coe_mk, Equiv.coe_fn_mk, e.apply_symm_apply, map_nsmul,
      nsmul_eq_mul, g, mul_one, ur, ZMod.coe_unitOfCoprime]
  have hψ_lie : ∀ x y : L₁ p m s hsm, ψAdd ⁅x, y⁆ = ⁅ψAdd x, ψAdd y⁆ := fun x y ↦ by
    have hx : ψAdd x = x.val.val • (r • g) := by
      rw [← hψ_nat x.val.val]
      congr 1
      ext
      exact (ZMod.natCast_zmod_val x.val).symm
    have hy : ψAdd y = y.val.val • (r • g) := by
      rw [← hψ_nat y.val.val]
      congr 1
      ext
      exact (ZMod.natCast_zmod_val y.val).symm
    rw [hx, hy, LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul,
      LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul, hgg_c]
    have hcoeff :
        x.val.val • y.val.val • r • r • (c • g) =
          (x.val.val * y.val.val * (r * r * u * p ^ (m - s))) • g := by
      rw [hu]
      simp only [← mul_nsmul]
      congr 1
      ring
    rw [hcoeff]
    apply e.injective
    simp only [ψAdd, AddEquiv.coe_mk, Equiv.coe_fn_mk, e.apply_symm_apply, map_nsmul,
      nsmul_eq_mul, g, mul_one, L₁.val_bracket]
    have hnat_mul : ((x.val.val * y.val.val * (r * r * u * p ^ (m - s)) : ℕ) : ZMod (p ^ m)) =
        x.val * y.val * ((r * r * u * p ^ (m - s) : ℕ) : ZMod (p ^ m)) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hnat_mul, hcong]
    push_cast
    simp only [ur, ZMod.coe_unitOfCoprime]
    ring
  let ψ : LeibnizEquiv ℤ (L₁ p m s hsm) L :=
    { toLinearEquiv := ψAdd.toIntLinearEquiv
      map_lie' := hψ_lie }
  exact ⟨s, hs_pos, hsm, ⟨ψ.symm⟩⟩

private lemma isIdeal_primaryComponent (L : Type u) [LeftLeibnizRing L] (p : ℕ) :
    IsIdeal (AddCommGroup.primaryComponent L p) := by
  rw [isIdeal_iff_forall]
  intro x a ⟨k, hk⟩
  refine ⟨⟨k, ?_⟩, ⟨k, ?_⟩⟩
  · rw [← LeftLeibnizRing.lie_nsmul, hk, LeftLeibnizRing.lie_zero]
  · rw [← LeftLeibnizRing.nsmul_lie, hk, LeftLeibnizRing.zero_lie]

/-- Elements in distinct primary components of a left Leibniz ring annihilate each other. -/
theorem lie_eq_zero_of_mem_primaryComponent_ne {L : Type u} [LeftLeibnizRing L] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b : L}
    (ha : a ∈ AddCommGroup.primaryComponent L p)
    (hb : b ∈ AddCommGroup.primaryComponent L q) : ⁅a, b⁆ = 0 := by
  rcases ha with ⟨ka, hka⟩
  rcases hb with ⟨kb, hkb⟩
  have hpa : p ^ ka • ⁅a, b⁆ = 0 := by
    rw [← LeftLeibnizRing.nsmul_lie, hka, LeftLeibnizRing.zero_lie]
  have hqb : q ^ kb • ⁅a, b⁆ = 0 := by
    rw [← LeftLeibnizRing.lie_nsmul, hkb, LeftLeibnizRing.lie_zero]
  have hcop : Nat.Coprime (p ^ ka) (q ^ kb) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow ka kb
  exact AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime hpa hqb hcop)

/-- Every `p`-primary component of a finite cyclic left Leibniz ring is either abelian or
isomorphic to `L₁ p m s hsm` for some `1 ≤ s` with `2 * s ≤ m`. -/
theorem primaryComponent_cyclic_classification {L : Type u} [LeftLeibnizRing L] [IsAddCyclic L]
    [Finite L] {p : ℕ} (hp : p.Prime) :
    let _ : LeftLeibnizRing (AddCommGroup.primaryComponent L p) :=
      { bracket := fun a b ↦ ⟨⁅a.1, b.1⁆, by
          obtain ⟨k, hk⟩ := a.2
          exact ⟨k, by rw [← LeftLeibnizRing.nsmul_lie, hk, LeftLeibnizRing.zero_lie]⟩⟩
        add_lie := fun _ _ _ ↦ Subtype.ext (LeftLeibnizRing.add_lie _ _ _)
        lie_add := fun _ _ _ ↦ Subtype.ext (LeftLeibnizRing.lie_add _ _ _)
        leibniz_lie := fun _ _ _ ↦ Subtype.ext (LeftLeibnizRing.leibniz_lie _ _ _) }
    IsAbelianLeibniz (AddCommGroup.primaryComponent L p) ∨
      ∃ (m s : ℕ) (_ : 1 ≤ s) (hsm : 2 * s ≤ m),
        Nonempty (LeibnizEquiv ℤ (AddCommGroup.primaryComponent L p) (L₁ p m s hsm)) := by
  let _ : LeftLeibnizRing (AddCommGroup.primaryComponent L p) :=
    { bracket := fun a b ↦ ⟨⁅a.1, b.1⁆, by
        obtain ⟨k, hk⟩ := a.2
        exact ⟨k, by rw [← LeftLeibnizRing.nsmul_lie, hk, LeftLeibnizRing.zero_lie]⟩⟩
      add_lie := fun _ _ _ ↦ Subtype.ext (LeftLeibnizRing.add_lie _ _ _)
      lie_add := fun _ _ _ ↦ Subtype.ext (LeftLeibnizRing.lie_add _ _ _)
      leibniz_lie := fun _ _ _ ↦ Subtype.ext (LeftLeibnizRing.leibniz_lie _ _ _) }
  by_cases hlie : ∃ x : AddCommGroup.primaryComponent L p, ⁅x, x⁆ ≠ 0
  · right
    have _ : Fact p.Prime := ⟨hp⟩
    have hpg : IsAddPGroup p (AddCommGroup.primaryComponent L p) := fun x ↦ by
      obtain ⟨k, hk⟩ := x.2
      exact ⟨k, Subtype.ext hk⟩
    obtain ⟨m, hm⟩ := IsAddPGroup.exists_card_eq hpg
    have hcyc : IsAddCyclic (AddCommGroup.primaryComponent L p) := inferInstance
    have eZMod : ZMod (Nat.card (AddCommGroup.primaryComponent L p)) ≃+
        AddCommGroup.primaryComponent L p := zmodAddCyclicAddEquiv hcyc
    rw [hm] at eZMod
    exact ⟨m, cyclic_pGroup_classification hp eZMod.symm hlie⟩
  · left
    push Not at hlie
    rw [isAbelianLeibniz_iff]
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := AddCommGroup.primaryComponent L p)
    intro x y
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg x)
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg y)
    rw [LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.lie_zsmul, hlie g, zsmul_zero, zsmul_zero]

/-- Primary decomposition of a finite cyclic left Leibniz ring: `L` is the internal direct sum
of its primary components, each component is a cyclic `p`-group ideal (either abelian or
isomorphic to `L₁ p m s hsm`), and distinct primary components annihilate each other. -/
theorem cyclic_finite_primary_decomposition {L : Type u} [LeftLeibnizRing L] [IsAddCyclic L]
    [Finite L] :
    DirectSum.IsInternal (fun p : Nat.Primes ↦ AddCommGroup.primaryComponent L p.1) ∧
      (∀ p : ℕ, p.Prime →
        IsIdeal (AddCommGroup.primaryComponent L p) ∧
        IsAddCyclic (AddCommGroup.primaryComponent L p) ∧
        IsAddPGroup p (AddCommGroup.primaryComponent L p)) ∧
      (∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q →
        ∀ a ∈ AddCommGroup.primaryComponent L p,
        ∀ b ∈ AddCommGroup.primaryComponent L q, ⁅a, b⁆ = 0) ∧
      (∀ {p : ℕ}, p.Prime →
        let _ : LeftLeibnizRing (AddCommGroup.primaryComponent L p) :=
          { bracket := fun a b ↦ ⟨⁅a.1, b.1⁆, by
              obtain ⟨k, hk⟩ := a.2
              exact ⟨k, by rw [← LeftLeibnizRing.nsmul_lie, hk, LeftLeibnizRing.zero_lie]⟩⟩
            add_lie := fun _ _ _ ↦ Subtype.ext (LeftLeibnizRing.add_lie _ _ _)
            lie_add := fun _ _ _ ↦ Subtype.ext (LeftLeibnizRing.lie_add _ _ _)
            leibniz_lie := fun _ _ _ ↦ Subtype.ext (LeftLeibnizRing.leibniz_lie _ _ _) }
        IsAbelianLeibniz (AddCommGroup.primaryComponent L p) ∨
          ∃ (m s : ℕ) (_ : 1 ≤ s) (hsm : 2 * s ≤ m),
            Nonempty (LeibnizEquiv ℤ (AddCommGroup.primaryComponent L p) (L₁ p m s hsm))) := by
  refine ⟨?_, ?_, fun hp hq hpq a ha b hb ↦ ?_, fun hp ↦ ?_⟩
  · have hbij := (isAddTorsion_of_finite (G := L)).primaryDirectSumEquiv.bijective
    exact hbij
  · intro p _
    refine ⟨isIdeal_primaryComponent L p, inferInstance, fun x ↦ ?_⟩
    obtain ⟨k, hk⟩ := x.2
    exact ⟨k, Subtype.ext hk⟩
  · exact lie_eq_zero_of_mem_primaryComponent_ne hp hq hpq ha hb
  · exact primaryComponent_cyclic_classification hp

end CyclicClassification

/-! ### Section 3 (plus Intro & Sec 1): Order-`p^2` elementary abelian Leibniz rings -/

/-- Symmetric non-Lie Leibniz ring `L₂ p` with additive group `ZMod p × ZMod p` and bracket
`[x, y] = (0, x.1 * y.1)`. -/
@[ext]
structure L₂ (p : ℕ) where
  /-- First coordinate (`a`-component). -/
  fst : ZMod p
  /-- Second coordinate (`b`-component). -/
  snd : ZMod p

namespace L₂

section BasicOps

variable {p : ℕ}

@[simp] theorem mk_fst_snd (x : L₂ p) : mk x.fst x.snd = x := rfl

instance instZero : Zero (L₂ p) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (L₂ p) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (L₂ p) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (L₂ p) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

@[simp] theorem fst_zero : (0 : L₂ p).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : L₂ p).snd = 0 := rfl
@[simp] theorem fst_add (x y : L₂ p) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : L₂ p) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : L₂ p) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : L₂ p) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_sub (x y : L₂ p) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem snd_sub (x y : L₂ p) : (x - y).snd = x.snd - y.snd := rfl

/-- Additive commutative group structure on `L₂ p`. -/
instance instAddCommGroup : AddCommGroup (L₂ p) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Additive equivalence between `L₂ p` and `ZMod p × ZMod p`. -/
def addEquiv : L₂ p ≃+ ZMod p × ZMod p where
  toFun x := (x.fst, x.snd)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Definitional formula for `L₂.addEquiv`. -/
theorem addEquiv_def :
    (addEquiv : L₂ p ≃+ ZMod p × ZMod p) =
      { toFun := fun x ↦ (x.fst, x.snd), invFun := fun v ↦ ⟨v.1, v.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } := by
  rfl

@[simp] theorem addEquiv_apply (x : L₂ p) : addEquiv x = (x.fst, x.snd) := by rfl
@[simp] theorem addEquiv_symm_apply (v : ZMod p × ZMod p) : addEquiv.symm v = ⟨v.1, v.2⟩ := by rfl

@[simp] theorem fst_nsmul (n : ℕ) (x : L₂ p) : (n • x).fst = n • x.fst :=
  congrArg Prod.fst (map_nsmul (addEquiv : L₂ p ≃+ ZMod p × ZMod p).toAddMonoidHom n x)

@[simp] theorem snd_nsmul (n : ℕ) (x : L₂ p) : (n • x).snd = n • x.snd :=
  congrArg Prod.snd (map_nsmul (addEquiv : L₂ p ≃+ ZMod p × ZMod p).toAddMonoidHom n x)

@[simp] theorem fst_zsmul (z : ℤ) (x : L₂ p) : (z • x).fst = z • x.fst :=
  congrArg Prod.fst (map_zsmul (addEquiv : L₂ p ≃+ ZMod p × ZMod p).toAddMonoidHom z x)

@[simp] theorem snd_zsmul (z : ℤ) (x : L₂ p) : (z • x).snd = z • x.snd :=
  congrArg Prod.snd (map_zsmul (addEquiv : L₂ p ≃+ ZMod p × ZMod p).toAddMonoidHom z x)

/-- Finite type instance on `L₂ p` when `p ≠ 0`. -/
instance instFintype [NeZero p] : Fintype (L₂ p) :=
  Fintype.ofEquiv (ZMod p × ZMod p) addEquiv.symm.toEquiv

/-- Cardinality of `L₂ p`. -/
theorem card_eq : Nat.card (L₂ p) = p * p := by
  rw [Nat.card_congr addEquiv.toEquiv, Nat.card_prod, Nat.card_zmod]

end BasicOps

section LeibnizStructure

variable {p : ℕ}

/-- Leibniz bracket on `L₂ p` defined by `[x, y] = ⟨0, x.fst * y.fst⟩`. -/
instance instBracket : Bracket (L₂ p) (L₂ p) := ⟨fun x y ↦ ⟨0, x.fst * y.fst⟩⟩

@[simp] theorem fst_bracket (x y : L₂ p) : ⁅x, y⁆.fst = 0 := rfl
@[simp] theorem snd_bracket (x y : L₂ p) : ⁅x, y⁆.snd = x.fst * y.fst := rfl

/-- Left Leibniz ring instance on `L₂ p`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (L₂ p) where
  add_lie x y z := by ext <;> simp [add_mul]
  lie_add x y z := by ext <;> simp [mul_add]
  leibniz_lie x y z := by ext <;> simp

/-- `L₂ p` is a symmetric Leibniz ring. -/
theorem isSymmetricLeibniz : IsSymmetricLeibniz (L₂ p) := by
  rw [isSymmetricLeibniz_iff]
  intro x y z
  ext <;> simp

/-- For `1 < p`, `L₂ p` is not a Lie ring. -/
theorem not_lie (hp : 1 < p) : ∃ a : L₂ p, ⁅a, a⁆ ≠ 0 := by
  refine ⟨⟨1, 0⟩, fun h ↦ ?_⟩
  have h1 : (1 : ZMod p) = 0 := by simpa using congrArg snd h
  exact hp.ne' (ZMod.one_eq_zero_iff.mp h1)

/-- The Leibniz kernel of `L₂ p` is `⟨0, 1⟩`. -/
theorem leibnizKernel_eq : leibnizKernel (L₂ p) = AddSubgroup.zmultiples ⟨0, 1⟩ := by
  refine le_antisymm ?_ ?_
  · refine leibnizKernel_le_derivedIdeal (L₂ p) |>.trans ?_
    rw [derivedIdeal_def, subgroupBracket_le_iff]
    intro x _ y _
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (x.fst * y.fst)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    ext <;> simp [zsmul_eq_mul, hk]
  · rw [AddSubgroup.zmultiples_le]
    have hgen : (⟨0, 1⟩ : L₂ p) = ⁅(⟨1, 0⟩ : L₂ p), (⟨1, 0⟩ : L₂ p)⁆ := by ext <;> simp
    rw [hgen]
    exact lie_self_mem_leibnizKernel (⟨1, 0⟩ : L₂ p)

/-- The derived ideal of `L₂ p` is `⟨0, 1⟩`. -/
theorem derivedIdeal_eq : derivedIdeal (L₂ p) = AddSubgroup.zmultiples ⟨0, 1⟩ := by
  refine le_antisymm ?_ ?_
  · rw [derivedIdeal_def, subgroupBracket_le_iff]
    intro x _ y _
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (x.fst * y.fst)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    ext <;> simp [zsmul_eq_mul, hk]
  · rw [← leibnizKernel_eq]
    exact leibnizKernel_le_derivedIdeal (L₂ p)

private lemma mem_zmultiples_e2_iff (x : L₂ p) :
    x ∈ AddSubgroup.zmultiples (⟨0, 1⟩ : L₂ p) ↔ x.fst = 0 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · intro hx
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.snd
    refine ⟨k, ?_⟩
    ext
    · simp [hx]
    · simp [zsmul_eq_mul, hk]

/-- The left center of `L₂ p` is `⟨0, 1⟩`. -/
theorem leftCenter_eq : leftCenter (L₂ p) = AddSubgroup.zmultiples ⟨0, 1⟩ := by
  ext x
  rw [mem_leftCenter_iff, mem_zmultiples_e2_iff]
  constructor
  · intro hx
    have h := congrArg snd (hx ⟨1, 0⟩)
    simpa using h
  · intro hx y
    ext <;> simp [hx]

/-- The right center of `L₂ p` is `⟨0, 1⟩`. -/
theorem rightCenter_eq : rightCenter (L₂ p) = AddSubgroup.zmultiples ⟨0, 1⟩ := by
  ext x
  rw [mem_rightCenter_iff, mem_zmultiples_e2_iff]
  constructor
  · intro hx
    have h := congrArg snd (hx ⟨1, 0⟩)
    simpa using h
  · intro hx y
    ext <;> simp [hx]

/-- The center of `L₂ p` is `⟨0, 1⟩`. -/
theorem center_eq : center (L₂ p) = AddSubgroup.zmultiples ⟨0, 1⟩ := by
  rw [center_eq_leftCenter_inf_rightCenter, leftCenter_eq, rightCenter_eq, inf_idem]

end LeibnizStructure

end L₂

/-- Left-but-not-right Leibniz ring `L₃ p` with additive group `ZMod p × ZMod p` and bracket
`[x, y] = (0, x.1 * (y.1 + y.2))`. -/
@[ext]
structure L₃ (p : ℕ) where
  /-- First coordinate (`c`-component). -/
  fst : ZMod p
  /-- Second coordinate (`d`-component). -/
  snd : ZMod p

namespace L₃

section BasicOps

variable {p : ℕ}

@[simp] theorem mk_fst_snd (x : L₃ p) : mk x.fst x.snd = x := rfl

instance instZero : Zero (L₃ p) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (L₃ p) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (L₃ p) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (L₃ p) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

@[simp] theorem fst_zero : (0 : L₃ p).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : L₃ p).snd = 0 := rfl
@[simp] theorem fst_add (x y : L₃ p) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : L₃ p) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : L₃ p) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : L₃ p) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_sub (x y : L₃ p) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem snd_sub (x y : L₃ p) : (x - y).snd = x.snd - y.snd := rfl

/-- Additive commutative group structure on `L₃ p`. -/
instance instAddCommGroup : AddCommGroup (L₃ p) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Additive equivalence between `L₃ p` and `ZMod p × ZMod p`. -/
def addEquiv : L₃ p ≃+ ZMod p × ZMod p where
  toFun x := (x.fst, x.snd)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Definitional formula for `L₃.addEquiv`. -/
theorem addEquiv_def :
    (addEquiv : L₃ p ≃+ ZMod p × ZMod p) =
      { toFun := fun x ↦ (x.fst, x.snd), invFun := fun v ↦ ⟨v.1, v.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } := by
  rfl

@[simp] theorem addEquiv_apply (x : L₃ p) : addEquiv x = (x.fst, x.snd) := by rfl
@[simp] theorem addEquiv_symm_apply (v : ZMod p × ZMod p) : addEquiv.symm v = ⟨v.1, v.2⟩ := by rfl

@[simp] theorem fst_nsmul (n : ℕ) (x : L₃ p) : (n • x).fst = n • x.fst :=
  congrArg Prod.fst (map_nsmul (addEquiv : L₃ p ≃+ ZMod p × ZMod p).toAddMonoidHom n x)

@[simp] theorem snd_nsmul (n : ℕ) (x : L₃ p) : (n • x).snd = n • x.snd :=
  congrArg Prod.snd (map_nsmul (addEquiv : L₃ p ≃+ ZMod p × ZMod p).toAddMonoidHom n x)

@[simp] theorem fst_zsmul (z : ℤ) (x : L₃ p) : (z • x).fst = z • x.fst :=
  congrArg Prod.fst (map_zsmul (addEquiv : L₃ p ≃+ ZMod p × ZMod p).toAddMonoidHom z x)

@[simp] theorem snd_zsmul (z : ℤ) (x : L₃ p) : (z • x).snd = z • x.snd :=
  congrArg Prod.snd (map_zsmul (addEquiv : L₃ p ≃+ ZMod p × ZMod p).toAddMonoidHom z x)

/-- Finite type instance on `L₃ p` when `p ≠ 0`. -/
instance instFintype [NeZero p] : Fintype (L₃ p) :=
  Fintype.ofEquiv (ZMod p × ZMod p) addEquiv.symm.toEquiv

/-- Cardinality of `L₃ p`. -/
theorem card_eq : Nat.card (L₃ p) = p * p := by
  rw [Nat.card_congr addEquiv.toEquiv, Nat.card_prod, Nat.card_zmod]

end BasicOps

section LeibnizStructure

variable {p : ℕ}

/-- Leibniz bracket on `L₃ p` defined by `[x, y] = ⟨0, x.fst * (y.fst + y.snd)⟩`. -/
instance instBracket : Bracket (L₃ p) (L₃ p) := ⟨fun x y ↦ ⟨0, x.fst * (y.fst + y.snd)⟩⟩

@[simp] theorem fst_bracket (x y : L₃ p) : ⁅x, y⁆.fst = 0 := rfl
@[simp] theorem snd_bracket (x y : L₃ p) : ⁅x, y⁆.snd = x.fst * (y.fst + y.snd) := rfl

/-- Left Leibniz ring instance on `L₃ p`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (L₃ p) where
  add_lie x y z := by ext <;> simp [add_mul]
  lie_add x y z := by ext <;> simp; ring
  leibniz_lie x y z := by ext <;> simp; ring

/-- For `1 < p`, `L₃ p` is not a Lie ring. -/
theorem not_lie (hp : 1 < p) : ∃ a : L₃ p, ⁅a, a⁆ ≠ 0 := by
  refine ⟨⟨1, 0⟩, fun h ↦ ?_⟩
  have h1 : (1 : ZMod p) = 0 := by simpa using congrArg snd h
  exact hp.ne' (ZMod.one_eq_zero_iff.mp h1)

/-- Explicit witness in `L₃ p` showing failure of the right Leibniz identity for `1 < p`. -/
theorem bracket_bracket_ne_rightLeibniz (hp : 1 < p) :
    ⁅⁅(⟨1, 0⟩ : L₃ p), (⟨1, 0⟩ : L₃ p)⁆, (⟨1, 0⟩ : L₃ p)⁆ ≠
      ⁅⁅(⟨1, 0⟩ : L₃ p), (⟨1, 0⟩ : L₃ p)⁆, (⟨1, 0⟩ : L₃ p)⁆ +
        ⁅(⟨1, 0⟩ : L₃ p), ⁅(⟨1, 0⟩ : L₃ p), (⟨1, 0⟩ : L₃ p)⁆⁆ := by
  intro h
  have h1 : (0 : ZMod p) = 1 := by simpa using congrArg snd h
  exact hp.ne' (ZMod.one_eq_zero_iff.mp h1.symm)

/-- For `1 < p`, `L₃ p` is not a symmetric Leibniz ring. -/
theorem not_isSymmetricLeibniz (hp : 1 < p) : ¬ IsSymmetricLeibniz (L₃ p) := by
  rw [isSymmetricLeibniz_iff]
  intro hsym
  have h := hsym ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩
  have h1 : (1 : ZMod p) = 0 := by simpa using congrArg snd h
  exact hp.ne' (ZMod.one_eq_zero_iff.mp h1)

/-- The Leibniz kernel of `L₃ p` is `⟨0, 1⟩`. -/
theorem leibnizKernel_eq : leibnizKernel (L₃ p) = AddSubgroup.zmultiples ⟨0, 1⟩ := by
  refine le_antisymm ?_ ?_
  · refine leibnizKernel_le_derivedIdeal (L₃ p) |>.trans ?_
    rw [derivedIdeal_def, subgroupBracket_le_iff]
    intro x _ y _
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (x.fst * (y.fst + y.snd))
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    ext <;> simp [zsmul_eq_mul, hk]
  · rw [AddSubgroup.zmultiples_le]
    have hgen : (⟨0, 1⟩ : L₃ p) = ⁅(⟨1, 0⟩ : L₃ p), (⟨1, 0⟩ : L₃ p)⁆ := by ext <;> simp
    rw [hgen]
    exact lie_self_mem_leibnizKernel (⟨1, 0⟩ : L₃ p)

/-- The derived ideal of `L₃ p` is `⟨0, 1⟩`. -/
theorem derivedIdeal_eq : derivedIdeal (L₃ p) = AddSubgroup.zmultiples ⟨0, 1⟩ := by
  refine le_antisymm ?_ ?_
  · rw [derivedIdeal_def, subgroupBracket_le_iff]
    intro x _ y _
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (x.fst * (y.fst + y.snd))
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    ext <;> simp [zsmul_eq_mul, hk]
  · rw [← leibnizKernel_eq]
    exact leibnizKernel_le_derivedIdeal (L₃ p)

private lemma mem_zmultiples_e2_iff (x : L₃ p) :
    x ∈ AddSubgroup.zmultiples (⟨0, 1⟩ : L₃ p) ↔ x.fst = 0 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · intro hx
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.snd
    refine ⟨k, ?_⟩
    ext
    · simp [hx]
    · simp [zsmul_eq_mul, hk]

/-- The left center of `L₃ p` is `⟨0, 1⟩`. -/
theorem leftCenter_eq : leftCenter (L₃ p) = AddSubgroup.zmultiples ⟨0, 1⟩ := by
  ext x
  rw [mem_leftCenter_iff, mem_zmultiples_e2_iff]
  constructor
  · intro hx
    have h := congrArg snd (hx ⟨1, 0⟩)
    simpa using h
  · intro hx y
    ext <;> simp [hx]

/-- The element `⟨1, -1⟩` lies in the right center of `L₃ p`. -/
theorem mem_rightCenter_one_neg_one : (⟨1, -1⟩ : L₃ p) ∈ rightCenter (L₃ p) := by
  rw [mem_rightCenter_iff]
  intro y
  ext <;> simp

/-- For `1 < p`, `⟨1, -1⟩` is nonzero in `L₃ p`. -/
theorem one_neg_one_ne_zero (hp : 1 < p) : (⟨1, -1⟩ : L₃ p) ≠ 0 := by
  intro h
  have h1 : (1 : ZMod p) = 0 := congrArg fst h
  exact hp.ne' (ZMod.one_eq_zero_iff.mp h1)

/-- The right center of `L₃ p` equals `AddSubgroup.zmultiples ⟨1, -1⟩`. -/
theorem rightCenter_eq : rightCenter (L₃ p) = AddSubgroup.zmultiples ⟨1, -1⟩ := by
  ext x
  rw [mem_rightCenter_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hx
    have hsum : x.fst + x.snd = 0 := by
      have h := congrArg snd (hx ⟨1, 0⟩)
      simpa using h
    have hxsnd : x.snd = -x.fst := eq_neg_of_add_eq_zero_right hsum
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.fst
    refine ⟨k, ?_⟩
    ext
    · simp [zsmul_eq_mul, hk]
    · simp [zsmul_eq_mul, hk, hxsnd]
  · rintro ⟨k, rfl⟩ y
    ext <;> simp

/-- For `1 < p`, the right center of `L₃ p` is nontrivial. -/
theorem rightCenter_ne_bot (hp : 1 < p) : rightCenter (L₃ p) ≠ ⊥ := by
  intro hbot
  have hmem : (⟨1, -1⟩ : L₃ p) ∈ rightCenter (L₃ p) := mem_rightCenter_one_neg_one
  rw [hbot, AddSubgroup.mem_bot] at hmem
  exact one_neg_one_ne_zero hp hmem

/-- The two-sided center of `L₃ p` is trivial. -/
theorem center_eq : center (L₃ p) = ⊥ := by
  rw [center_eq_leftCenter_inf_rightCenter, eq_bot_iff]
  intro x hx
  rcases AddSubgroup.mem_inf.mp hx with ⟨hl, hr⟩
  rw [leftCenter_eq, mem_zmultiples_e2_iff] at hl
  rw [mem_rightCenter_iff] at hr
  have hsum : x.fst + x.snd = 0 := by
    have h := congrArg snd (hr ⟨1, 0⟩)
    simpa using h
  rw [hl, zero_add] at hsum
  exact AddSubgroup.mem_bot.mpr (L₃.ext hl hsum)

end LeibnizStructure

end L₃

/-! ### Non-equivalence of `L₂` and `L₃` and order-`p^2` classification -/

section ElemAbelianClassification

private lemma isSymmetricLeibniz_of_leibnizEquiv {L₁' : Type u} {L₂' : Type*}
    [LeftLeibnizRing L₁'] [LeftLeibnizRing L₂'] (φ : LeibnizEquiv ℤ L₁' L₂')
    (hsym : IsSymmetricLeibniz L₁') : IsSymmetricLeibniz L₂' := by
  rw [isSymmetricLeibniz_iff] at hsym ⊢
  intro x y z
  obtain ⟨a, rfl⟩ := φ.surjective x
  obtain ⟨b, rfl⟩ := φ.surjective y
  obtain ⟨c, rfl⟩ := φ.surjective z
  have h := congrArg φ (hsym a b c)
  simpa [map_sub, φ.map_lie] using h

/-- For `1 < p`, `L₂ p` and `L₃ p` are not isomorphic as Leibniz rings. -/
theorem L₂_not_equiv_L₃ {p : ℕ} (hp : 1 < p) : IsEmpty (LeibnizEquiv ℤ (L₂ p) (L₃ p)) :=
  ⟨fun φ ↦
    L₃.not_isSymmetricLeibniz hp (isSymmetricLeibniz_of_leibnizEquiv φ L₂.isSymmetricLeibniz)⟩

private lemma zmod_val_add_smul {L : Type u} [AddCommGroup L] {p : ℕ} [NeZero p]
    (hpL : ∀ x : L, p • x = 0) (c₁ c₂ : ZMod p) (x : L) :
    (c₁ + c₂).val • x = c₁.val • x + c₂.val • x := by
  have hdiv :
      c₁.val + c₂.val = (c₁.val + c₂.val) % p + p * ((c₁.val + c₂.val) / p) := by
    linarith [Nat.div_add_mod (c₁.val + c₂.val) p]
  rw [ZMod.val_add, ← add_nsmul]
  calc
    ((c₁.val + c₂.val) % p) • x
        = ((c₁.val + c₂.val) % p) • x + ((c₁.val + c₂.val) / p) • (p • x) := by
          rw [hpL, nsmul_zero, add_zero]
    _ = ((c₁.val + c₂.val) % p) • x + (p * ((c₁.val + c₂.val) / p)) • x := by
          rw [← mul_nsmul, mul_comm p]
    _ = (c₁.val + c₂.val) • x := by rw [← add_nsmul, ← hdiv]

private lemma zmod_val_mul_smul {L : Type u} [AddCommGroup L] {p : ℕ}
    (hpL : ∀ x : L, p • x = 0) (c₁ c₂ : ZMod p) (x : L) :
    (c₁ * c₂).val • x = c₁.val • (c₂.val • x) := by
  have hdiv :
      c₁.val * c₂.val = (c₁.val * c₂.val) % p + p * ((c₁.val * c₂.val) / p) := by
    linarith [Nat.div_add_mod (c₁.val * c₂.val) p]
  rw [ZMod.val_mul, ← mul_nsmul, mul_comm c₂.val c₁.val]
  calc
    ((c₁.val * c₂.val) % p) • x
        = ((c₁.val * c₂.val) % p) • x + ((c₁.val * c₂.val) / p) • (p • x) := by
          rw [hpL, nsmul_zero, add_zero]
    _ = ((c₁.val * c₂.val) % p) • x + (p * ((c₁.val * c₂.val) / p)) • x := by
          rw [← mul_nsmul, mul_comm p]
    _ = (c₁.val * c₂.val) • x := by rw [← add_nsmul, ← hdiv]

private lemma zmod_val_smul_eq_zero_iff {L : Type u} [AddCommGroup L] {p : ℕ} (hp : p.Prime)
    (hpL : ∀ x : L, p • x = 0) {c : ZMod p} {x : L} (hx : x ≠ 0) :
    c.val • x = 0 ↔ c = 0 := by
  have _ : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hcx
    by_contra hc0
    have hinv : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0
    have hx0 : x = 0 := by
      calc
        x = (1 : ZMod p).val • x := by rw [ZMod.val_one, one_nsmul]
        _ = (c⁻¹ * c).val • x := by rw [hinv]
        _ = c⁻¹.val • (c.val • x) := zmod_val_mul_smul hpL c⁻¹ c x
        _ = 0 := by rw [hcx, nsmul_zero]
    exact hx hx0
  · rintro rfl
    simp

/-- Classification of non-Lie left Leibniz rings whose additive group is elementary abelian of
order `p ^ 2` (`p` prime): every such ring is isomorphic to `L₂ p` or `L₃ p`. -/
theorem elemAbelian_pSq_classification {L : Type u} [LeftLeibnizRing L] {p : ℕ} (hp : p.Prime)
    (e : L ≃+ ZMod p × ZMod p) (hnonlie : ∃ x : L, ⁅x, x⁆ ≠ 0) :
    Nonempty (LeibnizEquiv ℤ L (L₂ p)) ∨ Nonempty (LeibnizEquiv ℤ L (L₃ p)) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hpL : ∀ x : L, p • x = 0 := fun x ↦ by
    apply e.injective
    simp only [map_nsmul, map_zero]
    ext <;> simp [nsmul_eq_mul]
  have hcardL : Nat.card L = p * p := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod]
  have _ : Finite L := e.symm.toEquiv.finite_iff.mp inferInstance
  let _ : Fintype L := Fintype.ofEquiv (ZMod p × ZMod p) e.symm.toEquiv
  obtain ⟨a, ha⟩ := hnonlie
  let b : L := ⁅a, a⁆
  have hb_ne : b ≠ 0 := ha
  have hba : ⁅b, a⁆ = 0 := LeftLeibnizRing.lie_self_lie a a
  have hbb : ⁅b, b⁆ = 0 := LeftLeibnizRing.lie_self_lie a b
  have hind : ∀ x₁ x₂ : ZMod p, x₁.val • a + x₂.val • b = 0 → x₁ = 0 ∧ x₂ = 0 := by
    intro x₁ x₂ hsum
    have hbr : ⁅x₁.val • a + x₂.val • b, a⁆ = 0 := by rw [hsum, LeftLeibnizRing.zero_lie]
    rw [LeftLeibnizRing.add_lie, LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.nsmul_lie,
      hba, nsmul_zero, add_zero] at hbr
    have hx₁ : x₁ = 0 := (zmod_val_smul_eq_zero_iff hp hpL hb_ne).mp hbr
    subst hx₁
    simp only [ZMod.val_zero, zero_nsmul, zero_add] at hsum
    exact ⟨rfl, (zmod_val_smul_eq_zero_iff hp hpL hb_ne).mp hsum⟩
  let spanMap : ZMod p × ZMod p →+ L :=
    { toFun := fun v ↦ v.1.val • a + v.2.val • b
      map_zero' := by simp
      map_add' := fun v₁ v₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, zmod_val_add_smul hpL]
        abel }
  have hspan_inj : Function.Injective spanMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨h1, h2⟩ := hind v.1 v.2 hv
    exact Prod.ext h1 h2
  have hspan_bij : Function.Bijective spanMap := by
    have hcard : Fintype.card (ZMod p × ZMod p) = Fintype.card L := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardL, Nat.card_prod,
        Nat.card_zmod]
    exact (Fintype.bijective_iff_injective_and_card spanMap).mpr ⟨hspan_inj, hcard⟩
  have hspan_surj : Function.Surjective spanMap := hspan_bij.2
  obtain ⟨⟨m, k⟩, hmk⟩ := hspan_surj ⁅a, b⁆
  have hab_eq : ⁅a, b⁆ = m.val • a + k.val • b := hmk.symm
  have h_aba : ⁅⁅a, b⁆, a⁆ = 0 := by
    have hl := LeftLeibnizRing.leibniz_lie a b a
    rw [hba, LeftLeibnizRing.lie_zero] at hl
    change 0 = ⁅⁅a, b⁆, a⁆ + ⁅b, b⁆ at hl
    rw [hbb, add_zero] at hl
    exact hl.symm
  have hm_zero : m = 0 := by
    have hmb : m.val • b = 0 := by
      calc
        m.val • b = m.val • ⁅a, a⁆ + k.val • ⁅b, a⁆ := by rw [hba, nsmul_zero, add_zero]
        _ = ⁅m.val • a + k.val • b, a⁆ := by
          rw [LeftLeibnizRing.add_lie, LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.nsmul_lie]
        _ = ⁅⁅a, b⁆, a⁆ := by rw [← hab_eq]
        _ = 0 := h_aba
    exact (zmod_val_smul_eq_zero_iff hp hpL hb_ne).mp hmb
  rw [hm_zero, ZMod.val_zero, zero_nsmul, zero_add] at hab_eq
  by_cases hk0 : k = 0
  · left
    rw [hk0, ZMod.val_zero, zero_nsmul] at hab_eq
    let l2Equiv : L₂ p ≃+ ZMod p × ZMod p := L₂.addEquiv
    let ψAdd : L₂ p ≃+ L :=
      AddEquiv.ofBijective (spanMap.comp l2Equiv.toAddMonoidHom)
        (hspan_bij.comp l2Equiv.bijective)
    have hψ_lie : ∀ x y : L₂ p, ψAdd ⁅x, y⁆ = ⁅ψAdd x, ψAdd y⁆ := fun x y ↦ by
      have haa : ⁅a, a⁆ = b := rfl
      change (0 : ZMod p).val • a + (x.fst * y.fst).val • b =
        ⁅x.fst.val • a + x.snd.val • b, y.fst.val • a + y.snd.val • b⁆
      rw [ZMod.val_zero, zero_nsmul, zero_add, zmod_val_mul_smul hpL]
      simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.nsmul_lie,
        LeftLeibnizRing.lie_nsmul, haa, hab_eq, hba, hbb, nsmul_zero, add_zero]
      rw [← mul_nsmul', mul_comm x.fst.val y.fst.val, mul_nsmul']
    let ψ : LeibnizEquiv ℤ (L₂ p) L :=
      { toLinearEquiv := ψAdd.toIntLinearEquiv
        map_lie' := hψ_lie }
    exact ⟨ψ.symm⟩
  · right
    let t : ZMod p := k⁻¹
    have htk : t * k = 1 := inv_mul_cancel₀ hk0
    let c : L := t.val • a
    let d : L := ⁅c, c⁆
    have hd_eq : d = (t * t).val • b := by
      dsimp [d, c]
      rw [LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul, ← zmod_val_mul_smul hpL]
    have hd_ne : d ≠ 0 := by
      rw [hd_eq]
      intro hd0
      have htt0 : t * t = 0 := (zmod_val_smul_eq_zero_iff hp hpL hb_ne).mp hd0
      have ht0 : t = 0 := mul_self_eq_zero.mp htt0
      rw [ht0, zero_mul] at htk
      exact zero_ne_one htk
    have hcd : ⁅c, d⁆ = d := by
      have hcc_mul : ⁅c, d⁆ = (t * (t * t) * k).val • b := by
        dsimp [c]
        rw [hd_eq, LeftLeibnizRing.nsmul_lie, LeftLeibnizRing.lie_nsmul, hab_eq,
          ← zmod_val_mul_smul hpL, ← zmod_val_mul_smul hpL]
      have hkt : t * (t * t) * k = t * t := by
        calc
          t * (t * t) * k = (t * k) * (t * t) := by ring
          _ = t * t := by rw [htk, one_mul]
      rw [hcc_mul, hkt, hd_eq]
    have hdc : ⁅d, c⁆ = 0 := LeftLeibnizRing.lie_self_lie c c
    have hdd : ⁅d, d⁆ = 0 := LeftLeibnizRing.lie_self_lie c d
    let spanCD : L₃ p →+ L :=
      { toFun := fun x ↦ x.fst.val • c + x.snd.val • d
        map_zero' := by simp
        map_add' := fun x y ↦ by
          simp only [L₃.fst_add, L₃.snd_add, zmod_val_add_smul hpL]
          abel }
    have hcd_inj : Function.Injective spanCD := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      dsimp only [spanCD, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hx
      have hbr : ⁅x.fst.val • c + x.snd.val • d, c⁆ = 0 := by
        rw [hx, LeftLeibnizRing.zero_lie]
      have hcc : ⁅c, c⁆ = d := rfl
      simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.nsmul_lie, hcc, hdc, nsmul_zero,
        add_zero] at hbr
      have hx1 : x.fst = 0 := (zmod_val_smul_eq_zero_iff hp hpL hd_ne).mp hbr
      have hx1_zero : x.fst.val • c = 0 := by rw [hx1, ZMod.val_zero, zero_nsmul]
      rw [hx1_zero, zero_add] at hx
      have hx2 : x.snd = 0 := (zmod_val_smul_eq_zero_iff hp hpL hd_ne).mp hx
      exact L₃.ext hx1 hx2
    have hcd_bij : Function.Bijective spanCD := by
      have hcard : Fintype.card (L₃ p) = Fintype.card L := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, L₃.card_eq, hcardL]
      exact (Fintype.bijective_iff_injective_and_card spanCD).mpr ⟨hcd_inj, hcard⟩
    let ψAdd : L₃ p ≃+ L := AddEquiv.ofBijective spanCD hcd_bij
    have hψ_lie : ∀ x y : L₃ p, ψAdd ⁅x, y⁆ = ⁅ψAdd x, ψAdd y⁆ := fun x y ↦ by
      have hcc : ⁅c, c⁆ = d := rfl
      change (0 : ZMod p).val • c + (x.fst * (y.fst + y.snd)).val • d =
        ⁅x.fst.val • c + x.snd.val • d, y.fst.val • c + y.snd.val • d⁆
      rw [ZMod.val_zero, zero_nsmul, zero_add, mul_add, zmod_val_add_smul hpL,
        zmod_val_mul_smul hpL, zmod_val_mul_smul hpL]
      simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.nsmul_lie,
        LeftLeibnizRing.lie_nsmul, hcc, hcd, hdc, hdd, nsmul_zero, add_zero]
      simp only [← mul_nsmul']
      rw [mul_comm y.fst.val x.fst.val, mul_comm y.snd.val x.fst.val]
    let ψ : LeibnizEquiv ℤ (L₃ p) L :=
      { toLinearEquiv := ψAdd.toIntLinearEquiv
        map_lie' := hψ_lie }
    exact ⟨ψ.symm⟩

end ElemAbelianClassification

end Papers.arxiv_2508_17319
