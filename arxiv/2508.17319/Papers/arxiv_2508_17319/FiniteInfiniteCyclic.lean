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
public import Papers.arxiv_2508_17319.TorsionIdeals
public import Papers.arxiv_2508_17319.CyclicAndPrimeSq
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.ZMod.Units

/-!
# Leibniz Rings on a Direct Sum of Finite and Infinite Cyclic Groups (`ZMod k × ℤ`)

This module formalizes Section 6 of Kurdachenko, Pypka, and Semko (`arXiv:2508.17319v1`) under
standard Lean axioms, classifying non-Lie left Leibniz rings whose additive group is isomorphic to
the direct sum `ZMod k × ℤ` of a finite cyclic group and an infinite cyclic group.

## Main declarations

- `L₈`, `L₈.instLeftLeibnizRing`, `L₈.isSymmetricLeibniz`, `L₈.not_lie`, `L₈.leibnizKernel_eq`,
  `L₈.derivedIdeal_eq`, `L₈.leftCenter_eq`, `L₈.rightCenter_eq`, `L₈.center_eq`: the central
  torsion-generator model `L₈ k β` (`β ∣ k`) on `ZMod k × ℤ` and its exact ideal invariants.
- `L₉Cond`, `l₉Cond_def`, `l₉Cond_iff`, `L₉`, `L₉.instLeftLeibnizRing`, `L₉.derivedIdeal_eq`,
  `L₉.leibnizKernel_eq`, `L₉.mem_leftCenter_iff`, `L₉.mem_rightCenter_iff`,
  `L₉.mul_k_snd_mem_center`, `L₉.k_snd_mem_center`: the six-congruence system and general mixed
  cyclic model `L₉ k σ α₁ α₂ β hcond` on `ZMod k × ℤ`.
- `l₉Cond_of_basis_brackets`, `two_le_of_fin_infCyclic_not_lie`, `fin_infCyclic_classification`:
  necessity of the six modular congruences, lower bound `2 ≤ k`, and complete Section 6
  classification of non-Lie left Leibniz rings on `ZMod k × ℤ`.

## Source correspondence

- `LRings.tex` lines 679-705 (Section 6, central torsion case): `L₈` and the `L₈ k d` branch of
  `fin_infCyclic_classification`.
- `LRings.tex` lines 706-818 (Section 6, non-central torsion case): `L₉Cond`,
  `l₉Cond_of_basis_brackets`, `L₉`, and the `L₉` branch of `fin_infCyclic_classification`.

## Formalization Notes (`arXiv:2508.17319v1`)

- `LRings.tex` line 703 prints `⟨a₁⟩ = ζ(L₈) = ⟨a₁⟩ ⊕ ⟨(k / β) a₂⟩`; the leading equality
  `⟨a₁⟩ =` is a typographical error, whereas `⟨a₁⟩ ⊕ ⟨(k / β) a₂⟩` (computed on line 692) is the
  true center (`L₈.center_eq`, `L₈.erratum_center_ne_zmultiples_fst`).
- `LRings.tex` lines 789, 797, 799, and 815 claim
  `ζ(L₉) = ζ^left(L₉) = ζ^right(L₉) = [L₉, L₉] = ⟨σ a⟩ + ⟨α₁ a⟩ + ⟨α₂ a⟩ + ⟨β a⟩` (and line 794
  prints `[y, b]` for `[b, y]`). In fact `⟨0, k⟩` always belongs to `center L₉`
  (`L₉.k_snd_mem_center`), and at `(k, σ, α₁, α₂, β) = (4, 0, 2, 0, 2)`
  (`L₉.erratum_hcond_40202`, `L₉.erratum_40202_in_domain`) one has `leftCenter ≠ rightCenter`,
  `Infinite (center L₉)`, and `center ≠ derivedIdeal` (`L₉.erratum_leftCenter_ne_rightCenter`,
  `L₉.erratum_infinite_center`, `L₉.erratum_center_ne_derivedIdeal`).
-/

public section

namespace Papers.arxiv_2508_17319

universe u

/-! ### Central torsion model `L₈` on `ZMod k × ℤ` -/

/-- Left Leibniz ring model `L₈ k β` on `ZMod k × ℤ` with basis brackets
`[a₁, a₁] = [a₁, a₂] = [a₂, a₁] = 0` and `[a₂, a₂] = β a₁`. -/
@[ext]
structure L₈ (k β : ℕ) where
  /-- Torsion coordinate (`a₁`-component in `ZMod k`). -/
  fst : ZMod k
  /-- Infinite cyclic coordinate (`a₂`-component in `ℤ`). -/
  snd : ℤ

namespace L₈

section BasicOps
variable {k β : ℕ}

@[simp] theorem mk_fst_snd (x : L₈ k β) : mk x.fst x.snd = x := rfl
instance instZero : Zero (L₈ k β) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (L₈ k β) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (L₈ k β) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (L₈ k β) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
@[simp] theorem fst_zero : (0 : L₈ k β).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : L₈ k β).snd = 0 := rfl
@[simp] theorem fst_add (x y : L₈ k β) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : L₈ k β) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : L₈ k β) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : L₈ k β) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_sub (x y : L₈ k β) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem snd_sub (x y : L₈ k β) : (x - y).snd = x.snd - y.snd := rfl

instance instAddCommGroup : AddCommGroup (L₈ k β) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Additive equivalence between `L₈ k β` and `ZMod k × ℤ`. -/
def addEquiv : L₈ k β ≃+ ZMod k × ℤ where
  toFun x := (x.fst, x.snd)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Definitional formula for `L₈.addEquiv`. -/
theorem addEquiv_def :
    (addEquiv : L₈ k β ≃+ ZMod k × ℤ) =
      { toFun := fun x ↦ (x.fst, x.snd), invFun := fun v ↦ ⟨v.1, v.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } := by
  rfl

@[simp] theorem addEquiv_apply (x : L₈ k β) : addEquiv x = (x.fst, x.snd) := by rfl
@[simp] theorem addEquiv_symm_apply (v : ZMod k × ℤ) :
    (addEquiv : L₈ k β ≃+ ZMod k × ℤ).symm v = ⟨v.1, v.2⟩ := by rfl
@[simp] theorem fst_nsmul (n : ℕ) (x : L₈ k β) : (n • x).fst = n • x.fst :=
  congrArg Prod.fst (map_nsmul (addEquiv : L₈ k β ≃+ ZMod k × ℤ).toAddMonoidHom n x)
@[simp] theorem snd_nsmul (n : ℕ) (x : L₈ k β) : (n • x).snd = n • x.snd :=
  congrArg Prod.snd (map_nsmul (addEquiv : L₈ k β ≃+ ZMod k × ℤ).toAddMonoidHom n x)
@[simp] theorem fst_zsmul (z : ℤ) (x : L₈ k β) : (z • x).fst = z • x.fst :=
  congrArg Prod.fst (map_zsmul (addEquiv : L₈ k β ≃+ ZMod k × ℤ).toAddMonoidHom z x)
@[simp] theorem snd_zsmul (z : ℤ) (x : L₈ k β) : (z • x).snd = z • x.snd :=
  congrArg Prod.snd (map_zsmul (addEquiv : L₈ k β ≃+ ZMod k × ℤ).toAddMonoidHom z x)

end BasicOps

section LeibnizStructure
variable {k β : ℕ}

instance instBracket : Bracket (L₈ k β) (L₈ k β) :=
  ⟨fun x y ↦ ⟨((x.snd * y.snd * (β : ℤ) : ℤ) : ZMod k), 0⟩⟩

@[simp] theorem fst_bracket (x y : L₈ k β) :
    ⁅x, y⁆.fst = (x.snd : ZMod k) * (y.snd : ZMod k) * (β : ZMod k) := by
  change ((x.snd * y.snd * (β : ℤ) : ℤ) : ZMod k) = _; push_cast; rfl
@[simp] theorem snd_bracket (x y : L₈ k β) : ⁅x, y⁆.snd = 0 := rfl

/-- Left Leibniz ring instance on `L₈ k β` for all `k β : ℕ`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (L₈ k β) where
  add_lie x y z := L₈.ext (by simp only [fst_bracket, snd_add, fst_add, Int.cast_add]; ring) rfl
  lie_add x y z := L₈.ext (by simp only [fst_bracket, snd_add, fst_add, Int.cast_add]; ring) rfl
  leibniz_lie x y z := by ext <;> simp

/-- Every `L₈ k β` is a symmetric Leibniz ring. -/
theorem isSymmetricLeibniz : IsSymmetricLeibniz (L₈ k β) := by
  rw [_root_.Papers.arxiv_2508_17319.isSymmetricLeibniz_iff]
  intro x y z; ext <;> simp

/-- When `0 < β` and `β < k`, `L₈ k β` is not a Lie ring. -/
theorem not_lie (hβ : 0 < β) (hβk : β < k) : ∃ x : L₈ k β, ⁅x, x⁆ ≠ 0 := by
  refine ⟨⟨0, 1⟩, fun h ↦ ?_⟩
  have hdvd : k ∣ β := (ZMod.natCast_eq_zero_iff β k).mp (by simpa using congrArg fst h)
  exact Nat.not_lt.mpr (Nat.le_of_dvd hβ hdvd) hβk

private lemma derivedIdeal_le_zmultiples :
    derivedIdeal (L₈ k β) ≤ AddSubgroup.zmultiples ⟨(β : ZMod k), 0⟩ := by
  rw [derivedIdeal_def, subgroupBracket_le_iff]
  intro x _ y _
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨x.snd * y.snd, by ext <;> simp [zsmul_eq_mul]⟩

private lemma zmultiples_le_leibnizKernel :
    AddSubgroup.zmultiples (⟨(β : ZMod k), 0⟩ : L₈ k β) ≤ leibnizKernel (L₈ k β) := by
  rw [AddSubgroup.zmultiples_le]
  have hgen : (⟨(β : ZMod k), 0⟩ : L₈ k β) = ⁅(⟨0, 1⟩ : L₈ k β), ⟨0, 1⟩⁆ := by ext <;> simp
  rw [hgen]; exact lie_self_mem_leibnizKernel (⟨0, 1⟩ : L₈ k β)

/-- The Leibniz kernel of `L₈ k β` is generated by `⟨β, 0⟩`. -/
theorem leibnizKernel_eq :
    leibnizKernel (L₈ k β) = AddSubgroup.zmultiples ⟨(β : ZMod k), 0⟩ :=
  le_antisymm ((leibnizKernel_le_derivedIdeal (L₈ k β)).trans derivedIdeal_le_zmultiples)
    zmultiples_le_leibnizKernel

/-- The derived ideal of `L₈ k β` equals its Leibniz kernel, generated by `⟨β, 0⟩`. -/
theorem derivedIdeal_eq :
    derivedIdeal (L₈ k β) = AddSubgroup.zmultiples ⟨(β : ZMod k), 0⟩ :=
  le_antisymm derivedIdeal_le_zmultiples
    (zmultiples_le_leibnizKernel.trans (leibnizKernel_le_derivedIdeal (L₈ k β)))

private lemma mem_closure_center_iff (x : L₈ k β) :
    x ∈ AddSubgroup.closure ({(⟨1, 0⟩ : L₈ k β), ⟨0, ((k / β : ℕ) : ℤ)⟩} : Set (L₈ k β)) ↔
      ((k / β : ℕ) : ℤ) ∣ x.snd := by
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem _ hm =>
      rcases hm with rfl | rfl
      · exact dvd_zero _
      · exact dvd_rfl
    | zero => exact dvd_zero _
    | add _ _ _ _ ha hb => exact dvd_add ha hb
    | neg _ _ ha => exact dvd_neg.mpr ha
  · rintro ⟨m, hm⟩
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective x.fst
    have he₁ : (⟨1, 0⟩ : L₈ k β) ∈
        AddSubgroup.closure ({⟨1, 0⟩, ⟨0, ((k / β : ℕ) : ℤ)⟩} : Set (L₈ k β)) :=
      AddSubgroup.subset_closure (Set.mem_insert _ _)
    have he₂ : (⟨0, ((k / β : ℕ) : ℤ)⟩ : L₈ k β) ∈
        AddSubgroup.closure ({⟨1, 0⟩, ⟨0, ((k / β : ℕ) : ℤ)⟩} : Set (L₈ k β)) :=
      AddSubgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hx_eq : x = n • (⟨1, 0⟩ : L₈ k β) + m • (⟨0, ((k / β : ℕ) : ℤ)⟩ : L₈ k β) :=
      L₈.ext (by simp [zsmul_eq_mul, hn]) (by simp [hm]; ring)
    rw [hx_eq]
    exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ he₁ n) (AddSubgroup.zsmul_mem _ he₂ m)

private lemma mul_beta_zmod_eq_zero_iff (hβ : 0 < β) (hdiv : β ∣ k) (s : ℤ) :
    (s : ZMod k) * (β : ZMod k) = 0 ↔ ((k / β : ℕ) : ℤ) ∣ s := by
  have hk_eq : (k : ℤ) = ((k / β : ℕ) : ℤ) * (β : ℤ) :=
    by exact_mod_cast (Nat.div_mul_cancel hdiv).symm
  calc
    (s : ZMod k) * (β : ZMod k) = 0 ↔ ((s * (β : ℤ) : ℤ) : ZMod k) = 0 := by push_cast; rfl
    _ ↔ (k : ℤ) ∣ s * (β : ℤ) := ZMod.intCast_zmod_eq_zero_iff_dvd _ _
    _ ↔ ((k / β : ℕ) : ℤ) * (β : ℤ) ∣ s * (β : ℤ) := by rw [hk_eq]
    _ ↔ ((k / β : ℕ) : ℤ) ∣ s := mul_dvd_mul_iff_right (Nat.cast_ne_zero.mpr hβ.ne')

/-- When `0 < β` and `β ∣ k`, the left center of `L₈ k β` is generated by `⟨1, 0⟩` and
`⟨0, k / β⟩`. -/
theorem leftCenter_eq (hβ : 0 < β) (hdiv : β ∣ k) :
    leftCenter (L₈ k β) =
      AddSubgroup.closure ({⟨1, 0⟩, ⟨0, ((k / β : ℕ) : ℤ)⟩} : Set (L₈ k β)) := by
  ext x
  rw [mem_leftCenter_iff, mem_closure_center_iff, ← mul_beta_zmod_eq_zero_iff hβ hdiv]
  refine ⟨fun hx ↦ by simpa using congrArg fst (hx ⟨0, 1⟩), fun hx y ↦ L₈.ext ?_ rfl⟩
  rw [fst_bracket]
  calc
    (x.snd : ZMod k) * (y.snd : ZMod k) * (β : ZMod k)
        = (y.snd : ZMod k) * ((x.snd : ZMod k) * (β : ZMod k)) := by ring
    _ = 0 := by rw [hx, mul_zero]

/-- When `0 < β` and `β ∣ k`, the right center of `L₈ k β` equals its left center, generated by
`⟨1, 0⟩` and `⟨0, k / β⟩`. -/
theorem rightCenter_eq (hβ : 0 < β) (hdiv : β ∣ k) :
    rightCenter (L₈ k β) =
      AddSubgroup.closure ({⟨1, 0⟩, ⟨0, ((k / β : ℕ) : ℤ)⟩} : Set (L₈ k β)) := by
  rw [← leftCenter_eq hβ hdiv]
  ext x
  simp only [mem_rightCenter_iff, mem_leftCenter_iff]
  refine ⟨fun hx y ↦ L₈.ext ?_ rfl, fun hx y ↦ L₈.ext ?_ rfl⟩
  · have hy := congrArg fst (hx y)
    simp only [fst_bracket, fst_zero] at hy ⊢
    rwa [mul_comm (x.snd : ZMod k) (y.snd : ZMod k)]
  · have hy := congrArg fst (hx y)
    simp only [fst_bracket, fst_zero] at hy ⊢
    rwa [mul_comm (y.snd : ZMod k) (x.snd : ZMod k)]

/-- When `0 < β` and `β ∣ k`, the two-sided center of `L₈ k β` is generated by `⟨1, 0⟩` and
`⟨0, k / β⟩`. -/
theorem center_eq (hβ : 0 < β) (hdiv : β ∣ k) :
    center (L₈ k β) =
      AddSubgroup.closure ({⟨1, 0⟩, ⟨0, ((k / β : ℕ) : ℤ)⟩} : Set (L₈ k β)) := by
  rw [center_eq_leftCenter_inf_rightCenter, leftCenter_eq hβ hdiv, rightCenter_eq hβ hdiv,
    inf_idem]

/-- For `0 < k`, `0 < β`, and `β ∣ k`, `⟨0, k / β⟩ ∈ center (L₈ k β)` whereas
`⟨0, k / β⟩ ∉ AddSubgroup.zmultiples ⟨1, 0⟩`, refuting `⟨a₁⟩ = ζ(L₈)`. -/
theorem erratum_center_ne_zmultiples_fst (hk : 0 < k) (hβ : 0 < β) (hdiv : β ∣ k) :
    (⟨0, ((k / β : ℕ) : ℤ)⟩ : L₈ k β) ∈ center (L₈ k β) ∧
      (⟨0, ((k / β : ℕ) : ℤ)⟩ : L₈ k β) ∉ AddSubgroup.zmultiples (⟨1, 0⟩ : L₈ k β) ∧
      center (L₈ k β) ≠ AddSubgroup.zmultiples (⟨1, 0⟩ : L₈ k β) := by
  have hmem : (⟨0, ((k / β : ℕ) : ℤ)⟩ : L₈ k β) ∈ center (L₈ k β) := by
    rw [center_eq hβ hdiv]
    exact AddSubgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hq_pos : 0 < k / β := Nat.div_pos (Nat.le_of_dvd hk hdiv) hβ
  have hnot : (⟨0, ((k / β : ℕ) : ℤ)⟩ : L₈ k β) ∉ AddSubgroup.zmultiples (⟨1, 0⟩ : L₈ k β) := by
    rw [AddSubgroup.mem_zmultiples_iff]
    rintro ⟨m, hm⟩
    have hsnd : (0 : ℤ) = ((k / β : ℕ) : ℤ) := by simpa using congrArg snd hm
    omega
  exact ⟨hmem, hnot, fun heq ↦ hnot (heq ▸ hmem)⟩

end LeibnizStructure
end L₈

/-! ### Six-congruence condition `L₉Cond` and general model `L₉` -/

/-- System of six modular congruences characterizing when the basis table
`[a₁, a₁] = σ a₁`, `[a₂, a₁] = α₁ a₁`, `[a₁, a₂] = α₂ a₁`, `[a₂, a₂] = β a₁` defines a left
Leibniz ring on `ZMod k × ℤ`. -/
def L₉Cond (k : ℕ) (σ α₁ α₂ β : ℤ) : Prop :=
  ((σ ^ 2 : ℤ) : ZMod k) = 0 ∧
    ((α₂ * σ : ℤ) : ZMod k) = 0 ∧
    ((α₂ * β : ℤ) : ZMod k) = 0 ∧
    ((β * σ : ℤ) : ZMod k) = 0 ∧
    ((α₂ ^ 2 + α₂ * α₁ : ℤ) : ZMod k) = 0 ∧
    ((α₁ * σ : ℤ) : ZMod k) = 0

/-- Definitional formula for `L₉Cond`. -/
theorem l₉Cond_def (k : ℕ) (σ α₁ α₂ β : ℤ) :
    L₉Cond k σ α₁ α₂ β =
      (((σ ^ 2 : ℤ) : ZMod k) = 0 ∧
        ((α₂ * σ : ℤ) : ZMod k) = 0 ∧
        ((α₂ * β : ℤ) : ZMod k) = 0 ∧
        ((β * σ : ℤ) : ZMod k) = 0 ∧
        ((α₂ ^ 2 + α₂ * α₁ : ℤ) : ZMod k) = 0 ∧
        ((α₁ * σ : ℤ) : ZMod k) = 0) := by
  rfl

/-- Ring-cast characterization of `L₉Cond` in `ZMod k`. -/
@[simp] theorem l₉Cond_iff {k : ℕ} {σ α₁ α₂ β : ℤ} :
    L₉Cond k σ α₁ α₂ β ↔
      (σ : ZMod k) ^ 2 = 0 ∧
        (α₂ : ZMod k) * (σ : ZMod k) = 0 ∧
        (α₂ : ZMod k) * (β : ZMod k) = 0 ∧
        (β : ZMod k) * (σ : ZMod k) = 0 ∧
        (α₂ : ZMod k) ^ 2 + (α₂ : ZMod k) * (α₁ : ZMod k) = 0 ∧
        (α₁ : ZMod k) * (σ : ZMod k) = 0 := by
  rw [l₉Cond_def]; push_cast; rfl

/-- General left Leibniz ring model `L₉ k σ α₁ α₂ β hcond` on `ZMod k × ℤ` with basis brackets
`[a₁, a₁] = σ a₁`, `[a₂, a₁] = α₁ a₁`, `[a₁, a₂] = α₂ a₁`, and `[a₂, a₂] = β a₁`. -/
@[ext]
structure L₉ (k : ℕ) (σ α₁ α₂ β : ℤ) (hcond : L₉Cond k σ α₁ α₂ β) where
  /-- Torsion coordinate (`a₁`-component in `ZMod k`). -/
  fst : ZMod k
  /-- Infinite cyclic coordinate (`a₂`-component in `ℤ`). -/
  snd : ℤ

namespace L₉

section BasicOps
variable {k : ℕ} {σ α₁ α₂ β : ℤ} {hcond : L₉Cond k σ α₁ α₂ β}

@[simp] theorem mk_fst_snd (x : L₉ k σ α₁ α₂ β hcond) : mk x.fst x.snd = x := rfl
instance instZero : Zero (L₉ k σ α₁ α₂ β hcond) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (L₉ k σ α₁ α₂ β hcond) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (L₉ k σ α₁ α₂ β hcond) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (L₉ k σ α₁ α₂ β hcond) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
@[simp] theorem fst_zero : (0 : L₉ k σ α₁ α₂ β hcond).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : L₉ k σ α₁ α₂ β hcond).snd = 0 := rfl
@[simp] theorem fst_add (x y : L₉ k σ α₁ α₂ β hcond) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : L₉ k σ α₁ α₂ β hcond) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : L₉ k σ α₁ α₂ β hcond) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : L₉ k σ α₁ α₂ β hcond) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_sub (x y : L₉ k σ α₁ α₂ β hcond) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem snd_sub (x y : L₉ k σ α₁ α₂ β hcond) : (x - y).snd = x.snd - y.snd := rfl

instance instAddCommGroup : AddCommGroup (L₉ k σ α₁ α₂ β hcond) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Additive equivalence between `L₉ k σ α₁ α₂ β hcond` and `ZMod k × ℤ`. -/
def addEquiv : L₉ k σ α₁ α₂ β hcond ≃+ ZMod k × ℤ where
  toFun x := (x.fst, x.snd)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Definitional formula for `L₉.addEquiv`. -/
theorem addEquiv_def :
    (addEquiv : L₉ k σ α₁ α₂ β hcond ≃+ ZMod k × ℤ) =
      { toFun := fun x ↦ (x.fst, x.snd), invFun := fun v ↦ ⟨v.1, v.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } := by
  rfl

@[simp] theorem addEquiv_apply (x : L₉ k σ α₁ α₂ β hcond) : addEquiv x = (x.fst, x.snd) := by rfl
@[simp] theorem addEquiv_symm_apply (v : ZMod k × ℤ) :
    (addEquiv : L₉ k σ α₁ α₂ β hcond ≃+ ZMod k × ℤ).symm v = ⟨v.1, v.2⟩ := by rfl
@[simp] theorem fst_nsmul (n : ℕ) (x : L₉ k σ α₁ α₂ β hcond) : (n • x).fst = n • x.fst :=
  congrArg Prod.fst
    (map_nsmul (addEquiv : L₉ k σ α₁ α₂ β hcond ≃+ ZMod k × ℤ).toAddMonoidHom n x)
@[simp] theorem snd_nsmul (n : ℕ) (x : L₉ k σ α₁ α₂ β hcond) : (n • x).snd = n • x.snd :=
  congrArg Prod.snd
    (map_nsmul (addEquiv : L₉ k σ α₁ α₂ β hcond ≃+ ZMod k × ℤ).toAddMonoidHom n x)
@[simp] theorem fst_zsmul (z : ℤ) (x : L₉ k σ α₁ α₂ β hcond) : (z • x).fst = z • x.fst :=
  congrArg Prod.fst
    (map_zsmul (addEquiv : L₉ k σ α₁ α₂ β hcond ≃+ ZMod k × ℤ).toAddMonoidHom z x)
@[simp] theorem snd_zsmul (z : ℤ) (x : L₉ k σ α₁ α₂ β hcond) : (z • x).snd = z • x.snd :=
  congrArg Prod.snd
    (map_zsmul (addEquiv : L₉ k σ α₁ α₂ β hcond ≃+ ZMod k × ℤ).toAddMonoidHom z x)

end BasicOps

section LeibnizStructure
variable {k : ℕ} {σ α₁ α₂ β : ℤ} {hcond : L₉Cond k σ α₁ α₂ β}

instance instBracket : Bracket (L₉ k σ α₁ α₂ β hcond) (L₉ k σ α₁ α₂ β hcond) :=
  ⟨fun x y ↦
    ⟨x.fst * y.fst * (σ : ZMod k) + (x.snd : ZMod k) * y.fst * (α₁ : ZMod k) +
      x.fst * (y.snd : ZMod k) * (α₂ : ZMod k) +
      ((x.snd * y.snd : ℤ) : ZMod k) * (β : ZMod k), 0⟩⟩

@[simp] theorem fst_bracket (x y : L₉ k σ α₁ α₂ β hcond) :
    ⁅x, y⁆.fst =
      x.fst * y.fst * (σ : ZMod k) + (x.snd : ZMod k) * y.fst * (α₁ : ZMod k) +
        x.fst * (y.snd : ZMod k) * (α₂ : ZMod k) +
        (x.snd : ZMod k) * (y.snd : ZMod k) * (β : ZMod k) := by
  change x.fst * y.fst * (σ : ZMod k) + (x.snd : ZMod k) * y.fst * (α₁ : ZMod k) +
    x.fst * (y.snd : ZMod k) * (α₂ : ZMod k) +
    ((x.snd * y.snd : ℤ) : ZMod k) * (β : ZMod k) = _
  push_cast; rfl

@[simp] theorem snd_bracket (x y : L₉ k σ α₁ α₂ β hcond) : ⁅x, y⁆.snd = 0 := rfl

private lemma fst_bracket_mul_sigma (u v : L₉ k σ α₁ α₂ β hcond) :
    ⁅u, v⁆.fst * (σ : ZMod k) = 0 := by
  obtain ⟨hs2, ha2s, _, hbs, _, ha1s⟩ := l₉Cond_iff.mp hcond
  rw [fst_bracket]
  calc
    (u.fst * v.fst * (σ : ZMod k) + (u.snd : ZMod k) * v.fst * (α₁ : ZMod k) +
        u.fst * (v.snd : ZMod k) * (α₂ : ZMod k) +
        (u.snd : ZMod k) * (v.snd : ZMod k) * (β : ZMod k)) * (σ : ZMod k)
        = u.fst * v.fst * ((σ : ZMod k) ^ 2) +
            (u.snd : ZMod k) * v.fst * ((α₁ : ZMod k) * (σ : ZMod k)) +
            u.fst * (v.snd : ZMod k) * ((α₂ : ZMod k) * (σ : ZMod k)) +
            (u.snd : ZMod k) * (v.snd : ZMod k) * ((β : ZMod k) * (σ : ZMod k)) := by ring
    _ = 0 := by rw [hs2, ha1s, ha2s, hbs]; ring

private lemma fst_bracket_mul_alpha1 (u v : L₉ k σ α₁ α₂ β hcond) :
    ⁅u, v⁆.fst * (α₁ : ZMod k) =
      (u.snd : ZMod k) * v.fst * (α₁ : ZMod k) ^ 2 +
        u.fst * (v.snd : ZMod k) * (α₂ : ZMod k) * (α₁ : ZMod k) +
        (u.snd : ZMod k) * (v.snd : ZMod k) * (β : ZMod k) * (α₁ : ZMod k) := by
  obtain ⟨_, _, _, _, _, ha1s⟩ := l₉Cond_iff.mp hcond
  rw [fst_bracket]
  calc
    (u.fst * v.fst * (σ : ZMod k) + (u.snd : ZMod k) * v.fst * (α₁ : ZMod k) +
        u.fst * (v.snd : ZMod k) * (α₂ : ZMod k) +
        (u.snd : ZMod k) * (v.snd : ZMod k) * (β : ZMod k)) * (α₁ : ZMod k)
        = u.fst * v.fst * ((α₁ : ZMod k) * (σ : ZMod k)) +
            ((u.snd : ZMod k) * v.fst * (α₁ : ZMod k) ^ 2 +
              u.fst * (v.snd : ZMod k) * (α₂ : ZMod k) * (α₁ : ZMod k) +
              (u.snd : ZMod k) * (v.snd : ZMod k) * (β : ZMod k) * (α₁ : ZMod k)) := by ring
    _ = _ := by rw [ha1s, mul_zero, zero_add]

private lemma fst_bracket_mul_alpha2 (u v : L₉ k σ α₁ α₂ β hcond) :
    ⁅u, v⁆.fst * (α₂ : ZMod k) =
      (u.snd : ZMod k) * v.fst * (α₁ : ZMod k) * (α₂ : ZMod k) +
        u.fst * (v.snd : ZMod k) * (α₂ : ZMod k) ^ 2 := by
  obtain ⟨_, ha2s, ha2b, _, _, _⟩ := l₉Cond_iff.mp hcond
  rw [fst_bracket]
  calc
    (u.fst * v.fst * (σ : ZMod k) + (u.snd : ZMod k) * v.fst * (α₁ : ZMod k) +
        u.fst * (v.snd : ZMod k) * (α₂ : ZMod k) +
        (u.snd : ZMod k) * (v.snd : ZMod k) * (β : ZMod k)) * (α₂ : ZMod k)
        = u.fst * v.fst * ((α₂ : ZMod k) * (σ : ZMod k)) +
            (u.snd : ZMod k) * (v.snd : ZMod k) * ((α₂ : ZMod k) * (β : ZMod k)) +
            ((u.snd : ZMod k) * v.fst * (α₁ : ZMod k) * (α₂ : ZMod k) +
              u.fst * (v.snd : ZMod k) * (α₂ : ZMod k) ^ 2) := by ring
    _ = _ := by rw [ha2s, ha2b, mul_zero, mul_zero, add_zero, zero_add]

/-- Left Leibniz ring instance on `L₉ k σ α₁ α₂ β hcond` verified via `L₉Cond`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (L₉ k σ α₁ α₂ β hcond) where
  add_lie x y z := L₉.ext (by simp only [fst_bracket, snd_add, fst_add, Int.cast_add]; ring) rfl
  lie_add x y z := L₉.ext (by simp only [fst_bracket, snd_add, fst_add, Int.cast_add]; ring) rfl
  leibniz_lie x y z := L₉.ext
    (by
      have ha22 := (l₉Cond_iff.mp hcond).2.2.2.2.1
      have hL : ⁅x, ⁅y, z⁆⁆.fst = (x.snd : ZMod k) * (⁅y, z⁆.fst * (α₁ : ZMod k)) := by
        nth_rw 1 [fst_bracket]
        rw [snd_bracket, Int.cast_zero]
        calc
          _ = x.fst * (⁅y, z⁆.fst * (σ : ZMod k)) +
              (x.snd : ZMod k) * (⁅y, z⁆.fst * (α₁ : ZMod k)) := by ring
          _ = _ := by rw [fst_bracket_mul_sigma, mul_zero, zero_add]
      have hM : ⁅⁅x, y⁆, z⁆.fst = (⁅x, y⁆.fst * (α₂ : ZMod k)) * (z.snd : ZMod k) := by
        nth_rw 1 [fst_bracket]
        rw [snd_bracket, Int.cast_zero]
        calc
          _ = (⁅x, y⁆.fst * (σ : ZMod k)) * z.fst +
              (⁅x, y⁆.fst * (α₂ : ZMod k)) * (z.snd : ZMod k) := by ring
          _ = _ := by rw [fst_bracket_mul_sigma, zero_mul, zero_add]
      have hR : ⁅y, ⁅x, z⁆⁆.fst = (y.snd : ZMod k) * (⁅x, z⁆.fst * (α₁ : ZMod k)) := by
        nth_rw 1 [fst_bracket]
        rw [snd_bracket, Int.cast_zero]
        calc
          _ = y.fst * (⁅x, z⁆.fst * (σ : ZMod k)) +
              (y.snd : ZMod k) * (⁅x, z⁆.fst * (α₁ : ZMod k)) := by ring
          _ = _ := by rw [fst_bracket_mul_sigma, mul_zero, zero_add]
      rw [fst_add, hL, hM, hR, fst_bracket_mul_alpha1, fst_bracket_mul_alpha2,
        fst_bracket_mul_alpha1]
      apply sub_eq_zero.mp
      calc
        _ = -x.fst * (y.snd : ZMod k) * (z.snd : ZMod k) *
            ((α₂ : ZMod k) ^ 2 + (α₂ : ZMod k) * (α₁ : ZMod k)) := by ring
        _ = 0 := by rw [ha22, mul_zero]) rfl

/-- The derived ideal of `L₉ k σ α₁ α₂ β hcond` is generated by `⟨σ, 0⟩`, `⟨α₁, 0⟩`, `⟨α₂, 0⟩`,
and `⟨β, 0⟩`. -/
theorem derivedIdeal_eq :
    derivedIdeal (L₉ k σ α₁ α₂ β hcond) =
      AddSubgroup.closure
        ({⟨(σ : ZMod k), 0⟩, ⟨(α₁ : ZMod k), 0⟩, ⟨(α₂ : ZMod k), 0⟩, ⟨(β : ZMod k), 0⟩} :
          Set (L₉ k σ α₁ α₂ β hcond)) := by
  let S : Set (L₉ k σ α₁ α₂ β hcond) :=
    {⟨(σ : ZMod k), 0⟩, ⟨(α₁ : ZMod k), 0⟩, ⟨(α₂ : ZMod k), 0⟩, ⟨(β : ZMod k), 0⟩}
  refine le_antisymm ?_ ?_
  · rw [derivedIdeal_def, subgroupBracket_le_iff]
    intro x _ y _
    obtain ⟨c₁, hc₁⟩ := ZMod.intCast_surjective (x.fst * y.fst)
    obtain ⟨c₂, hc₂⟩ := ZMod.intCast_surjective ((x.snd : ZMod k) * y.fst)
    obtain ⟨c₃, hc₃⟩ := ZMod.intCast_surjective (x.fst * (y.snd : ZMod k))
    obtain ⟨c₄, hc₄⟩ := ZMod.intCast_surjective ((x.snd : ZMod k) * (y.snd : ZMod k))
    have h₁ : (⟨(σ : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure (by simp [S])
    have h₂ : (⟨(α₁ : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure (by simp [S])
    have h₃ : (⟨(α₂ : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure (by simp [S])
    have h₄ : (⟨(β : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure (by simp [S])
    have heq : ⁅x, y⁆ = c₁ • (⟨(σ : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) +
        c₂ • (⟨(α₁ : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) +
        c₃ • (⟨(α₂ : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) +
        c₄ • (⟨(β : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) := by
      ext <;> simp [zsmul_eq_mul, hc₁, hc₂, hc₃, hc₄]
    rw [heq]
    exact AddSubgroup.add_mem _
      (AddSubgroup.add_mem _
        (AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ h₁ c₁) (AddSubgroup.zsmul_mem _ h₂ c₂))
        (AddSubgroup.zsmul_mem _ h₃ c₃))
      (AddSubgroup.zsmul_mem _ h₄ c₄)
  · rw [AddSubgroup.closure_le, derivedIdeal_def]
    let e₁ : L₉ k σ α₁ α₂ β hcond := ⟨1, 0⟩
    let e₂ : L₉ k σ α₁ α₂ β hcond := ⟨0, 1⟩
    rintro z (rfl | rfl | rfl | rfl)
    · have h : (⟨(σ : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) = ⁅e₁, e₁⁆ := by ext <;> simp [e₁]
      rw [h]; exact lie_mem_subgroupBracket trivial trivial
    · have h : (⟨(α₁ : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) = ⁅e₂, e₁⁆ := by ext <;> simp [e₁, e₂]
      rw [h]; exact lie_mem_subgroupBracket trivial trivial
    · have h : (⟨(α₂ : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) = ⁅e₁, e₂⁆ := by ext <;> simp [e₁, e₂]
      rw [h]; exact lie_mem_subgroupBracket trivial trivial
    · have h : (⟨(β : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) = ⁅e₂, e₂⁆ := by ext <;> simp [e₂]
      rw [h]; exact lie_mem_subgroupBracket trivial trivial

/-- The Leibniz kernel of `L₉ k σ α₁ α₂ β hcond` is generated by `⟨σ, 0⟩`, `⟨α₁ + α₂, 0⟩`, and
`⟨β, 0⟩`. -/
theorem leibnizKernel_eq :
    leibnizKernel (L₉ k σ α₁ α₂ β hcond) =
      AddSubgroup.closure
        ({⟨(σ : ZMod k), 0⟩, ⟨((α₁ + α₂ : ℤ) : ZMod k), 0⟩, ⟨(β : ZMod k), 0⟩} :
          Set (L₉ k σ α₁ α₂ β hcond)) := by
  let S : Set (L₉ k σ α₁ α₂ β hcond) :=
    {⟨(σ : ZMod k), 0⟩, ⟨((α₁ + α₂ : ℤ) : ZMod k), 0⟩, ⟨(β : ZMod k), 0⟩}
  refine le_antisymm ?_ ?_
  · rw [leibnizKernel_eq_closure, AddSubgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    dsimp only
    obtain ⟨c₁, hc₁⟩ := ZMod.intCast_surjective (x.fst * x.fst)
    obtain ⟨c₂, hc₂⟩ := ZMod.intCast_surjective (x.fst * (x.snd : ZMod k))
    obtain ⟨c₃, hc₃⟩ := ZMod.intCast_surjective ((x.snd : ZMod k) * (x.snd : ZMod k))
    have h₁ : (⟨(σ : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure (by simp [S])
    have h₂ : (⟨((α₁ + α₂ : ℤ) : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure (by simp [S])
    have h₃ : (⟨(β : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) ∈ AddSubgroup.closure S :=
      AddSubgroup.subset_closure (by simp [S])
    have heq : ⁅x, x⁆ = c₁ • (⟨(σ : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) +
        c₂ • (⟨((α₁ + α₂ : ℤ) : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) +
        c₃ • (⟨(β : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) :=
      L₉.ext (by simp only [fst_bracket, fst_add, fst_zsmul, zsmul_eq_mul, hc₁, hc₂, hc₃]
                 push_cast; ring) (by simp)
    rw [heq]
    exact AddSubgroup.add_mem _
      (AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ h₁ c₁) (AddSubgroup.zsmul_mem _ h₂ c₂))
      (AddSubgroup.zsmul_mem _ h₃ c₃)
  · rw [AddSubgroup.closure_le]
    let e₁ : L₉ k σ α₁ α₂ β hcond := ⟨1, 0⟩
    let e₂ : L₉ k σ α₁ α₂ β hcond := ⟨0, 1⟩
    let e₁₂ : L₉ k σ α₁ α₂ β hcond := ⟨1, 1⟩
    have hσ : (⟨(σ : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) ∈
        leibnizKernel (L₉ k σ α₁ α₂ β hcond) := by
      have h : (⟨(σ : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) = ⁅e₁, e₁⁆ := by ext <;> simp [e₁]
      rw [h]; exact lie_self_mem_leibnizKernel e₁
    have hβ : (⟨(β : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) ∈
        leibnizKernel (L₉ k σ α₁ α₂ β hcond) := by
      have h : (⟨(β : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) = ⁅e₂, e₂⁆ := by ext <;> simp [e₂]
      rw [h]; exact lie_self_mem_leibnizKernel e₂
    have h11 : ⁅e₁₂, e₁₂⁆ ∈ leibnizKernel (L₉ k σ α₁ α₂ β hcond) := lie_self_mem_leibnizKernel e₁₂
    rintro z (rfl | rfl | rfl)
    · exact hσ
    · have hsub : (⟨((α₁ + α₂ : ℤ) : ZMod k), 0⟩ : L₉ k σ α₁ α₂ β hcond) =
          ⁅e₁₂, e₁₂⁆ - ⟨(σ : ZMod k), 0⟩ - ⟨(β : ZMod k), 0⟩ :=
        L₉.ext (by simp [e₁₂]; ring) (by simp [e₁₂])
      rw [hsub]
      exact AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ h11 hσ) hβ
    · exact hβ

/-- Exact characterization of the left center of `L₉ k σ α₁ α₂ β hcond`. -/
theorem mem_leftCenter_iff (x : L₉ k σ α₁ α₂ β hcond) :
    x ∈ leftCenter (L₉ k σ α₁ α₂ β hcond) ↔
      x.fst * (σ : ZMod k) + (x.snd : ZMod k) * (α₁ : ZMod k) = 0 ∧
        x.fst * (α₂ : ZMod k) + (x.snd : ZMod k) * (β : ZMod k) = 0 := by
  rw [_root_.Papers.arxiv_2508_17319.mem_leftCenter_iff]
  refine ⟨fun hx ↦ ⟨by simpa using congrArg fst (hx ⟨1, 0⟩),
    by simpa using congrArg fst (hx ⟨0, 1⟩)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ y
  refine L₉.ext ?_ rfl
  rw [fst_bracket]
  calc
    x.fst * y.fst * (σ : ZMod k) + (x.snd : ZMod k) * y.fst * (α₁ : ZMod k) +
        x.fst * (y.snd : ZMod k) * (α₂ : ZMod k) +
        (x.snd : ZMod k) * (y.snd : ZMod k) * (β : ZMod k)
        = (x.fst * (σ : ZMod k) + (x.snd : ZMod k) * (α₁ : ZMod k)) * y.fst +
            (x.fst * (α₂ : ZMod k) + (x.snd : ZMod k) * (β : ZMod k)) * (y.snd : ZMod k) := by
          ring
    _ = 0 := by rw [h₁, h₂]; ring

/-- Exact characterization of the right center of `L₉ k σ α₁ α₂ β hcond`. -/
theorem mem_rightCenter_iff (y : L₉ k σ α₁ α₂ β hcond) :
    y ∈ rightCenter (L₉ k σ α₁ α₂ β hcond) ↔
      y.fst * (σ : ZMod k) + (y.snd : ZMod k) * (α₂ : ZMod k) = 0 ∧
        y.fst * (α₁ : ZMod k) + (y.snd : ZMod k) * (β : ZMod k) = 0 := by
  rw [_root_.Papers.arxiv_2508_17319.mem_rightCenter_iff]
  refine ⟨fun hy ↦ ⟨by simpa using congrArg fst (hy ⟨1, 0⟩),
    by simpa using congrArg fst (hy ⟨0, 1⟩)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ x
  refine L₉.ext ?_ rfl
  rw [fst_bracket]
  calc
    x.fst * y.fst * (σ : ZMod k) + (x.snd : ZMod k) * y.fst * (α₁ : ZMod k) +
        x.fst * (y.snd : ZMod k) * (α₂ : ZMod k) +
        (x.snd : ZMod k) * (y.snd : ZMod k) * (β : ZMod k)
        = x.fst * (y.fst * (σ : ZMod k) + (y.snd : ZMod k) * (α₂ : ZMod k)) +
            (x.snd : ZMod k) * (y.fst * (α₁ : ZMod k) + (y.snd : ZMod k) * (β : ZMod k)) := by
          ring
    _ = 0 := by rw [h₁, h₂]; ring

/-- Every integer multiple `⟨0, m * k⟩` lies in the two-sided center of `L₉ k σ α₁ α₂ β hcond`. -/
theorem mul_k_snd_mem_center (m : ℤ) :
    (⟨0, m * (k : ℤ)⟩ : L₉ k σ α₁ α₂ β hcond) ∈ center (L₉ k σ α₁ α₂ β hcond) := by
  rw [center_eq_leftCenter_inf_rightCenter, AddSubgroup.mem_inf, mem_leftCenter_iff,
    mem_rightCenter_iff]
  simp

/-- In particular, `⟨0, k⟩` always belongs to `center (L₉ k σ α₁ α₂ β hcond)`. -/
theorem k_snd_mem_center :
    (⟨0, (k : ℤ)⟩ : L₉ k σ α₁ α₂ β hcond) ∈ center (L₉ k σ α₁ α₂ β hcond) := by
  simpa using mul_k_snd_mem_center (hcond := hcond) 1

/-- Congruence witness for the counterexample `(k, σ, α₁, α₂, β) = (4, 0, 2, 0, 2)`. -/
theorem erratum_hcond_40202 : L₉Cond 4 0 2 0 2 := by simp

/-- The counterexample `L₉ 4 0 2 0 2` is non-Lie and its torsion generator `⟨1, 0⟩` is not
central. -/
theorem erratum_40202_in_domain :
    (∃ x : L₉ 4 0 2 0 2 erratum_hcond_40202, ⁅x, x⁆ ≠ 0) ∧
      (⟨1, 0⟩ : L₉ 4 0 2 0 2 erratum_hcond_40202) ∉
        center (L₉ 4 0 2 0 2 erratum_hcond_40202) := by
  refine ⟨⟨⟨0, 1⟩, fun h ↦ ?_⟩, fun hc ↦ ?_⟩
  · exact absurd (by simpa using congrArg fst h : (2 : ZMod 4) = 0) (by decide)
  · rw [center_eq_leftCenter_inf_rightCenter, AddSubgroup.mem_inf, mem_rightCenter_iff] at hc
    exact absurd (by simpa using hc.2.2 : (2 : ZMod 4) = 0) (by decide)

/-- Counterexample refuting `ζ^left(L₉) = ζ^right(L₉)`: in `L₉ 4 0 2 0 2`, `⟨1, 0⟩ ∈ leftCenter`
whereas `⟨1, 0⟩ ∉ rightCenter`. -/
theorem erratum_leftCenter_ne_rightCenter :
    leftCenter (L₉ 4 0 2 0 2 erratum_hcond_40202) ≠
      rightCenter (L₉ 4 0 2 0 2 erratum_hcond_40202) := by
  intro heq
  have hl : (⟨1, 0⟩ : L₉ 4 0 2 0 2 erratum_hcond_40202) ∈
      leftCenter (L₉ 4 0 2 0 2 erratum_hcond_40202) := by rw [mem_leftCenter_iff]; simp
  have hr : (⟨1, 0⟩ : L₉ 4 0 2 0 2 erratum_hcond_40202) ∈
      rightCenter (L₉ 4 0 2 0 2 erratum_hcond_40202) := heq ▸ hl
  rw [mem_rightCenter_iff] at hr
  exact absurd (by simpa using hr.2 : (2 : ZMod 4) = 0) (by decide)

/-- The center of `L₉ 4 0 2 0 2` is infinite. -/
theorem erratum_infinite_center :
    Infinite (center (L₉ 4 0 2 0 2 erratum_hcond_40202)) := by
  refine Infinite.of_injective
    (fun m : ℤ ↦ (⟨⟨0, m * 4⟩, mul_k_snd_mem_center m⟩ :
      center (L₉ 4 0 2 0 2 erratum_hcond_40202))) fun m₁ m₂ h ↦ ?_
  have hsnd : m₁ * 4 = m₂ * 4 := congrArg (fun z ↦ z.1.snd) h
  omega

/-- Counterexample refuting `ζ(L₉) = [L₉, L₉]`: in `L₉ 4 0 2 0 2`, `⟨0, 4⟩ ∈ center` whereas
`⟨0, 4⟩ ∉ derivedIdeal`. -/
theorem erratum_center_ne_derivedIdeal :
    center (L₉ 4 0 2 0 2 erratum_hcond_40202) ≠
      derivedIdeal (L₉ 4 0 2 0 2 erratum_hcond_40202) := by
  intro heq
  have hc : (⟨0, 4⟩ : L₉ 4 0 2 0 2 erratum_hcond_40202) ∈
      derivedIdeal (L₉ 4 0 2 0 2 erratum_hcond_40202) := heq ▸ k_snd_mem_center
  rw [derivedIdeal_def] at hc
  have hsnd0 : ∀ w ∈ subgroupBracket
      (⊤ : AddSubgroup (L₉ 4 0 2 0 2 erratum_hcond_40202)) ⊤, w.snd = 0 := fun w hw ↦
    subgroupBracket_induction (P := fun w ↦ w.snd = 0)
      (fun _ _ _ _ ↦ rfl) rfl (fun x hx ↦ by simp [hx]) (fun x y hx hy ↦ by simp [hx, hy]) hw
  have h40 : (4 : ℤ) = 0 := hsnd0 ⟨0, 4⟩ hc
  omega

end LeibnizStructure
end L₉

/-! ### Necessity of `L₉Cond` and classification on `ZMod k × ℤ` -/

section FiniteInfiniteCyclicClassification

private lemma intCast_zmod_eq_zero_of_zsmul_eq_zero {L : Type u} [AddCommGroup L] {k : ℕ}
    {a : L} (ha : addOrderOf a = k) {m : ℤ} (hm : m • a = 0) : (m : ZMod k) = 0 := by
  have hnat : m.natAbs • a = 0 := by
    rcases Int.natAbs_eq m with heq | heq
    · rw [← natCast_zsmul, ← heq]; exact hm
    · have hneg : (m.natAbs : ℤ) = -m := by omega
      rw [← natCast_zsmul, hneg, neg_zsmul, hm, neg_zero]
  have hdvd_nat : k ∣ m.natAbs := ha ▸ addOrderOf_dvd_of_nsmul_eq_zero hnat
  have hdvd_int : (k : ℤ) ∣ m := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd_nat)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd m k).mpr hdvd_int

/-- **Section 6 necessity**: In any left Leibniz ring `L`, if `a : L` has `addOrderOf a = k` and
`b : L` satisfies `⁅a, a⁆ = σ • a`, `⁅b, a⁆ = α₁ • a`, `⁅a, b⁆ = α₂ • a`, and `⁅b, b⁆ = β • a`,
then the six modular congruences `L₉Cond k σ α₁ α₂ β` hold. -/
theorem l₉Cond_of_basis_brackets {L : Type u} [LeftLeibnizRing L] {k : ℕ} {a b : L}
    (ha : addOrderOf a = k) {σ α₁ α₂ β : ℤ} (haa : ⁅a, a⁆ = σ • a) (hba : ⁅b, a⁆ = α₁ • a)
    (hab : ⁅a, b⁆ = α₂ • a) (hbb : ⁅b, b⁆ = β • a) : L₉Cond k σ α₁ α₂ β := by
  rw [l₉Cond_def]
  have h1 : (σ ^ 2) • a = 0 := by
    calc (σ ^ 2) • a = σ • (σ • a) := by rw [sq, mul_smul]
      _ = ⁅⁅a, a⁆, a⁆ := by rw [haa, LeftLeibnizRing.zsmul_lie, haa]
      _ = 0 := LeftLeibnizRing.lie_self_lie a a
  have h2 : (α₂ * σ) • a = 0 := by
    calc (α₂ * σ) • a = σ • (α₂ • a) := by rw [mul_comm, mul_smul]
      _ = ⁅⁅a, a⁆, b⁆ := by rw [haa, LeftLeibnizRing.zsmul_lie, hab]
      _ = 0 := LeftLeibnizRing.lie_self_lie a b
  have h3 : (α₂ * β) • a = 0 := by
    calc (α₂ * β) • a = β • (α₂ • a) := by rw [mul_comm, mul_smul]
      _ = ⁅⁅b, b⁆, b⁆ := by rw [hbb, LeftLeibnizRing.zsmul_lie, hab]
      _ = 0 := LeftLeibnizRing.lie_self_lie b b
  have h4 : (β * σ) • a = 0 := by
    calc (β * σ) • a = β • (σ • a) := mul_smul β σ a
      _ = ⁅⁅b, b⁆, a⁆ := by rw [hbb, LeftLeibnizRing.zsmul_lie, haa]
      _ = 0 := LeftLeibnizRing.lie_self_lie b a
  have h5 : (α₂ ^ 2 + α₂ * α₁) • a = 0 := by
    have hl := LeftLeibnizRing.leibniz_lie a b b
    have hlhs : ⁅a, ⁅b, b⁆⁆ = 0 := by
      rw [hbb, LeftLeibnizRing.lie_zsmul, haa, ← mul_smul]; exact h4
    have hrhs : ⁅⁅a, b⁆, b⁆ + ⁅b, ⁅a, b⁆⁆ = (α₂ ^ 2 + α₂ * α₁) • a := by
      rw [hab, LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.lie_zsmul, hab, hba,
        ← mul_smul, ← mul_smul, ← sq, ← add_smul]
    exact hrhs ▸ hl.symm.trans hlhs
  have h6 : (α₁ * σ) • a = 0 := by
    have hl := LeftLeibnizRing.leibniz_lie b a a
    have hlhs : ⁅b, ⁅a, a⁆⁆ = (α₁ * σ) • a := by
      rw [haa, LeftLeibnizRing.lie_zsmul, hba, ← mul_smul, mul_comm]
    have hrhs : ⁅⁅b, a⁆, a⁆ + ⁅a, ⁅b, a⁆⁆ = (α₁ * σ) • a + (α₁ * σ) • a := by
      rw [hba, LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.lie_zsmul, haa, ← mul_smul]
    rw [hlhs, hrhs] at hl
    exact add_left_cancel (hl.symm.trans (add_zero _).symm)
  exact ⟨intCast_zmod_eq_zero_of_zsmul_eq_zero ha h1,
    intCast_zmod_eq_zero_of_zsmul_eq_zero ha h2,
    intCast_zmod_eq_zero_of_zsmul_eq_zero ha h3,
    intCast_zmod_eq_zero_of_zsmul_eq_zero ha h4,
    intCast_zmod_eq_zero_of_zsmul_eq_zero ha h5,
    intCast_zmod_eq_zero_of_zsmul_eq_zero ha h6⟩

/-- Any non-Lie left Leibniz ring on `ZMod k × ℤ` with `0 < k` forces `2 ≤ k`. -/
theorem two_le_of_fin_infCyclic_not_lie {L : Type u} [LeftLeibnizRing L] {k : ℕ} (hk : 0 < k)
    (e : L ≃+ ZMod k × ℤ) (hnonlie : ∃ x : L, ⁅x, x⁆ ≠ 0) : 2 ≤ k := by
  by_contra hlt
  have hk1 : k = 1 := by omega
  subst hk1
  let eInt : L ≃+ ℤ :=
    e.trans
      { toFun := fun p ↦ p.2
        invFun := fun z ↦ (0, z)
        left_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
  obtain ⟨x, hx⟩ := hnonlie
  exact hx ((isAbelianLeibniz_of_addEquiv_int eInt).lie_self x)

/-- **Section 6 classification**: For any non-Lie left Leibniz ring `L` whose additive group is
isomorphic to `ZMod k × ℤ` (`0 < k`), we have `2 ≤ k`, and:
- if `AddCommGroup.torsion L ≤ center L`, then `L` is isomorphic (`LeibnizEquiv ℤ`) to `L₈ k d`
  for some proper positive divisor `d ∣ k` (`0 < d`, `d < k`);
- if `¬ (AddCommGroup.torsion L ≤ center L)`, then `L` is isomorphic (`LeibnizEquiv ℤ`) to
  `L₉ k σ α₁ α₂ β hcond` for integers `0 ≤ σ, α₁, α₂, β < k` with `σ ≠ 0 ∨ α₁ ≠ 0 ∨ α₂ ≠ 0`
  satisfying `L₉Cond k σ α₁ α₂ β`. -/
theorem fin_infCyclic_classification {L : Type u} [LeftLeibnizRing L] {k : ℕ} (hk : 0 < k)
    (e : L ≃+ ZMod k × ℤ) (hnonlie : ∃ x : L, ⁅x, x⁆ ≠ 0) :
    2 ≤ k ∧
      ((AddCommGroup.torsion L ≤ center L ∧
          ∃ d : ℕ, 0 < d ∧ d < k ∧ d ∣ k ∧ Nonempty (LeibnizEquiv ℤ L (L₈ k d))) ∨
        (¬ (AddCommGroup.torsion L ≤ center L) ∧
          ∃ (σ α₁ α₂ β : ℤ) (hcond : L₉Cond k σ α₁ α₂ β),
            0 ≤ σ ∧ σ < k ∧ 0 ≤ α₁ ∧ α₁ < k ∧ 0 ≤ α₂ ∧ α₂ < k ∧ 0 ≤ β ∧ β < k ∧
              (σ ≠ 0 ∨ α₁ ≠ 0 ∨ α₂ ≠ 0) ∧
              Nonempty (LeibnizEquiv ℤ L (L₉ k σ α₁ α₂ β hcond)))) := by
  have hk2 : 2 ≤ k := two_le_of_fin_infCyclic_not_lie hk e hnonlie
  have _ : NeZero k := ⟨hk.ne'⟩
  let T := (cor11_isIdeal_torsion L).toLeibnizIdeal
  have hmem_torsion_iff : ∀ x : L, x ∈ AddCommGroup.torsion L ↔ (e x).2 = 0 := by
    intro x
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    constructor
    · rintro ⟨n, hn, hnx⟩
      have h2 : n • (e x).2 = 0 := congrArg Prod.snd ((map_nsmul e n x).symm.trans
        ((congrArg e hnx).trans (map_zero e)))
      exact (mul_eq_zero.mp (by simpa [nsmul_eq_mul] using h2)).resolve_left
        (Nat.cast_ne_zero.mpr hn.ne')
    · intro hx2
      refine ⟨k, hk, e.injective ?_⟩
      rw [map_nsmul, map_zero]
      exact Prod.ext (by simp [nsmul_eq_mul]) (by simp [hx2])
  let sndHom : L →+ ℤ := (AddMonoidHom.snd (ZMod k) ℤ).comp e.toAddMonoidHom
  have hker_le : T.toAddSubgroup ≤ sndHom.ker := fun x hx ↦ by
    rw [IsIdeal.toLeibnizIdeal_toAddSubgroup] at hx
    exact (hmem_torsion_iff x).mp hx
  let quotEquivInt : (L ⧸ T) ≃+ ℤ :=
    { toFun := QuotientAddGroup.lift T.toAddSubgroup sndHom hker_le
      invFun := fun z ↦ Quotient.mk (e.symm (0, z))
      left_inv := fun q ↦ by
        induction q using _root_.Quotient.inductionOn' with | _ x =>
        change (QuotientAddGroup.mk (e.symm (0, (e x).2)) : L ⧸ T.toAddSubgroup) =
          QuotientAddGroup.mk x
        refine QuotientAddGroup.eq.mpr ?_
        rw [IsIdeal.toLeibnizIdeal_toAddSubgroup, hmem_torsion_iff]; simp
      right_inv := fun z ↦ by change sndHom (e.symm (0, z)) = z; simp [sndHom]
      map_add' := map_add _ }
  have hquot_ab : IsAbelianLeibniz (L ⧸ T) := isAbelianLeibniz_of_addEquiv_int quotEquivInt
  have hlie_mem_T : ∀ x y : L, ⁅x, y⁆ ∈ AddCommGroup.torsion L := fun x y ↦ by
    have hq : (Quotient.mk ⁅x, y⁆ : L ⧸ T) = 0 := by
      rw [Quotient.mk_bracket]
      exact (isAbelianLeibniz_iff (L ⧸ T)).mp hquot_ab (Quotient.mk x) (Quotient.mk y)
    have hm := (QuotientAddGroup.eq_zero_iff (N := T.toAddSubgroup) ⁅x, y⁆).mp hq
    rwa [IsIdeal.toLeibnizIdeal_toAddSubgroup] at hm
  let a : L := e.symm (1, 0)
  let b : L := e.symm (0, 1)
  have he_smul_a : ∀ m : ℤ, e (m • a) = ((m : ZMod k), 0) := fun m ↦ by
    rw [map_zsmul]; ext <;> simp [a, zsmul_eq_mul]
  have hdecomp : ∀ x : L, x = ((e x).1.val : ℤ) • a + (e x).2 • b := fun x ↦ by
    apply e.injective
    rw [map_add, he_smul_a, map_zsmul]
    ext <;> simp [b]
  have hT_eq_a : AddCommGroup.torsion L = AddSubgroup.zmultiples a := by
    ext x
    rw [hmem_torsion_iff, AddSubgroup.mem_zmultiples_iff]
    refine ⟨fun hx2 ↦ ⟨((e x).1.val : ℤ), ?_⟩, ?_⟩
    · have hd := hdecomp x; rw [hx2, zero_smul, add_zero] at hd; exact hd.symm
    · rintro ⟨m, rfl⟩; simp [he_smul_a]
  have ha_ord : addOrderOf a = k := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine addOrderOf_dvd_of_nsmul_eq_zero (e.injective ?_)
      rw [map_nsmul, map_zero]; ext <;> simp [a, nsmul_eq_mul]
    · have h0 : addOrderOf a • a = 0 := addOrderOf_nsmul_eq_zero a
      have hcast : ((addOrderOf a : ℕ) : ZMod k) = 0 := by
        simpa [a, map_nsmul, nsmul_eq_mul] using congrArg (fun x ↦ (e x).1) h0
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hmem_T_smul : ∀ w : L, w ∈ AddCommGroup.torsion L → w = ((e w).1.val : ℤ) • a :=
    fun w hw ↦ by
      have hd := hdecomp w
      rw [(hmem_torsion_iff w).mp hw, zero_smul, add_zero] at hd
      exact hd
  let σ : ℤ := ((e ⁅a, a⁆).1.val : ℤ)
  let α₁ : ℤ := ((e ⁅b, a⁆).1.val : ℤ)
  let α₂ : ℤ := ((e ⁅a, b⁆).1.val : ℤ)
  let β : ℤ := ((e ⁅b, b⁆).1.val : ℤ)
  have haa : ⁅a, a⁆ = σ • a := hmem_T_smul ⁅a, a⁆ (hlie_mem_T a a)
  have hba : ⁅b, a⁆ = α₁ • a := hmem_T_smul ⁅b, a⁆ (hlie_mem_T b a)
  have hab : ⁅a, b⁆ = α₂ • a := hmem_T_smul ⁅a, b⁆ (hlie_mem_T a b)
  have hbb : ⁅b, b⁆ = β • a := hmem_T_smul ⁅b, b⁆ (hlie_mem_T b b)
  refine ⟨hk2, ?_⟩
  by_cases hTc : AddCommGroup.torsion L ≤ center L
  · refine Or.inl ⟨hTc, ?_⟩
    have ha_center : a ∈ center L := hTc (hT_eq_a ▸ AddSubgroup.mem_zmultiples a)
    have ha_left : ∀ y : L, ⁅a, y⁆ = 0 := fun y ↦ (mem_center_iff.mp ha_center y).1
    have ha_right : ∀ y : L, ⁅y, a⁆ = 0 := fun y ↦ (mem_center_iff.mp ha_center y).2
    have hbb_ne : ⁅b, b⁆ ≠ 0 := by
      intro hbb0
      obtain ⟨x, hx⟩ := hnonlie
      refine hx ?_
      rw [hdecomp x, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add,
        LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.zsmul_lie,
        LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.lie_zsmul, LeftLeibnizRing.lie_zsmul,
        LeftLeibnizRing.lie_zsmul, LeftLeibnizRing.lie_zsmul,
        ha_left a, ha_left b, ha_right b, hbb0]
      simp
    obtain ⟨d, hd_dvd, u, hu_unit, hbb_u⟩ := ZMod.eq_unit_mul_divisor (e ⁅b, b⁆).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hk
    have hd_lt : d < k := by
      refine lt_of_le_of_ne (Nat.le_of_dvd hk hd_dvd) fun hdk ↦ hbb_ne (e.injective ?_)
      rw [map_zero]
      ext
      · rw [hbb_u, hdk, ZMod.natCast_self, mul_zero]; rfl
      · exact (hmem_torsion_iff ⁅b, b⁆).mp (hlie_mem_T b b)
    let u₀ : (ZMod k)ˣ := hu_unit.unit
    have hu₀_coe : (u₀ : ZMod k) = u := IsUnit.unit_spec hu_unit
    let ψAdd : L₈ k d ≃+ L :=
      { toFun := fun x ↦ e.symm (u * x.fst, x.snd)
        invFun := fun y ↦ ⟨((u₀⁻¹ : (ZMod k)ˣ) : ZMod k) * (e y).1, (e y).2⟩
        left_inv := fun x ↦
          L₈.ext (by simp [← hu₀_coe, ← mul_assoc, ← Units.val_mul]) (by simp)
        right_inv := fun y ↦ e.injective <|
          Prod.ext (by simp [← hu₀_coe, ← mul_assoc, ← Units.val_mul]) (by simp)
        map_add' := fun x₁ x₂ ↦ by dsimp; rw [← map_add]; congr 1; ext <;> simp [mul_add] }
    have hψ_lie : ∀ x y : L₈ k d, ψAdd ⁅x, y⁆ = ⁅ψAdd x, ψAdd y⁆ := fun x y ↦ by
      have hx : ψAdd x = ((u * x.fst).val : ℤ) • a + x.snd • b := by
        simpa [ψAdd] using hdecomp (ψAdd x)
      have hy : ψAdd y = ((u * y.fst).val : ℤ) • a + y.snd • b := by
        simpa [ψAdd] using hdecomp (ψAdd y)
      rw [hx, hy, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add,
        LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.zsmul_lie,
        LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.lie_zsmul, LeftLeibnizRing.lie_zsmul,
        LeftLeibnizRing.lie_zsmul, LeftLeibnizRing.lie_zsmul,
        ha_left a, ha_left b, ha_right b]
      simp only [smul_zero, zero_add, add_zero]
      apply e.injective
      rw [← mul_smul, map_zsmul]
      refine Prod.ext ?_ (by simp [ψAdd, (hmem_torsion_iff ⁅b, b⁆).mp (hlie_mem_T b b)])
      simp only [ψAdd, AddEquiv.coe_mk, Equiv.coe_fn_mk, e.apply_symm_apply, L₈.fst_bracket,
        Prod.smul_fst, hbb_u]
      rw [zsmul_eq_mul, Int.cast_mul]
      ring
    let ψ : LeibnizEquiv ℤ (L₈ k d) L :=
      { toLinearEquiv := ψAdd.toIntLinearEquiv, map_lie' := hψ_lie }
    exact ⟨d, hd_pos, hd_lt, hd_dvd, ⟨ψ.symm⟩⟩
  · refine Or.inr ⟨hTc, ?_⟩
    have hcond : L₉Cond k σ α₁ α₂ β := l₉Cond_of_basis_brackets ha_ord haa hba hab hbb
    have hσ_lt : σ < k := Nat.cast_lt.mpr (ZMod.val_lt _)
    have hα₁_lt : α₁ < k := Nat.cast_lt.mpr (ZMod.val_lt _)
    have hα₂_lt : α₂ < k := Nat.cast_lt.mpr (ZMod.val_lt _)
    have hβ_lt : β < k := Nat.cast_lt.mpr (ZMod.val_lt _)
    have hnonzero : σ ≠ 0 ∨ α₁ ≠ 0 ∨ α₂ ≠ 0 := by
      by_contra hall; push Not at hall
      rcases hall with ⟨hσ0, hα₁0, hα₂0⟩
      rw [hσ0, zero_smul] at haa; rw [hα₁0, zero_smul] at hba; rw [hα₂0, zero_smul] at hab
      refine hTc ?_
      rw [hT_eq_a, AddSubgroup.zmultiples_le, mem_center_iff]
      intro y
      rw [hdecomp y, LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie,
        LeftLeibnizRing.lie_zsmul, LeftLeibnizRing.lie_zsmul,
        LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.zsmul_lie, haa, hab, hba]
      simp
    let ψAdd : L₉ k σ α₁ α₂ β hcond ≃+ L :=
      (L₉.addEquiv : L₉ k σ α₁ α₂ β hcond ≃+ ZMod k × ℤ).trans e.symm
    have hψ_lie : ∀ x y : L₉ k σ α₁ α₂ β hcond, ψAdd ⁅x, y⁆ = ⁅ψAdd x, ψAdd y⁆ := fun x y ↦ by
      have hx : ψAdd x = (x.fst.val : ℤ) • a + x.snd • b := by
        simpa [ψAdd] using hdecomp (ψAdd x)
      have hy : ψAdd y = (y.fst.val : ℤ) • a + y.snd • b := by
        simpa [ψAdd] using hdecomp (ψAdd y)
      rw [hx, hy, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add,
        LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.zsmul_lie,
        LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.lie_zsmul, LeftLeibnizRing.lie_zsmul,
        LeftLeibnizRing.lie_zsmul, LeftLeibnizRing.lie_zsmul, haa, hba, hab, hbb]
      simp only [smul_smul, ← add_smul]
      apply e.injective
      rw [he_smul_a]
      simp only [ψAdd, AddEquiv.trans_apply, L₉.addEquiv_apply, e.apply_symm_apply]
      ext
      · simp only [L₉.fst_bracket]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      · rfl
    let ψ : LeibnizEquiv ℤ (L₉ k σ α₁ α₂ β hcond) L :=
      { toLinearEquiv := ψAdd.toIntLinearEquiv, map_lie' := hψ_lie }
    exact ⟨σ, α₁, α₂, β, hcond, Nat.cast_nonneg _, hσ_lt, Nat.cast_nonneg _, hα₁_lt,
      Nat.cast_nonneg _, hα₂_lt, Nat.cast_nonneg _, hβ_lt, hnonzero, ⟨ψ.symm⟩⟩

end FiniteInfiniteCyclicClassification

end Papers.arxiv_2508_17319
