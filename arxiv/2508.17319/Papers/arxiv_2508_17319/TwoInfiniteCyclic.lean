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
public import Mathlib.GroupTheory.Torsion

import Mathlib.Data.Int.GCD

/-!
# Leibniz Rings on a Direct Sum of Two Infinite Cyclic Groups (`ℤ × ℤ`)

This module formalizes Section 5 of Kurdachenko, Pypka, and Semko (`arXiv:2508.17319v1`) under
standard Lean axioms, classifying non-Lie left Leibniz rings whose additive group is isomorphic to
the direct sum `ℤ × ℤ` of two infinite cyclic groups.

## Main declarations

- `L₇`, `L₇.instLeftLeibnizRing`, `L₇.not_lie_iff`, `L₇.isSymmetricLeibniz_iff`,
  `L₇.zero_alpha_not_equiv_of_ne_zero`, `L₇.leftCenter_eq`, `L₇.mem_rightCenter_iff`,
  `L₇.rightCenter_ne_bot`, `L₇.center_eq`, `L₇.center_zero_alpha_eq`, `L₇.leibnizKernel_eq`,
  `L₇.leibnizKernel_eq_zmultiples_gcd`, `L₇.derivedIdeal_eq`, `L₇.derivedIdeal_eq_zmultiples_gcd`:
  the rank-2 torsion-free left Leibniz ring family `L₇ α β` on `ℤ × ℤ` and its exact ideal
  invariants.
- `two_infCyclic_torsion_over_kernel_eq_leftCenter`: structural identification of the preimage in
  `L` of the periodic subgroup `AddCommGroup.torsion (L ⧸ leibnizKernel L)` with `leftCenter L`.
- `two_infCyclic_classification`: complete classification of non-Lie left Leibniz rings on `ℤ × ℤ`
  up to `LeibnizEquiv ℤ` into `L₇ α β` with normalized integer parameters `0 ≤ α` and `0 < β`.

## Source correspondence

- `LRings.tex` lines 623-678 (Section 5): `L₇`, `two_infCyclic_torsion_over_kernel_eq_leftCenter`,
  and `two_infCyclic_classification`.

## Formalization Notes (`arXiv:2508.17319v1`)

- `LRings.tex` line 638 states `[b, a] = α a` for positive integers `α, β`, omitting `α = 0`. In
  fact `L₇ 0 β` (`0 < β`) is a symmetric non-Lie left Leibniz ring on `ℤ × ℤ` that is not
  isomorphic to `L₇ α' β'` for any `α' ≠ 0` (`L₇.zero_alpha_not_equiv_of_ne_zero`), and at `α = 0`
  its two-sided center is `⟨a₁⟩ ≠ ⊥` (`L₇.center_zero_alpha_eq`). Normalizing basis shifts and
  signs yields `0 ≤ α` and `0 < β`.
- `LRings.tex` line 676 claims `ζ^right(L₇) = ⟨0⟩` and `Leib(L₇) = ⟨β a₁⟩`. Whenever
  `α ≠ 0 ∨ β ≠ 0`, `⟨β, -α⟩` is a nonzero element of `rightCenter (L₇ α β)`
  (`L₇.rightCenter_ne_bot`), and `leibnizKernel (L₇ α β)` equals
  `AddSubgroup.closure {⟨α, 0⟩, ⟨β, 0⟩} = AddSubgroup.zmultiples ⟨Int.gcd α β, 0⟩` because
  `[a₁ + a₂, a₁ + a₂] - [a₂, a₂] = α a₁` (`L₇.leibnizKernel_eq`, `L₇.erratum_leib_ne`).
-/

public section

namespace Papers.arxiv_2508_17319

universe u

/-! ### Model `L₇` on `ℤ × ℤ` -/

/-- Non-abelian left Leibniz ring model `L₇ α β` on `ℤ × ℤ` with basis brackets
`[a₁, a₁] = [a₁, a₂] = 0`, `[a₂, a₁] = α a₁`, and `[a₂, a₂] = β a₁`. -/
@[ext]
structure L₇ (α β : ℤ) where
  /-- First coordinate (`a₁`-component). -/
  fst : ℤ
  /-- Second coordinate (`a₂`-component). -/
  snd : ℤ

namespace L₇

section BasicOps
variable {α β : ℤ}

@[simp] theorem mk_fst_snd (x : L₇ α β) : mk x.fst x.snd = x := rfl
instance instZero : Zero (L₇ α β) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (L₇ α β) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (L₇ α β) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (L₇ α β) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
@[simp] theorem fst_zero : (0 : L₇ α β).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : L₇ α β).snd = 0 := rfl
@[simp] theorem fst_add (x y : L₇ α β) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : L₇ α β) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : L₇ α β) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : L₇ α β) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_sub (x y : L₇ α β) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem snd_sub (x y : L₇ α β) : (x - y).snd = x.snd - y.snd := rfl

instance instAddCommGroup : AddCommGroup (L₇ α β) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Additive equivalence between `L₇ α β` and `ℤ × ℤ`. -/
def addEquiv : L₇ α β ≃+ ℤ × ℤ where
  toFun x := (x.fst, x.snd)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Definitional formula for `L₇.addEquiv`. -/
theorem addEquiv_def :
    (addEquiv : L₇ α β ≃+ ℤ × ℤ) =
      { toFun := fun x ↦ (x.fst, x.snd), invFun := fun v ↦ ⟨v.1, v.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } := by
  rfl

@[simp] theorem addEquiv_apply (x : L₇ α β) : addEquiv x = (x.fst, x.snd) := by rfl
@[simp] theorem addEquiv_symm_apply (v : ℤ × ℤ) :
    (addEquiv : L₇ α β ≃+ ℤ × ℤ).symm v = ⟨v.1, v.2⟩ := by rfl

@[simp] theorem fst_nsmul (n : ℕ) (x : L₇ α β) : (n • x).fst = n • x.fst :=
  congrArg Prod.fst (map_nsmul (addEquiv : L₇ α β ≃+ ℤ × ℤ).toAddMonoidHom n x)
@[simp] theorem snd_nsmul (n : ℕ) (x : L₇ α β) : (n • x).snd = n • x.snd :=
  congrArg Prod.snd (map_nsmul (addEquiv : L₇ α β ≃+ ℤ × ℤ).toAddMonoidHom n x)
@[simp] theorem fst_zsmul (z : ℤ) (x : L₇ α β) : (z • x).fst = z • x.fst :=
  congrArg Prod.fst (map_zsmul (addEquiv : L₇ α β ≃+ ℤ × ℤ).toAddMonoidHom z x)
@[simp] theorem snd_zsmul (z : ℤ) (x : L₇ α β) : (z • x).snd = z • x.snd :=
  congrArg Prod.snd (map_zsmul (addEquiv : L₇ α β ≃+ ℤ × ℤ).toAddMonoidHom z x)

end BasicOps

section LeibnizStructure
variable {α β : ℤ}

instance instBracket : Bracket (L₇ α β) (L₇ α β) :=
  ⟨fun x y ↦ ⟨x.snd * y.fst * α + x.snd * y.snd * β, 0⟩⟩

@[simp] theorem fst_bracket (x y : L₇ α β) :
    ⁅x, y⁆.fst = x.snd * y.fst * α + x.snd * y.snd * β := rfl
@[simp] theorem snd_bracket (x y : L₇ α β) : ⁅x, y⁆.snd = 0 := rfl

/-- Left Leibniz ring instance on `L₇ α β` for all `α β : ℤ`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (L₇ α β) where
  add_lie x y z := L₇.ext (by simp only [fst_bracket, snd_add, fst_add]; ring) rfl
  lie_add x y z := L₇.ext (by simp only [fst_bracket, snd_add, fst_add]; ring) rfl
  leibniz_lie x y z := L₇.ext (by simp only [fst_bracket, snd_bracket, fst_add]; ring) rfl

/-- `L₇ α β` is not a Lie ring if and only if `α ≠ 0 ∨ β ≠ 0`. -/
theorem not_lie_iff : (∃ x : L₇ α β, ⁅x, x⁆ ≠ 0) ↔ α ≠ 0 ∨ β ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩
    by_contra h0
    push Not at h0
    exact hx (by ext <;> simp [h0.1, h0.2])
  · rintro (hα | hβ)
    · by_cases hβ : β = 0
      · exact ⟨⟨1, 1⟩, fun h ↦ hα (by simpa [hβ] using congrArg fst h)⟩
      · exact ⟨⟨0, 1⟩, fun h ↦ hβ (by simpa using congrArg fst h)⟩
    · exact ⟨⟨0, 1⟩, fun h ↦ hβ (by simpa using congrArg fst h)⟩

/-- `L₇ α β` is a symmetric Leibniz ring if and only if `α = 0`. -/
theorem isSymmetricLeibniz_iff : IsSymmetricLeibniz (L₇ α β) ↔ α = 0 := by
  rw [_root_.Papers.arxiv_2508_17319.isSymmetricLeibniz_iff]
  constructor
  · intro hsym
    have h : α * α = 0 := by simpa using congrArg fst (hsym ⟨0, 1⟩ ⟨0, 1⟩ ⟨1, 0⟩)
    exact mul_self_eq_zero.mp h
  · rintro rfl x y z
    ext <;> simp

/-- When `α' ≠ 0`, `L₇ 0 β` and `L₇ α' β'` are never isomorphic as Leibniz rings. -/
theorem zero_alpha_not_equiv_of_ne_zero {β α' β' : ℤ} (hα' : α' ≠ 0) :
    IsEmpty (LeibnizEquiv ℤ (L₇ 0 β) (L₇ α' β')) := by
  refine ⟨fun φ ↦ hα' ?_⟩
  apply (L₇.isSymmetricLeibniz_iff (α := α') (β := β')).mp
  rw [_root_.Papers.arxiv_2508_17319.isSymmetricLeibniz_iff]
  intro x y z
  obtain ⟨a, rfl⟩ := φ.surjective x
  obtain ⟨b, rfl⟩ := φ.surjective y
  obtain ⟨c, rfl⟩ := φ.surjective z
  have hs := (_root_.Papers.arxiv_2508_17319.isSymmetricLeibniz_iff (L₇ 0 β)).mp
    (L₇.isSymmetricLeibniz_iff.mpr rfl) a b c
  simpa [map_sub, φ.map_lie] using congrArg φ hs

private lemma mem_zmultiples_e1_iff (x : L₇ α β) :
    x ∈ AddSubgroup.zmultiples (⟨1, 0⟩ : L₇ α β) ↔ x.snd = 0 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  exact ⟨by rintro ⟨k, rfl⟩; simp, fun hx ↦ ⟨x.fst, by ext <;> simp [hx]⟩⟩

/-- When `α ≠ 0 ∨ β ≠ 0`, the left center of `L₇ α β` is generated by `a₁ = ⟨1, 0⟩`. -/
theorem leftCenter_eq (h : α ≠ 0 ∨ β ≠ 0) :
    leftCenter (L₇ α β) = AddSubgroup.zmultiples ⟨1, 0⟩ := by
  ext x
  rw [mem_leftCenter_iff, mem_zmultiples_e1_iff]
  constructor
  · intro hx
    rcases h with hα | hβ
    · exact (mul_eq_zero.mp (by simpa using congrArg fst (hx ⟨1, 0⟩))).resolve_right hα
    · exact (mul_eq_zero.mp (by simpa using congrArg fst (hx ⟨0, 1⟩))).resolve_right hβ
  · intro hx y
    ext <;> simp [hx]

/-- Exact characterization of the right center of `L₇ α β`. -/
theorem mem_rightCenter_iff (y : L₇ α β) :
    y ∈ rightCenter (L₇ α β) ↔ y.fst * α + y.snd * β = 0 := by
  rw [_root_.Papers.arxiv_2508_17319.mem_rightCenter_iff]
  refine ⟨fun hy ↦ by simpa using congrArg fst (hy ⟨0, 1⟩), fun hy x ↦ L₇.ext ?_ rfl⟩
  rw [fst_bracket]
  calc
    x.snd * y.fst * α + x.snd * y.snd * β = x.snd * (y.fst * α + y.snd * β) := by ring
    _ = 0 := by rw [hy, mul_zero]

/-- The element `⟨β, -α⟩` always belongs to the right center of `L₇ α β`. -/
theorem beta_neg_alpha_mem_rightCenter : (⟨β, -α⟩ : L₇ α β) ∈ rightCenter (L₇ α β) := by
  rw [mem_rightCenter_iff]; ring

/-- When `α ≠ 0 ∨ β ≠ 0`, the right center of `L₇ α β` is nontrivial, witnessed by `⟨β, -α⟩ ≠ 0`. -/
theorem rightCenter_ne_bot (h : α ≠ 0 ∨ β ≠ 0) : rightCenter (L₇ α β) ≠ ⊥ := by
  intro hbot
  have hmem : (⟨β, -α⟩ : L₇ α β) ∈ rightCenter (L₇ α β) := beta_neg_alpha_mem_rightCenter
  rw [hbot, AddSubgroup.mem_bot] at hmem
  exact h.elim (fun hα ↦ hα (neg_eq_zero.mp (congrArg snd hmem)))
    (fun hβ ↦ hβ (congrArg fst hmem))

/-- When `α ≠ 0`, the two-sided center of `L₇ α β` is trivial. -/
theorem center_eq (hα : α ≠ 0) : center (L₇ α β) = ⊥ := by
  rw [center_eq_leftCenter_inf_rightCenter, leftCenter_eq (Or.inl hα), eq_bot_iff]
  intro x hx
  rcases AddSubgroup.mem_inf.mp hx with ⟨hl, hr⟩
  rw [mem_zmultiples_e1_iff] at hl
  rw [mem_rightCenter_iff, hl, zero_mul, add_zero] at hr
  exact AddSubgroup.mem_bot.mpr (L₇.ext ((mul_eq_zero.mp hr).resolve_right hα) hl)

/-- When `α = 0` and `β ≠ 0`, the two-sided center of `L₇ 0 β` is `⟨a₁⟩ = zmultiples ⟨1, 0⟩`. -/
theorem center_zero_alpha_eq {β : ℤ} (hβ : β ≠ 0) :
    center (L₇ 0 β) = AddSubgroup.zmultiples ⟨1, 0⟩ := by
  rw [center_eq_leftCenter_inf_rightCenter, leftCenter_eq (Or.inr hβ)]
  ext x
  rw [AddSubgroup.mem_inf, mem_zmultiples_e1_iff, mem_rightCenter_iff]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by simp [hx]⟩⟩

private lemma closure_alpha_beta_eq_zmultiples_gcd :
    AddSubgroup.closure ({(⟨α, 0⟩ : L₇ α β), ⟨β, 0⟩} : Set (L₇ α β)) =
      AddSubgroup.zmultiples ⟨(Int.gcd α β : ℤ), 0⟩ := by
  refine le_antisymm ?_ ?_
  · rw [AddSubgroup.closure_le]
    rintro x (rfl | rfl)
    · obtain ⟨k, hk⟩ := Int.gcd_dvd_left α β
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, L₇.ext ?_ (by simp)⟩
      rw [fst_zsmul, zsmul_eq_mul, mul_comm]
      exact hk.symm
    · obtain ⟨k, hk⟩ := Int.gcd_dvd_right α β
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, L₇.ext ?_ (by simp)⟩
      rw [fst_zsmul, zsmul_eq_mul, mul_comm]
      exact hk.symm
  · rw [AddSubgroup.zmultiples_le]
    have hα : (⟨α, 0⟩ : L₇ α β) ∈ AddSubgroup.closure ({⟨α, 0⟩, ⟨β, 0⟩} : Set (L₇ α β)) :=
      AddSubgroup.subset_closure (Set.mem_insert _ _)
    have hβ : (⟨β, 0⟩ : L₇ α β) ∈ AddSubgroup.closure ({⟨α, 0⟩, ⟨β, 0⟩} : Set (L₇ α β)) :=
      AddSubgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hbez : (⟨(Int.gcd α β : ℤ), 0⟩ : L₇ α β) =
        Int.gcdA α β • (⟨α, 0⟩ : L₇ α β) + Int.gcdB α β • (⟨β, 0⟩ : L₇ α β) :=
      L₇.ext (by simp [Int.gcd_eq_gcd_ab α β]; ring) (by simp)
    rw [hbez]
    exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hα _) (AddSubgroup.zsmul_mem _ hβ _)

private lemma derivedIdeal_le_closure :
    derivedIdeal (L₇ α β) ≤ AddSubgroup.closure ({⟨α, 0⟩, ⟨β, 0⟩} : Set (L₇ α β)) := by
  rw [derivedIdeal_def, subgroupBracket_le_iff]
  intro x _ y _
  have hα : (⟨α, 0⟩ : L₇ α β) ∈ AddSubgroup.closure ({⟨α, 0⟩, ⟨β, 0⟩} : Set (L₇ α β)) :=
    AddSubgroup.subset_closure (Set.mem_insert _ _)
  have hβ : (⟨β, 0⟩ : L₇ α β) ∈ AddSubgroup.closure ({⟨α, 0⟩, ⟨β, 0⟩} : Set (L₇ α β)) :=
    AddSubgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have heq : ⁅x, y⁆ = (x.snd * y.fst) • (⟨α, 0⟩ : L₇ α β) +
      (x.snd * y.snd) • (⟨β, 0⟩ : L₇ α β) := by ext <;> simp
  rw [heq]
  exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hα _) (AddSubgroup.zsmul_mem _ hβ _)

private lemma closure_le_leibnizKernel :
    AddSubgroup.closure ({⟨α, 0⟩, ⟨β, 0⟩} : Set (L₇ α β)) ≤ leibnizKernel (L₇ α β) := by
  rw [AddSubgroup.closure_le]
  have hβ_mem : (⟨β, 0⟩ : L₇ α β) ∈ leibnizKernel (L₇ α β) := by
    have hgen : (⟨β, 0⟩ : L₇ α β) = ⁅(⟨0, 1⟩ : L₇ α β), ⟨0, 1⟩⁆ := by ext <;> simp
    rw [hgen]; exact lie_self_mem_leibnizKernel (⟨0, 1⟩ : L₇ α β)
  have hsum_mem : (⟨α + β, 0⟩ : L₇ α β) ∈ leibnizKernel (L₇ α β) := by
    have hgen : (⟨α + β, 0⟩ : L₇ α β) = ⁅(⟨1, 1⟩ : L₇ α β), ⟨1, 1⟩⁆ := by ext <;> simp
    rw [hgen]; exact lie_self_mem_leibnizKernel (⟨1, 1⟩ : L₇ α β)
  rintro x (rfl | rfl)
  · have hsub : (⟨α, 0⟩ : L₇ α β) = ⟨α + β, 0⟩ - ⟨β, 0⟩ := by ext <;> simp
    rw [hsub]; exact AddSubgroup.sub_mem _ hsum_mem hβ_mem
  · exact hβ_mem

/-- The Leibniz kernel of `L₇ α β` equals `AddSubgroup.closure {⟨α, 0⟩, ⟨β, 0⟩}`. -/
theorem leibnizKernel_eq :
    leibnizKernel (L₇ α β) = AddSubgroup.closure ({⟨α, 0⟩, ⟨β, 0⟩} : Set (L₇ α β)) :=
  le_antisymm ((leibnizKernel_le_derivedIdeal (L₇ α β)).trans derivedIdeal_le_closure)
    closure_le_leibnizKernel

/-- The Leibniz kernel of `L₇ α β` is cyclic, generated by `⟨Int.gcd α β, 0⟩`. -/
theorem leibnizKernel_eq_zmultiples_gcd :
    leibnizKernel (L₇ α β) = AddSubgroup.zmultiples ⟨(Int.gcd α β : ℤ), 0⟩ :=
  leibnizKernel_eq.trans closure_alpha_beta_eq_zmultiples_gcd

/-- The derived ideal of `L₇ α β` equals `AddSubgroup.closure {⟨α, 0⟩, ⟨β, 0⟩}`. -/
theorem derivedIdeal_eq :
    derivedIdeal (L₇ α β) = AddSubgroup.closure ({⟨α, 0⟩, ⟨β, 0⟩} : Set (L₇ α β)) :=
  le_antisymm derivedIdeal_le_closure
    (closure_le_leibnizKernel.trans (leibnizKernel_le_derivedIdeal (L₇ α β)))

/-- The derived ideal of `L₇ α β` is cyclic, generated by `⟨Int.gcd α β, 0⟩`. -/
theorem derivedIdeal_eq_zmultiples_gcd :
    derivedIdeal (L₇ α β) = AddSubgroup.zmultiples ⟨(Int.gcd α β : ℤ), 0⟩ :=
  derivedIdeal_eq.trans closure_alpha_beta_eq_zmultiples_gcd

/-- Counterexample refuting `Leib(L₇) = ⟨β a₁⟩`: in `L₇ 1 2`, `⟨1, 0⟩ ∈ leibnizKernel (L₇ 1 2)`
whereas `⟨1, 0⟩ ∉ AddSubgroup.zmultiples ⟨2, 0⟩`. -/
theorem erratum_leib_ne :
    (⟨1, 0⟩ : L₇ 1 2) ∈ leibnizKernel (L₇ 1 2) ∧
      (⟨1, 0⟩ : L₇ 1 2) ∉ AddSubgroup.zmultiples (⟨2, 0⟩ : L₇ 1 2) ∧
      leibnizKernel (L₇ 1 2) ≠ AddSubgroup.zmultiples (⟨2, 0⟩ : L₇ 1 2) := by
  have hmem : (⟨1, 0⟩ : L₇ 1 2) ∈ leibnizKernel (L₇ 1 2) := by
    rw [leibnizKernel_eq]; exact AddSubgroup.subset_closure (Set.mem_insert _ _)
  have hnot : (⟨1, 0⟩ : L₇ 1 2) ∉ AddSubgroup.zmultiples (⟨2, 0⟩ : L₇ 1 2) := by
    rw [AddSubgroup.mem_zmultiples_iff]
    rintro ⟨k, hk⟩
    have h1 : k * 2 = 1 := by simpa using congrArg fst hk
    omega
  exact ⟨hmem, hnot, fun heq ↦ hnot (heq ▸ hmem)⟩

/-- Basis-shift isomorphism `L₇ α 0 ≃ L₇ α α` sending `(x₁, x₂) ↦ (x₁ - x₂, x₂)`. -/
def shiftEquiv (α : ℤ) : LeibnizEquiv ℤ (L₇ α 0) (L₇ α α) where
  toLinearEquiv :=
    ({ toFun := fun x ↦ ⟨x.fst - x.snd, x.snd⟩
       invFun := fun y ↦ ⟨y.fst + y.snd, y.snd⟩
       left_inv := fun x ↦ by ext <;> simp
       right_inv := fun y ↦ by ext <;> simp
       map_add' := fun x y ↦ L₇.ext (by simp; ring) rfl } : L₇ α 0 ≃+ L₇ α α).toIntLinearEquiv
  map_lie' x y := L₇.ext
    (by
      change x.snd * y.fst * α + x.snd * y.snd * 0 - 0 =
        x.snd * (y.fst - y.snd) * α + x.snd * y.snd * α
      ring) rfl

/-- Sign-flip isomorphism `L₇ α β ≃ L₇ (-α) β` negating the second basis vector. -/
def negSndEquiv (α β : ℤ) : LeibnizEquiv ℤ (L₇ α β) (L₇ (-α) β) where
  toLinearEquiv :=
    ({ toFun := fun x ↦ ⟨x.fst, -x.snd⟩
       invFun := fun y ↦ ⟨y.fst, -y.snd⟩
       left_inv := fun x ↦ by ext <;> simp
       right_inv := fun y ↦ by ext <;> simp
       map_add' := fun x y ↦ L₇.ext rfl (by simp; ring) } :
      L₇ α β ≃+ L₇ (-α) β).toIntLinearEquiv
  map_lie' x y := L₇.ext
    (by
      change x.snd * y.fst * α + x.snd * y.snd * β =
        (-x.snd) * y.fst * (-α) + (-x.snd) * (-y.snd) * β
      ring) rfl

/-- Sign-flip isomorphism `L₇ α β ≃ L₇ α (-β)` negating the first basis vector. -/
def negFstEquiv (α β : ℤ) : LeibnizEquiv ℤ (L₇ α β) (L₇ α (-β)) where
  toLinearEquiv :=
    ({ toFun := fun x ↦ ⟨-x.fst, x.snd⟩
       invFun := fun y ↦ ⟨-y.fst, y.snd⟩
       left_inv := fun x ↦ by ext <;> simp
       right_inv := fun y ↦ by ext <;> simp
       map_add' := fun x y ↦ L₇.ext (by simp; ring) rfl } :
      L₇ α β ≃+ L₇ α (-β)).toIntLinearEquiv
  map_lie' x y := L₇.ext
    (by
      change -(x.snd * y.fst * α + x.snd * y.snd * β) =
        x.snd * (-y.fst) * α + x.snd * y.snd * (-β)
      ring) rfl

/-- Every `L₇ α₀ β₀` with `α₀ ≠ 0 ∨ β₀ ≠ 0` is isomorphic to `L₇ α β` with `0 ≤ α` and `0 < β`. -/
theorem exists_normalized_equiv {α₀ β₀ : ℤ} (h : α₀ ≠ 0 ∨ β₀ ≠ 0) :
    ∃ α β : ℤ, 0 ≤ α ∧ 0 < β ∧ Nonempty (LeibnizEquiv ℤ (L₇ α₀ β₀) (L₇ α β)) := by
  have step1 : ∃ α₁ β₁ : ℤ, β₁ ≠ 0 ∧ Nonempty (LeibnizEquiv ℤ (L₇ α₀ β₀) (L₇ α₁ β₁)) := by
    by_cases hβ₀ : β₀ = 0
    · subst hβ₀
      exact ⟨α₀, α₀, h.resolve_right (not_not.mpr rfl), ⟨shiftEquiv α₀⟩⟩
    · exact ⟨α₀, β₀, hβ₀, ⟨LeibnizEquiv.refl⟩⟩
  obtain ⟨α₁, β₁, hβ₁, ⟨e₁⟩⟩ := step1
  have step2 :
      ∃ α₂ β₂ : ℤ, 0 ≤ α₂ ∧ β₂ ≠ 0 ∧ Nonempty (LeibnizEquiv ℤ (L₇ α₀ β₀) (L₇ α₂ β₂)) := by
    by_cases hα₁ : 0 ≤ α₁
    · exact ⟨α₁, β₁, hα₁, hβ₁, ⟨e₁⟩⟩
    · exact ⟨-α₁, β₁, by omega, hβ₁, ⟨e₁.trans (negSndEquiv α₁ β₁)⟩⟩
  obtain ⟨α₂, β₂, hα₂, hβ₂, ⟨e₂⟩⟩ := step2
  by_cases hβ₂_pos : 0 < β₂
  · exact ⟨α₂, β₂, hα₂, hβ₂_pos, ⟨e₂⟩⟩
  · exact ⟨α₂, -β₂, hα₂, by omega, ⟨e₂.trans (negFstEquiv α₂ β₂)⟩⟩

end LeibnizStructure
end L₇

/-! ### Section 5: Classification of non-Lie left Leibniz rings on `ℤ × ℤ` -/

section TwoInfiniteCyclicClassification

private lemma pure_proper_subgroup_int_prod {Z : AddSubgroup (ℤ × ℤ)} (hne_bot : Z ≠ ⊥)
    (hne_top : Z ≠ ⊤) (hpure : ∀ (n : ℤ) (v : ℤ × ℤ), n ≠ 0 → n • v ∈ Z → v ∈ Z) :
    ∃ Φ : ℤ × ℤ ≃+ ℤ × ℤ, ∀ m n : ℤ, Φ (m, n) ∈ Z ↔ n = 0 := by
  have hex : ∃ v₀ ∈ Z, v₀ ≠ (0 : ℤ × ℤ) := by
    by_contra hall; push Not at hall
    exact hne_bot (eq_bot_iff.mpr fun v hv ↦ AddSubgroup.mem_bot.mpr (hall v hv))
  obtain ⟨⟨p₀, q₀⟩, hv₀_mem, hv₀_ne⟩ := hex
  let g : ℕ := Int.gcd p₀ q₀
  have hg_ne_zero : g ≠ 0 := fun hg0 ↦
    hv₀_ne (Prod.ext (Int.gcd_eq_zero_iff.mp hg0).1 (Int.gcd_eq_zero_iff.mp hg0).2)
  have hg_int_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne_zero
  obtain ⟨p, hp⟩ := Int.gcd_dvd_left p₀ q₀
  obtain ⟨q, hq⟩ := Int.gcd_dvd_right p₀ q₀
  have hpq_smul : (g : ℤ) • (p, q) = (p₀, q₀) :=
    Prod.ext (by simpa [zsmul_eq_mul] using hp.symm) (by simpa [zsmul_eq_mul] using hq.symm)
  have hpq_mem : (p, q) ∈ Z := hpure (g : ℤ) (p, q) hg_int_ne (hpq_smul ▸ hv₀_mem)
  let w : ℤ := Int.gcdA p₀ q₀
  let v : ℤ := -Int.gcdB p₀ q₀
  have hdet : p * w - q * v = 1 := by
    refine (mul_left_cancel₀ hg_int_ne ?_).symm
    calc
      (g : ℤ) * 1 = (Int.gcd p₀ q₀ : ℤ) := mul_one _
      _ = p₀ * Int.gcdA p₀ q₀ + q₀ * Int.gcdB p₀ q₀ := Int.gcd_eq_gcd_ab p₀ q₀
      _ = ((g : ℤ) * p) * w + ((g : ℤ) * q) * (-v) := by dsimp [w, v]; rw [← hp, ← hq]; ring
      _ = (g : ℤ) * (p * w - q * v) := by ring
  let Φ : ℤ × ℤ ≃+ ℤ × ℤ :=
    { toFun := fun x ↦ (x.1 * p + x.2 * v, x.1 * q + x.2 * w)
      invFun := fun y ↦ (y.1 * w - y.2 * v, -y.1 * q + y.2 * p)
      left_inv := fun x ↦ Prod.ext
        (by
          calc (x.1 * p + x.2 * v) * w - (x.1 * q + x.2 * w) * v
              = x.1 * (p * w - q * v) := by ring
            _ = x.1 := by rw [hdet, mul_one])
        (by
          calc -(x.1 * p + x.2 * v) * q + (x.1 * q + x.2 * w) * p
              = x.2 * (p * w - q * v) := by ring
            _ = x.2 := by rw [hdet, mul_one])
      right_inv := fun y ↦ Prod.ext
        (by
          calc (y.1 * w - y.2 * v) * p + (-y.1 * q + y.2 * p) * v
              = y.1 * (p * w - q * v) := by ring
            _ = y.1 := by rw [hdet, mul_one])
        (by
          calc (y.1 * w - y.2 * v) * q + (-y.1 * q + y.2 * p) * w
              = y.2 * (p * w - q * v) := by ring
            _ = y.2 := by rw [hdet, mul_one])
      map_add' := fun x y ↦ Prod.ext (by dsimp; ring) (by dsimp; ring) }
  have hvw_not_mem : (v, w) ∉ Z := by
    intro hvw
    refine hne_top (eq_top_iff.mpr fun y _ ↦ ?_)
    obtain ⟨⟨m, n⟩, rfl⟩ := Φ.surjective y
    have hlin : Φ (m, n) = m • (p, q) + n • (v, w) := by ext <;> simp [Φ]
    rw [hlin]
    exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hpq_mem m)
      (AddSubgroup.zsmul_mem _ hvw n)
  refine ⟨Φ, fun m n ↦ ?_⟩
  have hlin : Φ (m, n) = m • (p, q) + n • (v, w) := by ext <;> simp [Φ]
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · by_contra hn0
    have hn_mem : n • (v, w) ∈ Z := by
      have hsub : n • (v, w) = Φ (m, n) - m • (p, q) := by rw [hlin]; abel
      rw [hsub]
      exact AddSubgroup.sub_mem _ hmem (AddSubgroup.zsmul_mem _ hpq_mem m)
    exact hvw_not_mem (hpure n (v, w) hn0 hn_mem)
  · rintro rfl
    rw [hlin, zero_smul, add_zero]
    exact AddSubgroup.zsmul_mem _ hpq_mem m

private lemma leftCenter_basis_of_addEquiv_int_prod {L : Type u} [LeftLeibnizRing L]
    (e : L ≃+ ℤ × ℤ) (hnonlie : ∃ x : L, ⁅x, x⁆ ≠ 0) :
    ∃ (e' : ℤ × ℤ ≃+ L) (α₀ β₀ : ℤ),
      leftCenter L = AddSubgroup.zmultiples (e' (1, 0)) ∧
      ⁅e' (0, 1), e' (1, 0)⁆ = α₀ • e' (1, 0) ∧
      ⁅e' (0, 1), e' (0, 1)⁆ = β₀ • e' (1, 0) := by
  have htors_free : ∀ (n : ℤ) (x : L), n ≠ 0 → n • x = 0 → x = 0 := by
    intro n x hn hnx
    apply e.injective
    rw [map_zero]
    have he := congrArg e hnx
    rw [map_zsmul, map_zero] at he
    exact Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst he)).resolve_left hn)
      ((mul_eq_zero.mp (congrArg Prod.snd he)).resolve_left hn)
  let Z : AddSubgroup (ℤ × ℤ) := (leftCenter L).map e.toAddMonoidHom
  have hZ_ne_bot : Z ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hx⟩ := hnonlie
    have hmem : e ⁅x, x⁆ ∈ Z := AddSubgroup.mem_map_of_mem _
      (prop6_leibnizKernel_le_leftCenter (lie_self_mem_leibnizKernel x))
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact hx (e.injective (hmem.trans (map_zero e).symm))
  have hZ_ne_top : Z ≠ ⊤ := by
    intro htop
    obtain ⟨x, hx⟩ := hnonlie
    obtain ⟨y, hy, hyx⟩ := AddSubgroup.mem_map.mp (htop ▸ AddSubgroup.mem_top (e x) : e x ∈ Z)
    have hxy : y = x := e.injective hyx
    subst hxy
    exact hx (mem_leftCenter_iff.mp hy y)
  have hZ_pure : ∀ (n : ℤ) (v : ℤ × ℤ), n ≠ 0 → n • v ∈ Z → v ∈ Z := by
    intro n v hn hnv
    obtain ⟨u, hu, huv⟩ := AddSubgroup.mem_map.mp hnv
    simp only [AddEquiv.coe_toAddMonoidHom] at huv
    have heq : e (n • e.symm v) = e u := by rw [map_zsmul, e.apply_symm_apply, ← huv]
    have hsmul_mem : n • e.symm v ∈ leftCenter L := (e.injective heq).symm ▸ hu
    have hv_mem : e.symm v ∈ leftCenter L := by
      rw [mem_leftCenter_iff]
      intro y
      refine htors_free n ⁅e.symm v, y⁆ hn ?_
      rw [← LeftLeibnizRing.zsmul_lie]
      exact mem_leftCenter_iff.mp hsmul_mem y
    rw [← e.apply_symm_apply v]
    exact AddSubgroup.mem_map_of_mem _ hv_mem
  obtain ⟨Φ, hΦ⟩ := pure_proper_subgroup_int_prod hZ_ne_bot hZ_ne_top hZ_pure
  let e' : ℤ × ℤ ≃+ L := Φ.trans e.symm
  have hleft : leftCenter L = AddSubgroup.zmultiples (e' (1, 0)) := by
    ext x
    rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro hx
      obtain ⟨⟨m, n⟩, rfl⟩ := e'.surjective x
      have hmemZ : Φ (m, n) ∈ Z := by
        have heq : e (e' (m, n)) = Φ (m, n) := e.apply_symm_apply (Φ (m, n))
        rw [← heq]
        exact AddSubgroup.mem_map_of_mem _ hx
      have hn0 : n = 0 := (hΦ m n).mp hmemZ
      subst hn0
      exact ⟨m, by rw [← map_zsmul]; congr 1; ext <;> simp⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨u, hu, hu_eq⟩ := AddSubgroup.mem_map.mp ((hΦ m 0).mpr rfl)
      simp only [AddEquiv.coe_toAddMonoidHom] at hu_eq
      have hm_eq : m • e' (1, 0) = u := by
        apply e.injective
        have h1 : m • e' (1, 0) = e' (m, 0) := by rw [← map_zsmul]; congr 1; ext <;> simp
        rw [h1]
        exact (e.apply_symm_apply (Φ (m, 0))).trans hu_eq.symm
      exact hm_eq ▸ hu
  have hba_mem : ⁅e' (0, 1), e' (1, 0)⁆ ∈ AddSubgroup.zmultiples (e' (1, 0)) := by
    rw [← hleft]
    exact prop16_isIdeal_leftCenter.lie_mem_left (e' (0, 1))
      (hleft ▸ AddSubgroup.mem_zmultiples _)
  have hbb_mem : ⁅e' (0, 1), e' (0, 1)⁆ ∈ AddSubgroup.zmultiples (e' (1, 0)) := by
    rw [← hleft]
    exact prop6_leibnizKernel_le_leftCenter (lie_self_mem_leibnizKernel (e' (0, 1)))
  obtain ⟨α₀, hα₀⟩ := AddSubgroup.mem_zmultiples_iff.mp hba_mem
  obtain ⟨β₀, hβ₀⟩ := AddSubgroup.mem_zmultiples_iff.mp hbb_mem
  exact ⟨e', α₀, β₀, hleft, hα₀.symm, hβ₀.symm⟩

/-- For any non-Lie left Leibniz ring `L` with additive group isomorphic to `ℤ × ℤ`, the preimage
`T` in `L` of the periodic part `AddCommGroup.torsion (L ⧸ leibnizKernel L)` coincides with
`leftCenter L`. -/
theorem two_infCyclic_torsion_over_kernel_eq_leftCenter {L : Type u} [LeftLeibnizRing L]
    (e : L ≃+ ℤ × ℤ) (hnonlie : ∃ x : L, ⁅x, x⁆ ≠ 0) :
    (AddCommGroup.torsion (L ⧸ (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal)).comap
        (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal.mkQ.toLinearMap.toAddMonoidHom =
      leftCenter L := by
  let K := (prop5_isIdeal_leibnizKernel (L := L)).toLeibnizIdeal
  obtain ⟨e', _, _, hleft, _, _⟩ := leftCenter_basis_of_addEquiv_int_prod e hnonlie
  refine le_antisymm ?_ ?_
  · intro u hu
    rw [AddSubgroup.mem_comap, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hu
    obtain ⟨n, hn_pos, hnu⟩ := hu
    have hnu_mem : n • u ∈ leibnizKernel L := by
      have hmk : (Quotient.mk (n • u) : L ⧸ K) = 0 := by
        have hmap := map_nsmul K.mkQ.toLinearMap.toAddMonoidHom n u
        simp only [LinearMap.toAddMonoidHom_coe, LeibnizHom.coe_toLinearMap,
          LeibnizIdeal.mkQ_apply] at hmap hnu
        exact hmap.trans hnu
      have hmem := (QuotientAddGroup.eq_zero_iff (N := K.toAddSubgroup) (n • u)).mp hmk
      rwa [IsIdeal.toLeibnizIdeal_toAddSubgroup] at hmem
    have hnu_lc : n • u ∈ leftCenter L := prop6_leibnizKernel_le_leftCenter hnu_mem
    rw [mem_leftCenter_iff]
    intro x
    have hnx : n • ⁅u, x⁆ = 0 := by
      rw [← LeftLeibnizRing.nsmul_lie]
      exact mem_leftCenter_iff.mp hnu_lc x
    apply e.injective
    rw [map_zero]
    have he := congrArg e hnx
    rw [map_nsmul, map_zero] at he
    have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have h1 : (n : ℤ) * (e ⁅u, x⁆).1 = 0 := by simpa [nsmul_eq_mul] using congrArg Prod.fst he
    have h2 : (n : ℤ) * (e ⁅u, x⁆).2 = 0 := by simpa [nsmul_eq_mul] using congrArg Prod.snd he
    exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hn0) ((mul_eq_zero.mp h2).resolve_left hn0)
  · rw [hleft, AddSubgroup.zmultiples_le]
    obtain ⟨x₀, hx₀⟩ := hnonlie
    have hx₀_lc : ⁅x₀, x₀⁆ ∈ AddSubgroup.zmultiples (e' (1, 0)) :=
      hleft ▸ prop6_leibnizKernel_le_leftCenter (lie_self_mem_leibnizKernel x₀)
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx₀_lc
    have hm_ne : m ≠ 0 := by rintro rfl; exact hx₀ (by simpa using hm.symm)
    have hnat_mem : m.natAbs • e' (1, 0) ∈ leibnizKernel L := by
      have hxx_mem : m • e' (1, 0) ∈ leibnizKernel L := hm.symm ▸ lie_self_mem_leibnizKernel x₀
      rcases Int.natAbs_eq m with hm_eq | hm_eq
      · have hcast : m.natAbs • e' (1, 0) = m • e' (1, 0) := by
          rw [← natCast_zsmul, ← hm_eq]
        rw [hcast]; exact hxx_mem
      · have hcast : m.natAbs • e' (1, 0) = -(m • e' (1, 0)) := by
          have hnegm : (m.natAbs : ℤ) = -m := by omega
          rw [← natCast_zsmul, hnegm, neg_zsmul]
        rw [hcast]; exact AddSubgroup.neg_mem _ hxx_mem
    rw [AddSubgroup.mem_comap, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨m.natAbs, Int.natAbs_pos.mpr hm_ne, ?_⟩
    have hmk : (Quotient.mk (m.natAbs • e' (1, 0)) : L ⧸ K) = 0 := by
      apply (QuotientAddGroup.eq_zero_iff (N := K.toAddSubgroup) _).mpr
      rwa [IsIdeal.toLeibnizIdeal_toAddSubgroup]
    have hmap := (map_nsmul K.mkQ.toLinearMap.toAddMonoidHom m.natAbs (e' (1, 0))).symm
    simp only [LinearMap.toAddMonoidHom_coe, LeibnizHom.coe_toLinearMap,
      LeibnizIdeal.mkQ_apply] at hmap ⊢
    exact hmap.trans hmk

/-- **Section 5 classification**: Every non-Lie left Leibniz ring `L` whose additive group is
isomorphic to `ℤ × ℤ` is isomorphic as a Leibniz ring (`LeibnizEquiv ℤ`) to `L₇ α β` for some
integers `0 ≤ α` and `0 < β`. -/
theorem two_infCyclic_classification {L : Type u} [LeftLeibnizRing L] (e : L ≃+ ℤ × ℤ)
    (hnonlie : ∃ x : L, ⁅x, x⁆ ≠ 0) :
    ∃ α β : ℤ, 0 ≤ α ∧ 0 < β ∧ Nonempty (LeibnizEquiv ℤ L (L₇ α β)) := by
  obtain ⟨e', α₀, β₀, hleft, hba, hbb⟩ := leftCenter_basis_of_addEquiv_int_prod e hnonlie
  let a : L := e' (1, 0)
  let b : L := e' (0, 1)
  have ha_lc : a ∈ leftCenter L := hleft ▸ AddSubgroup.mem_zmultiples a
  have haa : ⁅a, a⁆ = 0 := mem_leftCenter_iff.mp ha_lc a
  have hab : ⁅a, b⁆ = 0 := mem_leftCenter_iff.mp ha_lc b
  have hba' : ⁅b, a⁆ = α₀ • a := hba
  have hbb' : ⁅b, b⁆ = β₀ • a := hbb
  let ψAdd : L₇ α₀ β₀ ≃+ L := (L₇.addEquiv : L₇ α₀ β₀ ≃+ ℤ × ℤ).trans e'
  have hψ_apply : ∀ x : L₇ α₀ β₀, ψAdd x = x.fst • a + x.snd • b := fun x ↦ by
    change e' (x.fst, x.snd) = x.fst • e' (1, 0) + x.snd • e' (0, 1)
    rw [← map_zsmul, ← map_zsmul, ← map_add]
    congr 1; ext <;> simp
  have hψ_lie : ∀ x y : L₇ α₀ β₀, ψAdd ⁅x, y⁆ = ⁅ψAdd x, ψAdd y⁆ := fun x y ↦ by
    rw [hψ_apply, hψ_apply, hψ_apply, L₇.fst_bracket, L₇.snd_bracket, zero_smul, add_zero]
    simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
      LeftLeibnizRing.zsmul_lie, LeftLeibnizRing.lie_zsmul, haa, hab, hba', hbb',
      smul_zero, zero_add]
    rw [smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1; ring
  let ψ : LeibnizEquiv ℤ (L₇ α₀ β₀) L :=
    { toLinearEquiv := ψAdd.toIntLinearEquiv, map_lie' := hψ_lie }
  have hnonlie₀ : ∃ x : L₇ α₀ β₀, ⁅x, x⁆ ≠ 0 := by
    obtain ⟨y, hy⟩ := hnonlie
    refine ⟨ψ.symm y, fun h0 ↦ hy ?_⟩
    have hmap := congrArg ψ h0
    rw [ψ.map_lie, ψ.apply_symm_apply, map_zero] at hmap
    exact hmap
  obtain ⟨α, β, hα, hβ, ⟨φ⟩⟩ := L₇.exists_normalized_equiv (L₇.not_lie_iff.mp hnonlie₀)
  exact ⟨α, β, hα, hβ, ⟨ψ.symm.trans φ⟩⟩

end TwoInfiniteCyclicClassification

end Papers.arxiv_2508_17319
