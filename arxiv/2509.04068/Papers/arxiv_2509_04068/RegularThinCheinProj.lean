module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Muzychuk, Christian Pech, Andrew
   Woldar, "Classification of thin Jordan schemes", arXiv:2509.04068,
   https://arxiv.org/abs/2509.04068, DOI: https://doi.org/10.5802/alco.489. Original paper
   copyright (c) 2026 Mikhail Muzychuk, Christian Pech, Andrew Woldar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.Loop.CheinLoop
public import PaperLib.Algebra.Loop.HalfHom
public import PaperLib.Algebra.Loop.RingAlternative
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Tactic.FinCases

/-!
# Section 3.2.2 (Helper): Chein Projections and Associative vs. Nonassociative Half-Isomorphisms

Projective `𝔽₂³`-coordinates `cheinProj` on a Chein loop `Loop.CheinLoop H hVH h₀`, commutator
and center characterizations in terms of `cheinProj`, closed `ZMod 2` triple helpers
(`zmod2_three_add_self`, `zmod2_three_add_eq_zero_iff`, `zmod2_three_add_eq_left_iff`,
`zmod2_three_add_eq_right_iff`, `zmod2_three_add_cancel_left`, `zmod2_three_add_cancel_right`),
and proof that no associative group can be half-isomorphic to a Chein loop
(`halfMulEquiv_group_not_cheinLoop`).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2509_04068

section CheinProjHelpers

lemma zmod2_three_add_self : ∀ a : ZMod 2 × ZMod 2 × ZMod 2, a + a = 0 := by decide

lemma zmod2_three_add_eq_zero_iff :
    ∀ a b : ZMod 2 × ZMod 2 × ZMod 2, a + b = 0 ↔ a = b := by decide

lemma zmod2_three_add_eq_left_iff :
    ∀ a b : ZMod 2 × ZMod 2 × ZMod 2, a + b = a ↔ b = 0 := by decide

lemma zmod2_three_add_eq_right_iff :
    ∀ a b : ZMod 2 × ZMod 2 × ZMod 2, a + b = b ↔ a = 0 := by decide

lemma zmod2_three_add_cancel_left :
    ∀ a b : ZMod 2 × ZMod 2 × ZMod 2, a + (a + b) = b := by decide

lemma zmod2_three_add_cancel_right :
    ∀ a b : ZMod 2 × ZMod 2 × ZMod 2, (a + b) + b = a := by decide

/-- Every element of a Chein loop `CheinLoop H hVH h₀` ($h_0 \in Z(H)$) lies in the center iff it
commutes with every element. -/
lemma cheinLoop_mem_center_iff_forall_comm {H : Type*} [Group H]
    {hVH : Loop.IsKleinFourCentralQuotient H} {h₀ : H} (hh₀ : h₀ ∈ Subgroup.center H)
    (x : Loop.CheinLoop H hVH h₀) :
    x ∈ Loop.center (Loop.CheinLoop H hVH h₀) ↔
      ∀ y : Loop.CheinLoop H hVH h₀, x * y = y * x := by
  refine ⟨fun hx y ↦ hx.2 y, fun hcomm ↦ (Loop.CheinLoop.mem_center_iff hh₀ x).mpr ?_⟩
  obtain ⟨x₁, x₂, hx₁₂⟩ := Loop.exists_commutatorElement_eq_centralCommutator hVH
  have hx₁_nc : x₁ ∉ Subgroup.center H := fun hz ↦
    Loop.centralCommutator_ne_one hVH
      (hx₁₂.symm.trans (commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp hz x₂).symm))
  rcases x with ⟨g, (_ | _)⟩
  · refine ⟨rfl, Subgroup.mem_center_iff.mpr fun z ↦ ?_⟩
    dsimp only
    by_contra hne
    have hg_nc : g ∉ Subgroup.center H := fun hg ↦ hne (Subgroup.mem_center_iff.mp hg z)
    have h1 := congrArg Loop.CheinLoop.fst (hcomm ⟨1, true⟩)
    simp only [Loop.CheinLoop.mul_false_true, Loop.CheinLoop.mul_true_false, one_mul,
      Loop.centralFlip_of_not_mem_center hVH hg_nc] at h1
    have h1' : g * 1 = g * Loop.centralCommutator hVH := by rwa [mul_one]
    exact Loop.centralCommutator_ne_one hVH (mul_left_cancel h1').symm
  · exfalso
    have h1 := congrArg Loop.CheinLoop.fst (hcomm ⟨x₁, false⟩)
    simp only [Loop.CheinLoop.mul_true_false, Loop.CheinLoop.mul_false_true,
      Loop.centralFlip_of_not_mem_center hVH hx₁_nc] at h1
    have h1' : g * x₁ * Loop.centralCommutator hVH = g * x₁ * 1 := by
      simpa [mul_assoc, Subgroup.mem_center_iff.mp
        (Loop.centralCommutator_mem_center hVH) g] using h1
    exact Loop.centralCommutator_ne_one hVH (mul_left_cancel h1')

/-- Projective `𝔽₂³` coordinates `L / Z(L) ≃ (ZMod 2)³` of an element of `CheinLoop H hVH h₀`. -/
noncomputable def cheinProj {H : Type*} [Group H]
    (hVH : Loop.IsKleinFourCentralQuotient H) {h₀ : H}
    (qH : H ⧸ Subgroup.center H ≃* Multiplicative (ZMod 2 × ZMod 2))
    (x : Loop.CheinLoop H hVH h₀) : ZMod 2 × ZMod 2 × ZMod 2 :=
  let p := Multiplicative.toAdd (qH (x.fst : H ⧸ Subgroup.center H))
  (p.1, p.2, if x.snd then (1 : ZMod 2) else 0)

@[simp] lemma cheinProj_snd_apply {H : Type*} [Group H]
    (hVH : Loop.IsKleinFourCentralQuotient H) {h₀ : H}
    (qH : H ⧸ Subgroup.center H ≃* Multiplicative (ZMod 2 × ZMod 2))
    (x : Loop.CheinLoop H hVH h₀) :
    (cheinProj hVH qH x).2.2 = if x.snd then (1 : ZMod 2) else 0 := by
  rcases x with ⟨a, (_ | _)⟩ <;> simp [cheinProj]

lemma cheinProj_mul {H : Type*} [Group H] {hVH : Loop.IsKleinFourCentralQuotient H}
    {h₀ : H} (hh₀ : h₀ ∈ Subgroup.center H)
    (qH : H ⧸ Subgroup.center H ≃* Multiplicative (ZMod 2 × ZMod 2))
    (x y : Loop.CheinLoop H hVH h₀) :
    cheinProj hVH qH (x * y) = cheinProj hVH qH x + cheinProj hVH qH y := by
  have hq_cf : ∀ a : H, qH ((Loop.centralFlip hVH a : H) : H ⧸ Subgroup.center H) =
      qH (a : H ⧸ Subgroup.center H) := fun a ↦ by
    by_cases ha : a ∈ Subgroup.center H
    · rw [Loop.centralFlip_of_mem_center hVH ha]
    · rw [Loop.centralFlip_of_not_mem_center hVH ha, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff _).mpr (Loop.centralCommutator_mem_center hVH), mul_one]
  have hq_h₀ : qH (h₀ : H ⧸ Subgroup.center H) = 1 := by
    rw [(QuotientGroup.eq_one_iff _).mpr hh₀, map_one]
  have hz2 : ∀ a b : ZMod 2, a + b = b + a := add_comm
  rcases x with ⟨a, (_ | _)⟩ <;> rcases y with ⟨b, (_ | _)⟩ <;>
    simp only [cheinProj, Loop.CheinLoop.mul_false_false, Loop.CheinLoop.mul_false_true,
      Loop.CheinLoop.mul_true_false, Loop.CheinLoop.mul_true_true, Bool.false_eq_true, ↓reduceIte,
      QuotientGroup.mk_mul, map_mul, toAdd_mul, Prod.mk_add_mk, hq_cf, hq_h₀, one_mul]
  · simp
  · ext <;> simp [hz2]
  · ext <;> simp
  · ext <;> simp [hz2, (by decide : (0 : ZMod 2) = 1 + 1)]

lemma cheinProj_one {H : Type*} [Group H] {hVH : Loop.IsKleinFourCentralQuotient H}
    {h₀ : H} (qH : H ⧸ Subgroup.center H ≃* Multiplicative (ZMod 2 × ZMod 2)) :
    cheinProj hVH qH (1 : Loop.CheinLoop H hVH h₀) = 0 := by
  change cheinProj hVH qH ⟨1, false⟩ = 0
  simp only [cheinProj, QuotientGroup.mk_one, map_one, toAdd_one, Bool.false_eq_true, ↓reduceIte]
  rfl

lemma cheinProj_eq_zero_iff {H : Type*} [Group H]
    {hVH : Loop.IsKleinFourCentralQuotient H} {h₀ : H} (hh₀ : h₀ ∈ Subgroup.center H)
    (qH : H ⧸ Subgroup.center H ≃* Multiplicative (ZMod 2 × ZMod 2))
    (x : Loop.CheinLoop H hVH h₀) :
    cheinProj hVH qH x = 0 ↔ x ∈ Loop.center (Loop.CheinLoop H hVH h₀) := by
  rw [Loop.CheinLoop.mem_center_iff hh₀]
  rcases x with ⟨a, (_ | _)⟩
  · simp only [cheinProj, Bool.false_eq_true, ↓reduceIte, Prod.ext_iff, Prod.fst_zero,
      Prod.snd_zero, and_true, true_and]
    rw [← QuotientGroup.eq_one_iff, ← qH.injective.eq_iff, map_one]
    constructor
    · rintro ⟨h1, h2⟩
      exact congrArg Multiplicative.ofAdd (Prod.ext h1 h2)
    · intro h
      have hp := congrArg Multiplicative.toAdd h
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · simp only [cheinProj, ↓reduceIte, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      one_ne_zero, and_false, Bool.true_eq_false, false_and]

lemma cheinProj_surjective {H : Type*} [Group H]
    {hVH : Loop.IsKleinFourCentralQuotient H} {h₀ : H}
    (qH : H ⧸ Subgroup.center H ≃* Multiplicative (ZMod 2 × ZMod 2)) :
    Function.Surjective (cheinProj hVH qH (h₀ := h₀)) := by
  rintro ⟨c₁, c₂, c₃⟩
  let q := qH.symm (Multiplicative.ofAdd (c₁, c₂))
  have h01 : c₃ = 0 ∨ c₃ = 1 := by revert c₃; decide
  rcases h01 with rfl | rfl
  · refine ⟨⟨Quotient.out q, false⟩, ?_⟩
    simp only [cheinProj, Quotient.out_eq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [q]
    simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd]
  · refine ⟨⟨Quotient.out q, true⟩, ?_⟩
    simp only [cheinProj, Quotient.out_eq, ↓reduceIte]
    dsimp only [q]
    simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd]

lemma chein_comm_iff_proj {H : Type*} [Group H]
    {hVH : Loop.IsKleinFourCentralQuotient H} {h₀ : H} (_hh₀ : h₀ ∈ Subgroup.center H)
    (qH : H ⧸ Subgroup.center H ≃* Multiplicative (ZMod 2 × ZMod 2))
    (x y : Loop.CheinLoop H hVH h₀) :
    x * y = y * x ↔
      cheinProj hVH qH x = 0 ∨ cheinProj hVH qH y = 0 ∨
        cheinProj hVH qH x = cheinProj hVH qH y := by
  have hq_zero : ∀ a : H,
      Multiplicative.toAdd (qH (a : H ⧸ Subgroup.center H)) = (0, 0) ↔
        a ∈ Subgroup.center H := fun a ↦ by
    rw [← QuotientGroup.eq_one_iff, ← qH.injective.eq_iff, map_one]
    exact ⟨fun h ↦ congrArg Multiplicative.ofAdd h, fun h ↦ congrArg Multiplicative.toAdd h⟩
  have hq_eq : ∀ a b : H,
      Multiplicative.toAdd (qH (a : H ⧸ Subgroup.center H)) =
        Multiplicative.toAdd (qH (b : H ⧸ Subgroup.center H)) ↔
        (a : H ⧸ Subgroup.center H) = (b : H ⧸ Subgroup.center H) := fun a b ↦ by
    rw [← qH.injective.eq_iff]
    exact ⟨fun h ↦ congrArg Multiplicative.ofAdd h, fun h ↦ congrArg Multiplicative.toAdd h⟩
  have hcomm_H : ∀ a b : H, a * b = b * a ↔
      Multiplicative.toAdd (qH (a : H ⧸ Subgroup.center H)) = (0, 0) ∨
      Multiplicative.toAdd (qH (b : H ⧸ Subgroup.center H)) = (0, 0) ∨
      Multiplicative.toAdd (qH (a : H ⧸ Subgroup.center H)) =
        Multiplicative.toAdd (qH (b : H ⧸ Subgroup.center H)) := fun a b ↦ by
    rw [← commutatorElement_eq_one_iff_mul_comm, Loop.commutatorElement_eq_one_iff hVH,
      hq_zero, hq_zero, hq_eq]
  rcases x with ⟨a, (_ | _)⟩ <;> rcases y with ⟨b, (_ | _)⟩
  · simp only [cheinProj, Loop.CheinLoop.mul_false_false, Loop.CheinLoop.ext_iff, and_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [hcomm_H a b]
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, and_true]
  · simp only [Loop.CheinLoop.mul_false_true, Loop.CheinLoop.mul_true_false,
      Loop.CheinLoop.ext_iff, and_true, cheinProj, Bool.false_eq_true, ↓reduceIte,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, zero_ne_one, one_ne_zero,
      and_false, or_false]
    constructor
    · intro h
      have hcf : Loop.centralFlip hVH a = a := by
        by_contra hne
        have hanc : a ∉ Subgroup.center H := fun ha ↦
          hne (Loop.centralFlip_of_mem_center hVH ha)
        rw [Loop.centralFlip_of_not_mem_center hVH hanc] at h
        have h' : b * a * 1 = b * a * Loop.centralCommutator hVH := by
          simpa [mul_assoc, Subgroup.mem_center_iff.mp
            (Loop.centralCommutator_mem_center hVH) b] using h
        exact Loop.centralCommutator_ne_one hVH (mul_left_cancel h').symm
      have ha : a ∈ Subgroup.center H := by
        by_contra hanc
        rw [Loop.centralFlip_of_not_mem_center hVH hanc] at hcf
        exact Loop.centralCommutator_ne_one hVH
          (mul_left_cancel (hcf.trans (mul_one a).symm))
      have hp := (hq_zero a).mpr ha
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    · rintro ⟨h1, h2⟩
      have ha : a ∈ Subgroup.center H := (hq_zero a).mp (Prod.ext h1 h2)
      rw [Loop.centralFlip_of_mem_center hVH ha, Subgroup.mem_center_iff.mp ha b]
  · simp only [Loop.CheinLoop.mul_true_false, Loop.CheinLoop.mul_false_true,
      Loop.CheinLoop.ext_iff, and_true, cheinProj, Bool.false_eq_true, ↓reduceIte,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, one_ne_zero,
      and_false, false_or, or_false]
    constructor
    · intro h
      have hcf : Loop.centralFlip hVH b = b := by
        by_contra hne
        have hbnc : b ∉ Subgroup.center H := fun hb ↦
          hne (Loop.centralFlip_of_mem_center hVH hb)
        rw [Loop.centralFlip_of_not_mem_center hVH hbnc] at h
        have h' : a * b * Loop.centralCommutator hVH = a * b * 1 := by
          simpa [mul_assoc] using h
        exact Loop.centralCommutator_ne_one hVH (mul_left_cancel h')
      have hb : b ∈ Subgroup.center H := by
        by_contra hbnc
        rw [Loop.centralFlip_of_not_mem_center hVH hbnc] at hcf
        exact Loop.centralCommutator_ne_one hVH
          (mul_left_cancel (hcf.trans (mul_one b).symm))
      have hp := (hq_zero b).mpr hb
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    · rintro ⟨h1, h2⟩
      have hb : b ∈ Subgroup.center H := (hq_zero b).mp (Prod.ext h1 h2)
      rw [Loop.centralFlip_of_mem_center hVH hb, Subgroup.mem_center_iff.mp hb a]
  · simp only [Loop.CheinLoop.mul_true_true, Loop.CheinLoop.ext_iff, and_true, cheinProj,
      ↓reduceIte, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, one_ne_zero,
      and_false, false_or]
    rw [mul_assoc, mul_assoc, mul_left_cancel_iff]
    by_cases ha : a ∈ Subgroup.center H <;> by_cases hb : b ∈ Subgroup.center H
    · rw [Loop.centralFlip_of_mem_center hVH ha, Loop.centralFlip_of_mem_center hVH hb,
        Subgroup.mem_center_iff.mp ha b]
      have hpa := (hq_zero a).mpr ha
      have hpb := (hq_zero b).mpr hb
      exact iff_of_true rfl (by simp [hpa, hpb])
    · rw [Loop.centralFlip_of_mem_center hVH ha, Loop.centralFlip_of_not_mem_center hVH hb,
        mul_assoc b _ a, ← Subgroup.mem_center_iff.mp (Loop.centralCommutator_mem_center hVH) a,
        ← mul_assoc b a _, Subgroup.mem_center_iff.mp ha b]
      have hpa := (hq_zero a).mpr ha
      have hpb : Multiplicative.toAdd (qH (b : H ⧸ Subgroup.center H)) ≠ (0, 0) :=
        fun h ↦ hb ((hq_zero b).mp h)
      refine ⟨fun h ↦ absurd (mul_left_cancel (h.trans (mul_one (a * b)).symm))
        (Loop.centralCommutator_ne_one hVH), fun ⟨h1, h2⟩ ↦ False.elim <| hpb (Prod.ext
          (h1.symm.trans (congrArg Prod.fst hpa)) (h2.symm.trans (congrArg Prod.snd hpa)))⟩
    · rw [Loop.centralFlip_of_not_mem_center hVH ha, Loop.centralFlip_of_mem_center hVH hb,
        mul_assoc a _ b, ← Subgroup.mem_center_iff.mp (Loop.centralCommutator_mem_center hVH) b,
        ← mul_assoc a b _, Subgroup.mem_center_iff.mp hb a]
      have hpb := (hq_zero b).mpr hb
      have hpa : Multiplicative.toAdd (qH (a : H ⧸ Subgroup.center H)) ≠ (0, 0) :=
        fun h ↦ ha ((hq_zero a).mp h)
      refine ⟨fun h ↦ absurd (mul_left_cancel (h.symm.trans (mul_one (b * a)).symm))
        (Loop.centralCommutator_ne_one hVH), fun ⟨h1, h2⟩ ↦ False.elim <| hpa (Prod.ext
          (h1.trans (congrArg Prod.fst hpb)) (h2.trans (congrArg Prod.snd hpb)))⟩
    · rw [Loop.centralFlip_of_not_mem_center hVH ha, Loop.centralFlip_of_not_mem_center hVH hb]
      have hs := Loop.centralCommutator_mem_center hVH
      have hswap : b * Loop.centralCommutator hVH * a = Loop.centralCommutator hVH * (b * a) := by
        rw [Subgroup.mem_center_iff.mp hs b, mul_assoc]
      have hswap2 : a * Loop.centralCommutator hVH * b = Loop.centralCommutator hVH * (a * b) := by
        rw [Subgroup.mem_center_iff.mp hs a, mul_assoc]
      rw [hswap, hswap2, mul_left_cancel_iff]
      have heq := hcomm_H b a
      simp only [hq_zero, ha, hb, false_or] at heq
      rw [heq, Prod.ext_iff, eq_comm (a := (Multiplicative.toAdd (qH a)).1),
        eq_comm (a := (Multiplicative.toAdd (qH a)).2)]

lemma chein_comm_or_centralCommutator {H : Type*} [Group H]
    {hVH : Loop.IsKleinFourCentralQuotient H} {h₀ : H} (_hh₀ : h₀ ∈ Subgroup.center H)
    (u v : Loop.CheinLoop H hVH h₀) :
    u * v = v * u ∨ u * v = ⟨Loop.centralCommutator hVH, false⟩ * (v * u) := by
  have hs := Loop.centralCommutator_mem_center hVH
  have hcs : ∀ x : H, x * Loop.centralCommutator hVH = Loop.centralCommutator hVH * x :=
    Subgroup.mem_center_iff.mp hs
  have hcf : ∀ a : H, Loop.centralFlip hVH a = a ∨
      Loop.centralFlip hVH a = a * Loop.centralCommutator hVH := fun a ↦ by
    by_cases ha : a ∈ Subgroup.center H
    · exact Or.inl (Loop.centralFlip_of_mem_center hVH ha)
    · exact Or.inr (Loop.centralFlip_of_not_mem_center hVH ha)
  have hmul_s : ∀ z : Loop.CheinLoop H hVH h₀,
      (⟨Loop.centralCommutator hVH, false⟩ : Loop.CheinLoop H hVH h₀) * z =
        ⟨Loop.centralCommutator hVH * z.fst, z.snd⟩ := by
    rintro ⟨c, (_ | _)⟩ <;> simp [hcs]
  have hcom_H : ∀ a b : H, a * b = b * a ∨ a * b = Loop.centralCommutator hVH * (b * a) := by
    intro a b
    rcases Loop.commutatorElement_mem_pair hVH a b with h1 | hs_eq
    · exact Or.inl (commutatorElement_eq_one_iff_mul_comm.mp h1)
    · right
      rw [← hs_eq, commutatorElement_def]
      simp [mul_assoc]
  rcases u with ⟨a, (_ | _)⟩ <;> rcases v with ⟨b, (_ | _)⟩
  · rcases hcom_H a b with h | h
    · left; exact Loop.CheinLoop.ext h rfl
    · right; rw [hmul_s]; exact Loop.CheinLoop.ext h rfl
  · rcases hcf a with ha | ha
    · left
      simp only [Loop.CheinLoop.mul_false_true, Loop.CheinLoop.mul_true_false, ha]
    · right
      rw [hmul_s]
      simp only [Loop.CheinLoop.mul_false_true, Loop.CheinLoop.mul_true_false,
        Loop.CheinLoop.ext_iff, ha, and_true]
      rw [← hcs (b * (a * Loop.centralCommutator hVH)), mul_assoc b, mul_assoc a,
        Loop.centralCommutator_mul_self hVH, mul_one]
  · rcases hcf b with hb | hb
    · left
      simp only [Loop.CheinLoop.mul_true_false, Loop.CheinLoop.mul_false_true, hb]
    · right
      rw [hmul_s]
      simp only [Loop.CheinLoop.mul_true_false, Loop.CheinLoop.mul_false_true,
        Loop.CheinLoop.ext_iff, hb, and_true]
      rw [← mul_assoc, hcs (a * b)]
  · rcases hcf a with ha | ha <;> rcases hcf b with hb | hb
    · left
      simp only [Loop.CheinLoop.mul_true_true, Loop.CheinLoop.ext_iff, ha, hb, mul_assoc,
        and_true]
      have hq : a * b = b * a := by
        by_contra hne
        have hanc : a ∉ Subgroup.center H := fun h ↦ hne (Subgroup.mem_center_iff.mp h b).symm
        rw [Loop.centralFlip_of_not_mem_center hVH hanc] at ha
        exact Loop.centralCommutator_ne_one hVH (mul_left_cancel (ha.trans (mul_one a).symm))
      rw [hq]
    · right
      rw [hmul_s]
      simp only [Loop.CheinLoop.mul_true_true, Loop.CheinLoop.ext_iff, ha, hb, mul_assoc,
        and_true]
      have hba : b * a = a * b := by
        by_contra hne
        have hanc : a ∉ Subgroup.center H := fun h ↦ hne (Subgroup.mem_center_iff.mp h b)
        rw [Loop.centralFlip_of_not_mem_center hVH hanc] at ha
        exact Loop.centralCommutator_ne_one hVH (mul_left_cancel (ha.trans (mul_one a).symm))
      rw [← hcs a, ← mul_assoc b a _, hba, hcs (a * b), ← mul_assoc h₀, hcs h₀, mul_assoc]
    · right
      rw [hmul_s]
      simp only [Loop.CheinLoop.mul_true_true, Loop.CheinLoop.ext_iff, ha, hb, mul_assoc,
        and_true]
      have hba : a * b = b * a := by
        by_contra hne
        have hbnc : b ∉ Subgroup.center H := fun h ↦ hne (Subgroup.mem_center_iff.mp h a)
        rw [Loop.centralFlip_of_not_mem_center hVH hbnc] at hb
        exact Loop.centralCommutator_ne_one hVH (mul_left_cancel (hb.trans (mul_one b).symm))
      rw [← hcs b, ← mul_assoc a b _, hba, hcs (b * a),
        ← mul_assoc h₀ (Loop.centralCommutator hVH), hcs h₀,
        mul_assoc (Loop.centralCommutator hVH) h₀,
        ← mul_assoc (Loop.centralCommutator hVH) (Loop.centralCommutator hVH),
        Loop.centralCommutator_mul_self hVH, one_mul]
    · rcases hcom_H b a with h | h
      · left
        simp only [Loop.CheinLoop.mul_true_true, Loop.CheinLoop.ext_iff, ha, hb, mul_assoc,
          and_true]
        rw [← hcs a, ← mul_assoc b a, h, mul_assoc a b, hcs b]
      · right
        rw [hmul_s]
        simp only [Loop.CheinLoop.mul_true_true, Loop.CheinLoop.ext_iff, ha, hb, mul_assoc,
          and_true]
        rw [← hcs a, ← mul_assoc b a, h, ← hcs (a * b), mul_assoc (a * b),
          Loop.centralCommutator_mul_self hVH, mul_one]
        rw [← hcs b, ← mul_assoc a b, hcs (a * b), ← mul_assoc h₀ (Loop.centralCommutator hVH),
          hcs h₀, mul_assoc (Loop.centralCommutator hVH) h₀,
          ← mul_assoc (Loop.centralCommutator hVH) (Loop.centralCommutator hVH),
          Loop.centralCommutator_mul_self hVH, one_mul]

private lemma zmod2_symm_bilin_diag_zero : ∀ a b c : ZMod 2,
    (a * 0 + b * c + c * b = 0) ∧ (a * c + b * 0 + c * a = 0) ∧
      (a * b + b * a + c * 0 = 0) := by decide

private lemma halfMulEquiv_group_not_cheinLoop_aux {G : Type*} [Group G]
    {H : Type*} [Group H] {hVH : Loop.IsKleinFourCentralQuotient H} {h₀ : H}
    (hh₀ : h₀ ∈ Subgroup.center H)
    (e : HalfMulEquiv G (Loop.CheinLoop H hVH h₀)) : False := by
  classical
  let C := Loop.CheinLoop H hVH h₀
  let qH := Classical.choice ((Loop.isKleinFourCentralQuotient_def H).mp hVH)
  have hM_G : Loop.IsMoufang G := (Loop.Group.isRALoop G).isMoufang
  have hM_C : Loop.IsMoufang C := (Loop.CheinLoop.isRALoop hh₀).isMoufang
  let φ : G →* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (cheinProj hVH qH (e x))
      map_one' := by
        rw [e.map_one, cheinProj_one]
        rfl
      map_mul' := fun x y ↦ by
        rcases e.isHalfHom x y with h | h
        · rw [h, cheinProj_mul hh₀]
          rfl
        · rw [h, cheinProj_mul hh₀, add_comm]
          rfl }
  have hker : φ.ker = Subgroup.center G := by
    ext x
    simp only [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    change Multiplicative.ofAdd (cheinProj hVH qH (e x)) = 1 ↔ ∀ g : G, g * x = x * g
    have h0 : Multiplicative.ofAdd (cheinProj hVH qH (e x)) = 1 ↔
        cheinProj hVH qH (e x) = 0 :=
      ⟨fun h ↦ congrArg Multiplicative.toAdd h, fun h ↦ congrArg Multiplicative.ofAdd h⟩
    rw [h0, cheinProj_eq_zero_iff hh₀ qH, cheinLoop_mem_center_iff_forall_comm hh₀]
    refine ⟨fun hc g ↦ ((e.comm_iff_of_isMoufang hM_G hM_C x g).mp (hc (e g))).symm,
      fun hc y ↦ ?_⟩
    obtain ⟨g, rfl⟩ := e.surjective y
    exact (e.comm_iff_of_isMoufang hM_G hM_C x g).mpr (hc g).symm
  let sC : C := ⟨Loop.centralCommutator hVH, false⟩
  have hsC_cen : sC ∈ Loop.center C :=
    (Loop.CheinLoop.mem_center_iff hh₀ sC).mpr ⟨rfl, Loop.centralCommutator_mem_center hVH⟩
  have hsC_ne : sC ≠ 1 := fun h ↦
    Loop.centralCommutator_ne_one hVH (congrArg Loop.CheinLoop.fst h)
  have hsC_sq : sC * sC = 1 := Loop.CheinLoop.ext (Loop.centralCommutator_mul_self hVH) rfl
  let z₀ : G := e.toEquiv.symm sC
  have hz₀_cen : z₀ ∈ Subgroup.center G := by
    rw [← hker, MonoidHom.mem_ker]
    change Multiplicative.ofAdd (cheinProj hVH qH (e (e.toEquiv.symm sC))) = 1
    rw [e.apply_toEquiv_symm_apply, (cheinProj_eq_zero_iff hh₀ qH sC).mpr hsC_cen]
    rfl
  have hz₀_sq : z₀ * z₀ = 1 := EquivLike.injective e <| by
    rw [e.map_sq, e.apply_toEquiv_symm_apply, hsC_sq, e.map_one]
  have hz₀_ne : z₀ ≠ 1 := fun h ↦ hsC_ne <| by
    rw [← e.apply_toEquiv_symm_apply sC]
    change e z₀ = 1
    rw [h, e.map_one]
  have hcomm_z₀ : ∀ x y : G, ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = z₀ := fun x y ↦ by
    by_cases hc : x * y = y * x
    · exact Or.inl (commutatorElement_eq_one_iff_mul_comm.mpr hc)
    · right
      have hne_e : e x * e y ≠ e y * e x := fun h ↦
        hc ((e.comm_iff_of_isMoufang hM_G hM_C x y).mp h)
      have hsc : e x * e y = sC * (e y * e x) :=
        (chein_comm_or_centralCommutator hh₀ (e x) (e y)).resolve_left hne_e
      have hsc' : e y * e x = sC * (e x * e y) := by
        rw [hsc]
        have heq := (Loop.mem_nucleus_iff.mp hsC_cen.1).1 sC (e y * e x)
        rw [← heq, hsC_sq, one_mul]
      have hex : e (x * y) = sC * e (y * x) := by
        rcases e.isHalfHom x y with hxy | hxy <;> rcases e.isHalfHom y x with hyx | hyx
        · exact hxy.trans (hsc.trans (congrArg (sC * ·) hyx.symm))
        · exact absurd (EquivLike.injective e (hxy.trans hyx.symm)) hc
        · exact absurd (EquivLike.injective e (hxy.trans hyx.symm)) hc
        · exact hxy.trans (hsc'.trans (congrArg (sC * ·) hyx.symm))
      have hez : e (z₀ * (y * x)) = e z₀ * e (y * x) :=
        e.isHalfHom.map_mul_of_comm
          ((e.comm_iff_of_isMoufang hM_G hM_C z₀ (y * x)).mpr
            (Subgroup.mem_center_iff.mp hz₀_cen (y * x)).symm)
      rw [e.apply_toEquiv_symm_apply] at hez
      have hxy_eq : x * y = z₀ * (y * x) := EquivLike.injective e (hex.trans hez.symm)
      rw [commutatorElement_def, hxy_eq]
      group
  have hcomm_cen : ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G := fun x y ↦ by
    rcases hcomm_z₀ x y with h | h <;> rw [h]
    · exact Subgroup.one_mem _
    · exact hz₀_cen
  have hcomm_mul_l : ∀ a b c : G, ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := fun a b c ↦ by
    rw [commutatorElement_mul_left_eq_conj_mul,
      Subgroup.mem_center_iff.mp (hcomm_cen b c) a, mul_inv_cancel_right,
      Subgroup.mem_center_iff.mp (hcomm_cen a c) ⁅b, c⁆]
  have hcomm_mul_r : ∀ a b c : G, ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := fun a b c ↦ by
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅a, b⁆ b ⁅a, c⁆,
      Subgroup.mem_center_iff.mp (hcomm_cen a c) b]
    group
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨y, hy⟩ := cheinProj_surjective qH (Multiplicative.toAdd z)
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, congrArg Multiplicative.ofAdd hy⟩
  obtain ⟨x₁, hx₁⟩ := hsurj (Multiplicative.ofAdd (1, 0, 0))
  obtain ⟨x₂, hx₂⟩ := hsurj (Multiplicative.ofAdd (0, 1, 0))
  obtain ⟨x₃, hx₃⟩ := hsurj (Multiplicative.ofAdd (0, 0, 1))
  let ω : G → G → ZMod 2 := fun a b ↦ if ⁅a, b⁆ = 1 then 0 else 1
  have hω_zero : ∀ a b : G, ω a b = 0 ↔ a * b = b * a := fun a b ↦ by
    dsimp only [ω]
    rw [← commutatorElement_eq_one_iff_mul_comm]
    split_ifs with h <;> simp [h]
  have hz2_one_add : (1 : ZMod 2) + 1 = 0 := by decide
  have hω_mul_l : ∀ a b c : G, ω (a * b) c = ω a c + ω b c := fun a b c ↦ by
    dsimp only [ω]
    rw [hcomm_mul_l a b c]
    rcases hcomm_z₀ a c with ha | ha <;> rcases hcomm_z₀ b c with hb | hb <;>
      rw [ha, hb]
    · simp
    · simp [hz₀_ne]
    · simp [hz₀_ne]
    · simp [hz₀_sq, hz₀_ne, hz2_one_add]
  have hω_mul_r : ∀ a b c : G, ω a (b * c) = ω a b + ω a c := fun a b c ↦ by
    dsimp only [ω]
    rw [hcomm_mul_r a b c]
    rcases hcomm_z₀ a b with ha | ha <;> rcases hcomm_z₀ a c with hb | hb <;>
      rw [ha, hb]
    · simp
    · simp [hz₀_ne]
    · simp [hz₀_ne]
    · simp [hz₀_sq, hz₀_ne, hz2_one_add]
  have hω_symm : ∀ a b : G, ω a b = ω b a := fun a b ↦ by
    dsimp only [ω]
    by_cases h : ⁅a, b⁆ = 1
    · have h' : ⁅b, a⁆ = 1 := by rw [← commutatorElement_inv a b, h, inv_one]
      simp [h, h']
    · have h' : ⁅b, a⁆ ≠ 1 := fun hb ↦ h <| by
        rw [← inv_inv ⁅a, b⁆, commutatorElement_inv a b, hb, inv_one]
      simp [h, h']
  have hω_self : ∀ a : G, ω a a = 0 := fun a ↦ by simp [ω, commutatorElement_self]
  let c23 := ω x₂ x₃
  let c13 := ω x₁ x₃
  let c12 := ω x₁ x₂
  let v : G := if c23 = 0 ∧ c13 = 0 ∧ c12 = 0 then x₁
    else (if c23 = 1 then x₁ else 1) * (if c13 = 1 then x₂ else 1) *
      (if c12 = 1 then x₃ else 1)
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by revert z; decide
  have hv_all : ω v x₁ = 0 ∧ ω v x₂ = 0 ∧ ω v x₃ = 0 := by
    by_cases h0 : c23 = 0 ∧ c13 = 0 ∧ c12 = 0
    · simp only [v, h0, and_self, ↓reduceIte]
      exact ⟨hω_self x₁, h0.2.2, h0.2.1⟩
    · simp only [v, h0, ↓reduceIte, hω_mul_l]
      have hf : ∀ (z : ZMod 2) (x y : G),
          ω (if z = 1 then x else 1) y = z * ω x y := fun z x y ↦ by
        rcases h01 z with rfl | rfl <;> simp [ω]
      rw [hf c23 x₁ x₁, hf c13 x₂ x₁, hf c12 x₃ x₁,
        hf c23 x₁ x₂, hf c13 x₂ x₂, hf c12 x₃ x₂,
        hf c23 x₁ x₃, hf c13 x₂ x₃, hf c12 x₃ x₃,
        hω_self x₁, hω_self x₂, hω_self x₃,
        hω_symm x₂ x₁, hω_symm x₃ x₁, hω_symm x₃ x₂]
      exact zmod2_symm_bilin_diag_zero c23 c13 c12
  have hv_cen : v ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    rcases htg : Multiplicative.toAdd (φ g) with ⟨t₁, t₂, t₃⟩
    have hpow : ∀ x : G, ∀ t : ZMod 2, φ (if t = 1 then x else 1) =
        Multiplicative.ofAdd (t • Multiplicative.toAdd (φ x)) := fun x t ↦ by
      rcases h01 t with rfl | rfl <;> simp
    let g' := (if t₁ = 1 then x₁ else 1) * (if t₂ = 1 then x₂ else 1) *
      (if t₃ = 1 then x₃ else 1)
    have hφg' : φ g' = φ g := by
      dsimp only [g']
      rw [map_mul, map_mul, hpow x₁ t₁, hpow x₂ t₂, hpow x₃ t₃, hx₁, hx₂, hx₃]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_ofAdd, htg]
      rcases h01 t₁ with rfl | rfl <;> rcases h01 t₂ with rfl | rfl <;>
        rcases h01 t₃ with rfl | rfl <;> decide
    have hgz : g'⁻¹ * g ∈ Subgroup.center G := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hφg', inv_mul_cancel]
    have hωz : ω v (g'⁻¹ * g) = 0 := (hω_zero v _).mpr (Subgroup.mem_center_iff.mp hgz v)
    have hω_if : ∀ (t : ZMod 2) (x : G), ω v (if t = 1 then x else 1) =
        t * ω v x := fun t x ↦ by
      rcases h01 t with rfl | rfl <;> simp [ω]
    have hωg' : ω v g' = 0 := by
      dsimp only [g']
      rw [hω_mul_r, hω_mul_r, hω_if, hω_if, hω_if, hv_all.1, hv_all.2.1, hv_all.2.2]
      simp
    have hωg : ω v g = 0 := by
      have hg_eq : g = g' * (g'⁻¹ * g) := (mul_inv_cancel_left g' g).symm
      rw [hg_eq, hω_mul_r, hωg', hωz, add_zero]
    exact ((hω_zero v g).mp hωg).symm
  have hφv : φ v = 1 := (hker ▸ hv_cen : v ∈ φ.ker)
  by_cases h0 : c23 = 0 ∧ c13 = 0 ∧ c12 = 0
  · simp only [v, h0, and_self, ↓reduceIte, hx₁] at hφv
    exact absurd (congrArg Multiplicative.toAdd hφv) (by decide)
  · simp only [v, h0, ↓reduceIte, map_mul] at hφv
    have hpow : ∀ x : G, ∀ t : ZMod 2, φ (if t = 1 then x else 1) =
        Multiplicative.ofAdd (t • Multiplicative.toAdd (φ x)) := fun x t ↦ by
      rcases h01 t with rfl | rfl <;> simp
    rw [hpow x₁ c23, hpow x₂ c13, hpow x₃ c12, hx₁, hx₂, hx₃] at hφv
    have hht := congrArg Multiplicative.toAdd hφv
    simp only [toAdd_mul, toAdd_ofAdd] at hht
    have hadd : ∀ a b c : ZMod 2,
        a • ((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2) +
          b • ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2) +
          c • ((0, 0, 1) : ZMod 2 × ZMod 2 × ZMod 2) = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 := by decide
    exact h0 (hadd c23 c13 c12 hht)

/-- No associative loop (group) can be half-isomorphic to a Chein loop. -/
lemma halfMulEquiv_group_not_cheinLoop {G : Type*} [Loop G]
    (hassoc : ∀ x y z : G, (x * y) * z = x * (y * z))
    {H : Type*} [Group H] {hVH : Loop.IsKleinFourCentralQuotient H} {h₀ : H}
    (hh₀ : h₀ ∈ Subgroup.center H)
    (e : HalfMulEquiv G (Loop.CheinLoop H hVH h₀)) : False :=
  @halfMulEquiv_group_not_cheinLoop_aux G (Loop.groupOfMulAssoc hassoc) H _ hVH h₀ hh₀
    { toFun := e.toFun
      invFun := e.invFun
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_mul_or := e.map_mul_or }

lemma zmod2_three_lin_indep (u v w : ZMod 2 × ZMod 2 × ZMod 2)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v)
    (hw0 : w ≠ 0) (hwu : w ≠ u) (hwv : w ≠ v) (hwuv : w ≠ u + v) :
    ∀ a b c : ZMod 2, a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c h
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by revert z; decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
    rcases h01 c with rfl | rfl
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [zero_smul, one_smul, zero_add] at h; exact absurd h hw0
  · simp only [zero_smul, one_smul, zero_add, add_zero] at h; exact absurd h hv0
  · simp only [zero_smul, one_smul, zero_add] at h
    exact absurd ((zmod2_three_add_eq_zero_iff w v).mp (by rwa [add_comm])) hwv
  · simp only [zero_smul, one_smul, add_zero] at h; exact absurd h hu0
  · simp only [zero_smul, one_smul, add_zero] at h
    exact absurd ((zmod2_three_add_eq_zero_iff w u).mp (by rwa [add_comm])) hwu
  · simp only [zero_smul, one_smul, add_zero] at h
    exact absurd ((zmod2_three_add_eq_zero_iff u v).mp h) huv
  · simp only [one_smul] at h
    exact absurd ((zmod2_three_add_eq_zero_iff w (u + v)).mp (by rwa [add_comm])) hwuv

lemma zmod2_three_cover (u v w : ZMod 2 × ZMod 2 × ZMod 2)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v)
    (hw0 : w ≠ 0) (hwu : w ≠ u) (hwv : w ≠ v) (hwuv : w ≠ u + v) :
    (∀ z : ZMod 2 × ZMod 2 × ZMod 2,
      z ∈ ({0, u, v, u + v} : Set _) ∨ z + w ∈ ({0, u, v, u + v} : Set _)) ∧
    (∀ z : ZMod 2 × ZMod 2 × ZMod 2,
      ∃ a b c : ZMod 2, z = a • u + b • v + c • w ∧
        (a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0)) := by
  have hlin := zmod2_three_lin_indep u v w hu0 hv0 huv hw0 hwu hwv hwuv
  let f : (ZMod 2 × ZMod 2 × ZMod 2) →+ (ZMod 2 × ZMod 2 × ZMod 2) :=
    { toFun := fun t ↦ t.1 • u + t.2.1 • v + t.2.2 • w
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel }
  have hker : ∀ t, f t = 0 → t = 0 := fun ⟨a, b, c⟩ h ↦ by
    obtain ⟨ha, hb, hc⟩ := hlin a b c h
    exact Prod.ext ha (Prod.ext hb hc)
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have hsub : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hker (x - y) hsub)
  have hsurj : Function.Surjective f := Finite.injective_iff_bijective.mp hinj |>.2
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by revert z; decide
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨⟨a, b, c⟩, rfl⟩ := hsurj z
    rcases h01 c with rfl | rfl
    · left
      rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> simp [f]
    · right
      change a • u + b • v + (1 : ZMod 2) • w + w ∈ ({0, u, v, u + v} : Set _)
      rw [one_smul, add_assoc, zmod2_three_add_self, add_zero]
      rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> simp
  · obtain ⟨⟨a, b, c⟩, rfl⟩ := hsurj z
    exact ⟨a, b, c, rfl, hlin a b c⟩

end CheinProjHelpers

end Papers.arxiv_2509_04068
