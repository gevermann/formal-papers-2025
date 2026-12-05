module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kawałek and Armin Weiß, "Violating
   Constant Degree Hypothesis Requires Breaking Symmetry", lipics-stacs-2025-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.GroupTheory.Index
public import Papers.lipics_stacs_2025_58.GroupIndexBounds
public import Papers.lipics_stacs_2025_58.Hypergraph

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Orbit, Symmetry, and Index Bounds (Lemma 10)

This file formalizes Lemma 10 of `lipics-stacs-2025-58` (DOI: `10.4230/LIPIcs.STACS.2025.58`)
under standard Lean axioms, building on the group index bounds in `GroupIndexBounds.lean`.
It also supplies the small-`n` (`13 ≤ n ≤ 72`) orbit/index companion used in Theorem 1.
-/

public section

namespace Papers.lipics_stacs_2025_58

namespace LabeledHypergraph

section AlternatingSymmetry

private theorem isFullySymmetric_of_alternatingGroup_le_comap
    {p : ℕ} {V : Type*} [DecidableEq V]
    {G : LabeledHypergraph p V} {C : Finset V} (hC3 : 3 ≤ C.card)
    {N : Subgroup (Equiv.Perm { v : V // v ∈ C })}
    (halt : alternatingGroup { v : V // v ∈ C } ≤ N)
    (hle : N.map (Equiv.Perm.ofSubtype : Equiv.Perm { v : V // v ∈ C } →* Equiv.Perm V) ≤
      G.autGroup) :
    G.IsFullySymmetric C := by
  intro e₁ e₂ hcard hdiff
  have hcard_inter : (e₁ ∩ C).card = (e₂ ∩ C).card := by
    have h1 : (e₁ ∩ C).card + (e₁ \ C).card = e₁.card := Finset.card_inter_add_card_sdiff e₁ C
    have h2 : (e₂ ∩ C).card + (e₂ \ C).card = e₂.card := Finset.card_inter_add_card_sdiff e₂ C
    rw [hdiff] at h1
    omega
  let f : ↥(e₁ ∩ C) ≃ ↥(e₂ ∩ C) := Finset.equivOfCardEq hcard_inter
  have hcard_rest : (C \ e₁).card = (C \ e₂).card := by
    have h1 : (C ∩ e₁).card + (C \ e₁).card = C.card := Finset.card_inter_add_card_sdiff C e₁
    have h2 : (C ∩ e₂).card + (C \ e₂).card = C.card := Finset.card_inter_add_card_sdiff C e₂
    rw [Finset.inter_comm C e₁] at h1
    rw [Finset.inter_comm C e₂] at h2
    omega
  let g : ↥(C \ e₁) ≃ ↥(C \ e₂) := Finset.equivOfCardEq hcard_rest
  let σ₀ : Equiv.Perm { v : V // v ∈ C } :=
    { toFun := fun x ↦
        if h : x.1 ∈ e₁ then ⟨(f ⟨x.1, Finset.mem_inter.2 ⟨h, x.2⟩⟩).1,
          (Finset.mem_inter.1 (f ⟨x.1, Finset.mem_inter.2 ⟨h, x.2⟩⟩).2).2⟩
        else ⟨(g ⟨x.1, Finset.mem_sdiff.2 ⟨x.2, h⟩⟩).1,
          (Finset.mem_sdiff.1 (g ⟨x.1, Finset.mem_sdiff.2 ⟨x.2, h⟩⟩).2).1⟩
      invFun := fun x ↦
        if h : x.1 ∈ e₂ then ⟨(f.symm ⟨x.1, Finset.mem_inter.2 ⟨h, x.2⟩⟩).1,
          (Finset.mem_inter.1 (f.symm ⟨x.1, Finset.mem_inter.2 ⟨h, x.2⟩⟩).2).2⟩
        else ⟨(g.symm ⟨x.1, Finset.mem_sdiff.2 ⟨x.2, h⟩⟩).1,
          (Finset.mem_sdiff.1 (g.symm ⟨x.1, Finset.mem_sdiff.2 ⟨x.2, h⟩⟩).2).1⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        dsimp only
        split_ifs with h1 h2 h3
        · ext; simp
        · exfalso; exact h2 (Finset.mem_inter.1 (f ⟨v, Finset.mem_inter.2 ⟨h1, hv⟩⟩).2).1
        · exfalso; exact (Finset.mem_sdiff.1 (g ⟨v, Finset.mem_sdiff.2 ⟨hv, h1⟩⟩).2).2 h3
        · ext; simp
      right_inv := fun ⟨v, hv⟩ ↦ by
        dsimp only
        split_ifs with h1 h2 h3
        · ext; simp
        · exfalso; exact h2 (Finset.mem_inter.1 (f.symm ⟨v, Finset.mem_inter.2 ⟨h1, hv⟩⟩).2).1
        · exfalso; exact (Finset.mem_sdiff.1 (g.symm ⟨v, Finset.mem_sdiff.2 ⟨hv, h1⟩⟩).2).2 h3
        · ext; simp }
  have hmaps : ∀ σ : Equiv.Perm { v : V // v ∈ C },
      (∀ x : { v : V // v ∈ C }, (σ x).1 ∈ e₁ ↔ x.1 ∈ e₁) →
      e₁.map (Equiv.Perm.ofSubtype (σ₀ * σ)).toEmbedding = e₂ := by
    intro σ hσ
    let π := Equiv.Perm.ofSubtype (σ₀ * σ)
    have hπ_out : ∀ v, v ∉ C → π v = v :=
      fun v hv ↦ Equiv.Perm.ofSubtype_apply_of_not_mem _ hv
    ext v
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      by_cases hwC : w ∈ C
      · change Equiv.Perm.ofSubtype (σ₀ * σ) w ∈ e₂
        rw [Equiv.Perm.ofSubtype_apply_of_mem _ hwC, Equiv.Perm.mul_apply]
        let y := σ ⟨w, hwC⟩
        have hy1 : y.1 ∈ e₁ := (hσ ⟨w, hwC⟩).2 hw
        change (σ₀.toFun y).1 ∈ e₂
        dsimp only [σ₀]
        split_ifs
        exact (Finset.mem_inter.1 (f ⟨y.1, Finset.mem_inter.2 ⟨hy1, y.2⟩⟩).2).1
      · rw [hπ_out w hwC]
        have hmem : w ∈ e₂ \ C := hdiff ▸ Finset.mem_sdiff.2 ⟨hw, hwC⟩
        exact (Finset.mem_sdiff.1 hmem).1
    · intro hv
      by_cases hvC : v ∈ C
      · let w₁ := f.symm ⟨v, Finset.mem_inter.2 ⟨hv, hvC⟩⟩
        have hw₁C : w₁.1 ∈ C := (Finset.mem_inter.1 w₁.2).2
        have hw₁e₁ : w₁.1 ∈ e₁ := (Finset.mem_inter.1 w₁.2).1
        let w₀ := σ⁻¹ ⟨w₁.1, hw₁C⟩
        have hw₀e₁ : w₀.1 ∈ e₁ := by
          have := (hσ w₀).1 (by simpa [w₀] using hw₁e₁)
          exact this
        refine ⟨w₀.1, hw₀e₁, ?_⟩
        change Equiv.Perm.ofSubtype (σ₀ * σ) w₀.1 = v
        rw [Equiv.Perm.ofSubtype_apply_of_mem _ w₀.2, Equiv.Perm.mul_apply]
        have hσw₀ : σ ⟨w₀.1, w₀.2⟩ = ⟨w₁.1, hw₁C⟩ := by simp [w₀]
        rw [hσw₀]
        change (σ₀.toFun ⟨w₁.1, hw₁C⟩).1 = v
        dsimp only [σ₀]
        split_ifs
        exact congrArg Subtype.val (f.apply_symm_apply ⟨v, Finset.mem_inter.2 ⟨hv, hvC⟩⟩)
      · refine ⟨v, ?_, hπ_out v hvC⟩
        have hmem : v ∈ e₁ \ C := hdiff.symm ▸ Finset.mem_sdiff.2 ⟨hv, hvC⟩
        exact (Finset.mem_sdiff.1 hmem).1
  have hex_even : ∃ τ ∈ alternatingGroup { v : V // v ∈ C },
      e₁.map (Equiv.Perm.ofSubtype τ).toEmbedding = e₂ := by
    by_cases hsign : Equiv.Perm.sign σ₀ = 1
    · refine ⟨σ₀, Equiv.Perm.mem_alternatingGroup.2 hsign, ?_⟩
      simpa using hmaps 1 (fun _ ↦ Iff.rfl)
    · have hsign_neg : Equiv.Perm.sign σ₀ = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h
        · exact absurd h hsign
        · exact h
      have hcard_sum : (e₁ ∩ C).card + (C \ e₁).card = C.card := by
        rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
      have hsplit : 2 ≤ (e₁ ∩ C).card ∨ 2 ≤ (C \ e₁).card := by omega
      rcases hsplit with hA | hB
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (e₁ ∩ C).card)
        rw [Finset.mem_inter] at ha hb
        let a' : { v : V // v ∈ C } := ⟨a, ha.2⟩
        let b' : { v : V // v ∈ C } := ⟨b, hb.2⟩
        have hab' : a' ≠ b' := fun h ↦ hab (congrArg Subtype.val h)
        let sw := Equiv.swap a' b'
        have hτ_alt : σ₀ * sw ∈ alternatingGroup { v : V // v ∈ C } := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, hsign_neg,
            Equiv.Perm.sign_swap hab']
          decide
        refine ⟨σ₀ * sw, hτ_alt, hmaps sw fun x ↦ ?_⟩
        by_cases hxa : x = a'
        · subst hxa; simp [sw, a', b', ha.1, hb.1]
        · by_cases hxb : x = b'
          · subst hxb; simp [sw, a', b', ha.1, hb.1]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (C \ e₁).card)
        rw [Finset.mem_sdiff] at ha hb
        let a' : { v : V // v ∈ C } := ⟨a, ha.1⟩
        let b' : { v : V // v ∈ C } := ⟨b, hb.1⟩
        have hab' : a' ≠ b' := fun h ↦ hab (congrArg Subtype.val h)
        let sw := Equiv.swap a' b'
        have hτ_alt : σ₀ * sw ∈ alternatingGroup { v : V // v ∈ C } := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, hsign_neg,
            Equiv.Perm.sign_swap hab']
          decide
        refine ⟨σ₀ * sw, hτ_alt, hmaps sw fun x ↦ ?_⟩
        by_cases hxa : x = a'
        · subst hxa; simp [sw, a', b', ha.2, hb.2]
        · by_cases hxb : x = b'
          · subst hxb; simp [sw, a', b', ha.2, hb.2]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  obtain ⟨τ, hτ_alt, hmap⟩ := hex_even
  have hπ_aut : Equiv.Perm.ofSubtype τ ∈ G.autGroup := hle ⟨τ, halt hτ_alt, rfl⟩
  rw [← hmap, (mem_autGroup_iff_lam.1 hπ_aut) e₁]

end AlternatingSymmetry

section Lemma10

private theorem isFullySymmetric_or_lt_index_of_large_orbit
    {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : LabeledHypergraph p V) {C : Finset V}
    (horb : ∃ c₀ : V, (C : Set V) = MulAction.orbit G.autGroup c₀)
    {t : ℕ} (hk : Fintype.card V - t ≤ C.card) (_h13 : 13 ≤ Fintype.card V)
    (ht4 : 4 * t < C.card) (hk12 : 12 ≤ C.card)
    (hidx_prim : ∀ H : Subgroup (Equiv.Perm { v : V // v ∈ C }),
      MulAction.IsPreprimitive H { v : V // v ∈ C } →
      ¬ alternatingGroup { v : V // v ∈ C } ≤ H →
      2 ^ t < H.index) :
    G.IsFullySymmetric C ∨ 2 ^ t < G.autGroup.index := by
  classical
  obtain ⟨c₀, hC_eq⟩ := horb
  have hmem_C : ∀ x : V, x ∈ C ↔ x ∈ MulAction.orbit G.autGroup c₀ := fun x ↦ by
    rw [← Finset.mem_coe, hC_eq]
  have hC_inv : ∀ (g : G.autGroup) (x : V), x ∈ C → (g : Equiv.Perm V) x ∈ C := by
    intro g x hx
    rw [hmem_C] at hx ⊢
    rcases hx with ⟨h, rfl⟩
    exact ⟨g * h, mul_smul _ _ _⟩
  let φ : G.autGroup →* Equiv.Perm { v : V // v ∈ C } :=
    { toFun := fun g ↦
        { toFun := fun x ↦ ⟨(g : Equiv.Perm V) x.1, hC_inv g x.1 x.2⟩
          invFun := fun x ↦ ⟨(g⁻¹ : Equiv.Perm V) x.1, hC_inv g⁻¹ x.1 x.2⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp)
          right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp) }
      map_one' := by ext ⟨x, _⟩; rfl
      map_mul' := fun g₁ g₂ ↦ by ext ⟨x, _⟩; rfl }
  let H : Subgroup (Equiv.Perm { v : V // v ∈ C }) := φ.range
  have hH_trans : MulAction.IsPretransitive H { v : V // v ∈ C } := by
    constructor
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [hmem_C] at hx hy
    obtain ⟨g₁, rfl⟩ := hx
    obtain ⟨g₂, rfl⟩ := hy
    refine ⟨⟨φ (g₂ * g₁⁻¹), ⟨g₂ * g₁⁻¹, rfl⟩⟩, ?_⟩
    ext
    change (g₂ * g₁⁻¹ : Equiv.Perm V) ((g₁ : Equiv.Perm V) c₀) = (g₂ : Equiv.Perm V) c₀
    simp [Equiv.Perm.mul_apply]
  let f : Equiv.Perm { v : V // v ∈ C } →* Equiv.Perm V :=
    { toFun := Equiv.Perm.ofSubtype
      map_one' := by simp
      map_mul' := fun σ τ ↦ by simp }
  let N : Subgroup (Equiv.Perm { v : V // v ∈ C }) := Subgroup.comap f G.autGroup
  have hN_le_H : N ≤ H := by
    intro σ hσ
    have hfσ : f σ ∈ G.autGroup := hσ
    refine ⟨⟨f σ, hfσ⟩, ?_⟩
    ext ⟨v, hv⟩
    exact Equiv.Perm.ofSubtype_apply_of_mem σ hv
  have hN_idx_le : N.index ≤ G.autGroup.index := by
    have hinj : Function.Injective
        (fun q : Equiv.Perm { v : V // v ∈ C } ⧸ N ↦
          Quotient.liftOn q (fun σ ↦ QuotientGroup.mk (s := G.autGroup) (f σ))
            (fun a b hab ↦ QuotientGroup.eq.2 (by
              have hab' : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.1 hab
              change f (a⁻¹ * b) ∈ G.autGroup at hab'
              rwa [map_mul, map_inv] at hab'))) := by
      intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with
      | h a =>
        induction q₂ using Quotient.inductionOn with
        | h b =>
          rw [QuotientGroup.eq]
          have hq' := QuotientGroup.eq.1 hq
          change f (a⁻¹ * b) ∈ G.autGroup
          rwa [map_mul, map_inv]
    have h1 : Fintype.card (Equiv.Perm { v : V // v ∈ C } ⧸ N) ≤
        Fintype.card (Equiv.Perm V ⧸ G.autGroup) := Fintype.card_le_of_injective _ hinj
    simpa [Subgroup.index_eq_card, Nat.card_eq_fintype_card] using h1
  have hH_idx_le : H.index ≤ G.autGroup.index :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Subgroup.index_dvd_of_le hN_le_H)).trans hN_idx_le
  by_cases hprim : MulAction.IsPreprimitive H { v : V // v ∈ C }
  · by_cases halt : alternatingGroup { v : V // v ∈ C } ≤ H
    · have hN_norm : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N := by
        rintro h ⟨g, rfl⟩ n hn
        change f (φ g * n * (φ g)⁻¹) ∈ G.autGroup
        have heq : f (φ g * n * (φ g)⁻¹) = (g : Equiv.Perm V) * f n * (g : Equiv.Perm V)⁻¹ := by
          ext v
          change Equiv.Perm.ofSubtype (φ g * n * (φ g)⁻¹) v =
            ((g : Equiv.Perm V) * Equiv.Perm.ofSubtype n * (g : Equiv.Perm V)⁻¹) v
          by_cases hv : v ∈ C
          · have hginv : (g⁻¹ : Equiv.Perm V) v ∈ C := hC_inv g⁻¹ v hv
            rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              Equiv.Perm.ofSubtype_apply_of_mem _ hv,
              Equiv.Perm.ofSubtype_apply_of_mem _ hginv,
              Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            have h1 : ((φ g)⁻¹ ⟨v, hv⟩) = ⟨(g⁻¹ : Equiv.Perm V) v, hginv⟩ := by
              rw [← map_inv]; rfl
            rw [h1]
            rfl
          · have hginv : (g⁻¹ : Equiv.Perm V) v ∉ C := by
              intro hmem
              have hinv_mem : ((g : Equiv.Perm V) * (g⁻¹ : Equiv.Perm V)) v ∈ C := by
                simpa [Equiv.Perm.mul_apply] using hC_inv g _ hmem
              have : (g : Equiv.Perm V) * (g⁻¹ : Equiv.Perm V) = 1 := by
                rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one]
              rw [this, Equiv.Perm.one_apply] at hinv_mem
              exact hv hinv_mem
            rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              Equiv.Perm.ofSubtype_apply_of_not_mem _ hv,
              Equiv.Perm.ofSubtype_apply_of_not_mem _ hginv]
            simp
        rw [heq]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ g.2 hn) (Subgroup.inv_mem _ g.2)
      let M : Subgroup (alternatingGroup { v : V // v ∈ C }) :=
        N.subgroupOf (alternatingGroup { v : V // v ∈ C })
      have : M.Normal := by
        constructor
        intro m hm a
        have haH : (a : Equiv.Perm { v : V // v ∈ C }) ∈ H := halt a.2
        exact hN_norm a haH m hm
      have hC5 : 5 ≤ Nat.card { v : V // v ∈ C } := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        omega
      rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top hC5 (N := M) with hM | hM
      · right
        have hinter_bot : N ⊓ alternatingGroup { v : V // v ∈ C } = ⊥ := by
          rw [eq_bot_iff]
          intro x ⟨hxN, hxA⟩
          have : (⟨x, hxA⟩ : alternatingGroup { v : V // v ∈ C }) ∈ M := hxN
          rw [hM, Subgroup.mem_bot] at this
          simpa using congrArg Subtype.val this
        have hC_comp_inv : ∀ (g : G.autGroup) (x : V), x ∉ C → (g : Equiv.Perm V) x ∉ C := by
          intro g x hx hmem
          have hinv_mem : ((g⁻¹ : Equiv.Perm V) * (g : Equiv.Perm V)) x ∈ C := by
            simpa [Equiv.Perm.mul_apply] using hC_inv g⁻¹ _ hmem
          have : (g⁻¹ : Equiv.Perm V) * (g : Equiv.Perm V) = 1 := by
            rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one]
          rw [this, Equiv.Perm.one_apply] at hinv_mem
          exact hx hinv_mem
        let ψ_comp : G.autGroup →* Equiv.Perm { v : V // v ∉ C } :=
          { toFun := fun g ↦
              { toFun := fun x ↦ ⟨(g : Equiv.Perm V) x.1, hC_comp_inv g x.1 x.2⟩
                invFun := fun x ↦ ⟨(g⁻¹ : Equiv.Perm V) x.1, hC_comp_inv g⁻¹ x.1 x.2⟩
                left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp)
                right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp) }
            map_one' := by ext ⟨x, _⟩; rfl
            map_mul' := fun g₁ g₂ ↦ by ext ⟨x, _⟩; rfl }
        have hker_le_N : Nat.card ψ_comp.ker ≤ Nat.card N := by
          let emb : ψ_comp.ker → N := fun g ↦
            ⟨⟨fun v ↦ ⟨(g.1.1 : Equiv.Perm V) v.1, hC_inv g.1 v.1 v.2⟩,
              fun v ↦ ⟨(g.1.1⁻¹ : Equiv.Perm V) v.1, hC_inv g.1⁻¹ v.1 v.2⟩,
              fun ⟨v, _⟩ ↦ Subtype.ext (by simp),
              fun ⟨v, _⟩ ↦ Subtype.ext (by simp)⟩, by
              change f _ ∈ G.autGroup
              have heq : f ⟨fun v ↦ ⟨(g.1.1 : Equiv.Perm V) v.1, hC_inv g.1 v.1 v.2⟩,
                fun v ↦ ⟨(g.1.1⁻¹ : Equiv.Perm V) v.1, hC_inv g.1⁻¹ v.1 v.2⟩,
                fun ⟨v, _⟩ ↦ Subtype.ext (by simp),
                fun ⟨v, _⟩ ↦ Subtype.ext (by simp)⟩ = (g.1 : Equiv.Perm V) := by
                ext v
                change Equiv.Perm.ofSubtype _ v = (g.1 : Equiv.Perm V) v
                by_cases hv : v ∈ C
                · exact Equiv.Perm.ofSubtype_apply_of_mem _ hv
                · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hv]
                  have hfix := congrArg (fun p : Equiv.Perm { x // x ∉ C } ↦ (p ⟨v, hv⟩).1)
                    (MonoidHom.mem_ker.1 g.2)
                  simpa [ψ_comp] using hfix.symm
              rw [heq]
              exact g.1.2⟩
          refine Nat.card_le_card_of_injective emb fun g₁ g₂ h ↦ ?_
          ext x
          by_cases hx : x ∈ C
          · exact congrArg (fun z : N ↦ (z.1 ⟨x, hx⟩).1) h
          · have h1 := congrArg (fun p : Equiv.Perm { v // v ∉ C } ↦ (p ⟨x, hx⟩).1)
              (MonoidHom.mem_ker.1 g₁.2)
            have h2 := congrArg (fun p : Equiv.Perm { v // v ∉ C } ↦ (p ⟨x, hx⟩).1)
              (MonoidHom.mem_ker.1 g₂.2)
            simpa [ψ_comp] using h1.trans h2.symm
        have hN_card_le :
            Nat.card N * Nat.card (alternatingGroup { v : V // v ∈ C }) ≤
              Nat.factorial C.card := by
          let mulMap : N × alternatingGroup { v : V // v ∈ C } →
              Equiv.Perm { v : V // v ∈ C } :=
            fun p ↦ (p.1 : Equiv.Perm _) * (p.2 : Equiv.Perm _)
          have hmul_inj : Function.Injective mulMap := by
            rintro ⟨n₁, a₁⟩ ⟨n₂, a₂⟩ heq
            dsimp only [mulMap] at heq
            have h1 : (n₂ : Equiv.Perm { v : V // v ∈ C })⁻¹ * (n₁ : Equiv.Perm _) =
                (a₂ : Equiv.Perm { v : V // v ∈ C }) * (a₁ : Equiv.Perm _)⁻¹ := by
              calc
                (n₂ : Equiv.Perm { v : V // v ∈ C })⁻¹ * (n₁ : Equiv.Perm _)
                    = (n₂ : Equiv.Perm _)⁻¹ *
                        ((n₁ : Equiv.Perm _) * (a₁ : Equiv.Perm { v : V // v ∈ C })) *
                        (a₁ : Equiv.Perm { v : V // v ∈ C })⁻¹ := by group
                _ = (n₂ : Equiv.Perm _)⁻¹ *
                        ((n₂ : Equiv.Perm _) * (a₂ : Equiv.Perm { v : V // v ∈ C })) *
                        (a₁ : Equiv.Perm { v : V // v ∈ C })⁻¹ := by rw [heq]
                _ = (a₂ : Equiv.Perm { v : V // v ∈ C }) *
                        (a₁ : Equiv.Perm { v : V // v ∈ C })⁻¹ := by group
            have hinN : (n₂ : Equiv.Perm { v : V // v ∈ C })⁻¹ * (n₁ : Equiv.Perm _) ∈ N :=
              N.mul_mem (N.inv_mem n₂.2) n₁.2
            have hinA : (n₂ : Equiv.Perm { v : V // v ∈ C })⁻¹ * (n₁ : Equiv.Perm _) ∈
                alternatingGroup { v : V // v ∈ C } := by
              rw [h1]
              exact (alternatingGroup _).mul_mem a₂.2 ((alternatingGroup _).inv_mem a₁.2)
            have hbot : (n₂ : Equiv.Perm { v : V // v ∈ C })⁻¹ * (n₁ : Equiv.Perm _) = 1 := by
              rw [← Subgroup.mem_bot, ← hinter_bot]
              exact ⟨hinN, hinA⟩
            have hn : n₁ = n₂ := Subtype.ext (eq_of_inv_mul_eq_one hbot).symm
            have ha : a₁ = a₂ := by
              rw [hn] at heq
              exact Subtype.ext (mul_left_cancel heq)
            exact Prod.ext hn ha
          have hle := Nat.card_le_card_of_injective mulMap hmul_inj
          have hcardC : Nat.card { v : V // v ∈ C } = C.card := by simp
          rw [Nat.card_prod, Nat.card_perm, hcardC] at hle
          exact hle
        have hG_le :
            Nat.card G.autGroup ≤ Nat.card N * Nat.factorial (Fintype.card V - C.card) := by
          have hmul := Subgroup.card_ker_mul_card_range ψ_comp
          have hrange : Nat.card ψ_comp.range ≤ Nat.factorial (Fintype.card V - C.card) := by
            have h1 : Nat.card ψ_comp.range ≤ Nat.card (Equiv.Perm { v : V // v ∉ C }) := by
              refine Nat.le_of_dvd Nat.card_pos ?_
              exact (Subgroup.card_dvd_of_le (le_top : ψ_comp.range ≤ (⊤ : Subgroup _))).trans
                (by rw [Subgroup.card_top])
            have hcardCc : Nat.card { v : V // v ∉ C } = Fintype.card V - C.card := by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
              simp
            rw [Nat.card_perm, hcardCc] at h1
            exact h1
          rw [← hmul]
          exact Nat.mul_le_mul hker_le_N hrange
        have hA_card :
            2 * Nat.card (alternatingGroup { v : V // v ∈ C }) = Nat.factorial C.card := by
          have : Nontrivial { v : V // v ∈ C } :=
            Fintype.one_lt_card_iff_nontrivial.1 (by rw [Fintype.card_coe]; omega)
          have h1 := Subgroup.card_mul_index (alternatingGroup { v : V // v ∈ C })
          have hcardC : Nat.card { v : V // v ∈ C } = C.card := by simp
          rw [alternatingGroup.index_eq_two, Nat.card_perm, hcardC, mul_comm] at h1
          exact h1
        have hN_le_two : Nat.card N ≤ 2 := by
          have h1 : Nat.card N * Nat.factorial C.card ≤ 2 * Nat.factorial C.card := by
            calc
              Nat.card N * Nat.factorial C.card
                  = Nat.card N * (2 * Nat.card (alternatingGroup { v : V // v ∈ C })) := by
                rw [hA_card]
              _ = 2 * (Nat.card N * Nat.card (alternatingGroup { v : V // v ∈ C })) := by ring
              _ ≤ 2 * Nat.factorial C.card := Nat.mul_le_mul_left 2 hN_card_le
          exact Nat.le_of_mul_le_mul_right h1 (Nat.factorial_pos _)
        have hG_le2 : Nat.card G.autGroup ≤ 2 * Nat.factorial t := by
          have hnk_le_t : Fintype.card V - C.card ≤ t := by omega
          exact hG_le.trans (Nat.mul_le_mul hN_le_two (Nat.factorial_le hnk_le_t))
        have hpow_fac : ∀ m : ℕ, 2 ^ m * Nat.factorial m ≤ Nat.factorial (2 * m) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', Nat.factorial_succ, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
              Nat.factorial_succ, Nat.factorial_succ]
            have hstep : 2 * (m + 1) ≤ (2 * m + 1 + 1) * (2 * m + 1) := by nlinarith
            calc
              2 * 2 ^ m * ((m + 1) * Nat.factorial m)
                  = (2 * (m + 1)) * (2 ^ m * Nat.factorial m) := by ring
              _ ≤ ((2 * m + 1 + 1) * (2 * m + 1)) * Nat.factorial (2 * m) :=
                Nat.mul_le_mul hstep ihm
              _ = (2 * m + 1 + 1) * ((2 * m + 1) * Nat.factorial (2 * m)) := by ring
        have h2t_lt : 2 ^ t * (2 * Nat.factorial t) < Nat.factorial C.card := by
          have hle_three : 2 * Nat.factorial (2 * t) < Nat.factorial (2 * t + 3) := by
            rw [show 2 * t + 3 = (2 * t + 2) + 1 by ring, Nat.factorial_succ,
              show 2 * t + 2 = (2 * t + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
            have hp : 0 < Nat.factorial (2 * t) := Nat.factorial_pos _
            have h2t1 : 1 ≤ 2 * t + 1 := by omega
            have h2t2 : 2 ≤ 2 * t + 1 + 1 := by omega
            have h2t3 : 3 ≤ 2 * t + 2 + 1 := by omega
            have h6 : 6 ≤ (2 * t + 2 + 1) * ((2 * t + 1 + 1) * (2 * t + 1)) :=
              (Nat.le_refl 6).trans (Nat.mul_le_mul h2t3 (Nat.mul_le_mul h2t2 h2t1))
            calc
              2 * Nat.factorial (2 * t) < 6 * Nat.factorial (2 * t) := by nlinarith
              _ ≤ (2 * t + 2 + 1) * ((2 * t + 1 + 1) * (2 * t + 1)) * Nat.factorial (2 * t) :=
                Nat.mul_le_mul_right _ h6
              _ = (2 * t + 2 + 1) * ((2 * t + 1 + 1) * ((2 * t + 1) * Nat.factorial (2 * t))) := by
                ring
          have hfac_le : Nat.factorial (2 * t + 3) ≤ Nat.factorial C.card :=
            Nat.factorial_le (by omega)
          calc
            2 ^ t * (2 * Nat.factorial t) = 2 * (2 ^ t * Nat.factorial t) := by ring
            _ ≤ 2 * Nat.factorial (2 * t) := Nat.mul_le_mul_left 2 (hpow_fac t)
            _ < Nat.factorial (2 * t + 3) := hle_three
            _ ≤ Nat.factorial C.card := hfac_le
        have hperm_le : Nat.factorial C.card ≤ Nat.card G.autGroup * G.autGroup.index := by
          rw [Subgroup.card_mul_index, Nat.card_perm, Nat.card_eq_fintype_card]
          exact Nat.factorial_le (Finset.card_le_univ C)
        have hmul_lt : 2 ^ t * Nat.card G.autGroup < G.autGroup.index * Nat.card G.autGroup := by
          calc
            2 ^ t * Nat.card G.autGroup ≤ 2 ^ t * (2 * Nat.factorial t) :=
              Nat.mul_le_mul_left _ hG_le2
            _ < Nat.factorial C.card := h2t_lt
            _ ≤ Nat.card G.autGroup * G.autGroup.index := hperm_le
            _ = G.autGroup.index * Nat.card G.autGroup := mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_right hmul_lt
      · left
        have halt_le_N : alternatingGroup { v : V // v ∈ C } ≤ N := by
          intro x hx
          have : (⟨x, hx⟩ : alternatingGroup { v : V // v ∈ C }) ∈ M := by rw [hM]; trivial
          exact this
        have hmap_le : N.map f ≤ G.autGroup := by
          rintro _ ⟨σ, hσ, rfl⟩
          exact hσ
        exact isFullySymmetric_of_alternatingGroup_le_comap (by omega) halt_le_N hmap_le
    · right
      exact (hidx_prim H hprim halt).trans_le hH_idx_le
  · right
    obtain ⟨m, r, hm2, hr2, hmr, hidx_ge⟩ :=
      (pow_div_four_le_index_of_isPretransitive_not_isPreprimitive hprim).2
        t (by rw [Fintype.card_coe]; exact ht4) (by rw [Fintype.card_coe]; omega)
    rw [Fintype.card_coe] at hmr
    have ht_lt : t < (m - 1) * (r - 1) := by
      have hm_le : m * 2 ≤ m * r := Nat.mul_le_mul_left m hr2
      have hr_le : 2 * r ≤ m * r := Nat.mul_le_mul_right r hm2
      by_cases hm2_eq : m = 2
      · subst hm2_eq; omega
      · by_cases hr2_eq : r = 2
        · subst hr2_eq; omega
        · have hm3 : 3 ≤ m := by omega
          have hr3 : 3 ≤ r := by omega
          have h9 : 4 * C.card ≤ 9 * ((m - 1) * (r - 1)) := by
            have h1 : 2 * m ≤ 3 * (m - 1) := by omega
            have h2 : 2 * r ≤ 3 * (r - 1) := by omega
            nlinarith
          omega
    exact (Nat.pow_lt_pow_right (by omega) ht_lt).trans_le (hidx_ge.trans hH_idx_le)

private theorem autGroup_card_le_prod_orbit_factorial
    {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : LabeledHypergraph p V)
    [∀ v : V, Fintype (MulAction.orbit G.autGroup v)] :
    let orbits : Finset (Finset V) :=
      Finset.univ.image fun v : V ↦ (MulAction.orbit G.autGroup v).toFinset
    Nat.card G.autGroup ≤ (∏ O ∈ orbits, Nat.factorial O.card) ∧
      ∑ O ∈ orbits, O.card = Fintype.card V := by
  classical
  intro orbits
  have hdisj : (orbits : Set (Finset V)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hO₁ hO₂
    obtain ⟨v₁, _, rfl⟩ := hO₁
    obtain ⟨v₂, _, rfl⟩ := hO₂
    rcases MulAction.orbit.eq_or_disjoint (G := G.autGroup) v₁ v₂ with heq | hdisj'
    · exfalso; exact hne (by ext x; simp [heq])
    · rw [Function.onFun, Finset.disjoint_iff_ne]
      intro x hx y hy hxy
      subst hxy
      rw [id_eq, Set.mem_toFinset] at hx hy
      exact Set.disjoint_left.1 hdisj' hx hy
  have hcov : orbits.biUnion id = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, id_eq, iff_true]
    exact ⟨(MulAction.orbit G.autGroup v).toFinset, Finset.mem_image.2 ⟨v, Finset.mem_univ v, rfl⟩,
      Set.mem_toFinset.2 (MulAction.mem_orbit_self v)⟩
  have hsum : ∑ O ∈ orbits, O.card = Fintype.card V := by
    have h1 := Finset.card_biUnion hdisj
    simp only [id_eq, hcov, Finset.card_univ] at h1
    exact h1.symm
  have horb_inv : ∀ (O : orbits) (g : G.autGroup) (v : V),
      v ∈ (O : Finset V) → (g : Equiv.Perm V) v ∈ (O : Finset V) := by
    rintro ⟨O, hO⟩ g v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hO
    rw [Set.mem_toFinset] at hv ⊢
    rcases hv with ⟨h, rfl⟩
    exact ⟨g * h, mul_smul _ _ _⟩
  let Φ : G.autGroup →* ∀ O : orbits, Equiv.Perm { v : V // v ∈ (O : Finset V) } :=
    { toFun := fun g O ↦
        { toFun := fun v ↦ ⟨(g : Equiv.Perm V) v.1, horb_inv O g v.1 v.2⟩
          invFun := fun v ↦ ⟨(g⁻¹ : Equiv.Perm V) v.1, horb_inv O g⁻¹ v.1 v.2⟩
          left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (by simp)
          right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (by simp) }
      map_one' := by ext O ⟨v, _⟩; rfl
      map_mul' := fun g₁ g₂ ↦ by ext O ⟨v, _⟩; rfl }
  have hΦ_inj : Function.Injective Φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    ext v
    let O : orbits :=
      ⟨(MulAction.orbit G.autGroup v).toFinset,
        Finset.mem_image.2 ⟨v, Finset.mem_univ v, rfl⟩⟩
    have hgv := congrArg
      (fun f ↦ ((f O) ⟨v, Set.mem_toFinset.2 (MulAction.mem_orbit_self v)⟩).1) hg
    simpa [Φ] using hgv
  have hcard : Nat.card G.autGroup ≤ ∏ O ∈ orbits, Nat.factorial O.card := by
    have h1 := Nat.card_le_card_of_injective Φ hΦ_inj
    rw [Nat.card_pi] at h1
    have hsub : ∀ O : orbits,
        Nat.card (Equiv.Perm { v : V // v ∈ (O : Finset V) }) = Nat.factorial (O : Finset V).card :=
      fun O ↦ by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]
    have h2 : (∏ O : orbits, Nat.card (Equiv.Perm { v : V // v ∈ (O : Finset V) })) =
        ∏ O ∈ orbits, Nat.factorial O.card := by
      simp_rw [hsub]
      exact Finset.prod_coe_sort orbits (fun O ↦ Nat.factorial O.card)
    exact h1.trans_eq h2
  exact ⟨hcard, hsum⟩

/-- Natural-number core of Lemma 10: if `8 * t < #V` and `13 ≤ #V`, then either `G` has a
fully symmetric subset of size at least `#V - t`, or `[Sym(V) : Aut(G)] > 2 ^ t`. -/
theorem exists_isFullySymmetric_or_lt_index {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : LabeledHypergraph p V) {t : ℕ} (ht : 8 * t < Fintype.card V)
    (hn : 13 ≤ Fintype.card V) :
    (∃ C : Finset V, G.IsFullySymmetric C ∧ Fintype.card V - t ≤ C.card) ∨
      2 ^ t < G.autGroup.index := by
  classical
  let orbits : Finset (Finset V) :=
    Finset.univ.image fun v : V ↦ (MulAction.orbit G.autGroup v).toFinset
  by_cases hex : ∃ O ∈ orbits, Fintype.card V - t ≤ O.card
  · obtain ⟨O, hO, hO_card⟩ := hex
    obtain ⟨c₀, _, rfl⟩ := Finset.mem_image.1 hO
    have hk12 : 12 ≤ (MulAction.orbit G.autGroup c₀).toFinset.card := by omega
    have ht4 : 4 * t < (MulAction.orbit G.autGroup c₀).toFinset.card := by omega
    have hres := isFullySymmetric_or_lt_index_of_large_orbit G
      ⟨c₀, by ext x; simp⟩ hO_card hn ht4 hk12
      (fun H hprim halt ↦ by
        have hpow := pow_lt_index_of_isPreprimitive_not_alt (H := H) halt (by simpa using hk12)
        have ht7 :
            t ≤ Fintype.card { v : V // v ∈ (MulAction.orbit G.autGroup c₀).toFinset } / 7 := by
          rw [Fintype.card_coe]
          omega
        exact (Nat.pow_le_pow_right (by omega) ht7).trans_lt hpow)
    rcases hres with hfs | hidx
    · exact Or.inl ⟨_, hfs, hO_card⟩
    · exact Or.inr hidx
  · have hlt_all : ∀ O ∈ orbits, O.card < Fintype.card V - t := fun O hO ↦
      lt_of_not_ge fun hge ↦ hex ⟨O, hO, hge⟩
    right
    obtain ⟨hcard_le, hsum⟩ := autGroup_card_le_prod_orbit_factorial G
    let M := Fintype.card V - t - 1
    have hle : ∀ O ∈ orbits, O.card ≤ M := fun O hO ↦ by
      have := hlt_all O hO
      omega
    have hMn : M < Fintype.card V := by omega
    have hgap : 2 * (Fintype.card V - M) ≤ M := by omega
    have hprod_le :
        Nat.card G.autGroup ≤ Nat.factorial M * Nat.factorial (Fintype.card V - M) :=
      hcard_le.trans (prod_factorial_le_endpoint_of_all_le orbits Finset.card hsum hle hMn hgap)
    have ht1 : Fintype.card V - M = t + 1 := by omega
    have hchoose :
        (Fintype.card V).choose (t + 1) * Nat.factorial (t + 1) * Nat.factorial M =
          Nat.factorial (Fintype.card V) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : t + 1 ≤ Fintype.card V)
      have h2 : Fintype.card V - (t + 1) = M := by omega
      rwa [h2] at h1
    rw [ht1] at hprod_le
    have hperm : Nat.card G.autGroup * G.autGroup.index = Nat.factorial (Fintype.card V) := by
      rw [Subgroup.card_mul_index, Nat.card_perm, Nat.card_eq_fintype_card]
    have hidx_ge : (Fintype.card V).choose (t + 1) ≤ G.autGroup.index := by
      have h1 : Nat.card G.autGroup * (Fintype.card V).choose (t + 1) ≤
          Nat.card G.autGroup * G.autGroup.index := by
        calc
          Nat.card G.autGroup * (Fintype.card V).choose (t + 1)
              ≤ (Nat.factorial M * Nat.factorial (t + 1)) * (Fintype.card V).choose (t + 1) :=
            Nat.mul_le_mul_right _ hprod_le
          _ = (Fintype.card V).choose (t + 1) * Nat.factorial (t + 1) * Nat.factorial M := by ring
          _ = Nat.factorial (Fintype.card V) := hchoose
          _ = Nat.card G.autGroup * G.autGroup.index := hperm.symm
      exact Nat.le_of_mul_le_mul_left h1 Nat.card_pos
    exact (pow_lt_choose_succ_of_eight_mul_lt hn ht).trans_le hidx_ge

/-- **Lemma 10**: Let `0 < ε < 1 / 8`. Every `𝔽_p`-labeled hypergraph `G` on `n ≥ 13` vertices
either has a fully symmetric subset on at least `n - ⌊ε n⌋` vertices, or
`[Sym(V) : Aut(G)] > 2 ^ ⌊ε n⌋`. -/
theorem lemma_10 {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : LabeledHypergraph p V) {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8)
    (hn : 13 ≤ Fintype.card V) :
    (∃ C : Finset V, G.IsFullySymmetric C ∧
        Fintype.card V - Nat.floor (ε * Fintype.card V) ≤ C.card) ∨
      2 ^ Nat.floor (ε * Fintype.card V) < G.autGroup.index := by
  have ht : 8 * Nat.floor (ε * Fintype.card V) < Fintype.card V := by
    have h1 : (Nat.floor (ε * Fintype.card V) : ℝ) ≤ ε * Fintype.card V :=
      Nat.floor_le (mul_nonneg hε0.le (Nat.cast_nonneg _))
    have h2 : (8 : ℝ) * (Nat.floor (ε * Fintype.card V) : ℝ) < Fintype.card V := by
      have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
      nlinarith
    exact_mod_cast h2
  exact exists_isFullySymmetric_or_lt_index G ht hn

/-- Small-`n` (`13 ≤ n ≤ 72`) companion to Lemma 10 for Theorem 1: when `s < 2 ^ (n / 9)`,
either `G` has a fully symmetric subset of size at least `n - 1`, or `s < [Sym(V) : Aut(G)]`. -/
theorem exists_isFullySymmetric_ge_pred_or_lt_index_of_lt_two_rpow
    {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : LabeledHypergraph p V) {s : ℕ}
    (hn13 : 13 ≤ Fintype.card V) (hn72 : Fintype.card V ≤ 72)
    (hs : (s : ℝ) < (2 : ℝ) ^ ((Fintype.card V : ℝ) / 9)) :
    (∃ C : Finset V, G.IsFullySymmetric C ∧ Fintype.card V - 1 ≤ C.card) ∨
      s < G.autGroup.index := by
  classical
  let u := Fintype.card V / 9 + 1
  have hsu : s < 2 ^ u := by
    have hlt : (Fintype.card V : ℝ) / 9 < (u : ℝ) := by
      have hdiv : (Fintype.card V : ℝ) / 9 < ((Fintype.card V / 9 + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ (by norm_num)]
        have hnat : Fintype.card V < (Fintype.card V / 9 + 1) * 9 := by omega
        exact_mod_cast hnat
      simpa [u] using hdiv
    have hpow : (2 : ℝ) ^ ((Fintype.card V : ℝ) / 9) < (2 : ℝ) ^ (u : ℕ) := by
      rw [← Real.rpow_natCast (2 : ℝ) u]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    exact_mod_cast hs.trans hpow
  let orbits : Finset (Finset V) :=
    Finset.univ.image fun v : V ↦ (MulAction.orbit G.autGroup v).toFinset
  by_cases hex : ∃ O ∈ orbits, Fintype.card V - 1 ≤ O.card
  · obtain ⟨O, hO, hO_card⟩ := hex
    obtain ⟨c₀, _, rfl⟩ := Finset.mem_image.1 hO
    have hk12 : 12 ≤ (MulAction.orbit G.autGroup c₀).toFinset.card := by omega
    have hu4 : 4 * u < (MulAction.orbit G.autGroup c₀).toFinset.card := by omega
    have hres := isFullySymmetric_or_lt_index_of_large_orbit G ⟨c₀, by ext x; simp⟩
      (by omega : Fintype.card V - u ≤ (MulAction.orbit G.autGroup c₀).toFinset.card)
      hn13 hu4 hk12
      (fun H hprim halt ↦ by
        let k := Fintype.card { v : V // v ∈ (MulAction.orbit G.autGroup c₀).toFinset }
        have hk_card : k = (MulAction.orbit G.autGroup c₀).toFinset.card := Fintype.card_coe _
        by_cases hk23 : k ≤ 23
        · have hprod := list_prod_le_index_of_isPreprimitive_not_alt halt [5, 7] (by decide)
            (fun p hp ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl <;> refine ⟨by decide, by change k < _ ^ 2; omega, by omega⟩)
          have hu_le : u ≤ 3 := by omega
          calc
            2 ^ u ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hu_le
            _ < ([5, 7] : List ℕ).prod := by decide
            _ ≤ H.index := hprod
        · by_cases hk47 : k ≤ 47
          · have hprod := list_prod_le_index_of_isPreprimitive_not_alt halt [7, 11, 13]
              (by decide) (fun p hp ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl <;>
                  refine ⟨by decide, by change k < _ ^ 2; omega, by omega⟩)
            have hu_le : u ≤ 6 := by omega
            calc
              2 ^ u ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) hu_le
              _ < ([7, 11, 13] : List ℕ).prod := by decide
              _ ≤ H.index := hprod
          · have hk72 : k ≤ 72 := by
              have : k ≤ Fintype.card V := by
                rw [hk_card]
                exact Finset.card_le_univ _
              omega
            have hprod := list_prod_le_index_of_isPreprimitive_not_alt halt [11, 13, 17, 19, 23]
              (by decide) (fun p hp ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl | rfl | rfl <;>
                  refine ⟨by decide, by change k < _ ^ 2; omega, by omega⟩)
            have hu_le : u ≤ 9 := by omega
            calc
              2 ^ u ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) hu_le
              _ < ([11, 13, 17, 19, 23] : List ℕ).prod := by decide
              _ ≤ H.index := hprod)
    rcases hres with hfs | hidx
    · exact Or.inl ⟨_, hfs, hO_card⟩
    · exact Or.inr (hsu.trans hidx)
  · have hlt_all : ∀ O ∈ orbits, O.card < Fintype.card V - 1 := fun O hO ↦
      lt_of_not_ge fun hge ↦ hex ⟨O, hO, hge⟩
    right
    obtain ⟨hcard_le, hsum⟩ := autGroup_card_le_prod_orbit_factorial G
    let M := Fintype.card V - 2
    have hle : ∀ O ∈ orbits, O.card ≤ M := fun O hO ↦ by
      have := hlt_all O hO
      omega
    have hprod_le : Nat.card G.autGroup ≤ Nat.factorial M * Nat.factorial 2 := by
      have h := prod_factorial_le_endpoint_of_all_le orbits Finset.card hsum hle
        (by omega) (by omega)
      have h2 : Fintype.card V - M = 2 := by omega
      rw [h2] at h
      exact hcard_le.trans h
    have hchoose :
        (Fintype.card V).choose 2 * Nat.factorial 2 * Nat.factorial M =
          Nat.factorial (Fintype.card V) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ Fintype.card V)
      rwa [show Fintype.card V - 2 = M by rfl] at h1
    have hperm : Nat.card G.autGroup * G.autGroup.index = Nat.factorial (Fintype.card V) := by
      rw [Subgroup.card_mul_index, Nat.card_perm, Nat.card_eq_fintype_card]
    have hidx_ge : (Fintype.card V).choose 2 ≤ G.autGroup.index := by
      have h1 : Nat.card G.autGroup * (Fintype.card V).choose 2 ≤
          Nat.card G.autGroup * G.autGroup.index := by
        calc
          Nat.card G.autGroup * (Fintype.card V).choose 2
              ≤ (Nat.factorial M * Nat.factorial 2) * (Fintype.card V).choose 2 :=
            Nat.mul_le_mul_right _ hprod_le
          _ = (Fintype.card V).choose 2 * Nat.factorial 2 * Nat.factorial M := by ring
          _ = Nat.factorial (Fintype.card V) := hchoose
          _ = Nat.card G.autGroup * G.autGroup.index := hperm.symm
      exact Nat.le_of_mul_le_mul_left h1 Nat.card_pos
    have h2u_le : 2 ^ u ≤ (Fintype.card V).choose 2 := by
      have hch_eq : (Fintype.card V).choose 2 * 2 = Fintype.card V * (Fintype.card V - 1) := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel]
        exact Nat.even_mul_pred_self (Fintype.card V) |>.two_dvd
      have hmul : 2 ^ u * 2 ≤ Fintype.card V * (Fintype.card V - 1) := by
        by_cases h1 : Fintype.card V < 27
        · have : u ≤ 3 := by omega
          have hp : 2 ^ u ≤ 8 := (Nat.pow_le_pow_right (by omega) this).trans (by norm_num)
          have h12 : 12 ≤ Fintype.card V - 1 := by omega
          nlinarith
        · by_cases h2 : Fintype.card V < 54
          · have : u ≤ 6 := by omega
            have hp : 2 ^ u ≤ 64 := (Nat.pow_le_pow_right (by omega) this).trans (by norm_num)
            have h26 : 26 ≤ Fintype.card V - 1 := by omega
            nlinarith
          · have : u ≤ 9 := by omega
            have hp : 2 ^ u ≤ 512 := (Nat.pow_le_pow_right (by omega) this).trans (by norm_num)
            have h53 : 53 ≤ Fintype.card V - 1 := by omega
            nlinarith
      omega
    exact (hsu.trans_le h2u_le).trans_le hidx_ge

end Lemma10

end LabeledHypergraph

end Papers.lipics_stacs_2025_58
