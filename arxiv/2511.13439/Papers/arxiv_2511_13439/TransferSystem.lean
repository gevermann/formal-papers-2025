module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Klanderman, Chloe Lewis, Harlea
   Monson, Koki Shibata, Danika Van Niel, "Characterizing Transfer Systems for Non-Abelian
   Groups", arXiv:2511.13439 (v2), https://arxiv.org/abs/2511.13439v2. Original paper copyright
   (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2511_13439.PosetTransfer

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.SetLike.Fintype

/-!
# $G$-Transfer Systems, Lossless Lifting, Compatibility, and Saturation

This module defines $G$-transfer systems on `Subgroup G` and establishes their core algebraic and
lattice-theoretic properties:

1. **$G$-transfer systems and generating sets**: `TransferSystem`, its complete lattice structure,
   `TransferSystem.IsTrivial`, `TransferSystem.IsComplete`, `TransferSystem.generate`,
   `TransferSystem.IsMinimalGeneratingSet`, existence of minimal generating subsets on finite
   groups, and the abelian order isomorphism `TransferSystem.commGroupOrderIso`.
2. **Lossless quotient and lifting**: `TransferSystem.quotientProj`, `TransferSystem.liftOrderIso`,
   and the exact lifting criterion `TransferSystem.exists_quotientProj_eq_iff` for finite lossless
   groups.
3. **Compatibility, saturation, cosaturation, and LSP**: `TransferSystem.IsCompatiblePair`,
   `TransferSystem.IsSaturated`, `TransferSystem.saturatedHull`, `TransferSystem.IsConnected`,
   `TransferSystem.IsLesserSimplyPaired`, `TransferSystem.IsCosaturated`, and
   `TransferSystem.IsBisaturated`.

## Main declarations

- `Papers.arxiv_2511_13439.TransferSystem`,
  `Papers.arxiv_2511_13439.TransferSystem.IsTrivial`,
  `Papers.arxiv_2511_13439.TransferSystem.IsComplete`,
  `Papers.arxiv_2511_13439.TransferSystem.generate`,
  `Papers.arxiv_2511_13439.TransferSystem.IsMinimalGeneratingSet`,
  `Papers.arxiv_2511_13439.TransferSystem.exists_isMinimalGeneratingSet_subset`,
  `Papers.arxiv_2511_13439.TransferSystem.commGroupOrderIso`
- `Papers.arxiv_2511_13439.TransferSystem.quotientProj`,
  `Papers.arxiv_2511_13439.TransferSystem.liftOrderIso`,
  `Papers.arxiv_2511_13439.TransferSystem.exists_quotientProj_eq_iff`
- `Papers.arxiv_2511_13439.TransferSystem.IsCompatiblePair`,
  `Papers.arxiv_2511_13439.TransferSystem.IsSaturated`,
  `Papers.arxiv_2511_13439.TransferSystem.saturatedHull`,
  `Papers.arxiv_2511_13439.TransferSystem.IsConnected`,
  `Papers.arxiv_2511_13439.TransferSystem.IsLesserSimplyPaired`,
  `Papers.arxiv_2511_13439.TransferSystem.IsCosaturated`,
  `Papers.arxiv_2511_13439.TransferSystem.IsBisaturated`

## Source correspondence

- `Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`
  (arXiv:2511.13439v2):
  - `\label{def:tranfsys}` and trivial/complete transfer systems (lines 106–125):
    `TransferSystem`, `TransferSystem.IsTrivial`, `TransferSystem.IsComplete`,
    `TransferSystem.commGroupOrderIso`.
  - Lossless lifting (`[Lossless, Lemma 3.1]`, lines 179–182): `TransferSystem.quotientProj`,
    `TransferSystem.liftOrderIso`, `TransferSystem.exists_quotientProj_eq_iff`.
  - Minimal generating sets (lines 511–514): `TransferSystem.generate`,
    `TransferSystem.IsMinimalGeneratingSet`, `TransferSystem.exists_isMinimalGeneratingSet_subset`.
  - `\label{def:CompatTSs}`, saturation, hull, LSP, cosaturation, and bisaturation
    (lines 527–606): `TransferSystem.IsCompatiblePair`, `TransferSystem.IsSaturated`,
    `TransferSystem.saturatedHull`, `TransferSystem.IsConnected`,
    `TransferSystem.IsLesserSimplyPaired`, `TransferSystem.IsCosaturated`,
    `TransferSystem.IsBisaturated`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_13439

open scoped Pointwise

/-- A $G$-transfer system: a reflexive, transitive subrelation of subgroup inclusion closed under
restriction and conjugation. -/
@[ext]
structure TransferSystem (G : Type*) [Group G] where
  /-- The binary transfer relation on `Subgroup G`. -/
  rel : Subgroup G → Subgroup G → Prop
  /-- Every transfer edge respects subgroup inclusion. -/
  le_of_rel : ∀ {K H : Subgroup G}, rel K H → K ≤ H
  /-- Reflexivity on all subgroups. -/
  refl : ∀ H : Subgroup G, rel H H
  /-- Transitivity (composition) of transfer edges. -/
  trans : ∀ {L K H : Subgroup G}, rel L K → rel K H → rel L H
  /-- Closure under restriction along subgroups `L ≤ H`. -/
  restrict : ∀ {K H L : Subgroup G}, rel K H → L ≤ H → rel (K ⊓ L) L
  /-- Closure under conjugation by elements of `G`. -/
  conj : ∀ {K H : Subgroup G} (g : G),
    rel K H → rel (ConjAct.toConjAct g • K) (ConjAct.toConjAct g • H)

namespace TransferSystem

section Basic

variable {G : Type*} [Group G]

/-- Restriction in the literal intersection form `(K ⊓ L) → (H ⊓ L)` for `L ≤ H`. -/
theorem restrict_inf_inf (T : TransferSystem G) {K H L : Subgroup G} (hKH : T.rel K H)
    (hLH : L ≤ H) : T.rel (K ⊓ L) (H ⊓ L) := by
  simpa only [inf_of_le_right hLH] using T.restrict hKH hLH

private lemma smul_eq_map_conj (g : G) (H : Subgroup G) :
    ConjAct.toConjAct g • H = H.map (MulAut.conj g).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    ConjAct.toConjAct_smul_eq_mulAut_conj]

/-- Conjugation expressed via `Subgroup.map (MulAut.conj g).toMonoidHom`. -/
theorem conj_map (T : TransferSystem G) {K H : Subgroup G} (g : G) (hKH : T.rel K H) :
    T.rel (K.map (MulAut.conj g).toMonoidHom) (H.map (MulAut.conj g).toMonoidHom) := by
  simpa only [← smul_eq_map_conj] using T.conj g hKH

/-- Inclusion ordering on `TransferSystem G`. -/
instance instPartialOrder : PartialOrder (TransferSystem G) where
  le T₁ T₂ := ∀ K H : Subgroup G, T₁.rel K H → T₂.rel K H
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ K H h := h₂₃ K H (h₁₂ K H h)
  le_antisymm _ _ h₁₂ h₂₁ := by ext K H; exact ⟨h₁₂ K H, h₂₁ K H⟩

/-- Definitional expansion of `≤` on `TransferSystem G`. -/
theorem le_def {T₁ T₂ : TransferSystem G} :
    (T₁ ≤ T₂) = (∀ K H : Subgroup G, T₁.rel K H → T₂.rel K H) := rfl

@[simp, grind =]
theorem le_iff {T₁ T₂ : TransferSystem G} :
    T₁ ≤ T₂ ↔ ∀ K H : Subgroup G, T₁.rel K H → T₂.rel K H := Iff.rfl

/-- Pointwise intersection of a family of $G$-transfer systems. -/
instance instInfSet : InfSet (TransferSystem G) where
  sInf S :=
    { rel := fun K H ↦ K ≤ H ∧ ∀ T ∈ S, T.rel K H
      le_of_rel := fun h ↦ h.1
      refl := fun H ↦ ⟨le_rfl, fun T _ ↦ T.refl H⟩
      trans := fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, fun T hT ↦ T.trans (h₁.2 T hT) (h₂.2 T hT)⟩
      restrict := fun hKH hLH ↦ ⟨inf_le_right, fun T hT ↦ T.restrict (hKH.2 T hT) hLH⟩
      conj := fun g hKH ↦
        ⟨Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hKH.1,
          fun T hT ↦ T.conj g (hKH.2 T hT)⟩ }

/-- Complete lattice structure on `TransferSystem G`. -/
instance instCompleteLattice : CompleteLattice (TransferSystem G) where
  bot :=
    { rel := fun K H ↦ K = H
      le_of_rel := le_of_eq
      refl := fun _ ↦ rfl
      trans := Eq.trans
      restrict := fun hKH hLH ↦ by subst hKH; exact inf_of_le_right hLH
      conj := fun g hKH ↦ congrArg (ConjAct.toConjAct g • ·) hKH }
  bot_le _ _ _ h := h ▸ TransferSystem.refl _ _
  top :=
    { rel := fun K H ↦ K ≤ H, le_of_rel := id, refl := fun _ ↦ le_rfl,
      trans := fun h₁ h₂ ↦ h₁.trans h₂, restrict := fun _ _ ↦ inf_le_right,
      conj := fun _ hKH ↦ Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hKH }
  le_top T _ _ h := T.le_of_rel h
  inf T₁ T₂ :=
    { rel := fun K H ↦ T₁.rel K H ∧ T₂.rel K H, le_of_rel := fun h ↦ T₁.le_of_rel h.1,
      refl := fun H ↦ ⟨T₁.refl H, T₂.refl H⟩,
      trans := fun h₁ h₂ ↦ ⟨T₁.trans h₁.1 h₂.1, T₂.trans h₁.2 h₂.2⟩,
      restrict := fun hKH hLH ↦ ⟨T₁.restrict hKH.1 hLH, T₂.restrict hKH.2 hLH⟩,
      conj := fun g hKH ↦ ⟨T₁.conj g hKH.1, T₂.conj g hKH.2⟩ }
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ K H h := ⟨h₁ K H h, h₂ K H h⟩
  __ := completeLatticeOfInf (TransferSystem G) fun S ↦
    ⟨fun _ hT _ _ h ↦ h.2 _ hT,
      fun T hT _ _ h ↦ And.intro (T.le_of_rel h) (fun U hU ↦ hT hU _ _ h)⟩

@[simp, grind =]
theorem bot_rel (K H : Subgroup G) : (⊥ : TransferSystem G).rel K H ↔ K = H := Iff.rfl
@[simp, grind =]
theorem top_rel (K H : Subgroup G) : (⊤ : TransferSystem G).rel K H ↔ K ≤ H := Iff.rfl
@[simp, grind =] theorem inf_rel (T₁ T₂ : TransferSystem G) (K H : Subgroup G) :
    (T₁ ⊓ T₂).rel K H ↔ T₁.rel K H ∧ T₂.rel K H := Iff.rfl
@[simp, grind =] theorem sInf_rel (S : Set (TransferSystem G)) (K H : Subgroup G) :
    (sInf S).rel K H ↔ K ≤ H ∧ ∀ T ∈ S, T.rel K H := Iff.rfl

/-- Evaluation of `sInf` on a nonempty family of $G$-transfer systems. -/
theorem sInf_rel_of_nonempty {S : Set (TransferSystem G)} (hS : S.Nonempty) (K H : Subgroup G) :
    (sInf S).rel K H ↔ ∀ T ∈ S, T.rel K H := by
  obtain ⟨T₀, hT₀⟩ := hS; exact ⟨fun h ↦ h.2, fun h ↦ ⟨T₀.le_of_rel (h T₀ hT₀), h⟩⟩

/-- A transfer system is complete iff it contains every edge `K → ⊤`. -/
theorem eq_top_iff_forall_rel_top {T : TransferSystem G} :
    T = ⊤ ↔ ∀ K : Subgroup G, T.rel K ⊤ := by
  refine ⟨fun h K ↦ h ▸ le_top, fun h ↦ le_antisymm le_top fun K H hKH ↦ ?_⟩
  simpa only [inf_of_le_left hKH] using T.restrict (h K) (le_top : H ≤ ⊤)

/-- A $G$-transfer system is trivial if it contains only reflexive edges. -/
def IsTrivial (T : TransferSystem G) : Prop := ∀ ⦃K H : Subgroup G⦄, T.rel K H → K = H

/-- Definitional equation for `TransferSystem.IsTrivial`. -/
theorem isTrivial_def (T : TransferSystem G) :
    T.IsTrivial = (∀ ⦃K H : Subgroup G⦄, T.rel K H → K = H) := rfl

@[simp, grind =]
theorem isTrivial_iff (T : TransferSystem G) : T.IsTrivial ↔ T = ⊥ :=
  ⟨fun h ↦ le_antisymm (fun _ _ hKH ↦ h hKH) bot_le, fun h _ _ hKH ↦ by subst h; exact hKH⟩

/-- A $G$-transfer system is complete if it contains all edges `K → H` with `K ≤ H`. -/
def IsComplete (T : TransferSystem G) : Prop := ∀ ⦃K H : Subgroup G⦄, K ≤ H → T.rel K H

/-- Definitional equation for `TransferSystem.IsComplete`. -/
theorem isComplete_def (T : TransferSystem G) :
    T.IsComplete = (∀ ⦃K H : Subgroup G⦄, K ≤ H → T.rel K H) := rfl

@[simp, grind =]
theorem isComplete_iff (T : TransferSystem G) : T.IsComplete ↔ T = ⊤ :=
  ⟨fun h ↦ le_antisymm le_top fun _ _ hKH ↦ h hKH, fun h _ _ hKH ↦ by subst h; exact hKH⟩

/-- The $G$-transfer system generated by a collection of subgroup pairs (filtering to `p.1 ≤ p.2`
so the generating set condition is always satisfied by `⊤`). -/
def generate (S : Set (Subgroup G × Subgroup G)) : TransferSystem G :=
  sInf {T : TransferSystem G | ∀ p ∈ S, p.1 ≤ p.2 → T.rel p.1 p.2}

/-- Definitional equation for `TransferSystem.generate`. -/
theorem generate_def (S : Set (Subgroup G × Subgroup G)) :
    generate S = sInf {T : TransferSystem G | ∀ p ∈ S, p.1 ≤ p.2 → T.rel p.1 p.2} := rfl

/-- Universal property of `TransferSystem.generate`. -/
theorem generate_le_iff {S : Set (Subgroup G × Subgroup G)} {T : TransferSystem G} :
    generate S ≤ T ↔ ∀ p ∈ S, p.1 ≤ p.2 → T.rel p.1 p.2 := by
  refine ⟨fun h p hp hle ↦ h p.1 p.2 ?_, fun h ↦ sInf_le h⟩
  rw [generate_def, sInf_rel]
  exact ⟨hle, fun T' hT' ↦ hT' p hp hle⟩

/-- Every valid edge in `S` belongs to `generate S`. -/
theorem rel_generate_of_mem {S : Set (Subgroup G × Subgroup G)} {p : Subgroup G × Subgroup G}
    (hp : p ∈ S) (hle : p.1 ≤ p.2) : (generate S).rel p.1 p.2 :=
  (generate_le_iff.mp le_rfl) p hp hle

/-- Monotonicity of `TransferSystem.generate`. -/
theorem generate_mono {S₁ S₂ : Set (Subgroup G × Subgroup G)} (h : S₁ ⊆ S₂) :
    generate S₁ ≤ generate S₂ :=
  generate_le_iff.mpr fun _ hp hle ↦ rel_generate_of_mem (h hp) hle

@[simp]
theorem generate_empty : generate (∅ : Set (Subgroup G × Subgroup G)) = ⊥ :=
  le_antisymm (generate_le_iff.mpr fun _ hp ↦ (Set.mem_empty_iff_false _ |>.mp hp).elim) bot_le

/-- A minimal generating set of `T` is a set of inclusion edges generating `T` such that
removing any single edge strictly reduces the generated transfer system. -/
def IsMinimalGeneratingSet (T : TransferSystem G) (S : Set (Subgroup G × Subgroup G)) : Prop :=
  (∀ p ∈ S, p.1 ≤ p.2) ∧ generate S = T ∧ ∀ p ∈ S, generate (S \ {p}) ≠ T

/-- Definitional equation for `TransferSystem.IsMinimalGeneratingSet`. -/
theorem isMinimalGeneratingSet_def (T : TransferSystem G) (S : Set (Subgroup G × Subgroup G)) :
    T.IsMinimalGeneratingSet S =
      ((∀ p ∈ S, p.1 ≤ p.2) ∧ generate S = T ∧ ∀ p ∈ S, generate (S \ {p}) ≠ T) := rfl

@[simp, grind =]
theorem isMinimalGeneratingSet_iff (T : TransferSystem G) (S : Set (Subgroup G × Subgroup G)) :
    T.IsMinimalGeneratingSet S ↔
      (∀ p ∈ S, p.1 ≤ p.2) ∧ generate S = T ∧ ∀ p ∈ S, generate (S \ {p}) ≠ T := Iff.rfl

/-- Every edge in a minimal generating set is strict (non-reflexive). -/
theorem IsMinimalGeneratingSet.lt_of_mem {T : TransferSystem G}
    {S : Set (Subgroup G × Subgroup G)} (hS : T.IsMinimalGeneratingSet S)
    {p : Subgroup G × Subgroup G} (hp : p ∈ S) : p.1 < p.2 := by
  refine lt_of_le_of_ne (hS.1 p hp) fun heq ↦ hS.2.2 p hp ?_
  refine le_antisymm ((generate_mono Set.sdiff_subset).trans_eq hS.2.1) ?_
  rw [← hS.2.1]
  refine generate_le_iff.mpr fun q hq hle ↦ ?_
  by_cases hqp : q = p
  · subst hqp; rw [heq]; exact (generate (S \ {q})).refl q.2
  · exact rel_generate_of_mem ⟨hq, hqp⟩ hle

/-- Every generating set of valid edges in a finite group contains a minimal generating subset. -/
theorem exists_isMinimalGeneratingSet_subset [Finite G] {T : TransferSystem G}
    {E : Set (Subgroup G × Subgroup G)} (hE_le : ∀ p ∈ E, p.1 ≤ p.2) (hE_gen : generate E = T) :
    ∃ S ⊆ E, T.IsMinimalGeneratingSet S := by
  classical
  let cands : Set (Set (Subgroup G × Subgroup G)) := {S | S ⊆ E ∧ generate S = T}
  have hne : cands.Nonempty := ⟨E, Set.Subset.rfl, hE_gen⟩
  let S := Function.argminOn (fun A : Set (Subgroup G × Subgroup G) ↦ Nat.card A) cands hne
  have hS_mem : S ∈ cands := Function.argminOn_mem _ cands hne
  refine ⟨S, hS_mem.1, fun p hp ↦ hE_le p (hS_mem.1 hp), hS_mem.2, fun p hp hgen ↦ ?_⟩
  have hS_sub : S \ {p} ∈ cands := ⟨Set.sdiff_subset.trans hS_mem.1, hgen⟩
  have hlt : Nat.card ↥(S \ {p}) < Nat.card S := by
    have hfin : S.Finite := Set.toFinite S
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hp) hfin
  exact Function.not_lt_argminOn (fun A : Set (Subgroup G × Subgroup G) ↦ Nat.card A) cands hS_sub
    hlt

end Basic

section CommGroup

/-- For a commutative group `G`, $G$-transfer systems are order-isomorphic to poset transfer
systems on `Subgroup G`. -/
def commGroupOrderIso (G : Type*) [CommGroup G] :
    TransferSystem G ≃o PosetTransferSystem (Subgroup G) where
  toFun T := PosetTransferSystem.ofSemilatticeInf T.rel T.le_of_rel T.refl T.trans T.restrict
  invFun T' :=
    { rel := T'.rel
      le_of_rel := T'.le_of_rel
      refl := T'.refl
      trans := T'.trans
      restrict := fun hKH hLH ↦ T'.restrict_inf hKH hLH
      conj := fun _ {_ _} hKH ↦ by
        rw [Subgroup.Normal.conjAct inferInstance, Subgroup.Normal.conjAct inferInstance]
        exact hKH }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem commGroupOrderIso_apply_rel {G : Type*} [CommGroup G] (T : TransferSystem G)
    (K H : Subgroup G) : (commGroupOrderIso G T).rel K H ↔ T.rel K H := Iff.rfl

@[simp, grind =]
theorem commGroupOrderIso_symm_apply_rel {G : Type*} [CommGroup G]
    (T' : PosetTransferSystem (Subgroup G)) (K H : Subgroup G) :
    ((commGroupOrderIso G).symm T').rel K H ↔ T'.rel K H := Iff.rfl

end CommGroup

/-! ### 2. Lossless Quotient and Lifting -/

section LosslessLifting

variable {G : Type*} [Group G] [Finite G]

/-- Projection of a $G$-transfer system onto the poset of subgroup conjugacy classes for a
finite lossless group `G`. -/
def quotientProj (hG : IsLossless G) (T : TransferSystem G) :
    PosetTransferSystem (ConjClass G) where
  rel c₁ c₂ := ∃ K H : Subgroup G, mkConjClass K = c₁ ∧ mkConjClass H = c₂ ∧ T.rel K H
  le_of_rel := by rintro _ _ ⟨K, H, rfl, rfl, hKH⟩; exact ⟨K, H, rfl, rfl, T.le_of_rel hKH⟩
  refl c := by obtain ⟨H, rfl⟩ := ConjClass.exists_rep c; exact ⟨H, H, rfl, rfl, T.refl H⟩
  trans := by
    rintro _ _ _ ⟨K₁, H₁, rfl, hH₁, h₁⟩ ⟨K₂, H₂, hK₂, rfl, h₂⟩
    obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp (hH₁.trans hK₂.symm)
    exact ⟨ConjAct.toConjAct g • K₁, H₂, ConjClass.mkConjClass_toConjAct_smul g K₁, rfl,
      T.trans (hg ▸ T.conj g h₁) h₂⟩
  restrict_maximal := by
    rintro c₁ c₂ c₃ w ⟨K, H, rfl, rfl, hKH⟩ hc₃₂ hw
    obtain ⟨L₀, H₂, hc₃, hH₂, hL₀⟩ := hc₃₂
    obtain ⟨g₁, hg₁⟩ := ConjClass.mkConjClass_eq_iff.mp hH₂
    let L : Subgroup G := ConjAct.toConjAct g₁ • L₀
    have hLH : L ≤ H := hg₁ ▸ Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hL₀
    have hL_cls : mkConjClass L = c₃ := (ConjClass.mkConjClass_toConjAct_smul g₁ L₀).trans hc₃
    obtain ⟨W₀, L₁, hW₀, hL₁, hWL₁⟩ := hw.1.2
    obtain ⟨g₂, hg₂⟩ := ConjClass.mkConjClass_eq_iff.mp (hL₁.trans hL_cls.symm)
    let W : Subgroup G := ConjAct.toConjAct g₂ • W₀
    have hWL : W ≤ L := hg₂ ▸ Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hWL₁
    have hW_cls : mkConjClass W = w := (ConjClass.mkConjClass_toConjAct_smul g₂ W₀).trans hW₀
    obtain ⟨g, hg⟩ := ConjClass.mkConjClass_le_iff.mp (hW_cls.symm ▸ hw.1.1)
    obtain ⟨h, hh_norm, hh_eq⟩ :=
      (isLossless_iff G).mp hG g (hWL.trans hLH) (hg.trans (T.le_of_rel hKH))
    have hhH : ConjAct.toConjAct h • H = H := Subgroup.conjAct_pointwise_smul_eq_self hh_norm
    let L' : Subgroup G := ConjAct.toConjAct h • L
    have hL'H : L' ≤ H := hhH ▸ Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hLH
    have hW_inf : ConjAct.toConjAct h • W ≤ K ⊓ L' :=
      le_inf (hh_eq ▸ hg) (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hWL)
    have hinf_cls_le₁ : mkConjClass (K ⊓ L') ≤ mkConjClass K :=
      ConjClass.mkConjClass_le_iff.mpr ⟨1, by simp⟩
    have hinf_cls_le₃ : mkConjClass (K ⊓ L') ≤ c₃ := by
      rw [← hL_cls, ← ConjClass.mkConjClass_toConjAct_smul h L]
      exact ConjClass.mkConjClass_le_iff.mpr ⟨1, by simp [L']⟩
    have hw_le_inf : w ≤ mkConjClass (K ⊓ L') := by
      rw [← hW_cls, ← ConjClass.mkConjClass_toConjAct_smul h W]
      exact ConjClass.mkConjClass_le_iff.mpr ⟨1, by simpa using hW_inf⟩
    have hinf_eq_w : mkConjClass (K ⊓ L') = w :=
      le_antisymm (hw.2 ⟨hinf_cls_le₁, hinf_cls_le₃⟩ hw_le_inf) hw_le_inf
    exact ⟨K ⊓ L', L', hinf_eq_w, (ConjClass.mkConjClass_toConjAct_smul h L).trans hL_cls,
      T.restrict hKH hL'H⟩

/-- Definitional characterization of `TransferSystem.quotientProj`. -/
theorem quotientProj_rel_iff (hG : IsLossless G) (T : TransferSystem G)
    (c₁ c₂ : ConjClass G) :
    (T.quotientProj hG).rel c₁ c₂ ↔
      ∃ K H : Subgroup G, mkConjClass K = c₁ ∧ mkConjClass H = c₂ ∧ T.rel K H := Iff.rfl

/-- On a lossless finite group, an edge `K ≤ H` lifts across `quotientProj` iff it belongs to
the original transfer system. -/
theorem quotientProj_rel_iff_of_le (hG : IsLossless G) (T : TransferSystem G)
    {K H : Subgroup G} (hKH : K ≤ H) :
    (T.quotientProj hG).rel (mkConjClass K) (mkConjClass H) ↔ T.rel K H := by
  refine ⟨?_, fun hrel ↦ ⟨K, H, rfl, rfl, hrel⟩⟩
  rintro ⟨K', H', hK', hH', hrel⟩
  obtain ⟨g₁, hg₁⟩ := ConjClass.mkConjClass_eq_iff.mp hH'
  let K'' : Subgroup G := ConjAct.toConjAct g₁ • K'
  have hK''H : T.rel K'' H := hg₁ ▸ T.conj g₁ hrel
  have hK''_cls : mkConjClass K'' = mkConjClass K :=
    (ConjClass.mkConjClass_toConjAct_smul g₁ K').trans hK'
  obtain ⟨g₂, hg₂⟩ := ConjClass.mkConjClass_eq_iff.mp hK''_cls.symm
  obtain ⟨h, hh_norm, hh_eq⟩ :=
    (isLossless_iff G).mp hG g₂ hKH (hg₂ ▸ T.le_of_rel hK''H)
  have hhH : ConjAct.toConjAct h⁻¹ • H = H :=
    Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.inv_mem _ hh_norm)
  have hconj := T.conj h⁻¹ hK''H
  rwa [hhH, ← hg₂, ← hh_eq, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hconj

/-- Order-embedding property of `quotientProj` on a finite lossless group. -/
theorem quotientProj_le_iff (hG : IsLossless G) {T₁ T₂ : TransferSystem G} :
    T₁.quotientProj hG ≤ T₂.quotientProj hG ↔ T₁ ≤ T₂ := by
  refine ⟨fun h K H hrel ↦ ?_, fun h _ _ ⟨K, H, hK, hH, hrel⟩ ↦ ⟨K, H, hK, hH, h K H hrel⟩⟩
  rw [← quotientProj_rel_iff_of_le hG T₂ (T₁.le_of_rel hrel)]
  exact h (mkConjClass K) (mkConjClass H)
    ((quotientProj_rel_iff_of_le hG T₁ (T₁.le_of_rel hrel)).mpr hrel)

/-- Order isomorphism between $G$-transfer systems on a finite lossless group `G` and poset
transfer systems on `ConjClass G` satisfying the lifting condition. -/
noncomputable def liftOrderIso (hG : IsLossless G) :
    TransferSystem G ≃o
      {T : PosetTransferSystem (ConjClass G) //
        ∀ ⦃K K' H : Subgroup G⦄,
          T.rel (mkConjClass K) (mkConjClass H) → K ≤ H → K' ≤ H →
            mkConjClass K' = mkConjClass K →
            T.rel (mkConjClass (K ⊓ K')) (mkConjClass H)} where
  toFun T :=
    ⟨T.quotientProj hG, fun K K' H hrel hKH hK'H hKK' ↦ by
      have h1 : T.rel K H := (quotientProj_rel_iff_of_le hG T hKH).mp hrel
      have h2 : T.rel (K ⊓ K') K' := T.restrict h1 hK'H
      have h3 : T.rel K' H := (quotientProj_rel_iff_of_le hG T hK'H).mp (hKK'.symm ▸ hrel)
      exact (quotientProj_rel_iff_of_le hG T (inf_le_left.trans hKH)).mpr (T.trans h2 h3)⟩
  invFun T :=
    { rel := fun A B ↦ A ≤ B ∧ T.1.rel (mkConjClass A) (mkConjClass B)
      le_of_rel := fun h ↦ h.1
      refl := fun A ↦ ⟨le_rfl, T.1.refl (mkConjClass A)⟩
      trans := fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, T.1.trans h₁.2 h₂.2⟩
      conj := fun g h ↦ ⟨Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr h.1, by
        simpa only [ConjClass.mkConjClass_toConjAct_smul] using h.2⟩
      restrict := fun {K₀ H₀ L₀} hKH hLH ↦ by
        refine ⟨inf_le_right, ?_⟩
        have hmain : ∀ n : ℕ, ∀ K H L : Subgroup G, Nat.card K = n → K ≤ H → L ≤ H →
            T.1.rel (mkConjClass K) (mkConjClass H) →
            T.1.rel (mkConjClass (K ⊓ L)) (mkConjClass L) := by
          intro n
          induction n using Nat.strong_induction_on with
          | ind n ih =>
            intro K H L hcard hK_H hL_H hrel
            let S : Set (Subgroup G) :=
              {M : Subgroup G | M ≤ L ∧ K ⊓ L ≤ M ∧ mkConjClass M ≤ mkConjClass K}
            have hS_ne : S.Nonempty :=
              ⟨K ⊓ L, inf_le_right, le_rfl, ConjClass.mkConjClass_le_iff.mpr ⟨1, by simp⟩⟩
            obtain ⟨M, ⟨hML, hKL_M, hMK_cls⟩, hM_max⟩ :=
              (Set.toFinite S).exists_maximalFor (fun M : Subgroup G ↦ Nat.card M) S hS_ne
            have hM_maximal : Maximal (fun c : ConjClass G ↦ c ≤ mkConjClass K ∧ c ≤ mkConjClass L)
                (mkConjClass M) := by
              refine ⟨⟨hMK_cls, ConjClass.mkConjClass_le_iff.mpr ⟨1, by simpa using hML⟩⟩, ?_⟩
              rintro c ⟨hcK, hcL⟩ hMc
              obtain ⟨C, rfl⟩ := ConjClass.exists_rep c
              obtain ⟨g₁, hg₁⟩ := ConjClass.mkConjClass_le_iff.mp hcL
              let N₀ : Subgroup G := ConjAct.toConjAct g₁ • C
              obtain ⟨g, hg⟩ := ConjClass.mkConjClass_le_iff.mp
                (hMc.trans (ConjClass.mkConjClass_toConjAct_smul g₁ C).symm.le)
              obtain ⟨h, hh_norm, hh_eq⟩ := (isLossless_iff G).mp hG g hML (hg.trans hg₁)
              have hhL := Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.inv_mem _ hh_norm)
              let N : Subgroup G := ConjAct.toConjAct h⁻¹ • N₀
              have hMN : M ≤ N := by
                rw [← inv_smul_smul (ConjAct.toConjAct h) M, ← ConjAct.toConjAct_inv, hh_eq]
                exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hg
              have hN_mem : N ∈ S :=
                ⟨hhL ▸ Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hg₁, hKL_M.trans hMN,
                  by simpa only [N, N₀, ConjClass.mkConjClass_toConjAct_smul] using hcK⟩
              have hMN_eq := Subgroup.eq_of_le_of_card_ge hMN
                (hM_max hN_mem (Subgroup.card_le_of_le hMN))
              rw [← ConjClass.mkConjClass_toConjAct_smul g₁ C,
                ← ConjClass.mkConjClass_toConjAct_smul h⁻¹ N₀]
              change mkConjClass N ≤ mkConjClass M; rw [← hMN_eq]
            have hML_rel := T.1.restrict_maximal hrel
              (ConjClass.mkConjClass_le_iff.mpr ⟨1, by simpa using hL_H⟩) hM_maximal
            by_cases heq : K ⊓ L = M
            · rwa [heq]
            · have hlt_M : K ⊓ L < M := lt_of_le_of_ne hKL_M heq
              obtain ⟨g₀, hg₀⟩ := ConjClass.mkConjClass_le_iff.mp hMK_cls
              obtain ⟨h, hh_norm, hh_eq⟩ := (isLossless_iff G).mp hG g₀⁻¹
                (hg₀.trans hK_H) (by simpa [ConjAct.toConjAct_inv] using hML.trans hL_H)
              have hhH := Subgroup.conjAct_pointwise_smul_eq_self hh_norm
              let K' : Subgroup G := ConjAct.toConjAct h • K
              have hK'H : K' ≤ H := hhH ▸ Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hK_H
              have hK'_cls : mkConjClass K' = mkConjClass K :=
                ConjClass.mkConjClass_toConjAct_smul h K
              have hM_K' : M ≤ K' := by
                rw [← inv_smul_smul (ConjAct.toConjAct g₀) M, ← ConjAct.toConjAct_inv, ← hh_eq]
                exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hg₀
              have hM_inf : M = K' ⊓ L := Subgroup.eq_of_le_of_card_ge (le_inf hM_K' hML) <|
                hM_max ⟨inf_le_right, hKL_M.trans (le_inf hM_K' hML),
                  hK'_cls ▸ ConjClass.mkConjClass_le_iff.mpr ⟨1, by simp⟩⟩
                  (Subgroup.card_le_of_le (le_inf hM_K' hML))
              have hnot_KK' : ¬ K ≤ K' := fun hKK' ↦ hlt_M.not_ge <| le_inf
                ((Subgroup.eq_of_le_of_card_ge hKK'
                  (ConjClass.card_eq_of_mkConjClass_eq hK'_cls).le) ▸ hM_K') hML
              have hinf_lt : K ⊓ K' < K :=
                lt_of_le_of_ne inf_le_left fun heq' ↦ hnot_KK' (heq' ▸ inf_le_right)
              have h_ih := ih (Nat.card ↥(K ⊓ K')) (hcard ▸ Subgroup.card_lt_of_lt hinf_lt)
                (K ⊓ K') H M rfl (inf_le_left.trans hK_H) (hML.trans hL_H)
                (T.2 hrel hK_H hK'H hK'_cls)
              have h_triple : (K ⊓ K') ⊓ M = K ⊓ L := le_antisymm
                (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans hML))
                (le_inf (le_inf inf_le_left (hKL_M.trans hM_K')) hKL_M)
              rw [h_triple] at h_ih; exact T.1.trans h_ih hML_rel
        exact hmain (Nat.card K₀) K₀ H₀ L₀ rfl hKH.1 hLH hKH.2 }
  left_inv T := by
    ext K H
    exact ⟨fun ⟨hKH, hrel⟩ ↦ (quotientProj_rel_iff_of_le hG T hKH).mp hrel,
      fun hrel ↦ ⟨T.le_of_rel hrel, (quotientProj_rel_iff_of_le hG T (T.le_of_rel hrel)).mpr hrel⟩⟩
  right_inv T := by
    apply Subtype.ext; ext c₁ c₂
    refine ⟨fun ⟨_, _, h₁, h₂, hrel⟩ ↦ h₁ ▸ h₂ ▸ hrel.2, fun hrel ↦ ?_⟩
    obtain ⟨K, H, rfl, rfl, hKH⟩ := T.1.le_of_rel hrel; exact ⟨K, H, rfl, rfl, hKH, hrel⟩
  map_rel_iff' := quotientProj_le_iff hG

@[simp]
theorem liftOrderIso_apply_coe (hG : IsLossless G) (T : TransferSystem G) :
    (liftOrderIso hG T : PosetTransferSystem (ConjClass G)) = T.quotientProj hG := rfl

@[simp]
theorem liftOrderIso_symm_apply_rel (hG : IsLossless G)
    (T : {T : PosetTransferSystem (ConjClass G) //
      ∀ ⦃K K' H : Subgroup G⦄,
        T.rel (mkConjClass K) (mkConjClass H) → K ≤ H → K' ≤ H →
          mkConjClass K' = mkConjClass K →
          T.rel (mkConjClass (K ⊓ K')) (mkConjClass H)})
    (K H : Subgroup G) :
    ((liftOrderIso hG).symm T).rel K H ↔
      K ≤ H ∧ T.1.rel (mkConjClass K) (mkConjClass H) := Iff.rfl

/-- Lifting criterion for poset transfer systems on the conjugacy poset of a finite lossless
group. -/
theorem exists_quotientProj_eq_iff (hG : IsLossless G)
    (T : PosetTransferSystem (ConjClass G)) :
    (∃ T_up : TransferSystem G, T_up.quotientProj hG = T) ↔
      ∀ ⦃K K' H : Subgroup G⦄,
        T.rel (mkConjClass K) (mkConjClass H) → K ≤ H → K' ≤ H →
          mkConjClass K' = mkConjClass K →
          T.rel (mkConjClass (K ⊓ K')) (mkConjClass H) := by
  refine ⟨?_, fun hlift ↦ ⟨(liftOrderIso hG).symm ⟨T, hlift⟩, ?_⟩⟩
  · rintro ⟨T_up, rfl⟩; exact (liftOrderIso hG T_up).2
  · exact congrArg Subtype.val ((liftOrderIso hG).apply_symm_apply ⟨T, hlift⟩)

end LosslessLifting

/-! ### 3. Compatibility, Saturation, Cosaturation, and Lesser Simply Paired Systems -/

section Properties

variable {G : Type*} [Group G]

/-- A pair `(T₁, T₂)` of $G$-transfer systems is compatible if `T₁ ≤ T₂` and whenever `B, C ≤ A`
with `B → A` in `T₁` and `B ⊓ C → B` in `T₂`, we have `C → A` in `T₂`. -/
def IsCompatiblePair (T₁ T₂ : TransferSystem G) : Prop :=
  T₁ ≤ T₂ ∧ ∀ ⦃A B C : Subgroup G⦄, B ≤ A → C ≤ A → T₁.rel B A → T₂.rel (B ⊓ C) B → T₂.rel C A

/-- Definitional equation for `TransferSystem.IsCompatiblePair`. -/
theorem isCompatiblePair_def (T₁ T₂ : TransferSystem G) : IsCompatiblePair T₁ T₂ =
    (T₁ ≤ T₂ ∧
      ∀ ⦃A B C : Subgroup G⦄, B ≤ A → C ≤ A → T₁.rel B A → T₂.rel (B ⊓ C) B → T₂.rel C A) :=
  rfl

@[simp, grind =]
theorem isCompatiblePair_iff (T₁ T₂ : TransferSystem G) : IsCompatiblePair T₁ T₂ ↔
    T₁ ≤ T₂ ∧ ∀ ⦃A B C : Subgroup G⦄, B ≤ A → C ≤ A → T₁.rel B A → T₂.rel (B ⊓ C) B → T₂.rel C A :=
  Iff.rfl

/-- A $G$-transfer system `T` is saturated if `L ≤ K ≤ H` and `L → H` in `T` imply `K → H` in
`T`. -/
def IsSaturated (T : TransferSystem G) : Prop :=
  ∀ ⦃L K H : Subgroup G⦄, L ≤ K → K ≤ H → T.rel L H → T.rel K H

/-- Definitional equation for `TransferSystem.IsSaturated`. -/
theorem isSaturated_def (T : TransferSystem G) :
    T.IsSaturated = (∀ ⦃L K H : Subgroup G⦄, L ≤ K → K ≤ H → T.rel L H → T.rel K H) := rfl

@[simp, grind =]
theorem isSaturated_iff (T : TransferSystem G) :
    T.IsSaturated ↔ ∀ ⦃L K H : Subgroup G⦄, L ≤ K → K ≤ H → T.rel L H → T.rel K H := Iff.rfl

/-- The trivial transfer system is saturated. -/
theorem isSaturated_bot : (⊥ : TransferSystem G).IsSaturated := fun _ _ _ hLK hKH hLH ↦ by
  rw [bot_rel] at hLH ⊢; subst hLH; exact le_antisymm hKH hLK

/-- The complete transfer system is saturated. -/
theorem isSaturated_top : (⊤ : TransferSystem G).IsSaturated := fun _ _ _ _ hKH _ ↦ hKH

/-- An arbitrary meet of saturated transfer systems is saturated. -/
theorem isSaturated_sInf {S : Set (TransferSystem G)} (hS : ∀ T ∈ S, T.IsSaturated) :
    (sInf S).IsSaturated := fun _ _ _ hLK hKH hLH ↦ by
  rw [sInf_rel] at hLH ⊢; exact ⟨hKH, fun T hT ↦ hS T hT hLK hKH (hLH.2 T hT)⟩

/-- The saturated hull of `T`: the smallest saturated $G$-transfer system containing `T`. -/
def saturatedHull (T : TransferSystem G) : TransferSystem G :=
  sInf {S : TransferSystem G | T ≤ S ∧ S.IsSaturated}

/-- Definitional equation for `TransferSystem.saturatedHull`. -/
theorem saturatedHull_def (T : TransferSystem G) :
    T.saturatedHull = sInf {S : TransferSystem G | T ≤ S ∧ S.IsSaturated} := rfl

private def satClosure (T : TransferSystem G) : TransferSystem G where
  rel K H := K ≤ H ∧ ∃ L ≤ K, T.rel L H
  le_of_rel h := h.1
  refl H := ⟨le_rfl, H, le_rfl, T.refl H⟩
  trans := fun ⟨h₁₂, _, hL₁, hL₁K₂⟩ ⟨h₂₃, _, hL₂, hL₂K₃⟩ ↦
    ⟨h₁₂.trans h₂₃, _, inf_le_left.trans hL₁, T.trans (T.restrict hL₁K₂ hL₂) hL₂K₃⟩
  restrict := fun ⟨_, _, hLK, hLH⟩ hMH ↦
    ⟨inf_le_right, _, inf_le_inf_right _ hLK, T.restrict hLH hMH⟩
  conj := fun g ⟨hKH, _, hLK, hLH⟩ ↦
    ⟨Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hKH, _,
      Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hLK, T.conj g hLH⟩

/-- Explicit edge characterization of `saturatedHull T`. -/
theorem saturatedHull_rel_iff (T : TransferSystem G) (K H : Subgroup G) :
    T.saturatedHull.rel K H ↔ K ≤ H ∧ ∃ L ≤ K, T.rel L H := by
  have hle : T.saturatedHull ≤ satClosure T := sInf_le
    ⟨fun _ _ hAB ↦ ⟨T.le_of_rel hAB, _, le_rfl, hAB⟩,
     fun _ _ _ hLK' hKH' ⟨_, M, hML, hMH'⟩ ↦ ⟨hKH', M, hML.trans hLK', hMH'⟩⟩
  have hge : satClosure T ≤ T.saturatedHull := fun _ _ ⟨hAB, L, hLA, hLB⟩ ↦ by
    rw [saturatedHull_def, sInf_rel]; exact ⟨hAB, fun _ hS ↦ hS.2 hLA hAB (hS.1 L _ hLB)⟩
  exact ⟨fun h ↦ hle K H h, fun h ↦ hge K H h⟩

/-- The saturated hull of `T` is saturated. -/
theorem isSaturated_saturatedHull (T : TransferSystem G) : T.saturatedHull.IsSaturated :=
  isSaturated_sInf fun _ hS ↦ hS.2

/-- Every transfer system is contained in its saturated hull. -/
theorem le_saturatedHull (T : TransferSystem G) : T ≤ T.saturatedHull := le_sInf fun _ hS ↦ hS.1

/-- The saturated hull of `T` is minimal among saturated transfer systems containing `T`. -/
theorem saturatedHull_minimal {T S : TransferSystem G} (hTS : T ≤ S) (hS : S.IsSaturated) :
    T.saturatedHull ≤ S := sInf_le ⟨hTS, hS⟩

/-- If `(T₁, T₂)` is a compatible pair, then `T₁.saturatedHull ≤ T₂`. -/
theorem IsCompatiblePair.saturatedHull_le {T₁ T₂ : TransferSystem G}
    (h : IsCompatiblePair T₁ T₂) : T₁.saturatedHull ≤ T₂ := fun K H hKH ↦ by
  obtain ⟨hKH_le, L, hLK, hLH⟩ := (saturatedHull_rel_iff T₁ K H).mp hKH
  refine h.2 (hLK.trans hKH_le) hKH_le hLH ?_; rw [inf_of_le_left hLK]; exact T₂.refl L

/-- Every transfer system forms a compatible pair with its saturated hull. -/
theorem isCompatiblePair_saturatedHull (T : TransferSystem G) :
    IsCompatiblePair T T.saturatedHull := by
  refine ⟨le_saturatedHull T, fun {A B C} _ hCA hBA hBC ↦ ?_⟩
  obtain ⟨_, L, hLB, hLA_B⟩ := (saturatedHull_rel_iff T (B ⊓ C) B).mp hBC
  exact (saturatedHull_rel_iff T C A).mpr ⟨hCA, L, hLB.trans inf_le_right, T.trans hLA_B hBA⟩

/-- Every transfer system forms a compatible pair with the complete transfer system. -/
theorem isCompatiblePair_top (T : TransferSystem G) : IsCompatiblePair T ⊤ :=
  ⟨le_top, fun {_ _ _} _ hCA _ _ ↦ hCA⟩

/-- A $G$-transfer system is connected if it contains the edge `⊥ → ⊤`. -/
def IsConnected (T : TransferSystem G) : Prop := T.rel ⊥ ⊤

/-- Definitional equation for `TransferSystem.IsConnected`. -/
theorem isConnected_def (T : TransferSystem G) : T.IsConnected = T.rel ⊥ ⊤ := rfl

@[simp, grind =]
theorem isConnected_iff (T : TransferSystem G) : T.IsConnected ↔ T.rel ⊥ ⊤ := Iff.rfl

/-- The saturated hull of a connected transfer system is complete. -/
theorem saturatedHull_eq_top_of_isConnected {T : TransferSystem G} (hT : T.IsConnected) :
    T.saturatedHull = ⊤ := by
  refine le_antisymm le_top fun K H hKH ↦ (saturatedHull_rel_iff T K H).mpr ⟨hKH, ⊥, bot_le, ?_⟩
  simpa only [bot_inf_eq] using T.restrict hT le_top

/-- A $G$-transfer system `T` is lesser simply paired (LSP) if the only transfer systems
compatible with `T` are `T.saturatedHull` and `⊤`. -/
def IsLesserSimplyPaired (T : TransferSystem G) : Prop :=
  ∀ T' : TransferSystem G, IsCompatiblePair T T' → T' = T.saturatedHull ∨ T' = ⊤

/-- Definitional equation for `TransferSystem.IsLesserSimplyPaired`. -/
theorem isLesserSimplyPaired_def (T : TransferSystem G) : T.IsLesserSimplyPaired =
    (∀ T' : TransferSystem G, IsCompatiblePair T T' → T' = T.saturatedHull ∨ T' = ⊤) := rfl

/-- Characterization of `TransferSystem.IsLesserSimplyPaired`. -/
theorem isLesserSimplyPaired_iff (T : TransferSystem G) : T.IsLesserSimplyPaired ↔
    ∀ T' : TransferSystem G, IsCompatiblePair T T' → T' = T.saturatedHull ∨ T' = ⊤ := Iff.rfl

/-- Every connected $G$-transfer system is lesser simply paired. -/
theorem isLesserSimplyPaired_of_isConnected {T : TransferSystem G} (hT : T.IsConnected) :
    T.IsLesserSimplyPaired := fun _ hcompat ↦
  Or.inr (le_antisymm le_top ((saturatedHull_eq_top_of_isConnected hT) ▸ hcompat.saturatedHull_le))

/-- A $G$-transfer system is cosaturated if it admits a minimal generating set consisting solely
of edges into `⊤`. -/
def IsCosaturated (T : TransferSystem G) : Prop :=
  ∃ S : Set (Subgroup G × Subgroup G), T.IsMinimalGeneratingSet S ∧ ∀ p ∈ S, p.2 = ⊤

/-- Definitional equation for `TransferSystem.IsCosaturated`. -/
theorem isCosaturated_def (T : TransferSystem G) : T.IsCosaturated =
    (∃ S : Set (Subgroup G × Subgroup G), T.IsMinimalGeneratingSet S ∧ ∀ p ∈ S, p.2 = ⊤) := rfl

/-- Characterization of `TransferSystem.IsCosaturated`. -/
theorem isCosaturated_iff (T : TransferSystem G) : T.IsCosaturated ↔
    ∃ S : Set (Subgroup G × Subgroup G), T.IsMinimalGeneratingSet S ∧ ∀ p ∈ S, p.2 = ⊤ := Iff.rfl

/-- On a finite group, `T` is cosaturated if and only if it is generated by its edges into
`⊤`. -/
theorem isCosaturated_iff_eq_generate_top [Finite G] (T : TransferSystem G) :
    T.IsCosaturated ↔ T = generate {p : Subgroup G × Subgroup G | p.2 = ⊤ ∧ T.rel p.1 ⊤} := by
  let E : Set (Subgroup G × Subgroup G) := {p | p.2 = ⊤ ∧ T.rel p.1 ⊤}
  constructor
  · rintro ⟨S, hS_min, hS_top⟩
    have hSE : S ⊆ E := fun p hp ↦
      ⟨hS_top p hp, (hS_top p hp) ▸ (hS_min.2.1 ▸ rel_generate_of_mem hp (hS_min.1 p hp))⟩
    have hle : generate S ≤ generate E := generate_mono hSE
    rw [hS_min.2.1] at hle
    exact le_antisymm hle (generate_le_iff.mpr fun p hp _ ↦ hp.1 ▸ hp.2)
  · intro hT
    obtain ⟨S, hSE, hS_min⟩ :=
      exists_isMinimalGeneratingSet_subset (fun p hp ↦ hp.1 ▸ le_top) hT.symm
    exact ⟨S, hS_min, fun p hp ↦ (hSE hp).1⟩

/-- A $G$-transfer system is bisaturated if it is both saturated and cosaturated. -/
def IsBisaturated (T : TransferSystem G) : Prop := T.IsSaturated ∧ T.IsCosaturated

/-- Definitional equation for `TransferSystem.IsBisaturated`. -/
theorem isBisaturated_def (T : TransferSystem G) :
    T.IsBisaturated = (T.IsSaturated ∧ T.IsCosaturated) := rfl

@[simp, grind =]
theorem isBisaturated_iff (T : TransferSystem G) :
    T.IsBisaturated ↔ T.IsSaturated ∧ T.IsCosaturated := Iff.rfl

end Properties

end TransferSystem

end Papers.arxiv_2511_13439
