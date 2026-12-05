module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Mukherjee, Pritam Chandra Pramanik,
   "Combinatorial degree version of a generalized $\mathbb{Z}_p$-Tucker's lemma with a
   combinatorial proof", arXiv:2511.10319v1, https://arxiv.org/abs/2511.10319v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10319.PseudomanifoldJoin

import Mathlib.Data.Finset.Grade

/-!
# Join Discrete Vector Field Construction (Proposition `p4.12`)

Constructs the five-step discrete vector field `W = W₁ ∪ W₂ ∪ W₃ ∪ W₄ ∪ W₅` on the simplicial
join `K.join L` from gradient discrete vector fields `VK` on `K` (critical simplices `γ₁`, `γ₂`)
and `VL` on `L` (critical simplices `δ₁`, `δ₂`), proves uniqueness of partners across the five
pairing strata, and characterizes its two critical simplices `∅ ⊔ δ₁` and `γ₂ ⊔ δ₂`.

## Source correspondence

- `Hopf-trace_JV_.tex`: Steps 1–5 of the proof of Proposition
  `p4.12` (L988–1009).
-/

public section

open Finset TauCeti PreAbstractSimplicialComplex

namespace Papers.arxiv_2511_10319

section JoinVectorField

private lemma ssubset_disjSum_of_card_add_one {α β : Type*}
    {a b : Finset (α ⊕ β)} (hsub : a ⊆ b) (hcard : a.card + 1 = b.card) : a ⋖ b := by
  classical
  rw [Finset.covBy_iff_exists_insert]
  obtain ⟨x, hxb, hxa⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun h ↦ by rw [h] at hcard; omega⟩)
  refine ⟨x, hxa, Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hxb, hsub⟩) ?_⟩
  rw [Finset.card_insert_of_notMem hxa]
  omega

/-- Step 1 pairs `W₁ = {(σ ⊔ ∅, σ ⊔ δ₁) : σ = ∅ ∨ σ ∈ K}` on `K.join L`. -/
def joinW₁ {α β : Type*} (K : AbstractSimplicialComplex α) (δ₁ : Finset β) :
    Set (Finset (α ⊕ β) × Finset (α ⊕ β)) :=
  {p | ∃ σ : Finset α, (σ = ∅ ∨ σ ∈ K) ∧ p = (σ.disjSum ∅, σ.disjSum δ₁)}

/-- Step 2 pairs `W₂ = {(∅ ⊔ τ, ∅ ⊔ V_L(τ)) : τ ≠ ∅, τ ∈ U^(V_L)}` on `K.join L`. -/
def joinW₂ {α β : Type*} {L : AbstractSimplicialComplex β}
    (VL : L.toPreAbstractSimplicialComplex.FormanVectorField) :
    Set (Finset (α ⊕ β) × Finset (α ⊕ β)) :=
  {p | ∃ τ τ' : Finset β, τ.Nonempty ∧ (τ, τ') ∈ VL.pairs ∧
    p = ((∅ : Finset α).disjSum τ, (∅ : Finset α).disjSum τ')}

/-- Step 3 pairs `W₃ = {(σ ⊔ τ, V_K(σ) ⊔ τ) : σ ≠ ∅, σ ∈ U^(V_K), τ ∈ L, τ ≠ δ₁}`. -/
def joinW₃ {α β : Type*} {K : AbstractSimplicialComplex α} (L : AbstractSimplicialComplex β)
    (VK : K.toPreAbstractSimplicialComplex.FormanVectorField) (δ₁ : Finset β) :
    Set (Finset (α ⊕ β) × Finset (α ⊕ β)) :=
  {p | ∃ (σ σ' : Finset α) (τ : Finset β),
    σ.Nonempty ∧ (σ, σ') ∈ VK.pairs ∧ τ ∈ L ∧ τ ≠ δ₁ ∧ p = (σ.disjSum τ, σ'.disjSum τ)}

/-- Step 4 pairs `W₄ = {(σ ⊔ τ, σ ⊔ V_L(τ)) : σ ∈ Crit^(V_K), τ ≠ ∅, τ ∈ U^(V_L)}`. -/
def joinW₄ {α β : Type*} {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (VK : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (VL : L.toPreAbstractSimplicialComplex.FormanVectorField) :
    Set (Finset (α ⊕ β) × Finset (α ⊕ β)) :=
  {p | ∃ (σ : Finset α) (τ τ' : Finset β),
    VK.IsCritical σ ∧ τ.Nonempty ∧ (τ, τ') ∈ VL.pairs ∧ p = (σ.disjSum τ, σ.disjSum τ')}

/-- Step 5 pair `W₅ = {(∅ ⊔ δ₂, γ₁ ⊔ δ₂)}`. -/
def joinW₅ {α β : Type*} (γ₁ : Finset α) (δ₂ : Finset β) :
    Set (Finset (α ⊕ β) × Finset (α ⊕ β)) :=
  {((∅ : Finset α).disjSum δ₂, γ₁.disjSum δ₂)}

/-- Combined pairing set `W₁ ∪ W₂ ∪ W₃ ∪ W₄ ∪ W₅` on `K.join L`. -/
def joinPairSet {α β : Type*} {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (VK : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (VL : L.toPreAbstractSimplicialComplex.FormanVectorField)
    (γ₁ : Finset α) (δ₁ δ₂ : Finset β) : Set (Finset (α ⊕ β) × Finset (α ⊕ β)) :=
  joinW₁ K δ₁ ∪ joinW₂ VL ∪ joinW₃ L VK δ₁ ∪ joinW₄ VK VL ∪ joinW₅ γ₁ δ₂

@[simp]
theorem mem_joinW₁_iff {α β : Type*} {K : AbstractSimplicialComplex α} {δ₁ : Finset β}
    {p : Finset (α ⊕ β) × Finset (α ⊕ β)} :
    p ∈ joinW₁ K δ₁ ↔ ∃ σ : Finset α, (σ = ∅ ∨ σ ∈ K) ∧ p = (σ.disjSum ∅, σ.disjSum δ₁) :=
  Iff.rfl

@[simp]
theorem mem_joinW₂_iff {α β : Type*} {L : AbstractSimplicialComplex β}
    {VL : L.toPreAbstractSimplicialComplex.FormanVectorField}
    {p : Finset (α ⊕ β) × Finset (α ⊕ β)} :
    p ∈ joinW₂ (α := α) VL ↔
      ∃ τ τ' : Finset β, τ.Nonempty ∧ (τ, τ') ∈ VL.pairs ∧
        p = ((∅ : Finset α).disjSum τ, (∅ : Finset α).disjSum τ') :=
  Iff.rfl

@[simp]
theorem mem_joinW₃_iff {α β : Type*} {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} {VK : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {δ₁ : Finset β} {p : Finset (α ⊕ β) × Finset (α ⊕ β)} :
    p ∈ joinW₃ L VK δ₁ ↔
      ∃ (σ σ' : Finset α) (τ : Finset β),
        σ.Nonempty ∧ (σ, σ') ∈ VK.pairs ∧ τ ∈ L ∧ τ ≠ δ₁ ∧ p = (σ.disjSum τ, σ'.disjSum τ) :=
  Iff.rfl

@[simp]
theorem mem_joinW₄_iff {α β : Type*} {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β}
    {VK : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {VL : L.toPreAbstractSimplicialComplex.FormanVectorField}
    {p : Finset (α ⊕ β) × Finset (α ⊕ β)} :
    p ∈ joinW₄ VK VL ↔
      ∃ (σ : Finset α) (τ τ' : Finset β),
        VK.IsCritical σ ∧ τ.Nonempty ∧ (τ, τ') ∈ VL.pairs ∧ p = (σ.disjSum τ, σ.disjSum τ') :=
  Iff.rfl

@[simp]
theorem mem_joinW₅_iff {α β : Type*} {γ₁ : Finset α} {δ₂ : Finset β}
    {p : Finset (α ⊕ β) × Finset (α ⊕ β)} :
    p ∈ joinW₅ γ₁ δ₂ ↔ p = ((∅ : Finset α).disjSum δ₂, γ₁.disjSum δ₂) :=
  Iff.rfl

theorem mem_joinPairSet_iff {α β : Type*} {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β}
    {VK : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {VL : L.toPreAbstractSimplicialComplex.FormanVectorField}
    {γ₁ : Finset α} {δ₁ δ₂ : Finset β} {p : Finset (α ⊕ β) × Finset (α ⊕ β)} :
    p ∈ joinPairSet VK VL γ₁ δ₁ δ₂ ↔
      p ∈ joinW₁ K δ₁ ∨ p ∈ joinW₂ VL ∨ p ∈ joinW₃ L VK δ₁ ∨
        p ∈ joinW₄ VK VL ∨ p ∈ joinW₅ γ₁ δ₂ := by
  simp only [joinPairSet, Set.mem_union, or_assoc]

private lemma joinPairSet_mem_join {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {VK : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {VL : L.toPreAbstractSimplicialComplex.FormanVectorField}
    {γ₁ : Finset α} {δ₁ δ₂ : Finset β}
    (hγ₁K : γ₁ ∈ K) (hγ₁c : γ₁.card = 1) (hδ₁L : δ₁ ∈ L) (hδ₁c : δ₁.card = 1)
    (hδ₂L : δ₂ ∈ L) {a b : Finset (α ⊕ β)} (hab : (a, b) ∈ joinPairSet VK VL γ₁ δ₁ δ₂) :
    b ∈ K.join L ∧ (a = ∅ ∨ a ∈ K.join L) ∧ a ⋖ b := by
  have hδ₁_ne_empty : δ₁ ≠ ∅ := (Finset.card_ne_zero.mp (by omega)).ne_empty
  rcases hab with (((h1 | h2) | h3) | h4) | h5
  · obtain ⟨σ, hσ, heq⟩ := h1; cases heq
    have hb : σ.disjSum δ₁ ∈ K.join L :=
      AbstractSimplicialComplex.disjSum_mem_join_iff.mpr
        ⟨Or.inr (Finset.nonempty_iff_ne_empty.mpr hδ₁_ne_empty), hσ, Or.inr hδ₁L⟩
    have ha : σ.disjSum (∅ : Finset β) = ∅ ∨ σ.disjSum (∅ : Finset β) ∈ K.join L := by
      rcases hσ with rfl | hσK
      · exact Or.inl (by simp)
      · exact Or.inr (by
          rw [Finset.disjSum_empty]
          exact AbstractSimplicialComplex.map_inl_mem_join hσK)
    exact ⟨hb, ha, ssubset_disjSum_of_card_add_one
      (Finset.disjSum_mono Finset.Subset.rfl (Finset.empty_subset _)) (by simp [hδ₁c])⟩
  · obtain ⟨τ, τ', hτne, hτVL, heq⟩ := h2; cases heq
    have hb : (∅ : Finset α).disjSum τ' ∈ K.join L := by
      rw [Finset.empty_disjSum]
      exact AbstractSimplicialComplex.map_inr_mem_join (VL.upper_mem hτVL)
    have ha : (∅ : Finset α).disjSum τ ∈ K.join L := by
      rw [Finset.empty_disjSum]
      exact AbstractSimplicialComplex.map_inr_mem_join (VL.lower_mem_of_nonempty hτVL hτne)
    exact ⟨hb, Or.inr ha, ssubset_disjSum_of_card_add_one
      (Finset.disjSum_mono Finset.Subset.rfl (VL.ssubset_of_mem hτVL).subset)
      (by simp [VL.card_add_one_of_mem hτVL])⟩
  · obtain ⟨σ, σ', τ, hσne, hσVK, hτL, _, heq⟩ := h3; cases heq
    exact ⟨AbstractSimplicialComplex.disjSum_mem_join (VK.upper_mem hσVK) hτL,
      Or.inr (AbstractSimplicialComplex.disjSum_mem_join (VK.lower_mem_of_nonempty hσVK hσne) hτL),
      ssubset_disjSum_of_card_add_one
        (Finset.disjSum_mono (VK.ssubset_of_mem hσVK).subset Finset.Subset.rfl)
        (by simp only [Finset.card_disjSum, ← VK.card_add_one_of_mem hσVK]; omega)⟩
  · obtain ⟨σ, τ, τ', hσcrit, hτne, hτVL, heq⟩ := h4; cases heq
    exact ⟨AbstractSimplicialComplex.disjSum_mem_join hσcrit.1 (VL.upper_mem hτVL),
      Or.inr (AbstractSimplicialComplex.disjSum_mem_join hσcrit.1
        (VL.lower_mem_of_nonempty hτVL hτne)),
      ssubset_disjSum_of_card_add_one
        (Finset.disjSum_mono Finset.Subset.rfl (VL.ssubset_of_mem hτVL).subset)
        (by simp only [Finset.card_disjSum, ← VL.card_add_one_of_mem hτVL]; omega)⟩
  · cases h5
    have ha : (∅ : Finset α).disjSum δ₂ ∈ K.join L := by
      rw [Finset.empty_disjSum]; exact AbstractSimplicialComplex.map_inr_mem_join hδ₂L
    exact ⟨AbstractSimplicialComplex.disjSum_mem_join hγ₁K hδ₂L, Or.inr ha,
      ssubset_disjSum_of_card_add_one
        (Finset.disjSum_mono (Finset.empty_subset _) Finset.Subset.rfl)
        (by simp [hγ₁c]; omega)⟩

/-- Every pair `(a, b) ∈ joinPairSet VK VL γ₁ δ₁ δ₂` has unique left/right partner and disjoint
source/target components across all five strata. -/
theorem joinPairSet_partner {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {VK : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {VL : L.toPreAbstractSimplicialComplex.FormanVectorField}
    {γ₁ γ₂ : Finset α} {δ₁ δ₂ : Finset β}
    (hγ₁c : γ₁.card = 1) (hδ₁c : δ₁.card = 1) (hδ₂_ne_empty : δ₂ ≠ ∅) (hδne : δ₁ ≠ δ₂)
    (hVKcrit : ∀ σ, VK.IsCritical σ ↔ σ = γ₁ ∨ σ = γ₂)
    (hVLcrit : ∀ τ, VL.IsCritical τ ↔ τ = δ₁ ∨ τ = δ₂)
    {a b : Finset (α ⊕ β)} (hab : (a, b) ∈ joinPairSet VK VL γ₁ δ₁ δ₂) :
    (∀ u, (a, u) ∈ joinPairSet VK VL γ₁ δ₁ δ₂ → u = b) ∧
    (∀ u, (u, b) ∈ joinPairSet VK VL γ₁ δ₁ δ₂ → u = a) ∧
    (∀ u, (b, u) ∈ joinPairSet VK VL γ₁ δ₁ δ₂ → False) ∧
    (∀ u, (u, a) ∈ joinPairSet VK VL γ₁ δ₁ δ₂ → False) := by
  have hγ₁_ne_empty : γ₁ ≠ ∅ := (Finset.card_ne_zero.mp (by omega)).ne_empty
  have hδ₁_ne_empty : δ₁ ≠ ∅ := (Finset.card_ne_zero.mp (by omega)).ne_empty
  have h_not_in_VL_nonempty_of_crit : ∀ {τ τ' : Finset β},
      VL.IsCritical τ → τ'.Nonempty → (τ, τ') ∉ VL.pairs ∧ (τ', τ) ∉ VL.pairs := by
    intro τ τ' hc hne
    rcases hc.2 with hnone | hemp
    · exact ⟨fun h ↦ (hnone τ τ' h).1 rfl, fun h ↦ (hnone τ' τ h).2 rfl⟩
    · exact ⟨fun h ↦ VL.not_paired_both hemp h, fun h ↦ hne.ne_empty (VL.pairDown_unique h hemp)⟩
  have h_not_in_VK_nonempty_of_crit : ∀ {σ σ' : Finset α},
      VK.IsCritical σ → σ'.Nonempty → (σ, σ') ∉ VK.pairs ∧ (σ', σ) ∉ VK.pairs := by
    intro σ σ' hc hne
    rcases hc.2 with hnone | hemp
    · exact ⟨fun h ↦ (hnone σ σ' h).1 rfl, fun h ↦ (hnone σ' σ h).2 rfl⟩
    · exact ⟨fun h ↦ VK.not_paired_both hemp h, fun h ↦ hne.ne_empty (VK.pairDown_unique h hemp)⟩
  have hextract : ∀ ⦃u v : Finset (α ⊕ β)⦄, (u, v) ∈ joinPairSet VK VL γ₁ δ₁ δ₂ →
      (u.toRight = ∅ ∧ v = u.toLeft.disjSum δ₁) ∨
      (u.toLeft = ∅ ∧ u.toRight.Nonempty ∧ (u.toRight, v.toRight) ∈ VL.pairs ∧
        v.toLeft = ∅) ∨
      (u.toLeft.Nonempty ∧ (u.toLeft, v.toLeft) ∈ VK.pairs ∧
        u.toRight ∈ L ∧ u.toRight ≠ δ₁ ∧ v.toRight = u.toRight) ∨
      (VK.IsCritical u.toLeft ∧ u.toRight.Nonempty ∧
        (u.toRight, v.toRight) ∈ VL.pairs ∧ v.toLeft = u.toLeft) ∨
      (u = (∅ : Finset α).disjSum δ₂ ∧ v = γ₁.disjSum δ₂) := by
    intro u v huv
    rcases huv with (((h1 | h2) | h3) | h4) | h5
    · obtain ⟨σ, _, heq⟩ := h1; cases heq
      exact Or.inl ⟨by rw [Finset.toRight_disjSum], by rw [Finset.toLeft_disjSum]⟩
    · obtain ⟨τ, τ', hτne, hτVL, heq⟩ := h2; cases heq
      exact Or.inr (Or.inl ⟨by rw [Finset.toLeft_disjSum], by rwa [Finset.toRight_disjSum],
        by rwa [Finset.toRight_disjSum, Finset.toRight_disjSum], by rw [Finset.toLeft_disjSum]⟩)
    · obtain ⟨σ, σ', τ, hσne, hσVK, hτL, hτδ, heq⟩ := h3; cases heq
      exact Or.inr (Or.inr (Or.inl ⟨by simpa using hσne, by simpa using hσVK,
        by simpa using hτL, by simpa using hτδ, by simp⟩))
    · obtain ⟨σ, τ, τ', hσc, hτne, hτVL, heq⟩ := h4; cases heq
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using hσc, by simpa using hτne,
        by simpa using hτVL, by simp⟩)))
    · cases h5; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hδ₁crit : VL.IsCritical δ₁ := (hVLcrit δ₁).mpr (Or.inl rfl)
  have h_right_unique : ∀ ⦃u₁ v₁ u₂ v₂ : Finset (α ⊕ β)⦄,
      (u₁, v₁) ∈ joinPairSet VK VL γ₁ δ₁ δ₂ → (u₂, v₂) ∈ joinPairSet VK VL γ₁ δ₁ δ₂ →
      v₁ = v₂ → u₁ = u₂ := by
    intro u₁ v₁ u₂ v₂ h1 h2 hv; subst hv
    rcases hextract h1 with ⟨hu1r, hv1⟩ | ⟨hu1l, hne1, hVL1, hv1l⟩ |
        ⟨hne1, hVK1, _, hτδ1, hv1r⟩ | ⟨hc1, hne1, hVL1, hv1l⟩ | ⟨hu1, hv1⟩ <;>
    rcases hextract h2 with ⟨hu2r, hv2⟩ | ⟨hu2l, hne2, hVL2, hv2l⟩ |
        ⟨hne2, hVK2, _, hτδ2, hv2r⟩ | ⟨hc2, hne2, hVL2, hv2l⟩ | ⟨hu2, hv2⟩
    · rw [hv1] at hv2
      rw [← Finset.toLeft_disjSum_toRight (u := u₁),
        ← Finset.toLeft_disjSum_toRight (u := u₂),
        (Finset.disjSum_inj.mp hv2).1, hu1r, hu2r]
    · rw [hv1, Finset.toRight_disjSum] at hVL2
      exact ((h_not_in_VL_nonempty_of_crit hδ₁crit hne2).2 hVL2).elim
    · rw [hv1, Finset.toRight_disjSum] at hv2r; exact (hτδ2 hv2r.symm).elim
    · rw [hv1, Finset.toRight_disjSum] at hVL2
      exact ((h_not_in_VL_nonempty_of_crit hδ₁crit hne2).2 hVL2).elim
    · rw [hv1] at hv2; exact (hδne (Finset.disjSum_inj.mp hv2).2).elim
    · rw [hv2, Finset.toRight_disjSum] at hVL1
      exact ((h_not_in_VL_nonempty_of_crit hδ₁crit hne1).2 hVL1).elim
    · rw [← Finset.toLeft_disjSum_toRight (u := u₁),
        ← Finset.toLeft_disjSum_toRight (u := u₂), hu1l, hu2l, VL.pairDown_unique hVL1 hVL2]
    · rw [hv1l] at hVK2
      have hc := VK.card_add_one_of_mem hVK2; rw [Finset.card_empty] at hc
      exact (hne2.ne_empty (Finset.card_eq_zero.mp (by omega))).elim
    · exact ((K.isRelLowerSet_faces hc2.1).1.ne_empty (hv2l.symm.trans hv1l)).elim
    · rw [hv2, Finset.toRight_disjSum] at hVL1
      exact ((h_not_in_VL_nonempty_of_crit ((hVLcrit δ₂).mpr (Or.inr rfl)) hne1).2 hVL1).elim
    · rw [hv2, Finset.toRight_disjSum] at hv1r; exact (hτδ1 hv1r.symm).elim
    · rw [hv2l] at hVK1
      have hc := VK.card_add_one_of_mem hVK1; rw [Finset.card_empty] at hc
      exact (hne1.ne_empty (Finset.card_eq_zero.mp (by omega))).elim
    · rw [← Finset.toLeft_disjSum_toRight (u := u₁),
        ← Finset.toLeft_disjSum_toRight (u := u₂),
        VK.pairDown_unique hVK1 hVK2, hv1r.symm.trans hv2r]
    · rw [hv2l] at hVK1; exact ((h_not_in_VK_nonempty_of_crit hc2 hne1).2 hVK1).elim
    · have hv1l : v₁.toLeft = γ₁ := by rw [hv2, Finset.toLeft_disjSum]
      rw [hv1l] at hVK1
      exact ((h_not_in_VK_nonempty_of_crit ((hVKcrit γ₁).mpr (Or.inl rfl)) hne1).2 hVK1).elim
    · rw [hv2, Finset.toRight_disjSum] at hVL1
      exact ((h_not_in_VL_nonempty_of_crit hδ₁crit hne1).2 hVL1).elim
    · exact ((K.isRelLowerSet_faces hc1.1).1.ne_empty (hv1l.symm.trans hv2l)).elim
    · rw [hv1l] at hVK2; exact ((h_not_in_VK_nonempty_of_crit hc1 hne2).2 hVK2).elim
    · rw [← Finset.toLeft_disjSum_toRight (u := u₁),
        ← Finset.toLeft_disjSum_toRight (u := u₂),
        hv1l.symm.trans hv2l, VL.pairDown_unique hVL1 hVL2]
    · rw [hv2, Finset.toRight_disjSum] at hVL1
      exact ((h_not_in_VL_nonempty_of_crit ((hVLcrit δ₂).mpr (Or.inr rfl)) hne1).2 hVL1).elim
    · rw [hv2] at hv1; exact (hδne (Finset.disjSum_inj.mp hv1).2).elim
    · rw [hv1, Finset.toRight_disjSum] at hVL2
      exact ((h_not_in_VL_nonempty_of_crit ((hVLcrit δ₂).mpr (Or.inr rfl)) hne2).2 hVL2).elim
    · have hv1l : v₁.toLeft = γ₁ := by rw [hv1, Finset.toLeft_disjSum]
      rw [hv1l] at hVK2
      exact ((h_not_in_VK_nonempty_of_crit ((hVKcrit γ₁).mpr (Or.inl rfl)) hne2).2 hVK2).elim
    · rw [hv1, Finset.toRight_disjSum] at hVL2
      exact ((h_not_in_VL_nonempty_of_crit ((hVLcrit δ₂).mpr (Or.inr rfl)) hne2).2 hVL2).elim
    · exact hu1.trans hu2.symm
  have h_left_unique : ∀ ⦃u₁ v₁ u₂ v₂ : Finset (α ⊕ β)⦄,
      (u₁, v₁) ∈ joinPairSet VK VL γ₁ δ₁ δ₂ → (u₂, v₂) ∈ joinPairSet VK VL γ₁ δ₁ δ₂ →
      u₁ = u₂ → v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ h1 h2 hu; subst hu
    rcases hextract h1 with ⟨hu1r, hv1⟩ | ⟨hu1l, hne1, hVL1, hv1l⟩ |
        ⟨hne1, hVK1, hL1, _, hv1r⟩ | ⟨hc1, hne1, hVL1, hv1l⟩ | ⟨hu1, hv1⟩ <;>
    rcases hextract h2 with ⟨hu2r, hv2⟩ | ⟨hu2l, hne2, hVL2, hv2l⟩ |
        ⟨hne2, hVK2, hL2, _, hv2r⟩ | ⟨hc2, hne2, hVL2, hv2l⟩ | ⟨hu2, hv2⟩
    · exact hv1.trans hv2.symm
    · exact (hne2.ne_empty hu1r).elim
    · exact ((L.isRelLowerSet_faces hL2).1.ne_empty hu1r).elim
    · exact (hne2.ne_empty hu1r).elim
    · rw [hu2, Finset.toRight_disjSum] at hu1r; exact (hδ₂_ne_empty hu1r).elim
    · exact (hne1.ne_empty hu2r).elim
    · rw [← Finset.toLeft_disjSum_toRight (u := v₁),
        ← Finset.toLeft_disjSum_toRight (u := v₂), hv1l, hv2l, VL.pairUp_unique hVL1 hVL2]
    · exact (hne2.ne_empty hu1l).elim
    · exact ((K.isRelLowerSet_faces hc2.1).1.ne_empty hu1l).elim
    · rw [hu2, Finset.toRight_disjSum] at hVL1
      exact ((h_not_in_VL_nonempty_of_crit ((hVLcrit δ₂).mpr (Or.inr rfl))
        (L.isRelLowerSet_faces (VL.upper_mem hVL1)).1).1 hVL1).elim
    · exact ((L.isRelLowerSet_faces hL1).1.ne_empty hu2r).elim
    · exact (hne1.ne_empty hu2l).elim
    · rw [← Finset.toLeft_disjSum_toRight (u := v₁),
        ← Finset.toLeft_disjSum_toRight (u := v₂), VK.pairUp_unique hVK1 hVK2, hv1r, hv2r]
    · exact ((h_not_in_VK_nonempty_of_crit hc2
        (K.isRelLowerSet_faces (VK.upper_mem hVK1)).1).1 hVK1).elim
    · rw [hu2, Finset.toLeft_disjSum] at hne1; exact (Finset.not_nonempty_empty hne1).elim
    · exact (hne1.ne_empty hu2r).elim
    · exact ((K.isRelLowerSet_faces hc1.1).1.ne_empty hu2l).elim
    · exact ((h_not_in_VK_nonempty_of_crit hc1
        (K.isRelLowerSet_faces (VK.upper_mem hVK2)).1).1 hVK2).elim
    · rw [← Finset.toLeft_disjSum_toRight (u := v₁),
        ← Finset.toLeft_disjSum_toRight (u := v₂), hv1l, hv2l, VL.pairUp_unique hVL1 hVL2]
    · rw [hu2, Finset.toRight_disjSum] at hVL1
      exact ((h_not_in_VL_nonempty_of_crit ((hVLcrit δ₂).mpr (Or.inr rfl))
        (L.isRelLowerSet_faces (VL.upper_mem hVL1)).1).1 hVL1).elim
    · rw [hu1, Finset.toRight_disjSum] at hu2r; exact (hδ₂_ne_empty hu2r).elim
    · rw [hu1, Finset.toRight_disjSum] at hVL2
      exact ((h_not_in_VL_nonempty_of_crit ((hVLcrit δ₂).mpr (Or.inr rfl))
        (L.isRelLowerSet_faces (VL.upper_mem hVL2)).1).1 hVL2).elim
    · rw [hu1, Finset.toLeft_disjSum] at hne2; exact (Finset.not_nonempty_empty hne2).elim
    · rw [hu1, Finset.toRight_disjSum] at hVL2
      exact ((h_not_in_VL_nonempty_of_crit ((hVLcrit δ₂).mpr (Or.inr rfl))
        (L.isRelLowerSet_faces (VL.upper_mem hVL2)).1).1 hVL2).elim
    · exact hv1.trans hv2.symm
  have h_cross : ∀ ⦃u₁ v₁ u₂ v₂ : Finset (α ⊕ β)⦄,
      (u₁, v₁) ∈ joinPairSet VK VL γ₁ δ₁ δ₂ → (u₂, v₂) ∈ joinPairSet VK VL γ₁ δ₁ δ₂ →
      u₁ ≠ v₂ := by
    intro u₁ v₁ u₂ v₂ h1 h2 heq; subst heq
    rcases hextract h1 with ⟨hu1r0, _⟩ | ⟨hu1l0, _, hVL1, _⟩ |
        ⟨hne1, hVK1, _, hτδ1, _⟩ | ⟨hc1, _, hVL1, _⟩ | ⟨hu1, _⟩ <;>
    rcases hextract h2 with ⟨_, hv2⟩ | ⟨_, hne2, hVL2, hv2l⟩ |
        ⟨hne2, hVK2, _, _, hv2r⟩ | ⟨hc2, hne2, hVL2, hv2l⟩ | ⟨_, hv2⟩
    · rw [hv2, Finset.toRight_disjSum] at hu1r0; exact hδ₁_ne_empty hu1r0
    · exact (L.isRelLowerSet_faces (VL.upper_mem hVL2)).1.ne_empty hu1r0
    · rw [hv2r] at hu1r0; exact (L.isRelLowerSet_faces ‹_›).1.ne_empty hu1r0
    · exact (L.isRelLowerSet_faces (VL.upper_mem hVL2)).1.ne_empty hu1r0
    · rw [hv2, Finset.toRight_disjSum] at hu1r0; exact hδ₂_ne_empty hu1r0
    · rw [hv2, Finset.toRight_disjSum] at hVL1
      exact (h_not_in_VL_nonempty_of_crit hδ₁crit
        (L.isRelLowerSet_faces (VL.upper_mem hVL1)).1).1 hVL1
    · exact VL.not_paired_both hVL2 hVL1
    · rw [hu1l0] at hVK2
      have hc := VK.card_add_one_of_mem hVK2; rw [Finset.card_empty] at hc
      exact (hne2.ne_empty (Finset.card_eq_zero.mp (by omega))).elim
    · exact VL.not_paired_both hVL2 hVL1
    · rw [hv2, Finset.toRight_disjSum] at hVL1
      exact (h_not_in_VL_nonempty_of_crit ((hVLcrit δ₂).mpr (Or.inr rfl))
        (L.isRelLowerSet_faces (VL.upper_mem hVL1)).1).1 hVL1
    · rw [hv2, Finset.toRight_disjSum] at hτδ1; exact hτδ1 rfl
    · rw [hv2l] at hne1; exact Finset.not_nonempty_empty hne1
    · exact VK.not_paired_both hVK2 hVK1
    · rw [hv2l] at hVK1
      exact (h_not_in_VK_nonempty_of_crit hc2
        (K.isRelLowerSet_faces (VK.upper_mem hVK1)).1).1 hVK1
    · have hu1l : u₁.toLeft = γ₁ := by rw [hv2, Finset.toLeft_disjSum]
      rw [hu1l] at hVK1
      exact (h_not_in_VK_nonempty_of_crit ((hVKcrit γ₁).mpr (Or.inl rfl))
        (K.isRelLowerSet_faces (VK.upper_mem hVK1)).1).1 hVK1
    · rw [hv2, Finset.toRight_disjSum] at hVL1
      exact (h_not_in_VL_nonempty_of_crit hδ₁crit
        (L.isRelLowerSet_faces (VL.upper_mem hVL1)).1).1 hVL1
    · exact VL.not_paired_both hVL2 hVL1
    · exact (h_not_in_VK_nonempty_of_crit hc1 hne2).2 hVK2
    · exact VL.not_paired_both hVL2 hVL1
    · rw [hv2, Finset.toRight_disjSum] at hVL1
      exact (h_not_in_VL_nonempty_of_crit ((hVLcrit δ₂).mpr (Or.inr rfl))
        (L.isRelLowerSet_faces (VL.upper_mem hVL1)).1).1 hVL1
    · rw [hu1] at hv2; exact hδne (Finset.disjSum_inj.mp hv2).2.symm
    · rw [hu1, Finset.toRight_disjSum] at hVL2
      exact (h_not_in_VL_nonempty_of_crit ((hVLcrit δ₂).mpr (Or.inr rfl)) hne2).2 hVL2
    · rw [hu1, Finset.toLeft_disjSum] at hVK2
      have hc := VK.card_add_one_of_mem hVK2; rw [Finset.card_empty] at hc; omega
    · rw [hu1, Finset.toRight_disjSum] at hVL2
      exact (h_not_in_VL_nonempty_of_crit ((hVLcrit δ₂).mpr (Or.inr rfl)) hne2).2 hVL2
    · rw [hu1] at hv2; exact hγ₁_ne_empty (Finset.disjSum_inj.mp hv2).1.symm
  exact ⟨fun u hu ↦ (h_left_unique hab hu rfl).symm,
    fun u hu ↦ (h_right_unique hab hu rfl).symm,
    fun u hu ↦ h_cross hu hab rfl,
    fun u hu ↦ h_cross hab hu rfl⟩

/-- The five-step discrete vector field `W = W₁ ∪ W₂ ∪ W₃ ∪ W₄ ∪ W₅` on `K.join L`. -/
def joinVectorField {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (VK : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (VL : L.toPreAbstractSimplicialComplex.FormanVectorField)
    {γ₁ γ₂ : Finset α} {δ₁ δ₂ : Finset β}
    (hγ₁c : γ₁.card = 1) (hδ₁c : δ₁.card = 1) (hδ₂_ne_empty : δ₂ ≠ ∅) (hδne : δ₁ ≠ δ₂)
    (hVKcrit : ∀ σ, VK.IsCritical σ ↔ σ = γ₁ ∨ σ = γ₂)
    (hVLcrit : ∀ τ, VL.IsCritical τ ↔ τ = δ₁ ∨ τ = δ₂) :
    (K.join L).toPreAbstractSimplicialComplex.FormanVectorField where
  pairs := joinPairSet VK VL γ₁ δ₁ δ₂
  upper_mem _ _ h :=
    (joinPairSet_mem_join ((hVKcrit γ₁).mpr (Or.inl rfl)).1 hγ₁c
      ((hVLcrit δ₁).mpr (Or.inl rfl)).1 hδ₁c ((hVLcrit δ₂).mpr (Or.inr rfl)).1 h).1
  lower_mem_or_empty _ _ h :=
    (joinPairSet_mem_join ((hVKcrit γ₁).mpr (Or.inl rfl)).1 hγ₁c
      ((hVLcrit δ₁).mpr (Or.inl rfl)).1 hδ₁c ((hVLcrit δ₂).mpr (Or.inr rfl)).1 h).2.1
  covBy _ _ h :=
    (joinPairSet_mem_join ((hVKcrit γ₁).mpr (Or.inl rfl)).1 hγ₁c
      ((hVLcrit δ₁).mpr (Or.inl rfl)).1 hδ₁c ((hVLcrit δ₂).mpr (Or.inr rfl)).1 h).2.2
  disjoint_pairs a₁ b₁ a₂ b₂ h1 h2 hne := by
    have hp1 := joinPairSet_partner hγ₁c hδ₁c hδ₂_ne_empty hδne hVKcrit hVLcrit h1
    have hp2 := joinPairSet_partner hγ₁c hδ₁c hδ₂_ne_empty hδne hVKcrit hVLcrit h2
    exact ⟨fun ha ↦ hne (Prod.ext ha (hp1.1 b₂ (ha ▸ h2)).symm),
      fun hab ↦ hp2.2.2.1 b₁ (hab ▸ h1),
      fun hba ↦ hp1.2.2.1 b₂ (hba ▸ h2),
      fun hb ↦ hne (Prod.ext (hp1.2.1 a₂ (hb ▸ h2)).symm hb)⟩

/-- Pair membership characterization for `joinVectorField`. -/
@[simp]
theorem mem_joinVectorField_pairs_iff {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {VK : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {VL : L.toPreAbstractSimplicialComplex.FormanVectorField}
    {γ₁ γ₂ : Finset α} {δ₁ δ₂ : Finset β}
    (hγ₁c : γ₁.card = 1) (hδ₁c : δ₁.card = 1) (hδ₂_ne_empty : δ₂ ≠ ∅) (hδne : δ₁ ≠ δ₂)
    (hVKcrit : ∀ σ, VK.IsCritical σ ↔ σ = γ₁ ∨ σ = γ₂)
    (hVLcrit : ∀ τ, VL.IsCritical τ ↔ τ = δ₁ ∨ τ = δ₂)
    {p : Finset (α ⊕ β) × Finset (α ⊕ β)} :
    p ∈ (joinVectorField VK VL hγ₁c hδ₁c hδ₂_ne_empty hδne hVKcrit hVLcrit).pairs ↔
      p ∈ joinPairSet VK VL γ₁ δ₁ δ₂ :=
  Iff.rfl

/-- Critical simplices of `joinVectorField` are precisely `∅ ⊔ δ₁` and `γ₂ ⊔ δ₂`. -/
theorem joinVectorField_isCritical_iff {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {VK : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {VL : L.toPreAbstractSimplicialComplex.FormanVectorField}
    {γ₁ γ₂ : Finset α} {δ₁ δ₂ : Finset β}
    (hγ₁c : γ₁.card = 1) (hγ₂_ne_empty : γ₂ ≠ ∅) (hγne : γ₁ ≠ γ₂)
    (hδ₁c : δ₁.card = 1) (hδ₂_ne_empty : δ₂ ≠ ∅) (hδne : δ₁ ≠ δ₂)
    (hVKcrit : ∀ σ, VK.IsCritical σ ↔ σ = γ₁ ∨ σ = γ₂)
    (hVLcrit : ∀ τ, VL.IsCritical τ ↔ τ = δ₁ ∨ τ = δ₂)
    (ω : Finset (α ⊕ β)) :
    (joinVectorField VK VL hγ₁c hδ₁c hδ₂_ne_empty hδne hVKcrit hVLcrit).IsCritical ω ↔
      ω = (∅ : Finset α).disjSum δ₁ ∨ ω = γ₂.disjSum δ₂ := by
  classical
  have hγ₂K : γ₂ ∈ K := ((hVKcrit γ₂).mpr (Or.inr rfl)).1
  have hδ₁L : δ₁ ∈ L := ((hVLcrit δ₁).mpr (Or.inl rfl)).1
  have hδ₂L : δ₂ ∈ L := ((hVLcrit δ₂).mpr (Or.inr rfl)).1
  let W := joinVectorField VK VL hγ₁c hδ₁c hδ₂_ne_empty hδne hVKcrit hVLcrit
  let pairsSet := joinPairSet VK VL γ₁ δ₁ δ₂
  have hpartner := fun {a b} (hab : (a, b) ∈ pairsSet) ↦
    joinPairSet_partner hγ₁c hδ₁c hδ₂_ne_empty hδne hVKcrit hVLcrit hab
  rw [FormanVectorField.isCritical_def]
  constructor
  · rintro ⟨hωmem, hnone | hemp⟩
    · obtain ⟨_, hl, hr⟩ := AbstractSimplicialComplex.mem_join_iff.mp hωmem
      by_cases hr0 : ω.toRight = ∅
      · exfalso
        have hmemW₁ : (ω.toLeft.disjSum (∅ : Finset β), ω.toLeft.disjSum δ₁) ∈ pairsSet :=
          Or.inl (Or.inl (Or.inl (Or.inl ⟨ω.toLeft, hl, rfl⟩)))
        exact (hnone _ _ hmemW₁).1 (by rw [← hr0, Finset.toLeft_disjSum_toRight])
      · have hrL : ω.toRight ∈ L := hr.resolve_left hr0
        have hrne : ω.toRight.Nonempty := Finset.nonempty_iff_ne_empty.mpr hr0
        by_cases hrδ₁ : ω.toRight = δ₁
        · have hmemW₁ : (ω.toLeft.disjSum (∅ : Finset β), ω.toLeft.disjSum δ₁) ∈ pairsSet :=
            Or.inl (Or.inl (Or.inl (Or.inl ⟨ω.toLeft, hl, rfl⟩)))
          exact absurd (by rw [← hrδ₁, Finset.toLeft_disjSum_toRight]) (hnone _ _ hmemW₁).2
        · by_cases hl0 : ω.toLeft = ∅
          · rcases VL.isCritical_or_isUpPaired_or_isDownPaired hrL with hrc | hru | hrd
            · rcases (hVLcrit ω.toRight).mp hrc with hδ₁' | hδ₂'
              · exact (hrδ₁ hδ₁').elim
              · exfalso
                have hmemW₅ : ((∅ : Finset α).disjSum δ₂, γ₁.disjSum δ₂) ∈ pairsSet :=
                  Or.inr rfl
                have hωeq : ω = (∅ : Finset α).disjSum δ₂ := by
                  rw [← Finset.toLeft_disjSum_toRight (u := ω), hl0, hδ₂']
                exact (hnone _ _ hmemW₅).1 hωeq
            · obtain ⟨_, τ', hVL⟩ := hru
              exfalso
              have hmemW₂ :
                  ((∅ : Finset α).disjSum ω.toRight, (∅ : Finset α).disjSum τ') ∈ pairsSet :=
                Or.inl (Or.inl (Or.inl (Or.inr ⟨ω.toRight, τ', hrne, hVL, rfl⟩)))
              exact (hnone _ _ hmemW₂).1 (by rw [← hl0, Finset.toLeft_disjSum_toRight])
            · obtain ⟨_, τ₀, hτ₀ne, hVL⟩ := hrd
              exfalso
              have hmemW₂ :
                  ((∅ : Finset α).disjSum τ₀, (∅ : Finset α).disjSum ω.toRight) ∈ pairsSet :=
                Or.inl (Or.inl (Or.inl (Or.inr ⟨τ₀, ω.toRight, hτ₀ne, hVL, rfl⟩)))
              exact (hnone _ _ hmemW₂).2 (by rw [← hl0, Finset.toLeft_disjSum_toRight])
          · have hlK : ω.toLeft ∈ K := hl.resolve_left hl0
            have hlne : ω.toLeft.Nonempty := Finset.nonempty_iff_ne_empty.mpr hl0
            rcases VK.isCritical_or_isUpPaired_or_isDownPaired hlK with hlc | hlu | hld
            · rcases VL.isCritical_or_isUpPaired_or_isDownPaired hrL with hrc | hru | hrd
              · rcases (hVLcrit ω.toRight).mp hrc with hδ₁' | hδ₂'
                · exact (hrδ₁ hδ₁').elim
                · rcases (hVKcrit ω.toLeft).mp hlc with hγ₁' | hγ₂'
                  · exfalso
                    have hmemW₅ : ((∅ : Finset α).disjSum δ₂, γ₁.disjSum δ₂) ∈ pairsSet :=
                      Or.inr rfl
                    have hωeq : ω = γ₁.disjSum δ₂ := by
                      rw [← Finset.toLeft_disjSum_toRight (u := ω), hγ₁', hδ₂']
                    exact (hnone _ _ hmemW₅).2 hωeq
                  · exact Or.inr (by
                      rw [← Finset.toLeft_disjSum_toRight (u := ω), hγ₂', hδ₂'])
              · obtain ⟨_, τ', hVL⟩ := hru
                exfalso
                have hmemW₄ :
                    (ω.toLeft.disjSum ω.toRight, ω.toLeft.disjSum τ') ∈ pairsSet :=
                  Or.inl (Or.inr ⟨ω.toLeft, ω.toRight, τ', hlc, hrne, hVL, rfl⟩)
                exact (hnone _ _ hmemW₄).1 Finset.toLeft_disjSum_toRight.symm
              · obtain ⟨_, τ₀, hτ₀ne, hVL⟩ := hrd
                exfalso
                have hmemW₄ :
                    (ω.toLeft.disjSum τ₀, ω.toLeft.disjSum ω.toRight) ∈ pairsSet :=
                  Or.inl (Or.inr ⟨ω.toLeft, τ₀, ω.toRight, hlc, hτ₀ne, hVL, rfl⟩)
                exact (hnone _ _ hmemW₄).2 Finset.toLeft_disjSum_toRight.symm
            · obtain ⟨_, σ', hVK⟩ := hlu
              exfalso
              have hmemW₃ :
                  (ω.toLeft.disjSum ω.toRight, σ'.disjSum ω.toRight) ∈ pairsSet :=
                Or.inl (Or.inl (Or.inr ⟨ω.toLeft, σ', ω.toRight, hlne, hVK, hrL, hrδ₁, rfl⟩))
              exact (hnone _ _ hmemW₃).1 Finset.toLeft_disjSum_toRight.symm
            · obtain ⟨_, σ₀, hσ₀ne, hVK⟩ := hld
              exfalso
              have hmemW₃ :
                  (σ₀.disjSum ω.toRight, ω.toLeft.disjSum ω.toRight) ∈ pairsSet :=
                Or.inl (Or.inl (Or.inr ⟨σ₀, ω.toLeft, ω.toRight, hσ₀ne, hVK, hrL, hrδ₁, rfl⟩))
              exact (hnone _ _ hmemW₃).2 Finset.toLeft_disjSum_toRight.symm
    · have hemp' : (∅, ω) ∈ pairsSet := hemp
      have hmemW₁ : (∅, (∅ : Finset α).disjSum δ₁) ∈ pairsSet := by
        have h : ((∅ : Finset α).disjSum ∅, (∅ : Finset α).disjSum δ₁) ∈ pairsSet :=
          Or.inl (Or.inl (Or.inl (Or.inl ⟨∅, Or.inl rfl, rfl⟩)))
        simpa using h
      exact Or.inl ((hpartner hmemW₁).1 ω hemp')
  · rintro (rfl | rfl)
    · have hmemW₁ : (∅, (∅ : Finset α).disjSum δ₁) ∈ pairsSet := by
        have h : ((∅ : Finset α).disjSum ∅, (∅ : Finset α).disjSum δ₁) ∈ pairsSet :=
          Or.inl (Or.inl (Or.inl (Or.inl ⟨∅, Or.inl rfl, rfl⟩)))
        simpa using h
      exact ⟨AbstractSimplicialComplex.disjSum_mem_join_iff.mpr
        ⟨Or.inr (Finset.card_pos.mp (by omega)), Or.inl rfl, Or.inr hδ₁L⟩, Or.inr hmemW₁⟩
    · refine ⟨AbstractSimplicialComplex.disjSum_mem_join hγ₂K hδ₂L, Or.inl fun a b hab ↦ ?_⟩
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · rcases hab with (((h1 | h2) | h3) | h4) | h5
        · obtain ⟨_, _, hp⟩ := h1; cases hp
          exact hδ₂_ne_empty (by simpa using (Finset.disjSum_inj.mp heq).2)
        · obtain ⟨_, _, _, _, hp⟩ := h2; cases hp
          exact hγ₂_ne_empty (Finset.disjSum_inj.mp heq).1
        · obtain ⟨σ, σ', _, _, hσVK, _, _, hp⟩ := h3; cases hp
          have hσeq : γ₂ = σ := (Finset.disjSum_inj.mp heq).1
          subst hσeq
          rcases ((hVKcrit γ₂).mpr (Or.inr rfl)).2 with hnone | hemp
          · exact (hnone γ₂ σ' hσVK).1 rfl
          · exact VK.not_paired_both hemp hσVK
        · obtain ⟨_, τ, τ', _, _, hτVL, hp⟩ := h4; cases hp
          have hτeq : δ₂ = τ := (Finset.disjSum_inj.mp heq).2
          subst hτeq
          rcases ((hVLcrit δ₂).mpr (Or.inr rfl)).2 with hnone | hemp
          · exact (hnone δ₂ τ' hτVL).1 rfl
          · exact VL.not_paired_both hemp hτVL
        · cases h5
          exact hγ₂_ne_empty (Finset.disjSum_inj.mp heq).1
      · rcases hab with (((h1 | h2) | h3) | h4) | h5
        · obtain ⟨_, _, hp⟩ := h1; cases hp
          exact hδne (Finset.disjSum_inj.mp heq).2.symm
        · obtain ⟨_, _, _, _, hp⟩ := h2; cases hp
          exact hγ₂_ne_empty (Finset.disjSum_inj.mp heq).1
        · obtain ⟨σ, σ', _, hσne, hσVK, _, _, hp⟩ := h3; cases hp
          have hσ'eq : γ₂ = σ' := (Finset.disjSum_inj.mp heq).1
          subst hσ'eq
          rcases ((hVKcrit γ₂).mpr (Or.inr rfl)).2 with hnone | hemp
          · exact (hnone σ γ₂ hσVK).2 rfl
          · exact hσne.ne_empty (VK.pairDown_unique hσVK hemp)
        · obtain ⟨_, τ, τ', _, hτne, hτVL, hp⟩ := h4; cases hp
          have hτ'eq : δ₂ = τ' := (Finset.disjSum_inj.mp heq).2
          subst hτ'eq
          rcases ((hVLcrit δ₂).mpr (Or.inr rfl)).2 with hnone | hemp
          · exact (hnone τ δ₂ hτVL).2 rfl
          · exact hτne.ne_empty (VL.pairDown_unique hτVL hemp)
        · cases h5
          exact hγne (Finset.disjSum_inj.mp heq).1.symm

end JoinVectorField

end Papers.arxiv_2511_10319
