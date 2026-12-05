module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Katz, Xiaopan Lian, Alexandru
   Malekshahian, Andrey Shapiro, "A linear upper bound for zero-sum Ramsey numbers of bounded
   degree graphs", arXiv:2512.17790 (v2), https://arxiv.org/abs/2512.17790. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2512_17790.Blueprints
public import Papers.arxiv_2512_17790.Gadgets

import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-Common Realization and Coloring Reductions (Section 10)

Formalization of the two phase-common lemmas at the start of Section 10 (`\label{sec.nofail}`) of
Katz, Lian, Malekshahian, and Shapiro (`arXiv:2512.17790`), proved under standard Lean axioms:

- `no_gadget_of_no_blueprintRealization` and `no_gadgets_of_no_blueprintRealization`
  (`\label{prelim_phase_arg}`): derive nonexistence of `(p.type₁, lam)`-star, `(p.type₂, lam)`-
  star, and `(p.type₁, p.type₂, p.commonCard, lam)`-gadgets from no `BlueprintRealization` on
  `X` when all nonempty `C`-color classes have size at least `2 * Δ * (lam - 2 + Δ)`.
- `exists_phase_coloring_of_no_gadgets` (repaired `\label{core_phase_arg}`): on a
  `C`-monochromatic pool `X` avoiding `(d, lam)`-star, `(d', lam)`-star, and `(d, d', m, lam)`-
  gadgets, extracts `I ⊆ X`, `C' : R₀ → Γ` (`T = I.image C'`) injective modulo `H'` with
  `κ • t ∈ H'`, and `S ⊆ Γ` (`#S ≤ lam - 1`) expressing all edge colors on `I`.

The formalization of `\label{core_phase_arg}` incorporates two repairs to the source proof:
1. When `1 ≤ m`, stars over `M` avoid self-overlap by pairing with an auxiliary `(d - 1)`-set
   `A ⊆ X \ M` (preferring `D₁ ∪ D₂`), together with three stars at `w`, keeping the total star
   filter count at `d + d' - m + 1 ≤ d + d'`.
2. A maximal vertex-disjoint matching `M₀` of distinct gadget-evaluation pairs (`#M₀ ≤ lam - 1`)
   is removed from `I₂`, giving the corrected bound
   `#X / (lam - 1) ^ (d + d') - (d + d') - 2 * (lam - 1) ≤ #I` (and its real-division form).
-/

public section

namespace Papers.arxiv_2512_17790

open SimpleGraph Finset

/-! ### 1. From Failed Realization to Absence of Gadgets (`\label{prelim_phase_arg}`) -/

section PrelimPhaseArg

private lemma exists_pairwiseDisjoint_bundles {R₀ Γ₀ : Type*} [DecidableEq R₀] [DecidableEq Γ₀]
    (X : Finset R₀) (C : R₀ → Γ₀) (core S : Finset R₀) (need : R₀ → ℕ)
    (hcap : ∀ v ∈ S, ∑ u ∈ S, need u ≤ #((X.filter fun w ↦ C w = C v) \ core)) :
    ∃ P : R₀ → Finset R₀, (∀ v ∈ S, P v ⊆ (X.filter fun w ↦ C w = C v) \ core) ∧
      (∀ v ∈ S, #(P v) = need v) ∧ (S : Set R₀).PairwiseDisjoint P := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ∅, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, by simp⟩
  | @insert v S' hv ih =>
    obtain ⟨P₀, hsub₀, hcard₀, hpw₀⟩ := ih fun u hu ↦
      (sum_le_sum_of_subset (subset_insert v S')).trans (hcap u (mem_insert_of_mem hu))
    let avail : Finset R₀ := ((X.filter fun w ↦ C w = C v) \ core) \ S'.biUnion P₀
    have hsum_P₀ : #(S'.biUnion P₀) ≤ ∑ u ∈ S', need u :=
      card_biUnion_le.trans (sum_le_sum fun u hu ↦ (hcard₀ u hu).le)
    have hneed_v : need v ≤ #avail := by
      have hv_cap := hcap v (mem_insert_self v S'); rw [sum_insert hv] at hv_cap
      have hsdiff : #((X.filter fun w ↦ C w = C v) \ core) ≤
          #avail + #(S'.biUnion P₀) := Finset.card_le_card_sdiff_add_card
      omega
    obtain ⟨Pv, hPv_sub, hPv_card⟩ := exists_subset_card_eq hneed_v
    refine ⟨fun u ↦ if u = v then Pv else P₀ u, fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
    · rcases mem_insert.mp hu with rfl | hu'
      · simp only [↓reduceIte]; exact hPv_sub.trans sdiff_subset
      · have hne : u ≠ v := fun h ↦ hv (h ▸ hu'); simp only [hne, ↓reduceIte]; exact hsub₀ u hu'
    · rcases mem_insert.mp hu with rfl | hu'
      · simp [hPv_card]
      · have hne : u ≠ v := fun h ↦ hv (h ▸ hu'); simp only [hne, ↓reduceIte]; exact hcard₀ u hu'
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨fun x hx y hy hxy ↦ ?_, fun u hu _ ↦ ?_⟩
      · have hxv : x ≠ v := fun h ↦ hv (h ▸ mem_coe.mp hx)
        have hyv : y ≠ v := fun h ↦ hv (h ▸ mem_coe.mp hy)
        change Disjoint (if x = v then Pv else P₀ x) (if y = v then Pv else P₀ y)
        simp only [hxv, hyv, ↓reduceIte]; exact hpw₀ hx hy hxy
      · have hu' : u ≠ v := fun h ↦ hv (h ▸ mem_coe.mp hu)
        change Disjoint (if v = v then Pv else P₀ v) (if u = v then Pv else P₀ u)
        simp only [↓reduceIte, hu']
        exact Finset.disjoint_right.mpr fun w hw hPv ↦
          (mem_sdiff.mp (hPv_sub hPv)).2 (mem_biUnion.mpr ⟨u, hu, hw⟩)

private def equivUnionDisjoint {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β} (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂)
    (e₁ : ↥A₁ ≃ ↥B₁) (e₂ : ↥A₂ ≃ ↥B₂) : ↥(A₁ ∪ A₂) ≃ ↥(B₁ ∪ B₂) where
  toFun a := if h : a.1 ∈ A₁ then ⟨(e₁ ⟨a.1, h⟩).1, mem_union_left _ (e₁ ⟨a.1, h⟩).2⟩
    else ⟨(e₂ ⟨a.1, (mem_union.mp a.2).resolve_left h⟩).1,
      mem_union_right _ (e₂ ⟨a.1, (mem_union.mp a.2).resolve_left h⟩).2⟩
  invFun b := if h : b.1 ∈ B₁ then ⟨(e₁.symm ⟨b.1, h⟩).1, mem_union_left _ (e₁.symm ⟨b.1, h⟩).2⟩
    else ⟨(e₂.symm ⟨b.1, (mem_union.mp b.2).resolve_left h⟩).1,
      mem_union_right _ (e₂.symm ⟨b.1, (mem_union.mp b.2).resolve_left h⟩).2⟩
  left_inv a := by
    by_cases h : a.1 ∈ A₁
    · simp [h, (e₁ ⟨a.1, h⟩).2]
    · simp [h, Finset.disjoint_right.mp hB (e₂ _).2]
  right_inv b := by
    by_cases h : b.1 ∈ B₁
    · simp [h, (e₁.symm ⟨b.1, h⟩).2]
    · simp [h, Finset.disjoint_right.mp hA (e₂.symm _).2]

private lemma equivUnionDisjoint_apply_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β} (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂)
    (e₁ : ↥A₁ ≃ ↥B₁) (e₂ : ↥A₂ ≃ ↥B₂) (a : ↥(A₁ ∪ A₂)) (ha : a.1 ∈ A₁) :
    (equivUnionDisjoint hA hB e₁ e₂ a).1 = (e₁ ⟨a.1, ha⟩).1 := by
  dsimp [equivUnionDisjoint]; simp [ha]

private lemma equivUnionDisjoint_apply_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β} (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂)
    (e₁ : ↥A₁ ≃ ↥B₁) (e₂ : ↥A₂ ≃ ↥B₂) (a : ↥(A₁ ∪ A₂)) (ha : a.1 ∈ A₂) :
    (equivUnionDisjoint hA hB e₁ e₂ a).1 = (e₂ ⟨a.1, ha⟩).1 := by
  have hna : a.1 ∉ A₁ := Finset.disjoint_right.mp hA ha
  dsimp [equivUnionDisjoint]; simp [hna]

private lemma zeta_part_unique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : BlueprintPair G}
    {P0 : Finpartition (Finset.univ : Finset V)}
    (hP_disj : ∀ u ∈ p.zeta, Disjoint (P0.part u \ {u}) p.vertices)
    {u₁ u₂ w : V} (hu₁ : u₁ ∈ p.zeta) (hu₂ : u₂ ∈ p.zeta)
    (hw₁ : w ∈ P0.part u₁ \ {u₁}) (hw₂ : w ∈ P0.part u₂ \ {u₂}) : u₁ = u₂ := by
  by_contra hne
  have hpart : P0.part u₁ = P0.part u₂ :=
    P0.eq_of_mem_parts (P0.part_mem.mpr (mem_univ u₁)) (P0.part_mem.mpr (mem_univ u₂))
      (mem_sdiff.mp hw₁).1 (mem_sdiff.mp hw₂).1
  exact Finset.disjoint_left.mp (hP_disj u₁ hu₁)
    (mem_sdiff.mpr ⟨hpart ▸ P0.mem_part (mem_univ u₂), mem_singleton.not.mpr (Ne.symm hne)⟩)
    (p.zeta_subset_vertices hu₂)

/-- If no `BlueprintRealization` of `p` at multiplicity `lam ≥ 2` exists on `X` (where every
nonempty `C`-color class has size at least `2 * Δ * (lam - 2 + Δ)`), then `X` contains no
`(p.type₁, p.type₂, p.commonCard, lam)`-gadget (`\label{prelim_phase_arg}`). -/
theorem no_gadget_of_no_blueprintRealization {V R₀ Γ₀ : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq R₀] [AddCommGroup Γ₀] [DecidableEq Γ₀]
    (Γ : AddSubgroup Γ₀) (H' : AddSubgroup Γ) [DecidableEq (Γ ⧸ H')] (X : Finset R₀)
    (c : TopEdgeLabeling R₀ (Γ ⧸ H')) (C : R₀ → Γ₀) (p : BlueprintPair G)
    (P0 : Finpartition (Finset.univ : Finset V)) {Δ κ lam : ℕ}
    (hΔ : 2 ≤ Δ) (hlam : 2 ≤ lam) (hp₁ : p.type₁ ≤ Δ) (hp₂ : p.type₂ ≤ Δ)
    (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ) (hP_card : ∀ u ∈ p.zeta, #(P0.part u) ≤ κ)
    (hP_disj : ∀ u ∈ p.zeta, Disjoint (P0.part u \ {u}) p.vertices)
    (hX_classes : ∀ v ∈ X, 2 * Δ * (lam - 2 + Δ) ≤ #(X.filter fun w ↦ C w = C v))
    (hno : IsEmpty (BlueprintRealization Γ H' X c C p P0 lam)) :
    IsEmpty (Gadget Γ H' X c C p.type₁ p.type₂ p.commonCard lam) := by
  classical
  refine ⟨fun γ ↦ ?_⟩
  have hdisj₁M : Disjoint (p.zeta₁Only ∪ p.commonFixed) p.zeta₂Only :=
    disjoint_union_left.mpr
      ⟨p.disjoint_zeta₁Only_zeta₂Only, p.disjoint_zeta₂Only_commonFixed.symm⟩
  have hdisjDM : Disjoint (γ.D₁ ∪ γ.M) γ.D₂ :=
    disjoint_union_left.mpr ⟨γ.disj_D₁_D₂, γ.disj_D₂_M.symm⟩
  let e₁ : ↥p.zeta₁Only ≃ ↥γ.D₁ := equivOfCardEq (p.card_zeta₁Only.trans γ.card_D₁.symm)
  let eM : ↥p.commonFixed ≃ ↥γ.M := equivOfCardEq (p.card_commonFixed.trans γ.card_M.symm)
  let e₂ : ↥p.zeta₂Only ≃ ↥γ.D₂ := equivOfCardEq (p.card_zeta₂Only.trans γ.card_D₂.symm)
  let e₁M := equivUnionDisjoint p.disjoint_zeta₁Only_commonFixed γ.disj_D₁_M e₁ eM
  let eZ₀ := equivUnionDisjoint hdisj₁M hdisjDM e₁M e₂
  have hfix_eq : γ.fixed = γ.D₁ ∪ γ.M ∪ γ.D₂ := by
    rw [Gadget.fixed_def]; ext x; simp only [mem_union]; tauto
  let eZ : ↥p.zeta ≃ ↥γ.fixed :=
    (Equiv.subtypeEquivRight fun _ ↦ by rw [p.zeta_eq_union]).trans
      (eZ₀.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hfix_eq]))
  have heZ₁ u hu (hu1 : u ∈ p.zeta₁Only) : (eZ ⟨u, hu⟩).1 ∈ γ.D₁ := by
    change (eZ₀ ⟨u, p.zeta_eq_union ▸ hu⟩).1 ∈ γ.D₁
    rw [equivUnionDisjoint_apply_left hdisj₁M hdisjDM e₁M e₂ _ (mem_union_left _ hu1),
      equivUnionDisjoint_apply_left p.disjoint_zeta₁Only_commonFixed γ.disj_D₁_M e₁ eM _ hu1]
    exact (e₁ _).2
  have heZM u hu (huM : u ∈ p.commonFixed) : (eZ ⟨u, hu⟩).1 ∈ γ.M := by
    change (eZ₀ ⟨u, p.zeta_eq_union ▸ hu⟩).1 ∈ γ.M
    rw [equivUnionDisjoint_apply_left hdisj₁M hdisjDM e₁M e₂ _ (mem_union_right _ huM),
      equivUnionDisjoint_apply_right p.disjoint_zeta₁Only_commonFixed γ.disj_D₁_M e₁ eM _ huM]
    exact (eM _).2
  have heZ₂ u hu (hu2 : u ∈ p.zeta₂Only) : (eZ ⟨u, hu⟩).1 ∈ γ.D₂ := by
    change (eZ₀ ⟨u, p.zeta_eq_union ▸ hu⟩).1 ∈ γ.D₂
    rw [equivUnionDisjoint_apply_right hdisj₁M hdisjDM e₁M e₂ _ hu2]; exact (e₂ _).2
  let need : R₀ → ℕ := fun v ↦
    if hv : v ∈ γ.fixed then #(P0.part (eZ.symm ⟨v, hv⟩).1) - 1 else 0
  have hneed_le : ∀ v ∈ γ.fixed, need v ≤ κ - 1 := fun v hv ↦ by
    dsimp only [need]; simp only [hv, ↓reduceDIte]
    exact Nat.sub_le_sub_right (hP_card _ (eZ.symm ⟨v, hv⟩).2) 1
  have hfixed_sub : γ.fixed ⊆ X := by
    rw [Gadget.fixed_def]; exact union_subset (union_subset γ.D₁_sub γ.D₂_sub) γ.M_sub
  have hcap : ∀ v ∈ γ.fixed,
      ∑ u ∈ γ.fixed, need u ≤ #((X.filter fun w ↦ C w = C v) \ γ.core) := by
    intro v hv
    have hsum : ∑ u ∈ γ.fixed, need u ≤ #γ.fixed * (κ - 1) :=
      (sum_le_sum hneed_le).trans_eq (by rw [sum_const, smul_eq_mul])
    have hclass := hX_classes v (hfixed_sub hv)
    have hcore : #γ.core ≤ #γ.fixed + 2 * lam := by
      rw [γ.card_core, γ.card_fixed]; have := γ.card_X₁_le; have := γ.card_X₂_le; omega
    have hsdiff : #(X.filter fun w ↦ C w = C v) ≤
        #((X.filter fun w ↦ C w = C v) \ γ.core) + #γ.core := Finset.card_le_card_sdiff_add_card
    have hfix_le : #γ.fixed ≤ 2 * (Δ - 1) := by
      rw [γ.card_fixed]; have := p.commonCard_add_one_le_type₁; omega
    have hmul_sub : #γ.fixed * (κ - 1) + #γ.fixed = #γ.fixed * κ := by
      conv_rhs => rw [← Nat.sub_add_cancel hκ, mul_add, mul_one]
    have hkey : #γ.fixed * κ + 2 * lam ≤ 2 * Δ * (lam - 2 + Δ) := by
      have h1 : #γ.fixed * κ ≤ 2 * (Δ - 1) * Δ := Nat.mul_le_mul hfix_le hκ_le
      obtain ⟨Δ', rfl⟩ := Nat.exists_eq_add_of_le' hΔ
      obtain ⟨lam', rfl⟩ := Nat.exists_eq_add_of_le' hlam
      rw [show Δ' + 2 - 1 = Δ' + 1 from rfl] at h1
      rw [show lam' + 2 - 2 = lam' from rfl]; zify at h1 ⊢; nlinarith
    omega
  obtain ⟨P', hP'_sub, hP'_card, hP'_pw⟩ :=
    exists_pairwiseDisjoint_bundles X C γ.core γ.fixed need hcap
  let γ' : Gadget Γ H' X c C p.type₁ p.type₂ p.commonCard lam :=
    { D₁ := γ.D₁, D₂ := γ.D₂, M := γ.M, X₁ := γ.X₁, X₂ := γ.X₂, P := P'
      D₁_sub := γ.D₁_sub, D₂_sub := γ.D₂_sub, M_sub := γ.M_sub, X₁_sub := γ.X₁_sub
      X₂_sub := γ.X₂_sub, P_sub := fun v hv ↦ (hP'_sub v (Gadget.fixed_def γ ▸ hv)).trans
        (sdiff_subset.trans (filter_subset _ _))
      disj_D₁_D₂ := γ.disj_D₁_D₂, disj_D₁_M := γ.disj_D₁_M, disj_D₂_M := γ.disj_D₂_M
      disj_X₁_fixed := γ.disj_X₁_fixed, disj_X₂_fixed := γ.disj_X₂_fixed
      disj_X₁_X₂ := γ.disj_X₁_X₂, disj_P_core := fun v hv ↦ by
        rw [← Gadget.fixed_def γ, ← Gadget.core_def γ]
        exact (disjoint_sdiff_self_left).mono_left (hP'_sub v (Gadget.fixed_def γ ▸ hv))
      P_pairwiseDisjoint := Gadget.fixed_def γ ▸ hP'_pw, hm_d₁ := γ.hm_d₁, hm_d₂ := γ.hm_d₂
      card_D₁ := γ.card_D₁, card_D₂ := γ.card_D₂, card_M := γ.card_M
      card_X₁_le := γ.card_X₁_le, card_X₂_le := γ.card_X₂_le
      P_color := fun v hv w hw ↦ (mem_filter.mp (mem_sdiff.mp
        (hP'_sub v (Gadget.fixed_def γ ▸ hv) hw)).1).2, colourful := γ.colourful }
  have hfix_eq' : γ'.fixed = γ.fixed := by rw [Gadget.fixed_def, Gadget.fixed_def]
  have heZ' : ∀ {u} (hu : u ∈ p.zeta), (eZ ⟨u, hu⟩).1 ∈ γ'.fixed :=
    fun {u} hu ↦ hfix_eq'.symm ▸ (eZ ⟨u, hu⟩).2
  have hcard_part : ∀ u, #(P0.part u \ {u}) = #(P0.part u) - 1 := fun u ↦
    card_sdiff_of_subset (singleton_subset_iff.mpr (P0.mem_part (mem_univ u)))
  have hP'_eq : ∀ u (hu : u ∈ p.zeta), #(P0.part u \ {u}) = #(γ'.P (eZ ⟨u, hu⟩).1) :=
    fun u hu ↦ by
      have hmem : (eZ ⟨u, hu⟩).1 ∈ γ.fixed := (eZ ⟨u, hu⟩).2
      change _ = #(P' (eZ ⟨u, hu⟩).1)
      rw [hP'_card _ hmem]; dsimp only [need]
      simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply, hcard_part]
  let eP : ∀ u (hu : u ∈ p.zeta), ↥(P0.part u \ {u}) ≃ ↥(γ'.P (eZ ⟨u, hu⟩).1) :=
    fun u hu ↦ equivOfCardEq (hP'_eq u hu)
  let dom : Finset V := p.iota ∪ p.zeta.biUnion P0.part
  let mapOfPair : R₀ → R₀ → V → Option R₀ := fun x₁ x₂ v ↦
    if v = p.fst.freeVertex then some x₁
    else if v = p.snd.freeVertex then some x₂
    else if hz : v ∈ p.zeta then some (eZ ⟨v, hz⟩).1
    else if hb : ∃ u ∈ p.zeta, v ∈ P0.part u \ {u} then
      some (eP hb.choose hb.choose_spec.1 ⟨v, hb.choose_spec.2⟩).1
    else none
  have hmap_fst x₁ x₂ : mapOfPair x₁ x₂ p.fst.freeVertex = some x₁ := by dsimp [mapOfPair]; simp
  have hmap_snd x₁ x₂ : mapOfPair x₁ x₂ p.snd.freeVertex = some x₂ := by
    dsimp [mapOfPair]; simp [p.freeVertex_ne.symm]
  have hmap_zeta x₁ x₂ {u} (hu : u ∈ p.zeta) : mapOfPair x₁ x₂ u = some (eZ ⟨u, hu⟩).1 := by
    have h1 : u ≠ p.fst.freeVertex := fun h ↦
      Finset.disjoint_left.mp p.disjoint_iota_zeta (h ▸ (p.mem_iota _).mpr (Or.inl rfl)) hu
    have h2 : u ≠ p.snd.freeVertex := fun h ↦
      Finset.disjoint_left.mp p.disjoint_iota_zeta (h ▸ (p.mem_iota _).mpr (Or.inr rfl)) hu
    dsimp [mapOfPair]; simp [h1, h2, hu]
  have hmap_bundle x₁ x₂ {u w} (hu : u ∈ p.zeta) (hw : w ∈ P0.part u \ {u}) :
      mapOfPair x₁ x₂ w = some (eP u hu ⟨w, hw⟩).1 := by
    have hnv : w ∉ p.vertices := Finset.disjoint_left.mp (hP_disj u hu) hw
    have h1 : w ≠ p.fst.freeVertex := fun h ↦ hnv (p.iota_subset_vertices (h ▸ by simp))
    have h2 : w ≠ p.snd.freeVertex := fun h ↦ hnv (p.iota_subset_vertices (h ▸ by simp))
    have hz : w ∉ p.zeta := fun h ↦ hnv (p.zeta_subset_vertices h)
    have hb : ∃ u' ∈ p.zeta, w ∈ P0.part u' \ {u'} := ⟨u, hu, hw⟩
    dsimp only [mapOfPair]; simp only [h1, ↓reduceIte, h2, hz, ↓reduceDIte, hb]; congr 1
    have hu_eq : hb.choose = u := zeta_part_unique hP_disj hb.choose_spec.1 hu hb.choose_spec.2 hw
    subst hu_eq; rfl
  have hdom_cases : ∀ {v}, v ∈ dom ↔
      v = p.fst.freeVertex ∨ v = p.snd.freeVertex ∨ v ∈ p.zeta ∨
        ∃ u ∈ p.zeta, v ∈ P0.part u \ {u} := by
    intro v; simp only [dom, mem_union, BlueprintPair.mem_iota, mem_biUnion, mem_sdiff,
      mem_singleton]
    constructor
    · rintro ((h | h) | ⟨u, hu, hvu⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · by_cases hveq : v = u
        · exact Or.inr (Or.inr (Or.inl (hveq ▸ hu)))
        · exact Or.inr (Or.inr (Or.inr ⟨u, hu, hvu, hveq⟩))
    · rintro (rfl | rfl | hv | ⟨u, hu, hvu, _⟩)
      exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), Or.inr ⟨v, hv, P0.mem_part (mem_univ v)⟩,
        Or.inr ⟨u, hu, hvu⟩]
  have hmaps_dom x₁ x₂ v : (mapOfPair x₁ x₂ v).isSome ↔ v ∈ dom := by
    rw [hdom_cases]; dsimp only [mapOfPair]
    split_ifs with h1 h2 h3 h4
    exacts [iff_of_true rfl (Or.inl h1), iff_of_true rfl (Or.inr (Or.inl h2)),
      iff_of_true rfl (Or.inr (Or.inr (Or.inl h3))),
      iff_of_true rfl (Or.inr (Or.inr (Or.inr h4))),
      iff_of_false Bool.false_ne_true (not_or.mpr ⟨h1, not_or.mpr ⟨h2, not_or.mpr ⟨h3, h4⟩⟩⟩)]
  have hmaps_pool {x₁ x₂} (hx₁ : x₁ ∈ γ'.X₁) (hx₂ : x₂ ∈ γ'.X₂) :
      ∀ v ∈ dom, ∀ r, mapOfPair x₁ x₂ v = some r → r ∈ γ'.vertices := by
    intro v hv r hr
    rcases hdom_cases.mp hv with rfl | rfl | hvz | ⟨u, hu, hvw⟩
    · rw [hmap_fst] at hr; cases hr; exact Gadget.vertices_def γ' ▸ mem_union_left _
        (Gadget.core_def γ' ▸ mem_union_left _ (mem_union_right _ hx₁))
    · rw [hmap_snd] at hr; cases hr
      exact Gadget.vertices_def γ' ▸ mem_union_left _ (Gadget.core_def γ' ▸ mem_union_right _ hx₂)
    · rw [hmap_zeta x₁ x₂ hvz] at hr; cases hr; exact Gadget.vertices_def γ' ▸ mem_union_left _
        (Gadget.core_def γ' ▸ mem_union_left _ (mem_union_left _ (heZ' hvz)))
    · rw [hmap_bundle x₁ x₂ hu hvw] at hr; cases hr
      exact Gadget.vertices_def γ' ▸ mem_union_right _ (mem_biUnion.mpr
        ⟨(eZ ⟨u, hu⟩).1, heZ' hu, (eP u hu ⟨v, hvw⟩).2⟩)
  have hmaps_inj {x₁ x₂} (hx₁ : x₁ ∈ γ'.X₁) (hx₂ : x₂ ∈ γ'.X₂) :
      ∀ v₁ ∈ dom, ∀ v₂ ∈ dom, mapOfPair x₁ x₂ v₁ = mapOfPair x₁ x₂ v₂ → v₁ = v₂ := by
    have hclass : ∀ {v r}, v ∈ dom → mapOfPair x₁ x₂ v = some r →
        (v = p.fst.freeVertex ∧ r = x₁) ∨ (v = p.snd.freeVertex ∧ r = x₂) ∨
        (∃ hv : v ∈ p.zeta, r = (eZ ⟨v, hv⟩).1) ∨
        (∃ u, ∃ hu : u ∈ p.zeta, ∃ hw : v ∈ P0.part u \ {u}, r = (eP u hu ⟨v, hw⟩).1) := by
      intro v r hv hr
      rcases hdom_cases.mp hv with rfl | rfl | hvz | ⟨u, hu, hvw⟩
      · rw [hmap_fst] at hr; exact Or.inl ⟨rfl, Option.some.inj hr.symm⟩
      · rw [hmap_snd] at hr; exact Or.inr (Or.inl ⟨rfl, Option.some.inj hr.symm⟩)
      · rw [hmap_zeta _ _ hvz] at hr
        exact Or.inr (Or.inr (Or.inl ⟨hvz, Option.some.inj hr.symm⟩))
      · rw [hmap_bundle _ _ hu hvw] at hr
        exact Or.inr (Or.inr (Or.inr ⟨u, hu, hvw, Option.some.inj hr.symm⟩))
    have hnotP {r₀} (hr₀ : r₀ ∈ γ'.fixed) {r'} (hr' : r' ∈ γ'.P r₀) :
        r' ∉ γ'.X₁ ∧ r' ∉ γ'.X₂ ∧ r' ∉ γ'.fixed := by
      have hd := Finset.disjoint_left.mp (γ'.disj_P_core r₀ (Gadget.fixed_def γ' ▸ hr₀)) hr'
      exact ⟨fun h ↦ hd (mem_union_left _ (mem_union_right _ h)),
        fun h ↦ hd (mem_union_right _ h),
        fun h ↦ hd (mem_union_left _ (mem_union_left _ (Gadget.fixed_def γ' ▸ h)))⟩
    have hx₁_not : x₁ ∉ γ'.X₂ ∧ x₁ ∉ γ'.fixed :=
      ⟨Finset.disjoint_left.mp γ'.disj_X₁_X₂ hx₁,
       fun h ↦ Finset.disjoint_left.mp γ'.disj_X₁_fixed hx₁ (Gadget.fixed_def γ' ▸ h)⟩
    have hx₂_not : x₂ ∉ γ'.fixed := fun h ↦
      Finset.disjoint_left.mp γ'.disj_X₂_fixed hx₂ (Gadget.fixed_def γ' ▸ h)
    intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨r, hr₁⟩ := Option.isSome_iff_exists.mp ((hmaps_dom x₁ x₂ v₁).mpr hv₁)
    have hr₂ := heq ▸ hr₁
    rcases hclass hv₁ hr₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hz₁, rfl⟩ | ⟨u₁, hu₁, hw₁, rfl⟩ <;>
      rcases hclass hv₂ hr₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hz₂, h⟩ | ⟨u₂, hu₂, hw₂, h⟩
    · rfl
    · exact absurd (h ▸ hx₂) hx₁_not.1
    · exact absurd (h ▸ heZ' hz₂) hx₁_not.2
    · exact absurd (h ▸ hx₁) (hnotP (heZ' hu₂) (eP u₂ hu₂ ⟨v₂, hw₂⟩).2).1
    · exact absurd (h ▸ hx₂) hx₁_not.1
    · rfl
    · exact absurd (h ▸ heZ' hz₂) hx₂_not
    · exact absurd (h ▸ hx₂) (hnotP (heZ' hu₂) (eP u₂ hu₂ ⟨v₂, hw₂⟩).2).2.1
    · exact absurd (h ▸ heZ' hz₁) hx₁_not.2
    · exact absurd (h ▸ heZ' hz₁) hx₂_not
    · exact congrArg Subtype.val (eZ.injective (Subtype.ext h))
    · exact absurd (h ▸ heZ' hz₁) (hnotP (heZ' hu₂) (eP u₂ hu₂ ⟨v₂, hw₂⟩).2).2.2
    · exact absurd (h ▸ hx₁) (hnotP (heZ' hu₁) (eP u₁ hu₁ ⟨v₁, hw₁⟩).2).1
    · exact absurd (h ▸ hx₂) (hnotP (heZ' hu₁) (eP u₁ hu₁ ⟨v₁, hw₁⟩).2).2.1
    · exact absurd (h ▸ heZ' hz₂) (hnotP (heZ' hu₁) (eP u₁ hu₁ ⟨v₁, hw₁⟩).2).2.2
    · have hu_eq : u₁ = u₂ := by_contra fun hne ↦ Finset.disjoint_left.mp
        (γ'.P_pairwiseDisjoint (Gadget.fixed_def γ' ▸ heZ' hu₁) (Gadget.fixed_def γ' ▸ heZ' hu₂)
          fun heq ↦ hne (congrArg Subtype.val (eZ.injective (Subtype.ext heq))))
        (eP u₁ hu₁ ⟨v₁, hw₁⟩).2 (h ▸ (eP u₂ hu₂ ⟨v₂, hw₂⟩).2)
      subst hu_eq; exact congrArg Subtype.val ((eP u₁ hu₁).injective (Subtype.ext h))
  have hmaps_ne : (γ'.X₁ ×ˢ γ'.X₂).Nonempty := by
    rw [← card_pos]; have hc := γ'.colourful
    have hle : ((γ'.X₁ ×ˢ γ'.X₂).image fun uv ↦ gadgetEval Γ H' c C p.type₁ p.type₂
        (γ'.D₁ ∪ γ'.M) (γ'.D₂ ∪ γ'.M) uv.1 uv.2).card ≤ #(γ'.X₁ ×ˢ γ'.X₂) := card_image_le
    omega
  let maps : Finset (V → Option R₀) := (γ'.X₁ ×ˢ γ'.X₂).image fun uv ↦ mapOfPair uv.1 uv.2
  let F : RealizationFamily G R₀ :=
    { dom := dom, free := p.iota, free_sub := subset_union_left
      free_closed := fun u hu w huw ↦ by
        have hw : w ∈ p.vertices := (p.mem_iota u).mp hu |>.elim
          (fun h ↦ (p.mem_vertices _).mpr (Or.inr (Or.inl (h ▸ huw))))
          (fun h ↦ (p.mem_vertices _).mpr (Or.inr (Or.inr (Or.inr (h ▸ huw)))))
        rw [p.vertices_eq_iota_union_zeta] at hw
        exact (mem_union.mp hw).elim (fun h ↦ mem_union_left _ h)
          fun h ↦ mem_union_right _ (mem_biUnion.mpr ⟨w, h, P0.mem_part (mem_univ w)⟩)
      pool := γ'.vertices, maps := maps, maps_nonempty := hmaps_ne.image _
      maps_dom := fun f hf v ↦ let ⟨_, _, h⟩ := mem_image.mp hf; h ▸ hmaps_dom _ _ v
      maps_pool := fun f hf v hv r hr ↦ by
        obtain ⟨⟨x₁, x₂⟩, hx, rfl⟩ := mem_image.mp hf
        exact hmaps_pool (mem_product.mp hx).1 (mem_product.mp hx).2 v hv r hr
      maps_inj := fun f hf v₁ hv₁ v₂ hv₂ heq ↦ by
        obtain ⟨⟨x₁, x₂⟩, hx, rfl⟩ := mem_image.mp hf
        exact hmaps_inj (mem_product.mp hx).1 (mem_product.mp hx).2 v₁ hv₁ v₂ hv₂ heq
      maps_const_fixed := fun f hf g hg v hv hnf ↦ by
        obtain ⟨⟨x₁, x₂⟩, _, rfl⟩ := mem_image.mp hf
        obtain ⟨⟨y₁, y₂⟩, _, rfl⟩ := mem_image.mp hg
        rcases hdom_cases.mp hv with rfl | rfl | hvz | ⟨u, hu, hvb⟩
        · exact absurd ((p.mem_iota _).mpr (Or.inl rfl)) hnf
        · exact absurd ((p.mem_iota _).mpr (Or.inr rfl)) hnf
        · rw [hmap_zeta x₁ x₂ hvz, hmap_zeta y₁ y₂ hvz]
        · rw [hmap_bundle x₁ x₂ hu hvb, hmap_bundle y₁ y₂ hu hvb] }
  refine hno.elim ⟨γ', F, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf u hu r hr; obtain ⟨⟨x₁, x₂⟩, _, rfl⟩ := mem_image.mp hf
    rw [hmap_zeta x₁ x₂ hu] at hr; cases hr; rw [← hP'_eq u hu, hcard_part]
  · intro f hf u hu r hr; obtain ⟨⟨x₁, x₂⟩, _, rfl⟩ := mem_image.mp hf
    have huz : u ∈ p.zeta := p.zeta_eq_union ▸ mem_union_left _ (mem_union_left _ hu)
    rw [hmap_zeta x₁ x₂ huz] at hr; cases hr; exact heZ₁ u huz hu
  · intro f hf u hu r hr; obtain ⟨⟨x₁, x₂⟩, _, rfl⟩ := mem_image.mp hf
    have huz : u ∈ p.zeta := p.zeta_eq_union ▸ mem_union_right _ hu
    rw [hmap_zeta x₁ x₂ huz] at hr; cases hr; exact heZ₂ u huz hu
  · intro f hf u hu r hr; obtain ⟨⟨x₁, x₂⟩, _, rfl⟩ := mem_image.mp hf
    have huz : u ∈ p.zeta := p.zeta_eq_union ▸ mem_union_left _ (mem_union_right _ hu)
    rw [hmap_zeta x₁ x₂ huz] at hr; cases hr; exact heZM u huz hu
  · intro f hf u hu u' hu' ru r' hru hr'; obtain ⟨⟨x₁, x₂⟩, _, rfl⟩ := mem_image.mp hf
    rw [hmap_zeta x₁ x₂ hu] at hru; cases hru; rw [hmap_bundle x₁ x₂ hu hu'] at hr'; cases hr'
    exact (eP u hu ⟨u', hu'⟩).2
  · exact fun w₁ hw₁ w₂ hw₂ ↦ ⟨mapOfPair w₁ w₂,
      mem_image.mpr ⟨(w₁, w₂), mem_product.mpr ⟨hw₁, hw₂⟩, rfl⟩, hmap_fst w₁ w₂, hmap_snd w₁ w₂⟩
  · intro f hf; obtain ⟨⟨w₁, w₂⟩, hw, rfl⟩ := mem_image.mp hf
    exact ⟨w₁, (mem_product.mp hw).1, w₂, (mem_product.mp hw).2, hmap_fst w₁ w₂, hmap_snd w₁ w₂⟩

/-- If no `BlueprintRealization` of `p` at multiplicity `lam ≥ 2` exists on `X` (where every
nonempty `C`-color class has size at least `2 * Δ * (lam - 2 + Δ)`), then `X` contains neither
`(p.type₁, lam)`-star gadgets, nor `(p.type₂, lam)`-star gadgets, nor
`(p.type₁, p.type₂, p.commonCard, lam)`-gadgets (`\label{prelim_phase_arg}`). -/
theorem no_gadgets_of_no_blueprintRealization {V R₀ Γ₀ : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq R₀] [AddCommGroup Γ₀] [DecidableEq Γ₀]
    (Γ : AddSubgroup Γ₀) (H' : AddSubgroup Γ) [DecidableEq (Γ ⧸ H')] (X : Finset R₀)
    (c : TopEdgeLabeling R₀ (Γ ⧸ H')) (C : R₀ → Γ₀) (p : BlueprintPair G)
    (P0 : Finpartition (Finset.univ : Finset V)) {Δ κ lam : ℕ}
    (hΔ : 2 ≤ Δ) (hlam : 2 ≤ lam) (hp₁ : p.type₁ ≤ Δ) (hp₂ : p.type₂ ≤ Δ)
    (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ) (hP_card : ∀ u ∈ p.zeta, #(P0.part u) ≤ κ)
    (hP_disj : ∀ u ∈ p.zeta, Disjoint (P0.part u \ {u}) p.vertices)
    (hX_classes : ∀ v ∈ X, 2 * Δ * (lam - 2 + Δ) ≤ #(X.filter fun w ↦ C w = C v))
    (hno : IsEmpty (BlueprintRealization Γ H' X c C p P0 lam)) :
    IsEmpty (StarGadget Γ H' X c C p.type₁ lam) ∧
      IsEmpty (StarGadget Γ H' X c C p.type₂ lam) ∧
      IsEmpty (Gadget Γ H' X c C p.type₁ p.type₂ p.commonCard lam) := by
  have hgad := no_gadget_of_no_blueprintRealization Γ H' X c C p P0 hΔ hlam hp₁ hp₂ hκ hκ_le
    hP_card hP_disj hX_classes hno
  have hmargin : 2 * Δ + lam ≤ 2 * Δ * (lam - 2 + Δ) := by
    rcases Nat.exists_eq_add_of_le' hΔ with ⟨Δ', rfl⟩
    rcases Nat.exists_eq_add_of_le' hlam with ⟨lam', rfl⟩
    rw [show lam' + 2 - 2 = lam' from rfl]; zify; nlinarith
  have hrem : ∀ {δ} (sg : StarGadget Γ H' X c C δ lam), 1 ≤ δ → δ ≤ Δ →
      Δ ≤ #(X \ (sg.S ∪ sg.X)) := fun sg h1 hδ ↦ by
    obtain ⟨v₀, hv₀⟩ := card_pos.mp (by rw [sg.card_S]; omega : 0 < #sg.S)
    have hX := (hX_classes v₀ (sg.S_sub hv₀)).trans (card_le_card (filter_subset _ _))
    have hSX : #(sg.S ∪ sg.X) ≤ Δ + lam :=
      (card_union_le _ _).trans (by have := sg.card_S; have := sg.card_X_le; omega)
    have hsdiff : #X ≤ #(X \ (sg.S ∪ sg.X)) + #(sg.S ∪ sg.X) := Finset.card_le_card_sdiff_add_card
    omega
  exact ⟨⟨fun sg ↦ hgad.false (sg.toGadgetLeft (by omega) p.commonCard_add_one_le_type₁
      p.commonCard_add_one_le_type₂ (by have := hrem sg p.one_le_type₁ hp₁; omega)).some⟩,
    ⟨fun sg ↦ hgad.false (sg.toGadgetRight (by omega) p.commonCard_add_one_le_type₁
      p.commonCard_add_one_le_type₂ (by have := hrem sg p.one_le_type₂ hp₂; omega)).some⟩,
    hgad⟩

end PrelimPhaseArg

/-! ### 2. Repaired Core Phase Argument (`\label{core_phase_arg}`) -/

section CorePhaseArg

private lemma exists_star_fiber_of_not_nonempty {R₀ Γ₀ : Type*} [DecidableEq R₀] [AddCommGroup Γ₀]
    {Γ : AddSubgroup Γ₀} {H' : AddSubgroup Γ} [DecidableEq (Γ ⧸ H')] {X : Finset R₀}
    {c : TopEdgeLabeling R₀ (Γ ⧸ H')} {C : R₀ → Γ₀} {δ lam : ℕ}
    (hno : ¬ Nonempty (StarGadget Γ H' X c C δ lam))
    {S Y : Finset R₀} (hS : S ⊆ X) (hcS : #S = δ) (hY : Y ⊆ X) (hdisj : Disjoint S Y) :
    ∃ (g : Γ ⧸ H') (Y' : Finset R₀), Y' ⊆ Y ∧ #Y ≤ (lam - 1) * #Y' ∧
      ∀ w' ∈ Y', starSum c w' S + projΓ Γ H' (δ • C w') = g := by
  let φ : R₀ → Γ ⧸ H' := fun w' ↦ starSum c w' S + projΓ Γ H' (δ • C w')
  by_cases hYne : Y.Nonempty
  · have hlt := StarGadget.card_image_lt_of_not_nonempty hno hS hY hdisj hcS
    have hle : #(Y.image φ) ≤ lam - 1 := by change #(Y.image φ) < lam at hlt; omega
    obtain ⟨g, _, hg_max⟩ := exists_max_image (Y.image φ) (fun q ↦ #(Y.filter fun w' ↦ φ w' = q))
      (hYne.image φ)
    let Y' := Y.filter fun w' ↦ φ w' = g
    have hsum : #Y ≤ #(Y.image φ) * #Y' :=
      (card_eq_sum_card_fiberwise fun _ hx ↦ mem_image_of_mem φ hx).trans_le
        ((sum_le_sum fun q hq ↦ hg_max q hq).trans_eq (by rw [sum_const, smul_eq_mul]))
    exact ⟨g, Y', filter_subset _ _, hsum.trans (Nat.mul_le_mul_right _ hle),
      fun w' hw' ↦ (mem_filter.mp hw').2⟩
  · rw [not_nonempty_iff_eq_empty.mp hYne]
    exact ⟨0, ∅, Subset.rfl, by simp, fun _ h ↦ by simp at h⟩

private lemma exists_stars_fiber_of_not_nonempty {R₀ Γ₀ : Type*} [DecidableEq R₀]
    [AddCommGroup Γ₀] {Γ : AddSubgroup Γ₀} {H' : AddSubgroup Γ} [DecidableEq (Γ ⧸ H')]
    {X : Finset R₀} {c : TopEdgeLabeling R₀ (Γ ⧸ H')} {C : R₀ → Γ₀} {δ lam : ℕ}
    (hno : ¬ Nonempty (StarGadget Γ H' X c C δ lam))
    (idx : Finset R₀) (S_fn : R₀ → Finset R₀) (Y : Finset R₀) (hY : Y ⊆ X)
    (hS : ∀ a ∈ idx, S_fn a ⊆ X ∧ #(S_fn a) = δ ∧ Disjoint (S_fn a) Y) :
    ∃ (g : R₀ → Γ ⧸ H') (Y' : Finset R₀), Y' ⊆ Y ∧ #Y ≤ (lam - 1) ^ #idx * #Y' ∧
      ∀ a ∈ idx, ∀ w' ∈ Y', starSum c w' (S_fn a) + projΓ Γ H' (δ • C w') = g a := by
  induction idx using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, Y, Subset.rfl, by simp, fun _ h ↦ by simp at h⟩
  | @insert a idx' ha ih =>
    obtain ⟨g₀, Y₁, hY₁Y, hcard₁, hval₁⟩ := ih fun x hx ↦ hS x (mem_insert_of_mem hx)
    have hs := hS a (mem_insert_self a idx')
    obtain ⟨ga, Y', hY'Y₁, hcard₂, hval₂⟩ := exists_star_fiber_of_not_nonempty hno hs.1 hs.2.1
      (hY₁Y.trans hY) (hs.2.2.mono_right hY₁Y)
    refine ⟨fun x ↦ if x = a then ga else g₀ x, Y', hY'Y₁.trans hY₁Y, ?_, ?_⟩
    · rw [card_insert_of_notMem ha, pow_succ]
      exact hcard₁.trans ((Nat.mul_le_mul_left _ hcard₂).trans_eq (mul_assoc _ _ _).symm)
    · intro x hx w' hw'; rcases mem_insert.mp hx with rfl | hx'
      · simp [hval₂ w' hw']
      · have hne : x ≠ a := fun h ↦ ha (h ▸ hx'); simp [hne, hval₁ x hx' w' (hY'Y₁ hw')]

private lemma exists_aux_sets_core {R₀ : Type*} [DecidableEq R₀] (X : Finset R₀)
    {d d' m : ℕ} (hm₁ : m + 1 ≤ d) (hm₂ : m + 1 ≤ d') (hX : d + d' - 2 ≤ #X) :
    ∃ D₁ D₂ M A : Finset R₀, D₁ ⊆ X ∧ D₂ ⊆ X ∧ M ⊆ X ∧ A ⊆ X ∧
      Disjoint D₁ D₂ ∧ Disjoint D₁ M ∧ Disjoint D₂ M ∧ Disjoint A M ∧
      #D₁ = d - m - 1 ∧ #D₂ = d' - m - 1 ∧ #M = m ∧
      (1 ≤ m → #A = d - 1) ∧ #(D₁ ∪ D₂ ∪ M ∪ A) ≤ d + d' - 2 := by
  obtain ⟨M, hMX, hMc⟩ := exists_subset_card_eq (by omega : m ≤ #X)
  obtain ⟨D₁, hD₁X, hD₁c⟩ := exists_subset_card_eq
    (by rw [card_sdiff_of_subset hMX, hMc]; omega : d - m - 1 ≤ #(X \ M))
  have hD₁M : Disjoint D₁ M := disjoint_sdiff_self_left.mono_left hD₁X
  have hM₁_sub : M ∪ D₁ ⊆ X := union_subset hMX (hD₁X.trans sdiff_subset)
  have hM₁_card : #(M ∪ D₁) = d - 1 := by
    rw [card_union_of_disjoint hD₁M.symm, hMc, hD₁c]; omega
  obtain ⟨D₂, hD₂X, hD₂c⟩ := exists_subset_card_eq
    (by rw [card_sdiff_of_subset hM₁_sub, hM₁_card]; omega : d' - m - 1 ≤ #(X \ (M ∪ D₁)))
  have hD₂M₁ : Disjoint D₂ (M ∪ D₁) := disjoint_sdiff_self_left.mono_left hD₂X
  have hD₁D₂ : Disjoint D₁ D₂ := (hD₂M₁.mono_right subset_union_right).symm
  have hD₂M : Disjoint D₂ M := hD₂M₁.mono_right subset_union_left
  have hU_sub : D₁ ∪ D₂ ∪ M ⊆ X :=
    union_subset (union_subset (hD₁X.trans sdiff_subset) (hD₂X.trans sdiff_subset)) hMX
  have hU_card : #(D₁ ∪ D₂ ∪ M) = d + d' - m - 2 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hD₁M, hD₂M⟩),
      card_union_of_disjoint hD₁D₂, hD₁c, hD₂c, hMc]; omega
  by_cases hm0 : m = 0
  · refine ⟨D₁, D₂, M, ∅, hD₁X.trans sdiff_subset, hD₂X.trans sdiff_subset, hMX, empty_subset _,
      hD₁D₂, hD₁M, hD₂M, disjoint_empty_left _, hD₁c, hD₂c, hMc, fun h ↦ by omega, ?_⟩
    rw [union_empty, hU_card]; omega
  · set k := min m #D₂; have hk : k ≤ m := Nat.min_le_left _ _
    obtain ⟨F₁, hF₁D₂, hF₁c⟩ := exists_subset_card_eq (Nat.min_le_right m #D₂)
    obtain ⟨F₂, hF₂X, hF₂c⟩ := exists_subset_card_eq
      (by rw [card_sdiff_of_subset hU_sub, hU_card]; omega : m - k ≤ #(X \ (D₁ ∪ D₂ ∪ M)))
    have hF₁D₁ : Disjoint F₁ D₁ := hD₁D₂.symm.mono_left hF₁D₂
    have hF₂U : Disjoint F₂ (D₁ ∪ D₂ ∪ M) := disjoint_sdiff_self_left.mono_left hF₂X
    have hsub : D₁ ∪ F₁ ⊆ D₁ ∪ D₂ ∪ M := union_subset (subset_union_left.trans subset_union_left)
      (hF₁D₂.trans (subset_union_right.trans subset_union_left))
    refine ⟨D₁, D₂, M, D₁ ∪ F₁ ∪ F₂, hD₁X.trans sdiff_subset, hD₂X.trans sdiff_subset, hMX,
      union_subset (hsub.trans hU_sub) (hF₂X.trans sdiff_subset), hD₁D₂, hD₁M, hD₂M,
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hD₁M, hD₂M.mono_left hF₁D₂⟩,
        hF₂U.mono_right subset_union_right⟩, hD₁c, hD₂c, hMc, fun _ ↦ ?_, ?_⟩
    · rw [card_union_of_disjoint (hF₂U.mono_right hsub).symm,
        card_union_of_disjoint hF₁D₁.symm, hD₁c, hF₁c, hF₂c]; omega
    · rw [← union_assoc, union_eq_left.mpr hsub, card_union_of_disjoint hF₂U.symm,
        hU_card, hF₂c]; omega

private lemma bezout_nsmul_eq_zero {G : Type*} [AddCommGroup G] {a b : ℕ} {x : G}
    (ha : a • x = 0) (hb : b • x = 0) : Nat.gcd a b • x = 0 := by
  have h1 : (a : ℤ) • a.gcdA b • x = 0 := by rw [smul_comm, natCast_zsmul, ha, smul_zero]
  have h2 : (b : ℤ) • a.gcdB b • x = 0 := by rw [smul_comm, natCast_zsmul, hb, smul_zero]
  rw [← natCast_zsmul x (Nat.gcd a b), Nat.gcd_eq_gcd_ab a b, add_smul, mul_smul, mul_smul,
    h1, h2, add_zero]

private lemma card_ambient_nsmul_quot_eq_zero {Γ₀ : Type*} [AddCommGroup Γ₀]
    (Γ : AddSubgroup Γ₀) (H' : AddSubgroup Γ) (q : Γ ⧸ H') : Nat.card Γ₀ • q = 0 := by
  induction q using QuotientAddGroup.induction_on with | H g =>
  change Nat.card Γ₀ • QuotientAddGroup.mk' H' g = 0
  have hg : Nat.card Γ₀ • g = 0 := Subtype.ext (by simp)
  rw [← map_nsmul, hg, map_zero]

private lemma starSum_const_eq {R₀ M : Type*} [DecidableEq R₀] [AddCommGroup M]
    (c : TopEdgeLabeling R₀ M) {V₀ : Finset R₀} {w' w : R₀} {d : ℕ}
    (hd : 1 ≤ d) (hV₀c : #V₀ = d - 1) {C₀U C₀V g₁ q₁ G_sum : M}
    (hU : C₀U = g₁ - edgeColor c w' w) (hV : starSum c w' V₀ + C₀V = q₁ - edgeColor c w' w)
    (hsum : ∑ v ∈ V₀, (edgeColor c w' v + C₀U) = G_sum) :
    d • edgeColor c w' w = q₁ - C₀V + (d - 1) • g₁ - G_sum := by
  have hV' := eq_sub_of_add_eq hV
  rw [sum_add_distrib, sum_const, hV₀c, ← starSum_def, hV', hU, smul_sub] at hsum
  calc d • edgeColor c w' w = (1 + (d - 1)) • edgeColor c w' w := by rw [Nat.add_sub_of_le hd]
    _ = q₁ - C₀V + (d - 1) • g₁ - G_sum := by rw [← hsum, add_smul, one_smul]; abel

private lemma exists_sdiff_card_image_offDiag_lt {R₀ β : Type*} [DecidableEq R₀] [DecidableEq β]
    (I₂ : Finset R₀) (ev : R₀ → R₀ → β) {lam : ℕ} (hlam : 1 ≤ lam)
    (hno : ∀ X₁ X₂ : Finset R₀, X₁ ⊆ I₂ → X₂ ⊆ I₂ → Disjoint X₁ X₂ →
      ((X₁ ×ˢ X₂).image fun p ↦ ev p.1 p.2).card < lam) :
    ∃ B ⊆ I₂, #B ≤ 2 * (lam - 1) ∧
      ((I₂ \ B).offDiag.image fun p ↦ ev p.1 p.2).card ≤ lam - 1 := by
  classical
  let IsValid (M₀ : Finset (R₀ × R₀)) : Prop :=
    M₀ ⊆ I₂.offDiag ∧ Set.InjOn Prod.fst (M₀ : Set (R₀ × R₀)) ∧
      Set.InjOn Prod.snd (M₀ : Set (R₀ × R₀)) ∧
      Disjoint (M₀.image Prod.fst) (M₀.image Prod.snd) ∧
      Set.InjOn (fun p : R₀ × R₀ ↦ ev p.1 p.2) (M₀ : Set (R₀ × R₀))
  let cands := I₂.offDiag.powerset.filter IsValid
  have hempty : (∅ : Finset (R₀ × R₀)) ∈ cands := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), empty_subset _, by simp, by simp, by simp, by simp⟩
  obtain ⟨M₀, hM₀_mem, hM₀_max⟩ := exists_max_image cands card ⟨∅, hempty⟩
  obtain ⟨hM₀_sub, hM₀_fst, hM₀_snd, hM₀_disj, hM₀_ev⟩ := (mem_filter.mp hM₀_mem).2
  let X₁ := M₀.image Prod.fst; let X₂ := M₀.image Prod.snd; let B := X₁ ∪ X₂
  have hX₁ : X₁ ⊆ I₂ := image_subset_iff.mpr fun p hp ↦ (mem_offDiag.mp (hM₀_sub hp)).1
  have hX₂ : X₂ ⊆ I₂ := image_subset_iff.mpr fun p hp ↦ (mem_offDiag.mp (hM₀_sub hp)).2.1
  have hM₀_lt : #M₀ < lam := by
    have hsub : M₀.image (fun p ↦ ev p.1 p.2) ⊆ (X₁ ×ˢ X₂).image fun p ↦ ev p.1 p.2 :=
      image_subset_image fun p hp ↦ mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
    rw [← card_image_of_injOn hM₀_ev]
    exact (card_le_card hsub).trans_lt (hno X₁ X₂ hX₁ hX₂ hM₀_disj)
  have hB_card : #B ≤ 2 * (lam - 1) := by
    have h1 : #X₁ ≤ #M₀ := card_image_le; have h2 : #X₂ ≤ #M₀ := card_image_le
    have h3 : #B ≤ #X₁ + #X₂ := card_union_le _ _; omega
  have hI_sub : (I₂ \ B).offDiag.image (fun p ↦ ev p.1 p.2) ⊆ M₀.image fun p ↦ ev p.1 p.2 := by
    intro c hc; obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hc
    obtain ⟨hxI, hyI, hne⟩ := mem_offDiag.mp hxy
    have hxB : x ∉ B := (mem_sdiff.mp hxI).2; have hyB : y ∉ B := (mem_sdiff.mp hyI).2
    by_contra hnc; let M₁ := insert (x, y) M₀
    have hnot : (x, y) ∉ M₀ := fun h ↦ hxB (mem_union_left _ (mem_image_of_mem Prod.fst h))
    have hM₁_sub : M₁ ⊆ I₂.offDiag := insert_subset_iff.mpr
      ⟨mem_offDiag.mpr ⟨(mem_sdiff.mp hxI).1, (mem_sdiff.mp hyI).1, hne⟩, hM₀_sub⟩
    have hM₁_fst : Set.InjOn Prod.fst (M₁ : Set (R₀ × R₀)) :=
      (coe_insert (x, y) M₀).symm ▸ (Set.injOn_insert hnot).mpr
        ⟨hM₀_fst, fun ⟨q, hq, heq⟩ ↦ hxB (mem_union_left _ (mem_image.mpr ⟨q, hq, heq⟩))⟩
    have hM₁_snd : Set.InjOn Prod.snd (M₁ : Set (R₀ × R₀)) :=
      (coe_insert (x, y) M₀).symm ▸ (Set.injOn_insert hnot).mpr
        ⟨hM₀_snd, fun ⟨q, hq, heq⟩ ↦ hyB (mem_union_right _ (mem_image.mpr ⟨q, hq, heq⟩))⟩
    have hM₁_disj : Disjoint (M₁.image Prod.fst) (M₁.image Prod.snd) := by
      rw [image_insert, image_insert, disjoint_insert_left]
      refine ⟨fun h ↦ (mem_insert.mp h).elim hne fun h' ↦ hxB (mem_union_right _ h'),
        disjoint_insert_right.mpr ⟨fun h ↦ hyB (mem_union_left _ h), hM₀_disj⟩⟩
    have hM₁_ev : Set.InjOn (fun p : R₀ × R₀ ↦ ev p.1 p.2) (M₁ : Set (R₀ × R₀)) :=
      (coe_insert (x, y) M₀).symm ▸ (Set.injOn_insert hnot).mpr
        ⟨hM₀_ev, fun ⟨q, hq, heq⟩ ↦ hnc (mem_image.mpr ⟨q, hq, heq⟩)⟩
    have hle := hM₀_max M₁ (mem_filter.mpr
      ⟨mem_powerset.mpr hM₁_sub, hM₁_sub, hM₁_fst, hM₁_snd, hM₁_disj, hM₁_ev⟩)
    rw [card_insert_of_notMem hnot] at hle; omega
  exact ⟨B, union_subset hX₁ hX₂, hB_card,
    (card_le_card hI_sub).trans (card_image_le.trans (by omega))⟩

/-- Repaired `Lemma \ref{core_phase_arg}`: on a `C`-monochromatic pool `X` avoiding `(d, lam)`-,
`(d', lam)`-star, and `(d, d', m, lam)`-gadgets (`2 ≤ lam`, `m + 1 ≤ min d d'`,
`gcd(gcd(d, d'), |Γ₀|) = κ`), builds `I ⊆ X`, `S, T ⊆ Γ`, and `C' : R₀ → Γ` (`T = I.image C'`)
with `Set.InjOn (QuotientAddGroup.mk' H') T`, `κ • t ∈ H'`, `#S ≤ lam - 1`, and the affine
edge-color representation on `I`. -/
theorem exists_phase_coloring_of_no_gadgets {R₀ Γ₀ : Type*} [DecidableEq R₀] [AddCommGroup Γ₀]
    (Γ : AddSubgroup Γ₀) (H' : AddSubgroup Γ) [DecidableEq Γ] [DecidableEq (Γ ⧸ H')]
    (X : Finset R₀) (c : TopEdgeLabeling R₀ (Γ ⧸ H')) (C : R₀ → Γ₀)
    {d d' m lam κ : ℕ} (hm₁ : m + 1 ≤ d) (hm₂ : m + 1 ≤ d') (hlam : 2 ≤ lam)
    (hκ : Nat.gcd (Nat.gcd d d') (Nat.card Γ₀) = κ)
    (hC_const : ∃ C₀ : Γ₀, ∀ x ∈ X, C x = C₀)
    (hno_star₁ : IsEmpty (StarGadget Γ H' X c C d lam))
    (hno_star₂ : IsEmpty (StarGadget Γ H' X c C d' lam))
    (hno_gad : IsEmpty (Gadget Γ H' X c C d d' m lam)) :
    ∃ (I : Finset R₀) (S T : Finset Γ) (C' : R₀ → Γ),
      I ⊆ X ∧ T = I.image C' ∧
      #X / (lam - 1) ^ (d + d') - (d + d') - 2 * (lam - 1) ≤ #I ∧
      ((#X : ℝ) / ((lam : ℝ) - 1) ^ (d + d') - (d : ℝ) - (d' : ℝ) -
        2 * ((lam : ℝ) - 1) ≤ (#I : ℝ)) ∧
      Set.InjOn (QuotientAddGroup.mk' H') T ∧ (∀ t ∈ T, κ • t ∈ H') ∧
      (∀ x ∈ I, κ • C' x ∈ H') ∧ #S ≤ lam - 1 ∧ (2 ≤ #I → S.Nonempty) ∧
      (∀ x ∈ I, ∀ y ∈ I, ∀ hxy : x ≠ y,
        ∃ s ∈ S, c.get x y hxy = QuotientAddGroup.mk' H' (s + C' x + C' y)) := by
  have hlam_r : (2 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  by_cases hX_small : #X ≤ d + d' + 2 * (lam - 1)
  · refine ⟨∅, ∅, ∅, fun _ ↦ 0, empty_subset _, by simp, ?_, ?_, by simp, fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h, by simp, fun h ↦ by simp at h, fun _ h ↦ by simp at h⟩
    · have := Nat.one_le_pow (d + d') (lam - 1) (by omega)
      have := Nat.div_le_self #X ((lam - 1) ^ (d + d')); omega
    · have hdiv := div_le_self (Nat.cast_nonneg #X) (one_le_pow₀ (by linarith) :
        (1 : ℝ) ≤ ((lam : ℝ) - 1) ^ (d + d'))
      have hle : (#X : ℝ) ≤ (d : ℝ) + (d' : ℝ) + 2 * ((lam - 1 : ℕ) : ℝ) := by
        exact_mod_cast hX_small
      rw [Nat.cast_sub (by omega : 1 ≤ lam), Nat.cast_one] at hle
      simp only [card_empty, Nat.cast_zero]; linarith
  · have hX_big : d + d' + 2 * (lam - 1) < #X := Nat.lt_of_not_le hX_small
    obtain ⟨C₀, hC₀⟩ := hC_const
    obtain ⟨D₁, D₂, M, A, hD₁X, hD₂X, hMX, hAX, hD₁D₂, hD₁M, hD₂M, hAM,
        hD₁c, hD₂c, hMc, hAc, hU_all_card⟩ := exists_aux_sets_core X hm₁ hm₂ (by omega)
    let U₀ := D₁ ∪ M; let V₀ := D₂ ∪ M; let U_all := D₁ ∪ D₂ ∪ M ∪ A; let X₀ := X \ U_all
    have hU_le : #U_all ≤ d + d' - 2 := hU_all_card
    have hU₀X : U₀ ⊆ X := union_subset hD₁X hMX; have hV₀X : V₀ ⊆ X := union_subset hD₂X hMX
    have hU₀c : #U₀ = d - 1 := by rw [card_union_of_disjoint hD₁M, hD₁c, hMc]; omega
    have hV₀c : #V₀ = d' - 1 := by rw [card_union_of_disjoint hD₂M, hD₂c, hMc]; omega
    have hX₀X : X₀ ⊆ X := sdiff_subset
    have hX₀_disj : Disjoint U_all X₀ := disjoint_sdiff_self_right
    have hU₀_U : U₀ ⊆ U_all := union_subset (subset_union_left.trans
      (subset_union_left.trans subset_union_left)) (subset_union_right.trans subset_union_left)
    have hV₀_U : V₀ ⊆ U_all := union_subset (subset_union_right.trans
      (subset_union_left.trans subset_union_left)) (subset_union_right.trans subset_union_left)
    have hno₁ : ¬ Nonempty (StarGadget Γ H' X c C d lam) := fun h ↦ hno_star₁.false h.some
    have hno₂ : ¬ Nonempty (StarGadget Γ H' X c C d' lam) := fun h ↦ hno_star₂.false h.some
    obtain ⟨g₀, I₁a, hI₁a_X₀, hI₁a_card, hg₀⟩ := exists_stars_fiber_of_not_nonempty hno₁
      D₂ (fun v ↦ insert v U₀) X₀ hX₀X fun v hv ↦ ⟨insert_subset_iff.mpr ⟨hD₂X hv, hU₀X⟩, by
        rw [card_insert_of_notMem (fun h ↦ (mem_union.mp h).elim
          (Finset.disjoint_right.mp hD₁D₂ hv) (Finset.disjoint_left.mp hD₂M hv)), hU₀c]; omega,
        disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp hX₀_disj (mem_union_left _
          (mem_union_left _ (mem_union_right _ hv))), hX₀_disj.mono_left hU₀_U⟩⟩
    obtain ⟨q₀, I₁b, hI₁b_a, hI₁b_card, hq₀⟩ := exists_stars_fiber_of_not_nonempty hno₂
      D₁ (fun u ↦ insert u V₀) I₁a (hI₁a_X₀.trans hX₀X) fun u hu ↦
        ⟨insert_subset_iff.mpr ⟨hD₁X hu, hV₀X⟩, by
          rw [card_insert_of_notMem (fun h ↦ (mem_union.mp h).elim
            (Finset.disjoint_left.mp hD₁D₂ hu) (Finset.disjoint_left.mp hD₁M hu)), hV₀c]; omega,
          disjoint_insert_left.mpr ⟨fun h ↦ Finset.disjoint_left.mp hX₀_disj (mem_union_left _
            (mem_union_left _ (mem_union_left _ hu))) (hI₁a_X₀ h),
            (hX₀_disj.mono_left hV₀_U).mono_right hI₁a_X₀⟩⟩
    obtain ⟨r₀, I₁, hI₁_b, hI₁_card, hr₀⟩ :
        ∃ (r₀ : R₀ → Γ ⧸ H') (I₁ : Finset R₀), I₁ ⊆ I₁b ∧
          #I₁b ≤ (lam - 1) ^ (if m = 0 then 0 else #M) * #I₁ ∧
          (1 ≤ m → ∀ z ∈ M, ∀ w' ∈ I₁,
            starSum c w' (insert z A) + projΓ Γ H' (d • C w') = r₀ z) := by
      by_cases hm0 : m = 0
      · simp only [hm0, ↓reduceIte, pow_zero, one_mul]
        exact ⟨fun _ ↦ 0, I₁b, Subset.rfl, le_rfl, fun h ↦ by omega⟩
      · simp only [hm0, ↓reduceIte]; have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
        obtain ⟨r₀, I₁, hI₁_b, hI₁_card, hr₀⟩ := exists_stars_fiber_of_not_nonempty hno₁
          M (fun z ↦ insert z A) I₁b ((hI₁b_a.trans hI₁a_X₀).trans hX₀X) fun z hz ↦
            ⟨insert_subset_iff.mpr ⟨hMX hz, hAX⟩, by
              rw [card_insert_of_notMem (Finset.disjoint_right.mp hAM hz), hAc hm_pos]; omega,
              disjoint_insert_left.mpr ⟨fun h ↦ Finset.disjoint_left.mp hX₀_disj (mem_union_left _
                (mem_union_right _ hz)) (hI₁a_X₀ (hI₁b_a h)),
                (hX₀_disj.mono_left subset_union_right).mono_right (hI₁b_a.trans hI₁a_X₀)⟩⟩
        exact ⟨r₀, I₁, hI₁_b, hI₁_card, fun _ z hz w' hw' ↦ hr₀ z hz w' hw'⟩
    have hI₁_X₀ : I₁ ⊆ X₀ := hI₁_b.trans (hI₁b_a.trans hI₁a_X₀)
    have hX₀_pos : 0 < #X₀ := by
      have hs : #X ≤ #X₀ + #U_all := Finset.card_le_card_sdiff_add_card; omega
    have hs₁_card : #X₀ ≤ (lam - 1) ^ (#D₂ + #D₁ + if m = 0 then 0 else #M) * #I₁ := by
      rw [pow_add, pow_add, mul_assoc, mul_assoc]
      exact hI₁a_card.trans
        (Nat.mul_le_mul_left _ (hI₁b_card.trans (Nat.mul_le_mul_left _ hI₁_card)))
    obtain ⟨w, hwI₁⟩ : I₁.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hs₁_card; omega)
    have hwX₀ : w ∈ X₀ := hI₁_X₀ hwI₁; have hwX : w ∈ X := hX₀X hwX₀
    have hwU_all : w ∉ U_all := Finset.disjoint_right.mp hX₀_disj hwX₀
    have hwU₀ : w ∉ U₀ := (hwU_all <| hU₀_U ·); have hwV₀ : w ∉ V₀ := (hwU_all <| hV₀_U ·)
    have hwA : w ∉ A := (hwU_all <| mem_union_right _ ·)
    let I₁' := I₁.erase w; have hI₁'_X₀ : I₁' ⊆ X₀ := (erase_subset _ _).trans hI₁_X₀
    have hdisj_w : ∀ {S : Finset R₀}, S ⊆ U_all → Disjoint (insert w S) I₁' := fun hSU ↦
      disjoint_insert_left.mpr ⟨notMem_erase w I₁, (hX₀_disj.mono_left hSU).mono_right hI₁'_X₀⟩
    obtain ⟨g₁, I₂a, hI₂a_sub, hI₂a_card, hg₁⟩ := exists_star_fiber_of_not_nonempty hno₁
      (insert_subset_iff.mpr ⟨hwX, hU₀X⟩) (by rw [card_insert_of_notMem hwU₀, hU₀c]; omega)
      (hI₁'_X₀.trans hX₀X) (hdisj_w hU₀_U)
    obtain ⟨q₁, I₂b, hI₂b_sub, hI₂b_card, hq₁⟩ := exists_star_fiber_of_not_nonempty hno₂
      (insert_subset_iff.mpr ⟨hwX, hV₀X⟩) (by rw [card_insert_of_notMem hwV₀, hV₀c]; omega)
      ((hI₂a_sub.trans hI₁'_X₀).trans hX₀X) ((hdisj_w hV₀_U).mono_right hI₂a_sub)
    obtain ⟨a₁, I₂, hI₂_sub, hI₂_card, ha₁⟩ :
        ∃ (a₁ : Γ ⧸ H') (I₂ : Finset R₀), I₂ ⊆ I₂b ∧
          #I₂b ≤ (lam - 1) ^ (if m = 0 then 0 else 1) * #I₂ ∧
          (1 ≤ m → ∀ w' ∈ I₂, starSum c w' (insert w A) + projΓ Γ H' (d • C w') = a₁) := by
      by_cases hm0 : m = 0
      · simp only [hm0, ↓reduceIte, pow_zero, one_mul]
        exact ⟨0, I₂b, Subset.rfl, le_rfl, fun h ↦ by omega⟩
      · simp only [hm0, ↓reduceIte, pow_one]; have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
        obtain ⟨a₁, I₂, hI₂_sub, hI₂_card, ha₁⟩ := exists_star_fiber_of_not_nonempty hno₁
          (insert_subset_iff.mpr ⟨hwX, hAX⟩)
          (by rw [card_insert_of_notMem hwA, hAc hm_pos]; omega)
          (((hI₂b_sub.trans hI₂a_sub).trans hI₁'_X₀).trans hX₀X)
          ((hdisj_w subset_union_right).mono_right (hI₂b_sub.trans hI₂a_sub))
        exact ⟨a₁, I₂, hI₂_sub, hI₂_card, fun _ w' hw' ↦ ha₁ w' hw'⟩
    have hI₂_I₁' : I₂ ⊆ I₁' := hI₂_sub.trans (hI₂b_sub.trans hI₂a_sub)
    have hI₂_I₁ : I₂ ⊆ I₁ := hI₂_I₁'.trans (erase_subset _ _)
    have hI₂_X₀ : I₂ ⊆ X₀ := hI₂_I₁'.trans hI₁'_X₀; have hI₂_X : I₂ ⊆ X := hI₂_X₀.trans hX₀X
    let s₁ := #D₂ + #D₁ + if m = 0 then 0 else #M; let s₂ := 2 + if m = 0 then 0 else 1
    have hs_le : s₁ + s₂ ≤ d + d' := by
      dsimp only [s₁, s₂]; rw [hD₁c, hD₂c, hMc]; split_ifs <;> omega
    have hI₁_le_I₂ : #I₁ ≤ (lam - 1) ^ s₂ * (#I₂ + 1) := by
      have hpow_pos : 1 ≤ (lam - 1) ^ s₂ := Nat.one_le_pow _ _ (by omega)
      have hs₂_card : #I₁' ≤ (lam - 1) ^ s₂ * #I₂ := by
        dsimp only [s₂]; rw [pow_add, pow_two, mul_assoc, mul_assoc]
        exact hI₂a_card.trans (Nat.mul_le_mul_left _
          (hI₂b_card.trans (Nat.mul_le_mul_left _ hI₂_card)))
      have her : #I₁ = #I₁' + 1 := (card_erase_add_one hwI₁).symm
      rw [her, mul_add, mul_one]; omega
    have hX₀_le_I₂ : #X₀ ≤ (lam - 1) ^ (d + d') * (#I₂ + 1) := by
      have h1 := hs₁_card.trans (Nat.mul_le_mul_left _ hI₁_le_I₂)
      rw [← mul_assoc, ← pow_add] at h1
      exact h1.trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 1 ≤ lam - 1) hs_le))
    have hI₂_U₀ : ∀ w' ∈ I₂,
        starSum c w' U₀ + projΓ Γ H' (d • C₀) = g₁ - edgeColor c w' w := fun w' hw' ↦ by
      have hg := hg₁ w' (hI₂b_sub (hI₂_sub hw'))
      rw [starSum_insert c w' hwU₀, hC₀ w' (hI₂_X hw')] at hg
      exact eq_sub_of_add_eq' (by rw [← hg]; abel)
    have hI₂_V₀ : ∀ w' ∈ I₂,
        starSum c w' V₀ + projΓ Γ H' (d' • C₀) = q₁ - edgeColor c w' w := fun w' hw' ↦ by
      have hq := hq₁ w' (hI₂_sub hw')
      rw [starSum_insert c w' hwV₀, hC₀ w' (hI₂_X hw')] at hq
      exact eq_sub_of_add_eq' (by rw [← hq]; abel)
    let g_V : R₀ → Γ ⧸ H' := fun v ↦ if v ∈ D₂ then g₀ v else r₀ v - (a₁ - g₁)
    have hI₂_gV : ∀ w' ∈ I₂, ∀ v ∈ V₀,
        edgeColor c w' v + (starSum c w' U₀ + projΓ Γ H' (d • C₀)) = g_V v := by
      intro w' hw' v hv; rcases mem_union.mp hv with hvD₂ | hvM
      · dsimp only [g_V]; simp only [hvD₂, ↓reduceIte]
        have hvU₀ : v ∉ U₀ := fun h ↦ (mem_union.mp h).elim
          (Finset.disjoint_right.mp hD₁D₂ hvD₂) (Finset.disjoint_left.mp hD₂M hvD₂)
        have hg := hg₀ v hvD₂ w' (hI₁b_a (hI₁_b (hI₂_I₁ hw')))
        rw [starSum_insert c w' hvU₀, hC₀ w' (hI₂_X hw')] at hg; rwa [add_assoc] at hg
      · have hvD₂ : v ∉ D₂ := Finset.disjoint_right.mp hD₂M hvM
        dsimp only [g_V]; simp only [hvD₂, ↓reduceIte]
        have hm_pos : 1 ≤ m := hMc ▸ (Finset.card_pos.mpr ⟨v, hvM⟩)
        have hr := hr₀ hm_pos v hvM w' (hI₂_I₁ hw'); have ha := ha₁ hm_pos w' hw'
        rw [starSum_insert c w' (Finset.disjoint_right.mp hAM hvM), hC₀ w' (hI₂_X hw')] at hr
        rw [starSum_insert c w' hwA, hC₀ w' (hI₂_X hw')] at ha
        have hsub := congrArg₂ (· - ·) ha (hg₁ w' (hI₂b_sub (hI₂_sub hw')))
        rw [starSum_insert c w' hwU₀, hC₀ w' (hI₂_X hw')] at hsub
        rw [← hr, ← hsub]; abel
    let q_U : R₀ → Γ ⧸ H' := fun u ↦ if u ∈ D₁ then q₀ u else r₀ u - a₁ + q₁
    have hI₂_qU : ∀ w' ∈ I₂, ∀ u ∈ U₀,
        edgeColor c w' u + (starSum c w' V₀ + projΓ Γ H' (d' • C₀)) = q_U u := by
      intro w' hw' u hu; rcases mem_union.mp hu with huD₁ | huM
      · dsimp only [q_U]; simp only [huD₁, ↓reduceIte]
        have huV₀ : u ∉ V₀ := fun h ↦ (mem_union.mp h).elim
          (Finset.disjoint_left.mp hD₁D₂ huD₁) (Finset.disjoint_left.mp hD₁M huD₁)
        have hq := hq₀ u huD₁ w' (hI₁_b (hI₂_I₁ hw'))
        rw [starSum_insert c w' huV₀, hC₀ w' (hI₂_X hw')] at hq; rwa [add_assoc] at hq
      · have huD₁ : u ∉ D₁ := Finset.disjoint_right.mp hD₁M huM
        dsimp only [q_U]; simp only [huD₁, ↓reduceIte]
        have hgV := hI₂_gV w' hw' u (mem_union_right _ huM)
        have huD₂ : u ∉ D₂ := Finset.disjoint_right.mp hD₂M huM
        dsimp only [g_V] at hgV; simp only [huD₂, ↓reduceIte, hI₂_U₀ w' hw'] at hgV
        rw [eq_sub_of_add_eq hgV, hI₂_V₀ w' hw']; abel
    let G_sum : Γ ⧸ H' := ∑ v ∈ V₀, g_V v; let Q_sum : Γ ⧸ H' := ∑ u ∈ U₀, q_U u
    have hconst_d' : ∀ w' ∈ I₂, d' • edgeColor c w' w =
        q₁ - projΓ Γ H' (d' • C₀) + (d' - 1) • g₁ - G_sum := fun w' hw' ↦
      starSum_const_eq c (by omega) hV₀c (hI₂_U₀ w' hw') (hI₂_V₀ w' hw')
        (sum_congr rfl fun v hv ↦ hI₂_gV w' hw' v hv)
    have hconst_d : ∀ w' ∈ I₂, d • edgeColor c w' w =
        g₁ - projΓ Γ H' (d • C₀) + (d - 1) • q₁ - Q_sum := fun w' hw' ↦
      starSum_const_eq c (by omega) hU₀c (hI₂_V₀ w' hw') (hI₂_U₀ w' hw')
        (sum_congr rfl fun u hu ↦ hI₂_qU w' hw' u hu)
    let ev : R₀ → R₀ → Γ ⧸ H' := gadgetEval Γ H' c C d d' U₀ V₀
    have hno_match : ∀ X₁ X₂ : Finset R₀, X₁ ⊆ I₂ → X₂ ⊆ I₂ → Disjoint X₁ X₂ →
        ((X₁ ×ˢ X₂).image fun p ↦ ev p.1 p.2).card < lam := fun X₁ X₂ hX₁ hX₂ hdisj ↦ by
      by_contra! hle
      have hX₁_X₀ : X₁ ⊆ X₀ := hX₁.trans hI₂_X₀; have hX₂_X₀ : X₂ ⊆ X₀ := hX₂.trans hI₂_X₀
      exact hno_gad.false (Gadget.exists_of_large_sets hD₁X hD₂X hMX (hX₁_X₀.trans hX₀X)
        (hX₂_X₀.trans hX₀X) hD₁D₂ hD₁M hD₂M
        ((hX₀_disj.mono_left subset_union_left).symm.mono_left hX₁_X₀)
        ((hX₀_disj.mono_left subset_union_left).symm.mono_left hX₂_X₀)
        hdisj hm₁ hm₂ hD₁c hD₂c hMc hle).some
    obtain ⟨B, _, hB_card, hS_card⟩ :=
      exists_sdiff_card_image_offDiag_lt I₂ ev (by omega) hno_match
    let I := I₂ \ B; have hI_I₂ : I ⊆ I₂ := sdiff_subset; have hI_X : I ⊆ X := hI_I₂.trans hI₂_X
    have hI₂_le_I : #I₂ ≤ #I + 2 * (lam - 1) := by
      have : #I₂ ≤ #I + #B := Finset.card_le_card_sdiff_add_card; omega
    have hX_le_mul : #X ≤ (lam - 1) ^ (d + d') * (#I + (d + d') + 2 * (lam - 1)) := by
      have hsdiff : #X ≤ #X₀ + #U_all := Finset.card_le_card_sdiff_add_card
      have hU_mul : #U_all ≤ (lam - 1) ^ (d + d') * #U_all :=
        Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
      have hsum : #X ≤ (lam - 1) ^ (d + d') * (#I₂ + 1 + #U_all) := by
        rw [mul_add]; exact hsdiff.trans (Nat.add_le_add hX₀_le_I₂ hU_mul)
      exact hsum.trans (Nat.mul_le_mul_left _ (by omega))
    have hI_nat : #X / (lam - 1) ^ (d + d') - (d + d') - 2 * (lam - 1) ≤ #I := by
      have := Nat.div_le_of_le_mul hX_le_mul; omega
    have hI_real : (#X : ℝ) / ((lam : ℝ) - 1) ^ (d + d') - (d : ℝ) - (d' : ℝ) -
        2 * ((lam : ℝ) - 1) ≤ (#I : ℝ) := by
      have hcast : (#X : ℝ) ≤ ((lam - 1 : ℕ) : ℝ) ^ (d + d') *
          ((#I : ℝ) + (d : ℝ) + (d' : ℝ) + 2 * ((lam - 1 : ℕ) : ℝ)) := by
        exact_mod_cast (show #X ≤ (lam - 1) ^ (d + d') * (#I + d + d' + 2 * (lam - 1)) by
          convert hX_le_mul using 2; omega)
      rw [Nat.cast_sub (by omega : 1 ≤ lam), Nat.cast_one] at hcast
      have := (div_le_iff₀' (pow_pos (by linarith : (0 : ℝ) < (lam : ℝ) - 1) (d + d'))).mpr hcast
      linarith
    by_cases hIne : I.Nonempty
    · obtain ⟨v₀, hv₀I⟩ := hIne; have hv₀I₂ : v₀ ∈ I₂ := hI_I₂ hv₀I
      let q : R₀ → Γ ⧸ H' := fun x ↦ edgeColor c x w - edgeColor c v₀ w
      let C' : R₀ → Γ := fun x ↦ Quotient.out (q x)
      let S_q : Finset (Γ ⧸ H') := I.offDiag.image fun p : R₀ × R₀ ↦ ev p.1 p.2
      let shift₀ : Γ ⧸ H' := 2 • edgeColor c v₀ w - g₁ - q₁
      let S : Finset Γ := S_q.image fun u ↦ Quotient.out (u + shift₀)
      have hmk_C' : ∀ x : R₀, QuotientAddGroup.mk' H' (C' x) = q x :=
        fun x ↦ Quotient.out_eq (q x)
      have hκ_C' : ∀ x ∈ I, κ • C' x ∈ H' := fun x hxI ↦ by
        have hxI₂ : x ∈ I₂ := hI_I₂ hxI
        have hd_q : d • q x = 0 := by
          dsimp only [q]; rw [smul_sub, hconst_d x hxI₂, hconst_d v₀ hv₀I₂, sub_self]
        have hd'_q : d' • q x = 0 := by
          dsimp only [q]; rw [smul_sub, hconst_d' x hxI₂, hconst_d' v₀ hv₀I₂, sub_self]
        have hκ_q : κ • q x = 0 := by
          rw [← hκ]; exact bezout_nsmul_eq_zero (bezout_nsmul_eq_zero hd_q hd'_q)
            (card_ambient_nsmul_quot_eq_zero Γ H' (q x))
        rw [← QuotientAddGroup.eq_zero_iff]
        change QuotientAddGroup.mk' H' (κ • C' x) = 0; rw [map_nsmul, hmk_C', hκ_q]
      refine ⟨I, S, I.image C', C', hI_X, rfl, hI_nat, hI_real, ?_, ?_, hκ_C',
        card_image_le.trans hS_card, ?_, ?_⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        obtain ⟨x₁, _, rfl⟩ := mem_image.mp ht₁; obtain ⟨x₂, _, rfl⟩ := mem_image.mp ht₂
        have hqeq : q x₁ = q x₂ := by rw [← hmk_C' x₁, ← hmk_C' x₂, heq]
        dsimp only [C']; rw [hqeq]
      · intro t ht; obtain ⟨x, hxI, rfl⟩ := mem_image.mp ht; exact hκ_C' x hxI
      · intro h2I; obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < #I)
        exact ⟨Quotient.out (ev x y + shift₀), mem_image_of_mem _
          (mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩)⟩
      · intro x hx y hy hxy
        have hev_mem : ev x y ∈ S_q := mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
        refine ⟨Quotient.out (ev x y + shift₀), mem_image_of_mem _ hev_mem, ?_⟩
        have hs_mk : QuotientAddGroup.mk' H' (Quotient.out (ev x y + shift₀)) = ev x y + shift₀ :=
          Quotient.out_eq _
        have hev_eq : ev x y =
            edgeColor c x y + (g₁ - edgeColor c x w) + (q₁ - edgeColor c y w) := by
          dsimp only [ev]; rw [gadgetEval_def, hC₀ x (hI_X hx), hC₀ y (hI_X hy),
            ← hI₂_U₀ x (hI_I₂ hx), ← hI₂_V₀ y (hI_I₂ hy)]; abel
        rw [map_add, map_add, hs_mk, hmk_C', hmk_C', hev_eq, ← edgeColor_of_ne c hxy]
        dsimp only [shift₀, q]; rw [two_nsmul]; abel
    · have hIc0 : #I = 0 := by rw [not_nonempty_iff_eq_empty.mp hIne, card_empty]
      rw [hIc0] at hI_nat hI_real
      refine ⟨∅, ∅, ∅, fun _ ↦ 0, empty_subset _, by simp, by simpa using hI_nat,
        by simpa using hI_real, by simp, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, by simp,
        fun h ↦ by simp at h, fun _ h ↦ by simp at h⟩

end CorePhaseArg

end Papers.arxiv_2512_17790

end
