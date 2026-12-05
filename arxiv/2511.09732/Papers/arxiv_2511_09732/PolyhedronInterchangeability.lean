module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrin E. Ruth, Maria K. Cameron, "Theory
   and algorithms for clusters of cycles in graphs for material networks", arXiv:2511.09732,
   https://arxiv.org/abs/2511.09732v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09732.MutualRelevance

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Linarith

/-!
# Polyhedron-Interchangeability (`pi` Classes)

This module formalizes Section 3.1 and Appendix A.2 of Perrin E. Ruth and Maria K. Cameron,
*Theory and algorithms for clusters of cycles in graphs for material networks*
(`arXiv:2511.09732v1`).

## Main declarations

* `PolyhedronInterchangeable`: two relevant cycles `C₁, C₂` are polyhedron-interchangeable (`pi`)
  if some MCB `M₂ ∋ C₂` exchanges `C₂` for `C₁` to give another MCB (`def:dir_intchg`).
* `polyhedronInterchangeable_iff_expand`: expansion characterization (`Lem:dir_intchg_2`) and
  implication to `GleissInterchangeable`.
* `polyhedronInterchangeable_iff_split`: split characterization with equal-length `X` and shorter
  `Y` (`Lem:dir_intchg_3`, repaired so the equal-length expansion part is `insert C₂ X`).
* `polyhedronInterchangeable_refl`, `polyhedronInterchangeable_symm`,
  `polyhedronInterchangeable_trans`, `polyhedronInterchangeable_equivalence`: `pi` is an equivalence
  relation on `RelevantCycles G` (`Thm:DirInt_Eq_Rel`).
* `PiExpandRel`, `polyhedronInterchangeable_iff_eqvGen_expand`: `pi` classes coincide with
  connected components of the expansion bipartite graph over any fixed MCB `M` (`Thm:DirInt_Comp`).
* `exists_mcb_exchange_mem_sdiff`: single-cycle basis exchange between distinct MCBs
  (`Lem:DICE_Irreducible`).
* `piClass`, `piClass_card_inter_eq`: invariance of `|M ∩ PI|` across all MCBs (Section 3.1.1).
* `polyhedronOfCycle`, `polyhedronSpace`: polyhedron null-sum cycles generated from an MCB and
  the `ZMod 2` vector space of null sums of relevant cycles (`sub:Poly`).

## Source correspondence

Corresponds to `Exchangeable_Cycles_ArXiv.tex`:
* `\label{def:dir_intchg}`: `PolyhedronInterchangeable`.
* `\label{Lem:dir_intchg_2}`: `polyhedronInterchangeable_iff_expand`,
  `PolyhedronInterchangeable.gleissInterchangeable`.
* `\label{Thm:DirInt_Eq_Rel}`: `polyhedronInterchangeable_equivalence`.
* `\label{Thm:DirInt_Comp}`: `PiExpandRel`, `polyhedronInterchangeable_iff_eqvGen_expand`.
* `\label{Lem:DICE_Irreducible}`, Section 3.1.1 Corollary (`L1717`):
  `exists_mcb_exchange_mem_sdiff`, `piClass_card_inter_eq`.
* `\label{sub:Poly}`: `polyhedronOfCycle`, `sum_polyhedronOfCycle_eq_zero`, `polyhedronSpace`.
* `\label{app:DICE_Proofs}`, `\label{Lem:dir_intchg_3}`: `polyhedronInterchangeable_iff_split`.

## Formalization Notes

* `Lem:dir_intchg_3` (L3441) states that the set of equal-length cycles in `expand M C₁` is `X`,
  omitting `C₂` (which has length `|C₁|` and belongs to `expand M C₁`, whereas `C₂ ∉ X`). Here the
  concluding equality is repaired to `insert C₂ X`; see `Examples.lean` for a counterexample on
  `cycleGraph 3`.
-/

public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset

section PolyhedronInterchangeability

variable {V : Type*} [DecidableEq V]

private lemma zmod2_add_self_pi {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h := add_smul (1 : ZMod 2) (1 : ZMod 2) x
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, zero_smul, one_smul] at h
  exact h.symm

private lemma zmod2_eq_zero_or_one_pi (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma exists_subset_sum_eq_of_mem_span_pi {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {S : Finset M} {v : M}
    (hv : v ∈ Submodule.span (ZMod 2) (S : Set M)) :
    ∃ T : Finset M, T ⊆ S ∧ (∑ x ∈ T, x) = v := by
  classical
  obtain ⟨f, hf⟩ := (Submodule.mem_span_finset' (R := ZMod 2)).mp hv
  let A : Finset ↥S := Finset.univ.filter fun a : ↥S ↦ f a = 1
  refine ⟨A.image Subtype.val, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact a.2
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), Finset.sum_filter, ← hf]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases zmod2_eq_zero_or_one_pi (f a) with h | h <;> simp [h]

private lemma mem_erase_not_mem_of_card_insert_erase {α : Type*} [DecidableEq α]
    {M : Finset α} {c₁ c₂ : α} (hc₂ : c₂ ∈ M) (hcard : (insert c₁ (M.erase c₂)).card = M.card) :
    c₁ ∉ M.erase c₂ := by
  intro hmem
  rw [Finset.insert_eq_of_mem hmem, Finset.card_erase_of_mem hc₂] at hcard
  have hpos : 0 < M.card := Finset.card_pos.mpr ⟨c₂, hc₂⟩
  omega

/-- **Polyhedron-interchangeability (`def:dir_intchg`)**: `C₁, C₂ ∈ RelevantCycles G` are
polyhedron-interchangeable (`pi`) if there exists an MCB `M₂` containing `C₂` such that
`(M₂ \ {C₂}) ∪ {C₁}` is also an MCB. -/
def PolyhedronInterchangeable [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (C₁ C₂ : G.cycleSpace) : Prop :=
  C₁ ∈ RelevantCycles G ∧ C₂ ∈ RelevantCycles G ∧
    ∃ M₂ : Finset G.cycleSpace, IsMCB G M₂ ∧ C₂ ∈ M₂ ∧
      IsMCB G (insert C₁ (M₂.erase C₂))

lemma polyhedronInterchangeable_def [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (C₁ C₂ : G.cycleSpace) :
    PolyhedronInterchangeable G C₁ C₂ ↔
      C₁ ∈ RelevantCycles G ∧ C₂ ∈ RelevantCycles G ∧
        ∃ M₂ : Finset G.cycleSpace, IsMCB G M₂ ∧ C₂ ∈ M₂ ∧
          IsMCB G (insert C₁ (M₂.erase C₂)) := Iff.rfl

lemma PolyhedronInterchangeable.relevant_left [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (h : PolyhedronInterchangeable G C₁ C₂) :
    C₁ ∈ RelevantCycles G := h.1

lemma PolyhedronInterchangeable.relevant_right [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (h : PolyhedronInterchangeable G C₁ C₂) :
    C₂ ∈ RelevantCycles G := h.2.1

theorem PolyhedronInterchangeable.length_eq [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (h : PolyhedronInterchangeable G C₁ C₂) :
    cycleLength C₁ = cycleLength C₂ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rcases h with ⟨_, _, M₂, hM₂, hC₂M₂, hM₁⟩
  have hcard_eq : (insert C₁ (M₂.erase C₂)).card = M₂.card := by
    rw [hM₁.1.card_eq_cyclomaticNumber, hM₂.1.card_eq_cyclomaticNumber]
  have hnot : C₁ ∉ M₂.erase C₂ := mem_erase_not_mem_of_card_insert_erase hC₂M₂ hcard_eq
  have hcost₁ := hM₁.2 M₂ hM₂.1
  have hcost₂ := hM₂.2 (insert C₁ (M₂.erase C₂)) hM₁.1
  have hce := cycleSetCost_erase_insert hC₂M₂ hnot
  omega

/-- **Expansion characterization of `pi` (`Lem:dir_intchg_2`)**: for equal-length relevant cycles
`C₁, C₂`, `PolyhedronInterchangeable G C₁ C₂` iff there exist `X ⊆ RelevantCycles G` with
`C₁, C₂ ∉ X` and an MCB `M₂` containing `insert C₂ X` such that `C₁ = C₂ + ∑ C' ∈ X, C'`,
equivalently `expand M₂ C₁ = insert C₂ X`. -/
theorem polyhedronInterchangeable_iff_expand [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (hC₁ : C₁ ∈ RelevantCycles G) (hC₂ : C₂ ∈ RelevantCycles G)
    (hlen : cycleLength C₁ = cycleLength C₂) :
    PolyhedronInterchangeable G C₁ C₂ ↔
      ∃ X : Finset G.cycleSpace,
        X ⊆ RelevantCycles G ∧ C₁ ∉ X ∧ C₂ ∉ X ∧
        ∃ M₂ : Finset G.cycleSpace, IsMCB G M₂ ∧ insert C₂ X ⊆ M₂ ∧
          C₁ = C₂ + ∑ C' ∈ X, C' ∧ expand M₂ C₁ = insert C₂ X := by
  constructor
  · rintro ⟨_, _, M₂, hM₂, hC₂M₂, hM₁⟩
    have hC₂_mem_exp : C₂ ∈ expand M₂ C₁ := by
      by_contra hnot
      have hsub : insert C₁ (expand M₂ C₁) ⊆ insert C₁ (M₂.erase C₂) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxExp
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun heq ↦ hnot (heq ▸ hxExp), expand_subset hM₂.1 C₁ hxExp⟩)
      have hC₁_not_exp : C₁ ∉ expand M₂ C₁ := by
        intro hC₁_exp
        have hC₁M₂ : C₁ ∈ M₂ := expand_subset hM₂.1 C₁ hC₁_exp
        rw [expand_mem hM₂.1 hC₁M₂, Finset.mem_singleton] at hC₁_exp
        have hC₂_eq : C₁ = C₂ := by
          by_contra hne
          have hC₁_in_er : C₁ ∈ M₂.erase C₂ := Finset.mem_erase.mpr ⟨hne, hC₁M₂⟩
          have hcard : (insert C₁ (M₂.erase C₂)).card = M₂.card := by
            classical
            let _ : Fintype V := Fintype.ofFinite V
            rw [hM₁.1.card_eq_cyclomaticNumber, hM₂.1.card_eq_cyclomaticNumber]
          exact mem_erase_not_mem_of_card_insert_erase hC₂M₂ hcard hC₁_in_er
        rw [← hC₂_eq] at hnot
        exact hnot (by rw [expand_mem hM₂.1 hC₁M₂]; exact Finset.mem_singleton_self _)
      let c : ↥(insert C₁ (M₂.erase C₂)) → ZMod 2 :=
        fun x ↦ if x.1 ∈ insert C₁ (expand M₂ C₁) then 1 else 0
      have hsum_zero : (∑ x : ↥(insert C₁ (M₂.erase C₂)), c x • x.1) = 0 := by
        have hsum_eq : (∑ x : ↥(insert C₁ (M₂.erase C₂)), c x • x.1) =
            ∑ y ∈ insert C₁ (expand M₂ C₁), y := by
          let f : ↥(insert C₁ (M₂.erase C₂)) → G.cycleSpace := fun x ↦ c x • x.1
          have hf : (∑ x : ↥(insert C₁ (M₂.erase C₂)), f x) =
              ∑ y ∈ insert C₁ (M₂.erase C₂),
                if y ∈ insert C₁ (expand M₂ C₁) then y else 0 := by
            refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ x.2)
              (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩)
              (fun x _ ↦ ?_)
            dsimp only [f, c]
            split_ifs with h1 <;> simp
          rw [hf, ← Finset.sum_filter]
          refine Finset.sum_congr (Finset.ext fun y ↦ ?_) (fun _ _ ↦ rfl)
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hy ↦ hsub hy
        rw [hsum_eq, Finset.sum_insert hC₁_not_exp, sum_expand hM₂.1 C₁, zmod2_add_self_pi]
      have hc0 := (Fintype.linearIndependent_iff.mp hM₁.1.1) c hsum_zero
      have hcC₁ := hc0 ⟨C₁, Finset.mem_insert_self _ _⟩
      simp [c] at hcC₁
    let X : Finset G.cycleSpace := (expand M₂ C₁).erase C₂
    have hXsub : X ⊆ M₂ := (Finset.erase_subset C₂ (expand M₂ C₁)).trans (expand_subset hM₂.1 C₁)
    have hXrel : X ⊆ RelevantCycles G := fun x hx ↦ mem_relevantCycles_iff.mpr ⟨M₂, hM₂, hXsub hx⟩
    have hC₁X : C₁ ∉ X := by
      intro hC₁_mem
      have hC₁M₂ : C₁ ∈ M₂ := hXsub hC₁_mem
      rw [expand_mem hM₂.1 hC₁M₂] at hC₂_mem_exp
      have heq := Finset.mem_singleton.mp hC₂_mem_exp
      exact (Finset.mem_erase.mp hC₁_mem).1 heq.symm
    have hC₂X : C₂ ∉ X := Finset.notMem_erase C₂ _
    have hinsSub : insert C₂ X ⊆ M₂ := Finset.insert_subset_iff.mpr ⟨hC₂M₂, hXsub⟩
    have hexp_eq : expand M₂ C₁ = insert C₂ X := (Finset.insert_erase hC₂_mem_exp).symm
    have hsum_eq : C₁ = C₂ + ∑ C' ∈ X, C' := by
      have hs := sum_expand hM₂.1 C₁
      rw [hexp_eq, Finset.sum_insert hC₂X] at hs
      exact hs.symm
    exact ⟨X, hXrel, hC₁X, hC₂X, M₂, hM₂, hinsSub, hsum_eq, hexp_eq⟩
  · rintro ⟨X, _, _, _, M₂, hM₂, _, _, hexp_eq⟩
    refine ⟨hC₁, hC₂, M₂, hM₂, ?_, ?_⟩
    · have := Finset.mem_insert_self C₂ X
      rw [← hexp_eq] at this
      exact expand_subset hM₂.1 C₁ this
    · refine (relevant_mcb_test hM₂ C₁).2.2 C₂ ?_ hlen.symm
      rw [hexp_eq]
      exact Finset.mem_insert_self C₂ X

/-- Polyhedron-interchangeability implies Gleiss interchangeability (Section 3.1.1). -/
theorem PolyhedronInterchangeable.gleissInterchangeable [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {C₁ C₂ : G.cycleSpace} (h : PolyhedronInterchangeable G C₁ C₂) :
    GleissInterchangeable G C₁ C₂ := by
  have hC₁ := h.relevant_left
  have hC₂ := h.relevant_right
  have hlen := h.length_eq
  obtain ⟨X, hXrel, hC₁X, hC₂X, M₂, hM₂, hins, hsum, hexp⟩ :=
    (polyhedronInterchangeable_iff_expand hC₁ hC₂ hlen).mp h
  refine ⟨hC₁, hC₂, hlen, X, hXrel, hC₁X, hC₂X, ?_, hsum, fun C' hC' ↦ ?_⟩
  · let f : ↥(insert C₂ X) → ↥M₂ := fun x ↦ ⟨x.1, hins x.2⟩
    have hf : Function.Injective f :=
      fun _ _ heq ↦ Subtype.ext (congrArg (Subtype.val : ↥M₂ → G.cycleSpace) heq)
    exact hM₂.1.1.comp f hf
  · refine (relevant_mcb_test hM₂ C₁).1 C' ?_
    rw [hexp]
    exact Finset.mem_insert_of_mem hC'

lemma polyhedronInterchangeable_of_split [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (hC₁ : C₁ ∈ RelevantCycles G) (hC₂ : C₂ ∈ RelevantCycles G)
    (hlen : cycleLength C₁ = cycleLength C₂) {X Y M : Finset G.cycleSpace}
    (hXlen : ∀ C ∈ X, cycleLength C = cycleLength C₁) (hC₂X : C₂ ∉ X)
    (hYlen : ∀ C ∈ Y, cycleLength C < cycleLength C₁) (hM : IsMCB G M) (hXM : insert C₂ X ⊆ M)
    (hsum : C₁ = C₂ + (∑ C' ∈ X, C') + ∑ C'' ∈ Y, C'') :
    PolyhedronInterchangeable G C₁ C₂ := by
  obtain ⟨Y', hY'M, hY'le, hY'sum⟩ := smallCycs_to_mcb hM (k := cycleLength C₁ - 1) (Y := Y)
    (fun C hC ↦ by have h := hYlen C hC; omega)
  have hY'lt : ∀ C'' ∈ Y', cycleLength C'' < cycleLength C₁ := by
    intro C'' hC''
    have hpos : 3 ≤ cycleLength C'' :=
      RelevantCycles.three_le_cycleLength (mem_relevantCycles_iff.mpr ⟨M, hM, hY'M hC''⟩)
    have hle := hY'le C'' hC''
    omega
  have hdisj : Disjoint (insert C₂ X) Y' := by
    rw [Finset.disjoint_left]
    intro C h1 h2
    have hlen1 : cycleLength C = cycleLength C₁ := by
      rcases Finset.mem_insert.mp h1 with rfl | h1X
      · exact hlen.symm
      · exact hXlen C h1X
    have hlen2 := hY'lt C h2
    omega
  have hsubM : insert C₂ X ∪ Y' ⊆ M := Finset.union_subset hXM hY'M
  have hsum_union : (∑ C ∈ insert C₂ X ∪ Y', C) = C₁ := by
    rw [Finset.sum_union hdisj, Finset.sum_insert hC₂X, hY'sum, hsum]
  have hexp : expand M C₁ = insert C₂ X ∪ Y' :=
    expand_eq_of_subset_sum_eq hM.1 hsubM hsum_union
  have hC₂_mem : C₂ ∈ expand M C₁ := by
    rw [hexp]
    exact Finset.mem_union_left Y' (Finset.mem_insert_self C₂ X)
  exact ⟨hC₁, hC₂, M, hM, hXM (Finset.mem_insert_self C₂ X),
    (relevant_mcb_test hM C₁).2.2 C₂ hC₂_mem hlen.symm⟩

/-- **Split characterization of `pi` (`Lem:dir_intchg_3`, repaired with `insert C₂ X`)**:
for equal-length relevant cycles `C₁, C₂`, `PolyhedronInterchangeable G C₁ C₂` iff there exist
equal-length cycles `X` (`C₁, C₂ ∉ X`) and strictly shorter cycles `Y` with `insert C₂ X ⊆ M`
for some MCB `M` and `C₁ = C₂ + ∑ X + ∑ Y`; moreover, the equal-length cycles in `expand M C₁`
are precisely `insert C₂ X`. -/
theorem polyhedronInterchangeable_iff_split [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (hC₁ : C₁ ∈ RelevantCycles G) (hC₂ : C₂ ∈ RelevantCycles G)
    (hlen : cycleLength C₁ = cycleLength C₂) :
    PolyhedronInterchangeable G C₁ C₂ ↔
      ∃ X Y : Finset G.cycleSpace,
        (∀ C ∈ X, cycleLength C = cycleLength C₁) ∧ C₁ ∉ X ∧ C₂ ∉ X ∧
        (∀ C ∈ Y, cycleLength C < cycleLength C₁) ∧
        ∃ M : Finset G.cycleSpace, IsMCB G M ∧ insert C₂ X ⊆ M ∧
          C₁ = C₂ + (∑ C' ∈ X, C') + ∑ C'' ∈ Y, C'' ∧
          (expand M C₁).filter (fun C ↦ cycleLength C = cycleLength C₁) = insert C₂ X := by
  constructor
  · intro h
    obtain ⟨Xall, _, hC₁Xall, hC₂Xall, M, hM, hins, hsum, hexp⟩ :=
      (polyhedronInterchangeable_iff_expand hC₁ hC₂ hlen).mp h
    let X : Finset G.cycleSpace := Xall.filter fun C ↦ cycleLength C = cycleLength C₁
    let Y : Finset G.cycleSpace := Xall.filter fun C ↦ cycleLength C < cycleLength C₁
    have hXlen : ∀ C ∈ X, cycleLength C = cycleLength C₁ :=
      fun C hC ↦ (Finset.mem_filter.mp hC).2
    have hYlen : ∀ C ∈ Y, cycleLength C < cycleLength C₁ :=
      fun C hC ↦ (Finset.mem_filter.mp hC).2
    have hXall_le : ∀ C ∈ Xall, cycleLength C ≤ cycleLength C₁ := by
      intro C hC
      refine (relevant_mcb_test hM C₁).1 C ?_
      rw [hexp]
      exact Finset.mem_insert_of_mem hC
    have hUnion : X ∪ Y = Xall := by
      ext C
      simp only [X, Y, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro hC
        rcases eq_or_lt_of_le (hXall_le C hC) with heq | hlt
        · exact Or.inl ⟨hC, heq⟩
        · exact Or.inr ⟨hC, hlt⟩
    have hDisj : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro C h1 h2
      have := hXlen C h1
      have := hYlen C h2
      omega
    have hsum' : C₁ = C₂ + (∑ C' ∈ X, C') + ∑ C'' ∈ Y, C'' := by
      rw [add_assoc, ← Finset.sum_union hDisj, hUnion, ← hsum]
    have hfilt : (expand M C₁).filter (fun C ↦ cycleLength C = cycleLength C₁) = insert C₂ X := by
      rw [hexp]
      ext C
      simp only [Finset.mem_filter, Finset.mem_insert, X]
      constructor
      · rintro ⟨rfl | hC, hCeq⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hC, hCeq⟩
      · rintro (rfl | ⟨hC, hCeq⟩)
        · exact ⟨Or.inl rfl, hlen.symm⟩
        · exact ⟨Or.inr hC, hCeq⟩
    exact ⟨X, Y, hXlen, fun h ↦ hC₁Xall (Finset.mem_filter.mp h).1,
      fun h ↦ hC₂Xall (Finset.mem_filter.mp h).1, hYlen, M, hM,
      (Finset.insert_subset_insert C₂ (Finset.filter_subset _ _)).trans hins, hsum', hfilt⟩
  · rintro ⟨X, Y, hXlen, _, hC₂X, hYlen, M, hM, hins, hsum, _⟩
    exact polyhedronInterchangeable_of_split hC₁ hC₂ hlen hXlen hC₂X hYlen hM hins hsum

/-- Polyhedron-interchangeability is reflexive on `RelevantCycles G` (`Thm:DirInt_Eq_Rel`). -/
theorem polyhedronInterchangeable_refl [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C : G.cycleSpace} (hC : C ∈ RelevantCycles G) : PolyhedronInterchangeable G C C := by
  obtain ⟨M, hM, hCM⟩ := mem_relevantCycles_iff.mp hC
  refine ⟨hC, hC, M, hM, hCM, ?_⟩
  rwa [Finset.insert_erase hCM]

/-- Polyhedron-interchangeability is symmetric (`Thm:DirInt_Eq_Rel`). -/
theorem polyhedronInterchangeable_symm [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (h : PolyhedronInterchangeable G C₁ C₂) :
    PolyhedronInterchangeable G C₂ C₁ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rcases h with ⟨hC₁, hC₂, M₂, hM₂, hC₂M₂, hM₁⟩
  have hcard : (insert C₁ (M₂.erase C₂)).card = M₂.card := by
    rw [hM₁.1.card_eq_cyclomaticNumber, hM₂.1.card_eq_cyclomaticNumber]
  have hnot : C₁ ∉ M₂.erase C₂ := mem_erase_not_mem_of_card_insert_erase hC₂M₂ hcard
  refine ⟨hC₂, hC₁, insert C₁ (M₂.erase C₂), hM₁, Finset.mem_insert_self _ _, ?_⟩
  rw [Finset.erase_insert hnot, Finset.insert_erase hC₂M₂]
  exact hM₂

private lemma greedy_extend_mutuallyRelevant_up_to_shorter [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {L : ℕ}
    {Z₀ T : Finset G.cycleSpace} (hZ₀mr : IsMutuallyRelevant G Z₀)
    (hZ₀len : ∀ z ∈ Z₀, cycleLength z = L)
    (hTrel : T ⊆ RelevantCycles G) (hTlen : ∀ t ∈ T, cycleLength t = L) :
    ∃ Z : Finset G.cycleSpace, Z₀ ⊆ Z ∧ Z ⊆ Z₀ ∪ T ∧ IsMutuallyRelevant G Z ∧
      (∀ z ∈ Z, cycleLength z = L) ∧
      ∀ t ∈ T, ∃ S : Finset G.cycleSpace, S ⊆ Z ∧
        ∃ W : Finset G.cycleSpace, (∀ w ∈ W, cycleLength w < L) ∧
          t = (∑ s ∈ S, s) + ∑ w ∈ W, w := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Z₀, Subset.rfl, Finset.subset_union_left, hZ₀mr, hZ₀len, by simp⟩
  | @insert t T' _ ih =>
    have hT'rel : T' ⊆ RelevantCycles G := fun x hx ↦ hTrel (Finset.mem_insert_of_mem hx)
    have hT'len : ∀ x ∈ T', cycleLength x = L := fun x hx ↦ hTlen x (Finset.mem_insert_of_mem hx)
    obtain ⟨Z, hZ₀Z, hZZ₀T', hZmr, hZlen, hT'span⟩ := ih hT'rel hT'len
    have htrel : t ∈ RelevantCycles G := hTrel (Finset.mem_insert_self t T')
    have htlen : cycleLength t = L := hTlen t (Finset.mem_insert_self t T')
    by_cases hmr : IsMutuallyRelevant G (insert t Z)
    · refine ⟨insert t Z, hZ₀Z.trans (Finset.subset_insert _ _), ?_, hmr, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxZ
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · rcases Finset.mem_union.mp (hZZ₀T' hxZ) with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzZ
        · exact htlen
        · exact hZlen z hzZ
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT'
        · exact ⟨{x}, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), ∅,
            by simp, by simp⟩
        · obtain ⟨S, hSZ, W, hWlt, hx_eq⟩ := hT'span x hxT'
          exact ⟨S, hSZ.trans (Finset.subset_insert _ _), W, hWlt, hx_eq⟩
    · have hinsRel : insert t Z ⊆ RelevantCycles G :=
        Finset.insert_subset_iff.mpr ⟨htrel, hZmr.subset_relevantCycles⟩
      have hinsLen : ∀ c ∈ insert t Z, cycleLength c = L := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcZ
        · exact htlen
        · exact hZlen c hcZ
      obtain ⟨S, hSins, hSne, W, hWlt, hSsum⟩ :=
        (not_isMutuallyRelevant_iff hinsRel hinsLen).mp hmr
      have ht_mem_S : t ∈ S := by
        by_contra hnot
        have hSZ : S ⊆ Z := fun x hx ↦ by
          rcases Finset.mem_insert.mp (hSins hx) with rfl | hxZ
          · exact absurd hx hnot
          · exact hxZ
        have hZrel : Z ⊆ RelevantCycles G := hZmr.subset_relevantCycles
        exact (not_isMutuallyRelevant_iff hZrel hZlen).mpr ⟨S, hSZ, hSne, W, hWlt, hSsum⟩ hZmr
      have hSeraseZ : S.erase t ⊆ Z := fun x hx ↦ by
        rcases Finset.mem_erase.mp hx with ⟨hxne, hxS⟩
        rcases Finset.mem_insert.mp (hSins hxS) with rfl | hxZ
        · exact absurd rfl hxne
        · exact hxZ
      have ht_eq : t = (∑ s ∈ S.erase t, s) + ∑ w ∈ W, w := by
        have hadd := Finset.add_sum_erase S (fun x ↦ x) ht_mem_S
        calc t = (t + ∑ s ∈ S.erase t, s) + ∑ s ∈ S.erase t, s := by
              rw [add_assoc, zmod2_add_self_pi, add_zero]
          _ = (∑ w ∈ W, w) + ∑ s ∈ S.erase t, s := by rw [hadd, hSsum]
          _ = (∑ s ∈ S.erase t, s) + ∑ w ∈ W, w := add_comm _ _
      refine ⟨Z, hZ₀Z, ?_, hZmr, hZlen, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp (hZZ₀T' hx) with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT'
        · exact ⟨S.erase x, hSeraseZ, W, hWlt, ht_eq⟩
        · exact hT'span x hxT'

/-- Polyhedron-interchangeability is transitive (`Thm:DirInt_Eq_Rel`). -/
theorem polyhedronInterchangeable_trans [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ C₃ : G.cycleSpace}
    (h12 : PolyhedronInterchangeable G C₁ C₂) (h23 : PolyhedronInterchangeable G C₂ C₃) :
    PolyhedronInterchangeable G C₁ C₃ := by
  classical
  have hC₁ := h12.relevant_left
  have hC₂ := h12.relevant_right
  have hC₃ := h23.relevant_right
  have hlen₁₂ := h12.length_eq
  have hlen₂₃ := h23.length_eq
  have hlen₁₃ := hlen₁₂.trans hlen₂₃
  let L := cycleLength C₁
  by_cases h13 : C₁ = C₃
  · subst h13; exact polyhedronInterchangeable_refl hC₁
  obtain ⟨X, Y₁, hXlen, _, hC₂X, hY₁lt, M₁, hM₁, hXinsM₁, hsum₁, hfilt₁⟩ :=
    (polyhedronInterchangeable_iff_split hC₁ hC₂ hlen₁₂).mp h12
  have h32 := polyhedronInterchangeable_symm h23
  obtain ⟨Y, Y₂, hYlen, hC₃Y, hC₂Y, hY₂lt, M₂, hM₂, hYinsM₂, hsum₃, hfilt₃⟩ :=
    (polyhedronInterchangeable_iff_split hC₃ hC₂ hlen₂₃.symm).mp h32
  have hYlen' : ∀ y ∈ Y, cycleLength y = L := fun y hy ↦ (hYlen y hy).trans hlen₁₃.symm
  have hY₂lt' : ∀ y ∈ Y₂, cycleLength y < L := fun y hy ↦ by
    have := hY₂lt y hy; omega
  have hYins_C₃_mr : IsMutuallyRelevant G (insert C₃ Y) := by
    have hC₂_mem : C₂ ∈ expand M₂ C₃ := by
      have hmem : C₂ ∈ (expand M₂ C₃).filter (fun C ↦ cycleLength C = cycleLength C₃) := by
        rw [hfilt₃]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_filter.mp hmem).1
    refine (isMutuallyRelevant_def G _).mpr
      ⟨insert C₃ (M₂.erase C₂), (relevant_mcb_test hM₂ C₃).2.2 C₂ hC₂_mem hlen₂₃, fun c hc ↦ ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hcY
    · exact Finset.mem_insert_self _ _
    · have hne : c ≠ C₂ := fun heq ↦ hC₂Y (heq ▸ hcY)
      exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hne, hYinsM₂ (Finset.mem_insert_of_mem hcY)⟩)
  have hZ₀mr : IsMutuallyRelevant G (insert C₂ X) :=
    (isMutuallyRelevant_def G _).mpr ⟨M₁, hM₁, hXinsM₁⟩
  have hZ₀len : ∀ z ∈ insert C₂ X, cycleLength z = L := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hzX
    · exact hlen₁₂.symm
    · exact hXlen z hzX
  have hYrel : Y ⊆ RelevantCycles G := fun y hy ↦
    mem_relevantCycles_iff.mpr ⟨M₂, hM₂, hYinsM₂ (Finset.mem_insert_of_mem hy)⟩
  obtain ⟨Z, hZ₀Z, hZsubU, hZmr, hZlen, hYspan⟩ :=
    greedy_extend_mutuallyRelevant_up_to_shorter hZ₀mr hZ₀len hYrel hYlen'
  obtain ⟨Mₖ, hMₖ, hZMₖ⟩ := (isMutuallyRelevant_def G Z).mp hZmr
  have hchoose : ∀ y : ↥Y, ∃ S : Finset G.cycleSpace, S ⊆ Z ∧
      ∃ W : Finset G.cycleSpace, (∀ w ∈ W, cycleLength w < L) ∧
        y.1 = (∑ s ∈ S, s) + ∑ w ∈ W, w := fun y ↦ hYspan y.1 y.2
  let fS : ↥Y → Finset G.cycleSpace := fun y ↦ (hchoose y).choose
  let fW : ↥Y → Finset G.cycleSpace := fun y ↦ (hchoose y).choose_spec.2.choose
  have hfS_sub : ∀ y : ↥Y, fS y ⊆ Z := fun y ↦ (hchoose y).choose_spec.1
  have hfW_lt : ∀ y : ↥Y, ∀ w ∈ fW y, cycleLength w < L :=
    fun y ↦ (hchoose y).choose_spec.2.choose_spec.1
  have hf_eq : ∀ y : ↥Y, y.1 = (∑ s ∈ fS y, s) + ∑ w ∈ fW y, w :=
    fun y ↦ (hchoose y).choose_spec.2.choose_spec.2
  have hmain_in_span : C₂ + ∑ y : ↥Y, (∑ s ∈ fS y, s) ∈
      Submodule.span (ZMod 2) (Z : Set G.cycleSpace) := by
    refine Submodule.add_mem _ (Submodule.subset_span (Finset.mem_coe.mpr
      (hZ₀Z (Finset.mem_insert_self C₂ X)))) ?_
    refine Submodule.sum_mem _ fun y _ ↦ Submodule.sum_mem _ fun s hs ↦ ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (hfS_sub y hs))
  obtain ⟨U, hUZ, hUsum⟩ := exists_subset_sum_eq_of_mem_span_pi hmain_in_span
  let W_pool : Finset G.cycleSpace := Y₂ ∪ Finset.univ.biUnion fW
  have hW_pool_lt : ∀ w ∈ W_pool, cycleLength w < L := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · exact hY₂lt' w hw1
    · obtain ⟨y, _, hwy⟩ := Finset.mem_biUnion.mp hw2
      exact hfW_lt y w hwy
  have hW_in_span : (∑ y : ↥Y, ∑ w ∈ fW y, w) + ∑ w ∈ Y₂, w ∈
      Submodule.span (ZMod 2) (W_pool : Set G.cycleSpace) := by
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun w hw ↦
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ hw)))
    refine Submodule.sum_mem _ fun y _ ↦ Submodule.sum_mem _ fun w hw ↦ ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, hw⟩)))
  obtain ⟨W_tot, hW_tot_sub, hW_tot_sum⟩ := exists_subset_sum_eq_of_mem_span_pi hW_in_span
  obtain ⟨W', hW'Mₖ, hW'le, hW'sum⟩ := smallCycs_to_mcb hMₖ (k := L - 1) (Y := W_tot)
    (fun w hw ↦ by have := hW_pool_lt w (hW_tot_sub hw); omega)
  have hW'lt : ∀ w ∈ W', cycleLength w < L := by
    intro w hw
    have hpos : 3 ≤ cycleLength w :=
      RelevantCycles.three_le_cycleLength (mem_relevantCycles_iff.mpr ⟨Mₖ, hMₖ, hW'Mₖ hw⟩)
    have := hW'le w hw
    omega
  have hC₃_eq_sum : C₃ = (∑ s ∈ U, s) + ∑ w ∈ W', w := by
    have hsum_Y_split : (∑ y ∈ Y, y) = (∑ y : ↥Y, ∑ s ∈ fS y, s) +
        (∑ y : ↥Y, ∑ w ∈ fW y, w) := by
      rw [← Finset.sum_coe_sort Y (fun y ↦ y)]
      simp_rw [hf_eq, Finset.sum_add_distrib]
    rw [hsum₃, hsum_Y_split, hW'sum, hW_tot_sum, hUsum]
    abel
  have hdisj_UW' : Disjoint U W' := by
    rw [Finset.disjoint_left]
    intro c hcU hcW'
    have h1 := hZlen c (hUZ hcU)
    have h2 := hW'lt c hcW'
    omega
  have hexp_C₃ : expand Mₖ C₃ = U ∪ W' := by
    refine expand_eq_of_subset_sum_eq hMₖ.1 (Finset.union_subset (hUZ.trans hZMₖ) hW'Mₖ) ?_
    rw [Finset.sum_union hdisj_UW', ← hC₃_eq_sum]
  have hCstar : ∃ Cstar ∈ U, Cstar ∉ Y := by
    by_contra hsubY
    push Not at hsubY
    have hC₃_not_U : C₃ ∉ U := fun h ↦ hC₃Y (hsubY C₃ h)
    have hS_sub : insert C₃ U ⊆ insert C₃ Y := Finset.insert_subset_insert C₃ hsubY
    have hS_rel : insert C₃ Y ⊆ RelevantCycles G := hYins_C₃_mr.subset_relevantCycles
    have hS_len : ∀ c ∈ insert C₃ Y, cycleLength c = L := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hcY
      · exact hlen₁₃.symm
      · exact hYlen' c hcY
    have hsum_eq : (∑ c ∈ insert C₃ U, c) = ∑ w ∈ W', w := by
      rw [Finset.sum_insert hC₃_not_U, hC₃_eq_sum]
      calc ((∑ s ∈ U, s) + ∑ w ∈ W', w) + ∑ s ∈ U, s
          = ((∑ s ∈ U, s) + ∑ s ∈ U, s) + ∑ w ∈ W', w := by abel
        _ = ∑ w ∈ W', w := by rw [zmod2_add_self_pi, zero_add]
    exact (not_isMutuallyRelevant_iff hS_rel hS_len).mpr
      ⟨insert C₃ U, hS_sub, Finset.insert_nonempty C₃ U, W', hW'lt, hsum_eq⟩ hYins_C₃_mr
  obtain ⟨Cstar, hCstar_U, hCstar_not_Y⟩ := hCstar
  have hCstar_in_Z₀ : Cstar ∈ insert C₂ X := by
    rcases Finset.mem_union.mp (hZsubU (hUZ hCstar_U)) with h1 | h2
    · exact h1
    · exact absurd h2 hCstar_not_Y
  have hCstar_len : cycleLength Cstar = L := hZlen Cstar (hUZ hCstar_U)
  have hCstar_exp_C₃ : Cstar ∈ expand Mₖ C₃ := by
    rw [hexp_C₃]; exact Finset.mem_union_left W' hCstar_U
  by_cases hC₃_mem_Mₖ : C₃ ∈ Mₖ
  · have hexp3 : expand Mₖ C₃ = {C₃} := expand_mem hMₖ.1 hC₃_mem_Mₖ
    rw [hexp3, Finset.mem_singleton] at hCstar_exp_C₃
    have hC₃_in_Z₀ : C₃ ∈ insert C₂ X := hCstar_exp_C₃ ▸ hCstar_in_Z₀
    have hC₃_mem_exp₁ : C₃ ∈ expand M₁ C₁ := by
      have hmem : C₃ ∈ (expand M₁ C₁).filter (fun C ↦ cycleLength C = cycleLength C₁) := by
        rw [hfilt₁]; exact hC₃_in_Z₀
      exact (Finset.mem_filter.mp hmem).1
    exact ⟨hC₁, hC₃, M₁, hM₁, hXinsM₁ hC₃_in_Z₀,
      (relevant_mcb_test hM₁ C₁).2.2 C₃ hC₃_mem_exp₁ hlen₁₃.symm⟩
  · have hCstar_exp_C₁ : Cstar ∈ expand Mₖ C₁ := by
      obtain ⟨Y₁', hY₁'Mₖ, hY₁'le, hY₁'sum⟩ := smallCycs_to_mcb hMₖ (k := L - 1) (Y := Y₁)
        (fun w hw ↦ by have := hY₁lt w hw; omega)
      have hY₁'lt : ∀ w ∈ Y₁', cycleLength w < L := by
        intro w hw
        have hpos : 3 ≤ cycleLength w :=
          RelevantCycles.three_le_cycleLength (mem_relevantCycles_iff.mpr ⟨Mₖ, hMₖ, hY₁'Mₖ hw⟩)
        have := hY₁'le w hw
        omega
      have hdisj₁ : Disjoint (insert C₂ X) Y₁' := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        have h1 := hZ₀len c hc1
        have h2 := hY₁'lt c hc2
        omega
      have hexp₁ : expand Mₖ C₁ = insert C₂ X ∪ Y₁' := by
        refine expand_eq_of_subset_sum_eq hMₖ.1
          (Finset.union_subset (Finset.Subset.trans (Subset.rfl) (fun x hx ↦ hZMₖ (hZ₀Z hx)))
            hY₁'Mₖ) ?_
        rw [Finset.sum_union hdisj₁, Finset.sum_insert hC₂X, hY₁'sum, hsum₁]
      rw [hexp₁]
      exact Finset.mem_union_left Y₁' hCstar_in_Z₀
    let M : Finset G.cycleSpace := insert C₃ (Mₖ.erase Cstar)
    have hM : IsMCB G M := (relevant_mcb_test hMₖ C₃).2.2 Cstar hCstar_exp_C₃
      (hCstar_len.trans hlen₁₃)
    have hCstar_not_exp13 : Cstar ∉ expand Mₖ (C₁ + C₃) := by
      rw [expand_add hMₖ.1 C₁ C₃, Finset.mem_symmDiff]
      rintro (⟨_, hnot⟩ | ⟨_, hnot⟩)
      · exact hnot hCstar_exp_C₃
      · exact hnot hCstar_exp_C₁
    have hexp13_sub_M : expand Mₖ (C₁ + C₃) ⊆ M := by
      intro x hx
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ?_)
      exact ⟨fun heq ↦ hCstar_not_exp13 (heq ▸ hx), expand_subset hMₖ.1 (C₁ + C₃) hx⟩
    have hexp13_eq : expand M (C₁ + C₃) = expand Mₖ (C₁ + C₃) :=
      expand_eq_of_subset_sum_eq hM.1 hexp13_sub_M (sum_expand hMₖ.1 (C₁ + C₃))
    have hexpM_C₁ : expand M C₁ = symmDiff (expand Mₖ (C₁ + C₃)) {C₃} := by
      have hC₁_eq : C₁ = (C₁ + C₃) + C₃ := by
        rw [add_assoc, zmod2_add_self_pi, add_zero]
      conv_lhs => rw [hC₁_eq]
      rw [expand_add hM.1 (C₁ + C₃) C₃, hexp13_eq, expand_mem hM.1 (Finset.mem_insert_self C₃ _)]
    have hC₃_not_exp13 : C₃ ∉ expand Mₖ (C₁ + C₃) := fun h ↦
      hC₃_mem_Mₖ (expand_subset hMₖ.1 (C₁ + C₃) h)
    have hC₃_mem_expM : C₃ ∈ expand M C₁ := by
      rw [hexpM_C₁, Finset.mem_symmDiff]
      exact Or.inr ⟨Finset.mem_singleton_self C₃, hC₃_not_exp13⟩
    exact ⟨hC₁, hC₃, M, hM, Finset.mem_insert_self C₃ _,
      (relevant_mcb_test hM C₁).2.2 C₃ hC₃_mem_expM hlen₁₃.symm⟩

/-- Polyhedron-interchangeability is an equivalence relation on `RelevantCycles G`
(`Thm:DirInt_Eq_Rel`). -/
theorem polyhedronInterchangeable_equivalence [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    Equivalence (fun a b : RelevantCycles G ↦ PolyhedronInterchangeable G a.1 b.1) :=
  ⟨fun a ↦ polyhedronInterchangeable_refl a.2, fun h ↦ polyhedronInterchangeable_symm h,
    fun h1 h2 ↦ polyhedronInterchangeable_trans h1 h2⟩

/-- Bipartite adjacency relation over a fixed MCB `M` connecting non-basis relevant cycles `a ∉ M`
to equal-length basis cycles `b ∈ expand M a ⊆ M` (`Thm:DirInt_Comp`). -/
def PiExpandRel [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (M : Finset G.cycleSpace) (a b : RelevantCycles G) : Prop :=
  a.1 ∉ M ∧ b.1 ∈ M ∧ b.1 ∈ expand M a.1 ∧ cycleLength a.1 = cycleLength b.1

lemma piExpandRel_def [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (M : Finset G.cycleSpace) (a b : RelevantCycles G) :
    PiExpandRel G M a b ↔
      a.1 ∉ M ∧ b.1 ∈ M ∧ b.1 ∈ expand M a.1 ∧ cycleLength a.1 = cycleLength b.1 := Iff.rfl

private lemma polyhedronInterchangeable_of_mem_expand [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {M : Finset G.cycleSpace} (hM : IsMCB G M)
    {C₁ C₂ : G.cycleSpace} (hC₁ : C₁ ∈ RelevantCycles G) (hC₂M : C₂ ∈ M)
    (hC₂_exp : C₂ ∈ expand M C₁) (hlen : cycleLength C₁ = cycleLength C₂) :
    PolyhedronInterchangeable G C₁ C₂ :=
  ⟨hC₁, mem_relevantCycles_iff.mpr ⟨M, hM, hC₂M⟩, M, hM, hC₂M,
    (relevant_mcb_test hM C₁).2.2 C₂ hC₂_exp hlen.symm⟩

private lemma eqvGen_piExpandRel_step_to_basis [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {M : Finset G.cycleSpace} (hM : IsMCB G M) {s B : G.cycleSpace}
    (hs : s ∈ RelevantCycles G) (hBM : B ∈ M) (hB_exp : B ∈ expand M s)
    (hlen : cycleLength s = cycleLength B) :
    Relation.EqvGen (PiExpandRel G M) ⟨s, hs⟩ ⟨B, mem_relevantCycles_iff.mpr ⟨M, hM, hBM⟩⟩ := by
  by_cases hsM : s ∈ M
  · rw [expand_mem hM.1 hsM, Finset.mem_singleton] at hB_exp
    subst hB_exp
    exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ ⟨hsM, hBM, hB_exp, hlen⟩

private lemma eqvGen_piExpandRel_step [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {M : Finset G.cycleSpace} (hM : IsMCB G M) {W X₀ S : Finset G.cycleSpace}
    {C₁ C₂ : G.cycleSpace} (hC₂ : C₂ ∈ RelevantCycles G) (hW_eq : W = insert C₁ X₀)
    (hW_rel : W ⊆ RelevantCycles G) {L : ℕ} (hW_len : ∀ w ∈ W, cycleLength w = L)
    (hX₀_mr : IsMutuallyRelevant G X₀)
    (hW_filt : (expand M (∑ w ∈ W, w)).filter (fun B ↦ cycleLength B = L) = ∅)
    (hSW : S ⊆ W) (hC₁S : C₁ ∉ S) (hC₂S : C₂ ∈ S)
    (hEqv : ∀ s : RelevantCycles G, s.1 ∈ S → Relation.EqvGen (PiExpandRel G M) ⟨C₂, hC₂⟩ s) :
    ∃ x ∈ W \ S, ∀ hx : x ∈ RelevantCycles G,
      Relation.EqvGen (PiExpandRel G M) ⟨C₂, hC₂⟩ ⟨x, hx⟩ := by
  have hSX₀ : S ⊆ X₀ := fun s hs ↦ by
    have hsW := hSW hs
    rw [hW_eq, Finset.mem_insert] at hsW
    rcases hsW with rfl | hsX₀
    · exact absurd hs hC₁S
    · exact hsX₀
  have hSmr : IsMutuallyRelevant G S := hX₀_mr.subset hSX₀
  have hSrel : S ⊆ RelevantCycles G := hSW.trans hW_rel
  have hSlen : ∀ s ∈ S, cycleLength s = L := fun s hs ↦ hW_len s (hSW hs)
  have hExp_S_le : ∀ B ∈ expand M (∑ s ∈ S, s), cycleLength B ≤ L := by
    intro B hB
    have hbi := mem_expand_sum_mem_biUnion hM.1 S (fun x ↦ x) hB
    obtain ⟨s, hsS, hBs⟩ := Finset.mem_biUnion.mp hbi
    exact ((relevant_mcb_test hM s).1 B hBs).trans_eq (hSlen s hsS)
  have hEx_B : ∃ B ∈ expand M (∑ s ∈ S, s), cycleLength B = L := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ B ∈ expand M (∑ s ∈ S, s), cycleLength B < L := fun B hB ↦
      lt_of_le_of_ne (hExp_S_le B hB) (hnone B hB)
    exact (not_isMutuallyRelevant_iff hSrel hSlen).mpr
      ⟨S, Subset.rfl, ⟨C₂, hC₂S⟩, expand M (∑ s ∈ S, s), hlt, (sum_expand hM.1 _).symm⟩ hSmr
  obtain ⟨B, hB_expS, hB_len⟩ := hEx_B
  have hBM : B ∈ M := expand_subset hM.1 _ hB_expS
  have hB_rel : B ∈ RelevantCycles G := mem_relevantCycles_iff.mpr ⟨M, hM, hBM⟩
  have hB_in_biS := mem_expand_sum_mem_biUnion hM.1 S (fun x ↦ x) hB_expS
  obtain ⟨s, hsS, hBs⟩ := Finset.mem_biUnion.mp hB_in_biS
  have hsB_eqv : Relation.EqvGen (PiExpandRel G M) ⟨s, hSrel hsS⟩ ⟨B, hB_rel⟩ :=
    eqvGen_piExpandRel_step_to_basis hM (hSrel hsS) hBM hBs ((hSlen s hsS).trans hB_len.symm)
  have hC₂B_eqv : Relation.EqvGen (PiExpandRel G M) ⟨C₂, hC₂⟩ ⟨B, hB_rel⟩ :=
    Relation.EqvGen.trans _ _ _ (hEqv ⟨s, hSrel hsS⟩ hsS) hsB_eqv
  have hW_split : (∑ w ∈ W, w) = (∑ s ∈ S, s) + ∑ x ∈ W \ S, x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff (s := S) (t := W)),
      Finset.union_sdiff_of_subset hSW]
  have hB_not_W : B ∉ expand M (∑ w ∈ W, w) := by
    intro hmem
    have : B ∈ (expand M (∑ w ∈ W, w)).filter (fun x ↦ cycleLength x = L) :=
      Finset.mem_filter.mpr ⟨hmem, hB_len⟩
    rw [hW_filt] at this
    exact Finset.notMem_empty _ this
  have hB_expWS : B ∈ expand M (∑ x ∈ W \ S, x) := by
    rw [hW_split, expand_add hM.1] at hB_not_W
    by_contra hnot
    exact hB_not_W (Finset.mem_symmDiff.mpr (Or.inl ⟨hB_expS, hnot⟩))
  have hB_in_biWS := mem_expand_sum_mem_biUnion hM.1 (W \ S) (fun x ↦ x) hB_expWS
  obtain ⟨x, hxWS, hBx⟩ := Finset.mem_biUnion.mp hB_in_biWS
  have hxW : x ∈ W := (Finset.mem_sdiff.mp hxWS).1
  refine ⟨x, hxWS, fun hxrel ↦ ?_⟩
  have hxB_eqv : Relation.EqvGen (PiExpandRel G M) ⟨x, hxrel⟩ ⟨B, hB_rel⟩ :=
    eqvGen_piExpandRel_step_to_basis hM hxrel hBM hBx ((hW_len x hxW).trans hB_len.symm)
  exact Relation.EqvGen.trans _ _ _ hC₂B_eqv (Relation.EqvGen.symm _ _ hxB_eqv)

private lemma eqvGen_piExpandRel_extend [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {M : Finset G.cycleSpace} (hM : IsMCB G M) {W X₀ : Finset G.cycleSpace} {C₁ C₂ : G.cycleSpace}
    (hC₂ : C₂ ∈ RelevantCycles G) (hW_eq : W = insert C₁ X₀)
    (hW_rel : W ⊆ RelevantCycles G) {L : ℕ} (hW_len : ∀ w ∈ W, cycleLength w = L)
    (hX₀_mr : IsMutuallyRelevant G X₀)
    (hW_filt : (expand M (∑ w ∈ W, w)).filter (fun B ↦ cycleLength B = L) = ∅)
    (n : ℕ) (S : Finset G.cycleSpace) (hSW : S ⊆ W) (hC₂S : C₂ ∈ S) (hcard : (W \ S).card ≤ n)
    (hEqv : ∀ s : RelevantCycles G, s.1 ∈ S → Relation.EqvGen (PiExpandRel G M) ⟨C₂, hC₂⟩ s) :
    Relation.EqvGen (PiExpandRel G M) ⟨C₂, hC₂⟩
      ⟨C₁, hW_rel (hW_eq ▸ Finset.mem_insert_self _ _)⟩ := by
  induction n generalizing S with
  | zero =>
    have hWS_empty : W \ S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hC₁S : C₁ ∈ S := by
      by_contra hnot
      have hmem : C₁ ∈ W \ S := Finset.mem_sdiff.mpr ⟨hW_eq ▸ Finset.mem_insert_self _ _, hnot⟩
      rw [hWS_empty] at hmem
      exact Finset.notMem_empty _ hmem
    exact hEqv ⟨C₁, hW_rel (hW_eq ▸ Finset.mem_insert_self _ _)⟩ hC₁S
  | succ n ih =>
    by_cases hC₁S : C₁ ∈ S
    · exact hEqv ⟨C₁, hW_rel (hW_eq ▸ Finset.mem_insert_self _ _)⟩ hC₁S
    · obtain ⟨x, hxWS, hxEqv⟩ :=
        eqvGen_piExpandRel_step hM hC₂ hW_eq hW_rel hW_len hX₀_mr hW_filt hSW hC₁S hC₂S hEqv
      have hxW : x ∈ W := (Finset.mem_sdiff.mp hxWS).1
      have hS'_sub : insert x S ⊆ W := Finset.insert_subset_iff.mpr ⟨hxW, hSW⟩
      have hWS'_lt : W \ insert x S = (W \ S).erase x := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨hzW, hnot⟩ ↦ ⟨fun heq ↦ hnot (Or.inl heq), hzW, fun h ↦ hnot (Or.inr h)⟩,
          fun ⟨hne, hzW, hnot⟩ ↦ ⟨hzW, fun h ↦ h.elim hne hnot⟩⟩
      have hcard' : (W \ insert x S).card ≤ n := by
        rw [hWS'_lt, Finset.card_erase_of_mem hxWS]
        omega
      refine ih (insert x S) hS'_sub (Finset.mem_insert_of_mem hC₂S) hcard' fun s hs' ↦ ?_
      rcases Finset.mem_insert.mp hs' with hsx | hs'S
      · have hsEq : s = ⟨x, hW_rel hxW⟩ := Subtype.ext hsx
        rw [hsEq]
        exact hxEqv (hW_rel hxW)
      · exact hEqv s hs'S

/-- **Single-MCB computation of `pi` classes (`Thm:DirInt_Comp`)**: for any fixed MCB `M`, two
relevant cycles lie in the same `pi` class iff they belong to the same connected component of the
bipartite expansion graph `PiExpandRel G M`. -/
theorem polyhedronInterchangeable_iff_eqvGen_expand [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {M : Finset G.cycleSpace} (hM : IsMCB G M) (a b : RelevantCycles G) :
    PolyhedronInterchangeable G a.1 b.1 ↔ Relation.EqvGen (PiExpandRel G M) a b := by
  constructor
  · intro hab
    have hba := polyhedronInterchangeable_symm hab
    by_cases heq : b = a
    · subst heq; exact Relation.EqvGen.refl _
    have hC₁C₂_ne : a.1 ≠ b.1 := fun h ↦ heq (Subtype.ext h.symm)
    obtain ⟨X, Y, hXlen, hC₁X, hC₂X, hYlt, M₂, hM₂, hins, hsum, _⟩ :=
      (polyhedronInterchangeable_iff_split a.2 b.2 hab.length_eq).mp hab
    let L := cycleLength a.1
    let X₀ : Finset G.cycleSpace := insert b.1 X
    let W : Finset G.cycleSpace := insert a.1 X₀
    have hW_rel : W ⊆ RelevantCycles G := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwX₀
      · exact a.2
      · exact mem_relevantCycles_iff.mpr ⟨M₂, hM₂, hins hwX₀⟩
    have hW_len : ∀ w ∈ W, cycleLength w = L := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwX₀
      · rfl
      · rcases Finset.mem_insert.mp hwX₀ with rfl | hwX
        · exact hab.length_eq.symm
        · exact hXlen w hwX
    have hC₁_not_X₀ : a.1 ∉ X₀ := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · exact hC₁C₂_ne h
      · exact hC₁X h
    have hsum_W : (∑ w ∈ W, w) = ∑ y ∈ Y, y := by
      rw [Finset.sum_insert hC₁_not_X₀, Finset.sum_insert hC₂X, hsum]
      calc b.1 + (∑ C' ∈ X, C') + (∑ C'' ∈ Y, C'') + (b.1 + ∑ C' ∈ X, C')
          = ((b.1 + ∑ C' ∈ X, C') + (b.1 + ∑ C' ∈ X, C')) + ∑ C'' ∈ Y, C'' := by
              rw [add_assoc (b.1 + ∑ C' ∈ X, C') (∑ C'' ∈ Y, C'') _,
                add_comm (∑ C'' ∈ Y, C'') _, ← add_assoc]
        _ = ∑ y ∈ Y, y := by rw [zmod2_add_self_pi, zero_add]
    obtain ⟨Y', hY'M, hY'le, hY'sum⟩ := smallCycs_to_mcb hM (k := L - 1) (Y := Y)
      (fun y hy ↦ by have := hYlt y hy; omega)
    have hexp_W : expand M (∑ w ∈ W, w) = Y' :=
      expand_eq_of_subset_sum_eq hM.1 hY'M (hY'sum.trans hsum_W.symm)
    have hW_filt : (expand M (∑ w ∈ W, w)).filter (fun B ↦ cycleLength B = L) = ∅ := by
      rw [hexp_W, Finset.filter_eq_empty_iff]
      intro y hy hleny
      have hpos : 3 ≤ cycleLength y :=
        RelevantCycles.three_le_cycleLength (mem_relevantCycles_iff.mpr ⟨M, hM, hY'M hy⟩)
      have := hY'le y hy
      omega
    have hX₀_mr : IsMutuallyRelevant G X₀ := (isMutuallyRelevant_def G X₀).mpr ⟨M₂, hM₂, hins⟩
    have hres := eqvGen_piExpandRel_extend hM b.2 rfl hW_rel hW_len hX₀_mr hW_filt
      W.card {b.1} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _))) (Finset.mem_singleton_self _)
      (Finset.card_le_card Finset.sdiff_subset)
      (fun s hs ↦ by
        have hsb : s = b := Subtype.ext (Finset.mem_singleton.mp hs)
        rw [hsb]
        exact Relation.EqvGen.refl _)
    exact Relation.EqvGen.symm _ _ hres
  · intro heqv
    induction heqv with
    | rel x y hxy =>
      exact polyhedronInterchangeable_of_mem_expand hM x.2 hxy.2.1 hxy.2.2.1 hxy.2.2.2
    | refl x => exact polyhedronInterchangeable_refl x.2
    | symm _ _ _ ih => exact polyhedronInterchangeable_symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact polyhedronInterchangeable_trans ih1 ih2

/-- Given two MCBs `M₁, M₂` and a cycle `C₂ ∈ M₂ \ M₁`, there exists `C₁ ∈ M₁ \ M₂` such that
`(M₁ \ {C₁}) ∪ {C₂}` is an MCB and `PolyhedronInterchangeable G C₁ C₂` (`Lem:DICE_Irreducible`). -/
theorem exists_mcb_exchange_of_mem_sdiff [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {M₁ M₂ : Finset G.cycleSpace} (hM₁ : IsMCB G M₁) (hM₂ : IsMCB G M₂)
    {C₂ : G.cycleSpace} (hC₂ : C₂ ∈ M₂ \ M₁) :
    ∃ C₁ ∈ M₁ \ M₂, IsMCB G (insert C₂ (M₁.erase C₁)) ∧ PolyhedronInterchangeable G C₁ C₂ := by
  have hC₂M₂ : C₂ ∈ M₂ := (Finset.mem_sdiff.mp hC₂).1
  have hC₂notM₁ : C₂ ∉ M₁ := (Finset.mem_sdiff.mp hC₂).2
  have hC₂rel : C₂ ∈ RelevantCycles G := mem_relevantCycles_iff.mpr ⟨M₂, hM₂, hC₂M₂⟩
  let L := cycleLength C₂
  let S_eq : Finset G.cycleSpace := (expand M₁ C₂).filter fun B ↦ cycleLength B = L
  let Y_lt : Finset G.cycleSpace := (expand M₁ C₂).filter fun B ↦ cycleLength B < L
  have hUnion : S_eq ∪ Y_lt = expand M₁ C₂ := by
    ext B
    simp only [S_eq, Y_lt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hB
      have hle := (relevant_mcb_test hM₁ C₂).1 B hB
      rcases eq_or_lt_of_le hle with h | h
      · exact Or.inl ⟨hB, h⟩
      · exact Or.inr ⟨hB, h⟩
  have hDisj : Disjoint S_eq Y_lt := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    omega
  have hC₂_not_Seq : C₂ ∉ S_eq := fun h ↦
    hC₂notM₁ (expand_subset hM₁.1 C₂ (Finset.mem_filter.mp h).1)
  have hsum : (∑ B ∈ insert C₂ S_eq, B) = ∑ B ∈ Y_lt, B := by
    have hs := sum_expand hM₁.1 C₂
    rw [← hUnion, Finset.sum_union hDisj] at hs
    rw [Finset.sum_insert hC₂_not_Seq, ← hs]
    calc (∑ B ∈ S_eq, B) + (∑ B ∈ Y_lt, B) + ∑ B ∈ S_eq, B
        = ((∑ B ∈ S_eq, B) + ∑ B ∈ S_eq, B) + ∑ B ∈ Y_lt, B := by
            rw [add_assoc, add_comm (∑ B ∈ Y_lt, B) _, ← add_assoc]
      _ = ∑ B ∈ Y_lt, B := by rw [zmod2_add_self_pi, zero_add]
  have hrel_ins : insert C₂ S_eq ⊆ RelevantCycles G := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hBS
    · exact hC₂rel
    · exact mem_relevantCycles_iff.mpr
        ⟨M₁, hM₁, expand_subset hM₁.1 C₂ (Finset.mem_filter.mp hBS).1⟩
  have hlen_ins : ∀ B ∈ insert C₂ S_eq, cycleLength B = L := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hBS
    · rfl
    · exact (Finset.mem_filter.mp hBS).2
  have hnot_mr : ¬ IsMutuallyRelevant G (insert C₂ S_eq) :=
    (not_isMutuallyRelevant_iff hrel_ins hlen_ins).mpr
      ⟨insert C₂ S_eq, Subset.rfl, Finset.insert_nonempty C₂ S_eq, Y_lt,
        fun B hB ↦ (Finset.mem_filter.mp hB).2, hsum⟩
  have hnot_sub_M₂ : ¬ (insert C₂ S_eq ⊆ M₂) :=
    fun hsub ↦ hnot_mr ((isMutuallyRelevant_def G _).mpr ⟨M₂, hM₂, hsub⟩)
  rw [Finset.not_subset] at hnot_sub_M₂
  obtain ⟨C₁, hC₁_mem, hC₁_notM₂⟩ := hnot_sub_M₂
  have hC₁_Seq : C₁ ∈ S_eq := by
    rcases Finset.mem_insert.mp hC₁_mem with rfl | hC₁S
    · exact absurd hC₂M₂ hC₁_notM₂
    · exact hC₁S
  have hC₁_exp : C₁ ∈ expand M₁ C₂ := (Finset.mem_filter.mp hC₁_Seq).1
  have hC₁_len : cycleLength C₁ = L := (Finset.mem_filter.mp hC₁_Seq).2
  have hC₁_M₁ : C₁ ∈ M₁ := expand_subset hM₁.1 C₂ hC₁_exp
  have hMCB' : IsMCB G (insert C₂ (M₁.erase C₁)) :=
    (relevant_mcb_test hM₁ C₂).2.2 C₁ hC₁_exp hC₁_len
  have hC₁rel : C₁ ∈ RelevantCycles G := mem_relevantCycles_iff.mpr ⟨M₁, hM₁, hC₁_M₁⟩
  refine ⟨C₁, Finset.mem_sdiff.mpr ⟨hC₁_M₁, hC₁_notM₂⟩, hMCB', ?_⟩
  exact polyhedronInterchangeable_symm ⟨hC₂rel, hC₁rel, M₁, hM₁, hC₁_M₁, hMCB'⟩

/-- **Exchangeability between distinct MCBs (`Lem:DICE_Irreducible`)**: for any distinct MCBs
`M₁ ≠ M₂`, there exist `C₁ ∈ M₁ \ M₂` and `C₂ ∈ M₂ \ M₁` such that `(M₁ \ {C₁}) ∪ {C₂}` is an
MCB. -/
theorem exists_mcb_exchange_mem_sdiff [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {M₁ M₂ : Finset G.cycleSpace} (hM₁ : IsMCB G M₁) (hM₂ : IsMCB G M₂) (hne : M₁ ≠ M₂) :
    ∃ C₁ ∈ M₁ \ M₂, ∃ C₂ ∈ M₂ \ M₁, IsMCB G (insert C₂ (M₁.erase C₁)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hne_sdiff : (M₂ \ M₁).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hcard : M₂.card = M₁.card := by
      rw [hM₂.1.card_eq_cyclomaticNumber, hM₁.1.card_eq_cyclomaticNumber]
    exact hne (Finset.eq_of_subset_of_card_le hemp hcard.ge).symm
  obtain ⟨C₂, hC₂⟩ := hne_sdiff
  obtain ⟨C₁, hC₁, hMCB', _⟩ := exists_mcb_exchange_of_mem_sdiff hM₁ hM₂ hC₂
  exact ⟨C₁, hC₁, C₂, hC₂, hMCB'⟩

/-- The `pi` equivalence class of `C` inside `RelevantCycles G` (empty if
`C ∉ RelevantCycles G`). -/
@[expose] noncomputable def piClass [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (C : G.cycleSpace) : Finset G.cycleSpace :=
  by
    classical
    exact (RelevantCycles G).filter fun C' ↦ PolyhedronInterchangeable G C C'

@[simp]
lemma mem_piClass_iff [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C C' : G.cycleSpace} :
    C' ∈ piClass G C ↔ C' ∈ RelevantCycles G ∧ PolyhedronInterchangeable G C C' := by
  classical
  dsimp only [piClass]
  exact Finset.mem_filter

private lemma piClass_card_inter_eq_aux [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (C : G.cycleSpace) :
    ∀ n : ℕ, ∀ M₁ M₂ : Finset G.cycleSpace, IsMCB G M₁ → IsMCB G M₂ →
      (M₂ \ M₁).card ≤ n → (M₁ ∩ piClass G C).card = (M₂ ∩ piClass G C).card
  | 0, M₁, M₂, hM₁, hM₂, hcard => by
    classical
    let _ : Fintype V := Fintype.ofFinite V
    have hemp : M₂ \ M₁ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hsub : M₂ ⊆ M₁ := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have heq_card : M₂.card = M₁.card := by
      rw [hM₂.1.card_eq_cyclomaticNumber, hM₁.1.card_eq_cyclomaticNumber]
    have hEq : M₁ = M₂ := (Finset.eq_of_subset_of_card_le hsub heq_card.ge).symm
    subst hEq; rfl
  | n + 1, M₁, M₂, hM₁, hM₂, hcard => by
    classical
    by_cases hM : M₂ \ M₁ = ∅
    · exact piClass_card_inter_eq_aux C 0 M₁ M₂ hM₁ hM₂ (by rw [hM]; simp)
    · obtain ⟨C₂, hC₂⟩ := Finset.nonempty_iff_ne_empty.mpr hM
      obtain ⟨C₁, hC₁, hMCB', hpi12⟩ := exists_mcb_exchange_of_mem_sdiff hM₁ hM₂ hC₂
      have hC₁M₁ : C₁ ∈ M₁ := (Finset.mem_sdiff.mp hC₁).1
      have hC₁notM₂ : C₁ ∉ M₂ := (Finset.mem_sdiff.mp hC₁).2
      have hC₂M₂ : C₂ ∈ M₂ := (Finset.mem_sdiff.mp hC₂).1
      have hC₂notM₁ : C₂ ∉ M₁ := (Finset.mem_sdiff.mp hC₂).2
      let M₁' := insert C₂ (M₁.erase C₁)
      have hsdiff_sub : M₂ \ M₁' ⊆ (M₂ \ M₁).erase C₂ := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxM₂, hxnotM₁'⟩
        refine Finset.mem_erase.mpr ⟨fun heq ↦ hxnotM₁' (heq ▸ Finset.mem_insert_self _ _), ?_⟩
        refine Finset.mem_sdiff.mpr ⟨hxM₂, fun hxM₁ ↦ hxnotM₁' ?_⟩
        have hxne1 : x ≠ C₁ := fun heq ↦ hC₁notM₂ (heq ▸ hxM₂)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxne1, hxM₁⟩)
      have hcard' : (M₂ \ M₁').card ≤ n := by
        have h1 := Finset.card_le_card hsdiff_sub
        rw [Finset.card_erase_of_mem hC₂] at h1
        omega
      have ih := piClass_card_inter_eq_aux C n M₁' M₂ hMCB' hM₂ hcard'
      have hC₁_iff_C₂ : C₁ ∈ piClass G C ↔ C₂ ∈ piClass G C := by
        simp only [mem_piClass_iff]
        exact ⟨fun ⟨_, h⟩ ↦ ⟨hpi12.relevant_right, polyhedronInterchangeable_trans h hpi12⟩,
          fun ⟨_, h⟩ ↦ ⟨hpi12.relevant_left,
            polyhedronInterchangeable_trans h (polyhedronInterchangeable_symm hpi12)⟩⟩
      have hcard_eq : (M₁ ∩ piClass G C).card = (M₁' ∩ piClass G C).card := by
        by_cases hmem1 : C₁ ∈ piClass G C
        · have hmem2 : C₂ ∈ piClass G C := hC₁_iff_C₂.mp hmem1
          have hset_eq : M₁' ∩ piClass G C = insert C₂ ((M₁ ∩ piClass G C).erase C₁) := by
            ext x
            simp only [M₁', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hx1, hxM₁⟩, hxP⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx1, hxM₁, hxP⟩
            · rintro (rfl | ⟨hx1, hxM₁, hxP⟩)
              · exact ⟨Or.inl rfl, hmem2⟩
              · exact ⟨Or.inr ⟨hx1, hxM₁⟩, hxP⟩
          rw [hset_eq]
          have hC₂not : C₂ ∉ (M₁ ∩ piClass G C).erase C₁ :=
            fun h ↦ hC₂notM₁ (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).1
          rw [Finset.card_insert_of_notMem hC₂not,
            Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hC₁M₁, hmem1⟩)]
        · have hmem2 : C₂ ∉ piClass G C := fun h ↦ hmem1 (hC₁_iff_C₂.mpr h)
          have hset_eq : M₁' ∩ piClass G C = M₁ ∩ piClass G C := by
            ext x
            simp only [M₁', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨_, hxM₁⟩, hxP⟩
              · exact absurd hxP hmem2
              · exact ⟨hxM₁, hxP⟩
            · rintro ⟨hxM₁, hxP⟩
              have hxne1 : x ≠ C₁ := fun heq ↦ hmem1 (heq ▸ hxP)
              exact ⟨Or.inr ⟨hxne1, hxM₁⟩, hxP⟩
          rw [hset_eq]
      exact hcard_eq.trans ih

/-- **Rank invariance of `pi` classes (Section 3.1.1 Corollary)**: any two MCBs `M₁, M₂` contain
the same number of cycles from each `pi` class (`|M₁ ∩ PI| = |M₂ ∩ PI|`). -/
theorem piClass_card_inter_eq [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {M₁ M₂ : Finset G.cycleSpace} (hM₁ : IsMCB G M₁) (hM₂ : IsMCB G M₂) (C : G.cycleSpace) :
    (M₁ ∩ piClass G C).card = (M₂ ∩ piClass G C).card :=
  piClass_card_inter_eq_aux C (M₂ \ M₁).card M₁ M₂ hM₁ hM₂ le_rfl

/-- Generalized polyhedron generated by an MCB `M` and a cycle `C`: `{C} ∪ expand M C`
(`sub:Poly`, `sub:rand_MCB`). -/
@[expose] noncomputable def polyhedronOfCycle {G : SimpleGraph V} [Fintype G.edgeSet]
    (M : Finset G.cycleSpace) (C : G.cycleSpace) : Finset G.cycleSpace :=
  insert C (expand M C)

lemma polyhedronOfCycle_def {G : SimpleGraph V} [Fintype G.edgeSet]
    (M : Finset G.cycleSpace) (C : G.cycleSpace) :
    polyhedronOfCycle M C = insert C (expand M C) := rfl

lemma mem_polyhedronOfCycle_self {G : SimpleGraph V} [Fintype G.edgeSet]
    (M : Finset G.cycleSpace) (C : G.cycleSpace) : C ∈ polyhedronOfCycle M C :=
  Finset.mem_insert_self C (expand M C)

theorem sum_polyhedronOfCycle_eq_zero {G : SimpleGraph V} [Fintype G.edgeSet]
    {M : Finset G.cycleSpace} (hM : IsMCB G M) {C : G.cycleSpace} (hC : C ∉ M) :
    (∑ x ∈ polyhedronOfCycle M C, x) = 0 := by
  have hCnot : C ∉ expand M C := fun h ↦ hC (expand_subset hM.1 C h)
  rw [polyhedronOfCycle_def, Finset.sum_insert hCnot, sum_expand hM.1 C, zmod2_add_self_pi]

/-- Indicator vector of a subset of relevant cycles in `RelevantCycles G → ZMod 2`. -/
@[expose] def relevantIndicator [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (P : Finset G.cycleSpace) : RelevantCycles G → ZMod 2 :=
  by
    classical
    exact fun c ↦ if c.1 ∈ P then 1 else 0

lemma relevantIndicator_symmDiff [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (P₁ P₂ : Finset G.cycleSpace) :
    relevantIndicator (symmDiff P₁ P₂) = relevantIndicator P₁ + relevantIndicator P₂ := by
  classical
  ext c
  simp only [relevantIndicator, Pi.add_apply, Finset.mem_symmDiff]
  by_cases h1 : c.1 ∈ P₁ <;> by_cases h2 : c.1 ∈ P₂ <;> simp [h1, h2, CharTwo.add_self_eq_zero]

/-- **Polyhedron space (`sub:Poly`)**: the `ZMod 2`-subspace of indicator vectors over
`RelevantCycles G` whose `ZMod 2` cycle sum vanishes. -/
@[expose] noncomputable def polyhedronSpace [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    Submodule (ZMod 2) (RelevantCycles G → ZMod 2) :=
  LinearMap.ker (Fintype.linearCombination (ZMod 2) (Subtype.val : RelevantCycles G → G.cycleSpace))

lemma mem_polyhedronSpace_iff [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (x : RelevantCycles G → ZMod 2) :
    x ∈ polyhedronSpace G ↔ (∑ c : RelevantCycles G, x c • c.1) = 0 := by
  simp [polyhedronSpace, LinearMap.mem_ker, Fintype.linearCombination_apply]

lemma relevantIndicator_mem_polyhedronSpace_iff [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {P : Finset G.cycleSpace} (hP : P ⊆ RelevantCycles G) :
    relevantIndicator P ∈ polyhedronSpace G ↔ (∑ c ∈ P, c) = 0 := by
  classical
  rw [mem_polyhedronSpace_iff]
  have hsum : (∑ c : RelevantCycles G, relevantIndicator P c • c.1) = ∑ c ∈ P, c := by
    have h1 : (∑ c : RelevantCycles G, relevantIndicator P c • c.1) =
        ∑ c ∈ Finset.univ.filter (fun c : RelevantCycles G ↦ c.1 ∈ P), c.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : c.1 ∈ P <;> simp [relevantIndicator, hc]
    rw [h1]
    refine Finset.sum_bij (fun c _ ↦ c.1) (fun c hc ↦ (Finset.mem_filter.mp hc).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun c hc ↦ ⟨⟨c, hP hc⟩, by simp [hc], rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]

end PolyhedronInterchangeability

end Papers.arxiv_2511_09732
