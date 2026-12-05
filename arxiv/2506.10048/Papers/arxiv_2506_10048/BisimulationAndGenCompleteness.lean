/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Bilotta, "Growing a Modular
   Framework for Modal Systems- HOLMS: a HOL Light Library", arXiv:2506.10048 (v1),
   https://arxiv.org/abs/2506.10048v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10048.Completeness
public import PaperLib.Logic.Modal.Bisimulation
import Mathlib.Data.Fintype.Card

/-!
# HOLMS Bisimulation Theory and Generalized Polymorphic Completeness

This module formalizes Section 1.7 and Section 4.4.3.3 (Theorems 1.7.1–1.7.3, Listings 4.24–4.25,
`GEN_LEMMA_FOR_GEN_COMPLETENESS`, `*_COMPLETENESS_THM_GEN`, and `*_COMPLETENESS_THM_NUM`) from
Antonella Bilotta, *"Growing a Modular Framework for Modal Systems- HOLMS: a HOL Light Library"*
(`arXiv:2506.10048v1`):

* **Canonical `PaperLib` Bisimulation Bridges**: Exact equivalence between HOLMS relational
  bisimulation/bisimilarity (`IsBisimulation`, `BISIMILAR`) and
  `PaperLib.Logic.Modal.Bisimulation` (`SetRel.IsBisimulationBetween`, `SetRel.BisimilarBetween`)
  on `subSetRel`/`subVal`.
* **Bisimulation Invariance (Section 1.7 & Listing 4.24)**:
  `IsBisimulation.holds_iff`, `BISIMILAR_HOLDS`, `BISIMILAR_HOLDS_IN`, `BISIMILAR_VALID`, together
  with Chapter 1 functional counterparts `BISIMIMULATION_HOLDS` (Theorem 1.7.1),
  `BisimilarFun.holdsIn_imp` (Theorem 1.7.2), and `BisimilarFun.valid_imp` (Theorem 1.7.3).
* **Generalized Polymorphic Completeness (Section 4.4.3.3)**:
  `GEN_LEMMA_FOR_GEN_COMPLETENESS` for arbitrary infinite carriers `[Infinite α]`, all 8 generic
  completeness theorems `*_COMPLETENESS_THM_GEN`, all 8 `ℕ`-instantiated completeness theorems
  `*_COMPLETENESS_THM_NUM`, and full semantic adequacy equivalences `*_ADEQUACY`.
-/

@[expose] public section

namespace Papers.arxiv_2506_10048

universe u v

/-! ## Canonical `PaperLib` Bridges and Section 1.7 Bisimulation Invariance -/

/-- Induced `SetRel` between world subtypes `{x // x ∈ W₁}` and `{y // y ∈ W₂}` for a relational
bisimulation `Z : α → β → Prop`. -/
def subBisimRel {α : Type u} {β : Type v} (W₁ : Set α) (W₂ : Set β) (Z : α → β → Prop) :
    SetRel {x : α // x ∈ W₁} {y : β // y ∈ W₂} :=
  {p | Z p.1.1 p.2.1}

@[simp]
theorem mem_subBisimRel_iff {α : Type u} {β : Type v} (W₁ : Set α) (W₂ : Set β)
    (Z : α → β → Prop) (x : {x : α // x ∈ W₁}) (y : {y : β // y ∈ W₂}) :
    (x, y) ∈ subBisimRel W₁ W₂ Z ↔ Z x.1 y.1 :=
  Iff.rfl

/-- Exact correspondence between HOLMS relational bisimulations `IsBisimulation` and
`PaperLib`'s `SetRel.IsBisimulationBetween` on `subSetRel` and `subVal`. -/
theorem isBisimulation_iff_paperLib {α : Type u} {β : Type v}
    (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop)
    (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop) (Z : α → β → Prop) :
    IsBisimulation W₁ R₁ V₁ W₂ R₂ V₂ Z ↔
      (subSetRel W₁ R₁).IsBisimulationBetween (subVal W₁ V₁)
        (subSetRel W₂ R₂) (subVal W₂ V₂) (subBisimRel W₁ W₂ Z) := by
  rw [isBisimulation_iff, SetRel.isBisimulationBetween_iff]
  constructor
  · rintro ⟨hval, hforth, hback⟩ w₁ w₂ hZ
    rw [mem_subBisimRel_iff] at hZ
    refine ⟨fun a => ?_, fun w₁' hr₁ => ?_, fun w₂' hr₂ => ?_⟩
    · simp only [mem_subVal_iff]
      exact hval w₁.1 w₁.2 w₂.1 w₂.2 hZ a
    · rw [mem_subSetRel_iff] at hr₁
      obtain ⟨w₂', hw₂', hZ', hr₂'⟩ := hforth w₁.1 w₁.2 w₂.1 w₂.2 w₁'.1 w₁'.2 hZ hr₁
      exact ⟨⟨w₂', hw₂'⟩, (mem_subSetRel_iff _ _ _ _).mpr hr₂',
        (mem_subBisimRel_iff _ _ _ _ _).mpr hZ'⟩
    · rw [mem_subSetRel_iff] at hr₂
      obtain ⟨w₁', hw₁', hZ', hr₁'⟩ := hback w₁.1 w₁.2 w₂.1 w₂.2 w₂'.1 w₂'.2 hZ hr₂
      exact ⟨⟨w₁', hw₁'⟩, (mem_subSetRel_iff _ _ _ _).mpr hr₁',
        (mem_subBisimRel_iff _ _ _ _ _).mpr hZ'⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ hZ a
      have h' := (h ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hZ).1 a
      simpa only [mem_subVal_iff] using h'
    · intro w₁ hw₁ w₂ hw₂ w₁' hw₁' hZ hr₁
      obtain ⟨w₂', hr₂', hZ'⟩ := (h ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hZ).2.1 ⟨w₁', hw₁'⟩ hr₁
      exact ⟨w₂'.1, w₂'.2, hZ', hr₂'⟩
    · intro w₁ hw₁ w₂ hw₂ w₂' hw₂' hZ hr₂
      obtain ⟨w₁', hr₁', hZ'⟩ := (h ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hZ).2.2 ⟨w₂', hw₂'⟩ hr₂
      exact ⟨w₁'.1, w₁'.2, hZ', hr₁'⟩

/-- Exact correspondence between HOLMS relational bisimilarity `BISIMILAR` and
`PaperLib`'s `SetRel.BisimilarBetween`. -/
theorem bisimilar_iff_paperLib {α : Type u} {β : Type v}
    {W₁ : Set α} {R₁ : α → α → Prop} {V₁ : String → α → Prop}
    {W₂ : Set β} {R₂ : β → β → Prop} {V₂ : String → β → Prop}
    {w₁ : α} {w₂ : β} (hw₁ : w₁ ∈ W₁) (hw₂ : w₂ ∈ W₂) :
    BISIMILAR W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂ ↔
      (subSetRel W₁ R₁).BisimilarBetween (subVal W₁ V₁) ⟨w₁, hw₁⟩
        (subSetRel W₂ R₂) (subVal W₂ V₂) ⟨w₂, hw₂⟩ := by
  rw [bisimilar_iff, SetRel.bisimilarBetween_iff]
  constructor
  · rintro ⟨_, _, Z, hZ, hmem⟩
    exact ⟨subBisimRel W₁ W₂ Z,
      (isBisimulation_iff_paperLib W₁ R₁ V₁ W₂ R₂ V₂ Z).mp hZ, hmem⟩
  · rintro ⟨B, hB, hmem⟩
    let Z : α → β → Prop := fun x y => ∃ hx : x ∈ W₁, ∃ hy : y ∈ W₂, (⟨x, hx⟩, ⟨y, hy⟩) ∈ B
    refine ⟨hw₁, hw₂, Z, (isBisimulation_iff_paperLib W₁ R₁ V₁ W₂ R₂ V₂ Z).mpr ?_,
      ⟨hw₁, hw₂, hmem⟩⟩
    have heq : subBisimRel W₁ W₂ Z = B := by
      ext ⟨x, y⟩
      simp only [mem_subBisimRel_iff, Z]
      exact ⟨fun ⟨hx, hy, h⟩ => h, fun h => ⟨x.2, y.2, h⟩⟩
    exact heq ▸ hB

/-- Relational bisimulation invariance of HOLMS forcing (`holds`), derived from
`PaperLib`'s `SetRel.IsBisimulationBetween.satisfies_iff`. -/
theorem IsBisimulation.holds_iff {α : Type u} {β : Type v}
    {W₁ : Set α} {R₁ : α → α → Prop} {V₁ : String → α → Prop}
    {W₂ : Set β} {R₂ : β → β → Prop} {V₂ : String → β → Prop} {Z : α → β → Prop}
    (hZ : IsBisimulation W₁ R₁ V₁ W₂ R₂ V₂ Z) {w₁ : α} {w₂ : β}
    (hw₁ : w₁ ∈ W₁) (hw₂ : w₂ ∈ W₂) (hrel : Z w₁ w₂) (p : Form) :
    holds W₁ R₁ V₁ p w₁ ↔ holds W₂ R₂ V₂ p w₂ := by
  have hmh := (isBisimulation_iff_paperLib W₁ R₁ V₁ W₂ R₂ V₂ Z).mp hZ
  have hsat := SetRel.IsBisimulationBetween.satisfies_iff hmh
    (w₁ := ⟨w₁, hw₁⟩) (w₂ := ⟨w₂, hw₂⟩) hrel (Form.toModalFormula p)
  exact (holds_iff_toModalFormula_satisfies W₁ R₁ V₁ p ⟨w₁, hw₁⟩).trans
    (hsat.trans (holds_iff_toModalFormula_satisfies W₂ R₂ V₂ p ⟨w₂, hw₂⟩).symm)

/-- **Listing 4.24 (`BISIMILAR_HOLDS`)**:
Bisimilar worlds satisfy the exact same modal formulas (`ModalEquiv`). -/
theorem BISIMILAR_HOLDS {α : Type u} {β : Type v}
    {W₁ : Set α} {R₁ : α → α → Prop} {V₁ : String → α → Prop}
    {W₂ : Set β} {R₂ : β → β → Prop} {V₂ : String → β → Prop} {w₁ : α} {w₂ : β}
    (hbis : BISIMILAR W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂) :
    ModalEquiv W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂ := by
  rw [bisimilar_iff] at hbis
  rcases hbis with ⟨hw₁, hw₂, Z, hZ, hrel⟩
  have hmh := ((bisimilar_iff_paperLib hw₁ hw₂).mp ⟨hw₁, hw₂, Z, hZ, hrel⟩).modalEquiv
  intro p
  exact (holds_iff_toModalFormula_satisfies W₁ R₁ V₁ p ⟨w₁, hw₁⟩).trans
    ((hmh (Form.toModalFormula p)).trans
      (holds_iff_toModalFormula_satisfies W₂ R₂ V₂ p ⟨w₂, hw₂⟩).symm)

/-- **Listing 4.24 (`BISIMILAR_HOLDS_IN`)**:
Bisimilarity transfers frame validity `holdsIn W₂ R₂ p → holdsIn W₁ R₁ p`. -/
theorem BISIMILAR_HOLDS_IN {α : Type u} {β : Type v}
    {W₁ : Set α} {R₁ : α → α → Prop} {W₂ : Set β} {R₂ : β → β → Prop}
    (h : ∀ V₁ : String → α → Prop, ∀ w₁ ∈ W₁,
      ∃ (V₂ : String → β → Prop) (w₂ : β), BISIMILAR W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂) :
    ∀ p : Form, holdsIn W₂ R₂ p → holdsIn W₁ R₁ p := by
  intro p hp V₁ w₁ hw₁
  obtain ⟨V₂, w₂, hbis⟩ := h V₁ w₁ hw₁
  have hw₂ : w₂ ∈ W₂ := hbis.2.1
  exact (BISIMILAR_HOLDS hbis p).mpr (hp V₂ w₂ hw₂)

/-- **Listing 4.24 (`BISIMILAR_VALID`)**:
Bisimilarity transfers class validity `valid L₂ p → valid L₁ p`. -/
theorem BISIMILAR_VALID {α : Type u} {β : Type v}
    {L₁ : Set (Set α × (α → α → Prop))} {L₂ : Set (Set β × (β → β → Prop))}
    (h : ∀ (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop) (w₁ : α),
      (W₁, R₁) ∈ L₁ → w₁ ∈ W₁ →
      ∃ (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop) (w₂ : β),
        (W₂, R₂) ∈ L₂ ∧ BISIMILAR W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂) :
    ∀ p : Form, valid L₂ p → valid L₁ p := by
  intro p hp ⟨W₁, R₁⟩ hL₁ V₁ w₁ hw₁
  obtain ⟨W₂, R₂, V₂, w₂, hL₂, hbis⟩ := h W₁ R₁ V₁ w₁ hL₁ hw₁
  have hw₂ : w₂ ∈ W₂ := hbis.2.1
  exact (BISIMILAR_HOLDS hbis p).mpr (hp (W₂, R₂) hL₂ V₂ w₂ hw₂)

/-- Every Chapter 1 functional bisimulation `BISIMIMULATION ... f` induces a relational
bisimulation `fun x y => f x = y`. -/
theorem BISIMIMULATION.toIsBisimulation {α : Type u} {β : Type v}
    {W₁ : Set α} {R₁ : α → α → Prop} {V₁ : String → α → Prop}
    {W₂ : Set β} {R₂ : β → β → Prop} {V₂ : String → β → Prop} {f : α → β}
    (hf : BISIMIMULATION W₁ R₁ V₁ W₂ R₂ V₂ f) :
    IsBisimulation W₁ R₁ V₁ W₂ R₂ V₂ (fun x y => f x = y) := by
  rw [bisimimulation_iff] at hf
  rw [isBisimulation_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro w₁ hw₁ w₂ _ rfl a
    exact (hf w₁ hw₁).2.1 a
  · rintro w₁ hw₁ w₂ _ w₁' hw₁' rfl hr₁
    exact ⟨f w₁', (hf w₁' hw₁').1, rfl, (hf w₁ hw₁).2.2.1 w₁' hw₁' hr₁⟩
  · rintro w₁ hw₁ w₂ _ w₂' hw₂' rfl hr₂
    obtain ⟨w₁', hw₁', heq, hr₁⟩ := (hf w₁ hw₁).2.2.2 w₂' hw₂' hr₂
    exact ⟨w₁', hw₁', heq, hr₁⟩

/-- Functional bisimilarity implies relational bisimilarity. -/
theorem BisimilarFun.to_BISIMILAR {α : Type u} {β : Type v}
    {W₁ : Set α} {R₁ : α → α → Prop} {V₁ : String → α → Prop}
    {W₂ : Set β} {R₂ : β → β → Prop} {V₂ : String → β → Prop} {w₁ : α} {w₂ : β}
    (h : BisimilarFun W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂) :
    BISIMILAR W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂ := by
  rcases h with ⟨hw₁, hw₂, f, hf, rfl⟩
  exact ⟨hw₁, hw₂, fun x y => f x = y, hf.toIsBisimulation, rfl⟩

/-- **Theorem 1.7.1 (`BISIMIMULATION_HOLDS`, Section 1.7)**:
If two pointed Kripke models are functionally bisimilar, they satisfy the same modal formulas. -/
theorem BISIMIMULATION_HOLDS {α : Type u} {β : Type v}
    {W₁ : Set α} {R₁ : α → α → Prop} {V₁ : String → α → Prop}
    {W₂ : Set β} {R₂ : β → β → Prop} {V₂ : String → β → Prop} {w₁ : α} {w₂ : β}
    (h : BisimilarFun W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂) :
    ModalEquiv W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂ :=
  BISIMILAR_HOLDS h.to_BISIMILAR

/-- **Theorem 1.7.2 (Bisimulation preserves validity over frames, Section 1.7)**:
Frame-level preservation of validity via functional bisimilarity. -/
theorem BisimilarFun.holdsIn_imp {α : Type u} {β : Type v}
    {W₁ : Set α} {R₁ : α → α → Prop} {W₂ : Set β} {R₂ : β → β → Prop}
    (h : ∀ V₁ : String → α → Prop, ∀ w₁ ∈ W₁,
      ∃ (V₂ : String → β → Prop) (w₂ : β), BisimilarFun W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂) :
    ∀ p : Form, holdsIn W₂ R₂ p → holdsIn W₁ R₁ p :=
  BISIMILAR_HOLDS_IN (fun V₁ w₁ hw₁ =>
    let ⟨V₂, w₂, hb⟩ := h V₁ w₁ hw₁
    ⟨V₂, w₂, hb.to_BISIMILAR⟩)

/-- **Theorem 1.7.3 (Bisimulation preserves validity over classes, Section 1.7)**:
Frame-class preservation of validity via functional bisimilarity. -/
theorem BisimilarFun.valid_imp {α : Type u} {β : Type v}
    {L₁ : Set (Set α × (α → α → Prop))} {L₂ : Set (Set β × (β → β → Prop))}
    (h : ∀ (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop) (w₁ : α),
      (W₁, R₁) ∈ L₁ → w₁ ∈ W₁ →
      ∃ (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop) (w₂ : β),
        (W₂, R₂) ∈ L₂ ∧ BisimilarFun W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂) :
    ∀ p : Form, valid L₂ p → valid L₁ p :=
  BISIMILAR_VALID (fun W₁ R₁ V₁ w₁ hL₁ hw₁ =>
    let ⟨W₂, R₂, V₂, w₂, hL₂, hb⟩ := h W₁ R₁ V₁ w₁ hL₁ hw₁
    ⟨W₂, R₂, V₂, w₂, hL₂, hb.to_BISIMILAR⟩)

/-! ## Section 4.4.3.3: Generalizing Completeness to Arbitrary Infinite Types and `ℕ` -/

/-- Type-polymorphic transfer of `APPR S` validity from any infinite domain `[Infinite β]` to any
base domain `α` via finite-frame injection and bisimulation invariance (`BISIMILAR_VALID`). -/
theorem appr_valid_transfer {α : Type u} {β : Type v} [Infinite β] (S : Form → Prop) (p : Form) :
    valid (APPR S : Set (Set β × (β → β → Prop))) p →
      valid (APPR S : Set (Set α × (α → α → Prop))) p := by
  refine BISIMILAR_VALID (L₁ := APPR S) (L₂ := APPR S) (fun W₁ R₁ V₁ w₁ hL₁ hw₁ => ?_) p
  classical
  have hL₁' := (mem_APPR_iff S (W₁, R₁)).mp hL₁
  have hfin : W₁.Finite := hL₁'.1.2
  let _ : Fintype W₁ := hfin.fintype
  let e : W₁ ≃ Fin (Fintype.card W₁) := Fintype.equivFin W₁
  let emb : ℕ ↪ β := Infinite.natEmbedding β
  let g : α → β := fun x => if hx : x ∈ W₁ then emb (e ⟨x, hx⟩).1 else emb 0
  have hg_inj : ∀ x ∈ W₁, ∀ y ∈ W₁, g x = g y → x = y := by
    intro x hx y hy heq
    simp only [g, hx, hy, ↓reduceDIte] at heq
    have hfin_eq : (e ⟨x, hx⟩) = (e ⟨y, hy⟩) := Fin.ext (emb.injective heq)
    exact Subtype.ext_iff.mp (e.injective hfin_eq)
  let W₂ : Set β := g '' W₁
  let R₂ : β → β → Prop := fun y₁ y₂ =>
    ∃ x₁ ∈ W₁, ∃ x₂ ∈ W₁, g x₁ = y₁ ∧ g x₂ = y₂ ∧ R₁ x₁ x₂
  let V₂ : String → β → Prop := fun a y =>
    ∃ x ∈ W₁, g x = y ∧ V₁ a x
  have hg_bisim : ∀ V : String → β → Prop,
      BISIMIMULATION W₁ R₁ (fun a x => V a (g x)) W₂ R₂ V g := by
    intro V x hx
    refine ⟨⟨x, hx, rfl⟩, fun _ => Iff.rfl, fun x' hx' hr => ⟨x, hx, x', hx', rfl, rfl, hr⟩,
      fun y' hy' hr => ?_⟩
    rcases hr with ⟨u₁, hu₁, u₂, hu₂, hgu₁, hgu₂, hru⟩
    have hu₁x : u₁ = x := hg_inj u₁ hu₁ x hx hgu₁
    subst hu₁x
    exact ⟨u₂, hu₂, hgu₂, hru⟩
  have hframe₂ : (W₂, R₂) ∈ (FiniteFrame : Set (Set β × (β → β → Prop))) := by
    refine ⟨⟨⟨g w₁, w₁, hw₁, rfl⟩, ?_⟩, hfin.image g⟩
    rintro y₁ y₂ ⟨x₁, hx₁, x₂, hx₂, rfl, rfl, _⟩
    exact ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
  have hprov₂ : ∀ q : Form, Proves S q → holdsIn W₂ R₂ q := by
    intro q hq V y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hbis := (hg_bisim V).toIsBisimulation
    exact (hbis.holds_iff hx ⟨x, hx, rfl⟩ rfl q).mp (hL₁'.2 q hq (fun a u => V a (g u)) x hx)
  have hL₂ : (W₂, R₂) ∈ (APPR S : Set (Set β × (β → β → Prop))) :=
    (mem_APPR_iff S (W₂, R₂)).mpr ⟨hframe₂, hprov₂⟩
  have hg_bisim_V₁ : BISIMIMULATION W₁ R₁ V₁ W₂ R₂ V₂ g := by
    intro x hx
    refine ⟨⟨x, hx, rfl⟩, fun a => ?_, fun x' hx' hr => ⟨x, hx, x', hx', rfl, rfl, hr⟩,
      fun y' hy' hr => ?_⟩
    · constructor
      · intro hV
        exact ⟨x, hx, rfl, hV⟩
      · rintro ⟨x', hx', hgx', hV⟩
        have hx'x : x' = x := hg_inj x' hx' x hx hgx'
        subst hx'x
        exact hV
    · rcases hr with ⟨u₁, hu₁, u₂, hu₂, hgu₁, hgu₂, hru⟩
      have hu₁x : u₁ = x := hg_inj u₁ hu₁ x hx hgu₁
      subst hu₁x
      exact ⟨u₂, hu₂, hgu₂, hru⟩
  refine ⟨W₂, R₂, V₂, g w₁, hL₂, ?_⟩
  exact BisimilarFun.to_BISIMILAR ⟨hw₁, ⟨w₁, hw₁, rfl⟩, g, hg_bisim_V₁, rfl⟩

/-- **Listing 4.25 (`GEN_LEMMA_FOR_GEN_COMPLETENESS`, Section 4.4.3.3)**:
If `p` is valid across `APPR S` on an infinite universe type `α`, then `p` is valid across
`APPR S` on `List Form`. -/
theorem GEN_LEMMA_FOR_GEN_COMPLETENESS {α : Type u} [Infinite α] (S : Form → Prop) (p : Form) :
    valid (APPR S : Set (Set α × (α → α → Prop))) p →
      valid (APPR S : Set (Set (List Form) × (List Form → List Form → Prop))) p :=
  appr_valid_transfer (α := List Form) (β := α) S p

/-! ## Generic Completeness (`*_COMPLETENESS_THM_GEN`), `ℕ` Completeness, and Adequacy -/

theorem K_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (FiniteFrame : Set (Set α × (α → α → Prop))) p) : Proves KAx p := by
  rw [FINITE_FRAME_APPR_K] at h
  have hlist := GEN_LEMMA_FOR_GEN_COMPLETENESS KAx p h
  rw [← FINITE_FRAME_APPR_K] at hlist
  exact K_COMPLETENESS_THM hlist

theorem D_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (SERF : Set (Set α × (α → α → Prop))) p) : Proves DAx p := by
  rw [SERF_APPR_D] at h
  have hlist := GEN_LEMMA_FOR_GEN_COMPLETENESS DAx p h
  rw [← SERF_APPR_D] at hlist
  exact D_COMPLETENESS_THM hlist

theorem T_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (RF : Set (Set α × (α → α → Prop))) p) : Proves TAx p := by
  rw [RF_APPR_T] at h
  have hlist := GEN_LEMMA_FOR_GEN_COMPLETENESS TAx p h
  rw [← RF_APPR_T] at hlist
  exact T_COMPLETENESS_THM hlist

theorem K4_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (TF : Set (Set α × (α → α → Prop))) p) : Proves K4Ax p := by
  rw [TF_APPR_K4] at h
  have hlist := GEN_LEMMA_FOR_GEN_COMPLETENESS K4Ax p h
  rw [← TF_APPR_K4] at hlist
  exact K4_COMPLETENESS_THM hlist

theorem S4_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (S4F : Set (Set α × (α → α → Prop))) p) : Proves S4Ax p := by
  rw [S4F_APPR_S4] at h
  have hlist := GEN_LEMMA_FOR_GEN_COMPLETENESS S4Ax p h
  rw [← S4F_APPR_S4] at hlist
  exact S4_COMPLETENESS_THM hlist

theorem B_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (BF : Set (Set α × (α → α → Prop))) p) : Proves BAx p := by
  rw [BF_APPR_B] at h
  have hlist := GEN_LEMMA_FOR_GEN_COMPLETENESS BAx p h
  rw [← BF_APPR_B] at hlist
  exact B_COMPLETENESS_THM hlist

theorem S5_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (S5F : Set (Set α × (α → α → Prop))) p) : Proves S5Ax p := by
  rw [S5F_APPR_S5] at h
  have hlist := GEN_LEMMA_FOR_GEN_COMPLETENESS S5Ax p h
  rw [← S5F_APPR_S5] at hlist
  exact S5_COMPLETENESS_THM hlist

theorem GL_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (ITF : Set (Set α × (α → α → Prop))) p) : Proves GLAx p := by
  rw [ITF_APPR_GL] at h
  have hlist := GEN_LEMMA_FOR_GEN_COMPLETENESS GLAx p h
  rw [← ITF_APPR_GL] at hlist
  exact GL_COMPLETENESS_THM hlist

/-- Specialized `ℕ`-domain completeness theorems (`*_COMPLETENESS_THEOREM_NUM`, Section 4.6.2). -/
theorem K_COMPLETENESS_THM_NUM {p : Form}
    (h : valid (FiniteFrame : Set (Set ℕ × (ℕ → ℕ → Prop))) p) : Proves KAx p :=
  K_COMPLETENESS_THM_GEN h

theorem D_COMPLETENESS_THM_NUM {p : Form}
    (h : valid (SERF : Set (Set ℕ × (ℕ → ℕ → Prop))) p) : Proves DAx p :=
  D_COMPLETENESS_THM_GEN h

theorem T_COMPLETENESS_THM_NUM {p : Form}
    (h : valid (RF : Set (Set ℕ × (ℕ → ℕ → Prop))) p) : Proves TAx p :=
  T_COMPLETENESS_THM_GEN h

theorem K4_COMPLETENESS_THM_NUM {p : Form}
    (h : valid (TF : Set (Set ℕ × (ℕ → ℕ → Prop))) p) : Proves K4Ax p :=
  K4_COMPLETENESS_THM_GEN h

theorem S4_COMPLETENESS_THM_NUM {p : Form}
    (h : valid (S4F : Set (Set ℕ × (ℕ → ℕ → Prop))) p) : Proves S4Ax p :=
  S4_COMPLETENESS_THM_GEN h

theorem B_COMPLETENESS_THM_NUM {p : Form}
    (h : valid (BF : Set (Set ℕ × (ℕ → ℕ → Prop))) p) : Proves BAx p :=
  B_COMPLETENESS_THM_GEN h

theorem S5_COMPLETENESS_THM_NUM {p : Form}
    (h : valid (S5F : Set (Set ℕ × (ℕ → ℕ → Prop))) p) : Proves S5Ax p :=
  S5_COMPLETENESS_THM_GEN h

theorem GL_COMPLETENESS_THM_NUM {p : Form}
    (h : valid (ITF : Set (Set ℕ × (ℕ → ℕ → Prop))) p) : Proves GLAx p :=
  GL_COMPLETENESS_THM_GEN h

/-- Full soundness-and-completeness adequacy equivalences over any infinite type `α` for all 8
systems of the HOLMS modal cube. -/
theorem K_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves KAx p ↔ valid (FiniteFrame : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => K_APPR_VALID hp (by simp), K_COMPLETENESS_THM_GEN⟩

theorem D_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves DAx p ↔ valid (SERF : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => D_APPR_VALID hp (by simp), D_COMPLETENESS_THM_GEN⟩

theorem T_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves TAx p ↔ valid (RF : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => T_APPR_VALID hp (by simp), T_COMPLETENESS_THM_GEN⟩

theorem K4_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves K4Ax p ↔ valid (TF : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => K4_APPR_VALID hp (by simp), K4_COMPLETENESS_THM_GEN⟩

theorem S4_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves S4Ax p ↔ valid (S4F : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => S4_APPR_VALID hp (by simp), S4_COMPLETENESS_THM_GEN⟩

theorem B_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves BAx p ↔ valid (BF : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => B_APPR_VALID hp (by simp), B_COMPLETENESS_THM_GEN⟩

theorem S5_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves S5Ax p ↔ valid (S5F : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => S5_APPR_VALID hp (by simp), S5_COMPLETENESS_THM_GEN⟩

theorem GL_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves GLAx p ↔ valid (ITF : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => GL_APPR_VALID hp (by simp), GL_COMPLETENESS_THM_GEN⟩

/-- Antitonicity of frame-class validity with respect to class inclusion. -/
theorem valid_of_subset {α : Type u} {C₁ C₂ : Set (Set α × (α → α → Prop))}
    {p : Form} (h : valid C₂ p) (hsub : C₁ ⊆ C₂) : valid C₁ p :=
  fun f hf => h f (hsub hf)

/-- Characteristic-class completeness theorems (`valid CHAR p → Proves S p`) over any infinite
carrier `α` for all 8 systems (`K, D, T, K4, S4, B, S5, GL`, Theorem 1.6.10). -/
theorem K_CHAR_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (FRAME : Set (Set α × (α → α → Prop))) p) : Proves KAx p :=
  K_COMPLETENESS_THM_GEN (valid_of_subset h fun _ hf => hf.1)

theorem D_CHAR_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (SER : Set (Set α × (α → α → Prop))) p) : Proves DAx p :=
  D_COMPLETENESS_THM_GEN (valid_of_subset h fun _ hf => ⟨hf.1.1, hf.2⟩)

theorem T_CHAR_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (REFL : Set (Set α × (α → α → Prop))) p) : Proves TAx p :=
  T_COMPLETENESS_THM_GEN (valid_of_subset h fun _ hf => hf.1)

theorem K4_CHAR_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (TRANS : Set (Set α × (α → α → Prop))) p) : Proves K4Ax p :=
  K4_COMPLETENESS_THM_GEN (valid_of_subset h fun _ hf => hf.1)

theorem S4_CHAR_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (S4Frame : Set (Set α × (α → α → Prop))) p) : Proves S4Ax p :=
  S4_COMPLETENESS_THM_GEN (valid_of_subset h fun _ hf => hf.1)

theorem B_CHAR_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (BFrame : Set (Set α × (α → α → Prop))) p) : Proves BAx p :=
  B_COMPLETENESS_THM_GEN (valid_of_subset h fun _ hf => hf.1)

theorem S5_CHAR_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (S5Frame : Set (Set α × (α → α → Prop))) p) : Proves S5Ax p :=
  S5_COMPLETENESS_THM_GEN (valid_of_subset h fun _ hf => hf.1)

theorem GL_CHAR_COMPLETENESS_THM_GEN {α : Type u} [Infinite α] {p : Form}
    (h : valid (TRANSNT : Set (Set α × (α → α → Prop))) p) : Proves GLAx p :=
  GL_COMPLETENESS_THM_GEN <| valid_of_subset h fun f hf => by
    have hf' : f ∈ {g : Set α × (α → α → Prop) | g ∈ TRANSNT ∧ g.1.Finite} := by
      rw [FINITE_EQ_ITF_TRANSNT]
      exact hf
    exact hf'.1

/-- Full characteristic-class soundness-and-completeness adequacy over any infinite type `α` for
all 8 systems of HOLMS. -/
theorem K_CHAR_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves KAx p ↔ valid (FRAME : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => K_CHAR_VALID hp (by simp), K_CHAR_COMPLETENESS_THM_GEN⟩

theorem D_CHAR_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves DAx p ↔ valid (SER : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => D_CHAR_VALID hp (by simp), D_CHAR_COMPLETENESS_THM_GEN⟩

theorem T_CHAR_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves TAx p ↔ valid (REFL : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => T_CHAR_VALID hp (by simp), T_CHAR_COMPLETENESS_THM_GEN⟩

theorem K4_CHAR_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves K4Ax p ↔ valid (TRANS : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => K4_CHAR_VALID hp (by simp), K4_CHAR_COMPLETENESS_THM_GEN⟩

theorem S4_CHAR_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves S4Ax p ↔ valid (S4Frame : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => S4_CHAR_VALID hp (by simp), S4_CHAR_COMPLETENESS_THM_GEN⟩

theorem B_CHAR_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves BAx p ↔ valid (BFrame : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => B_CHAR_VALID hp (by simp), B_CHAR_COMPLETENESS_THM_GEN⟩

theorem S5_CHAR_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves S5Ax p ↔ valid (S5Frame : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => S5_CHAR_VALID hp (by simp), S5_CHAR_COMPLETENESS_THM_GEN⟩

theorem GL_CHAR_ADEQUACY {α : Type u} [Infinite α] (p : Form) :
    Proves GLAx p ↔ valid (TRANSNT : Set (Set α × (α → α → Prop))) p :=
  ⟨fun hp => GL_CHAR_VALID hp (by simp), GL_CHAR_COMPLETENESS_THM_GEN⟩

end Papers.arxiv_2506_10048

end
