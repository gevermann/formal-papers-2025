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

public import Papers.arxiv_2506_10048.Defs
public import PaperLib.Logic.Modal.Correspondence
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# HOLMS Relations, Subformulas, Canonical Carrier Bridges, and LTL Embedding

This module formalizes Appendix A, Section 1.1–1.2 syntax/semantics bridges, Lemma 1.5.4,
Listing 4.19 finiteness lemmas, and Section 3.1.1 LTL bridges from Antonella Bilotta,
*"Growing a Modular Framework for Modal Systems- HOLMS: a HOL Light Library"*
(`arXiv:2506.10048v1`):

* **Appendix A (`Fact 1.1` / `lem:binary`)**: Algebraic implications among relation properties on
  `W : Set α` (`IsSymmOn.isTransOn_iff_isEuclOn`, `IsReflOn.isSymmOn_of_isEuclOn`,
  `IsReflOn.isTransOn_of_isEuclOn`, `isEquivOn_iff_refl_and_eucl`, `IsReflOn.isSerialOn`,
  `isIrreflOn_of_isConverseWellFoundedOn`, `isConverseWellFoundedOn_iff_hasNoInfiniteChainOn`), plus
  `S5Frame` equivalence characterization and `FINITE_EQ_ITF_TRANSNT` (**Lemma 1.5.4**).
* **Canonical `PaperLib` Bridges**: Exact equivalences between `Is*On R W` and `SetRel.Is*` on
  `subSetRel W R`, and semantic satisfaction equivalences connecting `holds` to both
  `ModalFormula.Satisfies` (`Form.toModalFormula`) and `UnimodalFormula.satisfies`
  (`Form.ofFormBox`).
* **Sections 1.1 & 4.1 (Listing 4.19)**: Subformula/subsentence closure and finiteness on `FormBox`
  and `Form` (`FINITE_SUBFORMULA`, `FINITE_SUBSENTENCE`, `FINITE_SUBSET_SUBFORMULAS_LEMMA`,
  `FINITE_NOREPETITION`), plus substitution composition laws.
* **Section 3.1.1**: Shallow LTL (`LTLProp`) identities and an exact satisfaction bridge from
  `PaperLib`'s canonical `LTL.Formula` to Harrison's `LTLProp`.
-/

@[expose] public section

namespace Papers.arxiv_2506_10048

universe u v w

/-! ## Appendix A: Binary Relation Facts and Lemma 1.5.4 (`FINITE_EQ_ITF_TRANSNT`) -/

/-- Every reflexive relation on `W` is serial on `W` (Appendix A, Fact A.1(4)). -/
theorem IsReflOn.isSerialOn {α : Type u} {R : α → α → Prop} {W : Set α} (h : IsReflOn R W) :
    IsSerialOn R W :=
  ⟨h.1, fun x hx => ⟨x, hx, h.2 x hx⟩⟩

/-- Every reflexive and Euclidean relation on `W` is symmetric on `W` (Appendix A, Fact A.1(2)). -/
theorem IsReflOn.isSymmOn_of_isEuclOn {α : Type u} {R : α → α → Prop} {W : Set α}
    (hrefl : IsReflOn R W) (heucl : IsEuclOn R W) : IsSymmOn R W :=
  ⟨hrefl.1, fun x hx y hy hxy => heucl.2 x hx y hy x hx hxy (hrefl.2 x hx)⟩

/-- Every reflexive and Euclidean relation on `W` is transitive on `W` (Appendix A). -/
theorem IsReflOn.isTransOn_of_isEuclOn {α : Type u} {R : α → α → Prop} {W : Set α}
    (hrefl : IsReflOn R W) (heucl : IsEuclOn R W) : IsTransOn R W := by
  have hsymm := hrefl.isSymmOn_of_isEuclOn heucl
  exact ⟨hrefl.1, fun x hx y hy z hz hxy hyz =>
    heucl.2 y hy x hx z hz (hsymm.2 x hx y hy hxy) hyz⟩

/-- Every symmetric and transitive relation on `W` is Euclidean on `W` (Appendix A). -/
theorem IsSymmOn.isEuclOn_of_isTransOn {α : Type u} {R : α → α → Prop} {W : Set α}
    (hsymm : IsSymmOn R W) (htrans : IsTransOn R W) : IsEuclOn R W :=
  ⟨hsymm.1, fun x hx y hy z hz hxy hxz =>
    htrans.2 y hy x hx z hz (hsymm.2 x hx y hy hxy) hxz⟩

/-- Given a symmetric relation `R` on `W`, `R` is transitive iff `R` is Euclidean
(Appendix A, Fact A.1(1)). -/
theorem IsSymmOn.isTransOn_iff_isEuclOn {α : Type u} {R : α → α → Prop} {W : Set α}
    (hsymm : IsSymmOn R W) : IsTransOn R W ↔ IsEuclOn R W := by
  refine ⟨fun htrans => hsymm.isEuclOn_of_isTransOn htrans, fun heucl => ⟨hsymm.1, ?_⟩⟩
  intro x hx y hy z hz hxy hyz
  exact heucl.2 y hy x hx z hz (hsymm.2 x hx y hy hxy) hyz

/-- A relation `R` on `W` is an equivalence relation iff it is reflexive and Euclidean
(Appendix A, Fact A.1(3)). -/
theorem isEquivOn_iff_refl_and_eucl {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsEquivOn R W ↔ IsReflOn R W ∧ IsEuclOn R W := by
  constructor
  · rintro ⟨hrefl, hsymm, htrans⟩
    exact ⟨hrefl, hsymm.isEuclOn_of_isTransOn htrans⟩
  · rintro ⟨hrefl, heucl⟩
    exact ⟨hrefl, hrefl.isSymmOn_of_isEuclOn heucl, hrefl.isTransOn_of_isEuclOn heucl⟩

/-- Every converse well-founded binary relation on `W` is irreflexive on `W`
(Appendix A, Fact A.1(5)). -/
theorem isIrreflOn_of_isConverseWellFoundedOn {α : Type u} {R : α → α → Prop} {W : Set α}
    (hbin : IsBinaryRelOn R W) (hcwf : IsConverseWellFoundedOn R W) : IsIrreflOn R W := by
  refine ⟨hbin, fun x hx hxx => ?_⟩
  obtain ⟨y, hy, hmax⟩ := hcwf {x} (Set.singleton_subset_iff.mpr hx) (Set.singleton_nonempty x)
  rw [Set.mem_singleton_iff] at hy
  subst hy
  exact hmax y (Set.mem_singleton y) hxx

/-- Converse well-foundedness on `W` is equivalent to the absence of infinite `R`-ascending chains
in `W` (Appendix A). -/
theorem isConverseWellFoundedOn_iff_hasNoInfiniteChainOn
    {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsConverseWellFoundedOn R W ↔ HasNoInfiniteChainOn R W := by
  constructor
  · intro hwf ⟨f, hf⟩
    have hsub : Set.range f ⊆ W := by
      rintro _ ⟨n, rfl⟩
      exact (hf n).1
    have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
    obtain ⟨x, ⟨n, rfl⟩, hmax⟩ := hwf (Set.range f) hsub hne
    exact hmax (f (n + 1)) ⟨n + 1, rfl⟩ (hf n).2
  · intro hno S hSW ⟨x₀, hx₀⟩
    by_contra hnot
    push Not at hnot
    have hstep : ∀ x : S, ∃ y : S, R x.1 y.1 := by
      intro ⟨x, hx⟩
      obtain ⟨y, hy, hxy⟩ := hnot x hx
      exact ⟨⟨y, hy⟩, hxy⟩
    choose next hnext using hstep
    apply hno
    refine ⟨fun n => (next^[n] ⟨x₀, hx₀⟩).1, fun n => ⟨hSW (next^[n] ⟨x₀, hx₀⟩).2, ?_⟩⟩
    dsimp only
    rw [Function.iterate_succ_apply' next n ⟨x₀, hx₀⟩]
    exact hnext (next^[n] ⟨x₀, hx₀⟩)

/-- Well-foundedness of `R` on `W` is equivalent to Lean's `WellFounded` on the restricted
relation over `{x : α // x ∈ W}` (Appendix A). -/
theorem isWellFoundedOn_iff_wellFounded {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsWellFoundedOn R W ↔ WellFounded (fun x y : {x : α // x ∈ W} => R x.1 y.1) := by
  rw [isWellFoundedOn_iff, WellFounded.wellFounded_iff_has_min]
  constructor
  · intro hwf s ⟨x₀, hx₀⟩
    obtain ⟨m, ⟨⟨m', hm'W⟩, hm's, rfl⟩, hmin⟩ :=
      hwf (Subtype.val '' s) (by rintro _ ⟨u, _, rfl⟩; exact u.2) ⟨x₀.1, x₀, hx₀, rfl⟩
    exact ⟨⟨m', hm'W⟩, hm's, fun y hy => hmin y.1 ⟨y, hy, rfl⟩⟩
  · intro hwf S hSW ⟨x₀, hx₀⟩
    let s : Set {x : α // x ∈ W} := {u | u.1 ∈ S}
    obtain ⟨m, hm, hmin⟩ := hwf s ⟨⟨x₀, hSW hx₀⟩, hx₀⟩
    exact ⟨m.1, hm, fun y hy => hmin ⟨y, hSW hy⟩ hy⟩

/-- Converse well-foundedness of `R` on `W` is equivalent to Lean's `WellFounded` on the flipped
relation over `{x : α // x ∈ W}` (Appendix A). -/
theorem isConverseWellFoundedOn_iff_wellFounded {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsConverseWellFoundedOn R W ↔ WellFounded (fun y x : {x : α // x ∈ W} => R x.1 y.1) :=
  isWellFoundedOn_iff_wellFounded (fun y x => R x y) W

/-- For a binary relation `R` on `W`, converse well-foundedness on `W` is equivalent to
well-foundedness of the flipped relation on the ambient type `α` (`WF (\x y. R y x)`). -/
theorem isConverseWellFoundedOn_iff_wellFounded_flip {α : Type u} {R : α → α → Prop} {W : Set α}
    (hbin : IsBinaryRelOn R W) :
    IsConverseWellFoundedOn R W ↔ WellFounded (fun y x : α => R x y) := by
  rw [isConverseWellFoundedOn_iff, WellFounded.wellFounded_iff_has_min]
  constructor
  · intro hwf S hSne
    by_cases hsub : S ⊆ W
    · exact hwf S hsub hSne
    · rw [Set.not_subset] at hsub
      obtain ⟨x, hxS, hxW⟩ := hsub
      exact ⟨x, hxS, fun y _ hxy => hxW (hbin x y hxy).1⟩
  · intro hwf S _ hSne
    exact hwf S hSne

/-- For a binary relation `R` on `W`, having no infinite `R`-ascending chain in `W` is equivalent
to well-foundedness of the flipped relation on the ambient type `α`. -/
theorem hasNoInfiniteChainOn_iff_wellFounded_flip {α : Type u} {R : α → α → Prop} {W : Set α}
    (hbin : IsBinaryRelOn R W) :
    HasNoInfiniteChainOn R W ↔ WellFounded (fun y x : α => R x y) :=
  (isConverseWellFoundedOn_iff_hasNoInfiniteChainOn R W).symm.trans
    (isConverseWellFoundedOn_iff_wellFounded_flip hbin)

/-- A frame is in `S5Frame` iff it is a frame whose relation is an equivalence relation on `f.1`
(Section 1.5). -/
theorem mem_S5Frame_iff_refl_symm_trans {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ S5Frame ↔ f ∈ FRAME ∧ IsReflOn f.2 f.1 ∧ IsSymmOn f.2 f.1 ∧ IsTransOn f.2 f.1 := by
  rw [mem_S5Frame_iff]
  constructor
  · rintro ⟨hf, hrefl, heucl⟩
    exact ⟨hf, hrefl, hrefl.isSymmOn_of_isEuclOn heucl, hrefl.isTransOn_of_isEuclOn heucl⟩
  · rintro ⟨hf, hrefl, hsymm, htrans⟩
    exact ⟨hf, hrefl, hsymm.isEuclOn_of_isTransOn htrans⟩

/-- Equivalence of `S5Frame` membership with `IsEquivOn`. -/
theorem mem_S5Frame_iff_isEquivOn {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ S5Frame ↔ f ∈ FRAME ∧ IsEquivOn f.2 f.1 := by
  rw [mem_S5Frame_iff, isEquivOn_iff_refl_and_eucl]

/-- In any transitive relation `R` on `W`, an `R`-chain `g : ℕ → α` in `W` satisfies
`R (g i) (g j)` whenever `i < j`. -/
theorem IsTransOn.chain_lt {α : Type u} {R : α → α → Prop} {W : Set α}
    (htrans : IsTransOn R W) {g : ℕ → α} (hg : ∀ n, g n ∈ W ∧ R (g n) (g (n + 1)))
    {i j : ℕ} (hij : i < j) : R (g i) (g j) := by
  induction j, hij using Nat.le_induction with
  | base => exact (hg i).2
  | succ k hik ih =>
    exact htrans.2 (g i) (hg i).1 (g k) (hg k).1 (g (k + 1)) (hg (k + 1)).1 ih (hg k).2

/-- **Lemma 1.5.4 (`FINITE_EQ_ITF_TRANSNT`, Section 1.5, Listing 4.11)**:
Over finite frames, being transitive and converse well-founded (`TRANSNT`) is equivalent to
being finite, irreflexive, and transitive (`ITF`). -/
theorem FINITE_EQ_ITF_TRANSNT {α : Type u} :
    {f : Set α × (α → α → Prop) | f ∈ TRANSNT ∧ f.1.Finite} =
      (ITF : Set (Set α × (α → α → Prop))) := by
  ext f
  simp only [Set.mem_ofPred_eq, mem_TRANSNT_iff, mem_ITF_iff, mem_FiniteFrame_iff]
  constructor
  · rintro ⟨⟨hframe, htrans, hno⟩, hfin⟩
    refine ⟨⟨hframe, hfin⟩, ⟨hframe.2, ?_⟩, htrans⟩
    intro x hx hxx
    exact hno ⟨fun _ => x, fun _ => ⟨hx, hxx⟩⟩
  · rintro ⟨⟨hframe, hfin⟩, hirrefl, htrans⟩
    refine ⟨⟨hframe, htrans, ?_⟩, hfin⟩
    rintro ⟨g, hg⟩
    classical
    let WF : Finset α := hfin.toFinset
    let hmem : ∀ n : ℕ, g n ∈ WF := fun n => hfin.mem_toFinset.mpr (hg n).1
    let gFin : Fin (WF.card + 1) → WF := fun i => ⟨g i.1, hmem i.1⟩
    have hcard : Fintype.card WF < Fintype.card (Fin (WF.card + 1)) := by
      simp
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt gFin hcard
    have hg_eq : g i.1 = g j.1 := Subtype.ext_iff.mp hij_eq
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hrel : f.2 (g i.1) (g j.1) := htrans.chain_lt hg hlt
      rw [← hg_eq] at hrel
      exact hirrefl.2 (g i.1) (hg i.1).1 hrel
    · exact hij_ne (Fin.ext heq)
    · have hrel : f.2 (g j.1) (g i.1) := htrans.chain_lt hg hgt
      rw [hg_eq] at hrel
      exact hirrefl.2 (g j.1) (hg j.1).1 hrel

/-! ## Canonical `PaperLib` Bridges for Relations, `FormBox`, and `Form` -/

/-- Exact bridge between `IsReflOn R W` and Mathlib's `SetRel.IsRefl` on `subSetRel W R`. -/
theorem isReflOn_iff_subSetRel {α : Type u} {R : α → α → Prop} {W : Set α}
    (hbin : IsBinaryRelOn R W) :
    IsReflOn R W ↔ (subSetRel W R).IsRefl := by
  constructor
  · intro h
    exact ⟨fun x => mem_subSetRel_iff W R x x |>.mpr (h.2 x.1 x.2)⟩
  · intro h
    exact ⟨hbin, fun x hx => (mem_subSetRel_iff W R ⟨x, hx⟩ ⟨x, hx⟩).mp (h.refl ⟨x, hx⟩)⟩

/-- Exact bridge between `IsSymmOn R W` and Mathlib's `SetRel.IsSymm` on `subSetRel W R`. -/
theorem isSymmOn_iff_subSetRel {α : Type u} {R : α → α → Prop} {W : Set α}
    (hbin : IsBinaryRelOn R W) :
    IsSymmOn R W ↔ (subSetRel W R).IsSymm := by
  constructor
  · intro h
    exact ⟨fun x y hxy => (mem_subSetRel_iff W R y x).mpr (h.2 x.1 x.2 y.1 y.2 hxy)⟩
  · intro h
    exact ⟨hbin, fun x hx y hy hxy =>
      (mem_subSetRel_iff W R ⟨y, hy⟩ ⟨x, hx⟩).mp (h.symm ⟨x, hx⟩ ⟨y, hy⟩ hxy)⟩

/-- Exact bridge between `IsTransOn R W` and Mathlib's `SetRel.IsTrans` on `subSetRel W R`. -/
theorem isTransOn_iff_subSetRel {α : Type u} {R : α → α → Prop} {W : Set α}
    (hbin : IsBinaryRelOn R W) :
    IsTransOn R W ↔ (subSetRel W R).IsTrans := by
  constructor
  · intro h
    exact ⟨fun x y z hxy hyz =>
      (mem_subSetRel_iff W R x z).mpr (h.2 x.1 x.2 y.1 y.2 z.1 z.2 hxy hyz)⟩
  · intro h
    exact ⟨hbin, fun x hx y hy z hz hxy hyz =>
      (mem_subSetRel_iff W R ⟨x, hx⟩ ⟨z, hz⟩).mp
        (h.trans ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz)⟩

/-- Exact bridge between `IsSerialOn R W` and `PaperLib`'s `SetRel.IsSerial` on
`subSetRel W R`. -/
theorem isSerialOn_iff_subSetRel {α : Type u} {R : α → α → Prop} {W : Set α}
    (hbin : IsBinaryRelOn R W) :
    IsSerialOn R W ↔ (subSetRel W R).IsSerial := by
  constructor
  · intro h x
    obtain ⟨y, hy, hxy⟩ := h.2 x.1 x.2
    exact ⟨⟨y, hy⟩, (mem_subSetRel_iff W R x ⟨y, hy⟩).mpr hxy⟩
  · intro h
    refine ⟨hbin, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := h ⟨x, hx⟩
    exact ⟨y.1, y.2, (mem_subSetRel_iff W R ⟨x, hx⟩ y).mp hy⟩

/-- Exact bridge between `IsEuclOn R W` and `PaperLib`'s `SetRel.IsEuclidean` on
`subSetRel W R`. -/
theorem isEuclOn_iff_subSetRel {α : Type u} {R : α → α → Prop} {W : Set α}
    (hbin : IsBinaryRelOn R W) :
    IsEuclOn R W ↔ (subSetRel W R).IsEuclidean := by
  constructor
  · intro h x y z hxy hxz
    exact (mem_subSetRel_iff W R y z).mpr (h.2 x.1 x.2 y.1 y.2 z.1 z.2 hxy hxz)
  · intro h
    exact ⟨hbin, fun x hx y hy z hz hxy hxz =>
      (mem_subSetRel_iff W R ⟨y, hy⟩ ⟨z, hz⟩).mp
        (h ((mem_subSetRel_iff W R ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy)
          ((mem_subSetRel_iff W R ⟨x, hx⟩ ⟨z, hz⟩).mpr hxz))⟩

/-- Exact satisfaction bridge between HOLMS `holds` on `(W, R, V)` and `PaperLib`'s
`ModalFormula.Satisfies` on the induced carrier `{x : α // x ∈ W}`. -/
theorem holds_iff_toModalFormula_satisfies {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p : Form) (w : {x : α // x ∈ W}) :
    holds W R V p w.1 ↔
      (Form.toModalFormula p).Satisfies (subSetRel W R) (subVal W V) w := by
  induction p generalizing w with
  | bot => simp
  | top => simp
  | atom a => simp
  | neg p ih =>
    simp only [holds_neg, Form.toModalFormula_neg, ModalFormula.satisfies_neg]
    exact not_congr (ih w)
  | and p q ihp ihq =>
    simp only [holds_and, Form.toModalFormula_and, ModalFormula.satisfies_and]
    exact and_congr (ihp w) (ihq w)
  | or p q ihp ihq =>
    simp only [holds_or, Form.toModalFormula_or, ModalFormula.satisfies_or]
    exact or_congr (ihp w) (ihq w)
  | imp p q ihp ihq =>
    simp only [holds_imp, Form.toModalFormula_imp, ModalFormula.satisfies_or,
      ModalFormula.satisfies_neg, imp_iff_not_or]
    exact or_congr (not_congr (ihp w)) (ihq w)
  | iff p q ihp ihq =>
    simp only [holds_iff, Form.toModalFormula_iff, ModalFormula.satisfies_and,
      ModalFormula.satisfies_or, ModalFormula.satisfies_neg]
    rw [ihp w, ihq w]
    tauto
  | box p ih =>
    simp only [holds_box, Form.toModalFormula_box, ModalFormula.satisfies_box,
      mem_subSetRel_iff]
    constructor
    · intro h w' hr
      exact (ih w').mp (h w'.1 w'.2 hr)
    · intro h w' hw' hr
      exact (ih ⟨w', hw'⟩).mpr (h ⟨w', hw'⟩ hr)

/-- Exact frame validity bridge between `holdsIn W R p` and `ModalFormula.ValidOnFrame`. -/
theorem holdsIn_iff_toModalFormula_validOnFrame {α : Type u} (W : Set α) (R : α → α → Prop)
    (p : Form) :
    holdsIn W R p ↔ (Form.toModalFormula p).ValidOnFrame (subSetRel W R) := by
  simp only [holdsIn_iff, ModalFormula.validOnFrame_iff]
  constructor
  · intro h V w
    have h' := h (fun a u => ∃ hu : u ∈ W, ⟨u, hu⟩ ∈ V a) w.1 w.2
    have hs := (holds_iff_toModalFormula_satisfies W R
      (fun a u => ∃ hu : u ∈ W, ⟨u, hu⟩ ∈ V a) p w).mp h'
    have heq : subVal W (fun a u => ∃ hu : u ∈ W, ⟨u, hu⟩ ∈ V a) = V := by
      funext a
      ext x
      simp only [mem_subVal_iff]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.2, hx⟩⟩
    exact heq ▸ hs
  · intro h V w hw
    exact (holds_iff_toModalFormula_satisfies W R V p ⟨w, hw⟩).mpr (h (subVal W V) ⟨w, hw⟩)

/-- Exact satisfaction bridge between Chapter 1's minimal `FormBox` (`UnimodalFormula String`)
and HOLMS `Form` via `Form.ofFormBox`. -/
theorem holds_ofFormBox_iff {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p : FormBox) (w : {x : α // x ∈ W}) :
    holds W R V (Form.ofFormBox p) w.1 ↔
      UnimodalFormula.satisfies (fun x y : {x : α // x ∈ W} => R x.1 y.1)
        (subVal W V) w p := by
  induction p generalizing w with
  | var a => simp
  | bot => simp
  | imp p q ihp ihq =>
    simp only [Form.ofFormBox_imp, holds_imp, UnimodalFormula.satisfies_imp]
    exact imp_congr (ihp w) (ihq w)
  | box p ih =>
    simp only [Form.ofFormBox_box, holds_box, UnimodalFormula.satisfies_box]
    constructor
    · intro h u hr
      exact (ih u).mp (h u.1 u.2 hr)
    · intro h u hu hr
      exact (ih ⟨u, hu⟩).mpr (h ⟨u, hu⟩ hr)

/-! ## Sections 1.1 & 4.1: Subformulas, Subsentences, Finiteness, and Substitution -/

namespace FormBox

/-- Every minimal modal formula belongs to its own `subformulas`. -/
@[simp]
theorem mem_subformulas_self (p : FormBox) : p ∈ subformulas p := by
  cases p <;> simp [subformulas_var, subformulas_bot, subformulas_imp, subformulas_box]

/-- Every minimal modal formula has finitely many subformulas (Fact 1.1.1). -/
theorem finite_subformula (q : FormBox) : {p : FormBox | Subformula p q}.Finite :=
  (subformulas q).finite_toSet

/-- Reflexivity of `FormBox.Subformula`. -/
theorem subformula_refl (p : FormBox) : Subformula p p :=
  mem_subformulas_self p

/-- If `p ∈ FormBox.subformulas q`, then `FormBox.subformulas p ⊆ FormBox.subformulas q`. -/
theorem subformulas_subset_of_mem {p q : FormBox} (h : p ∈ subformulas q) :
    subformulas p ⊆ subformulas q := by
  induction q with
  | var a =>
    simp only [subformulas_var, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | bot =>
    simp only [subformulas_bot, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | imp q₁ q₂ ih₁ ih₂ =>
    simp only [subformulas_imp, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | box q ih =>
    simp only [subformulas_box, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)

/-- Transitivity of `FormBox.Subformula`. -/
theorem Subformula.trans {p q r : FormBox} (hpq : Subformula p q) (hqr : Subformula q r) :
    Subformula p r :=
  subformulas_subset_of_mem hqr hpq

/-- Left implication inversion for `FormBox.Subformula`. -/
theorem subformula_of_imp_left {p r q : FormBox} (h : Subformula (.imp p r) q) :
    Subformula p q :=
  Subformula.trans (by simp [subformula_iff, subformulas_imp]) h

/-- Right implication inversion for `FormBox.Subformula`. -/
theorem subformula_of_imp_right {p r q : FormBox} (h : Subformula (.imp p r) q) :
    Subformula r q :=
  Subformula.trans (by simp [subformula_iff, subformulas_imp]) h

/-- Modal box inversion for `FormBox.Subformula`. -/
theorem subformula_of_box {p q : FormBox} (h : Subformula (.box p) q) :
    Subformula p q :=
  Subformula.trans (by simp [subformula_iff, subformulas_box]) h

/-- Negation inversion for `FormBox.Subformula`: if `¬p` is a subformula of `q`, so is `p`. -/
theorem subformula_of_neg {p q : FormBox} (h : Subformula p.neg q) :
    Subformula p q := by
  rw [UnimodalFormula.neg_def] at h
  exact subformula_of_imp_left h

/-- There are only finitely many sets composed of subformulas of a given `q : FormBox`. -/
theorem finite_subset_subformulas (q : FormBox) :
    {s : Set FormBox | ∀ p ∈ s, Subformula p q}.Finite := by
  classical
  refine ((subformulas q).powerset.finite_toSet.image
    (fun t : Finset FormBox => (t : Set FormBox))).subset ?_
  intro s hs
  refine ⟨(subformulas q).filter (fun p => p ∈ s),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  ext p
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, subformula_iff] at hs ⊢
  exact ⟨fun hp => hp.2, fun hp => ⟨hs p hp, hp⟩⟩

/-- Finite set of subsentences of a minimal modal formula `q : FormBox`. -/
def subsentences (q : FormBox) : Finset FormBox :=
  subformulas q ∪ (subformulas q).image UnimodalFormula.neg

/-- Membership in `FormBox.subsentences q` characterizes `FormBox.Subsentence p q`. -/
@[simp]
theorem mem_subsentences_iff (p q : FormBox) :
    p ∈ subsentences q ↔ Subsentence p q := by
  simp only [subsentences, Finset.mem_union, Finset.mem_image, subsentence_iff, subformula_iff]
  tauto

/-- Every minimal modal formula has only finitely many subsentences. -/
theorem finite_subsentence (q : FormBox) : {p : FormBox | Subsentence p q}.Finite := by
  have h : {p : FormBox | Subsentence p q} = ↑(subsentences q) := by
    ext p
    simp
  rw [h]
  exact (subsentences q).finite_toSet

/-- There are only finitely many sets composed of subsentences of a given `q : FormBox`. -/
theorem finite_subset_subsentences (q : FormBox) :
    {s : Set FormBox | ∀ p ∈ s, Subsentence p q}.Finite := by
  classical
  refine ((subsentences q).powerset.finite_toSet.image
    (fun t : Finset FormBox => (t : Set FormBox))).subset ?_
  intro s hs
  refine ⟨(subsentences q).filter (fun p => p ∈ s),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  ext p
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_subsentences_iff]
  exact ⟨fun hp => hp.2, fun hp => ⟨hs p hp, hp⟩⟩

/-- Embedding `FormBox` into `Form` commutes with single-atom substitution. -/
@[simp]
theorem ofFormBox_substAtom (x : String) (a p : FormBox) :
    Form.ofFormBox (substAtom x a p) =
      Form.substAtom x (Form.ofFormBox a) (Form.ofFormBox p) := by
  induction p with
  | var y =>
    simp only [substAtom_var, Form.ofFormBox_var, Form.substAtom_atom]
    split_ifs <;> rfl
  | bot => simp
  | imp p q ihp ihq => simp [ihp, ihq]
  | box p ih => simp [ih]

/-- Semantic single-atom substitution lemma for `FormBox` evaluated via `holds` and
`Form.ofFormBox`. -/
theorem holds_substAtom_iff {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (x : String) (a p : FormBox) (w : α) :
    holds W R V (Form.ofFormBox (substAtom x a p)) w ↔
      holds W R (fun y u => if y = x then holds W R V (Form.ofFormBox a) u else V y u)
        (Form.ofFormBox p) w := by
  induction p generalizing w with
  | var y =>
    simp only [substAtom_var, Form.ofFormBox_var, holds_atom]
    split_ifs <;> simp
  | bot => simp
  | imp p q ihp ihq =>
    simp only [substAtom_imp, Form.ofFormBox_imp, holds_imp, ihp w, ihq w]
  | box p ih =>
    simp only [substAtom_box, Form.ofFormBox_box, holds_box]
    exact forall_congr' fun u => imp_congr_right fun _ => imp_congr_right fun _ => ih u

/-- Semantic single-atom substitution lemma for `FormBox` on `UnimodalFormula.satisfies`. -/
theorem satisfies_substAtom_iff {W : Type u} (R : W → W → Prop) (V : String → Set W)
    (x : String) (a p : FormBox) (w : W) :
    UnimodalFormula.satisfies R V w (substAtom x a p) ↔
      UnimodalFormula.satisfies R
        (fun y => if y = x then {u | UnimodalFormula.satisfies R V u a} else V y) w p := by
  induction p generalizing w with
  | var y =>
    simp only [substAtom_var, UnimodalFormula.satisfies_var]
    split_ifs <;> simp
  | bot => simp
  | imp p q ihp ihq =>
    simp only [substAtom_imp, UnimodalFormula.satisfies_imp, ihp w, ihq w]
  | box p ih =>
    simp only [substAtom_box, UnimodalFormula.satisfies_box]
    exact forall_congr' fun u => imp_congr_right fun _ => ih u

/-- Biconditional abbreviation `B ↔ C := (B → C) ∧ (C → B)` on minimal modal formulas `FormBox`
(Convention 1.1.1). -/
def iff (φ ψ : FormBox) : FormBox :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Definitional unfolding of `FormBox.iff`. -/
theorem iff_def (φ ψ : FormBox) : FormBox.iff φ ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- **Lemma 1.2.1(1) (`lem:forc_conn`, Section 1.2)**: forcing of defined negation on `FormBox`. -/
theorem satisfies_neg {α : Type u} (W : Set α) (R : α → α → Prop) (V : String → α → Prop)
    (p : FormBox) (w : {x : α // x ∈ W}) :
    holds W R V (Form.ofFormBox p.neg) w.1 ↔ ¬ holds W R V (Form.ofFormBox p) w.1 := by
  rw [holds_ofFormBox_iff, holds_ofFormBox_iff, UnimodalFormula.satisfies_neg]

/-- **Lemma 1.2.1(2) (`lem:forc_conn`, Section 1.2)**: forcing of defined conjunction on
`FormBox`. -/
theorem satisfies_and {α : Type u} (W : Set α) (R : α → α → Prop) (V : String → α → Prop)
    (p q : FormBox) (w : {x : α // x ∈ W}) :
    holds W R V (Form.ofFormBox (p.and q)) w.1 ↔
      holds W R V (Form.ofFormBox p) w.1 ∧ holds W R V (Form.ofFormBox q) w.1 := by
  rw [holds_ofFormBox_iff, holds_ofFormBox_iff, holds_ofFormBox_iff,
    UnimodalFormula.satisfies_and]

/-- **Lemma 1.2.1(3) (`lem:forc_conn`, Section 1.2)**: forcing of defined disjunction on
`FormBox`. -/
theorem satisfies_or {α : Type u} (W : Set α) (R : α → α → Prop) (V : String → α → Prop)
    (p q : FormBox) (w : {x : α // x ∈ W}) :
    holds W R V (Form.ofFormBox (p.or q)) w.1 ↔
      holds W R V (Form.ofFormBox p) w.1 ∨ holds W R V (Form.ofFormBox q) w.1 := by
  rw [holds_ofFormBox_iff, holds_ofFormBox_iff, holds_ofFormBox_iff,
    UnimodalFormula.satisfies_or]

/-- **Lemma 1.2.1(4) (`lem:forc_conn`, Section 1.2)**: forcing of defined biconditional on
`FormBox`. -/
theorem satisfies_iff {α : Type u} (W : Set α) (R : α → α → Prop) (V : String → α → Prop)
    (p q : FormBox) (w : {x : α // x ∈ W}) :
    holds W R V (Form.ofFormBox (FormBox.iff p q)) w.1 ↔
      (holds W R V (Form.ofFormBox p) w.1 ↔ holds W R V (Form.ofFormBox q) w.1) := by
  rw [iff_def, satisfies_and, holds_ofFormBox_iff, holds_ofFormBox_iff, holds_ofFormBox_iff,
    holds_ofFormBox_iff, UnimodalFormula.satisfies_imp, UnimodalFormula.satisfies_imp]
  exact iff_iff_implies_and_implies.symm

/-- **Lemma 1.2.1(5) (`lem:forc_conn`, Section 1.2)**: forcing of defined possibility `◇B` on
`FormBox`. -/
theorem satisfies_diamond {α : Type u} (W : Set α) (R : α → α → Prop) (V : String → α → Prop)
    (p : FormBox) (w : {x : α // x ∈ W}) :
    holds W R V (Form.ofFormBox p.diamond) w.1 ↔
      ∃ x ∈ W, R w.1 x ∧ holds W R V (Form.ofFormBox p) x := by
  rw [holds_ofFormBox_iff, UnimodalFormula.satisfies_diamond]
  constructor
  · rintro ⟨x, hwx, hx⟩
    exact ⟨x.1, x.2, hwx, (holds_ofFormBox_iff W R V p x).mpr hx⟩
  · rintro ⟨x, hxW, hwx, hx⟩
    exact ⟨⟨x, hxW⟩, hwx, (holds_ofFormBox_iff W R V p ⟨x, hxW⟩).mp hx⟩

end FormBox

namespace Form

/-- Every formula is a member of its own `subformulas` finset. -/
@[simp]
theorem mem_subformulas_self (p : Form) : p ∈ subformulas p := by
  cases p <;> simp [subformulas_bot, subformulas_top, subformulas_atom, subformulas_neg,
    subformulas_and, subformulas_or, subformulas_imp, subformulas_iff, subformulas_box]

/-- Reflexivity of `Subformula`. -/
theorem subformula_refl (p : Form) : Subformula p p :=
  mem_subformulas_self p

/-- If `p ∈ subformulas q`, then `subformulas p ⊆ subformulas q`. -/
theorem subformulas_subset_of_mem {p q : Form} (h : p ∈ subformulas q) :
    subformulas p ⊆ subformulas q := by
  induction q with
  | bot =>
    simp only [subformulas_bot, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | top =>
    simp only [subformulas_top, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | atom a =>
    simp only [subformulas_atom, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | neg q ih =>
    simp only [subformulas_neg, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)
  | and q₁ q₂ ih₁ ih₂ =>
    simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | or q₁ q₂ ih₁ ih₂ =>
    simp only [subformulas_or, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | imp q₁ q₂ ih₁ ih₂ =>
    simp only [subformulas_imp, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | iff q₁ q₂ ih₁ ih₂ =>
    simp only [subformulas_iff, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | box q ih =>
    simp only [subformulas_box, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)

/-- Transitivity of `Subformula`. -/
theorem Subformula.trans {p q r : Form} (hpq : Subformula p q) (hqr : Subformula q r) :
    Subformula p r :=
  subformulas_subset_of_mem hqr hpq

/-- Every formula has only finitely many subformulas (Fact 1.1.1, Listing 4.19
`FINITE_SUBFORMULA`). -/
theorem FINITE_SUBFORMULA (q : Form) : {p : Form | Subformula p q}.Finite :=
  (subformulas q).finite_toSet

/-- Every formula has only finitely many subsentences (Listing 4.19 `FINITE_SUBSENTENCE`). -/
theorem FINITE_SUBSENTENCE (q : Form) : {p : Form | Subsentence p q}.Finite := by
  have h : {p : Form | Subsentence p q} = ↑(subsentences q) := by
    ext p
    simp
  rw [h]
  exact (subsentences q).finite_toSet

/-- There are only finitely many sets composed of subformulas of a given formula `q`
(Fact 1.1.1, Listing 4.19 `FINITE_SUBSET_SUBFORMULAS_LEMMA`). -/
theorem FINITE_SUBSET_SUBFORMULAS_LEMMA (q : Form) :
    {s : Set Form | ∀ p ∈ s, Subformula p q}.Finite := by
  classical
  refine ((subformulas q).powerset.finite_toSet.image
    (fun t : Finset Form => (t : Set Form))).subset ?_
  intro s hs
  refine ⟨(subformulas q).filter (fun p => p ∈ s),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  ext p
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, subformula_iff_mem_subformulas] at hs ⊢
  exact ⟨fun hp => hp.2, fun hp => ⟨hs p hp, hp⟩⟩

/-- There are only finitely many sets composed of subsentences of a given formula `q`
(Listing 4.19). -/
theorem finite_subset_subsentences (q : Form) :
    {s : Set Form | ∀ p ∈ s, Subsentence p q}.Finite := by
  classical
  refine ((subsentences q).powerset.finite_toSet.image
    (fun t : Finset Form => (t : Set Form))).subset ?_
  intro s hs
  refine ⟨(subsentences q).filter (fun p => p ∈ s),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  ext p
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_subsentences_iff]
  exact ⟨fun hp => hp.2, fun hp => ⟨hs p hp, hp⟩⟩

/-- Identity substitution leaves any formula unchanged. -/
@[simp]
theorem psubst_id (p : Form) : psubst Form.atom p = p := by
  induction p <;> simp_all

/-- Composition of uniform substitutions. -/
theorem psubst_comp (f g : String → Form) (p : Form) :
    psubst f (psubst g p) = psubst (fun a => psubst f (g a)) p := by
  induction p <;> simp_all

end Form

/-- Duplicate-free lists drawn from a finite set `s` form a finite set
(HOLMS `misc.ml`, `FINITE_NOREPETITION`). -/
theorem FINITE_NOREPETITION {α : Type u} {s : Set α} (hs : s.Finite) :
    {l : List α | l.Nodup ∧ ∀ x ∈ l, x ∈ s}.Finite := by
  classical
  let fs : Finset α := hs.toFinset
  let T : Type u := Fin fs.card → Option fs
  let _ : Finite T := inferInstance
  let S : Set (List α) := {l : List α | l.Nodup ∧ ∀ x ∈ l, x ∈ s}
  let enc : S → T := fun l i =>
    if h : i.1 < l.1.length then
      some ⟨l.1[i.1], hs.mem_toFinset.mpr (l.2.2 _ (List.getElem_mem h))⟩
    else none
  have hlen_le : ∀ l : S, l.1.length ≤ fs.card := fun l => by
    have hsub : l.1.toFinset ⊆ fs := fun x hx =>
      hs.mem_toFinset.mpr (l.2.2 x (List.mem_toFinset.mp hx))
    simpa [List.toFinset_card_of_nodup l.2.1] using Finset.card_le_card hsub
  have hinj : Function.Injective enc := by
    rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ h
    have hc₁ : l₁.length ≤ fs.card := hlen_le ⟨l₁, hl₁⟩
    have hc₂ : l₂.length ≤ fs.card := hlen_le ⟨l₂, hl₂⟩
    have hlen : l₁.length = l₂.length := by
      by_contra hne
      rcases lt_trichotomy l₁.length l₂.length with hlt | heq | hgt
      · have hval := congrFun h ⟨l₁.length, lt_of_lt_of_le hlt hc₂⟩
        simp [enc, hlt] at hval
      · exact hne heq
      · have hval := congrFun h ⟨l₂.length, lt_of_lt_of_le hgt hc₁⟩
        simp [enc, hgt] at hval
    apply Subtype.ext
    apply List.ext_getElem hlen
    intro i h₁ h₂
    have hval := congrFun h ⟨i, lt_of_lt_of_le h₁ hc₁⟩
    simp only [enc, h₁, ↓reduceDIte, h₂, Option.some.injEq, Subtype.mk.injEq] at hval
    exact hval
  let _ : Finite S := Finite.of_injective enc hinj
  exact Set.toFinite S

/-! ## Section 3.1.1: Shallow LTL and `PaperLib.Logic.Temporal.Syntax` Bridge -/

/-- Duality between `ltlEventually` and `ltlAlways` in Harrison's shallow LTL. -/
@[simp]
theorem ltlEventually_eq_not_always_not (p : LTLProp) :
    ltlEventually p = ltlNot (ltlAlways (ltlNot p)) := by
  funext t
  simp

/-- Fixed-point unfolding of `ltlAlways`: `Always p t ↔ p t ∧ Next (Always p) t`. -/
theorem ltlAlways_unfold (p : LTLProp) (t : ℕ) :
    ltlAlways p t ↔ p t ∧ ltlNext (ltlAlways p) t := by
  simp only [ltlAlways_apply, ltlNext_apply]
  constructor
  · intro h
    exact ⟨h t (le_refl t), fun t' ht' => h t' (Nat.le_of_succ_le ht')⟩
  · rintro ⟨h0, hsucc⟩ t' ht'
    rcases eq_or_lt_of_le ht' with rfl | hlt
    · exact h0
    · exact hsucc t' hlt

/-- Translation of `PaperLib`'s `LTL.Formula` along a trace `u : ℕ → α` and state valuation
`val : α → AP → Prop` into Harrison's shallow `LTLProp`. -/
def ltlPropOfFormula {α : Type u} {AP : Type v} (val : α → AP → Prop) (u : ℕ → α) :
    LTL.Formula AP → LTLProp
  | .top => ltlTrue
  | .bot => ltlFalse
  | .atom a => fun t => val (u t) a
  | .and p q => ltlAnd (ltlPropOfFormula val u p) (ltlPropOfFormula val u q)
  | .or p q => ltlOr (ltlPropOfFormula val u p) (ltlPropOfFormula val u q)
  | .neg p => ltlNot (ltlPropOfFormula val u p)
  | .next p => ltlNext (ltlPropOfFormula val u p)
  | .untilOp p q => ltlUntil (ltlPropOfFormula val u p) (ltlPropOfFormula val u q)

/-- Exact semantic agreement between `LTL.Formula.Satisfies` on shifted suffixes `LTL.suffix u t`
and Harrison's shallow `LTLProp` evaluation `ltlPropOfFormula`. -/
theorem ltlFormula_satisfies_iff_ltlPropOfFormula {α : Type u} {AP : Type v}
    (val : α → AP → Prop) (u : ℕ → α) (φ : LTL.Formula AP) (t : ℕ) :
    φ.Satisfies val (LTL.suffix u t) ↔ ltlPropOfFormula val u φ t := by
  induction φ generalizing t with
  | top => simp [ltlPropOfFormula]
  | bot => simp [ltlPropOfFormula]
  | atom a =>
    simp only [LTL.Formula.satisfies_atom, LTL.suffix_apply, Nat.zero_add, ltlPropOfFormula]
  | and p q ihp ihq =>
    simp only [LTL.Formula.satisfies_and, ltlPropOfFormula, ltlAnd_apply, ihp t, ihq t]
  | or p q ihp ihq =>
    simp only [LTL.Formula.satisfies_or, ltlPropOfFormula, ltlOr_apply, ihp t, ihq t]
  | neg p ih =>
    simp only [LTL.Formula.satisfies_neg, ltlPropOfFormula, ltlNot_apply, ih t]
  | next p ih =>
    have hsuf : LTL.suffix (LTL.suffix u t) 1 = LTL.suffix u (t + 1) := by
      rw [LTL.suffix_add]
    rw [LTL.Formula.satisfies_next, hsuf, ih (t + 1)]
    rfl
  | untilOp p q ihp ihq =>
    simp only [LTL.Formula.satisfies_untilOp, ltlPropOfFormula, ltlUntil_apply]
    constructor
    · rintro ⟨k, hq, hp⟩
      refine ⟨t + k, Nat.le_add_right t k, fun t'' htt'' ht'' => (ihp t'').mp ?_, ?_⟩
      · have hsub : t'' - t < k := by omega
        have heq : t + (t'' - t) = t'' := by omega
        have hsuf : LTL.suffix (LTL.suffix u t) (t'' - t) = LTL.suffix u t'' := by
          rw [LTL.suffix_add, heq]
        rw [← hsuf]
        exact hp (t'' - t) hsub
      · rw [LTL.suffix_add] at hq
        exact (ihq (t + k)).mp hq
    · rintro ⟨t', htt', hp, hq⟩
      refine ⟨t' - t, ?_, fun j hj => ?_⟩
      · have heq : t + (t' - t) = t' := by omega
        rw [LTL.suffix_add, heq]
        exact (ihq t').mpr hq
      · rw [LTL.suffix_add]
        exact (ihp (t + j)).mpr (hp (t + j) (Nat.le_add_right t j) (by omega))

end Papers.arxiv_2506_10048

end
