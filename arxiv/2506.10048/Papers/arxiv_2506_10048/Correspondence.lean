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

public import Papers.arxiv_2506_10048.RelationsAndSyntax
public import Papers.arxiv_2506_10048.HilbertRulesAndSubst

/-!
# HOLMS Modal Correspondence Theory and Characteristic / Appropriate Frame Classes

This module formalizes Section 1.5 and Section 4.4.1 (Listings 4.12–4.13 & Table 1.3) from
Antonella Bilotta, *"Growing a Modular Framework for Modal Systems- HOLMS: a HOL Light Library"*
(`arXiv:2506.10048v1`):

* **Lemma 1.5.1 (Correspondence Theory)**: Single-atom and full-schema correspondence equivalences
  for seriality (`D`, `MODAL_SER`), reflexivity (`T`, `MODAL_REFL`), transitivity (`4`,
  `MODAL_TRANS`), symmetry (`B`, `MODAL_SYM`), Euclideanity (`5`, `MODAL_EUCL`), and transitivity
  with converse well-foundedness (`GL`, `MODAL_TRANSNT`), plus canonical `PaperLib` bridges.
* **Lemmas 1.5.2–1.5.3 (`CHAR_CAR`, `APPR_CAR`, `APPR_EQ_CHAR_FINITE`, Listing 4.12)**:
  Theorem-level characterizations of `CHAR S` and `APPR S`, showing `APPR S = FiniteFrame ∩ CHAR S`.
* **Table 1.3 & Listing 4.13 (`*_CHAR_*`, `*_APPR_*`)**: All 16 frame-class characterization and
  appropriateness equations for `K`, `D`, `T`, `K4`, `S4`, `B`, `S5`, and `GL`.
-/

@[expose] public section

namespace Papers.arxiv_2506_10048

universe u

/-! ## Section 1.5 & Listing 4.13: Lemma 1.5.1 (Modal Correspondence Theory) -/

/-- **Lemma 1.5.1(1) (Single-atom Seriality Correspondence, Section 1.5)**:
For any binary relation `R` on `W`, `R` is serial on `W` iff `□a → ◇a` is valid in `(W, R)`. -/
theorem isSerialOn_iff_holdsIn_DAx {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) (a : String) :
    IsSerialOn R W ↔ holdsIn W R (.imp (.box (.atom a)) (Form.diam (.atom a))) := by
  constructor
  · rintro ⟨_, hser⟩ V w hw hbox
    rw [holds_diam]
    obtain ⟨y, hy, hr⟩ := hser w hw
    exact ⟨y, hy, hr, hbox y hy hr⟩
  · intro hD
    refine ⟨hbin, fun x hx => ?_⟩
    have hdiam := hD (fun _ _ => True) x hx (fun _ _ _ => trivial)
    rw [holds_diam] at hdiam
    rcases hdiam with ⟨y, hy, hr, _⟩
    exact ⟨y, hy, hr⟩

/-- **Lemma 1.5.1(1) (`MODAL_SER`, Full Schema Seriality Correspondence, Section 1.5)**:
For any binary relation `R` on `W`, `R` is serial on `W` iff `D` (`□p → ◇p`) is valid in
`(W, R)` for all formulas `p`. -/
theorem MODAL_SER {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) :
    IsSerialOn R W ↔ ∀ p : Form, holdsIn W R (.imp (.box p) (Form.diam p)) := by
  constructor
  · rintro ⟨_, hser⟩ p V w hw hbox
    rw [holds_diam]
    obtain ⟨y, hy, hr⟩ := hser w hw
    exact ⟨y, hy, hr, hbox y hy hr⟩
  · intro hall
    exact (isSerialOn_iff_holdsIn_DAx hbin "a").mpr (hall (.atom "a"))

/-- **Lemma 1.5.1(2) (Single-atom Reflexivity Correspondence, Section 1.5)**:
For any binary relation `R` on `W`, `R` is reflexive on `W` iff `□a → a` is valid in `(W, R)`. -/
theorem isReflOn_iff_holdsIn_TAx {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) (a : String) :
    IsReflOn R W ↔ holdsIn W R (.imp (.box (.atom a)) (.atom a)) := by
  constructor
  · rintro ⟨_, hrefl⟩ V w hw hbox
    exact hbox w hw (hrefl w hw)
  · intro hT
    refine ⟨hbin, fun x hx => ?_⟩
    exact hT (fun _ y => R x y) x hx (fun _ _ hr => hr)

/-- **Lemma 1.5.1(2) (`MODAL_REFL`, Full Schema Reflexivity Correspondence, Listing 4.13)**:
For any binary relation `R` on `W`, `R` is reflexive on `W` iff `T` (`□p → p`) is valid in
`(W, R)` for all formulas `p`. -/
theorem MODAL_REFL {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) :
    IsReflOn R W ↔ ∀ p : Form, holdsIn W R (.imp (.box p) p) := by
  constructor
  · rintro ⟨_, hrefl⟩ p V w hw hbox
    exact hbox w hw (hrefl w hw)
  · intro hall
    exact (isReflOn_iff_holdsIn_TAx hbin "a").mpr (hall (.atom "a"))

/-- **Lemma 1.5.1(3) (Single-atom Transitivity Correspondence, Section 1.5)**:
For any binary relation `R` on `W`, `R` is transitive on `W` iff `□a → □□a` is valid in
`(W, R)`. -/
theorem isTransOn_iff_holdsIn_K4Ax {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) (a : String) :
    IsTransOn R W ↔ holdsIn W R (.imp (.box (.atom a)) (.box (.box (.atom a)))) := by
  constructor
  · rintro ⟨_, htrans⟩ V w hw hbox y hy hwy z hz hyz
    exact hbox z hz (htrans w hw y hy z hz hwy hyz)
  · intro h4
    refine ⟨hbin, fun x hx y hy z hz hxy hyz => ?_⟩
    exact h4 (fun _ u => R x u) x hx (fun _ _ hr => hr) y hy hxy z hz hyz

/-- **Lemma 1.5.1(3) (`MODAL_TRANS`, Full Schema Transitivity Correspondence, Listing 4.13)**:
For any binary relation `R` on `W`, `R` is transitive on `W` iff `4` (`□p → □□p`) is valid in
`(W, R)` for all formulas `p`. -/
theorem MODAL_TRANS {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) :
    IsTransOn R W ↔ ∀ p : Form, holdsIn W R (.imp (.box p) (.box (.box p))) := by
  constructor
  · rintro ⟨_, htrans⟩ p V w hw hbox y hy hwy z hz hyz
    exact hbox z hz (htrans w hw y hy z hz hwy hyz)
  · intro hall
    exact (isTransOn_iff_holdsIn_K4Ax hbin "a").mpr (hall (.atom "a"))

/-- **Lemma 1.5.1(4) (Single-atom Symmetry Correspondence, Section 1.5)**:
For any binary relation `R` on `W`, `R` is symmetric on `W` iff `a → □◇a` is valid in
`(W, R)`. -/
theorem isSymmOn_iff_holdsIn_BSchema {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) (a : String) :
    IsSymmOn R W ↔ holdsIn W R (.imp (.atom a) (.box (Form.diam (.atom a)))) := by
  constructor
  · rintro ⟨_, hsymm⟩ V w hw hpw y hy hwy
    rw [holds_diam]
    exact ⟨w, hw, hsymm w hw y hy hwy, hpw⟩
  · intro hB
    refine ⟨hbin, fun x hx y hy hxy => ?_⟩
    have hdiam := hB (fun _ u => u = x) x hx rfl y hy hxy
    rw [holds_diam] at hdiam
    rcases hdiam with ⟨z, _, hyz, rfl⟩
    exact hyz

/-- **Lemma 1.5.1(4) (`MODAL_SYM`, Full Schema Symmetry Correspondence, Section 1.5)**:
For any binary relation `R` on `W`, `R` is symmetric on `W` iff `B` (`p → □◇p`) is valid in
`(W, R)` for all formulas `p`. -/
theorem MODAL_SYM {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) :
    IsSymmOn R W ↔ ∀ p : Form, holdsIn W R (.imp p (.box (Form.diam p))) := by
  constructor
  · rintro ⟨_, hsymm⟩ p V w hw hpw y hy hwy
    rw [holds_diam]
    exact ⟨w, hw, hsymm w hw y hy hwy, hpw⟩
  · intro hall
    exact (isSymmOn_iff_holdsIn_BSchema hbin "a").mpr (hall (.atom "a"))

/-- **Lemma 1.5.1(5) (Single-atom Euclideanity Correspondence, Section 1.5)**:
For any binary relation `R` on `W`, `R` is Euclidean on `W` iff `◇a → □◇a` is valid in
`(W, R)`. -/
theorem isEuclOn_iff_holdsIn_FiveAx {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) (a : String) :
    IsEuclOn R W ↔ holdsIn W R (.imp (Form.diam (.atom a)) (.box (Form.diam (.atom a)))) := by
  constructor
  · rintro ⟨_, heucl⟩ V w hw hdiam y hy hwy
    rw [holds_diam] at hdiam ⊢
    rcases hdiam with ⟨z, hz, hwz, hpz⟩
    exact ⟨z, hz, heucl w hw y hy z hz hwy hwz, hpz⟩
  · intro h5
    refine ⟨hbin, fun x hx y hy z hz hxy hxz => ?_⟩
    have hdiam_x : holds W R (fun _ u => u = z) (Form.diam (.atom a)) x := by
      rw [holds_diam]
      exact ⟨z, hz, hxz, rfl⟩
    have hdiam_y := h5 (fun _ u => u = z) x hx hdiam_x y hy hxy
    rw [holds_diam] at hdiam_y
    rcases hdiam_y with ⟨u, _, hyu, rfl⟩
    exact hyu

/-- **Lemma 1.5.1(5) (`MODAL_EUCL`, Full Schema Euclideanity Correspondence, Section 1.5)**:
For any binary relation `R` on `W`, `R` is Euclidean on `W` iff `5` (`◇p → □◇p`) is valid in
`(W, R)` for all formulas `p`. -/
theorem MODAL_EUCL {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) :
    IsEuclOn R W ↔ ∀ p : Form, holdsIn W R (.imp (Form.diam p) (.box (Form.diam p))) := by
  constructor
  · rintro ⟨_, heucl⟩ p V w hw hdiam y hy hwy
    rw [holds_diam] at hdiam ⊢
    rcases hdiam with ⟨z, hz, hwz, hpz⟩
    exact ⟨z, hz, heucl w hw y hy z hz hwy hwz, hpz⟩
  · intro hall
    exact (isEuclOn_iff_holdsIn_FiveAx hbin "a").mpr (hall (.atom "a"))

/-- **Lemma 1.5.1(6) (Single-atom Gödel-Löb Correspondence, Section 1.5)**:
For any binary relation `R` on `W`, `R` is transitive and has no infinite `R`-chains on `W`
iff `□(□a → a) → □a` is valid in `(W, R)`. -/
theorem trans_noInfiniteChain_iff_holdsIn_GLAx {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) (a : String) :
    IsTransOn R W ∧ HasNoInfiniteChainOn R W ↔
      holdsIn W R (.imp (.box (.imp (.box (.atom a)) (.atom a))) (.box (.atom a))) := by
  constructor
  · rintro ⟨⟨_, htrans⟩, hno⟩ V w hw hlob
    have hwf := (isConverseWellFoundedOn_iff_hasNoInfiniteChainOn R W).mpr hno
    by_contra hnot
    simp only [holds_box, not_forall] at hnot
    rcases hnot with ⟨y₀, hy₀, hwy₀, hny₀⟩
    let X : Set α := {u ∈ W | R w u ∧ ¬ holds W R V (.atom a) u}
    have hXW : X ⊆ W := fun u hu => hu.1
    have hXne : X.Nonempty := ⟨y₀, hy₀, hwy₀, hny₀⟩
    obtain ⟨z, ⟨hzW, hwz, hnz⟩, hmax⟩ := hwf X hXW hXne
    have hbox_z : holds W R V (.box (.atom a)) z := by
      intro u huW hzu
      by_contra hnu
      exact hmax u ⟨huW, htrans w hw z hzW u huW hwz hzu, hnu⟩ hzu
    exact hnz (hlob z hzW hwz hbox_z)
  · intro hGL
    refine ⟨⟨hbin, ?_⟩, ?_⟩
    · intro x hx y hy z hz hxy hyz
      by_contra hxz
      let V : String → α → Prop := fun _ u => u ≠ y ∧ u ≠ z
      have hprem : holds W R V (.box (.imp (.box (.atom a)) (.atom a))) x := by
        intro u _ hxu hbox_u
        refine ⟨?_, ?_⟩
        · rintro rfl
          exact (hbox_u z hz hyz).2 rfl
        · rintro rfl
          exact hxz hxu
      exact (hGL V x hx hprem y hy hxy).1 rfl
    · rintro ⟨f, hf⟩
      let V : String → α → Prop := fun _ u => u ∉ Set.range f
      have hprem : holds W R V (.box (.imp (.box (.atom a)) (.atom a))) (f 0) := by
        intro u _ _ hbox_u hu_mem
        rcases hu_mem with ⟨n, rfl⟩
        exact hbox_u (f (n + 1)) (hf (n + 1)).1 (hf n).2 ⟨n + 1, rfl⟩
      exact hGL V (f 0) (hf 0).1 hprem (f 1) (hf 1).1 (hf 0).2 ⟨1, rfl⟩

/-- **Lemma 1.5.1(6) (`MODAL_TRANSNT`, Full Schema Gödel-Löb Correspondence, Listing 4.13)**:
For any binary relation `R` on `W`, `R` is transitive and has no infinite `R`-chains on `W` iff
the Löb schema `□(□p → p) → □p` is valid in `(W, R)` for all formulas `p`. -/
theorem MODAL_TRANSNT {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) :
    IsTransOn R W ∧ HasNoInfiniteChainOn R W ↔
      ∀ p : Form, holdsIn W R (.imp (.box (.imp (.box p) p)) (.box p)) := by
  constructor
  · rintro ⟨⟨_, htrans⟩, hno⟩ p V w hw hlob
    have hwf := (isConverseWellFoundedOn_iff_hasNoInfiniteChainOn R W).mpr hno
    by_contra hnot
    simp only [holds_box, not_forall] at hnot
    rcases hnot with ⟨y₀, hy₀, hwy₀, hny₀⟩
    let X : Set α := {u ∈ W | R w u ∧ ¬ holds W R V p u}
    have hXW : X ⊆ W := fun u hu => hu.1
    have hXne : X.Nonempty := ⟨y₀, hy₀, hwy₀, hny₀⟩
    obtain ⟨z, ⟨hzW, hwz, hnz⟩, hmax⟩ := hwf X hXW hXne
    have hbox_z : holds W R V (.box p) z := by
      intro u huW hzu
      by_contra hnu
      exact hmax u ⟨huW, htrans w hw z hzW u huW hwz hzu, hnu⟩ hzu
    exact hnz (hlob z hzW hwz hbox_z)
  · intro hall
    exact (trans_noInfiniteChain_iff_holdsIn_GLAx hbin "a").mpr (hall (.atom "a"))

/-! ### Canonical `PaperLib` Correspondence Bridges -/

/-- Exact bridge between HOLMS seriality correspondence (`MODAL_SER`) and `PaperLib`'s
`SetRel.isSerial_iff_forall_validOnFrame_axiomD` on `{x : α // x ∈ W}`. -/
theorem holdsIn_DAx_iff_paperLib_axiomD {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) :
    (∀ p : Form, holdsIn W R (.imp (.box p) (Form.diam p))) ↔
      ∀ φ : ModalFormula String, (φ.box.imp φ.dia).ValidOnFrame (subSetRel W R) :=
  (MODAL_SER hbin).symm.trans
    ((isSerialOn_iff_subSetRel hbin).trans
      (SetRel.isSerial_iff_forall_validOnFrame_axiomD String))

/-- Exact bridge between HOLMS reflexivity correspondence (`MODAL_REFL`) and `PaperLib`'s
`SetRel.isRefl_iff_forall_validOnFrame_axiomT` on `{x : α // x ∈ W}`. -/
theorem holdsIn_TAx_iff_paperLib_axiomT {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) :
    (∀ p : Form, holdsIn W R (.imp (.box p) p)) ↔
      ∀ φ : ModalFormula String, (φ.box.imp φ).ValidOnFrame (subSetRel W R) :=
  (MODAL_REFL hbin).symm.trans
    ((isReflOn_iff_subSetRel hbin).trans
      (SetRel.isRefl_iff_forall_validOnFrame_axiomT "a"))

/-- Exact bridge between HOLMS transitivity correspondence (`MODAL_TRANS`) and `PaperLib`'s
`SetRel.isTrans_iff_forall_validOnFrame_axiomFour` on `{x : α // x ∈ W}`. -/
theorem holdsIn_K4Ax_iff_paperLib_axiomFour {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) :
    (∀ p : Form, holdsIn W R (.imp (.box p) (.box (.box p)))) ↔
      ∀ φ : ModalFormula String, (φ.box.imp φ.box.box).ValidOnFrame (subSetRel W R) :=
  (MODAL_TRANS hbin).symm.trans
    ((isTransOn_iff_subSetRel hbin).trans
      (SetRel.isTrans_iff_forall_validOnFrame_axiomFour "a"))

/-- Exact bridge between HOLMS symmetry correspondence (`MODAL_SYM`) and `PaperLib`'s
`SetRel.isSymm_iff_forall_validOnFrame_axiomB` on `{x : α // x ∈ W}`. -/
theorem holdsIn_BSchema_iff_paperLib_axiomB {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) :
    (∀ p : Form, holdsIn W R (.imp p (.box (Form.diam p)))) ↔
      ∀ φ : ModalFormula String, (φ.imp φ.dia.box).ValidOnFrame (subSetRel W R) :=
  (MODAL_SYM hbin).symm.trans
    ((isSymmOn_iff_subSetRel hbin).trans
      (SetRel.isSymm_iff_forall_validOnFrame_axiomB "a"))

/-- Exact bridge between HOLMS Euclideanity correspondence (`MODAL_EUCL`) and `PaperLib`'s
`SetRel.isEuclidean_iff_forall_validOnFrame_axiomFive` on `{x : α // x ∈ W}`. -/
theorem holdsIn_FiveAx_iff_paperLib_axiomFive {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) :
    (∀ p : Form, holdsIn W R (.imp (Form.diam p) (.box (Form.diam p)))) ↔
      ∀ φ : ModalFormula String, (φ.dia.imp φ.dia.box).ValidOnFrame (subSetRel W R) :=
  (MODAL_EUCL hbin).symm.trans
    ((isEuclOn_iff_subSetRel hbin).trans
      (SetRel.isEuclidean_iff_forall_validOnFrame_axiomFive "a"))

/-- Exact bridge between HOLMS Löb validity (`holdsIn W R`) and `PaperLib`'s
`UnimodalFormula.FrameValid` on `UnimodalFormula.loebFormula a`. -/
theorem holdsIn_GLAx_iff_paperLib_loeb {α : Type u} {W : Set α} {R : α → α → Prop}
    (a : String) :
    holdsIn W R (.imp (.box (.imp (.box (.atom a)) (.atom a))) (.box (.atom a))) ↔
      UnimodalFormula.FrameValid
        (fun x y : {x : α // x ∈ W} => R x.1 y.1) (UnimodalFormula.loebFormula a) := by
  have hform : Form.ofFormBox (UnimodalFormula.loebFormula a) =
      .imp (.box (.imp (.box (.atom a)) (.atom a))) (.box (.atom a)) := rfl
  simp only [holdsIn_iff, UnimodalFormula.frameValid_iff]
  constructor
  · intro h V w
    have h' := h (fun c u => ∃ hu : u ∈ W, ⟨u, hu⟩ ∈ V c) w.1 w.2
    rw [← hform] at h'
    have hs := (holds_ofFormBox_iff W R (fun c u => ∃ hu : u ∈ W, ⟨u, hu⟩ ∈ V c)
      (UnimodalFormula.loebFormula a) w).mp h'
    have heq : subVal W (fun c u => ∃ hu : u ∈ W, ⟨u, hu⟩ ∈ V c) = V := by
      funext c; ext x; simp only [mem_subVal_iff]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.2, hx⟩⟩
    exact heq ▸ hs
  · intro h V w hw
    rw [← hform]
    exact (holds_ofFormBox_iff W R V (UnimodalFormula.loebFormula a) ⟨w, hw⟩).mpr
      (h (subVal W V) ⟨w, hw⟩)

/-- **Gödel-Löb Frame Correspondence via `WellFounded` (`TRANSNT_EQ_LOB`)**:
For any binary relation `R` on `W`, `R` is transitive on `W` and its converse is well-founded
(`WellFounded (fun y x => R x y)`) iff the Löb schema `□(□p → p) → □p` is valid in `(W, R)` for
all formulas `p`. -/
theorem TRANSNT_EQ_LOB {α : Type u} {W : Set α} {R : α → α → Prop}
    (hbin : IsBinaryRelOn R W) :
    (IsTransOn R W ∧ WellFounded (fun y x : α => R x y)) ↔
      ∀ p : Form, holdsIn W R (.imp (.box (.imp (.box p) p)) (.box p)) := by
  rw [← hasNoInfiniteChainOn_iff_wellFounded_flip hbin, MODAL_TRANSNT hbin]

/-- Every finite irreflexive transitive frame (`ITF`) is transitive and converse well-founded
(`TRANSNT`) (`ITF_NT`). -/
theorem ITF_NT {α : Type u} {f : Set α × (α → α → Prop)} (hf : f ∈ ITF) :
    f ∈ TRANSNT := by
  have hmem : f ∈ {g : Set α × (α → α → Prop) | g ∈ TRANSNT ∧ g.1.Finite} := by
    rwa [FINITE_EQ_ITF_TRANSNT]
  exact hmem.1

/-! ## Section 1.5 & Listings 4.12–4.13: Lemmas 1.5.2–1.5.3 (`CHAR_CAR`, `APPR_CAR`, Table 1.3) -/

/-- **Lemma 1.5.2 (`CHAR_CAR`, Section 1.5, Listing 4.12)**:
A frame `f` lies in the characteristic class `CHAR S` iff `f ∈ FRAME` and every theorem
`Proves S p` is valid in `f`. -/
theorem CHAR_CAR {α : Type u} (S : Form → Prop) (f : Set α × (α → α → Prop)) :
    (f ∈ FRAME ∧ ∀ p : Form, Proves S p → holdsIn f.1 f.2 p) ↔ f ∈ CHAR S := by
  rw [mem_CHAR_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hP p hp
    exact hP p (.sysAxiom hp)
  · intro hS p hp
    exact hp.holdsIn_of_hyps hS (by simp)

/-- Uniqueness characterization of `CHAR S` (Lemma 1.5.2): any class `L` containing exactly the
frames validating all theorems of `S` equals `CHAR S`. -/
theorem CHAR_CAR_unique {α : Type u} {S : Form → Prop} {L : Set (Set α × (α → α → Prop))}
    (hL : ∀ f, f ∈ L ↔ f ∈ FRAME ∧ ∀ p : Form, Proves S p → holdsIn f.1 f.2 p) :
    L = CHAR S := by
  ext f
  rw [hL f, CHAR_CAR S f]

/-- **Characterization of Appropriate Frames (`APPR_CAR`)**:
A frame `f` lies in the appropriate class `APPR S` iff `f ∈ FiniteFrame` and every theorem
`Proves S p` is valid in `f`. -/
theorem APPR_CAR {α : Type u} (S : Form → Prop) (f : Set α × (α → α → Prop)) :
    (f ∈ FiniteFrame ∧ ∀ p : Form, Proves S p → holdsIn f.1 f.2 p) ↔ f ∈ APPR S :=
  (mem_APPR_iff S f).symm

/-- Uniqueness characterization of `APPR S`: any class `L` containing exactly the finite frames
validating all theorems of `S` equals `APPR S`. -/
theorem APPR_CAR_unique {α : Type u} {S : Form → Prop} {L : Set (Set α × (α → α → Prop))}
    (hL : ∀ f, f ∈ L ↔ f ∈ FiniteFrame ∧ ∀ p : Form, Proves S p → holdsIn f.1 f.2 p) :
    L = APPR S := by
  ext f
  rw [hL f, APPR_CAR S f]

/-- **Lemma 1.5.3 (`APPR_CAR` / `APPR_EQ_CHAR_FINITE`, Section 1.5, Listing 4.12)**:
The appropriate finite frame class `APPR S` equals `FiniteFrame ∩ CHAR S` (equivalently
`{f | f ∈ CHAR S ∧ f.1.Finite}`). -/
theorem APPR_EQ_CHAR_FINITE {α : Type u} (S : Form → Prop) :
    (APPR S : Set (Set α × (α → α → Prop))) = {f | f ∈ FiniteFrame ∧ f ∈ CHAR S} := by
  ext f
  simp only [mem_APPR_iff, Set.mem_ofPred_eq, ← CHAR_CAR S f, mem_FiniteFrame_iff]
  tauto

/-- Pointwise characterization of `APPR S` via axioms of `S` (Lemma 1.5.3). -/
theorem mem_APPR_iff_axioms {α : Type u} (S : Form → Prop) (f : Set α × (α → α → Prop)) :
    f ∈ APPR S ↔ f ∈ FiniteFrame ∧ ∀ p : Form, S p → holdsIn f.1 f.2 p := by
  have h : f ∈ (APPR S : Set (Set α × (α → α → Prop))) ↔ f ∈ {g | g ∈ FiniteFrame ∧ g ∈ CHAR S} :=
    by rw [APPR_EQ_CHAR_FINITE S]
  simp only [Set.mem_ofPred_eq, mem_CHAR_iff, mem_FiniteFrame_iff] at h
  simp only [mem_FiniteFrame_iff]
  tauto

/-- `FRAME` is the characteristic class of frames for minimal normal modal logic `K`
(`FRAME_CHAR_K`, Section 1.5, Table 1.3, Listing 4.13). -/
theorem FRAME_CHAR_K {α : Type u} :
    (FRAME : Set (Set α × (α → α → Prop))) = CHAR KAx := by
  ext f
  simp

/-- `SER` is the characteristic class of frames for deontic logic `D`
(`SER_CHAR_D`, Section 1.5, Table 1.3). -/
theorem SER_CHAR_D {α : Type u} :
    (SER : Set (Set α × (α → α → Prop))) = CHAR DAx := by
  ext f
  simp only [mem_SER_iff, mem_CHAR_iff, DAx_iff]
  refine and_congr_right fun hf => (MODAL_SER hf.2).trans ?_
  constructor
  · rintro h p ⟨q, rfl⟩
    exact h q
  · intro h q
    exact h _ ⟨q, rfl⟩

/-- `REFL` is the characteristic class of frames for logic `T`
(`REFL_CHAR_T`, Section 1.5, Table 1.3, Listing 4.13). -/
theorem REFL_CHAR_T {α : Type u} :
    (REFL : Set (Set α × (α → α → Prop))) = CHAR TAx := by
  ext f
  simp only [mem_REFL_iff, mem_CHAR_iff, TAx_iff]
  refine and_congr_right fun hf => (MODAL_REFL hf.2).trans ?_
  constructor
  · rintro h p ⟨q, rfl⟩
    exact h q
  · intro h q
    exact h _ ⟨q, rfl⟩

/-- `TRANS` is the characteristic class of frames for logic `K4`
(`TRANS_CHAR_K4`, Section 1.5, Table 1.3, Listing 4.13). -/
theorem TRANS_CHAR_K4 {α : Type u} :
    (TRANS : Set (Set α × (α → α → Prop))) = CHAR K4Ax := by
  ext f
  simp only [mem_TRANS_iff, mem_CHAR_iff, K4Ax_iff]
  refine and_congr_right fun hf => (MODAL_TRANS hf.2).trans ?_
  constructor
  · rintro h p ⟨q, rfl⟩
    exact h q
  · intro h q
    exact h _ ⟨q, rfl⟩

/-- `S4Frame` (`REFL ∩ TRANS`) is the characteristic class of frames for logic `S4`
(`S4Frame_CHAR_S4`, Section 1.5, Table 1.3). -/
theorem S4Frame_CHAR_S4 {α : Type u} :
    (S4Frame : Set (Set α × (α → α → Prop))) = CHAR S4Ax := by
  ext f
  simp only [mem_S4Frame_iff, mem_CHAR_iff, S4Ax_iff, TAx_iff, K4Ax_iff]
  refine and_congr_right fun hf => (and_congr (MODAL_REFL hf.2) (MODAL_TRANS hf.2)).trans ?_
  constructor
  · rintro ⟨hT, h4⟩ p (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact hT q
    · exact h4 q
  · intro h
    exact ⟨fun p => h _ (Or.inl ⟨p, rfl⟩), fun p => h _ (Or.inr ⟨p, rfl⟩)⟩

/-- `BFrame` (`REFL ∩ SYM`) is the characteristic class of frames for logic `B`
(`BFrame_CHAR_B`, Section 1.5, Table 1.3). -/
theorem BFrame_CHAR_B {α : Type u} :
    (BFrame : Set (Set α × (α → α → Prop))) = CHAR BAx := by
  ext f
  simp only [mem_BFrame_iff, mem_CHAR_iff, BAx_iff, TAx_iff, BSchema_iff]
  refine and_congr_right fun hf => (and_congr (MODAL_REFL hf.2) (MODAL_SYM hf.2)).trans ?_
  constructor
  · rintro ⟨hT, hB⟩ p (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact hT q
    · exact hB q
  · intro h
    exact ⟨fun p => h _ (Or.inl ⟨p, rfl⟩), fun p => h _ (Or.inr ⟨p, rfl⟩)⟩

/-- `S5Frame` (`REFL ∩ EUCL`) is the characteristic class of frames for logic `S5`
(`S5Frame_CHAR_S5`, Section 1.5, Table 1.3). -/
theorem S5Frame_CHAR_S5 {α : Type u} :
    (S5Frame : Set (Set α × (α → α → Prop))) = CHAR S5Ax := by
  ext f
  simp only [mem_S5Frame_iff, mem_CHAR_iff, S5Ax_iff, TAx_iff, FiveAx_iff]
  refine and_congr_right fun hf => (and_congr (MODAL_REFL hf.2) (MODAL_EUCL hf.2)).trans ?_
  constructor
  · rintro ⟨hT, h5⟩ p (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact hT q
    · exact h5 q
  · intro h
    exact ⟨fun p => h _ (Or.inl ⟨p, rfl⟩), fun p => h _ (Or.inr ⟨p, rfl⟩)⟩

/-- `TRANSNT` is the characteristic class of frames for Gödel-Löb logic `GL`
(`TRANSNT_CHAR_GL`, Section 1.5, Table 1.3, Listing 4.13). -/
theorem TRANSNT_CHAR_GL {α : Type u} :
    (TRANSNT : Set (Set α × (α → α → Prop))) = CHAR GLAx := by
  ext f
  simp only [mem_TRANSNT_iff, mem_CHAR_iff, GLAx_iff]
  refine and_congr_right fun hf => (MODAL_TRANSNT hf.2).trans ?_
  constructor
  · rintro h p ⟨q, rfl⟩
    exact h q
  · intro h q
    exact h _ ⟨q, rfl⟩

/-- `FiniteFrame` is the appropriate class of finite frames for logic `K`
(`FINITE_FRAME_APPR_K`, Section 1.5, Table 1.3, Listing 4.13). -/
theorem FINITE_FRAME_APPR_K {α : Type u} :
    (FiniteFrame : Set (Set α × (α → α → Prop))) = APPR KAx := by
  rw [APPR_EQ_CHAR_FINITE, ← FRAME_CHAR_K]
  ext f
  simp only [mem_FiniteFrame_iff, Set.mem_ofPred_eq]
  tauto

/-- `SERF` is the appropriate class of finite frames for deontic logic `D`
(`SERF_APPR_D`, Section 1.5, Table 1.3). -/
theorem SERF_APPR_D {α : Type u} :
    (SERF : Set (Set α × (α → α → Prop))) = APPR DAx := by
  rw [APPR_EQ_CHAR_FINITE, ← SER_CHAR_D]
  ext f
  simp only [mem_SERF_iff, mem_FiniteFrame_iff, mem_SER_iff, Set.mem_ofPred_eq]
  tauto

/-- `RF` is the appropriate class of finite frames for logic `T`
(`RF_APPR_T`, Section 1.5, Table 1.3, Listing 4.13). -/
theorem RF_APPR_T {α : Type u} :
    (RF : Set (Set α × (α → α → Prop))) = APPR TAx := by
  rw [APPR_EQ_CHAR_FINITE, ← REFL_CHAR_T]
  ext f
  simp only [mem_RF_iff, mem_FiniteFrame_iff, mem_REFL_iff, Set.mem_ofPred_eq]
  tauto

/-- `TF` is the appropriate class of finite frames for logic `K4`
(`TF_APPR_K4`, Section 1.5, Table 1.3, Listing 4.13). -/
theorem TF_APPR_K4 {α : Type u} :
    (TF : Set (Set α × (α → α → Prop))) = APPR K4Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← TRANS_CHAR_K4]
  ext f
  simp only [mem_TF_iff, mem_FiniteFrame_iff, mem_TRANS_iff, Set.mem_ofPred_eq]
  tauto

/-- `S4F` is the appropriate class of finite frames for logic `S4`
(`S4F_APPR_S4`, Section 1.5, Table 1.3). -/
theorem S4F_APPR_S4 {α : Type u} :
    (S4F : Set (Set α × (α → α → Prop))) = APPR S4Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← S4Frame_CHAR_S4]
  ext f
  simp only [mem_S4F_iff, mem_FiniteFrame_iff, mem_S4Frame_iff, Set.mem_ofPred_eq]
  tauto

/-- `BF` is the appropriate class of finite frames for logic `B`
(`BF_APPR_B`, Section 1.5, Table 1.3). -/
theorem BF_APPR_B {α : Type u} :
    (BF : Set (Set α × (α → α → Prop))) = APPR BAx := by
  rw [APPR_EQ_CHAR_FINITE, ← BFrame_CHAR_B]
  ext f
  simp only [mem_BF_iff, mem_FiniteFrame_iff, mem_BFrame_iff, Set.mem_ofPred_eq]
  tauto

/-- `S5F` is the appropriate class of finite frames for logic `S5`
(`S5F_APPR_S5`, Section 1.5, Table 1.3). -/
theorem S5F_APPR_S5 {α : Type u} :
    (S5F : Set (Set α × (α → α → Prop))) = APPR S5Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← S5Frame_CHAR_S5]
  ext f
  simp only [mem_S5F_iff, mem_FiniteFrame_iff, mem_S5Frame_iff, Set.mem_ofPred_eq]
  tauto

/-- `ITF` is the appropriate class of finite frames for Gödel-Löb logic `GL`
(`ITF_APPR_GL`, Section 1.5, Table 1.3, Listing 4.13). -/
theorem ITF_APPR_GL {α : Type u} :
    (ITF : Set (Set α × (α → α → Prop))) = APPR GLAx := by
  rw [APPR_EQ_CHAR_FINITE, ← TRANSNT_CHAR_GL, ← FINITE_EQ_ITF_TRANSNT]
  ext f
  simp only [Set.mem_ofPred_eq, mem_FiniteFrame_iff, mem_TRANSNT_iff]
  tauto

/-! ### Modal Cube Characteristic and Appropriate Frame Classes -/

/-- Helper lemma: the characteristic class of a union of axiom sets is the intersection of their
characteristic classes. -/
private theorem CHAR_or {α : Type u} (S₁ S₂ : Form → Prop) :
    (CHAR (fun q => S₁ q ∨ S₂ q) : Set (Set α × (α → α → Prop))) =
      {f | f ∈ CHAR S₁ ∧ f ∈ CHAR S₂} := by
  ext f
  simp only [mem_CHAR_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨⟨hf, fun p hp => h p (Or.inl hp)⟩, ⟨hf, fun p hp => h p (Or.inr hp)⟩⟩
  · rintro ⟨⟨hf, h₁⟩, ⟨_, h₂⟩⟩
    refine ⟨hf, fun p hp => ?_⟩
    rcases hp with hp | hp
    · exact h₁ p hp
    · exact h₂ p hp

/-- `K5Frame` (`EUCL`) is the characteristic class of frames for `K5`. -/
theorem K5Frame_CHAR_K5 {α : Type u} :
    (K5Frame : Set (Set α × (α → α → Prop))) = CHAR K5Ax := by
  ext f
  simp only [mem_EUCL_iff, mem_CHAR_iff, FiveAx_iff]
  refine and_congr_right fun hf => (MODAL_EUCL hf.2).trans ?_
  constructor
  · rintro h p ⟨q, rfl⟩
    exact h q
  · intro h q
    exact h _ ⟨q, rfl⟩

/-- `KBFrame` (`SYM`) is the characteristic class of frames for `KB`. -/
theorem KBFrame_CHAR_KB {α : Type u} :
    (KBFrame : Set (Set α × (α → α → Prop))) = CHAR KBAx := by
  ext f
  simp only [mem_SYM_iff, mem_CHAR_iff, BSchema_iff]
  refine and_congr_right fun hf => (MODAL_SYM hf.2).trans ?_
  constructor
  · rintro h p ⟨q, rfl⟩
    exact h q
  · intro h q
    exact h _ ⟨q, rfl⟩

/-- `D4Frame` is the characteristic class of frames for `D4`. -/
theorem D4Frame_CHAR_D4 {α : Type u} :
    (D4Frame : Set (Set α × (α → α → Prop))) = CHAR D4Ax := by
  change (D4Frame : Set (Set α × (α → α → Prop))) = CHAR (fun q => DAx q ∨ K4Ax q)
  rw [CHAR_or, ← SER_CHAR_D, ← TRANS_CHAR_K4]
  ext f
  simp only [mem_D4Frame_iff, Set.mem_ofPred_eq, mem_SER_iff, mem_TRANS_iff]
  tauto

/-- `D5Frame` is the characteristic class of frames for `D5`. -/
theorem D5Frame_CHAR_D5 {α : Type u} :
    (D5Frame : Set (Set α × (α → α → Prop))) = CHAR D5Ax := by
  change (D5Frame : Set (Set α × (α → α → Prop))) = CHAR (fun q => DAx q ∨ FiveAx q)
  rw [CHAR_or, ← SER_CHAR_D, ← K5Frame_CHAR_K5]
  ext f
  simp only [mem_D5Frame_iff, Set.mem_ofPred_eq, mem_SER_iff, mem_EUCL_iff]
  tauto

/-- `K45Frame` is the characteristic class of frames for `K45`. -/
theorem K45Frame_CHAR_K45 {α : Type u} :
    (K45Frame : Set (Set α × (α → α → Prop))) = CHAR K45Ax := by
  change (K45Frame : Set (Set α × (α → α → Prop))) = CHAR (fun q => K4Ax q ∨ FiveAx q)
  rw [CHAR_or, ← TRANS_CHAR_K4, ← K5Frame_CHAR_K5]
  ext f
  simp only [mem_K45Frame_iff, Set.mem_ofPred_eq, mem_TRANS_iff, mem_EUCL_iff]
  tauto

/-- `D45Frame` is the characteristic class of frames for `D45`. -/
theorem D45Frame_CHAR_D45 {α : Type u} :
    (D45Frame : Set (Set α × (α → α → Prop))) = CHAR D45Ax := by
  change (D45Frame : Set (Set α × (α → α → Prop))) = CHAR (fun q => DAx q ∨ K45Ax q)
  rw [CHAR_or, ← SER_CHAR_D, ← K45Frame_CHAR_K45]
  ext f
  simp only [mem_D45Frame_iff, Set.mem_ofPred_eq, mem_SER_iff, mem_K45Frame_iff]
  tauto

/-- `DBFrame` is the characteristic class of frames for `DB`. -/
theorem DBFrame_CHAR_DB {α : Type u} :
    (DBFrame : Set (Set α × (α → α → Prop))) = CHAR DBAx := by
  change (DBFrame : Set (Set α × (α → α → Prop))) = CHAR (fun q => DAx q ∨ BSchema q)
  rw [CHAR_or, ← SER_CHAR_D, ← KBFrame_CHAR_KB]
  ext f
  simp only [mem_DBFrame_iff, Set.mem_ofPred_eq, mem_SER_iff, mem_SYM_iff]
  tauto

/-- `K4BFrame` is the characteristic class of frames for `K4B`. -/
theorem K4BFrame_CHAR_K4B {α : Type u} :
    (K4BFrame : Set (Set α × (α → α → Prop))) = CHAR K4BAx := by
  change (K4BFrame : Set (Set α × (α → α → Prop))) = CHAR (fun q => K4Ax q ∨ BSchema q)
  rw [CHAR_or, ← TRANS_CHAR_K4, ← KBFrame_CHAR_KB]
  ext f
  simp only [mem_K4BFrame_iff, Set.mem_ofPred_eq, mem_TRANS_iff, mem_SYM_iff]
  tauto

/-- Frame collapse: `K4BFrame` is the characteristic class of frames for `KB5`. -/
theorem K4BFrame_CHAR_KB5 {α : Type u} :
    (K4BFrame : Set (Set α × (α → α → Prop))) = CHAR KB5Ax := by
  change (K4BFrame : Set (Set α × (α → α → Prop))) = CHAR (fun q => BSchema q ∨ FiveAx q)
  rw [CHAR_or, ← KBFrame_CHAR_KB, ← K5Frame_CHAR_K5]
  ext f
  simp only [mem_K4BFrame_iff, Set.mem_ofPred_eq, mem_SYM_iff, mem_EUCL_iff]
  constructor
  · rintro ⟨hf, htrans, hsymm⟩
    exact ⟨⟨hf, hsymm⟩, ⟨hf, hsymm.isEuclOn_of_isTransOn htrans⟩⟩
  · rintro ⟨⟨hf, hsymm⟩, ⟨_, heucl⟩⟩
    exact ⟨hf, hsymm.isTransOn_iff_isEuclOn.mpr heucl, hsymm⟩

/-- Frame collapse: `K4BFrame` is the characteristic class of frames for `K4B5`. -/
theorem K4BFrame_CHAR_K4B5 {α : Type u} :
    (K4BFrame : Set (Set α × (α → α → Prop))) = CHAR K4B5Ax := by
  change (K4BFrame : Set (Set α × (α → α → Prop))) = CHAR (fun q => K4Ax q ∨ KB5Ax q)
  rw [CHAR_or, ← TRANS_CHAR_K4, ← K4BFrame_CHAR_KB5]
  ext f
  simp only [mem_K4BFrame_iff, Set.mem_ofPred_eq, mem_TRANS_iff]
  tauto

/-- Frame collapse: `S5Frame` is the characteristic class of frames for `M45`. -/
theorem S5Frame_CHAR_M45 {α : Type u} :
    (S5Frame : Set (Set α × (α → α → Prop))) = CHAR M45Ax := by
  change (S5Frame : Set (Set α × (α → α → Prop))) = CHAR (fun q => TAx q ∨ K45Ax q)
  rw [CHAR_or, ← REFL_CHAR_T, ← K45Frame_CHAR_K45]
  ext f
  simp only [mem_S5Frame_iff, Set.mem_ofPred_eq, mem_REFL_iff, mem_K45Frame_iff]
  constructor
  · rintro ⟨hf, hrefl, heucl⟩
    exact ⟨⟨hf, hrefl⟩, ⟨hf, hrefl.isTransOn_of_isEuclOn heucl, heucl⟩⟩
  · rintro ⟨⟨hf, hrefl⟩, ⟨_, _, heucl⟩⟩
    exact ⟨hf, hrefl, heucl⟩

/-- Frame collapse: `S5Frame` is the characteristic class of frames for `MB5`. -/
theorem S5Frame_CHAR_MB5 {α : Type u} :
    (S5Frame : Set (Set α × (α → α → Prop))) = CHAR MB5Ax := by
  change (S5Frame : Set (Set α × (α → α → Prop))) = CHAR (fun q => TAx q ∨ KB5Ax q)
  rw [CHAR_or, ← REFL_CHAR_T, ← K4BFrame_CHAR_KB5]
  ext f
  simp only [mem_S5Frame_iff, Set.mem_ofPred_eq, mem_REFL_iff, mem_K4BFrame_iff]
  constructor
  · rintro ⟨hf, hrefl, heucl⟩
    exact ⟨⟨hf, hrefl⟩,
      ⟨hf, hrefl.isTransOn_of_isEuclOn heucl, hrefl.isSymmOn_of_isEuclOn heucl⟩⟩
  · rintro ⟨⟨hf, hrefl⟩, ⟨_, htrans, hsymm⟩⟩
    exact ⟨hf, hrefl, hsymm.isEuclOn_of_isTransOn htrans⟩

/-- Frame collapse: `S5Frame` is the characteristic class of frames for `M4B5`. -/
theorem S5Frame_CHAR_M4B5 {α : Type u} :
    (S5Frame : Set (Set α × (α → α → Prop))) = CHAR M4B5Ax := by
  change (S5Frame : Set (Set α × (α → α → Prop))) = CHAR (fun q => TAx q ∨ K4B5Ax q)
  rw [CHAR_or, ← REFL_CHAR_T, ← K4BFrame_CHAR_K4B5]
  ext f
  simp only [mem_S5Frame_iff, Set.mem_ofPred_eq, mem_REFL_iff, mem_K4BFrame_iff]
  constructor
  · rintro ⟨hf, hrefl, heucl⟩
    exact ⟨⟨hf, hrefl⟩,
      ⟨hf, hrefl.isTransOn_of_isEuclOn heucl, hrefl.isSymmOn_of_isEuclOn heucl⟩⟩
  · rintro ⟨⟨hf, hrefl⟩, ⟨_, htrans, hsymm⟩⟩
    exact ⟨hf, hrefl, hsymm.isEuclOn_of_isTransOn htrans⟩

private theorem S5Frame_eq_ser_inter_K4BFrame {α : Type u} :
    (S5Frame : Set (Set α × (α → α → Prop))) = {f | f ∈ SER ∧ f ∈ K4BFrame} := by
  ext f
  simp only [mem_S5Frame_iff, Set.mem_ofPred_eq, mem_SER_iff, mem_K4BFrame_iff]
  constructor
  · rintro ⟨hf, hrefl, heucl⟩
    exact ⟨⟨hf, hrefl.isSerialOn⟩,
      ⟨hf, hrefl.isTransOn_of_isEuclOn heucl, hrefl.isSymmOn_of_isEuclOn heucl⟩⟩
  · rintro ⟨⟨hf, hser⟩, ⟨_, htrans, hsymm⟩⟩
    refine ⟨hf, ⟨hf.2, fun x hx => ?_⟩, hsymm.isEuclOn_of_isTransOn htrans⟩
    obtain ⟨y, hy, hxy⟩ := hser.2 x hx
    exact htrans.2 x hx y hy x hx hxy (hsymm.2 x hx y hy hxy)

/-- Frame collapse: `S5Frame` is the characteristic class of frames for `DB5`. -/
theorem S5Frame_CHAR_DB5 {α : Type u} :
    (S5Frame : Set (Set α × (α → α → Prop))) = CHAR DB5Ax := by
  change (S5Frame : Set (Set α × (α → α → Prop))) = CHAR (fun q => DAx q ∨ KB5Ax q)
  rw [CHAR_or, ← SER_CHAR_D, ← K4BFrame_CHAR_KB5]
  exact S5Frame_eq_ser_inter_K4BFrame

/-- Frame collapse: `S5Frame` is the characteristic class of frames for `D4B`. -/
theorem S5Frame_CHAR_D4B {α : Type u} :
    (S5Frame : Set (Set α × (α → α → Prop))) = CHAR D4BAx := by
  change (S5Frame : Set (Set α × (α → α → Prop))) = CHAR (fun q => DAx q ∨ K4BAx q)
  rw [CHAR_or, ← SER_CHAR_D, ← K4BFrame_CHAR_K4B]
  exact S5Frame_eq_ser_inter_K4BFrame

/-- Frame collapse: `S5Frame` is the characteristic class of frames for `D4B5`. -/
theorem S5Frame_CHAR_D4B5 {α : Type u} :
    (S5Frame : Set (Set α × (α → α → Prop))) = CHAR D4B5Ax := by
  change (S5Frame : Set (Set α × (α → α → Prop))) = CHAR (fun q => DAx q ∨ K4B5Ax q)
  rw [CHAR_or, ← SER_CHAR_D, ← K4BFrame_CHAR_K4B5]
  exact S5Frame_eq_ser_inter_K4BFrame

/-- `EF` is the appropriate class of finite frames for `K5`. -/
theorem EF_APPR_K5 {α : Type u} :
    (EF : Set (Set α × (α → α → Prop))) = APPR K5Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← K5Frame_CHAR_K5]
  ext f
  simp only [mem_EF_iff, mem_FiniteFrame_iff, mem_EUCL_iff, Set.mem_ofPred_eq]
  tauto

/-- `SYMF` is the appropriate class of finite frames for `KB`. -/
theorem SYMF_APPR_KB {α : Type u} :
    (SYMF : Set (Set α × (α → α → Prop))) = APPR KBAx := by
  rw [APPR_EQ_CHAR_FINITE, ← KBFrame_CHAR_KB]
  ext f
  simp only [mem_SYMF_iff, mem_FiniteFrame_iff, mem_SYM_iff, Set.mem_ofPred_eq]
  tauto

/-- `D4F` is the appropriate class of finite frames for `D4`. -/
theorem D4F_APPR_D4 {α : Type u} :
    (D4F : Set (Set α × (α → α → Prop))) = APPR D4Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← D4Frame_CHAR_D4]
  ext f
  simp only [mem_D4F_iff, mem_FiniteFrame_iff, mem_D4Frame_iff, Set.mem_ofPred_eq]
  tauto

/-- `D5F` is the appropriate class of finite frames for `D5`. -/
theorem D5F_APPR_D5 {α : Type u} :
    (D5F : Set (Set α × (α → α → Prop))) = APPR D5Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← D5Frame_CHAR_D5]
  ext f
  simp only [mem_D5F_iff, mem_FiniteFrame_iff, mem_D5Frame_iff, Set.mem_ofPred_eq]
  tauto

/-- `K45F` is the appropriate class of finite frames for `K45`. -/
theorem K45F_APPR_K45 {α : Type u} :
    (K45F : Set (Set α × (α → α → Prop))) = APPR K45Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← K45Frame_CHAR_K45]
  ext f
  simp only [mem_K45F_iff, mem_FiniteFrame_iff, mem_K45Frame_iff, Set.mem_ofPred_eq]
  tauto

/-- `D45F` is the appropriate class of finite frames for `D45`. -/
theorem D45F_APPR_D45 {α : Type u} :
    (D45F : Set (Set α × (α → α → Prop))) = APPR D45Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← D45Frame_CHAR_D45]
  ext f
  simp only [mem_D45F_iff, mem_FiniteFrame_iff, mem_D45Frame_iff, Set.mem_ofPred_eq]
  tauto

/-- `DBF` is the appropriate class of finite frames for `DB`. -/
theorem DBF_APPR_DB {α : Type u} :
    (DBF : Set (Set α × (α → α → Prop))) = APPR DBAx := by
  rw [APPR_EQ_CHAR_FINITE, ← DBFrame_CHAR_DB]
  ext f
  simp only [mem_DBF_iff, mem_FiniteFrame_iff, mem_DBFrame_iff, Set.mem_ofPred_eq]
  tauto

/-- `K4BF` is the appropriate class of finite frames for `K4B`. -/
theorem K4BF_APPR_K4B {α : Type u} :
    (K4BF : Set (Set α × (α → α → Prop))) = APPR K4BAx := by
  rw [APPR_EQ_CHAR_FINITE, ← K4BFrame_CHAR_K4B]
  ext f
  simp only [mem_K4BF_iff, mem_FiniteFrame_iff, mem_K4BFrame_iff, Set.mem_ofPred_eq]
  tauto

/-- Finite frame collapse: `K4BF` is the appropriate class of finite frames for `KB5`. -/
theorem K4BF_APPR_KB5 {α : Type u} :
    (K4BF : Set (Set α × (α → α → Prop))) = APPR KB5Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← K4BFrame_CHAR_KB5]
  ext f
  simp only [mem_K4BF_iff, mem_FiniteFrame_iff, mem_K4BFrame_iff, Set.mem_ofPred_eq]
  tauto

/-- Finite frame collapse: `K4BF` is the appropriate class of finite frames for `K4B5`. -/
theorem K4BF_APPR_K4B5 {α : Type u} :
    (K4BF : Set (Set α × (α → α → Prop))) = APPR K4B5Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← K4BFrame_CHAR_K4B5]
  ext f
  simp only [mem_K4BF_iff, mem_FiniteFrame_iff, mem_K4BFrame_iff, Set.mem_ofPred_eq]
  tauto

/-- Finite frame collapse: `S5F` is the appropriate class of finite frames for `M45`. -/
theorem S5F_APPR_M45 {α : Type u} :
    (S5F : Set (Set α × (α → α → Prop))) = APPR M45Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← S5Frame_CHAR_M45]
  ext f
  simp only [mem_S5F_iff, mem_FiniteFrame_iff, mem_S5Frame_iff, Set.mem_ofPred_eq]
  tauto

/-- Finite frame collapse: `S5F` is the appropriate class of finite frames for `MB5`. -/
theorem S5F_APPR_MB5 {α : Type u} :
    (S5F : Set (Set α × (α → α → Prop))) = APPR MB5Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← S5Frame_CHAR_MB5]
  ext f
  simp only [mem_S5F_iff, mem_FiniteFrame_iff, mem_S5Frame_iff, Set.mem_ofPred_eq]
  tauto

/-- Finite frame collapse: `S5F` is the appropriate class of finite frames for `M4B5`. -/
theorem S5F_APPR_M4B5 {α : Type u} :
    (S5F : Set (Set α × (α → α → Prop))) = APPR M4B5Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← S5Frame_CHAR_M4B5]
  ext f
  simp only [mem_S5F_iff, mem_FiniteFrame_iff, mem_S5Frame_iff, Set.mem_ofPred_eq]
  tauto

/-- Finite frame collapse: `S5F` is the appropriate class of finite frames for `DB5`. -/
theorem S5F_APPR_DB5 {α : Type u} :
    (S5F : Set (Set α × (α → α → Prop))) = APPR DB5Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← S5Frame_CHAR_DB5]
  ext f
  simp only [mem_S5F_iff, mem_FiniteFrame_iff, mem_S5Frame_iff, Set.mem_ofPred_eq]
  tauto

/-- Finite frame collapse: `S5F` is the appropriate class of finite frames for `D4B`. -/
theorem S5F_APPR_D4B {α : Type u} :
    (S5F : Set (Set α × (α → α → Prop))) = APPR D4BAx := by
  rw [APPR_EQ_CHAR_FINITE, ← S5Frame_CHAR_D4B]
  ext f
  simp only [mem_S5F_iff, mem_FiniteFrame_iff, mem_S5Frame_iff, Set.mem_ofPred_eq]
  tauto

/-- Finite frame collapse: `S5F` is the appropriate class of finite frames for `D4B5`. -/
theorem S5F_APPR_D4B5 {α : Type u} :
    (S5F : Set (Set α × (α → α → Prop))) = APPR D4B5Ax := by
  rw [APPR_EQ_CHAR_FINITE, ← S5Frame_CHAR_D4B5]
  ext f
  simp only [mem_S5F_iff, mem_FiniteFrame_iff, mem_S5Frame_iff, Set.mem_ofPred_eq]
  tauto

end Papers.arxiv_2506_10048

end
