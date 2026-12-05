module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Derived
   operators on skew orthomodular and strong skew orthomodular posets", arXiv:2502.01266 (v1),
   https://arxiv.org/abs/2502.01266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01266.PosetExamples
public import Papers.arxiv_2502_01266.SharpFlat

/-!
# Sharp Conjunction, Sharp Implication, and Adjointness in Orthoposets

This module formalizes under standard Lean axioms Section 5 of Ivan Chajda and Helmut Länger,
*Derived operators on skew orthomodular and strong skew orthomodular posets*
(`arXiv:2502.01266v1`, lines 563–638): the binary operators *sharp conjunction* (`sharpConj`,
$x \odot y := \mathrm{Max}\,L(y, U(x, y'))$) and *sharp implication* (`sharpImp`,
$x \to y := \mathrm{Min}\,U(x', L(x, y))$), the cone-inclusion conditions (`AdjointCond1`,
`AdjointCond2`) and their De Morgan equivalence, the adjointness theorem under the ascending chain
condition (`sharpConj_setStrongLe_iff_setStrongLe_sharpImp`, Theorem 5.1 / `\label{th2}`), the
verification of conditions (1) and (2) and adjointness in Boolean posets (`Corollary 5.2`), the
Modus Ponens derivation (`Remark 5.3`) together with a concrete non-singleton witness on the
12-element non-lattice Boolean poset `BooleanPoset12`, and joint intended-domain non-vacuity
certificates.

## Main declarations

- Sharp conjunction and sharp implication (`main.tex` lines 567–571):
  `sharpConj`, `sharpConj_def`, `mem_sharpConj_iff`, `sharpImp`, `sharpImp_def`,
  `mem_sharpImp_iff`, `image_compl_sharpConj`, `image_compl_sharpImp`.
- Adjointness conditions (1) and (2) (`main.tex` lines 572–576):
  `AdjointCond1`, `adjointCond1_def`, `adjointCond1_iff`,
  `AdjointCond2`, `adjointCond2_def`, `adjointCond2_iff`, `adjointCond1_iff_adjointCond2`.
- Theorem 5.1 (`\label{th2}`, lines 580–613):
  `sharpConj_setStrongLe_iff_lowerBounds_subset`, `setStrongLe_sharpImp_iff_upperBounds_subset`,
  `setStrongLe_sharpImp_of_sharpConj_setStrongLe`,
  `sharpConj_setStrongLe_of_setStrongLe_sharpImp`,
  `sharpConj_setStrongLe_iff_setStrongLe_sharpImp`.
- Corollary 5.2 (`main.tex` lines 615–629):
  `booleanPoset_adjointCond1`, `booleanPoset_adjointCond2`,
  `booleanPoset_adjointCond1_and_adjointCond2`, `booleanPoset_sharpConj_adjoint_sharpImp`.
- Remark 5.3 and `BooleanPoset12` intended-domain witness (`main.tex` lines 631–637):
  `sharpImp_modusPonens_of_le`, `sharpImp_singleton_modusPonens`,
  `booleanPoset12_sharpImp_not_singleton_modusPonens_counterexample`,
  `booleanPoset12_adjoint_witness`.

## Source correspondence

- Section 5 (`main.tex` lines 563–638):
  - Sharp conjunction and sharp implication definitions (lines 567–571):
    `sharpConj`, `sharpConj_def`, `mem_sharpConj_iff`, `sharpImp`, `sharpImp_def`,
    `mem_sharpImp_iff`, `image_compl_sharpConj`, `image_compl_sharpImp`.
  - Conditions (1) and (2) (lines 572–576): `AdjointCond1`, `adjointCond1_def`,
    `adjointCond1_iff`, `AdjointCond2`, `adjointCond2_def`, `adjointCond2_iff`,
    `adjointCond1_iff_adjointCond2`.
  - Theorem 5.1 (`\label{th2}`, lines 580–613):
    `sharpConj_setStrongLe_iff_lowerBounds_subset`, `setStrongLe_sharpImp_iff_upperBounds_subset`,
    `setStrongLe_sharpImp_of_sharpConj_setStrongLe`,
    `sharpConj_setStrongLe_of_setStrongLe_sharpImp`,
    `sharpConj_setStrongLe_iff_setStrongLe_sharpImp`.
  - Corollary 5.2 (lines 615–629): `booleanPoset_adjointCond1`, `booleanPoset_adjointCond2`,
    `booleanPoset_adjointCond1_and_adjointCond2`, `booleanPoset_sharpConj_adjoint_sharpImp`.
  - Remark 5.3 (lines 631–637): `sharpImp_modusPonens_of_le`, `sharpImp_singleton_modusPonens`,
    `booleanPoset12_sharpImp_not_singleton_modusPonens_counterexample`,
    `booleanPoset12_adjoint_witness`.

## Formalization notes

- **Corollary 5.2 (`main.tex` lines 615–617)**: Corollary 5.2 establishes conditions (1) and (2)
  for every Boolean poset and deduces that `sharpConj` and `sharpImp` form an adjoint pair under
  Section 5's standing ascending chain condition (`WellFoundedGT P`). We prove conditions (1) and
  (2) unconditionally for every Boolean poset (`booleanPoset_adjointCond1_and_adjointCond2`) and
  state the adjointness conclusion with explicit `[WellFoundedGT P]`
  (`booleanPoset_sharpConj_adjoint_sharpImp`).
- **Remark 5.3 (`main.tex` lines 631–637)**: Remark 5.3 writes $x \to y = x \to y \implies
  (x \to y) \odot x \le y$, treating the set-valued operator $x \to y$ as a single element of $P$.
  In general, Theorem 5.1 yields $z \odot x \le \{y\}$ for every element $z$ with
  $\{z\} \le x \to y$ (`sharpImp_modusPonens_of_le`), and in particular $w \odot x \le \{y\}$
  whenever $x \to y = \{w\}$ is a singleton (`sharpImp_singleton_modusPonens`). When $x \to y$ has
  multiple minimal elements, neither individual elements $w \in x \to y$ nor the subset $x \to y$
  need satisfy the literal inequality: on the 12-element non-lattice Boolean poset `BooleanPoset12`,
  `sharpImp .aCompl .c = {.dCompl, .bCompl}` has two minimal elements with neither
  `Order.SetStrongLe (sharpConj .dCompl .aCompl) {.c}` nor
  `Order.SetStrongLe (sharpConj .bCompl .aCompl) {.c}` holding
  (`booleanPoset12_sharpImp_not_singleton_modusPonens_counterexample`).
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2502_01266

/-! ### Sharp conjunction, sharp implication, and adjointness conditions -/

section AdjointOperators

variable {P : Type*} [PartialOrder P] [Compl P]

/-- *Sharp conjunction* `x ⊙ y := \mathrm{Max}\, L(y, U(x, yᶜ))`. -/
def sharpConj (x y : P) : Set P :=
  Order.maximalElements (lowerBounds ({y} ∪ upperBounds {x, yᶜ}))

/-- Definitional unfolding of `sharpConj`. -/
theorem sharpConj_def (x y : P) :
    sharpConj x y = Order.maximalElements (lowerBounds ({y} ∪ upperBounds {x, yᶜ})) :=
  rfl

/-- Elementwise characterization of `sharpConj`. -/
theorem mem_sharpConj_iff {x y m : P} :
    m ∈ sharpConj x y ↔
      m ∈ lowerBounds ({y} ∪ upperBounds {x, yᶜ}) ∧
        ∀ m' ∈ lowerBounds ({y} ∪ upperBounds {x, yᶜ}), m ≤ m' → m' = m :=
  Iff.rfl

/-- *Sharp implication* `x → y := \mathrm{Min}\, U(xᶜ, L(x, y))`. -/
def sharpImp (x y : P) : Set P :=
  Order.minimalElements (upperBounds ({xᶜ} ∪ lowerBounds {x, y}))

/-- Definitional unfolding of `sharpImp`. -/
theorem sharpImp_def (x y : P) :
    sharpImp x y = Order.minimalElements (upperBounds ({xᶜ} ∪ lowerBounds {x, y})) :=
  rfl

/-- Elementwise characterization of `sharpImp`. -/
theorem mem_sharpImp_iff {x y m : P} :
    m ∈ sharpImp x y ↔
      m ∈ upperBounds ({xᶜ} ∪ lowerBounds {x, y}) ∧
        ∀ m' ∈ upperBounds ({xᶜ} ∪ lowerBounds {x, y}), m' ≤ m → m' = m :=
  Iff.rfl

end AdjointOperators

section AdjointConditions

/-- Condition (1) of Section 5: `L(U(L(x, y), yᶜ), y) ⊆ L(x)` for all `x, y : P`. -/
def AdjointCond1 (P : Type*) [PartialOrder P] [Compl P] : Prop :=
  ∀ x y : P,
    lowerBounds (upperBounds (lowerBounds {x, y} ∪ {yᶜ}) ∪ {y}) ⊆ lowerBounds {x}

/-- Definitional unfolding of `AdjointCond1`. -/
theorem adjointCond1_def (P : Type*) [PartialOrder P] [Compl P] :
    AdjointCond1 P ↔
      ∀ x y : P,
        lowerBounds (upperBounds (lowerBounds {x, y} ∪ {yᶜ}) ∪ {y}) ⊆ lowerBounds {x} :=
  Iff.rfl

/-- Characterization of `AdjointCond1`. -/
@[simp, grind =]
theorem adjointCond1_iff {Q : Type*} [PartialOrder Q] [Compl Q] :
    AdjointCond1 Q ↔
      ∀ x y : Q,
        lowerBounds (upperBounds (lowerBounds {x, y} ∪ {yᶜ}) ∪ {y}) ⊆ lowerBounds {x} :=
  Iff.rfl

/-- Condition (2) of Section 5: `U(L(U(x, y), yᶜ), y) ⊆ U(x)` for all `x, y : P`. -/
def AdjointCond2 (P : Type*) [PartialOrder P] [Compl P] : Prop :=
  ∀ x y : P,
    upperBounds (lowerBounds (upperBounds {x, y} ∪ {yᶜ}) ∪ {y}) ⊆ upperBounds {x}

/-- Definitional unfolding of `AdjointCond2`. -/
theorem adjointCond2_def (P : Type*) [PartialOrder P] [Compl P] :
    AdjointCond2 P ↔
      ∀ x y : P,
        upperBounds (lowerBounds (upperBounds {x, y} ∪ {yᶜ}) ∪ {y}) ⊆ upperBounds {x} :=
  Iff.rfl

/-- Characterization of `AdjointCond2`. -/
@[simp, grind =]
theorem adjointCond2_iff {Q : Type*} [PartialOrder Q] [Compl Q] :
    AdjointCond2 Q ↔
      ∀ x y : Q,
        upperBounds (lowerBounds (upperBounds {x, y} ∪ {yᶜ}) ∪ {y}) ⊆ upperBounds {x} :=
  Iff.rfl

end AdjointConditions

section AdjointDuality

variable {P : Type*} [PartialOrder P] [Compl P] [IsAntitoneInvolution P]

/-- De Morgan duality relating `sharpConj` and `sharpImp`: `(x ⊙ y)ᶜ = y → xᶜ`. -/
theorem image_compl_sharpConj (x y : P) :
    Compl.compl '' sharpConj x y = sharpImp y xᶜ := by
  rw [sharpConj_def, image_compl_maximalElements, image_compl_lowerBounds, Set.image_union,
    Set.image_singleton, image_compl_upperBounds, Set.image_pair, Set.pair_comm xᶜ yᶜᶜ,
    IsAntitoneInvolution.compl_compl, sharpImp_def]

/-- De Morgan duality relating `sharpImp` and `sharpConj`: `(x → y)ᶜ = yᶜ ⊙ x`. -/
theorem image_compl_sharpImp (x y : P) :
    Compl.compl '' sharpImp x y = sharpConj yᶜ x := by
  have h := congrArg (Compl.compl '' ·) (image_compl_sharpConj yᶜ x)
  simpa only [image_compl_image_compl, IsAntitoneInvolution.compl_compl] using h.symm

/-- On any partial order equipped with an antitone involution, `AdjointCond1 P` and
`AdjointCond2 P` are equivalent by De Morgan duality. -/
theorem adjointCond1_iff_adjointCond2 : AdjointCond1 P ↔ AdjointCond2 P := by
  refine ⟨fun h1 x y u hu ↦ ?_, fun h2 x y l hl ↦ ?_⟩
  · have huc : uᶜ ∈ lowerBounds (upperBounds (lowerBounds {xᶜ, yᶜ} ∪ {yᶜᶜ}) ∪ {yᶜ}) := by
      rw [← IsAntitoneInvolution.compl_injective.mem_set_image]
      simp only [image_compl_lowerBounds, image_compl_upperBounds, Set.image_union,
        Set.image_singleton, Set.image_pair, IsAntitoneInvolution.compl_compl]
      exact hu
    have hx := h1 xᶜ yᶜ huc
    rw [← IsAntitoneInvolution.compl_injective.mem_set_image] at hx
    simpa only [image_compl_lowerBounds, Set.image_singleton,
      IsAntitoneInvolution.compl_compl] using hx
  · have hlc : lᶜ ∈ upperBounds (lowerBounds (upperBounds {xᶜ, yᶜ} ∪ {yᶜᶜ}) ∪ {yᶜ}) := by
      rw [← IsAntitoneInvolution.compl_injective.mem_set_image]
      simp only [image_compl_upperBounds, image_compl_lowerBounds, Set.image_union,
        Set.image_singleton, Set.image_pair, IsAntitoneInvolution.compl_compl]
      exact hl
    have hx := h2 xᶜ yᶜ hlc
    rw [← IsAntitoneInvolution.compl_injective.mem_set_image] at hx
    simpa only [image_compl_upperBounds, Set.image_singleton,
      IsAntitoneInvolution.compl_compl] using hx

end AdjointDuality

/-! ### Adjointness theorem (Theorem 5.1 / `\label{th2}`) -/

section AdjointnessTheorem

variable {P : Type*} [Orthoposet P] [WellFoundedGT P]

/-- First equivalence chain in the proof of Theorem 5.1 (`main.tex` lines 589–594): under the
ascending chain condition, `a ⊙ b ≤ {c}` holds if and only if
`L({b} ∪ U(a, bᶜ)) ⊆ L({c})`. -/
theorem sharpConj_setStrongLe_iff_lowerBounds_subset (a b c : P) :
    Order.SetStrongLe (sharpConj a b) {c} ↔
      lowerBounds ({b} ∪ upperBounds {a, bᶜ}) ⊆ lowerBounds {c} := by
  rw [Order.setStrongLe_singleton_right, sharpConj_def,
    ← upperBounds_eq_upperBounds_maximalElements]
  refine ⟨fun hc l hl z hz ↦ ?_, fun hsub l hl ↦ hsub hl (Set.mem_singleton c)⟩
  rw [Set.mem_singleton_iff.mp hz]
  exact hc hl

/-- Second equivalence chain in the proof of Theorem 5.1 (`main.tex` lines 596–601): under the
ascending chain condition, `{a} ≤ b → c` holds if and only if
`U({bᶜ} ∪ L(b, c)) ⊆ U({a})`. -/
theorem setStrongLe_sharpImp_iff_upperBounds_subset (a b c : P) :
    Order.SetStrongLe {a} (sharpImp b c) ↔
      upperBounds ({bᶜ} ∪ lowerBounds {b, c}) ⊆ upperBounds {a} := by
  have : WellFoundedLT P := wellFoundedLT_of_wellFoundedGT
  rw [Order.setStrongLe_singleton_left, sharpImp_def,
    ← lowerBounds_eq_lowerBounds_minimalElements]
  refine ⟨fun ha u hu z hz ↦ ?_, fun hsub u hu ↦ hsub hu (Set.mem_singleton a)⟩
  rw [Set.mem_singleton_iff.mp hz]
  exact ha hu

/-- Forward direction of Theorem 5.1 (`main.tex` lines 602–607): in an orthoposet satisfying the
ascending chain condition and condition (2), `a ⊙ b ≤ {c}` implies `{a} ≤ b → c`. -/
theorem setStrongLe_sharpImp_of_sharpConj_setStrongLe (h2 : AdjointCond2 P) {a b c : P}
    (h : Order.SetStrongLe (sharpConj a b) {c}) :
    Order.SetStrongLe {a} (sharpImp b c) := by
  have hsub : lowerBounds ({b} ∪ upperBounds {a, bᶜ}) ⊆ lowerBounds {c} :=
    (sharpConj_setStrongLe_iff_lowerBounds_subset a b c).mp h
  rw [setStrongLe_sharpImp_iff_upperBounds_subset]
  intro u hu
  have hstep :
      upperBounds ({bᶜ} ∪ lowerBounds {b, c}) ⊆
        upperBounds (lowerBounds (upperBounds {a, bᶜ} ∪ {b}) ∪ {bᶜ}) := by
    refine upperBounds_mono_set ?_
    rintro z (hzl | hzb)
    · refine Or.inr ?_
      have hzb' : z ≤ b := hzl (Or.inr (Set.mem_singleton b))
      have hzc : z ≤ c := hsub (fun w hw ↦ by
        rcases hw with rfl | hw
        · exact hzb'
        · exact hzl (Or.inl hw)) (Set.mem_singleton c)
      rintro w (rfl | rfl)
      · exact hzb'
      · exact hzc
    · exact Or.inl hzb
  exact h2 a bᶜ (by simpa only [Orthoposet.compl_compl] using hstep hu)

/-- Backward direction of Theorem 5.1 (`main.tex` lines 607–612): in an orthoposet satisfying the
ascending chain condition and condition (1), `{a} ≤ b → c` implies `a ⊙ b ≤ {c}`. -/
theorem sharpConj_setStrongLe_of_setStrongLe_sharpImp (h1 : AdjointCond1 P) {a b c : P}
    (h : Order.SetStrongLe {a} (sharpImp b c)) :
    Order.SetStrongLe (sharpConj a b) {c} := by
  have hsub : upperBounds ({bᶜ} ∪ lowerBounds {b, c}) ⊆ upperBounds {a} :=
    (setStrongLe_sharpImp_iff_upperBounds_subset a b c).mp h
  rw [sharpConj_setStrongLe_iff_lowerBounds_subset]
  intro l hl
  have hstep :
      lowerBounds ({b} ∪ upperBounds {a, bᶜ}) ⊆
        lowerBounds (upperBounds (lowerBounds {c, b} ∪ {bᶜ}) ∪ {b}) := by
    refine lowerBounds_mono_set ?_
    rintro z (hzu | hzb)
    · refine Or.inr ?_
      have hzbc : bᶜ ≤ z := hzu (Or.inr (Set.mem_singleton bᶜ))
      have hza : a ≤ z := hsub (fun w hw ↦ by
        rcases hw with rfl | hw
        · exact hzbc
        · exact hzu (Or.inl fun q hq ↦ by
            rcases hq with hq | hq
            · exact hq.symm ▸ hw (Set.mem_insert_of_mem b rfl)
            · exact hq.symm ▸ hw (Set.mem_insert b {c}))) (Set.mem_singleton a)
      rintro w (rfl | rfl)
      · exact hza
      · exact hzbc
    · exact Or.inl hzb
  exact h1 c b (hstep hl)

/-- **Theorem 5.1** (`\label{th2}`, `main.tex` lines 580–613): in an orthoposet satisfying the
ascending chain condition and conditions (1) and (2), sharp conjunction and sharp implication form
an adjoint pair: `a ⊙ b ≤ {c} ↔ {a} ≤ b → c`. -/
theorem sharpConj_setStrongLe_iff_setStrongLe_sharpImp (h1 : AdjointCond1 P) (h2 : AdjointCond2 P)
    (a b c : P) :
    Order.SetStrongLe (sharpConj a b) {c} ↔ Order.SetStrongLe {a} (sharpImp b c) :=
  ⟨setStrongLe_sharpImp_of_sharpConj_setStrongLe h2,
    sharpConj_setStrongLe_of_setStrongLe_sharpImp h1⟩

end AdjointnessTheorem

/-! ### Boolean posets and Modus Ponens (Corollary 5.2 & Remark 5.3) -/

section BooleanPosetsAndModusPonens

/-- **Corollary 5.2** (condition (1)): every Boolean poset satisfies `AdjointCond1 P`. -/
theorem booleanPoset_adjointCond1 {P : Type*} [Orthoposet P] [IsBooleanPoset P] :
    AdjointCond1 P := by
  intro a b
  have h1 : upperBounds (lowerBounds {a, b} ∪ {bᶜ}) =
      upperBounds (lowerBounds (upperBounds {a, bᶜ} ∪ upperBounds {b, bᶜ})) :=
    distributive_upperBounds_lowerBounds_union_singleton a b bᶜ
  have h2 : upperBounds (lowerBounds (upperBounds {a, bᶜ} ∪ {⊤})) = upperBounds {a, bᶜ} := by
    rw [lowerBounds_union_top, Order.upperBounds_lowerBounds_upperBounds]
  have h3 : lowerBounds (upperBounds {a, bᶜ} ∪ {b}) =
      lowerBounds (upperBounds (lowerBounds {a, b} ∪ lowerBounds {bᶜ, b})) :=
    distributive_lowerBounds_upperBounds_union_singleton a bᶜ b
  have h4 : lowerBounds (upperBounds (lowerBounds {a, b} ∪ {⊥})) = lowerBounds {a, b} := by
    rw [upperBounds_union_bot, Order.lowerBounds_upperBounds_lowerBounds]
  calc lowerBounds (upperBounds (lowerBounds {a, b} ∪ {bᶜ}) ∪ {b})
    _ = lowerBounds (upperBounds {a, bᶜ} ∪ {b}) := by
        rw [h1, upperBounds_pair_compl b, h2]
    _ = lowerBounds {a, b} := by
        rw [h3, Set.pair_comm bᶜ b, lowerBounds_pair_compl b, h4]
    _ ⊆ lowerBounds {a} :=
        lowerBounds_mono_set (Set.singleton_subset_iff.mpr (Set.mem_insert a {b}))

/-- **Corollary 5.2** (condition (2)): every Boolean poset satisfies `AdjointCond2 P`. -/
theorem booleanPoset_adjointCond2 {P : Type*} [Orthoposet P] [IsBooleanPoset P] :
    AdjointCond2 P :=
  adjointCond1_iff_adjointCond2.mp booleanPoset_adjointCond1

/-- **Corollary 5.2** (conditions (1) and (2)): every Boolean poset satisfies both
`AdjointCond1 P` and `AdjointCond2 P`. -/
theorem booleanPoset_adjointCond1_and_adjointCond2 {P : Type*} [Orthoposet P] [IsBooleanPoset P] :
    AdjointCond1 P ∧ AdjointCond2 P :=
  ⟨booleanPoset_adjointCond1, booleanPoset_adjointCond2⟩

/-- **Corollary 5.2** (`main.tex` lines 615–629): in a Boolean poset satisfying the ascending chain
condition, sharp conjunction `sharpConj` and sharp implication `sharpImp` form an adjoint pair. -/
theorem booleanPoset_sharpConj_adjoint_sharpImp {P : Type*} [Orthoposet P] [IsBooleanPoset P]
    [WellFoundedGT P] (a b c : P) :
    Order.SetStrongLe (sharpConj a b) {c} ↔ Order.SetStrongLe {a} (sharpImp b c) :=
  sharpConj_setStrongLe_iff_setStrongLe_sharpImp booleanPoset_adjointCond1
    booleanPoset_adjointCond2 a b c

/-- **Remark 5.3** (elementwise Modus Ponens, `main.tex` lines 631–637): in an orthoposet
satisfying the ascending chain condition and conditions (1) and (2), any element `z : P` with
`{z} ≤ x → y` satisfies `z ⊙ x ≤ {y}`. -/
theorem sharpImp_modusPonens_of_le {P : Type*} [Orthoposet P] [WellFoundedGT P]
    (h1 : AdjointCond1 P) (h2 : AdjointCond2 P) {x y z : P}
    (hz : Order.SetStrongLe {z} (sharpImp x y)) :
    Order.SetStrongLe (sharpConj z x) {y} :=
  (sharpConj_setStrongLe_iff_setStrongLe_sharpImp h1 h2 z x y).mpr hz

/-- **Remark 5.3** (singleton Modus Ponens): whenever `x → y = {w}` is a singleton in an
orthoposet satisfying the ascending chain condition and conditions (1) and (2), `w ⊙ x ≤ {y}`. -/
theorem sharpImp_singleton_modusPonens {P : Type*} [Orthoposet P] [WellFoundedGT P]
    (h1 : AdjointCond1 P) (h2 : AdjointCond2 P) {x y w : P} (hw : sharpImp x y = {w}) :
    Order.SetStrongLe (sharpConj w x) {y} :=
  sharpImp_modusPonens_of_le h1 h2 (by rw [hw]; exact Order.setStrongLe_singleton.mpr le_rfl)

/-- Non-singleton Modus Ponens counterexample on `BooleanPoset12`: on the repaired 12-element
non-lattice Boolean poset `BooleanPoset12` (which satisfies `WellFoundedGT`, `AdjointCond1`, and
`AdjointCond2`), `sharpImp .aCompl .c = {.dCompl, .bCompl}` has two minimal elements, and neither
`w = .dCompl` nor `w = .bCompl` satisfies `Order.SetStrongLe (sharpConj w .aCompl) {.c}`. -/
theorem booleanPoset12_sharpImp_not_singleton_modusPonens_counterexample :
    sharpImp BooleanPoset12.aCompl BooleanPoset12.c =
        {BooleanPoset12.dCompl, BooleanPoset12.bCompl} ∧
      ¬ Order.SetStrongLe (sharpConj BooleanPoset12.dCompl BooleanPoset12.aCompl)
        {BooleanPoset12.c} ∧
      ¬ Order.SetStrongLe (sharpConj BooleanPoset12.bCompl BooleanPoset12.aCompl)
        {BooleanPoset12.c} := by
  have himp : sharpImp BooleanPoset12.aCompl BooleanPoset12.c =
      {BooleanPoset12.dCompl, BooleanPoset12.bCompl} := by
    ext u
    simp only [mem_sharpImp_iff, mem_upperBounds, mem_lowerBounds, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, BooleanPoset12.compl_aCompl]
    cases u <;> decide
  have hd : ¬ Order.SetStrongLe (sharpConj BooleanPoset12.dCompl BooleanPoset12.aCompl)
      {BooleanPoset12.c} := by
    intro hle
    have hbElem : BooleanPoset12.b ∈ sharpConj BooleanPoset12.dCompl BooleanPoset12.aCompl := by
      simp only [mem_sharpConj_iff, mem_lowerBounds, mem_upperBounds, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, BooleanPoset12.compl_aCompl]
      refine ⟨?_, ?_⟩
      · decide
      · intro m' hm' hle'
        revert m'; decide
    have hcontra := hle hbElem (Set.mem_singleton BooleanPoset12.c)
    exact absurd hcontra (by decide)
  have hb : ¬ Order.SetStrongLe (sharpConj BooleanPoset12.bCompl BooleanPoset12.aCompl)
      {BooleanPoset12.c} := by
    intro hle
    have he' : BooleanPoset12.eCompl ∈ sharpConj BooleanPoset12.bCompl BooleanPoset12.aCompl := by
      simp only [mem_sharpConj_iff, mem_lowerBounds, mem_upperBounds, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, BooleanPoset12.compl_aCompl]
      refine ⟨?_, ?_⟩
      · decide
      · intro m' hm' hle'
        revert m'; decide
    have hcontra := hle he' (Set.mem_singleton BooleanPoset12.c)
    exact absurd hcontra (by decide)
  exact ⟨himp, hd, hb⟩

/-- Joint intended-domain non-vacuity certificate for Theorem 5.1 and Corollary 5.2: the
12-element finite non-lattice Boolean poset `BooleanPoset12` simultaneously satisfies the ascending
chain condition (`WellFoundedGT`), `IsBooleanPoset`, `AdjointCond1`, `AdjointCond2`, fails to be a
lattice, and realizes non-trivial adjoint equivalence `sharpConj .e .bCompl ≤ {.a} ↔
{.e} ≤ sharpImp .bCompl .a`. -/
theorem booleanPoset12_adjoint_witness :
    WellFoundedGT BooleanPoset12 ∧
      IsBooleanPoset BooleanPoset12 ∧
      AdjointCond1 BooleanPoset12 ∧
      AdjointCond2 BooleanPoset12 ∧
      (¬ ∃ lat : Lattice BooleanPoset12,
        lat.toPartialOrder = (inferInstance : PartialOrder BooleanPoset12)) ∧
      Order.SetStrongLe (sharpConj BooleanPoset12.e BooleanPoset12.bCompl) {BooleanPoset12.a} ∧
      Order.SetStrongLe {BooleanPoset12.e} (sharpImp BooleanPoset12.bCompl BooleanPoset12.a) := by
  have hbool : IsBooleanPoset BooleanPoset12 := booleanPoset12_isBooleanPoset
  have hadj : Order.SetStrongLe (sharpConj BooleanPoset12.e BooleanPoset12.bCompl)
      {BooleanPoset12.a} := by
    intro x hx y hy
    rw [Set.mem_singleton_iff.mp hy]
    obtain ⟨hx1, -⟩ := hx
    simp only [mem_lowerBounds, mem_upperBounds, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, BooleanPoset12.compl_bCompl] at hx1
    revert x; decide
  exact ⟨inferInstance, hbool, booleanPoset_adjointCond1, booleanPoset_adjointCond2,
    booleanPoset12_not_lattice, hadj,
    (booleanPoset_sharpConj_adjoint_sharpImp BooleanPoset12.e BooleanPoset12.bCompl
      BooleanPoset12.a).mp hadj⟩

end BooleanPosetsAndModusPonens

end Papers.arxiv_2502_01266
