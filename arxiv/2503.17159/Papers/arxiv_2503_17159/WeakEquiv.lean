module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonte Deakin and Ian Shillito,
   "Bi-intuitionistic logics through the abstract algebraic logic lens", arXiv:2503.17159v1
   (DeakinShillito.tex), https://arxiv.org/abs/2503.17159.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Logic.AlgebraicLogic.Isomorphism
public import Mathlib.Order.PFilter
public import Papers.arxiv_2503_17159.Kripke
public import Papers.arxiv_2503_17159.StrongAlg

import Mathlib.Data.Finset.Max

/-!
# Equivalentiality and Non-Algebraizability of Weak Bi-Intuitionistic Logic `wBIL`

This module situates weak bi-intuitionistic logic `wBIL` (the sentential logic wrapping
`wBIHPrv`) in the Leibniz hierarchy: `wBIL`-filters on any bi-Heyting algebra coincide with
lattice filters; using the simple 3-element chain `Chain3` with three distinct lattice filters,
the Blok–Pigozzi Isomorphism Theorem shows `wBIL` is not algebraizable; `wBIL` is equivalential
with infinite congruence-formula set `Δ(x, y) = {(¬~)^n (x ↔ y) | n ∈ ℕ}`; and via the zigzag
ladder Kripke model `ladderModel`, `wBIL` is not finitely equivalential.

## Main declarations

- `Papers.arxiv_2503_17159.wBIL`, `Papers.arxiv_2503_17159.wBIL_def`,
  `Papers.arxiv_2503_17159.wBIL_entails_iff`, `Papers.arxiv_2503_17159.isFinitary_wBIL`:
  `wBIHPrv` packaged as a finitary `SententialLogic biIntLang`.
- `Papers.arxiv_2503_17159.IsLatticeFilter`,
  `Papers.arxiv_2503_17159.isLatticeFilter_iff_isPFilter`,
  `Papers.arxiv_2503_17159.DeductiveFilter.isLatticeFilter`,
  `Papers.arxiv_2503_17159.latticeFilterToDeductiveFilter`,
  `Papers.arxiv_2503_17159.deductiveFilterWBILIffIsLatticeFilter`,
  `Papers.arxiv_2503_17159.deductiveFilterWBILOrderIsoPFilter`: lattice-filter
  characterization of `wBIL`-filters on bi-Heyting algebras.
- `Papers.arxiv_2503_17159.Chain3`, `Papers.arxiv_2503_17159.Chain3.biHeytingClass_mem`,
  `Papers.arxiv_2503_17159.Chain3.congruence_eq_bot_or_top`,
  `Papers.arxiv_2503_17159.Chain3.ulift_congruence_eq_bot_or_top`,
  `Papers.arxiv_2503_17159.not_isAlgebraizable_wBIL`: 3-element chain counterexample,
  simplicity, three distinct `wBIL`-filters, and non-algebraizability of `wBIL`.
- `Papers.arxiv_2503_17159.termBiimp`, `Papers.arxiv_2503_17159.termDn`,
  `Papers.arxiv_2503_17159.termDnIter`, `Papers.arxiv_2503_17159.wEquivDelta`,
  `Papers.arxiv_2503_17159.isCongruenceFormulas_wEquivDelta`,
  `Papers.arxiv_2503_17159.isEquivalential_wBIL`: congruence formulas and equivalentiality
  of `wBIL`.
- `Papers.arxiv_2503_17159.equiv_multiple_congruence`,
  `Papers.arxiv_2503_17159.LadderWorld`, `Papers.arxiv_2503_17159.ladderModel`,
  `Papers.arxiv_2503_17159.ladderModel_zigzagIter_le`,
  `Papers.arxiv_2503_17159.ladderModel_forces_dnIter_x`,
  `Papers.arxiv_2503_17159.ladderModel_forces_dnIter_y`,
  `Papers.arxiv_2503_17159.ladderModel_not_forces_dnIter_excl`,
  `Papers.arxiv_2503_17159.not_isCongruenceFormulas_wBIL_empty`,
  `Papers.arxiv_2503_17159.not_isFinitelyEquivalential_wBIL`: finite-subset congruence
  reduction, zigzag ladder Kripke model, and failure of finite equivalentiality for `wBIL`.

## Source correspondence

- `DeakinShillito.tex` (`arXiv:2503.17159v1`, Subsec. 4.3):
  - `\label{lem:vdashfiltfilt}`: `Papers.arxiv_2503_17159.IsLatticeFilter`,
    `Papers.arxiv_2503_17159.DeductiveFilter.isLatticeFilter`,
    `Papers.arxiv_2503_17159.latticeFilterToDeductiveFilter`,
    `Papers.arxiv_2503_17159.deductiveFilterWBILIffIsLatticeFilter`,
    `Papers.arxiv_2503_17159.deductiveFilterWBILOrderIsoPFilter`.
  - `\label{thrm:weakbiintalg}`: `Papers.arxiv_2503_17159.Chain3`,
    `Papers.arxiv_2503_17159.Chain3.biHeytingClass_mem`,
    `Papers.arxiv_2503_17159.Chain3.congruence_eq_bot_or_top`,
    `Papers.arxiv_2503_17159.not_isAlgebraizable_wBIL`.
  - `\label{thrm:wbilequiv}`: `Papers.arxiv_2503_17159.wEquivDelta`,
    `Papers.arxiv_2503_17159.isCongruenceFormulas_wEquivDelta`,
    `Papers.arxiv_2503_17159.isEquivalential_wBIL`.
  - `\label{prop:equivmultiplecong}`: `Papers.arxiv_2503_17159.equiv_multiple_congruence`
    (wrapping
    `FirstOrder.Language.IsFinitelyEquivalential.exists_finite_subset_congruenceFormulas`).
  - Final theorem (`Subsec. 4.3`, `\coqdoc{Alg.wBIH_equivalential.html#wBIH_Re_Excl_fail}`):
    `Papers.arxiv_2503_17159.LadderWorld`, `Papers.arxiv_2503_17159.ladderModel`,
    `Papers.arxiv_2503_17159.not_isFinitelyEquivalential_wBIL`.

## Formalization Notes

- In `DeakinShillito.tex` (`arXiv:2503.17159v1`, proof of
  Theorem 4.19, line 1831), the second case computes `(0 → 0, 1/2 → 0) = (1, 1/2)`, whereas
  `1/2 ≰ 0` yields `1/2 → 0 = 0` so `(0 → 0, 1/2 → 0) = (1, 0)`, which still collapses `C` to
  `⊤`.
- In the same TeX source (Proposition 4.21, line 1924), `"finite, finitary equivalential logic"`
  is a minor wording typo for `"finitely equivalential, finitary logic"`.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

namespace Papers.arxiv_2503_17159

/-! ### 1. Weak Bi-Intuitionistic Sentential Logic `wBIL` -/

section SententialLogic

/-- Weak bi-intuitionistic logic `wBIL` as a `SententialLogic biIntLang` wrapping `wBIHPrv`. -/
def wBIL : SententialLogic biIntLang :=
  SententialLogic.mkOfEntails wBIHPrv
    (fun h ↦ wBIHPrv.el h)
    (fun h hsub ↦ wBIHPrv.mono hsub h)
    (fun h hΔ ↦ wBIHPrv.cut h hΔ)
    (fun σ h ↦ wBIHPrv.subst h σ)

/-- Definitional equality for `wBIL`. -/
theorem wBIL_def :
    wBIL = SententialLogic.mkOfEntails wBIHPrv
      (fun h ↦ wBIHPrv.el h)
      (fun h hsub ↦ wBIHPrv.mono hsub h)
      (fun h hΔ ↦ wBIHPrv.cut h hΔ)
      (fun σ h ↦ wBIHPrv.subst h σ) := by rfl

@[simp, grind =] theorem wBIL_entails_iff (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    wBIL.entails Γ φ ↔ wBIHPrv Γ φ := by rfl

/-- `wBIL` is finitary. -/
theorem isFinitary_wBIL : wBIL.IsFinitary := fun _ _ h ↦ wBIHPrv.isFinitary h

/-- Repeated `(wDN)` from an empty-context derivation yields `(¬~)^n φ` in any context `Γ`. -/
theorem wBIHPrv.dnIter_of_empty {φ : BiIntFormula} (n : ℕ) (Γ : Set BiIntFormula)
    (h : wBIHPrv ∅ φ) : wBIHPrv Γ (BiIntFormula.dnIter n φ) := by
  induction n generalizing Γ with
  | zero => exact h.mono (Set.empty_subset Γ)
  | succ n ih => exact wBIHPrv.wDN (ih ∅)

/-- Commutation of `dnIter` with a single `dn`: `(¬~)^n (¬~ φ) = (¬~)^{n + 1} φ`. -/
theorem BiIntFormula.dnIter_dn (n : ℕ) (φ : BiIntFormula) :
    BiIntFormula.dnIter n φ.dn = BiIntFormula.dnIter (n + 1) φ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [BiIntFormula.dnIter_succ, ih]

end SententialLogic

/-! ### 2. Lattice Filters and Characterization of `wBIL`-Filters -/

section LatticeFilters

/-- A lattice filter on a bounded-above lattice `α`: a subset containing `⊤`, upward closed under
`≤`, and closed under binary meets `⊓`. -/
def IsLatticeFilter {α : Type*} [Lattice α] [OrderTop α] (F : Set α) : Prop :=
  ⊤ ∈ F ∧ (∀ ⦃a b : α⦄, a ∈ F → a ≤ b → b ∈ F) ∧ (∀ ⦃a b : α⦄, a ∈ F → b ∈ F → a ⊓ b ∈ F)

/-- Definitional equality for `IsLatticeFilter`. -/
theorem isLatticeFilter_def {α : Type*} [Lattice α] [OrderTop α] (F : Set α) :
    IsLatticeFilter F =
      (⊤ ∈ F ∧ (∀ ⦃a b : α⦄, a ∈ F → a ≤ b → b ∈ F) ∧
        (∀ ⦃a b : α⦄, a ∈ F → b ∈ F → a ⊓ b ∈ F)) := by rfl

@[simp, grind =] theorem isLatticeFilter_iff {α : Type*} [Lattice α] [OrderTop α] (F : Set α) :
    IsLatticeFilter F ↔
      ⊤ ∈ F ∧ (∀ ⦃a b : α⦄, a ∈ F → a ≤ b → b ∈ F) ∧
        (∀ ⦃a b : α⦄, a ∈ F → b ∈ F → a ⊓ b ∈ F) := by rfl

/-- On a lattice with top, `IsLatticeFilter F` coincides with Mathlib's `Order.IsPFilter F`. -/
theorem isLatticeFilter_iff_isPFilter {α : Type*} [Lattice α] [OrderTop α] {F : Set α} :
    IsLatticeFilter F ↔ Order.IsPFilter F := by
  rw [isLatticeFilter_iff]
  refine ⟨fun ⟨htop, hup, hinf⟩ ↦ Order.IsPFilter.of_def ⟨⊤, htop⟩ ?_ ?_, fun hp ↦ ?_⟩
  · intro a ha b hb
    exact ⟨a ⊓ b, hinf ha hb, inf_le_left, inf_le_right⟩
  · intro x y hxy hx
    exact hup hx hxy
  · let P : Order.PFilter α := hp.toPFilter
    have hne : (P : Set α).Nonempty := P.nonempty
    rcases hne with ⟨x, hx⟩
    refine ⟨P.mem_of_le le_top hx, fun a b ha hab ↦ P.mem_of_le hab ha, fun a b ha hb ↦ ?_⟩
    rcases P.directed a ha b hb with ⟨z, hz, hza, hzb⟩
    exact P.mem_of_le (le_inf hza hzb) hz

attribute [local instance] biIntStructureOfBiheyting

/-- Every `wBIL`-deductive filter on a bi-Heyting algebra `A` is a lattice filter. -/
theorem DeductiveFilter.isLatticeFilter {A : Type w} [BiheytingAlgebra A]
    (G : DeductiveFilter wBIL A) : IsLatticeFilter (G : Set A) := by
  have htop : (⊤ : A) ∈ G := by
    have hprv : wBIL.IsTheorem BiIntFormula.top := wBIHPrv.top ∅
    simpa only [BiIntFormula.realize_top] using
      G.realize_mem_of_isTheorem hprv (fun _ ↦ (⊤ : A))
  refine ⟨htop, fun a b ha hab ↦ ?_, fun a b ha hb ↦ ?_⟩
  · let v : ℕ → A := fun n ↦ if n = 0 then a else b
    have hprv : wBIL.entails {BiIntFormula.var 0, (BiIntFormula.var 0).imp (BiIntFormula.var 1)}
        (BiIntFormula.var 1) :=
      wBIHPrv.mp
        (wBIHPrv.el (Set.mem_insert _ _))
        (wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hv : ∀ γ ∈ ({BiIntFormula.var 0, (BiIntFormula.var 0).imp (BiIntFormula.var 1)} :
        Set BiIntFormula), γ.realize v ∈ G := by
      rintro γ (rfl | hγ)
      · simpa [v] using ha
      · rw [Set.mem_singleton_iff.mp hγ, BiIntFormula.realize_imp, BiIntFormula.realize_var,
          BiIntFormula.realize_var]
        have heq : v 0 ⇨ v 1 = ⊤ := himp_eq_top_iff.mpr hab
        rw [heq]
        exact htop
    simpa [v] using G.closed hprv v hv
  · let v : ℕ → A := fun n ↦ if n = 0 then a else b
    have hprv : wBIL.entails {BiIntFormula.var 0, BiIntFormula.var 1}
        ((BiIntFormula.var 0).and (BiIntFormula.var 1)) :=
      wBIHPrv.and_intro
        (wBIHPrv.el (Set.mem_insert _ _))
        (wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hv : ∀ γ ∈ ({BiIntFormula.var 0, BiIntFormula.var 1} : Set BiIntFormula),
        γ.realize v ∈ G := by
      rintro γ (rfl | hγ)
      · simpa [v] using ha
      · rw [Set.mem_singleton_iff.mp hγ]
        simpa [v] using hb
    simpa [v] using G.closed hprv v hv

private lemma top_le_dn_of_top_le {A : Type w} [BiheytingAlgebra A] {a : A} (ha : ⊤ ≤ a) :
    ⊤ ≤ (￢a)ᶜ := by
  rw [← himp_bot, le_himp_iff, top_inf_eq, ← top_sdiff', sdiff_le_iff, sup_bot_eq]
  exact ha

/-- Every lattice filter `F` on a bi-Heyting algebra `A` defines a `wBIL`-deductive filter on
`biIntStructureOfBiheyting A`. -/
def latticeFilterToDeductiveFilter {A : Type w} [BiheytingAlgebra A] (F : Set A)
    (hF : IsLatticeFilter F) : DeductiveFilter wBIL A where
  carrier := F
  closed' {Γ φ} h v hv := by
    change wBIHPrv Γ φ at h
    induction h with
    | ax hax =>
      rw [BiIntFormula.realize_biIntAxiom_eq_top hax v]
      exact hF.1
    | el hel => exact hv _ hel
    | mp _ _ ih₁ ih₂ =>
      have hψ := ih₁ hv
      have himp := ih₂ hv
      exact hF.2.1 (hF.2.2 hψ himp) inf_himp_le
    | wDN hw =>
      have hs : sBIHPrv ∅ _ := hw.to_sBIHPrv
      have hA : Bundled.of (c := biIntLang.Structure) A ∈ biHeytingClass.{w} :=
        mem_biHeytingClass_iff.mpr ⟨‹BiheytingAlgebra A›, rfl⟩
      have heq := (sBIHPrv.eqConseq_biHeytingClass hs)
        (Bundled.of (c := biIntLang.Structure) A) hA v (fun _ ⟨_, hmem, _⟩ ↦ False.elim hmem)
      dsimp only at heq
      change Term.realize (M := A) v _ = Term.realize (M := A) v BiIntFormula.top at heq
      rw [BiIntFormula.realize_top] at heq
      rw [BiIntFormula.realize_dn]
      exact hF.2.1 hF.1 (top_le_dn_of_top_le (top_le_iff.mpr heq))

/-- Definitional equality for `latticeFilterToDeductiveFilter`. -/
theorem latticeFilterToDeductiveFilter_def {A : Type w} [BiheytingAlgebra A] (F : Set A)
    (hF : IsLatticeFilter F) :
    ((latticeFilterToDeductiveFilter F hF : DeductiveFilter wBIL A) : Set A) = F := by rfl

@[simp, grind =] theorem mem_latticeFilterToDeductiveFilter_iff {A : Type w} [BiheytingAlgebra A]
    (F : Set A) (hF : IsLatticeFilter F) {a : A} :
    a ∈ latticeFilterToDeductiveFilter F hF ↔ a ∈ F := by rfl

@[simp] theorem coe_latticeFilterToDeductiveFilter {A : Type w} [BiheytingAlgebra A]
    (F : Set A) (hF : IsLatticeFilter F) :
    ((latticeFilterToDeductiveFilter F hF : DeductiveFilter wBIL A) : Set A) = F := by rfl

/-- Characterization of `wBIL`-filters on any bi-Heyting algebra: a subset `F ⊆ A` is the carrier
of a `wBIL`-deductive filter iff `F` is a lattice filter. -/
theorem deductiveFilterWBILIffIsLatticeFilter {A : Type w} [BiheytingAlgebra A] (F : Set A) :
    (∃ G : DeductiveFilter wBIL A, (G : Set A) = F) ↔ IsLatticeFilter F :=
  ⟨fun ⟨G, hG⟩ ↦ hG ▸ DeductiveFilter.isLatticeFilter G,
   fun hF ↦ ⟨latticeFilterToDeductiveFilter F hF, rfl⟩⟩

/-- Order isomorphism `DeductiveFilter wBIL A ≃o Order.PFilter A` between `wBIL`-deductive
filters and lattice filters on any bi-Heyting algebra `A`. -/
def deductiveFilterWBILOrderIsoPFilter (A : Type w) [BiheytingAlgebra A] :
    DeductiveFilter wBIL A ≃o Order.PFilter A where
  toFun G := (isLatticeFilter_iff_isPFilter.mp (DeductiveFilter.isLatticeFilter G)).toPFilter
  invFun P := latticeFilterToDeductiveFilter (P : Set A)
    (isLatticeFilter_iff_isPFilter.mpr P.isPFilter)
  left_inv _ := DeductiveFilter.ext fun _ ↦ Iff.rfl
  right_inv _ := Order.PFilter.ext _ _ rfl
  map_rel_iff' {_ _} := Iff.rfl

@[simp] theorem deductiveFilterWBILOrderIsoPFilter_apply_coe (A : Type w) [BiheytingAlgebra A]
    (G : DeductiveFilter wBIL A) :
    ((deductiveFilterWBILOrderIsoPFilter A G : Order.PFilter A) : Set A) = G := by rfl

@[simp] theorem deductiveFilterWBILOrderIsoPFilter_symm_apply_coe (A : Type w)
    [BiheytingAlgebra A] (P : Order.PFilter A) :
    (((deductiveFilterWBILOrderIsoPFilter A).symm P : DeductiveFilter wBIL A) : Set A) = P := by
  rfl

end LatticeFilters

/-! ### 3. The Three-Element Chain `Chain3` and Non-Algebraizability of `wBIL` -/

section Chain3Counterexample

/-- The three-element chain `{0, 1/2, 1}` ordered by `0 < 1/2 < 1`. -/
inductive Chain3 : Type
  /-- Least element `0`. -/ | zero : Chain3
  /-- Middle element `1/2`. -/ | half : Chain3
  /-- Greatest element `1`. -/ | one : Chain3
  deriving DecidableEq

/-- Embedding of `Chain3` into `Fin 3` (`zero ↦ 0`, `half ↦ 1`, `one ↦ 2`). -/
@[expose] def Chain3.toFin : Chain3 → Fin 3
  | .zero => 0
  | .half => 1
  | .one => 2

/-- Injectivity of `Chain3.toFin`. -/
theorem Chain3.toFin_injective : Function.Injective Chain3.toFin := by
  intro a b h
  cases a <;> cases b <;> simp_all [Chain3.toFin]

/-- Linear order on `Chain3` via `zero < half < one`. -/
instance instLinearOrderChain3 : LinearOrder Chain3 :=
  LinearOrder.lift' Chain3.toFin Chain3.toFin_injective

private lemma Chain3.le_iff_toFin {a b : Chain3} : a ≤ b ↔ a.toFin ≤ b.toFin := by rfl

/-- Bounded order on `Chain3` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrderChain3 : BoundedOrder Chain3 where
  top := .one
  le_top a := by
    rw [Chain3.le_iff_toFin]
    cases a <;> decide
  bot := .zero
  bot_le a := by
    rw [Chain3.le_iff_toFin]
    cases a <;> decide

/-- Canonical bi-Heyting algebra structure on `Chain3`. -/
instance instBiheytingAlgebraChain3 : BiheytingAlgebra Chain3 :=
  LinearOrder.toBiheytingAlgebra Chain3

@[simp] theorem Chain3.bot_eq : (⊥ : Chain3) = .zero := by rfl

@[simp] theorem Chain3.top_eq : (⊤ : Chain3) = .one := by rfl

@[simp] theorem Chain3.zero_le (a : Chain3) : Chain3.zero ≤ a := bot_le

@[simp] theorem Chain3.le_one (a : Chain3) : a ≤ Chain3.one := le_top

/-- `1/2 ≤ 1` in `Chain3`. -/
theorem Chain3.half_le_one : Chain3.half ≤ Chain3.one := by
  rw [Chain3.le_iff_toFin]
  decide

@[simp] theorem Chain3.not_half_le_zero : ¬ Chain3.half ≤ Chain3.zero := by
  rw [Chain3.le_iff_toFin]
  decide

@[simp] theorem Chain3.not_one_le_zero : ¬ Chain3.one ≤ Chain3.zero := by
  rw [Chain3.le_iff_toFin]
  decide

@[simp] theorem Chain3.not_one_le_half : ¬ Chain3.one ≤ Chain3.half := by
  rw [Chain3.le_iff_toFin]
  decide

/-- Explicit formula for Heyting implication on `Chain3`. -/
theorem Chain3.himp_eq (a b : Chain3) : a ⇨ b = if a ≤ b then .one else b := by rfl

/-- Explicit formula for co-Heyting exclusion on `Chain3`. -/
theorem Chain3.sdiff_eq (a b : Chain3) : a \ b = if a ≤ b then .zero else a := by rfl

/-- Canonical `biIntLang`-structure on `Chain3` induced by its `BiheytingAlgebra` instance. -/
instance instBiIntStructureChain3 : biIntLang.Structure Chain3 :=
  biIntStructureOfBiheyting Chain3

/-- Definitional equality linking `instBiIntStructureChain3` to `biIntStructureOfBiheyting`. -/
theorem instBiIntStructureChain3_eq :
    instBiIntStructureChain3 = biIntStructureOfBiheyting Chain3 := by rfl

/-- `Chain3` belongs to `biHeytingClass.{0}`. -/
theorem Chain3.biHeytingClass_mem_zero :
    Bundled.of (c := biIntLang.Structure) Chain3 ∈ biHeytingClass.{0} :=
  mem_biHeytingClass_iff.mpr ⟨instBiheytingAlgebraChain3, instBiIntStructureChain3_eq.symm⟩

/-- `ULift.{w} Chain3` belongs to `biHeytingClass.{w}`. -/
theorem Chain3.biHeytingClass_mem :
    Bundled.of (c := biIntLang.Structure) (ULift.{w} Chain3) ∈ biHeytingClass.{w} := by
  have h0 : Bundled.of (c := biIntLang.Structure) Chain3 ∈
      biIntLang.modelsFinEquations biHeytingFinEquations :=
    biHeytingClass_eq_modelsFinEquations.{0} ▸ Chain3.biHeytingClass_mem_zero
  rw [biHeytingClass_eq_modelsFinEquations.{w}, mem_modelsFinEquations_iff]
  intro e he
  exact (FirstOrder.Language.Equiv.ulift biIntLang Chain3).satisfiesEquation_iff.mpr
    ((mem_modelsFinEquations_iff.mp h0) e he)

private lemma Chain3.congruence_top_of_zero_one {c : biIntLang.Congruence Chain3}
    (h01 : c .zero .one) : c = ⊤ := by
  have h0h : c .zero .half := by
    have hfun := c.fun_equiv andOp (x := ![.zero, .half]) (y := ![.one, .half])
      (Fin.cases h01 (Fin.cases (c.refl .half) finZeroElim))
    change c (.zero ⊓ .half) (.one ⊓ .half) at hfun
    simpa [min_eq_left, min_eq_right] using hfun
  have hh1 : c .half .one := c.trans (c.symm h0h) h01
  ext a b
  simp only [Congruence.top_rel, iff_true]
  cases a <;> cases b <;> first
    | exact c.refl _ | exact h01 | exact c.symm h01 | exact h0h | exact c.symm h0h
    | exact hh1 | exact c.symm hh1

private lemma Chain3.congruence_top_of_zero_half {c : biIntLang.Congruence Chain3}
    (h0h : c .zero .half) : c = ⊤ := by
  have hfun := c.fun_equiv impOp (x := ![.zero, .zero]) (y := ![.half, .zero])
    (Fin.cases h0h (Fin.cases (c.refl .zero) finZeroElim))
  change c (.zero ⇨ .zero) (.half ⇨ .zero) at hfun
  rw [Chain3.himp_eq, Chain3.himp_eq,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (Chain3.not_half_le_zero h))] at hfun
  exact Chain3.congruence_top_of_zero_one (c.symm hfun)

private lemma Chain3.congruence_top_of_half_one {c : biIntLang.Congruence Chain3}
    (hh1 : c .half .one) : c = ⊤ := by
  have hfun := c.fun_equiv exclOp (x := ![.one, .half]) (y := ![.one, .one])
    (Fin.cases (c.refl .one) (Fin.cases hh1 finZeroElim))
  change c (.one \ .half) (.one \ .one) at hfun
  rw [Chain3.sdiff_eq, Chain3.sdiff_eq,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (Chain3.not_one_le_half h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl))] at hfun
  exact Chain3.congruence_top_of_zero_one (c.symm hfun)

/-- `Chain3` is simple: its only `biIntLang`-congruences are `⊥` and `⊤`. -/
theorem Chain3.congruence_eq_bot_or_top (c : biIntLang.Congruence Chain3) : c = ⊥ ∨ c = ⊤ := by
  by_cases hbot : c = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ a b : Chain3, c a b ∧ a ≠ b := by
      by_contra hno
      push Not at hno
      apply hbot
      ext a b
      exact ⟨hno a b, fun hab ↦ hab ▸ c.refl a⟩
    rcases hex with ⟨a, b, hab, hne⟩
    cases a <;> cases b
    · exact False.elim (hne rfl)
    · exact Chain3.congruence_top_of_zero_half hab
    · exact Chain3.congruence_top_of_zero_one hab
    · exact Chain3.congruence_top_of_zero_half (c.symm hab)
    · exact False.elim (hne rfl)
    · exact Chain3.congruence_top_of_half_one hab
    · exact Chain3.congruence_top_of_zero_one (c.symm hab)
    · exact Chain3.congruence_top_of_half_one (c.symm hab)
    · exact False.elim (hne rfl)

/-- `ULift.{w} Chain3` is simple: its only `biIntLang`-congruences are `⊥` and `⊤`. -/
theorem Chain3.ulift_congruence_eq_bot_or_top (c : biIntLang.Congruence (ULift.{w} Chain3)) :
    c = ⊥ ∨ c = ⊤ := by
  let iso : ULift.{w} Chain3 ≃[biIntLang] Chain3 :=
    FirstOrder.Language.Equiv.ulift biIntLang Chain3
  let e : biIntLang.Congruence (ULift.{w} Chain3) ≃o biIntLang.Congruence Chain3 :=
    Congruence.equivCongr iso
  rcases Chain3.congruence_eq_bot_or_top (e c) with hbot | htop
  · left
    have h := congrArg e.symm hbot
    rw [e.symm_apply_apply] at h
    rw [h]
    ext x y
    simp [e, iso]
  · right
    have h := congrArg e.symm htop
    rw [e.symm_apply_apply] at h
    rw [h]
    ext x y
    simp [e, iso]

/-- First lattice filter `{1}` on `Chain3`. -/
def Chain3.topFilterSet : Set Chain3 := {.one}

/-- Second lattice filter `{1/2, 1}` on `Chain3`. -/
def Chain3.midFilterSet : Set Chain3 := {.half, .one}

/-- Third lattice filter `Set.univ` (`{0, 1/2, 1}`) on `Chain3`. -/
def Chain3.univFilterSet : Set Chain3 := Set.univ

/-- `{1}` is a lattice filter on `Chain3`. -/
theorem Chain3.isLatticeFilter_topFilterSet : IsLatticeFilter Chain3.topFilterSet := by
  refine ⟨rfl, fun a b ha hab ↦ ?_, fun a b ha hb ↦ ?_⟩
  · rcases ha with rfl
    exact le_antisymm (le_top : b ≤ .one) hab
  · rcases ha with rfl
    rcases hb with rfl
    simp [Chain3.topFilterSet]

/-- `{1/2, 1}` is a lattice filter on `Chain3`. -/
theorem Chain3.isLatticeFilter_midFilterSet : IsLatticeFilter Chain3.midFilterSet := by
  refine ⟨Or.inr rfl, fun a b ha hab ↦ ?_, fun a b ha hb ↦ ?_⟩
  · rcases ha with rfl | rfl
    · cases b with
      | zero => exact False.elim (Chain3.not_half_le_zero hab)
      | half => exact Or.inl rfl
      | one => exact Or.inr rfl
    · exact Or.inr (le_antisymm (le_top : b ≤ .one) hab)
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (min_self _)
    · exact Or.inl (min_eq_left Chain3.half_le_one)
    · exact Or.inl (min_eq_right Chain3.half_le_one)
    · right; simp

/-- `Set.univ` is a lattice filter on `Chain3`. -/
theorem Chain3.isLatticeFilter_univFilterSet : IsLatticeFilter Chain3.univFilterSet :=
  ⟨trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- First `wBIL`-filter `{1}` on `Chain3`. -/
def Chain3.topDeductiveFilter : DeductiveFilter wBIL Chain3 :=
  latticeFilterToDeductiveFilter Chain3.topFilterSet Chain3.isLatticeFilter_topFilterSet

/-- Second `wBIL`-filter `{1/2, 1}` on `Chain3`. -/
def Chain3.midDeductiveFilter : DeductiveFilter wBIL Chain3 :=
  latticeFilterToDeductiveFilter Chain3.midFilterSet Chain3.isLatticeFilter_midFilterSet

/-- Third `wBIL`-filter `Set.univ` on `Chain3`. -/
def Chain3.univDeductiveFilter : DeductiveFilter wBIL Chain3 :=
  latticeFilterToDeductiveFilter Chain3.univFilterSet Chain3.isLatticeFilter_univFilterSet

/-- `Chain3` admits three pairwise distinct `wBIL`-deductive filters. -/
theorem Chain3.three_distinct_deductiveFilters :
    Chain3.topDeductiveFilter ≠ Chain3.midDeductiveFilter ∧
      Chain3.topDeductiveFilter ≠ Chain3.univDeductiveFilter ∧
      Chain3.midDeductiveFilter ≠ Chain3.univDeductiveFilter := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : Chain3.half ∈ Chain3.topDeductiveFilter :=
      h ▸ (Or.inl rfl : Chain3.half ∈ Chain3.midFilterSet)
    change Chain3.half = Chain3.one at hmem
    exact Chain3.noConfusion hmem
  · have hmem : Chain3.zero ∈ Chain3.topDeductiveFilter := h ▸ trivial
    change Chain3.zero = Chain3.one at hmem
    exact Chain3.noConfusion hmem
  · have hmem : Chain3.zero ∈ Chain3.midDeductiveFilter := h ▸ trivial
    rcases (hmem : Chain3.zero ∈ Chain3.midFilterSet) with h0 | h0
    · exact Chain3.noConfusion h0
    · exact Chain3.noConfusion h0

/-- Weak bi-intuitionistic logic `wBIL` is not algebraizable in any universe `w`, since any
algebraizing pair would identify the three distinct `wBIL`-filters on `Chain3` with relative
congruences of `Chain3`, which has at most two congruences. -/
theorem not_isAlgebraizable_wBIL : ¬ IsAlgebraizable.{0, 0, w} wBIL := by
  rintro ⟨K, τ, Δ, hpair⟩
  let iso := hpair.filterEquivAlgOrderIso Chain3
  let c₁ : biIntLang.Congruence Chain3 := (iso Chain3.topDeductiveFilter).1
  let c₂ : biIntLang.Congruence Chain3 := (iso Chain3.midDeductiveFilter).1
  let c₃ : biIntLang.Congruence Chain3 := (iso Chain3.univDeductiveFilter).1
  have h12 : c₁ ≠ c₂ := fun h ↦
    Chain3.three_distinct_deductiveFilters.1 (iso.injective (Subtype.ext h))
  have h13 : c₁ ≠ c₃ := fun h ↦
    Chain3.three_distinct_deductiveFilters.2.1 (iso.injective (Subtype.ext h))
  have h23 : c₂ ≠ c₃ := fun h ↦
    Chain3.three_distinct_deductiveFilters.2.2 (iso.injective (Subtype.ext h))
  have hc1 := Chain3.congruence_eq_bot_or_top c₁
  have hc2 := Chain3.congruence_eq_bot_or_top c₂
  have hc3 := Chain3.congruence_eq_bot_or_top c₃
  rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> rcases hc3 with h3 | h3
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)

end Chain3Counterexample

/-! ### 4. Equivalentiality of `wBIL` -/

section Equivalential

/-- Syntactic bi-implication `(φ → ψ) ∧ (ψ → φ)` as a `biIntLang.Term α`. -/
def termBiimp {α : Type*} (φ ψ : biIntLang.Term α) : biIntLang.Term α :=
  Functions.apply₂ andOp (Functions.apply₂ impOp φ ψ) (Functions.apply₂ impOp ψ φ)

/-- Definitional equality for `termBiimp`. -/
theorem termBiimp_def {α : Type*} (φ ψ : biIntLang.Term α) :
    termBiimp φ ψ =
      Functions.apply₂ andOp (Functions.apply₂ impOp φ ψ) (Functions.apply₂ impOp ψ φ) := by rfl

@[simp, grind =] theorem subst_termBiimp {α β : Type*} (φ ψ : biIntLang.Term α)
    (σ : α → biIntLang.Term β) :
    (termBiimp φ ψ).subst σ = termBiimp (φ.subst σ) (ψ.subst σ) := by
  simp only [termBiimp, Functions.apply₂, Term.subst]
  refine congrArg (Term.func andOp) (funext fun i ↦ ?_)
  fin_cases i
  · refine congrArg (Term.func impOp) (funext fun j ↦ ?_)
    fin_cases j <;> rfl
  · refine congrArg (Term.func impOp) (funext fun j ↦ ?_)
    fin_cases j <;> rfl

/-- Single double-negation connective `¬~ φ = (⊤ ≺ φ) → ⊥` as a `biIntLang.Term α`. -/
def termDn {α : Type*} (φ : biIntLang.Term α) : biIntLang.Term α :=
  Functions.apply₂ impOp (Functions.apply₂ exclOp (Term.func topOp finZeroElim) φ)
    (Term.func botOp finZeroElim)

/-- Definitional equality for `termDn`. -/
theorem termDn_def {α : Type*} (φ : biIntLang.Term α) :
    termDn φ =
      Functions.apply₂ impOp (Functions.apply₂ exclOp (Term.func topOp finZeroElim) φ)
        (Term.func botOp finZeroElim) := by rfl

@[simp, grind =] theorem subst_termDn {α β : Type*} (φ : biIntLang.Term α)
    (σ : α → biIntLang.Term β) :
    (termDn φ).subst σ = termDn (φ.subst σ) := by
  simp only [termDn, Functions.apply₂, Term.subst]
  refine congrArg (Term.func impOp) (funext fun i ↦ ?_)
  fin_cases i
  · refine congrArg (Term.func exclOp) (funext fun j ↦ ?_)
    fin_cases j
    · exact congrArg (Term.func topOp) (funext finZeroElim)
    · rfl
  · exact congrArg (Term.func botOp) (funext finZeroElim)

/-- Iterated double-negation `(¬~)^n φ` on `biIntLang.Term α`. -/
def termDnIter {α : Type*} : ℕ → biIntLang.Term α → biIntLang.Term α
  | 0, φ => φ
  | n + 1, φ => termDn (termDnIter n φ)

@[simp, grind =] theorem termDnIter_zero {α : Type*} (φ : biIntLang.Term α) :
    termDnIter 0 φ = φ := by rfl

@[simp, grind =] theorem termDnIter_succ {α : Type*} (n : ℕ) (φ : biIntLang.Term α) :
    termDnIter (n + 1) φ = termDn (termDnIter n φ) := by rfl

@[simp, grind =] theorem subst_termDnIter {α β : Type*} (n : ℕ) (φ : biIntLang.Term α)
    (σ : α → biIntLang.Term β) :
    (termDnIter n φ).subst σ = termDnIter n (φ.subst σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [termDnIter_succ, subst_termDn, ih]

private lemma termBiimp_eq_biimp (φ ψ : BiIntFormula) : termBiimp φ ψ = φ.biimp ψ := by rfl

private lemma termDn_eq_dn (φ : BiIntFormula) : termDn φ = φ.dn := by
  rw [termDn_def, BiIntFormula.dn_def, BiIntFormula.neg_def, BiIntFormula.wneg_def,
    BiIntFormula.imp_def, BiIntFormula.excl_def, BiIntFormula.top_def, BiIntFormula.bot_def]
  have htop : Term.func topOp finZeroElim = (Term.func topOp default : BiIntFormula) :=
    congrArg (Term.func topOp) (funext finZeroElim)
  have hbot : Term.func botOp finZeroElim = (Term.func botOp default : BiIntFormula) :=
    congrArg (Term.func botOp) (funext finZeroElim)
  rw [htop, hbot]

private lemma termDnIter_eq_dnIter (n : ℕ) (φ : BiIntFormula) :
    termDnIter n φ = BiIntFormula.dnIter n φ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [termDnIter_succ, BiIntFormula.dnIter_succ, termDn_eq_dn, ih]

/-- Infinite set of equivalence formulas `Δ(x, y) = {(¬~)^n (x ↔ y) | n ∈ ℕ}` witnessing
equivalentiality of `wBIL`. -/
def wEquivDelta : Set (biIntLang.Term (Fin 2)) :=
  Set.range fun n : ℕ ↦ termDnIter n (termBiimp (.var 0) (.var 1))

/-- Definitional equality for `wEquivDelta`. -/
theorem wEquivDelta_def :
    wEquivDelta = Set.range fun n : ℕ ↦ termDnIter n (termBiimp (.var 0) (.var 1)) := by rfl

@[simp, grind =] theorem mem_wEquivDelta_iff {δ : biIntLang.Term (Fin 2)} :
    δ ∈ wEquivDelta ↔ ∃ n : ℕ, termDnIter n (termBiimp (.var 0) (.var 1)) = δ := by rfl

/-- Membership characterization for `applyFormTrans wEquivDelta φ ψ`:
`χ ∈ Δ(φ, ψ)` iff `χ = (¬~)^n (φ ↔ ψ)` for some `n : ℕ`. -/
theorem mem_applyFormTrans_wEquivDelta_iff {φ ψ χ : BiIntFormula} :
    χ ∈ applyFormTrans wEquivDelta φ ψ ↔ ∃ n : ℕ, BiIntFormula.dnIter n (φ.biimp ψ) = χ := by
  simp only [mem_applyFormTrans_iff, mem_wEquivDelta_iff, exists_exists_eq_and, subst_termDnIter,
    subst_termBiimp, Term.subst, termBiimp_eq_biimp, termDnIter_eq_dnIter]
  exact exists_congr fun n ↦ by simp only [pairSubst_zero, pairSubst_one]

/-- Reflexivity property `(R)` for `wEquivDelta` in `wBIL`: `⊢_{wBIL} Δ(φ, φ)`. -/
theorem wBIL_equiv_refl (φ : BiIntFormula) :
    wBIL.EntailsSet ∅ (applyFormTrans wEquivDelta φ φ) := by
  intro χ hχ
  rcases mem_applyFormTrans_wEquivDelta_iff.mp hχ with ⟨n, rfl⟩
  rw [wBIL_entails_iff]
  exact wBIHPrv.dnIter_of_empty n ∅ (wBIHPrv.biimp_refl ∅ φ)

/-- Detachment property `(MP')` for `wEquivDelta` in `wBIL`: `φ, Δ(φ, ψ) ⊢_{wBIL} ψ`. -/
theorem wBIL_equiv_mp (φ ψ : BiIntFormula) :
    wBIL.entails (insert φ (applyFormTrans wEquivDelta φ ψ)) ψ := by
  rw [wBIL_entails_iff]
  have hbi : BiIntFormula.dnIter 0 (φ.biimp ψ) ∈ applyFormTrans wEquivDelta φ ψ :=
    mem_applyFormTrans_wEquivDelta_iff.mpr ⟨0, rfl⟩
  exact wBIHPrv.mp (wBIHPrv.el (Set.mem_insert _ _))
    (wBIHPrv.and_elim_left (wBIHPrv.el (Set.mem_insert_of_mem _ hbi)))

private lemma wBIHPrv_and_mono_empty {a₁ a₂ b₁ b₂ : BiIntFormula} :
    wBIHPrv ∅ ((a₁.imp a₂).imp ((b₁.imp b₂).imp ((a₁.and b₁).imp (a₂.and b₂)))) := by
  rw [← wBIHPrv.deduction_iff, ← wBIHPrv.deduction_iff, ← wBIHPrv.deduction_iff]
  have hab : wBIHPrv (insert (a₁.and b₁) (insert (b₁.imp b₂) (insert (a₁.imp a₂) ∅)))
      (a₁.and b₁) := wBIHPrv.el (Set.mem_insert _ _)
  have hb : wBIHPrv (insert (a₁.and b₁) (insert (b₁.imp b₂) (insert (a₁.imp a₂) ∅)))
      (b₁.imp b₂) := wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have ha : wBIHPrv (insert (a₁.and b₁) (insert (b₁.imp b₂) (insert (a₁.imp a₂) ∅)))
      (a₁.imp a₂) :=
    wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  exact wBIHPrv.and_intro
    (wBIHPrv.mp (wBIHPrv.and_elim_left hab) ha)
    (wBIHPrv.mp (wBIHPrv.and_elim_right hab) hb)

private lemma wBIHPrv_and_congr_empty (a₁ a₂ b₁ b₂ : BiIntFormula) :
    wBIHPrv ∅ ((a₁.biimp a₂).imp ((b₁.biimp b₂).imp ((a₁.and b₁).biimp (a₂.and b₂)))) := by
  rw [← wBIHPrv.deduction_iff, ← wBIHPrv.deduction_iff]
  have hb : wBIHPrv (insert (b₁.biimp b₂) (insert (a₁.biimp a₂) ∅)) (b₁.biimp b₂) :=
    wBIHPrv.el (Set.mem_insert _ _)
  have ha : wBIHPrv (insert (b₁.biimp b₂) (insert (a₁.biimp a₂) ∅)) (a₁.biimp a₂) :=
    wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  refine wBIHPrv.and_intro ?_ ?_
  · exact wBIHPrv.mp (wBIHPrv.and_elim_left hb)
      (wBIHPrv.mp (wBIHPrv.and_elim_left ha)
        (wBIHPrv_and_mono_empty.mono (Set.empty_subset _)))
  · exact wBIHPrv.mp (wBIHPrv.and_elim_right hb)
      (wBIHPrv.mp (wBIHPrv.and_elim_right ha)
        (wBIHPrv_and_mono_empty.mono (Set.empty_subset _)))

private lemma wBIHPrv_or_mono_empty {a₁ a₂ b₁ b₂ : BiIntFormula} :
    wBIHPrv ∅ ((a₁.imp a₂).imp ((b₁.imp b₂).imp ((a₁.or b₁).imp (a₂.or b₂)))) := by
  rw [← wBIHPrv.deduction_iff, ← wBIHPrv.deduction_iff, ← wBIHPrv.deduction_iff]
  have hab : wBIHPrv (insert (a₁.or b₁) (insert (b₁.imp b₂) (insert (a₁.imp a₂) ∅)))
      (a₁.or b₁) := wBIHPrv.el (Set.mem_insert _ _)
  have hb : wBIHPrv (insert (a₁.or b₁) (insert (b₁.imp b₂) (insert (a₁.imp a₂) ∅)))
      (b₁.imp b₂) := wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have ha : wBIHPrv (insert (a₁.or b₁) (insert (b₁.imp b₂) (insert (a₁.imp a₂) ∅)))
      (a₁.imp a₂) :=
    wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  exact wBIHPrv.or_elim hab
    (wBIHPrv.imp_trans ha (wBIHPrv.ax (.a3 a₂ b₂)))
    (wBIHPrv.imp_trans hb (wBIHPrv.ax (.a4 a₂ b₂)))

private lemma wBIHPrv_or_congr_empty (a₁ a₂ b₁ b₂ : BiIntFormula) :
    wBIHPrv ∅ ((a₁.biimp a₂).imp ((b₁.biimp b₂).imp ((a₁.or b₁).biimp (a₂.or b₂)))) := by
  rw [← wBIHPrv.deduction_iff, ← wBIHPrv.deduction_iff]
  have hb : wBIHPrv (insert (b₁.biimp b₂) (insert (a₁.biimp a₂) ∅)) (b₁.biimp b₂) :=
    wBIHPrv.el (Set.mem_insert _ _)
  have ha : wBIHPrv (insert (b₁.biimp b₂) (insert (a₁.biimp a₂) ∅)) (a₁.biimp a₂) :=
    wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  refine wBIHPrv.and_intro ?_ ?_
  · exact wBIHPrv.mp (wBIHPrv.and_elim_left hb)
      (wBIHPrv.mp (wBIHPrv.and_elim_left ha)
        (wBIHPrv_or_mono_empty.mono (Set.empty_subset _)))
  · exact wBIHPrv.mp (wBIHPrv.and_elim_right hb)
      (wBIHPrv.mp (wBIHPrv.and_elim_right ha)
        (wBIHPrv_or_mono_empty.mono (Set.empty_subset _)))

private lemma wBIHPrv_imp_congr_empty (a₁ a₂ b₁ b₂ : BiIntFormula) :
    wBIHPrv ∅ ((a₁.biimp a₂).imp ((b₁.biimp b₂).imp ((a₁.imp b₁).biimp (a₂.imp b₂)))) := by
  rw [← wBIHPrv.deduction_iff, ← wBIHPrv.deduction_iff]
  exact wBIHPrv.imp_congr (wBIHPrv.el (by simp)) (wBIHPrv.el (by simp))

private lemma wBIHPrv_dn_excl_congr_empty (a₁ a₂ b₁ b₂ : BiIntFormula) :
    wBIHPrv ∅ ((a₁.biimp a₂).dn.imp ((b₁.biimp b₂).dn.imp ((a₁.excl b₁).biimp (a₂.excl b₂)))) := by
  rw [wBIHPrv_iff_locConseq.{0}]
  intro M w _
  simp only [KripkeModel.forces_imp, KripkeModel.forces_biimp]
  intro v _ hva v' hvv' hvb u hv'u
  have hda := (KripkeModel.forces_dn M v' (a₁.biimp a₂)).mp (hva.mono hvv')
  have hdb := (KripkeModel.forces_dn M v' (b₁.biimp b₂)).mp hvb
  simp only [KripkeModel.forces_excl]
  refine ⟨fun ⟨z, hzu, hza, hzb⟩ ↦ ?_, fun ⟨z, hzu, hza, hzb⟩ ↦ ?_⟩
  · have ha_eq := (KripkeModel.forces_biimp M z a₁ a₂).mp (hda u z hv'u hzu) z le_rfl
    have hb_eq := (KripkeModel.forces_biimp M z b₁ b₂).mp (hdb u z hv'u hzu) z le_rfl
    exact ⟨z, hzu, ha_eq.mp hza, fun h ↦ hzb (hb_eq.mpr h)⟩
  · have ha_eq := (KripkeModel.forces_biimp M z a₁ a₂).mp (hda u z hv'u hzu) z le_rfl
    have hb_eq := (KripkeModel.forces_biimp M z b₁ b₂).mp (hdb u z hv'u hzu) z le_rfl
    exact ⟨z, hzu, ha_eq.mpr hza, fun h ↦ hzb (hb_eq.mp h)⟩

private lemma wBIHPrv_func_top_eq (xs : Fin 0 → BiIntFormula) :
    Term.func topOp xs = BiIntFormula.top := by
  rw [BiIntFormula.top_def]
  exact congrArg (Term.func topOp) (funext finZeroElim)

private lemma wBIHPrv_func_bot_eq (xs : Fin 0 → BiIntFormula) :
    Term.func botOp xs = BiIntFormula.bot := by
  rw [BiIntFormula.bot_def]
  exact congrArg (Term.func botOp) (funext finZeroElim)

private lemma wBIHPrv_func_and_eq (xs : Fin 2 → BiIntFormula) :
    Term.func andOp xs = (xs 0).and (xs 1) := by
  rw [BiIntFormula.and_def, Functions.apply₂]
  exact congrArg (Term.func andOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))

private lemma wBIHPrv_func_or_eq (xs : Fin 2 → BiIntFormula) :
    Term.func orOp xs = (xs 0).or (xs 1) := by
  rw [BiIntFormula.or_def, Functions.apply₂]
  exact congrArg (Term.func orOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))

private lemma wBIHPrv_func_imp_eq (xs : Fin 2 → BiIntFormula) :
    Term.func impOp xs = (xs 0).imp (xs 1) := by
  rw [BiIntFormula.imp_def, Functions.apply₂]
  exact congrArg (Term.func impOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))

private lemma wBIHPrv_func_excl_eq (xs : Fin 2 → BiIntFormula) :
    Term.func exclOp xs = (xs 0).excl (xs 1) := by
  rw [BiIntFormula.excl_def, Functions.apply₂]
  exact congrArg (Term.func exclOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))

private lemma wBIHPrv_dnIter_binary_step {Γ : Set BiIntFormula} {φ₁ φ₂ χ₁ χ₂ : BiIntFormula}
    (n : ℕ) (h1 : wBIHPrv Γ (BiIntFormula.dnIter n φ₁))
    (h2 : wBIHPrv Γ (BiIntFormula.dnIter n φ₂))
    (himpl : wBIHPrv ∅ (φ₁.imp (φ₂.imp (χ₁.biimp χ₂)))) :
    wBIHPrv Γ (BiIntFormula.dnIter n (χ₁.biimp χ₂)) := by
  have hdn : wBIHPrv Γ (BiIntFormula.dnIter n (φ₁.imp (φ₂.imp (χ₁.biimp χ₂)))) :=
    wBIHPrv.dnIter_of_empty n Γ himpl
  have hstep1 := wBIHPrv.mp hdn (wBIHPrv.dnIter_imp_distrib Γ φ₁ (φ₂.imp (χ₁.biimp χ₂)) n)
  have hstep2 := wBIHPrv.mp h1 hstep1
  have hstep3 := wBIHPrv.mp hstep2 (wBIHPrv.dnIter_imp_distrib Γ φ₂ (χ₁.biimp χ₂) n)
  exact wBIHPrv.mp h2 hstep3

/-- Replacement property `(Re)` for `wEquivDelta` in `wBIL` across all `biIntLang` function
symbols (including exclusion `≺`). -/
theorem wBIL_equiv_re {n : ℕ} (f : biIntLang.Functions n) (xs ys : Fin n → BiIntFormula) :
    wBIL.EntailsSet (⋃ i : Fin n, applyFormTrans wEquivDelta (xs i) (ys i))
      (applyFormTrans wEquivDelta (.func f xs) (.func f ys)) := by
  intro χ hχ
  rcases mem_applyFormTrans_wEquivDelta_iff.mp hχ with ⟨k, rfl⟩
  rw [wBIL_entails_iff]
  let Γ : Set BiIntFormula := ⋃ i : Fin n, applyFormTrans wEquivDelta (xs i) (ys i)
  cases f with
  | top =>
    rw [wBIHPrv_func_top_eq, wBIHPrv_func_top_eq]
    exact wBIHPrv.dnIter_of_empty k Γ (wBIHPrv.biimp_refl ∅ _)
  | bot =>
    rw [wBIHPrv_func_bot_eq, wBIHPrv_func_bot_eq]
    exact wBIHPrv.dnIter_of_empty k Γ (wBIHPrv.biimp_refl ∅ _)
  | and =>
    rw [wBIHPrv_func_and_eq, wBIHPrv_func_and_eq]
    have h0 : wBIHPrv Γ (BiIntFormula.dnIter k ((xs 0).biimp (ys 0))) :=
      wBIHPrv.el (Set.mem_iUnion.mpr ⟨0, mem_applyFormTrans_wEquivDelta_iff.mpr ⟨k, rfl⟩⟩)
    have h1 : wBIHPrv Γ (BiIntFormula.dnIter k ((xs 1).biimp (ys 1))) :=
      wBIHPrv.el (Set.mem_iUnion.mpr ⟨1, mem_applyFormTrans_wEquivDelta_iff.mpr ⟨k, rfl⟩⟩)
    exact wBIHPrv_dnIter_binary_step k h0 h1 (wBIHPrv_and_congr_empty (xs 0) (ys 0) (xs 1) (ys 1))
  | or =>
    rw [wBIHPrv_func_or_eq, wBIHPrv_func_or_eq]
    have h0 : wBIHPrv Γ (BiIntFormula.dnIter k ((xs 0).biimp (ys 0))) :=
      wBIHPrv.el (Set.mem_iUnion.mpr ⟨0, mem_applyFormTrans_wEquivDelta_iff.mpr ⟨k, rfl⟩⟩)
    have h1 : wBIHPrv Γ (BiIntFormula.dnIter k ((xs 1).biimp (ys 1))) :=
      wBIHPrv.el (Set.mem_iUnion.mpr ⟨1, mem_applyFormTrans_wEquivDelta_iff.mpr ⟨k, rfl⟩⟩)
    exact wBIHPrv_dnIter_binary_step k h0 h1 (wBIHPrv_or_congr_empty (xs 0) (ys 0) (xs 1) (ys 1))
  | imp =>
    rw [wBIHPrv_func_imp_eq, wBIHPrv_func_imp_eq]
    have h0 : wBIHPrv Γ (BiIntFormula.dnIter k ((xs 0).biimp (ys 0))) :=
      wBIHPrv.el (Set.mem_iUnion.mpr ⟨0, mem_applyFormTrans_wEquivDelta_iff.mpr ⟨k, rfl⟩⟩)
    have h1 : wBIHPrv Γ (BiIntFormula.dnIter k ((xs 1).biimp (ys 1))) :=
      wBIHPrv.el (Set.mem_iUnion.mpr ⟨1, mem_applyFormTrans_wEquivDelta_iff.mpr ⟨k, rfl⟩⟩)
    exact wBIHPrv_dnIter_binary_step k h0 h1 (wBIHPrv_imp_congr_empty (xs 0) (ys 0) (xs 1) (ys 1))
  | excl =>
    rw [wBIHPrv_func_excl_eq, wBIHPrv_func_excl_eq]
    have h0 : wBIHPrv Γ (BiIntFormula.dnIter k ((xs 0).biimp (ys 0)).dn) := by
      rw [BiIntFormula.dnIter_dn]
      exact wBIHPrv.el (Set.mem_iUnion.mpr ⟨0, mem_applyFormTrans_wEquivDelta_iff.mpr ⟨k + 1, rfl⟩⟩)
    have h1 : wBIHPrv Γ (BiIntFormula.dnIter k ((xs 1).biimp (ys 1)).dn) := by
      rw [BiIntFormula.dnIter_dn]
      exact wBIHPrv.el (Set.mem_iUnion.mpr ⟨1, mem_applyFormTrans_wEquivDelta_iff.mpr ⟨k + 1, rfl⟩⟩)
    exact wBIHPrv_dnIter_binary_step k h0 h1
      (wBIHPrv_dn_excl_congr_empty (xs 0) (ys 0) (xs 1) (ys 1))

/-- `wEquivDelta` is a set of congruence formulas for `wBIL`. -/
theorem isCongruenceFormulas_wEquivDelta : IsCongruenceFormulas wBIL wEquivDelta := by
  refine ⟨⟨wBIL_equiv_refl (.var 0), wBIL_equiv_mp (.var 0) (.var 1)⟩, ?_⟩
  intro n f xs ys
  exact wBIL_equiv_re f xs ys

/-- Weak bi-intuitionistic logic `wBIL` is equivalential. -/
theorem isEquivalential_wBIL : IsEquivalential wBIL :=
  ⟨wEquivDelta, isCongruenceFormulas_wEquivDelta⟩

end Equivalential

/-! ### 5. Non-Finite Equivalentiality of `wBIL` -/

section NonFinitelyEquivalential

/-- Any congruence-formula set `Δ` for a finitary, finitely equivalential logic `S` admits a
finite subset `Δ' ⊆ Δ` pointwise interderivable with `Δ` that is itself a set of congruence
formulas for `S`. -/
theorem equiv_multiple_congruence {L : Language.{u, v}} {S : SententialLogic L}
    (hfin : S.IsFinitary) (hfeq : IsFinitelyEquivalential S)
    {Δ : Set (L.Term (Fin 2))} (hΔ : IsCongruenceFormulas S Δ) :
    ∃ Δ' ⊆ Δ, Δ'.Finite ∧
      (∀ φ ψ, S.Interderivable (applyFormTrans Δ' φ ψ) (applyFormTrans Δ φ ψ)) ∧
      IsCongruenceFormulas S Δ' :=
  hfeq.exists_finite_subset_congruenceFormulas hfin hΔ

/-- World type of the `(2n + 3)`-element zigzag ladder Kripke model. -/
@[ext]
structure LadderWorld (n : ℕ) : Type where
  /-- Index `0, 1, ..., 2n + 2` in the zigzag chain. -/
  toFin : Fin (2 * n + 3)

/-- Zigzag preorder on `LadderWorld n`: `i ≤ j` iff `i = j` or `i` is even with `j = i ± 1`. -/
instance instPreorderLadderWorld (n : ℕ) : Preorder (LadderWorld n) where
  le u v := u = v ∨
    (u.toFin.val % 2 = 0 ∧ (v.toFin.val = u.toFin.val + 1 ∨ u.toFin.val = v.toFin.val + 1))
  le_refl u := Or.inl rfl
  le_trans u v w huv hvw := by
    rcases huv with rfl | ⟨hu_even, huv⟩
    · exact hvw
    · rcases hvw with rfl | ⟨hv_even, _⟩
      · exact Or.inr ⟨hu_even, huv⟩
      · omega

@[simp, grind =] theorem LadderWorld.le_iff {n : ℕ} {u v : LadderWorld n} :
    u ≤ v ↔ u = v ∨
      (u.toFin.val % 2 = 0 ∧ (v.toFin.val = u.toFin.val + 1 ∨ u.toFin.val = v.toFin.val + 1)) := by
  rfl

/-- Persistence of the valuation in `ladderModel n`: variable `0` holds everywhere and variables
`p ≠ 0` hold below `2n + 2`, which is closed upward under `LadderWorld.le_iff`. -/
theorem ladderVal_mono (n : ℕ) (p : ℕ) {u v : LadderWorld n} (hle : u ≤ v)
    (hu : u ∈ {w : LadderWorld n | p = 0 ∨ w.toFin.val < 2 * n + 2}) :
    v ∈ {w : LadderWorld n | p = 0 ∨ w.toFin.val < 2 * n + 2} := by
  simp only [Set.mem_ofPred_eq] at hu ⊢
  rcases hu with rfl | hu
  · exact Or.inl rfl
  · right
    rcases (LadderWorld.le_iff.mp hle) with rfl | ⟨_, huv⟩
    · exact hu
    · have hv_lt := v.toFin.isLt
      omega

/-- Zigzag ladder Kripke model `ladderModel n` on `2n + 3` worlds (`0` to `2n + 2`): variable `0`
(`x₁`) holds everywhere, while all other variables (`x₂, y₁, y₂`) hold on `{k | k < 2n + 2}`. -/
@[expose] def ladderModel (n : ℕ) : KripkeModel.{0} where
  World := LadderWorld n
  val p := ⟨{w : LadderWorld n | p = 0 ∨ w.toFin.val < 2 * n + 2},
    fun _ _ hle hu ↦ ladderVal_mono n p hle hu⟩

/-- Definitional equality for `ladderModel`. -/
theorem ladderModel_def (n : ℕ) :
    ladderModel n =
      KripkeModel.mkOfMono (World := LadderWorld n)
        (fun p ↦ {w : LadderWorld n | p = 0 ∨ w.toFin.val < 2 * n + 2})
        (ladderVal_mono n) := by rfl

@[simp, grind =] theorem mem_ladderModel_val (n p : ℕ) (w : (ladderModel n).World) :
    w ∈ (ladderModel n).val p ↔ (p = 0 ∨ w.toFin.val < 2 * n + 2) := by rfl

private lemma ladderModel_zigzag_step_le {n : ℕ} {u v : (ladderModel n).World}
    (h : (ladderModel n).zigzag u v) : v.toFin.val ≤ u.toFin.val + 2 := by
  rcases h with ⟨z, huz, hvz⟩
  rcases LadderWorld.le_iff.mp huz with rfl | ⟨_, huz'⟩ <;>
    rcases LadderWorld.le_iff.mp hvz with rfl | ⟨_, hvz'⟩ <;> omega

private lemma ladderModel_zigzagIter_le_aux (n k : ℕ) :
    ∀ u w : (ladderModel n).World, (ladderModel n).zigzagIter k u w →
      w.toFin.val ≤ u.toFin.val + 2 * k := by
  induction k with
  | zero =>
    intro u w h
    rw [KripkeModel.zigzagIter_zero] at h
    subst h
    simp
  | succ k ih =>
    intro u w h
    rcases (KripkeModel.zigzagIter_succ (ladderModel n) k u w).mp h with ⟨z, huz, hzw⟩
    have h1 := ladderModel_zigzag_step_le huz
    have h2 := ih z w hzw
    omega

/-- Every `k`-step zig-zag neighbor of `0` in `ladderModel n` has coordinate at most `2 * k`. -/
theorem ladderModel_zigzagIter_le (n k : ℕ) (w : (ladderModel n).World)
    (h : (ladderModel n).zigzagIter k ⟨⟨0, by omega⟩⟩ w) : w.toFin.val ≤ 2 * k := by
  simpa using ladderModel_zigzagIter_le_aux n k ⟨⟨0, by omega⟩⟩ w h

private lemma ladderModel_zigzag_two_mul {n m : ℕ} (hm : m < n) :
    (ladderModel n).zigzag ⟨⟨2 * m, by omega⟩⟩ ⟨⟨2 * (m + 1), by omega⟩⟩ := by
  refine ⟨⟨2 * m + 1, by omega⟩, ?_, ?_⟩
  · exact Or.inr ⟨by simp, Or.inl (by simp)⟩
  · exact Or.inr ⟨by simp, Or.inr (by simp; omega)⟩

/-- World `2 * k` is `k`-step zig-zag reachable from `0` in `ladderModel n` for all `k ≤ n`. -/
theorem ladderModel_zigzagIter_two_mul (n k : ℕ) (hk : k ≤ n) :
    (ladderModel n).zigzagIter k ⟨⟨0, by omega⟩⟩ ⟨⟨2 * k, by omega⟩⟩ := by
  induction k with
  | zero => exact KripkeModel.zigzagIter.refl _ _ _
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hk_lt : k < n := hk
    exact (ih hk_le).snoc (ladderModel_zigzag_two_mul hk_lt)

/-- For all `k ≤ n`, world `0` of `ladderModel n` forces `(¬~)^k (x₁ ↔ x₂)`. -/
theorem ladderModel_forces_dnIter_x (n k : ℕ) (hk : k ≤ n) :
    (ladderModel n).forces ⟨⟨0, by omega⟩⟩
      (BiIntFormula.dnIter k ((BiIntFormula.var 0).biimp (BiIntFormula.var 1))) := by
  let w₀ : (ladderModel n).World := ⟨⟨0, by omega⟩⟩
  change (ladderModel n).forces w₀ _
  rw [KripkeModel.forces_dnIter_iff]
  intro v hv
  have hv_le := ladderModel_zigzagIter_le n k v hv
  rw [KripkeModel.forces_biimp]
  intro u hvu
  have hu_lt : u.toFin.val < 2 * n + 2 := by
    rcases LadderWorld.le_iff.mp hvu with rfl | ⟨_, hvu'⟩ <;> omega
  simp [KripkeModel.forces_var, hu_lt]

/-- For all `k : ℕ`, world `0` of `ladderModel n` forces `(¬~)^k (y₁ ↔ y₂)`. -/
theorem ladderModel_forces_dnIter_y (n k : ℕ) :
    (ladderModel n).forces ⟨⟨0, by omega⟩⟩
      (BiIntFormula.dnIter k ((BiIntFormula.var 2).biimp (BiIntFormula.var 3))) := by
  let w₀ : (ladderModel n).World := ⟨⟨0, by omega⟩⟩
  change (ladderModel n).forces w₀ _
  rw [KripkeModel.forces_dnIter_iff]
  intro v _
  rw [KripkeModel.forces_biimp]
  intro u _
  simp [KripkeModel.forces_var]

/-- World `0` of `ladderModel n` fails to force `(¬~)^n ((x₁ ≺ y₁) ↔ (x₂ ≺ y₂))`. -/
theorem ladderModel_not_forces_dnIter_excl (n : ℕ) :
    ¬ (ladderModel n).forces ⟨⟨0, by omega⟩⟩
      (BiIntFormula.dnIter n
        (((BiIntFormula.var 0).excl (BiIntFormula.var 2)).biimp
          ((BiIntFormula.var 1).excl (BiIntFormula.var 3)))) := by
  let w₀ : (ladderModel n).World := ⟨⟨0, by omega⟩⟩
  let w₂ : (ladderModel n).World := ⟨⟨2 * n, by omega⟩⟩
  let w₂' : (ladderModel n).World := ⟨⟨2 * n + 1, by omega⟩⟩
  let w₂'' : (ladderModel n).World := ⟨⟨2 * n + 2, by omega⟩⟩
  change ¬ (ladderModel n).forces w₀ _
  rw [KripkeModel.forces_dnIter_iff]
  intro h
  have h2n := h w₂ (ladderModel_zigzagIter_two_mul n n le_rfl)
  rw [KripkeModel.forces_biimp] at h2n
  have hle : w₂ ≤ w₂' := Or.inr ⟨by dsimp [w₂]; omega, Or.inl (by dsimp [w₂, w₂'])⟩
  have h2n1 := h2n w₂' hle
  have hleft : (ladderModel n).forces w₂'
      ((BiIntFormula.var 0).excl (BiIntFormula.var 2)) := by
    rw [KripkeModel.forces_excl]
    refine ⟨w₂'', Or.inr ⟨by dsimp [w₂'']; omega, Or.inr (by dsimp [w₂', w₂''])⟩, ?_, ?_⟩
    · simp [KripkeModel.forces_var]
    · simp only [KripkeModel.forces_var, mem_ladderModel_val, not_or]
      refine ⟨by decide, ?_⟩
      dsimp [w₂'']
      omega
  have hright := h2n1.mp hleft
  rw [KripkeModel.forces_excl] at hright
  rcases hright with ⟨u, _, hu1, hu3⟩
  simp only [KripkeModel.forces_var, mem_ladderModel_val] at hu1 hu3
  rcases hu1 with h10 | hult
  · omega
  · exact hu3 (Or.inr hult)

/-- The empty set `∅` is not a set of congruence formulas for `wBIL` (since `p ⊬_{wBIL} q`). -/
theorem not_isCongruenceFormulas_wBIL_empty : ¬ IsCongruenceFormulas wBIL ∅ := by
  intro h
  have hmp : wBIHPrv (insert (BiIntFormula.var 0) ∅) (BiIntFormula.var 1) := by
    have h' := h.1.2
    simp only [applyFormTrans_empty] at h'
    exact (wBIL_entails_iff _ _).mp h'
  let M : KripkeModel.{0} :=
    { World := Unit
      val p := ⟨if p = 0 then Set.univ else ∅, fun _ _ _ hu ↦ hu⟩ }
  have hloc := hmp.locConseq M () fun γ hγ ↦ by
    rcases Set.mem_insert_iff.mp hγ with rfl | h0
    · simp [M]
    · exact False.elim h0
  simp [M] at hloc

private lemma wEquivDelta_term_injOn :
    Function.Injective (fun k : ℕ ↦ termDnIter k (termBiimp (.var 0) (.var 1) :
      biIntLang.Term (Fin 2))) := by
  intro k₁ k₂ h
  have hsub := congrArg
    (fun t : biIntLang.Term (Fin 2) ↦ t.subst (pairSubst (BiIntFormula.var 0) (BiIntFormula.var 1)))
    h
  simp only [subst_termDnIter, subst_termBiimp, Term.subst, pairSubst_zero, pairSubst_one,
    termBiimp_eq_biimp, termDnIter_eq_dnIter] at hsub
  have hdepth := congrArg BiIntFormula.biDepth hsub
  simp only [BiIntFormula.biDepth_dnIter] at hdepth
  omega

/-- Weak bi-intuitionistic logic `wBIL` is not finitely equivalential. -/
theorem not_isFinitelyEquivalential_wBIL : ¬ IsFinitelyEquivalential wBIL := by
  intro hfeq
  obtain ⟨Δ', hΔ'sub, hΔ'fin, _, hΔ'cong⟩ :=
    equiv_multiple_congruence isFinitary_wBIL hfeq isCongruenceFormulas_wEquivDelta
  have hΔ'ne : Δ'.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact not_isCongruenceFormulas_wBIL_empty hΔ'cong
  let f : ℕ → biIntLang.Term (Fin 2) :=
    fun k ↦ termDnIter k (termBiimp (.var 0) (.var 1))
  let I : Set ℕ := f ⁻¹' Δ'
  have hIfin : I.Finite := hΔ'fin.preimage (wEquivDelta_term_injOn.injOn)
  have hIne : I.Nonempty := by
    rcases hΔ'ne with ⟨δ, hδ⟩
    rcases mem_wEquivDelta_iff.mp (hΔ'sub hδ) with ⟨k, rfl⟩
    exact ⟨k, hδ⟩
  have hI_fs_ne : hIfin.toFinset.Nonempty := by
    rcases hIne with ⟨k, hk⟩
    exact ⟨k, hIfin.mem_toFinset.mpr hk⟩
  let n : ℕ := hIfin.toFinset.max' hI_fs_ne
  have hn_mem : f n ∈ Δ' := hIfin.mem_toFinset.mp (Finset.max'_mem _ hI_fs_ne)
  have hn_max : ∀ k : ℕ, f k ∈ Δ' → k ≤ n := fun k hk ↦
    Finset.le_max' _ k (hIfin.mem_toFinset.mpr hk)
  let xs : Fin 2 → BiIntFormula := ![BiIntFormula.var 0, BiIntFormula.var 2]
  let ys : Fin 2 → BiIntFormula := ![BiIntFormula.var 1, BiIntFormula.var 3]
  have hre := hΔ'cong.2 exclOp xs ys
  have hconcl_mem : BiIntFormula.dnIter n (((BiIntFormula.var 0).excl (BiIntFormula.var 2)).biimp
      ((BiIntFormula.var 1).excl (BiIntFormula.var 3))) ∈
      applyFormTrans Δ' (.func exclOp xs) (.func exclOp ys) := by
    refine mem_applyFormTrans_iff.mpr ⟨f n, hn_mem, ?_⟩
    rw [wBIHPrv_func_excl_eq, wBIHPrv_func_excl_eq]
    simp only [f, subst_termDnIter, subst_termBiimp, Term.subst, pairSubst_zero, pairSubst_one,
      termBiimp_eq_biimp, termDnIter_eq_dnIter, xs, ys, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hprv : wBIHPrv (⋃ i : Fin 2, applyFormTrans Δ' (xs i) (ys i))
      (BiIntFormula.dnIter n (((BiIntFormula.var 0).excl (BiIntFormula.var 2)).biimp
        ((BiIntFormula.var 1).excl (BiIntFormula.var 3)))) :=
    (wBIL_entails_iff _ _).mp (hre _ hconcl_mem)
  have hforce : (ladderModel n).forces ⟨⟨0, by omega⟩⟩
      (BiIntFormula.dnIter n (((BiIntFormula.var 0).excl (BiIntFormula.var 2)).biimp
        ((BiIntFormula.var 1).excl (BiIntFormula.var 3)))) := by
    refine hprv.locConseq (ladderModel n) ⟨⟨0, by omega⟩⟩ fun γ hγ ↦ ?_
    rcases Set.mem_iUnion.mp hγ with ⟨i, hi⟩
    rcases mem_applyFormTrans_iff.mp hi with ⟨δ, hδ, rfl⟩
    rcases mem_wEquivDelta_iff.mp (hΔ'sub hδ) with ⟨k, rfl⟩
    have hkn : k ≤ n := hn_max k hδ
    simp only [subst_termDnIter, subst_termBiimp, Term.subst, pairSubst_zero, pairSubst_one,
      termBiimp_eq_biimp, termDnIter_eq_dnIter]
    fin_cases i
    · exact ladderModel_forces_dnIter_x n k hkn
    · exact ladderModel_forces_dnIter_y n k
  exact ladderModel_not_forces_dnIter_excl n hforce

end NonFinitelyEquivalential

end Papers.arxiv_2503_17159
