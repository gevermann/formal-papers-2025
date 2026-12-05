module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, German Mejia,
   "Effects of the Strict-Tolerant Approach on Intuitionistic and Minimal Logic",
   arXiv:2509.10322, https://arxiv.org/abs/2509.10322. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10322.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Heyting.Regular
import Mathlib.Order.PrimeIdeal
import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Generalized Glivenko's Theorem and Its Failure in Minimal Logic

This module formalizes Lemma 4.1 (Generalized Glivenko's Theorem), its consequence for negated
conclusions (Section 4, p. 8), Lemma 4.2, and Corollary 4.3 of Victor Barroso-Nascimento and
German Mejia, *Effects of the Strict-Tolerant Approach on Intuitionistic and Minimal Logic*
(`arXiv:2509.10322`).

Lemma 4.1 is proved directly semantically for arbitrary (possibly infinite) premise sets `Γ` and
arbitrary Kripke models via the double-negation Boolean algebra `Heyting.Regular` of the Heyting
algebra of upward-closed subsets of the cone above a world, together with a maximal (prime) ideal
from Zorn's lemma (`Order.Ideal.IsProper.exists_le_maximal`), under standard Lean axioms.

## Main results

- `glivenko_generalized`: Lemma 4.1 — `Γ ⊨_c A` implies `Γ ⊨_i ¬¬A`.
- `classicalEntails_neg_iff_intuitionisticEntails_neg`: Glivenko's second theorem (generalized) —
  `Γ ⊨_c ¬A ↔ Γ ⊨_i ¬A`.
- `glivenkoCountermodel`, `classicalEntails_exFalso_instance`, `not_minimalEntails_dneg_exFalso`,
  and `not_stMinimalEntails_exFalso`: the paper's two-world minimal countermodel on
  `¬a → (a → b)` for distinct atoms `a ≠ b`.
- `exists_classicalEntails_not_minimalEntails_dneg`: Lemma 4.2 (under `[Nonempty Atom]`).
- `exists_set_classicalEntails_not_minimalEntails_dneg`: Corollary 4.3 (under `[Nonempty Atom]`).
-/

public section

namespace Papers.arxiv_2509_10322

open Cslib.Logic.PL

universe u

section GlivenkoIntuitionistic

variable {Atom : Type u}

/-- Worlds accessible from a fixed base world `w₁` in an interpretation `I`. -/
private structure ConeWorld (I : Interpretation Atom) (w₁ : I.World) : Type u where
  val : I.World
  rel : I.rel w₁ val

private local instance instPreorderConeWorld (I : Interpretation Atom) (w₁ : I.World) :
    Preorder (ConeWorld I w₁) where
  le u v := I.rel u.val v.val
  le_refl u := I.refl u.val
  le_trans _ _ _ := I.trans

/-- The Heyting algebra of upward-closed sets on the cone above `w₁` ordered by `⊆`. -/
private abbrev ConeAlg (I : Interpretation Atom) (w₁ : I.World) : Type u :=
  (UpperSet (ConeWorld I w₁))ᵒᵈ

private def truthSet (I : Interpretation Atom) (hI : I.IsMinimal) (w₁ : I.World)
    (A : Formula Atom) : ConeAlg I w₁ :=
  OrderDual.toDual
    ⟨{u : ConeWorld I w₁ | I.forces u.val A},
      fun _ _ hR hF ↦ hI.forces_of_rel hR hF⟩

private theorem le_iff_subset_ofDual {I : Interpretation Atom} {w₁ : I.World}
    {x y : ConeAlg I w₁} :
    x ≤ y ↔ ((OrderDual.ofDual x : UpperSet (ConeWorld I w₁)) : Set (ConeWorld I w₁)) ⊆
      (OrderDual.ofDual y : UpperSet (ConeWorld I w₁)) :=
  UpperSet.coe_subset_coe.symm

private theorem ext_ofDual {I : Interpretation Atom} {w₁ : I.World}
    {x y : ConeAlg I w₁}
    (h : ∀ u : ConeWorld I w₁, u ∈ OrderDual.ofDual x ↔ u ∈ OrderDual.ofDual y) :
    x = y := by
  apply OrderDual.ofDual.injective
  ext u
  exact h u

private theorem truthSet_falsum (I : Interpretation Atom) (hI : I.IsIntuitionistic)
    (w₁ : I.World) :
    truthSet I hI.isMinimal w₁ .falsum = ⊥ := by
  apply ext_ofDual
  intro u
  change I.botVal u.val ↔ u ∈ (⊤ : UpperSet (ConeWorld I w₁))
  simp only [UpperSet.notMem_top, iff_false]
  exact hI.not_botVal u.val

private theorem truthSet_and (I : Interpretation Atom) (hI : I.IsMinimal) (w₁ : I.World)
    (A B : Formula Atom) :
    truthSet I hI w₁ (.and A B) = truthSet I hI w₁ A ⊓ truthSet I hI w₁ B := by
  apply ext_ofDual
  intro u
  change I.forces u.val A ∧ I.forces u.val B ↔
    u ∈ OrderDual.ofDual (truthSet I hI w₁ A) ⊔ OrderDual.ofDual (truthSet I hI w₁ B)
  rw [UpperSet.mem_sup_iff]
  exact Iff.rfl

private theorem truthSet_or (I : Interpretation Atom) (hI : I.IsMinimal) (w₁ : I.World)
    (A B : Formula Atom) :
    truthSet I hI w₁ (.or A B) = truthSet I hI w₁ A ⊔ truthSet I hI w₁ B := by
  apply ext_ofDual
  intro u
  change I.forces u.val A ∨ I.forces u.val B ↔
    u ∈ OrderDual.ofDual (truthSet I hI w₁ A) ⊓ OrderDual.ofDual (truthSet I hI w₁ B)
  rw [UpperSet.mem_inf_iff]
  exact Iff.rfl

private theorem truthSet_imp (I : Interpretation Atom) (hI : I.IsMinimal) (w₁ : I.World)
    (A B : Formula Atom) :
    truthSet I hI w₁ (.imp A B) = truthSet I hI w₁ A ⇨ truthSet I hI w₁ B := by
  apply le_antisymm
  · rw [le_himp_iff, le_iff_subset_ofDual]
    intro u hu
    have hu' : u ∈ OrderDual.ofDual (truthSet I hI w₁ (.imp A B)) ∧
        u ∈ OrderDual.ofDual (truthSet I hI w₁ A) :=
      UpperSet.mem_sup_iff.mp hu
    exact hu'.1 u.val (I.refl u.val) hu'.2
  · rw [le_iff_subset_ofDual]
    intro u hu w' hR hA
    let v : ConeWorld I w₁ := ⟨w', I.trans u.rel hR⟩
    have hvImp : v ∈ OrderDual.ofDual (truthSet I hI w₁ A ⇨ truthSet I hI w₁ B) :=
      (OrderDual.ofDual (truthSet I hI w₁ A ⇨ truthSet I hI w₁ B)).upper hR hu
    have hvInf : v ∈ OrderDual.ofDual
        ((truthSet I hI w₁ A ⇨ truthSet I hI w₁ B) ⊓ truthSet I hI w₁ A) :=
      UpperSet.mem_sup_iff.mpr ⟨hvImp, hA⟩
    exact (le_iff_subset_ofDual.mp (himp_inf_le (a := truthSet I hI w₁ A)
      (b := truthSet I hI w₁ B))) hvInf

private theorem toRegular_bot {α : Type*} [HeytingAlgebra α] :
    Heyting.Regular.toRegular (⊥ : α) = ⊥ := by
  apply Heyting.Regular.coe_injective
  simp only [Heyting.Regular.coe_toRegular, Heyting.Regular.coe_bot, compl_bot, compl_top]

private theorem toRegular_top {α : Type*} [HeytingAlgebra α] :
    Heyting.Regular.toRegular (⊤ : α) = ⊤ := by
  apply Heyting.Regular.coe_injective
  simp only [Heyting.Regular.coe_toRegular, Heyting.Regular.coe_top, compl_top, compl_bot]

private theorem toRegular_inf {α : Type*} [HeytingAlgebra α] (a b : α) :
    Heyting.Regular.toRegular (a ⊓ b) =
      Heyting.Regular.toRegular a ⊓ Heyting.Regular.toRegular b := by
  apply Heyting.Regular.coe_injective
  simp only [Heyting.Regular.coe_toRegular, Heyting.Regular.coe_inf, compl_compl_inf_distrib]

private theorem toRegular_sup {α : Type*} [HeytingAlgebra α] (a b : α) :
    Heyting.Regular.toRegular (a ⊔ b) =
      Heyting.Regular.toRegular a ⊔ Heyting.Regular.toRegular b :=
  Heyting.Regular.gi.gc.l_sup

private theorem toRegular_himp {α : Type*} [HeytingAlgebra α] (a b : α) :
    Heyting.Regular.toRegular (a ⇨ b) =
      Heyting.Regular.toRegular a ⇨ Heyting.Regular.toRegular b := by
  apply Heyting.Regular.coe_injective
  simp only [Heyting.Regular.coe_toRegular, Heyting.Regular.coe_himp, compl_compl_himp_distrib]

private theorem boolEval_iff_notMem_primeIdeal (I : Interpretation Atom)
    (hI : I.IsIntuitionistic) (w₁ : I.World)
    (M : Order.Ideal (Heyting.Regular (ConeAlg I w₁))) [hM : M.IsPrime] (F : Formula Atom) :
    Interpretation.boolEval
        (fun p ↦ Heyting.Regular.toRegular (truthSet I hI.isMinimal w₁ (.atom p)) ∉ M) F ↔
      Heyting.Regular.toRegular (truthSet I hI.isMinimal w₁ F) ∉ M := by
  induction F with
  | atom p => rfl
  | falsum =>
    rw [truthSet_falsum I hI w₁, toRegular_bot]
    exact ⟨False.elim, fun h ↦ h M.bot_mem⟩
  | and A B ihA ihB =>
    rw [Interpretation.boolEval_and, ihA, ihB, truthSet_and, toRegular_inf]
    constructor
    · rintro ⟨hA, hB⟩ hInf
      rcases hM.mem_or_mem hInf with h | h
      · exact hA h
      · exact hB h
    · intro hNot
      exact ⟨fun hA ↦ hNot (M.lower inf_le_left hA), fun hB ↦ hNot (M.lower inf_le_right hB)⟩
  | or A B ihA ihB =>
    rw [Interpretation.boolEval_or, ihA, ihB, truthSet_or, toRegular_sup, Order.Ideal.sup_mem_iff]
    exact not_and_or.symm
  | imp A B ihA ihB =>
    rw [Interpretation.boolEval_imp, ihA, ihB, truthSet_imp, toRegular_himp, himp_eq,
      Order.Ideal.sup_mem_iff]
    constructor
    · intro hImp hAnd
      rcases hAnd with ⟨hB, hCompl⟩
      have hA : Heyting.Regular.toRegular (truthSet I hI.isMinimal w₁ A) ∈ M := by
        by_contra hNotA
        exact hImp hNotA hB
      have hTop : (⊤ : Heyting.Regular (ConeAlg I w₁)) ∈ M := by
        rw [← sup_compl_eq_top]
        exact M.sup_mem hA hCompl
      exact (Order.Ideal.top_notMem_iff_ne_top.mpr hM.toIsProper.ne_top) hTop
    · intro hNot hNotA
      have hCompl : (Heyting.Regular.toRegular (truthSet I hI.isMinimal w₁ A))ᶜ ∈ M :=
        hM.compl_mem_of_notMem hNotA
      intro hB
      exact hNot ⟨hB, hCompl⟩

/-- Lemma 4.1 (Glivenko's Theorem, Generalized): if `Γ ⊨_c A`, then `Γ ⊨_i ¬¬A`. -/
theorem glivenko_generalized {Γ : Set (Formula Atom)} {A : Formula Atom}
    (h : classicalEntails Γ A) :
    intuitionisticEntails Γ (neg (neg A)) := by
  rw [classicalEntails_iff_boolEval] at h
  rw [intuitionisticEntails_iff]
  intro I hI hΓ
  rw [Interpretation.isTrue_iff]
  intro w₀ w₁ _ hNegA
  -- Step 1: Show the double-negation Boolean algebra on the cone above `w₁` is nontrivial.
  have hBotNeTop : (⊥ : Heyting.Regular (ConeAlg I w₁)) ≠ ⊤ := by
    intro hEq
    have hCoe : ((⊥ : Heyting.Regular (ConeAlg I w₁)) : ConeAlg I w₁) =
        ((⊤ : Heyting.Regular (ConeAlg I w₁)) : ConeAlg I w₁) :=
      congrArg Heyting.Regular.val hEq
    simp only [Heyting.Regular.coe_bot, Heyting.Regular.coe_top] at hCoe
    have hMem : (⟨w₁, I.refl w₁⟩ : ConeWorld I w₁) ∈
        OrderDual.ofDual (⊤ : ConeAlg I w₁) :=
      UpperSet.mem_bot
    rw [← hCoe] at hMem
    exact UpperSet.notMem_top hMem
  have hBotProper : (⊥ : Order.Ideal (Heyting.Regular (ConeAlg I w₁))).IsProper := by
    rw [Order.Ideal.isProper_iff_top_notMem, ← Order.Ideal.principal_bot,
      Order.Ideal.mem_principal]
    intro hTopLe
    exact hBotNeTop (le_antisymm bot_le hTopLe)
  -- Step 2: Obtain a maximal (hence prime) ideal `M` and induce a classical Boolean valuation.
  obtain ⟨M, _, hMax⟩ := hBotProper.exists_le_maximal
  have _ : M.IsMaximal := hMax
  have _ : M.IsPrime := inferInstance
  let val : Atom → Prop :=
    fun p ↦ Heyting.Regular.toRegular (truthSet I hI.isMinimal w₁ (.atom p)) ∉ M
  -- Step 3: Every `B ∈ Γ` holds under `val`.
  have hValΓ : ∀ B ∈ Γ, Interpretation.boolEval val B := by
    intro B hB
    rw [boolEval_iff_notMem_primeIdeal I hI w₁ M B]
    have hTruthTop : truthSet I hI.isMinimal w₁ B = ⊤ := by
      apply ext_ofDual
      intro u
      change I.forces u.val B ↔ u ∈ (⊥ : UpperSet (ConeWorld I w₁))
      simp only [UpperSet.mem_bot, iff_true]
      exact (I.isTrue_iff B).mp ((I.satisfiesSet_iff Γ).mp hΓ B hB) u.val
    rw [hTruthTop, toRegular_top]
    exact Order.Ideal.top_notMem_iff_ne_top.mpr hMax.toIsProper.ne_top
  -- Step 4: By `Γ ⊨_c A`, `A` holds under `val`, contradicting `v_{w₁}(¬A) = 1`.
  have hValA : Interpretation.boolEval val A := h val hValΓ
  rw [boolEval_iff_notMem_primeIdeal I hI w₁ M A] at hValA
  have hTruthBot : truthSet I hI.isMinimal w₁ A = ⊥ := by
    apply ext_ofDual
    intro u
    change I.forces u.val A ↔ u ∈ (⊤ : UpperSet (ConeWorld I w₁))
    simp only [UpperSet.notMem_top, iff_false]
    intro hAu
    exact hI.not_botVal u.val (hNegA u.val u.rel hAu)
  rw [hTruthBot, toRegular_bot] at hValA
  exact False.elim (hValA M.bot_mem)

/-- In any minimal interpretation, triple negation `¬¬¬A` implies negation `¬A` at every world. -/
theorem Interpretation.IsMinimal.forces_neg_of_forces_tneg {I : Interpretation Atom}
    (hI : I.IsMinimal) (w : I.World) (A : Formula Atom)
    (h : I.forces w (neg (neg (neg A)))) :
    I.forces w (neg A) := by
  intro w₁ hR₁ hA
  apply h w₁ hR₁
  intro w₂ hR₂ hNegA
  exact hNegA w₂ (I.refl w₂) (hI.forces_of_rel hR₂ hA)

/-- Generalized Glivenko's second theorem (Section 4, commentary after Theorem 4.4):
`Γ ⊨_c ¬A ↔ Γ ⊨_i ¬A`. -/
theorem classicalEntails_neg_iff_intuitionisticEntails_neg
    (Γ : Set (Formula Atom)) (A : Formula Atom) :
    classicalEntails Γ (neg A) ↔ intuitionisticEntails Γ (neg A) := by
  constructor
  · intro h
    have hDNeg : intuitionisticEntails Γ (neg (neg (neg A))) := glivenko_generalized h
    rw [intuitionisticEntails_iff] at hDNeg ⊢
    intro I hI hΓ
    rw [Interpretation.isTrue_iff]
    intro w
    exact hI.isMinimal.forces_neg_of_forces_tneg w A ((I.isTrue_iff _).mp (hDNeg I hI hΓ) w)
  · exact classicalEntails_of_intuitionisticEntails

end GlivenkoIntuitionistic

section MinimalFailure

variable {Atom : Type u}

/-- Two-world frame `w R w'` (`false ≤ true`) with `v_w(a) = 1`, `v_{w'}(a) = 1`,
`v_w(⊥) = 0`, `v_{w'}(⊥) = 1`, and all other atoms `0` (used in the proofs of Lemma 4.2,
Corollary 4.3, and Theorem 4.6). -/
def glivenkoCountermodel (a : Atom) : Interpretation Atom where
  World := ULift.{u} Bool
  nonempty := ⟨ULift.up false⟩
  rel w₁ w₂ := w₁.down = false ∨ w₂.down = true
  refl w := by cases w.down <;> simp
  trans {w₁ w₂ w₃} h₁₂ h₂₃ := by
    rcases h₁₂ with h₁ | h₂
    · exact Or.inl h₁
    · rcases h₂₃ with h₂' | h₃
      · exact absurd (h₂.symm.trans h₂') Bool.false_ne_true.symm
      · exact Or.inr h₃
  atomVal _ p := p = a
  botVal w := w.down = true

/-- `glivenkoCountermodel a` is a minimal interpretation. -/
theorem isMinimal_glivenkoCountermodel (a : Atom) : (glivenkoCountermodel a).IsMinimal := by
  rw [Interpretation.isMinimal_iff_atomic]
  refine ⟨fun _ _ _ _ hp ↦ hp, fun w₁ w₂ hR hb ↦ ?_⟩
  rcases hR with hFalse | hTrue
  · exact absurd (hb.symm.trans hFalse) Bool.false_ne_true.symm
  · exact hTrue

/-- The classical ex-falso tautology `¬a → (a → b)` is classically valid. -/
theorem classicalEntails_exFalso_instance (a b : Atom) :
    classicalEntails ∅ (Proposition.imp (neg (.atom a)) (Proposition.imp (.atom a) (.atom b))) := by
  rw [classicalEntails_iff_boolEval]
  intro val _ hNegA hA
  exact False.elim (hNegA hA)

/-- In `glivenkoCountermodel a`, for `a ≠ b`, the formula `¬a → (a → b)` is false (its negation
holds at both worlds `w` and `w'`), matching the calculations in Lemma 4.2 / Theorem 4.6. -/
theorem isFalse_exFalso_in_glivenkoCountermodel {a b : Atom} (hab : a ≠ b) :
    (glivenkoCountermodel a).IsFalse
      (Proposition.imp (neg (.atom a)) (Proposition.imp (.atom a) (.atom b))) := by
  rw [Interpretation.isFalse_iff]
  intro w w₁ _ hExFalso
  -- At `w' = ULift.up true`, `¬a` holds (since `botVal w'`), while `a → b` fails (since `a ≠ b`).
  have hRelTrue : (glivenkoCountermodel a).rel w₁ (ULift.up true) := Or.inr rfl
  have hNegATrue : (glivenkoCountermodel a).forces (ULift.up true) (neg (.atom a)) := by
    intro w₂ hR₂ _
    rcases hR₂ with hFalse | hTrue
    · exact absurd hFalse Bool.false_ne_true.symm
    · exact hTrue
  have hImpTrue :
      (glivenkoCountermodel a).forces (ULift.up true) (Proposition.imp (.atom a) (.atom b)) :=
    hExFalso (ULift.up true) hRelTrue hNegATrue
  have hEq : b = a := hImpTrue (ULift.up true) (Or.inr rfl) rfl
  exact absurd hEq.symm hab

/-- Paper's exact two-atom counterexample for Lemma 4.2 and Corollary 4.3:
`⊭_m ¬¬(¬a → (a → b))` whenever `a ≠ b`. -/
theorem not_minimalEntails_dneg_exFalso {a b : Atom} (hab : a ≠ b) :
    ¬minimalEntails ∅
      (neg (neg (Proposition.imp (neg (.atom a)) (Proposition.imp (.atom a) (.atom b))))) := by
  intro hEnt
  rw [minimalEntails_iff] at hEnt
  have hTrue := hEnt (glivenkoCountermodel a) (isMinimal_glivenkoCountermodel a)
    (Interpretation.satisfiesSet_empty _)
  have hDNegAtFalse := (Interpretation.isTrue_iff _ _).mp hTrue (ULift.up false)
  have hNegAtFalse := (Interpretation.isFalse_iff _ _).mp
    (isFalse_exFalso_in_glivenkoCountermodel hab) (ULift.up false)
  have hBot : (glivenkoCountermodel a).botVal (ULift.up false) :=
    hDNegAtFalse (ULift.up false) (Or.inl rfl) hNegAtFalse
  exact Bool.false_ne_true hBot

/-- Paper's exact two-atom counterexample for Theorem 4.6:
`⊭_{ST}^m (¬a → (a → b))` whenever `a ≠ b`. -/
theorem not_stMinimalEntails_exFalso {a b : Atom} (hab : a ≠ b) :
    ¬stMinimalEntails ∅
      (Proposition.imp (neg (.atom a)) (Proposition.imp (.atom a) (.atom b))) := by
  intro hEnt
  rw [stMinimalEntails_iff] at hEnt
  have hSat := (Interpretation.satisfiesST_iff _ _).mp
    (hEnt (glivenkoCountermodel a) (isMinimal_glivenkoCountermodel a))
    (Interpretation.satisfiesSet_empty _)
  exact hSat (isFalse_exFalso_in_glivenkoCountermodel hab)

/-- Single-atom two-world minimal countermodel (`v_w(⊥) = 0`, `v_{w'}(⊥) = 1`, all atoms `0`),
which falsifies `¬¬(⊥ → a)` under the sharp assumption `[Nonempty Atom]`. -/
private def oneAtomGlivenkoCountermodel (Atom : Type u) : Interpretation Atom where
  World := ULift.{u} Bool
  nonempty := ⟨ULift.up false⟩
  rel w₁ w₂ := w₁.down = false ∨ w₂.down = true
  refl w := by cases w.down <;> simp
  trans {w₁ w₂ w₃} h₁₂ h₂₃ := by
    rcases h₁₂ with h₁ | h₂
    · exact Or.inl h₁
    · rcases h₂₃ with h₂' | h₃
      · exact absurd (h₂.symm.trans h₂') Bool.false_ne_true.symm
      · exact Or.inr h₃
  atomVal _ _ := False
  botVal w := w.down = true

private theorem isMinimal_oneAtomGlivenkoCountermodel (Atom : Type u) :
    (oneAtomGlivenkoCountermodel Atom).IsMinimal := by
  rw [Interpretation.isMinimal_iff_atomic]
  refine ⟨fun _ _ _ _ h ↦ h, fun w₁ w₂ hR hb ↦ ?_⟩
  rcases hR with hFalse | hTrue
  · exact absurd (hb.symm.trans hFalse) Bool.false_ne_true.symm
  · exact hTrue

/-- Lemma 4.2: there is a formula `A` such that `⊨_c A` but `⊭_m ¬¬A`
(valid for every nonempty atom type; see `not_minimalEntails_dneg_exFalso` for the two-atom
witness `¬a → (a → b)`). -/
theorem exists_classicalEntails_not_minimalEntails_dneg [Nonempty Atom] :
    ∃ A : Formula Atom, classicalEntails ∅ A ∧ ¬minimalEntails ∅ (neg (neg A)) := by
  obtain ⟨a⟩ := ‹Nonempty Atom›
  refine ⟨Proposition.imp .falsum (.atom a), ?_, ?_⟩
  · rw [classicalEntails_iff_boolEval]
    intro _ _ hBot
    exact False.elim hBot
  · intro hEnt
    rw [minimalEntails_iff] at hEnt
    have hTrue := hEnt (oneAtomGlivenkoCountermodel Atom)
      (isMinimal_oneAtomGlivenkoCountermodel Atom) (Interpretation.satisfiesSet_empty _)
    have hNeg : (oneAtomGlivenkoCountermodel Atom).forces (ULift.up false)
        (neg (Proposition.imp .falsum (.atom a))) := by
      intro w₁ _ hImp
      exact False.elim (hImp (ULift.up true) (Or.inr rfl) rfl)
    have hBot : (oneAtomGlivenkoCountermodel Atom).botVal (ULift.up false) :=
      (Interpretation.isTrue_iff _ _).mp hTrue (ULift.up false) (ULift.up false) (Or.inl rfl) hNeg
    exact Bool.false_ne_true hBot

/-- Corollary 4.3: there is a set `Γ` and a formula `A` such that `Γ ⊨_c A` but
`Γ ⊭_m ¬¬A`. -/
theorem exists_set_classicalEntails_not_minimalEntails_dneg [Nonempty Atom] :
    ∃ (Γ : Set (Formula Atom)) (A : Formula Atom),
      classicalEntails Γ A ∧ ¬minimalEntails Γ (neg (neg A)) := by
  obtain ⟨A, hC, hNotM⟩ := exists_classicalEntails_not_minimalEntails_dneg (Atom := Atom)
  exact ⟨∅, A, hC, hNotM⟩

end MinimalFailure

end Papers.arxiv_2509_10322
