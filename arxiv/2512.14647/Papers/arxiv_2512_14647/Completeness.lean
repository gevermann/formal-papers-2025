module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bjorndahl, Philip Sink, "A Semantics
   for Belief in Simplicial Complexes", arXiv:2512.14647 (v2), https://arxiv.org/abs/2512.14647,
   DOI: https://doi.org/10.4204/EPTCS.447.10. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14647.FullCalculus
public import Papers.arxiv_2512_14647.SkewProperization
import Mathlib.Tactic

/-!
# Soundness and Completeness of $\mathsf{FULL}$ for Simplicial Belief Models

Canonical relational and simplicial belief models and strong soundness and completeness (Theorem
5.1 / Theorem 3, lines 800–1061, with Lemma 5.2, lines 979–1029) of the
Hilbert calculus $\mathsf{FULL}$ over $\mathcal{L}_{KB}(Ag)$ from Section 5 of
Adam Bjorndahl and Philip Sink, *"A Semantics for Belief in Simplicial Complexes"*
(`arXiv:2512.14647v2`, `AIML26Submission6.25.26.tex`), stated on `SetRel` and `LowerSet` under
standard Lean axioms.

## Main declarations

* `CanonicalWorld`, `nonempty_canonicalWorld`, `canonicalRel`, `canonicalBel`, `canonicalVal`,
  `canonicalBeliefFrame`, `canonicalBeliefModel`, `satisfies_canonicalBeliefModel_iff`: canonical
  relational belief model from maximal $\mathsf{FULL}$-consistent sets and the Truth Lemma.
* `canonicalProperBeliefModel`, `isBoundedMorphism_fst_canonicalProperBeliefModel`,
  `satisfies_canonicalProperBeliefModel_iff`, `isProper_canonicalProperBeliefModel`,
  `canonicalSimplicialBeliefModel`, `isPerspectiveSerial_canonicalSimplicialBeliefModel`,
  `isNodeCovering_canonicalSimplicialBeliefModel`, `satisfies_canonicalSimplicialBeliefModel_iff`,
  `canonicalSimplicialBeliefModelEquiv`, `satisfies_canonicalSimplicialBeliefModelEquiv_iff`:
  skew-properized canonical models.
* `SemanticallyEntails`, `ValidInAllSimplicialBeliefModels`,
  `fullDerivable_of_semanticallyEntails`, `fullDerivable_iff_semanticallyEntails`,
  `fullTheorem_iff_validInAllSimplicialBeliefModels`,
  `fullDerivable_of_forall_simplicialBeliefModel`,
  `fullTheorem_of_forall_simplicialBeliefModel_valid`,
  `SemanticallyEntailsNodeCovering`, `ValidInAllNodeCoveringModels`,
  `fullDerivable_of_semanticallyEntailsNodeCovering`,
  `fullDerivable_iff_semanticallyEntailsNodeCovering`,
  `fullTheorem_iff_validInAllNodeCoveringModels`,
  `fullDerivable_iff_forall_relationalBeliefModel`: completeness theorems for $\mathsf{FULL}$,
  including the v2 node-covering (`IsNodeCovering`) soundness and completeness equivalences.
-/

@[expose] public section

namespace Papers.arxiv_2512_14647

open scoped SetRel

/-! ### Canonical Relational Belief Model and the Truth Lemma -/

/-- Canonical worlds: maximal $\mathsf{FULL}$-consistent sets in $\mathcal{L}_{KB}(Ag)$. -/
def CanonicalWorld (Ag P : Type*) : Type _ :=
  {w : Set (Formula Ag P) // IsMaxFullConsistent w}
/-- The type of canonical worlds `CanonicalWorld Ag P` is nonempty. -/
theorem nonempty_canonicalWorld (Ag P : Type*) : Nonempty (CanonicalWorld Ag P) :=
  let ⟨w, _, hw⟩ := exists_isMaxFullConsistent_subset (empty_isFullConsistent Ag P); ⟨⟨w, hw⟩⟩

/-- Canonical epistemic relation $R_a : \mathrm{SetRel}$ on maximal $\mathsf{FULL}$-consistent
sets. -/
def canonicalRel {Ag P : Type*} (a : Ag) : SetRel (CanonicalWorld Ag P) (CanonicalWorld Ag P) :=
  {p | ∀ φ : Formula Ag P, .know a φ ∈ p.1.1 → φ ∈ p.2.1}
/-- Definitional expansion of `canonicalRel`. -/
theorem canonicalRel_def {Ag P : Type*} (a : Ag) :
    (canonicalRel a : SetRel (CanonicalWorld Ag P) (CanonicalWorld Ag P)) =
      {p | ∀ φ : Formula Ag P, .know a φ ∈ p.1.1 → φ ∈ p.2.1} := rfl
/-- Membership characterization of `canonicalRel`. -/
@[simp, grind =] theorem mem_canonicalRel_iff {Ag P : Type*} {a : Ag}
    {w w' : CanonicalWorld Ag P} :
    w ~[canonicalRel a] w' ↔ ∀ φ : Formula Ag P, .know a φ ∈ w.1 → φ ∈ w'.1 := Iff.rfl

/-- Canonical doxastic relation $Q_a : \mathrm{SetRel}$ on maximal $\mathsf{FULL}$-consistent
sets. -/
def canonicalBel {Ag P : Type*} (a : Ag) : SetRel (CanonicalWorld Ag P) (CanonicalWorld Ag P) :=
  {p | ∀ φ : Formula Ag P, .believe a φ ∈ p.1.1 → φ ∈ p.2.1}
/-- Definitional expansion of `canonicalBel`. -/
theorem canonicalBel_def {Ag P : Type*} (a : Ag) :
    (canonicalBel a : SetRel (CanonicalWorld Ag P) (CanonicalWorld Ag P)) =
      {p | ∀ φ : Formula Ag P, .believe a φ ∈ p.1.1 → φ ∈ p.2.1} := rfl
/-- Membership characterization of `canonicalBel`. -/
@[simp, grind =] theorem mem_canonicalBel_iff {Ag P : Type*} {a : Ag}
    {w w' : CanonicalWorld Ag P} :
    w ~[canonicalBel a] w' ↔ ∀ φ : Formula Ag P, .believe a φ ∈ w.1 → φ ∈ w'.1 := Iff.rfl

/-- Canonical valuation $v(p) = \{w \in W \mid p \in w\}$ on `CanonicalWorld Ag P`. -/
def canonicalVal {Ag P : Type*} (p : P) : Set (CanonicalWorld Ag P) :=
  {w : CanonicalWorld Ag P | .var p ∈ w.1}
/-- Definitional expansion of `canonicalVal`. -/
theorem canonicalVal_def {Ag P : Type*} (p : P) :
    (canonicalVal p : Set (CanonicalWorld Ag P)) = {w | .var p ∈ w.1} := rfl
/-- Membership characterization of `canonicalVal`. -/
@[simp, grind =] theorem mem_canonicalVal_iff {Ag P : Type*} {p : P} {w : CanonicalWorld Ag P} :
    w ∈ canonicalVal p ↔ .var p ∈ w.1 := Iff.rfl

/-- Reflexivity of `canonicalRel` via the epistemic factivity axiom $T$. -/
theorem refl_canonicalRel {Ag P : Type*} (a : Ag) (w : CanonicalWorld Ag P) :
    w ~[canonicalRel a] w :=
  fun φ hK ↦ w.2.mp (w.2.mem_of_fullTheorem (.knowT a φ)) hK
/-- Transitivity of `canonicalRel` via the epistemic positive introspection axiom $4$. -/
theorem trans_canonicalRel {Ag P : Type*} (a : Ag) {w u v : CanonicalWorld Ag P}
    (h₁ : w ~[canonicalRel a] u) (h₂ : u ~[canonicalRel a] v) : w ~[canonicalRel a] v :=
  fun φ hK ↦ h₂ φ (h₁ (.know a φ) (w.2.mp (w.2.mem_of_fullTheorem (.know4 a φ)) hK))
/-- Symmetry of `canonicalRel` via epistemic negative introspection $5$ and axiom $T$. -/
theorem symm_canonicalRel {Ag P : Type*} (a : Ag) {w w' : CanonicalWorld Ag P}
    (h : w ~[canonicalRel a] w') : w' ~[canonicalRel a] w := by
  intro φ hK'
  have hNotNegK' : (Formula.know a φ).neg ∉ w'.1 := fun hNeg ↦ w'.2.neg_mem_iff.1 hNeg hK'
  have hNotKNegK : Formula.know a (Formula.know a φ).neg ∉ w.1 := fun hKK ↦ hNotNegK' (h _ hKK)
  have hNotNegK : (Formula.know a φ).neg ∉ w.1 :=
    fun hNegK ↦ hNotKNegK (w.2.mp (w.2.mem_of_fullTheorem (.know5 a φ)) hNegK)
  have hKw : Formula.know a φ ∈ w.1 := by
    by_contra hNotK; exact hNotNegK (w.2.neg_mem_iff.2 hNotK)
  exact refl_canonicalRel a w φ hKw
/-- For every agent $a \in Ag$, `canonicalRel a` is reflexive, symmetric, and transitive. -/
theorem isIntrospective_canonicalRel {Ag P : Type*} (a : Ag) :
    (canonicalRel a : SetRel (CanonicalWorld Ag P) (CanonicalWorld Ag P)).IsRefl ∧
      (canonicalRel a : SetRel (CanonicalWorld Ag P) (CanonicalWorld Ag P)).IsSymm ∧
      (canonicalRel a : SetRel (CanonicalWorld Ag P) (CanonicalWorld Ag P)).IsTrans :=
  ⟨⟨refl_canonicalRel a⟩, ⟨fun _ _ h ↦ symm_canonicalRel a h⟩,
    ⟨fun _ _ _ h₁ h₂ ↦ trans_canonicalRel a h₁ h₂⟩⟩

/-- Inclusion $Q_a \subseteq R_a$ in the canonical frame via $K_a \varphi \to B_a \varphi$. -/
theorem canonicalBel_sub_canonicalRel {Ag P : Type*} (a : Ag) :
    (canonicalBel a : SetRel (CanonicalWorld Ag P) (CanonicalWorld Ag P)) ⊆ canonicalRel a :=
  fun p h φ hK ↦ h φ (p.1.2.mp (p.1.2.mem_of_fullTheorem (.knowImpBelieve a φ)) hK)
private theorem canonicalBel_of_canonicalRel {Ag P : Type*} (a : Ag)
    {w w' u : CanonicalWorld Ag P} (hR : w ~[canonicalRel a] w') (hB : w ~[canonicalBel a] u) :
    w' ~[canonicalBel a] u := by
  intro φ hBw'
  have hKBw' : .know a (.believe a φ) ∈ w'.1 :=
    w'.2.mp (w'.2.mem_of_fullTheorem (.strongPosIntro a φ)) hBw'
  exact hB φ (symm_canonicalRel a hR (.believe a φ) hKBw')
/-- Constancy of $Q_a$ on $R_a$-equivalence classes in the canonical frame. -/
theorem canonicalBel_const_on_canonicalRel {Ag P : Type*} (a : Ag)
    {w w' : CanonicalWorld Ag P} (hR : w ~[canonicalRel a] w') :
    (canonicalBel a : SetRel (CanonicalWorld Ag P) (CanonicalWorld Ag P)).succ w =
      (canonicalBel a).succ w' :=
  Set.ext fun _ ↦
    ⟨canonicalBel_of_canonicalRel a hR, canonicalBel_of_canonicalRel a (symm_canonicalRel a hR)⟩

/-- Epistemic modal unboxing: if $K_a \varphi \notin w$, there exists $w'$ with $w \sim[R_a] w'$
and $\varphi \notin w'$. -/
theorem exists_canonicalRel_not_mem_of_know_not_mem {Ag P : Type*}
    {a : Ag} {w : CanonicalWorld Ag P} {φ : Formula Ag P} (hNot : .know a φ ∉ w.1) :
    ∃ w' : CanonicalWorld Ag P, w ~[canonicalRel a] w' ∧ φ ∉ w'.1 := by
  let Γ : Set (Formula Ag P) := {ψ | .know a ψ ∈ w.1}
  have hCons : IsFullConsistent (insert φ.neg Γ) := by
    rw [isFullConsistent_insert_neg_iff]; intro hDer
    have hSub : Formula.know a '' Γ ⊆ w.1 := by rintro _ ⟨ψ, hψ, rfl⟩; exact hψ
    exact hNot (w.2.mem_iff_fullDerivable.2 ((hDer.know_of_fullDerivable a).mono hSub))
  obtain ⟨wSet, hSub, hwMax⟩ := exists_isMaxFullConsistent_subset hCons
  exact ⟨⟨wSet, hwMax⟩, fun ψ hKψ ↦ hSub (Set.mem_insert_of_mem φ.neg hKψ),
    hwMax.neg_mem_iff.1 (hSub (Set.mem_insert φ.neg Γ))⟩
/-- Doxastic modal unboxing: if $B_a \varphi \notin w$, there exists $w'$ with $w \sim[Q_a] w'$
and $\varphi \notin w'$. -/
theorem exists_canonicalBel_not_mem_of_believe_not_mem {Ag P : Type*}
    {a : Ag} {w : CanonicalWorld Ag P} {φ : Formula Ag P} (hNot : .believe a φ ∉ w.1) :
    ∃ w' : CanonicalWorld Ag P, w ~[canonicalBel a] w' ∧ φ ∉ w'.1 := by
  let Γ : Set (Formula Ag P) := {ψ | .believe a ψ ∈ w.1}
  have hCons : IsFullConsistent (insert φ.neg Γ) := by
    rw [isFullConsistent_insert_neg_iff]; intro hDer
    have hSub : Formula.believe a '' Γ ⊆ w.1 := by rintro _ ⟨ψ, hψ, rfl⟩; exact hψ
    exact hNot (w.2.mem_iff_fullDerivable.2 ((hDer.believe_of_fullDerivable a).mono hSub))
  obtain ⟨wSet, hSub, hwMax⟩ := exists_isMaxFullConsistent_subset hCons
  exact ⟨⟨wSet, hwMax⟩, fun ψ hBψ ↦ hSub (Set.mem_insert_of_mem φ.neg hBψ),
    hwMax.neg_mem_iff.1 (hSub (Set.mem_insert φ.neg Γ))⟩
/-- For every agent $a$ and canonical world $w$, $B_a \bot \notin w$. -/
theorem believe_bot_not_mem {Ag P : Type*} (a : Ag) (w : CanonicalWorld Ag P) :
    .believe a .bot ∉ w.1 := by
  intro hBBot
  have hBTop : Formula.believe a Formula.bot.neg ∈ w.1 :=
    w.2.mem_of_fullTheorem (.necBelieve a (.id .bot))
  have hNegBTop : (Formula.believe a Formula.bot.neg).neg ∈ w.1 :=
    w.2.mp (w.2.mem_of_fullTheorem (.believeD a .bot)) hBBot
  exact w.2.neg_mem_iff.1 hNegBTop hBTop
/-- Seriality of `canonicalBel` for every agent $a \in Ag$. -/
theorem serial_canonicalBel {Ag P : Type*} (a : Ag) :
    (canonicalBel a : SetRel (CanonicalWorld Ag P) (CanonicalWorld Ag P)).IsSerial := fun w ↦
  let ⟨w', hw', _⟩ := exists_canonicalBel_not_mem_of_believe_not_mem (believe_bot_not_mem a w)
  ⟨w', hw'⟩

/-- The canonical relational frame for introspective knowledge and belief over maximal
$\mathsf{FULL}$-consistent sets. -/
def canonicalBeliefFrame (Ag P : Type*) : RelationalBeliefFrame Ag (CanonicalWorld Ag P) where
  nonempty_world := nonempty_canonicalWorld Ag P
  rel := canonicalRel
  isIntrospective := isIntrospective_canonicalRel
  bel := canonicalBel
  bel_sub_rel := canonicalBel_sub_canonicalRel
  bel_serial := serial_canonicalBel
  bel_const a _ _ hR := canonicalBel_const_on_canonicalRel a hR
/-- The canonical relational model $\mathcal{N}$ for introspective knowledge and belief. -/
def canonicalBeliefModel (Ag P : Type*) : RelationalBeliefModel Ag P (CanonicalWorld Ag P) where
  toRelationalBeliefFrame := canonicalBeliefFrame Ag P
  val := canonicalVal

/-- The Truth Lemma for the canonical relational belief model:
$\mathcal{N}, w \models \varphi \iff \varphi \in w$. -/
theorem satisfies_canonicalBeliefModel_iff {Ag P : Type*}
    (w : CanonicalWorld Ag P) (φ : Formula Ag P) :
    (canonicalBeliefModel Ag P).Satisfies w φ ↔ φ ∈ w.1 := by
  induction φ generalizing w with
  | var p => rfl
  | bot => simp only [RelationalBeliefModel.satisfies_bot, false_iff]; exact w.2.bot_not_mem
  | imp φ ψ ihφ ihψ =>
    simp only [RelationalBeliefModel.satisfies_imp, ihφ w, ihψ w, w.2.imp_mem_iff]
  | know a φ ih =>
    simp only [RelationalBeliefModel.satisfies_know, RelationalFrame.mem_succ_iff]
    refine ⟨fun hAll ↦ ?_, fun hK w' hRel ↦ (ih w').2 (hRel φ hK)⟩
    by_contra hNot
    obtain ⟨w', hRel, hNotMem⟩ := exists_canonicalRel_not_mem_of_know_not_mem hNot
    exact hNotMem ((ih w').1 (hAll w' hRel))
  | believe a φ ih =>
    simp only [RelationalBeliefModel.satisfies_believe, RelationalBeliefFrame.mem_belSucc_iff]
    refine ⟨fun hAll ↦ ?_, fun hB w' hBel ↦ (ih w').2 (hBel φ hB)⟩
    by_contra hNot
    obtain ⟨w', hBel, hNotMem⟩ := exists_canonicalBel_not_mem_of_believe_not_mem hNot
    exact hNotMem ((ih w').1 (hAll w' hBel))

/-! ### Canonical Simplicial Belief Model and Completeness -/

/-- The skew-properized canonical relational belief model $\tilde{\mathcal{N}}$ over
`CanonicalWorld Ag P × defaultWorldGroup (CanonicalWorld Ag P)`. -/
noncomputable def canonicalProperBeliefModel (Ag P : Type*) :
    RelationalBeliefModel Ag P
      (CanonicalWorld Ag P × defaultWorldGroup (CanonicalWorld Ag P)) :=
  @dite _ (Nonempty Ag) (Classical.propDecidable (Nonempty Ag))
    (fun h ↦ (canonicalBeliefModel Ag P).properize (Classical.choice h))
    (fun h ↦
      { nonempty_world := let ⟨w⟩ := (canonicalBeliefModel Ag P).nonempty_world; ⟨(w, 0)⟩
        rel := fun a ↦ False.elim (h ⟨a⟩)
        isIntrospective := fun a ↦ False.elim (h ⟨a⟩)
        bel := fun a ↦ False.elim (h ⟨a⟩)
        bel_sub_rel := fun a ↦ False.elim (h ⟨a⟩)
        bel_serial := fun a ↦ False.elim (h ⟨a⟩)
        bel_const := fun a ↦ False.elim (h ⟨a⟩)
        val := fun p ↦ {x | x.1 ∈ (canonicalBeliefModel Ag P).val p} })
/-- Equation lemma for `canonicalProperBeliefModel` when `Ag` is nonempty. -/
theorem canonicalProperBeliefModel_of_nonempty (Ag P : Type*) [h : Nonempty Ag] :
    canonicalProperBeliefModel Ag P =
      (canonicalBeliefModel Ag P).properize (Classical.choice h) := by
  classical exact dite_eq_left h
/-- Valuation characterization for `canonicalProperBeliefModel Ag P`. -/
theorem canonicalProperBeliefModel_val (Ag P : Type*) (p : P) :
    (canonicalProperBeliefModel Ag P).val p =
      {x : CanonicalWorld Ag P × defaultWorldGroup (CanonicalWorld Ag P) |
        x.1 ∈ (canonicalBeliefModel Ag P).val p} := by
  classical
  by_cases h : Nonempty Ag
  · rw [canonicalProperBeliefModel_of_nonempty Ag P (h := h)]; rfl
  · exact congrArg
      (fun M : RelationalBeliefModel Ag P
        (CanonicalWorld Ag P × defaultWorldGroup (CanonicalWorld Ag P)) ↦ M.val p)
      (dite_eq_right h)

/-- Projection `Prod.fst` is a bounded morphism from `canonicalProperBeliefModel Ag P` onto
`canonicalBeliefModel Ag P`. -/
theorem isBoundedMorphism_fst_canonicalProperBeliefModel (Ag P : Type*) :
    (canonicalProperBeliefModel Ag P).IsBoundedMorphism (canonicalBeliefModel Ag P) Prod.fst := by
  by_cases h : Nonempty Ag
  · rw [canonicalProperBeliefModel_of_nonempty Ag P (h := h)]
    exact (canonicalBeliefModel Ag P).isBoundedMorphism_fst_properize (Classical.choice h)
  · exact
      { map_val := fun p x ↦ by rw [canonicalProperBeliefModel_val Ag P p]; rfl
        frame_rel := fun a ↦ False.elim (h ⟨a⟩)
        frame_bel := fun a ↦ False.elim (h ⟨a⟩) }
/-- Satisfaction at `(w, u)` in `canonicalProperBeliefModel Ag P` agrees with membership in
`w`. -/
@[simp, grind =] theorem satisfies_canonicalProperBeliefModel_iff {Ag P : Type*}
    (w : CanonicalWorld Ag P) (u : defaultWorldGroup (CanonicalWorld Ag P)) (φ : Formula Ag P) :
    (canonicalProperBeliefModel Ag P).Satisfies (w, u) φ ↔ φ ∈ w.1 :=
  ((isBoundedMorphism_fst_canonicalProperBeliefModel Ag P).satisfies_iff (w, u) φ).trans
    (satisfies_canonicalBeliefModel_iff w φ)
/-- When `[Nontrivial Ag]`, `canonicalProperBeliefModel Ag P` is proper. -/
theorem isProper_canonicalProperBeliefModel {Ag P : Type*} [Nontrivial Ag] :
    (canonicalProperBeliefModel Ag P).IsProper := by
  rw [canonicalProperBeliefModel_of_nonempty Ag P]
  exact (canonicalBeliefModel Ag P).isProper_properize
    (exists_ne (Classical.choice (inferInstance : Nonempty Ag)))

/-- The canonical simplicial belief model $\mathcal{M}_{\tilde{\mathcal{N}}}$ obtained from
`canonicalProperBeliefModel Ag P`. -/
noncomputable def canonicalSimplicialBeliefModel (Ag P : Type*) :
    SimplicialBeliefModel Ag P
      (RelNode (canonicalProperBeliefModel Ag P).toRelationalFrame) :=
  (canonicalProperBeliefModel Ag P).toSimplicialBeliefModel
/-- Definitional expansion of `canonicalSimplicialBeliefModel`. -/
theorem canonicalSimplicialBeliefModel_def (Ag P : Type*) :
    canonicalSimplicialBeliefModel Ag P =
      (canonicalProperBeliefModel Ag P).toSimplicialBeliefModel := rfl
/-- The canonical simplicial belief model `canonicalSimplicialBeliefModel Ag P` is
perspective-serial. -/
theorem isPerspectiveSerial_canonicalSimplicialBeliefModel (Ag P : Type*) :
    (canonicalSimplicialBeliefModel Ag P).IsPerspectiveSerial :=
  (canonicalProperBeliefModel Ag P).isPerspectiveSerial_toSimplicialBeliefModel
/-- The canonical simplicial belief model `canonicalSimplicialBeliefModel Ag P` satisfies the v2
node-covering condition (`IsNodeCovering`, Section 2, lines 326–330, and Section 5,
lines 960–962). -/
theorem isNodeCovering_canonicalSimplicialBeliefModel (Ag P : Type*) :
    (canonicalSimplicialBeliefModel Ag P).IsNodeCovering :=
  (canonicalProperBeliefModel Ag P).isNodeCovering_toSimplicialBeliefModel
/-- Truth preservation in `canonicalSimplicialBeliefModel Ag P` when `[Nontrivial Ag]`. -/
theorem satisfies_canonicalSimplicialBeliefModel_iff {Ag P : Type*} [Nontrivial Ag]
    (w : CanonicalWorld Ag P) (u : defaultWorldGroup (CanonicalWorld Ag P)) (φ : Formula Ag P) :
    (canonicalSimplicialBeliefModel Ag P).Satisfies
        ((canonicalProperBeliefModel Ag P).worldFacet (w, u)) φ ↔ φ ∈ w.1 := by
  rw [canonicalSimplicialBeliefModel_def,
    ← (canonicalProperBeliefModel Ag P).satisfies_toSimplicialBeliefModel_iff
      isProper_canonicalProperBeliefModel φ (w, u),
    satisfies_canonicalProperBeliefModel_iff]

/-- The $W^2$ canonical simplicial belief model associated to a bijection
$g : \mathrm{CanonicalWorld}\, Ag\, P \simeq G$ and agent $b \in Ag$. -/
def canonicalSimplicialBeliefModelEquiv {Ag P G : Type*} [AddGroup G]
    (g : CanonicalWorld Ag P ≃ G) (b : Ag) :
    SimplicialBeliefModel Ag P
      (RelNode ((canonicalBeliefModel Ag P).skewBeliefModelEquiv g b).toRelationalFrame) :=
  ((canonicalBeliefModel Ag P).skewBeliefModelEquiv g b).toSimplicialBeliefModel
/-- Definitional expansion of `canonicalSimplicialBeliefModelEquiv`. -/
theorem canonicalSimplicialBeliefModelEquiv_def {Ag P G : Type*} [AddGroup G]
    (g : CanonicalWorld Ag P ≃ G) (b : Ag) :
    canonicalSimplicialBeliefModelEquiv g b =
      ((canonicalBeliefModel Ag P).skewBeliefModelEquiv g b).toSimplicialBeliefModel := rfl
/-- Truth preservation for `canonicalSimplicialBeliefModelEquiv g b` when `[Nontrivial Ag]`. -/
theorem satisfies_canonicalSimplicialBeliefModelEquiv_iff {Ag P G : Type*}
    [Nontrivial Ag] [AddGroup G] (g : CanonicalWorld Ag P ≃ G) (b : Ag)
    (w u : CanonicalWorld Ag P) (φ : Formula Ag P) :
    (canonicalSimplicialBeliefModelEquiv g b).Satisfies
        (((canonicalBeliefModel Ag P).skewBeliefModelEquiv g b).worldFacet (w, u)) φ ↔
      φ ∈ w.1 := by
  have hProp : ((canonicalBeliefModel Ag P).skewBeliefModelEquiv g b).IsProper :=
    (canonicalBeliefModel Ag P).isProper_skewBeliefModelEquiv g (exists_ne b)
  rw [canonicalSimplicialBeliefModelEquiv_def,
    ← ((canonicalBeliefModel Ag P).skewBeliefModelEquiv g b).satisfies_toSimplicialBeliefModel_iff
      hProp φ (w, u),
    ((canonicalBeliefModel Ag P).isBoundedMorphism_fst_skewBeliefModelEquiv g b).satisfies_iff
      (w, u) φ,
    satisfies_canonicalBeliefModel_iff]

section CompletenessTheorems

universe u

/-- Semantic consequence $\Gamma \models \varphi$ over perspective-serial simplicial belief
models. -/
def SemanticallyEntails {Ag P : Type u} (Γ : Set (Formula Ag P)) (φ : Formula Ag P) : Prop :=
  ∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N), M.IsPerspectiveSerial →
    ∀ X ∈ M.facets, (∀ ψ ∈ Γ, M.Satisfies X ψ) → M.Satisfies X φ
/-- Definitional expansion of `SemanticallyEntails`. -/
theorem semanticallyEntails_def {Ag P : Type u} (Γ : Set (Formula Ag P)) (φ : Formula Ag P) :
    SemanticallyEntails Γ φ =
      (∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N), M.IsPerspectiveSerial →
        ∀ X ∈ M.facets, (∀ ψ ∈ Γ, M.Satisfies X ψ) → M.Satisfies X φ) := rfl
/-- Characterization of `SemanticallyEntails`. -/
@[simp, grind =] theorem semanticallyEntails_iff {Ag P : Type u}
    {Γ : Set (Formula Ag P)} {φ : Formula Ag P} : SemanticallyEntails Γ φ ↔
      ∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N), M.IsPerspectiveSerial →
        ∀ X ∈ M.facets, (∀ ψ ∈ Γ, M.Satisfies X ψ) → M.Satisfies X φ := Iff.rfl

/-- Validity of $\varphi \in \mathcal{L}_{KB}(Ag)$ across all perspective-serial simplicial
belief models. -/
def ValidInAllSimplicialBeliefModels {Ag P : Type u} (φ : Formula Ag P) : Prop :=
  ∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N), M.IsPerspectiveSerial → M.Valid φ
/-- Definitional expansion of `ValidInAllSimplicialBeliefModels`. -/
theorem validInAllSimplicialBeliefModels_def {Ag P : Type u} (φ : Formula Ag P) :
    ValidInAllSimplicialBeliefModels φ =
      (∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N),
        M.IsPerspectiveSerial → M.Valid φ) := rfl
/-- Characterization of `ValidInAllSimplicialBeliefModels`. -/
@[simp, grind =] theorem validInAllSimplicialBeliefModels_iff {Ag P : Type u}
    {φ : Formula Ag P} : ValidInAllSimplicialBeliefModels φ ↔
      ∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N), M.IsPerspectiveSerial → M.Valid φ :=
  Iff.rfl

/-- Strong completeness of $\vdash_{\mathsf{FULL}}$ for perspective-serial simplicial belief
models: if $\Gamma \models \varphi$, then $\Gamma \vdash_{\mathsf{FULL}} \varphi$. -/
theorem fullDerivable_of_semanticallyEntails {Ag P : Type u} [Nontrivial Ag]
    {Γ : Set (Formula Ag P)} {φ : Formula Ag P} (h : SemanticallyEntails Γ φ) :
    FullDerivable Γ φ := by
  by_contra hNotDer
  obtain ⟨wSet, hSub, hwMax⟩ :=
    exists_isMaxFullConsistent_subset (isFullConsistent_insert_neg_iff.2 hNotDer)
  let w : CanonicalWorld Ag P := ⟨wSet, hwMax⟩
  have hFacet :
      (canonicalProperBeliefModel Ag P).worldFacet (w, 0) ∈
        (canonicalSimplicialBeliefModel Ag P).facets := by
    rw [canonicalSimplicialBeliefModel_def, SimplicialFrame.facets_def,
      RelationalBeliefModel.toSimplicialBeliefModel_complex]
    exact (canonicalProperBeliefModel Ag P).worldFacet_mem_facets
      (canonicalProperBeliefModel Ag P).isIntrospective (w, 0)
  have hΓ : ∀ ψ ∈ Γ, (canonicalSimplicialBeliefModel Ag P).Satisfies
      ((canonicalProperBeliefModel Ag P).worldFacet (w, 0)) ψ := fun ψ hψ ↦
    (satisfies_canonicalSimplicialBeliefModel_iff w 0 ψ).2
      (hSub (Set.mem_insert_of_mem φ.neg hψ))
  have hSatφ := h (canonicalSimplicialBeliefModel Ag P)
    (isPerspectiveSerial_canonicalSimplicialBeliefModel Ag P) _ hFacet hΓ
  exact w.2.neg_mem_iff.1 (hSub (Set.mem_insert φ.neg Γ))
    ((satisfies_canonicalSimplicialBeliefModel_iff w 0 φ).1 hSatφ)

/-- Strong soundness and completeness of $\vdash_{\mathsf{FULL}}$ for perspective-serial
simplicial belief models. -/
theorem fullDerivable_iff_semanticallyEntails {Ag P : Type u} [Nontrivial Ag]
    (Γ : Set (Formula Ag P)) (φ : Formula Ag P) :
    FullDerivable Γ φ ↔ SemanticallyEntails Γ φ :=
  ⟨fun h _ M hSer _ hX hΓ ↦ h.satisfies_simplicialBeliefModel M hSer hX hΓ,
    fullDerivable_of_semanticallyEntails⟩
/-- Soundness and completeness of $\mathsf{FULL}$ for formula validity across perspective-serial
simplicial belief models. -/
theorem fullTheorem_iff_validInAllSimplicialBeliefModels {Ag P : Type u} [Nontrivial Ag]
    (φ : Formula Ag P) : FullTheorem φ ↔ ValidInAllSimplicialBeliefModels φ := by
  rw [← fullDerivable_empty_iff, fullDerivable_iff_semanticallyEntails]
  simp only [semanticallyEntails_iff, validInAllSimplicialBeliefModels_iff,
    SimplicialBeliefModel.valid_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true,
    forall_const]
/-- Strong completeness of $\vdash_{\mathsf{FULL}}$ for all simplicial belief models. -/
theorem fullDerivable_of_forall_simplicialBeliefModel {Ag P : Type u} [Nontrivial Ag]
    {Γ : Set (Formula Ag P)} {φ : Formula Ag P}
    (h : ∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N) (X : Set N),
      X ∈ M.facets → (∀ ψ ∈ Γ, M.Satisfies X ψ) → M.Satisfies X φ) :
    FullDerivable Γ φ :=
  fullDerivable_of_semanticallyEntails fun _ M _ X hX hΓ ↦ h M X hX hΓ
/-- Weak completeness of $\mathsf{FULL}$ with respect to all simplicial belief models. -/
theorem fullTheorem_of_forall_simplicialBeliefModel_valid {Ag P : Type u} [Nontrivial Ag]
    {φ : Formula Ag P} (h : ∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N), M.Valid φ) :
    FullTheorem φ :=
  (fullTheorem_iff_validInAllSimplicialBeliefModels φ).2 fun _ M _ ↦ h M

/-- Semantic consequence $\Gamma \models \varphi$ over node-covering (`IsNodeCovering`)
simplicial belief models (`AIML26Submission6.25.26.tex`, Section 2, lines 326–330, and Section 5,
Theorem 5.1 / Theorem 3 `\label{Thm:Comp}`). -/
def SemanticallyEntailsNodeCovering {Ag P : Type u}
    (Γ : Set (Formula Ag P)) (φ : Formula Ag P) : Prop :=
  ∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N), M.IsNodeCovering →
    ∀ X ∈ M.facets, (∀ ψ ∈ Γ, M.Satisfies X ψ) → M.Satisfies X φ
/-- Definitional expansion of `SemanticallyEntailsNodeCovering`. -/
theorem semanticallyEntailsNodeCovering_def {Ag P : Type u}
    (Γ : Set (Formula Ag P)) (φ : Formula Ag P) :
    SemanticallyEntailsNodeCovering Γ φ =
      (∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N), M.IsNodeCovering →
        ∀ X ∈ M.facets, (∀ ψ ∈ Γ, M.Satisfies X ψ) → M.Satisfies X φ) := rfl
/-- Characterization of `SemanticallyEntailsNodeCovering`. -/
@[simp, grind =] theorem semanticallyEntailsNodeCovering_iff {Ag P : Type u}
    {Γ : Set (Formula Ag P)} {φ : Formula Ag P} :
    SemanticallyEntailsNodeCovering Γ φ ↔
      ∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N), M.IsNodeCovering →
        ∀ X ∈ M.facets, (∀ ψ ∈ Γ, M.Satisfies X ψ) → M.Satisfies X φ := Iff.rfl

/-- Validity of $\varphi \in \mathcal{L}_{KB}(Ag)$ across all node-covering (`IsNodeCovering`)
simplicial belief models. -/
def ValidInAllNodeCoveringModels {Ag P : Type u} (φ : Formula Ag P) : Prop :=
  ∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N), M.IsNodeCovering → M.Valid φ
/-- Definitional expansion of `ValidInAllNodeCoveringModels`. -/
theorem validInAllNodeCoveringModels_def {Ag P : Type u} (φ : Formula Ag P) :
    ValidInAllNodeCoveringModels φ =
      (∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N), M.IsNodeCovering → M.Valid φ) := rfl
/-- Characterization of `ValidInAllNodeCoveringModels`. -/
@[simp, grind =] theorem validInAllNodeCoveringModels_iff {Ag P : Type u}
    {φ : Formula Ag P} : ValidInAllNodeCoveringModels φ ↔
      ∀ ⦃N : Type u⦄ (M : SimplicialBeliefModel Ag P N), M.IsNodeCovering → M.Valid φ := Iff.rfl

/-- Strong completeness of $\vdash_{\mathsf{FULL}}$ for node-covering (`IsNodeCovering`)
simplicial belief models: if $\Gamma \models \varphi$, then $\Gamma \vdash_{\mathsf{FULL}} \varphi$.
-/
theorem fullDerivable_of_semanticallyEntailsNodeCovering {Ag P : Type u} [Nontrivial Ag]
    {Γ : Set (Formula Ag P)} {φ : Formula Ag P} (h : SemanticallyEntailsNodeCovering Γ φ) :
    FullDerivable Γ φ := by
  by_contra hNotDer
  obtain ⟨wSet, hSub, hwMax⟩ :=
    exists_isMaxFullConsistent_subset (isFullConsistent_insert_neg_iff.2 hNotDer)
  let w : CanonicalWorld Ag P := ⟨wSet, hwMax⟩
  have hFacet :
      (canonicalProperBeliefModel Ag P).worldFacet (w, 0) ∈
        (canonicalSimplicialBeliefModel Ag P).facets := by
    rw [canonicalSimplicialBeliefModel_def, SimplicialFrame.facets_def,
      RelationalBeliefModel.toSimplicialBeliefModel_complex]
    exact (canonicalProperBeliefModel Ag P).worldFacet_mem_facets
      (canonicalProperBeliefModel Ag P).isIntrospective (w, 0)
  have hΓ : ∀ ψ ∈ Γ, (canonicalSimplicialBeliefModel Ag P).Satisfies
      ((canonicalProperBeliefModel Ag P).worldFacet (w, 0)) ψ := fun ψ hψ ↦
    (satisfies_canonicalSimplicialBeliefModel_iff w 0 ψ).2
      (hSub (Set.mem_insert_of_mem φ.neg hψ))
  have hSatφ := h (canonicalSimplicialBeliefModel Ag P)
    (isNodeCovering_canonicalSimplicialBeliefModel Ag P) _ hFacet hΓ
  exact w.2.neg_mem_iff.1 (hSub (Set.mem_insert φ.neg Γ))
    ((satisfies_canonicalSimplicialBeliefModel_iff w 0 φ).1 hSatφ)

/-- Strong soundness and completeness of $\vdash_{\mathsf{FULL}}$ for node-covering
(`IsNodeCovering`) simplicial belief models. -/
theorem fullDerivable_iff_semanticallyEntailsNodeCovering {Ag P : Type u} [Nontrivial Ag]
    (Γ : Set (Formula Ag P)) (φ : Formula Ag P) :
    FullDerivable Γ φ ↔ SemanticallyEntailsNodeCovering Γ φ :=
  ⟨fun h _ M hCov _ hX hΓ ↦ h.satisfies_simplicialBeliefModel_of_isNodeCovering M hCov hX hΓ,
    fullDerivable_of_semanticallyEntailsNodeCovering⟩
/-- Soundness and completeness of $\mathsf{FULL}$ for formula validity across node-covering
(`IsNodeCovering`) simplicial belief models. -/
theorem fullTheorem_iff_validInAllNodeCoveringModels {Ag P : Type u} [Nontrivial Ag]
    (φ : Formula Ag P) : FullTheorem φ ↔ ValidInAllNodeCoveringModels φ := by
  rw [← fullDerivable_empty_iff, fullDerivable_iff_semanticallyEntailsNodeCovering]
  simp only [semanticallyEntailsNodeCovering_iff, validInAllNodeCoveringModels_iff,
    SimplicialBeliefModel.valid_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true,
    forall_const]

/-- Strong soundness and completeness of $\vdash_{\mathsf{FULL}}$ for relational belief models. -/
theorem fullDerivable_iff_forall_relationalBeliefModel {Ag P : Type u}
    (Γ : Set (Formula Ag P)) (φ : Formula Ag P) :
    FullDerivable Γ φ ↔
      ∀ ⦃W : Type u⦄ (N : RelationalBeliefModel Ag P W) (w : W),
        (∀ ψ ∈ Γ, N.Satisfies w ψ) → N.Satisfies w φ := by
  refine ⟨fun h _ N _ hw ↦ h.satisfies_relationalBeliefModel N hw, fun h ↦ ?_⟩
  by_contra hNotDer
  obtain ⟨wSet, hSub, hwMax⟩ :=
    exists_isMaxFullConsistent_subset (isFullConsistent_insert_neg_iff.2 hNotDer)
  let w : CanonicalWorld Ag P := ⟨wSet, hwMax⟩
  have hΓ : ∀ ψ ∈ Γ, (canonicalBeliefModel Ag P).Satisfies w ψ := fun ψ hψ ↦
    (satisfies_canonicalBeliefModel_iff w ψ).2 (hSub (Set.mem_insert_of_mem φ.neg hψ))
  exact w.2.neg_mem_iff.1 (hSub (Set.mem_insert φ.neg Γ))
    ((satisfies_canonicalBeliefModel_iff w φ).1 (h (canonicalBeliefModel Ag P) w hΓ))

end CompletenessTheorems

end Papers.arxiv_2512_14647
