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

public import Papers.arxiv_2512_14647.Defs
import Mathlib.Tactic

/-!
# Relational Semantics for Introspective Knowledge and Belief (`arXiv:2512.14647v2`)

Relational Kripke semantics for multi-agent knowledge $\mathcal{L}_K(Ag)$ and knowledge-and-belief
$\mathcal{L}_{KB}(Ag)$ from Sections 3 and 5 of Adam Bjorndahl and Philip Sink, *"A Semantics for
Belief in Simplicial Complexes"* (`arXiv:2512.14647v2`, `AIML26Submission6.25.26.tex`), proved
under standard Lean axioms on `SetRel`.

## Main declarations

* `RelationalFrame`: `IsRefl`, `IsSymm`, `IsTrans`, `IsSerial`, `IsEuclidean`, `IsIntrospective`
  correspondences, and equivalence classes `equivClass`.
* `RelationalModel`: `Satisfies`, `Valid`, $\mathsf{S5}$ validity, and `IsBoundedMorphism`.
* `RelationalBeliefFrame` & `RelationalBeliefModel`: `belSucc` properties, `toRelationalModel`,
  `Satisfies`, `Valid`, $\mathsf{S5}/\mathsf{KD45}$ + bridge validity, and `IsBoundedMorphism`.
-/

@[expose] public section

namespace Papers.arxiv_2512_14647
open scoped SetRel

/-! ### Relational Frames: Accessibility Properties and Equivalence Classes -/

namespace RelationalFrame

section
variable {Ag W : Type*} (F : RelationalFrame Ag W)

/-- A relational frame is reflexive if every accessibility relation $R_a$ is reflexive. -/
def IsRefl : Prop := ∀ a : Ag, (F.rel a).IsRefl
/-- Definitional expansion of `RelationalFrame.IsRefl`. -/
theorem isRefl_def : F.IsRefl = (∀ a : Ag, (F.rel a).IsRefl) := rfl
/-- Characterization of `RelationalFrame.IsRefl`. -/
@[simp, grind =] theorem isRefl_iff : F.IsRefl ↔ ∀ a : Ag, (F.rel a).IsRefl := Iff.rfl

/-- A relational frame is symmetric if every accessibility relation $R_a$ is symmetric. -/
def IsSymm : Prop := ∀ a : Ag, (F.rel a).IsSymm
/-- Definitional expansion of `RelationalFrame.IsSymm`. -/
theorem isSymm_def : F.IsSymm = (∀ a : Ag, (F.rel a).IsSymm) := rfl
/-- Characterization of `RelationalFrame.IsSymm`. -/
@[simp, grind =] theorem isSymm_iff : F.IsSymm ↔ ∀ a : Ag, (F.rel a).IsSymm := Iff.rfl

/-- A relational frame is transitive if every accessibility relation $R_a$ is transitive. -/
def IsTrans : Prop := ∀ a : Ag, (F.rel a).IsTrans
/-- Definitional expansion of `RelationalFrame.IsTrans`. -/
theorem isTrans_def : F.IsTrans = (∀ a : Ag, (F.rel a).IsTrans) := rfl
/-- Characterization of `RelationalFrame.IsTrans`. -/
@[simp, grind =] theorem isTrans_iff : F.IsTrans ↔ ∀ a : Ag, (F.rel a).IsTrans := Iff.rfl

/-- A relational frame is serial if every world has an $R_a$-successor for each agent $a$. -/
def IsSerial : Prop := ∀ a : Ag, (F.rel a).IsSerial
/-- Definitional expansion of `RelationalFrame.IsSerial`. -/
theorem isSerial_def : F.IsSerial = (∀ a : Ag, (F.rel a).IsSerial) := rfl
/-- Characterization of `RelationalFrame.IsSerial`. -/
@[simp, grind =] theorem isSerial_iff : F.IsSerial ↔ ∀ a : Ag, (F.rel a).IsSerial := Iff.rfl

/-- A relational frame is Euclidean if every accessibility relation $R_a$ is Euclidean. -/
def IsEuclidean : Prop := ∀ a : Ag, (F.rel a).IsEuclidean
/-- Definitional expansion of `RelationalFrame.IsEuclidean`. -/
theorem isEuclidean_def : F.IsEuclidean = (∀ a : Ag, (F.rel a).IsEuclidean) := rfl
/-- Characterization of `RelationalFrame.IsEuclidean`. -/
@[simp, grind =] theorem isEuclidean_iff :
    F.IsEuclidean ↔ ∀ a : Ag, (F.rel a).IsEuclidean := Iff.rfl
end

section
variable {Ag W : Type*} {F : RelationalFrame Ag W}

/-- Reflexivity of $R_a$ in an introspective relational frame. -/
theorem IsIntrospective.refl (hF : F.IsIntrospective) (a : Ag) (w : W) : w ~[F.rel a] w :=
  @SetRel.refl _ (F.rel a) (hF a).1 w
/-- Symmetry of $R_a$ in an introspective relational frame. -/
theorem IsIntrospective.symm (hF : F.IsIntrospective) {a : Ag} {w w' : W}
    (h : w ~[F.rel a] w') : w' ~[F.rel a] w := (hF a).2.1.symm w w' h
/-- Transitivity of $R_a$ in an introspective relational frame. -/
theorem IsIntrospective.trans (hF : F.IsIntrospective) {a : Ag} {w u v : W}
    (h₁ : w ~[F.rel a] u) (h₂ : u ~[F.rel a] v) : w ~[F.rel a] v := (hF a).2.2.trans w u v h₁ h₂
/-- Each accessibility relation $R_a$ in an introspective frame is an equivalence relation. -/
theorem IsIntrospective.equivalence (hF : F.IsIntrospective) (a : Ag) :
    Equivalence (fun w w' ↦ w ~[F.rel a] w') :=
  ⟨fun w ↦ hF.refl a w, fun h ↦ hF.symm h, fun h₁ h₂ ↦ hF.trans h₁ h₂⟩
/-- An introspective relational frame is reflexive. -/
theorem IsIntrospective.isRefl (hF : F.IsIntrospective) : F.IsRefl := fun a ↦ (hF a).1
/-- An introspective relational frame is symmetric. -/
theorem IsIntrospective.isSymm (hF : F.IsIntrospective) : F.IsSymm := fun a ↦ (hF a).2.1
/-- An introspective relational frame is transitive. -/
theorem IsIntrospective.isTrans (hF : F.IsIntrospective) : F.IsTrans := fun a ↦ (hF a).2.2
/-- Every reflexive relational frame is serial. -/
theorem IsRefl.isSerial (hF : F.IsRefl) : F.IsSerial :=
  fun a ↦ @SetRel.isSerial_of_isRefl _ (F.rel a) (hF a)
/-- Every symmetric and transitive relational frame is Euclidean. -/
theorem IsSymm.isEuclidean_of_isTrans (hSymm : F.IsSymm) (hTrans : F.IsTrans) : F.IsEuclidean :=
  fun a ↦ @SetRel.isEuclidean_of_isSymm_of_isTrans _ (F.rel a) (hSymm a) (hTrans a)
/-- An introspective relational frame is serial. -/
theorem IsIntrospective.isSerial (hF : F.IsIntrospective) : F.IsSerial := hF.isRefl.isSerial
/-- An introspective relational frame is Euclidean. -/
theorem IsIntrospective.isEuclidean (hF : F.IsIntrospective) : F.IsEuclidean :=
  hF.isSymm.isEuclidean_of_isTrans hF.isTrans
end

/-- A relational frame is introspective iff it is reflexive, symmetric, and transitive. -/
theorem isIntrospective_iff_isRefl_isSymm_isTrans {Ag W : Type*} (F : RelationalFrame Ag W) :
    F.IsIntrospective ↔ F.IsRefl ∧ F.IsSymm ∧ F.IsTrans :=
  ⟨fun h ↦ ⟨h.isRefl, h.isSymm, h.isTrans⟩,
   fun ⟨hRefl, hSymm, hTrans⟩ a ↦ ⟨hRefl a, hSymm a, hTrans a⟩⟩

section
variable {Ag W : Type*}

/-- The equivalence class $[w]_a = R_a(w)$ of $w$ under $R_a$. -/
def equivClass (F : RelationalFrame Ag W) (a : Ag) (w : W) : Set W := F.succ a w
/-- Definitional expansion of `RelationalFrame.equivClass`. -/
theorem equivClass_def (F : RelationalFrame Ag W) (a : Ag) (w : W) :
    F.equivClass a w = F.succ a w := rfl
/-- Membership in $[w]_a$ unfolds to $w \sim[R_a] w'$. -/
@[simp, grind =] theorem mem_equivClass_iff (F : RelationalFrame Ag W) {a : Ag} {w w' : W} :
    w' ∈ F.equivClass a w ↔ w ~[F.rel a] w' := Iff.rfl
/-- In an introspective relational frame, $w \in [w]_a$ for every world $w$ and agent $a$. -/
theorem self_mem_equivClass {F : RelationalFrame Ag W} (hF : F.IsIntrospective)
    (a : Ag) (w : W) : w ∈ F.equivClass a w := hF.refl a w
/-- In an introspective relational frame, $[w]_a = [w']_a$ if and only if $w \sim[R_a] w'$. -/
theorem equivClass_eq_iff {F : RelationalFrame Ag W} (hF : F.IsIntrospective)
    {a : Ag} {w w' : W} : F.equivClass a w = F.equivClass a w' ↔ w ~[F.rel a] w' := by
  refine ⟨fun hEq ↦ ?_, fun hRel ↦ Set.ext fun u ↦ ?_⟩
  · have hw' : w' ∈ F.equivClass a w' := hF.refl a w'
    rwa [← hEq] at hw'
  · exact ⟨fun hwu ↦ hF.trans (hF.symm hRel) hwu, fun hw'u ↦ hF.trans hRel hw'u⟩
/-- Distinct equivalence classes $[w]_a \neq [w']_a$ in an introspective frame are disjoint. -/
theorem disjoint_equivClass_of_ne {F : RelationalFrame Ag W} (hF : F.IsIntrospective)
    {a : Ag} {w w' : W} (hne : F.equivClass a w ≠ F.equivClass a w') :
    Disjoint (F.equivClass a w) (F.equivClass a w') := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  rintro u ⟨hwu, hw'u⟩
  exact hne ((equivClass_eq_iff hF).2 (hF.trans hwu (hF.symm hw'u)))
end

end RelationalFrame

/-! ### Relational Models for Multi-Agent Knowledge ($\mathcal{L}_K(Ag)$) -/

namespace RelationalModel

section
variable {Ag P W : Type*}

/-- Satisfaction of $\varphi \in \mathcal{L}_K(Ag)$ at world $w$ in `RelationalModel`. -/
def Satisfies (N : RelationalModel Ag P W) (w : W) : EpistemicFormula Ag P → Prop
  | .var p => w ∈ N.val p
  | .bot => False
  | .imp φ ψ => N.Satisfies w φ → N.Satisfies w ψ
  | .know a φ => ∀ w' ∈ N.succ a w, N.Satisfies w' φ

variable (N : RelationalModel Ag P W)

/-- Satisfaction clause for propositional variables in `RelationalModel`. -/
@[simp, grind =] theorem satisfies_var (w : W) (p : P) :
    N.Satisfies w (.var p) ↔ w ∈ N.val p := Iff.rfl
/-- Satisfaction clause for $\bot$ in `RelationalModel`. -/
@[simp, grind =] theorem satisfies_bot (w : W) : N.Satisfies w .bot ↔ False := Iff.rfl
/-- Satisfaction clause for implication in `RelationalModel`. -/
@[simp, grind =] theorem satisfies_imp (w : W) (φ ψ : EpistemicFormula Ag P) :
    N.Satisfies w (.imp φ ψ) ↔ (N.Satisfies w φ → N.Satisfies w ψ) := Iff.rfl
/-- Satisfaction clause for knowledge $K_a \varphi$ in `RelationalModel`. -/
@[simp, grind =] theorem satisfies_know (w : W) (a : Ag) (φ : EpistemicFormula Ag P) :
    N.Satisfies w (.know a φ) ↔ ∀ w' ∈ N.succ a w, N.Satisfies w' φ := Iff.rfl
/-- Satisfaction clause for negation $\neg \varphi$ in `RelationalModel`. -/
@[simp, grind =] theorem satisfies_neg (w : W) (φ : EpistemicFormula Ag P) :
    N.Satisfies w φ.neg ↔ ¬ N.Satisfies w φ := Iff.rfl
/-- Satisfaction clause for truth $\top$ in `RelationalModel`. -/
@[simp, grind =] theorem satisfies_top (w : W) :
    N.Satisfies w .top ↔ True := by simp [EpistemicFormula.top_def]
/-- Satisfaction clause for disjunction $\varphi \lor \psi$ in `RelationalModel`. -/
@[simp, grind =] theorem satisfies_or (w : W) (φ ψ : EpistemicFormula Ag P) :
    N.Satisfies w (φ.or ψ) ↔ (N.Satisfies w φ ∨ N.Satisfies w ψ) := by
  simp only [EpistemicFormula.or_def, satisfies_imp, satisfies_neg]; tauto
/-- Satisfaction clause for conjunction $\varphi \land \psi$ in `RelationalModel`. -/
@[simp, grind =] theorem satisfies_and (w : W) (φ ψ : EpistemicFormula Ag P) :
    N.Satisfies w (φ.and ψ) ↔ (N.Satisfies w φ ∧ N.Satisfies w ψ) := by
  simp only [EpistemicFormula.and_def, satisfies_neg, satisfies_imp]; tauto
/-- Satisfaction clause for bi-implication $\varphi \leftrightarrow \psi$ in `RelationalModel`. -/
@[simp, grind =] theorem satisfies_iff (w : W) (φ ψ : EpistemicFormula Ag P) :
    N.Satisfies w (φ.iff ψ) ↔ (N.Satisfies w φ ↔ N.Satisfies w ψ) := by
  simp only [EpistemicFormula.iff_def, satisfies_and, satisfies_imp]; tauto

/-- Validity of $\varphi \in \mathcal{L}_K(Ag)$ in `RelationalModel` across all worlds. -/
def Valid (φ : EpistemicFormula Ag P) : Prop := ∀ w : W, N.Satisfies w φ
/-- Definitional expansion of `RelationalModel.Valid`. -/
theorem valid_def (φ : EpistemicFormula Ag P) : N.Valid φ = (∀ w : W, N.Satisfies w φ) := rfl
/-- Characterization of `RelationalModel.Valid`. -/
@[simp, grind =] theorem valid_iff (φ : EpistemicFormula Ag P) :
    N.Valid φ ↔ ∀ w : W, N.Satisfies w φ := Iff.rfl

/-- Distribution axiom $K$ for knowledge in `RelationalModel`. -/
theorem valid_know_K (a : Ag) (φ ψ : EpistemicFormula Ag P) :
    N.Valid (.imp (.know a (.imp φ ψ)) (.imp (.know a φ) (.know a ψ))) :=
  fun _ hKimp hKφ w' hw' ↦ hKimp w' hw' (hKφ w' hw')
/-- Factivity of knowledge (axiom $T$) in an introspective `RelationalModel`. -/
theorem valid_know_T (hN : N.IsIntrospective) (a : Ag) (φ : EpistemicFormula Ag P) :
    N.Valid (.imp (.know a φ) φ) := fun w hKφ ↦ hKφ w (hN.refl a w)
/-- Positive introspection for knowledge (axiom $4$) in an introspective `RelationalModel`. -/
theorem valid_know_4 (hN : N.IsIntrospective) (a : Ag) (φ : EpistemicFormula Ag P) :
    N.Valid (.imp (.know a φ) (.know a (.know a φ))) := fun _ hK _ h₁ _ h₂ ↦ hK _ (hN.trans h₁ h₂)
/-- Negative introspection for knowledge (axiom $5$) in an introspective `RelationalModel`. -/
theorem valid_know_5 (hN : N.IsIntrospective) (a : Ag) (φ : EpistemicFormula Ag P) :
    N.Valid (.imp (.neg (.know a φ)) (.know a (.neg (.know a φ)))) :=
  fun _ hnKφ _ hw' hKw'φ ↦ hnKφ fun u hu ↦ hKw'φ u (hN.trans (hN.symm hw') hu)
end

section
variable {Ag P W₁ W₂ : Type*} {N₁ : RelationalModel Ag P W₁} {N₂ : RelationalModel Ag P W₂}
  {π : W₁ → W₂}

/-- Forth condition for a bounded morphism of `RelationalModel`. -/
theorem IsBoundedMorphism.forth (hπ : IsBoundedMorphism N₁ N₂ π) (a : Ag) (w w' : W₁)
    (h : w ~[N₁.rel a] w') : π w ~[N₂.rel a] π w' := (hπ.frame_rel a).forth h
/-- Back condition for a bounded morphism of `RelationalModel`. -/
theorem IsBoundedMorphism.back (hπ : IsBoundedMorphism N₁ N₂ π) (a : Ag) (w : W₁) (u : W₂)
    (h : π w ~[N₂.rel a] u) : ∃ w' : W₁, w ~[N₁.rel a] w' ∧ π w' = u := (hπ.frame_rel a).back h

/-- A bounded morphism between relational models preserves and reflects satisfaction of all
epistemic formulas $\varphi \in \mathcal{L}_K(Ag)$. -/
theorem IsBoundedMorphism.satisfies_iff (hπ : IsBoundedMorphism N₁ N₂ π) (w : W₁)
    (φ : EpistemicFormula Ag P) : N₁.Satisfies w φ ↔ N₂.Satisfies (π w) φ := by
  induction φ generalizing w with
  | var p => exact hπ.map_val p w
  | bot => rfl
  | imp φ ψ ihφ ihψ => simp only [satisfies_imp, ihφ w, ihψ w]
  | know a φ ih =>
    simp only [satisfies_know, RelationalFrame.mem_succ_iff]
    refine ⟨fun h u hu ↦ ?_, fun h w' hw' ↦ (ih w').2 (h (π w') (hπ.forth a w w' hw'))⟩
    obtain ⟨w', hw', rfl⟩ := hπ.back a w u hu
    exact (ih w').1 (h w' hw')

/-- A surjective bounded morphism between relational models preserves and reflects validity of
all epistemic formulas $\varphi \in \mathcal{L}_K(Ag)$. -/
theorem IsBoundedMorphism.valid_iff_of_surjective (hπ : IsBoundedMorphism N₁ N₂ π)
    (hSurj : Function.Surjective π) (φ : EpistemicFormula Ag P) : N₁.Valid φ ↔ N₂.Valid φ := by
  simp only [valid_iff]
  refine ⟨fun h₁ u ↦ ?_, fun h₂ w ↦ (hπ.satisfies_iff w φ).2 (h₂ (π w))⟩
  obtain ⟨w, rfl⟩ := hSurj u
  exact (hπ.satisfies_iff w φ).1 (h₁ w)
end

end RelationalModel

/-! ### Relational Frames and Models for Knowledge and Belief ($\mathcal{L}_{KB}(Ag)$) -/

namespace RelationalBeliefFrame

variable {Ag W : Type*} (F : RelationalBeliefFrame Ag W)

/-- The set $Q_a(w) = \{w' \in W \mid w \sim[Q_a] w'\}$ of doxastically accessible worlds. -/
def belSucc (a : Ag) (w : W) : Set W := (F.bel a).succ w
/-- Definitional expansion of `RelationalBeliefFrame.belSucc`. -/
theorem belSucc_def (a : Ag) (w : W) : F.belSucc a w = (F.bel a).succ w := rfl
/-- Membership in $Q_a(w)$ unfolds to $w \sim[Q_a] w'$. -/
@[simp, grind =] theorem mem_belSucc_iff {a : Ag} {w w' : W} :
    w' ∈ F.belSucc a w ↔ w ~[F.bel a] w' := Iff.rfl

/-- For every agent $a$ and world $w$, $Q_a(w) \subseteq R_a(w)$. -/
theorem belSucc_subset_succ (a : Ag) (w : W) : F.belSucc a w ⊆ F.succ a w :=
  fun _ h ↦ F.bel_sub_rel a h
/-- Constancy of $Q_a$ on $R_a$-equivalence classes: $w \sim[R_a] w' \implies Q_a(w) = Q_a(w')$. -/
theorem belSucc_eq_of_rel {a : Ag} {w w' : W} (h : w ~[F.rel a] w') :
    F.belSucc a w = F.belSucc a w' := F.bel_const a h
/-- Secondary reflexivity of $Q_a$: if $w \sim[Q_a] u$, then $u \sim[Q_a] u$. -/
theorem bel_refl_of_bel {a : Ag} {w u : W} (h : w ~[F.bel a] u) : u ~[F.bel a] u :=
  (Set.ext_iff.1 (F.belSucc_eq_of_rel (F.bel_sub_rel a h)) u).1 h
/-- Transitivity of $Q_a$: if $w \sim[Q_a] u$ and $u \sim[Q_a] v$, then $w \sim[Q_a] v$. -/
theorem bel_trans {a : Ag} {w u v : W} (h₁ : w ~[F.bel a] u) (h₂ : u ~[F.bel a] v) :
    w ~[F.bel a] v := (Set.ext_iff.1 (F.belSucc_eq_of_rel (F.bel_sub_rel a h₁)) v).2 h₂
/-- Euclidean property of $Q_a$: $w \sim[Q_a] u$ and $w \sim[Q_a] v$ imply $u \sim[Q_a] v$. -/
theorem bel_eucl {a : Ag} {w u v : W} (h₁ : w ~[F.bel a] u) (h₂ : w ~[F.bel a] v) :
    u ~[F.bel a] v := (Set.ext_iff.1 (F.belSucc_eq_of_rel (F.bel_sub_rel a h₁)) v).1 h₂
/-- If $w \sim[R_a] u$ and $u \sim[Q_a] u$, then $w \sim[Q_a] u$. -/
theorem bel_of_rel_of_bel_self {a : Ag} {w u : W} (hRel : w ~[F.rel a] u)
    (hBel : u ~[F.bel a] u) : w ~[F.bel a] u :=
  (Set.ext_iff.1 (F.belSucc_eq_of_rel hRel) u).2 hBel
/-- Characterization: $w \sim[Q_a] u \iff w \sim[R_a] u \land u \sim[Q_a] u$. -/
theorem bel_iff_rel_and_bel_self {a : Ag} {w u : W} :
    w ~[F.bel a] u ↔ w ~[F.rel a] u ∧ u ~[F.bel a] u :=
  ⟨fun h ↦ ⟨F.bel_sub_rel a h, F.bel_refl_of_bel h⟩,
   fun ⟨hRel, hBel⟩ ↦ F.bel_of_rel_of_bel_self hRel hBel⟩
/-- Every $R_a$-equivalence class $[w]_a$ contains at least one $Q_a$-reflexive world $u$. -/
theorem exists_bel_self_in_equivClass (a : Ag) (w : W) :
    ∃ u : W, w ~[F.rel a] u ∧ u ~[F.bel a] u := by
  obtain ⟨u, hu⟩ := F.bel_serial a w; exact ⟨u, F.bel_sub_rel a hu, F.bel_refl_of_bel hu⟩
/-- For every agent $a \in Ag$, there exists at least one world $u \in W$ with $u \sim[Q_a] u$. -/
theorem exists_bel_self (a : Ag) : ∃ u : W, u ~[F.bel a] u :=
  let ⟨w⟩ := F.nonempty_world; let ⟨u, _, hu⟩ := F.exists_bel_self_in_equivClass a w; ⟨u, hu⟩

end RelationalBeliefFrame

namespace RelationalBeliefModel

section
variable {Ag P W : Type*}

/-- The underlying epistemic `RelationalModel` of a `RelationalBeliefModel`. -/
def toRelationalModel (N : RelationalBeliefModel Ag P W) : RelationalModel Ag P W where
  toRelationalFrame := N.toRelationalFrame
  val := N.val

/-- Satisfaction of $\varphi \in \mathcal{L}_{KB}(Ag)$ at world $w$ in `RelationalBeliefModel`. -/
def Satisfies (N : RelationalBeliefModel Ag P W) (w : W) : Formula Ag P → Prop
  | .var p => w ∈ N.val p
  | .bot => False
  | .imp φ ψ => N.Satisfies w φ → N.Satisfies w ψ
  | .know a φ => ∀ w' ∈ N.succ a w, N.Satisfies w' φ
  | .believe a φ => ∀ w' ∈ N.belSucc a w, N.Satisfies w' φ

variable (N : RelationalBeliefModel Ag P W)

/-- Satisfaction clause for propositional variables in `RelationalBeliefModel`. -/
@[simp, grind =] theorem satisfies_var (w : W) (p : P) :
    N.Satisfies w (.var p) ↔ w ∈ N.val p := Iff.rfl
/-- Satisfaction clause for $\bot$ in `RelationalBeliefModel`. -/
@[simp, grind =] theorem satisfies_bot (w : W) : N.Satisfies w .bot ↔ False := Iff.rfl
/-- Satisfaction clause for implication in `RelationalBeliefModel`. -/
@[simp, grind =] theorem satisfies_imp (w : W) (φ ψ : Formula Ag P) :
    N.Satisfies w (.imp φ ψ) ↔ (N.Satisfies w φ → N.Satisfies w ψ) := Iff.rfl
/-- Satisfaction clause for knowledge $K_a \varphi$ in `RelationalBeliefModel`. -/
@[simp, grind =] theorem satisfies_know (w : W) (a : Ag) (φ : Formula Ag P) :
    N.Satisfies w (.know a φ) ↔ ∀ w' ∈ N.succ a w, N.Satisfies w' φ := Iff.rfl
/-- Satisfaction clause for belief $B_a \varphi$ in `RelationalBeliefModel`. -/
@[simp, grind =] theorem satisfies_believe (w : W) (a : Ag) (φ : Formula Ag P) :
    N.Satisfies w (.believe a φ) ↔ ∀ w' ∈ N.belSucc a w, N.Satisfies w' φ := Iff.rfl
/-- Satisfaction clause for negation $\neg \varphi$ in `RelationalBeliefModel`. -/
@[simp, grind =] theorem satisfies_neg (w : W) (φ : Formula Ag P) :
    N.Satisfies w φ.neg ↔ ¬ N.Satisfies w φ := Iff.rfl
/-- Satisfaction clause for truth $\top$ in `RelationalBeliefModel`. -/
@[simp, grind =] theorem satisfies_top (w : W) :
    N.Satisfies w .top ↔ True := by simp [Formula.top_def]
/-- Satisfaction clause for disjunction $\varphi \lor \psi$ in `RelationalBeliefModel`. -/
@[simp, grind =] theorem satisfies_or (w : W) (φ ψ : Formula Ag P) :
    N.Satisfies w (φ.or ψ) ↔ (N.Satisfies w φ ∨ N.Satisfies w ψ) := by
  simp only [Formula.or_def, satisfies_imp, satisfies_neg]; tauto
/-- Satisfaction clause for conjunction $\varphi \land \psi$ in `RelationalBeliefModel`. -/
@[simp, grind =] theorem satisfies_and (w : W) (φ ψ : Formula Ag P) :
    N.Satisfies w (φ.and ψ) ↔ (N.Satisfies w φ ∧ N.Satisfies w ψ) := by
  simp only [Formula.and_def, satisfies_neg, satisfies_imp]; tauto
/-- Satisfaction clause for $\varphi \leftrightarrow \psi$ in `RelationalBeliefModel`. -/
@[simp, grind =] theorem satisfies_iff (w : W) (φ ψ : Formula Ag P) :
    N.Satisfies w (φ.iff ψ) ↔ (N.Satisfies w φ ↔ N.Satisfies w ψ) := by
  simp only [Formula.iff_def, satisfies_and, satisfies_imp]; tauto
/-- The embedding `EpistemicFormula.toFormula` preserves and reflects satisfaction. -/
@[simp, grind =] theorem satisfies_toFormula_iff (w : W) (φ : EpistemicFormula Ag P) :
    N.Satisfies w φ.toFormula ↔ N.toRelationalModel.Satisfies w φ := by
  induction φ generalizing w with
  | var p => rfl
  | bot => rfl
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | know a φ ih => simp [ih, toRelationalModel]

/-- Validity of $\varphi \in \mathcal{L}_{KB}(Ag)$ in `RelationalBeliefModel` across all worlds. -/
def Valid (φ : Formula Ag P) : Prop := ∀ w : W, N.Satisfies w φ
/-- Definitional expansion of `RelationalBeliefModel.Valid`. -/
theorem valid_def (φ : Formula Ag P) : N.Valid φ = (∀ w : W, N.Satisfies w φ) := rfl
/-- Characterization of `RelationalBeliefModel.Valid`. -/
@[simp, grind =] theorem valid_iff (φ : Formula Ag P) :
    N.Valid φ ↔ ∀ w : W, N.Satisfies w φ := Iff.rfl

/-- Distribution axiom $K$ for knowledge in `RelationalBeliefModel`. -/
theorem valid_know_K (a : Ag) (φ ψ : Formula Ag P) :
    N.Valid (.imp (.know a (.imp φ ψ)) (.imp (.know a φ) (.know a ψ))) :=
  fun _ hKimp hKφ w' hw' ↦ hKimp w' hw' (hKφ w' hw')
/-- Factivity of knowledge (axiom $T$) in `RelationalBeliefModel`. -/
theorem valid_know_T (a : Ag) (φ : Formula Ag P) :
    N.Valid (.imp (.know a φ) φ) := fun w hKφ ↦ hKφ w (N.isIntrospective.refl a w)
/-- Positive introspection for knowledge (axiom $4$) in `RelationalBeliefModel`. -/
theorem valid_know_4 (a : Ag) (φ : Formula Ag P) :
    N.Valid (.imp (.know a φ) (.know a (.know a φ))) :=
  fun _ hKφ _ hw' u hu ↦ hKφ u (N.isIntrospective.trans hw' hu)
/-- Negative introspection for knowledge (axiom $5$) in `RelationalBeliefModel`. -/
theorem valid_know_5 (a : Ag) (φ : Formula Ag P) :
    N.Valid (.imp (.neg (.know a φ)) (.know a (.neg (.know a φ)))) :=
  fun _ hnKφ _ hw' hKw'φ ↦
    hnKφ fun u hu ↦ hKw'φ u (N.isIntrospective.trans (N.isIntrospective.symm hw') hu)

/-- Distribution axiom $K$ for belief in `RelationalBeliefModel`. -/
theorem valid_believe_K (a : Ag) (φ ψ : Formula Ag P) :
    N.Valid (.imp (.believe a (.imp φ ψ)) (.imp (.believe a φ) (.believe a ψ))) :=
  fun _ hBimp hBφ w' hw' ↦ hBimp w' hw' (hBφ w' hw')
/-- Consistency of belief ($B_a \varphi \to \neg B_a \neg \varphi$) in `RelationalBeliefModel`. -/
theorem valid_believe_D (a : Ag) (φ : Formula Ag P) :
    N.Valid (.imp (.believe a φ) (.neg (.believe a (.neg φ)))) := by
  intro w hBφ hBnφ; obtain ⟨u, hu⟩ := N.bel_serial a w; exact hBnφ u hu (hBφ u hu)
/-- Positive introspection for belief (axiom $4$) in `RelationalBeliefModel`. -/
theorem valid_believe_4 (a : Ag) (φ : Formula Ag P) :
    N.Valid (.imp (.believe a φ) (.believe a (.believe a φ))) :=
  fun _ hBφ _ hw' u hu ↦ hBφ u (N.bel_trans hw' hu)
/-- Negative introspection for belief (axiom $5$) in `RelationalBeliefModel`. -/
theorem valid_believe_5 (a : Ag) (φ : Formula Ag P) :
    N.Valid (.imp (.neg (.believe a φ)) (.believe a (.neg (.believe a φ)))) :=
  fun _ hnBφ _ hw' hBw'φ ↦ hnBφ fun u hu ↦ hBw'φ u (N.bel_eucl hw' hu)
/-- Knowledge implies belief ($K_a \varphi \to B_a \varphi$) in `RelationalBeliefModel`. -/
theorem valid_know_imp_believe (a : Ag) (φ : Formula Ag P) :
    N.Valid (.imp (.know a φ) (.believe a φ)) := fun _ hKφ u hu ↦ hKφ u (N.bel_sub_rel a hu)
/-- Strong positive introspection ($B_a \varphi \to K_a B_a \varphi$). -/
theorem valid_believe_imp_know_believe (a : Ag) (φ : Formula Ag P) :
    N.Valid (.imp (.believe a φ) (.know a (.believe a φ))) :=
  fun _ hBφ _ hw' u hu ↦ hBφ u (N.belSucc_eq_of_rel hw' ▸ hu)
/-- Strong negative introspection ($\neg B_a \varphi \to K_a \neg B_a \varphi$). -/
theorem valid_not_believe_imp_know_not_believe (a : Ag) (φ : Formula Ag P) :
    N.Valid (.imp (.neg (.believe a φ)) (.know a (.neg (.believe a φ)))) :=
  fun _ hnBφ _ hw' hBw'φ ↦ hnBφ fun u hu ↦ hBw'φ u (N.belSucc_eq_of_rel hw' ▸ hu)
end

section
variable {Ag P W₁ W₂ : Type*} {N₁ : RelationalBeliefModel Ag P W₁}
  {N₂ : RelationalBeliefModel Ag P W₂} {π : W₁ → W₂}

/-- Forth condition for knowledge accessibility $R_a$ under a bounded morphism. -/
theorem IsBoundedMorphism.forth_rel (hπ : IsBoundedMorphism N₁ N₂ π) (a : Ag) (w w' : W₁)
    (h : w ~[N₁.rel a] w') : π w ~[N₂.rel a] π w' := (hπ.frame_rel a).forth h
/-- Back condition for knowledge accessibility $R_a$ under a bounded morphism. -/
theorem IsBoundedMorphism.back_rel (hπ : IsBoundedMorphism N₁ N₂ π) (a : Ag) (w : W₁) (u : W₂)
    (h : π w ~[N₂.rel a] u) : ∃ w' : W₁, w ~[N₁.rel a] w' ∧ π w' = u := (hπ.frame_rel a).back h
/-- Forth condition for belief accessibility $Q_a$ under a bounded morphism. -/
theorem IsBoundedMorphism.forth_bel (hπ : IsBoundedMorphism N₁ N₂ π) (a : Ag) (w w' : W₁)
    (h : w ~[N₁.bel a] w') : π w ~[N₂.bel a] π w' := (hπ.frame_bel a).forth h
/-- Back condition for belief accessibility $Q_a$ under a bounded morphism. -/
theorem IsBoundedMorphism.back_bel (hπ : IsBoundedMorphism N₁ N₂ π) (a : Ag) (w : W₁) (u : W₂)
    (h : π w ~[N₂.bel a] u) : ∃ w' : W₁, w ~[N₁.bel a] w' ∧ π w' = u := (hπ.frame_bel a).back h

/-- Induced bounded morphism on the underlying epistemic `RelationalModel`. -/
theorem IsBoundedMorphism.toRelationalModel (hπ : IsBoundedMorphism N₁ N₂ π) :
    RelationalModel.IsBoundedMorphism N₁.toRelationalModel N₂.toRelationalModel π :=
  ⟨hπ.map_val, hπ.frame_rel⟩

/-- A bounded morphism between relational belief models preserves and reflects satisfaction of
all formulas $\varphi \in \mathcal{L}_{KB}(Ag)$. -/
theorem IsBoundedMorphism.satisfies_iff (hπ : IsBoundedMorphism N₁ N₂ π) (w : W₁)
    (φ : Formula Ag P) : N₁.Satisfies w φ ↔ N₂.Satisfies (π w) φ := by
  induction φ generalizing w with
  | var p => exact hπ.map_val p w
  | bot => rfl
  | imp φ ψ ihφ ihψ => simp only [satisfies_imp, ihφ w, ihψ w]
  | know a φ ih =>
    simp only [satisfies_know, RelationalFrame.mem_succ_iff]
    refine ⟨fun h u hu ↦ ?_, fun h w' hw' ↦ (ih w').2 (h (π w') (hπ.forth_rel a w w' hw'))⟩
    obtain ⟨w', hw', rfl⟩ := hπ.back_rel a w u hu
    exact (ih w').1 (h w' hw')
  | believe a φ ih =>
    simp only [satisfies_believe, RelationalBeliefFrame.mem_belSucc_iff]
    refine ⟨fun h u hu ↦ ?_, fun h w' hw' ↦ (ih w').2 (h (π w') (hπ.forth_bel a w w' hw'))⟩
    obtain ⟨w', hw', rfl⟩ := hπ.back_bel a w u hu
    exact (ih w').1 (h w' hw')

/-- A surjective bounded morphism between relational belief models preserves and reflects
validity of all formulas $\varphi \in \mathcal{L}_{KB}(Ag)$. -/
theorem IsBoundedMorphism.valid_iff_of_surjective (hπ : IsBoundedMorphism N₁ N₂ π)
    (hSurj : Function.Surjective π) (φ : Formula Ag P) : N₁.Valid φ ↔ N₂.Valid φ := by
  simp only [valid_iff]
  refine ⟨fun h₁ u ↦ ?_, fun h₂ w ↦ (hπ.satisfies_iff w φ).2 (h₂ (π w))⟩
  obtain ⟨w, rfl⟩ := hSurj u
  exact (hπ.satisfies_iff w φ).1 (h₁ w)
end

end RelationalBeliefModel

end Papers.arxiv_2512_14647
