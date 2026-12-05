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

public import Papers.arxiv_2512_14647.SimplicialValidity
import Mathlib.Tactic

/-!
# Idempotent Perspective-Shift Simplicial Belief (`KaSCBeliefModel`)

Formalization of the comparison with van Ditmarsch, Goubault, Ledent, and Rajsbaum (*"Knowledge and
Simplicial Complexes"*) in Section 6 (`\label{sec:Conc}`, lines 1441–1490; trivialization on lines
1473–1490) of Adam Bjorndahl and Philip Sink, *"A Semantics for Belief in Simplicial Complexes"*
(`arXiv:2512.14647v2`, `AIML26Submission6.25.26.tex`), under standard Lean axioms:

* `KaSCBeliefModel.shiftedProj`, `KaSCBeliefModel.Satisfies`, and `KaSCBeliefModel.Valid`:
  perspective-shift semantics interpreting belief via $\pi_a(Y) = f_a(\pi_a(X))$.
* Epistemic $\mathsf{S5}$ validities (`valid_know_K`, `valid_know_T`, `valid_know_4`,
  `valid_know_5`), doxastic $\mathsf{K45}$ validities (`valid_believe_K`, `valid_believe_4`,
  `valid_believe_5`), and axiom $\mathsf{D}$ under shift-seriality
  (`KaSCBeliefModel.IsAgentShiftSerial`, `KaSCBeliefModel.IsShiftSerial`).
* Trivialization under `KaSCBeliefModel.HasKnowImpliesBeliefContainment`: under shift-seriality,
  knowledge implies belief across valuations iff $f_a(\pi_a(X)) = \pi_a(X)$ on all facets $X$,
  collapsing $B_a$ to $K_a$.
* Concrete shift-serial counterexample `kaSCCounterexample` over `serialComplex` refuting
  $K_{\mathrm{true}} P \to B_{\mathrm{true}} P$.
-/

@[expose] public section

namespace Papers.arxiv_2512_14647

/-! ### Section 1: Perspective-Shift Semantics and $\mathsf{KD45}$ Validity (`KaSCBeliefModel`) -/

namespace KaSCBeliefModel

variable {Ag P N : Type*}

/-- The shifted $a$-projection $f_a(\pi_a(X))$ of a set of nodes $X$ in a `KaSCBeliefModel`,
defined as the image of $\pi_a(X)$ under $f_a$. -/
def shiftedProj (M : KaSCBeliefModel Ag P N) (a : Ag) (X : Set N) : Set N :=
  M.shift a '' M.proj a X

/-- Definitional expansion of `KaSCBeliefModel.shiftedProj`. -/
theorem shiftedProj_def (M : KaSCBeliefModel Ag P N) (a : Ag) (X : Set N) :
    M.shiftedProj a X = M.shift a '' M.proj a X := rfl

/-- Characterization of membership in `M.shiftedProj a X`. -/
@[simp, grind =]
theorem mem_shiftedProj_iff (M : KaSCBeliefModel Ag P N) {a : Ag} {X : Set N} {n : N} :
    n ∈ M.shiftedProj a X ↔ ∃ m ∈ M.proj a X, M.shift a m = n := Iff.rfl

/-- Every node in $f_a(\pi_a(X))$ has color $a$. -/
theorem color_of_mem_shiftedProj (M : KaSCBeliefModel Ag P N) {a : Ag} {X : Set N} {n : N}
    (hn : n ∈ M.shiftedProj a X) : M.color n = a := by
  rcases M.mem_shiftedProj_iff.mp hn with ⟨m, hm, rfl⟩
  exact M.color_shift a m (M.mem_proj_iff.mp hm).1

/-- For any facet $X \in \mathcal{F}(S)$, the shifted projection $f_a(\pi_a(X))$ is the
singleton $\{f_a(\mathrm{vertex}(X, a))\}$. -/
theorem shiftedProj_eq_singleton (M : KaSCBeliefModel Ag P N) {X : Set N}
    (hX : X ∈ M.facets) (a : Ag) :
    M.shiftedProj a X = {M.shift a (M.isUCF.vertex hX a)} := by
  rw [shiftedProj_def, SimplicialFrame.proj_def, M.isUCF.proj_eq_singleton hX a,
    Set.image_singleton]

/-- For any facet $X \in \mathcal{F}(S)$, $f_a(\pi_a(X)) = \pi_a(X)$ if and only if $f_a$ fixes
the unique $a$-colored vertex of $X$. -/
theorem shiftedProj_eq_proj_iff_shift_vertex_eq (M : KaSCBeliefModel Ag P N) {X : Set N}
    (hX : X ∈ M.facets) (a : Ag) :
    M.shiftedProj a X = M.proj a X ↔
      M.shift a (M.isUCF.vertex hX a) = M.isUCF.vertex hX a := by
  rw [M.shiftedProj_eq_singleton hX a, SimplicialFrame.proj_def,
    M.isUCF.proj_eq_singleton hX a, Set.singleton_eq_singleton_iff]

/-- For any facet $X \in \mathcal{F}(S)$, $f_a(\pi_a(X)) = \pi_a(X)$ if and only if $f_a(n) = n$
for every $a$-colored node $n \in X$. -/
theorem shiftedProj_eq_proj_iff_forall_mem (M : KaSCBeliefModel Ag P N) {X : Set N}
    (hX : X ∈ M.facets) (a : Ag) :
    M.shiftedProj a X = M.proj a X ↔ ∀ n ∈ X, M.color n = a → M.shift a n = n := by
  rw [M.shiftedProj_eq_proj_iff_shift_vertex_eq hX a]
  constructor
  · intro hEq n hnX hnV
    rw [M.isUCF.vertex_unique hX hnX hnV, hEq]
  · intro hAll
    exact hAll (M.isUCF.vertex hX a) (M.isUCF.vertex_mem hX a) (M.isUCF.color_vertex hX a)

/-- Idempotence of `shiftedProj`: if $\pi_a(Y) = f_a(\pi_a(X))$, then
$f_a(\pi_a(Y)) = f_a(\pi_a(X))$. -/
theorem shiftedProj_of_proj_eq_shiftedProj (M : KaSCBeliefModel Ag P N) (a : Ag)
    {X Y : Set N} (h : M.proj a Y = M.shiftedProj a X) :
    M.shiftedProj a Y = M.shiftedProj a X := by
  rw [shiftedProj_def, h, shiftedProj_def]
  ext n
  simp only [Set.mem_image, SimplicialFrame.mem_proj_iff]
  constructor
  · rintro ⟨m, ⟨k, ⟨hk_col, hkX⟩, rfl⟩, rfl⟩
    exact ⟨k, ⟨hk_col, hkX⟩, (M.idempotent_shift a k hk_col).symm⟩
  · rintro ⟨k, ⟨hk_col, hkX⟩, rfl⟩
    exact ⟨M.shift a k, ⟨k, ⟨hk_col, hkX⟩, rfl⟩, M.idempotent_shift a k hk_col⟩

/-- Satisfaction of a formula $\varphi \in \mathcal{L}_{KB}(Ag)$ at a facet $X$ in a
`KaSCBeliefModel`, interpreting knowledge via $\pi_a(Y) = \pi_a(X)$ and belief via
$\pi_a(Y) = f_a(\pi_a(X))$. -/
def Satisfies (M : KaSCBeliefModel Ag P N) (X : Set N) : Formula Ag P → Prop
  | .var p => X ∈ M.val p
  | .bot => False
  | .imp φ ψ => M.Satisfies X φ → M.Satisfies X ψ
  | .know a φ => ∀ Y ∈ M.facets, M.proj a Y = M.proj a X → M.Satisfies Y φ
  | .believe a φ => ∀ Y ∈ M.facets, M.proj a Y = M.shiftedProj a X → M.Satisfies Y φ

section Clauses
variable (M : KaSCBeliefModel Ag P N) (X : Set N)

/-- Satisfaction clause for propositional variables in `KaSCBeliefModel`. -/
@[simp, grind =] theorem satisfies_var (p : P) : M.Satisfies X (.var p) ↔ X ∈ M.val p := Iff.rfl
/-- Satisfaction clause for $\bot$ in `KaSCBeliefModel`. -/
@[simp, grind =] theorem satisfies_bot : M.Satisfies X .bot ↔ False := Iff.rfl
/-- Satisfaction clause for implication in `KaSCBeliefModel`. -/
@[simp, grind =] theorem satisfies_imp (φ ψ : Formula Ag P) :
    M.Satisfies X (.imp φ ψ) ↔ (M.Satisfies X φ → M.Satisfies X ψ) := Iff.rfl
/-- Satisfaction clause for knowledge $K_a \varphi$ in `KaSCBeliefModel`. -/
@[simp, grind =] theorem satisfies_know (a : Ag) (φ : Formula Ag P) :
    M.Satisfies X (.know a φ) ↔
      ∀ Y ∈ M.facets, M.proj a Y = M.proj a X → M.Satisfies Y φ := Iff.rfl
/-- Satisfaction clause for belief $B_a \varphi$ in `KaSCBeliefModel`. -/
@[simp, grind =] theorem satisfies_believe (a : Ag) (φ : Formula Ag P) :
    M.Satisfies X (.believe a φ) ↔
      ∀ Y ∈ M.facets, M.proj a Y = M.shiftedProj a X → M.Satisfies Y φ := Iff.rfl
/-- Satisfaction clause for negation $\neg \varphi$ in `KaSCBeliefModel`. -/
@[simp, grind =] theorem satisfies_neg (φ : Formula Ag P) :
    M.Satisfies X φ.neg ↔ ¬ M.Satisfies X φ := by
  rw [Formula.neg_def, satisfies_imp, satisfies_bot]
/-- Satisfaction clause for truth $\top$ in `KaSCBeliefModel`. -/
@[simp, grind =] theorem satisfies_top : M.Satisfies X .top ↔ True := by
  simp only [Formula.top_def, satisfies_neg, satisfies_bot, not_false_eq_true]
/-- Satisfaction clause for disjunction $\varphi \lor \psi$ in `KaSCBeliefModel`. -/
@[simp, grind =] theorem satisfies_or (φ ψ : Formula Ag P) :
    M.Satisfies X (φ.or ψ) ↔ (M.Satisfies X φ ∨ M.Satisfies X ψ) := by
  simp only [Formula.or_def, satisfies_imp, satisfies_neg]; tauto
/-- Satisfaction clause for conjunction $\varphi \land \psi$ in `KaSCBeliefModel`. -/
@[simp, grind =] theorem satisfies_and (φ ψ : Formula Ag P) :
    M.Satisfies X (φ.and ψ) ↔ (M.Satisfies X φ ∧ M.Satisfies X ψ) := by
  simp only [Formula.and_def, satisfies_neg, satisfies_imp]; tauto
/-- Satisfaction clause for bi-implication $\varphi \leftrightarrow \psi$ in
`KaSCBeliefModel`. -/
@[simp, grind =] theorem satisfies_iff (φ ψ : Formula Ag P) :
    M.Satisfies X (φ.iff ψ) ↔ (M.Satisfies X φ ↔ M.Satisfies X ψ) := by
  simp only [Formula.iff_def, satisfies_and, satisfies_imp]; tauto
end Clauses

/-- A formula $\varphi \in \mathcal{L}_{KB}(Ag)$ is valid in a `KaSCBeliefModel` $\mathcal{M}$
($\mathcal{M} \models \varphi$) if $\mathcal{M}, X \models \varphi$ for every facet
$X \in \mathcal{F}(S)$. -/
def Valid (M : KaSCBeliefModel Ag P N) (φ : Formula Ag P) : Prop :=
  ∀ X ∈ M.facets, M.Satisfies X φ
/-- Definitional expansion of `KaSCBeliefModel.Valid`. -/
theorem valid_def (M : KaSCBeliefModel Ag P N) (φ : Formula Ag P) :
    M.Valid φ = (∀ X ∈ M.facets, M.Satisfies X φ) := rfl
/-- Characterization of `KaSCBeliefModel.Valid`. -/
@[simp, grind =] theorem valid_iff (M : KaSCBeliefModel Ag P N) (φ : Formula Ag P) :
    M.Valid φ ↔ ∀ X ∈ M.facets, M.Satisfies X φ := Iff.rfl

section ModalValidities
variable (M : KaSCBeliefModel Ag P N) (a : Ag) (φ ψ : Formula Ag P)

/-- Distribution axiom $K$ for knowledge in `KaSCBeliefModel`:
$\mathcal{M} \models K_a(\varphi \to \psi) \to (K_a \varphi \to K_a \psi)$. -/
theorem valid_know_K :
    M.Valid (.imp (.know a (.imp φ ψ)) (.imp (.know a φ) (.know a ψ))) :=
  fun _ _ hKimp hKφ Y hY hπ => hKimp Y hY hπ (hKφ Y hY hπ)
/-- Factivity of knowledge (axiom $T$) in `KaSCBeliefModel`:
$\mathcal{M} \models K_a \varphi \to \varphi$. -/
theorem valid_know_T : M.Valid (.imp (.know a φ) φ) :=
  fun X hX hKφ => hKφ X hX rfl
/-- Positive introspection for knowledge (axiom $4$) in `KaSCBeliefModel`:
$\mathcal{M} \models K_a \varphi \to K_a K_a \varphi$. -/
theorem valid_know_4 : M.Valid (.imp (.know a φ) (.know a (.know a φ))) :=
  fun _ _ hKφ _ _ hπYX Z hZ hπZY => hKφ Z hZ (hπZY.trans hπYX)
/-- Negative introspection for knowledge (axiom $5$) in `KaSCBeliefModel`:
$\mathcal{M} \models \neg K_a \varphi \to K_a \neg K_a \varphi$. -/
theorem valid_know_5 : M.Valid (.imp (.neg (.know a φ)) (.know a (.neg (.know a φ)))) := by
  simp only [valid_iff, satisfies_imp, satisfies_neg, satisfies_know]
  exact fun _ _ hnKφ _ _ hπYX hKYφ => hnKφ (fun Z hZ hπZX => hKYφ Z hZ (hπZX.trans hπYX.symm))
/-- Distribution axiom $K$ for belief in `KaSCBeliefModel`:
$\mathcal{M} \models B_a(\varphi \to \psi) \to (B_a \varphi \to B_a \psi)$. -/
theorem valid_believe_K :
    M.Valid (.imp (.believe a (.imp φ ψ)) (.imp (.believe a φ) (.believe a ψ))) :=
  fun _ _ hBimp hBφ Y hY hπ => hBimp Y hY hπ (hBφ Y hY hπ)
/-- Positive introspection for belief (axiom $4$) in `KaSCBeliefModel`:
$\mathcal{M} \models B_a \varphi \to B_a B_a \varphi$, using idempotence of $f_a$. -/
theorem valid_believe_4 : M.Valid (.imp (.believe a φ) (.believe a (.believe a φ))) :=
  fun _ _ hBφ _ _ hπYX Z hZ hπZY =>
    hBφ Z hZ (hπZY.trans (M.shiftedProj_of_proj_eq_shiftedProj a hπYX))
/-- Negative introspection for belief (axiom $5$) in `KaSCBeliefModel`:
$\mathcal{M} \models \neg B_a \varphi \to B_a \neg B_a \varphi$, using idempotence of $f_a$. -/
theorem valid_believe_5 :
    M.Valid (.imp (.neg (.believe a φ)) (.believe a (.neg (.believe a φ)))) := by
  simp only [valid_iff, satisfies_imp, satisfies_neg, satisfies_believe]
  exact fun _ _ hnBφ _ _ hπYX hBYφ =>
    hnBφ (fun Z hZ hπZX =>
      hBYφ Z hZ (hπZX.trans (M.shiftedProj_of_proj_eq_shiftedProj a hπYX).symm))
end ModalValidities

/-- Agent $a$'s perspective shift $f_a$ is shift-serial if for every facet
$X \in \mathcal{F}(S)$, the shifted perspective $f_a(\pi_a(X))$ appears as $\pi_a(Y)$ for at
least one facet $Y \in \mathcal{F}(S)$. -/
def IsAgentShiftSerial (M : KaSCBeliefModel Ag P N) (a : Ag) : Prop :=
  ∀ X ∈ M.facets, ∃ Y ∈ M.facets, M.proj a Y = M.shiftedProj a X

/-- Definitional expansion of `KaSCBeliefModel.IsAgentShiftSerial`. -/
theorem isAgentShiftSerial_def (M : KaSCBeliefModel Ag P N) (a : Ag) :
    M.IsAgentShiftSerial a =
      (∀ X ∈ M.facets, ∃ Y ∈ M.facets, M.proj a Y = M.shiftedProj a X) := rfl

/-- Characterization of `KaSCBeliefModel.IsAgentShiftSerial`. -/
@[simp, grind =]
theorem isAgentShiftSerial_iff (M : KaSCBeliefModel Ag P N) (a : Ag) :
    M.IsAgentShiftSerial a ↔
      ∀ X ∈ M.facets, ∃ Y ∈ M.facets, M.proj a Y = M.shiftedProj a X := Iff.rfl

/-- A `KaSCBeliefModel` is shift-serial if `IsAgentShiftSerial` holds for every agent
$a \in Ag$. -/
def IsShiftSerial (M : KaSCBeliefModel Ag P N) : Prop :=
  ∀ a : Ag, M.IsAgentShiftSerial a

/-- Definitional expansion of `KaSCBeliefModel.IsShiftSerial`. -/
theorem isShiftSerial_def (M : KaSCBeliefModel Ag P N) :
    M.IsShiftSerial = (∀ a : Ag, M.IsAgentShiftSerial a) := rfl

/-- Characterization of `KaSCBeliefModel.IsShiftSerial`. -/
@[simp, grind =]
theorem isShiftSerial_iff (M : KaSCBeliefModel Ag P N) :
    M.IsShiftSerial ↔
      ∀ a : Ag, ∀ X ∈ M.facets, ∃ Y ∈ M.facets, M.proj a Y = M.shiftedProj a X := Iff.rfl

/-- Under `IsAgentShiftSerial`, the belief consistency axiom $D$
($B_a \varphi \to \neg B_a \neg \varphi$) is valid for agent $a$. -/
theorem IsAgentShiftSerial.valid_believe_D {M : KaSCBeliefModel Ag P N} {a : Ag}
    (hSer : M.IsAgentShiftSerial a) (φ : Formula Ag P) :
    M.Valid (.imp (.believe a φ) (.neg (.believe a (.neg φ)))) := by
  simp only [valid_iff, satisfies_imp, satisfies_neg, satisfies_believe]
  intro X hX hBφ hBnφ
  obtain ⟨Y, hY, hπYX⟩ := hSer X hX
  exact hBnφ Y hY hπYX (hBφ Y hY hπYX)

/-- Under `IsShiftSerial`, the belief consistency axiom $D$
($B_a \varphi \to \neg B_a \neg \varphi$) is valid in $\mathcal{M}$ for every agent $a$. -/
theorem IsShiftSerial.valid_believe_D {M : KaSCBeliefModel Ag P N}
    (hSer : M.IsShiftSerial) (a : Ag) (φ : Formula Ag P) :
    M.Valid (.imp (.believe a φ) (.neg (.believe a (.neg φ)))) :=
  (hSer a).valid_believe_D φ

/-- Under `IsShiftSerial`, $\neg B_a \bot$ is valid in $\mathcal{M}$ for every agent $a$. -/
theorem IsShiftSerial.valid_not_believe_bot {M : KaSCBeliefModel Ag P N}
    (hSer : M.IsShiftSerial) (a : Ag) :
    M.Valid (.neg (.believe a .bot)) := by
  simp only [valid_iff, satisfies_neg, satisfies_believe, satisfies_bot]
  intro X hX hBbot
  obtain ⟨Y, hY, hπYX⟩ := hSer a X hX
  exact hBbot Y hY hπYX

/-- Shift-seriality is equivalent to validity of $\neg B_a \bot$ for all agents $a$. -/
theorem isShiftSerial_iff_forall_valid_not_believe_bot (M : KaSCBeliefModel Ag P N) :
    M.IsShiftSerial ↔ ∀ a : Ag, M.Valid (.neg (.believe a .bot)) := by
  refine ⟨fun hSer a => hSer.valid_not_believe_bot a, fun hVal a X hX => ?_⟩
  by_contra hNo
  have hBbot : M.Satisfies X (.believe a .bot) := fun Y hY hπYX => hNo ⟨Y, hY, hπYX⟩
  exact (satisfies_neg M X (.believe a .bot)).mp (hVal a X hX) hBbot

/-! ### Section 2: Trivialization Under Knowledge Implies Belief -/

/-- The facet-containment condition for agent $a$ in a `KaSCBeliefModel` required for
$K_a \varphi \to B_a \varphi$ to hold across all valuations: for every facet
$X \in \mathcal{F}(S)$,
$\{Y \in \mathcal{F}(S) \mid f_a(\pi_a(X)) = \pi_a(Y)\} \subseteq
\{Y \in \mathcal{F}(S) \mid \pi_a(X) = \pi_a(Y)\}$. -/
def HasKnowImpliesBeliefContainment (M : KaSCBeliefModel Ag P N) (a : Ag) : Prop :=
  ∀ X ∈ M.facets,
    {Y ∈ M.facets | M.shiftedProj a X = M.proj a Y} ⊆
      {Y ∈ M.facets | M.proj a X = M.proj a Y}

/-- Definitional expansion of `KaSCBeliefModel.HasKnowImpliesBeliefContainment`. -/
theorem hasKnowImpliesBeliefContainment_def (M : KaSCBeliefModel Ag P N) (a : Ag) :
    M.HasKnowImpliesBeliefContainment a =
      (∀ X ∈ M.facets,
        {Y ∈ M.facets | M.shiftedProj a X = M.proj a Y} ⊆
          {Y ∈ M.facets | M.proj a X = M.proj a Y}) := rfl

/-- Characterization of `KaSCBeliefModel.HasKnowImpliesBeliefContainment`. -/
@[simp, grind =]
theorem hasKnowImpliesBeliefContainment_iff (M : KaSCBeliefModel Ag P N) (a : Ag) :
    M.HasKnowImpliesBeliefContainment a ↔
      ∀ X ∈ M.facets,
        {Y ∈ M.facets | M.shiftedProj a X = M.proj a Y} ⊆
          {Y ∈ M.facets | M.proj a X = M.proj a Y} := Iff.rfl

/-- If `M.HasKnowImpliesBeliefContainment a` holds, then $K_a \varphi \to B_a \varphi$ is valid
in $\mathcal{M}$ for every formula $\varphi$. -/
theorem HasKnowImpliesBeliefContainment.valid_know_imp_believe
    {M : KaSCBeliefModel Ag P N} {a : Ag}
    (hCont : M.HasKnowImpliesBeliefContainment a) (φ : Formula Ag P) :
    M.Valid (.imp (.know a φ) (.believe a φ)) := by
  intro X hX hKφ Y hY hπYX
  have hMem : Y ∈ {Y ∈ M.facets | M.proj a X = M.proj a Y} :=
    hCont X hX ⟨hY, hπYX.symm⟩
  exact hKφ Y hY hMem.2.symm

/-- Under shift-seriality for agent $a$, the containment condition
`M.HasKnowImpliesBeliefContainment a` holds if and only if $f_a(\pi_a(X)) = \pi_a(X)$ for every
facet $X \in \mathcal{F}(S)$. -/
theorem IsAgentShiftSerial.hasKnowImpliesBeliefContainment_iff_shiftedProj_eq_proj
    {M : KaSCBeliefModel Ag P N} {a : Ag} (hSer : M.IsAgentShiftSerial a) :
    M.HasKnowImpliesBeliefContainment a ↔
      ∀ X ∈ M.facets, M.shiftedProj a X = M.proj a X := by
  constructor
  · intro hCont X hX
    obtain ⟨Y, hY, hπYX⟩ := hSer X hX
    have hMem : Y ∈ {Y ∈ M.facets | M.proj a X = M.proj a Y} :=
      hCont X hX ⟨hY, hπYX.symm⟩
    exact hπYX.symm.trans hMem.2.symm
  · intro hEq X hX Y hY
    exact ⟨hY.1, (hEq X hX).symm.trans hY.2⟩

/-- Under `IsShiftSerial`, the containment condition `M.HasKnowImpliesBeliefContainment a` holds
if and only if $f_a(\pi_a(X)) = \pi_a(X)$ for every facet $X \in \mathcal{F}(S)$. -/
theorem hasKnowImpliesBeliefContainment_iff_shiftedProj_eq_proj
    {M : KaSCBeliefModel Ag P N} (hSer : M.IsShiftSerial) (a : Ag) :
    M.HasKnowImpliesBeliefContainment a ↔
      ∀ X ∈ M.facets, M.shiftedProj a X = M.proj a X :=
  (hSer a).hasKnowImpliesBeliefContainment_iff_shiftedProj_eq_proj

/-- Under `IsShiftSerial` and UCF, the containment condition
`M.HasKnowImpliesBeliefContainment a` holds if and only if $f_a$ acts as the identity on all
$a$-colored vertices belonging to facets of $S$. -/
theorem hasKnowImpliesBeliefContainment_iff_shift_eq_self
    {M : KaSCBeliefModel Ag P N} (hSer : M.IsShiftSerial) (a : Ag) :
    M.HasKnowImpliesBeliefContainment a ↔
      ∀ X ∈ M.facets, ∀ n ∈ X, M.color n = a → M.shift a n = n := by
  rw [hasKnowImpliesBeliefContainment_iff_shiftedProj_eq_proj hSer a]
  exact forall₂_congr (fun X hX => M.shiftedProj_eq_proj_iff_forall_mem hX a)

/-- If every vertex $n \in N$ belongs to at least one facet $Y \in \mathcal{F}(S)$, then every
`KaSCBeliefModel` is automatically shift-serial (and hence validates Axiom $\mathsf{D}$). -/
theorem isShiftSerial_of_forall_mem_facets (M : KaSCBeliefModel Ag P N)
    (hCov : ∀ n : N, ∃ Y ∈ M.facets, n ∈ Y) : M.IsShiftSerial := by
  intro a X hX
  let m : N := M.shift a (M.isUCF.vertex hX a)
  have hmCol : M.color m = a := M.color_shift a _ (M.isUCF.color_vertex hX a)
  obtain ⟨Y, hY, hmY⟩ := hCov m
  refine ⟨Y, hY, ?_⟩
  rw [M.shiftedProj_eq_singleton hX a, SimplicialFrame.proj_def, M.isUCF.proj_eq_singleton hY a,
    Set.singleton_eq_singleton_iff]
  exact (M.isUCF.vertex_unique hY hmY hmCol).symm

/-- When every node $n \in N$ belongs to at least one facet of $S$, the containment condition
`M.HasKnowImpliesBeliefContainment a` holds if and only if $f_a$ is the identity on $V^{-1}(a)$. -/
theorem hasKnowImpliesBeliefContainment_iff_shift_eq_id_on_color
    {M : KaSCBeliefModel Ag P N} (hCov : ∀ n : N, ∃ Y ∈ M.facets, n ∈ Y) (a : Ag) :
    M.HasKnowImpliesBeliefContainment a ↔ ∀ n : N, M.color n = a → M.shift a n = n := by
  rw [hasKnowImpliesBeliefContainment_iff_shift_eq_self (M.isShiftSerial_of_forall_mem_facets hCov)]
  refine ⟨fun h n hn => ?_, fun h X _ n _ hn => h n hn⟩
  obtain ⟨Y, hY, hnY⟩ := hCov n
  exact h Y hY n hnY hn

/-- Frame-validity characterization of `HasKnowImpliesBeliefContainment` (Section 6, lines
1473–1477 of `AIML26Submission6.25.26.tex`, `arXiv:2512.14647v2`): for any
atom `p : P`, $K_a P \to B_a P$ is valid for every valuation on the underlying `KaSCBeliefModel`
frame if and only if `M.HasKnowImpliesBeliefContainment a`. -/
theorem valid_know_imp_believe_forall_val_iff_hasKnowImpliesBeliefContainment
    (M : KaSCBeliefModel Ag P N) (a : Ag) (p : P) :
    (∀ val' : P → Set (Set N),
        ({ M with val := val' } : KaSCBeliefModel Ag P N).Valid
          (.imp (.know a (.var p)) (.believe a (.var p)))) ↔
      M.HasKnowImpliesBeliefContainment a := by
  constructor
  · intro hAll X hX Y hY
    let M' : KaSCBeliefModel Ag P N :=
      { M with val := fun _ => {Z ∈ M.facets | M.proj a X = M.proj a Z} }
    have hK : M'.Satisfies X (.know a (.var p)) := fun Z hZ hπ => ⟨hZ, hπ.symm⟩
    exact hAll (fun _ => {Z ∈ M.facets | M.proj a X = M.proj a Z}) X hX hK Y hY.1 hY.2.symm
  · intro hCont val'
    exact HasKnowImpliesBeliefContainment.valid_know_imp_believe
      (M := { M with val := val' }) hCont (.var p)

/-- Trivialization of belief under `HasKnowImpliesBeliefContainment` and shift-seriality: for
every facet $X \in \mathcal{F}(S)$ and every formula $\varphi \in \mathcal{L}_{KB}(Ag)$,
$\mathcal{M}, X \models B_a \varphi \iff \mathcal{M}, X \models K_a \varphi$. -/
theorem satisfies_believe_iff_know_of_hasKnowImpliesBeliefContainment
    {M : KaSCBeliefModel Ag P N} (hSer : M.IsShiftSerial) {a : Ag}
    (hCont : M.HasKnowImpliesBeliefContainment a) {X : Set N} (hX : X ∈ M.facets)
    (φ : Formula Ag P) :
    M.Satisfies X (.believe a φ) ↔ M.Satisfies X (.know a φ) := by
  have hEq : M.shiftedProj a X = M.proj a X :=
    (hasKnowImpliesBeliefContainment_iff_shiftedProj_eq_proj hSer a).1 hCont X hX
  simp [hEq]

/-- End-to-end trivialization (Section 6, lines 1473–1490 of
`AIML26Submission6.25.26.tex`, `arXiv:2512.14647v2`): if a shift-serial `KaSCBeliefModel` frame
validates $K_a P \to B_a P$ across all valuations, then $f_a$ fixes every $a$-colored facet vertex
and $B_a \varphi$ coincides with $K_a \varphi$ at every facet $X \in \mathcal{F}(S)$. -/
theorem satisfies_believe_iff_know_of_forall_val_valid_know_imp_believe
    {M : KaSCBeliefModel Ag P N} (hSer : M.IsShiftSerial) {a : Ag} (p : P)
    (hAll : ∀ val' : P → Set (Set N),
      ({ M with val := val' } : KaSCBeliefModel Ag P N).Valid
        (.imp (.know a (.var p)) (.believe a (.var p))))
    {X : Set N} (hX : X ∈ M.facets) (φ : Formula Ag P) :
    M.Satisfies X (.believe a φ) ↔ M.Satisfies X (.know a φ) :=
  satisfies_believe_iff_know_of_hasKnowImpliesBeliefContainment hSer
    ((M.valid_know_imp_believe_forall_val_iff_hasKnowImpliesBeliefContainment a p).1 hAll) hX φ

end KaSCBeliefModel

/-! ### Section 3: Concrete Shift-Serial `KaSCBeliefModel` Refuting $K_a P \to B_a P$ -/

/-- Idempotent perspective shift on `serialComplex`: maps every node to `0` for agent `false`
and to `1` for agent `true`. -/
def kaSCShift (a : Bool) (_ : Fin 3) : Fin 3 := if a then 1 else 0

/-- `kaSCShift a` always produces an $a$-colored node under `serialColor`. -/
theorem serialColor_kaSCShift (a : Bool) (n : Fin 3) :
    serialColor (kaSCShift a n) = a := by
  cases a <;> rfl

/-- `kaSCShift a` is idempotent. -/
theorem idempotent_kaSCShift (a : Bool) (n : Fin 3) :
    kaSCShift a (kaSCShift a n) = kaSCShift a n := rfl

/-- Concrete `KaSCBeliefModel` over `serialComplex` with facets $\{0, 1\}$ and $\{0, 2\}$, where
the valuation of atom `()` is $\{\{0, 2\}\}$ and agent `true`'s shift maps both `true`-colored
perspectives `1` and `2` to `1`. -/
def kaSCCounterexample : KaSCBeliefModel Bool Unit (Fin 3) where
  color := serialColor
  complex := serialComplex
  isUCF := isUCF_serialComplex
  val := fun _ => {serialFacet02}
  shift := kaSCShift
  color_shift := fun a n _ => serialColor_kaSCShift a n
  idempotent_shift := fun a n _ => idempotent_kaSCShift a n

private theorem mem_serialFacet01_iff {n : Fin 3} : n ∈ serialFacet01 ↔ n = 0 ∨ n = 1 := Iff.rfl

private theorem mem_serialFacet02_iff {n : Fin 3} : n ∈ serialFacet02 ↔ n = 0 ∨ n = 2 := Iff.rfl

private theorem serialFacet01_mem_kaSC : serialFacet01 ∈ kaSCCounterexample.facets := by
  change serialFacet01 ∈ serialComplex.facets
  rw [facets_serialComplex]; simp

private theorem serialFacet02_mem_kaSC : serialFacet02 ∈ kaSCCounterexample.facets := by
  change serialFacet02 ∈ serialComplex.facets
  rw [facets_serialComplex]; simp

/-- In `kaSCCounterexample`, the shifted projection of any facet $X \in \mathcal{F}(S)$ for any
agent $a$ coincides with the $a$-projection of `serialFacet01 = {0, 1}`. -/
theorem proj_serialFacet01_eq_shiftedProj_kaSCCounterexample (a : Bool) {X : Set (Fin 3)}
    (hX : X ∈ kaSCCounterexample.facets) :
    kaSCCounterexample.proj a serialFacet01 = kaSCCounterexample.shiftedProj a X := by
  change X ∈ serialComplex.facets at hX
  rw [facets_serialComplex, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  ext n
  rcases hX with rfl | rfl <;> cases a <;>
    simp only [SimplicialFrame.mem_proj_iff, KaSCBeliefModel.mem_shiftedProj_iff,
      kaSCCounterexample, kaSCShift, mem_serialFacet01_iff, mem_serialFacet02_iff] <;>
    fin_cases n <;> decide

/-- `kaSCCounterexample` is shift-serial (so its belief operators satisfy all $\mathsf{KD45}$
axioms). -/
theorem isShiftSerial_kaSCCounterexample : kaSCCounterexample.IsShiftSerial :=
  fun a _ hX =>
    ⟨serialFacet01, serialFacet01_mem_kaSC,
      proj_serialFacet01_eq_shiftedProj_kaSCCounterexample a hX⟩

/-- At facet `serialFacet02 = {0, 2}` in `kaSCCounterexample`, agent `true` knows the atom `()`
($K_{\mathrm{true}} P$) but does not believe `()` ($\neg B_{\mathrm{true}} P$). -/
theorem satisfies_know_and_not_believe_kaSCCounterexample :
    kaSCCounterexample.Satisfies serialFacet02 (.know true (.var ())) ∧
      ¬ kaSCCounterexample.Satisfies serialFacet02 (.believe true (.var ())) := by
  refine ⟨?_, ?_⟩
  · intro Y hY hπ
    change Y ∈ serialComplex.facets at hY
    rw [facets_serialComplex, Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl
    · have h2 : (2 : Fin 3) ∈ kaSCCounterexample.proj true serialFacet02 :=
        kaSCCounterexample.mem_proj_iff.mpr ⟨rfl, mem_serialFacet02_iff.mpr (Or.inr rfl)⟩
      rw [← hπ] at h2
      have h2_in_01 : (2 : Fin 3) ∈ serialFacet01 :=
        (kaSCCounterexample.mem_proj_iff.mp h2).2
      simp [mem_serialFacet01_iff] at h2_in_01
    · simp [kaSCCounterexample]
  · intro hBel
    have hSat01 : kaSCCounterexample.Satisfies serialFacet01 (.var ()) :=
      hBel serialFacet01 serialFacet01_mem_kaSC
        (proj_serialFacet01_eq_shiftedProj_kaSCCounterexample true serialFacet02_mem_kaSC)
    have hEq : serialFacet01 = serialFacet02 := by simpa [kaSCCounterexample] using hSat01
    have h1 : (1 : Fin 3) ∈ serialFacet02 := hEq ▸ mem_serialFacet01_iff.mpr (Or.inr rfl)
    simp [mem_serialFacet02_iff] at h1

/-- The principle "knowledge implies belief" ($K_a P \to B_a P$) is not valid on the
shift-serial model `kaSCCounterexample`. -/
theorem not_valid_know_imp_believe_kaSCCounterexample :
    ¬ kaSCCounterexample.Valid (.imp (.know true (.var ())) (.believe true (.var ()))) := by
  intro hValid
  obtain ⟨hK, hnB⟩ := satisfies_know_and_not_believe_kaSCCounterexample
  exact hnB (hValid serialFacet02 serialFacet02_mem_kaSC hK)

end Papers.arxiv_2512_14647
