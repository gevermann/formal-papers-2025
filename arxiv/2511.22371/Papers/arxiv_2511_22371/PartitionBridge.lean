module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Khaitovich and Aybüke Özgün,
   "Hyperintensional Intention", arXiv:2511.22371 (v1), https://arxiv.org/abs/2511.22371
   (EPTCS 437, 2025, pp. 48–64, doi:10.4204/EPTCS.437.8). Original paper copyright (c) 2025
   Khaitovich & Özgün, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22371.Semantics
public import Papers.arxiv_2511_22371.Partitions

/-!
# Formula-Level Subject Matters and the Decision-Problem-to-Partition Bridge

Bridges the syntactic classical propositional and bi-modal intention languages of
`Papers.arxiv_2511_22371.Semantics` with the partition-based decision problems of
`Papers.arxiv_2511_22371.Partitions`, formalizing Section 3 (`\label{def:subject_matters}` and
`\label{def:definability_revised}` at the formula level) and Appendix A (`\label{part:s4.2}`,
Propositions 1–3) of Daniil Khaitovich and Aybüke Özgün, *"Hyperintensional Intention"*
(`arXiv:2511.22371v1`, EPTCS 437, 2025, pp. 48–64).
-/

public section

namespace Papers.arxiv_2511_22371

universe u w v

/-! ### Formula-level subject matters -/

section FormulaSubjectMatters

variable {Atom : Type u} {W : Type w}

namespace CPLFormula

/-- Recursive Lewisian subject-matter partition $sm(\varphi)$ of a classical propositional formula
$\varphi \in \mathcal{L}_{CPL}$ under valuation `V : Atom → Set W`. -/
@[expose] def subjectMatter (V : Atom → Set W) : CPLFormula Atom → DecisionPartition W
  | .top => ⊤
  | .var p => propSubjectMatter (V p)
  | .neg φ => φ.subjectMatter V
  | .or φ ψ => φ.subjectMatter V ⊓ ψ.subjectMatter V
  | .and φ ψ => φ.subjectMatter V ⊓ ψ.subjectMatter V

/-- Structural expansion of `CPLFormula.subjectMatter`. -/
theorem subjectMatter_def (V : Atom → Set W) (φ : CPLFormula Atom) :
    φ.subjectMatter V = match φ with
      | .top => ⊤ | .var p => propSubjectMatter (V p) | .neg ψ => ψ.subjectMatter V
      | .or ψ χ => ψ.subjectMatter V ⊓ χ.subjectMatter V
      | .and ψ χ => ψ.subjectMatter V ⊓ χ.subjectMatter V := by
  cases φ <;> rfl

/-- The subject matter of $\top$ is the top decision partition. -/
@[simp, grind =] theorem subjectMatter_top (V : Atom → Set W) :
    (.top : CPLFormula Atom).subjectMatter V = ⊤ := rfl
/-- The subject matter of an atomic proposition $p$ is `propSubjectMatter (V p)`. -/
@[simp, grind =] theorem subjectMatter_var (V : Atom → Set W) (p : Atom) :
    (var p).subjectMatter V = propSubjectMatter (V p) := rfl
/-- The subject matter of $\neg \varphi$ coincides with the subject matter of $\varphi$. -/
@[simp, grind =] theorem subjectMatter_neg (V : Atom → Set W) (φ : CPLFormula Atom) :
    φ.neg.subjectMatter V = φ.subjectMatter V := rfl
/-- The subject matter of $\varphi \lor \psi$ is the meet of the subject matters of $\varphi$ and
$\psi$. -/
@[simp, grind =] theorem subjectMatter_or (V : Atom → Set W) (φ ψ : CPLFormula Atom) :
    (φ.or ψ).subjectMatter V = φ.subjectMatter V ⊓ ψ.subjectMatter V := rfl
/-- The subject matter of $\varphi \land \psi$ is the meet of the subject matters of $\varphi$ and
$\psi$. -/
@[simp, grind =] theorem subjectMatter_and (V : Atom → Set W) (φ ψ : CPLFormula Atom) :
    (φ.and ψ).subjectMatter V = φ.subjectMatter V ⊓ ψ.subjectMatter V := rfl
/-- The subject matter of $\bot$ is the top decision partition. -/
@[simp, grind =] theorem subjectMatter_bot (V : Atom → Set W) :
    (bot : CPLFormula Atom).subjectMatter V = ⊤ := rfl
/-- The subject matter of $\varphi \to \psi$ is the meet of the subject matters of $\varphi$ and
$\psi$. -/
@[simp, grind =] theorem subjectMatter_imp (V : Atom → Set W) (φ ψ : CPLFormula Atom) :
    (φ.imp ψ).subjectMatter V = φ.subjectMatter V ⊓ ψ.subjectMatter V := rfl

/-- The subject matter of $\varphi \leftrightarrow \psi$ is the meet of the subject matters of
$\varphi$ and $\psi$. -/
@[simp, grind =] theorem subjectMatter_biimp (V : Atom → Set W) (φ ψ : CPLFormula Atom) :
    (φ.biimp ψ).subjectMatter V = φ.subjectMatter V ⊓ ψ.subjectMatter V := by
  rw [biimp_def, subjectMatter_and, subjectMatter_imp, subjectMatter_imp,
    inf_comm (ψ.subjectMatter V), inf_idem]

/-- The subject matter of $p \lor \neg p$ is `propSubjectMatter (V p)`. -/
@[simp, grind =] theorem subjectMatter_atomTaut (V : Atom → Set W) (p : Atom) :
    (atomTaut p).subjectMatter V = propSubjectMatter (V p) := by
  rw [atomTaut_def, subjectMatter_or, subjectMatter_neg, subjectMatter_var, inf_idem]

/-- On a nonempty world space, the cells of $sm(\top)$ are `{Set.univ}`. -/
theorem coe_subjectMatter_top [Nonempty W] (V : Atom → Set W) :
    (((.top : CPLFormula Atom).subjectMatter V : DecisionPartition W) : Set (Set W)) =
      {Set.univ} :=
  parts_top_decisionPartition

/-- The cells of $sm(p)$ are `{V p, (V p)ᶜ} \ {∅}`. -/
theorem coe_subjectMatter_var (V : Atom → Set W) (p : Atom) :
    (((var p).subjectMatter V : DecisionPartition W) : Set (Set W)) = {V p, (V p)ᶜ} \ {∅} :=
  coe_propSubjectMatter (V p)

/-- The cells of $sm(\varphi \lor \psi)$ are all nonempty pairwise intersections of cells from
$sm(\varphi)$ and $sm(\psi)$. -/
theorem coe_subjectMatter_or (V : Atom → Set W) (φ ψ : CPLFormula Atom) :
    (((φ.or ψ).subjectMatter V : DecisionPartition W) : Set (Set W)) =
      {Z : Set W | ∃ X ∈ φ.subjectMatter V, ∃ Y ∈ ψ.subjectMatter V, Z = X ∩ Y} \ {∅} :=
  coe_inf_decisionPartition (φ.subjectMatter V) (ψ.subjectMatter V)

/-- The cells of $sm(\varphi \land \psi)$ are all nonempty pairwise intersections of cells from
$sm(\varphi)$ and $sm(\psi)$. -/
theorem coe_subjectMatter_and (V : Atom → Set W) (φ ψ : CPLFormula Atom) :
    (((φ.and ψ).subjectMatter V : DecisionPartition W) : Set (Set W)) =
      {Z : Set W | ∃ X ∈ φ.subjectMatter V, ∃ Y ∈ ψ.subjectMatter V, Z = X ∩ Y} \ {∅} :=
  coe_inf_decisionPartition (φ.subjectMatter V) (ψ.subjectMatter V)

/-- For every $\varphi \in \mathcal{L}_{CPL}$, its truth set $\llbracket \varphi \rrbracket_V$ is
a partial solution to its subject-matter partition $sm(\varphi)$. -/
theorem isPartialSolution_truthSet_subjectMatter (V : Atom → Set W) (φ : CPLFormula Atom) :
    IsPartialSolution (φ.subjectMatter V) (φ.truthSet V) := by
  induction φ with
  | top => exact isPartialSolution_univ _
  | var p => exact isPartialSolution_self_propSubjectMatter (V p)
  | neg φ ih => exact ih.compl
  | or φ ψ ihφ ihψ => exact ihφ.union_inf ihψ
  | and φ ψ ihφ ihψ => exact ihφ.inter_inf ihψ

/-- For every $\varphi \in \mathcal{L}_{CPL}$, the truth set $\llbracket \neg \varphi \rrbracket_V$
is a partial solution to its subject-matter partition $sm(\varphi)$. -/
theorem isPartialSolution_truthSet_neg_subjectMatter (V : Atom → Set W) (φ : CPLFormula Atom) :
    IsPartialSolution (φ.subjectMatter V) (φ.neg.truthSet V) :=
  (isPartialSolution_truthSet_subjectMatter V φ).compl

/-- The subject matter of $\varphi \in \mathcal{L}_{CPL}$ equals the finite meet of the atomic
subject-matter partitions over all variables occurring in $\varphi$. -/
theorem subjectMatter_eq_finsetSubjectMatter_vars [DecidableEq Atom] (V : Atom → Set W)
    (φ : CPLFormula Atom) :
    φ.subjectMatter V = finsetSubjectMatter φ.vars (fun p ↦ propSubjectMatter (V p)) := by
  induction φ with
  | top => simp | var p => simp | neg φ ih => simpa using ih
  | or φ ψ ihφ ihψ =>
    rw [subjectMatter_or, vars_or, finsetSubjectMatter_def, Finset.inf_union,
      ← finsetSubjectMatter_def, ← finsetSubjectMatter_def, ihφ, ihψ]
  | and φ ψ ihφ ihψ =>
    rw [subjectMatter_and, vars_and, finsetSubjectMatter_def, Finset.inf_union,
      ← finsetSubjectMatter_def, ← finsetSubjectMatter_def, ihφ, ihψ]

/-- The subject matter of `disjList L` equals the finite meet of the subject matters of the
formulas appearing in `L`. -/
theorem subjectMatter_disjList [DecidableEq Atom] (V : Atom → Set W)
    (L : List (CPLFormula Atom)) :
    (disjList L).subjectMatter V =
      finsetSubjectMatter L.toFinset (fun φ ↦ φ.subjectMatter V) := by
  induction L with | nil => simp | cons φ tail ih => cases tail <;> simp [ih]

/-- The subject matter of $\overline{\varphi}$ coincides with the subject matter of $\varphi$. -/
@[simp, grind =] theorem subjectMatter_bar [LinearOrder Atom] (V : Atom → Set W)
    (φ : CPLFormula Atom) :
    φ.bar.subjectMatter V = φ.subjectMatter V := by
  rw [subjectMatter_eq_finsetSubjectMatter_vars, subjectMatter_eq_finsetSubjectMatter_vars,
    vars_bar]

/-- The subject matter $sm(\varphi)$ is an extensional part of a decision partition `D` if and only
if the valuation of every atomic proposition occurring in $\varphi$ is a partial solution to `D`. -/
theorem extensionalParthood_subjectMatter_iff_forall_vars [DecidableEq Atom] (V : Atom → Set W)
    (φ : CPLFormula Atom) (D : DecisionPartition W) :
    ExtensionalParthood (φ.subjectMatter V) D ↔ ∀ p ∈ φ.vars, IsPartialSolution D (V p) := by
  rw [subjectMatter_eq_finsetSubjectMatter_vars, extensionalParthood_finsetSubjectMatter_iff]
  simp only [extensionalParthood_propSubjectMatter_iff]

end CPLFormula

end FormulaSubjectMatters

/-! ### Formula-level question-sensitive intention -/

section FormulaQuestionSensitiveIntention

namespace CPLFormula

section Basic

variable {Atom : Type u} {W : Type w} {Con : Set W} {D : DecisionPartition W} {V : Atom → Set W}

/-- Formula-level question-sensitive intention: given conative alternatives `Con`, decision
partition `D`, and valuation `V`, the agent intends $\varphi \in \mathcal{L}_{CPL}$ iff
`Con ⊆ ⟦φ⟧_V` and `sm(φ) ⊑ D`. -/
@[expose] def QuestionSensitiveIntends (Con : Set W) (D : DecisionPartition W) (V : Atom → Set W)
    (φ : CPLFormula Atom) : Prop :=
  arxiv_2511_22371.QuestionSensitiveIntends Con D (φ.truthSet V) (φ.subjectMatter V)

/-- Definitional expansion of `CPLFormula.QuestionSensitiveIntends`. -/
theorem questionSensitiveIntends_def {φ : CPLFormula Atom} :
    φ.QuestionSensitiveIntends Con D V ↔
      arxiv_2511_22371.QuestionSensitiveIntends Con D (φ.truthSet V) (φ.subjectMatter V) :=
  Iff.rfl

/-- Unfolding characterization of `CPLFormula.QuestionSensitiveIntends`. -/
@[simp, grind =] theorem questionSensitiveIntends_iff {φ : CPLFormula Atom} :
    φ.QuestionSensitiveIntends Con D V ↔
      Con ⊆ φ.truthSet V ∧ ExtensionalParthood (φ.subjectMatter V) D :=
  arxiv_2511_22371.questionSensitiveIntends_iff

/-- Formula-level question-sensitive intention is consistent whenever `Con` is nonempty. -/
theorem QuestionSensitiveIntends.not_neg {φ : CPLFormula Atom}
    (hCon : Con.Nonempty) (hφ : φ.QuestionSensitiveIntends Con D V) :
    ¬ φ.neg.QuestionSensitiveIntends Con D V :=
  arxiv_2511_22371.QuestionSensitiveIntends.not_compl hCon hφ

/-- Formula-level question-sensitive intention validates agglomeration: intending $\varphi$ and
intending $\psi$ entails intending $\varphi \land \psi$. -/
theorem QuestionSensitiveIntends.and {φ ψ : CPLFormula Atom}
    (hφ : φ.QuestionSensitiveIntends Con D V) (hψ : ψ.QuestionSensitiveIntends Con D V) :
    (φ.and ψ).QuestionSensitiveIntends Con D V :=
  arxiv_2511_22371.QuestionSensitiveIntends.inter hφ hψ

/-- Overgeneration for atomic propositions under question-sensitive intention: whenever two atomic
propositions have the same truth set `V p = V q`, one is intended if and only if the other is. -/
theorem questionSensitiveIntends_var_congr {p q : Atom} (hV : V p = V q) :
    (var p).QuestionSensitiveIntends Con D V ↔ (var q).QuestionSensitiveIntends Con D V :=
  questionSensitiveIntends_propSubjectMatter_congr hV

end Basic

/-- Formula-level question-sensitive intention fails unrestricted closure under necessary
entailment whenever there exist two distinct atomic propositions (`[Nontrivial Atom]`). -/
theorem exists_questionSensitiveIntends_not_closed_under_entailment (Atom : Type u)
    [Nontrivial Atom] :
    ∃ (p q : Atom) (Con : Set (Fin 3)) (D : DecisionPartition (Fin 3)) (V : Atom → Set (Fin 3)),
      Con.Nonempty ∧ (var p).truthSet V ⊆ (var q).truthSet V ∧
      (var p).QuestionSensitiveIntends Con D V ∧ ¬ (var q).QuestionSensitiveIntends Con D V := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  obtain ⟨Con, A, B, D, hCon, _, hAB, hA, hB⟩ :=
    arxiv_2511_22371.exists_questionSensitiveIntends_not_closed_under_entailment
  let V : Atom → Set (Fin 3) := fun r ↦ if r = p then A else if r = q then B else ∅
  have hVp : V p = A := by simp [V]
  have hVq : V q = B := by simp [V, hpq.symm]
  exact ⟨p, q, Con, D, V, hCon, by simpa [hVp, hVq] using hAB,
    by simpa [questionSensitiveIntends_def, hVp] using hA,
    by simpa [questionSensitiveIntends_def, hVq] using hB⟩

/-- Formula-level question-sensitive intention fails unrestricted closure under necessary
equivalence for compound formulas whenever `[Nontrivial Atom]`: $\varphi = p$ and
$\psi = p \land (q \lor \neg q)$ have identical truth sets, yet $\varphi$ can be intended while
$\psi$ is not. -/
theorem exists_questionSensitiveIntends_not_closed_under_equiv (Atom : Type u) [Nontrivial Atom] :
    ∃ (φ ψ : CPLFormula Atom) (Con : Set (Fin 3)) (D : DecisionPartition (Fin 3))
      (V : Atom → Set (Fin 3)),
      Con.Nonempty ∧ φ.truthSet V = ψ.truthSet V ∧
      φ.QuestionSensitiveIntends Con D V ∧ ¬ ψ.QuestionSensitiveIntends Con D V := by
  obtain ⟨p, q, Con, D, V, hCon, hAB, hp, hq⟩ :=
    exists_questionSensitiveIntends_not_closed_under_entailment Atom
  refine ⟨var p, (var p).and (atomTaut q), Con, D, V, hCon, by simp, hp, fun hconj ↦ ?_⟩
  rw [questionSensitiveIntends_iff] at hconj
  exact hq (questionSensitiveIntends_iff.mpr ⟨(questionSensitiveIntends_iff.mp hp).1.trans hAB,
    (extensionalParthood_inf_iff.mp (by simpa using hconj.2)).2⟩)

end CPLFormula

end FormulaQuestionSensitiveIntention

/-! ### Appendix A: Canonical partition construction (`\label{part:s4.2}`) -/

section ProblemPartitionConstruction

variable {Atom : Type u} {W : Type w} {P : Type v} [SemilatticeSup P]

/-- The preimage $s^{-1}(a) = \{\varphi \in \mathcal{L}_{CPL} \mid a \in s(\varphi)\}$ of
classical propositional formulas that partially solve decision problem `a`. -/
@[expose] def solPreimage (s : Atom → UpperSet P) (a : P) : Set (CPLFormula Atom) :=
  {φ : CPLFormula Atom | a ∈ φ.sol s}

/-- Definitional expansion of `solPreimage`. -/
theorem solPreimage_def (s : Atom → UpperSet P) (a : P) :
    solPreimage s a = {φ : CPLFormula Atom | a ∈ φ.sol s} := rfl
/-- Membership characterization of `solPreimage`. -/
@[simp, grind =] theorem mem_solPreimage_iff {s : Atom → UpperSet P} {a : P}
    {φ : CPLFormula Atom} : φ ∈ solPreimage s a ↔ a ∈ φ.sol s := Iff.rfl

/-- Upward monotonicity of solution preimages: $a \le b$ implies $s^{-1}(a) \subseteq s^{-1}(b)$.
-/
theorem solPreimage_mono (s : Atom → UpperSet P) {a b : P} (hab : a ≤ b) :
    solPreimage s a ⊆ solPreimage s b :=
  fun φ hφ ↦ CPLFormula.sol_mono s φ hab hφ

/-- Solution preimages are closed under classical negation:
$\neg \varphi \in s^{-1}(a) \iff \varphi \in s^{-1}(a)$. -/
theorem neg_mem_solPreimage_iff (s : Atom → UpperSet P) (a : P) (φ : CPLFormula Atom) :
    φ.neg ∈ solPreimage s a ↔ φ ∈ solPreimage s a := Iff.rfl

namespace CPLFormula

/-- The joint truth set $\llbracket \Gamma \rrbracket_V = \{w \in W \mid \forall \varphi \in \Gamma,
V, w \models \varphi\}$ of a set of $\mathcal{L}_{CPL}$ formulas. -/
@[expose] def SetTruthSet (V : Atom → Set W) (Γ : Set (CPLFormula Atom)) : Set W :=
  {w : W | ∀ φ ∈ Γ, φ.Satisfies V w}

/-- Definitional expansion of `CPLFormula.SetTruthSet`. -/
theorem setTruthSet_def (V : Atom → Set W) (Γ : Set (CPLFormula Atom)) :
    SetTruthSet V Γ = {w : W | ∀ φ ∈ Γ, φ.Satisfies V w} := rfl
/-- Membership characterization of `CPLFormula.SetTruthSet`. -/
@[simp, grind =] theorem mem_setTruthSet_iff {V : Atom → Set W} {Γ : Set (CPLFormula Atom)}
    {w : W} : w ∈ SetTruthSet V Γ ↔ ∀ φ ∈ Γ, φ.Satisfies V w := Iff.rfl

/-- Joint truth sets are antitone in the set of formulas. -/
theorem setTruthSet_anti (V : Atom → Set W) {Γ Δ : Set (CPLFormula Atom)} (h : Γ ⊆ Δ) :
    SetTruthSet V Δ ⊆ SetTruthSet V Γ :=
  fun _ hw φ hφ ↦ hw φ (h hφ)

end CPLFormula

/-- A set of classical propositional formulas `Γ` is maximally satisfiable inside `S` under
valuation `V` (representing $\Gamma \in S^{-1}(a)$ when $S = s^{-1}(a)$) iff `Γ ⊆ S`, `Γ` is
satisfied at some world $w \in W$, and no strict superset `Δ ⊆ S` with `Γ ⊂ Δ` is satisfiable. -/
@[expose] def IsMaxSatisfiableIn (V : Atom → Set W) (S : Set (CPLFormula Atom))
    (Γ : Set (CPLFormula Atom)) : Prop :=
  Γ ⊆ S ∧ (CPLFormula.SetTruthSet V Γ).Nonempty ∧
    ∀ Δ ⊆ S, Γ ⊂ Δ → ¬ (CPLFormula.SetTruthSet V Δ).Nonempty

/-- Definitional expansion of `IsMaxSatisfiableIn`. -/
theorem isMaxSatisfiableIn_def {V : Atom → Set W} {S Γ : Set (CPLFormula Atom)} :
    IsMaxSatisfiableIn V S Γ ↔ Γ ⊆ S ∧ (CPLFormula.SetTruthSet V Γ).Nonempty ∧
      ∀ Δ ⊆ S, Γ ⊂ Δ → ¬ (CPLFormula.SetTruthSet V Δ).Nonempty := Iff.rfl
/-- Unfolding characterization of `IsMaxSatisfiableIn`. -/
theorem isMaxSatisfiableIn_iff {V : Atom → Set W} {S Γ : Set (CPLFormula Atom)} :
    IsMaxSatisfiableIn V S Γ ↔ Γ ⊆ S ∧ (CPLFormula.SetTruthSet V Γ).Nonempty ∧
      ∀ Δ ⊆ S, Γ ⊂ Δ → ¬ (CPLFormula.SetTruthSet V Δ).Nonempty := Iff.rfl

/-- The world-type $\{\varphi \in s^{-1}(a) \mid V, w \models \varphi\}$ of all partial solutions
to decision problem `a` that hold at world `w`. -/
@[expose] def worldSolSet (s : Atom → UpperSet P) (V : Atom → Set W) (a : P) (w : W) :
    Set (CPLFormula Atom) :=
  {φ : CPLFormula Atom | φ ∈ solPreimage s a ∧ φ.Satisfies V w}

/-- Definitional expansion of `worldSolSet`. -/
theorem worldSolSet_def (s : Atom → UpperSet P) (V : Atom → Set W) (a : P) (w : W) :
    worldSolSet s V a w = {φ : CPLFormula Atom | φ ∈ solPreimage s a ∧ φ.Satisfies V w} := rfl
/-- Membership characterization of `worldSolSet`. -/
@[simp, grind =] theorem mem_worldSolSet_iff {s : Atom → UpperSet P} {V : Atom → Set W} {a : P}
    {w : W} {φ : CPLFormula Atom} :
    φ ∈ worldSolSet s V a w ↔ a ∈ φ.sol s ∧ φ.Satisfies V w := Iff.rfl

/-- Every world-type `worldSolSet s V a w` is contained in `solPreimage s a`. -/
theorem worldSolSet_subset_solPreimage (s : Atom → UpperSet P) (V : Atom → Set W) (a : P) (w : W) :
    worldSolSet s V a w ⊆ solPreimage s a :=
  fun _ hφ ↦ hφ.1

/-- World `w` satisfies its own world-type `worldSolSet s V a w`. -/
theorem mem_setTruthSet_worldSolSet (s : Atom → UpperSet P) (V : Atom → Set W) (a : P) (w : W) :
    w ∈ CPLFormula.SetTruthSet V (worldSolSet s V a w) :=
  fun _ hφ ↦ hφ.2

/-- A world `v` lies in $\llbracket \mathrm{worldSolSet}(s, V, a, w) \rrbracket_V$ if and only if
`w` and `v` agree on every formula in $s^{-1}(a)$. -/
theorem mem_setTruthSet_worldSolSet_iff {s : Atom → UpperSet P} {V : Atom → Set W} {a : P}
    {w v : W} :
    v ∈ CPLFormula.SetTruthSet V (worldSolSet s V a w) ↔
      ∀ φ : CPLFormula Atom, a ∈ φ.sol s → (φ.Satisfies V w ↔ φ.Satisfies V v) := by
  constructor
  · intro hv φ hφ
    refine ⟨fun hfw ↦ hv φ ⟨hφ, hfw⟩, fun hfv ↦ ?_⟩
    by_contra hfw
    have hneg : φ.neg.Satisfies V v :=
      hv φ.neg ⟨hφ, (CPLFormula.satisfies_neg V w φ).mpr hfw⟩
    exact ((CPLFormula.satisfies_neg V v φ).mp hneg) hfv
  · intro h φ hφ
    exact (h φ hφ.1).mp hφ.2

/-- Every world-type `worldSolSet s V a w` is maximally satisfiable in `solPreimage s a`. -/
theorem isMaxSatisfiableIn_worldSolSet (s : Atom → UpperSet P) (V : Atom → Set W) (a : P) (w : W) :
    IsMaxSatisfiableIn V (solPreimage s a) (worldSolSet s V a w) := by
  refine ⟨worldSolSet_subset_solPreimage s V a w, ⟨w, mem_setTruthSet_worldSolSet s V a w⟩, ?_⟩
  rintro Δ hΔ hss ⟨v, hv⟩
  obtain ⟨φ, hφΔ, hφnot⟩ := Set.exists_of_ssubset hss
  have hφsol : a ∈ φ.sol s := hΔ hφΔ
  have hφw : ¬ φ.Satisfies V w := fun hsat ↦ hφnot ⟨hφsol, hsat⟩
  have hneg_mem : φ.neg ∈ worldSolSet s V a w :=
    ⟨hφsol, (CPLFormula.satisfies_neg V w φ).mpr hφw⟩
  have hneg_sat : φ.neg.Satisfies V v := hv φ.neg (hss.subset hneg_mem)
  exact ((CPLFormula.satisfies_neg V v φ).mp hneg_sat) (hv φ hφΔ)

/-- Any maximally satisfiable subset `Γ` of `solPreimage s a` satisfied at world `w` coincides with
the world-type `worldSolSet s V a w`. -/
theorem eq_worldSolSet_of_isMaxSatisfiableIn {s : Atom → UpperSet P} {V : Atom → Set W} {a : P}
    {Γ : Set (CPLFormula Atom)} {w : W}
    (hΓ : IsMaxSatisfiableIn V (solPreimage s a) Γ)
    (hw : w ∈ CPLFormula.SetTruthSet V Γ) :
    Γ = worldSolSet s V a w := by
  have hsub : Γ ⊆ worldSolSet s V a w := fun φ hφ ↦ ⟨hΓ.1 hφ, hw φ hφ⟩
  by_contra hne
  exact hΓ.2.2 (worldSolSet s V a w) (worldSolSet_subset_solPreimage s V a w)
    (hsub.ssubset_of_ne hne) ⟨w, mem_setTruthSet_worldSolSet s V a w⟩

/-- Exact characterization of $S^{-1}(a)$: a set of formulas `Γ` is maximally satisfiable in
$s^{-1}(a)$ if and only if `Γ` is the world-type `worldSolSet s V a w` of some world `w : W`. -/
theorem isMaxSatisfiableIn_solPreimage_iff {s : Atom → UpperSet P} {V : Atom → Set W} {a : P}
    {Γ : Set (CPLFormula Atom)} :
    IsMaxSatisfiableIn V (solPreimage s a) Γ ↔ ∃ w : W, Γ = worldSolSet s V a w := by
  constructor
  · intro hΓ
    obtain ⟨w, hw⟩ := hΓ.2.1
    exact ⟨w, eq_worldSolSet_of_isMaxSatisfiableIn hΓ hw⟩
  · rintro ⟨w, rfl⟩
    exact isMaxSatisfiableIn_worldSolSet s V a w

/-- The canonical decision partition $\Pi_a = \{\llbracket \Gamma \rrbracket_V \mid \Gamma \in
S^{-1}(a)\}$ induced by a decision problem `a : P`. -/
@[expose] def problemPartition (s : Atom → UpperSet P) (V : Atom → Set W) (a : P) :
    DecisionPartition W where
  parts := {X : Set W | ∃ Γ, IsMaxSatisfiableIn V (solPreimage s a) Γ ∧
    X = CPLFormula.SetTruthSet V Γ}
  sSupIndep' := by
    rw [sSupIndep_iff_pairwiseDisjoint]
    rintro X ⟨Γ₁, hΓ₁, rfl⟩ Y ⟨Γ₂, hΓ₂, rfl⟩ hne
    exact Set.disjoint_left.mpr fun w hw₁ hw₂ ↦
      hne (congrArg (CPLFormula.SetTruthSet V)
        ((eq_worldSolSet_of_isMaxSatisfiableIn hΓ₁ hw₁).trans
          (eq_worldSolSet_of_isMaxSatisfiableIn hΓ₂ hw₂).symm))
  bot_notMem' := by
    rintro ⟨Γ, hΓ, hbot⟩
    obtain ⟨w, hw⟩ := hΓ.2.1
    rw [← hbot] at hw
    exact hw
  sSup_eq' := by
    rw [Set.sSup_eq_sUnion]
    ext w
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨CPLFormula.SetTruthSet V (worldSolSet s V a w),
      ⟨worldSolSet s V a w, isMaxSatisfiableIn_worldSolSet s V a w, rfl⟩,
      mem_setTruthSet_worldSolSet s V a w⟩

/-- The cells of `problemPartition s V a` are precisely the truth sets $\llbracket \Gamma
\rrbracket_V$ of maximally satisfiable subsets $\Gamma \in S^{-1}(a)$. -/
theorem coe_problemPartition (s : Atom → UpperSet P) (V : Atom → Set W) (a : P) :
    ((problemPartition s V a : DecisionPartition W) : Set (Set W)) =
      {X : Set W | ∃ Γ, IsMaxSatisfiableIn V (solPreimage s a) Γ ∧
        X = CPLFormula.SetTruthSet V Γ} := rfl

/-- Membership characterization of cells in `problemPartition s V a`. -/
@[simp, grind =] theorem mem_problemPartition_iff {s : Atom → UpperSet P} {V : Atom → Set W}
    {a : P} {X : Set W} :
    X ∈ problemPartition s V a ↔
      ∃ Γ, IsMaxSatisfiableIn V (solPreimage s a) Γ ∧ X = CPLFormula.SetTruthSet V Γ := Iff.rfl

/-- A set `X` is a cell of `problemPartition s V a` if and only if it is the truth set of the
world-type `worldSolSet s V a w` for some world `w : W`. -/
theorem mem_problemPartition_iff_exists_world {s : Atom → UpperSet P} {V : Atom → Set W} {a : P}
    {X : Set W} :
    X ∈ problemPartition s V a ↔
      ∃ w : W, X = CPLFormula.SetTruthSet V (worldSolSet s V a w) := by
  simp only [mem_problemPartition_iff, isMaxSatisfiableIn_solPreimage_iff]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩; exact ⟨worldSolSet s V a w, ⟨w, rfl⟩, rfl⟩

/-- For every world `w`, the truth set of its world-type `worldSolSet s V a w` is a cell of
`problemPartition s V a`. -/
theorem setTruthSet_worldSolSet_mem_problemPartition (s : Atom → UpperSet P) (V : Atom → Set W)
    (a : P) (w : W) :
    CPLFormula.SetTruthSet V (worldSolSet s V a w) ∈ problemPartition s V a :=
  mem_problemPartition_iff_exists_world.mpr ⟨w, rfl⟩

end ProblemPartitionConstruction

/-! ### Appendix A Propositions 1, 2, and 3 -/

section AppendixAPropositions

section PropsOneTwo

variable {Atom : Type u} {W : Type w} {P : Type v} [SemilatticeSup P]

/-- Whenever $a \in s(\varphi)$, the truth set $\llbracket \varphi \rrbracket_V$ is a partial
solution to `problemPartition s V a`. -/
theorem isPartialSolution_truthSet_problemPartition (s : Atom → UpperSet P) (V : Atom → Set W)
    (a : P) {φ : CPLFormula Atom} (hφ : a ∈ φ.sol s) :
    IsPartialSolution (problemPartition s V a) (φ.truthSet V) := by
  rw [isPartialSolution_iff_forall_mem]
  intro X hX ⟨w, hwX, hwφ⟩
  obtain ⟨w₀, rfl⟩ := mem_problemPartition_iff_exists_world.mp hX
  intro v hvX
  exact (CPLFormula.satisfies_iff V v φ).mp
    (((mem_setTruthSet_worldSolSet_iff.mp hvX) φ hφ).mp
      (((mem_setTruthSet_worldSolSet_iff.mp hwX) φ hφ).mpr
        ((CPLFormula.satisfies_iff V w φ).mpr hwφ)))

/-- **Every decision problem yields a partition (canonical form)**: for every decision problem
$a \in P$ and formula $\varphi \in \mathcal{L}_{CPL}$, if $a \in s(\varphi)$ then the subject
matter $sm(\varphi)$ is an extensional part of `problemPartition s V a`. -/
theorem extensionalParthood_subjectMatter_problemPartition (s : Atom → UpperSet P)
    (V : Atom → Set W) (a : P) {φ : CPLFormula Atom} (hφ : a ∈ φ.sol s) :
    ExtensionalParthood (φ.subjectMatter V) (problemPartition s V a) := by
  induction φ with
  | top => exact extensionalParthood_top _
  | var p =>
    exact extensionalParthood_propSubjectMatter_iff.mpr
      (isPartialSolution_truthSet_problemPartition s V a hφ)
  | neg φ ih => exact ih hφ
  | or φ ψ ihφ ihψ => exact extensionalParthood_inf_iff.mpr ⟨ihφ hφ.1, ihψ hφ.2⟩
  | and φ ψ ihφ ihψ =>
    rw [← CPLFormula.mem_sol_or_iff_mem_sol_and] at hφ
    exact extensionalParthood_inf_iff.mpr ⟨ihφ hφ.1, ihψ hφ.2⟩

/-- **Every decision problem yields a partition (existential form)**: for every decision problem
$a \in P$, there exists a decision partition $\Pi_a$ of $W$ such that every formula
$\varphi \in \mathcal{L}_{CPL}$ with $a \in s(\varphi)$ satisfies $sm(\varphi) \sqsubseteq \Pi_a$.
-/
theorem exists_partition_extensionalParthood_of_sol (s : Atom → UpperSet P) (V : Atom → Set W)
    (a : P) :
    ∃ D : DecisionPartition W,
      ∀ φ : CPLFormula Atom, a ∈ φ.sol s → ExtensionalParthood (φ.subjectMatter V) D :=
  ⟨problemPartition s V a, fun _ hφ ↦ extensionalParthood_subjectMatter_problemPartition s V a hφ⟩

/-- Bridge from problem-sensitive intention semantics to question-sensitive intention: whenever
$\mathcal{M}, w \models I\alpha$, the agent question-sensitively intends $\alpha$ with respect to
the conative alternatives `R.succ w` and the canonical partition `problemPartition s V (f w)`. -/
theorem IntFormula.satisfies_intend_imp_questionSensitiveIntends
    {R : SetRel W W} {s : Atom → UpperSet P} {f : W → P} {V : Atom → Set W}
    {w : W} {α : CPLFormula Atom} (h : (IntFormula.intend α).Satisfies R s f V w) :
    α.QuestionSensitiveIntends (R.succ w) (problemPartition s V (f w)) V :=
  CPLFormula.questionSensitiveIntends_iff.mpr
    ⟨h.1, extensionalParthood_subjectMatter_problemPartition s V (f w) h.2⟩

/-- **Parthood entails extensional parthood of canonical partitions**: if $a \le b$ in the
problems join-semilattice $P$, then `problemPartition s V a` is an extensional part of
`problemPartition s V b`. -/
theorem problemPartition_mono_extensionalParthood (s : Atom → UpperSet P) (V : Atom → Set W)
    {a b : P} (hab : a ≤ b) :
    ExtensionalParthood (problemPartition s V a) (problemPartition s V b) := by
  rw [extensionalParthood_iff_le]
  intro Y hY
  obtain ⟨w, rfl⟩ := mem_problemPartition_iff_exists_world.mp hY
  exact ⟨CPLFormula.SetTruthSet V (worldSolSet s V a w),
    setTruthSet_worldSolSet_mem_problemPartition s V a w,
    CPLFormula.setTruthSet_anti V fun φ hφ ↦ ⟨CPLFormula.sol_mono s φ hab hφ.1, hφ.2⟩⟩

end PropsOneTwo

/-- Helper solution assignment on `Set Atom` sending each atomic proposition `r` to the principal
upper set `{A : Set Atom | r ∈ A}`. -/
private def setAtomSol (Atom : Type u) : Atom → UpperSet (Set Atom) :=
  mkSolAtom (fun r ↦ {A : Set Atom | r ∈ A}) (fun _ _ _ hAB hr ↦ hAB hr)

private lemma satisfies_iff_of_mem_sol_singleton {Atom : Type u} {W : Type w}
    {V : Atom → Set W} {p : Atom} {w v : W} (hvp : w ∈ V p ↔ v ∈ V p)
    {φ : CPLFormula Atom} (hφ : ({p} : Set Atom) ∈ φ.sol (setAtomSol Atom)) :
    φ.Satisfies V w ↔ φ.Satisfies V v := by
  induction φ with
  | top => simp
  | var r =>
    have hrp : r = p := by simpa [setAtomSol] using hφ
    subst hrp; simpa [CPLFormula.satisfies_var] using hvp
  | neg φ ih => simpa [CPLFormula.satisfies_neg] using not_congr (ih hφ)
  | or φ ψ ihφ ihψ =>
    simp only [CPLFormula.satisfies_or]; exact or_congr (ihφ hφ.1) (ihψ hφ.2)
  | and φ ψ ihφ ihψ =>
    rw [← CPLFormula.mem_sol_or_iff_mem_sol_and] at hφ
    simp only [CPLFormula.satisfies_and]; exact and_congr (ihφ hφ.1) (ihψ hφ.2)

private lemma setTruthSet_worldSolSet_singleton {Atom : Type u} {W : Type w}
    (V : Atom → Set W) (p : Atom) (w : W) :
    CPLFormula.SetTruthSet V (worldSolSet (setAtomSol Atom) V {p} w) =
      {v : W | w ∈ V p ↔ v ∈ V p} := by
  ext v
  rw [mem_setTruthSet_worldSolSet_iff]
  refine ⟨fun h ↦ ?_, fun hvp φ hφ ↦ satisfies_iff_of_mem_sol_singleton hvp hφ⟩
  have hp : ({p} : Set Atom) ∈ (CPLFormula.var p).sol (setAtomSol Atom) := by simp [setAtomSol]
  simpa [CPLFormula.satisfies_var] using h (.var p) hp

/-- **Extensional parthood of canonical partitions does not entail parthood (counterexample)**:
for any nontrivial type of atomic propositions `Atom`, there exists a problem-sensitive model on
a 2-world space `ULift Bool` and the unrestricted-fusion problem lattice `Set Atom`, with two
problems `a = {p}` and `b = {q}` ($p \ne q$) realized by `f` at the two worlds, and `V p = V q`
(so $\boxplus(p \leftrightarrow q)$ is valid in the model), such that `a ∈ s p`, any formula
containing an atomic proposition other than `p` does not solve `a` (`a ∉ s q`), `b ∈ s q`, any
formula containing an atomic proposition other than `q` does not solve `b` (`b ∉ s p`),
`problemPartition s V a = problemPartition s V b` (hence `ExtensionalParthood`), yet $a \not\le b$.
-/
theorem exists_extensionalParthood_problemPartition_not_le (Atom : Type u) [Nontrivial Atom] :
    ∃ (W P : Type u) (_ : Nonempty W) (_ : Nonempty P) (_ : SemilatticeSup P),
      HasUnrestrictedFusion P ∧ ∃ (R : SetRel W W), R.IsSerial ∧
        ∃ (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W)
          (w₁ w₂ : W) (p q : Atom) (a b : P),
          f w₁ = a ∧ f w₂ = b ∧
          (((CPLFormula.var p).toInt.biimp (CPLFormula.var q).toInt).nec).ValidInModel R s f V ∧
          a ∈ s p ∧ b ∈ s q ∧ a ∉ s q ∧ b ∉ s p ∧
          (∀ [DecidableEq Atom] (ψ : CPLFormula Atom),
            (∃ r ∈ ψ.vars, r ≠ p) → a ∉ ψ.sol s) ∧
          (∀ [DecidableEq Atom] (ψ : CPLFormula Atom),
            (∃ r ∈ ψ.vars, r ≠ q) → b ∉ ψ.sol s) ∧
          problemPartition s V a = problemPartition s V b ∧
          ExtensionalParthood (problemPartition s V a) (problemPartition s V b) ∧
          ¬ (a ≤ b) := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  let W := ULift.{u} Bool
  let s : Atom → UpperSet (Set Atom) := setAtomSol Atom
  let f : W → Set Atom := fun w ↦ if w.down then {p} else {q}
  let V : Atom → Set W := fun r ↦ if r = p ∨ r = q then {ULift.up true} else ∅
  have hVpq : V p = V q := by simp [V]
  have hpart_eq : problemPartition s V {p} = problemPartition s V {q} := by
    ext X
    simp only [mem_problemPartition_iff_exists_world, s, setTruthSet_worldSolSet_singleton, hVpq]
  have hnotle : ¬ (({p} : Set Atom) ≤ ({q} : Set Atom)) := fun hle ↦
    hpq (Set.mem_singleton_iff.mp (hle (Set.mem_singleton p)))
  refine ⟨W, Set Atom, ⟨ULift.up true⟩, ⟨∅⟩, inferInstance,
    HasUnrestrictedFusion.of_completeLattice (Set Atom), Set.univ, fun w ↦ ⟨w, trivial⟩,
    s, f, V, ULift.up true, ULift.up false, p, q, {p}, {q},
    rfl, rfl, fun _ _ ↦ by simp [V], Set.mem_singleton p, Set.mem_singleton q,
    fun h ↦ hpq.symm (Set.mem_singleton_iff.mp h), fun h ↦ hpq (Set.mem_singleton_iff.mp h),
    ?_, ?_, hpart_eq, hpart_eq ▸ ExtensionalParthood.refl _, hnotle⟩
  · intro _ ψ ⟨r, hr, hrp⟩ hsol
    exact hrp (Set.mem_singleton_iff.mp
      ((CPLFormula.mem_sol_iff_forall_vars s {p} ψ).mp hsol r hr))
  · intro _ ψ ⟨r, hr, hrq⟩ hsol
    exact hrq (Set.mem_singleton_iff.mp
      ((CPLFormula.mem_sol_iff_forall_vars s {q} ψ).mp hsol r hr))

/-- **Extensional parthood of canonical partitions does not entail parthood (negation)**:
across all problem-sensitive models over any nontrivial atomic proposition type `Atom`,
`ExtensionalParthood (problemPartition s V a) (problemPartition s V b)` does not imply `a ≤ b`. -/
theorem not_extensionalParthood_problemPartition_imp_le (Atom : Type u) [Nontrivial Atom] :
    ¬ ∀ (W P : Type u) [Nonempty W] [Nonempty P] [SemilatticeSup P], HasUnrestrictedFusion P →
        ∀ (s : Atom → UpperSet P) (V : Atom → Set W) (a b : P),
          ExtensionalParthood (problemPartition s V a) (problemPartition s V b) → a ≤ b := by
  intro h
  obtain ⟨W, P, _, _, _, hP, _, _, s, _, V, _, _, _, _, a, b,
      _, _, _, _, _, _, _, _, _, _, hexp, hnotle⟩ :=
    exists_extensionalParthood_problemPartition_not_le Atom
  exact hnotle (h W P hP s V a b hexp)

/-- Specialization of `not_extensionalParthood_problemPartition_imp_le` to countable atomic
propositions `Atom = ℕ`. -/
theorem not_extensionalParthood_problemPartition_imp_le_nat :
    ¬ ∀ (W P : Type) [Nonempty W] [Nonempty P] [SemilatticeSup P], HasUnrestrictedFusion P →
        ∀ (s : ℕ → UpperSet P) (V : ℕ → Set W) (a b : P),
          ExtensionalParthood (problemPartition s V a) (problemPartition s V b) → a ≤ b :=
  not_extensionalParthood_problemPartition_imp_le ℕ

end AppendixAPropositions

end Papers.arxiv_2511_22371
