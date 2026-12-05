module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Majid
   Alizadeh, Alireza Mahmoudian, "A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic
   Topological Logic", arXiv:2502.09456 (v1), https://arxiv.org/abs/2502.09456v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Image
public import Papers.arxiv_2502_09456.Syntax

/-!
# Sequent Calculi, Provability, and $\mathcal{L}_\Box$ Modal Simulation

This module formalizes the sequent calculi, proof trees, proof heights, logics, and modal
simulation from Sections 2 and 3 of Amirhossein Akbar Tabatabai, Majid Alizadeh, and Alireza
Mahmoudian, *"A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic Topological Logic"*,
arXiv:2502.09456v1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_09456.SequentRule`, `SequentRule.IsAnalytic`,
  `SequentRule.IsNablaAnalytic`, `SequentRule.IsAdmissible`, and `logicOf`: general sequent rules,
  analyticity, $\nabla$-analyticity, rule admissibility, and the logic of a calculus.
- `Papers.arxiv_2502_09456.STLNHTree`, `STLNTree`, `IKdTree`, `IKdStarTree`, `IKdPlusTree`, and
  `IKdStarPlusTree`: proof trees, heights, and provability predicates for $\mathbf{STL(N, H)}$,
  $\mathbf{STL(N)}$, $\mathbf{iK_d}$, $\mathbf{iK_{d*}}$, $\mathbf{iK_d^+}$, and
  $\mathbf{iK_{d*}^+}$, together with the logics `ikdLogic` ($\mathsf{iK_d}$) and `ikdStarLogic`
  ($\mathsf{iK_{d*}}$).
- `Papers.arxiv_2502_09456.FormulaBox`, `SequentBox`, `STLNHBoxTree`,
  `STLNHProves.toSequentBox`, and `STLNHBoxProves.toSequent`: the modal language
  $\mathcal{L}_\Box = (\mathcal{L} \setminus \{\to\}) \cup \{\Box\}$, the calculus
  $\mathbf{STL(N, H)}_\Box$, and bidirectional simulation with $\mathbf{STL(N, H)}$.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec: preliminaries}`, lines
  163–315) and Figure 1: `SequentRule`, `STLNHTree`, `STLNTree`, `ikdLogic`,
  `ikdStarLogic`, `FormulaBox`, `STLNHBoxTree`, `STLNHProves.toSequentBox`,
  `STLNHBoxProves.toSequent`.
- `main.tex`, Section 3 (`\label{sec: LDL}`, lines 324–434),
  Figure 2, Remark 1, and Section 3.3 (line 875):
  `IKdTree`, `IKdStarTree`, `IKdPlusTree`, `IKdStarPlusTree`, and derived G3-style rules.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09456

universe u

/-! ### General Sequent Rules, Analyticity, Admissibility, and Logics -/

/-- A sequent rule $R = (\{S_i\}_{i \in I} / S)$ over $\mathcal{L}$, consisting of a set of premise
sequents and a conclusion sequent. -/
@[ext] structure SequentRule (V : Type u) : Type u where
  /-- Set of premise sequents of the rule. -/
  premises : Set (Sequent V)
  /-- Conclusion sequent of the rule. -/
  conclusion : Sequent V

/-- Membership of a formula $A$ in either the antecedent or the succedent of a sequent $S$. -/
@[expose] def Sequent.MemFormula {V : Type u} (A : Formula V) (S : Sequent V) : Prop :=
  A ∈ S.antecedent ∨ A ∈ S.succedent

/-- A rule with empty premise set is an axiom. -/
def SequentRule.IsAxiom {V : Type u} (R : SequentRule V) : Prop := R.premises = ∅

theorem SequentRule.isAxiom_def {V : Type u} (R : SequentRule V) :
    R.IsAxiom = (R.premises = ∅) := by rfl

/-- A sequent rule is analytic if every formula in every premise is a subformula of some formula in
the conclusion. -/
def SequentRule.IsAnalytic {V : Type u} (R : SequentRule V) : Prop :=
  ∀ Sᵢ ∈ R.premises, ∀ A, Sᵢ.MemFormula A →
    ∃ B, R.conclusion.MemFormula B ∧ A.IsSubformula B

theorem SequentRule.isAnalytic_def {V : Type u} (R : SequentRule V) :
    R.IsAnalytic = (∀ Sᵢ ∈ R.premises, ∀ A, Sᵢ.MemFormula A →
      ∃ B, R.conclusion.MemFormula B ∧ A.IsSubformula B) := by rfl

/-- A sequent rule is $\nabla$-analytic if every formula in every premise is a $\nabla$-subformula
of some formula in the conclusion. -/
def SequentRule.IsNablaAnalytic {V : Type u} (R : SequentRule V) : Prop :=
  ∀ Sᵢ ∈ R.premises, ∀ A, Sᵢ.MemFormula A →
    ∃ B, R.conclusion.MemFormula B ∧ A.IsNablaSubformula B

theorem SequentRule.isNablaAnalytic_def {V : Type u} (R : SequentRule V) :
    R.IsNablaAnalytic = (∀ Sᵢ ∈ R.premises, ∀ A, Sᵢ.MemFormula A →
      ∃ B, R.conclusion.MemFormula B ∧ A.IsNablaSubformula B) := by rfl

/-- Admissibility of a rule instance relative to a provability predicate `proves`. -/
def SequentRule.IsAdmissible {V : Type u} (proves : Sequent V → Prop) (R : SequentRule V) : Prop :=
  (∀ Sᵢ ∈ R.premises, proves Sᵢ) → proves R.conclusion

theorem SequentRule.isAdmissible_def {V : Type u} (proves : Sequent V → Prop)
    (R : SequentRule V) :
    R.IsAdmissible proves = ((∀ Sᵢ ∈ R.premises, proves Sᵢ) → proves R.conclusion) := by rfl

/-- The logic $\{A \mid G \vdash \, \Rightarrow A\}$ associated with a sequent provability
predicate. -/
def logicOf {V : Type u} (proves : Sequent V → Prop) : Set (Formula V) :=
  {A | proves ⟨0, some A⟩}

@[simp] theorem mem_logicOf_iff {V : Type u} {proves : Sequent V → Prop} {A : Formula V} :
    A ∈ logicOf proves ↔ proves ⟨0, some A⟩ := by exact Iff.rfl

/-! ### Sequent Calculi, Proof Trees, and Proof Heights -/

/-- Proof trees of the reference sequent calculus $\mathbf{STL(N, H)}$ over $\mathcal{L}$. -/
inductive STLNHTree {V : Type u} (assumptions : Set (Sequent V)) : Sequent V → Type u
  | byAssumption {S : Sequent V} (hS : S ∈ assumptions) : STLNHTree assumptions S
  | idAx (A : Formula V) : STLNHTree assumptions ⟨{A}, some A⟩
  | botL : STLNHTree assumptions ⟨{.bot}, none⟩
  | topR : STLNHTree assumptions ⟨0, some .top⟩
  | weakL {Γ Δ} (A : Formula V) :
      STLNHTree assumptions ⟨Γ, Δ⟩ → STLNHTree assumptions ⟨Γ + {A}, Δ⟩
  | weakR {Γ} (A : Formula V) :
      STLNHTree assumptions ⟨Γ, none⟩ → STLNHTree assumptions ⟨Γ, some A⟩
  | contractL {Γ Δ} (A : Formula V) :
      STLNHTree assumptions ⟨Γ + {A} + {A}, Δ⟩ → STLNHTree assumptions ⟨Γ + {A}, Δ⟩
  | cut {Γ Θ Δ} {A : Formula V} :
      STLNHTree assumptions ⟨Γ, some A⟩ → STLNHTree assumptions ⟨Θ + {A}, Δ⟩ →
      STLNHTree assumptions ⟨Θ + Γ, Δ⟩
  | andL1 {Γ Δ} (A B : Formula V) :
      STLNHTree assumptions ⟨Γ + {A}, Δ⟩ → STLNHTree assumptions ⟨Γ + {.and A B}, Δ⟩
  | andL2 {Γ Δ} (A B : Formula V) :
      STLNHTree assumptions ⟨Γ + {B}, Δ⟩ → STLNHTree assumptions ⟨Γ + {.and A B}, Δ⟩
  | andR {Γ A B} : STLNHTree assumptions ⟨Γ, some A⟩ → STLNHTree assumptions ⟨Γ, some B⟩ →
      STLNHTree assumptions ⟨Γ, some (.and A B)⟩
  | orL {Γ Δ A B} : STLNHTree assumptions ⟨Γ + {A}, Δ⟩ → STLNHTree assumptions ⟨Γ + {B}, Δ⟩ →
      STLNHTree assumptions ⟨Γ + {.or A B}, Δ⟩
  | orR1 {Γ} (A B : Formula V) :
      STLNHTree assumptions ⟨Γ, some A⟩ → STLNHTree assumptions ⟨Γ, some (.or A B)⟩
  | orR2 {Γ} (A B : Formula V) :
      STLNHTree assumptions ⟨Γ, some B⟩ → STLNHTree assumptions ⟨Γ, some (.or A B)⟩
  | ruleN {Γ Δ} : STLNHTree assumptions ⟨Γ, Δ⟩ →
      STLNHTree assumptions ⟨nablaMultiset 1 Γ, Δ.map Formula.nabla⟩
  | impL {Γ Δ A B} : STLNHTree assumptions ⟨Γ, some A⟩ → STLNHTree assumptions ⟨Γ + {B}, Δ⟩ →
      STLNHTree assumptions ⟨Γ + {.nabla (.imp A B)}, Δ⟩
  | impR {Γ A B} : STLNHTree assumptions ⟨nablaMultiset 1 Γ + {A}, some B⟩ →
      STLNHTree assumptions ⟨Γ, some (.imp A B)⟩
  | himpL {Γ Δ A B} : STLNHTree assumptions ⟨Γ, some A⟩ → STLNHTree assumptions ⟨Γ + {B}, Δ⟩ →
      STLNHTree assumptions ⟨Γ + {.himp A B}, Δ⟩
  | himpR {Γ A B} : STLNHTree assumptions ⟨Γ + {A}, some B⟩ →
      STLNHTree assumptions ⟨Γ, some (.himp A B)⟩

/-- Height $h(\mathcal{D})$ of an $\mathbf{STL(N, H)}$-proof tree. -/
@[expose] def STLNHTree.height {V : Type u} {assumptions : Set (Sequent V)} :
    {S : Sequent V} → STLNHTree assumptions S → ℕ
  | _, .byAssumption _ | _, .idAx _ | _, .botL | _, .topR => 0
  | _, .weakL _ d | _, .weakR _ d | _, .contractL _ d | _, .andL1 _ _ d | _, .andL2 _ _ d
  | _, .orR1 _ _ d | _, .orR2 _ _ d | _, .ruleN d | _, .impR d | _, .himpR d => d.height + 1
  | _, .cut d₁ d₂ | _, .andR d₁ d₂ | _, .orL d₁ d₂ | _, .impL d₁ d₂ | _, .himpL d₁ d₂ =>
      max d₁.height d₂.height + 1

/-- Transport an $\mathbf{STL(N, H)}$-proof tree along an equality of conclusion sequents. -/
@[expose] def STLNHTree.castSeq {V : Type u} {assumptions : Set (Sequent V)} {S₁ S₂ : Sequent V}
    (h : S₁ = S₂) (d : STLNHTree assumptions S₁) : STLNHTree assumptions S₂ := h ▸ d

/-- Grafting $\mathbf{STL(N, H)}$-proof trees onto assumption leaves. -/
def STLNHTree.graft {V : Type u} {A₁ A₂ : Set (Sequent V)} (g : ∀ S ∈ A₁, STLNHTree A₂ S) :
    {S : Sequent V} → STLNHTree A₁ S → STLNHTree A₂ S
  | _, .byAssumption hS => g _ hS | _, .idAx A => .idAx A | _, .botL => .botL | _, .topR => .topR
  | _, .weakL A d => .weakL A (d.graft g) | _, .weakR A d => .weakR A (d.graft g)
  | _, .contractL A d => .contractL A (d.graft g) | _, .cut d₁ d₂ => .cut (d₁.graft g) (d₂.graft g)
  | _, .andL1 A B d => .andL1 A B (d.graft g) | _, .andL2 A B d => .andL2 A B (d.graft g)
  | _, .andR d₁ d₂ => .andR (d₁.graft g) (d₂.graft g)
  | _, .orL d₁ d₂ => .orL (d₁.graft g) (d₂.graft g)
  | _, .orR1 A B d => .orR1 A B (d.graft g) | _, .orR2 A B d => .orR2 A B (d.graft g)
  | _, .ruleN d => .ruleN (d.graft g) | _, .impL d₁ d₂ => .impL (d₁.graft g) (d₂.graft g)
  | _, .impR d => .impR (d.graft g) | _, .himpL d₁ d₂ => .himpL (d₁.graft g) (d₂.graft g)
  | _, .himpR d => .himpR (d.graft g)

/-- Proof trees of the sequent calculus $\mathbf{STL(N)}$ over $\mathcal{L}_*$. -/
inductive STLNTree {V : Type u} (assumptions : Set (SequentStar V)) : SequentStar V → Type u
  | byAssumption {S : SequentStar V} (hS : S ∈ assumptions) : STLNTree assumptions S
  | idAx (A : FormulaStar V) : STLNTree assumptions ⟨{A}, some A⟩
  | botL : STLNTree assumptions ⟨{.bot}, none⟩
  | topR : STLNTree assumptions ⟨0, some .top⟩
  | weakL {Γ Δ} (A : FormulaStar V) :
      STLNTree assumptions ⟨Γ, Δ⟩ → STLNTree assumptions ⟨Γ + {A}, Δ⟩
  | weakR {Γ} (A : FormulaStar V) :
      STLNTree assumptions ⟨Γ, none⟩ → STLNTree assumptions ⟨Γ, some A⟩
  | contractL {Γ Δ} (A : FormulaStar V) :
      STLNTree assumptions ⟨Γ + {A} + {A}, Δ⟩ → STLNTree assumptions ⟨Γ + {A}, Δ⟩
  | cut {Γ Θ Δ} {A : FormulaStar V} :
      STLNTree assumptions ⟨Γ, some A⟩ → STLNTree assumptions ⟨Θ + {A}, Δ⟩ →
      STLNTree assumptions ⟨Θ + Γ, Δ⟩
  | andL1 {Γ Δ} (A B : FormulaStar V) :
      STLNTree assumptions ⟨Γ + {A}, Δ⟩ → STLNTree assumptions ⟨Γ + {.and A B}, Δ⟩
  | andL2 {Γ Δ} (A B : FormulaStar V) :
      STLNTree assumptions ⟨Γ + {B}, Δ⟩ → STLNTree assumptions ⟨Γ + {.and A B}, Δ⟩
  | andR {Γ A B} : STLNTree assumptions ⟨Γ, some A⟩ → STLNTree assumptions ⟨Γ, some B⟩ →
      STLNTree assumptions ⟨Γ, some (.and A B)⟩
  | orL {Γ Δ A B} : STLNTree assumptions ⟨Γ + {A}, Δ⟩ → STLNTree assumptions ⟨Γ + {B}, Δ⟩ →
      STLNTree assumptions ⟨Γ + {.or A B}, Δ⟩
  | orR1 {Γ} (A B : FormulaStar V) :
      STLNTree assumptions ⟨Γ, some A⟩ → STLNTree assumptions ⟨Γ, some (.or A B)⟩
  | orR2 {Γ} (A B : FormulaStar V) :
      STLNTree assumptions ⟨Γ, some B⟩ → STLNTree assumptions ⟨Γ, some (.or A B)⟩
  | ruleN {Γ Δ} : STLNTree assumptions ⟨Γ, Δ⟩ →
      STLNTree assumptions ⟨nablaStarMultiset 1 Γ, Δ.map FormulaStar.nabla⟩
  | impL {Γ Δ A B} : STLNTree assumptions ⟨Γ, some A⟩ → STLNTree assumptions ⟨Γ + {B}, Δ⟩ →
      STLNTree assumptions ⟨Γ + {.nabla (.imp A B)}, Δ⟩
  | impR {Γ A B} : STLNTree assumptions ⟨nablaStarMultiset 1 Γ + {A}, some B⟩ →
      STLNTree assumptions ⟨Γ, some (.imp A B)⟩

/-- Height $h(\mathcal{D})$ of an $\mathbf{STL(N)}$-proof tree. -/
@[expose] def STLNTree.height {V : Type u} {assumptions : Set (SequentStar V)} :
    {S : SequentStar V} → STLNTree assumptions S → ℕ
  | _, .byAssumption _ | _, .idAx _ | _, .botL | _, .topR => 0
  | _, .weakL _ d | _, .weakR _ d | _, .contractL _ d | _, .andL1 _ _ d | _, .andL2 _ _ d
  | _, .orR1 _ _ d | _, .orR2 _ _ d | _, .ruleN d | _, .impR d => d.height + 1
  | _, .cut d₁ d₂ | _, .andR d₁ d₂ | _, .orL d₁ d₂ | _, .impL d₁ d₂ => max d₁.height d₂.height + 1

/-- Transport an $\mathbf{STL(N)}$-proof tree along an equality of conclusion sequents. -/
@[expose] def STLNTree.castSeq {V : Type u} {assumptions : Set (SequentStar V)}
    {S₁ S₂ : SequentStar V} (h : S₁ = S₂) (d : STLNTree assumptions S₁) : STLNTree assumptions S₂ :=
  h ▸ d

/-- Grafting $\mathbf{STL(N)}$-proof trees onto assumption leaves. -/
def STLNTree.graft {V : Type u} {A₁ A₂ : Set (SequentStar V)} (g : ∀ S ∈ A₁, STLNTree A₂ S) :
    {S : SequentStar V} → STLNTree A₁ S → STLNTree A₂ S
  | _, .byAssumption hS => g _ hS | _, .idAx A => .idAx A | _, .botL => .botL | _, .topR => .topR
  | _, .weakL A d => .weakL A (d.graft g) | _, .weakR A d => .weakR A (d.graft g)
  | _, .contractL A d => .contractL A (d.graft g) | _, .cut d₁ d₂ => .cut (d₁.graft g) (d₂.graft g)
  | _, .andL1 A B d => .andL1 A B (d.graft g) | _, .andL2 A B d => .andL2 A B (d.graft g)
  | _, .andR d₁ d₂ => .andR (d₁.graft g) (d₂.graft g)
  | _, .orL d₁ d₂ => .orL (d₁.graft g) (d₂.graft g)
  | _, .orR1 A B d => .orR1 A B (d.graft g) | _, .orR2 A B d => .orR2 A B (d.graft g)
  | _, .ruleN d => .ruleN (d.graft g) | _, .impL d₁ d₂ => .impL (d₁.graft g) (d₂.graft g)
  | _, .impR d => .impR (d.graft g)

/-- Proof trees of the cut-free $\nabla$-analytic sequent calculus $\mathbf{iK_d}$ over
$\mathcal{L}$. -/
inductive IKdTree {V : Type u} (assumptions : Set (Sequent V)) : Sequent V → Type u
  | byAssumption {S : Sequent V} (hS : S ∈ assumptions) : IKdTree assumptions S
  | idAtom (p : V) : IKdTree assumptions ⟨{.atom p}, some (.atom p)⟩
  | botL : IKdTree assumptions ⟨{.bot}, none⟩
  | topR : IKdTree assumptions ⟨0, some .top⟩
  | weakL {Γ Δ} (Θ : Multiset (Formula V)) :
      IKdTree assumptions ⟨Γ, Δ⟩ → IKdTree assumptions ⟨Γ + Θ, Δ⟩
  | weakR {Γ} (A : Formula V) :
      IKdTree assumptions ⟨Γ, none⟩ → IKdTree assumptions ⟨Γ, some A⟩
  | andL {Γ Δ} (n : ℕ) (A B : Formula V) :
      IKdTree assumptions ⟨Γ + {A.nablaIter n} + {B.nablaIter n}, Δ⟩ →
      IKdTree assumptions ⟨Γ + {(Formula.and A B).nablaIter n}, Δ⟩
  | andR {Γ A B} : IKdTree assumptions ⟨Γ, some A⟩ → IKdTree assumptions ⟨Γ, some B⟩ →
      IKdTree assumptions ⟨Γ, some (.and A B)⟩
  | orL {Γ Δ} (n : ℕ) (A B : Formula V) :
      IKdTree assumptions ⟨Γ + {A.nablaIter n}, Δ⟩ →
      IKdTree assumptions ⟨Γ + {B.nablaIter n}, Δ⟩ →
      IKdTree assumptions ⟨Γ + {(Formula.or A B).nablaIter n}, Δ⟩
  | orR1 {Γ} (A B : Formula V) :
      IKdTree assumptions ⟨Γ, some A⟩ → IKdTree assumptions ⟨Γ, some (.or A B)⟩
  | orR2 {Γ} (A B : Formula V) :
      IKdTree assumptions ⟨Γ, some B⟩ → IKdTree assumptions ⟨Γ, some (.or A B)⟩
  | impL {Γ Δ} (n : ℕ) (A B : Formula V) :
      IKdTree assumptions ⟨Γ + {(Formula.imp A B).nablaIter (n + 1)}, some (A.nablaIter n)⟩ →
      IKdTree assumptions ⟨Γ + {(Formula.imp A B).nablaIter (n + 1)} + {B.nablaIter n}, Δ⟩ →
      IKdTree assumptions ⟨Γ + {(Formula.imp A B).nablaIter (n + 1)}, Δ⟩
  | impR {Γ A B} : IKdTree assumptions ⟨nablaMultiset 1 Γ + {A}, some B⟩ →
      IKdTree assumptions ⟨Γ, some (.imp A B)⟩
  | himpL {Γ Δ} (n : ℕ) (A B : Formula V) :
      IKdTree assumptions ⟨Γ + {(Formula.himp A B).nablaIter n}, some (A.nablaIter n)⟩ →
      IKdTree assumptions ⟨Γ + {B.nablaIter n}, Δ⟩ →
      IKdTree assumptions ⟨Γ + {(Formula.himp A B).nablaIter n}, Δ⟩
  | himpR {Γ A B} : IKdTree assumptions ⟨Γ + {A}, some B⟩ →
      IKdTree assumptions ⟨Γ, some (.himp A B)⟩
  | ruleN {Γ Δ} : IKdTree assumptions ⟨Γ, Δ⟩ →
      IKdTree assumptions ⟨nablaMultiset 1 Γ, Δ.map Formula.nabla⟩

/-- Height $h(\mathcal{D})$ of an $\mathbf{iK_d}$-proof tree (`0` on assumptions and axioms). -/
@[expose] def IKdTree.height {V : Type u} {assumptions : Set (Sequent V)} :
    {S : Sequent V} → IKdTree assumptions S → ℕ
  | _, .byAssumption _ | _, .idAtom _ | _, .botL | _, .topR => 0
  | _, .weakL _ d | _, .weakR _ d | _, .andL _ _ _ d | _, .orR1 _ _ d | _, .orR2 _ _ d
  | _, .impR d | _, .himpR d | _, .ruleN d => d.height + 1
  | _, .andR d₁ d₂ | _, .orL _ _ _ d₁ d₂ | _, .impL _ _ _ d₁ d₂ | _, .himpL _ _ _ d₁ d₂ =>
      max d₁.height d₂.height + 1

@[simp] theorem IKdTree.height_byAssumption {V : Type u} {assumptions : Set (Sequent V)}
    {S : Sequent V} (hS : S ∈ assumptions) : (IKdTree.byAssumption hS).height = 0 := rfl
@[simp] theorem IKdTree.height_idAtom {V : Type u} {assumptions : Set (Sequent V)} (p : V) :
    (IKdTree.idAtom (assumptions := assumptions) p).height = 0 := rfl
@[simp] theorem IKdTree.height_botL {V : Type u} {assumptions : Set (Sequent V)} :
    (IKdTree.botL (assumptions := assumptions)).height = 0 := rfl
@[simp] theorem IKdTree.height_topR {V : Type u} {assumptions : Set (Sequent V)} :
    (IKdTree.topR (assumptions := assumptions)).height = 0 := rfl
@[simp] theorem IKdTree.height_weakL {V : Type u} {assumptions : Set (Sequent V)} {Γ Δ}
    (Θ : Multiset (Formula V)) (d : IKdTree assumptions ⟨Γ, Δ⟩) :
    (IKdTree.weakL Θ d).height = d.height + 1 := rfl
@[simp] theorem IKdTree.height_weakR {V : Type u} {assumptions : Set (Sequent V)} {Γ}
    (A : Formula V) (d : IKdTree assumptions ⟨Γ, none⟩) :
    (IKdTree.weakR A d).height = d.height + 1 := rfl
@[simp] theorem IKdTree.height_andL {V : Type u} {assumptions : Set (Sequent V)} {Γ Δ} (n : ℕ)
    (A B : Formula V) (d : IKdTree assumptions ⟨Γ + {A.nablaIter n} + {B.nablaIter n}, Δ⟩) :
    (IKdTree.andL n A B d).height = d.height + 1 := rfl
@[simp] theorem IKdTree.height_andR {V : Type u} {assumptions : Set (Sequent V)} {Γ A B}
    (d₁ : IKdTree assumptions ⟨Γ, some A⟩) (d₂ : IKdTree assumptions ⟨Γ, some B⟩) :
    (IKdTree.andR d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
@[simp] theorem IKdTree.height_orL {V : Type u} {assumptions : Set (Sequent V)} {Γ Δ} (n : ℕ)
    (A B : Formula V) (d₁ : IKdTree assumptions ⟨Γ + {A.nablaIter n}, Δ⟩)
    (d₂ : IKdTree assumptions ⟨Γ + {B.nablaIter n}, Δ⟩) :
    (IKdTree.orL n A B d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
@[simp] theorem IKdTree.height_orR1 {V : Type u} {assumptions : Set (Sequent V)} {Γ}
    (A B : Formula V) (d : IKdTree assumptions ⟨Γ, some A⟩) :
    (IKdTree.orR1 A B d).height = d.height + 1 := rfl
@[simp] theorem IKdTree.height_orR2 {V : Type u} {assumptions : Set (Sequent V)} {Γ}
    (A B : Formula V) (d : IKdTree assumptions ⟨Γ, some B⟩) :
    (IKdTree.orR2 A B d).height = d.height + 1 := rfl
@[simp] theorem IKdTree.height_impL {V : Type u} {assumptions : Set (Sequent V)} {Γ Δ} (n : ℕ)
    (A B : Formula V)
    (d₁ : IKdTree assumptions ⟨Γ + {(Formula.imp A B).nablaIter (n + 1)}, some (A.nablaIter n)⟩)
    (d₂ : IKdTree assumptions ⟨Γ + {(Formula.imp A B).nablaIter (n + 1)} + {B.nablaIter n}, Δ⟩) :
    (IKdTree.impL n A B d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
@[simp] theorem IKdTree.height_impR {V : Type u} {assumptions : Set (Sequent V)} {Γ A B}
    (d : IKdTree assumptions ⟨nablaMultiset 1 Γ + {A}, some B⟩) :
    (IKdTree.impR d).height = d.height + 1 := rfl
@[simp] theorem IKdTree.height_himpL {V : Type u} {assumptions : Set (Sequent V)} {Γ Δ} (n : ℕ)
    (A B : Formula V)
    (d₁ : IKdTree assumptions ⟨Γ + {(Formula.himp A B).nablaIter n}, some (A.nablaIter n)⟩)
    (d₂ : IKdTree assumptions ⟨Γ + {B.nablaIter n}, Δ⟩) :
    (IKdTree.himpL n A B d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
@[simp] theorem IKdTree.height_himpR {V : Type u} {assumptions : Set (Sequent V)} {Γ A B}
    (d : IKdTree assumptions ⟨Γ + {A}, some B⟩) :
    (IKdTree.himpR d).height = d.height + 1 := rfl
@[simp] theorem IKdTree.height_ruleN {V : Type u} {assumptions : Set (Sequent V)} {Γ Δ}
    (d : IKdTree assumptions ⟨Γ, Δ⟩) : (IKdTree.ruleN d).height = d.height + 1 := rfl

/-- Transport an $\mathbf{iK_d}$-proof tree along an equality of conclusion sequents. -/
@[expose] def IKdTree.castSeq {V : Type u} {assumptions : Set (Sequent V)} {S₁ S₂ : Sequent V}
    (h : S₁ = S₂) (d : IKdTree assumptions S₁) : IKdTree assumptions S₂ := h ▸ d

@[simp] theorem IKdTree.height_castSeq {V : Type u} {assumptions : Set (Sequent V)}
    {S₁ S₂ : Sequent V} (h : S₁ = S₂) (d : IKdTree assumptions S₁) :
    (d.castSeq h).height = d.height := by cases h; rfl

/-- Grafting $\mathbf{iK_d}$-proof trees onto assumption leaves. -/
def IKdTree.graft {V : Type u} {A₁ A₂ : Set (Sequent V)} (g : ∀ S ∈ A₁, IKdTree A₂ S) :
    {S : Sequent V} → IKdTree A₁ S → IKdTree A₂ S
  | _, .byAssumption hS => g _ hS | _, .idAtom p => .idAtom p | _, .botL => .botL
  | _, .topR => .topR | _, .weakL Θ d => .weakL Θ (d.graft g)
  | _, .weakR A d => .weakR A (d.graft g) | _, .andL n A B d => .andL n A B (d.graft g)
  | _, .andR d₁ d₂ => .andR (d₁.graft g) (d₂.graft g)
  | _, .orL n A B d₁ d₂ => .orL n A B (d₁.graft g) (d₂.graft g)
  | _, .orR1 A B d => .orR1 A B (d.graft g) | _, .orR2 A B d => .orR2 A B (d.graft g)
  | _, .impL n A B d₁ d₂ => .impL n A B (d₁.graft g) (d₂.graft g)
  | _, .impR d => .impR (d.graft g)
  | _, .himpL n A B d₁ d₂ => .himpL n A B (d₁.graft g) (d₂.graft g)
  | _, .himpR d => .himpR (d.graft g) | _, .ruleN d => .ruleN (d.graft g)

/-- Height-preserving weakening of the assumption set in an $\mathbf{iK_d}$-proof tree. -/
def IKdTree.monoAssumptions {V : Type u} {A₁ A₂ : Set (Sequent V)} (h : A₁ ⊆ A₂) :
    {S : Sequent V} → IKdTree A₁ S → IKdTree A₂ S
  | _, .byAssumption hS => .byAssumption (h hS) | _, .idAtom p => .idAtom p | _, .botL => .botL
  | _, .topR => .topR | _, .weakL Θ d => .weakL Θ (d.monoAssumptions h)
  | _, .weakR A d => .weakR A (d.monoAssumptions h)
  | _, .andL n A B d => .andL n A B (d.monoAssumptions h)
  | _, .andR d₁ d₂ => .andR (d₁.monoAssumptions h) (d₂.monoAssumptions h)
  | _, .orL n A B d₁ d₂ => .orL n A B (d₁.monoAssumptions h) (d₂.monoAssumptions h)
  | _, .orR1 A B d => .orR1 A B (d.monoAssumptions h)
  | _, .orR2 A B d => .orR2 A B (d.monoAssumptions h)
  | _, .impL n A B d₁ d₂ => .impL n A B (d₁.monoAssumptions h) (d₂.monoAssumptions h)
  | _, .impR d => .impR (d.monoAssumptions h)
  | _, .himpL n A B d₁ d₂ => .himpL n A B (d₁.monoAssumptions h) (d₂.monoAssumptions h)
  | _, .himpR d => .himpR (d.monoAssumptions h) | _, .ruleN d => .ruleN (d.monoAssumptions h)

@[simp] theorem IKdTree.height_monoAssumptions {V : Type u} {A₁ A₂ : Set (Sequent V)} (h : A₁ ⊆ A₂)
    {S : Sequent V} (d : IKdTree A₁ S) : (d.monoAssumptions h).height = d.height := by
  induction d <;> simp [IKdTree.monoAssumptions, *]

/-- Proof trees of the cut-free $\nabla$-analytic sequent calculus $\mathbf{iK_{d*}}$ over
$\mathcal{L}_*$. -/
inductive IKdStarTree {V : Type u} (assumptions : Set (SequentStar V)) : SequentStar V → Type u
  | byAssumption {S : SequentStar V} (hS : S ∈ assumptions) : IKdStarTree assumptions S
  | idAtom (p : V) : IKdStarTree assumptions ⟨{.atom p}, some (.atom p)⟩
  | botL : IKdStarTree assumptions ⟨{.bot}, none⟩
  | topR : IKdStarTree assumptions ⟨0, some .top⟩
  | weakL {Γ Δ} (Θ : Multiset (FormulaStar V)) :
      IKdStarTree assumptions ⟨Γ, Δ⟩ → IKdStarTree assumptions ⟨Γ + Θ, Δ⟩
  | weakR {Γ} (A : FormulaStar V) :
      IKdStarTree assumptions ⟨Γ, none⟩ → IKdStarTree assumptions ⟨Γ, some A⟩
  | andL {Γ Δ} (n : ℕ) (A B : FormulaStar V) :
      IKdStarTree assumptions ⟨Γ + {A.nablaIter n} + {B.nablaIter n}, Δ⟩ →
      IKdStarTree assumptions ⟨Γ + {(FormulaStar.and A B).nablaIter n}, Δ⟩
  | andR {Γ A B} : IKdStarTree assumptions ⟨Γ, some A⟩ → IKdStarTree assumptions ⟨Γ, some B⟩ →
      IKdStarTree assumptions ⟨Γ, some (.and A B)⟩
  | orL {Γ Δ} (n : ℕ) (A B : FormulaStar V) :
      IKdStarTree assumptions ⟨Γ + {A.nablaIter n}, Δ⟩ →
      IKdStarTree assumptions ⟨Γ + {B.nablaIter n}, Δ⟩ →
      IKdStarTree assumptions ⟨Γ + {(FormulaStar.or A B).nablaIter n}, Δ⟩
  | orR1 {Γ} (A B : FormulaStar V) :
      IKdStarTree assumptions ⟨Γ, some A⟩ → IKdStarTree assumptions ⟨Γ, some (.or A B)⟩
  | orR2 {Γ} (A B : FormulaStar V) :
      IKdStarTree assumptions ⟨Γ, some B⟩ → IKdStarTree assumptions ⟨Γ, some (.or A B)⟩
  | impL {Γ Δ} (n : ℕ) (A B : FormulaStar V) :
      IKdStarTree assumptions
        ⟨Γ + {(FormulaStar.imp A B).nablaIter (n + 1)}, some (A.nablaIter n)⟩ →
      IKdStarTree assumptions
        ⟨Γ + {(FormulaStar.imp A B).nablaIter (n + 1)} + {B.nablaIter n}, Δ⟩ →
      IKdStarTree assumptions ⟨Γ + {(FormulaStar.imp A B).nablaIter (n + 1)}, Δ⟩
  | impR {Γ A B} : IKdStarTree assumptions ⟨nablaStarMultiset 1 Γ + {A}, some B⟩ →
      IKdStarTree assumptions ⟨Γ, some (.imp A B)⟩
  | ruleN {Γ Δ} : IKdStarTree assumptions ⟨Γ, Δ⟩ →
      IKdStarTree assumptions ⟨nablaStarMultiset 1 Γ, Δ.map FormulaStar.nabla⟩

/-- Height $h(\mathcal{D})$ of an $\mathbf{iK_{d*}}$-proof tree. -/
@[expose] def IKdStarTree.height {V : Type u} {assumptions : Set (SequentStar V)} :
    {S : SequentStar V} → IKdStarTree assumptions S → ℕ
  | _, .byAssumption _ | _, .idAtom _ | _, .botL | _, .topR => 0
  | _, .weakL _ d | _, .weakR _ d | _, .andL _ _ _ d | _, .orR1 _ _ d | _, .orR2 _ _ d
  | _, .impR d | _, .ruleN d => d.height + 1
  | _, .andR d₁ d₂ | _, .orL _ _ _ d₁ d₂ | _, .impL _ _ _ d₁ d₂ => max d₁.height d₂.height + 1

@[simp] theorem IKdStarTree.height_byAssumption {V : Type u} {assumptions : Set (SequentStar V)}
    {S : SequentStar V} (hS : S ∈ assumptions) : (IKdStarTree.byAssumption hS).height = 0 := rfl
@[simp] theorem IKdStarTree.height_idAtom {V : Type u} {assumptions : Set (SequentStar V)} (p : V) :
    (IKdStarTree.idAtom (assumptions := assumptions) p).height = 0 := rfl
@[simp] theorem IKdStarTree.height_botL {V : Type u} {assumptions : Set (SequentStar V)} :
    (IKdStarTree.botL (assumptions := assumptions)).height = 0 := rfl
@[simp] theorem IKdStarTree.height_topR {V : Type u} {assumptions : Set (SequentStar V)} :
    (IKdStarTree.topR (assumptions := assumptions)).height = 0 := rfl
@[simp] theorem IKdStarTree.height_weakL {V : Type u} {assumptions : Set (SequentStar V)} {Γ Δ}
    (Θ : Multiset (FormulaStar V)) (d : IKdStarTree assumptions ⟨Γ, Δ⟩) :
    (IKdStarTree.weakL Θ d).height = d.height + 1 := rfl
@[simp] theorem IKdStarTree.height_weakR {V : Type u} {assumptions : Set (SequentStar V)} {Γ}
    (A : FormulaStar V) (d : IKdStarTree assumptions ⟨Γ, none⟩) :
    (IKdStarTree.weakR A d).height = d.height + 1 := rfl
@[simp] theorem IKdStarTree.height_andL {V : Type u} {assumptions : Set (SequentStar V)} {Γ Δ}
    (n : ℕ) (A B : FormulaStar V)
    (d : IKdStarTree assumptions ⟨Γ + {A.nablaIter n} + {B.nablaIter n}, Δ⟩) :
    (IKdStarTree.andL n A B d).height = d.height + 1 := rfl
@[simp] theorem IKdStarTree.height_andR {V : Type u} {assumptions : Set (SequentStar V)} {Γ A B}
    (d₁ : IKdStarTree assumptions ⟨Γ, some A⟩) (d₂ : IKdStarTree assumptions ⟨Γ, some B⟩) :
    (IKdStarTree.andR d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
@[simp] theorem IKdStarTree.height_orL {V : Type u} {assumptions : Set (SequentStar V)} {Γ Δ}
    (n : ℕ) (A B : FormulaStar V) (d₁ : IKdStarTree assumptions ⟨Γ + {A.nablaIter n}, Δ⟩)
    (d₂ : IKdStarTree assumptions ⟨Γ + {B.nablaIter n}, Δ⟩) :
    (IKdStarTree.orL n A B d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
@[simp] theorem IKdStarTree.height_orR1 {V : Type u} {assumptions : Set (SequentStar V)} {Γ}
    (A B : FormulaStar V) (d : IKdStarTree assumptions ⟨Γ, some A⟩) :
    (IKdStarTree.orR1 A B d).height = d.height + 1 := rfl
@[simp] theorem IKdStarTree.height_orR2 {V : Type u} {assumptions : Set (SequentStar V)} {Γ}
    (A B : FormulaStar V) (d : IKdStarTree assumptions ⟨Γ, some B⟩) :
    (IKdStarTree.orR2 A B d).height = d.height + 1 := rfl
@[simp] theorem IKdStarTree.height_impL {V : Type u} {assumptions : Set (SequentStar V)} {Γ Δ}
    (n : ℕ) (A B : FormulaStar V)
    (d₁ : IKdStarTree assumptions
      ⟨Γ + {(FormulaStar.imp A B).nablaIter (n + 1)}, some (A.nablaIter n)⟩)
    (d₂ : IKdStarTree assumptions
      ⟨Γ + {(FormulaStar.imp A B).nablaIter (n + 1)} + {B.nablaIter n}, Δ⟩) :
    (IKdStarTree.impL n A B d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
@[simp] theorem IKdStarTree.height_impR {V : Type u} {assumptions : Set (SequentStar V)} {Γ A B}
    (d : IKdStarTree assumptions ⟨nablaStarMultiset 1 Γ + {A}, some B⟩) :
    (IKdStarTree.impR d).height = d.height + 1 := rfl
@[simp] theorem IKdStarTree.height_ruleN {V : Type u} {assumptions : Set (SequentStar V)} {Γ Δ}
    (d : IKdStarTree assumptions ⟨Γ, Δ⟩) : (IKdStarTree.ruleN d).height = d.height + 1 := rfl

/-- Transport an $\mathbf{iK_{d*}}$-proof tree along an equality of conclusion sequents. -/
@[expose] def IKdStarTree.castSeq {V : Type u} {assumptions : Set (SequentStar V)}
    {S₁ S₂ : SequentStar V} (h : S₁ = S₂) (d : IKdStarTree assumptions S₁) :
    IKdStarTree assumptions S₂ := h ▸ d

@[simp] theorem IKdStarTree.height_castSeq {V : Type u} {assumptions : Set (SequentStar V)}
    {S₁ S₂ : SequentStar V} (h : S₁ = S₂) (d : IKdStarTree assumptions S₁) :
    (d.castSeq h).height = d.height := by cases h; rfl

/-- Grafting $\mathbf{iK_{d*}}$-proof trees onto assumption leaves. -/
def IKdStarTree.graft {V : Type u} {A₁ A₂ : Set (SequentStar V)} (g : ∀ S ∈ A₁, IKdStarTree A₂ S) :
    {S : SequentStar V} → IKdStarTree A₁ S → IKdStarTree A₂ S
  | _, .byAssumption hS => g _ hS | _, .idAtom p => .idAtom p | _, .botL => .botL
  | _, .topR => .topR | _, .weakL Θ d => .weakL Θ (d.graft g)
  | _, .weakR A d => .weakR A (d.graft g) | _, .andL n A B d => .andL n A B (d.graft g)
  | _, .andR d₁ d₂ => .andR (d₁.graft g) (d₂.graft g)
  | _, .orL n A B d₁ d₂ => .orL n A B (d₁.graft g) (d₂.graft g)
  | _, .orR1 A B d => .orR1 A B (d.graft g) | _, .orR2 A B d => .orR2 A B (d.graft g)
  | _, .impL n A B d₁ d₂ => .impL n A B (d₁.graft g) (d₂.graft g)
  | _, .impR d => .impR (d.graft g) | _, .ruleN d => .ruleN (d.graft g)

/-- Height-preserving weakening of the assumption set in an $\mathbf{iK_{d*}}$-proof tree. -/
def IKdStarTree.monoAssumptions {V : Type u} {A₁ A₂ : Set (SequentStar V)} (h : A₁ ⊆ A₂) :
    {S : SequentStar V} → IKdStarTree A₁ S → IKdStarTree A₂ S
  | _, .byAssumption hS => .byAssumption (h hS) | _, .idAtom p => .idAtom p | _, .botL => .botL
  | _, .topR => .topR | _, .weakL Θ d => .weakL Θ (d.monoAssumptions h)
  | _, .weakR A d => .weakR A (d.monoAssumptions h)
  | _, .andL n A B d => .andL n A B (d.monoAssumptions h)
  | _, .andR d₁ d₂ => .andR (d₁.monoAssumptions h) (d₂.monoAssumptions h)
  | _, .orL n A B d₁ d₂ => .orL n A B (d₁.monoAssumptions h) (d₂.monoAssumptions h)
  | _, .orR1 A B d => .orR1 A B (d.monoAssumptions h)
  | _, .orR2 A B d => .orR2 A B (d.monoAssumptions h)
  | _, .impL n A B d₁ d₂ => .impL n A B (d₁.monoAssumptions h) (d₂.monoAssumptions h)
  | _, .impR d => .impR (d.monoAssumptions h) | _, .ruleN d => .ruleN (d.monoAssumptions h)

@[simp] theorem IKdStarTree.height_monoAssumptions {V : Type u} {A₁ A₂ : Set (SequentStar V)}
    (h : A₁ ⊆ A₂) {S : SequentStar V} (d : IKdStarTree A₁ S) :
    (d.monoAssumptions h).height = d.height := by
  induction d <;> simp [IKdStarTree.monoAssumptions, IKdStarTree.height, *]

/-- Syntactic embedding of an $\mathbf{iK_{d*}}$-proof tree into $\mathbf{iK_d}$ preserving exact
proof height. -/
def IKdStarTree.toIKdTree {V : Type u} {assumptions : Set (SequentStar V)} :
    {S : SequentStar V} → IKdStarTree assumptions S →
    IKdTree (SequentStar.toSequent '' assumptions) S.toSequent
  | _, .byAssumption hS => .byAssumption ⟨_, hS, rfl⟩
  | _, .idAtom p => .idAtom p | _, .botL => .botL | _, .topR => .topR
  | _, @weakL _ _ _ _ Θ d =>
      (IKdTree.weakL (Θ.map FormulaStar.toFormula) d.toIKdTree).castSeq
        (by simp [SequentStar.toSequent])
  | _, .weakR A d => .weakR A.toFormula d.toIKdTree
  | _, @andL _ _ Γ Δ n A B d =>
      (IKdTree.andL (Γ := Γ.map FormulaStar.toFormula) (Δ := Δ.map FormulaStar.toFormula)
        n A.toFormula B.toFormula
        (d.toIKdTree.castSeq (by simp [SequentStar.toSequent]))).castSeq
        (by simp [SequentStar.toSequent])
  | _, .andR d₁ d₂ => .andR d₁.toIKdTree d₂.toIKdTree
  | _, @orL _ _ Γ Δ n A B d₁ d₂ =>
      (IKdTree.orL (Γ := Γ.map FormulaStar.toFormula) (Δ := Δ.map FormulaStar.toFormula)
        n A.toFormula B.toFormula
        (d₁.toIKdTree.castSeq (by simp [SequentStar.toSequent]))
        (d₂.toIKdTree.castSeq (by simp [SequentStar.toSequent]))).castSeq
        (by simp [SequentStar.toSequent])
  | _, .orR1 A B d => .orR1 A.toFormula B.toFormula d.toIKdTree
  | _, .orR2 A B d => .orR2 A.toFormula B.toFormula d.toIKdTree
  | _, @impL _ _ Γ Δ n A B d₁ d₂ =>
      (IKdTree.impL (Γ := Γ.map FormulaStar.toFormula) (Δ := Δ.map FormulaStar.toFormula)
        n A.toFormula B.toFormula
        (d₁.toIKdTree.castSeq (by simp [SequentStar.toSequent]))
        (d₂.toIKdTree.castSeq (by simp [SequentStar.toSequent]))).castSeq
        (by simp [SequentStar.toSequent])
  | _, @impR _ _ Γ _ _ d =>
      IKdTree.impR (Γ := Γ.map FormulaStar.toFormula)
        (d.toIKdTree.castSeq (by simp [SequentStar.toSequent]))
  | _, @ruleN _ _ _ Δ d =>
      (IKdTree.ruleN d.toIKdTree).castSeq (by cases Δ <;> simp [SequentStar.toSequent])

/-- The embedding `IKdStarTree.toIKdTree` preserves exact proof height. -/
@[simp] theorem IKdStarTree.height_toIKdTree {V : Type u} {assumptions : Set (SequentStar V)}
    {S : SequentStar V} (d : IKdStarTree assumptions S) :
    d.toIKdTree.height = d.height := by
  induction d <;>
    simp_all only [IKdStarTree.toIKdTree, IKdStarTree.height, IKdTree.height_castSeq,
      IKdTree.height] <;> congr 1; congr 1

/-- Proof trees of the calculus $\mathbf{iK_d^+}$ obtained by extending $\mathbf{iK_d}$ with cut.
-/
inductive IKdPlusTree {V : Type u} (assumptions : Set (Sequent V)) : Sequent V → Type u
  | byAssumption {S : Sequent V} (hS : S ∈ assumptions) : IKdPlusTree assumptions S
  | idAtom (p : V) : IKdPlusTree assumptions ⟨{.atom p}, some (.atom p)⟩
  | botL : IKdPlusTree assumptions ⟨{.bot}, none⟩
  | topR : IKdPlusTree assumptions ⟨0, some .top⟩
  | weakL {Γ Δ} (Θ : Multiset (Formula V)) :
      IKdPlusTree assumptions ⟨Γ, Δ⟩ → IKdPlusTree assumptions ⟨Γ + Θ, Δ⟩
  | weakR {Γ} (A : Formula V) :
      IKdPlusTree assumptions ⟨Γ, none⟩ → IKdPlusTree assumptions ⟨Γ, some A⟩
  | cut {Γ Θ Δ} {A : Formula V} :
      IKdPlusTree assumptions ⟨Γ, some A⟩ → IKdPlusTree assumptions ⟨Θ + {A}, Δ⟩ →
      IKdPlusTree assumptions ⟨Θ + Γ, Δ⟩
  | andL {Γ Δ} (n : ℕ) (A B : Formula V) :
      IKdPlusTree assumptions ⟨Γ + {A.nablaIter n} + {B.nablaIter n}, Δ⟩ →
      IKdPlusTree assumptions ⟨Γ + {(Formula.and A B).nablaIter n}, Δ⟩
  | andR {Γ A B} : IKdPlusTree assumptions ⟨Γ, some A⟩ → IKdPlusTree assumptions ⟨Γ, some B⟩ →
      IKdPlusTree assumptions ⟨Γ, some (.and A B)⟩
  | orL {Γ Δ} (n : ℕ) (A B : Formula V) :
      IKdPlusTree assumptions ⟨Γ + {A.nablaIter n}, Δ⟩ →
      IKdPlusTree assumptions ⟨Γ + {B.nablaIter n}, Δ⟩ →
      IKdPlusTree assumptions ⟨Γ + {(Formula.or A B).nablaIter n}, Δ⟩
  | orR1 {Γ} (A B : Formula V) :
      IKdPlusTree assumptions ⟨Γ, some A⟩ → IKdPlusTree assumptions ⟨Γ, some (.or A B)⟩
  | orR2 {Γ} (A B : Formula V) :
      IKdPlusTree assumptions ⟨Γ, some B⟩ → IKdPlusTree assumptions ⟨Γ, some (.or A B)⟩
  | impL {Γ Δ} (n : ℕ) (A B : Formula V) :
      IKdPlusTree assumptions
        ⟨Γ + {(Formula.imp A B).nablaIter (n + 1)}, some (A.nablaIter n)⟩ →
      IKdPlusTree assumptions
        ⟨Γ + {(Formula.imp A B).nablaIter (n + 1)} + {B.nablaIter n}, Δ⟩ →
      IKdPlusTree assumptions ⟨Γ + {(Formula.imp A B).nablaIter (n + 1)}, Δ⟩
  | impR {Γ A B} : IKdPlusTree assumptions ⟨nablaMultiset 1 Γ + {A}, some B⟩ →
      IKdPlusTree assumptions ⟨Γ, some (.imp A B)⟩
  | himpL {Γ Δ} (n : ℕ) (A B : Formula V) :
      IKdPlusTree assumptions ⟨Γ + {(Formula.himp A B).nablaIter n}, some (A.nablaIter n)⟩ →
      IKdPlusTree assumptions ⟨Γ + {B.nablaIter n}, Δ⟩ →
      IKdPlusTree assumptions ⟨Γ + {(Formula.himp A B).nablaIter n}, Δ⟩
  | himpR {Γ A B} : IKdPlusTree assumptions ⟨Γ + {A}, some B⟩ →
      IKdPlusTree assumptions ⟨Γ, some (.himp A B)⟩
  | ruleN {Γ Δ} : IKdPlusTree assumptions ⟨Γ, Δ⟩ →
      IKdPlusTree assumptions ⟨nablaMultiset 1 Γ, Δ.map Formula.nabla⟩

/-- Height $h(\mathcal{D})$ of an $\mathbf{iK_d^+}$-proof tree. -/
@[expose] def IKdPlusTree.height {V : Type u} {assumptions : Set (Sequent V)} :
    {S : Sequent V} → IKdPlusTree assumptions S → ℕ
  | _, .byAssumption _ | _, .idAtom _ | _, .botL | _, .topR => 0
  | _, .weakL _ d | _, .weakR _ d | _, .andL _ _ _ d | _, .orR1 _ _ d | _, .orR2 _ _ d
  | _, .impR d | _, .himpR d | _, .ruleN d => d.height + 1
  | _, .cut d₁ d₂ | _, .andR d₁ d₂ | _, .orL _ _ _ d₁ d₂ | _, .impL _ _ _ d₁ d₂
  | _, .himpL _ _ _ d₁ d₂ => max d₁.height d₂.height + 1

/-- Inclusion of cut-free $\mathbf{iK_d}$-proof trees into $\mathbf{iK_d^+}$. -/
def IKdTree.toPlus {V : Type u} {assumptions : Set (Sequent V)} :
    {S : Sequent V} → IKdTree assumptions S → IKdPlusTree assumptions S
  | _, .byAssumption hS => .byAssumption hS | _, .idAtom p => .idAtom p | _, .botL => .botL
  | _, .topR => .topR | _, .weakL Θ d => .weakL Θ d.toPlus | _, .weakR A d => .weakR A d.toPlus
  | _, .andL n A B d => .andL n A B d.toPlus | _, .andR d₁ d₂ => .andR d₁.toPlus d₂.toPlus
  | _, .orL n A B d₁ d₂ => .orL n A B d₁.toPlus d₂.toPlus
  | _, .orR1 A B d => .orR1 A B d.toPlus | _, .orR2 A B d => .orR2 A B d.toPlus
  | _, .impL n A B d₁ d₂ => .impL n A B d₁.toPlus d₂.toPlus | _, .impR d => .impR d.toPlus
  | _, .himpL n A B d₁ d₂ => .himpL n A B d₁.toPlus d₂.toPlus | _, .himpR d => .himpR d.toPlus
  | _, .ruleN d => .ruleN d.toPlus

/-- Grafting $\mathbf{iK_d^+}$-proof trees onto assumption leaves. -/
def IKdPlusTree.graft {V : Type u} {A₁ A₂ : Set (Sequent V)} (g : ∀ S ∈ A₁, IKdPlusTree A₂ S) :
    {S : Sequent V} → IKdPlusTree A₁ S → IKdPlusTree A₂ S
  | _, .byAssumption hS => g _ hS | _, .idAtom p => .idAtom p | _, .botL => .botL
  | _, .topR => .topR | _, .weakL Θ d => .weakL Θ (d.graft g)
  | _, .weakR A d => .weakR A (d.graft g) | _, .cut d₁ d₂ => .cut (d₁.graft g) (d₂.graft g)
  | _, .andL n A B d => .andL n A B (d.graft g)
  | _, .andR d₁ d₂ => .andR (d₁.graft g) (d₂.graft g)
  | _, .orL n A B d₁ d₂ => .orL n A B (d₁.graft g) (d₂.graft g)
  | _, .orR1 A B d => .orR1 A B (d.graft g) | _, .orR2 A B d => .orR2 A B (d.graft g)
  | _, .impL n A B d₁ d₂ => .impL n A B (d₁.graft g) (d₂.graft g)
  | _, .impR d => .impR (d.graft g)
  | _, .himpL n A B d₁ d₂ => .himpL n A B (d₁.graft g) (d₂.graft g)
  | _, .himpR d => .himpR (d.graft g) | _, .ruleN d => .ruleN (d.graft g)

/-- Proof trees of the calculus $\mathbf{iK_{d*}^+}$ obtained by extending $\mathbf{iK_{d*}}$ with
cut. -/
inductive IKdStarPlusTree {V : Type u} (assumptions : Set (SequentStar V)) :
    SequentStar V → Type u
  | byAssumption {S : SequentStar V} (hS : S ∈ assumptions) : IKdStarPlusTree assumptions S
  | idAtom (p : V) : IKdStarPlusTree assumptions ⟨{.atom p}, some (.atom p)⟩
  | botL : IKdStarPlusTree assumptions ⟨{.bot}, none⟩
  | topR : IKdStarPlusTree assumptions ⟨0, some .top⟩
  | weakL {Γ Δ} (Θ : Multiset (FormulaStar V)) :
      IKdStarPlusTree assumptions ⟨Γ, Δ⟩ → IKdStarPlusTree assumptions ⟨Γ + Θ, Δ⟩
  | weakR {Γ} (A : FormulaStar V) :
      IKdStarPlusTree assumptions ⟨Γ, none⟩ → IKdStarPlusTree assumptions ⟨Γ, some A⟩
  | cut {Γ Θ Δ} {A : FormulaStar V} :
      IKdStarPlusTree assumptions ⟨Γ, some A⟩ → IKdStarPlusTree assumptions ⟨Θ + {A}, Δ⟩ →
      IKdStarPlusTree assumptions ⟨Θ + Γ, Δ⟩
  | andL {Γ Δ} (n : ℕ) (A B : FormulaStar V) :
      IKdStarPlusTree assumptions ⟨Γ + {A.nablaIter n} + {B.nablaIter n}, Δ⟩ →
      IKdStarPlusTree assumptions ⟨Γ + {(FormulaStar.and A B).nablaIter n}, Δ⟩
  | andR {Γ A B} : IKdStarPlusTree assumptions ⟨Γ, some A⟩ →
      IKdStarPlusTree assumptions ⟨Γ, some B⟩ → IKdStarPlusTree assumptions ⟨Γ, some (.and A B)⟩
  | orL {Γ Δ} (n : ℕ) (A B : FormulaStar V) :
      IKdStarPlusTree assumptions ⟨Γ + {A.nablaIter n}, Δ⟩ →
      IKdStarPlusTree assumptions ⟨Γ + {B.nablaIter n}, Δ⟩ →
      IKdStarPlusTree assumptions ⟨Γ + {(FormulaStar.or A B).nablaIter n}, Δ⟩
  | orR1 {Γ} (A B : FormulaStar V) :
      IKdStarPlusTree assumptions ⟨Γ, some A⟩ → IKdStarPlusTree assumptions ⟨Γ, some (.or A B)⟩
  | orR2 {Γ} (A B : FormulaStar V) :
      IKdStarPlusTree assumptions ⟨Γ, some B⟩ → IKdStarPlusTree assumptions ⟨Γ, some (.or A B)⟩
  | impL {Γ Δ} (n : ℕ) (A B : FormulaStar V) :
      IKdStarPlusTree assumptions
        ⟨Γ + {(FormulaStar.imp A B).nablaIter (n + 1)}, some (A.nablaIter n)⟩ →
      IKdStarPlusTree assumptions
        ⟨Γ + {(FormulaStar.imp A B).nablaIter (n + 1)} + {B.nablaIter n}, Δ⟩ →
      IKdStarPlusTree assumptions ⟨Γ + {(FormulaStar.imp A B).nablaIter (n + 1)}, Δ⟩
  | impR {Γ A B} : IKdStarPlusTree assumptions ⟨nablaStarMultiset 1 Γ + {A}, some B⟩ →
      IKdStarPlusTree assumptions ⟨Γ, some (.imp A B)⟩
  | ruleN {Γ Δ} : IKdStarPlusTree assumptions ⟨Γ, Δ⟩ →
      IKdStarPlusTree assumptions ⟨nablaStarMultiset 1 Γ, Δ.map FormulaStar.nabla⟩

/-- Height $h(\mathcal{D})$ of an $\mathbf{iK_{d*}^+}$-proof tree. -/
@[expose] def IKdStarPlusTree.height {V : Type u} {assumptions : Set (SequentStar V)} :
    {S : SequentStar V} → IKdStarPlusTree assumptions S → ℕ
  | _, .byAssumption _ | _, .idAtom _ | _, .botL | _, .topR => 0
  | _, .weakL _ d | _, .weakR _ d | _, .andL _ _ _ d | _, .orR1 _ _ d | _, .orR2 _ _ d
  | _, .impR d | _, .ruleN d => d.height + 1
  | _, .cut d₁ d₂ | _, .andR d₁ d₂ | _, .orL _ _ _ d₁ d₂ | _, .impL _ _ _ d₁ d₂ =>
      max d₁.height d₂.height + 1

/-- Inclusion of cut-free $\mathbf{iK_{d*}}$-proof trees into $\mathbf{iK_{d*}^+}$. -/
def IKdStarTree.toPlus {V : Type u} {assumptions : Set (SequentStar V)} :
    {S : SequentStar V} → IKdStarTree assumptions S → IKdStarPlusTree assumptions S
  | _, .byAssumption hS => .byAssumption hS | _, .idAtom p => .idAtom p | _, .botL => .botL
  | _, .topR => .topR | _, .weakL Θ d => .weakL Θ d.toPlus | _, .weakR A d => .weakR A d.toPlus
  | _, .andL n A B d => .andL n A B d.toPlus | _, .andR d₁ d₂ => .andR d₁.toPlus d₂.toPlus
  | _, .orL n A B d₁ d₂ => .orL n A B d₁.toPlus d₂.toPlus
  | _, .orR1 A B d => .orR1 A B d.toPlus | _, .orR2 A B d => .orR2 A B d.toPlus
  | _, .impL n A B d₁ d₂ => .impL n A B d₁.toPlus d₂.toPlus | _, .impR d => .impR d.toPlus
  | _, .ruleN d => .ruleN d.toPlus

/-- Grafting $\mathbf{iK_{d*}^+}$-proof trees onto assumption leaves. -/
def IKdStarPlusTree.graft {V : Type u} {A₁ A₂ : Set (SequentStar V)}
    (g : ∀ S ∈ A₁, IKdStarPlusTree A₂ S) :
    {S : SequentStar V} → IKdStarPlusTree A₁ S → IKdStarPlusTree A₂ S
  | _, .byAssumption hS => g _ hS | _, .idAtom p => .idAtom p | _, .botL => .botL
  | _, .topR => .topR | _, .weakL Θ d => .weakL Θ (d.graft g)
  | _, .weakR A d => .weakR A (d.graft g) | _, .cut d₁ d₂ => .cut (d₁.graft g) (d₂.graft g)
  | _, .andL n A B d => .andL n A B (d.graft g)
  | _, .andR d₁ d₂ => .andR (d₁.graft g) (d₂.graft g)
  | _, .orL n A B d₁ d₂ => .orL n A B (d₁.graft g) (d₂.graft g)
  | _, .orR1 A B d => .orR1 A B (d.graft g) | _, .orR2 A B d => .orR2 A B (d.graft g)
  | _, .impL n A B d₁ d₂ => .impL n A B (d₁.graft g) (d₂.graft g)
  | _, .impR d => .impR (d.graft g) | _, .ruleN d => .ruleN (d.graft g)

/-! ### Provability Predicates and Logics $\mathsf{iK_d}$ and $\mathsf{iK_{d*}}$ -/

section Provability
variable {V : Type u}

/-- Derivability $\mathcal{S} \vdash_{\mathbf{STL(N, H)}} S$ from assumption sequents. -/
def STLNHProvesFrom (assumptions : Set (Sequent V)) (S : Sequent V) : Prop :=
  Nonempty (STLNHTree assumptions S)

/-- Provability $\mathbf{STL(N, H)} \vdash S$ without assumptions. -/
def STLNHProves (S : Sequent V) : Prop := STLNHProvesFrom ∅ S

/-- Derivability $\mathcal{S} \vdash_{\mathbf{STL(N)}} S$ from assumption sequents. -/
def STLNProvesFrom (assumptions : Set (SequentStar V)) (S : SequentStar V) : Prop :=
  Nonempty (STLNTree assumptions S)

/-- Provability $\mathbf{STL(N)} \vdash S$ without assumptions. -/
def STLNProves (S : SequentStar V) : Prop := STLNProvesFrom ∅ S

/-- Height-bounded derivability $\mathcal{S} \vdash_h^{\mathbf{iK_d}} S$. -/
def IKdProvesFromAt (assumptions : Set (Sequent V)) (h : ℕ) (S : Sequent V) : Prop :=
  ∃ d : IKdTree assumptions S, d.height ≤ h

/-- Derivability $\mathcal{S} \vdash_{\mathbf{iK_d}} S$ from assumption sequents. -/
def IKdProvesFrom (assumptions : Set (Sequent V)) (S : Sequent V) : Prop :=
  Nonempty (IKdTree assumptions S)

/-- Height-bounded provability $\mathbf{iK_d} \vdash_h S$ without assumptions. -/
def IKdProvesAt (h : ℕ) (S : Sequent V) : Prop := IKdProvesFromAt ∅ h S

/-- Provability $\mathbf{iK_d} \vdash S$ without assumptions. -/
def IKdProves (S : Sequent V) : Prop := IKdProvesFrom ∅ S

/-- Height-bounded derivability $\mathcal{S} \vdash_h^{\mathbf{iK_{d*}}} S$. -/
def IKdStarProvesFromAt (assumptions : Set (SequentStar V)) (h : ℕ) (S : SequentStar V) : Prop :=
  ∃ d : IKdStarTree assumptions S, d.height ≤ h

/-- Derivability $\mathcal{S} \vdash_{\mathbf{iK_{d*}}} S$ from assumption sequents. -/
def IKdStarProvesFrom (assumptions : Set (SequentStar V)) (S : SequentStar V) : Prop :=
  Nonempty (IKdStarTree assumptions S)

/-- Height-bounded provability $\mathbf{iK_{d*}} \vdash_h S$ without assumptions. -/
def IKdStarProvesAt (h : ℕ) (S : SequentStar V) : Prop := IKdStarProvesFromAt ∅ h S

/-- Provability $\mathbf{iK_{d*}} \vdash S$ without assumptions. -/
def IKdStarProves (S : SequentStar V) : Prop := IKdStarProvesFrom ∅ S

/-- Derivability $\mathcal{S} \vdash_{\mathbf{iK_d^+}} S$ from assumption sequents. -/
def IKdPlusProvesFrom (assumptions : Set (Sequent V)) (S : Sequent V) : Prop :=
  Nonempty (IKdPlusTree assumptions S)

/-- Provability $\mathbf{iK_d^+} \vdash S$ without assumptions. -/
def IKdPlusProves (S : Sequent V) : Prop := IKdPlusProvesFrom ∅ S

/-- Derivability $\mathcal{S} \vdash_{\mathbf{iK_{d*}^+}} S$ from assumption sequents. -/
def IKdStarPlusProvesFrom (assumptions : Set (SequentStar V)) (S : SequentStar V) : Prop :=
  Nonempty (IKdStarPlusTree assumptions S)

/-- Provability $\mathbf{iK_{d*}^+} \vdash S$ without assumptions. -/
def IKdStarPlusProves (S : SequentStar V) : Prop := IKdStarPlusProvesFrom ∅ S

theorem stlnhProvesFrom_def (assumptions : Set (Sequent V)) (S : Sequent V) :
    STLNHProvesFrom assumptions S = Nonempty (STLNHTree assumptions S) := by rfl
theorem stlnhProves_def (S : Sequent V) : STLNHProves S ↔ STLNHProvesFrom ∅ S := by exact Iff.rfl
theorem stlnProvesFrom_def (assumptions : Set (SequentStar V)) (S : SequentStar V) :
    STLNProvesFrom assumptions S = Nonempty (STLNTree assumptions S) := by rfl
theorem stlnProves_def (S : SequentStar V) : STLNProves S ↔ STLNProvesFrom ∅ S := by exact Iff.rfl
theorem ikdProvesFromAt_def (assumptions : Set (Sequent V)) (h : ℕ) (S : Sequent V) :
    IKdProvesFromAt assumptions h S = (∃ d : IKdTree assumptions S, d.height ≤ h) := by rfl
theorem ikdProvesFrom_def (assumptions : Set (Sequent V)) (S : Sequent V) :
    IKdProvesFrom assumptions S = Nonempty (IKdTree assumptions S) := by rfl
theorem ikdProvesAt_def (h : ℕ) (S : Sequent V) : IKdProvesAt h S ↔ IKdProvesFromAt ∅ h S := by
  exact Iff.rfl
theorem ikdProves_def (S : Sequent V) : IKdProves S ↔ IKdProvesFrom ∅ S := by exact Iff.rfl
theorem ikdStarProvesFromAt_def (assumptions : Set (SequentStar V)) (h : ℕ) (S : SequentStar V) :
    IKdStarProvesFromAt assumptions h S = (∃ d : IKdStarTree assumptions S, d.height ≤ h) := by rfl
theorem ikdStarProvesFrom_def (assumptions : Set (SequentStar V)) (S : SequentStar V) :
    IKdStarProvesFrom assumptions S = Nonempty (IKdStarTree assumptions S) := by rfl
theorem ikdStarProvesAt_def (h : ℕ) (S : SequentStar V) :
    IKdStarProvesAt h S ↔ IKdStarProvesFromAt ∅ h S := by exact Iff.rfl
theorem ikdStarProves_def (S : SequentStar V) : IKdStarProves S ↔ IKdStarProvesFrom ∅ S := by
  exact Iff.rfl
theorem ikdPlusProvesFrom_def (assumptions : Set (Sequent V)) (S : Sequent V) :
    IKdPlusProvesFrom assumptions S = Nonempty (IKdPlusTree assumptions S) := by rfl
theorem ikdPlusProves_def (S : Sequent V) : IKdPlusProves S ↔ IKdPlusProvesFrom ∅ S := by
  exact Iff.rfl
theorem ikdStarPlusProvesFrom_def (assumptions : Set (SequentStar V)) (S : SequentStar V) :
    IKdStarPlusProvesFrom assumptions S = Nonempty (IKdStarPlusTree assumptions S) := by rfl
theorem ikdStarPlusProves_def (S : SequentStar V) :
    IKdStarPlusProves S ↔ IKdStarPlusProvesFrom ∅ S := by exact Iff.rfl

theorem ikdProvesFrom_iff_exists_height {assumptions : Set (Sequent V)} {S : Sequent V} :
    IKdProvesFrom assumptions S ↔ ∃ h, IKdProvesFromAt assumptions h S :=
  ⟨fun ⟨d⟩ ↦ ⟨d.height, d, le_rfl⟩, fun ⟨_, d, _⟩ ↦ ⟨d⟩⟩

/-- Provability in $\mathbf{iK_d}$ holds iff it holds at some finite height $h \in \mathbb{N}$. -/
theorem ikdProves_iff_exists_height {S : Sequent V} : IKdProves S ↔ ∃ h, IKdProvesAt h S :=
  ikdProvesFrom_iff_exists_height

theorem ikdStarProvesFrom_iff_exists_height {assumptions : Set (SequentStar V)}
    {S : SequentStar V} :
    IKdStarProvesFrom assumptions S ↔ ∃ h, IKdStarProvesFromAt assumptions h S :=
  ⟨fun ⟨d⟩ ↦ ⟨d.height, d, le_rfl⟩, fun ⟨_, d, _⟩ ↦ ⟨d⟩⟩

/-- Provability in $\mathbf{iK_{d*}}$ holds iff it holds at some finite height $h \in \mathbb{N}$.
-/
theorem ikdStarProves_iff_exists_height {S : SequentStar V} :
    IKdStarProves S ↔ ∃ h, IKdStarProvesAt h S := ikdStarProvesFrom_iff_exists_height

theorem IKdProvesFromAt.mono {A₁ A₂ : Set (Sequent V)} {h₁ h₂ : ℕ} {S : Sequent V}
    (hd : IKdProvesFromAt A₁ h₁ S) (hA : A₁ ⊆ A₂) (hh : h₁ ≤ h₂) :
    IKdProvesFromAt A₂ h₂ S :=
  let ⟨d, hd⟩ := hd; ⟨d.monoAssumptions hA, (d.height_monoAssumptions hA).le.trans (hd.trans hh)⟩

theorem IKdProvesAt.mono {h₁ h₂ : ℕ} {S : Sequent V} (hd : IKdProvesAt h₁ S) (hh : h₁ ≤ h₂) :
    IKdProvesAt h₂ S := IKdProvesFromAt.mono hd Set.Subset.rfl hh
theorem IKdProvesAt.ikdProves {h : ℕ} {S : Sequent V} (hd : IKdProvesAt h S) : IKdProves S :=
  ikdProves_iff_exists_height.mpr ⟨h, hd⟩

theorem IKdStarProvesFromAt.mono {A₁ A₂ : Set (SequentStar V)} {h₁ h₂ : ℕ} {S : SequentStar V}
    (hd : IKdStarProvesFromAt A₁ h₁ S) (hA : A₁ ⊆ A₂) (hh : h₁ ≤ h₂) :
    IKdStarProvesFromAt A₂ h₂ S :=
  let ⟨d, hd⟩ := hd; ⟨d.monoAssumptions hA, (d.height_monoAssumptions hA).le.trans (hd.trans hh)⟩

theorem IKdStarProvesAt.mono {h₁ h₂ : ℕ} {S : SequentStar V} (hd : IKdStarProvesAt h₁ S)
    (hh : h₁ ≤ h₂) : IKdStarProvesAt h₂ S := IKdStarProvesFromAt.mono hd Set.Subset.rfl hh
theorem IKdStarProvesAt.ikdStarProves {h : ℕ} {S : SequentStar V} (hd : IKdStarProvesAt h S) :
    IKdStarProves S := ikdStarProves_iff_exists_height.mpr ⟨h, hd⟩

theorem STLNHProvesFrom.trans {A₁ A₂ : Set (Sequent V)} {S : Sequent V}
    (h₁ : STLNHProvesFrom A₁ S) (h₂ : ∀ S' ∈ A₁, STLNHProvesFrom A₂ S') :
    STLNHProvesFrom A₂ S := let ⟨d⟩ := h₁; ⟨d.graft fun S' hS' ↦ (h₂ S' hS').some⟩
theorem STLNHProvesFrom.mono {A₁ A₂ : Set (Sequent V)} {S : Sequent V}
    (h₁ : STLNHProvesFrom A₁ S) (hA : A₁ ⊆ A₂) : STLNHProvesFrom A₂ S :=
  h₁.trans fun _ hS ↦ ⟨.byAssumption (hA hS)⟩
theorem STLNProvesFrom.trans {A₁ A₂ : Set (SequentStar V)} {S : SequentStar V}
    (h₁ : STLNProvesFrom A₁ S) (h₂ : ∀ S' ∈ A₁, STLNProvesFrom A₂ S') : STLNProvesFrom A₂ S :=
  let ⟨d⟩ := h₁; ⟨d.graft fun S' hS' ↦ (h₂ S' hS').some⟩
theorem STLNProvesFrom.mono {A₁ A₂ : Set (SequentStar V)} {S : SequentStar V}
    (h₁ : STLNProvesFrom A₁ S) (hA : A₁ ⊆ A₂) : STLNProvesFrom A₂ S :=
  h₁.trans fun _ hS ↦ ⟨.byAssumption (hA hS)⟩
theorem IKdProvesFrom.trans {A₁ A₂ : Set (Sequent V)} {S : Sequent V}
    (h₁ : IKdProvesFrom A₁ S) (h₂ : ∀ S' ∈ A₁, IKdProvesFrom A₂ S') : IKdProvesFrom A₂ S :=
  let ⟨d⟩ := h₁; ⟨d.graft fun S' hS' ↦ (h₂ S' hS').some⟩
theorem IKdProvesFrom.mono {A₁ A₂ : Set (Sequent V)} {S : Sequent V}
    (h₁ : IKdProvesFrom A₁ S) (hA : A₁ ⊆ A₂) : IKdProvesFrom A₂ S :=
  h₁.trans fun _ hS ↦ ⟨.byAssumption (hA hS)⟩
theorem IKdStarProvesFrom.trans {A₁ A₂ : Set (SequentStar V)} {S : SequentStar V}
    (h₁ : IKdStarProvesFrom A₁ S) (h₂ : ∀ S' ∈ A₁, IKdStarProvesFrom A₂ S') :
    IKdStarProvesFrom A₂ S := let ⟨d⟩ := h₁; ⟨d.graft fun S' hS' ↦ (h₂ S' hS').some⟩
theorem IKdStarProvesFrom.mono {A₁ A₂ : Set (SequentStar V)} {S : SequentStar V}
    (h₁ : IKdStarProvesFrom A₁ S) (hA : A₁ ⊆ A₂) : IKdStarProvesFrom A₂ S :=
  h₁.trans fun _ hS ↦ ⟨.byAssumption (hA hS)⟩
theorem IKdPlusProvesFrom.trans {A₁ A₂ : Set (Sequent V)} {S : Sequent V}
    (h₁ : IKdPlusProvesFrom A₁ S) (h₂ : ∀ S' ∈ A₁, IKdPlusProvesFrom A₂ S') :
    IKdPlusProvesFrom A₂ S := let ⟨d⟩ := h₁; ⟨d.graft fun S' hS' ↦ (h₂ S' hS').some⟩
theorem IKdPlusProvesFrom.mono {A₁ A₂ : Set (Sequent V)} {S : Sequent V}
    (h₁ : IKdPlusProvesFrom A₁ S) (hA : A₁ ⊆ A₂) : IKdPlusProvesFrom A₂ S :=
  h₁.trans fun _ hS ↦ ⟨.byAssumption (hA hS)⟩
theorem IKdStarPlusProvesFrom.trans {A₁ A₂ : Set (SequentStar V)} {S : SequentStar V}
    (h₁ : IKdStarPlusProvesFrom A₁ S) (h₂ : ∀ S' ∈ A₁, IKdStarPlusProvesFrom A₂ S') :
    IKdStarPlusProvesFrom A₂ S := let ⟨d⟩ := h₁; ⟨d.graft fun S' hS' ↦ (h₂ S' hS').some⟩
theorem IKdStarPlusProvesFrom.mono {A₁ A₂ : Set (SequentStar V)} {S : SequentStar V}
    (h₁ : IKdStarPlusProvesFrom A₁ S) (hA : A₁ ⊆ A₂) : IKdStarPlusProvesFrom A₂ S :=
  h₁.trans fun _ hS ↦ ⟨.byAssumption (hA hS)⟩

theorem IKdProvesFrom.toPlus {assumptions : Set (Sequent V)} {S : Sequent V}
    (h : IKdProvesFrom assumptions S) : IKdPlusProvesFrom assumptions S := let ⟨d⟩ := h; ⟨d.toPlus⟩
theorem IKdProves.toPlus {S : Sequent V} (h : IKdProves S) : IKdPlusProves S :=
  IKdProvesFrom.toPlus h
theorem IKdStarProvesFrom.toPlus {assumptions : Set (SequentStar V)} {S : SequentStar V}
    (h : IKdStarProvesFrom assumptions S) : IKdStarPlusProvesFrom assumptions S :=
  let ⟨d⟩ := h; ⟨d.toPlus⟩
theorem IKdStarProves.toPlus {S : SequentStar V} (h : IKdStarProves S) : IKdStarPlusProves S :=
  IKdStarProvesFrom.toPlus h

/-- Height-preserving inclusion of $\mathbf{iK_{d*}}$-provability into $\mathbf{iK_d}$. -/
theorem IKdStarProvesAt.toIKd {h : ℕ} {S : SequentStar V} (hd : IKdStarProvesAt h S) :
    IKdProvesAt h S.toSequent := by
  rcases hd with ⟨d, hd⟩
  have hSub : SequentStar.toSequent '' (∅ : Set (SequentStar V)) ⊆ ∅ := by simp
  exact ⟨d.toIKdTree.monoAssumptions hSub, by simpa using hd⟩

/-- Inclusion of $\mathbf{iK_{d*}}$-provability into $\mathbf{iK_d}$. -/
theorem IKdStarProves.toIKd {S : SequentStar V} (hd : IKdStarProves S) :
    IKdProves S.toSequent := by
  rcases ikdStarProves_iff_exists_height.mp hd with ⟨h, hd⟩; exact hd.toIKd.ikdProves

/-- Basic intuitionistic dynamic topological logic $\mathsf{iK_d}$ (logic of $\mathbf{STL(N, H)}$).
-/
def ikdLogic (V : Type u) : Set (Formula V) := logicOf STLNHProves
@[simp] theorem mem_ikdLogic_iff {A : Formula V} :
    A ∈ ikdLogic V ↔ STLNHProves ⟨0, some A⟩ := by exact Iff.rfl

/-- The Heyting-implication-free logic $\mathsf{iK_{d*}}$ (logic of $\mathbf{STL(N)}$). -/
def ikdStarLogic (V : Type u) : Set (FormulaStar V) := {A | STLNProves ⟨0, some A⟩}
@[simp] theorem mem_ikdStarLogic_iff {A : FormulaStar V} :
    A ∈ ikdStarLogic V ↔ STLNProves ⟨0, some A⟩ := by exact Iff.rfl

/-! #### Derived $\mathbf{STL(N, H)}$-Style Logical Rules in $\mathbf{iK_d}$ (Remark 1) -/

/-- Derivation of $(L\wedge_1)$ in $\mathbf{iK_d}$ via $(LW)$ and $(L\wedge^0)$. -/
def IKdTree.andL1Derived {assumptions : Set (Sequent V)} {Γ Δ} (A B : Formula V)
    (d : IKdTree assumptions ⟨Γ + {A}, Δ⟩) : IKdTree assumptions ⟨Γ + {.and A B}, Δ⟩ :=
  IKdTree.andL 0 A B (d.weakL {B})

/-- Derivation of $(L\wedge_2)$ in $\mathbf{iK_d}$ via $(LW)$ and $(L\wedge^0)$. -/
def IKdTree.andL2Derived {assumptions : Set (Sequent V)} {Γ Δ} (A B : Formula V)
    (d : IKdTree assumptions ⟨Γ + {B}, Δ⟩) : IKdTree assumptions ⟨Γ + {.and A B}, Δ⟩ :=
  IKdTree.andL 0 A B ((d.weakL {A}).castSeq
    (by rw [Sequent.mk.injEq, Multiset.add_assoc, Multiset.add_comm {B} {A},
      ← Multiset.add_assoc]; exact ⟨rfl, rfl⟩))

/-- Derivation of $(L\to)$ of $\mathbf{STL(N, H)}$ in $\mathbf{iK_d}$ via $(LW)$ and $(L\to^0)$. -/
def IKdTree.impLDerived {assumptions : Set (Sequent V)} {Γ Δ} {A B : Formula V}
    (d₁ : IKdTree assumptions ⟨Γ, some A⟩) (d₂ : IKdTree assumptions ⟨Γ + {B}, Δ⟩) :
    IKdTree assumptions ⟨Γ + {.nabla (.imp A B)}, Δ⟩ :=
  IKdTree.impL 0 A B (d₁.weakL {.nabla (.imp A B)})
    ((d₂.weakL {.nabla (.imp A B)}).castSeq
      (by rw [Sequent.mk.injEq, Multiset.add_assoc, Multiset.add_comm {B} _,
        ← Multiset.add_assoc]; exact ⟨rfl, rfl⟩))

/-- Derivation of $(L\supset)$ of $\mathbf{STL(N, H)}$ in $\mathbf{iK_d}$ via $(LW)$ and
$(L\supset^0)$. -/
def IKdTree.himpLDerived {assumptions : Set (Sequent V)} {Γ Δ} {A B : Formula V}
    (d₁ : IKdTree assumptions ⟨Γ, some A⟩) (d₂ : IKdTree assumptions ⟨Γ + {B}, Δ⟩) :
    IKdTree assumptions ⟨Γ + {.himp A B}, Δ⟩ :=
  IKdTree.himpL 0 A B (d₁.weakL {.himp A B}) d₂

end Provability

/-! ### Modal Language $\mathcal{L}_\Box$ and Simulation with $\mathbf{STL(N, H)}$ -/

/-- Formulas of the modal language
$\mathcal{L}_\Box = (\mathcal{L} \setminus \{\to\}) \cup \{\Box\}$. -/
inductive FormulaBox (V : Type u) : Type u
  | atom (p : V) | top | bot
  | and (A B : FormulaBox V) | or (A B : FormulaBox V)
  | himp (A B : FormulaBox V) | box (A : FormulaBox V) | nabla (A : FormulaBox V)
  deriving DecidableEq

/-- Single-conclusion sequents over the modal language $\mathcal{L}_\Box$. -/
@[ext] structure SequentBox (V : Type u) : Type u where
  /-- Antecedent multiset $\Gamma$ of $\mathcal{L}_\Box$-formulas. -/
  antecedent : Multiset (FormulaBox V)
  /-- Succedent $\Delta$ containing at most one $\mathcal{L}_\Box$-formula. -/
  succedent : Option (FormulaBox V)
  deriving DecidableEq

/-- Multiset $\nabla \Gamma := \{\nabla A \mid A \in \Gamma\}$ of $\mathcal{L}_\Box$-formulas. -/
@[expose] def nablaBoxMultiset {V : Type u} (Γ : Multiset (FormulaBox V)) :
    Multiset (FormulaBox V) :=
  Γ.map FormulaBox.nabla

/-- Proof trees of the modal sequent calculus $\mathbf{STL(N, H)}_\Box$ over $\mathcal{L}_\Box$. -/
inductive STLNHBoxTree {V : Type u} (assumptions : Set (SequentBox V)) : SequentBox V → Type u
  | byAssumption {S : SequentBox V} (hS : S ∈ assumptions) : STLNHBoxTree assumptions S
  | idAx (A : FormulaBox V) : STLNHBoxTree assumptions ⟨{A}, some A⟩
  | botL : STLNHBoxTree assumptions ⟨{.bot}, none⟩
  | topR : STLNHBoxTree assumptions ⟨0, some .top⟩
  | weakL {Γ Δ} (A : FormulaBox V) :
      STLNHBoxTree assumptions ⟨Γ, Δ⟩ → STLNHBoxTree assumptions ⟨Γ + {A}, Δ⟩
  | weakR {Γ} (A : FormulaBox V) :
      STLNHBoxTree assumptions ⟨Γ, none⟩ → STLNHBoxTree assumptions ⟨Γ, some A⟩
  | contractL {Γ Δ} (A : FormulaBox V) :
      STLNHBoxTree assumptions ⟨Γ + {A} + {A}, Δ⟩ → STLNHBoxTree assumptions ⟨Γ + {A}, Δ⟩
  | cut {Γ Θ Δ} {A : FormulaBox V} :
      STLNHBoxTree assumptions ⟨Γ, some A⟩ → STLNHBoxTree assumptions ⟨Θ + {A}, Δ⟩ →
      STLNHBoxTree assumptions ⟨Θ + Γ, Δ⟩
  | andL1 {Γ Δ} (A B : FormulaBox V) :
      STLNHBoxTree assumptions ⟨Γ + {A}, Δ⟩ → STLNHBoxTree assumptions ⟨Γ + {.and A B}, Δ⟩
  | andL2 {Γ Δ} (A B : FormulaBox V) :
      STLNHBoxTree assumptions ⟨Γ + {B}, Δ⟩ → STLNHBoxTree assumptions ⟨Γ + {.and A B}, Δ⟩
  | andR {Γ A B} : STLNHBoxTree assumptions ⟨Γ, some A⟩ → STLNHBoxTree assumptions ⟨Γ, some B⟩ →
      STLNHBoxTree assumptions ⟨Γ, some (.and A B)⟩
  | orL {Γ Δ A B} : STLNHBoxTree assumptions ⟨Γ + {A}, Δ⟩ →
      STLNHBoxTree assumptions ⟨Γ + {B}, Δ⟩ → STLNHBoxTree assumptions ⟨Γ + {.or A B}, Δ⟩
  | orR1 {Γ} (A B : FormulaBox V) :
      STLNHBoxTree assumptions ⟨Γ, some A⟩ → STLNHBoxTree assumptions ⟨Γ, some (.or A B)⟩
  | orR2 {Γ} (A B : FormulaBox V) :
      STLNHBoxTree assumptions ⟨Γ, some B⟩ → STLNHBoxTree assumptions ⟨Γ, some (.or A B)⟩
  | ruleN {Γ Δ} : STLNHBoxTree assumptions ⟨Γ, Δ⟩ →
      STLNHBoxTree assumptions ⟨nablaBoxMultiset Γ, Δ.map FormulaBox.nabla⟩
  | boxL {Γ Δ} (A : FormulaBox V) :
      STLNHBoxTree assumptions ⟨Γ + {A}, Δ⟩ →
      STLNHBoxTree assumptions ⟨Γ + {.nabla (.box A)}, Δ⟩
  | boxR {Γ A} : STLNHBoxTree assumptions ⟨nablaBoxMultiset Γ, some A⟩ →
      STLNHBoxTree assumptions ⟨Γ, some (.box A)⟩
  | himpL {Γ Δ A B} : STLNHBoxTree assumptions ⟨Γ, some A⟩ →
      STLNHBoxTree assumptions ⟨Γ + {B}, Δ⟩ → STLNHBoxTree assumptions ⟨Γ + {.himp A B}, Δ⟩
  | himpR {Γ A B} : STLNHBoxTree assumptions ⟨Γ + {A}, some B⟩ →
      STLNHBoxTree assumptions ⟨Γ, some (.himp A B)⟩

/-- Derivability $\mathcal{S} \vdash_{\mathbf{STL(N, H)}_\Box} S$ from assumption sequents. -/
def STLNHBoxProvesFrom {V : Type u} (assumptions : Set (SequentBox V)) (S : SequentBox V) : Prop :=
  Nonempty (STLNHBoxTree assumptions S)

/-- Provability $\mathbf{STL(N, H)}_\Box \vdash S$ without assumptions. -/
def STLNHBoxProves {V : Type u} (S : SequentBox V) : Prop := STLNHBoxProvesFrom ∅ S

/-- Translation $\mathcal{L} \to \mathcal{L}_\Box$ mapping $A \to B \mapsto \Box (A \supset B)$. -/
@[expose] def Formula.toFormulaBox {V : Type u} : Formula V → FormulaBox V
  | .atom p => .atom p | .top => .top | .bot => .bot
  | .and A B => .and A.toFormulaBox B.toFormulaBox | .or A B => .or A.toFormulaBox B.toFormulaBox
  | .himp A B => .himp A.toFormulaBox B.toFormulaBox
  | .imp A B => .box (.himp A.toFormulaBox B.toFormulaBox) | .nabla A => .nabla A.toFormulaBox

/-- Translation $\mathcal{L}_\Box \to \mathcal{L}$ mapping $\Box A \mapsto \top \to A$. -/
@[expose] def FormulaBox.toFormula {V : Type u} : FormulaBox V → Formula V
  | .atom p => .atom p | .top => .top | .bot => .bot
  | .and A B => .and A.toFormula B.toFormula | .or A B => .or A.toFormula B.toFormula
  | .himp A B => .himp A.toFormula B.toFormula | .box A => A.toFormula.box
  | .nabla A => .nabla A.toFormula

/-- Componentwise translation of an $\mathcal{L}$-sequent into $\mathcal{L}_\Box$. -/
@[expose] def Sequent.toSequentBox {V : Type u} (S : Sequent V) : SequentBox V :=
  ⟨S.antecedent.map Formula.toFormulaBox, S.succedent.map Formula.toFormulaBox⟩

/-- Componentwise translation of an $\mathcal{L}_\Box$-sequent into $\mathcal{L}$. -/
@[expose] def SequentBox.toSequent {V : Type u} (S : SequentBox V) : Sequent V :=
  ⟨S.antecedent.map FormulaBox.toFormula, S.succedent.map FormulaBox.toFormula⟩

section BoxSimulation
variable {V : Type u}

private def STLNHBoxTree.castSeq {assumptions : Set (SequentBox V)} {S₁ S₂ : SequentBox V}
    (h : S₁ = S₂) (d : STLNHBoxTree assumptions S₁) : STLNHBoxTree assumptions S₂ := h ▸ d

private theorem map_toFormulaBox_nablaMultiset_one (Γ : Multiset (Formula V)) :
    (nablaMultiset 1 Γ).map Formula.toFormulaBox = nablaBoxMultiset (Γ.map Formula.toFormulaBox) :=
  by simp [nablaMultiset_one, nablaBoxMultiset, Multiset.map_map, Function.comp_def,
    Formula.toFormulaBox]

private theorem map_toFormula_nablaBoxMultiset (Γ : Multiset (FormulaBox V)) :
    (nablaBoxMultiset Γ).map FormulaBox.toFormula = nablaMultiset 1 (Γ.map FormulaBox.toFormula) :=
  by simp [nablaMultiset_one, nablaBoxMultiset, Multiset.map_map, Function.comp_def,
    FormulaBox.toFormula]

private def stlnhWeakLList {assumptions : Set (Sequent V)} {Γ : Multiset (Formula V)}
    {Δ : Option (Formula V)} :
    (L : List (Formula V)) → STLNHTree assumptions ⟨Γ, Δ⟩ →
    STLNHTree assumptions ⟨Γ + Multiset.ofList L, Δ⟩
  | [], d => d.castSeq (by simp)
  | A :: L, d =>
      (STLNHTree.weakL A (stlnhWeakLList L d)).castSeq
        (by rw [Sequent.mk.injEq, Multiset.add_assoc, Multiset.add_comm (Multiset.ofList L) {A},
          Multiset.singleton_add]; exact ⟨rfl, rfl⟩)

private noncomputable def stlnhWeakLMultiset {assumptions : Set (Sequent V)}
    {Γ : Multiset (Formula V)} {Δ : Option (Formula V)} (Θ : Multiset (Formula V))
    (d : STLNHTree assumptions ⟨Γ, Δ⟩) : STLNHTree assumptions ⟨Γ + Θ, Δ⟩ :=
  (stlnhWeakLList (multisetToList Θ) d).castSeq (by simp)

/-- Tree-level forward simulation of $\mathbf{STL(N, H)}$ inside $\mathbf{STL(N, H)}_\Box$. -/
def STLNHTree.toBoxTree {assumptions : Set (Sequent V)} :
    {S : Sequent V} → STLNHTree assumptions S →
    STLNHBoxTree (Sequent.toSequentBox '' assumptions) S.toSequentBox
  | _, .byAssumption hS => .byAssumption ⟨_, hS, rfl⟩
  | _, .idAx A => .idAx A.toFormulaBox | _, .botL => .botL | _, .topR => .topR
  | _, .weakL A d =>
      STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox])
        (STLNHBoxTree.weakL A.toFormulaBox d.toBoxTree)
  | _, .weakR A d => .weakR A.toFormulaBox d.toBoxTree
  | _, @contractL _ _ Γ Δ A d =>
      STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox])
        (STLNHBoxTree.contractL (Γ := Γ.map Formula.toFormulaBox)
          (Δ := Δ.map Formula.toFormulaBox) A.toFormulaBox
          (STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox]) d.toBoxTree))
  | _, @cut _ _ _ Θ Δ _ d₁ d₂ =>
      STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox])
        (STLNHBoxTree.cut (Θ := Θ.map Formula.toFormulaBox) (Δ := Δ.map Formula.toFormulaBox)
          d₁.toBoxTree (STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox]) d₂.toBoxTree))
  | _, @andL1 _ _ Γ Δ A B d =>
      STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox, Formula.toFormulaBox])
        (STLNHBoxTree.andL1 (Γ := Γ.map Formula.toFormulaBox) (Δ := Δ.map Formula.toFormulaBox)
          A.toFormulaBox B.toFormulaBox
          (STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox]) d.toBoxTree))
  | _, @andL2 _ _ Γ Δ A B d =>
      STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox, Formula.toFormulaBox])
        (STLNHBoxTree.andL2 (Γ := Γ.map Formula.toFormulaBox) (Δ := Δ.map Formula.toFormulaBox)
          A.toFormulaBox B.toFormulaBox
          (STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox]) d.toBoxTree))
  | _, .andR d₁ d₂ => .andR d₁.toBoxTree d₂.toBoxTree
  | _, @orL _ _ Γ Δ A B d₁ d₂ =>
      STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox, Formula.toFormulaBox])
        (STLNHBoxTree.orL (Γ := Γ.map Formula.toFormulaBox) (Δ := Δ.map Formula.toFormulaBox)
          (A := A.toFormulaBox) (B := B.toFormulaBox)
          (STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox]) d₁.toBoxTree)
          (STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox]) d₂.toBoxTree))
  | _, .orR1 A B d => .orR1 A.toFormulaBox B.toFormulaBox d.toBoxTree
  | _, .orR2 A B d => .orR2 A.toFormulaBox B.toFormulaBox d.toBoxTree
  | _, @ruleN _ _ _ Δ d =>
      STLNHBoxTree.castSeq
        (by cases Δ <;> simp [Sequent.toSequentBox, map_toFormulaBox_nablaMultiset_one,
          Formula.toFormulaBox])
        (STLNHBoxTree.ruleN d.toBoxTree)
  | _, @impL _ _ Γ Δ A B d₁ d₂ =>
      STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox, Formula.toFormulaBox])
        (STLNHBoxTree.boxL (Γ := Γ.map Formula.toFormulaBox) (Δ := Δ.map Formula.toFormulaBox)
          (.himp A.toFormulaBox B.toFormulaBox)
          (STLNHBoxTree.himpL (Γ := Γ.map Formula.toFormulaBox) (Δ := Δ.map Formula.toFormulaBox)
            (A := A.toFormulaBox) (B := B.toFormulaBox) d₁.toBoxTree
            (STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox]) d₂.toBoxTree)))
  | _, @impR _ _ Γ _ _ d =>
      STLNHBoxTree.boxR (STLNHBoxTree.himpR (Γ := nablaBoxMultiset (Γ.map Formula.toFormulaBox))
        (STLNHBoxTree.castSeq
          (by simp [Sequent.toSequentBox, map_toFormulaBox_nablaMultiset_one]) d.toBoxTree))
  | _, @himpL _ _ Γ Δ A B d₁ d₂ =>
      STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox, Formula.toFormulaBox])
        (STLNHBoxTree.himpL (Γ := Γ.map Formula.toFormulaBox) (Δ := Δ.map Formula.toFormulaBox)
          (A := A.toFormulaBox) (B := B.toFormulaBox) d₁.toBoxTree
          (STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox]) d₂.toBoxTree))
  | _, @himpR _ _ Γ _ _ d =>
      STLNHBoxTree.himpR (Γ := Γ.map Formula.toFormulaBox)
        (STLNHBoxTree.castSeq (by simp [Sequent.toSequentBox]) d.toBoxTree)

/-- Forward simulation of $\mathbf{STL(N, H)}$-derivations inside $\mathbf{STL(N, H)}_\Box$. -/
theorem STLNHProvesFrom.toSequentBox {assumptions : Set (Sequent V)} {S : Sequent V}
    (h : STLNHProvesFrom assumptions S) :
    STLNHBoxProvesFrom (Sequent.toSequentBox '' assumptions) S.toSequentBox :=
  let ⟨d⟩ := h; ⟨d.toBoxTree⟩

/-- Every sequent provable in $\mathbf{STL(N, H)}$ is provable in $\mathbf{STL(N, H)}_\Box$ under
$A \to B \mapsto \Box (A \supset B)$. -/
theorem STLNHProves.toSequentBox {S : Sequent V} (h : STLNHProves S) :
    STLNHBoxProves S.toSequentBox :=
  let ⟨d⟩ := h; ⟨Set.image_empty Sequent.toSequentBox ▸ d.toBoxTree⟩

/-- Tree-level reverse simulation of $\mathbf{STL(N, H)}_\Box$ inside $\mathbf{STL(N, H)}$. -/
noncomputable def STLNHBoxTree.toTree {assumptions : Set (SequentBox V)} :
    {S : SequentBox V} → STLNHBoxTree assumptions S →
    STLNHTree (SequentBox.toSequent '' assumptions) S.toSequent
  | _, .byAssumption hS => .byAssumption ⟨_, hS, rfl⟩
  | _, .idAx A => .idAx A.toFormula | _, .botL => .botL | _, .topR => .topR
  | _, .weakL A d =>
      (STLNHTree.weakL A.toFormula d.toTree).castSeq (by simp [SequentBox.toSequent])
  | _, .weakR A d => .weakR A.toFormula d.toTree
  | _, @contractL _ _ Γ Δ A d =>
      (STLNHTree.contractL (Γ := Γ.map FormulaBox.toFormula) (Δ := Δ.map FormulaBox.toFormula)
        A.toFormula (d.toTree.castSeq (by simp [SequentBox.toSequent]))).castSeq
        (by simp [SequentBox.toSequent])
  | _, @cut _ _ _ Θ Δ _ d₁ d₂ =>
      (STLNHTree.cut (Θ := Θ.map FormulaBox.toFormula) (Δ := Δ.map FormulaBox.toFormula)
        d₁.toTree (d₂.toTree.castSeq (by simp [SequentBox.toSequent]))).castSeq
        (by simp [SequentBox.toSequent])
  | _, @andL1 _ _ Γ Δ A B d =>
      (STLNHTree.andL1 (Γ := Γ.map FormulaBox.toFormula) (Δ := Δ.map FormulaBox.toFormula)
        A.toFormula B.toFormula (d.toTree.castSeq (by simp [SequentBox.toSequent]))).castSeq
        (by simp [SequentBox.toSequent, FormulaBox.toFormula])
  | _, @andL2 _ _ Γ Δ A B d =>
      (STLNHTree.andL2 (Γ := Γ.map FormulaBox.toFormula) (Δ := Δ.map FormulaBox.toFormula)
        A.toFormula B.toFormula (d.toTree.castSeq (by simp [SequentBox.toSequent]))).castSeq
        (by simp [SequentBox.toSequent, FormulaBox.toFormula])
  | _, .andR d₁ d₂ => .andR d₁.toTree d₂.toTree
  | _, @orL _ _ Γ Δ A B d₁ d₂ =>
      (STLNHTree.orL (Γ := Γ.map FormulaBox.toFormula) (Δ := Δ.map FormulaBox.toFormula)
        (A := A.toFormula) (B := B.toFormula)
        (d₁.toTree.castSeq (by simp [SequentBox.toSequent]))
        (d₂.toTree.castSeq (by simp [SequentBox.toSequent]))).castSeq
        (by simp [SequentBox.toSequent, FormulaBox.toFormula])
  | _, .orR1 A B d => .orR1 A.toFormula B.toFormula d.toTree
  | _, .orR2 A B d => .orR2 A.toFormula B.toFormula d.toTree
  | _, @ruleN _ _ _ Δ d =>
      (STLNHTree.ruleN d.toTree).castSeq (by
        cases Δ <;> simp [SequentBox.toSequent, map_toFormula_nablaBoxMultiset,
          FormulaBox.toFormula])
  | _, @boxL _ _ Γ Δ A d =>
      (STLNHTree.impL (Γ := Γ.map FormulaBox.toFormula) (Δ := Δ.map FormulaBox.toFormula)
        (A := .top) (B := A.toFormula)
        ((stlnhWeakLMultiset (Γ.map FormulaBox.toFormula) STLNHTree.topR).castSeq (by simp))
        (d.toTree.castSeq (by simp [SequentBox.toSequent]))).castSeq
        (by simp [SequentBox.toSequent, FormulaBox.toFormula, Formula.box])
  | _, @boxR _ _ _ _ d =>
      STLNHTree.impR (STLNHTree.weakL .top
        (d.toTree.castSeq (by simp [SequentBox.toSequent, map_toFormula_nablaBoxMultiset])))
  | _, @himpL _ _ Γ Δ A B d₁ d₂ =>
      (STLNHTree.himpL (Γ := Γ.map FormulaBox.toFormula) (Δ := Δ.map FormulaBox.toFormula)
        (A := A.toFormula) (B := B.toFormula) d₁.toTree
        (d₂.toTree.castSeq (by simp [SequentBox.toSequent]))).castSeq
        (by simp [SequentBox.toSequent, FormulaBox.toFormula])
  | _, @himpR _ _ Γ _ _ d =>
      STLNHTree.himpR (Γ := Γ.map FormulaBox.toFormula)
        (d.toTree.castSeq (by simp [SequentBox.toSequent]))

/-- Reverse simulation of $\mathbf{STL(N, H)}_\Box$-derivations inside $\mathbf{STL(N, H)}$. -/
theorem STLNHBoxProvesFrom.toSequent {assumptions : Set (SequentBox V)} {S : SequentBox V}
    (h : STLNHBoxProvesFrom assumptions S) :
    STLNHProvesFrom (SequentBox.toSequent '' assumptions) S.toSequent :=
  let ⟨d⟩ := h; ⟨d.toTree⟩

/-- Every sequent provable in $\mathbf{STL(N, H)}_\Box$ is provable in $\mathbf{STL(N, H)}$ under
$\Box A \mapsto \top \to A$. -/
theorem STLNHBoxProves.toSequent {S : SequentBox V} (h : STLNHBoxProves S) :
    STLNHProves S.toSequent :=
  let ⟨d⟩ := h; ⟨Set.image_empty SequentBox.toSequent ▸ d.toTree⟩

end BoxSimulation

end Papers.arxiv_2502_09456

end
