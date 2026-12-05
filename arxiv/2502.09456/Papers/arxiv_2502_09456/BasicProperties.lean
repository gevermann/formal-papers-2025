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

public import Papers.arxiv_2502_09456.Semantics

/-!
# Structural Properties, $\nabla$-Analyticity, and Conservativity for $\mathbf{iK_d}$

This module formalizes the first half of Section 3.1 (along with the motivating cut-free
unprovability claim of Section 3) of Amirhossein Akbar Tabatabai, Majid Alizadeh, and Alireza
Mahmoudian, *"A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic Topological Logic"*,
arXiv:2502.09456v1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_09456.ikdProves_id`, `ikdProves_modusPonens_nabla`,
  `ikdProvesFrom_nabla_box_left`, `ikdProvesFrom_box`, `ikdProvesFrom_impR_box` (and their
  $\mathbf{iK_{d*}}$ counterparts): Lemma 1 (`\label{lem:id-adm}`, parts `(i)`–`(v)`).
- `Papers.arxiv_2502_09456.ikdProves_multisetConj_right`, `ikdProves_bigConj_right`,
  `ikdProves_bigConj_left`: cut-free finite-conjunction provability rules.
- `Papers.arxiv_2502_09456.not_stlnhCutFree_nabla_or_distrib`,
  `Papers.arxiv_2502_09456.not_isAnalytic_impR_example`, and
  `Papers.arxiv_2502_09456.IKdTree.memFormula_isNablaSubformula`: non-existence of a cut-free
  $\mathbf{STL(N, H)}$-proof of $\nabla(p \vee q) \Rightarrow \nabla p \vee \nabla q$, failure of
  strict subformula analyticity for $(R\to)$, and $\nabla$-analyticity of $\mathbf{iK_d}$.
- `Papers.arxiv_2502_09456.ikdStarProvesAt_iff_ikdProvesAt` and
  `Papers.arxiv_2502_09456.ikdStarProves_iff_ikdProves`: Lemma 2,
  height-preserving conservativity of $\mathbf{iK_d}$ over $\mathbf{iK_{d*}}$.
- `Papers.arxiv_2502_09456.ikdProves_empty_imp_iff` and
  `Papers.arxiv_2502_09456.not_ikdProves_imp_finset_none` (and $\mathbf{iK_{d*}}$ counterparts):
  Lemma 3.

## Source correspondence

- `main.tex`, Section 3 (line 320):
  `STLNHTree.IsCutFree`, `not_stlnhCutFree_nabla_or_distrib`.
- `main.tex`, Section 3.1, Lemma 1 (`\label{lem:id-adm}`, lines
  440–525): `ikdProves_id`, `ikdProves_modusPonens_nabla`, `ikdProvesFrom_nabla_box_left`,
  `ikdProvesFrom_box`, `ikdProvesFrom_impR_box`, and `*Star*` variants.
- `main.tex`, Section 3.1 (lines 527–538), Lemma 2: `not_isAnalytic_impR_example`,
  `IKdTree.memFormula_isNablaSubformula`, `ikdStarProvesAt_iff_ikdProvesAt`,
  `ikdStarProves_iff_ikdProves`.
- `main.tex`, Section 3.1, Lemma 3 (`\label{lem:arrow-bot}`, lines
  543–557): `ikdProves_empty_imp_iff`, `not_ikdProves_imp_finset_none`, and `*Star*` variants.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09456

universe u w

section IteratedRuleN
variable {V : Type u}

/-- Iterated application $N^{(*)}$ of rule $(N)$ on an $\mathbf{iK_d}$-proof tree. -/
def IKdTree.ruleNIter {assumptions : Set (Sequent V)} :
    (n : ℕ) → {S : Sequent V} → IKdTree assumptions S → IKdTree assumptions (S.nablaIter n)
  | 0, _, d => d.castSeq (by simp)
  | n + 1, S, d =>
      (IKdTree.ruleN (d.ruleNIter n)).castSeq
        (by
          have h := (Sequent.nablaIter_add 1 n S).symm
          rw [Nat.add_comm 1 n] at h
          exact h)

/-- Iterated rule $(N)$ preserves provability in $\mathbf{iK_d}$. -/
theorem IKdProves.nablaIter {S : Sequent V} (n : ℕ) (h : IKdProves S) :
    IKdProves (S.nablaIter n) := by
  rw [ikdProves_def, ikdProvesFrom_def] at h ⊢
  rcases h with ⟨d⟩
  exact ⟨d.ruleNIter n⟩

/-- Iterated application $N^{(*)}$ of rule $(N)$ on an $\mathbf{STL(N, H)}$-proof tree. -/
def STLNHTree.ruleNIter {assumptions : Set (Sequent V)} :
    (n : ℕ) → {S : Sequent V} → STLNHTree assumptions S → STLNHTree assumptions (S.nablaIter n)
  | 0, _, d => d.castSeq (by simp)
  | n + 1, S, d =>
      (STLNHTree.ruleN (d.ruleNIter n)).castSeq
        (by
          have h := (Sequent.nablaIter_add 1 n S).symm
          rw [Nat.add_comm 1 n] at h
          exact h)

/-- Iterated application $N^{(*)}$ of rule $(N)$ on an $\mathbf{STL(N)}$-proof tree. -/
def STLNTree.ruleNIter {assumptions : Set (SequentStar V)} :
    (n : ℕ) → {S : SequentStar V} → STLNTree assumptions S →
      STLNTree assumptions (S.nablaIter n)
  | 0, _, d => d.castSeq (by simp)
  | n + 1, ⟨Γ, Δ⟩, d =>
      (STLNTree.ruleN (d.ruleNIter n)).castSeq
        (by
          rw [Nat.add_comm n 1]
          cases Δ <;>
            simp [SequentStar.nablaIter, FormulaStar.nablaIter_add, FormulaStar.nablaIter_one])

end IteratedRuleN

/-! ### Lemma 1 (`lem:id-adm`) and Finite-Conjunction Helpers -/

section IdAdm
variable {V : Type u}

/-- Tree-level derivation of $A \Rightarrow A$ in $\mathbf{iK_d}$ from atomic identity. -/
def IKdTree.idTree {assumptions : Set (Sequent V)} :
    (A : Formula V) → IKdTree assumptions ⟨{A}, some A⟩
  | .atom p => .idAtom p
  | .top => (IKdTree.weakL {.top} IKdTree.topR).castSeq (by simp)
  | .bot => IKdTree.weakR .bot IKdTree.botL
  | .and B C =>
      IKdTree.andR
        ((IKdTree.andL1Derived (Γ := 0) (Δ := some B) B C
          ((IKdTree.idTree B).castSeq (by simp))).castSeq (by simp))
        ((IKdTree.andL2Derived (Γ := 0) (Δ := some C) B C
          ((IKdTree.idTree C).castSeq (by simp))).castSeq (by simp))
  | .or B C =>
      (IKdTree.orL (Γ := 0) (Δ := some (.or B C)) 0 B C
        (IKdTree.orR1 B C ((IKdTree.idTree B).castSeq (by simp)))
        (IKdTree.orR2 B C ((IKdTree.idTree C).castSeq (by simp)))).castSeq (by simp)
  | .himp B C =>
      IKdTree.himpR
        ((IKdTree.himpLDerived (Δ := some C) (IKdTree.idTree B)
          ((IKdTree.weakL {B} (IKdTree.idTree C)).castSeq
            (by rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl))).castSeq
          (by rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl))
  | .imp B C =>
      IKdTree.impR
        ((IKdTree.impL (Γ := {B}) (Δ := some C) 0 B C
          (IKdTree.weakL {.nabla (.imp B C)} (IKdTree.idTree B))
          ((IKdTree.weakL ({B} + {.nabla (.imp B C)}) (IKdTree.idTree C)).castSeq
            (by rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩
                dsimp only [Formula.nablaIter]; ac_rfl))).castSeq
          (by rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩
              dsimp only [nablaMultiset, Formula.nablaIter]; simp only [Multiset.map_singleton]
              ac_rfl))
  | .nabla B => (IKdTree.ruleN (IKdTree.idTree B)).castSeq (by simp [Formula.nablaIter_one])

/-- Tree-level derivation of $A \Rightarrow A$ in $\mathbf{iK_{d*}}$ from atomic identity. -/
def IKdStarTree.idTree {assumptions : Set (SequentStar V)} :
    (A : FormulaStar V) → IKdStarTree assumptions ⟨{A}, some A⟩
  | .atom p => .idAtom p
  | .top => (IKdStarTree.weakL {.top} IKdStarTree.topR).castSeq (by simp)
  | .bot => IKdStarTree.weakR .bot IKdStarTree.botL
  | .and B C =>
      IKdStarTree.andR
        ((IKdStarTree.andL (Γ := 0) (Δ := some B) 0 B C
          ((IKdStarTree.weakL {C} (IKdStarTree.idTree B)).castSeq (by simp))).castSeq (by simp))
        ((IKdStarTree.andL (Γ := 0) (Δ := some C) 0 B C
          ((IKdStarTree.weakL {B} (IKdStarTree.idTree C)).castSeq
            (by rw [SequentStar.mk.injEq]; refine ⟨?_, rfl⟩
                dsimp only [FormulaStar.nablaIter]; simp only [zero_add]; ac_rfl))).castSeq
          (by simp))
  | .or B C =>
      (IKdStarTree.orL (Γ := 0) (Δ := some (.or B C)) 0 B C
        (IKdStarTree.orR1 B C ((IKdStarTree.idTree B).castSeq (by simp)))
        (IKdStarTree.orR2 B C ((IKdStarTree.idTree C).castSeq (by simp)))).castSeq (by simp)
  | .imp B C =>
      IKdStarTree.impR
        ((IKdStarTree.impL (Γ := {B}) (Δ := some C) 0 B C
          (IKdStarTree.weakL {.nabla (.imp B C)} (IKdStarTree.idTree B))
          ((IKdStarTree.weakL ({B} + {.nabla (.imp B C)}) (IKdStarTree.idTree C)).castSeq
            (by rw [SequentStar.mk.injEq]; refine ⟨?_, rfl⟩
                dsimp only [FormulaStar.nablaIter]; ac_rfl))).castSeq
          (by rw [SequentStar.mk.injEq]; refine ⟨?_, rfl⟩
              dsimp only [nablaStarMultiset, FormulaStar.nablaIter]
              simp only [Multiset.map_singleton]; ac_rfl))
  | .nabla B =>
      (IKdStarTree.ruleN (IKdStarTree.idTree B)).castSeq (by simp [FormulaStar.nablaIter_one])

/-- Generalized identity in $\mathbf{iK_d}$: $\mathbf{iK_d} \vdash A \Rightarrow A$ for every
$A \in \mathcal{L}$. -/
theorem ikdProves_id (A : Formula V) : IKdProves ⟨{A}, some A⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def]
  exact ⟨IKdTree.idTree A⟩

/-- Generalized identity in $\mathbf{iK_{d*}}$: $\mathbf{iK_{d*}} \vdash A \Rightarrow A$ for every
$A \in \mathcal{L}_*$. -/
theorem ikdStarProves_id (A : FormulaStar V) : IKdStarProves ⟨{A}, some A⟩ := by
  rw [ikdStarProves_def, ikdStarProvesFrom_def]
  exact ⟨IKdStarTree.idTree A⟩

/-- Dynamic modus ponens under $\nabla$ in $\mathbf{iK_d}$:
$\mathbf{iK_d} \vdash A, \nabla(A \to B) \Rightarrow B$. -/
theorem ikdProves_modusPonens_nabla (A B : Formula V) :
    IKdProves ⟨{A} + {.nabla (.imp A B)}, some B⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def]
  exact ⟨IKdTree.impL (Γ := {A}) (Δ := some B) 0 A B
    (IKdTree.weakL {.nabla (.imp A B)} (IKdTree.idTree A))
    ((IKdTree.weakL ({A} + {.nabla (.imp A B)}) (IKdTree.idTree B)).castSeq
      (by rw [Sequent.mk.injEq, Formula.nablaIter_zero]; refine ⟨?_, rfl⟩; ac_rfl))⟩

/-- Dynamic modus ponens under $\nabla$ in $\mathbf{iK_{d*}}$:
$\mathbf{iK_{d*}} \vdash A, \nabla(A \to B) \Rightarrow B$. -/
theorem ikdStarProves_modusPonens_nabla (A B : FormulaStar V) :
    IKdStarProves ⟨{A} + {.nabla (.imp A B)}, some B⟩ := by
  rw [ikdStarProves_def, ikdStarProvesFrom_def]
  exact ⟨IKdStarTree.impL (Γ := {A}) (Δ := some B) 0 A B
    (IKdStarTree.weakL {.nabla (.imp A B)} (IKdStarTree.idTree A))
    ((IKdStarTree.weakL ({A} + {.nabla (.imp A B)}) (IKdStarTree.idTree B)).castSeq
      (by rw [SequentStar.mk.injEq, FormulaStar.nablaIter_zero]; refine ⟨?_, rfl⟩; ac_rfl))⟩

/-- Tree-level left-$\nabla\Box$ introduction step in $\mathbf{iK_d}$. -/
def IKdTree.nablaBoxLeft {assumptions : Set (Sequent V)} {Γ : Multiset (Formula V)}
    {Δ : Option (Formula V)} {A : Formula V} (d : IKdTree assumptions ⟨Γ + {A}, Δ⟩) :
    IKdTree assumptions ⟨Γ + {.nabla A.box}, Δ⟩ :=
  IKdTree.impL (Γ := Γ) (Δ := Δ) 0 .top A
    ((IKdTree.weakL (Γ + {.nabla A.box}) IKdTree.topR).castSeq
      (by rw [Sequent.mk.injEq]; exact ⟨by simp [Formula.box_def, Formula.nablaIter_one], rfl⟩))
    ((d.weakL {.nabla A.box}).castSeq
      (by rw [Sequent.mk.injEq, Formula.box_def, Formula.nablaIter_zero, Formula.nablaIter_one]
          refine ⟨?_, rfl⟩; ac_rfl))

/-- Tree-level left-$\nabla\Box$ introduction step in $\mathbf{iK_{d*}}$. -/
def IKdStarTree.nablaBoxLeft {assumptions : Set (SequentStar V)} {Γ : Multiset (FormulaStar V)}
    {Δ : Option (FormulaStar V)} {A : FormulaStar V}
    (d : IKdStarTree assumptions ⟨Γ + {A}, Δ⟩) :
    IKdStarTree assumptions ⟨Γ + {.nabla A.box}, Δ⟩ :=
  IKdStarTree.impL (Γ := Γ) (Δ := Δ) 0 .top A
    ((IKdStarTree.weakL (Γ + {.nabla A.box}) IKdStarTree.topR).castSeq
      (by rw [SequentStar.mk.injEq]
          exact ⟨by simp [FormulaStar.box_def, FormulaStar.nablaIter_one], rfl⟩))
    ((d.weakL {.nabla A.box}).castSeq
      (by rw [SequentStar.mk.injEq, FormulaStar.box_def, FormulaStar.nablaIter_zero,
            FormulaStar.nablaIter_one]
          refine ⟨?_, rfl⟩; ac_rfl))

/-- Left-$\nabla\Box$ derivability in $\mathbf{iK_d}$:
$\{\Gamma, A \Rightarrow \Delta\} \vdash_{\mathbf{iK_d}} \Gamma, \nabla \Box A \Rightarrow \Delta$.
-/
theorem ikdProvesFrom_nabla_box_left (Γ : Multiset (Formula V)) (Δ : Option (Formula V))
    (A : Formula V) :
    IKdProvesFrom {⟨Γ + {A}, Δ⟩} ⟨Γ + {.nabla A.box}, Δ⟩ := by
  rw [ikdProvesFrom_def]
  exact ⟨IKdTree.nablaBoxLeft (.byAssumption (Set.mem_singleton _))⟩

/-- Admissible left-$\nabla\Box$ rule in $\mathbf{iK_d}$. -/
theorem ikdProves_nabla_box_left {Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    {A : Formula V} (h : IKdProves ⟨Γ + {A}, Δ⟩) : IKdProves ⟨Γ + {.nabla A.box}, Δ⟩ := by
  rw [ikdProves_def] at h ⊢
  exact (ikdProvesFrom_nabla_box_left Γ Δ A).trans (by simpa using h)

/-- Left-$\nabla\Box$ derivability in $\mathbf{iK_{d*}}$:
$\{\Gamma, A \Rightarrow \Delta\} \vdash_{\mathbf{iK_{d*}}} \Gamma, \nabla \Box A \Rightarrow
\Delta$. -/
theorem ikdStarProvesFrom_nabla_box_left (Γ : Multiset (FormulaStar V))
    (Δ : Option (FormulaStar V)) (A : FormulaStar V) :
    IKdStarProvesFrom {⟨Γ + {A}, Δ⟩} ⟨Γ + {.nabla A.box}, Δ⟩ := by
  rw [ikdStarProvesFrom_def]
  exact ⟨IKdStarTree.nablaBoxLeft (.byAssumption (Set.mem_singleton _))⟩

private def ikdTreeNablaBoxList {assumptions : Set (Sequent V)} {Δ : Option (Formula V)} :
    (L : List (Formula V)) → {Θ : Multiset (Formula V)} →
    IKdTree assumptions ⟨Θ + Multiset.ofList L, Δ⟩ →
    IKdTree assumptions ⟨Θ + nablaMultiset 1 (boxMultiset (Multiset.ofList L)), Δ⟩
  | [], _, d => d
  | A :: L, Θ, d =>
      have d₁ : IKdTree assumptions ⟨(Θ + Multiset.ofList L) + {A}, Δ⟩ :=
        d.castSeq (by
          rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩
          change Θ + (A ::ₘ Multiset.ofList L) = (Θ + Multiset.ofList L) + {A}
          rw [← Multiset.singleton_add]; ac_rfl)
      have d₂ : IKdTree assumptions ⟨(Θ + {.nabla A.box}) + Multiset.ofList L, Δ⟩ :=
        d₁.nablaBoxLeft.castSeq (by rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl)
      (ikdTreeNablaBoxList L d₂).castSeq (by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩
        change (Θ + {.nabla A.box}) + nablaMultiset 1 (boxMultiset (Multiset.ofList L)) =
          Θ + (.nabla A.box ::ₘ nablaMultiset 1 (boxMultiset (Multiset.ofList L)))
        rw [← Multiset.singleton_add]; ac_rfl)

private noncomputable def ikdTreeNablaBoxMultiset {assumptions : Set (Sequent V)}
    {Θ Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (d : IKdTree assumptions ⟨Θ + Γ, Δ⟩) :
    IKdTree assumptions ⟨Θ + nablaMultiset 1 (boxMultiset Γ), Δ⟩ :=
  (ikdTreeNablaBoxList (multisetToList Γ) (Θ := Θ) (Δ := Δ) (d.castSeq (by simp))).castSeq
    (by simp)

private def ikdStarTreeNablaBoxList {assumptions : Set (SequentStar V)}
    {Δ : Option (FormulaStar V)} :
    (L : List (FormulaStar V)) → {Θ : Multiset (FormulaStar V)} →
    IKdStarTree assumptions ⟨Θ + Multiset.ofList L, Δ⟩ →
    IKdStarTree assumptions ⟨Θ + nablaStarMultiset 1 (boxStarMultiset (Multiset.ofList L)), Δ⟩
  | [], _, d => d
  | A :: L, Θ, d =>
      have d₁ : IKdStarTree assumptions ⟨(Θ + Multiset.ofList L) + {A}, Δ⟩ :=
        d.castSeq (by
          rw [SequentStar.mk.injEq]; refine ⟨?_, rfl⟩
          change Θ + (A ::ₘ Multiset.ofList L) = (Θ + Multiset.ofList L) + {A}
          rw [← Multiset.singleton_add]; ac_rfl)
      have d₂ : IKdStarTree assumptions ⟨(Θ + {.nabla A.box}) + Multiset.ofList L, Δ⟩ :=
        d₁.nablaBoxLeft.castSeq (by rw [SequentStar.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl)
      (ikdStarTreeNablaBoxList L d₂).castSeq (by
        rw [SequentStar.mk.injEq]; refine ⟨?_, rfl⟩
        change (Θ + {.nabla A.box}) + nablaStarMultiset 1 (boxStarMultiset (Multiset.ofList L)) =
          Θ + (.nabla A.box ::ₘ nablaStarMultiset 1 (boxStarMultiset (Multiset.ofList L)))
        rw [← Multiset.singleton_add]; ac_rfl)

private noncomputable def ikdStarTreeNablaBoxMultiset {assumptions : Set (SequentStar V)}
    {Θ Γ : Multiset (FormulaStar V)} {Δ : Option (FormulaStar V)}
    (d : IKdStarTree assumptions ⟨Θ + Γ, Δ⟩) :
    IKdStarTree assumptions ⟨Θ + nablaStarMultiset 1 (boxStarMultiset Γ), Δ⟩ :=
  (ikdStarTreeNablaBoxList (multisetToList Γ) (Θ := Θ) (Δ := Δ) (d.castSeq (by simp))).castSeq
    (by simp)

/-- Monotonicity of $\Box$ in $\mathbf{iK_d}$:
$\{\Gamma \Rightarrow A\} \vdash_{\mathbf{iK_d}} \Box \Gamma \Rightarrow \Box A$. -/
theorem ikdProvesFrom_box (Γ : Multiset (Formula V)) (A : Formula V) :
    IKdProvesFrom {⟨Γ, some A⟩} ⟨boxMultiset Γ, some A.box⟩ := by
  rw [ikdProvesFrom_def]
  have d₀ : IKdTree {⟨Γ, some A⟩} ⟨0 + Γ, some A⟩ :=
    (IKdTree.byAssumption (Set.mem_singleton _)).castSeq (by simp)
  have d₁ : IKdTree {⟨Γ, some A⟩} ⟨nablaMultiset 1 (boxMultiset Γ) + {.top}, some A⟩ :=
    (IKdTree.weakL {.top} (ikdTreeNablaBoxMultiset d₀)).castSeq (by simp)
  exact ⟨IKdTree.impR d₁⟩

/-- Admissible $\Box$-monotonicity rule in $\mathbf{iK_d}$. -/
theorem ikdProves_box {Γ : Multiset (Formula V)} {A : Formula V} (h : IKdProves ⟨Γ, some A⟩) :
    IKdProves ⟨boxMultiset Γ, some A.box⟩ := by
  rw [ikdProves_def] at h ⊢
  exact (ikdProvesFrom_box Γ A).trans (by simpa using h)

/-- Monotonicity of $\Box$ in $\mathbf{iK_{d*}}$:
$\{\Gamma \Rightarrow A\} \vdash_{\mathbf{iK_{d*}}} \Box \Gamma \Rightarrow \Box A$. -/
theorem ikdStarProvesFrom_box (Γ : Multiset (FormulaStar V)) (A : FormulaStar V) :
    IKdStarProvesFrom {⟨Γ, some A⟩} ⟨boxStarMultiset Γ, some A.box⟩ := by
  rw [ikdStarProvesFrom_def]
  have d₀ : IKdStarTree {⟨Γ, some A⟩} ⟨0 + Γ, some A⟩ :=
    (IKdStarTree.byAssumption (Set.mem_singleton _)).castSeq (by simp)
  have d₁ : IKdStarTree {⟨Γ, some A⟩}
      ⟨nablaStarMultiset 1 (boxStarMultiset Γ) + {.top}, some A⟩ :=
    (IKdStarTree.weakL {.top} (ikdStarTreeNablaBoxMultiset d₀)).castSeq (by simp)
  exact ⟨IKdStarTree.impR d₁⟩

/-- Admissible $\Box$-monotonicity rule in $\mathbf{iK_{d*}}$. -/
theorem ikdStarProves_box {Γ : Multiset (FormulaStar V)} {A : FormulaStar V}
    (h : IKdStarProves ⟨Γ, some A⟩) : IKdStarProves ⟨boxStarMultiset Γ, some A.box⟩ := by
  rw [ikdStarProves_def] at h ⊢
  exact (ikdStarProvesFrom_box Γ A).trans (by simpa using h)

/-- Right dynamic implication with boxed side context in $\mathbf{iK_d}$:
$\{\nabla \Gamma, \Xi, A \Rightarrow B\} \vdash_{\mathbf{iK_d}} \Gamma, \Box \Xi \Rightarrow
A \to B$. -/
theorem ikdProvesFrom_impR_box (Γ Ξ : Multiset (Formula V)) (A B : Formula V) :
    IKdProvesFrom {⟨nablaMultiset 1 Γ + Ξ + {A}, some B⟩} ⟨Γ + boxMultiset Ξ, some (.imp A B)⟩ := by
  rw [ikdProvesFrom_def]
  have d₀ : IKdTree {⟨nablaMultiset 1 Γ + Ξ + {A}, some B⟩}
      ⟨(nablaMultiset 1 Γ + {A}) + Ξ, some B⟩ :=
    (IKdTree.byAssumption (Set.mem_singleton _)).castSeq
      (by rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl)
  have d₁ : IKdTree {⟨nablaMultiset 1 Γ + Ξ + {A}, some B⟩}
      ⟨nablaMultiset 1 (Γ + boxMultiset Ξ) + {A}, some B⟩ :=
    (ikdTreeNablaBoxMultiset d₀).castSeq
      (by rw [Sequent.mk.injEq, nablaMultiset_add_multiset]; refine ⟨?_, rfl⟩; ac_rfl)
  exact ⟨IKdTree.impR d₁⟩

/-- Admissible right dynamic implication rule with boxed side context in $\mathbf{iK_d}$. -/
theorem ikdProves_impR_box {Γ Ξ : Multiset (Formula V)} {A B : Formula V}
    (h : IKdProves ⟨nablaMultiset 1 Γ + Ξ + {A}, some B⟩) :
    IKdProves ⟨Γ + boxMultiset Ξ, some (.imp A B)⟩ := by
  rw [ikdProves_def] at h ⊢
  exact (ikdProvesFrom_impR_box Γ Ξ A B).trans (by simpa using h)

/-- Right dynamic implication with boxed side context in $\mathbf{iK_{d*}}$:
$\{\nabla \Gamma, \Xi, A \Rightarrow B\} \vdash_{\mathbf{iK_{d*}}} \Gamma, \Box \Xi
\Rightarrow A \to B$. -/
theorem ikdStarProvesFrom_impR_box (Γ Ξ : Multiset (FormulaStar V)) (A B : FormulaStar V) :
    IKdStarProvesFrom {⟨nablaStarMultiset 1 Γ + Ξ + {A}, some B⟩}
      ⟨Γ + boxStarMultiset Ξ, some (.imp A B)⟩ := by
  rw [ikdStarProvesFrom_def]
  have d₀ : IKdStarTree {⟨nablaStarMultiset 1 Γ + Ξ + {A}, some B⟩}
      ⟨(nablaStarMultiset 1 Γ + {A}) + Ξ, some B⟩ :=
    (IKdStarTree.byAssumption (Set.mem_singleton _)).castSeq
      (by rw [SequentStar.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl)
  have d₁ : IKdStarTree {⟨nablaStarMultiset 1 Γ + Ξ + {A}, some B⟩}
      ⟨nablaStarMultiset 1 (Γ + boxStarMultiset Ξ) + {A}, some B⟩ :=
    (ikdStarTreeNablaBoxMultiset d₀).castSeq
      (by rw [SequentStar.mk.injEq, nablaStarMultiset_add_multiset]; refine ⟨?_, rfl⟩; ac_rfl)
  exact ⟨IKdStarTree.impR d₁⟩

/-- Admissible right dynamic implication rule with boxed side context in $\mathbf{iK_{d*}}$. -/
theorem ikdStarProves_impR_box {Γ Ξ : Multiset (FormulaStar V)} {A B : FormulaStar V}
    (h : IKdStarProves ⟨nablaStarMultiset 1 Γ + Ξ + {A}, some B⟩) :
    IKdStarProves ⟨Γ + boxStarMultiset Ξ, some (.imp A B)⟩ := by
  rw [ikdStarProves_def] at h ⊢
  exact (ikdStarProvesFrom_impR_box Γ Ξ A B).trans (by simpa using h)

/-- Right-introduction for `Formula.conjList` in $\mathbf{iK_d}$. -/
theorem ikdProves_conjList_right {Γ : Multiset (Formula V)} (L : List (Formula V))
    (h : ∀ A ∈ L, IKdProves ⟨Γ, some A⟩) :
    IKdProves ⟨Γ, some (Formula.conjList L)⟩ := by
  match L with
  | [] =>
    rw [ikdProves_def, ikdProvesFrom_def]
    exact ⟨(IKdTree.weakL Γ IKdTree.topR).castSeq (by simp)⟩
  | [A] => exact h A (List.mem_singleton_self A)
  | A :: B :: rest =>
    have hA := h A List.mem_cons_self
    have hRest := ikdProves_conjList_right (B :: rest)
      (fun C hC ↦ h C (List.mem_cons_of_mem A hC))
    rw [ikdProves_def, ikdProvesFrom_def] at hA hRest ⊢
    rcases hA with ⟨dA⟩
    rcases hRest with ⟨dRest⟩
    exact ⟨IKdTree.andR dA dRest⟩

/-- Cut-free provability of $\Gamma \Rightarrow \bigwedge \Gamma$ in $\mathbf{iK_d}$. -/
theorem ikdProves_multisetConj_right (Γ : Multiset (Formula V)) :
    IKdProves ⟨Γ, some (Formula.multisetConj Γ)⟩ := by
  classical
  rw [Formula.multisetConj_def]
  refine ikdProves_conjList_right (multisetToList Γ) fun A hA ↦ ?_
  have hmem : A ∈ Γ := mem_multisetToList.mp hA
  have hΓ : Γ = {A} + Γ.erase A :=
    (Multiset.cons_erase hmem).symm.trans (by rw [Multiset.singleton_add])
  rw [ikdProves_def, ikdProvesFrom_def]
  exact ⟨(IKdTree.weakL (Γ.erase A) (IKdTree.idTree A)).castSeq
    (by rw [Sequent.mk.injEq, ← hΓ]; exact ⟨rfl, rfl⟩)⟩

/-- Right-introduction for `Formula.bigConj` in $\mathbf{iK_d}$. -/
theorem ikdProves_bigConj_right {ι : Type w} {Γ : Multiset (Formula V)} (I : Finset ι)
    (f : ι → Formula V) (h : ∀ i ∈ I, IKdProves ⟨Γ, some (f i)⟩) :
    IKdProves ⟨Γ, some (Formula.bigConj I f)⟩ := by
  rw [Formula.bigConj_def]
  refine ikdProves_conjList_right ((finsetToList I).map f) fun A hA ↦ ?_
  rcases List.mem_map.mp hA with ⟨i, hi, rfl⟩
  exact h i (mem_finsetToList.mp hi)

/-- Left-introduction for `Formula.conjList` in $\mathbf{iK_d}$. -/
theorem ikdProves_conjList_left {Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (L : List (Formula V)) (h : IKdProves ⟨Γ + Multiset.ofList L, Δ⟩) :
    IKdProves ⟨Γ + {Formula.conjList L}, Δ⟩ := by
  match L with
  | [] =>
    rw [ikdProves_def, ikdProvesFrom_def] at h ⊢
    rcases h with ⟨d⟩
    exact ⟨IKdTree.weakL {.top} (d.castSeq (by simp))⟩
  | [A] => simpa using h
  | A :: B :: rest =>
    have h' : IKdProves ⟨(Γ + {A}) + Multiset.ofList (B :: rest), Δ⟩ := by
      have hEq : Γ + Multiset.ofList (A :: B :: rest) =
          (Γ + {A}) + Multiset.ofList (B :: rest) := by
        change Γ + (A ::ₘ Multiset.ofList (B :: rest)) = (Γ + {A}) + Multiset.ofList (B :: rest)
        rw [← Multiset.singleton_add, add_assoc]
      exact hEq ▸ h
    have hIH := ikdProves_conjList_left (Γ := Γ + {A}) (B :: rest) h'
    rw [ikdProves_def, ikdProvesFrom_def] at hIH ⊢
    rcases hIH with ⟨d⟩
    exact ⟨IKdTree.andL 0 A (Formula.conjList (B :: rest)) d⟩

/-- Left-introduction for `Formula.bigConj` in $\mathbf{iK_d}$. -/
theorem ikdProves_bigConj_left {ι : Type w} {Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (I : Finset ι) (f : ι → Formula V) (h : IKdProves ⟨Γ + I.val.map f, Δ⟩) :
    IKdProves ⟨Γ + {Formula.bigConj I f}, Δ⟩ := by
  rw [Formula.bigConj_def]
  refine ikdProves_conjList_left ((finsetToList I).map f) ?_
  have hmap : Multiset.ofList ((finsetToList I).map f) = I.val.map f := by
    rw [← Multiset.map_coe, ofList_finsetToList]
  rwa [hmap]

end IdAdm

/-! ### $\nabla$-Analyticity and Cut-Free Unprovability in $\mathbf{STL(N, H)}$ -/

section Analyticity
variable {V : Type u}

/-- Syntactic predicate expressing that an $\mathbf{STL(N, H)}$-proof tree uses no `cut` steps. -/
@[expose] def STLNHTree.IsCutFree {assumptions : Set (Sequent V)} :
    {S : Sequent V} → STLNHTree assumptions S → Prop
  | _, .byAssumption _ | _, .idAx _ | _, .botL | _, .topR => True
  | _, .cut _ _ => False
  | _, .weakL _ d | _, .weakR _ d | _, .contractL _ d | _, .andL1 _ _ d | _, .andL2 _ _ d
  | _, .orR1 _ _ d | _, .orR2 _ _ d | _, .ruleN d | _, .impR d | _, .himpR d => d.IsCutFree
  | _, .andR d₁ d₂ | _, .orL d₁ d₂ | _, .impL d₁ d₂ | _, .himpL d₁ d₂ =>
      d₁.IsCutFree ∧ d₂.IsCutFree

/-- For distinct atoms $p \neq q$, the valid sequent
$\nabla(p \vee q) \Rightarrow \nabla p \vee \nabla q$ admits no cut-free proof in
$\mathbf{STL(N, H)}$. -/
theorem not_stlnhCutFree_nabla_or_distrib {p q : V} (hpq : p ≠ q)
    (d : STLNHTree ∅
      ⟨{.nabla (.or (.atom p) (.atom q))},
        some (.or (.nabla (.atom p)) (.nabla (.atom q)))⟩) :
    ¬ d.IsCutFree := by
  classical
  have hInv : ∀ {S : Sequent V} (d₀ : STLNHTree ∅ S), d₀.IsCutFree →
      (∀ X ∈ S.antecedent, X = .nabla (.or (.atom p) (.atom q))) →
      (S.succedent = none ∨ S.succedent = some (.nabla (.atom p)) ∨
        S.succedent = some (.nabla (.atom q)) ∨
        S.succedent = some (.or (.nabla (.atom p)) (.nabla (.atom q)))) → False := by
    intro S d₀ hcf hAnt hSuc
    induction d₀ with
    | byAssumption hS => exact hS
    | idAx A =>
      have hA := hAnt A (Multiset.mem_singleton_self A)
      subst hA
      rcases hSuc with h | h | h | h <;> simp at h
    | botL =>
      have h := hAnt .bot (Multiset.mem_singleton_self _)
      simp at h
    | topR =>
      rcases hSuc with h | h | h | h <;> simp at h
    | weakL A _ ih =>
      exact ih hcf (fun X hX ↦ hAnt X (Multiset.mem_add.mpr (Or.inl hX))) hSuc
    | weakR _ _ ih =>
      exact ih hcf hAnt (Or.inl rfl)
    | contractL A _ ih =>
      have hA : A = .nabla (.or (.atom p) (.atom q)) :=
        hAnt A (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self A)))
      refine ih hcf (fun X hX ↦ ?_) hSuc
      rcases Multiset.mem_add.mp hX with hX₁ | hX₂
      · exact hAnt X hX₁
      · exact (Multiset.mem_singleton.mp hX₂).trans hA
    | cut _ _ => exact hcf
    | andL1 A B _ =>
      have h := hAnt (.and A B) (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
      simp at h
    | andL2 A B _ =>
      have h := hAnt (.and A B) (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
      simp at h
    | andR _ _ => rcases hSuc with h | h | h | h <;> simp at h
    | @orL _ _ A B _ _ =>
      have h := hAnt (.or A B) (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
      simp at h
    | orR1 A B _ ih =>
      rcases hSuc with h | h | h | h
      · simp at h
      · simp at h
      · simp at h
      · simp only [Option.some.injEq, Formula.or.injEq] at h
        exact ih hcf hAnt (Or.inr (Or.inl (congrArg some h.1)))
    | orR2 A B _ ih =>
      rcases hSuc with h | h | h | h
      · simp at h
      · simp at h
      · simp at h
      · simp only [Option.some.injEq, Formula.or.injEq] at h
        exact ih hcf hAnt (Or.inr (Or.inr (Or.inl (congrArg some h.2))))
    | @impL _ _ A B _ _ =>
      have h := hAnt (.nabla (.imp A B))
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
      simp at h
    | impR _ => rcases hSuc with h | h | h | h <;> simp at h
    | @himpL _ _ A B _ _ =>
      have h := hAnt (.himp A B) (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
      simp at h
    | himpR _ => rcases hSuc with h | h | h | h <;> simp at h
    | @ruleN Γ' Δ' d' _ =>
      have hprov : STLNHProves ⟨Γ', Δ'⟩ := by
        rw [stlnhProves_def, stlnhProvesFrom_def]
        exact ⟨d'⟩
      have hvalid := hprov.sound (NablaAlgebra.isNormal_ofHeytingAlgebra Bool)
      rw [Sequent.validIn_def] at hvalid
      have hΓ' : ∀ Y ∈ Γ', Y = .or (.atom p) (.atom q) := by
        intro Y hY
        have hmem : Formula.nabla Y ∈ nablaMultiset 1 Γ' :=
          mem_nablaMultiset.mpr ⟨Y, hY, rfl⟩
        exact Formula.nabla.inj (hAnt (.nabla Y) hmem)
      have evalTop : ∀ v : V → Bool, v p = true ∨ v q = true →
          (Γ'.map (Formula.eval (NablaAlgebra.ofHeytingAlgebra Bool) v)).inf = true := by
        intro v hv
        refine top_le_iff.mp (Multiset.le_inf.mpr fun b hb ↦ ?_)
        rcases Multiset.mem_map.mp hb with ⟨Y, hY, rfl⟩
        rw [hΓ' Y hY]
        rcases hv with hp | hq
        · simp [hp]
        · simp [hq]
      cases Δ' with
      | none =>
        let v : V → Bool := fun x ↦ if x = p then true else false
        have hv := hvalid v
        have htop := evalTop v (Or.inl (by simp [v]))
        simp only [htop, succedentEval_none] at hv
        exact Bool.noConfusion (le_bot_iff.mp hv)
      | some Z =>
        rcases hSuc with h | h | h | h
        · simp at h
        · simp only [Option.map_some, Option.some.injEq, Formula.nabla.injEq] at h
          subst h
          let v : V → Bool := fun x ↦ if x = q then true else false
          have hv := hvalid v
          have htop := evalTop v (Or.inr (by simp [v]))
          have hvp : v p = false := by simp [v, hpq]
          simp only [htop, succedentEval_some, Formula.eval_atom, hvp] at hv
          exact Bool.noConfusion (le_bot_iff.mp hv)
        · simp only [Option.map_some, Option.some.injEq, Formula.nabla.injEq] at h
          subst h
          let v : V → Bool := fun x ↦ if x = p then true else false
          have hv := hvalid v
          have htop := evalTop v (Or.inl (by simp [v]))
          have hvq : v q = false := by simp [v, hpq.symm]
          simp only [htop, succedentEval_some, Formula.eval_atom, hvq] at hv
          exact Bool.noConfusion (le_bot_iff.mp hv)
        · simp at h
  intro hcf
  exact hInv d hcf (by simp) (Or.inr (Or.inr (Or.inr rfl)))

/-- The rule instance $(R\to)$ deriving $p \Rightarrow \top \to \top$ from
$\nabla p, \top \Rightarrow \top$ is $\nabla$-analytic, yet not strictly analytic. -/
theorem not_isAnalytic_impR_example (p : V) :
    SequentRule.IsNablaAnalytic
      { premises := {⟨{.nabla (.atom p)} + {.top}, some .top⟩}
        conclusion := ⟨{.atom p}, some (.imp .top .top)⟩ } ∧
    ¬ SequentRule.IsAnalytic
      { premises := {⟨{.nabla (.atom p)} + {.top}, some .top⟩}
        conclusion := ⟨{.atom p}, some (.imp .top .top)⟩ } := by
  rw [SequentRule.isNablaAnalytic_def, SequentRule.isAnalytic_def]
  refine ⟨?_, ?_⟩
  · intro Sᵢ hSᵢ A hA
    rw [Set.mem_singleton_iff] at hSᵢ
    subst hSᵢ
    rcases hA with hAnt | hSuc
    · simp only [Multiset.mem_add, Multiset.mem_singleton] at hAnt
      rcases hAnt with rfl | rfl
      · exact ⟨.atom p, Or.inl (Multiset.mem_singleton_self _),
          (Formula.IsSubformula.refl _).isNablaSubformula.nabla⟩
      · exact ⟨.imp .top .top, Or.inr rfl,
          Formula.isNablaSubformula_iff.mpr ⟨.top, Or.inr (Or.inl rfl), 0, rfl⟩⟩
    · simp only [Option.mem_def, Option.some.injEq] at hSuc
      subst hSuc
      exact ⟨.imp .top .top, Or.inr rfl,
        Formula.isNablaSubformula_iff.mpr ⟨.top, Or.inr (Or.inl rfl), 0, rfl⟩⟩
  · intro hAn
    rcases hAn ⟨{.nabla (.atom p)} + {.top}, some .top⟩ (Set.mem_singleton _) (.nabla (.atom p))
      (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _)))) with ⟨B, hB, hSub⟩
    rcases hB with hB₁ | hB₂
    · rw [Multiset.mem_singleton] at hB₁
      subst hB₁
      simp at hSub
    · simp only [Option.mem_def, Option.some.injEq] at hB₂
      subst hB₂
      simp at hSub

/-- Predicate asserting that `S'` appears as a sequent node inside the proof tree `d`. -/
inductive IKdTree.HasSequent {assumptions : Set (Sequent V)} :
    {S : Sequent V} → IKdTree assumptions S → Sequent V → Prop
  | here {S} (d : IKdTree assumptions S) : d.HasSequent S
  | weakL {Γ Δ Θ} {d : IKdTree assumptions ⟨Γ, Δ⟩} {S'} :
      d.HasSequent S' → (IKdTree.weakL Θ d).HasSequent S'
  | weakR {Γ A} {d : IKdTree assumptions ⟨Γ, none⟩} {S'} :
      d.HasSequent S' → (IKdTree.weakR A d).HasSequent S'
  | andL {Γ Δ n A B} {d : IKdTree assumptions ⟨Γ + {A.nablaIter n} + {B.nablaIter n}, Δ⟩} {S'} :
      d.HasSequent S' → (IKdTree.andL n A B d).HasSequent S'
  | andR1 {Γ A B} {d₁ : IKdTree assumptions ⟨Γ, some A⟩} {d₂ : IKdTree assumptions ⟨Γ, some B⟩}
      {S'} : d₁.HasSequent S' → (IKdTree.andR d₁ d₂).HasSequent S'
  | andR2 {Γ A B} {d₁ : IKdTree assumptions ⟨Γ, some A⟩} {d₂ : IKdTree assumptions ⟨Γ, some B⟩}
      {S'} : d₂.HasSequent S' → (IKdTree.andR d₁ d₂).HasSequent S'
  | orL1 {Γ Δ n A B} {d₁ : IKdTree assumptions ⟨Γ + {A.nablaIter n}, Δ⟩}
      {d₂ : IKdTree assumptions ⟨Γ + {B.nablaIter n}, Δ⟩} {S'} :
      d₁.HasSequent S' → (IKdTree.orL n A B d₁ d₂).HasSequent S'
  | orL2 {Γ Δ n A B} {d₁ : IKdTree assumptions ⟨Γ + {A.nablaIter n}, Δ⟩}
      {d₂ : IKdTree assumptions ⟨Γ + {B.nablaIter n}, Δ⟩} {S'} :
      d₂.HasSequent S' → (IKdTree.orL n A B d₁ d₂).HasSequent S'
  | orR1 {Γ A B} {d : IKdTree assumptions ⟨Γ, some A⟩} {S'} :
      d.HasSequent S' → (IKdTree.orR1 A B d).HasSequent S'
  | orR2 {Γ A B} {d : IKdTree assumptions ⟨Γ, some B⟩} {S'} :
      d.HasSequent S' → (IKdTree.orR2 A B d).HasSequent S'
  | impL1 {Γ Δ n A B}
      {d₁ : IKdTree assumptions ⟨Γ + {(Formula.imp A B).nablaIter (n + 1)}, some (A.nablaIter n)⟩}
      {d₂ : IKdTree assumptions ⟨Γ + {(Formula.imp A B).nablaIter (n + 1)} + {B.nablaIter n}, Δ⟩}
      {S'} : d₁.HasSequent S' → (IKdTree.impL n A B d₁ d₂).HasSequent S'
  | impL2 {Γ Δ n A B}
      {d₁ : IKdTree assumptions ⟨Γ + {(Formula.imp A B).nablaIter (n + 1)}, some (A.nablaIter n)⟩}
      {d₂ : IKdTree assumptions ⟨Γ + {(Formula.imp A B).nablaIter (n + 1)} + {B.nablaIter n}, Δ⟩}
      {S'} : d₂.HasSequent S' → (IKdTree.impL n A B d₁ d₂).HasSequent S'
  | impR {Γ A B} {d : IKdTree assumptions ⟨nablaMultiset 1 Γ + {A}, some B⟩} {S'} :
      d.HasSequent S' → (IKdTree.impR d).HasSequent S'
  | himpL1 {Γ Δ n A B}
      {d₁ : IKdTree assumptions ⟨Γ + {(Formula.himp A B).nablaIter n}, some (A.nablaIter n)⟩}
      {d₂ : IKdTree assumptions ⟨Γ + {B.nablaIter n}, Δ⟩} {S'} :
      d₁.HasSequent S' → (IKdTree.himpL n A B d₁ d₂).HasSequent S'
  | himpL2 {Γ Δ n A B}
      {d₁ : IKdTree assumptions ⟨Γ + {(Formula.himp A B).nablaIter n}, some (A.nablaIter n)⟩}
      {d₂ : IKdTree assumptions ⟨Γ + {B.nablaIter n}, Δ⟩} {S'} :
      d₂.HasSequent S' → (IKdTree.himpL n A B d₁ d₂).HasSequent S'
  | himpR {Γ A B} {d : IKdTree assumptions ⟨Γ + {A}, some B⟩} {S'} :
      d.HasSequent S' → (IKdTree.himpR d).HasSequent S'
  | ruleN {Γ Δ} {d : IKdTree assumptions ⟨Γ, Δ⟩} {S'} :
      d.HasSequent S' → (IKdTree.ruleN d).HasSequent S'

/-- $\nabla$-Analyticity of $\mathbf{iK_d}$: every formula occurring in any sequent of an
$\mathbf{iK_d}$-derivation `d` is a $\nabla$-subformula of some formula in the end-sequent `S`. -/
theorem IKdTree.memFormula_isNablaSubformula {assumptions : Set (Sequent V)} {S S' : Sequent V}
    (d : IKdTree assumptions S) (hS' : d.HasSequent S') {X : Formula V} (hX : S'.MemFormula X) :
    ∃ Y, S.MemFormula Y ∧ X.IsNablaSubformula Y := by
  induction hS' generalizing X with
  | here => exact ⟨X, hX, .refl X⟩
  | weakL _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · exact ⟨Y, Or.inl (Multiset.mem_add.mpr (Or.inl hAnt)), hXY⟩
    · exact ⟨Y, Or.inr hSuc, hXY⟩
  | weakR _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · exact ⟨Y, Or.inl hAnt, hXY⟩
    · cases hSuc
  | @andL Γ Δ n A B _ _ _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · rcases Multiset.mem_add.mp hAnt with h₁ | hB
      · rcases Multiset.mem_add.mp h₁ with hΓ | hA
        · exact ⟨Y, Or.inl (Multiset.mem_add.mpr (Or.inl hΓ)), hXY⟩
        · rw [Multiset.mem_singleton] at hA; subst hA
          exact ⟨(Formula.and A B).nablaIter n,
            Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))),
            hXY.trans (Formula.isNablaSubformula_iff.mpr
              ⟨A, Formula.IsSubformula.trans (B := .and A B)
                (Or.inr (Or.inl (Formula.IsSubformula.refl A)))
                (Formula.isSubformula_nablaIter n (.and A B)), n, rfl⟩)⟩
      · rw [Multiset.mem_singleton] at hB; subst hB
        exact ⟨(Formula.and A B).nablaIter n,
          Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))),
          hXY.trans (Formula.isNablaSubformula_iff.mpr
            ⟨B, Formula.IsSubformula.trans (B := .and A B)
              (Or.inr (Or.inr (Formula.IsSubformula.refl B)))
              (Formula.isSubformula_nablaIter n (.and A B)), n, rfl⟩)⟩
    · exact ⟨Y, Or.inr hSuc, hXY⟩
  | andR1 _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · exact ⟨Y, Or.inl hAnt, hXY⟩
    · simp only [Option.mem_def, Option.some.injEq] at hSuc; subst hSuc
      exact ⟨_, Or.inr rfl, hXY.trans
        (Formula.isNablaSubformula_iff.mpr ⟨_, Or.inr (Or.inl (.refl _)), 0, rfl⟩)⟩
  | andR2 _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · exact ⟨Y, Or.inl hAnt, hXY⟩
    · simp only [Option.mem_def, Option.some.injEq] at hSuc; subst hSuc
      exact ⟨_, Or.inr rfl, hXY.trans
        (Formula.isNablaSubformula_iff.mpr ⟨_, Or.inr (Or.inr (.refl _)), 0, rfl⟩)⟩
  | @orL1 Γ Δ n A B _ _ _ _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · rcases Multiset.mem_add.mp hAnt with hΓ | hA
      · exact ⟨Y, Or.inl (Multiset.mem_add.mpr (Or.inl hΓ)), hXY⟩
      · rw [Multiset.mem_singleton] at hA; subst hA
        exact ⟨(Formula.or A B).nablaIter n,
          Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))),
          hXY.trans (Formula.isNablaSubformula_iff.mpr
            ⟨A, Formula.IsSubformula.trans (B := .or A B)
              (Or.inr (Or.inl (Formula.IsSubformula.refl A)))
              (Formula.isSubformula_nablaIter n (.or A B)), n, rfl⟩)⟩
    · exact ⟨Y, Or.inr hSuc, hXY⟩
  | @orL2 Γ Δ n A B _ _ _ _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · rcases Multiset.mem_add.mp hAnt with hΓ | hB
      · exact ⟨Y, Or.inl (Multiset.mem_add.mpr (Or.inl hΓ)), hXY⟩
      · rw [Multiset.mem_singleton] at hB; subst hB
        exact ⟨(Formula.or A B).nablaIter n,
          Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))),
          hXY.trans (Formula.isNablaSubformula_iff.mpr
            ⟨B, Formula.IsSubformula.trans (B := .or A B)
              (Or.inr (Or.inr (Formula.IsSubformula.refl B)))
              (Formula.isSubformula_nablaIter n (.or A B)), n, rfl⟩)⟩
    · exact ⟨Y, Or.inr hSuc, hXY⟩
  | orR1 _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · exact ⟨Y, Or.inl hAnt, hXY⟩
    · simp only [Option.mem_def, Option.some.injEq] at hSuc; subst hSuc
      exact ⟨_, Or.inr rfl, hXY.trans
        (Formula.isNablaSubformula_iff.mpr ⟨_, Or.inr (Or.inl (.refl _)), 0, rfl⟩)⟩
  | orR2 _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · exact ⟨Y, Or.inl hAnt, hXY⟩
    · simp only [Option.mem_def, Option.some.injEq] at hSuc; subst hSuc
      exact ⟨_, Or.inr rfl, hXY.trans
        (Formula.isNablaSubformula_iff.mpr ⟨_, Or.inr (Or.inr (.refl _)), 0, rfl⟩)⟩
  | @impL1 Γ Δ n A B _ _ _ _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · exact ⟨Y, Or.inl hAnt, hXY⟩
    · simp only [Option.mem_def, Option.some.injEq] at hSuc; subst hSuc
      exact ⟨(Formula.imp A B).nablaIter (n + 1),
        Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))),
        hXY.trans (Formula.isNablaSubformula_iff.mpr
          ⟨A, Formula.IsSubformula.trans (B := .imp A B)
            (Or.inr (Or.inl (Formula.IsSubformula.refl A)))
            (Formula.isSubformula_nablaIter (n + 1) (.imp A B)), n, rfl⟩)⟩
  | @impL2 Γ Δ n A B _ _ _ _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · rcases Multiset.mem_add.mp hAnt with h₁ | hB
      · exact ⟨Y, Or.inl h₁, hXY⟩
      · rw [Multiset.mem_singleton] at hB; subst hB
        exact ⟨(Formula.imp A B).nablaIter (n + 1),
          Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))),
          hXY.trans (Formula.isNablaSubformula_iff.mpr
            ⟨B, Formula.IsSubformula.trans (B := .imp A B)
              (Or.inr (Or.inr (Formula.IsSubformula.refl B)))
              (Formula.isSubformula_nablaIter (n + 1) (.imp A B)), n, rfl⟩)⟩
    · exact ⟨Y, Or.inr hSuc, hXY⟩
  | @impR Γ A B _ _ _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · rcases Multiset.mem_add.mp hAnt with hΓ | hA
      · rcases mem_nablaMultiset.mp hΓ with ⟨C, hC, rfl⟩
        exact ⟨C, Or.inl hC,
          hXY.trans ((Formula.IsSubformula.refl C).isNablaSubformula.nablaIter 1)⟩
      · rw [Multiset.mem_singleton] at hA; subst Y
        exact ⟨.imp A B, Or.inr rfl,
          hXY.trans (Formula.isNablaSubformula_iff.mpr ⟨A, Or.inr (Or.inl (.refl A)), 0, rfl⟩)⟩
    · simp only [Option.mem_def, Option.some.injEq] at hSuc; subst Y
      exact ⟨.imp A B, Or.inr rfl,
        hXY.trans (Formula.isNablaSubformula_iff.mpr ⟨B, Or.inr (Or.inr (.refl B)), 0, rfl⟩)⟩
  | @himpL1 Γ Δ n A B _ _ _ _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · exact ⟨Y, Or.inl hAnt, hXY⟩
    · simp only [Option.mem_def, Option.some.injEq] at hSuc; subst hSuc
      exact ⟨(Formula.himp A B).nablaIter n,
        Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))),
        hXY.trans (Formula.isNablaSubformula_iff.mpr
          ⟨A, Formula.IsSubformula.trans (B := .himp A B)
            (Or.inr (Or.inl (Formula.IsSubformula.refl A)))
            (Formula.isSubformula_nablaIter n (.himp A B)), n, rfl⟩)⟩
  | @himpL2 Γ Δ n A B _ _ _ _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · rcases Multiset.mem_add.mp hAnt with hΓ | hB
      · exact ⟨Y, Or.inl (Multiset.mem_add.mpr (Or.inl hΓ)), hXY⟩
      · rw [Multiset.mem_singleton] at hB; subst hB
        exact ⟨(Formula.himp A B).nablaIter n,
          Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))),
          hXY.trans (Formula.isNablaSubformula_iff.mpr
            ⟨B, Formula.IsSubformula.trans (B := .himp A B)
              (Or.inr (Or.inr (Formula.IsSubformula.refl B)))
              (Formula.isSubformula_nablaIter n (.himp A B)), n, rfl⟩)⟩
    · exact ⟨Y, Or.inr hSuc, hXY⟩
  | @himpR Γ A B _ _ _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · rcases Multiset.mem_add.mp hAnt with hΓ | hA
      · exact ⟨Y, Or.inl hΓ, hXY⟩
      · rw [Multiset.mem_singleton] at hA; subst Y
        exact ⟨.himp A B, Or.inr rfl,
          hXY.trans (Formula.isNablaSubformula_iff.mpr ⟨A, Or.inr (Or.inl (.refl A)), 0, rfl⟩)⟩
    · simp only [Option.mem_def, Option.some.injEq] at hSuc; subst Y
      exact ⟨.himp A B, Or.inr rfl,
        hXY.trans (Formula.isNablaSubformula_iff.mpr ⟨B, Or.inr (Or.inr (.refl B)), 0, rfl⟩)⟩
  | @ruleN Γ Δ _ _ _ ih =>
    rcases ih hX with ⟨Y, hY, hXY⟩
    rcases hY with hAnt | hSuc
    · exact ⟨.nabla Y, Or.inl (mem_nablaMultiset.mpr ⟨Y, hAnt, rfl⟩),
        hXY.trans (Formula.isNablaSubformula_iff.mpr ⟨Y, Or.inr (.refl Y), 0, rfl⟩)⟩
    · cases Δ with
      | none => cases hSuc
      | some Z =>
        simp only [Option.mem_def, Option.some.injEq] at hSuc; subst Y
        exact ⟨.nabla Z, Or.inr rfl,
          hXY.trans (Formula.isNablaSubformula_iff.mpr ⟨Z, Or.inr (.refl Z), 0, rfl⟩)⟩

end Analyticity

/-! ### Lemma 2 (`obs:ldl-cons-ext`): Conservativity of $\mathbf{iK_d}$ over $\mathbf{iK_{d*}}$ -/

section Conservativity
variable {V : Type u}

private theorem multiset_add_eq_zero_iff {α : Type u} {M₁ M₂ : Multiset α} :
    M₁ + M₂ = 0 ↔ M₁ = 0 ∧ M₂ = 0 := by
  constructor
  · intro h
    have hc := congrArg Multiset.card h
    simpa using hc
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem map_toFormula_eq_add {Γ₀ : Multiset (FormulaStar V)}
    {Γ₁ Γ₂ : Multiset (Formula V)} (h : Γ₀.map FormulaStar.toFormula = Γ₁ + Γ₂) :
    ∃ Γ₁' Γ₂' : Multiset (FormulaStar V),
      Γ₀ = Γ₁' + Γ₂' ∧ Γ₁'.map FormulaStar.toFormula = Γ₁ ∧
      Γ₂'.map FormulaStar.toFormula = Γ₂ := by
  induction Γ₀ using Multiset.induction_on generalizing Γ₁ Γ₂ with
  | empty =>
    have h0 := multiset_add_eq_zero_iff.mp h.symm
    exact ⟨0, 0, rfl, h0.1.symm, h0.2.symm⟩
  | cons A₀ Γ₀ ih =>
    have h' : Γ₀.map FormulaStar.toFormula + {A₀.toFormula} = Γ₁ + Γ₂ := by
      calc
        Γ₀.map FormulaStar.toFormula + {A₀.toFormula} =
            {A₀.toFormula} + Γ₀.map FormulaStar.toFormula := add_comm _ _
        _ = (A₀ ::ₘ Γ₀).map FormulaStar.toFormula := by simp [← Multiset.singleton_add]
        _ = Γ₁ + Γ₂ := h
    rcases multiset_add_singleton_eq_add.mp h' with ⟨Γ₁₀, rfl, h''⟩ | ⟨Γ₂₀, rfl, h''⟩
    · rcases ih h'' with ⟨Γ₁', Γ₂', rfl, rfl, rfl⟩
      refine ⟨A₀ ::ₘ Γ₁', Γ₂', ?_, ?_, rfl⟩
      · rw [← Multiset.singleton_add, ← add_assoc, Multiset.singleton_add]
      · simp [← Multiset.singleton_add, add_comm]
    · rcases ih h'' with ⟨Γ₁', Γ₂', rfl, rfl, rfl⟩
      refine ⟨Γ₁', A₀ ::ₘ Γ₂', ?_, rfl, ?_⟩
      · calc
          A₀ ::ₘ (Γ₁' + Γ₂') = {A₀} + (Γ₁' + Γ₂') := by rw [← Multiset.singleton_add]
          _ = (Γ₁' + {A₀}) + Γ₂' := by rw [← add_assoc, add_comm {A₀} Γ₁']
          _ = Γ₁' + (A₀ ::ₘ Γ₂') := by rw [add_assoc, Multiset.singleton_add]
      · simp [← Multiset.singleton_add, add_comm]

private theorem map_toFormula_eq_singleton {Γ₀ : Multiset (FormulaStar V)} {X : Formula V}
    (h : Γ₀.map FormulaStar.toFormula = {X}) :
    ∃ A₀ : FormulaStar V, Γ₀ = {A₀} ∧ A₀.toFormula = X := by
  have hcard : Γ₀.card = 1 := by
    have hc := congrArg Multiset.card h
    simpa using hc
  rcases Multiset.card_eq_one.mp hcard with ⟨A₀, rfl⟩
  exact ⟨A₀, rfl, Multiset.singleton_inj.mp (by simpa using h)⟩

private theorem ikdTree_to_ikdStarTree {S : Sequent V} (d : IKdTree ∅ S) :
    ∀ S₀ : SequentStar V, S₀.toSequent = S →
    ∃ d₀ : IKdStarTree ∅ S₀, d₀.height ≤ d.height := by
  induction d with
  | byAssumption hS => cases hS
  | idAtom p =>
    rintro ⟨Γ₀, Δ₀⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
    rcases map_toFormula_eq_singleton hS.1 with ⟨A₀, rfl, hA₀⟩
    cases A₀ with
    | atom p₀ =>
      simp only [FormulaStar.toFormula_atom, Formula.atom.injEq] at hA₀
      subst p₀
      cases Δ₀ with
      | none => simp at hS
      | some B₀ =>
        simp only [Option.map_some, Option.some.injEq] at hS
        cases B₀ with
        | atom q₀ =>
          simp only [FormulaStar.toFormula_atom, Formula.atom.injEq] at hS
          rcases hS with ⟨_, rfl⟩
          exact ⟨.idAtom q₀, le_rfl⟩
        | _ => simp at hS
    | _ => simp at hA₀
  | botL =>
    rintro ⟨Γ₀, Δ₀⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
    rcases map_toFormula_eq_singleton hS.1 with ⟨A₀, rfl, hA₀⟩
    cases A₀ <;> simp at hA₀
    cases Δ₀ with
    | none => exact ⟨.botL, le_rfl⟩
    | some _ => simp at hS
  | topR =>
    rintro ⟨Γ₀, Δ₀⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq, Multiset.map_eq_zero] at hS
    rcases hS with ⟨rfl, hΔ⟩
    cases Δ₀ with
    | none => simp at hΔ
    | some B₀ =>
      simp only [Option.map_some, Option.some.injEq] at hΔ
      cases B₀ <;> simp at hΔ
      exact ⟨.topR, le_rfl⟩
  | weakL Θ _ ih =>
    rintro ⟨Γ₀, Δ₀⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
    rcases map_toFormula_eq_add hS.1 with ⟨Γ', Θ', rfl, hΓ', _⟩
    rcases ih ⟨Γ', Δ₀⟩ (Sequent.ext hΓ' hS.2) with ⟨d₀, hd₀⟩
    exact ⟨.weakL Θ' d₀, Nat.succ_le_succ hd₀⟩
  | weakR _ _ ih =>
    rintro ⟨Γ₀, Δ₀⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
    cases Δ₀ with
    | none => simp at hS
    | some B₀ =>
      rcases ih ⟨Γ₀, none⟩ (Sequent.ext hS.1 rfl) with ⟨d₀, hd₀⟩
      exact ⟨.weakR B₀ d₀, Nat.succ_le_succ hd₀⟩
  | andL n A B _ ih =>
    rintro ⟨Γ₀, Δ₀⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
    rcases map_toFormula_eq_add hS.1 with ⟨Γ', P', rfl, hΓ', hP'⟩
    rcases map_toFormula_eq_singleton hP' with ⟨C₀, rfl, hC₀⟩
    have hLS : ((Formula.and A B).nablaIter n).IsLStar := hC₀ ▸ C₀.toFormula_isLStar
    rw [Formula.isLStar_nablaIter, Formula.isLStar_and] at hLS
    rcases (Formula.isLStar_iff_exists_toFormula A).mp hLS.1 with ⟨A₀, rfl⟩
    rcases (Formula.isLStar_iff_exists_toFormula B).mp hLS.2 with ⟨B₀, rfl⟩
    have hC₀' : C₀ = (FormulaStar.and A₀ B₀).nablaIter n :=
      FormulaStar.toFormula_injective (by simpa using hC₀)
    subst hC₀'
    rcases ih ⟨Γ' + {A₀.nablaIter n} + {B₀.nablaIter n}, Δ₀⟩
      (Sequent.ext (by simp [hΓ']) hS.2) with ⟨d₀, hd₀⟩
    exact ⟨.andL n A₀ B₀ d₀, Nat.succ_le_succ hd₀⟩
  | andR _ _ ih₁ ih₂ =>
    rintro ⟨Γ₀, Δ₀⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
    cases Δ₀ with
    | none => simp at hS
    | some C₀ =>
      simp only [Option.map_some, Option.some.injEq] at hS
      cases C₀ with
      | and A₀ B₀ =>
        simp only [FormulaStar.toFormula_and, Formula.and.injEq] at hS
        rcases hS with ⟨hΓ, rfl, rfl⟩
        rcases ih₁ ⟨Γ₀, some A₀⟩ (Sequent.ext hΓ rfl) with ⟨d₁, hd₁⟩
        rcases ih₂ ⟨Γ₀, some B₀⟩ (Sequent.ext hΓ rfl) with ⟨d₂, hd₂⟩
        exact ⟨.andR d₁ d₂, Nat.succ_le_succ (max_le_max hd₁ hd₂)⟩
      | _ => simp at hS
  | orL n A B _ _ ih₁ ih₂ =>
    rintro ⟨Γ₀, Δ₀⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
    rcases map_toFormula_eq_add hS.1 with ⟨Γ', P', rfl, hΓ', hP'⟩
    rcases map_toFormula_eq_singleton hP' with ⟨C₀, rfl, hC₀⟩
    have hLS : ((Formula.or A B).nablaIter n).IsLStar := hC₀ ▸ C₀.toFormula_isLStar
    rw [Formula.isLStar_nablaIter, Formula.isLStar_or] at hLS
    rcases (Formula.isLStar_iff_exists_toFormula A).mp hLS.1 with ⟨A₀, rfl⟩
    rcases (Formula.isLStar_iff_exists_toFormula B).mp hLS.2 with ⟨B₀, rfl⟩
    have hC₀' : C₀ = (FormulaStar.or A₀ B₀).nablaIter n :=
      FormulaStar.toFormula_injective (by simpa using hC₀)
    subst hC₀'
    rcases ih₁ ⟨Γ' + {A₀.nablaIter n}, Δ₀⟩ (Sequent.ext (by simp [hΓ']) hS.2) with ⟨d₁, hd₁⟩
    rcases ih₂ ⟨Γ' + {B₀.nablaIter n}, Δ₀⟩ (Sequent.ext (by simp [hΓ']) hS.2) with ⟨d₂, hd₂⟩
    exact ⟨.orL n A₀ B₀ d₁ d₂, Nat.succ_le_succ (max_le_max hd₁ hd₂)⟩
  | orR1 _ _ _ ih =>
    rintro ⟨Γ₀, Δ₀⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
    cases Δ₀ with
    | none => simp at hS
    | some C₀ =>
      simp only [Option.map_some, Option.some.injEq] at hS
      cases C₀ with
      | or A₀ B₀ =>
        simp only [FormulaStar.toFormula_or, Formula.or.injEq] at hS
        rcases hS with ⟨hΓ, rfl, rfl⟩
        rcases ih ⟨Γ₀, some A₀⟩ (Sequent.ext hΓ rfl) with ⟨d₀, hd₀⟩
        exact ⟨.orR1 A₀ B₀ d₀, Nat.succ_le_succ hd₀⟩
      | _ => simp at hS
  | orR2 _ _ _ ih =>
    rintro ⟨Γ₀, Δ₀⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
    cases Δ₀ with
    | none => simp at hS
    | some C₀ =>
      simp only [Option.map_some, Option.some.injEq] at hS
      cases C₀ with
      | or A₀ B₀ =>
        simp only [FormulaStar.toFormula_or, Formula.or.injEq] at hS
        rcases hS with ⟨hΓ, rfl, rfl⟩
        rcases ih ⟨Γ₀, some B₀⟩ (Sequent.ext hΓ rfl) with ⟨d₀, hd₀⟩
        exact ⟨.orR2 A₀ B₀ d₀, Nat.succ_le_succ hd₀⟩
      | _ => simp at hS
  | impL n A B _ _ ih₁ ih₂ =>
    rintro ⟨Γ₀, Δ₀⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
    rcases map_toFormula_eq_add hS.1 with ⟨Γ', P', rfl, hΓ', hP'⟩
    rcases map_toFormula_eq_singleton hP' with ⟨C₀, rfl, hC₀⟩
    have hLS : ((Formula.imp A B).nablaIter (n + 1)).IsLStar := hC₀ ▸ C₀.toFormula_isLStar
    rw [Formula.isLStar_nablaIter, Formula.isLStar_imp] at hLS
    rcases (Formula.isLStar_iff_exists_toFormula A).mp hLS.1 with ⟨A₀, rfl⟩
    rcases (Formula.isLStar_iff_exists_toFormula B).mp hLS.2 with ⟨B₀, rfl⟩
    have hC₀' : C₀ = (FormulaStar.imp A₀ B₀).nablaIter (n + 1) :=
      FormulaStar.toFormula_injective (by simpa using hC₀)
    subst hC₀'
    rcases ih₁ ⟨Γ' + {(FormulaStar.imp A₀ B₀).nablaIter (n + 1)}, some (A₀.nablaIter n)⟩
      (Sequent.ext (by simp [hΓ']) (by simp)) with ⟨d₁, hd₁⟩
    rcases ih₂ ⟨Γ' + {(FormulaStar.imp A₀ B₀).nablaIter (n + 1)} + {B₀.nablaIter n}, Δ₀⟩
      (Sequent.ext (by simp [hΓ']) hS.2) with ⟨d₂, hd₂⟩
    exact ⟨.impL n A₀ B₀ d₁ d₂, Nat.succ_le_succ (max_le_max hd₁ hd₂)⟩
  | impR _ ih =>
    rintro ⟨Γ₀, Δ₀⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
    cases Δ₀ with
    | none => simp at hS
    | some C₀ =>
      simp only [Option.map_some, Option.some.injEq] at hS
      cases C₀ with
      | imp A₀ B₀ =>
        simp only [FormulaStar.toFormula_imp, Formula.imp.injEq] at hS
        rcases hS with ⟨hΓ, rfl, rfl⟩
        rcases ih ⟨nablaStarMultiset 1 Γ₀ + {A₀}, some B₀⟩
          (Sequent.ext (by simp [hΓ]) rfl) with ⟨d₀, hd₀⟩
        exact ⟨.impR d₀, Nat.succ_le_succ hd₀⟩
      | _ => simp at hS
  | himpL n A B _ _ =>
    rintro ⟨Γ₀, _⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
    rcases map_toFormula_eq_add hS.1 with ⟨_, P', rfl, _, hP'⟩
    rcases map_toFormula_eq_singleton hP' with ⟨C₀, rfl, hC₀⟩
    have hLS : ((Formula.himp A B).nablaIter n).IsLStar := hC₀ ▸ C₀.toFormula_isLStar
    simp at hLS
  | himpR _ =>
    rintro ⟨_, Δ₀⟩ hS
    simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
    cases Δ₀ with
    | none => simp at hS
    | some C₀ =>
      simp only [Option.map_some, Option.some.injEq] at hS
      have hLS : (Formula.himp _ _).IsLStar := hS.2 ▸ C₀.toFormula_isLStar
      simp at hLS
  | @ruleN Γ Δ _ ih =>
    rintro ⟨Γ₀, Δ₀⟩ hS
    have hLS : (Sequent.mk Γ Δ).IsLStar := by
      refine ⟨fun X hX ↦ ?_, fun Y hY ↦ ?_⟩
      · have hmem : Formula.nabla X ∈ Γ₀.map FormulaStar.toFormula := by
          rw [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
          rw [hS.1]
          exact mem_nablaMultiset.mpr ⟨X, hX, rfl⟩
        rcases Multiset.mem_map.mp hmem with ⟨X₀, _, hX₀⟩
        exact (Formula.isLStar_nabla X).mp (hX₀ ▸ X₀.toFormula_isLStar)
      · cases Δ with
        | none => cases hY
        | some Z =>
          simp only [Option.mem_def, Option.some.injEq] at hY; subst Y
          rw [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS
          cases Δ₀ with
          | none => simp at hS
          | some Z₀ =>
            simp only [Option.map_some, Option.some.injEq] at hS
            exact (Formula.isLStar_nabla Z).mp (hS.2 ▸ Z₀.toFormula_isLStar)
    rcases (Sequent.isLStar_iff_exists_toSequent ⟨Γ, Δ⟩).mp hLS with ⟨⟨Γ', Δ'⟩, hS'⟩
    rcases ih ⟨Γ', Δ'⟩ hS' with ⟨d₀, hd₀⟩
    have hEq : (SequentStar.mk (nablaStarMultiset 1 Γ') (Δ'.map FormulaStar.nabla)) = ⟨Γ₀, Δ₀⟩ := by
      apply SequentStar.toSequent_injective
      rw [hS]
      simp only [SequentStar.toSequent_mk, Sequent.mk.injEq] at hS' ⊢
      refine ⟨by simp [hS'.1], ?_⟩
      cases Δ' <;> cases Δ <;> simp_all
    exact ⟨(IKdStarTree.ruleN d₀).castSeq hEq, by simp; omega⟩

/-- Height-preserving conservativity of $\mathbf{iK_d}$ over $\mathbf{iK_{d*}}$: for any sequent
$S$ over $\mathcal{L}_*$ and height $h$,
$\mathbf{iK_{d*}} \vdash_h S \iff \mathbf{iK_d} \vdash_h S$. -/
theorem ikdStarProvesAt_iff_ikdProvesAt {S : SequentStar V} {h : ℕ} :
    IKdStarProvesAt h S ↔ IKdProvesAt h S.toSequent := by
  refine ⟨IKdStarProvesAt.toIKd, fun hd ↦ ?_⟩
  rw [ikdProvesAt_def, ikdProvesFromAt_def] at hd
  rcases hd with ⟨d, hd⟩
  rcases ikdTree_to_ikdStarTree d S rfl with ⟨d₀, hd₀⟩
  rw [ikdStarProvesAt_def, ikdStarProvesFromAt_def]
  exact ⟨d₀, hd₀.trans hd⟩

/-- Height-unbounded conservativity of $\mathbf{iK_d}$ over $\mathbf{iK_{d*}}$. -/
theorem ikdStarProves_iff_ikdProves {S : SequentStar V} :
    IKdStarProves S ↔ IKdProves S.toSequent := by
  simp only [ikdStarProves_iff_exists_height, ikdProves_iff_exists_height,
    ikdStarProvesAt_iff_ikdProvesAt]

end Conservativity

/-! ### Lemma 3 (`lem:arrow-bot`) -/

section ArrowBot
variable {V : Type u}

/-- No sequent $\Gamma \Rightarrow \,$ whose antecedent consists solely of dynamic implications
$A \to B$ is provable in $\mathbf{iK_d}$. -/
theorem not_ikdProves_imp_multiset_none {Γ : Multiset (Formula V)}
    (hΓ : ∀ X ∈ Γ, ∃ A B, X = .imp A B) : ¬ IKdProves ⟨Γ, none⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def]
  rintro ⟨d⟩
  have hInv : ∀ {S : Sequent V}, IKdTree ∅ S → S.succedent = none →
      (∀ X ∈ S.antecedent, ∃ A B, X = .imp A B) → False := by
    intro S d₀ hSuc hAnt
    induction d₀ with
    | byAssumption hS => exact hS
    | idAtom _ | topR | weakR _ _ | andR _ _ | orR1 _ _ _ | orR2 _ _ _ | impR _ | himpR _ =>
      simp at hSuc
    | botL =>
      rcases hAnt .bot (Multiset.mem_singleton_self _) with ⟨_, _, h⟩
      simp at h
    | weakL _ _ ih =>
      exact ih hSuc (fun X hX ↦ hAnt X (Multiset.mem_add.mpr (Or.inl hX)))
    | andL n A B _ =>
      rcases hAnt ((Formula.and A B).nablaIter n)
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))) with ⟨_, _, h⟩
      cases n <;> simp [Formula.nablaIter_succ] at h
    | orL n A B _ _ =>
      rcases hAnt ((Formula.or A B).nablaIter n)
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))) with ⟨_, _, h⟩
      cases n <;> simp [Formula.nablaIter_succ] at h
    | impL n A B _ _ =>
      rcases hAnt ((Formula.imp A B).nablaIter (n + 1))
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))) with ⟨_, _, h⟩
      simp [Formula.nablaIter_succ] at h
    | himpL n A B _ _ =>
      rcases hAnt ((Formula.himp A B).nablaIter n)
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))) with ⟨_, _, h⟩
      cases n <;> simp [Formula.nablaIter_succ] at h
    | @ruleN Γ' Δ' _ ih =>
      cases Δ' with
      | some _ => simp at hSuc
      | none =>
        refine ih rfl (fun X hX ↦ ?_)
        rcases hAnt (.nabla X) (mem_nablaMultiset.mpr ⟨X, hX, rfl⟩) with ⟨_, _, h⟩
        simp at h
  exact hInv d rfl hΓ

/-- For any finite index set $I$, $\mathbf{iK_d} \not\vdash \{A_i \to B_i\}_{i \in I}
\Rightarrow \,$. -/
theorem not_ikdProves_imp_finset_none {ι : Type w} (I : Finset ι) (A B : ι → Formula V) :
    ¬ IKdProves ⟨I.val.map (fun i ↦ .imp (A i) (B i)), none⟩ := by
  refine not_ikdProves_imp_multiset_none fun X hX ↦ ?_
  rcases Multiset.mem_map.mp hX with ⟨i, _, rfl⟩
  exact ⟨A i, B i, rfl⟩

/-- For any finite index set $I$ in $\mathcal{L}_*$,
$\mathbf{iK_{d*}} \not\vdash \{A_i \to B_i\}_{i \in I} \Rightarrow \,$. -/
theorem not_ikdStarProves_imp_finset_none {ι : Type w} (I : Finset ι) (A B : ι → FormulaStar V) :
    ¬ IKdStarProves ⟨I.val.map (fun i ↦ .imp (A i) (B i)), none⟩ := by
  rw [ikdStarProves_iff_ikdProves]
  simpa [SequentStar.toSequent_mk, Multiset.map_map, Function.comp_def] using
    not_ikdProves_imp_finset_none I (fun i ↦ (A i).toFormula) (fun i ↦ (B i).toFormula)

/-- Inversion of dynamic implication over an empty antecedent in $\mathbf{iK_d}$:
$\mathbf{iK_d} \vdash \, \Rightarrow A \to B \iff \mathbf{iK_d} \vdash A \Rightarrow B$. -/
theorem ikdProves_empty_imp_iff (A B : Formula V) :
    IKdProves ⟨0, some (.imp A B)⟩ ↔ IKdProves ⟨{A}, some B⟩ := by
  constructor
  · intro h
    rw [ikdProves_def, ikdProvesFrom_def] at h
    rcases h with ⟨d⟩
    have hInv : ∀ {S : Sequent V}, IKdTree ∅ S → S = ⟨0, some (.imp A B)⟩ →
        IKdProves ⟨{A}, some B⟩ := by
      intro S d₀ hS
      induction d₀ with
      | byAssumption hA => cases hA
      | idAtom _ | botL | topR | andR _ _ | orR1 _ _ _ | orR2 _ _ _ | himpR _ => simp at hS
      | weakL Θ _ ih =>
        simp only [Sequent.mk.injEq, multiset_add_eq_zero_iff] at hS
        exact ih (Sequent.ext hS.1.1 hS.2)
      | weakR _ d' =>
        simp only [Sequent.mk.injEq] at hS
        rcases hS with ⟨rfl, _⟩
        have hnone : IKdProves (⟨0, none⟩ : Sequent V) := by
          rw [ikdProves_def, ikdProvesFrom_def]
          exact ⟨d'⟩
        exact False.elim (not_ikdProves_imp_multiset_none (by simp) hnone)
      | andL _ _ _ _ | orL _ _ _ _ _ | impL _ _ _ _ _ | himpL _ _ _ _ _ =>
        simp only [Sequent.mk.injEq, multiset_add_eq_zero_iff, Multiset.singleton_ne_zero,
          and_false, false_and] at hS
      | @impR Γ' A' B' d' =>
        simp only [Sequent.mk.injEq, Option.some.injEq, Formula.imp.injEq] at hS
        rcases hS with ⟨rfl, rfl, rfl⟩
        rw [ikdProves_def, ikdProvesFrom_def]
        exact ⟨d'.castSeq (by simp)⟩
      | @ruleN _ Δ' _ =>
        cases Δ' <;> simp at hS
    exact hInv d rfl
  · intro h
    rw [ikdProves_def, ikdProvesFrom_def] at h ⊢
    rcases h with ⟨d⟩
    exact ⟨IKdTree.impR (d.castSeq (by simp))⟩

/-- Inversion of dynamic implication over an empty antecedent in $\mathbf{iK_{d*}}$:
$\mathbf{iK_{d*}} \vdash \, \Rightarrow A \to B \iff \mathbf{iK_{d*}} \vdash A \Rightarrow B$. -/
theorem ikdStarProves_empty_imp_iff (A B : FormulaStar V) :
    IKdStarProves ⟨0, some (.imp A B)⟩ ↔ IKdStarProves ⟨{A}, some B⟩ := by
  rw [ikdStarProves_iff_ikdProves, ikdStarProves_iff_ikdProves]
  simpa [SequentStar.toSequent_mk] using ikdProves_empty_imp_iff A.toFormula B.toFormula

end ArrowBot

end Papers.arxiv_2502_09456

end
