module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum Barber, Nik Ruškuc, "Semigroup
   Congruences and Subsemigroups of the Direct Square", arXiv:2504.02428v1,
   https://arxiv.org/abs/2504.02428v1, DOI: https://doi.org/10.1017/S0004972725100166. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Presentation
public import Papers.arxiv_2504_02428.Defs

/-!
# Byleen Monoid Presentations, Normal Forms, 2-Transitive Matrices, and Claims 1–6

This module formalizes Section 4 (Part 1, lines 478–633) of Callum Barber and Nik Ruškuc,
*Semigroup Congruences and Subsemigroups of the Direct Square* (`arXiv:2504.02428`):

- **Monoid actions (lines 487–493)**: Right and left monoid actions (`IsRightMonoidAction`,
  `IsLeftMonoidAction`) and faithful actions (`IsFaithfulRightAction`, `IsFaithfulLeftAction`).
- **Definition 4.1 (`\mathcal{C}^1(S; \alpha, \beta; P)`, lines 505–520)**: The disjoint union
  alphabet $W = A \cup B \cup S$ (`ByleenAlphabet A B S`), the defining relation families
  (`ByleenRel α β P`), the presented monoid (`ByleenMonoid α β P`), canonical embeddings
  (`byleenOfW`, `byleenOfA`, `byleenOfB`, `byleenOfS`, `byleenWordA`, `byleenWordB`), normal-form
  decomposition $v s u$ (`ByleenNF`, `exists_byleen_normalForm`), and Byleen's unique normal form
  equivalence (`byleenNFEquiv`).
- **Definition 4.2 (2-transitive matrix, lines 523–530)**: `IsTwoTransitiveMatrix P` and single-row
  / single-column surjectivity and distinct-witness lemmas.
- **Theorem 4.3 Claims 1–6 (`\label{1}`–`\label{6}`, lines 553–632)**: Diagonal reduction and
  2-transitive separation lemmas `byleen_claim1` through `byleen_claim6`.
-/

public section

namespace Papers.arxiv_2504_02428

open Semigroup

/-! ### 1. Right and Left Monoid Actions (lines 487–493) -/

section MonoidActions

variable {A B S : Type*} [Monoid S]

/-- A right action of a monoid $S$ on a set $A$ is a map $\alpha : A \to S \to A$,
$(a, s) \mapsto a \triangleright s$, satisfying $(a \triangleright s) \triangleright t =
a \triangleright (st)$ and $a \triangleright 1 = a$ for all $a \in A$ and $s, t \in S$. -/
def IsRightMonoidAction (α : A → S → A) : Prop :=
  (∀ a : A, ∀ s t : S, α (α a s) t = α a (s * t)) ∧ ∀ a : A, α a 1 = a

lemma isRightMonoidAction_def (α : A → S → A) :
    IsRightMonoidAction α =
      ((∀ a : A, ∀ s t : S, α (α a s) t = α a (s * t)) ∧ ∀ a : A, α a 1 = a) := by rfl

@[simp, grind =] theorem isRightMonoidAction_iff {α : A → S → A} :
    IsRightMonoidAction α ↔
      (∀ a : A, ∀ s t : S, α (α a s) t = α a (s * t)) ∧ ∀ a : A, α a 1 = a := Iff.rfl

theorem IsRightMonoidAction.map_mul {α : A → S → A} (h : IsRightMonoidAction α)
    (a : A) (s t : S) : α (α a s) t = α a (s * t) :=
  (isRightMonoidAction_iff.mp h).1 a s t

theorem IsRightMonoidAction.map_one {α : A → S → A} (h : IsRightMonoidAction α) (a : A) :
    α a 1 = a :=
  (isRightMonoidAction_iff.mp h).2 a

/-- A right monoid action $\alpha : A \to S \to A$ is *faithful* if for any distinct $s, t \in S$
there exists $a \in A$ such that $a \triangleright s \neq a \triangleright t$. -/
def IsFaithfulRightAction (α : A → S → A) : Prop :=
  IsRightMonoidAction α ∧ ∀ ⦃s t : S⦄, s ≠ t → ∃ a : A, α a s ≠ α a t

lemma isFaithfulRightAction_def (α : A → S → A) :
    IsFaithfulRightAction α =
      (IsRightMonoidAction α ∧ ∀ ⦃s t : S⦄, s ≠ t → ∃ a : A, α a s ≠ α a t) := by rfl

@[simp, grind =] theorem isFaithfulRightAction_iff {α : A → S → A} :
    IsFaithfulRightAction α ↔
      IsRightMonoidAction α ∧ ∀ ⦃s t : S⦄, s ≠ t → ∃ a : A, α a s ≠ α a t := Iff.rfl

theorem IsFaithfulRightAction.isRightMonoidAction {α : A → S → A}
    (h : IsFaithfulRightAction α) : IsRightMonoidAction α :=
  (isFaithfulRightAction_iff.mp h).1

theorem IsFaithfulRightAction.exists_ne {α : A → S → A} (h : IsFaithfulRightAction α)
    {s t : S} (hst : s ≠ t) : ∃ a : A, α a s ≠ α a t :=
  (isFaithfulRightAction_iff.mp h).2 hst

/-- A left action of a monoid $S$ on a set $B$ is a map $\beta : S \to B \to B$,
$(s, b) \mapsto s \triangleleft b$, satisfying $s \triangleleft (t \triangleleft b) =
(st) \triangleleft b$ and $1 \triangleleft b = b$ for all $s, t \in S$ and $b \in B$. -/
def IsLeftMonoidAction (β : S → B → B) : Prop :=
  (∀ s t : S, ∀ b : B, β s (β t b) = β (s * t) b) ∧ ∀ b : B, β 1 b = b

lemma isLeftMonoidAction_def (β : S → B → B) :
    IsLeftMonoidAction β =
      ((∀ s t : S, ∀ b : B, β s (β t b) = β (s * t) b) ∧ ∀ b : B, β 1 b = b) := by rfl

@[simp, grind =] theorem isLeftMonoidAction_iff {β : S → B → B} :
    IsLeftMonoidAction β ↔
      (∀ s t : S, ∀ b : B, β s (β t b) = β (s * t) b) ∧ ∀ b : B, β 1 b = b := Iff.rfl

theorem IsLeftMonoidAction.map_mul {β : S → B → B} (h : IsLeftMonoidAction β)
    (s t : S) (b : B) : β s (β t b) = β (s * t) b :=
  (isLeftMonoidAction_iff.mp h).1 s t b

theorem IsLeftMonoidAction.map_one {β : S → B → B} (h : IsLeftMonoidAction β) (b : B) :
    β 1 b = b :=
  (isLeftMonoidAction_iff.mp h).2 b

/-- A left monoid action $\beta : S \to B \to B$ is *faithful* if for any distinct $s, t \in S$
there exists $b \in B$ such that $s \triangleleft b \neq t \triangleleft b$. -/
def IsFaithfulLeftAction (β : S → B → B) : Prop :=
  IsLeftMonoidAction β ∧ ∀ ⦃s t : S⦄, s ≠ t → ∃ b : B, β s b ≠ β t b

lemma isFaithfulLeftAction_def (β : S → B → B) :
    IsFaithfulLeftAction β =
      (IsLeftMonoidAction β ∧ ∀ ⦃s t : S⦄, s ≠ t → ∃ b : B, β s b ≠ β t b) := by rfl

@[simp, grind =] theorem isFaithfulLeftAction_iff {β : S → B → B} :
    IsFaithfulLeftAction β ↔
      IsLeftMonoidAction β ∧ ∀ ⦃s t : S⦄, s ≠ t → ∃ b : B, β s b ≠ β t b :=
  Iff.rfl

theorem IsFaithfulLeftAction.isLeftMonoidAction {β : S → B → B}
    (h : IsFaithfulLeftAction β) : IsLeftMonoidAction β :=
  (isFaithfulLeftAction_iff.mp h).1

theorem IsFaithfulLeftAction.exists_ne {β : S → B → B} (h : IsFaithfulLeftAction β)
    {s t : S} (hst : s ≠ t) : ∃ b : B, β s b ≠ β t b :=
  (isFaithfulLeftAction_iff.mp h).2 hst

end MonoidActions

/-! ### 2. Definition 4.1: The Byleen Monoid $\mathcal{C}^1(S; \alpha, \beta; P)$ -/

section ByleenPresentation

/-- The disjoint union alphabet $W = A \cup B \cup S$ of Definition 4.1. -/
abbrev ByleenAlphabet (A B S : Type*) : Type _ := A ⊕ B ⊕ S

/-- Left injection $A \hookrightarrow W = A \cup B \cup S$. -/
abbrev inlA {A B S : Type*} (a : A) : ByleenAlphabet A B S := Sum.inl a

/-- Middle injection $B \hookrightarrow W = A \cup B \cup S$. -/
abbrev inrB {A B S : Type*} (b : B) : ByleenAlphabet A B S := Sum.inr (Sum.inl b)

/-- Right injection $S \hookrightarrow W = A \cup B \cup S$. -/
abbrev inrS {A B S : Type*} (s : S) : ByleenAlphabet A B S := Sum.inr (Sum.inr s)

/-- The disjoint union alphabet $W = A \cup B \cup S$ is nontrivial whenever $A$ is nonempty and
$S$ has a distinguished element `1`. -/
theorem nontrivial_byleenAlphabet {A B S : Type*} [Nonempty A] [One S] :
    Nontrivial (ByleenAlphabet A B S) :=
  ⟨⟨inlA (Classical.arbitrary A), inrS 1, by simp⟩⟩

private lemma freeMonoid_recOn_snoc {X : Type*} {motive : FreeMonoid X → Prop}
    (w : FreeMonoid X) (one : motive 1)
    (snoc : ∀ (w : FreeMonoid X) (x : X), motive w → motive (w * FreeMonoid.of x)) :
    motive w := by
  rcases w with ⟨l⟩
  induction l using List.reverseRecOn with
  | nil => exact one
  | append_singleton l x ih =>
    simpa only [FreeMonoid.ofList_append, FreeMonoid.ofList_singleton] using
      snoc (FreeMonoid.ofList l) x ih

private lemma ofList_reverse_cons {A : Type*} (a : A) (uRev : List A) :
    FreeMonoid.ofList (a :: uRev).reverse =
      FreeMonoid.ofList uRev.reverse * FreeMonoid.of a := by
  rw [List.reverse_cons, FreeMonoid.ofList_append, FreeMonoid.ofList_singleton]

private lemma ofList_toList_reverse {A : Type*} (u : FreeMonoid A) :
    FreeMonoid.ofList u.toList.reverse.reverse = u := by
  rw [List.reverse_reverse, FreeMonoid.ofList_toList]

private lemma toList_reverse_mul_of {A : Type*} (u : FreeMonoid A) (a : A) :
    (u * FreeMonoid.of a).toList.reverse = a :: u.toList.reverse := by
  change (u.toList ++ [a]).reverse = a :: u.toList.reverse
  simp

/-- Associativity/compatibility condition $(a \triangleright s) b = a (s \triangleleft b)$ for the
matrix $P$ with respect to the actions $\alpha$ and $\beta$. -/
def IsCompatibleByleenMatrix {A B S : Type*} (α : A → S → A) (β : S → B → B)
    (P : A → B → ByleenAlphabet A B S) : Prop :=
  ∀ (a : A) (s : S) (b : B), P (α a s) b = P a (β s b)

lemma isCompatibleByleenMatrix_def {A B S : Type*} (α : A → S → A) (β : S → B → B)
    (P : A → B → ByleenAlphabet A B S) :
    IsCompatibleByleenMatrix α β P =
      ∀ (a : A) (s : S) (b : B), P (α a s) b = P a (β s b) := by rfl

@[simp, grind =] theorem isCompatibleByleenMatrix_iff {A B S : Type*}
    {α : A → S → A} {β : S → B → B} {P : A → B → ByleenAlphabet A B S} :
    IsCompatibleByleenMatrix α β P ↔
      ∀ (a : A) (s : S) (b : B), P (α a s) b = P a (β s b) := Iff.rfl

variable {A B S : Type*} [Monoid S]

/-- **Definition 4.1 (Generating relations of $\mathcal{C}^1(S; \alpha, \beta; P)$)**:
1. $ab = p_{a, b}$ for $a \in A, b \in B$;
2. $as = a \triangleright s$ for $a \in A, s \in S$;
3. $sb = s \triangleleft b$ for $s \in S, b \in B$;
4. $st = s \cdot t$ for $s, t \in S$;
5. $1_S = \epsilon$. -/
inductive ByleenRel (α : A → S → A) (β : S → B → B) (P : A → B → ByleenAlphabet A B S) :
    FreeMonoid (ByleenAlphabet A B S) → FreeMonoid (ByleenAlphabet A B S) → Prop
  | mul_ab (a : A) (b : B) :
      ByleenRel α β P (FreeMonoid.of (inlA a) * FreeMonoid.of (inrB b)) (FreeMonoid.of (P a b))
  | mul_as (a : A) (s : S) :
      ByleenRel α β P (FreeMonoid.of (inlA a) * FreeMonoid.of (inrS s))
        (FreeMonoid.of (inlA (α a s)))
  | mul_sb (s : S) (b : B) :
      ByleenRel α β P (FreeMonoid.of (inrS s) * FreeMonoid.of (inrB b))
        (FreeMonoid.of (inrB (β s b)))
  | mul_ss (s t : S) :
      ByleenRel α β P (FreeMonoid.of (inrS s) * FreeMonoid.of (inrS t))
        (FreeMonoid.of (inrS (s * t)))
  | one_s :
      ByleenRel α β P (FreeMonoid.of (inrS 1)) 1

/-- The monoid congruence on `FreeMonoid (ByleenAlphabet A B S)` generated by `ByleenRel α β P`. -/
def ByleenCon (α : A → S → A) (β : S → B → B) (P : A → B → ByleenAlphabet A B S) :
    Con (FreeMonoid (ByleenAlphabet A B S)) :=
  conGen (ByleenRel α β P)

lemma byleenCon_def (α : A → S → A) (β : S → B → B) (P : A → B → ByleenAlphabet A B S) :
    ByleenCon α β P = conGen (ByleenRel α β P) := by rfl

/-- **Definition 4.1**: The Byleen monoid $\mathcal{C}^1(S; \alpha, \beta; P)$ presented by
$\langle W \mid ab = p_{a, b},\; as = a \triangleright s,\; sb = s \triangleleft b,\;
st = s \cdot t,\; 1 = \epsilon \rangle$. -/
abbrev ByleenMonoid (α : A → S → A) (β : S → B → B) (P : A → B → ByleenAlphabet A B S) : Type _ :=
  (ByleenCon α β P).Quotient

variable {α : A → S → A} {β : S → B → B} {P : A → B → ByleenAlphabet A B S}

/-- The canonical quotient monoid homomorphism $W^\ast \to \mathcal{C}^1(S; \alpha, \beta; P)$. -/
def byleenMk : FreeMonoid (ByleenAlphabet A B S) →* ByleenMonoid α β P :=
  (ByleenCon α β P).mk'

lemma byleenMk_def :
    (byleenMk : FreeMonoid (ByleenAlphabet A B S) →* ByleenMonoid α β P) =
      (ByleenCon α β P).mk' := by rfl

theorem byleenMk_surjective :
    Function.Surjective (byleenMk : FreeMonoid (ByleenAlphabet A B S) →* ByleenMonoid α β P) :=
  (ByleenCon α β P).mk'_surjective

theorem byleenMk_eq_of_rel {u v : FreeMonoid (ByleenAlphabet A B S)}
    (h : ByleenRel α β P u v) :
    (byleenMk u : ByleenMonoid α β P) = byleenMk v :=
  (Con.eq (ByleenCon α β P)).mpr (ConGen.Rel.of u v h)

/-- Canonical embedding of generators $w \in W$ into $\mathcal{C}^1(S; \alpha, \beta; P)$. -/
def byleenOfW (w : ByleenAlphabet A B S) : ByleenMonoid α β P :=
  byleenMk (FreeMonoid.of w)

lemma byleenOfW_def (w : ByleenAlphabet A B S) :
    (byleenOfW w : ByleenMonoid α β P) = byleenMk (FreeMonoid.of w) := by rfl

@[simp, grind =] theorem byleenMk_of (w : ByleenAlphabet A B S) :
    (byleenMk (FreeMonoid.of w) : ByleenMonoid α β P) = byleenOfW w := by rfl

/-- Canonical embedding of $A$ into $\mathcal{C}^1(S; \alpha, \beta; P)$. -/
def byleenOfA (a : A) : ByleenMonoid α β P :=
  byleenOfW (inlA a)

lemma byleenOfA_def (a : A) :
    (byleenOfA a : ByleenMonoid α β P) = byleenOfW (inlA a) := by rfl

@[simp, grind =] theorem byleenOfW_inlA (a : A) :
    (byleenOfW (inlA a) : ByleenMonoid α β P) = byleenOfA a := by rfl

/-- Canonical embedding of $B$ into $\mathcal{C}^1(S; \alpha, \beta; P)$. -/
def byleenOfB (b : B) : ByleenMonoid α β P :=
  byleenOfW (inrB b)

lemma byleenOfB_def (b : B) :
    (byleenOfB b : ByleenMonoid α β P) = byleenOfW (inrB b) := by rfl

@[simp, grind =] theorem byleenOfW_inrB (b : B) :
    (byleenOfW (inrB b) : ByleenMonoid α β P) = byleenOfB b := by rfl

/-- Canonical monoid homomorphism $S \to \mathcal{C}^1(S; \alpha, \beta; P)$ induced by the
Cayley-table relations $st = s \cdot t$ and $1_S = \epsilon$. -/
def byleenOfS : S →* ByleenMonoid α β P where
  toFun s := byleenOfW (inrS s)
  map_one' := byleenMk_eq_of_rel ByleenRel.one_s
  map_mul' s t := (byleenMk_eq_of_rel (ByleenRel.mul_ss s t)).symm

@[simp, grind =] theorem byleenOfW_inrS (s : S) :
    (byleenOfW (inrS s) : ByleenMonoid α β P) = byleenOfS s := by rfl

/-- Defining relation $ab = p_{a, b}$ in $\mathcal{C}^1(S; \alpha, \beta; P)$. -/
theorem byleenOfA_mul_byleenOfB (a : A) (b : B) :
    (byleenOfA a : ByleenMonoid α β P) * byleenOfB b = byleenOfW (P a b) := by
  change byleenMk (FreeMonoid.of (inlA a) * FreeMonoid.of (inrB b)) =
    byleenMk (FreeMonoid.of (P a b))
  exact byleenMk_eq_of_rel (ByleenRel.mul_ab a b)

/-- Defining relation $as = a \triangleright s$ in $\mathcal{C}^1(S; \alpha, \beta; P)$. -/
@[simp, grind =] theorem byleenOfA_mul_byleenOfS (a : A) (s : S) :
    (byleenOfA a : ByleenMonoid α β P) * byleenOfS s = byleenOfA (α a s) := by
  change byleenMk (FreeMonoid.of (inlA a) * FreeMonoid.of (inrS s)) =
    byleenMk (FreeMonoid.of (inlA (α a s)))
  exact byleenMk_eq_of_rel (ByleenRel.mul_as a s)

/-- Defining relation $sb = s \triangleleft b$ in $\mathcal{C}^1(S; \alpha, \beta; P)$. -/
@[simp, grind =] theorem byleenOfS_mul_byleenOfB (s : S) (b : B) :
    (byleenOfS s : ByleenMonoid α β P) * byleenOfB b = byleenOfB (β s b) := by
  change byleenMk (FreeMonoid.of (inrS s) * FreeMonoid.of (inrB b)) =
    byleenMk (FreeMonoid.of (inrB (β s b)))
  exact byleenMk_eq_of_rel (ByleenRel.mul_sb s b)

/-- Defining relation $st = s \cdot t$ in $\mathcal{C}^1(S; \alpha, \beta; P)$. -/
theorem byleenOfS_mul_byleenOfS (s t : S) :
    (byleenOfS s : ByleenMonoid α β P) * byleenOfS t = byleenOfS (s * t) :=
  (map_mul byleenOfS s t).symm

/-- Defining relation $1_S = 1$ in $\mathcal{C}^1(S; \alpha, \beta; P)$. -/
@[simp, grind =] theorem byleenOfS_one :
    (byleenOfS (1 : S) : ByleenMonoid α β P) = 1 :=
  map_one byleenOfS

/-- Canonical monoid homomorphism $A^\ast \to \mathcal{C}^1(S; \alpha, \beta; P)$. -/
def byleenWordA : FreeMonoid A →* ByleenMonoid α β P :=
  FreeMonoid.lift byleenOfA

lemma byleenWordA_def :
    (byleenWordA : FreeMonoid A →* ByleenMonoid α β P) = FreeMonoid.lift byleenOfA := by rfl

@[simp, grind =] theorem byleenWordA_of (a : A) :
    (byleenWordA (FreeMonoid.of a) : ByleenMonoid α β P) = byleenOfA a := by rfl

/-- Canonical monoid homomorphism $B^\ast \to \mathcal{C}^1(S; \alpha, \beta; P)$. -/
def byleenWordB : FreeMonoid B →* ByleenMonoid α β P :=
  FreeMonoid.lift byleenOfB

lemma byleenWordB_def :
    (byleenWordB : FreeMonoid B →* ByleenMonoid α β P) = FreeMonoid.lift byleenOfB := by rfl

@[simp, grind =] theorem byleenWordB_of (b : B) :
    (byleenWordB (FreeMonoid.of b) : ByleenMonoid α β P) = byleenOfB b := by rfl

@[simp] theorem byleenMk_lift_ofW (w : FreeMonoid (ByleenAlphabet A B S)) :
    FreeMonoid.lift (byleenOfW (α := α) (β := β) (P := P)) w = byleenMk w := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul x w ih =>
    simp only [map_mul, FreeMonoid.lift_eval_of, ih, byleenMk_of]

/-- Normal-form triples $(v, s, u) \in B^\ast \times S \times A^\ast$ representing elements
$v s u \in \mathcal{C}^1(S; \alpha, \beta; P)$ (line 518). -/
@[ext]
structure ByleenNF (A B S : Type*) where
  /-- The left word factor $v \in B^\ast$. -/
  v : FreeMonoid B
  /-- The middle monoid factor $s \in S$. -/
  s : S
  /-- The right word factor $u \in A^\ast$. -/
  u : FreeMonoid A

/-- Evaluation of a normal-form triple $(v, s, u)$ as the product $v s u$ in
$\mathcal{C}^1(S; \alpha, \beta; P)$. -/
def ByleenNF.eval (x : ByleenNF A B S) : ByleenMonoid α β P :=
  byleenWordB x.v * byleenOfS x.s * byleenWordA x.u

@[simp, grind =] theorem ByleenNF.eval_mk (v : FreeMonoid B) (s : S) (u : FreeMonoid A) :
    (ByleenNF.mk v s u).eval (α := α) (β := β) (P := P) =
      byleenWordB v * byleenOfS s * byleenWordA u := by rfl

theorem ByleenNF.eval_one :
    (ByleenNF.mk (1 : FreeMonoid B) (1 : S) (1 : FreeMonoid A)).eval
      (α := α) (β := β) (P := P) = 1 := by
  simp [ByleenNF.eval]

/-- Right-multiplication step on a normal form $(v, s, u)$ with $u$ represented by its reversed
letter list `uRev = u.toList.reverse`. -/
def byleenStepRev (α : A → S → A) (β : S → B → B) (P : A → B → ByleenAlphabet A B S)
    (v : FreeMonoid B) (s : S) : List A → ByleenAlphabet A B S → ByleenNF A B S
  | [], Sum.inl a => ⟨v, s, FreeMonoid.of a⟩
  | [], Sum.inr (Sum.inl b) => ⟨v * FreeMonoid.of (β s b), 1, 1⟩
  | [], Sum.inr (Sum.inr t) => ⟨v, s * t, 1⟩
  | a :: uRev, Sum.inl a' =>
      ⟨v, s, FreeMonoid.ofList uRev.reverse * FreeMonoid.of a * FreeMonoid.of a'⟩
  | a :: uRev, Sum.inr (Sum.inl b) => byleenStepRev α β P v s uRev (P a b)
  | a :: uRev, Sum.inr (Sum.inr t) =>
      ⟨v, s, FreeMonoid.ofList uRev.reverse * FreeMonoid.of (α a t)⟩

/-- Right-multiplication of a normal-form triple `x : ByleenNF A B S` by a generator
`w : ByleenAlphabet A B S`. -/
def byleenStep (α : A → S → A) (β : S → B → B) (P : A → B → ByleenAlphabet A B S)
    (x : ByleenNF A B S) (w : ByleenAlphabet A B S) : ByleenNF A B S :=
  byleenStepRev α β P x.v x.s x.u.toList.reverse w

private lemma eval_byleenStepRev (v : FreeMonoid B) (s : S) (uRev : List A)
    (w : ByleenAlphabet A B S) :
    (byleenStepRev α β P v s uRev w).eval (α := α) (β := β) (P := P) =
      byleenWordB v * byleenOfS s * byleenWordA (FreeMonoid.ofList uRev.reverse) *
        byleenOfW w := by
  induction uRev generalizing w with
  | nil =>
    rcases w with a | (b | t)
    · simp [byleenStepRev]
    · simp [byleenStepRev, mul_assoc]
    · simp [byleenStepRev, mul_assoc]
  | cons a uRev ih =>
    rcases w with a' | (b | t)
    · simp [byleenStepRev, mul_assoc]
    · simp only [byleenStepRev, ih (P a b), ofList_reverse_cons, map_mul, byleenWordA_of,
        byleenOfW_inrB, ← byleenOfA_mul_byleenOfB, mul_assoc]
    · simp [byleenStepRev, mul_assoc]

/-- Right-stepping a normal form `x` by a generator `w` preserves evaluation in
$\mathcal{C}^1(S; \alpha, \beta; P)$. -/
@[simp] theorem ByleenNF.eval_byleenStep (x : ByleenNF A B S) (w : ByleenAlphabet A B S) :
    (byleenStep α β P x w).eval (α := α) (β := β) (P := P) = x.eval * byleenOfW w := by
  rcases x with ⟨v, s, u⟩
  simpa [byleenStep, ofList_toList_reverse] using eval_byleenStepRev v s u.toList.reverse w

/-- Folding `byleenStep` over a word `w : FreeMonoid (ByleenAlphabet A B S)`. -/
def byleenReduceWord (α : A → S → A) (β : S → B → B) (P : A → B → ByleenAlphabet A B S)
    (x : ByleenNF A B S) (w : FreeMonoid (ByleenAlphabet A B S)) : ByleenNF A B S :=
  w.toList.foldl (byleenStep α β P) x

@[simp] theorem byleenReduceWord_one (x : ByleenNF A B S) :
    byleenReduceWord α β P x 1 = x := by rfl

@[simp] theorem byleenReduceWord_of (x : ByleenNF A B S) (w : ByleenAlphabet A B S) :
    byleenReduceWord α β P x (FreeMonoid.of w) = byleenStep α β P x w := by rfl

@[simp] theorem byleenReduceWord_mul (x : ByleenNF A B S)
    (w₁ w₂ : FreeMonoid (ByleenAlphabet A B S)) :
    byleenReduceWord α β P x (w₁ * w₂) =
      byleenReduceWord α β P (byleenReduceWord α β P x w₁) w₂ :=
  List.foldl_append

@[simp] theorem ByleenNF.eval_byleenReduceWord (x : ByleenNF A B S)
    (w : FreeMonoid (ByleenAlphabet A B S)) :
    (byleenReduceWord α β P x w).eval (α := α) (β := β) (P := P) =
      x.eval * byleenMk w := by
  induction w using freeMonoid_recOn_snoc with
  | one => simp
  | snoc w a ih =>
    rw [byleenReduceWord_mul, byleenReduceWord_of, ByleenNF.eval_byleenStep, ih, map_mul,
      byleenMk_of, mul_assoc]

/-- **Normal-form decomposition in $\mathcal{C}^1(S; \alpha, \beta; P)$ (line 518)**:
Every element $t \in \mathcal{C}^1(S; \alpha, \beta; P)$ can be written in the form
$t = v s u$ with $v \in B^\ast$, $s \in S$, and $u \in A^\ast$. -/
theorem exists_byleen_normalForm (t : ByleenMonoid α β P) :
    ∃ (v : FreeMonoid B) (s : S) (u : FreeMonoid A),
      t = byleenWordB v * byleenOfS s * byleenWordA u := by
  obtain ⟨w, rfl⟩ := byleenMk_surjective (α := α) (β := β) (P := P) t
  let nf := byleenReduceWord α β P ⟨1, 1, 1⟩ w
  refine ⟨nf.v, nf.s, nf.u, ?_⟩
  have h := ByleenNF.eval_byleenReduceWord (α := α) (β := β) (P := P) ⟨1, 1, 1⟩ w
  rw [ByleenNF.eval_one, one_mul] at h
  exact h.symm

/-- Over a subsingleton monoid $S$ (e.g. the trivial group), any matrix $P$ is compatible with any
monoid actions $\alpha, \beta$. -/
theorem isCompatibleByleenMatrix_of_subsingleton [Subsingleton S]
    (hα : IsRightMonoidAction α) (hβ : IsLeftMonoidAction β) :
    IsCompatibleByleenMatrix α β P := by
  intro a s b
  rw [Subsingleton.elim s 1, hα.map_one, hβ.map_one]

private lemma byleenStep_inlA (x : ByleenNF A B S) (a : A) :
    byleenStep α β P x (inlA a) = ⟨x.v, x.s, x.u * FreeMonoid.of a⟩ := by
  rcases x with ⟨v, s, u⟩
  dsimp [byleenStep]
  rcases h : u.toList.reverse with _ | ⟨a₀, uRev⟩
  · have hu : u = 1 := by
      have h1 := congrArg List.reverse h
      rw [List.reverse_reverse, List.reverse_nil] at h1
      exact FreeMonoid.ext h1
    simp [hu, byleenStepRev]
  · have hu : u = FreeMonoid.ofList uRev.reverse * FreeMonoid.of a₀ := by
      rw [← ofList_toList_reverse u, h, ofList_reverse_cons]
    simp [hu, byleenStepRev]

private lemma byleenReduceWord_eq_of_rel (hα : IsRightMonoidAction α) (hβ : IsLeftMonoidAction β)
    (hCompat : IsCompatibleByleenMatrix α β P) {w₁ w₂ : FreeMonoid (ByleenAlphabet A B S)}
    (h : ByleenRel α β P w₁ w₂) (x : ByleenNF A B S) :
    byleenReduceWord α β P x w₁ = byleenReduceWord α β P x w₂ := by
  rcases h with ⟨a, b⟩ | ⟨a, s⟩ | ⟨s, b⟩ | ⟨s, t⟩ | _
  · change byleenStep α β P (byleenStep α β P x (inlA a)) (inrB b) =
      byleenStep α β P x (P a b)
    rw [byleenStep_inlA]
    change byleenStepRev α β P x.v x.s (x.u * FreeMonoid.of a).toList.reverse (inrB b) =
      byleenStepRev α β P x.v x.s x.u.toList.reverse (P a b)
    rw [toList_reverse_mul_of, byleenStepRev]
  · change byleenStep α β P (byleenStep α β P x (inlA a)) (inrS s) =
      byleenStep α β P x (inlA (α a s))
    rw [byleenStep_inlA, byleenStep_inlA]
    change byleenStepRev α β P x.v x.s (x.u * FreeMonoid.of a).toList.reverse (inrS s) = _
    rw [toList_reverse_mul_of, byleenStepRev, ofList_toList_reverse]
  · change byleenStep α β P (byleenStep α β P x (inrS s)) (inrB b) =
      byleenStep α β P x (inrB (β s b))
    rcases x with ⟨v, s₀, u⟩
    dsimp [byleenStep]
    rcases h : u.toList.reverse with _ | ⟨a, uRev⟩
    · simp [byleenStepRev, hβ.map_mul]
    · simp only [byleenStepRev, toList_reverse_mul_of, List.reverse_reverse, hCompat a s b]
  · change byleenStep α β P (byleenStep α β P x (inrS s)) (inrS t) =
      byleenStep α β P x (inrS (s * t))
    rcases x with ⟨v, s₀, u⟩
    dsimp [byleenStep]
    rcases h : u.toList.reverse with _ | ⟨a, uRev⟩
    · simp [byleenStepRev, mul_assoc]
    · simp [byleenStepRev, hα.map_mul]
  · change byleenStep α β P x (inrS 1) = x
    rcases x with ⟨v, s₀, u⟩
    dsimp [byleenStep]
    rcases h : u.toList.reverse with _ | ⟨a, uRev⟩
    · have hu : u = 1 := by
        have h1 := congrArg List.reverse h
        rw [List.reverse_reverse, List.reverse_nil] at h1
        exact FreeMonoid.ext h1
      simp [hu, byleenStepRev]
    · have hu : u = FreeMonoid.ofList uRev.reverse * FreeMonoid.of a := by
        rw [← ofList_toList_reverse u, h, ofList_reverse_cons]
      simp [byleenStepRev, hα.map_one, ← hu]

private lemma byleenReduceWord_eq_of_con (hα : IsRightMonoidAction α) (hβ : IsLeftMonoidAction β)
    (hCompat : IsCompatibleByleenMatrix α β P) {w₁ w₂ : FreeMonoid (ByleenAlphabet A B S)}
    (h : ByleenCon α β P w₁ w₂) :
    ∀ x : ByleenNF A B S, byleenReduceWord α β P x w₁ = byleenReduceWord α β P x w₂ := by
  induction h with
  | of _ _ hrel => exact byleenReduceWord_eq_of_rel hα hβ hCompat hrel
  | refl _ => exact fun _ ↦ rfl
  | symm _ ih => exact fun x ↦ (ih x).symm
  | trans _ _ ih₁ ih₂ => exact fun x ↦ (ih₁ x).trans (ih₂ x)
  | mul _ _ ih₁ ih₂ =>
    intro x
    rw [byleenReduceWord_mul, ih₁ x, ih₂, ← byleenReduceWord_mul]

/-- Canonical normal-form extraction $\mathcal{C}^1(S; \alpha, \beta; P) \to
B^\ast \times S \times A^\ast$. -/
def byleenToNF (hα : IsRightMonoidAction α) (hβ : IsLeftMonoidAction β)
    (hCompat : IsCompatibleByleenMatrix α β P) (t : ByleenMonoid α β P) : ByleenNF A B S :=
  (ByleenCon α β P).liftOn t (byleenReduceWord α β P ⟨1, 1, 1⟩)
    (fun _ _ h ↦ byleenReduceWord_eq_of_con hα hβ hCompat h ⟨1, 1, 1⟩)

@[simp] theorem byleenToNF_byleenMk (hα : IsRightMonoidAction α) (hβ : IsLeftMonoidAction β)
    (hCompat : IsCompatibleByleenMatrix α β P) (w : FreeMonoid (ByleenAlphabet A B S)) :
    byleenToNF hα hβ hCompat (byleenMk w) = byleenReduceWord α β P ⟨1, 1, 1⟩ w := by rfl

@[simp] theorem ByleenNF.eval_byleenToNF (hα : IsRightMonoidAction α) (hβ : IsLeftMonoidAction β)
    (hCompat : IsCompatibleByleenMatrix α β P) (t : ByleenMonoid α β P) :
    (byleenToNF hα hβ hCompat t).eval = t := by
  obtain ⟨w, rfl⟩ := byleenMk_surjective (α := α) (β := β) (P := P) t
  simp [byleenToNF_byleenMk]

private lemma byleenToNF_byleenWordB (hα : IsRightMonoidAction α) (hβ : IsLeftMonoidAction β)
    (hCompat : IsCompatibleByleenMatrix α β P) (v : FreeMonoid B) :
    byleenToNF hα hβ hCompat (byleenWordB v) = ⟨v, 1, 1⟩ := by
  induction v using freeMonoid_recOn_snoc with
  | one => rfl
  | snoc v b ih =>
    rw [map_mul, byleenWordB_of]
    obtain ⟨w, hw⟩ := byleenMk_surjective (α := α) (β := β) (P := P) (byleenWordB v)
    rw [← hw] at ih ⊢
    change byleenToNF hα hβ hCompat (byleenMk (w * FreeMonoid.of (inrB b))) =
      ⟨v * FreeMonoid.of b, 1, 1⟩
    rw [byleenToNF_byleenMk, byleenReduceWord_mul, byleenReduceWord_of,
      ← byleenToNF_byleenMk hα hβ hCompat w, ih]
    simp [byleenStep, byleenStepRev, hβ.map_one]

private lemma byleenToNF_byleenWordB_mul_byleenOfS (hα : IsRightMonoidAction α)
    (hβ : IsLeftMonoidAction β) (hCompat : IsCompatibleByleenMatrix α β P)
    (v : FreeMonoid B) (s : S) :
    byleenToNF hα hβ hCompat (byleenWordB v * byleenOfS s) = ⟨v, s, 1⟩ := by
  obtain ⟨w, hw⟩ := byleenMk_surjective (α := α) (β := β) (P := P) (byleenWordB v)
  have ih := byleenToNF_byleenWordB (P := P) hα hβ hCompat v
  rw [← hw] at ih ⊢
  change byleenToNF hα hβ hCompat (byleenMk (w * FreeMonoid.of (inrS s))) = ⟨v, s, 1⟩
  rw [byleenToNF_byleenMk, byleenReduceWord_mul, byleenReduceWord_of,
    ← byleenToNF_byleenMk hα hβ hCompat w, ih]
  simp [byleenStep, byleenStepRev]

/-- **Byleen's Unique Normal Form Theorem (line 518)**:
The normal form of $v s u \in \mathcal{C}^1(S; \alpha, \beta; P)$ is uniquely $(v, s, u)$. -/
@[simp] theorem byleenToNF_eval (hα : IsRightMonoidAction α) (hβ : IsLeftMonoidAction β)
    (hCompat : IsCompatibleByleenMatrix α β P) (v : FreeMonoid B) (s : S) (u : FreeMonoid A) :
    byleenToNF hα hβ hCompat (byleenWordB v * byleenOfS s * byleenWordA u) = ⟨v, s, u⟩ := by
  induction u using freeMonoid_recOn_snoc with
  | one =>
    simpa using byleenToNF_byleenWordB_mul_byleenOfS (P := P) hα hβ hCompat v s
  | snoc u a ih =>
    rw [map_mul, byleenWordA_of, ← mul_assoc]
    obtain ⟨w, hw⟩ := byleenMk_surjective (α := α) (β := β) (P := P)
      (byleenWordB v * byleenOfS s * byleenWordA u)
    rw [← hw] at ih ⊢
    change byleenToNF hα hβ hCompat (byleenMk (w * FreeMonoid.of (inlA a))) =
      ⟨v, s, u * FreeMonoid.of a⟩
    rw [byleenToNF_byleenMk, byleenReduceWord_mul, byleenReduceWord_of,
      ← byleenToNF_byleenMk hα hβ hCompat w, ih, byleenStep_inlA]

/-- **Byleen's Unique Normal Form Equivalence (line 518)**:
Under monoid actions $\alpha, \beta$ and compatibility of $P$, evaluation $(v, s, u) \mapsto v s u$
is a bijection `ByleenNF A B S ≃ ByleenMonoid α β P`. -/
def byleenNFEquiv (hα : IsRightMonoidAction α) (hβ : IsLeftMonoidAction β)
    (hCompat : IsCompatibleByleenMatrix α β P) :
    ByleenNF A B S ≃ ByleenMonoid α β P where
  toFun := ByleenNF.eval
  invFun := byleenToNF hα hβ hCompat
  left_inv x := by
    rcases x with ⟨v, s, u⟩
    exact byleenToNF_eval hα hβ hCompat v s u
  right_inv t := ByleenNF.eval_byleenToNF hα hβ hCompat t

theorem byleenWordA_injective (hα : IsRightMonoidAction α) (hβ : IsLeftMonoidAction β)
    (hCompat : IsCompatibleByleenMatrix α β P) :
    Function.Injective (byleenWordA : FreeMonoid A →* ByleenMonoid α β P) := by
  intro u₁ u₂ h
  have h1 := congrArg (fun t ↦ (byleenToNF hα hβ hCompat t).u)
    (show byleenWordB 1 * byleenOfS 1 * byleenWordA u₁ =
      byleenWordB 1 * byleenOfS 1 * byleenWordA u₂ by simpa using h)
  simpa only [byleenToNF_eval] using h1

theorem byleenWordB_injective (hα : IsRightMonoidAction α) (hβ : IsLeftMonoidAction β)
    (hCompat : IsCompatibleByleenMatrix α β P) :
    Function.Injective (byleenWordB : FreeMonoid B →* ByleenMonoid α β P) := by
  intro v₁ v₂ h
  have h1 := congrArg (fun t ↦ (byleenToNF hα hβ hCompat t).v)
    (show byleenWordB v₁ * byleenOfS 1 * byleenWordA 1 =
      byleenWordB v₂ * byleenOfS 1 * byleenWordA 1 by simpa using h)
  simpa only [byleenToNF_eval] using h1

end ByleenPresentation

/-! ### 3. Definition 4.2: 2-Transitive Matrices (lines 523–530) -/

section TwoTransitiveMatrix

variable {A B C : Type*}

/-- **Definition 4.2 (2-transitive matrix)**: An $A \times B$ matrix $P$ with entries in $C$ is
*2-transitive* if:
1. for every $a_1 \neq a_2 \in A$ and $c_1, c_2 \in C$ there exists $b \in B$ such that
   $p_{a_1, b} = c_1$ and $p_{a_2, b} = c_2$;
2. for every $b_1 \neq b_2 \in B$ and $c_1, c_2 \in C$ there exists $a \in A$ such that
   $p_{a, b_1} = c_1$ and $p_{a, b_2} = c_2$. -/
def IsTwoTransitiveMatrix (P : A → B → C) : Prop :=
  (∀ ⦃a₁ a₂ : A⦄, a₁ ≠ a₂ → ∀ c₁ c₂ : C, ∃ b : B, P a₁ b = c₁ ∧ P a₂ b = c₂) ∧
    (∀ ⦃b₁ b₂ : B⦄, b₁ ≠ b₂ → ∀ c₁ c₂ : C, ∃ a : A, P a b₁ = c₁ ∧ P a b₂ = c₂)

lemma isTwoTransitiveMatrix_def (P : A → B → C) :
    IsTwoTransitiveMatrix P =
      ((∀ ⦃a₁ a₂ : A⦄, a₁ ≠ a₂ → ∀ c₁ c₂ : C, ∃ b : B, P a₁ b = c₁ ∧ P a₂ b = c₂) ∧
        (∀ ⦃b₁ b₂ : B⦄, b₁ ≠ b₂ → ∀ c₁ c₂ : C, ∃ a : A, P a b₁ = c₁ ∧ P a b₂ = c₂)) := by rfl

@[simp, grind =] theorem isTwoTransitiveMatrix_iff {P : A → B → C} :
    IsTwoTransitiveMatrix P ↔
      (∀ ⦃a₁ a₂ : A⦄, a₁ ≠ a₂ → ∀ c₁ c₂ : C, ∃ b : B, P a₁ b = c₁ ∧ P a₂ b = c₂) ∧
        (∀ ⦃b₁ b₂ : B⦄, b₁ ≠ b₂ → ∀ c₁ c₂ : C, ∃ a : A, P a b₁ = c₁ ∧ P a b₂ = c₂) := Iff.rfl

theorem IsTwoTransitiveMatrix.exists_col_of_ne {P : A → B → C} (hP : IsTwoTransitiveMatrix P)
    {a₁ a₂ : A} (ha : a₁ ≠ a₂) (c₁ c₂ : C) : ∃ b : B, P a₁ b = c₁ ∧ P a₂ b = c₂ :=
  (isTwoTransitiveMatrix_iff.mp hP).1 ha c₁ c₂

theorem IsTwoTransitiveMatrix.exists_row_of_ne {P : A → B → C} (hP : IsTwoTransitiveMatrix P)
    {b₁ b₂ : B} (hb : b₁ ≠ b₂) (c₁ c₂ : C) : ∃ a : A, P a b₁ = c₁ ∧ P a b₂ = c₂ :=
  (isTwoTransitiveMatrix_iff.mp hP).2 hb c₁ c₂

theorem IsTwoTransitiveMatrix.swap {P : A → B → C} (hP : IsTwoTransitiveMatrix P) :
    IsTwoTransitiveMatrix (Function.swap P) :=
  ⟨fun _ _ h c₁ c₂ ↦ hP.exists_row_of_ne h c₁ c₂,
   fun _ _ h c₁ c₂ ↦ hP.exists_col_of_ne h c₁ c₂⟩

/-- Single-row surjectivity of a 2-transitive matrix when $A$ has at least two elements. -/
theorem IsTwoTransitiveMatrix.exists_col [Nontrivial A] {P : A → B → C}
    (hP : IsTwoTransitiveMatrix P) (a : A) (c : C) : ∃ b : B, P a b = c := by
  obtain ⟨a', ha'⟩ := exists_ne a
  obtain ⟨b, hb, _⟩ := hP.exists_col_of_ne ha'.symm c c
  exact ⟨b, hb⟩

/-- Single-column surjectivity of a 2-transitive matrix when $B$ has at least two elements. -/
theorem IsTwoTransitiveMatrix.exists_row [Nontrivial B] {P : A → B → C}
    (hP : IsTwoTransitiveMatrix P) (b : B) (c : C) : ∃ a : A, P a b = c := by
  obtain ⟨b', hb'⟩ := exists_ne b
  obtain ⟨a, ha, _⟩ := hP.exists_row_of_ne hb'.symm c c
  exact ⟨a, ha⟩

/-- Any prescribed entry $P(a, b) = c$ can be realized by a column $b \neq b_0$ when $A$ and $C$
are nontrivial. -/
theorem IsTwoTransitiveMatrix.exists_col_ne [Nontrivial A] [Nontrivial C] {P : A → B → C}
    (hP : IsTwoTransitiveMatrix P) (a : A) (c : C) (b₀ : B) :
    ∃ b : B, b ≠ b₀ ∧ P a b = c := by
  obtain ⟨a', ha'⟩ := exists_ne a
  obtain ⟨c', hc'⟩ := exists_ne (P a' b₀)
  obtain ⟨b, hb₁, hb₂⟩ := hP.exists_col_of_ne ha'.symm c c'
  refine ⟨b, ?_, hb₁⟩
  rintro rfl
  exact hc' hb₂.symm

/-- Any prescribed entry $P(a, b) = c$ can be realized by a row $a \neq a_0$ when $B$ and $C$
are nontrivial. -/
theorem IsTwoTransitiveMatrix.exists_row_ne [Nontrivial B] [Nontrivial C] {P : A → B → C}
    (hP : IsTwoTransitiveMatrix P) (b : B) (c : C) (a₀ : A) :
    ∃ a : A, a ≠ a₀ ∧ P a b = c := by
  obtain ⟨b', hb'⟩ := exists_ne b
  obtain ⟨c', hc'⟩ := exists_ne (P a₀ b')
  obtain ⟨a, ha₁, ha₂⟩ := hP.exists_row_of_ne hb'.symm c c'
  refine ⟨a, ?_, ha₁⟩
  rintro rfl
  exact hc' ha₂.symm

end TwoTransitiveMatrix

/-! ### 4. Claims 1–6 of Theorem 4.3 (`\label{1}` through `\label{6}`, lines 553–632) -/

section Theorem43Claims

private lemma freeMonoid_eq_one_or_snoc {X : Type*} (w : FreeMonoid X) :
    w = 1 ∨ ∃ (w' : FreeMonoid X) (x : X),
      w = w' * FreeMonoid.of x ∧ w.toList.length = w'.toList.length + 1 := by
  rcases w with ⟨l⟩
  rcases l.eq_nil_or_concat with rfl | ⟨l', x, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨FreeMonoid.ofList l', x, ?_, by simp⟩
    rw [List.concat_eq_append]
    rfl

private lemma freeMonoid_eq_one_or_cons {X : Type*} (w : FreeMonoid X) :
    w = 1 ∨ ∃ (x : X) (w' : FreeMonoid X),
      w = FreeMonoid.of x * w' ∧ w.toList.length = w'.toList.length + 1 := by
  rcases w with ⟨_ | ⟨x, l'⟩⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨x, FreeMonoid.ofList l', rfl, by simp⟩

variable {A B S : Type*} [Monoid S]
variable {α : A → S → A} {β : S → B → B} {P : A → B → ByleenAlphabet A B S}

/-- For every $u \in A^\ast$, there exists $v \in B^\ast$ such that $u v = 1$ in
$\mathcal{C}^1(S; \alpha, \beta; P)$ (proof of Claim 1, lines 560–564). -/
theorem exists_byleenWordB_right_inv [Nontrivial A] (hP : IsTwoTransitiveMatrix P)
    (u : FreeMonoid A) :
    ∃ v : FreeMonoid B, (byleenWordA u : ByleenMonoid α β P) * byleenWordB v = 1 := by
  induction u using FreeMonoid.inductionOn' with
  | one => exact ⟨1, by simp⟩
  | of_mul a u ih =>
    obtain ⟨v', hv'⟩ := ih
    obtain ⟨b, hb⟩ := hP.exists_col a (inrS 1)
    refine ⟨v' * FreeMonoid.of b, ?_⟩
    calc
      (byleenWordA (FreeMonoid.of a * u) : ByleenMonoid α β P) *
          byleenWordB (v' * FreeMonoid.of b)
        = byleenOfA a * (byleenWordA u * byleenWordB v') * byleenOfB b := by
            simp [map_mul, mul_assoc]
      _ = byleenOfA a * byleenOfB b := by rw [hv', mul_one]
      _ = 1 := by rw [byleenOfA_mul_byleenOfB, hb, byleenOfW_inrS, byleenOfS_one]

/-- **Theorem 4.3, Claim 1 (`\label{1}`, lines 553–565)**:
For every $u \in A^\ast$, there exists $d \in \mathcal{C}^1(S; \alpha, \beta; P)$ (so
$\lambda = (d, d) \in \Delta$) such that $(1, 1) = (u, u)\lambda$. -/
theorem byleen_claim1 [Nontrivial A] (hP : IsTwoTransitiveMatrix P) (u : FreeMonoid A) :
    ∃ d : ByleenMonoid α β P,
      ((1 : ByleenMonoid α β P), (1 : ByleenMonoid α β P)) =
        (byleenWordA u, byleenWordA u) * (d, d) := by
  obtain ⟨v, hv⟩ := exists_byleenWordB_right_inv (α := α) (β := β) hP u
  exact ⟨byleenWordB v, Prod.ext hv.symm hv.symm⟩

private lemma byleen_claim2_aux [Nontrivial A] (hP : IsTwoTransitiveMatrix P) (n : ℕ) :
    ∀ {u x : FreeMonoid A}, u.toList.length + x.toList.length ≤ n → u ≠ x →
      ∃ (d : ByleenMonoid α β P) (p : FreeMonoid A),
        p ≠ 1 ∧
          (((1 : ByleenMonoid α β P), byleenWordA p) = (byleenWordA u, byleenWordA x) * (d, d) ∨
           (byleenWordA p, (1 : ByleenMonoid α β P)) =
             (byleenWordA u, byleenWordA x) * (d, d)) := by
  induction n with
  | zero =>
    intro u x hlen hux
    rcases freeMonoid_eq_one_or_snoc u with rfl | ⟨_, _, _, hlen_u⟩
    · exact ⟨1, x, hux.symm, Or.inl (by simp)⟩
    · omega
  | succ n ih =>
    intro u x hlen hux
    rcases freeMonoid_eq_one_or_snoc u with rfl | ⟨u', a, rfl, hlen_u⟩
    · exact ⟨1, x, hux.symm, Or.inl (by simp)⟩
    · rcases freeMonoid_eq_one_or_snoc x with rfl | ⟨x', a', rfl, hlen_x⟩
      · exact ⟨1, u' * FreeMonoid.of a, hux, Or.inr (by simp)⟩
      · by_cases ha : a = a'
        · subst ha
          have hu'x' : u' ≠ x' := fun h ↦ hux (congrArg (· * FreeMonoid.of a) h)
          obtain ⟨b, hb⟩ := hP.exists_col a (inrS 1)
          have hab : (byleenOfA a : ByleenMonoid α β P) * byleenOfB b = 1 := by
            rw [byleenOfA_mul_byleenOfB, hb, byleenOfW_inrS, byleenOfS_one]
          obtain ⟨d', p, hp, hEq⟩ := ih (by omega) hu'x'
          refine ⟨byleenOfB b * d', p, hp, ?_⟩
          have hmul (w : FreeMonoid A) :
              (byleenWordA (w * FreeMonoid.of a) : ByleenMonoid α β P) *
                (byleenOfB b * d') = byleenWordA w * d' := by
            calc
              (byleenWordA (w * FreeMonoid.of a) : ByleenMonoid α β P) * (byleenOfB b * d')
                = byleenWordA w * (byleenOfA a * byleenOfB b) * d' := by
                    simp [map_mul, mul_assoc]
              _ = byleenWordA w * d' := by rw [hab, mul_one]
          simpa only [Prod.mk_mul_mk, hmul] using hEq
        · by_cases hle : (x' * FreeMonoid.of a').toList.length ≤
              (u' * FreeMonoid.of a).toList.length
          · obtain ⟨b, hba, hba'⟩ := hP.exists_col_of_ne ha (inlA a) (inrS 1)
            have hu_b : (byleenWordA (u' * FreeMonoid.of a) : ByleenMonoid α β P) *
                byleenOfB b = byleenWordA (u' * FreeMonoid.of a) := by
              calc
                (byleenWordA (u' * FreeMonoid.of a) : ByleenMonoid α β P) * byleenOfB b
                  = byleenWordA u' * (byleenOfA a * byleenOfB b) := by
                      simp [map_mul, mul_assoc]
                _ = byleenWordA (u' * FreeMonoid.of a) := by
                      rw [byleenOfA_mul_byleenOfB, hba, byleenOfW_inlA, map_mul, byleenWordA_of]
            have hx_b : (byleenWordA (x' * FreeMonoid.of a') : ByleenMonoid α β P) *
                byleenOfB b = byleenWordA x' := by
              calc
                (byleenWordA (x' * FreeMonoid.of a') : ByleenMonoid α β P) * byleenOfB b
                  = byleenWordA x' * (byleenOfA a' * byleenOfB b) := by
                      simp [map_mul, mul_assoc]
                _ = byleenWordA x' := by
                      rw [byleenOfA_mul_byleenOfB, hba', byleenOfW_inrS, byleenOfS_one, mul_one]
            have hux' : u' * FreeMonoid.of a ≠ x' := by
              intro hEq
              have h1 := congrArg (fun w ↦ w.toList.length) hEq
              omega
            obtain ⟨d', p, hp, hEq⟩ := ih (by omega) hux'
            refine ⟨byleenOfB b * d', p, hp, ?_⟩
            simpa only [Prod.mk_mul_mk, ← mul_assoc, hu_b, hx_b] using hEq
          · obtain ⟨b, hba, hba'⟩ := hP.exists_col_of_ne ha (inrS 1) (inlA a')
            have hu_b : (byleenWordA (u' * FreeMonoid.of a) : ByleenMonoid α β P) *
                byleenOfB b = byleenWordA u' := by
              calc
                (byleenWordA (u' * FreeMonoid.of a) : ByleenMonoid α β P) * byleenOfB b
                  = byleenWordA u' * (byleenOfA a * byleenOfB b) := by
                      simp [map_mul, mul_assoc]
                _ = byleenWordA u' := by
                      rw [byleenOfA_mul_byleenOfB, hba, byleenOfW_inrS, byleenOfS_one, mul_one]
            have hx_b : (byleenWordA (x' * FreeMonoid.of a') : ByleenMonoid α β P) *
                byleenOfB b = byleenWordA (x' * FreeMonoid.of a') := by
              calc
                (byleenWordA (x' * FreeMonoid.of a') : ByleenMonoid α β P) * byleenOfB b
                  = byleenWordA x' * (byleenOfA a' * byleenOfB b) := by
                      simp [map_mul, mul_assoc]
                _ = byleenWordA (x' * FreeMonoid.of a') := by
                      rw [byleenOfA_mul_byleenOfB, hba', byleenOfW_inlA, map_mul, byleenWordA_of]
            have hu'x : u' ≠ x' * FreeMonoid.of a' := by
              intro hEq
              have h1 := congrArg (fun w ↦ w.toList.length) hEq
              omega
            obtain ⟨d', p, hp, hEq⟩ := ih (by omega) hu'x
            refine ⟨byleenOfB b * d', p, hp, ?_⟩
            simpa only [Prod.mk_mul_mk, ← mul_assoc, hu_b, hx_b] using hEq

/-- **Theorem 4.3, Claim 2 (`\label{2}`, lines 567–591)**:
Let $u, x \in A^\ast$ be distinct. Then there exist $d \in \mathcal{C}^1(S; \alpha, \beta; P)$
(so $\lambda = (d, d) \in \Delta$) and $\epsilon \neq p \in A^\ast$ such that
$(1, p) = (u, x)\lambda$ or $(p, 1) = (u, x)\lambda$. -/
theorem byleen_claim2 [Nontrivial A] (hP : IsTwoTransitiveMatrix P)
    {u x : FreeMonoid A} (hux : u ≠ x) :
    ∃ (d : ByleenMonoid α β P) (p : FreeMonoid A),
      p ≠ 1 ∧
        (((1 : ByleenMonoid α β P), byleenWordA p) = (byleenWordA u, byleenWordA x) * (d, d) ∨
         (byleenWordA p, (1 : ByleenMonoid α β P)) = (byleenWordA u, byleenWordA x) * (d, d)) :=
  byleen_claim2_aux hP (u.toList.length + x.toList.length) le_rfl hux

/-- For any $p \in A^\ast$ and $b_0 \in B$, there exists $b \in B$ such that $p b = b_0$ in
$\mathcal{C}^1(S; \alpha, \beta; P)$. -/
theorem exists_byleenOfB_right_reduce [Nontrivial A] (hP : IsTwoTransitiveMatrix P)
    (p : FreeMonoid A) (b₀ : B) :
    ∃ b : B, (byleenWordA p : ByleenMonoid α β P) * byleenOfB b = byleenOfB b₀ := by
  induction p using FreeMonoid.inductionOn' generalizing b₀ with
  | one => exact ⟨b₀, by simp⟩
  | of_mul a p ih =>
    obtain ⟨b₁, hb₁⟩ := hP.exists_col a (inrB b₀)
    obtain ⟨b, hb⟩ := ih b₁
    refine ⟨b, ?_⟩
    calc
      (byleenWordA (FreeMonoid.of a * p) : ByleenMonoid α β P) * byleenOfB b
        = byleenOfA a * (byleenWordA p * byleenOfB b) := by simp [map_mul, mul_assoc]
      _ = byleenOfA a * byleenOfB b₁ := by rw [hb]
      _ = byleenOfB b₀ := by rw [byleenOfA_mul_byleenOfB, hb₁, byleenOfW_inrB]

/-- For any nonempty $p \in A^\ast$ ($p \neq 1$) and $b_0 \in B$, there exists $b_n \in B$ with
$b_n \neq b_0$ such that $p b_n = b_0$ in $\mathcal{C}^1(S; \alpha, \beta; P)$ (line 604). -/
theorem exists_byleenOfB_ne_right_reduce [Nontrivial A] (hP : IsTwoTransitiveMatrix P)
    {p : FreeMonoid A} (hp : p ≠ 1) (b₀ : B) :
    ∃ b : B, b ≠ b₀ ∧ (byleenWordA p : ByleenMonoid α β P) * byleenOfB b = byleenOfB b₀ := by
  rcases freeMonoid_eq_one_or_snoc p with rfl | ⟨p', a, rfl, _⟩
  · exact (hp rfl).elim
  · have : Nontrivial (ByleenAlphabet A B S) := nontrivial_byleenAlphabet
    obtain ⟨b', hb'⟩ := exists_byleenOfB_right_reduce (α := α) (β := β) hP p' b₀
    obtain ⟨b, hne, hb⟩ := hP.exists_col_ne a (inrB b') b₀
    refine ⟨b, hne, ?_⟩
    calc
      (byleenWordA (p' * FreeMonoid.of a) : ByleenMonoid α β P) * byleenOfB b
        = byleenWordA p' * (byleenOfA a * byleenOfB b) := by simp [map_mul, mul_assoc]
      _ = byleenWordA p' * byleenOfB b' := by rw [byleenOfA_mul_byleenOfB, hb, byleenOfW_inrB]
      _ = byleenOfB b₀ := hb'

/-- **Theorem 4.3, Claim 3 (`\label{3}`, lines 595–610)**:
Let $u, x \in A^\ast$ with $u \neq x$ and $w_1, w_2 \in W$. Then there exist
$d_1, d_2 \in \mathcal{C}^1(S; \alpha, \beta; P)$ (so $\lambda = (d_1, d_1), \mu = (d_2, d_2) \in
\Delta$) such that $(w_1, w_2) = \mu (u, x) \lambda$. -/
theorem byleen_claim3 [Nontrivial A] [Nonempty B] (hP : IsTwoTransitiveMatrix P)
    {u x : FreeMonoid A} (hux : u ≠ x) (w₁ w₂ : ByleenAlphabet A B S) :
    ∃ d₁ d₂ : ByleenMonoid α β P,
      ((byleenOfW w₁ : ByleenMonoid α β P), (byleenOfW w₂ : ByleenMonoid α β P)) =
        (d₂, d₂) * (byleenWordA u, byleenWordA x) * (d₁, d₁) := by
  obtain ⟨d', p, hp, hcase⟩ := byleen_claim2 (α := α) (β := β) hP hux
  let b₀ : B := Classical.arbitrary B
  obtain ⟨b_n, hne, hpb⟩ := exists_byleenOfB_ne_right_reduce (α := α) (β := β) hP hp b₀
  rcases hcase with h1 | h2
  · obtain ⟨a, ha₁, ha₂⟩ := hP.exists_row_of_ne hne w₁ w₂
    refine ⟨d' * byleenOfB b_n, byleenOfA a, ?_⟩
    have huxd : ((byleenWordA u : ByleenMonoid α β P), byleenWordA x) * (d', d') =
        (1, byleenWordA p) := h1.symm
    calc
      ((byleenOfW w₁ : ByleenMonoid α β P), (byleenOfW w₂ : ByleenMonoid α β P))
        = (byleenOfA a * byleenOfB b_n, byleenOfA a * (byleenWordA p * byleenOfB b_n)) := by
            rw [hpb, byleenOfA_mul_byleenOfB, byleenOfA_mul_byleenOfB, ha₁, ha₂]
      _ = (byleenOfA a, byleenOfA a) * ((1, byleenWordA p) * (byleenOfB b_n, byleenOfB b_n)) := by
            ext <;> simp
      _ = (byleenOfA a, byleenOfA a) * (byleenWordA u, byleenWordA x) *
            (d' * byleenOfB b_n, d' * byleenOfB b_n) := by
            rw [← huxd]
            ext <;> simp [mul_assoc]
  · obtain ⟨a, ha₁, ha₂⟩ := hP.exists_row_of_ne hne w₂ w₁
    refine ⟨d' * byleenOfB b_n, byleenOfA a, ?_⟩
    have huxd : ((byleenWordA u : ByleenMonoid α β P), byleenWordA x) * (d', d') =
        (byleenWordA p, 1) := h2.symm
    calc
      ((byleenOfW w₁ : ByleenMonoid α β P), (byleenOfW w₂ : ByleenMonoid α β P))
        = (byleenOfA a * (byleenWordA p * byleenOfB b_n), byleenOfA a * byleenOfB b_n) := by
            rw [hpb, byleenOfA_mul_byleenOfB, byleenOfA_mul_byleenOfB, ha₁, ha₂]
      _ = (byleenOfA a, byleenOfA a) * ((byleenWordA p, 1) * (byleenOfB b_n, byleenOfB b_n)) := by
            ext <;> simp
      _ = (byleenOfA a, byleenOfA a) * (byleenWordA u, byleenWordA x) *
            (d' * byleenOfB b_n, d' * byleenOfB b_n) := by
            rw [← huxd]
            ext <;> simp [mul_assoc]

/-- For every $v \in B^\ast$, there exists $u \in A^\ast$ such that $u v = 1$ in
$\mathcal{C}^1(S; \alpha, \beta; P)$ (Claim 4, line 619). -/
theorem exists_byleenWordA_left_inv [Nontrivial B] (hP : IsTwoTransitiveMatrix P)
    (v : FreeMonoid B) :
    ∃ u : FreeMonoid A, (byleenWordA u : ByleenMonoid α β P) * byleenWordB v = 1 := by
  induction v using FreeMonoid.inductionOn' with
  | one => exact ⟨1, by simp⟩
  | of_mul b v ih =>
    obtain ⟨u', hu'⟩ := ih
    obtain ⟨a, ha⟩ := hP.exists_row b (inrS 1)
    refine ⟨u' * FreeMonoid.of a, ?_⟩
    calc
      (byleenWordA (u' * FreeMonoid.of a) : ByleenMonoid α β P) *
          byleenWordB (FreeMonoid.of b * v)
        = byleenWordA u' * (byleenOfA a * byleenOfB b) * byleenWordB v := by
            simp [map_mul, mul_assoc]
      _ = byleenWordA u' * byleenWordB v := by
            rw [byleenOfA_mul_byleenOfB, ha, byleenOfW_inrS, byleenOfS_one, mul_one]
      _ = 1 := hu'

/-- **Theorem 4.3, Claim 4 (`\label{4}`, lines 617–620)**:
For every $v \in B^\ast$, there exists $d \in \mathcal{C}^1(S; \alpha, \beta; P)$ (so
$\mu = (d, d) \in \Delta$) such that $(1, 1) = \mu (v, v)$. -/
theorem byleen_claim4 [Nontrivial B] (hP : IsTwoTransitiveMatrix P) (v : FreeMonoid B) :
    ∃ d : ByleenMonoid α β P,
      ((1 : ByleenMonoid α β P), (1 : ByleenMonoid α β P)) =
        (d, d) * (byleenWordB v, byleenWordB v) := by
  obtain ⟨u, hu⟩ := exists_byleenWordA_left_inv (α := α) (β := β) hP v
  exact ⟨byleenWordA u, Prod.ext hu.symm hu.symm⟩

private lemma byleen_claim5_aux [Nontrivial B] (hP : IsTwoTransitiveMatrix P) (n : ℕ) :
    ∀ {v y : FreeMonoid B}, v.toList.length + y.toList.length ≤ n → v ≠ y →
      ∃ (d : ByleenMonoid α β P) (q : FreeMonoid B),
        q ≠ 1 ∧
          (((1 : ByleenMonoid α β P), byleenWordB q) = (d, d) * (byleenWordB v, byleenWordB y) ∨
           (byleenWordB q, (1 : ByleenMonoid α β P)) =
             (d, d) * (byleenWordB v, byleenWordB y)) := by
  induction n with
  | zero =>
    intro v y hlen hvy
    rcases freeMonoid_eq_one_or_cons v with rfl | ⟨_, _, _, hlen_v⟩
    · exact ⟨1, y, hvy.symm, Or.inl (by simp)⟩
    · omega
  | succ n ih =>
    intro v y hlen hvy
    rcases freeMonoid_eq_one_or_cons v with rfl | ⟨b, v', rfl, hlen_v⟩
    · exact ⟨1, y, hvy.symm, Or.inl (by simp)⟩
    · rcases freeMonoid_eq_one_or_cons y with rfl | ⟨b', y', rfl, hlen_y⟩
      · exact ⟨1, FreeMonoid.of b * v', hvy, Or.inr (by simp)⟩
      · by_cases hb : b = b'
        · subst hb
          have hv'y' : v' ≠ y' := fun h ↦ hvy (congrArg (FreeMonoid.of b * ·) h)
          obtain ⟨a, ha⟩ := hP.exists_row b (inrS 1)
          have hab : (byleenOfA a : ByleenMonoid α β P) * byleenOfB b = 1 := by
            rw [byleenOfA_mul_byleenOfB, ha, byleenOfW_inrS, byleenOfS_one]
          obtain ⟨d', q, hq, hEq⟩ := ih (by omega) hv'y'
          refine ⟨d' * byleenOfA a, q, hq, ?_⟩
          have hmul (w : FreeMonoid B) :
              (d' * byleenOfA a : ByleenMonoid α β P) *
                byleenWordB (FreeMonoid.of b * w) = d' * byleenWordB w := by
            calc
              (d' * byleenOfA a : ByleenMonoid α β P) * byleenWordB (FreeMonoid.of b * w)
                = d' * (byleenOfA a * byleenOfB b) * byleenWordB w := by
                    simp [map_mul, mul_assoc]
              _ = d' * byleenWordB w := by rw [hab, mul_one]
          simpa only [Prod.mk_mul_mk, hmul] using hEq
        · by_cases hle : (FreeMonoid.of b' * y').toList.length ≤
              (FreeMonoid.of b * v').toList.length
          · obtain ⟨a, hab, hab'⟩ := hP.exists_row_of_ne hb (inrB b) (inrS 1)
            have ha_v : (byleenOfA a : ByleenMonoid α β P) *
                byleenWordB (FreeMonoid.of b * v') =
                byleenWordB (FreeMonoid.of b * v') := by
              calc
                (byleenOfA a : ByleenMonoid α β P) * byleenWordB (FreeMonoid.of b * v')
                  = (byleenOfA a * byleenOfB b) * byleenWordB v' := by
                      simp [map_mul, ← mul_assoc]
                _ = byleenWordB (FreeMonoid.of b * v') := by
                      rw [byleenOfA_mul_byleenOfB, hab, byleenOfW_inrB, map_mul, byleenWordB_of]
            have ha_y : (byleenOfA a : ByleenMonoid α β P) *
                byleenWordB (FreeMonoid.of b' * y') = byleenWordB y' := by
              calc
                (byleenOfA a : ByleenMonoid α β P) * byleenWordB (FreeMonoid.of b' * y')
                  = (byleenOfA a * byleenOfB b') * byleenWordB y' := by
                      simp [map_mul, ← mul_assoc]
                _ = byleenWordB y' := by
                      rw [byleenOfA_mul_byleenOfB, hab', byleenOfW_inrS, byleenOfS_one, one_mul]
            have hvy' : FreeMonoid.of b * v' ≠ y' := by
              intro hEq
              have h1 := congrArg (fun w ↦ w.toList.length) hEq
              omega
            obtain ⟨d', q, hq, hEq⟩ := ih (by omega) hvy'
            refine ⟨d' * byleenOfA a, q, hq, ?_⟩
            simpa only [Prod.mk_mul_mk, mul_assoc, ha_v, ha_y] using hEq
          · obtain ⟨a, hab, hab'⟩ := hP.exists_row_of_ne hb (inrS 1) (inrB b')
            have ha_v : (byleenOfA a : ByleenMonoid α β P) *
                byleenWordB (FreeMonoid.of b * v') = byleenWordB v' := by
              calc
                (byleenOfA a : ByleenMonoid α β P) * byleenWordB (FreeMonoid.of b * v')
                  = (byleenOfA a * byleenOfB b) * byleenWordB v' := by
                      simp [map_mul, ← mul_assoc]
                _ = byleenWordB v' := by
                      rw [byleenOfA_mul_byleenOfB, hab, byleenOfW_inrS, byleenOfS_one, one_mul]
            have ha_y : (byleenOfA a : ByleenMonoid α β P) *
                byleenWordB (FreeMonoid.of b' * y') =
                byleenWordB (FreeMonoid.of b' * y') := by
              calc
                (byleenOfA a : ByleenMonoid α β P) * byleenWordB (FreeMonoid.of b' * y')
                  = (byleenOfA a * byleenOfB b') * byleenWordB y' := by
                      simp [map_mul, ← mul_assoc]
                _ = byleenWordB (FreeMonoid.of b' * y') := by
                      rw [byleenOfA_mul_byleenOfB, hab', byleenOfW_inrB, map_mul, byleenWordB_of]
            have hv'y : v' ≠ FreeMonoid.of b' * y' := by
              intro hEq
              have h1 := congrArg (fun w ↦ w.toList.length) hEq
              omega
            obtain ⟨d', q, hq, hEq⟩ := ih (by omega) hv'y
            refine ⟨d' * byleenOfA a, q, hq, ?_⟩
            simpa only [Prod.mk_mul_mk, mul_assoc, ha_v, ha_y] using hEq

/-- **Theorem 4.3, Claim 5 (`\label{5}`, lines 622–626)**:
Let $v, y \in B^\ast$ be distinct. Then there exist $d \in \mathcal{C}^1(S; \alpha, \beta; P)$
(so $\mu = (d, d) \in \Delta$) and $\epsilon \neq q \in B^\ast$ such that
$(1, q) = \mu (v, y)$ or $(q, 1) = \mu (v, y)$. -/
theorem byleen_claim5 [Nontrivial B] (hP : IsTwoTransitiveMatrix P)
    {v y : FreeMonoid B} (hvy : v ≠ y) :
    ∃ (d : ByleenMonoid α β P) (q : FreeMonoid B),
      q ≠ 1 ∧
        (((1 : ByleenMonoid α β P), byleenWordB q) = (d, d) * (byleenWordB v, byleenWordB y) ∨
         (byleenWordB q, (1 : ByleenMonoid α β P)) = (d, d) * (byleenWordB v, byleenWordB y)) :=
  byleen_claim5_aux hP (v.toList.length + y.toList.length) le_rfl hvy

/-- For any $q \in B^\ast$ and $a_0 \in A$, there exists $a_1 \in A$ such that $a_1 q = a_0$ in
$\mathcal{C}^1(S; \alpha, \beta; P)$ (lines 664–669). -/
theorem exists_byleenOfA_left_reduce [Nontrivial B] (hP : IsTwoTransitiveMatrix P)
    (q : FreeMonoid B) (a₀ : A) :
    ∃ a₁ : A, (byleenOfA a₁ : ByleenMonoid α β P) * byleenWordB q = byleenOfA a₀ := by
  induction q using FreeMonoid.inductionOn' with
  | one => exact ⟨a₀, by simp⟩
  | of_mul b q ih =>
    obtain ⟨a', ha'⟩ := ih
    obtain ⟨a₁, ha₁⟩ := hP.exists_row b (inlA a')
    refine ⟨a₁, ?_⟩
    calc
      (byleenOfA a₁ : ByleenMonoid α β P) * byleenWordB (FreeMonoid.of b * q)
        = (byleenOfA a₁ * byleenOfB b) * byleenWordB q := by simp [map_mul, ← mul_assoc]
      _ = byleenOfA a' * byleenWordB q := by rw [byleenOfA_mul_byleenOfB, ha₁, byleenOfW_inlA]
      _ = byleenOfA a₀ := ha'

/-- For any nonempty $q \in B^\ast$ ($q \neq 1$) and $a_0 \in A$, there exists $a_1 \in A$ with
$a_1 \neq a_0$ such that $a_1 q = a_0$ in $\mathcal{C}^1(S; \alpha, \beta; P)$. -/
theorem exists_byleenOfA_ne_left_reduce [Nonempty A] [Nontrivial B] (hP : IsTwoTransitiveMatrix P)
    {q : FreeMonoid B} (hq : q ≠ 1) (a₀ : A) :
    ∃ a₁ : A, a₁ ≠ a₀ ∧ (byleenOfA a₁ : ByleenMonoid α β P) * byleenWordB q = byleenOfA a₀ := by
  rcases freeMonoid_eq_one_or_cons q with rfl | ⟨b, q', rfl, _⟩
  · exact (hq rfl).elim
  · have : Nontrivial (ByleenAlphabet A B S) := nontrivial_byleenAlphabet
    obtain ⟨a', ha'⟩ := exists_byleenOfA_left_reduce (α := α) (β := β) hP q' a₀
    obtain ⟨a₁, hne, ha₁⟩ := hP.exists_row_ne b (inlA a') a₀
    refine ⟨a₁, hne, ?_⟩
    calc
      (byleenOfA a₁ : ByleenMonoid α β P) * byleenWordB (FreeMonoid.of b * q')
        = (byleenOfA a₁ * byleenOfB b) * byleenWordB q' := by simp [map_mul, ← mul_assoc]
      _ = byleenOfA a' * byleenWordB q' := by rw [byleenOfA_mul_byleenOfB, ha₁, byleenOfW_inlA]
      _ = byleenOfA a₀ := ha'

/-- **Theorem 4.3, Claim 6 (`\label{6}`, lines 628–632)**:
Let $v, y \in B^\ast$ with $v \neq y$ and $w_1, w_2 \in W$. Then there exist
$d_1, d_2 \in \mathcal{C}^1(S; \alpha, \beta; P)$ (so $\lambda = (d_1, d_1), \mu = (d_2, d_2) \in
\Delta$) such that $(w_1, w_2) = \mu (v, y) \lambda$. -/
theorem byleen_claim6 [Nonempty A] [Nontrivial B] (hP : IsTwoTransitiveMatrix P)
    {v y : FreeMonoid B} (hvy : v ≠ y) (w₁ w₂ : ByleenAlphabet A B S) :
    ∃ d₁ d₂ : ByleenMonoid α β P,
      ((byleenOfW w₁ : ByleenMonoid α β P), (byleenOfW w₂ : ByleenMonoid α β P)) =
        (d₂, d₂) * (byleenWordB v, byleenWordB y) * (d₁, d₁) := by
  obtain ⟨d', q, hq, hcase⟩ := byleen_claim5 (α := α) (β := β) hP hvy
  let a₀ : A := Classical.arbitrary A
  obtain ⟨a₁, hne, haq⟩ := exists_byleenOfA_ne_left_reduce (α := α) (β := β) hP hq a₀
  rcases hcase with h1 | h2
  · obtain ⟨b, hb₁, hb₂⟩ := hP.exists_col_of_ne hne w₁ w₂
    refine ⟨byleenOfB b, byleenOfA a₁ * d', ?_⟩
    have hdvy : (d', d') * ((byleenWordB v : ByleenMonoid α β P), byleenWordB y) =
        (1, byleenWordB q) := h1.symm
    calc
      ((byleenOfW w₁ : ByleenMonoid α β P), (byleenOfW w₂ : ByleenMonoid α β P))
        = (byleenOfA a₁ * byleenOfB b, (byleenOfA a₁ * byleenWordB q) * byleenOfB b) := by
            rw [haq, byleenOfA_mul_byleenOfB, byleenOfA_mul_byleenOfB, hb₁, hb₂]
      _ = ((byleenOfA a₁, byleenOfA a₁) * (1, byleenWordB q)) * (byleenOfB b, byleenOfB b) := by
            ext <;> simp
      _ = (byleenOfA a₁ * d', byleenOfA a₁ * d') * (byleenWordB v, byleenWordB y) *
            (byleenOfB b, byleenOfB b) := by
            rw [← hdvy]
            ext <;> simp [mul_assoc]
  · obtain ⟨b, hb₁, hb₂⟩ := hP.exists_col_of_ne hne w₂ w₁
    refine ⟨byleenOfB b, byleenOfA a₁ * d', ?_⟩
    have hdvy : (d', d') * ((byleenWordB v : ByleenMonoid α β P), byleenWordB y) =
        (byleenWordB q, 1) := h2.symm
    calc
      ((byleenOfW w₁ : ByleenMonoid α β P), (byleenOfW w₂ : ByleenMonoid α β P))
        = ((byleenOfA a₁ * byleenWordB q) * byleenOfB b, byleenOfA a₁ * byleenOfB b) := by
            rw [haq, byleenOfA_mul_byleenOfB, byleenOfA_mul_byleenOfB, hb₁, hb₂]
      _ = ((byleenOfA a₁, byleenOfA a₁) * (byleenWordB q, 1)) * (byleenOfB b, byleenOfB b) := by
            ext <;> simp
      _ = (byleenOfA a₁ * d', byleenOfA a₁ * d') * (byleenWordB v, byleenWordB y) *
            (byleenOfB b, byleenOfB b) := by
            rw [← hdvy]
            ext <;> simp [mul_assoc]

end Theorem43Claims

end Papers.arxiv_2504_02428
