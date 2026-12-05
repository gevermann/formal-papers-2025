module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Heus, "Powers of commutators in infinite
   groups", arXiv:2505.06130 (v1), https://arxiv.org/abs/2505.06130. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.List.Chain
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.Group.Int.TypeTags

/-!
# Reduced Words in Free Products $G * \mathbb{Z}$

This module formalizes the alternating normal form for elements of the free product
$G * \langle b \rangle$ (modeled as `G ∗ Multiplicative ℤ`), the van der Waerden left action,
and the normal form bijection `ReducedWord G ≃ (G ∗ Multiplicative ℤ)`, following Section 5 of
Daan Heus, *Powers of commutators in infinite groups* (`arXiv:2505.06130v1`).

## Main declarations

- `Papers.«arxiv-2505.06130».bGen`, `Papers.«arxiv-2505.06130».bElem`,
  `Papers.«arxiv-2505.06130».bSign`: canonical generator `bGen = Multiplicative.ofAdd 1` of
  $\langle b \rangle \cong \mathbb{Z}$, its embedding `bElem = inr bGen` into
  $G * \langle b \rangle$, and signed power `bSign ε`.
- `Papers.«arxiv-2505.06130».AltWord`, `Papers.«arxiv-2505.06130».AltWord.IsReduced`,
  `Papers.«arxiv-2505.06130».ReducedWord`: Heus's alternating words $(u_0, u_1, \dots, u_{2s})$
  with $u_{2i} \in G$ and $u_{2i+1} = b^{\pm 1}$, reducedness predicate forbidding $u_{2i} = 1$
  between opposite signs, and bundled `ReducedWord` with `len`, `eval`, `evenLetter`, and `oddSign`.
- `Papers.«arxiv-2505.06130».ReducedWord.actG`, `Papers.«arxiv-2505.06130».ReducedWord.beta`,
  `Papers.«arxiv-2505.06130».ReducedWord.instMulActionCoprod`: the van der Waerden left action
  of $G * \langle b \rangle$ on `ReducedWord G`.
- `Papers.«arxiv-2505.06130».ReducedWord.evalEquiv`, `Papers.«arxiv-2505.06130».toReducedWord`,
  `Papers.«arxiv-2505.06130».ReducedWord.existsUnique_eval`: van der Waerden's bijection
  `ReducedWord G ≃ (G ∗ Multiplicative ℤ)`.

## Source correspondence

Corresponds to `main.tex` (`lines 609–642`):
- Section 5 definition (`lines 616–620`): `AltWord`, `AltWord.IsReduced`, `ReducedWord`,
  `ReducedWord.len`, `ReducedWord.evenLetter`, `ReducedWord.oddSign`
- `\ref{Proposition: van der Waerden}` (`lines 622–642`): `ReducedWord.actG`,
  `ReducedWord.beta`, `ReducedWord.beta_true_beta_false`, `ReducedWord.beta_false_beta_true`,
  `ReducedWord.evalEquiv`, `ReducedWord.existsUnique_eval`
-/

@[expose] public section

namespace Papers.arxiv_2505_06130

open Monoid.Coprod

/-! ### Generators of the infinite cyclic factor -/

/-- The distinguished generator $b = \mathrm{ofAdd}(1)$ of `Multiplicative ℤ`. -/
def bGen : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)

/-- Definitional unfolding of `bGen`. -/
lemma bGen_def : bGen = Multiplicative.ofAdd (1 : ℤ) := rfl

section Generators

variable {G : Type*} [Group G]

/-- The distinguished generator $b$ embedded in `G ∗ Multiplicative ℤ`. -/
def bElem : G ∗ Multiplicative ℤ := inr bGen

/-- Definitional unfolding of `bElem`. -/
lemma bElem_def : (bElem : G ∗ Multiplicative ℤ) = inr bGen := rfl

/-- The signed letter $b^{\varepsilon}$ in `G ∗ Multiplicative ℤ` (`true` for $b$, `false` for
$b^{-1}$). -/
def bSign (ε : Bool) : G ∗ Multiplicative ℤ := cond ε bElem bElem⁻¹

/-- Definitional unfolding of `bSign`. -/
lemma bSign_def (ε : Bool) : (bSign ε : G ∗ Multiplicative ℤ) = cond ε bElem bElem⁻¹ := rfl

@[simp] lemma bSign_true : (bSign true : G ∗ Multiplicative ℤ) = bElem := rfl
@[simp] lemma bSign_false : (bSign false : G ∗ Multiplicative ℤ) = bElem⁻¹ := rfl
@[simp] lemma bSign_inv (ε : Bool) : (bSign ε : G ∗ Multiplicative ℤ)⁻¹ = bSign (!ε) := by
  cases ε <;> simp [bSign_def]
@[simp] lemma bSign_mul_not (ε : Bool) : (bSign ε : G ∗ Multiplicative ℤ) * bSign (!ε) = 1 := by
  cases ε <;> simp [bSign_def]
@[simp] lemma bSign_not_mul (ε : Bool) : (bSign (!ε) : G ∗ Multiplicative ℤ) * bSign ε = 1 := by
  cases ε <;> simp [bSign_def]

end Generators

/-! ### Alternating words and Heus reduced words -/

/-- An alternating word $(u_0, u_1, \dots, u_{2s})$ in $G * \langle b \rangle$, represented by
`head = u₀` and `tail = [(ε₁, u₂), ..., (εₛ, u_{2s})]`. -/
@[ext]
structure AltWord (G : Type*) where
  /-- The initial $G$-letter $u_0$. -/
  head : G
  /-- Pairs `(εᵢ, u_{2i})` representing $(b^{\pm 1}, u_{2i})$ for $1 \le i \le s$. -/
  tail : List (Bool × G)

section AltWordDefs

/-- An alternating word `w : AltWord G` is reduced if no intermediate $G$-letter $u_{2i}$
($0 < i < s$) equals $1$ between $u_{2i-1}$ and $u_{2i+1} = u_{2i-1}^{-1}$. -/
def AltWord.IsReduced {G : Type*} [One G] (w : AltWord G) : Prop :=
  w.tail.IsChain (fun a c ↦ ¬ (a.2 = 1 ∧ a.1 = !c.1))

/-- Definitional unfolding of `AltWord.IsReduced`. -/
lemma AltWord.isReduced_def {G : Type*} [One G] (w : AltWord G) :
    w.IsReduced ↔ w.tail.IsChain (fun a c ↦ ¬ (a.2 = 1 ∧ a.1 = !c.1)) := Iff.rfl

@[simp] lemma AltWord.isReduced_nil {G : Type*} [One G] (g : G) :
    (⟨g, []⟩ : AltWord G).IsReduced := List.isChain_nil

@[simp] lemma AltWord.isReduced_singleton {G : Type*} [One G] (g : G) (p : Bool × G) :
    (⟨g, [p]⟩ : AltWord G).IsReduced := List.isChain_singleton p

lemma AltWord.isReduced_cons_cons {G : Type*} [One G] (g : G) (a c : Bool × G)
    (l : List (Bool × G)) :
    (⟨g, a :: c :: l⟩ : AltWord G).IsReduced ↔
      ¬ (a.2 = 1 ∧ a.1 = !c.1) ∧ (⟨g, c :: l⟩ : AltWord G).IsReduced :=
  List.isChain_cons_cons

/-- The $2i$-th letter $u_{2i} \in G$ of `w : AltWord G` for $0 \le i \le w.\mathrm{tail.length}$.
-/
def AltWord.evenLetter {G : Type*} [One G] (w : AltWord G) (i : ℕ) : G :=
  match i with | 0 => w.head | k + 1 => (w.tail[k]?.map Prod.snd).getD 1

/-- Definitional unfolding of `AltWord.evenLetter`. -/
lemma AltWord.evenLetter_def {G : Type*} [One G] (w : AltWord G) (i : ℕ) :
    w.evenLetter i = match i with | 0 => w.head | k + 1 => (w.tail[k]?.map Prod.snd).getD 1 :=
  rfl

@[simp] lemma AltWord.evenLetter_zero {G : Type*} [One G] (w : AltWord G) :
    w.evenLetter 0 = w.head := rfl
@[simp] lemma AltWord.evenLetter_succ {G : Type*} [One G] (w : AltWord G) (k : ℕ) :
    w.evenLetter (k + 1) = (w.tail[k]?.map Prod.snd).getD 1 := rfl

/-- The sign $\varepsilon_{2i+1}$ of $u_{2i+1} = b^{\varepsilon_{2i+1}}$ for
$0 \le i < w.\mathrm{tail.length}$. -/
def AltWord.oddSign {G : Type*} (w : AltWord G) (i : ℕ) : Bool :=
  (w.tail[i]?.map Prod.fst).getD true

/-- Definitional unfolding of `AltWord.oddSign`. -/
lemma AltWord.oddSign_def {G : Type*} (w : AltWord G) (i : ℕ) :
    w.oddSign i = (w.tail[i]?.map Prod.fst).getD true := rfl

/-- Evaluating a tail list of `(b^{±1}, G)` pairs in `G ∗ Multiplicative ℤ`. -/
def AltWord.evalTail {G : Type*} [Group G] (l : List (Bool × G)) : G ∗ Multiplicative ℤ :=
  (l.map fun p ↦ bSign p.1 * inl p.2).prod

@[simp] lemma AltWord.evalTail_nil {G : Type*} [Group G] :
    (AltWord.evalTail ([] : List (Bool × G))) = 1 := rfl
@[simp] lemma AltWord.evalTail_cons {G : Type*} [Group G] (p : Bool × G) (l : List (Bool × G)) :
    AltWord.evalTail (p :: l) = bSign p.1 * inl p.2 * AltWord.evalTail l := rfl
@[simp] lemma AltWord.evalTail_append {G : Type*} [Group G] (l₁ l₂ : List (Bool × G)) :
    AltWord.evalTail (l₁ ++ l₂) = AltWord.evalTail l₁ * AltWord.evalTail l₂ := by
  simp [AltWord.evalTail]

/-- Evaluating an alternating word `w : AltWord G` as $u_0 u_1 \cdots u_{2s}$ in
`G ∗ Multiplicative ℤ`. -/
def AltWord.eval {G : Type*} [Group G] (w : AltWord G) : G ∗ Multiplicative ℤ :=
  inl w.head * AltWord.evalTail w.tail

/-- Definitional unfolding of `AltWord.eval`. -/
lemma AltWord.eval_def {G : Type*} [Group G] (w : AltWord G) :
    w.eval = inl w.head * AltWord.evalTail w.tail := rfl

@[simp] lemma AltWord.eval_mk {G : Type*} [Group G] (g : G) (l : List (Bool × G)) :
    (⟨g, l⟩ : AltWord G).eval = inl g * AltWord.evalTail l := rfl

end AltWordDefs

/-- A Heus reduced word $(u_0, u_1, \dots, u_{2s})$ in $G * \langle b \rangle$. -/
structure ReducedWord (G : Type*) [One G] extends AltWord G where
  /-- Proof that no intermediate $G$-letter equals $1$ between $b$ and $b^{-1}$. -/
  reduced : toAltWord.IsReduced

/-- Extensionality for `ReducedWord G` in terms of `head` and `tail`. -/
@[ext] theorem ReducedWord.ext {G : Type*} [One G] {u v : ReducedWord G}
    (hhead : u.head = v.head) (htail : u.tail = v.tail) : u = v := by
  cases u with | mk ua _ =>
  cases v with | mk va _ =>
  have h : ua = va := AltWord.ext hhead htail; subst h; rfl

section ReducedWordBasics

variable {G : Type*} [One G]

/-- The length $s$ (number of $b^{\pm 1}$ letters) of `w : ReducedWord G`. -/
def ReducedWord.len (w : ReducedWord G) : ℕ := w.tail.length

/-- Definitional unfolding of `ReducedWord.len`. -/
lemma ReducedWord.len_def (w : ReducedWord G) : w.len = w.tail.length := rfl

/-- The $2i$-th letter $u_{2i} \in G$ of `w : ReducedWord G` for $0 \le i \le w.\mathrm{len}$. -/
def ReducedWord.evenLetter (w : ReducedWord G) (i : ℕ) : G := w.toAltWord.evenLetter i

/-- Definitional unfolding of `ReducedWord.evenLetter`. -/
lemma ReducedWord.evenLetter_def (w : ReducedWord G) (i : ℕ) :
    w.evenLetter i = w.toAltWord.evenLetter i := rfl

@[simp] lemma ReducedWord.evenLetter_zero (w : ReducedWord G) : w.evenLetter 0 = w.head := rfl

/-- The sign $\varepsilon_{2i+1}$ of $u_{2i+1} = b^{\varepsilon_{2i+1}}$ for
$0 \le i < w.\mathrm{len}$. -/
def ReducedWord.oddSign (w : ReducedWord G) (i : ℕ) : Bool := w.toAltWord.oddSign i

/-- Definitional unfolding of `ReducedWord.oddSign`. -/
lemma ReducedWord.oddSign_def (w : ReducedWord G) (i : ℕ) :
    w.oddSign i = w.toAltWord.oddSign i := rfl

/-- The trivial reduced word `(1)` of length $0$. -/
instance : One (ReducedWord G) where one := ⟨⟨1, []⟩, List.isChain_nil⟩

/-- Definitional unfolding of `(1 : ReducedWord G)`. -/
lemma ReducedWord.one_def : (1 : ReducedWord G) = ⟨⟨1, []⟩, List.isChain_nil⟩ := rfl

@[simp] lemma ReducedWord.one_head : (1 : ReducedWord G).head = 1 := rfl
@[simp] lemma ReducedWord.one_tail : (1 : ReducedWord G).tail = [] := rfl
@[simp] lemma ReducedWord.one_len : (1 : ReducedWord G).len = 0 := rfl

end ReducedWordBasics

section ReducedWordEval

variable {G : Type*} [Group G]

/-- Evaluation of a reduced word `w : ReducedWord G` in `G ∗ Multiplicative ℤ`. -/
def ReducedWord.eval (w : ReducedWord G) : G ∗ Multiplicative ℤ := w.toAltWord.eval

/-- Definitional unfolding of `ReducedWord.eval`. -/
lemma ReducedWord.eval_def (w : ReducedWord G) : w.eval = w.toAltWord.eval := rfl

@[simp] lemma ReducedWord.eval_one : (1 : ReducedWord G).eval = 1 := by
  simp [ReducedWord.eval_def, AltWord.eval_def]

end ReducedWordEval

/-! ### Van der Waerden action and normal form bijection -/

namespace ReducedWord

section Action

variable {G : Type*} [Group G]

/-- Left action $\alpha_s(v, (u_0, \dots, u_{2s})) = (v u_0, \dots, u_{2s})$ of $G$ on
`ReducedWord G`. -/
def actG (v : G) (w : ReducedWord G) : ReducedWord G := ⟨⟨v * w.head, w.tail⟩, w.reduced⟩

/-- Definitional unfolding of `ReducedWord.actG`. -/
lemma actG_def (v : G) (w : ReducedWord G) :
    actG v w = ⟨⟨v * w.head, w.tail⟩, w.reduced⟩ := rfl

@[simp] lemma actG_head (v : G) (w : ReducedWord G) : (actG v w).head = v * w.head := rfl
@[simp] lemma actG_tail (v : G) (w : ReducedWord G) : (actG v w).tail = w.tail := rfl
@[simp] lemma actG_len (v : G) (w : ReducedWord G) : (actG v w).len = w.len := rfl
@[simp] lemma actG_one (w : ReducedWord G) : actG 1 w = w := by ext <;> simp

lemma actG_mul (v₁ v₂ : G) (w : ReducedWord G) :
    actG (v₁ * v₂) w = actG v₁ (actG v₂ w) := by ext <;> simp [mul_assoc]

@[simp] lemma eval_actG (v : G) (w : ReducedWord G) :
    (actG v w).eval = inl v * w.eval := by
  simp [ReducedWord.eval_def, AltWord.eval_def, map_mul, mul_assoc]

/-- Action of $\beta_\varepsilon$ on a nonempty reduced word `(u₀, (δ, u₂) :: rest)`. -/
noncomputable def betaCons (ε : Bool) (u₀ : G) (δ : Bool) (u₂ : G)
    (rest : List (Bool × G))
    (hred : (⟨u₀, (δ, u₂) :: rest⟩ : AltWord G).IsReduced) : ReducedWord G := by
  classical
  exact if hcond : u₀ = 1 ∧ δ = !ε then ⟨⟨u₂, rest⟩, hred.tail⟩
  else ⟨⟨1, (ε, u₀) :: (δ, u₂) :: rest⟩, by
    rw [AltWord.isReduced_cons_cons]
    refine ⟨fun ⟨h1, h2⟩ ↦ hcond ⟨h1, ?_⟩, hred⟩
    cases ε <;> cases δ <;> simp_all⟩

/-- Left action $\beta_\varepsilon$ of $b^{\varepsilon}$ on `ReducedWord G`: cancels
$(1, b^{-\varepsilon})$ at the front if present, and otherwise prepends $(1, b^\varepsilon)$. -/
noncomputable def beta (ε : Bool) (w : ReducedWord G) : ReducedWord G :=
  match w with
  | ⟨⟨u₀, []⟩, _⟩ => ⟨⟨1, [(ε, u₀)]⟩, List.isChain_singleton _⟩
  | ⟨⟨u₀, (δ, u₂) :: rest⟩, hred⟩ => betaCons ε u₀ δ u₂ rest hred

/-- Definitional unfolding of `ReducedWord.beta`. -/
lemma beta_def (ε : Bool) (w : ReducedWord G) :
    beta ε w = match w with
      | ⟨⟨u₀, []⟩, _⟩ => ⟨⟨1, [(ε, u₀)]⟩, List.isChain_singleton _⟩
      | ⟨⟨u₀, (δ, u₂) :: rest⟩, hred⟩ => betaCons ε u₀ δ u₂ rest hred := rfl

lemma beta_of_cancel {ε : Bool} {w : ReducedWord G} {u₂ : G} {rest : List (Bool × G)}
    (hh : w.head = 1) (ht : w.tail = (!ε, u₂) :: rest) :
    (beta ε w).head = u₂ ∧ (beta ε w).tail = rest := by
  rcases w with ⟨⟨u₀, l⟩, hred⟩
  cases l with
  | nil => simp at ht
  | cons p l' =>
    rcases p with ⟨δ, v₂⟩
    simp only [List.cons.injEq, Prod.mk.injEq] at ht
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ht
    have hu : u₀ = 1 := hh
    subst hu
    classical
    simp [beta, betaCons]

lemma beta_of_not_cancel (ε : Bool) (w : ReducedWord G)
    (h : ¬ ∃ u₂ rest, w.head = 1 ∧ w.tail = (!ε, u₂) :: rest) :
    (beta ε w).head = 1 ∧ (beta ε w).tail = (ε, w.head) :: w.tail := by
  rcases w with ⟨⟨u₀, l⟩, hred⟩
  cases l with
  | nil => simp [beta]
  | cons p rest =>
    rcases p with ⟨δ, u₂⟩
    have hnot : ¬ (u₀ = 1 ∧ δ = !ε) := by rintro ⟨h1, rfl⟩; exact h ⟨u₂, rest, h1, rfl⟩
    classical
    simp [beta, betaCons, hnot]

/-- Applying $\beta_\varepsilon$ after $\beta_{-\varepsilon}$ is the identity. -/
@[simp]
theorem beta_not_beta (ε : Bool) (w : ReducedWord G) : beta ε (beta (!ε) w) = w := by
  cases htail : w.tail with
  | nil =>
    obtain ⟨hh1, ht1⟩ := beta_of_not_cancel (!ε) w (by simp [htail])
    obtain ⟨hh2, ht2⟩ := beta_of_cancel hh1 (by simpa using ht1)
    ext <;> simp [hh2, ht2]
  | cons p rest =>
    rcases p with ⟨δ, u₂⟩
    classical
    by_cases hcond : w.head = 1 ∧ δ = ε
    · obtain ⟨h1, hδ⟩ := hcond
      have htail' : w.tail = (!(!ε), u₂) :: rest := by rw [htail, hδ, Bool.not_not]
      obtain ⟨hh1, ht1⟩ := beta_of_cancel h1 htail'
      have hno : ¬ ∃ u₄ rest', (beta (!ε) w).head = 1 ∧
          (beta (!ε) w).tail = (!ε, u₄) :: rest' := by
        rintro ⟨u₄, rest', hu₄, hr'⟩; rw [hh1] at hu₄; rw [ht1] at hr'
        have hred := w.reduced
        rw [AltWord.isReduced_def, htail, hr', List.isChain_cons_cons] at hred
        exact hred.1 ⟨hu₄, by simp [hδ]⟩
      obtain ⟨hh2, ht2⟩ := beta_of_not_cancel ε (beta (!ε) w) hno
      apply ReducedWord.ext
      · exact hh2.trans h1.symm
      · rw [ht2, hh1, ht1, htail, hδ]
    · have hno : ¬ ∃ u₄ rest', w.head = 1 ∧ w.tail = (!(!ε), u₄) :: rest' := by
        rintro ⟨u₄, rest', h1, heq⟩; rw [htail, List.cons.injEq] at heq
        exact hcond ⟨h1, by simpa using congrArg Prod.fst heq.1⟩
      obtain ⟨hh1, ht1⟩ := beta_of_not_cancel (!ε) w hno
      obtain ⟨hh2, ht2⟩ := beta_of_cancel hh1 (by simpa using ht1)
      ext <;> simp [hh2, ht2]

/-- $\beta_1 \circ \beta_{-1} = \mathrm{id}$ on `ReducedWord G`. -/
theorem beta_true_beta_false (w : ReducedWord G) : beta true (beta false w) = w :=
  beta_not_beta true w

/-- $\beta_{-1} \circ \beta_1 = \mathrm{id}$ on `ReducedWord G`. -/
theorem beta_false_beta_true (w : ReducedWord G) : beta false (beta true w) = w :=
  beta_not_beta false w

/-- Evaluating `beta ε w` multiplies `w.eval` on the left by `bSign ε`. -/
@[simp] theorem eval_beta (ε : Bool) (w : ReducedWord G) :
    (beta ε w).eval = bSign ε * w.eval := by
  by_cases hcan : ∃ u₂ rest, w.head = 1 ∧ w.tail = (!ε, u₂) :: rest
  · rcases hcan with ⟨u₂, rest, hh, ht⟩
    obtain ⟨hh1, ht1⟩ := beta_of_cancel hh ht
    simp [ReducedWord.eval_def, AltWord.eval_def, hh1, ht1, hh, ht, ← mul_assoc]
  · obtain ⟨hh1, ht1⟩ := beta_of_not_cancel ε w hcan
    simp [ReducedWord.eval_def, AltWord.eval_def, hh1, ht1, mul_assoc]

/-- The homomorphism $G \to \mathrm{Sym}(\mathrm{ReducedWord}\ G)$ given by `actG`. -/
def actGHom : G →* Equiv.Perm (ReducedWord G) where
  toFun v :=
    { toFun := actG v
      invFun := actG v⁻¹
      left_inv := fun w ↦ by ext <;> simp [← mul_assoc]
      right_inv := fun w ↦ by ext <;> simp [← mul_assoc] }
  map_one' := by ext w <;> simp
  map_mul' v₁ v₂ := by ext w <;> simp [mul_assoc]

/-- The permutation $\beta_1$ of `ReducedWord G` with inverse $\beta_{-1}$. -/
noncomputable def betaPerm : Equiv.Perm (ReducedWord G) where
  toFun := beta true
  invFun := beta false
  left_inv := beta_false_beta_true
  right_inv := beta_true_beta_false

/-- The homomorphism $\langle b \rangle \to \mathrm{Sym}(\mathrm{ReducedWord}\ G)$ sending
$b \mapsto \beta_1$. -/
noncomputable def actBHom : Multiplicative ℤ →* Equiv.Perm (ReducedWord G) :=
  zpowersHom (Equiv.Perm (ReducedWord G)) betaPerm

/-- The lifted homomorphism $G * \langle b \rangle \to \mathrm{Sym}(\mathrm{ReducedWord}\ G)$
inducing the van der Waerden action. -/
noncomputable def actHom : (G ∗ Multiplicative ℤ) →* Equiv.Perm (ReducedWord G) :=
  lift actGHom actBHom

/-- The van der Waerden left `MulAction` of `G ∗ Multiplicative ℤ` on `ReducedWord G`. -/
noncomputable instance instMulActionCoprod :
    MulAction (G ∗ Multiplicative ℤ) (ReducedWord G) where
  smul g w := actHom g w
  one_smul w := by change actHom 1 w = w; simp
  mul_smul g₁ g₂ w := by change actHom (g₁ * g₂) w = actHom g₁ (actHom g₂ w); simp

@[simp] lemma inl_smul (v : G) (w : ReducedWord G) :
    (inl v : G ∗ Multiplicative ℤ) • w = actG v w := rfl

@[simp] lemma bElem_smul (w : ReducedWord G) :
    (bElem : G ∗ Multiplicative ℤ) • w = beta true w := by
  change lift actGHom actBHom (inr bGen) w = beta true w
  simp [actBHom, bGen_def, betaPerm]

@[simp] lemma bElem_inv_smul (w : ReducedWord G) :
    (bElem⁻¹ : G ∗ Multiplicative ℤ) • w = beta false w := by
  have h2 : (bElem : G ∗ Multiplicative ℤ) • beta false w = w := by
    rw [bElem_smul, beta_true_beta_false]
  calc
    (bElem⁻¹ : G ∗ Multiplicative ℤ) • w
        = (bElem⁻¹ : G ∗ Multiplicative ℤ) • ((bElem : G ∗ Multiplicative ℤ) • beta false w) := by
          rw [h2]
    _ = beta false w := inv_smul_smul bElem (beta false w)

@[simp] lemma bSign_smul (ε : Bool) (w : ReducedWord G) :
    (bSign ε : G ∗ Multiplicative ℤ) • w = beta ε w := by cases ε <;> simp

private lemma bElem_zpow_eval_smul :
    ∀ (k : ℤ) (w : ReducedWord G), ((bElem ^ k : G ∗ Multiplicative ℤ) • w).eval =
      bElem ^ k * w.eval := by
  intro k
  induction k using Int.induction_on with
  | zero => intro w; simp
  | succ k ih =>
    intro w
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, mul_smul, bElem_smul, eval_beta, bSign_true, ih,
      mul_assoc]
  | pred k ih =>
    intro w
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, mul_smul, bElem_inv_smul, eval_beta, bSign_false,
      ih, mul_assoc]

/-- Evaluating the action of any `g : G ∗ Multiplicative ℤ` on `w : ReducedWord G` multiplies
`w.eval` on the left by `g`. -/
theorem eval_smul (g : G ∗ Multiplicative ℤ) (w : ReducedWord G) : (g • w).eval = g * w.eval := by
  induction g using Monoid.Coprod.induction_on' with
  | one => simp
  | inl_mul v x ih => rw [mul_smul, inl_smul, eval_actG, ih, mul_assoc]
  | inr_mul n x ih =>
    have hn : inr n = (bElem : G ∗ Multiplicative ℤ) ^ n.toAdd := by
      rw [bElem_def, ← map_zpow, bGen_def, ← Int.ofAdd_mul, one_mul, ofAdd_toAdd]
    rw [mul_smul, hn, bElem_zpow_eval_smul, ih, mul_assoc]

/-- Acting on `(1 : ReducedWord G)` by `w.eval` recovers `w`. -/
theorem eval_smul_one (w : ReducedWord G) : w.eval • (1 : ReducedWord G) = w := by
  rcases w with ⟨⟨u₀, l⟩, hred⟩
  induction l generalizing u₀ with
  | nil =>
    change (inl u₀ * 1) • (1 : ReducedWord G) = ⟨⟨u₀, []⟩, hred⟩
    rw [mul_one, inl_smul]; ext <;> simp
  | cons p rest ih =>
    rcases p with ⟨ε, u₂⟩
    have hred_tail : (⟨u₂, rest⟩ : AltWord G).IsReduced := hred.tail
    let w' : ReducedWord G := ⟨⟨u₂, rest⟩, hred_tail⟩
    have ihw := ih u₂ hred_tail
    have heval : (⟨⟨u₀, (ε, u₂) :: rest⟩, hred⟩ : ReducedWord G).eval =
        inl u₀ * bSign ε * w'.eval := by
      simp [ReducedWord.eval_def, AltWord.eval_def, w', mul_assoc]
    rw [heval, mul_smul, mul_smul, ihw, bSign_smul]
    have hno : ¬ ∃ u₄ rest', w'.head = 1 ∧ w'.tail = (!ε, u₄) :: rest' := by
      rintro ⟨u₄, rest', rfl, heq⟩
      change rest = (!ε, u₄) :: rest' at heq; subst heq
      rw [AltWord.isReduced_cons_cons] at hred
      exact hred.1 ⟨rfl, (Bool.not_not ε).symm⟩
    obtain ⟨hh1, ht1⟩ := beta_of_not_cancel ε w' hno
    rw [inl_smul]; ext <;> simp [hh1, ht1, w']

end Action

end ReducedWord

section VanDerWaerden

variable {G : Type*} [Group G]

/-- The canonical reduced word `g • (1 : ReducedWord G)` of `g : G ∗ Multiplicative ℤ`. -/
noncomputable def toReducedWord (g : G ∗ Multiplicative ℤ) : ReducedWord G :=
  g • (1 : ReducedWord G)

/-- Definitional unfolding of `toReducedWord`. -/
lemma toReducedWord_def (g : G ∗ Multiplicative ℤ) :
    toReducedWord g = g • (1 : ReducedWord G) := rfl

lemma toReducedWord_mul (g h : G ∗ Multiplicative ℤ) :
    toReducedWord (g * h) = g • toReducedWord h := by simp [toReducedWord_def, mul_smul]

/-- Evaluating `toReducedWord g` recovers `g`. -/
@[simp] theorem eval_toReducedWord (g : G ∗ Multiplicative ℤ) : (toReducedWord g).eval = g := by
  rw [toReducedWord_def, ReducedWord.eval_smul, ReducedWord.eval_one, mul_one]

/-- Converting `w.eval` back to a reduced word recovers `w`. -/
@[simp] theorem toReducedWord_eval (w : ReducedWord G) : toReducedWord w.eval = w :=
  w.eval_smul_one

/-- `ReducedWord.eval` is injective. -/
theorem ReducedWord.eval_injective : Function.Injective (@ReducedWord.eval G _) :=
  Function.LeftInverse.injective toReducedWord_eval

/-- `ReducedWord.eval` is surjective. -/
theorem ReducedWord.eval_surjective : Function.Surjective (@ReducedWord.eval G _) :=
  Function.RightInverse.surjective eval_toReducedWord

/-- `ReducedWord.eval` is bijective. -/
theorem ReducedWord.eval_bijective : Function.Bijective (@ReducedWord.eval G _) :=
  ⟨ReducedWord.eval_injective, ReducedWord.eval_surjective⟩

/-- Van der Waerden's bijection between reduced words `ReducedWord G` and `G ∗ Multiplicative ℤ`. -/
noncomputable def ReducedWord.evalEquiv : ReducedWord G ≃ (G ∗ Multiplicative ℤ) where
  toFun := ReducedWord.eval
  invFun := toReducedWord
  left_inv := toReducedWord_eval
  right_inv := eval_toReducedWord

@[simp] lemma ReducedWord.evalEquiv_apply (w : ReducedWord G) :
    ReducedWord.evalEquiv w = w.eval := rfl

lemma ReducedWord.evalEquiv_symm_apply (g : G ∗ Multiplicative ℤ) :
    ReducedWord.evalEquiv.symm g = toReducedWord g := rfl

lemma ReducedWord.evalEquiv_symm_smul (g h : G ∗ Multiplicative ℤ) :
    ReducedWord.evalEquiv.symm (g * h) = g • ReducedWord.evalEquiv.symm h :=
  toReducedWord_mul g h

/-- Van der Waerden normal form: every element of `G ∗ Multiplicative ℤ` is the evaluation of
a unique reduced word in `ReducedWord G`. -/
theorem ReducedWord.existsUnique_eval (g : G ∗ Multiplicative ℤ) :
    ∃! w : ReducedWord G, w.eval = g :=
  ⟨toReducedWord g, eval_toReducedWord g, fun w hw ↦ by rw [← hw, toReducedWord_eval]⟩

@[simp] lemma toReducedWord_one : toReducedWord (1 : G ∗ Multiplicative ℤ) = 1 := by
  simp [toReducedWord_def]

@[simp] lemma toReducedWord_inl (x : G) :
    toReducedWord (inl x : G ∗ Multiplicative ℤ) = ⟨⟨x, []⟩, List.isChain_nil⟩ := by
  rw [toReducedWord_def, ReducedWord.inl_smul]; ext <;> simp

@[simp] lemma toReducedWord_bElem :
    toReducedWord (bElem : G ∗ Multiplicative ℤ) =
      ⟨⟨1, [(true, 1)]⟩, List.isChain_singleton _⟩ := by
  rw [toReducedWord_def, ReducedWord.bElem_smul]
  obtain ⟨hh, ht⟩ := ReducedWord.beta_of_not_cancel true (1 : ReducedWord G) (by simp)
  ext <;> simp [hh, ht]

lemma toReducedWord_bElem_inv :
    toReducedWord (bElem⁻¹ : G ∗ Multiplicative ℤ) =
      ⟨⟨1, [(false, 1)]⟩, List.isChain_singleton _⟩ := by
  rw [toReducedWord_def, ReducedWord.bElem_inv_smul]
  obtain ⟨hh, ht⟩ := ReducedWord.beta_of_not_cancel false (1 : ReducedWord G) (by simp)
  ext <;> simp [hh, ht]

end VanDerWaerden

end Papers.arxiv_2505_06130
end
