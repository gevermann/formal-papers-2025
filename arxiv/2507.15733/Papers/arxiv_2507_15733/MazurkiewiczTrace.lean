module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Computability.DFA
public import Mathlib.Data.Finsupp.Basic
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith

/-!
# Mazurkiewicz Traces, Cori–Perrin Projection, and Levi's Lemma

This module formalizes Section 2.1 ("Mazurkiewicz traces") of Dietrich Kuske,
*The theory of reachability in trace-pushdown systems* (`arXiv:2507.15733`,
`main.tex`, lines 172–300), together with the standard
combinatorial lemmas on Mazurkiewicz traces (Cori–Perrin's projection theorem, cancellation,
single-letter factorization, and 2-factor / `n`-factor Levi's Lemma) used throughout Sections 3–4.

## Main definitions

* `DependenceAlphabet`: a reflexive, symmetric dependence relation `D` on an alphabet `α`.
* `DependenceAlphabet.IsConnected`: graph connectedness of a subset `A ⊆ α` in `(α, D)`.
* `DependenceAlphabet.twins`, `DependenceAlphabet.twinIndex`: twin classes and twin index.
* `DependenceAlphabet.TraceMonoid`: the Mazurkiewicz trace monoid `𝕄 = α* / ~`.
* `DependenceAlphabet.IsRecognizable`, `DependenceAlphabet.IsRational`: recognizable and
  rational trace languages.

## Main results

* `DependenceAlphabet.traceEquiv_iff_filter_pair_eq`: Cori–Perrin's projection characterization.
* `DependenceAlphabet.trace_mul_left_cancel`, `DependenceAlphabet.trace_mul_right_cancel`:
  cancellativity of `TraceMonoid D`.
* `DependenceAlphabet.levi_lemma`, `DependenceAlphabet.levi_lemma_list`: 2-factor and
  `n`-factor Levi's Lemma (`main.tex` line 859, citing `[DieR95, Prop. 3.2.3]`).
* `DependenceAlphabet.traceMonoid_top_equiv`, `DependenceAlphabet.traceMonoid_eq_equiv`,
  `DependenceAlphabet.traceMonoid_sum_equiv`: the three canonical trace monoid examples
  (`main.tex` lines 222–233).
* `DependenceAlphabet.IsRecognizable.isRational`,
  `DependenceAlphabet.exists_rational_not_recognizable`: relationship between recognizable and
  rational trace languages (`main.tex` lines 290–294).
-/

public section

namespace Papers.arxiv_2507_15733

universe u v

/-- A *dependence alphabet* `(Σ, D)` consists of an alphabet `α` equipped with a reflexive and
symmetric dependence relation `D ⊆ α × α` (`main.tex` lines 183–186). -/
@[ext]
structure DependenceAlphabet (α : Type u) where
  /-- The dependence relation `D ⊆ α × α`. -/
  rel : α → α → Prop
  /-- Reflexivity of `D`. -/
  refl : ∀ a, rel a a
  /-- Symmetry of `D`. -/
  symm : ∀ {a b}, rel a b → rel b a

namespace DependenceAlphabet

variable {α : Type u} (D : DependenceAlphabet α)

/-- The set `D(a) = {b ∈ Σ | (a, b) ∈ D}` of letters dependent on `a` (`main.tex` line 186). -/
def depOf (a : α) : Set α := {b | D.rel a b}

/-- The set `D(B) = ⋃_{b ∈ B} D(b)` of letters dependent on some letter in `B`
(`main.tex` line 188). -/
def depSet (B : Set α) : Set α := {c | ∃ b ∈ B, D.rel b c}

/-- The alphabet `alph(w) ⊆ Σ` of letters occurring in a word `w` (`main.tex` line 179). -/
def wordAlph (w : List α) : Set α := {a | a ∈ w}

/-- The set `D(w) = D(alph(w))` of letters dependent on some letter in `w`
(`main.tex` line 189). -/
def depWord (w : List α) : Set α := D.depSet (wordAlph w)

/-- The independence relation `I`: pairs of distinct non-dependent letters (`main.tex` line 198). -/
def indep (a b : α) : Prop := a ≠ b ∧ ¬ D.rel a b

/-- Two sets of letters `A, B ⊆ Σ` are independent (`A ∥ B`) if `A × B ⊆ I`
(`main.tex` lines 200–201). -/
def SetIndep (A B : Set α) : Prop := ∀ a ∈ A, ∀ b ∈ B, D.indep a b

/-- Two words `u, v ∈ Σ*` are independent (`u ∥ v`) if `alph(u) ∥ alph(v)`
(`main.tex` lines 202–203). -/
def WordIndep (u v : List α) : Prop := ∀ a ∈ u, ∀ b ∈ v, D.indep a b

/-- The simple graph underlying a dependence alphabet `(Σ, D)` (removing self-loops). -/
def toSimpleGraph : SimpleGraph α where
  Adj a b := a ≠ b ∧ D.rel a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, D.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A set of letters `A ⊆ Σ` is *connected* if the induced graph `(A, D ∩ A²)` is connected
(with the empty set connected, matching `main.tex` lines 190–191 and 1393). -/
def IsConnected (A : Set α) : Prop := (D.toSimpleGraph.induce A).Preconnected

/-- The set `twns(a) = {b ∈ Σ | D(a) = D(b)}` of twins of `a` (`main.tex` lines 193–195). -/
def twins (a : α) : Set α := {b | D.depOf b = D.depOf a}

/-- The *twin index* of a dependence alphabet: the number of distinct twin classes
`twns(a)` (`main.tex` lines 195–196). -/
noncomputable def twinIndex : ℕ :=
  Set.ncard (Set.range D.twins)

/-- Membership in `wordAlph w`. -/
@[simp]
theorem mem_wordAlph {w : List α} {a : α} : a ∈ wordAlph w ↔ a ∈ w := by rfl

/-- Independence implies inequality. -/
theorem indep.ne {D : DependenceAlphabet α} {a b : α} (h : D.indep a b) : a ≠ b := h.1

/-- Independence implies non-dependence. -/
theorem indep.not_rel {D : DependenceAlphabet α} {a b : α} (h : D.indep a b) : ¬ D.rel a b := h.2

/-- Characterization of `SetIndep`. -/
theorem setIndep_iff {A B : Set α} :
    D.SetIndep A B ↔ ∀ a ∈ A, ∀ b ∈ B, D.indep a b := by rfl

/-- Independence is equivalent to non-dependence, because `D` is reflexive. -/
theorem indep_iff_not_rel {a b : α} : D.indep a b ↔ ¬ D.rel a b := by
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    exact h (D.refl a)

/-- Symmetry of independence. -/
theorem indep_symm {a b : α} (h : D.indep a b) : D.indep b a :=
  ⟨h.1.symm, fun hrel => h.2 (D.symm hrel)⟩

/-- Irreflexivity of independence. -/
theorem not_indep_self (a : α) : ¬ D.indep a a :=
  fun h => h.1 rfl

/-- Membership in `D.depOf a`. -/
@[simp]
theorem mem_depOf {a b : α} : b ∈ D.depOf a ↔ D.rel a b := Iff.rfl

/-- Every letter is in its own dependence set. -/
theorem self_mem_depOf (a : α) : a ∈ D.depOf a := D.refl a

/-- Membership in `D.depSet B`. -/
theorem mem_depSet {B : Set α} {c : α} : c ∈ D.depSet B ↔ ∃ b ∈ B, D.rel b c := Iff.rfl

/-- Every subset is contained in its dependence neighborhood. -/
theorem subset_depSet (B : Set α) : B ⊆ D.depSet B :=
  fun b hb => ⟨b, hb, D.refl b⟩

/-- Membership in `D.depWord w`. -/
theorem mem_depWord {w : List α} {c : α} : c ∈ D.depWord w ↔ ∃ b ∈ w, D.rel b c := Iff.rfl

/-- Monotonicity of `depSet`. -/
theorem depSet_mono {A B : Set α} (h : A ⊆ B) : D.depSet A ⊆ D.depSet B :=
  fun _ ⟨b, hb, hbc⟩ => ⟨b, h hb, hbc⟩

/-- `depSet` of a union. -/
theorem depSet_union (A B : Set α) : D.depSet (A ∪ B) = D.depSet A ∪ D.depSet B := by
  ext c
  simp only [mem_depSet, Set.mem_union]
  constructor
  · rintro ⟨b, hb | hb, hbc⟩
    · exact Or.inl ⟨b, hb, hbc⟩
    · exact Or.inr ⟨b, hb, hbc⟩
  · rintro (⟨b, hb, hbc⟩ | ⟨b, hb, hbc⟩)
    · exact ⟨b, Or.inl hb, hbc⟩
    · exact ⟨b, Or.inr hb, hbc⟩

/-- `depSet` of the empty set is empty. -/
@[simp]
theorem depSet_empty : D.depSet ∅ = ∅ := by
  ext c
  simp [mem_depSet]

/-- `depWord` of `u ++ v` is the union of `depWord u` and `depWord v`. -/
theorem depWord_append (u v : List α) : D.depWord (u ++ v) = D.depWord u ∪ D.depWord v := by
  ext c
  simp only [mem_depWord, List.mem_append, Set.mem_union]
  constructor
  · rintro ⟨b, hb | hb, hbc⟩
    · exact Or.inl ⟨b, hb, hbc⟩
    · exact Or.inr ⟨b, hb, hbc⟩
  · rintro (⟨b, hb, hbc⟩ | ⟨b, hb, hbc⟩)
    · exact ⟨b, Or.inl hb, hbc⟩
    · exact ⟨b, Or.inr hb, hbc⟩

/-- Symmetry of `SetIndep`. -/
theorem SetIndep.symm {D : DependenceAlphabet α} {A B : Set α} (h : D.SetIndep A B) :
    D.SetIndep B A :=
  fun b hb a ha => D.indep_symm (h a ha b hb)

/-- Symmetry of `WordIndep`. -/
theorem WordIndep.symm {D : DependenceAlphabet α} {u v : List α} (h : D.WordIndep u v) :
    D.WordIndep v u :=
  fun b hb a ha => D.indep_symm (h a ha b hb)

/-- Membership in `D.twins a`. -/
@[simp]
theorem mem_twins {a b : α} : b ∈ D.twins a ↔ D.depOf b = D.depOf a := by rfl

/-- Two twins are always dependent. -/
theorem rel_of_mem_twins {a b : α} (h : b ∈ D.twins a) : D.rel a b := by
  have hb : b ∈ D.depOf a := by
    rw [← h]
    exact D.refl b
  exact hb

/-- The empty set is connected (`main.tex` line 1393). -/
theorem isConnected_empty : D.IsConnected ∅ := by
  intro ⟨a, ha⟩
  exact False.elim ha

/-- A singleton set is connected. -/
theorem isConnected_singleton (a : α) : D.IsConnected {a} := by
  intro ⟨x, hx⟩ ⟨y, hy⟩
  simp only [Set.mem_singleton_iff] at hx hy
  subst hx; subst hy
  exact SimpleGraph.Reachable.refl _

/-- Characterization of connectedness via `Relation.ReflTransGen` inside `A`. -/
theorem isConnected_iff_reflTransGen {A : Set α} :
    D.IsConnected A ↔
      ∀ a ∈ A, ∀ b ∈ A, Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ D.rel x y) a b := by
  constructor
  · intro h a ha b hb
    have hgen : ∀ x y : A, (D.toSimpleGraph.induce A).Reachable x y →
        Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ D.rel u v) x.val y.val := by
      intro x y hr
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v _ hstep ih =>
        exact ih.tail ⟨u.property, v.property, hstep.2⟩
    exact hgen ⟨a, ha⟩ ⟨b, hb⟩ (h ⟨a, ha⟩ ⟨b, hb⟩)
  · intro h ⟨a, ha⟩ ⟨b, hb⟩
    rw [SimpleGraph.reachable_iff_reflTransGen]
    have hgen : ∀ x y : α,
        Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ D.rel u v) x y →
        ∀ (hx : x ∈ A) (hy : y ∈ A),
        Relation.ReflTransGen (D.toSimpleGraph.induce A).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hr
      induction hr with
      | refl => intro hx hy; exact Relation.ReflTransGen.refl
      | @tail u v _ hstep ih =>
        intro hx hv
        by_cases heq : u = v
        · subst heq
          exact ih hx hv
        · exact (ih hx hstep.1).tail ⟨heq, hstep.2.2⟩
    exact hgen a b (h a ha b hb) ha hb

/-- A connected set partitioned into two nonempty subsets must have a dependence edge between
them. -/
theorem exists_rel_of_isConnected_union {A B : Set α}
    (hconn : D.IsConnected (A ∪ B)) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, D.rel a b := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  rw [D.isConnected_iff_reflTransGen] at hconn
  have hr := hconn a₀ (Or.inl ha₀) b₀ (Or.inr hb₀)
  clear hconn
  induction hr with
  | refl => exact ⟨a₀, ha₀, a₀, hb₀, D.refl a₀⟩
  | @tail y z _ hstep ih =>
    by_cases hyB : y ∈ B
    · exact ih hyB
    · have hyA : y ∈ A := by
        rcases hstep.1 with h | h
        · exact h
        · exact False.elim (hyB h)
      exact ⟨y, hyA, z, hb₀, hstep.2.2⟩

/-! ### Trace Equivalence and the Mazurkiewicz Trace Monoid -/

/-- One adjacent transposition of independent letters (`main.tex` lines 205–208). -/
inductive TraceStep : List α → List α → Prop where
  | swap (u v : List α) {a b : α} (hab : D.indep a b) :
      TraceStep (u ++ a :: b :: v) (u ++ b :: a :: v)

/-- The trace congruence `~` on `Σ*` (`main.tex` line 205). -/
def TraceEquiv (u v : List α) : Prop := Relation.ReflTransGen D.TraceStep u v

/-- Characterization of `TraceEquiv` as the reflexive-transitive closure of `TraceStep`. -/
theorem traceEquiv_iff {u v : List α} :
    D.TraceEquiv u v ↔ Relation.ReflTransGen D.TraceStep u v := by rfl

/-- `TraceStep` is symmetric. -/
theorem TraceStep.symm {D : DependenceAlphabet α} {u v : List α} (h : D.TraceStep u v) :
    D.TraceStep v u := by
  cases h with
  | swap p q hab => exact TraceStep.swap p q (D.indep_symm hab)

/-- `TraceStep` is preserved by left concatenation. -/
theorem TraceStep.append_left {D : DependenceAlphabet α} (w : List α) {u v : List α}
    (h : D.TraceStep u v) : D.TraceStep (w ++ u) (w ++ v) := by
  cases h with
  | swap p q hab =>
    simpa [List.append_assoc] using TraceStep.swap (w ++ p) q hab

/-- `TraceStep` is preserved by right concatenation. -/
theorem TraceStep.append_right {D : DependenceAlphabet α} {u v : List α} (h : D.TraceStep u v)
    (w : List α) : D.TraceStep (u ++ w) (v ++ w) := by
  cases h with
  | swap p q hab =>
    simpa [List.append_assoc] using TraceStep.swap p (q ++ w) hab

/-- `TraceEquiv` is reflexive. -/
theorem TraceEquiv.refl (u : List α) : D.TraceEquiv u u := Relation.ReflTransGen.refl

/-- `TraceEquiv` is symmetric. -/
theorem TraceEquiv.symm {D : DependenceAlphabet α} {u v : List α} (h : D.TraceEquiv u v) :
    D.TraceEquiv v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact (Relation.ReflTransGen.single hs.symm).trans ih

/-- `TraceEquiv` is transitive. -/
theorem TraceEquiv.trans {D : DependenceAlphabet α} {u v w : List α}
    (h1 : D.TraceEquiv u v) (h2 : D.TraceEquiv v w) :
    D.TraceEquiv u w := Relation.ReflTransGen.trans h1 h2

/-- `TraceEquiv` is an equivalence relation. -/
theorem traceEquiv_equivalence : Equivalence D.TraceEquiv :=
  ⟨TraceEquiv.refl D, TraceEquiv.symm, TraceEquiv.trans⟩

/-- The `Setoid` on `List α` induced by `TraceEquiv D`. -/
@[expose]
def traceSetoid : Setoid (List α) where
  r := D.TraceEquiv
  iseqv := D.traceEquiv_equivalence

/-- `TraceEquiv` is a monoid congruence with respect to `++`. -/
theorem TraceEquiv.append {D : DependenceAlphabet α} {u₁ u₂ v₁ v₂ : List α}
    (hu : D.TraceEquiv u₁ u₂) (hv : D.TraceEquiv v₁ v₂) :
    D.TraceEquiv (u₁ ++ v₁) (u₂ ++ v₂) := by
  have h1 : D.TraceEquiv (u₁ ++ v₁) (u₂ ++ v₁) := by
    induction hu with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail (hs.append_right v₁)
  have h2 : D.TraceEquiv (u₂ ++ v₁) (u₂ ++ v₂) := by
    induction hv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail (hs.append_left u₂)
  exact h1.trans h2

/-- Moving a single letter across a word independent of it preserves trace equivalence. -/
theorem traceEquiv_cons_append_of_indep {a : α} {u : List α}
    (h : ∀ b ∈ u, D.indep a b) : D.TraceEquiv (a :: u) (u ++ [a]) := by
  induction u with
  | nil => exact Relation.ReflTransGen.refl
  | cons b u ih =>
    have hab : D.indep a b := h b List.mem_cons_self
    have hu : ∀ c ∈ u, D.indep a c := fun c hc => h c (List.mem_cons_of_mem b hc)
    have h1 : D.TraceEquiv (a :: b :: u) (b :: a :: u) :=
      Relation.ReflTransGen.single (by simpa using TraceStep.swap [] u hab)
    have h2 : D.TraceEquiv (b :: a :: u) (b :: (u ++ [a])) :=
      (TraceEquiv.refl D [b]).append (ih hu)
    simpa using h1.trans h2

/-- Independent words commute under trace equivalence (`main.tex` line 211). -/
theorem traceEquiv_comm_of_wordIndep {u v : List α} (h : D.WordIndep u v) :
    D.TraceEquiv (u ++ v) (v ++ u) := by
  induction u with
  | nil => simpa using TraceEquiv.refl D v
  | cons a u ih =>
    have ha : ∀ b ∈ v, D.indep a b := fun b hb => h a List.mem_cons_self b hb
    have hu : D.WordIndep u v := fun c hc b hb => h c (List.mem_cons_of_mem a hc) b hb
    have h1 : D.TraceEquiv (a :: (u ++ v)) (a :: (v ++ u)) :=
      (TraceEquiv.refl D [a]).append (ih hu)
    have h2 : D.TraceEquiv ((a :: v) ++ u) ((v ++ [a]) ++ u) :=
      (D.traceEquiv_cons_append_of_indep ha).append (TraceEquiv.refl D u)
    simpa [List.append_assoc] using h1.trans h2

/-- The *Mazurkiewicz trace monoid* `𝕄 = Σ* / ~` (`main.tex` lines 214–220). -/
@[expose]
def TraceMonoid : Type u := Quotient D.traceSetoid

/-- The canonical projection `[w] ∈ 𝕄` of a word `w ∈ Σ*` (`main.tex` line 217). -/
@[expose]
def toTrace (w : List α) : D.TraceMonoid := Quotient.mk D.traceSetoid w

/-- Two words represent the same trace iff they are trace-equivalent. -/
theorem toTrace_eq_iff {u v : List α} : D.toTrace u = D.toTrace v ↔ D.TraceEquiv u v :=
  Quotient.eq (r := D.traceSetoid)

/-- Surjectivity of `toTrace`. -/
theorem exists_toTrace (x : D.TraceMonoid) : ∃ w : List α, D.toTrace w = x :=
  Quotient.exists_rep x

instance instMonoidTraceMonoid : Monoid D.TraceMonoid where
  mul x y := Quotient.liftOn₂ x y (fun u v => D.toTrace (u ++ v)) fun _ _ _ _ hu hv =>
    Quotient.sound (hu.append hv)
  one := D.toTrace []
  mul_assoc x y z := by
    refine Quotient.inductionOn₃ x y z fun u v w => ?_
    change D.toTrace ((u ++ v) ++ w) = D.toTrace (u ++ (v ++ w))
    rw [List.append_assoc]
  one_mul x := by
    refine Quotient.inductionOn x fun u => ?_
    change D.toTrace ([] ++ u) = D.toTrace u
    simp
  mul_one x := by
    refine Quotient.inductionOn x fun u => ?_
    change D.toTrace (u ++ []) = D.toTrace u
    simp

/-- The empty word maps to the identity trace `1`. -/
@[simp]
theorem toTrace_nil : D.toTrace [] = 1 := rfl

/-- `toTrace` maps word concatenation to trace multiplication. -/
@[simp]
theorem toTrace_append (u v : List α) : D.toTrace (u ++ v) = D.toTrace u * D.toTrace v := rfl

/-- `toTrace` as a monoid homomorphism `FreeMonoid α →* TraceMonoid D`. -/
def toTraceHom : FreeMonoid α →* D.TraceMonoid where
  toFun w := D.toTrace w.toList
  map_one' := rfl
  map_mul' u v := D.toTrace_append u.toList v.toList

/-- Independent single letters commute in `TraceMonoid D`. -/
theorem toTrace_singleton_comm {a b : α} (h : D.indep a b) :
    D.toTrace [a] * D.toTrace [b] = D.toTrace [b] * D.toTrace [a] := by
  rw [← D.toTrace_append, ← D.toTrace_append, D.toTrace_eq_iff]
  exact Relation.ReflTransGen.single (by simpa using TraceStep.swap [] [] h)

/-- Independent words commute in `TraceMonoid D`. -/
theorem toTrace_comm_of_wordIndep {u v : List α} (h : D.WordIndep u v) :
    D.toTrace u * D.toTrace v = D.toTrace v * D.toTrace u := by
  rw [← D.toTrace_append, ← D.toTrace_append, D.toTrace_eq_iff]
  exact D.traceEquiv_comm_of_wordIndep h

/-! ### Trace Invariants: Length, Letter Counts, Alphabet, and Reversal -/

/-- `TraceStep` preserves word length. -/
theorem TraceStep.length_eq {D : DependenceAlphabet α} {u v : List α} (h : D.TraceStep u v) :
    u.length = v.length := by
  cases h; simp

/-- `TraceEquiv` preserves word length (`main.tex` line 209). -/
theorem TraceEquiv.length_eq {D : DependenceAlphabet α} {u v : List α} (h : D.TraceEquiv u v) :
    u.length = v.length := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans hs.length_eq

/-- `TraceStep` preserves letter counts. -/
theorem TraceStep.count_eq {D : DependenceAlphabet α} [DecidableEq α] {u v : List α}
    (h : D.TraceStep u v) (c : α) : u.count c = v.count c := by
  cases h with
  | swap p q _ =>
    simp only [List.count_append, List.count_cons]
    omega

/-- `TraceEquiv` preserves letter counts (`main.tex` line 209). -/
theorem TraceEquiv.count_eq {D : DependenceAlphabet α} [DecidableEq α] {u v : List α}
    (h : D.TraceEquiv u v) (c : α) : u.count c = v.count c := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (hs.count_eq c)

/-- `TraceStep` preserves membership of letters. -/
theorem TraceStep.mem_iff {D : DependenceAlphabet α} {u v : List α} (h : D.TraceStep u v) {c : α} :
    c ∈ u ↔ c ∈ v := by
  cases h with
  | swap p q _ =>
    simp only [List.mem_append, List.mem_cons]
    tauto

/-- `TraceEquiv` preserves letter alphabets (`main.tex` line 210). -/
theorem TraceEquiv.mem_iff {D : DependenceAlphabet α} {u v : List α} (h : D.TraceEquiv u v)
    {c : α} : c ∈ u ↔ c ∈ v := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans hs.mem_iff

/-- `TraceStep` commutes with `List.reverse`. -/
theorem TraceStep.reverse {D : DependenceAlphabet α} {u v : List α} (h : D.TraceStep u v) :
    D.TraceStep u.reverse v.reverse := by
  cases h with
  | swap p q hab =>
    have hstep := TraceStep.swap q.reverse p.reverse (D.indep_symm hab)
    simpa [List.reverse_append, List.append_assoc] using hstep

/-- `TraceEquiv` commutes with `List.reverse`. -/
theorem TraceEquiv.reverse {D : DependenceAlphabet α} {u v : List α} (h : D.TraceEquiv u v) :
    D.TraceEquiv u.reverse v.reverse := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail hs.reverse

/-- The length `|t|` of a trace `t ∈ 𝕄`. -/
def traceLength (x : D.TraceMonoid) : ℕ :=
  Quotient.liftOn x List.length fun _ _ h => h.length_eq

/-- Length of `[w]` equals `w.length`. -/
@[simp]
theorem traceLength_toTrace (w : List α) : D.traceLength (D.toTrace w) = w.length := by rfl

/-- Length of `1` is `0`. -/
@[simp]
theorem traceLength_one : D.traceLength 1 = 0 := by rfl

/-- Length is additive under trace multiplication. -/
@[simp]
theorem traceLength_mul (x y : D.TraceMonoid) :
    D.traceLength (x * y) = D.traceLength x + D.traceLength y := by
  obtain ⟨u, rfl⟩ := D.exists_toTrace x
  obtain ⟨v, rfl⟩ := D.exists_toTrace y
  rw [← D.toTrace_append, D.traceLength_toTrace, D.traceLength_toTrace, D.traceLength_toTrace]
  exact List.length_append

/-- A trace has length `0` iff it equals `1`. -/
theorem traceLength_eq_zero_iff {x : D.TraceMonoid} : D.traceLength x = 0 ↔ x = 1 := by
  obtain ⟨u, rfl⟩ := D.exists_toTrace x
  rw [D.traceLength_toTrace, List.length_eq_zero_iff, ← D.toTrace_nil, D.toTrace_eq_iff]
  constructor
  · rintro rfl; exact Relation.ReflTransGen.refl
  · intro h
    have hl := h.length_eq
    simpa using hl

/-- The number of occurrences `|x|_c` of letter `c` in trace `x`. -/
def traceCount [DecidableEq α] (x : D.TraceMonoid) (c : α) : ℕ :=
  Quotient.liftOn x (fun w => w.count c) fun _ _ h => h.count_eq c

/-- Count of `c` in `[w]`. -/
@[simp]
theorem traceCount_toTrace [DecidableEq α] (w : List α) (c : α) :
    D.traceCount (D.toTrace w) c = w.count c := by rfl

/-- Count is additive under multiplication. -/
@[simp]
theorem traceCount_mul [DecidableEq α] (x y : D.TraceMonoid) (c : α) :
    D.traceCount (x * y) c = D.traceCount x c + D.traceCount y c := by
  obtain ⟨u, rfl⟩ := D.exists_toTrace x
  obtain ⟨v, rfl⟩ := D.exists_toTrace y
  rw [← D.toTrace_append, D.traceCount_toTrace, D.traceCount_toTrace, D.traceCount_toTrace]
  exact List.count_append

/-- The alphabet `alph(x) ⊆ Σ` of a trace `x ∈ 𝕄`. -/
def traceAlph (x : D.TraceMonoid) : Set α :=
  Quotient.liftOn x wordAlph fun _ _ h => Set.ext fun _ => h.mem_iff

/-- Alphabet of `[w]`. -/
@[simp]
theorem traceAlph_toTrace (w : List α) : D.traceAlph (D.toTrace w) = wordAlph w := by rfl

/-- Membership in `traceAlph [w]`. -/
theorem mem_traceAlph_toTrace {w : List α} {c : α} : c ∈ D.traceAlph (D.toTrace w) ↔ c ∈ w :=
  Iff.rfl

/-- Alphabet of `1` is empty. -/
@[simp]
theorem traceAlph_one : D.traceAlph 1 = ∅ := by
  rw [← D.toTrace_nil, D.traceAlph_toTrace]
  ext c; simp [wordAlph]

/-- Alphabet of a product is the union of alphabets. -/
@[simp]
theorem traceAlph_mul (x y : D.TraceMonoid) :
    D.traceAlph (x * y) = D.traceAlph x ∪ D.traceAlph y := by
  obtain ⟨u, rfl⟩ := D.exists_toTrace x
  obtain ⟨v, rfl⟩ := D.exists_toTrace y
  rw [← D.toTrace_append, D.traceAlph_toTrace, D.traceAlph_toTrace, D.traceAlph_toTrace]
  ext c
  simp [wordAlph]

/-- A trace has empty alphabet iff it equals `1`. -/
theorem traceAlph_eq_empty_iff {x : D.TraceMonoid} : D.traceAlph x = ∅ ↔ x = 1 := by
  obtain ⟨u, rfl⟩ := D.exists_toTrace x
  constructor
  · intro h
    cases u with
    | nil => rfl
    | cons a u =>
      have : a ∈ (∅ : Set α) := h ▸ List.mem_cons_self
      exact False.elim this
  · intro h
    rw [h]
    exact D.traceAlph_one

/-- Alphabet of a list product contains the alphabet of every factor. -/
theorem traceAlph_subset_prod {xs : List D.TraceMonoid} {x : D.TraceMonoid} (hx : x ∈ xs) :
    D.traceAlph x ⊆ D.traceAlph xs.prod := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.prod_cons, D.traceAlph_mul]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Set.subset_union_left
    · exact (ih hmem).trans Set.subset_union_right

/-- Independence of traces `x ∥ y`. -/
def TraceIndep (x y : D.TraceMonoid) : Prop := D.SetIndep (D.traceAlph x) (D.traceAlph y)

/-- Characterization of `TraceIndep`. -/
theorem traceIndep_iff {x y : D.TraceMonoid} :
    D.TraceIndep x y ↔ ∀ a ∈ D.traceAlph x, ∀ b ∈ D.traceAlph y, D.indep a b := by rfl

/-- Symmetry of `TraceIndep`. -/
theorem TraceIndep.symm {D : DependenceAlphabet α} {x y : D.TraceMonoid} (h : D.TraceIndep x y) :
    D.TraceIndep y x :=
  SetIndep.symm h

/-- `1` is independent of every trace. -/
theorem traceIndep_one_left (x : D.TraceMonoid) : D.TraceIndep 1 x := by
  intro a ha
  simp at ha

/-- Every trace is independent of `1`. -/
theorem traceIndep_one_right (x : D.TraceMonoid) : D.TraceIndep x 1 :=
  (D.traceIndep_one_left x).symm

/-- Independent traces commute. -/
theorem mul_comm_of_traceIndep {x y : D.TraceMonoid} (h : D.TraceIndep x y) : x * y = y * x := by
  obtain ⟨u, rfl⟩ := D.exists_toTrace x
  obtain ⟨v, rfl⟩ := D.exists_toTrace y
  exact D.toTrace_comm_of_wordIndep h

/-- Trace reversal `rev([w]) = [w.reverse]`. -/
def traceReverse (x : D.TraceMonoid) : D.TraceMonoid :=
  Quotient.liftOn x (fun w => D.toTrace w.reverse) fun _ _ h => Quotient.sound h.reverse

/-- Reversal of `[w]`. -/
@[simp]
theorem traceReverse_toTrace (w : List α) :
    D.traceReverse (D.toTrace w) = D.toTrace w.reverse := by rfl

/-- Reversal is an involution. -/
@[simp]
theorem traceReverse_traceReverse (x : D.TraceMonoid) :
    D.traceReverse (D.traceReverse x) = x := by
  obtain ⟨w, rfl⟩ := D.exists_toTrace x
  simp

/-- Reversal reverses multiplication. -/
@[simp]
theorem traceReverse_mul (x y : D.TraceMonoid) :
    D.traceReverse (x * y) = D.traceReverse y * D.traceReverse x := by
  obtain ⟨u, rfl⟩ := D.exists_toTrace x
  obtain ⟨v, rfl⟩ := D.exists_toTrace y
  rw [← D.toTrace_append, D.traceReverse_toTrace, List.reverse_append, D.toTrace_append]
  rfl

/-- Reversal preserves `1`. -/
@[simp]
theorem traceReverse_one : D.traceReverse 1 = 1 := by rfl

/-- Reversal preserves alphabet. -/
@[simp]
theorem traceAlph_traceReverse (x : D.TraceMonoid) :
    D.traceAlph (D.traceReverse x) = D.traceAlph x := by
  obtain ⟨w, rfl⟩ := D.exists_toTrace x
  ext c
  simp [wordAlph]

/-! ### Cori–Perrin Projection Theorem, Cancellation, and Levi's Lemma -/

private theorem list_split_first {a : α} {v : List α} (ha : a ∈ v) :
    ∃ v₁ v₂ : List α, v = v₁ ++ a :: v₂ ∧ a ∉ v₁ := by
  classical
  induction v with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; exact ⟨[], xs, rfl, by simp⟩
    · rcases List.mem_cons.mp ha with rfl | hmem
      · exact False.elim (hxa rfl)
      · obtain ⟨v₁, v₂, rfl, hna⟩ := ih hmem
        exact ⟨x :: v₁, v₂, rfl, by simp [Ne.symm hxa, hna]⟩

private theorem filter_pair_head_ne [DecidableEq α] {a b : α} {v₁ v₂ t : List α}
    (ha_not : a ∉ v₁) (hb : b ∈ v₁)
    (heq : a :: t = (v₁ ++ a :: v₂).filter (fun c => decide (c = a ∨ c = b))) : False := by
  have hmem : b ∈ v₁.filter (fun c => decide (c = a ∨ c = b)) :=
    List.mem_filter.mpr ⟨hb, by simp⟩
  cases hf : v₁.filter (fun c => decide (c = a ∨ c = b)) with
  | nil =>
    rw [hf] at hmem
    simp at hmem
  | cons x xs =>
    have hx : x ∈ v₁.filter (fun c => decide (c = a ∨ c = b)) := by
      rw [hf]; exact List.mem_cons_self
    have hx_v₁ : x ∈ v₁ := (List.mem_filter.mp hx).1
    rw [List.filter_append, hf, List.cons_append] at heq
    exact ha_not ((List.cons.inj heq).1 ▸ hx_v₁)

private def projPair [DecidableEq α] (a b : α) (w : List α) : List α :=
  w.filter (fun c => decide (c = a ∨ c = b))

private theorem projPair_traceStep [DecidableEq α] {a b : α} (hab : D.rel a b)
    {u v : List α} (h : D.TraceStep u v) : projPair a b u = projPair a b v := by
  cases h with
  | swap p q hxy =>
    rename_i x y
    simp only [projPair, List.filter_append, List.filter_cons]
    by_cases hx : x = a ∨ x = b <;> by_cases hy : y = a ∨ y = b
    · exfalso
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy.1 rfl
      · exact hxy.2 hab
      · exact hxy.2 (D.symm hab)
      · exact hxy.1 rfl
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]

private theorem projPair_traceEquiv [DecidableEq α] {a b : α} (hab : D.rel a b)
    {u v : List α} (h : D.TraceEquiv u v) : projPair a b u = projPair a b v := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (D.projPair_traceStep hab hs)

/-- **Cori–Perrin Projection Theorem**: two words `u, v ∈ Σ*` are trace-equivalent iff their
projections onto every dependent pair `{a, b}` (`(a, b) ∈ D`) coincide. -/
theorem traceEquiv_iff_filter_pair_eq [DecidableEq α] {u v : List α} :
    D.TraceEquiv u v ↔
      ∀ a b : α, D.rel a b →
        u.filter (fun c => decide (c = a ∨ c = b)) =
        v.filter (fun c => decide (c = a ∨ c = b)) := by
  constructor
  · intro h a b hab
    exact D.projPair_traceEquiv hab h
  · intro hproj
    induction u generalizing v with
    | nil =>
      cases v with
      | nil => exact Relation.ReflTransGen.refl
      | cons b v =>
        have h := hproj b b (D.refl b)
        simp at h
    | cons a u ih =>
      have ha_mem : a ∈ v := by
        have h := hproj a a (D.refl a)
        simp only [List.filter_cons, or_self, decide_true, ↓reduceIte] at h
        have hmem : a ∈ v.filter (fun c => decide (c = a)) := by
          rw [← h]; exact List.mem_cons_self
        exact (List.mem_filter.mp hmem).1
      obtain ⟨v₁, v₂, rfl, ha_not_v₁⟩ := list_split_first ha_mem
      have hind : ∀ b ∈ v₁, D.indep a b := by
        intro b hb
        rw [D.indep_iff_not_rel]
        intro hab
        have h := hproj a b hab
        simp only [List.filter_cons, true_or, decide_true, ↓reduceIte] at h
        exact filter_pair_head_ne ha_not_v₁ hb h
      have hswap : D.TraceEquiv (a :: (v₁ ++ v₂)) (v₁ ++ a :: v₂) := by
        have h1 := D.traceEquiv_cons_append_of_indep hind
        simpa [List.append_assoc] using h1.append (TraceEquiv.refl D v₂)
      have hproj' : ∀ x y : α, D.rel x y →
          u.filter (fun c => decide (c = x ∨ c = y)) =
          (v₁ ++ v₂).filter (fun c => decide (c = x ∨ c = y)) := by
        intro x y hxy
        have h1 := hproj x y hxy
        have h2 := D.projPair_traceEquiv hxy hswap
        have h3 : (a :: u).filter (fun c => decide (c = x ∨ c = y)) =
            (a :: (v₁ ++ v₂)).filter (fun c => decide (c = x ∨ c = y)) := h1.trans h2.symm
        simp only [List.filter_cons] at h3
        split_ifs at h3
        · exact (List.cons.inj h3).2
        · exact h3
      exact ((TraceEquiv.refl D [a]).append (ih hproj')).trans hswap

/-- Equality of traces in terms of dependent-pair projections. -/
theorem toTrace_eq_iff_filter_pair_eq [DecidableEq α] {u v : List α} :
    D.toTrace u = D.toTrace v ↔
      ∀ a b : α, D.rel a b →
        u.filter (fun c => decide (c = a ∨ c = b)) =
        v.filter (fun c => decide (c = a ∨ c = b)) :=
  (D.toTrace_eq_iff).trans D.traceEquiv_iff_filter_pair_eq

/-- Left cancellation in `TraceMonoid D`. -/
theorem trace_mul_left_cancel {x y z : D.TraceMonoid} (h : x * y = x * z) : y = z := by
  classical
  obtain ⟨u, rfl⟩ := D.exists_toTrace x
  obtain ⟨v, rfl⟩ := D.exists_toTrace y
  obtain ⟨w, rfl⟩ := D.exists_toTrace z
  rw [← D.toTrace_append, ← D.toTrace_append, D.toTrace_eq_iff_filter_pair_eq] at h
  rw [D.toTrace_eq_iff_filter_pair_eq]
  intro a b hab
  have h1 := h a b hab
  simp only [List.filter_append] at h1
  exact List.append_cancel_left h1

/-- Right cancellation in `TraceMonoid D`. -/
theorem trace_mul_right_cancel {x y z : D.TraceMonoid} (h : y * x = z * x) : y = z := by
  have hr : D.traceReverse x * D.traceReverse y = D.traceReverse x * D.traceReverse z := by
    rw [← D.traceReverse_mul, ← D.traceReverse_mul, h]
  have h2 := D.trace_mul_left_cancel hr
  simpa using congrArg D.traceReverse h2

/-- Left single-letter factorization: `[a] * x = [b] * y`. -/
theorem toTrace_singleton_mul_eq_iff {a b : α} {x y : D.TraceMonoid} :
    D.toTrace [a] * x = D.toTrace [b] * y ↔
      (a = b ∧ x = y) ∨
      (D.indep a b ∧ ∃ z : D.TraceMonoid, x = D.toTrace [b] * z ∧ y = D.toTrace [a] * z) := by
  classical
  constructor
  · intro h
    by_cases hab : a = b
    · subst hab
      exact Or.inl ⟨rfl, D.trace_mul_left_cancel h⟩
    · obtain ⟨u, rfl⟩ := D.exists_toTrace x
      obtain ⟨v, rfl⟩ := D.exists_toTrace y
      have h' := h
      rw [← D.toTrace_append, ← D.toTrace_append, D.toTrace_eq_iff_filter_pair_eq] at h'
      have hind : D.indep a b := by
        rw [D.indep_iff_not_rel]
        intro hrel
        have hp := h' a b hrel
        simp only [List.singleton_append, List.filter_cons, true_or, or_true, decide_true,
          ↓reduceIte] at hp
        exact hab (List.cons.inj hp).1
      have hb_mem : b ∈ u := by
        have hp := h' b b (D.refl b)
        simp only [List.singleton_append, List.filter_cons, or_self, decide_true, ↓reduceIte,
          hab, decide_false, Bool.false_eq_true] at hp
        have : b ∈ u.filter (fun c => decide (c = b)) := by
          rw [hp]; exact List.mem_cons_self
        exact (List.mem_filter.mp this).1
      obtain ⟨u₁, u₂, rfl, hb_not_u₁⟩ := list_split_first hb_mem
      have hbu₁ : ∀ c ∈ u₁, D.indep b c := by
        intro c hc
        rw [D.indep_iff_not_rel]
        intro hbc
        have hp := h' b c hbc
        have hac : a ≠ c := by
          rintro rfl
          exact hind.2 (D.symm hbc)
        simp only [List.singleton_append, List.filter_cons, hab, hac, or_self, decide_false,
          Bool.false_eq_true, ↓reduceIte, true_or, decide_true] at hp
        exact filter_pair_head_ne hb_not_u₁ hc hp.symm
      have hu_eq : D.toTrace (u₁ ++ b :: u₂) = D.toTrace [b] * D.toTrace (u₁ ++ u₂) := by
        rw [← D.toTrace_append, D.toTrace_eq_iff]
        have hsw := (D.traceEquiv_cons_append_of_indep hbu₁).append (TraceEquiv.refl D u₂)
        simpa [List.append_assoc] using hsw.symm
      refine Or.inr ⟨hind, D.toTrace (u₁ ++ u₂), hu_eq, ?_⟩
      rw [hu_eq, ← mul_assoc, D.toTrace_singleton_comm hind, mul_assoc] at h
      exact (D.trace_mul_left_cancel h).symm
  · rintro (⟨rfl, rfl⟩ | ⟨hind, z, rfl, rfl⟩)
    · rfl
    · rw [← mul_assoc, D.toTrace_singleton_comm hind, mul_assoc]

/-- Right single-letter factorization: `x * [a] = y * [b]`. -/
theorem mul_toTrace_singleton_eq_iff {a b : α} {x y : D.TraceMonoid} :
    x * D.toTrace [a] = y * D.toTrace [b] ↔
      (a = b ∧ x = y) ∨
      (D.indep a b ∧ ∃ z : D.TraceMonoid, x = z * D.toTrace [b] ∧ y = z * D.toTrace [a]) := by
  have hrev : x * D.toTrace [a] = y * D.toTrace [b] ↔
      D.toTrace [a] * D.traceReverse x = D.toTrace [b] * D.traceReverse y := by
    constructor
    · intro h; simpa using congrArg D.traceReverse h
    · intro h; simpa using congrArg D.traceReverse h
  rw [hrev, D.toTrace_singleton_mul_eq_iff]
  constructor
  · rintro (⟨rfl, hx⟩ | ⟨hind, z, hx, hy⟩)
    · exact Or.inl ⟨rfl, by simpa using congrArg D.traceReverse hx⟩
    · exact Or.inr ⟨hind, D.traceReverse z, by simpa using congrArg D.traceReverse hx,
        by simpa using congrArg D.traceReverse hy⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hind, z, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hind, D.traceReverse z, by simp, by simp⟩

/-- A trace `[w]` has right factor `[a]` iff `w` splits as `u ++ a :: v` with `a ∥ v`. -/
theorem exists_split_of_mul_toTrace_singleton {w : List α} {x : D.TraceMonoid} {a : α}
    (h : D.toTrace w = x * D.toTrace [a]) :
    ∃ u v : List α, w = u ++ a :: v ∧ (∀ c ∈ v, D.indep a c) ∧ x = D.toTrace (u ++ v) := by
  classical
  have ha_mem : a ∈ w := by
    have : a ∈ D.traceAlph (D.toTrace w) := by
      rw [h, D.traceAlph_mul]
      exact Or.inr List.mem_cons_self
    exact this
  obtain ⟨v', u', hrev, ha_not_v'⟩ := list_split_first (List.mem_reverse.mpr ha_mem)
  have hw : w = u'.reverse ++ a :: v'.reverse := by
    simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse hrev
  have hind : ∀ c ∈ v'.reverse, D.indep a c := by
    intro c hc
    rw [D.indep_iff_not_rel]
    intro hac
    obtain ⟨ux, rfl⟩ := D.exists_toTrace x
    have hrev_eq : D.toTrace w.reverse = D.toTrace (a :: ux.reverse) := by
      have h1 := congrArg D.traceReverse h
      rw [D.traceReverse_toTrace, D.traceReverse_mul, D.traceReverse_toTrace,
        D.traceReverse_toTrace, ← D.toTrace_append] at h1
      simpa using h1
    rw [hrev, D.toTrace_eq_iff_filter_pair_eq] at hrev_eq
    have hp := hrev_eq a c hac
    simp only [List.filter_cons, true_or, decide_true, ↓reduceIte] at hp
    exact filter_pair_head_ne ha_not_v' (List.mem_reverse.mp hc) hp.symm
  refine ⟨u'.reverse, v'.reverse, hw, hind, ?_⟩
  have htw : D.toTrace w = D.toTrace (u'.reverse ++ v'.reverse) * D.toTrace [a] := by
    rw [hw, ← D.toTrace_append, D.toTrace_eq_iff]
    have hsw := (TraceEquiv.refl D u'.reverse).append (D.traceEquiv_cons_append_of_indep hind)
    simpa [List.append_assoc] using hsw
  exact D.trace_mul_right_cancel (h.symm.trans htw)

/-- **Levi's Lemma (2-factor version)**: if `x₁ * x₂ = y₁ * y₂` in `TraceMonoid D`, then there
exist traces `u, v, w, z` such that `x₁ = u * v`, `x₂ = w * z`, `y₁ = u * w`, `y₂ = v * z`,
and `v ∥ w` (`[DieR95, Prop. 3.2.3]`). -/
theorem levi_lemma {x₁ x₂ y₁ y₂ : D.TraceMonoid} (h : x₁ * x₂ = y₁ * y₂) :
    ∃ u v w z : D.TraceMonoid,
      x₁ = u * v ∧ x₂ = w * z ∧ y₁ = u * w ∧ y₂ = v * z ∧ D.TraceIndep v w := by
  suffices ∀ n : ℕ, ∀ x₁ x₂ y₁ y₂ : D.TraceMonoid,
      D.traceLength x₁ + D.traceLength y₁ = n → x₁ * x₂ = y₁ * y₂ →
      ∃ u v w z : D.TraceMonoid,
        x₁ = u * v ∧ x₂ = w * z ∧ y₁ = u * w ∧ y₂ = v * z ∧ D.TraceIndep v w from
    this (D.traceLength x₁ + D.traceLength y₁) x₁ x₂ y₁ y₂ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x₁ x₂ y₁ y₂ hlen h
    obtain ⟨u₁, rfl⟩ := D.exists_toTrace x₁
    obtain ⟨v₁, rfl⟩ := D.exists_toTrace y₁
    cases u₁ with
    | nil =>
      refine ⟨1, 1, D.toTrace v₁, y₂, by simp, ?_, by simp, by simp, D.traceIndep_one_left _⟩
      simpa using h
    | cons a u₁ =>
      cases v₁ with
      | nil =>
        refine ⟨1, D.toTrace (a :: u₁), 1, x₂, by simp, by simp, by simp, ?_,
          D.traceIndep_one_right _⟩
        simpa using h.symm
      | cons b v₁ =>
        have ha : D.toTrace (a :: u₁) = D.toTrace [a] * D.toTrace u₁ := by
          rw [← D.toTrace_append]; rfl
        have hb : D.toTrace (b :: v₁) = D.toTrace [b] * D.toTrace v₁ := by
          rw [← D.toTrace_append]; rfl
        rw [ha, hb, mul_assoc, mul_assoc] at h
        rcases D.toTrace_singleton_mul_eq_iff.mp h with ⟨rfl, hrest⟩ | ⟨hind, t, ht₁, ht₂⟩
        · have hlt : D.traceLength (D.toTrace u₁) + D.traceLength (D.toTrace v₁) < n := by
            simp only [traceLength_toTrace, List.length_cons] at hlen ⊢
            omega
          obtain ⟨u, v, w, z, hx₁, hx₂, hy₁, hy₂, hvw⟩ := ih _ hlt _ _ _ _ rfl hrest
          refine ⟨D.toTrace [a] * u, v, w, z, ?_, hx₂, ?_, hy₂, hvw⟩
          · rw [ha, hx₁, mul_assoc]
          · rw [hb, hy₁, mul_assoc]
        · have hlt₁ : D.traceLength (D.toTrace u₁) + D.traceLength (D.toTrace [b]) < n := by
            simp only [traceLength_toTrace, List.length_cons, List.length_nil] at hlen ⊢
            omega
          obtain ⟨p₁, p₂, q₁, q₂, hu₁, hx₂, hbq, htq, hpq⟩ := ih _ hlt₁ _ _ _ _ rfl ht₁
          have hlen_b : D.traceLength p₁ + D.traceLength q₁ = 1 := by
            simpa using (congrArg D.traceLength hbq).symm
          rcases Nat.eq_zero_or_pos (D.traceLength p₁) with hp₁0 | hp₁pos
          · have hp₁ : p₁ = 1 := D.traceLength_eq_zero_iff.mp hp₁0
            subst hp₁
            have hq₁ : q₁ = D.toTrace [b] := by simpa using hbq.symm
            subst hq₁
            have hlt₂ : D.traceLength (D.toTrace [a] * p₂) + D.traceLength (D.toTrace v₁) < n := by
              have hlen_p₂ : D.traceLength p₂ = u₁.length := by
                simpa using congrArg D.traceLength hu₁.symm
              simp only [traceLength_mul, traceLength_toTrace, List.length_cons, List.length_nil,
                hlen_p₂] at hlen ⊢
              omega
            have h_eq₂ : (D.toTrace [a] * p₂) * q₂ = D.toTrace v₁ * y₂ := by
              rw [mul_assoc, ← htq, ht₂]
            obtain ⟨u', v', w', z', hap₂, hq₂, hv₁, hy₂, hv'w'⟩ := ih _ hlt₂ _ _ _ _ rfl h_eq₂
            have hab_p₂ : D.TraceIndep (D.toTrace [a] * p₂) (D.toTrace [b]) := by
              intro c hc d hd
              rw [D.traceAlph_mul] at hc
              rcases hc with hca | hcp
              · simp only [mem_traceAlph_toTrace, List.mem_singleton] at hca hd
                subst hca; subst hd; exact hind
              · exact hpq c hcp d hd
            have hu'b : D.TraceIndep u' (D.toTrace [b]) := fun c hc d hd =>
              hab_p₂ c (by rw [hap₂, D.traceAlph_mul]; exact Or.inl hc) d hd
            have hv'b : D.TraceIndep v' (D.toTrace [b]) := fun c hc d hd =>
              hab_p₂ c (by rw [hap₂, D.traceAlph_mul]; exact Or.inr hc) d hd
            refine ⟨u', v', D.toTrace [b] * w', z', ?_, ?_, ?_, hy₂, ?_⟩
            · rw [ha, hu₁, one_mul, hap₂]
            · rw [hx₂, hq₂, mul_assoc]
            · rw [hb, hv₁, ← mul_assoc, D.mul_comm_of_traceIndep hu'b.symm, mul_assoc]
            · intro c hc d hd
              rw [D.traceAlph_mul] at hd
              rcases hd with hdb | hdw
              · exact hv'b c hc d hdb
              · exact hv'w' c hc d hdw
          · have hq₁0 : D.traceLength q₁ = 0 := by omega
            have hq₁ : q₁ = 1 := D.traceLength_eq_zero_iff.mp hq₁0
            subst hq₁
            have hp₁ : p₁ = D.toTrace [b] := by simpa using hbq.symm
            subst hp₁
            have hlt₂ : D.traceLength (D.toTrace [a] * p₂) + D.traceLength (D.toTrace v₁) < n := by
              have hlen_p₂ : 1 + D.traceLength p₂ = u₁.length := by
                simpa using (congrArg D.traceLength hu₁).symm
              simp only [traceLength_mul, traceLength_toTrace, List.length_cons, List.length_nil]
                at hlen ⊢
              omega
            have h_eq₂ : (D.toTrace [a] * p₂) * q₂ = D.toTrace v₁ * y₂ := by
              rw [mul_assoc, ← htq, ht₂]
            obtain ⟨u', v', w', z', hap₂, hq₂, hv₁, hy₂, hv'w'⟩ := ih _ hlt₂ _ _ _ _ rfl h_eq₂
            refine ⟨D.toTrace [b] * u', v', w', z', ?_, ?_, ?_, hy₂, hv'w'⟩
            · rw [ha, hu₁, ← mul_assoc, D.toTrace_singleton_comm hind, mul_assoc, hap₂, mul_assoc]
            · rw [hx₂, one_mul, hq₂]
            · rw [hb, hv₁, mul_assoc]

/-- **`n`-factor Levi's Lemma** (`main.tex` lines 859–867, citing `[DieR95, Prop. 3.2.3]`):
if `x * y = xs.prod` for a list of traces `xs`, then there exist pairs `(xᵢ, yᵢ)` of the same
length such that `xs[i] = xᵢ * yᵢ`, `yᵢ ∥ xⱼ` for all `i < j`, `x = ∏ xᵢ`, and `y = ∏ yᵢ`. -/
theorem levi_lemma_list {x y : D.TraceMonoid} {xs : List D.TraceMonoid}
    (h : x * y = xs.prod) :
    ∃ ps : List (D.TraceMonoid × D.TraceMonoid),
      ∃ hlen : ps.length = xs.length,
        (∀ (i : ℕ) (hi : i < xs.length),
          xs[i] = (ps[i]'(hlen.symm ▸ hi)).1 * (ps[i]'(hlen.symm ▸ hi)).2) ∧
        (∀ (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length),
          i < j → D.TraceIndep ps[i].2 ps[j].1) ∧
        x = (ps.map Prod.fst).prod ∧
        y = (ps.map Prod.snd).prod := by
  induction xs generalizing x y with
  | nil =>
    simp only [List.prod_nil] at h
    have hx : x = 1 := by
      have hl := congrArg D.traceLength h
      simp only [traceLength_mul, traceLength_one] at hl
      exact D.traceLength_eq_zero_iff.mp (by omega)
    have hy : y = 1 := by simpa [hx] using h
    exact ⟨[], rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ _ hi => absurd hi (Nat.not_lt_zero _), by simp [hx], by simp [hy]⟩
  | cons a xs ih =>
    simp only [List.prod_cons] at h
    obtain ⟨x₁, y₁, x', y', ha, hprod, hx, hy, hyx'⟩ := D.levi_lemma h.symm
    obtain ⟨ps, hlen, hmatch, hind, hx', hy'⟩ := ih hprod.symm
    refine ⟨(x₁, y₁) :: ps, by simp [hlen], ?_, ?_, by simp [hx, hx'], by simp [hy, hy']⟩
    · intro i hi
      cases i with
      | zero => exact ha
      | succ k => exact hmatch k (Nat.lt_of_succ_lt_succ hi)
    · intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ l =>
          intro c hc d hd
          apply hyx' c hc d
          rw [hx']
          exact D.traceAlph_subset_prod
            (List.mem_map.mpr ⟨ps[l]'(Nat.lt_of_succ_lt_succ hj), List.getElem_mem _, rfl⟩) hd
      | succ k =>
        cases j with
        | zero => omega
        | succ l =>
          exact hind k l (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (Nat.lt_of_succ_lt_succ hij)

/-! ### Three Special Cases of Trace Monoids (`main.tex` lines 222–233) -/

/-- When `D = Σ × Σ`, `TraceMonoid D` is isomorphic to `FreeMonoid α`
(`main.tex` lines 222–224). -/
def traceMonoid_top_equiv (hD : ∀ a b : α, D.rel a b) :
    D.TraceMonoid ≃* FreeMonoid α where
  toFun := Quotient.lift FreeMonoid.ofList fun u v h => by
    have : u = v := by
      induction h with
      | refl => rfl
      | tail _ hs ih =>
        cases hs with
        | swap _ _ hab => exact False.elim (hab.2 (hD _ _))
    rw [this]
  invFun := D.toTraceHom
  left_inv x := Quotient.inductionOn x fun _ => rfl
  right_inv _ := rfl
  map_mul' x y := by
    obtain ⟨u, rfl⟩ := D.exists_toTrace x
    obtain ⟨v, rfl⟩ := D.exists_toTrace y
    rfl

/-- When `D = {(a, a) | a ∈ Σ}` (all distinct letters independent), `TraceMonoid D` is isomorphic
to `Multiplicative (α →₀ ℕ)` (`main.tex` lines 226–229). -/
noncomputable def traceMonoid_eq_equiv [DecidableEq α]
    (hD : ∀ a b : α, D.rel a b ↔ a = b) :
    D.TraceMonoid ≃* Multiplicative (α →₀ ℕ) := by
  classical
  have hfold_apply : ∀ (w : List α) (a : α),
      (w.foldr (fun c (f : α →₀ ℕ) => Finsupp.single c 1 + f) 0) a = w.count a := by
    intro w a
    induction w with
    | nil => simp
    | cons c cs ih =>
      simp only [List.foldr_cons, Finsupp.add_apply, Finsupp.single_apply, ih, List.count_cons,
        beq_iff_eq]
      by_cases hca : c = a
      · subst hca; simp [Nat.add_comm]
      · simp [hca]
  have hfold_append : ∀ u v : List α,
      (u ++ v).foldr (fun c (f : α →₀ ℕ) => Finsupp.single c 1 + f) 0 =
      u.foldr (fun c (f : α →₀ ℕ) => Finsupp.single c 1 + f) 0 +
      v.foldr (fun c (f : α →₀ ℕ) => Finsupp.single c 1 + f) 0 := by
    intro u v
    ext a
    rw [Finsupp.add_apply, hfold_apply, hfold_apply, hfold_apply, List.count_append]
  let fwdHom : D.TraceMonoid →* Multiplicative (α →₀ ℕ) :=
    { toFun := Quotient.lift
        (fun w => Multiplicative.ofAdd
          (w.foldr (fun c (f : α →₀ ℕ) => Finsupp.single c 1 + f) 0))
        fun u v h => by
          apply congrArg Multiplicative.ofAdd
          ext a
          rw [hfold_apply, hfold_apply]
          exact h.count_eq a
      map_one' := rfl
      map_mul' := fun x y => by
        obtain ⟨u, rfl⟩ := D.exists_toTrace x
        obtain ⟨v, rfl⟩ := D.exists_toTrace y
        change Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
        rw [← ofAdd_add, hfold_append] }
  have hbij : Function.Bijective fwdHom := by
    constructor
    · intro x y hxy
      obtain ⟨u, rfl⟩ := D.exists_toTrace x
      obtain ⟨v, rfl⟩ := D.exists_toTrace y
      rw [D.toTrace_eq_iff_filter_pair_eq]
      intro a b hab
      have heq : a = b := (hD a b).mp hab
      subst heq
      have hcnt : u.count a = v.count a := by
        have h1 : (u.foldr (fun c (f : α →₀ ℕ) => Finsupp.single c 1 + f) 0) a =
            (v.foldr (fun c (f : α →₀ ℕ) => Finsupp.single c 1 + f) 0) a :=
          congrArg (fun m => (Multiplicative.toAdd m) a) hxy
        rw [hfold_apply, hfold_apply] at h1
        exact h1
      have hfilt : ∀ w : List α,
          w.filter (fun c => decide (c = a ∨ c = a)) = List.replicate (w.count a) a := by
        intro w
        induction w with
        | nil => simp
        | cons c cs ihw =>
          simp only [or_self] at ihw ⊢
          simp only [List.filter_cons, List.count_cons, beq_iff_eq]
          by_cases hca : c = a
          · subst hca; simp [ihw, List.replicate_succ]
          · simp [hca, ihw]
      rw [hfilt, hfilt, hcnt]
    · intro m
      let f : α →₀ ℕ := Multiplicative.toAdd m
      let w : List α := f.support.toList.flatMap fun a => List.replicate (f a) a
      refine ⟨D.toTrace w, ?_⟩
      change Multiplicative.ofAdd _ = m
      have hm_eq : Multiplicative.ofAdd f = m := rfl
      rw [← hm_eq]
      apply congrArg Multiplicative.ofAdd
      ext a
      rw [hfold_apply]
      have hnodup : f.support.toList.Nodup := Finset.nodup_toList _
      have hcount_flat : ∀ (l : List α), l.Nodup →
          (l.flatMap fun b => List.replicate (f b) b).count a = if a ∈ l then f a else 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons b bs ih =>
          rw [List.nodup_cons] at hl
          simp only [List.flatMap_cons, List.count_append, List.count_replicate, beq_iff_eq,
            ih hl.2, List.mem_cons]
          by_cases hba : b = a
          · subst hba
            simp [hl.1]
          · have hab : a ≠ b := Ne.symm hba
            simp [hba, hab]
      rw [hcount_flat _ hnodup]
      by_cases ha : a ∈ f.support
      · simp [Finset.mem_toList.mpr ha]
      · simp only [Finset.mem_toList, ha, ↓reduceIte]
        exact (Finsupp.notMem_support_iff.mp ha).symm
  exact MulEquiv.ofBijective fwdHom hbij

/-- When `Σ = A ⊕ B` and `D = A² ∪ B²`, `TraceMonoid D` is isomorphic to
`FreeMonoid A × FreeMonoid B` (`main.tex` lines 231–233). -/
def traceMonoid_sum_equiv {A B : Type u} (D : DependenceAlphabet (A ⊕ B))
    (hD : ∀ x y : A ⊕ B, D.rel x y ↔ (x.isLeft ∧ y.isLeft) ∨ (x.isRight ∧ y.isRight)) :
    D.TraceMonoid ≃* FreeMonoid A × FreeMonoid B := by
  let projA : List (A ⊕ B) → List A := List.filterMap fun
    | Sum.inl a => some a
    | Sum.inr _ => none
  let projB : List (A ⊕ B) → List B := List.filterMap fun
    | Sum.inl _ => none
    | Sum.inr b => some b
  have hA_step : ∀ {u v}, D.TraceStep u v → projA u = projA v := by
    intro u v hs
    cases hs with
    | swap p q hab =>
      rename_i x y
      simp only [projA, List.filterMap_append, List.filterMap_cons]
      cases x <;> cases y
      · exact False.elim (hab.2 ((hD _ _).mpr (Or.inl ⟨rfl, rfl⟩)))
      · rfl
      · rfl
      · exact False.elim (hab.2 ((hD _ _).mpr (Or.inr ⟨rfl, rfl⟩)))
  have hB_step : ∀ {u v}, D.TraceStep u v → projB u = projB v := by
    intro u v hs
    cases hs with
    | swap p q hab =>
      rename_i x y
      simp only [projB, List.filterMap_append, List.filterMap_cons]
      cases x <;> cases y
      · exact False.elim (hab.2 ((hD _ _).mpr (Or.inl ⟨rfl, rfl⟩)))
      · rfl
      · rfl
      · exact False.elim (hab.2 ((hD _ _).mpr (Or.inr ⟨rfl, rfl⟩)))
  have hA_eq : ∀ {u v}, D.TraceEquiv u v → projA u = projA v := by
    intro u v h
    induction h with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hA_step hs)
  have hB_eq : ∀ {u v}, D.TraceEquiv u v → projB u = projB v := by
    intro u v h
    induction h with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hB_step hs)
  have h_reconstruct : ∀ w : List (A ⊕ B),
      D.TraceEquiv w ((projA w).map Sum.inl ++ (projB w).map Sum.inr) := by
    intro w
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons x xs ih =>
      cases x with
      | inl a =>
        simpa [projA, projB] using (TraceEquiv.refl D [Sum.inl a]).append ih
      | inr b =>
        have hind : ∀ y ∈ (projA xs).map Sum.inl, D.indep (Sum.inr b) y := by
          intro y hy
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
          rw [D.indep_iff_not_rel, hD]
          simp
        have h1 : D.TraceEquiv (Sum.inr b :: xs)
            (Sum.inr b :: ((projA xs).map Sum.inl ++ (projB xs).map Sum.inr)) :=
          (TraceEquiv.refl D [Sum.inr b]).append ih
        have h2 : D.TraceEquiv ((Sum.inr b :: (projA xs).map Sum.inl) ++ (projB xs).map Sum.inr)
            (((projA xs).map Sum.inl ++ [Sum.inr b]) ++ (projB xs).map Sum.inr) :=
          (D.traceEquiv_cons_append_of_indep hind).append (TraceEquiv.refl D _)
        simpa [projA, projB, List.append_assoc] using h1.trans h2
  have hA_inv : ∀ (u : List A) (v : List B),
      projA (u.map Sum.inl ++ v.map Sum.inr) = u := by
    intro u v
    simp only [projA, List.filterMap_append, List.filterMap_map]
    have h1 : List.filterMap (fun a => some a) u = u := by
      induction u with
      | nil => rfl
      | cons a as ih => simp [ih]
    have h2 : List.filterMap (fun (_ : B) => (none : Option A)) v = [] := by
      induction v with
      | nil => rfl
      | cons b bs ih => simp [ih]
    change List.filterMap (fun a => some a) u ++
      List.filterMap (fun (_ : B) => (none : Option A)) v = u
    rw [h1, h2, List.append_nil]
  have hB_inv : ∀ (u : List A) (v : List B),
      projB (u.map Sum.inl ++ v.map Sum.inr) = v := by
    intro u v
    simp only [projB, List.filterMap_append, List.filterMap_map]
    have h1 : List.filterMap (fun (_ : A) => (none : Option B)) u = [] := by
      induction u with
      | nil => rfl
      | cons a as ih => simp [ih]
    have h2 : List.filterMap (fun b => some b) v = v := by
      induction v with
      | nil => rfl
      | cons b bs ih => simp [ih]
    change List.filterMap (fun (_ : A) => (none : Option B)) u ++
      List.filterMap (fun b => some b) v = v
    rw [h1, h2, List.nil_append]
  exact
    { toFun := Quotient.lift (fun w => (FreeMonoid.ofList (projA w), FreeMonoid.ofList (projB w)))
        fun _ _ h => Prod.ext (congrArg FreeMonoid.ofList (hA_eq h))
          (congrArg FreeMonoid.ofList (hB_eq h))
      invFun := fun p => D.toTrace (p.1.toList.map Sum.inl ++ p.2.toList.map Sum.inr)
      left_inv := fun x => by
        obtain ⟨w, rfl⟩ := D.exists_toTrace x
        exact (D.toTrace_eq_iff.mpr (h_reconstruct w)).symm
      right_inv := fun ⟨u, v⟩ => by
        apply Prod.ext
        · exact congrArg FreeMonoid.ofList (hA_inv u.toList v.toList)
        · exact congrArg FreeMonoid.ofList (hB_inv u.toList v.toList)
      map_mul' := fun x y => by
        obtain ⟨u, rfl⟩ := D.exists_toTrace x
        obtain ⟨v, rfl⟩ := D.exists_toTrace y
        apply Prod.ext
        · change FreeMonoid.ofList (projA (u ++ v)) =
            FreeMonoid.ofList (projA u) * FreeMonoid.ofList (projA v)
          simp [projA, List.filterMap_append, FreeMonoid.ofList_append]
        · change FreeMonoid.ofList (projB (u ++ v)) =
            FreeMonoid.ofList (projB u) * FreeMonoid.ofList (projB v)
          simp [projB, List.filterMap_append, FreeMonoid.ofList_append] }

/-! ### Rational and Recognizable Trace Languages (`main.tex` lines 281–299) -/

/-- The trace language `[L] = {[u] | u ∈ L}` induced by a word language `L ⊆ Σ*`
(`main.tex` lines 284–285). -/
def traceImage (L : Language α) : Set D.TraceMonoid := D.toTrace '' L

/-- The word language `{u ∈ Σ* | [u] ∈ 𝔏}` representing a trace language `𝔏 ⊆ 𝕄`
(`main.tex` line 288). -/
def tracePreimage (K : Set D.TraceMonoid) : Language α := D.toTrace ⁻¹' K

/-- Membership in `traceImage`. -/
theorem mem_traceImage {L : Language α} {x : D.TraceMonoid} :
    x ∈ D.traceImage L ↔ ∃ w ∈ L, D.toTrace w = x := by rfl

/-- Membership in `tracePreimage`. -/
theorem mem_tracePreimage {K : Set D.TraceMonoid} {w : List α} :
    w ∈ D.tracePreimage K ↔ D.toTrace w ∈ K := by rfl

/-- A trace language `𝔏 ⊆ 𝕄` is *recognizable* if `{u ∈ Σ* | [u] ∈ 𝔏}` is regular
(`main.tex` lines 287–288). -/
def IsRecognizable (K : Set D.TraceMonoid) : Prop := (D.tracePreimage K).IsRegular

/-- Characterization of `IsRecognizable`. -/
theorem isRecognizable_iff {K : Set D.TraceMonoid} :
    D.IsRecognizable K ↔ (D.tracePreimage K).IsRegular := by rfl

/-- A trace language `𝔏 ⊆ 𝕄` is *rational* if `𝔏 = [L]` for some regular word language `L`
(`main.tex` lines 288–290). -/
def IsRational (K : Set D.TraceMonoid) : Prop :=
  ∃ L : Language α, L.IsRegular ∧ K = D.traceImage L

/-- Characterization of `IsRational`. -/
theorem isRational_iff {K : Set D.TraceMonoid} :
    D.IsRational K ↔ ∃ L : Language α, L.IsRegular ∧ K = D.traceImage L := by rfl

/-- Every recognizable trace language is rational (`main.tex` lines 290–291). -/
theorem IsRecognizable.isRational {K : Set D.TraceMonoid} (hK : D.IsRecognizable K) :
    D.IsRational K := by
  refine ⟨D.tracePreimage K, hK, ?_⟩
  ext x
  simp only [traceImage, tracePreimage, Set.mem_image, Set.mem_preimage]
  constructor
  · intro hx
    obtain ⟨w, rfl⟩ := D.exists_toTrace x
    exact ⟨w, hx, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact hw

/-- For independent letters `a ∥ b`, the trace language `{[ab]ⁿ | n ∈ ℕ}` is rational but not
recognizable (`main.tex` lines 291–294). -/
theorem exists_rational_not_recognizable {a b : α} (hab : D.indep a b) :
    ∃ K : Set D.TraceMonoid, D.IsRational K ∧ ¬ D.IsRecognizable K := by
  classical
  let K : Set D.TraceMonoid := {x | ∃ n : ℕ, x = (D.toTrace [a, b]) ^ n}
  refine ⟨K, ?_, ?_⟩
  · refine ⟨KStar.kstar ({[a, b]} : Language α), ?_, ?_⟩
    · refine Cslib.Language.IsRegular.kstar ?_
      have hmul : ({[a]} : Language α) * ({[b]} : Language α) = ({[a, b]} : Language α) := by
        ext w; simp [Language.mem_mul, eq_comm]
      rw [← hmul]
      exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char a)
        (Cslib.Language.IsRegular.char b)
    · ext x
      simp only [K, traceImage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, rfl⟩
        refine ⟨(List.replicate n [a, b]).flatten, ?_, ?_⟩
        · exact Language.mem_kstar.mpr ⟨List.replicate n [a, b], rfl, fun y hy => by
            simpa using List.eq_of_mem_replicate hy⟩
        · induction n with
          | zero => simp
          | succ n ih =>
            simp only [List.replicate_succ, List.flatten_cons, D.toTrace_append, ih, pow_succ']
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hw
        refine ⟨L.length, ?_⟩
        clear hw
        induction L with
        | nil => simp
        | cons y ys ih =>
          have hy : y = [a, b] := hL y List.mem_cons_self
          have hys : ∀ z ∈ ys, z ∈ ({[a, b]} : Language α) :=
            fun z hz => hL z (List.mem_cons_of_mem y hz)
          simp only [List.flatten_cons, hy, D.toTrace_append, List.length_cons, pow_succ', ih hys]
  · intro hrec
    obtain ⟨σ, hfin, M, hM⟩ := hrec
    let N := Fintype.card σ
    let w : List α := List.replicate N a ++ List.replicate N b
    have hw_in : w ∈ M.accepts := by
      rw [hM]
      change D.toTrace w ∈ K
      refine ⟨N, ?_⟩
      change D.toTrace (List.replicate N a ++ List.replicate N b) = (D.toTrace [a, b]) ^ N
      induction N with
      | zero => simp
      | succ n ih =>
        have hstep : D.toTrace (List.replicate (n + 1) a ++ List.replicate (n + 1) b) =
            D.toTrace [a] * D.toTrace (List.replicate n a ++ List.replicate n b) *
            D.toTrace [b] := by
          have heq : List.replicate (n + 1) a ++ List.replicate (n + 1) b =
              [a] ++ (List.replicate n a ++ List.replicate n b) ++ [b] := by
            rw [List.replicate_succ, List.replicate_succ']
            simp [List.append_assoc]
          rw [heq, D.toTrace_append, D.toTrace_append]
        have hind_b : ∀ k : ℕ, D.toTrace [b] * (D.toTrace [a, b]) ^ k =
            (D.toTrace [a, b]) ^ k * D.toTrace [b] := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            have hbab : D.toTrace [b] * D.toTrace [a, b] = D.toTrace [a, b] * D.toTrace [b] := by
              have h1 : D.toTrace [a, b] = D.toTrace [a] * D.toTrace [b] := rfl
              rw [h1, ← mul_assoc, D.toTrace_singleton_comm (D.indep_symm hab), mul_assoc]
            rw [pow_succ', ← mul_assoc, hbab, mul_assoc, ihk, ← mul_assoc]
        have h1 : D.toTrace [a, b] = D.toTrace [a] * D.toTrace [b] := rfl
        rw [hstep, ih, mul_assoc, ← hind_b n, ← mul_assoc, ← h1, pow_succ']
    have hlen_w : Fintype.card σ ≤ w.length := by
      simp [w, N]
    obtain ⟨p, q, r, hpqr, hlen_pq, hq_ne, hpump⟩ := M.pumping_lemma hw_in hlen_w
    have hq_only_a : ∀ c ∈ q, c = a := by
      intro c hc
      obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem (List.mem_append_right p hc)
      have hkN : k < N := lt_of_lt_of_le hk (by simpa [List.length_append, N] using hlen_pq)
      have hget : w[k]'(by simp [w]; omega) = c := by
        have h1 : (p ++ q ++ r)[k]'(by rw [← hpqr]; simp [w]; omega) = (p ++ q)[k] :=
          List.getElem_append_left hk
        simpa [hpqr, hkc] using h1
      have hget2 : w[k]'(by simp [w]; omega) = a := by
        have hkrep : k < (List.replicate N a).length := by simpa using hkN
        change (List.replicate N a ++ List.replicate N b)[k] = a
        rw [List.getElem_append_left hkrep]
        simp
      exact hget.symm.trans hget2
    have hmem2 : p ++ q ++ q ++ r ∈ M.accepts := by
      apply hpump
      refine Language.mem_mul.mpr ⟨p ++ q ++ q, ?_, r, rfl, by simp [List.append_assoc]⟩
      refine Language.mem_mul.mpr ⟨p, rfl, q ++ q, ?_, by simp [List.append_assoc]⟩
      exact Language.mem_kstar.mpr
        ⟨[q, q], by simp, fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> rfl⟩
    rw [hM] at hmem2
    obtain ⟨m, hm⟩ := hmem2
    have hpow_a : ∀ k : ℕ, D.traceCount ((D.toTrace [a, b]) ^ k) a = k := by
      intro k; induction k with
      | zero => rw [pow_zero, ← D.toTrace_nil, D.traceCount_toTrace]; rfl
      | succ k ihk =>
        rw [pow_succ', D.traceCount_mul, ihk, D.traceCount_toTrace]
        simp [hab.1.symm]; omega
    have hpow_b : ∀ k : ℕ, D.traceCount ((D.toTrace [a, b]) ^ k) b = k := by
      intro k; induction k with
      | zero => rw [pow_zero, ← D.toTrace_nil, D.traceCount_toTrace]; rfl
      | succ k ihk =>
        rw [pow_succ', D.traceCount_mul, ihk, D.traceCount_toTrace]
        simp [hab.1]; omega
    have hcnt_a : (p ++ q ++ q ++ r).count a = m := by
      simpa [hpow_a] using congrArg (fun t => D.traceCount t a) hm
    have hcnt_b : (p ++ q ++ q ++ r).count b = m := by
      simpa [hpow_b] using congrArg (fun t => D.traceCount t b) hm
    have hw_cnt_a : w.count a = N := by
      simp [w, List.count_append, List.count_replicate, hab.1.symm]
    have hw_cnt_b : w.count b = N := by
      simp [w, List.count_append, List.count_replicate, hab.1]
    have hq_cnt_a : q.count a = q.length := by
      rw [List.count_eq_length]
      intro c hc; exact (hq_only_a c hc).symm
    have hq_cnt_b : q.count b = 0 := by
      rw [List.count_eq_zero]
      intro hb; exact hab.1 (hq_only_a b hb).symm
    have h1a : (p ++ q ++ q ++ r).count a = w.count a + q.count a := by
      have : (p ++ q ++ r).count a = w.count a := by rw [← hpqr]
      simp only [List.count_append] at this ⊢; omega
    have h1b : (p ++ q ++ q ++ r).count b = w.count b + q.count b := by
      have : (p ++ q ++ r).count b = w.count b := by rw [← hpqr]
      simp only [List.count_append] at this ⊢; omega
    have hq_pos : 0 < q.length := List.length_pos_of_ne_nil hq_ne
    omega

end DependenceAlphabet

end Papers.arxiv_2507_15733
