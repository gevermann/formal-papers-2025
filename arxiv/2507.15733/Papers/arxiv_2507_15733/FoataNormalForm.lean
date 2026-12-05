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

public import Papers.arxiv_2507_15733.MazurkiewiczTrace
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Extended Foata Normal Form, Cartier–Foata Theorem, and Product Factorization

This module formalizes the first half of Section 3 of Dietrich Kuske,
*The theory of reachability in trace-pushdown systems* (`arXiv:2507.15733`,
`main.tex`, lines 723–898):

* Independent sets `IndepSet D` (`𝔉 ⊆ 2^Σ`) and the trace homomorphism `evalFNF : 𝔉* → 𝕄`.
* Extended Foata normal form (`IsEFNF`) and Foata normal form (`IsFNF`), trailing-empty
  structure, and infix closure (`main.tex` lines 738–770).
* Existence and uniqueness of Foata normal forms (`Cartier–Foata`, `[CarF69, Theorem 1.2]`,
  `main.tex` lines 772–787), proved directly from `pushRight` commutation.
* Example `E-eFNF` (`main.tex` lines 746–759 and 775–781).
* Lemma `L-fnf-product` (`main.tex` lines 799–898) characterizing trace factorizations
  `x * y = [W]` for `W` in extended Foata normal form.
-/

public section

namespace Papers.arxiv_2507_15733

universe u

namespace DependenceAlphabet

variable {α : Type u} (D : DependenceAlphabet α)

/-- An *independent set* `A ∈ 𝔉 ⊆ 2^Σ`: a finite set of pairwise independent letters
(`main.tex` lines 725–728). -/
@[ext]
structure IndepSet where
  /-- The underlying finite set of letters. -/
  toFinset : Finset α
  /-- Distinct letters in `toFinset` are independent. -/
  pairwise_indep : ∀ a ∈ toFinset, ∀ b ∈ toFinset, a ≠ b → D.indep a b

namespace IndepSet

variable {D}

/-- The empty independent set `∅ ∈ 𝔉`. -/
def empty (D : DependenceAlphabet α) : IndepSet D where
  toFinset := ∅
  pairwise_indep _ h := absurd h (Finset.notMem_empty _)

/-- A singleton independent set `{a} ∈ 𝔉`. -/
def singleton (D : DependenceAlphabet α) (a : α) : IndepSet D where
  toFinset := {a}
  pairwise_indep x hx y hy hxy := by
    rw [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy

/-- Inserting a letter independent of every letter in `A`. -/
def insert [DecidableEq α] (a : α) (A : IndepSet D) (h : ∀ b ∈ A.toFinset, D.indep a b) :
    IndepSet D where
  toFinset := Insert.insert a A.toFinset
  pairwise_indep x hx y hy hxy := by
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact h y hy
    · exact D.indep_symm (h x hx)
    · exact A.pairwise_indep x hx y hy hxy

/-- Removing a subset `B` from an independent set `A` yields an independent set `A \ B`. -/
def sdiff [DecidableEq α] (A : IndepSet D) (B : Finset α) : IndepSet D where
  toFinset := A.toFinset \ B
  pairwise_indep x hx y hy hxy :=
    A.pairwise_indep x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hxy

/-- Any subset `B ⊆ A` of an independent set `A` is again an independent set. -/
def sub (A : IndepSet D) (B : Finset α) (hBA : B ⊆ A.toFinset) : IndepSet D where
  toFinset := B
  pairwise_indep x hx y hy hxy := A.pairwise_indep x (hBA hx) y (hBA hy) hxy

/-- Underlying finset of `empty`. -/
@[simp] theorem toFinset_empty : (IndepSet.empty D).toFinset = ∅ := by rfl

/-- Underlying finset of `singleton`. -/
@[simp] theorem toFinset_singleton (a : α) : (IndepSet.singleton D a).toFinset = {a} := by rfl

/-- Underlying finset of `insert`. -/
@[simp] theorem toFinset_insert [DecidableEq α] (a : α) (A : IndepSet D)
    (h : ∀ b ∈ A.toFinset, D.indep a b) :
    (A.insert a h).toFinset = Insert.insert a A.toFinset := by rfl

/-- Underlying finset of `sdiff`. -/
@[simp] theorem toFinset_sdiff [DecidableEq α] (A : IndepSet D) (B : Finset α) :
    (A.sdiff B).toFinset = A.toFinset \ B := by rfl

/-- Underlying finset of `sub`. -/
@[simp] theorem toFinset_sub (A : IndepSet D) (B : Finset α) (hBA : B ⊆ A.toFinset) :
    (A.sub B hBA).toFinset = B := by rfl

instance instDecidableEq [DecidableEq α] : DecidableEq (IndepSet D) :=
  fun A B => decidable_of_iff (A.toFinset = B.toFinset)
    ⟨fun h => IndepSet.ext h, fun h => congrArg IndepSet.toFinset h⟩

/-- Equivalence between `IndepSet D` and the subtype of independent `Finset α`s. -/
def equivSubtype : IndepSet D ≃
    {A : Finset α // ∀ a ∈ A, ∀ b ∈ A, a ≠ b → D.indep a b} where
  toFun A := ⟨A.toFinset, A.pairwise_indep⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype [Fintype α] [DecidableEq α] [DecidableRel D.rel] :
    Fintype (IndepSet D) :=
  let instDec : DecidablePred (fun A : Finset α => ∀ a ∈ A, ∀ b ∈ A, a ≠ b → D.indep a b) :=
    fun A =>
      decidable_of_iff (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ D.rel a b)
        ⟨fun h a ha b hb hab => (D.indep_iff_not_rel).mpr (h a ha b hb hab),
         fun h a ha b hb hab => (h a ha b hb hab).not_rel⟩
  @Fintype.ofEquiv _ _ (@Subtype.fintype _ _ instDec _) equivSubtype.symm

/-- The canonical trace `[A] ∈ 𝕄` induced by an independent set `A ∈ 𝔉`
(`main.tex` lines 730–734). -/
def toTrace (A : IndepSet D) : D.TraceMonoid :=
  A.toFinset.noncommProd (fun a => D.toTrace [a]) fun a ha b hb hab =>
    D.toTrace_singleton_comm (A.pairwise_indep a ha b hb hab)

/-- `[∅] = 1`. -/
@[simp]
theorem toTrace_empty : (IndepSet.empty D).toTrace = 1 :=
  Finset.noncommProd_empty _ _

/-- `[{a}] = [a]`. -/
@[simp]
theorem toTrace_singleton (a : α) : (IndepSet.singleton D a).toTrace = D.toTrace [a] :=
  Finset.noncommProd_singleton _ _

/-- `[insert a A] = [a] * [A]`. -/
theorem toTrace_insert [DecidableEq α] (a : α) (A : IndepSet D)
    (h : ∀ b ∈ A.toFinset, D.indep a b) :
    (A.insert a h).toTrace = D.toTrace [a] * A.toTrace := by
  have ha : a ∉ A.toFinset := fun ham => D.not_indep_self a (h a ham)
  exact Finset.noncommProd_insert_of_notMem A.toFinset a (fun c => D.toTrace [c]) _ ha

end IndepSet

/-- Any nodup enumeration of an independent set `A` represents `[A]` (`main.tex` lines 728–733). -/
theorem IndepSet.toTrace_eq_of_nodup {A : IndepSet D} {w : List α}
    (hnodup : w.Nodup) (hmem : ∀ a, a ∈ w ↔ a ∈ A.toFinset) :
    D.toTrace w = A.toTrace := by
  classical
  induction w generalizing A with
  | nil =>
    have hA : A = IndepSet.empty D := by
      ext a
      simp only [IndepSet.toFinset_empty, Finset.notMem_empty, iff_false]
      exact fun ha => by simpa using (hmem a).mpr ha
    subst hA
    simp
  | cons a ws ih =>
    rw [List.nodup_cons] at hnodup
    have haA : a ∈ A.toFinset := (hmem a).mp List.mem_cons_self
    let A' : IndepSet D := A.sdiff {a}
    have hmem' : ∀ c, c ∈ ws ↔ c ∈ A'.toFinset := by
      intro c
      simp only [A', IndepSet.toFinset_sdiff, Finset.mem_sdiff, Finset.mem_singleton, ← hmem c,
        List.mem_cons]
      constructor
      · intro hc
        exact ⟨Or.inr hc, fun hca => hnodup.1 (hca ▸ hc)⟩
      · rintro ⟨rfl | hc, hne⟩
        · exact absurd rfl hne
        · exact hc
    have hind : ∀ b ∈ A'.toFinset, D.indep a b := by
      intro b hb
      simp only [A', IndepSet.toFinset_sdiff, Finset.mem_sdiff, Finset.mem_singleton] at hb
      exact A.pairwise_indep a haA b hb.1 (Ne.symm hb.2)
    have hA_eq : A = A'.insert a hind := by
      ext c
      simp only [IndepSet.toFinset_insert, A', IndepSet.toFinset_sdiff, Finset.mem_insert,
        Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hca : c = a
      · subst hca; simp [haA]
      · simp [hca]
    have hcons : D.toTrace (a :: ws) = D.toTrace [a] * D.toTrace ws := by
      rw [← D.toTrace_append]; rfl
    rw [hcons, ih hnodup.2 hmem', hA_eq, IndepSet.toTrace_insert]

/-- The alphabet of `[A]` is `A`. -/
@[simp]
theorem IndepSet.traceAlph_toTrace (A : IndepSet D) :
    D.traceAlph A.toTrace = (A.toFinset : Set α) := by
  classical
  have hw := IndepSet.toTrace_eq_of_nodup D (A := A) (w := A.toFinset.toList)
    (Finset.nodup_toList _) (fun _ => Finset.mem_toList)
  rw [← hw]
  ext c
  simp

/-- The length of `[A]` is `A.toFinset.card`. -/
@[simp]
theorem IndepSet.traceLength_toTrace (A : IndepSet D) :
    D.traceLength A.toTrace = A.toFinset.card := by
  classical
  have hw := IndepSet.toTrace_eq_of_nodup D (A := A) (w := A.toFinset.toList)
    (Finset.nodup_toList _) (fun _ => Finset.mem_toList)
  rw [← hw, D.traceLength_toTrace, Finset.length_toList]

/-- Letter count in `[A]`: `1` if `c ∈ A`, `0` otherwise. -/
theorem IndepSet.traceCount_toTrace [DecidableEq α] (A : IndepSet D) (c : α) :
    D.traceCount A.toTrace c = if c ∈ A.toFinset then 1 else 0 := by
  have hw := IndepSet.toTrace_eq_of_nodup D (A := A) (w := A.toFinset.toList)
    (Finset.nodup_toList _) (fun _ => Finset.mem_toList)
  rw [← hw, D.traceCount_toTrace]
  by_cases hc : c ∈ A.toFinset
  · simp only [hc, ↓reduceIte]
    exact List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.mpr hc)
  · simp only [hc, ↓reduceIte]
    rw [List.count_eq_zero]
    simpa using hc

/-- `[A \ B] * [B] = [A]` for any `B ⊆ A`. -/
theorem IndepSet.toTrace_sdiff_mul_sub [DecidableEq α] (A : IndepSet D) (B : Finset α)
    (hBA : B ⊆ A.toFinset) :
    (A.sdiff B).toTrace * (A.sub B hBA).toTrace = A.toTrace := by
  have hw1 := IndepSet.toTrace_eq_of_nodup D (A := A.sdiff B) (w := (A.toFinset \ B).toList)
    (Finset.nodup_toList _) (fun _ => Finset.mem_toList)
  have hw2 := IndepSet.toTrace_eq_of_nodup D (A := A.sub B hBA) (w := B.toList)
    (Finset.nodup_toList _) (fun _ => Finset.mem_toList)
  rw [← hw1, ← hw2, ← D.toTrace_append]
  apply IndepSet.toTrace_eq_of_nodup D
  · rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [Finset.mem_toList] at ha hb
    exact (Finset.mem_sdiff.mp ha).2 hb
  · intro c
    simp only [List.mem_append, Finset.mem_toList, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact hBA h2
    · intro hc
      by_cases hB : c ∈ B
      · exact Or.inr hB
      · exact Or.inl ⟨hc, hB⟩

/-- Every factorization `[A] = x * y` of an independent set trace splits `A` into `A \ B` and `B`
(`main.tex` lines 868–870). -/
theorem IndepSet.exists_sdiff_sub_of_mul_eq [DecidableEq α] {A : IndepSet D}
    {x y : D.TraceMonoid} (h : A.toTrace = x * y) :
    ∃ (B : Finset α) (hBA : B ⊆ A.toFinset),
      x = (A.sdiff B).toTrace ∧ y = (A.sub B hBA).toTrace := by
  classical
  let B : Finset α := A.toFinset.filter (fun c => c ∈ D.traceAlph y)
  have hBA : B ⊆ A.toFinset := Finset.filter_subset _ _
  have hy_sub : D.traceAlph y ⊆ (A.toFinset : Set α) := by
    intro c hc
    have hmem : c ∈ D.traceAlph A.toTrace := by rw [h, D.traceAlph_mul]; exact Or.inr hc
    simpa using hmem
  have hcnt : ∀ c : α, D.traceCount x c + D.traceCount y c =
      if c ∈ A.toFinset then 1 else 0 := by
    intro c
    rw [← D.traceCount_mul, ← h, IndepSet.traceCount_toTrace]
  have hy_eq : y = (A.sub B hBA).toTrace := by
    obtain ⟨wy, rfl⟩ := D.exists_toTrace y
    have hnodup : wy.Nodup := by
      rw [List.nodup_iff_count_le_one]
      intro c
      have := hcnt c
      rw [D.traceCount_toTrace] at this
      split_ifs at this <;> omega
    apply IndepSet.toTrace_eq_of_nodup D hnodup
    intro c
    simp only [IndepSet.toFinset_sub, B, Finset.mem_filter, mem_traceAlph_toTrace]
    exact ⟨fun hc => ⟨hy_sub ((D.mem_traceAlph_toTrace).mpr hc), hc⟩, fun h => h.2⟩
  have hx_eq : x = (A.sdiff B).toTrace := by
    have hmul : (A.sdiff B).toTrace * y = x * y := by
      rw [hy_eq, IndepSet.toTrace_sdiff_mul_sub D A B hBA, h, ← hy_eq]
    exact (D.trace_mul_right_cancel hmul).symm
  exact ⟨B, hBA, hx_eq, hy_eq⟩

/-! ### Extended Foata Normal Form and Cartier–Foata Theorem (`main.tex` lines 734–787) -/

/-- The monoid homomorphism `[·] : 𝔉* → 𝕄` evaluating a word of independent sets to a trace
(`main.tex` lines 734–735). -/
def evalFNF (W : List (IndepSet D)) : D.TraceMonoid := (W.map IndepSet.toTrace).prod

/-- `[ε] = 1`. -/
@[simp]
theorem evalFNF_nil : D.evalFNF [] = 1 := by rfl

/-- `[A :: W] = [A] * [W]`. -/
@[simp]
theorem evalFNF_cons (A : IndepSet D) (W : List (IndepSet D)) :
    D.evalFNF (A :: W) = A.toTrace * D.evalFNF W := by rfl

/-- `[U ++ V] = [U] * [V]`. -/
@[simp]
theorem evalFNF_append (U V : List (IndepSet D)) :
    D.evalFNF (U ++ V) = D.evalFNF U * D.evalFNF V := by
  simp [evalFNF]

/-- `[W]` for a singleton list `[A]`. -/
theorem evalFNF_singleton (A : IndepSet D) : D.evalFNF [A] = A.toTrace := by
  simp [evalFNF]

/-- A word `A₁ ⋯ Aₙ ∈ 𝔉*` is in *extended Foata normal form* (`eFNF`) if `A_{i+1} ⊆ D(A_i)` for
all `1 ≤ i < n` (`main.tex` lines 738–744). -/
def IsEFNF (W : List (IndepSet D)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < W.length),
    (W[i + 1].toFinset : Set α) ⊆ D.depSet (W[i].toFinset : Set α)

/-- A word `W ∈ 𝔉*` is in *Foata normal form* (`fnf`) if it is in extended Foata normal form
and contains no empty set `∅` (`main.tex` lines 767–768). -/
def IsFNF (W : List (IndepSet D)) : Prop :=
  D.IsEFNF W ∧ ∀ A ∈ W, A.toFinset.Nonempty

/-- Characterization of `IsEFNF`. -/
theorem isEFNF_iff {W : List (IndepSet D)} :
    D.IsEFNF W ↔ ∀ (i : ℕ) (hi : i + 1 < W.length),
      (W[i + 1].toFinset : Set α) ⊆ D.depSet (W[i].toFinset : Set α) := by rfl

/-- Characterization of `IsFNF`. -/
theorem isFNF_iff {W : List (IndepSet D)} :
    D.IsFNF W ↔ D.IsEFNF W ∧ ∀ A ∈ W, A.toFinset.Nonempty := by rfl

/-- Empty word is in `eFNF`. -/
theorem isEFNF_nil : D.IsEFNF [] := fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- Singleton word is in `eFNF`. -/
theorem isEFNF_singleton (A : IndepSet D) : D.IsEFNF [A] := fun _ hi => by simp at hi

/-- Empty word is in `fnf`. -/
theorem isFNF_nil : D.IsFNF [] := ⟨D.isEFNF_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- Characterization of `IsEFNF` on `A :: B :: W`. -/
theorem isEFNF_cons_cons {A B : IndepSet D} {W : List (IndepSet D)} :
    D.IsEFNF (A :: B :: W) ↔
      (B.toFinset : Set α) ⊆ D.depSet (A.toFinset : Set α) ∧ D.IsEFNF (B :: W) := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    exact h (i + 1) (Nat.succ_lt_succ hi)
  · rintro ⟨hAB, hW⟩ i hi
    cases i with
    | zero => exact hAB
    | succ k => exact hW k (Nat.lt_of_succ_lt_succ hi)

/-- Any infix of a word in `eFNF` is in `eFNF` (`main.tex` lines 769–770). -/
theorem IsEFNF.infix {D : DependenceAlphabet α} {U V W : List (IndepSet D)}
    (h : D.IsEFNF (U ++ V ++ W)) : D.IsEFNF V := by
  intro i hi
  have h1 : U.length + i + 1 < (U ++ V ++ W).length := by simp; omega
  have hstep := h (U.length + i) h1
  have hget1 : (U ++ V ++ W)[U.length + i]'(by omega) = V[i]'(by omega) := by
    have ha : (U ++ V ++ W)[U.length + i]'(by omega) = (U ++ V)[U.length + i]'(by simp; omega) :=
      List.getElem_append_left (by simp; omega)
    rw [ha, List.getElem_append_right (by omega)]
    congr 1; omega
  have hget2 : (U ++ V ++ W)[U.length + i + 1]'h1 = V[i + 1]'hi := by
    have ha : (U ++ V ++ W)[U.length + i + 1]'h1 = (U ++ V)[U.length + i + 1]'(by simp; omega) :=
      List.getElem_append_left (by simp; omega)
    rw [ha, List.getElem_append_right (by omega)]
    congr 1; omega
  rw [hget1, hget2] at hstep
  exact hstep

/-- Any infix of a word in `fnf` is in `fnf` (`main.tex` lines 769–770). -/
theorem IsFNF.infix {D : DependenceAlphabet α} {U V W : List (IndepSet D)}
    (h : D.IsFNF (U ++ V ++ W)) : D.IsFNF V :=
  ⟨h.1.infix, fun A hA => h.2 A (by simp [hA])⟩

/-- Appending `∅` to an `eFNF` word preserves `eFNF`. -/
theorem IsEFNF.append_replicate_empty {D : DependenceAlphabet α} {W : List (IndepSet D)}
    (hW : D.IsEFNF W) (k : ℕ) :
    D.IsEFNF (W ++ List.replicate k (IndepSet.empty D)) := by
  intro i hi
  by_cases hiW : i + 1 < W.length
  · have h1 : (W ++ List.replicate k (IndepSet.empty D))[i]'(by omega) = W[i]'(by omega) :=
      List.getElem_append_left (by omega)
    have h2 : (W ++ List.replicate k (IndepSet.empty D))[i + 1]'hi = W[i + 1]'hiW :=
      List.getElem_append_left hiW
    rw [h1, h2]
    exact hW i hiW
  · have h2 : (W ++ List.replicate k (IndepSet.empty D))[i + 1]'hi = IndepSet.empty D := by
      rw [List.getElem_append_right (by omega)]
      simp
    rw [h2]
    simp

/-- In an `eFNF` word, `∅` can occur only at the end (`main.tex` lines 761–765): every `W` in
`eFNF` splits uniquely as `U ++ replicate k ∅` with `U` in `fnf`. -/
theorem IsEFNF.exists_fnf_append_replicate_empty {D : DependenceAlphabet α} {W : List (IndepSet D)}
    (hW : D.IsEFNF W) :
    ∃ (U : List (IndepSet D)) (k : ℕ),
      D.IsFNF U ∧ W = U ++ List.replicate k (IndepSet.empty D) := by
  induction W with
  | nil => exact ⟨[], 0, D.isFNF_nil, rfl⟩
  | cons A W ih =>
    cases W with
    | nil =>
      by_cases hA : A.toFinset.Nonempty
      · exact ⟨[A], 0, ⟨D.isEFNF_singleton A, fun B hB => by
          simp only [List.mem_singleton] at hB; exact hB ▸ hA⟩, by simp⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hA
        have hAe : A = IndepSet.empty D := IndepSet.ext hA
        exact ⟨[], 1, D.isFNF_nil, by simp [hAe]⟩
    | cons B W' =>
      rw [D.isEFNF_cons_cons] at hW
      by_cases hA : A.toFinset.Nonempty
      · obtain ⟨U, k, hU, hEq⟩ := ih hW.2
        refine ⟨A :: U, k, ⟨?_, ?_⟩, by simp [hEq]⟩
        · cases U with
          | nil => exact D.isEFNF_singleton A
          | cons C U' =>
            rw [D.isEFNF_cons_cons]
            have hCB : B = C := by simpa using congrArg List.head? hEq
            exact ⟨hCB ▸ hW.1, hU.1⟩
        · intro X hX
          rcases List.mem_cons.mp hX with rfl | hXU
          · exact hA
          · exact hU.2 X hXU
      · rw [Finset.not_nonempty_iff_eq_empty] at hA
        have hAe : A = IndepSet.empty D := IndepSet.ext hA
        have hBe : B = IndepSet.empty D := by
          have hsub := hW.1
          rw [hA, Finset.coe_empty, D.depSet_empty, Set.subset_empty_iff, Finset.coe_eq_empty]
            at hsub
          exact IndepSet.ext hsub
        obtain ⟨U, k, hU, hEq⟩ := ih hW.2
        have hU_nil : U = [] := by
          cases U with
          | nil => rfl
          | cons C U' =>
            have hCB : B = C := by simpa using congrArg List.head? hEq
            have hne := hU.2 C List.mem_cons_self
            rw [← hCB, hBe] at hne
            simp at hne
        subst hU_nil
        refine ⟨[], k + 1, D.isFNF_nil, ?_⟩
        rw [List.nil_append, List.replicate_succ, hAe]
        simpa using hEq

/-! ### Right-Insertion (`pushRev` / `pushRight`) and Cartier–Foata Theorem -/

private def pushRev [DecidableEq α] [DecidableRel D.rel] :
    List (IndepSet D) → α → List (IndepSet D)
  | [], a => [IndepSet.singleton D a]
  | A :: rest, a =>
    if h : ∃ b ∈ A.toFinset, D.rel b a then
      IndepSet.singleton D a :: A :: rest
    else
      have hindA : ∀ b ∈ A.toFinset, D.indep a b := fun b hb =>
        (D.indep_iff_not_rel).mpr fun hab => h ⟨b, hb, D.symm hab⟩
      match rest with
      | [] => [A.insert a hindA]
      | B :: rest' =>
        if ∃ c ∈ B.toFinset, D.rel c a then
          A.insert a hindA :: B :: rest'
        else
          A :: pushRev (B :: rest') a

private theorem pushRev_nil [DecidableEq α] [DecidableRel D.rel] (a : α) :
    D.pushRev [] a = [IndepSet.singleton D a] := rfl

private theorem pushRev_cons_of_dep [DecidableEq α] [DecidableRel D.rel]
    (A : IndepSet D) (rest : List (IndepSet D)) (a : α) (h : ∃ b ∈ A.toFinset, D.rel b a) :
    D.pushRev (A :: rest) a = IndepSet.singleton D a :: A :: rest := by
  unfold pushRev
  split_ifs
  · rfl

private theorem pushRev_cons_nil_of_not_dep [DecidableEq α] [DecidableRel D.rel]
    (A : IndepSet D) (a : α) (h : ¬ ∃ b ∈ A.toFinset, D.rel b a) :
    D.pushRev [A] a = [A.insert a fun b hb =>
      (D.indep_iff_not_rel).mpr fun hab => h ⟨b, hb, D.symm hab⟩] := by
  unfold pushRev
  split_ifs
  · rfl

private theorem pushRev_cons_cons_of_dep [DecidableEq α] [DecidableRel D.rel]
    (A B : IndepSet D) (rest : List (IndepSet D)) (a : α)
    (hA : ¬ ∃ b ∈ A.toFinset, D.rel b a) (hB : ∃ c ∈ B.toFinset, D.rel c a) :
    D.pushRev (A :: B :: rest) a = (A.insert a fun b hb =>
      (D.indep_iff_not_rel).mpr fun hab => hA ⟨b, hb, D.symm hab⟩) :: B :: rest := by
  conv_lhs => unfold pushRev
  split_ifs
  dsimp only
  split_ifs
  rfl

private theorem pushRev_cons_cons_of_not_dep [DecidableEq α] [DecidableRel D.rel]
    (A B : IndepSet D) (rest : List (IndepSet D)) (a : α)
    (hA : ¬ ∃ b ∈ A.toFinset, D.rel b a) (hB : ¬ ∃ c ∈ B.toFinset, D.rel c a) :
    D.pushRev (A :: B :: rest) a = A :: D.pushRev (B :: rest) a := by
  conv_lhs => unfold pushRev
  split_ifs
  dsimp only
  split_ifs
  rfl

private theorem pushRev_ne_nil [DecidableEq α] [DecidableRel D.rel]
    (R : List (IndepSet D)) (a : α) : D.pushRev R a ≠ [] := by
  cases R with
  | nil => rw [pushRev_nil]; simp
  | cons A rest =>
    by_cases hA : ∃ b ∈ A.toFinset, D.rel b a
    · rw [pushRev_cons_of_dep _ _ _ _ hA]; simp
    · cases rest with
      | nil => rw [pushRev_cons_nil_of_not_dep _ _ _ hA]; simp
      | cons B rest' =>
        by_cases hB : ∃ c ∈ B.toFinset, D.rel c a
        · rw [pushRev_cons_cons_of_dep _ _ _ _ _ hA hB]; simp
        · rw [pushRev_cons_cons_of_not_dep _ _ _ _ _ hA hB]; simp

private theorem head_pushRev_sup [DecidableEq α] [DecidableRel D.rel]
    (B : IndepSet D) (rest : List (IndepSet D)) (a : α)
    (hB : ¬ ∃ c ∈ B.toFinset, D.rel c a) :
    ∃ B' tail', D.pushRev (B :: rest) a = B' :: tail' ∧
      (∀ x, x ∈ B'.toFinset ↔ x ∈ B.toFinset ∨ (x = a ∧ B'.toFinset = Insert.insert a B.toFinset)) ∧
      B.toFinset ⊆ B'.toFinset ∧ B'.toFinset ⊆ Insert.insert a B.toFinset := by
  cases rest with
  | nil =>
    rw [pushRev_cons_nil_of_not_dep _ _ _ hB]
    refine ⟨_, [], rfl, fun x => ?_, Finset.subset_insert _ _, Finset.Subset.refl _⟩
    simp [or_comm]
  | cons C rest' =>
    by_cases hC : ∃ c ∈ C.toFinset, D.rel c a
    · rw [pushRev_cons_cons_of_dep _ _ _ _ _ hB hC]
      refine ⟨_, C :: rest', rfl, fun x => ?_, Finset.subset_insert _ _, Finset.Subset.refl _⟩
      simp [or_comm]
    · rw [pushRev_cons_cons_of_not_dep _ _ _ _ _ hB hC]
      refine ⟨B, D.pushRev (C :: rest') a, rfl, fun x => ?_, Finset.Subset.refl _,
        Finset.subset_insert _ _⟩
      constructor
      · exact Or.inl
      · rintro (hx | ⟨rfl, hEq⟩)
        · exact hx
        · rw [hEq]; exact Finset.mem_insert_self _ _

/-- Right-insertion of a letter `a` into a Foata normal form word `W`. -/
def pushRight [DecidableEq α] [DecidableRel D.rel] (W : List (IndepSet D)) (a : α) :
    List (IndepSet D) :=
  (D.pushRev W.reverse a).reverse

private theorem evalFNF_pushRev [DecidableEq α] [DecidableRel D.rel]
    (R : List (IndepSet D)) (a : α) :
    D.evalFNF (D.pushRev R a).reverse = D.evalFNF R.reverse * D.toTrace [a] := by
  induction R with
  | nil => rw [pushRev_nil]; simp
  | cons A rest ih =>
    by_cases h1 : ∃ b ∈ A.toFinset, D.rel b a
    · rw [pushRev_cons_of_dep _ _ _ _ h1]; simp [mul_assoc]
    · have hindA : ∀ b ∈ A.toFinset, D.indep a b := fun b hb =>
        (D.indep_iff_not_rel).mpr fun hab => h1 ⟨b, hb, D.symm hab⟩
      have hcommA : A.toTrace * D.toTrace [a] = (A.insert a hindA).toTrace := by
        rw [IndepSet.toTrace_insert]
        apply D.mul_comm_of_traceIndep
        rw [D.traceIndep_iff]
        intro x hx y hy
        rw [IndepSet.traceAlph_toTrace, Finset.mem_coe] at hx
        rw [D.mem_traceAlph_toTrace, List.mem_singleton] at hy
        subst hy
        exact D.indep_symm (hindA x hx)
      cases rest with
      | nil =>
        rw [pushRev_cons_nil_of_not_dep _ _ _ h1]
        simpa using hcommA.symm
      | cons B rest' =>
        by_cases h2 : ∃ c ∈ B.toFinset, D.rel c a
        · rw [pushRev_cons_cons_of_dep _ _ _ _ _ h1 h2]
          simp only [List.reverse_cons, D.evalFNF_append, D.evalFNF_singleton, mul_assoc, hcommA]
        · rw [pushRev_cons_cons_of_not_dep _ _ _ _ _ h1 h2]
          have hcomm_aA : D.toTrace [a] * A.toTrace = A.toTrace * D.toTrace [a] := by
            apply D.mul_comm_of_traceIndep
            rw [D.traceIndep_iff]
            intro x hx y hy
            rw [D.mem_traceAlph_toTrace, List.mem_singleton] at hx
            rw [IndepSet.traceAlph_toTrace, Finset.mem_coe] at hy
            subst hx
            exact hindA y hy
          simp only [List.reverse_cons, D.evalFNF_append, D.evalFNF_singleton, ih, mul_assoc,
            hcomm_aA]

private theorem pushRev_comm [DecidableEq α] [DecidableRel D.rel]
    {a b : α} (hab : D.indep a b) (R : List (IndepSet D)) :
    D.pushRev (D.pushRev R a) b = D.pushRev (D.pushRev R b) a := by
  have hna : ¬ D.rel a b := hab.not_rel
  have hnb : ¬ D.rel b a := (D.indep_symm hab).not_rel
  have hnot_sing_ab : ¬ ∃ x ∈ (IndepSet.singleton D a).toFinset, D.rel x b := by
    simp [hna]
  have hnot_sing_ba : ¬ ∃ x ∈ (IndepSet.singleton D b).toFinset, D.rel x a := by
    simp [hnb]
  induction R with
  | nil =>
    rw [pushRev_nil, pushRev_nil, pushRev_cons_nil_of_not_dep _ _ _ hnot_sing_ab,
      pushRev_cons_nil_of_not_dep _ _ _ hnot_sing_ba]
    congr 1; ext x; simp [or_comm]
  | cons A rest ih =>
    have hins_iff_a : ∀ (h : ∀ y ∈ A.toFinset, D.indep b y),
        (∃ x ∈ (A.insert b h).toFinset, D.rel x a) ↔ (∃ x ∈ A.toFinset, D.rel x a) := by
      intro h
      simp only [IndepSet.toFinset_insert, Finset.mem_insert]
      exact ⟨fun ⟨x, hx, hxa⟩ =>
          hx.elim (fun hxb => absurd (hxb ▸ hxa) hnb) (fun hxA => ⟨x, hxA, hxa⟩),
        fun ⟨x, hx, hxa⟩ => ⟨x, Or.inr hx, hxa⟩⟩
    have hins_iff_b : ∀ (h : ∀ y ∈ A.toFinset, D.indep a y),
        (∃ x ∈ (A.insert a h).toFinset, D.rel x b) ↔ (∃ x ∈ A.toFinset, D.rel x b) := by
      intro h
      simp only [IndepSet.toFinset_insert, Finset.mem_insert]
      exact ⟨fun ⟨x, hx, hxb⟩ =>
          hx.elim (fun hxa => absurd (hxa ▸ hxb) hna) (fun hxA => ⟨x, hxA, hxb⟩),
        fun ⟨x, hx, hxb⟩ => ⟨x, Or.inr hx, hxb⟩⟩
    by_cases hAa : ∃ x ∈ A.toFinset, D.rel x a <;>
    by_cases hAb : ∃ x ∈ A.toFinset, D.rel x b
    · rw [pushRev_cons_of_dep _ _ _ _ hAa, pushRev_cons_of_dep _ _ _ _ hAb,
        pushRev_cons_cons_of_dep _ _ _ _ _ hnot_sing_ab hAb,
        pushRev_cons_cons_of_dep _ _ _ _ _ hnot_sing_ba hAa]
      congr 1; ext x; simp [or_comm]
    · rw [pushRev_cons_of_dep _ _ _ _ hAa]
      cases rest with
      | nil =>
        rw [pushRev_cons_nil_of_not_dep _ _ _ hAb,
          pushRev_cons_cons_of_not_dep _ _ _ _ _ hnot_sing_ab hAb,
          pushRev_cons_nil_of_not_dep _ _ _ hAb,
          pushRev_cons_of_dep _ _ _ _ ((hins_iff_a _).mpr hAa)]
      | cons B rest' =>
        by_cases hBb : ∃ x ∈ B.toFinset, D.rel x b
        · rw [pushRev_cons_cons_of_dep _ _ _ _ _ hAb hBb,
            pushRev_cons_cons_of_not_dep _ _ _ _ _ hnot_sing_ab hAb,
            pushRev_cons_cons_of_dep _ _ _ _ _ hAb hBb,
            pushRev_cons_of_dep _ _ _ _ ((hins_iff_a _).mpr hAa)]
        · rw [pushRev_cons_cons_of_not_dep _ _ _ _ _ hAb hBb,
            pushRev_cons_cons_of_not_dep _ _ _ _ _ hnot_sing_ab hAb,
            pushRev_cons_cons_of_not_dep _ _ _ _ _ hAb hBb,
            pushRev_cons_of_dep _ _ _ _ hAa]
    · rw [pushRev_cons_of_dep _ _ _ _ hAb]
      cases rest with
      | nil =>
        rw [pushRev_cons_nil_of_not_dep _ _ _ hAa,
          pushRev_cons_cons_of_not_dep _ _ _ _ _ hnot_sing_ba hAa,
          pushRev_cons_nil_of_not_dep _ _ _ hAa,
          pushRev_cons_of_dep _ _ _ _ ((hins_iff_b _).mpr hAb)]
      | cons B rest' =>
        by_cases hBa : ∃ x ∈ B.toFinset, D.rel x a
        · rw [pushRev_cons_cons_of_dep _ _ _ _ _ hAa hBa,
            pushRev_cons_cons_of_not_dep _ _ _ _ _ hnot_sing_ba hAa,
            pushRev_cons_cons_of_dep _ _ _ _ _ hAa hBa,
            pushRev_cons_of_dep _ _ _ _ ((hins_iff_b _).mpr hAb)]
        · rw [pushRev_cons_cons_of_not_dep _ _ _ _ _ hAa hBa,
            pushRev_cons_cons_of_not_dep _ _ _ _ _ hnot_sing_ba hAa,
            pushRev_cons_cons_of_not_dep _ _ _ _ _ hAa hBa,
            pushRev_cons_of_dep _ _ _ _ hAb]
    · cases rest with
      | nil =>
        rw [pushRev_cons_nil_of_not_dep _ _ _ hAa, pushRev_cons_nil_of_not_dep _ _ _ hAb,
          pushRev_cons_nil_of_not_dep _ _ _ ((hins_iff_b _).not.mpr hAb),
          pushRev_cons_nil_of_not_dep _ _ _ ((hins_iff_a _).not.mpr hAa)]
        congr 1; ext x; simp [or_left_comm]
      | cons B rest' =>
        by_cases hBa : ∃ x ∈ B.toFinset, D.rel x a <;>
        by_cases hBb : ∃ x ∈ B.toFinset, D.rel x b
        · rw [pushRev_cons_cons_of_dep _ _ _ _ _ hAa hBa,
            pushRev_cons_cons_of_dep _ _ _ _ _ hAb hBb,
            pushRev_cons_cons_of_dep _ _ _ _ _ ((hins_iff_b _).not.mpr hAb) hBb,
            pushRev_cons_cons_of_dep _ _ _ _ _ ((hins_iff_a _).not.mpr hAa) hBa]
          congr 1; ext x; simp [or_left_comm]
        · obtain ⟨B', tail', hpb, _, hBsub, _⟩ := D.head_pushRev_sup B rest' b hBb
          have hB'a : ∃ x ∈ B'.toFinset, D.rel x a :=
            let ⟨x, hx, hxa⟩ := hBa; ⟨x, hBsub hx, hxa⟩
          rw [pushRev_cons_cons_of_dep _ _ _ _ _ hAa hBa,
            pushRev_cons_cons_of_not_dep _ _ _ _ _ hAb hBb,
            pushRev_cons_cons_of_not_dep _ _ _ _ _ ((hins_iff_b _).not.mpr hAb) hBb,
            hpb, pushRev_cons_cons_of_dep _ _ _ _ _ hAa hB'a]
        · obtain ⟨B', tail', hpa, _, hBsub, _⟩ := D.head_pushRev_sup B rest' a hBa
          have hB'b : ∃ x ∈ B'.toFinset, D.rel x b :=
            let ⟨x, hx, hxb⟩ := hBb; ⟨x, hBsub hx, hxb⟩
          rw [pushRev_cons_cons_of_not_dep _ _ _ _ _ hAa hBa,
            pushRev_cons_cons_of_dep _ _ _ _ _ hAb hBb,
            pushRev_cons_cons_of_not_dep _ _ _ _ _ ((hins_iff_a _).not.mpr hAa) hBa,
            hpa, pushRev_cons_cons_of_dep _ _ _ _ _ hAb hB'b]
        · obtain ⟨B₁, tail₁, hpa, _, _, hB₁sub⟩ := D.head_pushRev_sup B rest' a hBa
          obtain ⟨B₂, tail₂, hpb, _, _, hB₂sub⟩ := D.head_pushRev_sup B rest' b hBb
          have hnot_B₁b : ¬ ∃ x ∈ B₁.toFinset, D.rel x b := by
            rintro ⟨x, hx, hxb⟩
            rcases Finset.mem_insert.mp (hB₁sub hx) with rfl | hxB
            · exact hna hxb
            · exact hBb ⟨x, hxB, hxb⟩
          have hnot_B₂a : ¬ ∃ x ∈ B₂.toFinset, D.rel x a := by
            rintro ⟨x, hx, hxa⟩
            rcases Finset.mem_insert.mp (hB₂sub hx) with rfl | hxB
            · exact hnb hxa
            · exact hBa ⟨x, hxB, hxa⟩
          rw [pushRev_cons_cons_of_not_dep _ _ _ _ _ hAa hBa,
            pushRev_cons_cons_of_not_dep _ _ _ _ _ hAb hBb,
            hpa, hpb,
            pushRev_cons_cons_of_not_dep _ _ _ _ _ hAb hnot_B₁b,
            pushRev_cons_cons_of_not_dep _ _ _ _ _ hAa hnot_B₂a]
          congr 1
          rw [← hpa, ← hpb]
          exact ih

private def IsRevEFNF (R : List (IndepSet D)) : Prop :=
  match R with
  | [] => True
  | [_] => True
  | A :: B :: rest =>
    (A.toFinset : Set α) ⊆ D.depSet (B.toFinset : Set α) ∧ IsRevEFNF (B :: rest)

private theorem isRevEFNF_iff_isEFNF_reverse (R : List (IndepSet D)) :
    D.IsRevEFNF R ↔ D.IsEFNF R.reverse := by
  have happend : ∀ (W : List (IndepSet D)) (A B : IndepSet D),
      D.IsEFNF (W ++ [B, A]) ↔
        D.IsEFNF (W ++ [B]) ∧ (A.toFinset : Set α) ⊆ D.depSet (B.toFinset : Set α) := by
    intro W A B
    have heqList : W ++ [B, A] = (W ++ [B]) ++ [A] := by simp [List.append_assoc]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro i hi
        have hi' : i + 1 < (W ++ [B, A]).length := by simp at hi ⊢; omega
        have hstep := h i hi'
        have h1 : (W ++ [B, A])[i]'(by omega) = (W ++ [B])[i]'(by omega) := by
          simp only [heqList]
          exact List.getElem_append_left (by omega)
        have h2 : (W ++ [B, A])[i + 1]'hi' = (W ++ [B])[i + 1]'hi := by
          simp only [heqList]
          exact List.getElem_append_left hi
        rw [h1, h2] at hstep
        exact hstep
      · have hstep := h W.length (by simp)
        have h1 : (W ++ [B, A])[W.length]'(by simp) = B := by simp
        have h2 : (W ++ [B, A])[W.length + 1]'(by simp) = A := by
          rw [List.getElem_append_right (by omega)]
          have : W.length + 1 - W.length = 1 := by omega
          simp [this]
        rw [h1, h2] at hstep
        exact hstep
    · rintro ⟨hWB, hBA⟩ i hi
      by_cases hi1 : i + 1 < (W ++ [B]).length
      · have h1 : (W ++ [B, A])[i]'(by omega) = (W ++ [B])[i]'(by omega) := by
          simp only [heqList]
          exact List.getElem_append_left (by omega)
        have h2 : (W ++ [B, A])[i + 1]'hi = (W ++ [B])[i + 1]'hi1 := by
          simp only [heqList]
          exact List.getElem_append_left hi1
        rw [h1, h2]
        exact hWB i hi1
      · have hi_eq : i = W.length := by simp at hi hi1; omega
        subst hi_eq
        have h1 : (W ++ [B, A])[W.length]'(by simp) = B := by simp
        have h2 : (W ++ [B, A])[W.length + 1]'hi = A := by
          rw [List.getElem_append_right (by omega)]
          have : W.length + 1 - W.length = 1 := by omega
          simp [this]
        rw [h1, h2]
        exact hBA
  induction R with
  | nil => simp [IsRevEFNF, D.isEFNF_nil]
  | cons A rest ih =>
    cases rest with
    | nil => simp [IsRevEFNF, D.isEFNF_singleton]
    | cons B rest' =>
      simp only [IsRevEFNF, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [happend rest'.reverse A B]
      have ih' : D.IsRevEFNF (B :: rest') ↔ D.IsEFNF (rest'.reverse ++ [B]) := by
        simpa [List.reverse_cons] using ih
      rw [ih']
      exact and_comm

private theorem pushRev_preserves_isFNF [DecidableEq α] [DecidableRel D.rel]
    {R : List (IndepSet D)} (hR : D.IsRevEFNF R) (hne : ∀ A ∈ R, A.toFinset.Nonempty) (a : α) :
    D.IsRevEFNF (D.pushRev R a) ∧ ∀ A ∈ D.pushRev R a, A.toFinset.Nonempty := by
  induction R with
  | nil =>
    rw [pushRev_nil]
    refine ⟨trivial, fun X hX => ?_⟩
    rw [List.mem_singleton] at hX
    subst hX; exact Finset.singleton_nonempty a
  | cons A rest ih =>
    by_cases h1 : ∃ b ∈ A.toFinset, D.rel b a
    · rw [pushRev_cons_of_dep _ _ _ _ h1]
      refine ⟨⟨?_, hR⟩, ?_⟩
      · intro x hx
        rw [IndepSet.toFinset_singleton, Finset.coe_singleton, Set.mem_singleton_iff] at hx
        subst hx; exact (D.mem_depSet).mpr h1
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hX
        · exact Finset.singleton_nonempty a
        · exact hne X hX
    · cases rest with
      | nil =>
        rw [pushRev_cons_nil_of_not_dep _ _ _ h1]
        refine ⟨trivial, fun X hX => ?_⟩
        rw [List.mem_singleton] at hX
        subst hX; exact Finset.insert_nonempty a A.toFinset
      | cons B rest' =>
        rcases hR with ⟨hAB, hrest⟩
        by_cases h2 : ∃ c ∈ B.toFinset, D.rel c a
        · rw [pushRev_cons_cons_of_dep _ _ _ _ _ h1 h2]
          refine ⟨⟨?_, hrest⟩, ?_⟩
          · intro x hx
            rw [IndepSet.toFinset_insert, Finset.coe_insert, Set.mem_insert_iff] at hx
            rcases hx with rfl | hx
            · exact (D.mem_depSet).mpr h2
            · exact hAB hx
          · intro X hX
            rcases List.mem_cons.mp hX with rfl | hX
            · exact Finset.insert_nonempty a A.toFinset
            · exact hne X (List.mem_cons_of_mem A hX)
        · rw [pushRev_cons_cons_of_not_dep _ _ _ _ _ h1 h2]
          have hne_rest : ∀ X ∈ B :: rest', X.toFinset.Nonempty :=
            fun X hX => hne X (List.mem_cons_of_mem A hX)
          obtain ⟨hRev', hne'⟩ := ih hrest hne_rest
          obtain ⟨B', tail', hpr, _, hBsub, _⟩ := D.head_pushRev_sup B rest' a h2
          rw [hpr] at hRev' hne' ⊢
          refine ⟨⟨hAB.trans (D.depSet_mono (Finset.coe_subset.mpr hBsub)), hRev'⟩, ?_⟩
          intro X hX
          rcases List.mem_cons.mp hX with rfl | hX
          · exact hne X List.mem_cons_self
          · exact hne' X hX

/-- Right-insertion commutes for independent letters. -/
theorem pushRight_comm [DecidableEq α] [DecidableRel D.rel]
    {a b : α} (hab : D.indep a b) (W : List (IndepSet D)) :
    D.pushRight (D.pushRight W a) b = D.pushRight (D.pushRight W b) a := by
  simp only [pushRight, List.reverse_reverse]
  rw [D.pushRev_comm hab]

/-- Right-insertion evaluates to right-multiplying by `[a]`. -/
theorem evalFNF_pushRight [DecidableEq α] [DecidableRel D.rel]
    (W : List (IndepSet D)) (a : α) :
    D.evalFNF (D.pushRight W a) = D.evalFNF W * D.toTrace [a] := by
  simpa [pushRight] using D.evalFNF_pushRev W.reverse a

/-- Right-insertion preserves `IsFNF`. -/
theorem isFNF_pushRight [DecidableEq α] [DecidableRel D.rel]
    {W : List (IndepSet D)} (hW : D.IsFNF W) (a : α) :
    D.IsFNF (D.pushRight W a) := by
  have hrev : D.IsRevEFNF W.reverse :=
    (D.isRevEFNF_iff_isEFNF_reverse W.reverse).mpr (by simpa using hW.1)
  have hne : ∀ A ∈ W.reverse, A.toFinset.Nonempty := fun A hA => hW.2 A (List.mem_reverse.mp hA)
  obtain ⟨h1, h2⟩ := D.pushRev_preserves_isFNF hrev hne a
  exact ⟨(D.isRevEFNF_iff_isEFNF_reverse _).mp h1, fun A hA => h2 A (List.mem_reverse.mp hA)⟩

/-- Computing the Foata normal form of a word `w ∈ Σ*` by folding `pushRight`. -/
def fnfWord [DecidableEq α] [DecidableRel D.rel] (w : List α) : List (IndepSet D) :=
  w.foldl D.pushRight []

private theorem fnfWord_traceStep [DecidableEq α] [DecidableRel D.rel]
    {u v : List α} (h : D.TraceStep u v) : D.fnfWord u = D.fnfWord v := by
  cases h with
  | swap p q hab =>
    simp only [fnfWord, List.foldl_append, List.foldl_cons]
    rw [D.pushRight_comm hab]

private theorem fnfWord_traceEquiv [DecidableEq α] [DecidableRel D.rel]
    {u v : List α} (h : D.TraceEquiv u v) : D.fnfWord u = D.fnfWord v := by
  rw [D.traceEquiv_iff] at h
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (D.fnfWord_traceStep hs)

/-- The canonical *Foata normal form* `fnf(x) ∈ 𝔉*` of a trace `x ∈ 𝕄`
(`main.tex` lines 772–774, `[CarF69, Theorem 1.2]`). -/
def fnf [DecidableEq α] [DecidableRel D.rel] (x : D.TraceMonoid) : List (IndepSet D) :=
  Quotient.liftOn x D.fnfWord fun _ _ h => D.fnfWord_traceEquiv h

/-- `fnf [w] = fnfWord w`. -/
@[simp]
theorem fnf_toTrace [DecidableEq α] [DecidableRel D.rel] (w : List α) :
    D.fnf (D.toTrace w) = D.fnfWord w := by rfl

/-- `fnf(x)` is in Foata normal form. -/
theorem isFNF_fnf [DecidableEq α] [DecidableRel D.rel] (x : D.TraceMonoid) :
    D.IsFNF (D.fnf x) := by
  obtain ⟨w, rfl⟩ := D.exists_toTrace x
  rw [D.fnf_toTrace, fnfWord]
  suffices ∀ W, D.IsFNF W → D.IsFNF (w.foldl D.pushRight W) from this [] D.isFNF_nil
  induction w with
  | nil => intro W hW; exact hW
  | cons a ws ih => intro W hW; exact ih (D.pushRight W a) (D.isFNF_pushRight hW a)

/-- `[fnf(x)] = x`. -/
@[simp]
theorem evalFNF_fnf [DecidableEq α] [DecidableRel D.rel] (x : D.TraceMonoid) :
    D.evalFNF (D.fnf x) = x := by
  obtain ⟨w, rfl⟩ := D.exists_toTrace x
  rw [D.fnf_toTrace, fnfWord]
  suffices ∀ W, D.evalFNF (w.foldl D.pushRight W) = D.evalFNF W * D.toTrace w by
    simpa using this []
  induction w with
  | nil => intro W; simp
  | cons a ws ih =>
    intro W
    have hcons : D.toTrace (a :: ws) = D.toTrace [a] * D.toTrace ws := by
      rw [← D.toTrace_append]; rfl
    rw [List.foldl_cons, ih, D.evalFNF_pushRight, mul_assoc, hcons]

private theorem foldl_pushRev_indepSet [DecidableEq α] [DecidableRel D.rel]
    (R : List (IndepSet D)) (B : IndepSet D) (hBne : B.toFinset.Nonempty)
    (hdep : ∀ A rest, R = A :: rest → (B.toFinset : Set α) ⊆ D.depSet (A.toFinset : Set α))
    (w : List α) (hnodup : w.Nodup) (hmem : ∀ c, c ∈ w ↔ c ∈ B.toFinset) :
    w.foldl D.pushRev R = B :: R := by
  cases w with
  | nil =>
    obtain ⟨a, ha⟩ := hBne
    exact absurd ((hmem a).mpr ha) List.not_mem_nil
  | cons a ws =>
    have hloop : ∀ (us : List α) (S : IndepSet D),
        S.toFinset.Nonempty →
        ∀ (hSsub : S.toFinset ⊆ B.toFinset),
        us.Nodup →
        ∀ (hus : ∀ c ∈ us, c ∈ B.toFinset ∧ c ∉ S.toFinset),
        us.foldl D.pushRev (S :: R) =
          B.sub (S.toFinset ∪ us.toFinset) (Finset.union_subset hSsub fun c hc =>
            (hus c (List.mem_toFinset.mp hc)).1) :: R := by
      intro us
      induction us with
      | nil =>
        intro S _ _ _ _
        simp only [List.foldl_nil, List.toFinset_nil, Finset.union_empty]
        congr 1
      | cons c cs ih =>
        intro S hSne hSsub hnd hcs
        rw [List.nodup_cons] at hnd
        have hcB : c ∈ B.toFinset := (hcs c List.mem_cons_self).1
        have hcNotS : c ∉ S.toFinset := (hcs c List.mem_cons_self).2
        have hnot_depS : ¬ ∃ x ∈ S.toFinset, D.rel x c := by
          rintro ⟨x, hx, hxc⟩
          have hxc_ne : x ≠ c := fun h => hcNotS (h ▸ hx)
          exact (B.pairwise_indep x (hSsub hx) c hcB hxc_ne).not_rel hxc
        let S' := S.insert c fun b hb =>
          (D.indep_iff_not_rel).mpr fun hcb => hnot_depS ⟨b, hb, D.symm hcb⟩
        have hstep : D.pushRev (S :: R) c = S' :: R := by
          cases R with
          | nil => exact D.pushRev_cons_nil_of_not_dep S c hnot_depS
          | cons A rest =>
            exact D.pushRev_cons_cons_of_dep S A rest c hnot_depS
              ((D.mem_depSet).mp (hdep A rest rfl hcB))
        rw [List.foldl_cons, hstep]
        have hS'sub : S'.toFinset ⊆ B.toFinset := Finset.insert_subset hcB hSsub
        have hcs' : ∀ x ∈ cs, x ∈ B.toFinset ∧ x ∉ S'.toFinset := by
          intro x hx
          have hx1 := hcs x (List.mem_cons_of_mem c hx)
          refine ⟨hx1.1, ?_⟩
          simp only [S', IndepSet.toFinset_insert, Finset.mem_insert, not_or]
          exact ⟨fun hxc => hnd.1 (hxc ▸ hx), hx1.2⟩
        rw [ih S' (Finset.insert_nonempty c S.toFinset) hS'sub hnd.2 hcs']
        congr 1
        ext x
        simp only [IndepSet.toFinset_sub, S', IndepSet.toFinset_insert, Finset.mem_union,
          Finset.mem_insert, List.toFinset_cons, List.mem_toFinset]
        tauto
    rw [List.nodup_cons] at hnodup
    have haB : a ∈ B.toFinset := (hmem a).mp List.mem_cons_self
    have hfirst : D.pushRev R a = IndepSet.singleton D a :: R := by
      cases R with
      | nil => exact D.pushRev_nil a
      | cons A rest =>
        exact D.pushRev_cons_of_dep A rest a ((D.mem_depSet).mp (hdep A rest rfl haB))
    rw [List.foldl_cons, hfirst]
    have hSsub : (IndepSet.singleton D a).toFinset ⊆ B.toFinset :=
      Finset.singleton_subset_iff.mpr haB
    have hus : ∀ c ∈ ws, c ∈ B.toFinset ∧ c ∉ (IndepSet.singleton D a).toFinset := by
      intro c hc
      refine ⟨(hmem c).mp (List.mem_cons_of_mem a hc), ?_⟩
      simp only [IndepSet.toFinset_singleton, Finset.mem_singleton]
      intro hca; exact hnodup.1 (hca ▸ hc)
    rw [hloop ws (IndepSet.singleton D a) (Finset.singleton_nonempty a) hSsub hnodup.2 hus]
    congr 1
    ext c
    simp only [IndepSet.toFinset_sub, IndepSet.toFinset_singleton, Finset.mem_union,
      Finset.mem_singleton, List.mem_toFinset, ← hmem c, List.mem_cons]

/-- **Cartier–Foata Uniqueness Theorem (`[CarF69, Theorem 1.2]`, `main.tex` lines 772–774)**:
if `W ∈ 𝔉*` is in Foata normal form, then `fnf([W]) = W`. -/
theorem fnf_evalFNF [DecidableEq α] [DecidableRel D.rel] {W : List (IndepSet D)}
    (hW : D.IsFNF W) : D.fnf (D.evalFNF W) = W := by
  suffices ∀ R : List (IndepSet D), D.IsRevEFNF R → (∀ A ∈ R, A.toFinset.Nonempty) →
      D.fnf (D.evalFNF R.reverse) = R.reverse by
    have hrev := (D.isRevEFNF_iff_isEFNF_reverse W.reverse).mpr (by simpa using hW.1)
    have hne : ∀ A ∈ W.reverse, A.toFinset.Nonempty := fun A hA => hW.2 A (List.mem_reverse.mp hA)
    simpa using this W.reverse hrev hne
  intro R
  induction R with
  | nil => intro _ _; rfl
  | cons B rest ih =>
    intro hrev hne
    have hrest_rev : D.IsRevEFNF rest := by
      cases rest with
      | nil => trivial
      | cons A rest' => exact hrev.2
    have hrest_ne : ∀ A ∈ rest, A.toFinset.Nonempty :=
      fun A hA => hne A (List.mem_cons_of_mem B hA)
    have hih := ih hrest_rev hrest_ne
    have hfold_append : ∀ (x : D.TraceMonoid) (u : List α),
        D.fnf (x * D.toTrace u) = (u.foldl D.pushRev (D.fnf x).reverse).reverse := by
      intro x u
      obtain ⟨w, rfl⟩ := D.exists_toTrace x
      rw [← D.toTrace_append, D.fnf_toTrace, D.fnf_toTrace, fnfWord, fnfWord, List.foldl_append]
      suffices ∀ (W₀ : List (IndepSet D)),
          u.foldl D.pushRight W₀ = (u.foldl D.pushRev W₀.reverse).reverse from this _
      induction u with
      | nil => intro W₀; simp
      | cons c cs ihu =>
        intro W₀
        simp only [List.foldl_cons, ihu, pushRight, List.reverse_reverse]
    have hB_list : B.toTrace = D.toTrace B.toFinset.toList :=
      (IndepSet.toTrace_eq_of_nodup D (Finset.nodup_toList _) (fun _ => Finset.mem_toList)).symm
    rw [List.reverse_cons, D.evalFNF_append, D.evalFNF_singleton, hB_list, hfold_append, hih,
      List.reverse_reverse]
    have hdep : ∀ A rest', rest = A :: rest' →
        (B.toFinset : Set α) ⊆ D.depSet (A.toFinset : Set α) := by
      rintro A rest' rfl
      exact hrev.1
    rw [D.foldl_pushRev_indepSet rest B (hne B List.mem_cons_self) hdep
      B.toFinset.toList (Finset.nodup_toList _) (fun _ => Finset.mem_toList)]
    exact List.reverse_cons

/-- **Cartier–Foata Existence and Uniqueness** (`[CarF69, Theorem 1.2]`, `main.tex` lines 772–774):
every trace `x ∈ 𝕄` has a unique Foata normal form word `W ∈ 𝔉*` with `[W] = x`. -/
theorem existsUnique_isFNF_evalFNF (x : D.TraceMonoid) :
    ∃! W : List (IndepSet D), D.IsFNF W ∧ D.evalFNF W = x := by
  classical
  refine ⟨D.fnf x, ⟨D.isFNF_fnf x, D.evalFNF_fnf x⟩, ?_⟩
  rintro W ⟨hW, rfl⟩
  exact (D.fnf_evalFNF hW).symm

/-- Extended Foata normal forms of a trace `x` are precisely `fnf(x) · {∅}*`
(`main.tex` lines 783–787). -/
theorem isEFNF_and_evalFNF_eq_iff [DecidableEq α] [DecidableRel D.rel]
    {W : List (IndepSet D)} {x : D.TraceMonoid} :
    (D.IsEFNF W ∧ D.evalFNF W = x) ↔
      ∃ k : ℕ, W = D.fnf x ++ List.replicate k (IndepSet.empty D) := by
  have heval_rep : ∀ k : ℕ, D.evalFNF (List.replicate k (IndepSet.empty D)) = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  constructor
  · rintro ⟨hW, rfl⟩
    obtain ⟨U, k, hU, rfl⟩ := hW.exists_fnf_append_replicate_empty
    refine ⟨k, ?_⟩
    rw [D.evalFNF_append, heval_rep, mul_one, D.fnf_evalFNF hU]
  · rintro ⟨k, rfl⟩
    refine ⟨(D.isFNF_fnf x).1.append_replicate_empty k, ?_⟩
    rw [D.evalFNF_append, D.evalFNF_fnf, heval_rep, mul_one]

/-- Two `eFNF` words of the same length represent the same trace iff they are equal. -/
theorem eq_of_isEFNF_of_evalFNF_eq {U V : List (IndepSet D)}
    (hU : D.IsEFNF U) (hV : D.IsEFNF V) (hlen : U.length = V.length)
    (heval : D.evalFNF U = D.evalFNF V) : U = V := by
  classical
  obtain ⟨k₁, hUeq⟩ := (D.isEFNF_and_evalFNF_eq_iff (x := D.evalFNF U)).mp ⟨hU, rfl⟩
  obtain ⟨k₂, hVeq⟩ := (D.isEFNF_and_evalFNF_eq_iff (x := D.evalFNF U)).mp ⟨hV, heval.symm⟩
  rw [hUeq, hVeq] at hlen ⊢
  have hk : k₁ = k₂ := by simp only [List.length_append, List.length_replicate] at hlen; omega
  rw [hk]

/-! ### Lemma `L-fnf-product` (`main.tex` lines 799–898) -/

/-- **Lemma `L-fnf-product`** (`main.tex` lines 799–816): for a word `W = A₁ ⋯ Aₙ` in extended
Foata normal form and traces `x, y ∈ 𝕄`, `x * y = [W]` holds iff there exist subsets `Bᵢ ⊆ Aᵢ`
such that `(A₁ \ B₁) ⋯ (Aₙ \ Bₙ)` is in extended Foata normal form, `Bᵢ ∥ (Aⱼ \ Bⱼ)` for all
`i < j`, `x = [(A₁ \ B₁) ⋯ (Aₙ \ Bₙ)]`, and `y = [B₁ ⋯ Bₙ]`. -/
theorem levi_fnf_product [DecidableEq α] {W : List (IndepSet D)} (hW : D.IsEFNF W)
    {x y : D.TraceMonoid} :
    x * y = D.evalFNF W ↔
      ∃ Bs : List (IndepSet D),
        ∃ hlen : Bs.length = W.length,
          (∀ (i : ℕ) (hi : i < W.length), (Bs[i]'(hlen.symm ▸ hi)).toFinset ⊆ W[i].toFinset) ∧
          D.IsEFNF (List.zipWith (fun A B => A.sdiff B.toFinset) W Bs) ∧
          (∀ (i j : ℕ) (hi : i < W.length) (hj : j < W.length), i < j →
            D.SetIndep ((Bs[i]'(hlen.symm ▸ hi)).toFinset : Set α)
              (((W[j].sdiff (Bs[j]'(hlen.symm ▸ hj)).toFinset).toFinset) : Set α)) ∧
          x = D.evalFNF (List.zipWith (fun A B => A.sdiff B.toFinset) W Bs) ∧
          y = D.evalFNF Bs := by
  constructor
  · intro hxy
    obtain ⟨ps, hlen_ps, hmatch, hind, hx, hy⟩ :=
      D.levi_lemma_list (xs := W.map IndepSet.toTrace) hxy
    have hlen_p : ps.length = W.length := by simpa using hlen_ps
    have hex : ∀ (i : Fin W.length),
        ∃ (B : IndepSet D),
          B.toFinset ⊆ W[i].toFinset ∧
          (ps[i.val]'(hlen_p.symm ▸ i.isLt)).1 = (W[i].sdiff B.toFinset).toTrace ∧
          (ps[i.val]'(hlen_p.symm ▸ i.isLt)).2 = B.toTrace := by
      intro i
      have hm := hmatch i.val (by simp)
      simp only [List.getElem_map] at hm
      obtain ⟨B, hBA, hx_i, hy_i⟩ := IndepSet.exists_sdiff_sub_of_mul_eq D hm
      exact ⟨W[i].sub B hBA, hBA, hx_i, hy_i⟩
    choose fB hfB_sub hfB_x hfB_y using hex
    let Bs : List (IndepSet D) := List.ofFn fB
    have hlen_Bs : Bs.length = W.length := List.length_ofFn
    have hBs_get : ∀ (i : ℕ) (hi : i < W.length),
        Bs[i]'(hlen_Bs.symm ▸ hi) = fB ⟨i, hi⟩ := fun i hi => List.getElem_ofFn _
    have hzip_len : (List.zipWith (fun A B => A.sdiff B.toFinset) W Bs).length = W.length := by
      simp [hlen_Bs]
    have hzip_get : ∀ (i : ℕ) (hi : i < W.length),
        (List.zipWith (fun A B => A.sdiff B.toFinset) W Bs)[i]'(hzip_len.symm ▸ hi) =
        W[i].sdiff (fB ⟨i, hi⟩).toFinset := by
      intro i hi
      simp [List.getElem_zipWith, hBs_get i hi]
    refine ⟨Bs, hlen_Bs, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hBs_get i hi]
      exact hfB_sub ⟨i, hi⟩
    · intro i hi
      have hiW : i + 1 < W.length := by simpa [hzip_len] using hi
      rw [hzip_get i (by omega), hzip_get (i + 1) hiW]
      intro b hb
      simp only [IndepSet.toFinset_sdiff, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hb
      obtain ⟨a, haW, hab⟩ := (D.mem_depSet).mp (hW i hiW hb.1)
      refine (D.mem_depSet).mpr ⟨a, ?_, hab⟩
      simp only [IndepSet.toFinset_sdiff, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe]
      refine ⟨haW, fun haB => ?_⟩
      have hind_step := hind i (i + 1) (by omega) (by omega) (Nat.lt_succ_self i)
      rw [D.traceIndep_iff, hfB_y ⟨i, by omega⟩, hfB_x ⟨i + 1, hiW⟩] at hind_step
      have ha_alph : a ∈ D.traceAlph (fB ⟨i, by omega⟩).toTrace := by simpa using haB
      have hb_alph : b ∈ D.traceAlph (W[i + 1].sdiff (fB ⟨i + 1, hiW⟩).toFinset).toTrace := by
        simpa [IndepSet.toFinset_sdiff] using hb
      exact (hind_step a ha_alph b hb_alph).not_rel hab
    · intro i j hi hj hij
      rw [hBs_get i hi, hBs_get j hj, D.setIndep_iff]
      have hind_step := hind i j (by omega) (by omega) hij
      rw [D.traceIndep_iff, hfB_y ⟨i, hi⟩, hfB_x ⟨j, hj⟩] at hind_step
      intro a ha b hb
      exact hind_step a (by simpa using ha) b (by simpa using hb)
    · rw [hx, evalFNF]
      congr 1
      apply List.ext_getElem
      · simp [hlen_p, hlen_Bs]
      · intro i h1 h2
        have hi : i < W.length := by simpa [hlen_p] using h1
        simp only [List.getElem_map]
        rw [hzip_get i hi]
        exact hfB_x ⟨i, hi⟩
    · rw [hy, evalFNF]
      congr 1
      apply List.ext_getElem
      · simp [hlen_p, hlen_Bs]
      · intro i h1 h2
        have hi : i < W.length := by simpa [hlen_p] using h1
        simp only [List.getElem_map]
        rw [hBs_get i hi]
        exact hfB_y ⟨i, hi⟩
  · rintro ⟨Bs, hlen, hsub, _, hind, rfl, rfl⟩
    clear hW
    suffices ∀ (W Bs : List (IndepSet D)) (hlen : Bs.length = W.length),
        (∀ (i : ℕ) (hi : i < W.length), (Bs[i]'(hlen.symm ▸ hi)).toFinset ⊆ W[i].toFinset) →
        (∀ (i j : ℕ) (hi : i < W.length) (hj : j < W.length), i < j →
          D.SetIndep ((Bs[i]'(hlen.symm ▸ hi)).toFinset : Set α)
            (((W[j].sdiff (Bs[j]'(hlen.symm ▸ hj)).toFinset).toFinset) : Set α)) →
        D.evalFNF (List.zipWith (fun A B => A.sdiff B.toFinset) W Bs) * D.evalFNF Bs =
          D.evalFNF W from this W Bs hlen hsub hind
    intro W
    induction W with
    | nil =>
      intro Bs hlen _ _
      cases Bs with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons A W ih =>
      intro Bs hlen hsub hind
      cases Bs with
      | nil => simp at hlen
      | cons B Bs =>
        have hlen' : Bs.length = W.length := Nat.succ.inj hlen
        have hsub0 : B.toFinset ⊆ A.toFinset := hsub 0 (by simp)
        have hsub' : ∀ (i : ℕ) (hi : i < W.length),
            (Bs[i]'(hlen'.symm ▸ hi)).toFinset ⊆ W[i].toFinset :=
          fun i hi => hsub (i + 1) (Nat.succ_lt_succ hi)
        have hind' : ∀ (i j : ℕ) (hi : i < W.length) (hj : j < W.length), i < j →
            D.SetIndep ((Bs[i]'(hlen'.symm ▸ hi)).toFinset : Set α)
              (((W[j].sdiff (Bs[j]'(hlen'.symm ▸ hj)).toFinset).toFinset) : Set α) :=
          fun i j hi hj hij =>
            hind (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
              (Nat.succ_lt_succ hij)
        have hcomm : D.evalFNF (List.zipWith (fun A B => A.sdiff B.toFinset) W Bs) * B.toTrace =
            B.toTrace * D.evalFNF (List.zipWith (fun A B => A.sdiff B.toFinset) W Bs) := by
          apply D.mul_comm_of_traceIndep
          rw [D.traceIndep_iff]
          intro c hc d hd
          have hdB : d ∈ B.toFinset := by simpa using hd
          have hc_ex : ∃ (j : ℕ) (hj : j < W.length),
              c ∈ (W[j].sdiff (Bs[j]'(hlen'.symm ▸ hj)).toFinset).toFinset := by
            have hzip_mem : ∀ (L : List (IndepSet D)),
                c ∈ D.traceAlph (D.evalFNF L) → ∃ X ∈ L, c ∈ X.toFinset := by
              intro L hL
              induction L with
              | nil => simp at hL
              | cons X Xs ihL =>
                rw [D.evalFNF_cons, D.traceAlph_mul] at hL
                rcases hL with hX | hXs
                · exact ⟨X, List.mem_cons_self, by simpa using hX⟩
                · obtain ⟨Y, hY, hcY⟩ := ihL hXs
                  exact ⟨Y, List.mem_cons_of_mem X hY, hcY⟩
            obtain ⟨X, hX, hcX⟩ := hzip_mem _ hc
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hX
            have hjW : j < W.length := by simpa [hlen'] using hj
            refine ⟨j, hjW, ?_⟩
            simpa [List.getElem_zipWith] using hcX
          obtain ⟨j, hj, hc_j⟩ := hc_ex
          exact D.indep_symm ((D.setIndep_iff.mp
            (hind 0 (j + 1) (by simp) (Nat.succ_lt_succ hj) (Nat.succ_pos j))) d hdB c hc_j)
        have hAB : (A.sdiff B.toFinset).toTrace * B.toTrace = A.toTrace := by
          have hBeq : B = A.sub B.toFinset hsub0 := IndepSet.ext rfl
          rw [hBeq]
          exact IndepSet.toTrace_sdiff_mul_sub D A B.toFinset hsub0
        simp only [List.zipWith_cons_cons, D.evalFNF_cons]
        calc
          ((A.sdiff B.toFinset).toTrace *
              D.evalFNF (List.zipWith (fun A B => A.sdiff B.toFinset) W Bs)) *
            (B.toTrace * D.evalFNF Bs)
              = (A.sdiff B.toFinset).toTrace *
                  ((D.evalFNF (List.zipWith (fun A B => A.sdiff B.toFinset) W Bs) * B.toTrace) *
                    D.evalFNF Bs) := by simp [mul_assoc]
          _ = (A.sdiff B.toFinset).toTrace *
                  ((B.toTrace * D.evalFNF (List.zipWith (fun A B => A.sdiff B.toFinset) W Bs)) *
                    D.evalFNF Bs) := by rw [hcomm]
          _ = ((A.sdiff B.toFinset).toTrace * B.toTrace) *
                  (D.evalFNF (List.zipWith (fun A B => A.sdiff B.toFinset) W Bs) *
                    D.evalFNF Bs) := by simp [mul_assoc]
          _ = A.toTrace * D.evalFNF W := by rw [hAB, ih Bs hlen' hsub' hind']

/-! ### Example `E-eFNF` (`main.tex` lines 746–759 and 775–781) -/

/-- Three-letter alphabet `{a, b, c}` for Example `E-eFNF` (`main.tex` line 747). -/
inductive ABC : Type
  | a | b | c
  deriving DecidableEq, Repr

instance instFintypeABC : Fintype ABC where
  elems := {ABC.a, ABC.b, ABC.c}
  complete x := by cases x <;> simp

/-- Dependence alphabet on `{a, b, c}` with `D` the reflexive symmetric closure of
`{(a, b), (b, c)}` (`main.tex` lines 747–748). -/
@[expose]
def exampleEFNFDep : DependenceAlphabet ABC where
  rel x y := x = y ∨ (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a) ∨
    (x = .b ∧ y = .c) ∨ (x = .c ∧ y = .b)
  refl _ := Or.inl rfl
  symm h := by rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

instance instDecidableRelExampleEFNFDep : DecidableRel exampleEFNFDep.rel := by
  intro x y; unfold exampleEFNFDep; infer_instance

/-- Verification of Example `E-eFNF` (`main.tex` lines 746–759 and 775–781):
`{a, c}`, `{a}`, `{b}`, `{c}`, `∅` are the 5 independent sets; `{a, c}{b}{a, c}`,
`{a}{b}{a, c}`, `{a, c}{b}{a, c}∅∅`, and `{a, c}^n` are in `eFNF`; `{a}{a, c}` is not in `eFNF`;
and `fnf([a^n c^n]) = {a, c}^n`. -/
theorem example_eFNF_properties :
    let D := exampleEFNFDep
    let sAC : IndepSet D := ⟨{ABC.a, ABC.c}, by
      intro x hx y hy hxy
      rw [D.indep_iff_not_rel]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp_all [D, exampleEFNFDep]⟩
    let sA : IndepSet D := IndepSet.singleton D .a
    let sB : IndepSet D := IndepSet.singleton D .b
    let sC : IndepSet D := IndepSet.singleton D .c
    let sE : IndepSet D := IndepSet.empty D
    ((Finset.univ : Finset (IndepSet D)) = {sAC, sA, sB, sC, sE} ∧
      Fintype.card (IndepSet D) = 5) ∧
    D.IsFNF [sAC, sB, sAC] ∧
    D.IsFNF [sA, sB, sAC] ∧
    D.IsEFNF [sAC, sB, sAC, sE, sE] ∧
    ¬ D.IsEFNF [sA, sAC] ∧
    (∀ n : ℕ, D.fnf (D.toTrace (List.replicate n ABC.a ++ List.replicate n ABC.c)) =
      List.replicate n sAC) := by
  intro D sAC sA sB sC sE
  have hsAC_toTrace : sAC.toTrace = D.toTrace [ABC.a, ABC.c] := by
    symm
    apply IndepSet.toTrace_eq_of_nodup D (by decide)
    intro x; cases x <;> simp [sAC]
  have hac_ind : D.indep ABC.a ABC.c :=
    (D.indep_iff_not_rel).mpr (by simp [D, exampleEFNFDep])
  have hW_efnf : D.IsEFNF [sAC, sB, sAC] := by
    rw [D.isEFNF_cons_cons, D.isEFNF_cons_cons]
    refine ⟨?_, ?_, D.isEFNF_singleton _⟩
    · intro x hx
      simp only [sB, IndepSet.toFinset_singleton, Finset.coe_singleton, Set.mem_singleton_iff] at hx
      subst hx; exact (D.mem_depSet).mpr ⟨.a, by simp [sAC], by simp [D, exampleEFNFDep]⟩
    · intro x hx
      simp only [sAC, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;>
        exact (D.mem_depSet).mpr ⟨.b, by simp [sB], by simp [D, exampleEFNFDep]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcard : (Finset.univ : Finset (IndepSet D)) = {sAC, sA, sB, sC, sE} := by
      ext X
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases ha : ABC.a ∈ X.toFinset <;>
      by_cases hb : ABC.b ∈ X.toFinset <;>
      by_cases hc : ABC.c ∈ X.toFinset
      · exact False.elim
          ((X.pairwise_indep .a ha .b hb (by decide)).not_rel (by simp [D, exampleEFNFDep]))
      · exact False.elim
          ((X.pairwise_indep .a ha .b hb (by decide)).not_rel (by simp [D, exampleEFNFDep]))
      · left; ext x; cases x <;> simp [sAC, ha, hb, hc]
      · right; left; ext x; cases x <;> simp [sA, ha, hb, hc]
      · exact False.elim
          ((X.pairwise_indep .b hb .c hc (by decide)).not_rel (by simp [D, exampleEFNFDep]))
      · right; right; left; ext x; cases x <;> simp [sB, ha, hb, hc]
      · right; right; right; left; ext x; cases x <;> simp [sC, ha, hb, hc]
      · right; right; right; right; ext x; cases x <;> simp [sE, ha, hb, hc]
    refine ⟨hcard, ?_⟩
    rw [Fintype.card, hcard]
    have h1 : sAC ∉ ({sA, sB, sC, sE} : Finset (IndepSet D)) := by decide
    have h2 : sA ∉ ({sB, sC, sE} : Finset (IndepSet D)) := by decide
    have h3 : sB ∉ ({sC, sE} : Finset (IndepSet D)) := by decide
    have h4 : sC ∉ ({sE} : Finset (IndepSet D)) := by decide
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_singleton]
  · refine ⟨hW_efnf, fun X hX => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact ⟨.a, by simp [sAC]⟩
    · exact ⟨.b, by simp [sB]⟩
    · exact ⟨.a, by simp [sAC]⟩
  · refine ⟨?_, fun X hX => ?_⟩
    · rw [D.isEFNF_cons_cons, D.isEFNF_cons_cons]
      refine ⟨?_, ?_, D.isEFNF_singleton _⟩
      · intro x hx
        simp only [sB, IndepSet.toFinset_singleton, Finset.coe_singleton, Set.mem_singleton_iff]
          at hx
        subst hx; exact (D.mem_depSet).mpr ⟨.a, by simp [sA], by simp [D, exampleEFNFDep]⟩
      · intro x hx
        simp only [sAC, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;>
          exact (D.mem_depSet).mpr ⟨.b, by simp [sB], by simp [D, exampleEFNFDep]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · exact ⟨.a, by simp [sA]⟩
      · exact ⟨.b, by simp [sB]⟩
      · exact ⟨.a, by simp [sAC]⟩
  · simpa [sE] using hW_efnf.append_replicate_empty 2
  · intro h
    obtain ⟨x, hx, hxc⟩ :=
      (D.mem_depSet).mp (h 0 (by simp) (show ABC.c ∈ (sAC.toFinset : Set ABC) by simp [sAC]))
    have hxa : x = ABC.a := by
      simpa [sA] using hx
    subst hxa
    simp [D, exampleEFNFDep] at hxc
  · intro n
    have hrep_fnf : D.IsFNF (List.replicate n sAC) := by
      refine ⟨fun i hi => ?_, fun X hX => ?_⟩
      · have h1 : (List.replicate n sAC)[i]'(by omega) = sAC := List.getElem_replicate _
        have h2 : (List.replicate n sAC)[i + 1]'hi = sAC := List.getElem_replicate _
        rw [h1, h2]
        exact D.subset_depSet _
      · rw [List.eq_of_mem_replicate hX]
        exact ⟨.a, by simp [sAC]⟩
    have heval : D.evalFNF (List.replicate n sAC) =
        D.toTrace (List.replicate n ABC.a ++ List.replicate n ABC.c) := by
      clear hrep_fnf
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, D.evalFNF_cons, hsAC_toTrace, ih]
        have hcomm : D.toTrace [ABC.c] * D.toTrace (List.replicate n ABC.a) =
            D.toTrace (List.replicate n ABC.a) * D.toTrace [ABC.c] := by
          apply D.mul_comm_of_traceIndep
          rw [D.traceIndep_iff]
          intro x hx y hy
          rw [D.mem_traceAlph_toTrace, List.mem_singleton] at hx
          rw [D.mem_traceAlph_toTrace] at hy
          rw [List.eq_of_mem_replicate hy, hx]
          exact D.indep_symm hac_ind
        have hstep : D.toTrace (List.replicate (n + 1) ABC.a ++ List.replicate (n + 1) ABC.c) =
            D.toTrace [ABC.a] * (D.toTrace (List.replicate n ABC.a) *
              (D.toTrace [ABC.c] * D.toTrace (List.replicate n ABC.c))) := by
          have hl : List.replicate (n + 1) ABC.a ++ List.replicate (n + 1) ABC.c =
              [ABC.a] ++ List.replicate n ABC.a ++ ([ABC.c] ++ List.replicate n ABC.c) := by
            rw [List.replicate_succ, List.replicate_succ]; rfl
          rw [hl, D.toTrace_append, D.toTrace_append, D.toTrace_append, mul_assoc]
        have h2 : D.toTrace [ABC.a, ABC.c] = D.toTrace [ABC.a] * D.toTrace [ABC.c] := rfl
        rw [hstep, h2, D.toTrace_append, mul_assoc, ← mul_assoc (D.toTrace [ABC.c]), hcomm,
          mul_assoc]
    rw [← heval, D.fnf_evalFNF hrep_fnf]

end DependenceAlphabet

end Papers.arxiv_2507_15733
