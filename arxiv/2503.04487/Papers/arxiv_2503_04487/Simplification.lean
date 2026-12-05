module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savinien Kreczman, Sébastien Labbé, Manon
   Stipulanti, "Positionality of Dumont--Thomas numeration systems for integers",
   arXiv:2503.04487, https://arxiv.org/abs/2503.04487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_04487/README.md.
-/
public import Papers.arxiv_2503_04487.Preliminaries
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases

/-!
# Simplification to a Single Non-Final Letter, Fabre-Like Substitutions, and Conjugacy

This module formalizes the structural simplification of positional substitutions to substitutions
with a single non-final letter, Fabre-like substitutions and their Bertrand-type length recurrence,
and the characterization of conjugate substitutions via tree-shape equivalence under standard Lean
axioms, following Kreczman, Labbé, and Stipulanti (`arXiv:2503.04487`).

## Main declarations

* **Non-final letters and minimal alphabets**:
  `nonFinalLetters`, `mem_nonFinalLetters_iff`, `mem_nonFinalLetters_iff_mem_dropLast`,
  `IsSubstitution.nonFinalLetters_nonempty`, `IsMinimalAlphabetNat`, `IsMinimalAlphabetTwoSided`,
  `IsPrimitiveMorph.isMinimalAlphabetNat`, `IsPrimitiveMorph.isMinimalAlphabetTwoSided`,
  `IsSubstitution.isGrowingLetter_of_isMinimalAlphabetNat`.
* **Simplification to a single non-final letter**:
  `treeSameShape_of_const_length_on_nonFinalLetters`,
  `exists_single_nonFinalLetter_twoSidedTreeSameShape`,
  `thueMorseSubst`, `binarySingleSubst`, `isSubstitution_thueMorseSubst`,
  `nonFinalLetters_thueMorseSubst`, `length_iterWord_thueMorseSubst`,
  `treeSameShape_thueMorseSubst_binarySingleSubst`.
* **Fabre-like substitutions**:
  `fabreLikeNext`, `fabreLikeSubst`, `fabreLikeChain`, `fabreLikeDigits`, `IsFabreLike`,
  `isSubstitution_fabreLikeSubst`, `isProlongable_fabreLikeSubst_zero`,
  `isMinimalAlphabetNat_fabreLikeSubst_zero`, `nonFinalLetters_fabreLikeSubst`,
  `iterWord_succ_fabreLikeSubst`, `length_iterWord_fabreLikeSubst_succ`,
  `treeSameShape_fabreLikeSubst_iff_digits_eq`,
  `treeSameShape_fabreLikeSubst_iff_length_iterWord_eq`.
* **Conjugate substitutions and coding vs. unrestricted-morphism counterexample**:
  `IntertwinesByCoding`, `AreConjugateSubst`, `IntertwinesByCoding.treeSameShape`,
  `areConjugateSubst_iff_treeSameShape`, `areConjugateSubst_iff_treeSameShape_of_minimal`,
  `IntertwinesByMorphism`, `AreMorphismConjugateSubst`,
  `conjCounterTau`, `conjCounterMu`,
  `areMorphismConjugateSubst_conjCounterTau_conjCounterMu`,
  `not_treeSameShape_conjCounterTau_conjCounterMu`.

## Source correspondence

Corresponds to `paper-long.tex`:
* `\label{sec:particularizations}`: non-final letters `E_μ` and minimal alphabet hypotheses.
* `\label{lem:simplification-fabrelike}`: `treeSameShape_of_const_length_on_nonFinalLetters` and
  `exists_single_nonFinalLetter_twoSidedTreeSameShape`, plus the Thue–Morse benchmark
  (`thueMorseSubst`, `binarySingleSubst`).
* `\label{eq: Fabre like substitution}`: `fabreLikeSubst`, `fabreLikeChain`, `fabreLikeDigits`,
  `IsFabreLike`, and the Bertrand-type weight recurrence `length_iterWord_fabreLikeSubst_succ`.
* `\label{pro: conjugate substitutions}`: `IntertwinesByCoding`, `AreConjugateSubst`,
  `areConjugateSubst_iff_treeSameShape`, and `areConjugateSubst_iff_treeSameShape_of_minimal`.

## Formalization Notes

* In `\label{pro: conjugate substitutions}` (`arXiv:2503.04487`, Section 3.3), the definition of
  `τ → μ` asks for an arbitrary monoid morphism `h : A^* → B^*` satisfying `h(a) = b` and
  `h(μ(c)) = ν(h(c))` (`IntertwinesByMorphism` / `AreMorphismConjugateSubst`). However, the
  forward implication fails for unrestricted morphisms because a non-coding morphism can change
  word lengths and alter tree shapes. On `Fin 2`, `conjCounterTau` (`0 ↦ 01`, `1 ↦ 010`) and
  `conjCounterMu` (`0 ↦ 001`, `1 ↦ 0`) are both primitive substitutions on minimal alphabets with
  prolongable growing seed `0` (with `conjCounterMu` Fabre-like), and
  `AreMorphismConjugateSubst conjCounterTau 0 conjCounterMu 0` holds via `τ = conjCounterTau`,
  `h₁(x) = [x]`, and `h₂(0) = [0], h₂(1) = [0, 1]`, yet
  `¬ TreeSameShape conjCounterTau 0 conjCounterMu 0` at path `[2]`. Restricting `h` to
  letter-to-letter codings (`IntertwinesByCoding`, `AreConjugateSubst`), and assuming a growing
  seed `a` (automatic under the section's minimal-alphabet standing assumption), yields the
  intended equivalence `areConjugateSubst_iff_treeSameShape`.
-/

@[expose] public section

namespace Papers.arxiv_2503_04487

/-! ### 1. Non-Final Letters and Minimal Alphabets -/

section NonFinalAndMinimal

variable {A B : Type*}

/-- The set `E_μ` of non-final letters of `μ`: letters `c` appearing before a nonempty suffix in
some image `μ(d)`. -/
def nonFinalLetters (μ : WordMorphism A) : Set A :=
  {c : A | ∃ (d : A) (x y : List A), y ≠ [] ∧ μ.mapLetter d = x ++ [c] ++ y}

/-- Definitional expansion of `nonFinalLetters`. -/
theorem nonFinalLetters_def (μ : WordMorphism A) : nonFinalLetters μ =
    {c : A | ∃ (d : A) (x y : List A), y ≠ [] ∧ μ.mapLetter d = x ++ [c] ++ y} := rfl

/-- Membership characterization for `nonFinalLetters μ`. -/
@[simp, grind =]
theorem mem_nonFinalLetters_iff {μ : WordMorphism A} {c : A} :
    c ∈ nonFinalLetters μ ↔
      ∃ (d : A) (x y : List A), y ≠ [] ∧ μ.mapLetter d = x ++ [c] ++ y := Iff.rfl

/-- A letter `c` is non-final for `μ` iff it occurs in `(μ.mapLetter d).dropLast` for some
letter `d`. -/
theorem mem_nonFinalLetters_iff_mem_dropLast {μ : WordMorphism A} {c : A} :
    c ∈ nonFinalLetters μ ↔ ∃ d : A, c ∈ (μ.mapLetter d).dropLast := by
  constructor
  · rintro ⟨d, x, y, hy, hd⟩
    refine ⟨d, ?_⟩
    have hy' : y = y.dropLast ++ [y.getLast hy] := (List.dropLast_append_getLast hy).symm
    have hdl : (μ.mapLetter d).dropLast = x ++ [c] ++ y.dropLast := by
      conv_lhs => rw [hd, hy', ← List.append_assoc, List.dropLast_concat]
    rw [hdl]
    simp
  · rintro ⟨d, hc⟩
    have hd_ne : μ.mapLetter d ≠ [] := by
      intro hnil
      rw [hnil, List.dropLast_nil] at hc
      exact List.not_mem_nil hc
    obtain ⟨x, z, hxz⟩ := List.append_of_mem hc
    refine ⟨d, x, z ++ [(μ.mapLetter d).getLast hd_ne],
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
    have hfull := (List.dropLast_append_getLast hd_ne).symm
    rw [hxz] at hfull
    simpa [List.append_assoc] using hfull

private lemma dropLast_map_eq {X Y : Type*} (f : X → Y) (l : List X) :
    (l.map f).dropLast = l.dropLast.map f := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      simp only [List.map_cons, List.dropLast_cons_cons]
      congr 1

/-- Non-final letters are transported cleanly under alphabet equivalences. -/
theorem nonFinalLetters_reindex (e : A ≃ B) (μ : WordMorphism A) :
    nonFinalLetters (μ.reindex e) = e '' nonFinalLetters μ := by
  ext y
  simp only [Set.mem_image, mem_nonFinalLetters_iff_mem_dropLast]
  constructor
  · rintro ⟨d, hd⟩
    rw [WordMorphism.reindex_mapLetter, dropLast_map_eq, List.mem_map] at hd
    obtain ⟨c, hc, hce⟩ := hd
    exact ⟨c, ⟨e.symm d, hc⟩, hce⟩
  · rintro ⟨c, ⟨d, hc⟩, rfl⟩
    refine ⟨e d, ?_⟩
    rw [WordMorphism.reindex_mapLetter, e.symm_apply_apply, dropLast_map_eq, List.mem_map]
    exact ⟨c, hc, rfl⟩

/-- Every substitution admits at least one non-final letter. -/
theorem IsSubstitution.nonFinalLetters_nonempty {μ : WordMorphism A} (hμ : IsSubstitution μ) :
    (nonFinalLetters μ).Nonempty := by
  by_contra hne
  rw [Set.nonempty_def] at hne
  push Not at hne
  have hlen1 : ∀ d : A, (μ.mapLetter d).length ≤ 1 := fun d ↦ by
    have hdl : (μ.mapLetter d).dropLast = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun c hc ↦
        hne c (mem_nonFinalLetters_iff_mem_dropLast.2 ⟨d, hc⟩)
    have h0 := congrArg List.length hdl
    rw [List.length_dropLast, List.length_nil] at h0
    omega
  have hexp : ∀ w : List A, (μ.expand w).length ≤ w.length := fun w ↦ by
    induction w with
    | nil => simp
    | cons d u ih =>
      have hd := hlen1 d
      simp only [WordMorphism.expand_cons, List.length_append, List.length_cons]
      omega
  have hiter : ∀ (a : A) (n : ℕ), (μ.iterWord a n).length ≤ 1 := fun a n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [WordMorphism.iterWord_succ]
      exact (hexp _).trans ih
  obtain ⟨a, ha⟩ := hμ.exists_isGrowingLetter
  obtain ⟨n, hn⟩ := ha.exists_gt 1
  have := hiter a n
  omega

/-- Minimal alphabet condition for a one-sided seed `a`: every letter of `A` appears in some
iterate `μ^n(a)`. -/
def IsMinimalAlphabetNat (μ : WordMorphism A) (a : A) : Prop :=
  ∀ c : A, ∃ n : ℕ, c ∈ μ.iterWord a n

/-- Definitional expansion of `IsMinimalAlphabetNat`. -/
theorem isMinimalAlphabetNat_def (μ : WordMorphism A) (a : A) :
    IsMinimalAlphabetNat μ a = ∀ c : A, ∃ n : ℕ, c ∈ μ.iterWord a n := rfl

/-- Characterization of `IsMinimalAlphabetNat`. -/
@[simp, grind =]
theorem isMinimalAlphabetNat_iff {μ : WordMorphism A} {a : A} :
    IsMinimalAlphabetNat μ a ↔ ∀ c : A, ∃ n : ℕ, c ∈ μ.iterWord a n := Iff.rfl

/-- Minimal alphabet property is preserved under alphabet equivalences. -/
theorem IsMinimalAlphabetNat.reindex (e : A ≃ B) {μ : WordMorphism A} {a : A}
    (hmin : IsMinimalAlphabetNat μ a) : IsMinimalAlphabetNat (μ.reindex e) (e a) := fun y ↦ by
  obtain ⟨n, hn⟩ := hmin (e.symm y)
  refine ⟨n, ?_⟩
  rw [WordMorphism.iterWord_reindex, List.mem_map]
  exact ⟨e.symm y, hn, e.apply_symm_apply y⟩

/-- Minimal alphabet condition for a two-sided seed `b | a`: every letter of `A` appears in
some iterate `μ^n(b)` or `μ^n(a)`. -/
def IsMinimalAlphabetTwoSided (μ : WordMorphism A) (b a : A) : Prop :=
  ∀ c : A, ∃ n : ℕ, c ∈ μ.iterWord b n ∨ c ∈ μ.iterWord a n

/-- Definitional expansion of `IsMinimalAlphabetTwoSided`. -/
theorem isMinimalAlphabetTwoSided_def (μ : WordMorphism A) (b a : A) :
    IsMinimalAlphabetTwoSided μ b a =
      ∀ c : A, ∃ n : ℕ, c ∈ μ.iterWord b n ∨ c ∈ μ.iterWord a n := rfl

/-- Characterization of `IsMinimalAlphabetTwoSided`. -/
@[simp, grind =]
theorem isMinimalAlphabetTwoSided_iff {μ : WordMorphism A} {b a : A} :
    IsMinimalAlphabetTwoSided μ b a ↔
      ∀ c : A, ∃ n : ℕ, c ∈ μ.iterWord b n ∨ c ∈ μ.iterWord a n := Iff.rfl

/-- A primitive morphism satisfies the one-sided minimal alphabet condition for every seed. -/
theorem IsPrimitiveMorph.isMinimalAlphabetNat {μ : WordMorphism A} (hprim : IsPrimitiveMorph μ)
    (a : A) : IsMinimalAlphabetNat μ a := by
  obtain ⟨k, hk⟩ := hprim
  exact fun c ↦ ⟨k, hk c a⟩

/-- A primitive morphism satisfies the two-sided minimal alphabet condition for every seed. -/
theorem IsPrimitiveMorph.isMinimalAlphabetTwoSided {μ : WordMorphism A}
    (hprim : IsPrimitiveMorph μ) (b a : A) : IsMinimalAlphabetTwoSided μ b a := by
  obtain ⟨k, hk⟩ := hprim
  exact fun c ↦ ⟨k, Or.inr (hk c a)⟩

/-- One-sided minimality at `a` implies two-sided minimality at any `b | a`. -/
theorem IsMinimalAlphabetNat.isMinimalAlphabetTwoSided {μ : WordMorphism A} {a : A}
    (hmin : IsMinimalAlphabetNat μ a) (b : A) : IsMinimalAlphabetTwoSided μ b a := fun c ↦
  let ⟨n, hn⟩ := hmin c
  ⟨n, Or.inr hn⟩

private lemma length_mapLetter_le_length_expand_of_mem {ψ : WordMorphism A} {c : A} {w : List A}
    (hc : c ∈ w) : (ψ.mapLetter c).length ≤ (ψ.expand w).length := by
  induction w with
  | nil => cases hc
  | cons d u ih =>
    simp only [WordMorphism.expand_cons, List.length_append]
    rcases List.mem_cons.1 hc with rfl | hcu
    · exact Nat.le_add_right _ _
    · exact (ih hcu).trans (Nat.le_add_left _ _)

/-- In a substitution with a one-sided minimal alphabet starting at `a`, the seed `a` is
growing. -/
theorem IsSubstitution.isGrowingLetter_of_isMinimalAlphabetNat {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (hmin : IsMinimalAlphabetNat μ a) :
    IsGrowingLetter μ a := by
  obtain ⟨g, hg⟩ := hμ.exists_isGrowingLetter
  obtain ⟨k, hk⟩ := hmin g
  refine hμ.isNonerasing.isGrowingLetter_iff.2 fun N ↦ ?_
  obtain ⟨n, hn⟩ := hg.exists_gt N
  refine ⟨n + k, hn.trans_le ?_⟩
  rw [iterWord_add, WordMorphism.iterWord_eq_mapLetter_pow]
  exact length_mapLetter_le_length_expand_of_mem hk

end NonFinalAndMinimal

/-! ### 2. Simplification to a Single Non-Final Letter -/

section Simplification

variable {A B C : Type*}

private def spineLetter (μ : WordMorphism A) (hμ : IsNonerasing μ) (x : A) : ℕ → A
  | 0 => x
  | i + 1 => (μ.mapLetter (spineLetter μ hμ x i)).getLast (hμ _)

private def spinePrefix (μ : WordMorphism A) (hμ : IsNonerasing μ) (x : A) (i : ℕ) : List A :=
  (μ.mapLetter (spineLetter μ hμ x i)).dropLast

private lemma mapLetter_spineLetter (μ : WordMorphism A) (hμ : IsNonerasing μ) (x : A)
    (i : ℕ) :
    μ.mapLetter (spineLetter μ hμ x i) =
      spinePrefix μ hμ x i ++ [spineLetter μ hμ x (i + 1)] :=
  (List.dropLast_append_getLast (hμ (spineLetter μ hμ x i))).symm

private lemma mem_nonFinalLetters_of_mem_spinePrefix (μ : WordMorphism A) (hμ : IsNonerasing μ)
    (x : A) (i : ℕ) {z : A} (hz : z ∈ spinePrefix μ hμ x i) : z ∈ nonFinalLetters μ :=
  mem_nonFinalLetters_iff_mem_dropLast.2 ⟨spineLetter μ hμ x i, hz⟩

private lemma flatMap_congr_mem {α X : Type*} {l : List α} {f g : α → List X}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self,
      ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))]

private lemma expand_flatMap {X : Type*} (μ : WordMorphism X) {α : Type*} (l : List α)
    (f : α → List X) : μ.expand (l.flatMap f) = l.flatMap (fun i ↦ μ.expand (f i)) := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.flatMap_cons, WordMorphism.expand_append, ih]

private lemma length_flatMap_range {X : Type*} (k : ℕ) (f : ℕ → List X) :
    ((List.range k).flatMap f).length = ∑ i ∈ Finset.range k, (f i).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
      Finset.sum_range_succ]

private lemma iterWord_succ_eq_spine (μ : WordMorphism A) (hμ : IsNonerasing μ) (x : A)
    (k : ℕ) :
    μ.iterWord x (k + 1) =
      (List.range k).flatMap (fun i ↦ (μ.pow (k - i)).expand (spinePrefix μ hμ x i)) ++
        μ.mapLetter (spineLetter μ hμ x k) := by
  induction k with
  | zero => simp [WordMorphism.iterWord_one, spineLetter]
  | succ k ih =>
    rw [WordMorphism.iterWord_succ, ih, WordMorphism.expand_append, expand_flatMap]
    have hmap : (List.range k).flatMap
        (fun i ↦ μ.expand ((μ.pow (k - i)).expand (spinePrefix μ hμ x i))) =
        (List.range k).flatMap
          (fun i ↦ (μ.pow (k + 1 - i)).expand (spinePrefix μ hμ x i)) := by
      refine flatMap_congr_mem fun i hi ↦ ?_
      rw [List.mem_range] at hi
      rw [← WordMorphism.expand_comp, ← μ.pow_succ, show k - i + 1 = k + 1 - i by omega]
    have htail : μ.expand (μ.mapLetter (spineLetter μ hμ x k)) =
        (μ.pow (k + 1 - k)).expand (spinePrefix μ hμ x k) ++
          μ.mapLetter (spineLetter μ hμ x (k + 1)) := by
      conv_lhs => rw [mapLetter_spineLetter μ hμ x k]
      rw [WordMorphism.expand_append, WordMorphism.expand_singleton, Nat.add_sub_cancel_left,
        WordMorphism.pow_one]
    rw [hmap, htail]
    conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [List.append_assoc]

private lemma length_iterWord_succ_eq_spine (μ : WordMorphism A) (hμ : IsNonerasing μ) (x : A)
    (k : ℕ) :
    (μ.iterWord x (k + 1)).length =
      (∑ i ∈ Finset.range k, ((μ.pow (k - i)).expand (spinePrefix μ hμ x i)).length) +
        (μ.mapLetter (spineLetter μ hμ x k)).length := by
  rw [iterWord_succ_eq_spine μ hμ x k, List.length_append, length_flatMap_range]

private lemma length_expand_eq_mul_of_const {μ : WordMorphism A}
    (hconst : ∀ ℓ : ℕ, ∀ c ∈ nonFinalLetters μ, ∀ d ∈ nonFinalLetters μ,
      (μ.iterWord c ℓ).length = (μ.iterWord d ℓ).length)
    {c : A} (hc : c ∈ nonFinalLetters μ) (ℓ : ℕ) {w : List A}
    (hw : ∀ z ∈ w, z ∈ nonFinalLetters μ) :
    ((μ.pow ℓ).expand w).length = w.length * (μ.iterWord c ℓ).length := by
  induction w with
  | nil => simp
  | cons z zs ih =>
    have hz : z ∈ nonFinalLetters μ := hw z List.mem_cons_self
    have hzs := ih fun u hu ↦ hw u (List.mem_cons_of_mem z hu)
    rw [WordMorphism.expand_cons, List.length_append, List.length_cons,
      ← WordMorphism.iterWord_eq_mapLetter_pow, hconst ℓ z hz c hc, hzs, Nat.succ_mul,
      Nat.add_comm _ (μ.iterWord c ℓ).length]

private lemma length_mapLetter_spineLetter_eq {μ : WordMorphism A} (hμ : IsNonerasing μ)
    (hconst : ∀ ℓ : ℕ, ∀ c ∈ nonFinalLetters μ, ∀ d ∈ nonFinalLetters μ,
      (μ.iterWord c ℓ).length = (μ.iterWord d ℓ).length)
    {c d : A} (hc : c ∈ nonFinalLetters μ) (hd : d ∈ nonFinalLetters μ) (m : ℕ) :
    (μ.mapLetter (spineLetter μ hμ c m)).length =
      (μ.mapLetter (spineLetter μ hμ d m)).length := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hsum :
        (∑ i ∈ Finset.range m, ((μ.pow (m - i)).expand (spinePrefix μ hμ c i)).length) =
          ∑ i ∈ Finset.range m, ((μ.pow (m - i)).expand (spinePrefix μ hμ d i)).length := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hlen_i := ih i hi
      have hpc : 0 < (μ.mapLetter (spineLetter μ hμ c i)).length := hμ.length_mapLetter_pos _
      have hpd : 0 < (μ.mapLetter (spineLetter μ hμ d i)).length := hμ.length_mapLetter_pos _
      have hsp : (spinePrefix μ hμ c i).length = (spinePrefix μ hμ d i).length := by
        simp only [spinePrefix, List.length_dropLast]
        omega
      rw [length_expand_eq_mul_of_const hconst hc (m - i)
          (fun _ hz ↦ mem_nonFinalLetters_of_mem_spinePrefix μ hμ c i hz),
        length_expand_eq_mul_of_const hconst hc (m - i)
          (fun _ hz ↦ mem_nonFinalLetters_of_mem_spinePrefix μ hμ d i hz),
        hsp]
    have hiter : (μ.iterWord c (m + 1)).length = (μ.iterWord d (m + 1)).length :=
      hconst (m + 1) c hc d hd
    rw [length_iterWord_succ_eq_spine μ hμ c m, length_iterWord_succ_eq_spine μ hμ d m, hsum]
      at hiter
    omega

private lemma treeSameShapeLe_of_le {k m : ℕ} (hmk : m ≤ k) {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} (h : TreeSameShapeLe k μ a ν b) :
    TreeSameShapeLe m μ a ν b :=
  fun w hw ↦ h w (hw.trans hmk)

private lemma treeSameShapeLe_trans {k : ℕ} {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} {τ : WordMorphism C} {c : C}
    (h₁ : TreeSameShapeLe k μ a ν b) (h₂ : TreeSameShapeLe k ν b τ c) :
    TreeSameShapeLe k μ a τ c :=
  fun w hw ↦ (h₁ w hw).trans (h₂ w hw)

private lemma forestSameShapeLe_trans {k : ℕ} {μ : WordMorphism A} {u : List A}
    {ν : WordMorphism B} {v : List B} {τ : WordMorphism C} {w : List C}
    (h₁ : ForestSameShapeLe k μ u ν v) (h₂ : ForestSameShapeLe k ν v τ w) :
    ForestSameShapeLe k μ u τ w := by
  induction h₁ generalizing w with
  | nil => cases h₂; exact List.Forall₂.nil
  | cons hxy _ ih =>
    cases h₂ with
    | cons hyz hrest => exact List.Forall₂.cons (treeSameShapeLe_trans hxy hyz) (ih hrest)

private lemma forestSameShapeLe_of_forall_mem {k : ℕ} {μ : WordMorphism A} {u : List A}
    {ν : WordMorphism B} {v : List B} (hlen : u.length = v.length)
    (h : ∀ x ∈ u, ∀ y ∈ v, TreeSameShapeLe k μ x ν y) :
    ForestSameShapeLe k μ u ν v := by
  rw [forestSameShapeLe_def, List.forall₂_iff_get]
  exact ⟨hlen, fun i hi₁ hi₂ ↦ h _ (List.getElem_mem hi₁) _ (List.getElem_mem hi₂)⟩

/-- If `μ` is nonerasing and `ℓ ↦ |μ^ℓ(c)|` is constant on `nonFinalLetters μ`, then all letters
in `nonFinalLetters μ` have identically shaped unfolding trees. -/
theorem treeSameShape_of_const_length_on_nonFinalLetters {μ : WordMorphism A}
    (hμ : IsNonerasing μ)
    (hconst : ∀ ℓ : ℕ, ∀ c ∈ nonFinalLetters μ, ∀ d ∈ nonFinalLetters μ,
      (μ.iterWord c ℓ).length = (μ.iterWord d ℓ).length) :
    ∀ c ∈ nonFinalLetters μ, ∀ d ∈ nonFinalLetters μ, TreeSameShape μ c μ d := by
  suffices hle : ∀ k : ℕ, ∀ c ∈ nonFinalLetters μ, ∀ d ∈ nonFinalLetters μ,
      TreeSameShapeLe k μ c μ d from
    fun c hc d hd ↦ treeSameShape_iff_forall_le.2 fun k ↦ hle k c hc d hd
  intro k
  induction k with
  | zero => intro c _ d _; exact treeSameShapeLe_zero μ c μ d
  | succ k ih =>
    intro c hc d hd
    have hspine : ∀ r : ℕ, r ≤ k + 1 →
        TreeSameShapeLe r μ (spineLetter μ hμ c (k + 1 - r))
          μ (spineLetter μ hμ d (k + 1 - r)) := by
      intro r hr
      induction r with
      | zero => exact treeSameShapeLe_zero μ _ μ _
      | succ r ih_r =>
        let m := k + 1 - (r + 1)
        have hm1 : m + 1 = k + 1 - r := by omega
        have hsucc := ih_r (by omega)
        rw [← hm1] at hsucc
        rw [treeSameShapeLe_succ_iff_forestSameShapeLe]
        change ForestSameShapeLe r μ (μ.mapLetter (spineLetter μ hμ c m))
          μ (μ.mapLetter (spineLetter μ hμ d m))
        rw [mapLetter_spineLetter μ hμ c m, mapLetter_spineLetter μ hμ d m]
        refine ForestSameShapeLe.append ?_ (List.Forall₂.cons hsucc List.Forall₂.nil)
        have hlen_m := length_mapLetter_spineLetter_eq hμ hconst hc hd m
        have hsp_len : (spinePrefix μ hμ c m).length = (spinePrefix μ hμ d m).length := by
          have hpc := hμ.length_mapLetter_pos (spineLetter μ hμ c m)
          have hpd := hμ.length_mapLetter_pos (spineLetter μ hμ d m)
          simp only [spinePrefix, List.length_dropLast]
          omega
        refine forestSameShapeLe_of_forall_mem hsp_len fun x hx y hy ↦ ?_
        exact treeSameShapeLe_of_le (by omega)
          (ih x (mem_nonFinalLetters_of_mem_spinePrefix μ hμ c m hx)
            y (mem_nonFinalLetters_of_mem_spinePrefix μ hμ d m hy))
    have hfin := hspine (k + 1) le_rfl
    simpa only [Nat.sub_self, spineLetter] using hfin

/-- Reflexivity of `TreeSameShape`. -/
theorem TreeSameShape.refl (μ : WordMorphism A) (a : A) : TreeSameShape μ a μ a :=
  fun _ ↦ Iff.rfl

/-- Symmetry of `TreeSameShape`. -/
theorem TreeSameShape.symm {μ : WordMorphism A} {a : A} {ν : WordMorphism B} {b : B}
    (h : TreeSameShape μ a ν b) : TreeSameShape ν b μ a :=
  fun w ↦ (h w).symm

/-- Transitivity of `TreeSameShape`. -/
theorem TreeSameShape.trans {μ : WordMorphism A} {a : A} {ν : WordMorphism B} {b : B}
    {τ : WordMorphism C} {c : C}
    (h₁ : TreeSameShape μ a ν b) (h₂ : TreeSameShape ν b τ c) : TreeSameShape μ a τ c :=
  fun w ↦ (h₁ w).trans (h₂ w)

/-- Simplification to a single non-final letter: if `μ` is a substitution such that
`c ↦ |μ^ℓ(c)|` is constant on `nonFinalLetters μ` for every `ℓ`, then there exist a subset
`B ⊆ A`, a substitution `ν` on `B`, and seeds `b', a' ∈ B` such that `ν` has exactly one
non-final letter and `𝒯_{μ,b|a}` and `𝒯_{ν,b'|a'}` have the same shape. -/
theorem exists_single_nonFinalLetter_twoSidedTreeSameShape {μ : WordMorphism A}
    (hμ : IsSubstitution μ)
    (hconst : ∀ ℓ : ℕ, ∀ c ∈ nonFinalLetters μ, ∀ d ∈ nonFinalLetters μ,
      (μ.iterWord c ℓ).length = (μ.iterWord d ℓ).length)
    (b a : A) :
    ∃ (B : Set A) (ν : WordMorphism {x : A // x ∈ B}) (b' a' : {x : A // x ∈ B}),
      IsSubstitution ν ∧ (nonFinalLetters ν).ncard = 1 ∧
        (∃! e, e ∈ nonFinalLetters ν) ∧ TwoSidedTreeSameShape μ b a ν b' a' := by
  classical
  obtain ⟨c₀, hc₀⟩ := hμ.nonFinalLetters_nonempty
  let B : Set A := (Set.univ \ nonFinalLetters μ) ∪ {c₀}
  let c₀B : {x : A // x ∈ B} := ⟨c₀, Or.inr rfl⟩
  let π : A → {x : A // x ∈ B} := fun x ↦
    if hx : x ∈ nonFinalLetters μ then c₀B else ⟨x, Or.inl ⟨Set.mem_univ x, hx⟩⟩
  let ν : WordMorphism {x : A // x ∈ B} := ⟨fun y ↦ (μ.mapLetter y.1).map π⟩
  have hshape_π : ∀ x : A, TreeSameShape μ x μ (π x).1 := fun x ↦ by
    dsimp only [π]
    split_ifs with hx
    · exact treeSameShape_of_const_length_on_nonFinalLetters hμ.isNonerasing hconst x hx c₀ hc₀
    · exact TreeSameShape.refl μ x
  have hle_π : ∀ (k : ℕ) (x : A), TreeSameShapeLe k μ x ν (π x) := by
    intro k
    induction k with
    | zero => intro x; exact treeSameShapeLe_zero μ x ν (π x)
    | succ k ih =>
      intro x
      rw [treeSameShapeLe_succ_iff_forestSameShapeLe]
      have h1 : ForestSameShapeLe k μ (μ.mapLetter x) μ (μ.mapLetter (π x).1) :=
        (treeSameShapeLe_succ_iff_forestSameShapeLe k μ x μ (π x).1).1
          (treeSameShape_iff_forall_le.1 (hshape_π x) (k + 1))
      have h2 : ∀ w : List A, ForestSameShapeLe k μ w ν (w.map π) := fun w ↦ by
        induction w with
        | nil => exact List.Forall₂.nil
        | cons z zs ihw => exact List.Forall₂.cons (ih z) ihw
      exact forestSameShapeLe_trans h1 (h2 (μ.mapLetter (π x).1))
  have htree : ∀ x : A, TreeSameShape μ x ν (π x) := fun x ↦
    treeSameShape_iff_forall_le.2 fun k ↦ hle_π k x
  have hfin : Finite {x : A // x ∈ B} := @Subtype.finite A hμ.finite (fun x ↦ x ∈ B)
  have hne : IsNonerasing ν := isNonerasing_iff.2 fun y ↦ by
    intro heq
    have h0 := congrArg List.length heq
    simp only [ν, List.length_map, List.length_nil] at h0
    exact absurd (List.eq_nil_of_length_eq_zero h0) (isNonerasing_iff.1 hμ.isNonerasing y.1)
  obtain ⟨g, hg⟩ := hμ.exists_isGrowingLetter
  have hg' : IsGrowingLetter ν (π g) := by
    rw [isGrowingLetter_iff_tendsto] at hg ⊢
    have heq : (fun n ↦ (ν.iterWord (π g) n).length) = (fun n ↦ (μ.iterWord g n).length) :=
      funext fun n ↦ ((htree g).length_iterWord_eq n).symm
    rwa [heq]
  have hsub : IsSubstitution ν := ⟨hfin, hne, π g, hg'⟩
  have hsub_single : ∀ e ∈ nonFinalLetters ν, e = c₀B := by
    intro e he
    rw [mem_nonFinalLetters_iff_mem_dropLast] at he
    obtain ⟨y, hy⟩ := he
    dsimp only [ν] at hy
    rw [dropLast_map_eq, List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hz_nf : z ∈ nonFinalLetters μ := mem_nonFinalLetters_iff_mem_dropLast.2 ⟨y.1, hz⟩
    dsimp only [π]
    split_ifs
    rfl
  obtain ⟨e₀, he₀⟩ := hsub.nonFinalLetters_nonempty
  have hc₀_mem : c₀B ∈ nonFinalLetters ν := (hsub_single e₀ he₀) ▸ he₀
  have hnf_eq : nonFinalLetters ν = {c₀B} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hc₀_mem, hsub_single⟩
  refine ⟨B, ν, π b, π a, hsub, ?_, ⟨c₀B, hc₀_mem, hsub_single⟩, ?_⟩
  · rw [hnf_eq, Set.ncard_singleton]
  · exact twoSidedTreeSameShape_iff.2 ⟨htree a, htree b⟩

/-! ### Thue–Morse Benchmark -/

/-- The Thue–Morse substitution `false ↦ [false, true]`, `true ↦ [true, false]` on `Bool`. -/
def thueMorseSubst : WordMorphism Bool :=
  ⟨fun | false => [false, true] | true => [true, false]⟩

/-- Map image of `false` under `thueMorseSubst`. -/
@[simp, grind =]
theorem thueMorseSubst_mapLetter_false : thueMorseSubst.mapLetter false = [false, true] := rfl

/-- Map image of `true` under `thueMorseSubst`. -/
@[simp, grind =]
theorem thueMorseSubst_mapLetter_true : thueMorseSubst.mapLetter true = [true, false] := rfl

/-- The single-letter binary doubling substitution `() ↦ [(), ()]` on `Unit`. -/
def binarySingleSubst : WordMorphism Unit := ⟨fun _ ↦ [(), ()]⟩

/-- Map image under `binarySingleSubst`. -/
@[simp, grind =]
theorem binarySingleSubst_mapLetter (u : Unit) : binarySingleSubst.mapLetter u = [(), ()] := rfl

/-- The Thue–Morse substitution is nonerasing. -/
theorem isNonerasing_thueMorseSubst : IsNonerasing thueMorseSubst := isNonerasing_iff.2 fun b ↦ by
  cases b <;> decide

/-- Every iterated word of `thueMorseSubst` at level `ℓ` has length `2 ^ ℓ`. -/
theorem length_iterWord_thueMorseSubst (c : Bool) (ℓ : ℕ) :
    (thueMorseSubst.iterWord c ℓ).length = 2 ^ ℓ := by
  have hexp : ∀ w : List Bool, (thueMorseSubst.expand w).length = 2 * w.length := fun w ↦ by
    induction w with
    | nil => simp
    | cons a t ih =>
      have ha : (thueMorseSubst.mapLetter a).length = 2 := by cases a <;> rfl
      simp only [WordMorphism.expand_cons, List.length_append, List.length_cons, ha, ih]
      omega
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [WordMorphism.iterWord_succ, hexp, ih, pow_succ']

/-- Every letter is growing for `thueMorseSubst`. -/
theorem isGrowingLetter_thueMorseSubst (c : Bool) : IsGrowingLetter thueMorseSubst c := by
  refine isNonerasing_thueMorseSubst.isGrowingLetter_iff.2 fun N ↦ ⟨N, ?_⟩
  rw [length_iterWord_thueMorseSubst]
  exact Nat.lt_two_pow_self

/-- `thueMorseSubst` is a substitution. -/
theorem isSubstitution_thueMorseSubst : IsSubstitution thueMorseSubst :=
  ⟨inferInstance, isNonerasing_thueMorseSubst, false, isGrowingLetter_thueMorseSubst false⟩

/-- Both letters of `Bool` are non-final for `thueMorseSubst`. -/
theorem nonFinalLetters_thueMorseSubst : nonFinalLetters thueMorseSubst = Set.univ := by
  ext c
  simp only [mem_nonFinalLetters_iff_mem_dropLast, Set.mem_univ, iff_true]
  cases c
  · exact ⟨false, by decide⟩
  · exact ⟨true, by decide⟩

/-- `binarySingleSubst` is a substitution. -/
theorem isSubstitution_binarySingleSubst : IsSubstitution binarySingleSubst := by
  have hne : IsNonerasing binarySingleSubst := isNonerasing_iff.2 fun u ↦ by cases u; decide
  have hlen : ∀ ℓ : ℕ, (binarySingleSubst.iterWord () ℓ).length = 2 ^ ℓ := fun ℓ ↦ by
    have hexp : ∀ w : List Unit, (binarySingleSubst.expand w).length = 2 * w.length := fun w ↦ by
      induction w with
      | nil => simp
      | cons a t ih =>
        have ha : (binarySingleSubst.mapLetter a).length = 2 := rfl
        simp only [WordMorphism.expand_cons, List.length_append, List.length_cons, ha, ih]
        omega
    induction ℓ with
    | zero => simp
    | succ ℓ ih => rw [WordMorphism.iterWord_succ, hexp, ih, pow_succ']
  refine ⟨inferInstance, hne, (), hne.isGrowingLetter_iff.2 fun N ↦ ⟨N, ?_⟩⟩
  rw [hlen]
  exact Nat.lt_two_pow_self

/-- The unique letter `()` is non-final for `binarySingleSubst`. -/
theorem nonFinalLetters_binarySingleSubst : nonFinalLetters binarySingleSubst = Set.univ := by
  ext u
  cases u
  simp only [Set.mem_univ, iff_true, mem_nonFinalLetters_iff]
  exact ⟨(), [], [()], List.cons_ne_nil _ _, rfl⟩

/-- `thueMorseSubst` at `false` has the same unfolding tree shape as `binarySingleSubst` at `()`. -/
theorem treeSameShape_thueMorseSubst_binarySingleSubst :
    TreeSameShape thueMorseSubst false binarySingleSubst () := by
  have hnode : ∀ (a : Bool) (w : List ℕ),
      treeNode binarySingleSubst () w = (treeNode thueMorseSubst a w).map (fun _ ↦ ()) := by
    intro a w
    induction w generalizing a with
    | nil => simp
    | cons d u ih =>
      simp only [treeNode_cons]
      have hmap : binarySingleSubst.mapLetter () =
          (thueMorseSubst.mapLetter a).map (fun _ ↦ ()) := by
        cases a <;> rfl
      rw [hmap, List.getElem?_map]
      rcases h : (thueMorseSubst.mapLetter a)[d]? with _ | c
      · simp
      · simp [ih c]
  intro w
  rw [hnode false w, Option.isSome_map]

end Simplification

/-! ### 3. Fabre-Like Substitutions -/

section FabreLike

/-- Successor map on `Fin n` for a Fabre-like substitution: `i ↦ i + 1` for `i + 1 < n` and
`n - 1 ↦ k`. -/
def fabreLikeNext (n : ℕ) (_hn : 1 ≤ n) (k : Fin n) (i : Fin n) : Fin n :=
  if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else k

/-- Value of `fabreLikeNext` when `i.1 + 1 < n`. -/
theorem fabreLikeNext_of_lt {n : ℕ} (hn : 1 ≤ n) (k i : Fin n) (hi : i.1 + 1 < n) :
    fabreLikeNext n hn k i = ⟨i.1 + 1, hi⟩ :=
  dite_eq_left hi

/-- Value of `fabreLikeNext` at the last letter `i.1 + 1 = n`. -/
theorem fabreLikeNext_last {n : ℕ} (hn : 1 ≤ n) (k i : Fin n) (hi : i.1 + 1 = n) :
    fabreLikeNext n hn k i = k :=
  dite_eq_right (by omega)

/-- Canonical Fabre-like substitution on `Fin n` with parameter `k : Fin n` and prefix
multiplicities `d : Fin n → ℕ`: `i ↦ 0^{d i} · fabreLikeNext n hn k i`. -/
def fabreLikeSubst (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) : WordMorphism (Fin n) :=
  ⟨fun i ↦ List.replicate (d i) ⟨0, hn⟩ ++ [fabreLikeNext n hn k i]⟩

/-- Map image of `i : Fin n` under `fabreLikeSubst n hn k d`. -/
@[simp, grind =]
theorem fabreLikeSubst_mapLetter (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) (i : Fin n) :
    (fabreLikeSubst n hn k d).mapLetter i =
      List.replicate (d i) ⟨0, hn⟩ ++ [fabreLikeNext n hn k i] := rfl

/-- Sequence of final letters along the spine of `fabreLikeSubst n hn k d` starting from `0`. -/
def fabreLikeChain (n : ℕ) (hn : 1 ≤ n) (k : Fin n) : ℕ → Fin n
  | 0 => ⟨0, hn⟩
  | m + 1 => fabreLikeNext n hn k (fabreLikeChain n hn k m)

/-- Base case `m = 0` for `fabreLikeChain`. -/
@[simp, grind =]
theorem fabreLikeChain_zero (n : ℕ) (hn : 1 ≤ n) (k : Fin n) :
    fabreLikeChain n hn k 0 = ⟨0, hn⟩ := rfl

/-- Step formula for `fabreLikeChain`. -/
@[simp, grind =]
theorem fabreLikeChain_succ (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (m : ℕ) :
    fabreLikeChain n hn k (m + 1) = fabreLikeNext n hn k (fabreLikeChain n hn k m) := rfl

/-- For `m < n`, `fabreLikeChain n hn k m = ⟨m, hm⟩`. -/
theorem fabreLikeChain_of_lt (n : ℕ) (hn : 1 ≤ n) (k : Fin n) {m : ℕ} (hm : m < n) :
    fabreLikeChain n hn k m = ⟨m, hm⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [fabreLikeChain_succ, ih (Nat.lt_of_succ_lt hm), fabreLikeNext_of_lt hn k _ hm]

/-- At `m = n`, the Fabre-like chain jumps back to `k`. -/
theorem fabreLikeChain_self (n : ℕ) (hn : 1 ≤ n) (k : Fin n) :
    fabreLikeChain n hn k n = k := by
  have hpred : fabreLikeChain n hn k n = fabreLikeChain n hn k ((n - 1) + 1) :=
    congrArg (fabreLikeChain n hn k) (Nat.sub_add_cancel hn).symm
  rw [hpred, fabreLikeChain_succ, fabreLikeChain_of_lt n hn k (by omega),
    fabreLikeNext_last hn k _ (Nat.sub_add_cancel hn)]

/-- From `k.1` onward, `fabreLikeChain` is periodic with period `n - k.1`. -/
theorem fabreLikeChain_add_sub (n : ℕ) (hn : 1 ≤ n) (k : Fin n) {m : ℕ} (hm : k.1 ≤ m) :
    fabreLikeChain n hn k (m + (n - k.1)) = fabreLikeChain n hn k m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction r with
  | zero =>
    rw [Nat.add_zero, Nat.add_sub_cancel' k.isLt.le, fabreLikeChain_self,
      fabreLikeChain_of_lt n hn k k.isLt]
  | succ r ih =>
    have hL : k.1 + (r + 1) + (n - k.1) = (k.1 + r + (n - k.1)) + 1 := by omega
    have hR : k.1 + (r + 1) = (k.1 + r) + 1 := by omega
    rw [hL, hR, fabreLikeChain_succ, fabreLikeChain_succ, ih]

/-- Prefix-multiplicity sequence `m ↦ d (fabreLikeChain n hn k m)` corresponding to
`d_0 ⋯ d_{k-1} (d_k ⋯ d_{n-1})^ω` in `0`-based indexing. -/
def fabreLikeDigits (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) (m : ℕ) : ℕ :=
  d (fabreLikeChain n hn k m)

/-- Definitional expansion of `fabreLikeDigits`. -/
theorem fabreLikeDigits_def (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) (m : ℕ) :
    fabreLikeDigits n hn k d m = d (fabreLikeChain n hn k m) := rfl

/-- For `m < n`, `fabreLikeDigits` evaluates directly to `d ⟨m, hm⟩`. -/
theorem fabreLikeDigits_of_lt (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) {m : ℕ}
    (hm : m < n) : fabreLikeDigits n hn k d m = d ⟨m, hm⟩ := by
  rw [fabreLikeDigits_def, fabreLikeChain_of_lt n hn k hm]

/-- From `k.1` onward, `fabreLikeDigits` is periodic with period `n - k.1`. -/
theorem fabreLikeDigits_add_sub (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) {m : ℕ}
    (hm : k.1 ≤ m) :
    fabreLikeDigits n hn k d (m + (n - k.1)) = fabreLikeDigits n hn k d m := by
  rw [fabreLikeDigits_def, fabreLikeDigits_def, fabreLikeChain_add_sub n hn k hm]

/-- A morphism `μ : WordMorphism A` with seed `a : A` is Fabre-like if it is equivalent by
alphabet reindexing to `fabreLikeSubst n hn k d` with `0 < d ⟨0, hn⟩` and seed `⟨0, hn⟩`. -/
def IsFabreLike {A : Type*} (μ : WordMorphism A) (a : A) : Prop :=
  ∃ (n : ℕ) (hn : 1 ≤ n) (e : Fin n ≃ A) (k : Fin n) (d : Fin n → ℕ),
    0 < d ⟨0, hn⟩ ∧ e ⟨0, hn⟩ = a ∧ μ = (fabreLikeSubst n hn k d).reindex e

/-- Definitional expansion of `IsFabreLike`. -/
theorem isFabreLike_def {A : Type*} (μ : WordMorphism A) (a : A) : IsFabreLike μ a =
    (∃ (n : ℕ) (hn : 1 ≤ n) (e : Fin n ≃ A) (k : Fin n) (d : Fin n → ℕ),
      0 < d ⟨0, hn⟩ ∧ e ⟨0, hn⟩ = a ∧ μ = (fabreLikeSubst n hn k d).reindex e) := rfl

/-- Characterization of `IsFabreLike`. -/
@[simp, grind =]
theorem isFabreLike_iff {A : Type*} {μ : WordMorphism A} {a : A} : IsFabreLike μ a ↔
    ∃ (n : ℕ) (hn : 1 ≤ n) (e : Fin n ≃ A) (k : Fin n) (d : Fin n → ℕ),
      0 < d ⟨0, hn⟩ ∧ e ⟨0, hn⟩ = a ∧ μ = (fabreLikeSubst n hn k d).reindex e := Iff.rfl

/-- Every canonical `fabreLikeSubst n hn k d` with `0 < d ⟨0, hn⟩` satisfies `IsFabreLike`. -/
theorem isFabreLike_fabreLikeSubst {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (hd₀ : 0 < d ⟨0, hn⟩) : IsFabreLike (fabreLikeSubst n hn k d) ⟨0, hn⟩ :=
  ⟨n, hn, Equiv.refl _, k, d, hd₀, rfl, by ext i; simp⟩

/-- Every `fabreLikeSubst n hn k d` is nonerasing. -/
theorem isNonerasing_fabreLikeSubst (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) :
    IsNonerasing (fabreLikeSubst n hn k d) :=
  isNonerasing_iff.2 fun i ↦ by simp [fabreLikeSubst_mapLetter]

/-- When `0 < d ⟨0, hn⟩`, the seed `⟨0, hn⟩` is a growing letter for `fabreLikeSubst`. -/
theorem isGrowingLetter_fabreLikeSubst_zero {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (hd₀ : 0 < d ⟨0, hn⟩) : IsGrowingLetter (fabreLikeSubst n hn k d) ⟨0, hn⟩ := by
  let μ := fabreLikeSubst n hn k d
  let a₀ : Fin n := ⟨0, hn⟩
  have hne := isNonerasing_fabreLikeSubst n hn k d
  obtain ⟨d₀, hd₀_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd₀)
  have hlen : ∀ m : ℕ, m + 1 ≤ (μ.iterWord a₀ m).length := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : μ.mapLetter a₀ =
          [a₀] ++ (List.replicate d₀ a₀ ++ [fabreLikeNext n hn k a₀]) := by
        simp [μ, a₀, hd₀_eq, List.replicate_succ]
      rw [iterWord_add, WordMorphism.iterWord_one, hsplit, WordMorphism.expand_append,
        WordMorphism.expand_singleton, ← WordMorphism.iterWord_eq_mapLetter_pow,
        List.length_append]
      have hpos : 0 < ((μ.pow m).expand
          (List.replicate d₀ a₀ ++ [fabreLikeNext n hn k a₀])).length :=
        (hne.pow m).length_expand_pos_of_ne_nil
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      omega
  refine hne.isGrowingLetter_iff.2 fun N ↦ ⟨N, ?_⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (hlen N)

/-- When `0 < d ⟨0, hn⟩`, `fabreLikeSubst n hn k d` is a substitution. -/
theorem isSubstitution_fabreLikeSubst {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (hd₀ : 0 < d ⟨0, hn⟩) : IsSubstitution (fabreLikeSubst n hn k d) :=
  ⟨inferInstance, isNonerasing_fabreLikeSubst n hn k d, ⟨0, hn⟩,
    isGrowingLetter_fabreLikeSubst_zero hn k d hd₀⟩

/-- When `0 < d ⟨0, hn⟩`, `fabreLikeSubst n hn k d` is prolongable on `⟨0, hn⟩`. -/
theorem isProlongable_fabreLikeSubst_zero {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (hd₀ : 0 < d ⟨0, hn⟩) : (fabreLikeSubst n hn k d).IsProlongable ⟨0, hn⟩ := by
  refine (isNonerasing_fabreLikeSubst n hn k d).isProlongable_iff.2 ⟨?_,
    isGrowingLetter_fabreLikeSubst_zero hn k d hd₀⟩
  obtain ⟨d₀, hd₀_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd₀)
  refine ⟨List.replicate d₀ ⟨0, hn⟩ ++ [fabreLikeNext n hn k ⟨0, hn⟩], ?_⟩
  simp [fabreLikeSubst_mapLetter, hd₀_eq, List.replicate_succ]

/-- Every `fabreLikeSubst n hn k d` has minimal alphabet starting from `⟨0, hn⟩`. -/
theorem isMinimalAlphabetNat_fabreLikeSubst_zero (n : ℕ) (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) : IsMinimalAlphabetNat (fabreLikeSubst n hn k d) ⟨0, hn⟩ := by
  have hchain : ∀ m : ℕ,
      fabreLikeChain n hn k m ∈ (fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [WordMorphism.iterWord_succ, WordMorphism.expand_def, List.mem_flatMap]
      refine ⟨fabreLikeChain n hn k m, ih, ?_⟩
      simp [fabreLikeSubst_mapLetter, fabreLikeChain_succ]
  intro i
  refine ⟨i.1, ?_⟩
  have h := hchain i.1
  rwa [fabreLikeChain_of_lt n hn k i.isLt] at h

/-- When `0 < d ⟨0, hn⟩`, `⟨0, hn⟩` is the unique non-final letter of `fabreLikeSubst n hn k d`. -/
theorem nonFinalLetters_fabreLikeSubst {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (hd₀ : 0 < d ⟨0, hn⟩) : nonFinalLetters (fabreLikeSubst n hn k d) = {⟨0, hn⟩} := by
  ext c
  rw [mem_nonFinalLetters_iff_mem_dropLast, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [fabreLikeSubst_mapLetter, List.dropLast_concat] at hi
    exact (List.mem_replicate.1 hi).2
  · rintro rfl
    refine ⟨⟨0, hn⟩, ?_⟩
    rw [fabreLikeSubst_mapLetter, List.dropLast_concat]
    exact List.mem_replicate.2 ⟨Nat.ne_of_gt hd₀, rfl⟩

/-- Every Fabre-like morphism is a substitution. -/
theorem IsFabreLike.isSubstitution {A : Type*} {μ : WordMorphism A} {a : A}
    (h : IsFabreLike μ a) : IsSubstitution μ := by
  obtain ⟨n, hn, e, k, d, hd₀, _, rfl⟩ := h
  exact (isSubstitution_fabreLikeSubst hn k d hd₀).reindex e

/-- Every Fabre-like morphism is prolongable on its seed `a`. -/
theorem IsFabreLike.isProlongable {A : Type*} {μ : WordMorphism A} {a : A}
    (h : IsFabreLike μ a) : μ.IsProlongable a := by
  obtain ⟨n, hn, e, k, d, hd₀, rfl, rfl⟩ := h
  exact (isProlongable_fabreLikeSubst_zero hn k d hd₀).reindex e

/-- For every Fabre-like morphism `(μ, a)`, the seed `a` is a growing letter. -/
theorem IsFabreLike.isGrowingLetter {A : Type*} {μ : WordMorphism A} {a : A}
    (h : IsFabreLike μ a) : IsGrowingLetter μ a :=
  (h.isSubstitution.isNonerasing.isProlongable_iff.1 h.isProlongable).2

/-- Every Fabre-like morphism has minimal alphabet starting from its seed `a`. -/
theorem IsFabreLike.isMinimalAlphabetNat {A : Type*} {μ : WordMorphism A} {a : A}
    (h : IsFabreLike μ a) : IsMinimalAlphabetNat μ a := by
  obtain ⟨n, hn, e, k, d, _, rfl, rfl⟩ := h
  exact (isMinimalAlphabetNat_fabreLikeSubst_zero n hn k d).reindex e

/-- For a Fabre-like morphism with seed `a`, the unique non-final letter is `a`. -/
theorem IsFabreLike.nonFinalLetters_eq_singleton {A : Type*} {μ : WordMorphism A} {a : A}
    (h : IsFabreLike μ a) : nonFinalLetters μ = {a} := by
  obtain ⟨n, hn, e, k, d, hd₀, rfl, rfl⟩ := h
  rw [nonFinalLetters_reindex, nonFinalLetters_fabreLikeSubst hn k d hd₀, Set.image_singleton]

private lemma flatten_replicate_singleton {X : Type*} (r : ℕ) (x : X) :
    (List.replicate r [x]).flatten = List.replicate r x := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, ih]

private lemma expand_flatten_replicate {X : Type*} (μ : WordMorphism X) (r : ℕ) (w : List X) :
    μ.expand (List.replicate r w).flatten = (List.replicate r (μ.expand w)).flatten := by
  induction r with
  | zero => simp
  | succ r ih => simp only [List.replicate_succ, List.flatten_cons, WordMorphism.expand_append, ih]

private lemma length_flatten_replicate {X : Type*} (r : ℕ) (w : List X) :
    (List.replicate r w).flatten.length = r * w.length := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul,
      Nat.add_comm w.length]

/-- Exact iterated-word expansion of `fabreLikeSubst n hn k d` from `⟨0, hn⟩` at step `m + 1`. -/
theorem iterWord_succ_fabreLikeSubst (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (m : ℕ) :
    (fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (m + 1) =
      (List.range (m + 1)).flatMap
        (fun j ↦ (List.replicate (fabreLikeDigits n hn k d j)
          ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (m - j))).flatten) ++
        [fabreLikeChain n hn k (m + 1)] := by
  let μ := fabreLikeSubst n hn k d
  let a₀ : Fin n := ⟨0, hn⟩
  let δ := fabreLikeDigits n hn k d
  let c := fabreLikeChain n hn k
  induction m with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_zero, List.range_one, List.flatMap_singleton,
      WordMorphism.iterWord_one, WordMorphism.iterWord_zero, fabreLikeSubst_mapLetter,
      fabreLikeDigits_def, fabreLikeChain_zero, fabreLikeChain_succ]
    rw [flatten_replicate_singleton]
  | succ m ih =>
    rw [WordMorphism.iterWord_succ, ih, WordMorphism.expand_append, expand_flatMap]
    have hmap : (List.range (m + 1)).flatMap
        (fun j ↦ μ.expand ((List.replicate (δ j) (μ.iterWord a₀ (m - j))).flatten)) =
        (List.range (m + 1)).flatMap
          (fun j ↦ (List.replicate (δ j) (μ.iterWord a₀ (m + 1 - j))).flatten) := by
      refine flatMap_congr_mem fun j hj ↦ ?_
      rw [List.mem_range] at hj
      rw [expand_flatten_replicate, ← WordMorphism.iterWord_succ,
        show m - j + 1 = m + 1 - j by omega]
    have htail : μ.expand [c (m + 1)] =
        (List.replicate (δ (m + 1)) (μ.iterWord a₀ ((m + 1) - (m + 1)))).flatten ++
          [c (m + 2)] := by
      rw [WordMorphism.expand_singleton, Nat.sub_self, WordMorphism.iterWord_zero,
        flatten_replicate_singleton]
      rfl
    rw [hmap, htail]
    conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [List.append_assoc]

/-- Bertrand-type length recurrence for `fabreLikeSubst n hn k d`. -/
theorem length_iterWord_fabreLikeSubst_succ (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (i : ℕ) :
    ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (i + 1)).length =
      (∑ j : Fin (i + 1), fabreLikeDigits n hn k d j.1 *
        ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (i - j.1)).length) + 1 := by
  rw [iterWord_succ_fabreLikeSubst, List.length_append, List.length_singleton,
    length_flatMap_range]
  have hsum : (∑ j ∈ Finset.range (i + 1),
      (List.replicate (fabreLikeDigits n hn k d j)
        ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (i - j))).flatten.length) =
      ∑ j ∈ Finset.range (i + 1), fabreLikeDigits n hn k d j *
        ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (i - j)).length :=
    Finset.sum_congr rfl fun j _ ↦ length_flatten_replicate _ _
  rw [hsum, ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    fabreLikeDigits n hn k d j * ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (i - j)).length)]

/-- Two canonical Fabre-like substitutions have equal iterated-word length sequences iff their
prefix-multiplicity digit sequences are equal. -/
theorem fabreLikeDigits_eq_iff_length_iterWord_eq {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (k : Fin n) (k' : Fin n') (d : Fin n → ℕ) (d' : Fin n' → ℕ) :
    fabreLikeDigits n hn k d = fabreLikeDigits n' hn' k' d' ↔
      ∀ i : ℕ, ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ i).length =
        ((fabreLikeSubst n' hn' k' d').iterWord ⟨0, hn'⟩ i).length := by
  constructor
  · intro hdig i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero => simp
      | succ i =>
        rw [length_iterWord_fabreLikeSubst_succ, length_iterWord_fabreLikeSubst_succ]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hih := ih (i - j.1) (by omega)
        rw [hdig, hih]
  · intro hlen
    funext i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hsucc := hlen (i + 1)
      rw [length_iterWord_fabreLikeSubst_succ, length_iterWord_fabreLikeSubst_succ,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsucc
      have hpref :
          ∑ j : Fin i, fabreLikeDigits n hn k d j.castSucc.1 *
            ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (i - j.castSucc.1)).length =
          ∑ j : Fin i, fabreLikeDigits n' hn' k' d' j.castSucc.1 *
            ((fabreLikeSubst n' hn' k' d').iterWord ⟨0, hn'⟩ (i - j.castSucc.1)).length := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_castSucc]
        rw [ih j.1 j.isLt, hlen (i - j.1)]
      rw [hpref] at hsucc
      simp only [Fin.val_last, Nat.sub_self, WordMorphism.iterWord_zero, List.length_singleton,
        Nat.mul_one] at hsucc
      omega

/-- Two canonical Fabre-like substitutions have identically shaped unfolding trees iff their
prefix-multiplicity digit sequences are equal. -/
theorem treeSameShape_fabreLikeSubst_iff_digits_eq {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (k : Fin n) (k' : Fin n') (d : Fin n → ℕ) (d' : Fin n' → ℕ) :
    TreeSameShape (fabreLikeSubst n hn k d) ⟨0, hn⟩ (fabreLikeSubst n' hn' k' d') ⟨0, hn'⟩ ↔
      fabreLikeDigits n hn k d = fabreLikeDigits n' hn' k' d' := by
  constructor
  · intro hshape
    exact (fabreLikeDigits_eq_iff_length_iterWord_eq hn hn' k k' d d').2
      fun i ↦ hshape.length_iterWord_eq i
  · intro hdig
    let μ := fabreLikeSubst n hn k d
    let μ' := fabreLikeSubst n' hn' k' d'
    have hchain : ∀ (w : List ℕ) (m : ℕ),
        (treeNode μ (fabreLikeChain n hn k m) w).isSome ↔
          (treeNode μ' (fabreLikeChain n' hn' k' m) w).isSome := by
      intro w
      induction w with
      | nil => intro _; simp
      | cons e u ih =>
        intro m
        have hm : fabreLikeDigits n hn k d m = fabreLikeDigits n' hn' k' d' m :=
          congrFun hdig m
        rw [fabreLikeDigits_def, fabreLikeDigits_def] at hm
        simp only [treeNode_cons, μ, μ', fabreLikeSubst_mapLetter]
        let L₁ : List (Fin n) := List.replicate (d (fabreLikeChain n hn k m)) (⟨0, hn⟩ : Fin n) ++
          [fabreLikeNext n hn k (fabreLikeChain n hn k m)]
        let L₂ : List (Fin n') :=
          List.replicate (d' (fabreLikeChain n' hn' k' m)) (⟨0, hn'⟩ : Fin n') ++
            [fabreLikeNext n' hn' k' (fabreLikeChain n' hn' k' m)]
        change ((L₁[e]?.bind fun b ↦ treeNode μ b u).isSome ↔
          (L₂[e]?.bind fun b ↦ treeNode μ' b u).isSome)
        rcases lt_trichotomy e (d (fabreLikeChain n hn k m)) with hlt | rfl | hgt
        · have hlt' : e < d' (fabreLikeChain n' hn' k' m) := hm ▸ hlt
          have hget₁ : L₁[e]? = some ⟨0, hn⟩ := by
            dsimp only [L₁]
            rw [List.getElem?_append_left (by simp [hlt]),
              List.getElem?_eq_getElem (by simp [hlt]), List.getElem_replicate]
          have hget₂ : L₂[e]? = some ⟨0, hn'⟩ := by
            dsimp only [L₂]
            rw [List.getElem?_append_left (by simp [hlt']),
              List.getElem?_eq_getElem (by simp [hlt']), List.getElem_replicate]
          rw [hget₁, hget₂, Option.bind_some, Option.bind_some]
          exact ih 0
        · have hget₁ : L₁[d (fabreLikeChain n hn k m)]? =
              some (fabreLikeChain n hn k (m + 1)) := by
            dsimp only [L₁]
            rw [List.getElem?_append_right (by rw [List.length_replicate]),
              List.length_replicate, Nat.sub_self, List.getElem?_singleton]
            rfl
          have hget₂ : L₂[d (fabreLikeChain n hn k m)]? =
              some (fabreLikeChain n' hn' k' (m + 1)) := by
            dsimp only [L₂]
            rw [hm, List.getElem?_append_right (by rw [List.length_replicate]),
              List.length_replicate, Nat.sub_self, List.getElem?_singleton]
            rfl
          rw [hget₁, hget₂, Option.bind_some, Option.bind_some]
          exact ih (m + 1)
        · have hgt' : d' (fabreLikeChain n' hn' k' m) < e := hm ▸ hgt
          have hlen₁ : L₁.length ≤ e := by dsimp only [L₁]; simp; omega
          have hlen₂ : L₂.length ≤ e := by dsimp only [L₂]; simp; omega
          rw [List.getElem?_eq_none hlen₁, List.getElem?_eq_none hlen₂]
          simp
    intro w
    exact hchain w 0

/-- Two canonical Fabre-like substitutions have identically shaped unfolding trees iff their
iterated words from `0` have the same lengths at every level. -/
theorem treeSameShape_fabreLikeSubst_iff_length_iterWord_eq {n n' : ℕ} (hn : 1 ≤ n)
    (hn' : 1 ≤ n') (k : Fin n) (k' : Fin n') (d : Fin n → ℕ) (d' : Fin n' → ℕ) :
    TreeSameShape (fabreLikeSubst n hn k d) ⟨0, hn⟩ (fabreLikeSubst n' hn' k' d') ⟨0, hn'⟩ ↔
      ∀ i : ℕ, ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ i).length =
        ((fabreLikeSubst n' hn' k' d').iterWord ⟨0, hn'⟩ i).length :=
  (treeSameShape_fabreLikeSubst_iff_digits_eq hn hn' k k' d d').trans
    (fabreLikeDigits_eq_iff_length_iterWord_eq hn hn' k k' d d')

/-- Reindexing a morphism preserves the shape of its unfolding tree. -/
theorem treeSameShape_reindex {A B : Type*} (e : A ≃ B) (μ : WordMorphism A) (a : A) :
    TreeSameShape (μ.reindex e) (e a) μ a := by
  have hnode : ∀ (w : List ℕ) (x : A),
      treeNode (μ.reindex e) (e x) w = (treeNode μ x w).map e := by
    intro w
    induction w with
    | nil => intro x; simp
    | cons d u ih =>
      intro x
      simp only [treeNode_cons, WordMorphism.reindex_mapLetter, List.getElem?_map]
      rcases h : (μ.mapLetter x)[d]? with _ | y
      · simp [h]
      · simp [h, ih y]
  intro w
  rw [hnode w a, Option.isSome_map]

/-- Two general Fabre-like substitutions have identically shaped unfolding trees iff their
iterated words from their seeds have the same lengths at every level. -/
theorem IsFabreLike.treeSameShape_iff_length_iterWord_eq {A B : Type*}
    {μ : WordMorphism A} {a : A} {ν : WordMorphism B} {b : B}
    (hμ : IsFabreLike μ a) (hν : IsFabreLike ν b) :
    TreeSameShape μ a ν b ↔ ∀ i : ℕ, (μ.iterWord a i).length = (ν.iterWord b i).length := by
  obtain ⟨n, hn, e, k, d, _, rfl, rfl⟩ := hμ
  obtain ⟨n', hn', e', k', d', _, rfl, rfl⟩ := hν
  have h1 : TreeSameShape ((fabreLikeSubst n hn k d).reindex e) (e ⟨0, hn⟩)
      (fabreLikeSubst n hn k d) ⟨0, hn⟩ := treeSameShape_reindex e _ ⟨0, hn⟩
  have h2 : TreeSameShape ((fabreLikeSubst n' hn' k' d').reindex e') (e' ⟨0, hn'⟩)
      (fabreLikeSubst n' hn' k' d') ⟨0, hn'⟩ := treeSameShape_reindex e' _ ⟨0, hn'⟩
  have hshape_iff : TreeSameShape ((fabreLikeSubst n hn k d).reindex e) (e ⟨0, hn⟩)
      ((fabreLikeSubst n' hn' k' d').reindex e') (e' ⟨0, hn'⟩) ↔
      TreeSameShape (fabreLikeSubst n hn k d) ⟨0, hn⟩
        (fabreLikeSubst n' hn' k' d') ⟨0, hn'⟩ :=
    ⟨fun h ↦ (h1.symm.trans h).trans h2, fun h ↦ (h1.trans h).trans h2.symm⟩
  rw [hshape_iff, treeSameShape_fabreLikeSubst_iff_length_iterWord_eq]
  simp only [WordMorphism.iterWord_reindex, List.length_map]

/-- Benchmark check: the Tribonacci substitution from `Preliminaries` is Fabre-like with
`n = 3`, `k = 0`, and `d = [1, 1, 0]`. -/
theorem isFabreLike_tribonacciSubst : IsFabreLike tribonacciSubst 0 := by
  refine ⟨3, by decide, Equiv.refl _, 0, fun | 0 => 1 | 1 => 1 | 2 => 0, by decide, rfl, ?_⟩
  apply WordMorphism.ext
  funext i
  fin_cases i <;> decide

end FabreLike

/-! ### 4. Conjugate Substitutions and Unrestricted-Morphism Counterexample -/

section Conjugacy

/-- Letter-to-letter coding intertwining `μ → ν` sending `a ↦ b`: there is `h : A → B` with
`h a = b` and `(μ.mapLetter c).map h = ν.mapLetter (h c)` for all `c : A`. -/
def IntertwinesByCoding {A B : Type*} (μ : WordMorphism A) (a : A)
    (ν : WordMorphism B) (b : B) : Prop :=
  ∃ h : A → B, h a = b ∧ ∀ c : A, (μ.mapLetter c).map h = ν.mapLetter (h c)

/-- Definitional expansion of `IntertwinesByCoding`. -/
theorem intertwinesByCoding_def {A B : Type*} (μ : WordMorphism A) (a : A)
    (ν : WordMorphism B) (b : B) : IntertwinesByCoding μ a ν b =
    (∃ h : A → B, h a = b ∧ ∀ c : A, (μ.mapLetter c).map h = ν.mapLetter (h c)) := rfl

/-- Characterization of `IntertwinesByCoding`. -/
@[simp, grind =]
theorem intertwinesByCoding_iff {A B : Type*} {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} : IntertwinesByCoding μ a ν b ↔
    ∃ h : A → B, h a = b ∧ ∀ c : A, (μ.mapLetter c).map h = ν.mapLetter (h c) := Iff.rfl

/-- Applying the intertwining coding `h` to every node label of `𝒯_{μ,a}` yields `𝒯_{ν,b}`. -/
theorem IntertwinesByCoding.treeNode_eq {A B : Type*} {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} (h : A → B) (ha : h a = b)
    (hmap : ∀ c : A, (μ.mapLetter c).map h = ν.mapLetter (h c)) (w : List ℕ) :
    treeNode ν b w = (treeNode μ a w).map h := by
  induction w generalizing a b with
  | nil => simp [ha]
  | cons d u ih =>
    simp only [treeNode_cons]
    rw [← ha, ← hmap a, List.getElem?_map]
    cases hc : (μ.mapLetter a)[d]? with
    | none => simp
    | some c => simp [ih rfl]

/-- A letter-to-letter coding intertwining preserves unfolding tree shape. -/
theorem IntertwinesByCoding.treeSameShape {A B : Type*} {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} (h : IntertwinesByCoding μ a ν b) :
    TreeSameShape μ a ν b := by
  obtain ⟨f, ha, hmap⟩ := h
  intro w
  rw [IntertwinesByCoding.treeNode_eq f ha hmap w, Option.isSome_map]

/-- Two substitutions `(μ, a)` and `(ν, b)` are conjugate (by letter-to-letter codings) if
there exists a substitution `(τ, c₀)` with coding intertwinings `τ → μ` and `τ → ν`. -/
def AreConjugateSubst {A B : Type*} (μ : WordMorphism A) (a : A)
    (ν : WordMorphism B) (b : B) : Prop :=
  ∃ (C : Type) (τ : WordMorphism C) (c₀ : C),
    IsSubstitution τ ∧ IntertwinesByCoding τ c₀ μ a ∧ IntertwinesByCoding τ c₀ ν b

/-- Definitional expansion of `AreConjugateSubst`. -/
theorem areConjugateSubst_def {A B : Type*} (μ : WordMorphism A) (a : A)
    (ν : WordMorphism B) (b : B) : AreConjugateSubst μ a ν b =
    (∃ (C : Type) (τ : WordMorphism C) (c₀ : C),
      IsSubstitution τ ∧ IntertwinesByCoding τ c₀ μ a ∧ IntertwinesByCoding τ c₀ ν b) := rfl

/-- Characterization of `AreConjugateSubst`. -/
@[simp, grind =]
theorem areConjugateSubst_iff {A B : Type*} {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} : AreConjugateSubst μ a ν b ↔
    ∃ (C : Type) (τ : WordMorphism C) (c₀ : C),
      IsSubstitution τ ∧ IntertwinesByCoding τ c₀ μ a ∧ IntertwinesByCoding τ c₀ ν b := Iff.rfl

private lemma length_eq_of_isSome_iff {X Y : Type*} (l₁ : List X) (l₂ : List Y)
    (h : ∀ d : ℕ, (l₁[d]?).isSome ↔ (l₂[d]?).isSome) : l₁.length = l₂.length := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd := h l₁.length
    rw [List.getElem?_eq_none le_rfl, List.getElem?_eq_getElem hlt] at hd
    simp at hd
  · have hd := h l₂.length
    rw [List.getElem?_eq_getElem hgt, List.getElem?_eq_none le_rfl] at hd
    simp at hd

private lemma treeNode_append_singleton {X : Type*} (μ : WordMorphism X) (a : X)
    (w : List ℕ) (d : ℕ) :
    treeNode μ a (w ++ [d]) = (treeNode μ a w).bind fun z ↦ (μ.mapLetter z)[d]? := by
  rw [treeNode_append]
  congr 1
  funext z
  simp

/-- Two substitutions `(μ, a)` and `(ν, b)` with growing seed `a` are conjugate by codings iff
their unfolding trees `𝒯_{μ,a}` and `𝒯_{ν,b}` have the same shape. -/
theorem areConjugateSubst_iff_treeSameShape {A B : Type*} {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} (hμ : IsSubstitution μ) (hν : IsSubstitution ν)
    (ha : IsGrowingLetter μ a) :
    AreConjugateSubst μ a ν b ↔ TreeSameShape μ a ν b := by
  constructor
  · rintro ⟨C, τ, c₀, _, hτμ, hτν⟩
    exact hτμ.treeSameShape.symm.trans hτν.treeSameShape
  · intro hshape
    classical
    let P : A × B → Prop := fun p ↦
      ∃ w : List ℕ, treeNode μ a w = some p.1 ∧ treeNode ν b w = some p.2
    let S := {p : A × B // P p}
    have hA : Finite A := hμ.finite
    have hB : Finite B := hν.finite
    have hfinS : Finite S := inferInstance
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin S
    have hlen : ∀ p : S, (μ.mapLetter p.1.1).length = (ν.mapLetter p.1.2).length := by
      rintro ⟨⟨x, y⟩, ⟨w, hw₁, hw₂⟩⟩
      refine length_eq_of_isSome_iff _ _ fun d ↦ ?_
      have hd := hshape (w ++ [d])
      rwa [treeNode_append_singleton, treeNode_append_singleton, hw₁, hw₂,
        Option.bind_some, Option.bind_some] at hd
    let τ₀ : WordMorphism S := ⟨fun p ↦ List.ofFn fun i : Fin (μ.mapLetter p.1.1).length ↦
      ⟨((μ.mapLetter p.1.1)[i.1], (ν.mapLetter p.1.2)[i.1]'(hlen p ▸ i.2)), by
        obtain ⟨w, hw₁, hw₂⟩ := p.2
        refine ⟨w ++ [i.1], ?_, ?_⟩
        · rw [treeNode_append_singleton, hw₁, Option.bind_some, List.getElem?_eq_getElem i.2]
        · rw [treeNode_append_singleton, hw₂, Option.bind_some,
            List.getElem?_eq_getElem (hlen p ▸ i.2)]⟩⟩
    let c₀S : S := ⟨(a, b), ⟨[], rfl, rfl⟩⟩
    let τ : WordMorphism (Fin m) := τ₀.reindex e
    let c₀ : Fin m := e c₀S
    have hc₀μ : IntertwinesByCoding τ c₀ μ a := by
      refine ⟨fun q ↦ (e.symm q).1.1, by simp [c₀, c₀S], fun q ↦ ?_⟩
      rw [WordMorphism.reindex_mapLetter, List.map_map]
      have hcomp : ((fun x : Fin m ↦ (e.symm x).1.1) ∘ e) = (fun s : S ↦ s.1.1) := by
        funext s; simp
      rw [hcomp]
      refine List.ext_getElem (by simp [τ₀]) fun i hi₁ hi₂ ↦ ?_
      simp [τ₀]
    have hc₀ν : IntertwinesByCoding τ c₀ ν b := by
      refine ⟨fun q ↦ (e.symm q).1.2, by simp [c₀, c₀S], fun q ↦ ?_⟩
      rw [WordMorphism.reindex_mapLetter, List.map_map]
      have hcomp : ((fun x : Fin m ↦ (e.symm x).1.2) ∘ e) = (fun s : S ↦ s.1.2) := by
        funext s; simp
      rw [hcomp]
      refine List.ext_getElem (by simp [τ₀, hlen]) fun i hi₁ hi₂ ↦ ?_
      simp [τ₀]
    have hneτ : IsNonerasing τ := isNonerasing_iff.2 fun q ↦ by
      intro heq
      have h0 := congrArg List.length heq
      simp only [τ, WordMorphism.reindex_mapLetter, List.length_map, τ₀, List.length_ofFn,
        List.length_nil] at h0
      exact absurd (List.eq_nil_of_length_eq_zero h0)
        (isNonerasing_iff.1 hμ.isNonerasing (e.symm q).1.1)
    have hgrowτ : IsGrowingLetter τ c₀ := by
      rw [isGrowingLetter_iff_tendsto] at ha ⊢
      have heq : (fun n ↦ (τ.iterWord c₀ n).length) = (fun n ↦ (μ.iterWord a n).length) :=
        funext fun n ↦ hc₀μ.treeSameShape.length_iterWord_eq n
      rwa [heq]
    exact ⟨Fin m, τ, c₀, ⟨inferInstance, hneτ, c₀, hgrowτ⟩, hc₀μ, hc₀ν⟩

/-- Under the minimal-alphabet assumption at `a`, two substitutions `(μ, a)` and `(ν, b)`
are conjugate by codings iff their unfolding trees have the same shape. -/
theorem areConjugateSubst_iff_treeSameShape_of_minimal {A B : Type*} {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} (hμ : IsSubstitution μ) (hν : IsSubstitution ν)
    (hmin : IsMinimalAlphabetNat μ a) :
    AreConjugateSubst μ a ν b ↔ TreeSameShape μ a ν b :=
  areConjugateSubst_iff_treeSameShape hμ hν (hμ.isGrowingLetter_of_isMinimalAlphabetNat hmin)

/-- Unrestricted free-monoid morphism intertwining `μ → ν` sending `a ↦ [b]`: there exists
`h : A → List B` with `h a = [b]` and `(μ.mapLetter c).flatMap h = ν.expand (h c)`. -/
def IntertwinesByMorphism {A B : Type*} (μ : WordMorphism A) (a : A)
    (ν : WordMorphism B) (b : B) : Prop :=
  ∃ h : A → List B, h a = [b] ∧ ∀ c : A, (μ.mapLetter c).flatMap h = ν.expand (h c)

/-- Definitional expansion of `IntertwinesByMorphism`. -/
theorem intertwinesByMorphism_def {A B : Type*} (μ : WordMorphism A) (a : A)
    (ν : WordMorphism B) (b : B) : IntertwinesByMorphism μ a ν b =
    (∃ h : A → List B, h a = [b] ∧
      ∀ c : A, (μ.mapLetter c).flatMap h = ν.expand (h c)) := rfl

/-- Characterization of `IntertwinesByMorphism`. -/
@[simp, grind =]
theorem intertwinesByMorphism_iff {A B : Type*} {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} : IntertwinesByMorphism μ a ν b ↔
    ∃ h : A → List B, h a = [b] ∧ ∀ c : A, (μ.mapLetter c).flatMap h = ν.expand (h c) :=
  Iff.rfl

/-- Every letter-to-letter coding intertwining induces an unrestricted morphism intertwining. -/
theorem IntertwinesByCoding.intertwinesByMorphism {A B : Type*} {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} (h : IntertwinesByCoding μ a ν b) :
    IntertwinesByMorphism μ a ν b := by
  obtain ⟨f, ha, hmap⟩ := h
  refine ⟨fun x ↦ [f x], congrArg (fun y ↦ [y]) ha, fun c ↦ ?_⟩
  rw [WordMorphism.expand_singleton, ← hmap c]
  induction μ.mapLetter c with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Conjugacy via unrestricted free-monoid morphisms. -/
def AreMorphismConjugateSubst {A B : Type*} (μ : WordMorphism A) (a : A)
    (ν : WordMorphism B) (b : B) : Prop :=
  ∃ (C : Type) (τ : WordMorphism C) (c₀ : C),
    IsSubstitution τ ∧ IntertwinesByMorphism τ c₀ μ a ∧ IntertwinesByMorphism τ c₀ ν b

/-- Definitional expansion of `AreMorphismConjugateSubst`. -/
theorem areMorphismConjugateSubst_def {A B : Type*} (μ : WordMorphism A) (a : A)
    (ν : WordMorphism B) (b : B) : AreMorphismConjugateSubst μ a ν b =
    (∃ (C : Type) (τ : WordMorphism C) (c₀ : C),
      IsSubstitution τ ∧ IntertwinesByMorphism τ c₀ μ a ∧ IntertwinesByMorphism τ c₀ ν b) :=
  rfl

/-- Characterization of `AreMorphismConjugateSubst`. -/
@[simp, grind =]
theorem areMorphismConjugateSubst_iff {A B : Type*} {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} : AreMorphismConjugateSubst μ a ν b ↔
    ∃ (C : Type) (τ : WordMorphism C) (c₀ : C),
      IsSubstitution τ ∧ IntertwinesByMorphism τ c₀ μ a ∧ IntertwinesByMorphism τ c₀ ν b :=
  Iff.rfl

/-- Coding-conjugacy implies unrestricted morphism-conjugacy. -/
theorem AreConjugateSubst.areMorphismConjugateSubst {A B : Type*} {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} (h : AreConjugateSubst μ a ν b) :
    AreMorphismConjugateSubst μ a ν b :=
  let ⟨C, τ, c₀, hτ, h₁, h₂⟩ := h
  ⟨C, τ, c₀, hτ, h₁.intertwinesByMorphism, h₂.intertwinesByMorphism⟩

/-- Counterexample substitution `τ` on `Fin 2` (`0 ↦ [0, 1]`, `1 ↦ [0, 1, 0]`) for
unrestricted-morphism conjugacy vs. tree-shape equivalence. -/
def conjCounterTau : WordMorphism (Fin 2) :=
  ⟨fun | 0 => [0, 1] | 1 => [0, 1, 0]⟩

/-- Counterexample Fabre-like substitution `μ` on `Fin 2` (`0 ↦ [0, 0, 1]`, `1 ↦ [0]`). -/
def conjCounterMu : WordMorphism (Fin 2) :=
  ⟨fun | 0 => [0, 0, 1] | 1 => [0]⟩

/-- `conjCounterTau` is nonerasing. -/
theorem isNonerasing_conjCounterTau : IsNonerasing conjCounterTau :=
  isNonerasing_iff.2 fun c ↦ by fin_cases c <;> decide

/-- `conjCounterTau` is primitive (`k = 1`). -/
theorem isPrimitiveMorph_conjCounterTau : IsPrimitiveMorph conjCounterTau :=
  isPrimitiveMorph_iff.2 ⟨1, fun a b ↦ by fin_cases a <;> fin_cases b <;> decide⟩

/-- `conjCounterTau` has minimal alphabet starting from `0`. -/
theorem isMinimalAlphabetNat_conjCounterTau : IsMinimalAlphabetNat conjCounterTau 0 :=
  isPrimitiveMorph_conjCounterTau.isMinimalAlphabetNat 0

/-- `0` is a growing letter for `conjCounterTau`. -/
theorem isGrowingLetter_conjCounterTau_zero : IsGrowingLetter conjCounterTau 0 := by
  have hexp : ∀ w : List (Fin 2), w ≠ [] →
      w.length + 1 ≤ (conjCounterTau.expand w).length := fun w hw ↦ by
    have h2 : ∀ z : Fin 2, 2 ≤ (conjCounterTau.mapLetter z).length := fun z ↦ by
      fin_cases z <;> decide
    have hmul : ∀ u : List (Fin 2), 2 * u.length ≤ (conjCounterTau.expand u).length := fun u ↦ by
      induction u with
      | nil => simp
      | cons z zs ih =>
        have hz := h2 z
        simp only [WordMorphism.expand_cons, List.length_append, List.length_cons]
        omega
    cases w with
    | nil => contradiction
    | cons z zs =>
      have h1 := hmul (z :: zs)
      simp only [List.length_cons] at h1 ⊢
      omega
  have hlen : ∀ n : ℕ, n + 1 ≤ (conjCounterTau.iterWord 0 n).length := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [WordMorphism.iterWord_succ]
      have hne := isNonerasing_conjCounterTau.iterWord_ne_nil 0 n
      exact (Nat.add_le_add_right ih 1).trans (hexp _ hne)
  refine isNonerasing_conjCounterTau.isGrowingLetter_iff.2 fun N ↦ ⟨N, ?_⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (hlen N)

/-- `conjCounterTau` is a substitution. -/
theorem isSubstitution_conjCounterTau : IsSubstitution conjCounterTau :=
  ⟨inferInstance, isNonerasing_conjCounterTau, 0, isGrowingLetter_conjCounterTau_zero⟩

/-- `conjCounterTau` is prolongable on `0`. -/
theorem isProlongable_conjCounterTau_zero : conjCounterTau.IsProlongable 0 :=
  isNonerasing_conjCounterTau.isProlongable_iff.2
    ⟨⟨[1], rfl⟩, isGrowingLetter_conjCounterTau_zero⟩

/-- `conjCounterMu` is Fabre-like with seed `0`. -/
theorem isFabreLike_conjCounterMu : IsFabreLike conjCounterMu 0 := by
  refine ⟨2, by decide, Equiv.refl _, 0, fun | 0 => 2 | 1 => 0, by decide, rfl, ?_⟩
  apply WordMorphism.ext
  funext i
  fin_cases i <;> decide

/-- `conjCounterMu` is a substitution. -/
theorem isSubstitution_conjCounterMu : IsSubstitution conjCounterMu :=
  isFabreLike_conjCounterMu.isSubstitution

/-- `conjCounterMu` is primitive (`k = 2`). -/
theorem isPrimitiveMorph_conjCounterMu : IsPrimitiveMorph conjCounterMu :=
  isPrimitiveMorph_iff.2 ⟨2, fun a b ↦ by fin_cases a <;> fin_cases b <;> decide⟩

/-- `conjCounterMu` has minimal alphabet starting from `0`. -/
theorem isMinimalAlphabetNat_conjCounterMu : IsMinimalAlphabetNat conjCounterMu 0 :=
  isFabreLike_conjCounterMu.isMinimalAlphabetNat

/-- `conjCounterMu` is prolongable on `0`. -/
theorem isProlongable_conjCounterMu_zero : conjCounterMu.IsProlongable 0 :=
  isFabreLike_conjCounterMu.isProlongable

/-- `conjCounterTau` and `conjCounterMu` (both seeded at `0`) are conjugate via unrestricted
free-monoid morphisms (`τ = conjCounterTau`, `h₁(x) = [x]`, `h₂(0) = [0], h₂(1) = [0, 1]`). -/
theorem areMorphismConjugateSubst_conjCounterTau_conjCounterMu :
    AreMorphismConjugateSubst conjCounterTau 0 conjCounterMu 0 := by
  refine ⟨Fin 2, conjCounterTau, 0, isSubstitution_conjCounterTau, ?_, ?_⟩
  · refine ⟨fun x ↦ [x], rfl, fun c ↦ ?_⟩
    fin_cases c <;> decide
  · refine ⟨fun | 0 => [0] | 1 => [0, 1], rfl, fun c ↦ ?_⟩
    fin_cases c <;> decide

/-- `conjCounterTau` and `conjCounterMu` do not have the same unfolding tree shape at seed `0`,
witnessed by path `[2]`. -/
theorem not_treeSameShape_conjCounterTau_conjCounterMu :
    ¬ TreeSameShape conjCounterTau 0 conjCounterMu 0 := by
  intro h
  have h2 := h [2]
  have hL : (treeNode conjCounterTau 0 [2]).isSome = false := by decide
  have hR : (treeNode conjCounterMu 0 [2]).isSome = true := by decide
  rw [hL, hR] at h2
  exact Bool.false_ne_true (h2.2 rfl)

end Conjugacy

end Papers.arxiv_2503_04487
