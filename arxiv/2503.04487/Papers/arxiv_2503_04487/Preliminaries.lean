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
public import PaperLib.Combinatorics.Words.Morphic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Tactic.FinCases

/-!
# Preliminaries on Words, Substitutions, Trees, and Admissible Sequences

This module formalizes the foundational word-combinatorial objects for Dumont–Thomas numeration
systems over `ℕ`, `ℤ_{<0}`, and `ℤ` under standard Lean axioms, following Kreczman, Labbé, and
Stipulanti (`arXiv:2503.04487`).

## Main declarations

* **Substitutions, growing letters, and primitivity**:
  `IsNonerasing`, `IsGrowingLetter`, `IsSubstitution`, `IsPrimitiveMorph`,
  `IsPrimitiveMorph.exists_forall_ge`, `IsSubstitution.isGrowingLetter_of_isPrimitiveMorph`,
  `IsNonerasing.strictMono_length_iterWord_mul_add`.
* **Substitution unfolding trees**:
  `treeNode`, `treeColumn`, `twoSidedTreeNode`, `twoSidedTreeColumn`,
  `TreeSameShape`, `TreeSameShapeLe`, `ForestSameShapeLe`, `TwoSidedTreeSameShape`,
  `TreeSameShape.length_iterWord_eq`, `TreeSameShape.treeColumn_eq`.
* **Infinite words and periodic points**:
  `LeftInfWord`, `revLeft`, `unrevLeft`, `leftSuffix`, `leftInterval`,
  `expandRightInf`, `expandLeftInf`, `rightHalf`, `leftHalf`, `ofHalves`, `expandTwoSided`,
  `IsRightPeriodicPt`, `IsRightFixedPt`, `PerRight`,
  `IsLeftPeriodicPt`, `IsLeftFixedPt`, `PerLeft`,
  `IsTwoSidedPeriodicPt`, `IsTwoSidedFixedPt`, `PerTwoSided`, `IsGrowingSeed`.
* **Admissible sequences and Dumont–Thomas prefix decomposition**:
  `IsAdmissible`, `IsLetterAdmissible`, `admissibleEval`, `admissibleDigits`,
  `admissibleHeadLetter`, `admissibleTopWord`, `treeNode_admissibleDigits`,
  `treeColumn_admissibleDigits`, `admissibleEval_append_singleton_prefix_iterWord`,
  `admissible_sum_length_lt`, `existsUnique_letterAdmissible_of_properPrefix`,
  `existsUnique_letterAdmissible_fixedPoint_prefix`.
* **Tribonacci substitution benchmark**:
  `tribonacciSubst`, `isNonerasing_tribonacciSubst`, `isPrimitiveMorph_tribonacciSubst`,
  `isGrowingLetter_tribonacciSubst_zero`, `isSubstitution_tribonacciSubst`,
  `tribonacciFixedPoint`, `isRightFixedPt_tribonacciFixedPoint`.

## Source correspondence

Corresponds to `paper-long.tex`:
* `\label{sec:prelim}` (morphisms, substitutions, growing letters, primitivity, unfolding trees
  `𝒯_{μ,a}` and `𝒯_{μ,b|a}`, columns, infinite words over `ℕ`, `ℤ_{<0}`, `ℤ`, periodic points,
  and growing seeds).
* `\label{sec:DT for N and Z}`: admissible and `a`-admissible sequences, `\label{ex:Trib}`
  (`tribonacciSubst`), and `\label{thm:dt-unique-adminseq}`
  (`existsUnique_letterAdmissible_fixedPoint_prefix`).
* `\label{lem: DT bounds for sum of lengths}` (`admissible_sum_length_lt`,
  `admissibleEval_length_lt_iterWord`) and `\label{lem: DT decomposition for proper prefix}`
  (`existsUnique_letterAdmissible_of_properPrefix`).
* `\label{lem:simplification-fabrelike}` / `\label{pro: conjugate substitutions}` tree-shape
  relations (`TreeSameShape`, `TreeSameShapeLe`, `ForestSameShapeLe`, `TwoSidedTreeSameShape`).

## Formalization Notes

None.
-/
@[expose] public section

namespace Papers.arxiv_2503_04487

/-! ### 1. Substitutions, Growing Letters, and Primitivity -/

section Substitutions

variable {A B : Type*}

/-- A word morphism `μ : WordMorphism A` is nonerasing if the image of every letter is nonempty. -/
def IsNonerasing (μ : WordMorphism A) : Prop := ∀ a : A, μ.mapLetter a ≠ []
theorem isNonerasing_def (μ : WordMorphism A) :
    IsNonerasing μ = ∀ a : A, μ.mapLetter a ≠ [] := rfl
@[simp, grind =]
theorem isNonerasing_iff {μ : WordMorphism A} :
    IsNonerasing μ ↔ ∀ a : A, μ.mapLetter a ≠ [] := Iff.rfl
theorem IsNonerasing.length_mapLetter_pos {μ : WordMorphism A} (hμ : IsNonerasing μ) (a : A) :
    0 < (μ.mapLetter a).length := List.length_pos_of_ne_nil (hμ a)

/-- Expanding a finite word under a nonerasing morphism does not decrease its length. -/
theorem IsNonerasing.length_le_length_expand {μ : WordMorphism A} (hμ : IsNonerasing μ)
    (w : List A) : w.length ≤ (μ.expand w).length := by
  induction w with
  | nil => simp
  | cons a u ih =>
    have ha := hμ.length_mapLetter_pos a
    simp only [WordMorphism.expand_cons, List.length_append, List.length_cons]
    omega
theorem IsNonerasing.expand_ne_nil {μ : WordMorphism A} (hμ : IsNonerasing μ) {w : List A}
    (hw : w ≠ []) : μ.expand w ≠ [] := by
  cases w with | nil => contradiction | cons a _ => simp [hμ a]
theorem IsNonerasing.length_expand_pos_of_ne_nil {μ : WordMorphism A} (hμ : IsNonerasing μ)
    {w : List A} (hw : w ≠ []) : 0 < (μ.expand w).length :=
  List.length_pos_of_ne_nil (hμ.expand_ne_nil hw)
theorem isNonerasing_id : IsNonerasing (WordMorphism.id : WordMorphism A) :=
  fun _ ↦ List.cons_ne_nil _ _
theorem IsNonerasing.comp {ψ φ : WordMorphism A} (hψ : IsNonerasing ψ) (hφ : IsNonerasing φ) :
    IsNonerasing (ψ.comp φ) := fun a ↦ hψ.expand_ne_nil (hφ a)
theorem IsNonerasing.pow {μ : WordMorphism A} (hμ : IsNonerasing μ) (k : ℕ) :
    IsNonerasing (μ.pow k) := by
  induction k with
  | zero => exact isNonerasing_id
  | succ k ih => rw [μ.pow_succ]; exact hμ.comp ih
theorem IsNonerasing.reverse {μ : WordMorphism A} (hμ : IsNonerasing μ) :
    IsNonerasing μ.reverse := fun a ↦ by simpa using hμ a
@[grind =]
theorem isNonerasing_reverse_iff {μ : WordMorphism A} :
    IsNonerasing μ.reverse ↔ IsNonerasing μ :=
  ⟨fun h a ↦ by simpa using h a, IsNonerasing.reverse⟩
theorem IsNonerasing.reindex (e : A ≃ B) {μ : WordMorphism A} (hμ : IsNonerasing μ) :
    IsNonerasing (μ.reindex e) := fun b ↦ by simp [hμ (e.symm b)]
theorem reverse_pow (μ : WordMorphism A) (k : ℕ) :
    (μ.pow k).reverse = μ.reverse.pow k := by
  apply WordMorphism.ext; funext a
  have hrev := μ.expand_pow_reverse k [a]
  simp only [List.reverse_singleton, WordMorphism.expand_singleton] at hrev
  exact hrev.symm
theorem IsNonerasing.iterWord_ne_nil {μ : WordMorphism A} (hμ : IsNonerasing μ) (a : A) (k : ℕ) :
    μ.iterWord a k ≠ [] := by
  rw [WordMorphism.iterWord_eq_mapLetter_pow]; exact hμ.pow k a
theorem IsNonerasing.length_iterWord_pos {μ : WordMorphism A} (hμ : IsNonerasing μ) (a : A)
    (k : ℕ) : 0 < (μ.iterWord a k).length :=
  List.length_pos_of_ne_nil (hμ.iterWord_ne_nil a k)
theorem IsNonerasing.mono_length_pow {μ : WordMorphism A} (hμ : IsNonerasing μ) (w : List A) :
    Monotone (fun k ↦ ((μ.pow k).expand w).length) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [μ.pow_succ, WordMorphism.expand_comp]; exact hμ.length_le_length_expand _
theorem IsNonerasing.mono_length_iterWord {μ : WordMorphism A} (hμ : IsNonerasing μ) (a : A) :
    Monotone (fun k ↦ (μ.iterWord a k).length) := hμ.mono_length_pow [a]

/-- A letter `a : A` is a growing letter for `μ` if `lim_{n → +∞} |μ^n(a)| = +∞`. -/
def IsGrowingLetter (μ : WordMorphism A) (a : A) : Prop :=
  Filter.Tendsto (fun n ↦ (μ.iterWord a n).length) Filter.atTop Filter.atTop
theorem isGrowingLetter_def (μ : WordMorphism A) (a : A) :
    IsGrowingLetter μ a =
      Filter.Tendsto (fun n ↦ (μ.iterWord a n).length) Filter.atTop Filter.atTop := rfl
@[simp, grind =]
theorem isGrowingLetter_iff_tendsto {μ : WordMorphism A} {a : A} :
    IsGrowingLetter μ a ↔
      Filter.Tendsto (fun n ↦ (μ.iterWord a n).length) Filter.atTop Filter.atTop := Iff.rfl
theorem isGrowingLetter_iff_eventually {μ : WordMorphism A} {a : A} :
    IsGrowingLetter μ a ↔ ∀ N : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n → N ≤ (μ.iterWord a n).length := by
  rw [isGrowingLetter_iff_tendsto, Filter.tendsto_atTop_atTop]
theorem IsGrowingLetter.exists_gt {μ : WordMorphism A} {a : A} (ha : IsGrowingLetter μ a)
    (N : ℕ) : ∃ n : ℕ, N < (μ.iterWord a n).length :=
  let ⟨M, hM⟩ := isGrowingLetter_iff_eventually.1 ha (N + 1); ⟨M, hM M le_rfl⟩
theorem IsGrowingLetter.exists_ge {μ : WordMorphism A} {a : A} (ha : IsGrowingLetter μ a)
    (N : ℕ) : ∃ n : ℕ, N ≤ (μ.iterWord a n).length :=
  let ⟨n, hn⟩ := ha.exists_gt N; ⟨n, hn.le⟩
theorem IsNonerasing.isGrowingLetter_iff {μ : WordMorphism A} (hμ : IsNonerasing μ) {a : A} :
    IsGrowingLetter μ a ↔ ∀ N : ℕ, ∃ n : ℕ, N < (μ.iterWord a n).length := by
  refine ⟨fun ha ↦ ha.exists_gt, fun h ↦ isGrowingLetter_iff_eventually.2 fun N ↦ ?_⟩
  obtain ⟨M, hM⟩ := h N
  exact ⟨M, fun n hn ↦ hM.le.trans (hμ.mono_length_iterWord a hn)⟩
theorem IsNonerasing.isGrowingLetter_iff_exists_ge {μ : WordMorphism A} (hμ : IsNonerasing μ)
    {a : A} : IsGrowingLetter μ a ↔ ∀ N : ℕ, ∃ n : ℕ, N ≤ (μ.iterWord a n).length := by
  rw [hμ.isGrowingLetter_iff]
  exact ⟨fun h N ↦ let ⟨n, hn⟩ := h N; ⟨n, hn.le⟩,
    fun h N ↦ let ⟨n, hn⟩ := h (N + 1); ⟨n, hn⟩⟩
theorem IsNonerasing.isProlongable_iff {μ : WordMorphism A} (hμ : IsNonerasing μ) {a : A} :
    μ.IsProlongable a ↔ [a] <+: μ.mapLetter a ∧ IsGrowingLetter μ a := by
  rw [WordMorphism.isProlongable_iff, hμ.isGrowingLetter_iff]
theorem length_iterWord_reverse (μ : WordMorphism A) (a : A) (n : ℕ) :
    (μ.reverse.iterWord a n).length = (μ.iterWord a n).length := by
  have hrev := μ.expand_pow_reverse n [a]
  simp only [List.reverse_singleton, ← WordMorphism.iterWord_def] at hrev
  rw [hrev, List.length_reverse]
@[grind =]
theorem isGrowingLetter_reverse_iff {μ : WordMorphism A} {a : A} :
    IsGrowingLetter μ.reverse a ↔ IsGrowingLetter μ a := by
  simp only [isGrowingLetter_iff_tendsto, length_iterWord_reverse]
theorem IsGrowingLetter.reindex (e : A ≃ B) {μ : WordMorphism A} {a : A}
    (ha : IsGrowingLetter μ a) : IsGrowingLetter (μ.reindex e) (e a) := by
  rw [isGrowingLetter_iff_tendsto] at ha ⊢
  simpa only [WordMorphism.iterWord_reindex, List.length_map] using ha
theorem iterWord_pow (μ : WordMorphism A) (p : ℕ) (a : A) (n : ℕ) :
    (μ.pow p).iterWord a n = μ.iterWord a (p * n) := by
  rw [WordMorphism.iterWord_def, WordMorphism.iterWord_def, ← μ.pow_mul]
theorem iterWord_add (μ : WordMorphism A) (a : A) (j k : ℕ) :
    μ.iterWord a (j + k) = (μ.pow j).expand (μ.iterWord a k) := by
  rw [WordMorphism.iterWord_def, μ.pow_add, WordMorphism.expand_comp, ← WordMorphism.iterWord_def]
theorem IsGrowingLetter.pow {μ : WordMorphism A} {a : A} (ha : IsGrowingLetter μ a)
    {p : ℕ} (hp : 1 ≤ p) : IsGrowingLetter (μ.pow p) a := by
  rw [isGrowingLetter_iff_eventually] at ha ⊢
  intro N; obtain ⟨M, hM⟩ := ha N
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [iterWord_pow]; exact hM (p * n) (hn.trans (Nat.le_mul_of_pos_left n hp))
theorem IsNonerasing.isGrowingLetter_pow_iff {μ : WordMorphism A} (hμ : IsNonerasing μ) {a : A}
    {p : ℕ} (hp : 1 ≤ p) : IsGrowingLetter (μ.pow p) a ↔ IsGrowingLetter μ a := by
  refine ⟨fun h ↦ hμ.isGrowingLetter_iff.2 fun N ↦ ?_, fun h ↦ h.pow hp⟩
  obtain ⟨n, hn⟩ := (hμ.pow p).isGrowingLetter_iff.1 h N
  rw [iterWord_pow] at hn; exact ⟨p * n, hn⟩

/-- If `a` is growing and `a ∈ μ^p(a)` (`p ≥ 1`) for nonerasing `μ`, then `ℓ ↦ |μ^{ℓ p + r}(a)|`
is strictly increasing for every `r : ℕ`. -/
theorem IsNonerasing.strictMono_length_iterWord_mul_add {μ : WordMorphism A} (hμ : IsNonerasing μ)
    {a : A} (ha : IsGrowingLetter μ a) {p : ℕ} (hp : 1 ≤ p) (hmem : a ∈ μ.iterWord a p)
    (r : ℕ) : StrictMono (fun ℓ ↦ (μ.iterWord a (ℓ * p + r)).length) := by
  obtain ⟨u, v, huv⟩ := List.append_of_mem hmem
  have huv_ne : u ≠ [] ∨ v ≠ [] := by
    by_contra! hboth; rcases hboth with ⟨rfl, rfl⟩
    have hfix : ∀ m : ℕ, (μ.pow p).iterWord a m = [a] := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [WordMorphism.iterWord_succ, ih, WordMorphism.expand_singleton,
          ← WordMorphism.iterWord_one, iterWord_pow, Nat.mul_one]
        simpa using huv
    obtain ⟨m, hm⟩ := (ha.pow hp).exists_gt 1; rw [hfix m] at hm; simp at hm
  refine strictMono_nat_of_lt_succ fun ℓ ↦ ?_
  have hstep : (ℓ + 1) * p + r = (ℓ * p + r) + p := by ring
  have hrhs : μ.iterWord a ((ℓ + 1) * p + r) =
      (μ.pow (ℓ * p + r)).expand u ++ μ.iterWord a (ℓ * p + r) ++
        (μ.pow (ℓ * p + r)).expand v := by
    rw [hstep, iterWord_add, huv, WordMorphism.expand_append, WordMorphism.expand_cons,
      ← WordMorphism.iterWord_eq_mapLetter_pow, List.append_assoc]
  rw [hrhs, List.length_append, List.length_append]
  rcases huv_ne with hu | hv
  · have hpos := (hμ.pow (ℓ * p + r)).length_expand_pos_of_ne_nil hu; omega
  · have hpos := (hμ.pow (ℓ * p + r)).length_expand_pos_of_ne_nil hv; omega

/-- A substitution on a finite alphabet `A` is a nonerasing morphism admitting a growing letter. -/
def IsSubstitution (μ : WordMorphism A) : Prop :=
  Finite A ∧ IsNonerasing μ ∧ ∃ a : A, IsGrowingLetter μ a
theorem isSubstitution_def (μ : WordMorphism A) :
    IsSubstitution μ = (Finite A ∧ IsNonerasing μ ∧ ∃ a : A, IsGrowingLetter μ a) := rfl
@[simp, grind =]
theorem isSubstitution_iff {μ : WordMorphism A} :
    IsSubstitution μ ↔ Finite A ∧ IsNonerasing μ ∧ ∃ a : A, IsGrowingLetter μ a := Iff.rfl
theorem IsSubstitution.finite {μ : WordMorphism A} (hμ : IsSubstitution μ) : Finite A := hμ.1
theorem IsSubstitution.isNonerasing {μ : WordMorphism A} (hμ : IsSubstitution μ) :
    IsNonerasing μ := hμ.2.1
theorem IsSubstitution.exists_isGrowingLetter {μ : WordMorphism A} (hμ : IsSubstitution μ) :
    ∃ a : A, IsGrowingLetter μ a := hμ.2.2
theorem IsSubstitution.pow {μ : WordMorphism A} (hμ : IsSubstitution μ) {p : ℕ} (hp : 1 ≤ p) :
    IsSubstitution (μ.pow p) :=
  ⟨hμ.1, hμ.2.1.pow p, let ⟨a, ha⟩ := hμ.2.2; ⟨a, ha.pow hp⟩⟩
theorem IsSubstitution.reverse {μ : WordMorphism A} (hμ : IsSubstitution μ) :
    IsSubstitution μ.reverse :=
  ⟨hμ.1, hμ.2.1.reverse, let ⟨a, ha⟩ := hμ.2.2; ⟨a, isGrowingLetter_reverse_iff.2 ha⟩⟩
theorem IsSubstitution.reindex (e : A ≃ B) {μ : WordMorphism A} (hμ : IsSubstitution μ) :
    IsSubstitution (μ.reindex e) :=
  ⟨let _ : Finite A := hμ.1; Finite.of_equiv A e, hμ.2.1.reindex e,
    let ⟨a, ha⟩ := hμ.2.2; ⟨e a, ha.reindex e⟩⟩

/-- A word morphism `μ` is primitive if some iterate `μ^k(b)` contains every letter `a`. -/
def IsPrimitiveMorph (μ : WordMorphism A) : Prop := ∃ k : ℕ, ∀ a b : A, a ∈ μ.iterWord b k
theorem isPrimitiveMorph_def (μ : WordMorphism A) :
    IsPrimitiveMorph μ = ∃ k : ℕ, ∀ a b : A, a ∈ μ.iterWord b k := rfl
@[simp, grind =]
theorem isPrimitiveMorph_iff {μ : WordMorphism A} :
    IsPrimitiveMorph μ ↔ ∃ k : ℕ, ∀ a b : A, a ∈ μ.iterWord b k := Iff.rfl

private lemma mem_expand_of_mem {μ : WordMorphism A} {c : A} {w : List A} (hc : c ∈ w) :
    ∀ x ∈ μ.mapLetter c, x ∈ μ.expand w := fun x hx ↦ by
  rw [WordMorphism.expand_def, List.mem_flatMap]; exact ⟨c, hc, hx⟩

private lemma length_mapLetter_le_length_expand_of_mem {μ : WordMorphism A} {c : A} {w : List A}
    (hc : c ∈ w) : (μ.mapLetter c).length ≤ (μ.expand w).length := by
  induction w with
  | nil => cases hc
  | cons d u ih =>
    simp only [WordMorphism.expand_cons, List.length_append]
    rcases List.mem_cons.1 hc with rfl | hcu <;> [omega; exact (ih hcu).trans (by omega)]

/-- Persistence of primitivity for nonerasing morphisms: if `∀ a b, a ∈ μ^k(b)`, then the same
`k` satisfies `a ∈ μ^ℓ(b)` for all `ℓ ≥ k`. -/
theorem IsPrimitiveMorph.exists_forall_ge {μ : WordMorphism A} (hprim : IsPrimitiveMorph μ)
    (hne : IsNonerasing μ) : ∃ k : ℕ, ∀ a b : A, ∀ ℓ : ℕ, k ≤ ℓ → a ∈ μ.iterWord b ℓ := by
  obtain ⟨k, hk⟩ := hprim
  refine ⟨k, fun a b ℓ hℓ ↦ ?_⟩
  rw [show ℓ = k + (ℓ - k) by omega, iterWord_add]
  cases hw : μ.iterWord b (ℓ - k) with
  | nil => exact absurd hw (hne.iterWord_ne_nil b (ℓ - k))
  | cons c _ =>
    exact mem_expand_of_mem List.mem_cons_self a
      (by rw [← WordMorphism.iterWord_eq_mapLetter_pow]; exact hk a c)

/-- In a primitive substitution, every letter of the alphabet is growing. -/
theorem IsSubstitution.isGrowingLetter_of_isPrimitiveMorph {μ : WordMorphism A}
    (hμ : IsSubstitution μ) (hprim : IsPrimitiveMorph μ) (a : A) :
    IsGrowingLetter μ a := by
  have hne := hμ.isNonerasing
  obtain ⟨a₀, ha₀⟩ := hμ.exists_isGrowingLetter
  obtain ⟨k, hk⟩ := hprim
  rw [hne.isGrowingLetter_iff] at ha₀ ⊢
  intro N; obtain ⟨n, hn⟩ := ha₀ N
  refine ⟨n + k, hn.trans_le ?_⟩
  rw [iterWord_add, WordMorphism.iterWord_eq_mapLetter_pow]
  exact length_mapLetter_le_length_expand_of_mem (μ := μ.pow n) (hk a₀ a)

end Substitutions

/-! ### 2. Substitution Unfolding Trees and Tree-Shape Equivalence -/

section Trees

variable {A B : Type*}

/-- Vertex label reached in `𝒯_{μ,a}` along edge-label path `w : List ℕ` (`none` if invalid). -/
def treeNode (μ : WordMorphism A) (a : A) : List ℕ → Option A
  | [] => some a
  | d :: w => (μ.mapLetter a)[d]?.bind fun b ↦ treeNode μ b w
@[simp, grind =] theorem treeNode_nil (μ : WordMorphism A) (a : A) :
    treeNode μ a [] = some a := rfl
@[simp, grind =] theorem treeNode_cons (μ : WordMorphism A) (a : A) (d : ℕ) (w : List ℕ) :
    treeNode μ a (d :: w) = (μ.mapLetter a)[d]?.bind fun b ↦ treeNode μ b w := rfl
theorem treeNode_append (μ : WordMorphism A) (a : A) (u v : List ℕ) :
    treeNode μ a (u ++ v) = (treeNode μ a u).bind fun b ↦ treeNode μ b v := by
  induction u generalizing a with
  | nil => rfl
  | cons d u ih =>
    simp only [List.cons_append, treeNode_cons, Option.bind_assoc]
    congr 1; funext b; exact ih b

/-- Column index (number of nodes to the left on level `w.length`) of path `w` in `𝒯_{μ,a}`. -/
def treeColumn (μ : WordMorphism A) (a : A) : List ℕ → ℕ
  | [] => 0
  | d :: u => ((μ.pow u.length).expand ((μ.mapLetter a).take d)).length +
      match (μ.mapLetter a)[d]? with | some b => treeColumn μ b u | none => 0
@[simp, grind =] theorem treeColumn_nil (μ : WordMorphism A) (a : A) :
    treeColumn μ a [] = 0 := rfl
theorem treeColumn_cons (μ : WordMorphism A) (a : A) (d : ℕ) (u : List ℕ) :
    treeColumn μ a (d :: u) = ((μ.pow u.length).expand ((μ.mapLetter a).take d)).length +
      match (μ.mapLetter a)[d]? with | some b => treeColumn μ b u | none => 0 := rfl

/-- Every valid path `w` in `𝒯_{μ,a}` with `treeNode μ a w = some c` lands at column
`treeColumn μ a w < |μ^{|w|}(a)|` with `(μ^{|w|}(a))[treeColumn μ a w] = c`. -/
theorem treeNode_eq_some_imp_getElem_iterWord {μ : WordMorphism A} {a c : A} {w : List ℕ}
    (hw : treeNode μ a w = some c) :
    ∃ hlt : treeColumn μ a w < (μ.iterWord a w.length).length,
      (μ.iterWord a w.length)[treeColumn μ a w]'hlt = c := by
  induction w generalizing a with
  | nil => simp only [treeNode_nil, Option.some.injEq] at hw; subst hw; exact ⟨by simp, by simp⟩
  | cons d u ih =>
    simp only [treeNode_cons, Option.bind_eq_some_iff] at hw
    obtain ⟨b, hd, hu⟩ := hw; obtain ⟨hd_lt, rfl⟩ := List.getElem?_eq_some_iff.1 hd
    obtain ⟨hlt_u, hget_u⟩ := ih hu
    have hsplit : μ.mapLetter a =
        (μ.mapLetter a).take d ++ [(μ.mapLetter a)[d]] ++ (μ.mapLetter a).drop (d + 1) := by
      have htd := (List.take_append_drop d (μ.mapLetter a)).symm
      rwa [List.drop_eq_getElem_cons hd_lt, ← List.singleton_append, ← List.append_assoc] at htd
    let L1 := (μ.pow u.length).expand ((μ.mapLetter a).take d)
    let L2 := μ.iterWord (μ.mapLetter a)[d] u.length
    let L3 := (μ.pow u.length).expand ((μ.mapLetter a).drop (d + 1))
    have hiter : μ.iterWord a (u.length + 1) = L1 ++ L2 ++ L3 := by
      rw [iterWord_add, WordMorphism.iterWord_one]; conv_lhs => rw [hsplit]
      rw [WordMorphism.expand_append, WordMorphism.expand_append, ← WordMorphism.iterWord_def]
    have hcol : treeColumn μ a (d :: u) = L1.length + treeColumn μ (μ.mapLetter a)[d] u := by
      simp [treeColumn_cons, hd, L1]
    have hlt_all : treeColumn μ a (d :: u) < (μ.iterWord a (d :: u).length).length := by
      simp only [List.length_cons, hiter, List.length_append, hcol]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_u L1.length) (Nat.le_add_right _ _)
    refine ⟨hlt_all, ?_⟩
    have hlt1 : L1.length + treeColumn μ (μ.mapLetter a)[d] u < (L1 ++ L2).length := by
      rw [List.length_append]; exact Nat.add_lt_add_left hlt_u L1.length
    have hget1 : (L1 ++ L2 ++ L3)[L1.length + treeColumn μ (μ.mapLetter a)[d] u]'(by
        rw [List.length_append]; exact hlt1.trans_le (Nat.le_add_right _ _)) =
        (L1 ++ L2)[L1.length + treeColumn μ (μ.mapLetter a)[d] u]'hlt1 :=
      List.getElem_append_left hlt1
    have hget2 : (L1 ++ L2)[L1.length + treeColumn μ (μ.mapLetter a)[d] u]'hlt1 =
        L2[treeColumn μ (μ.mapLetter a)[d] u]'hlt_u := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; congr 1; omega
    have hget_eq := hget1.trans (hget2.trans hget_u)
    simp only [List.length_cons, hiter, hcol] at hget_eq ⊢; exact hget_eq

/-- Vertex label in the two-sided unfolding tree `𝒯_{μ,b|a}`: root `[]` is `some none`,
`0 :: w` enters `𝒯_{μ,a}`, and `1 :: w` enters `𝒯_{μ,b}`. -/
def twoSidedTreeNode (μ : WordMorphism A) (b a : A) : List ℕ → Option (Option A)
  | [] => some none
  | 0 :: w => (treeNode μ a w).map some
  | 1 :: w => (treeNode μ b w).map some
  | (_ + 2) :: _ => none
@[simp, grind =] theorem twoSidedTreeNode_nil (μ : WordMorphism A) (b a : A) :
    twoSidedTreeNode μ b a [] = some none := rfl
@[simp, grind =] theorem twoSidedTreeNode_zero_cons (μ : WordMorphism A) (b a : A) (w : List ℕ) :
    twoSidedTreeNode μ b a (0 :: w) = (treeNode μ a w).map some := rfl
@[simp, grind =] theorem twoSidedTreeNode_one_cons (μ : WordMorphism A) (b a : A) (w : List ℕ) :
    twoSidedTreeNode μ b a (1 :: w) = (treeNode μ b w).map some := rfl
@[simp, grind =] theorem twoSidedTreeNode_add_two_cons (μ : WordMorphism A) (b a : A) (d : ℕ)
    (w : List ℕ) : twoSidedTreeNode μ b a ((d + 2) :: w) = none := rfl

/-- Signed column index `∈ ℤ` of a path in `𝒯_{μ,b|a}`. -/
def twoSidedTreeColumn (μ : WordMorphism A) (b a : A) : List ℕ → ℤ
  | 0 :: w => (treeColumn μ a w : ℤ)
  | 1 :: w => (treeColumn μ b w : ℤ) - ((μ.iterWord b w.length).length : ℤ)
  | _ => 0
@[simp, grind =] theorem twoSidedTreeColumn_zero_cons (μ : WordMorphism A) (b a : A) (w : List ℕ) :
    twoSidedTreeColumn μ b a (0 :: w) = (treeColumn μ a w : ℤ) := rfl
@[simp, grind =] theorem twoSidedTreeColumn_one_cons (μ : WordMorphism A) (b a : A) (w : List ℕ) :
    twoSidedTreeColumn μ b a (1 :: w) =
      (treeColumn μ b w : ℤ) - ((μ.iterWord b w.length).length : ℤ) := rfl

/-- Two unfolding trees `𝒯_{μ,a}` and `𝒯_{ν,b}` have the same shape (differ only by vertex
labeling) if they share the same valid edge-label paths. -/
def TreeSameShape (μ : WordMorphism A) (a : A) (ν : WordMorphism B) (b : B) : Prop :=
  ∀ w : List ℕ, (treeNode μ a w).isSome ↔ (treeNode ν b w).isSome
theorem treeSameShape_def (μ : WordMorphism A) (a : A) (ν : WordMorphism B) (b : B) :
    TreeSameShape μ a ν b = ∀ w : List ℕ, (treeNode μ a w).isSome ↔ (treeNode ν b w).isSome := rfl
@[simp, grind =] theorem treeSameShape_iff {μ : WordMorphism A} {a : A} {ν : WordMorphism B}
    {b : B} : TreeSameShape μ a ν b ↔
      ∀ w : List ℕ, (treeNode μ a w).isSome ↔ (treeNode ν b w).isSome := Iff.rfl

/-- Truncated tree-shape equivalence up to level `k` (`𝒯_{μ,a}^{≤ k}` and `𝒯_{ν,b}^{≤ k}`). -/
def TreeSameShapeLe (k : ℕ) (μ : WordMorphism A) (a : A) (ν : WordMorphism B) (b : B) : Prop :=
  ∀ w : List ℕ, w.length ≤ k → ((treeNode μ a w).isSome ↔ (treeNode ν b w).isSome)
theorem treeSameShapeLe_def (k : ℕ) (μ : WordMorphism A) (a : A) (ν : WordMorphism B) (b : B) :
    TreeSameShapeLe k μ a ν b =
      ∀ w : List ℕ, w.length ≤ k → ((treeNode μ a w).isSome ↔ (treeNode ν b w).isSome) := rfl
theorem treeSameShape_iff_forall_le {μ : WordMorphism A} {a : A} {ν : WordMorphism B} {b : B} :
    TreeSameShape μ a ν b ↔ ∀ k : ℕ, TreeSameShapeLe k μ a ν b :=
  ⟨fun h _ w _ ↦ h w, fun h w ↦ h w.length w le_rfl⟩
@[simp] theorem treeSameShapeLe_zero (μ : WordMorphism A) (a : A) (ν : WordMorphism B) (b : B) :
    TreeSameShapeLe 0 μ a ν b := fun w hw ↦ by
  rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]; simp

/-- Ordered forest shape equivalence up to level `k` (`𝒯_{μ,u}^{≤ k}` and `𝒯_{ν,v}^{≤ k}`). -/
def ForestSameShapeLe (k : ℕ) (μ : WordMorphism A) (u : List A) (ν : WordMorphism B)
    (v : List B) : Prop := List.Forall₂ (fun x y ↦ TreeSameShapeLe k μ x ν y) u v
theorem forestSameShapeLe_def (k : ℕ) (μ : WordMorphism A) (u : List A) (ν : WordMorphism B)
    (v : List B) : ForestSameShapeLe k μ u ν v =
      List.Forall₂ (fun x y ↦ TreeSameShapeLe k μ x ν y) u v := rfl
theorem ForestSameShapeLe.append {k : ℕ} {μ : WordMorphism A} {u₁ u₂ : List A}
    {ν : WordMorphism B} {v₁ v₂ : List B} (h₁ : ForestSameShapeLe k μ u₁ ν v₁)
    (h₂ : ForestSameShapeLe k μ u₂ ν v₂) :
    ForestSameShapeLe k μ (u₁ ++ u₂) ν (v₁ ++ v₂) := by
  induction h₁ with | nil => exact h₂ | cons hx _ ih => exact List.Forall₂.cons hx ih
theorem treeSameShapeLe_succ_iff_forestSameShapeLe (k : ℕ) (μ : WordMorphism A) (a : A)
    (ν : WordMorphism B) (b : B) :
    TreeSameShapeLe (k + 1) μ a ν b ↔
      ForestSameShapeLe k μ (μ.mapLetter a) ν (ν.mapLetter b) := by
  refine ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
  · have hlen : (μ.mapLetter a).length = (ν.mapLetter b).length := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := h [(μ.mapLetter a).length] (by simp)
        simp only [treeNode_cons, treeNode_nil] at h1
        rw [List.getElem?_eq_none le_rfl] at h1
        have hs : ((ν.mapLetter b)[(μ.mapLetter a).length]?).isSome :=
          Option.isSome_iff_exists.2 ⟨_, List.getElem?_eq_getElem hlt⟩
        simp [hs] at h1
      · have h1 := h [(ν.mapLetter b).length] (by simp)
        simp only [treeNode_cons, treeNode_nil] at h1
        rw [List.getElem?_eq_none le_rfl] at h1
        have hs : ((μ.mapLetter a)[(ν.mapLetter b).length]?).isSome :=
          Option.isSome_iff_exists.2 ⟨_, List.getElem?_eq_getElem hgt⟩
        simp [hs] at h1
    rw [forestSameShapeLe_def, List.forall₂_iff_get]
    refine ⟨hlen, fun i hi₁ hi₂ u hu ↦ ?_⟩
    have hcons := h (i :: u) (by simp [hu])
    simp only [treeNode_cons, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      Option.bind_some, List.get_eq_getElem] at hcons ⊢
    exact hcons
  · cases w with
    | nil => simp
    | cons d u =>
      rw [forestSameShapeLe_def, List.forall₂_iff_get] at h; obtain ⟨hlen, hget⟩ := h
      by_cases hd : d < (μ.mapLetter a).length
      · have hd' : d < (ν.mapLetter b).length := hlen ▸ hd
        simp only [treeNode_cons, List.getElem?_eq_getElem hd, List.getElem?_eq_getElem hd',
          Option.bind_some]
        exact hget d hd hd' u (by simp at hw; omega)
      · have hd' : ¬ d < (ν.mapLetter b).length := hlen ▸ hd
        simp [treeNode_cons, List.getElem?_eq_none (Nat.le_of_not_lt hd),
          List.getElem?_eq_none (Nat.le_of_not_lt hd')]
theorem TreeSameShapeLe.length_iterWord_eq {k : ℕ} {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} (h : TreeSameShapeLe k μ a ν b) :
    ∀ ℓ : ℕ, ℓ ≤ k → (μ.iterWord a ℓ).length = (ν.iterWord b ℓ).length := by
  induction k generalizing a b with
  | zero => intro ℓ hℓ; obtain rfl : ℓ = 0 := Nat.le_zero.1 hℓ; simp
  | succ k ih =>
    have hfor := (treeSameShapeLe_succ_iff_forestSameShapeLe k μ a ν b).1 h
    intro ℓ hℓ
    cases ℓ with
    | zero => simp
    | succ ℓ' =>
      have hℓ' : ℓ' ≤ k := by omega
      rw [WordMorphism.iterWord_def, μ.pow_add, μ.pow_one, WordMorphism.expand_comp,
        WordMorphism.expand_singleton, WordMorphism.iterWord_def, ν.pow_add, ν.pow_one,
        WordMorphism.expand_comp, WordMorphism.expand_singleton]
      suffices ∀ (u : List A) (v : List B), ForestSameShapeLe k μ u ν v →
          ((μ.pow ℓ').expand u).length = ((ν.pow ℓ').expand v).length from this _ _ hfor
      intro u v huv; induction huv with
      | nil => simp
      | cons hxy _ ih_l =>
        simp only [WordMorphism.expand_cons, List.length_append, ih_l]
        congr 1
        simpa only [WordMorphism.iterWord_eq_mapLetter_pow] using ih hxy ℓ' hℓ'
theorem TreeSameShape.length_iterWord_eq {μ : WordMorphism A} {a : A} {ν : WordMorphism B}
    {b : B} (h : TreeSameShape μ a ν b) (ℓ : ℕ) :
    (μ.iterWord a ℓ).length = (ν.iterWord b ℓ).length :=
  (treeSameShape_iff_forall_le.1 h ℓ).length_iterWord_eq ℓ le_rfl
theorem TreeSameShape.treeColumn_eq {μ : WordMorphism A} {a : A} {ν : WordMorphism B}
    {b : B} (h : TreeSameShape μ a ν b) (w : List ℕ) :
    treeColumn μ a w = treeColumn ν b w := by
  induction w generalizing a b with
  | nil => rfl
  | cons d u ih =>
    have hfor := (treeSameShapeLe_succ_iff_forestSameShapeLe (u.length + 1) μ a ν b).1
      (treeSameShape_iff_forall_le.1 h (u.length + 2))
    rw [forestSameShapeLe_def, List.forall₂_iff_get] at hfor; obtain ⟨hlen, _⟩ := hfor
    have hchild : ∀ (i : ℕ) (hi₁ : i < (μ.mapLetter a).length)
        (hi₂ : i < (ν.mapLetter b).length),
        TreeSameShape μ (μ.mapLetter a)[i] ν (ν.mapLetter b)[i] := fun i hi₁ hi₂ v ↦ by
      have hv := h (i :: v)
      simpa [treeNode_cons, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using hv
    have htake_len : ((μ.pow u.length).expand ((μ.mapLetter a).take d)).length =
        ((ν.pow u.length).expand ((ν.mapLetter b).take d)).length := by
      have hfor_all : List.Forall₂ (fun x y ↦ TreeSameShape μ x ν y)
          ((μ.mapLetter a).take d) ((ν.mapLetter b).take d) := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [hlen], fun i hi₁ hi₂ ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_take]
        exact hchild i (by simp at hi₁; omega) (by simp at hi₂; omega)
      suffices ∀ (l₁ : List A) (l₂ : List B),
          List.Forall₂ (fun x y ↦ TreeSameShape μ x ν y) l₁ l₂ →
          ((μ.pow u.length).expand l₁).length = ((ν.pow u.length).expand l₂).length from
        this _ _ hfor_all
      intro l₁ l₂ hl; induction hl with
      | nil => simp
      | cons hxy _ ih_t =>
        simp only [WordMorphism.expand_cons, List.length_append, ih_t]
        congr 1
        simpa only [WordMorphism.iterWord_eq_mapLetter_pow] using hxy.length_iterWord_eq u.length
    simp only [treeColumn_cons, htake_len]
    by_cases hd : d < (μ.mapLetter a).length
    · have hd' : d < (ν.mapLetter b).length := hlen ▸ hd
      simp only [List.getElem?_eq_getElem hd, List.getElem?_eq_getElem hd']
      exact congrArg _ (ih (hchild d hd hd'))
    · have hd' : ¬ d < (ν.mapLetter b).length := hlen ▸ hd
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hd),
        List.getElem?_eq_none (Nat.le_of_not_lt hd')]

/-- Two two-sided unfolding trees `𝒯_{μ,b|a}` and `𝒯_{ν,b'|a'}` have the same shape if they
share the same valid edge-label paths. -/
def TwoSidedTreeSameShape (μ : WordMorphism A) (b a : A) (ν : WordMorphism B) (b' a' : B) :
    Prop := ∀ w : List ℕ, (twoSidedTreeNode μ b a w).isSome ↔ (twoSidedTreeNode ν b' a' w).isSome
theorem twoSidedTreeSameShape_def (μ : WordMorphism A) (b a : A) (ν : WordMorphism B)
    (b' a' : B) : TwoSidedTreeSameShape μ b a ν b' a' =
      ∀ w : List ℕ, (twoSidedTreeNode μ b a w).isSome ↔ (twoSidedTreeNode ν b' a' w).isSome := rfl
@[simp, grind =]
theorem twoSidedTreeSameShape_iff {μ : WordMorphism A} {b a : A} {ν : WordMorphism B}
    {b' a' : B} :
    TwoSidedTreeSameShape μ b a ν b' a' ↔
      TreeSameShape μ a ν a' ∧ TreeSameShape μ b ν b' := by
  refine ⟨fun h ↦ ⟨fun w ↦ by simpa using h (0 :: w), fun w ↦ by simpa using h (1 :: w)⟩,
    fun ⟨ha, hb⟩ w ↦ ?_⟩
  cases w with
  | nil => simp
  | cons d u => match d with | 0 => simpa using ha u | 1 => simpa using hb u | d + 2 => simp

end Trees

/-! ### 3. Infinite Words (`ℕ → A`, `ℤ_{<0} → A`, `ℤ → A`) and Periodic Points -/

section InfiniteWords

variable {A : Type*}

/-- Action of `μ` on a right-infinite word `u : ℕ → A`. -/
noncomputable def expandRightInf (μ : WordMorphism A) (u : ℕ → A) (j : ℕ) : A :=
  @dite _ (∃ m : ℕ, j < (μ.expand (List.infPrefix u m)).length) (Classical.propDecidable _)
    (fun h ↦ (μ.expand (List.infPrefix u (Nat.find h)))[j]'(Nat.find_spec h))
    (fun _ ↦ u 0)
theorem getElem_expandRightInf {μ : WordMorphism A} {u : ℕ → A} {m j : ℕ}
    (hj : j < (μ.expand (List.infPrefix u m)).length) :
    expandRightInf μ u j = (μ.expand (List.infPrefix u m))[j] := by
  rw [expandRightInf]; split_ifs with hex
  · have hpref : μ.expand (List.infPrefix u (Nat.find hex)) <+: μ.expand (List.infPrefix u m) :=
      μ.expand_prefix_of_prefix (List.infPrefix_prefix_of_le (Nat.find_min' hex hj))
    exact hpref.getElem (Nat.find_spec hex)
  · exact absurd ⟨m, hj⟩ hex
theorem infPrefix_expandRightInf_expand (μ : WordMorphism A) (u : ℕ → A) (m : ℕ) :
    List.infPrefix (expandRightInf μ u) (μ.expand (List.infPrefix u m)).length =
      μ.expand (List.infPrefix u m) :=
  List.ext_getElem (by simp) fun j _ hj₂ ↦ by
    rw [List.getElem_infPrefix, getElem_expandRightInf hj₂]
@[simp, grind =] theorem expandRightInf_id (u : ℕ → A) :
    expandRightInf WordMorphism.id u = u := by
  funext j; rw [getElem_expandRightInf (m := j + 1) (by simp)]; simp
theorem IsNonerasing.eq_expandRightInf_iff {μ : WordMorphism A} (hμ : IsNonerasing μ)
    {u v : ℕ → A} :
    v = expandRightInf μ u ↔
      ∀ m : ℕ, List.infPrefix v (μ.expand (List.infPrefix u m)).length =
        μ.expand (List.infPrefix u m) := by
  refine ⟨fun h m ↦ h ▸ infPrefix_expandRightInf_expand μ u m, fun hv ↦ funext fun j ↦ ?_⟩
  have hlen : j < (μ.expand (List.infPrefix u (j + 1))).length := by
    have hle := hμ.length_le_length_expand (List.infPrefix u (j + 1))
    rw [List.length_infPrefix] at hle; omega
  have hget := congrArg (·[j]?) (hv (j + 1))
  simp only [List.getElem?_infPrefix, hlen, ↓reduceIte, List.getElem?_eq_getElem hlen] at hget
  rw [getElem_expandRightInf hlen]; exact Option.some.inj hget
theorem IsNonerasing.expandRightInf_comp {ψ φ : WordMorphism A} (hψ : IsNonerasing ψ)
    (hφ : IsNonerasing φ) (u : ℕ → A) :
    expandRightInf (ψ.comp φ) u = expandRightInf ψ (expandRightInf φ u) := by
  symm; refine (hψ.comp hφ).eq_expandRightInf_iff.2 fun m ↦ ?_
  rw [WordMorphism.expand_comp, ← infPrefix_expandRightInf_expand φ u m,
    infPrefix_expandRightInf_expand]
theorem IsNonerasing.iterate_expandRightInf {μ : WordMorphism A} (hμ : IsNonerasing μ) (k : ℕ)
    (u : ℕ → A) : (expandRightInf μ)^[k] u = expandRightInf (μ.pow k) u := by
  induction k with
  | zero => simp [WordMorphism.pow_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, μ.pow_succ, hμ.expandRightInf_comp (hμ.pow k)]

/-- Left-infinite words `⋯ u_{-3} u_{-2} u_{-1}` indexed by `{i : ℤ // i < 0}`. -/
abbrev LeftInfWord (A : Type*) : Type _ := {i : ℤ // i < 0} → A
/-- Reversed right-infinite view `k ↦ u(-k - 1)` of a left-infinite word `u : LeftInfWord A`. -/
def revLeft (u : LeftInfWord A) (k : ℕ) : A := u ⟨-(k : ℤ) - 1, by omega⟩
/-- Inverse of `revLeft`: turns a right-infinite word `w : ℕ → A` into a left-infinite word. -/
def unrevLeft (w : ℕ → A) : LeftInfWord A := fun i ↦ w (-1 - i.1).toNat
@[simp, grind =] theorem revLeft_unrevLeft (w : ℕ → A) : revLeft (unrevLeft w) = w := by
  funext k; simp only [revLeft, unrevLeft]; congr 1; omega
@[simp, grind =] theorem unrevLeft_revLeft (u : LeftInfWord A) : unrevLeft (revLeft u) = u := by
  funext ⟨i, hi⟩; simp only [unrevLeft, revLeft]
  refine congrArg u (Subtype.ext ?_)
  dsimp only; rw [Int.toNat_of_nonneg (by omega)]; omega

/-- The length-`m` suffix `[u_{-m}, u_{-m+1}, ..., u_{-1}]` of a left-infinite word `u`. -/
def leftSuffix (u : LeftInfWord A) (m : ℕ) : List A :=
  List.ofFn fun i : Fin m ↦ u ⟨-(m : ℤ) + i.1, by omega⟩
@[simp, grind =] theorem length_leftSuffix (u : LeftInfWord A) (m : ℕ) :
    (leftSuffix u m).length = m := by simp [leftSuffix]
@[simp, grind =] theorem leftSuffix_zero (u : LeftInfWord A) : leftSuffix u 0 = [] := rfl
@[simp, grind =] theorem leftSuffix_one (u : LeftInfWord A) :
    leftSuffix u 1 = [u ⟨-1, by omega⟩] := by simp [leftSuffix]
theorem leftSuffix_eq_reverse_infPrefix (u : LeftInfWord A) (m : ℕ) :
    leftSuffix u m = (List.infPrefix (revLeft u) m).reverse := by
  refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
  rw [length_leftSuffix] at hj₁
  simp only [leftSuffix, List.getElem_ofFn, List.getElem_reverse, List.length_infPrefix,
    List.getElem_infPrefix, revLeft]
  refine congrArg u (Subtype.ext ?_)
  dsimp only; omega

/-- Contiguous slice `u_{[lo, hi]}` of a left-infinite word for `hi < 0` (`[]` if `lo > hi`). -/
def leftInterval (u : LeftInfWord A) (lo hi : ℤ) (hhi : hi < 0) : List A :=
  if _ : lo ≤ hi then List.ofFn fun i : Fin (hi - lo + 1).toNat ↦ u ⟨lo + i.1, by omega⟩ else []
theorem leftInterval_neg_eq_take_leftSuffix (u : LeftInfWord A) (M : ℕ) {n : ℤ}
    (hn : n ≤ -1) (hMn : -(M : ℤ) ≤ n) :
    leftInterval u (-(M : ℤ)) (n - 1) (by omega) =
      (leftSuffix u M).take ((M : ℤ) + n).toNat := by
  rw [leftInterval]; split_ifs with hle
  · refine List.ext_getElem (by simp; omega) fun j hj₁ _ ↦ ?_
    simp only [List.length_ofFn] at hj₁
    simp only [List.getElem_ofFn, List.getElem_take, leftSuffix]
  · simp [show ((M : ℤ) + n).toNat = 0 by omega]
@[simp] theorem length_leftInterval_neg (u : LeftInfWord A) (M : ℕ) {n : ℤ}
    (hn : n ≤ -1) (hMn : -(M : ℤ) ≤ n) :
    (leftInterval u (-(M : ℤ)) (n - 1) (by omega)).length = ((M : ℤ) + n).toNat := by
  rw [leftInterval_neg_eq_take_leftSuffix u M hn hMn, List.length_take, length_leftSuffix]; omega

/-- Action of `μ` on a left-infinite word `u : LeftInfWord A`. -/
noncomputable def expandLeftInf (μ : WordMorphism A) (u : LeftInfWord A) : LeftInfWord A :=
  unrevLeft (expandRightInf μ.reverse (revLeft u))
@[simp, grind =] theorem revLeft_expandLeftInf (μ : WordMorphism A) (u : LeftInfWord A) :
    revLeft (expandLeftInf μ u) = expandRightInf μ.reverse (revLeft u) := by simp [expandLeftInf]
@[simp, grind =] theorem expandLeftInf_id (u : LeftInfWord A) :
    expandLeftInf WordMorphism.id u = u := by
  have hid : (WordMorphism.id : WordMorphism A).reverse = WordMorphism.id := by ext a; rfl
  simp [expandLeftInf, hid]
theorem leftSuffix_expandLeftInf_expand (μ : WordMorphism A) (u : LeftInfWord A) (m : ℕ) :
    leftSuffix (expandLeftInf μ u) (μ.expand (leftSuffix u m)).length =
      μ.expand (leftSuffix u m) := by
  have hrev_exp : (μ.reverse.expand (List.infPrefix (revLeft u) m)).reverse =
      μ.expand (leftSuffix u m) := by
    have h1 := μ.expand_reverse (leftSuffix u m)
    rw [leftSuffix_eq_reverse_infPrefix, List.reverse_reverse] at h1
    simpa [leftSuffix_eq_reverse_infPrefix] using congrArg List.reverse h1
  have hlen : (μ.expand (leftSuffix u m)).length =
      (μ.reverse.expand (List.infPrefix (revLeft u) m)).length := by
    rw [← hrev_exp, List.length_reverse]
  rw [leftSuffix_eq_reverse_infPrefix, revLeft_expandLeftInf, hlen,
    infPrefix_expandRightInf_expand, hrev_exp]
theorem IsNonerasing.eq_expandLeftInf_iff {μ : WordMorphism A} (hμ : IsNonerasing μ)
    {u v : LeftInfWord A} :
    v = expandLeftInf μ u ↔
      ∀ m : ℕ, leftSuffix v (μ.expand (leftSuffix u m)).length = μ.expand (leftSuffix u m) := by
  refine ⟨fun h m ↦ h ▸ leftSuffix_expandLeftInf_expand μ u m, fun hv ↦ ?_⟩
  have hrev : revLeft v = expandRightInf μ.reverse (revLeft u) := by
    refine hμ.reverse.eq_expandRightInf_iff.2 fun m ↦ ?_
    have h1 : μ.reverse.expand (List.infPrefix (revLeft u) m) =
        (μ.expand (leftSuffix u m)).reverse := by
      have h0 := μ.expand_reverse (leftSuffix u m)
      rw [leftSuffix_eq_reverse_infPrefix, List.reverse_reverse] at h0
      rw [h0, ← leftSuffix_eq_reverse_infPrefix]
    have hlen : (μ.expand (leftSuffix u m)).length =
        (μ.reverse.expand (List.infPrefix (revLeft u) m)).length := by rw [h1, List.length_reverse]
    have hm := congrArg List.reverse (hv m)
    rw [hlen, leftSuffix_eq_reverse_infPrefix, List.reverse_reverse] at hm
    exact hm.trans h1.symm
  calc v = unrevLeft (revLeft v) := (unrevLeft_revLeft v).symm
    _ = expandLeftInf μ u := congrArg unrevLeft hrev
theorem IsNonerasing.iterate_expandLeftInf {μ : WordMorphism A} (hμ : IsNonerasing μ) (k : ℕ)
    (u : LeftInfWord A) : (expandLeftInf μ)^[k] u = expandLeftInf (μ.pow k) u := by
  induction k with
  | zero => simp [WordMorphism.pow_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, μ.pow_succ]
    simp only [expandLeftInf, revLeft_unrevLeft,
      ← hμ.reverse.expandRightInf_comp (hμ.pow k).reverse]
    congr 2; apply WordMorphism.ext; funext a; simp [WordMorphism.expand_reverse]
/-- Right-infinite half `n ↦ u(n)` of a two-sided word `u : ℤ → A`. -/
def rightHalf (u : ℤ → A) (n : ℕ) : A := u n
/-- Left-infinite half `i ↦ u(i)` (`i < 0`) of a two-sided word `u : ℤ → A`. -/
def leftHalf (u : ℤ → A) : LeftInfWord A := fun i ↦ u i.1
/-- Glue a left-infinite word `uL` and right-infinite word `uR` into a two-sided word `ℤ → A`. -/
def ofHalves (uL : LeftInfWord A) (uR : ℕ → A) (i : ℤ) : A :=
  if h : 0 ≤ i then uR i.toNat else uL ⟨i, by omega⟩
@[simp, grind =] theorem rightHalf_ofHalves (uL : LeftInfWord A) (uR : ℕ → A) :
    rightHalf (ofHalves uL uR) = uR := by funext n; simp [rightHalf, ofHalves]
@[simp, grind =] theorem leftHalf_ofHalves (uL : LeftInfWord A) (uR : ℕ → A) :
    leftHalf (ofHalves uL uR) = uL := by
  funext ⟨i, hi⟩; simp [leftHalf, ofHalves, show ¬ (0 ≤ i) by omega]
@[simp, grind =] theorem ofHalves_leftHalf_rightHalf (u : ℤ → A) :
    ofHalves (leftHalf u) (rightHalf u) = u := by
  funext i; by_cases hi : 0 ≤ i
  · simp [ofHalves, hi, rightHalf, Int.toNat_of_nonneg hi]
  · simp [ofHalves, hi, leftHalf]

/-- Action of `μ` on a two-sided word `u : ℤ → A`. -/
noncomputable def expandTwoSided (μ : WordMorphism A) (u : ℤ → A) : ℤ → A :=
  ofHalves (expandLeftInf μ (leftHalf u)) (expandRightInf μ (rightHalf u))
@[simp, grind =] theorem rightHalf_expandTwoSided (μ : WordMorphism A) (u : ℤ → A) :
    rightHalf (expandTwoSided μ u) = expandRightInf μ (rightHalf u) := by simp [expandTwoSided]
@[simp, grind =] theorem leftHalf_expandTwoSided (μ : WordMorphism A) (u : ℤ → A) :
    leftHalf (expandTwoSided μ u) = expandLeftInf μ (leftHalf u) := by simp [expandTwoSided]
theorem rightHalf_iterate_expandTwoSided (μ : WordMorphism A) (k : ℕ) (u : ℤ → A) :
    rightHalf ((expandTwoSided μ)^[k] u) = (expandRightInf μ)^[k] (rightHalf u) := by
  induction k with | zero => rfl | succ _ ih => simp [Function.iterate_succ_apply', ih]
theorem leftHalf_iterate_expandTwoSided (μ : WordMorphism A) (k : ℕ) (u : ℤ → A) :
    leftHalf ((expandTwoSided μ)^[k] u) = (expandLeftInf μ)^[k] (leftHalf u) := by
  induction k with | zero => rfl | succ _ ih => simp [Function.iterate_succ_apply', ih]
theorem IsNonerasing.iterate_expandTwoSided {μ : WordMorphism A} (hμ : IsNonerasing μ) (k : ℕ)
    (u : ℤ → A) : (expandTwoSided μ)^[k] u = expandTwoSided (μ.pow k) u := by
  rw [← ofHalves_leftHalf_rightHalf ((expandTwoSided μ)^[k] u),
    leftHalf_iterate_expandTwoSided, rightHalf_iterate_expandTwoSided,
    hμ.iterate_expandLeftInf, hμ.iterate_expandRightInf, expandTwoSided]
/-- `u : ℕ → A` is a right periodic point of `μ` of period `p ≥ 1` if `μ^p(u) = u`. -/
def IsRightPeriodicPt (μ : WordMorphism A) (p : ℕ) (u : ℕ → A) : Prop :=
  1 ≤ p ∧ (expandRightInf μ)^[p] u = u
theorem isRightPeriodicPt_def (μ : WordMorphism A) (p : ℕ) (u : ℕ → A) :
    IsRightPeriodicPt μ p u = (1 ≤ p ∧ (expandRightInf μ)^[p] u = u) := rfl
@[simp, grind =] theorem isRightPeriodicPt_iff {μ : WordMorphism A} {p : ℕ} {u : ℕ → A} :
    IsRightPeriodicPt μ p u ↔ 1 ≤ p ∧ (expandRightInf μ)^[p] u = u := Iff.rfl
/-- `u : ℕ → A` is a right fixed point of `μ` if `μ(u) = u`. -/
def IsRightFixedPt (μ : WordMorphism A) (u : ℕ → A) : Prop := expandRightInf μ u = u
theorem isRightFixedPt_def (μ : WordMorphism A) (u : ℕ → A) :
    IsRightFixedPt μ u = (expandRightInf μ u = u) := rfl
@[simp, grind =] theorem isRightFixedPt_iff {μ : WordMorphism A} {u : ℕ → A} :
    IsRightFixedPt μ u ↔ expandRightInf μ u = u := Iff.rfl
theorem isRightFixedPt_iff_isRightPeriodicPt_one {μ : WordMorphism A} {u : ℕ → A} :
    IsRightFixedPt μ u ↔ IsRightPeriodicPt μ 1 u := by simp [IsRightFixedPt, IsRightPeriodicPt]
/-- The set `Per(μ)` of right-infinite periodic points of `μ`. -/
def PerRight (μ : WordMorphism A) : Set (ℕ → A) := {u | ∃ p : ℕ, IsRightPeriodicPt μ p u}
/-- `u : LeftInfWord A` is a left periodic point of `μ` of period `p ≥ 1` if `μ^p(u) = u`. -/
def IsLeftPeriodicPt (μ : WordMorphism A) (p : ℕ) (u : LeftInfWord A) : Prop :=
  1 ≤ p ∧ (expandLeftInf μ)^[p] u = u
theorem isLeftPeriodicPt_def (μ : WordMorphism A) (p : ℕ) (u : LeftInfWord A) :
    IsLeftPeriodicPt μ p u = (1 ≤ p ∧ (expandLeftInf μ)^[p] u = u) := rfl
@[simp, grind =] theorem isLeftPeriodicPt_iff {μ : WordMorphism A} {p : ℕ} {u : LeftInfWord A} :
    IsLeftPeriodicPt μ p u ↔ 1 ≤ p ∧ (expandLeftInf μ)^[p] u = u := Iff.rfl
/-- `u : LeftInfWord A` is a left fixed point of `μ` if `μ(u) = u`. -/
def IsLeftFixedPt (μ : WordMorphism A) (u : LeftInfWord A) : Prop := expandLeftInf μ u = u
theorem isLeftFixedPt_def (μ : WordMorphism A) (u : LeftInfWord A) :
    IsLeftFixedPt μ u = (expandLeftInf μ u = u) := rfl
/-- The set of left-infinite periodic points of `μ`. -/
def PerLeft (μ : WordMorphism A) : Set (LeftInfWord A) := {u | ∃ p : ℕ, IsLeftPeriodicPt μ p u}
/-- `u : ℤ → A` is a two-sided periodic point of `μ` of period `p ≥ 1` if `μ^p(u) = u`. -/
def IsTwoSidedPeriodicPt (μ : WordMorphism A) (p : ℕ) (u : ℤ → A) : Prop :=
  1 ≤ p ∧ (expandTwoSided μ)^[p] u = u
theorem isTwoSidedPeriodicPt_def (μ : WordMorphism A) (p : ℕ) (u : ℤ → A) :
    IsTwoSidedPeriodicPt μ p u = (1 ≤ p ∧ (expandTwoSided μ)^[p] u = u) := rfl
@[simp, grind =]
theorem isTwoSidedPeriodicPt_iff_halves {μ : WordMorphism A} {p : ℕ} {u : ℤ → A} :
    IsTwoSidedPeriodicPt μ p u ↔
      IsLeftPeriodicPt μ p (leftHalf u) ∧ IsRightPeriodicPt μ p (rightHalf u) := by
  refine ⟨fun ⟨hp, hu⟩ ↦ ⟨⟨hp, ?_⟩, ⟨hp, ?_⟩⟩, fun ⟨⟨hp, hL⟩, ⟨_, hR⟩⟩ ↦ ⟨hp, ?_⟩⟩
  · rw [← leftHalf_iterate_expandTwoSided, hu]
  · rw [← rightHalf_iterate_expandTwoSided, hu]
  · rw [← ofHalves_leftHalf_rightHalf ((expandTwoSided μ)^[p] u),
      leftHalf_iterate_expandTwoSided, rightHalf_iterate_expandTwoSided, hL, hR,
      ofHalves_leftHalf_rightHalf]
/-- `u : ℤ → A` is a two-sided fixed point of `μ` if `μ(u) = u`. -/
def IsTwoSidedFixedPt (μ : WordMorphism A) (u : ℤ → A) : Prop := expandTwoSided μ u = u
/-- The set `Per(μ)` of two-sided periodic points of `μ`. -/
def PerTwoSided (μ : WordMorphism A) : Set (ℤ → A) := {u | ∃ p : ℕ, IsTwoSidedPeriodicPt μ p u}

/-- `u : ℤ → A` has growing seed `b | a` if `u(-1) = b`, `u(0) = a`, and `b, a` are growing. -/
def IsGrowingSeed (μ : WordMorphism A) (u : ℤ → A) (b a : A) : Prop :=
  u (-1) = b ∧ u 0 = a ∧ IsGrowingLetter μ b ∧ IsGrowingLetter μ a
theorem isGrowingSeed_def (μ : WordMorphism A) (u : ℤ → A) (b a : A) :
    IsGrowingSeed μ u b a =
      (u (-1) = b ∧ u 0 = a ∧ IsGrowingLetter μ b ∧ IsGrowingLetter μ a) := rfl

private lemma iterate_mul_eq_self {X : Type*} {f : X → X} {p : ℕ} {x : X} (hx : f^[p] x = x)
    (m : ℕ) : f^[m * p] x = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hx, ih]

private lemma iterate_eq_of_modEq {X : Type*} {f : X → X} {p : ℕ} {x : X} (hx : f^[p] x = x)
    {k r : ℕ} (hkr : k ≡ r [MOD p]) : f^[k] x = f^[r] x := by
  have hmod : ∀ n : ℕ, f^[n] x = f^[n % p] x := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n p, Nat.mul_comm p (n / p), Nat.add_comm]
    rw [Function.iterate_add_apply, iterate_mul_eq_self hx]
  rw [hmod k, hmod r, hkr]
theorem IsRightPeriodicPt.iterate_expandRightInf {μ : WordMorphism A} {p : ℕ} {u : ℕ → A}
    (hu : IsRightPeriodicPt μ p u) (r : ℕ) :
    IsRightPeriodicPt μ p ((expandRightInf μ)^[r] u) :=
  ⟨hu.1, by rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hu.2]⟩
theorem IsRightPeriodicPt.infPrefix_iterWord_of_modEq {μ : WordMorphism A} (hμ : IsNonerasing μ)
    {p : ℕ} {u : ℕ → A} (hu : IsRightPeriodicPt μ p u) {a : A} (hu0 : u 0 = a) {k r : ℕ}
    (hkr : k ≡ r [MOD p]) :
    List.infPrefix ((expandRightInf μ)^[r] u) (μ.iterWord a k).length = μ.iterWord a k := by
  rw [← iterate_eq_of_modEq hu.2 hkr, hμ.iterate_expandRightInf]
  simpa [WordMorphism.iterWord_def, hu0] using infPrefix_expandRightInf_expand (μ.pow k) u 1
theorem IsRightPeriodicPt.singleton_prefix_iterWord {μ : WordMorphism A} (hμ : IsNonerasing μ)
    {p : ℕ} {u : ℕ → A} (hu : IsRightPeriodicPt μ p u) {a : A} (hu0 : u 0 = a) :
    [a] <+: μ.iterWord a p := by
  have hpref : List.infPrefix u 1 <+: List.infPrefix u (μ.iterWord a p).length :=
    List.infPrefix_prefix_of_le (hμ.length_iterWord_pos a p)
  have h0 := hu.infPrefix_iterWord_of_modEq hμ hu0 (by simp [Nat.ModEq] : p ≡ 0 [MOD p])
  simp only [Function.iterate_zero_apply] at h0; rw [h0] at hpref; simpa [hu0] using hpref
theorem IsRightPeriodicPt.eq_of_eq_zero {μ : WordMorphism A} (hμ : IsNonerasing μ) {a : A}
    (ha : IsGrowingLetter μ a) {p : ℕ} {u₁ u₂ : ℕ → A}
    (hu₁ : IsRightPeriodicPt μ p u₁) (hu₂ : IsRightPeriodicPt μ p u₂)
    (h₁ : u₁ 0 = a) (h₂ : u₂ 0 = a) : u₁ = u₂ := by
  funext j; obtain ⟨m, hm⟩ := (ha.pow hu₁.1).exists_gt j; rw [iterWord_pow] at hm
  have hmod : p * m ≡ 0 [MOD p] := by simp [Nat.ModEq]
  have hp₁ := hu₁.infPrefix_iterWord_of_modEq hμ h₁ hmod
  have hp₂ := hu₂.infPrefix_iterWord_of_modEq hμ h₂ hmod
  simp only [Function.iterate_zero_apply] at hp₁ hp₂
  have hget := congrArg (·[j]?) (hp₁.trans hp₂.symm)
  simp only [List.getElem?_infPrefix, hm, ↓reduceIte] at hget; exact Option.some.inj hget
theorem IsNonerasing.isRightFixedPt_fixedPoint {μ : WordMorphism A} (hμ : IsNonerasing μ) {a : A}
    (ha : μ.IsProlongable a) : IsRightFixedPt μ (μ.fixedPoint ha) := by
  funext j; obtain ⟨k, hk⟩ := ha.2 j
  have hk1 : j < (μ.iterWord a (k + 1)).length :=
    hk.trans_le (hμ.mono_length_iterWord a (Nat.le_succ k))
  have hexp : μ.expand (List.infPrefix (μ.fixedPoint ha) (μ.iterWord a k).length) =
      μ.iterWord a (k + 1) := by rw [μ.infPrefix_fixedPoint_iterWord ha k, ← μ.iterWord_succ]
  have hlt : j < (μ.expand (List.infPrefix (μ.fixedPoint ha) (μ.iterWord a k).length)).length := by
    rwa [hexp]
  have hget_eq : (μ.expand (List.infPrefix (μ.fixedPoint ha) (μ.iterWord a k).length))[j]'hlt =
      (μ.iterWord a (k + 1))[j]'hk1 := by simp only [hexp]
  rw [getElem_expandRightInf hlt, hget_eq, μ.getElem_iterWord_eq_fixedPoint ha (k + 1) hk1]
theorem IsNonerasing.exists_isRightPeriodicPt {μ : WordMorphism A} (hμ : IsNonerasing μ) {a : A}
    (ha : IsGrowingLetter μ a) {p : ℕ} (hp : 1 ≤ p) (hpref : [a] <+: μ.iterWord a p) :
    ∃ u : ℕ → A, IsRightPeriodicPt μ p u ∧ u 0 = a := by
  have hprol : (μ.pow p).IsProlongable a :=
    (hμ.pow p).isProlongable_iff.2
      ⟨by rwa [← WordMorphism.iterWord_eq_mapLetter_pow], ha.pow hp⟩
  refine ⟨(μ.pow p).fixedPoint hprol, ⟨hp, ?_⟩, WordMorphism.fixedPoint_zero hprol⟩
  rw [hμ.iterate_expandRightInf]; exact (hμ.pow p).isRightFixedPt_fixedPoint hprol
theorem IsLeftPeriodicPt.iterate_expandLeftInf {μ : WordMorphism A} {p : ℕ} {u : LeftInfWord A}
    (hu : IsLeftPeriodicPt μ p u) (r : ℕ) :
    IsLeftPeriodicPt μ p ((expandLeftInf μ)^[r] u) :=
  ⟨hu.1, by rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hu.2]⟩
theorem IsLeftPeriodicPt.leftSuffix_iterWord_of_modEq {μ : WordMorphism A} (hμ : IsNonerasing μ)
    {p : ℕ} {u : LeftInfWord A} (hu : IsLeftPeriodicPt μ p u) {b : A}
    (hub : u ⟨-1, by omega⟩ = b) {k r : ℕ} (hkr : k ≡ r [MOD p]) :
    leftSuffix ((expandLeftInf μ)^[r] u) (μ.iterWord b k).length = μ.iterWord b k := by
  rw [← iterate_eq_of_modEq hu.2 hkr, hμ.iterate_expandLeftInf]
  simpa [WordMorphism.iterWord_def, hub] using leftSuffix_expandLeftInf_expand (μ.pow k) u 1
theorem IsLeftPeriodicPt.singleton_suffix_iterWord {μ : WordMorphism A} (hμ : IsNonerasing μ)
    {p : ℕ} {u : LeftInfWord A} (hu : IsLeftPeriodicPt μ p u) {b : A}
    (hub : u ⟨-1, by omega⟩ = b) : [b] <:+ μ.iterWord b p := by
  have hsuff := hu.leftSuffix_iterWord_of_modEq hμ hub (by simp [Nat.ModEq] : p ≡ 0 [MOD p])
  simp only [Function.iterate_zero_apply] at hsuff
  have hsuff' := List.reverse_suffix.2
    (List.infPrefix_prefix_of_le (hμ.length_iterWord_pos b p) (w := revLeft u))
  have h1 : (List.infPrefix (revLeft u) 1).reverse = [b] := by simp [revLeft, hub]
  rwa [h1, ← leftSuffix_eq_reverse_infPrefix, hsuff] at hsuff'
theorem IsLeftPeriodicPt.eq_of_eq_neg_one {μ : WordMorphism A} (hμ : IsNonerasing μ) {b : A}
    (hb : IsGrowingLetter μ b) {p : ℕ} {u₁ u₂ : LeftInfWord A}
    (hu₁ : IsLeftPeriodicPt μ p u₁) (hu₂ : IsLeftPeriodicPt μ p u₂)
    (h₁ : u₁ ⟨-1, by omega⟩ = b) (h₂ : u₂ ⟨-1, by omega⟩ = b) : u₁ = u₂ := by
  have hrev_per : ∀ u : LeftInfWord A, IsLeftPeriodicPt μ p u →
      IsRightPeriodicPt μ.reverse p (revLeft u) := fun u hu ↦
    ⟨hu.1, by rw [hμ.reverse.iterate_expandRightInf, ← reverse_pow, ← revLeft_expandLeftInf,
      ← hμ.iterate_expandLeftInf, hu.2]⟩
  have heq := (hrev_per u₁ hu₁).eq_of_eq_zero hμ.reverse (isGrowingLetter_reverse_iff.2 hb)
    (hrev_per u₂ hu₂) (by simpa [revLeft] using h₁) (by simpa [revLeft] using h₂)
  calc u₁ = unrevLeft (revLeft u₁) := (unrevLeft_revLeft u₁).symm
    _ = unrevLeft (revLeft u₂) := congrArg unrevLeft heq
    _ = u₂ := unrevLeft_revLeft u₂
theorem IsNonerasing.exists_isLeftPeriodicPt {μ : WordMorphism A} (hμ : IsNonerasing μ) {b : A}
    (hb : IsGrowingLetter μ b) {p : ℕ} (hp : 1 ≤ p) (hsuff : [b] <:+ μ.iterWord b p) :
    ∃ u : LeftInfWord A, IsLeftPeriodicPt μ p u ∧ u ⟨-1, by omega⟩ = b := by
  have hpref : [b] <+: μ.reverse.iterWord b p := by
    have hrev := μ.expand_pow_reverse p [b]
    simp only [List.reverse_singleton, ← WordMorphism.iterWord_def] at hrev
    rw [hrev, ← List.reverse_singleton (a := b)]
    exact List.reverse_prefix.2 hsuff
  obtain ⟨w, ⟨_, hw_fix⟩, hw0⟩ :=
    hμ.reverse.exists_isRightPeriodicPt (isGrowingLetter_reverse_iff.2 hb) hp hpref
  refine ⟨unrevLeft w, ⟨hp, ?_⟩, by simpa [unrevLeft] using hw0⟩
  rw [hμ.iterate_expandLeftInf]
  have hrev_w : expandRightInf (μ.pow p).reverse w = w := by
    rw [reverse_pow, ← hμ.reverse.iterate_expandRightInf]; exact hw_fix
  have hrev_w' : expandRightInf (μ.reverse.pow p) w = w := by simpa [reverse_pow] using hrev_w
  simp only [expandLeftInf, revLeft_unrevLeft, reverse_pow]
  exact congrArg unrevLeft hrev_w'
theorem IsTwoSidedPeriodicPt.eq_of_isGrowingSeed {μ : WordMorphism A} (hμ : IsNonerasing μ)
    {b a : A} {p : ℕ} {u₁ u₂ : ℤ → A}
    (hu₁ : IsTwoSidedPeriodicPt μ p u₁) (hu₂ : IsTwoSidedPeriodicPt μ p u₂)
    (hseed : IsGrowingSeed μ u₁ b a) (hb₂ : u₂ (-1) = b) (ha₂ : u₂ 0 = a) : u₁ = u₂ := by
  obtain ⟨hb₁, ha₁, hb_grow, ha_grow⟩ := hseed
  obtain ⟨hL₁, hR₁⟩ := isTwoSidedPeriodicPt_iff_halves.1 hu₁
  obtain ⟨hL₂, hR₂⟩ := isTwoSidedPeriodicPt_iff_halves.1 hu₂
  rw [← ofHalves_leftHalf_rightHalf u₁, ← ofHalves_leftHalf_rightHalf u₂,
    hL₁.eq_of_eq_neg_one hμ hb_grow hL₂ hb₁ hb₂, hR₁.eq_of_eq_zero hμ ha_grow hR₂ ha₁ ha₂]

end InfiniteWords

/-! ### 4. Admissible Sequences and Dumont–Thomas Prefix Decomposition -/

section Admissible

variable {A : Type*}

/-- A sequence `[(m₀, a₀), ..., (m_{k-1}, a_{k-1})]` is admissible with respect to `μ` if
`m_{i-1} a_{i-1} <+: μ(a_i)` for every `1 ≤ i < k`. -/
def IsAdmissible (μ : WordMorphism A) (seq : List (List A × A)) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < seq.length) → seq[i].1 ++ [seq[i].2] <+: μ.mapLetter seq[i + 1].2
theorem isAdmissible_def (μ : WordMorphism A) (seq : List (List A × A)) :
    IsAdmissible μ seq =
      (∀ i : ℕ, (hi : i + 1 < seq.length) →
        seq[i].1 ++ [seq[i].2] <+: μ.mapLetter seq[i + 1].2) := rfl
@[simp] theorem isAdmissible_nil (μ : WordMorphism A) :
    IsAdmissible μ [] := fun _ hi ↦ by simp at hi
@[simp] theorem isAdmissible_singleton (μ : WordMorphism A) (p : List A × A) :
    IsAdmissible μ [p] := fun _ hi ↦ by simp at hi

/-- The starting letter `a₀` of a nonempty admissible sequence (`a` if `seq = []`). -/
def admissibleHeadLetter (a : A) : List (List A × A) → A | [] => a | p :: _ => p.2
@[simp, grind =] theorem admissibleHeadLetter_nil (a : A) : admissibleHeadLetter a [] = a := rfl
@[simp, grind =] theorem admissibleHeadLetter_cons (a : A) (p : List A × A)
    (rest : List (List A × A)) : admissibleHeadLetter a (p :: rest) = p.2 := rfl

/-- The top prefix word `m_{k-1}` of a nonempty sequence (`[]` if `seq = []`). -/
def admissibleTopWord : List (List A × A) → List A
  | [] => [] | [p] => p.1 | _ :: q :: rest => admissibleTopWord (q :: rest)
@[simp, grind =] theorem admissibleTopWord_nil :
    (admissibleTopWord : List (List A × A) → List A) [] = [] := rfl
@[simp, grind =] theorem admissibleTopWord_singleton (p : List A × A) :
    admissibleTopWord [p] = p.1 := rfl
@[simp, grind =] theorem admissibleTopWord_cons_cons (p q : List A × A)
    (rest : List (List A × A)) :
    admissibleTopWord (p :: q :: rest) = admissibleTopWord (q :: rest) := rfl
@[simp, grind =] theorem admissibleTopWord_append_singleton (seq : List (List A × A))
    (p : List A × A) : admissibleTopWord (seq ++ [p]) = p.1 := by
  induction seq with
  | nil => simp
  | cons q rest ih => cases rest with | nil => simp | cons r rs => simpa using ih
theorem ne_nil_of_admissibleTopWord_ne_nil {seq : List (List A × A)}
    (h : admissibleTopWord seq ≠ []) : seq ≠ [] := fun hnil ↦ h (hnil ▸ rfl)

/-- A sequence `seq` is `a`-admissible with respect to `μ` if it is admissible and (when nonempty)
`m_{k-1} a_{k-1} <+: μ(a)`. -/
def IsLetterAdmissible (μ : WordMorphism A) (a : A) : List (List A × A) → Prop
  | [] => True
  | (m₀, a₀) :: rest =>
    m₀ ++ [a₀] <+: μ.mapLetter (admissibleHeadLetter a rest) ∧ IsLetterAdmissible μ a rest
@[simp] theorem isLetterAdmissible_nil (μ : WordMorphism A) (a : A) :
    IsLetterAdmissible μ a [] := trivial
@[simp, grind =] theorem isLetterAdmissible_cons (μ : WordMorphism A) (a : A) (p : List A × A)
    (rest : List (List A × A)) :
    IsLetterAdmissible μ a (p :: rest) ↔
      p.1 ++ [p.2] <+: μ.mapLetter (admissibleHeadLetter a rest) ∧
        IsLetterAdmissible μ a rest := Iff.rfl
@[simp, grind =] theorem isLetterAdmissible_append_singleton (μ : WordMorphism A) (a : A)
    (seq : List (List A × A)) (m : List A) (b : A) :
    IsLetterAdmissible μ a (seq ++ [(m, b)]) ↔
      m ++ [b] <+: μ.mapLetter a ∧ IsLetterAdmissible μ b seq := by
  induction seq with
  | nil => simp
  | cons p rest ih =>
    cases rest with
    | nil => simp [and_comm]
    | cons q rs =>
      simp only [List.cons_append, isLetterAdmissible_cons, admissibleHeadLetter_cons] at ih ⊢
      rw [ih]; tauto
theorem isLetterAdmissible_iff_isAdmissible {μ : WordMorphism A} {a : A}
    {seq : List (List A × A)} :
    IsLetterAdmissible μ a seq ↔
      IsAdmissible μ seq ∧
        ∀ (h : seq ≠ []), (seq.getLast h).1 ++ [(seq.getLast h).2] <+: μ.mapLetter a := by
  induction seq with
  | nil => simp
  | cons p rest ih =>
    cases rest with
    | nil => simp
    | cons q rs =>
      have hcons : IsAdmissible μ (p :: q :: rs) ↔
          p.1 ++ [p.2] <+: μ.mapLetter q.2 ∧ IsAdmissible μ (q :: rs) := by
        refine ⟨fun h ↦ ⟨by simpa using h 0 (by simp), fun i hi ↦ ?_⟩, fun ⟨h0, hrest⟩ i hi ↦ ?_⟩
        · have h1 := h (i + 1) (by simp at hi ⊢; omega)
          simpa only [List.getElem_cons_succ] using h1
        · cases i with | zero => simpa using h0 | succ j => exact hrest j (by simp at hi ⊢; omega)
      rw [isLetterAdmissible_cons, admissibleHeadLetter_cons, ih, hcons]
      simp only [List.getLast_cons (List.cons_ne_nil q rs)]; tauto
theorem IsLetterAdmissible.isAdmissible {μ : WordMorphism A} {a : A}
    {seq : List (List A × A)} (h : IsLetterAdmissible μ a seq) : IsAdmissible μ seq :=
  (isLetterAdmissible_iff_isAdmissible.1 h).1

/-- Concatenation `μ^{k-1}(m_{k-1}) ⋯ μ^0(m_0)` for `[(m_0, a_0), ..., (m_{k-1}, a_{k-1})]`. -/
def admissibleEval (μ : WordMorphism A) : List (List A × A) → List A
  | [] => [] | (m, _) :: rest => μ.expand (admissibleEval μ rest) ++ m
@[simp, grind =] theorem admissibleEval_nil (μ : WordMorphism A) : admissibleEval μ [] = [] := rfl
@[simp, grind =] theorem admissibleEval_cons (μ : WordMorphism A) (p : List A × A)
    (rest : List (List A × A)) :
    admissibleEval μ (p :: rest) = μ.expand (admissibleEval μ rest) ++ p.1 := rfl
@[simp, grind =] theorem admissibleEval_append_singleton (μ : WordMorphism A)
    (seq : List (List A × A)) (p : List A × A) :
    admissibleEval μ (seq ++ [p]) = (μ.pow seq.length).expand p.1 ++ admissibleEval μ seq := by
  induction seq with
  | nil => simp [WordMorphism.pow_zero]
  | cons q rest ih =>
    simp only [List.cons_append, admissibleEval_cons, ih, WordMorphism.expand_append,
      List.length_cons, μ.pow_succ, WordMorphism.expand_comp, List.append_assoc]

private lemma length_expand_admissibleEval (μ : WordMorphism A) (seq : List (List A × A)) :
    ∀ ψ : WordMorphism A, (ψ.expand (admissibleEval μ seq)).length =
      ∑ i : Fin seq.length, (ψ.expand ((μ.pow i.1).expand (seq[i.1]).1)).length := by
  induction seq with
  | nil => intro _; simp
  | cons p rest ih =>
    intro ψ
    have ih' := ih (ψ.comp μ)
    simp only [WordMorphism.expand_comp] at ih'
    rw [admissibleEval_cons, WordMorphism.expand_append, List.length_append, ih']
    symm
    change ∑ i : Fin (rest.length + 1), _ = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, WordMorphism.pow_zero,
      WordMorphism.expand_id, Fin.val_succ, List.getElem_cons_succ, μ.pow_succ,
      WordMorphism.expand_comp]
    omega
theorem admissibleEval_length_eq_sum (μ : WordMorphism A) (seq : List (List A × A)) :
    (admissibleEval μ seq).length =
      ∑ i : Fin seq.length, ((μ.pow i.1).expand (seq[i.1]).1).length := by
  simpa only [WordMorphism.expand_id] using length_expand_admissibleEval μ seq WordMorphism.id

/-- Edge-label digit word `[|m_{k-1}|, ..., |m_0|]`. -/
def admissibleDigits (seq : List (List A × A)) : List ℕ :=
  (seq.map (fun p ↦ p.1.length)).reverse
@[simp, grind =] theorem admissibleDigits_nil :
    (admissibleDigits : List (List A × A) → List ℕ) [] = [] := rfl
@[simp, grind =] theorem admissibleDigits_cons (p : List A × A) (rest : List (List A × A)) :
    admissibleDigits (p :: rest) = admissibleDigits rest ++ [p.1.length] := by
  simp [admissibleDigits]
@[simp, grind =] theorem admissibleDigits_append_singleton (seq : List (List A × A))
    (p : List A × A) : admissibleDigits (seq ++ [p]) = p.1.length :: admissibleDigits seq := by
  simp [admissibleDigits]
@[simp, grind =] theorem length_admissibleDigits (seq : List (List A × A)) :
    (admissibleDigits seq).length = seq.length := by simp [admissibleDigits]
theorem treeNode_admissibleDigits {μ : WordMorphism A} {a : A} {seq : List (List A × A)}
    (hseq : IsLetterAdmissible μ a seq) :
    treeNode μ a (admissibleDigits seq) = some (admissibleHeadLetter a seq) := by
  induction seq using List.reverseRecOn generalizing a with
  | nil => simp
  | append_singleton rest p ih =>
    obtain ⟨m, b⟩ := p; rw [isLetterAdmissible_append_singleton] at hseq
    obtain ⟨hpref, hrest⟩ := hseq
    have hidx : (μ.mapLetter a)[m.length]? = some b := by
      have hlen : m.length < (μ.mapLetter a).length := by
        have := hpref.length_le; simp at this; omega
      rw [List.getElem?_eq_getElem hlen]; congr 1
      simpa using (hpref.getElem (by simp : m.length < (m ++ [b]).length)).symm
    have hhead : admissibleHeadLetter a (rest ++ [(m, b)]) = admissibleHeadLetter b rest := by
      cases rest <;> simp
    rw [admissibleDigits_append_singleton, treeNode_cons, hidx, Option.bind_some, ih hrest, hhead]
theorem treeColumn_admissibleDigits {μ : WordMorphism A} {a : A} {seq : List (List A × A)}
    (hseq : IsLetterAdmissible μ a seq) :
    treeColumn μ a (admissibleDigits seq) = (admissibleEval μ seq).length := by
  induction seq using List.reverseRecOn generalizing a with
  | nil => simp
  | append_singleton rest p ih =>
    obtain ⟨m, b⟩ := p; rw [isLetterAdmissible_append_singleton] at hseq
    obtain ⟨hpref, hrest⟩ := hseq
    have htake : (μ.mapLetter a).take m.length = m := by
      rcases hpref with ⟨s, hs⟩; rw [← hs, List.append_assoc, List.take_left' rfl]
    have hidx : (μ.mapLetter a)[m.length]? = some b := by
      have hlen : m.length < (μ.mapLetter a).length := by
        have := hpref.length_le; simp at this; omega
      rw [List.getElem?_eq_getElem hlen]; congr 1
      simpa using (hpref.getElem (by simp : m.length < (m ++ [b]).length)).symm
    simp only [admissibleDigits_append_singleton, treeColumn_cons, length_admissibleDigits, htake,
      hidx, ih hrest, admissibleEval_append_singleton, List.length_append]
theorem admissibleEval_append_singleton_prefix_iterWord (μ : WordMorphism A) (a : A)
    (seq : List (List A × A)) (hseq : IsLetterAdmissible μ a seq) :
    admissibleEval μ seq ++ [admissibleHeadLetter a seq] <+: μ.iterWord a seq.length := by
  induction seq with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨m₀, a₀⟩ := p; rw [isLetterAdmissible_cons] at hseq; obtain ⟨hpref, hrest⟩ := hseq
    have hih := μ.expand_prefix_of_prefix (ih hrest)
    rw [WordMorphism.expand_append, WordMorphism.expand_singleton, ← μ.iterWord_succ] at hih
    have hcat : μ.expand (admissibleEval μ rest) ++ (m₀ ++ [a₀]) <+:
        μ.expand (admissibleEval μ rest) ++ μ.mapLetter (admissibleHeadLetter a rest) :=
      (List.prefix_append_right_inj _).2 hpref
    simpa [List.append_assoc] using hcat.trans hih
theorem admissibleEval_length_lt_iterWord (μ : WordMorphism A) (a : A)
    {seq : List (List A × A)} (hseq : IsLetterAdmissible μ a seq) :
    (admissibleEval μ seq).length < (μ.iterWord a seq.length).length := by
  have hle := (admissibleEval_append_singleton_prefix_iterWord μ a seq hseq).length_le
  simp only [List.length_append, List.length_singleton] at hle; omega

/-- Dumont–Thomas length bound: for any nonempty admissible sequence
`((m_i, a_i))_{i=0,...,k}` of length `k + 1`, `∑_{i=0}^k |μ^i(m_i)| < |μ^k(m_k a_k)|`. -/
theorem admissible_sum_length_lt (μ : WordMorphism A) {seq : List (List A × A)}
    (hseq : IsAdmissible μ seq) (hne : seq ≠ []) :
    ∑ i : Fin seq.length, ((μ.pow i.1).expand (seq[i.1]).1).length <
      ((μ.pow (seq.length - 1)).expand
        ((seq[seq.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)).1 ++
          [(seq[seq.length - 1]'(Nat.sub_lt
            (List.length_pos_of_ne_nil hne) Nat.one_pos)).2])).length := by
  rw [← admissibleEval_length_eq_sum]
  induction seq using List.reverseRecOn with
  | nil => contradiction
  | append_singleton init p _ =>
    obtain ⟨m_k, a_k⟩ := p
    have hadm : IsLetterAdmissible μ a_k init := by
      refine isLetterAdmissible_iff_isAdmissible.2 ⟨fun i hi ↦ ?_, fun hinit ↦ ?_⟩
      · have h0 := hseq i
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        have h1 : (init ++ [(m_k, a_k)])[i]'(by simp; omega) = init[i] :=
          List.getElem_append_left (by omega)
        have h2 : (init ++ [(m_k, a_k)])[i + 1]'(by simp; omega) = init[i + 1] :=
          List.getElem_append_left hi
        rwa [h1, h2] at h0
      · have h1 : init.length - 1 < init.length :=
          Nat.sub_lt (List.length_pos_of_ne_nil hinit) Nat.one_pos
        have h0 := hseq (init.length - 1)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        have hL : (init ++ [(m_k, a_k)])[init.length - 1]'(by rw [List.length_append]; omega) =
            init.getLast hinit := by
          rw [List.getLast_eq_getElem hinit]; exact List.getElem_append_left h1
        have hR : (init ++ [(m_k, a_k)])[init.length - 1 + 1]'(by
            simp only [List.length_append, List.length_singleton]; omega) = (m_k, a_k) := by
          rw [List.getElem_append_right (by omega : init.length ≤ init.length - 1 + 1)]
          simp [show init.length - 1 + 1 - init.length = 0 by omega]
        rwa [hL, hR] at h0
    have hlt := admissibleEval_length_lt_iterWord μ a_k hadm
    have helem : (init ++ [(m_k, a_k)])[(init ++ [(m_k, a_k)]).length - 1] = (m_k, a_k) := by simp
    simp only [admissibleEval_append_singleton, List.length_append, List.length_cons,
      List.length_nil, Nat.add_sub_cancel] at helem ⊢
    rw [helem, WordMorphism.expand_append, WordMorphism.expand_singleton,
      ← WordMorphism.iterWord_eq_mapLetter_pow, List.length_append]
    dsimp only; omega

private lemma exists_split_properPrefix_expand {μ : WordMorphism A} {w m : List A}
    (hpref : m <+: μ.expand w) (hne : m ≠ μ.expand w) :
    ∃ (p : List A) (b : A) (s : List A) (m₀ : List A) (a₀ : A),
      w = p ++ [b] ++ s ∧ m₀ ++ [a₀] <+: μ.mapLetter b ∧ m = μ.expand p ++ m₀ := by
  induction w generalizing m with
  | nil => rw [WordMorphism.expand_nil, List.prefix_nil] at hpref; exact absurd hpref hne
  | cons c w' ih =>
    rw [WordMorphism.expand_cons] at hpref hne
    by_cases hlt : m.length < (μ.mapLetter c).length
    · refine ⟨[], c, w', m, (μ.mapLetter c)[m.length], rfl, ?_, by simp⟩
      have htake_eq : (μ.mapLetter c).take m.length = m := by
        rcases hpref with ⟨q, hq⟩; have h1 := congrArg (List.take m.length) hq
        rw [List.take_left, List.take_append_of_le_length hlt.le] at h1; exact h1.symm
      have htake_succ : (μ.mapLetter c).take (m.length + 1) =
          m ++ [(μ.mapLetter c)[m.length]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, htake_eq]
      rw [← htake_succ]; exact List.take_prefix _ _
    · have hle : (μ.mapLetter c).length ≤ m.length := Nat.le_of_not_lt hlt
      rcases hpref with ⟨q, hq⟩
      have hdrop : m = μ.mapLetter c ++ m.drop (μ.mapLetter c).length := by
        have h1 := congrArg (List.take (μ.mapLetter c).length) hq
        rw [List.take_append_of_le_length hle, List.take_left] at h1
        conv_lhs => rw [← List.take_append_drop (μ.mapLetter c).length m, h1]
      have hpref' : m.drop (μ.mapLetter c).length <+: μ.expand w' :=
        ⟨q, List.append_cancel_left (by rwa [hdrop, List.append_assoc] at hq)⟩
      have hne' : m.drop (μ.mapLetter c).length ≠ μ.expand w' := fun heq ↦ hne (by rw [hdrop, heq])
      obtain ⟨p, b, s, m₀, a₀, hw', hm₀_pref, hm'⟩ := ih hpref' hne'
      exact ⟨c :: p, b, s, m₀, a₀, by simp [hw'], hm₀_pref,
        by rw [hdrop, hm', WordMorphism.expand_cons, List.append_assoc]⟩

private lemma unique_split_properPrefix_expand {μ : WordMorphism A}
    {w m p₁ p₂ s₁ s₂ m₁ m₂ : List A} {b₁ b₂ a₁ a₂ : A}
    (hw₁ : w = p₁ ++ [b₁] ++ s₁) (hw₂ : w = p₂ ++ [b₂] ++ s₂)
    (hpref₁ : m₁ ++ [a₁] <+: μ.mapLetter b₁) (hpref₂ : m₂ ++ [a₂] <+: μ.mapLetter b₂)
    (hm₁ : m = μ.expand p₁ ++ m₁) (hm₂ : m = μ.expand p₂ ++ m₂) :
    p₁ = p₂ ∧ b₁ = b₂ ∧ m₁ = m₂ ∧ a₁ = a₂ := by
  have hbound₁ : (μ.expand p₁).length ≤ m.length ∧
      m.length < (μ.expand (p₁ ++ [b₁])).length := by
    have := hpref₁.length_le
    simp only [hm₁, List.length_append, List.length_singleton, WordMorphism.expand_append,
      WordMorphism.expand_singleton] at this ⊢; omega
  have hbound₂ : (μ.expand p₂).length ≤ m.length ∧
      m.length < (μ.expand (p₂ ++ [b₂])).length := by
    have := hpref₂.length_le
    simp only [hm₂, List.length_append, List.length_singleton, WordMorphism.expand_append,
      WordMorphism.expand_singleton] at this ⊢; omega
  have hp_len : p₁.length = p₂.length := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpref_p : p₁ ++ [b₁] <+: p₂ := by
        have htake := congrArg (List.take (p₁.length + 1)) (hw₁.symm.trans hw₂)
        have hL : (p₁ ++ [b₁] ++ s₁).take (p₁.length + 1) = p₁ ++ [b₁] := by
          simpa using List.take_left' (show (p₁ ++ [b₁]).length = p₁.length + 1 by simp) (l₂ := s₁)
        have hR : (p₂ ++ [b₂] ++ s₂).take (p₁.length + 1) = p₂.take (p₁.length + 1) := by
          rw [List.append_assoc, List.take_append_of_le_length (by omega)]
        rw [hL, hR] at htake; rw [htake]; exact List.take_prefix (p₁.length + 1) p₂
      have hlen := (μ.expand_prefix_of_prefix hpref_p).length_le; omega
    · have hpref_p : p₂ ++ [b₂] <+: p₁ := by
        have htake := congrArg (List.take (p₂.length + 1)) (hw₂.symm.trans hw₁)
        have hL : (p₂ ++ [b₂] ++ s₂).take (p₂.length + 1) = p₂ ++ [b₂] := by
          simpa using List.take_left' (show (p₂ ++ [b₂]).length = p₂.length + 1 by simp) (l₂ := s₂)
        have hR : (p₁ ++ [b₁] ++ s₁).take (p₂.length + 1) = p₁.take (p₂.length + 1) := by
          rw [List.append_assoc, List.take_append_of_le_length (by omega)]
        rw [hL, hR] at htake; rw [htake]; exact List.take_prefix (p₂.length + 1) p₁
      have hlen := (μ.expand_prefix_of_prefix hpref_p).length_le; omega
  have hp_eq : p₁ = p₂ := by
    have htake := congrArg (List.take p₁.length) (hw₁.symm.trans hw₂)
    rw [List.append_assoc, List.take_left' rfl, List.append_assoc, hp_len,
      List.take_left' rfl] at htake
    exact htake
  subst hp_eq
  have hb_eq : b₁ = b₂ := by
    have hw' := hw₁.symm.trans hw₂
    rw [List.append_assoc, List.append_assoc] at hw'
    have hw'' := List.append_cancel_left hw'
    simp only [List.cons_append, List.cons.injEq] at hw''; exact hw''.1
  subst hb_eq
  have hm_eq : m₁ = m₂ := List.append_cancel_left (hm₁.symm.trans hm₂)
  subst hm_eq
  have ha_eq : a₁ = a₂ := by
    have hg₁ := hpref₁.getElem (by simp : m₁.length < (m₁ ++ [a₁]).length)
    have hg₂ := hpref₂.getElem (by simp : m₁.length < (m₁ ++ [a₂]).length)
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at hg₁ hg₂
    exact hg₁.trans hg₂.symm
  exact ⟨rfl, rfl, rfl, ha_eq⟩

/-- Dumont–Thomas prefix decomposition (general nonerasing version):
if `m` is a proper prefix of `μ^k(a)`, then there exists a unique `a`-admissible sequence `seq`
of length `k` with `admissibleEval μ seq = m`. -/
theorem IsNonerasing.existsUnique_letterAdmissible_of_properPrefix {μ : WordMorphism A}
    (_hμ : IsNonerasing μ) (k : ℕ) (a : A) {m : List A}
    (hpref : m <+: μ.iterWord a k) (hne : m ≠ μ.iterWord a k) :
    ∃! seq : List (List A × A),
      seq.length = k ∧ IsLetterAdmissible μ a seq ∧ admissibleEval μ seq = m := by
  induction k generalizing m with
  | zero =>
    rw [WordMorphism.iterWord_zero] at hpref hne
    have hm : m = [] := by
      rcases hpref with ⟨s, hs⟩
      cases m with
      | nil => rfl
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at hs
        rw [List.append_eq_nil_iff] at hs; exact absurd (hs.1 ▸ congrArg (x :: ·) hs.2.1) hne
    refine ⟨[], ⟨rfl, trivial, hm.symm⟩, fun seq ⟨hlen, _⟩ ↦ List.length_eq_zero_iff.1 hlen⟩
  | succ k ih =>
    rw [μ.iterWord_succ] at hpref hne
    obtain ⟨p, b, s, m₀, a₀, hw, hm₀, hm⟩ := exists_split_properPrefix_expand hpref hne
    have hp_pref : p <+: μ.iterWord a k := ⟨[b] ++ s, by rw [← List.append_assoc, hw]⟩
    have hp_ne : p ≠ μ.iterWord a k := fun heq ↦ by
      rw [heq] at hw; have hlen := congrArg List.length hw; simp at hlen
    obtain ⟨rest, ⟨hlen_r, hadm_r, heval_r⟩, huniq_r⟩ := ih hp_pref hp_ne
    have hb_head : admissibleHeadLetter a rest = b := by
      have hpr := admissibleEval_append_singleton_prefix_iterWord μ a rest hadm_r
      rw [heval_r, hlen_r, hw] at hpr
      have hget := hpr.getElem (by simp : p.length < (p ++ [admissibleHeadLetter a rest]).length)
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
        List.append_assoc, List.cons_append, List.nil_append] at hget
      exact hget
    refine ⟨(m₀, a₀) :: rest, ⟨by simp [hlen_r], ?_, ?_⟩, fun seq' ⟨hlen', hadm', heval'⟩ ↦ ?_⟩
    · rw [isLetterAdmissible_cons, hb_head]; exact ⟨hm₀, hadm_r⟩
    · rw [admissibleEval_cons, heval_r, hm]
    · cases seq' with
      | nil => simp at hlen'
      | cons q' rest' =>
        obtain ⟨m₀', a₀'⟩ := q'; rw [isLetterAdmissible_cons] at hadm'
        obtain ⟨hm₀', hadm_r'⟩ := hadm'
        have hlen_r' : rest'.length = k := by
          simp only [List.length_cons, Nat.succ.injEq] at hlen'; exact hlen'
        obtain ⟨s', hs'⟩ := admissibleEval_append_singleton_prefix_iterWord μ a rest' hadm_r'
        rw [hlen_r'] at hs'
        have hw' : μ.iterWord a k =
            (admissibleEval μ rest' ++ [admissibleHeadLetter a rest']) ++ s' := hs'.symm
        obtain ⟨hp_eq, _, hm0_eq, ha0_eq⟩ := unique_split_properPrefix_expand hw hw'
          hm₀ hm₀' hm heval'.symm
        subst hm0_eq ha0_eq
        have hrest_eq : rest' = rest := huniq_r rest' ⟨hlen_r', hadm_r', hp_eq.symm⟩
        subst hrest_eq; rfl

/-- For a substitution `μ`, if `m` is a proper prefix of `μ^k(a)`, there is a unique `a`-admissible
sequence `seq` of length `k` with `admissibleEval μ seq = m`. -/
theorem IsSubstitution.existsUnique_letterAdmissible_of_properPrefix
    {μ : WordMorphism A} (hμ : IsSubstitution μ) (k : ℕ) (a : A) {m : List A}
    (hpref : m <+: μ.iterWord a k) (hne : m ≠ μ.iterWord a k) :
    ∃! seq : List (List A × A),
      seq.length = k ∧ IsLetterAdmissible μ a seq ∧ admissibleEval μ seq = m :=
  hμ.isNonerasing.existsUnique_letterAdmissible_of_properPrefix k a hpref hne

/-- Dumont–Thomas unique numeration representation for prefixes of right-infinite fixed points:
given a substitution `μ`, a right-infinite fixed point `u` with growing seed `u 0 = a`, and
`n ≥ 1`, there exists a unique `a`-admissible sequence `seq` with `m_{k-1} ≠ ε` such that
`u_0 u_1 ⋯ u_{n-1} = μ^{k-1}(m_{k-1}) ⋯ μ^0(m_0)`. -/
theorem existsUnique_letterAdmissible_fixedPoint_prefix {μ : WordMorphism A}
    (hμ : IsSubstitution μ) {a : A} (ha : IsGrowingLetter μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) {n : ℕ} (hn : 1 ≤ n) :
    ∃! seq : List (List A × A),
      IsLetterAdmissible μ a seq ∧ admissibleTopWord seq ≠ [] ∧
        List.infPrefix u n = admissibleEval μ seq := by
  have hne := hμ.isNonerasing
  have hu1 : IsRightPeriodicPt μ 1 u := isRightFixedPt_iff_isRightPeriodicPt_one.1 hu
  have hsing : [a] <+: μ.iterWord a 1 := hu1.singleton_prefix_iterWord hne hu0
  have hstrict : StrictMono (fun k ↦ (μ.iterWord a k).length) := by
    simpa only [mul_one, add_zero] using
      hne.strictMono_length_iterWord_mul_add ha le_rfl (hsing.mem List.mem_cons_self) 0
  have hex : ∃ k : ℕ, n < (μ.iterWord a k).length := ha.exists_gt n
  let k : ℕ := Nat.find hex
  have hk_lt : n < (μ.iterWord a k).length := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have h0 := hk_lt; rw [hk0', WordMorphism.iterWord_zero, List.length_singleton] at h0; omega
  have hk_prev : (μ.iterWord a (k - 1)).length ≤ n := by
    by_contra hgt; have hmin := Nat.find_min' hex (Nat.lt_of_not_ge hgt); omega
  have hinf_k : ∀ m : ℕ, List.infPrefix u (μ.iterWord a m).length = μ.iterWord a m := fun m ↦ by
    simpa only [Function.iterate_zero_apply] using
      hu1.infPrefix_iterWord_of_modEq hne hu0 (Nat.modEq_one : m ≡ 0 [MOD 1])
  have hm_pref : List.infPrefix u n <+: μ.iterWord a k :=
    hinf_k k ▸ List.infPrefix_prefix_of_le hk_lt.le
  have hm_ne : List.infPrefix u n ≠ μ.iterWord a k := fun heq ↦ by
    have hlen := congrArg List.length heq; simp only [List.length_infPrefix] at hlen; omega
  obtain ⟨seq, ⟨hlen_seq, hadm_seq, heval_seq⟩, huniq_seq⟩ :=
    hμ.existsUnique_letterAdmissible_of_properPrefix k a hm_pref hm_ne
  have hseq_ne : seq ≠ [] := List.ne_nil_of_length_pos (by omega)
  have htop_ne : admissibleTopWord seq ≠ [] := by
    let init := seq.dropLast; let top := seq.getLast hseq_ne
    have hsplit : seq = init ++ [top] := (List.dropLast_append_getLast hseq_ne).symm
    rw [hsplit, admissibleTopWord_append_singleton]
    intro hm_nil
    rw [hsplit, isLetterAdmissible_append_singleton, hm_nil, List.nil_append] at hadm_seq
    obtain ⟨hsing_top, hadm_init⟩ := hadm_seq
    have ha_top_eq : top.2 = a := by
      have h1 := hsing_top.getElem (by simp : 0 < [top.2].length)
      have h2 := (by simpa [WordMorphism.iterWord_one] using hsing : [a] <+: μ.mapLetter a).getElem
        (by simp : 0 < [a].length)
      simp only [List.getElem_singleton] at h1 h2; exact h1.trans h2.symm
    have hlt_init := admissibleEval_length_lt_iterWord μ top.2 hadm_init
    rw [ha_top_eq] at hlt_init
    have hlen_init : init.length = k - 1 := by simp [init, hlen_seq]
    have heval_eq : List.infPrefix u n = admissibleEval μ init := by
      rw [← heval_seq, hsplit, admissibleEval_append_singleton, hm_nil, WordMorphism.expand_nil,
        List.nil_append]
    have hlen_n : (List.infPrefix u n).length = (admissibleEval μ init).length :=
      congrArg List.length heval_eq
    rw [List.length_infPrefix] at hlen_n
    rw [hlen_init] at hlt_init; omega
  refine ⟨seq, ⟨hadm_seq, htop_ne, heval_seq.symm⟩, fun seq' ⟨hadm', htop', heval'⟩ ↦ ?_⟩
  rcases lt_trichotomy seq'.length k with hlt | heq | hgt
  · exfalso
    have hlt1 := admissibleEval_length_lt_iterWord μ a hadm'
    have hle1 : (μ.iterWord a seq'.length).length ≤ (μ.iterWord a (k - 1)).length :=
      hstrict.monotone (by omega)
    have hlen' := congrArg List.length heval'; rw [List.length_infPrefix] at hlen'; omega
  · exact huniq_seq seq' ⟨heq, hadm', heval'.symm⟩
  · exfalso
    let d := seq'.length - k; let pad := List.replicate d (([] : List A), a)
    have hsing' : ([] : List A) ++ [a] <+: μ.mapLetter a := by
      simpa [WordMorphism.iterWord_one] using hsing
    have hpad_adm : IsLetterAdmissible μ a (seq ++ pad) := by
      have haux : ∀ m : ℕ, IsLetterAdmissible μ a (seq ++ List.replicate m ([], a)) := fun m ↦ by
        induction m with
        | zero => simpa using hadm_seq
        | succ m ihm =>
          rw [List.replicate_succ', ← List.append_assoc, isLetterAdmissible_append_singleton]
          exact ⟨hsing', ihm⟩
      exact haux d
    have hpad_eval : admissibleEval μ (seq ++ pad) = List.infPrefix u n := by
      have haux : ∀ m : ℕ, admissibleEval μ (seq ++ List.replicate m ([], a)) =
          admissibleEval μ seq := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.replicate_succ', ← List.append_assoc, admissibleEval_append_singleton,
            WordMorphism.expand_nil, List.nil_append, ihm]
      rw [haux d, heval_seq]
    have hpad_len : (seq ++ pad).length = seq'.length := by simp [pad, d, hlen_seq]; omega
    have hk'_lt : n < (μ.iterWord a seq'.length).length := hk_lt.trans (hstrict hgt)
    have hm_pref' : List.infPrefix u n <+: μ.iterWord a seq'.length :=
      hinf_k seq'.length ▸ List.infPrefix_prefix_of_le hk'_lt.le
    have hm_ne' : List.infPrefix u n ≠ μ.iterWord a seq'.length := fun heq ↦ by
      have hlen := congrArg List.length heq; simp only [List.length_infPrefix] at hlen; omega
    obtain ⟨_, _, huniq'⟩ :=
      hμ.existsUnique_letterAdmissible_of_properPrefix seq'.length a hm_pref' hm_ne'
    have heq_pad : seq' = seq ++ pad :=
      (huniq' seq' ⟨rfl, hadm', heval'.symm⟩).trans
        (huniq' (seq ++ pad) ⟨hpad_len, hpad_adm, hpad_eval⟩).symm
    have hpad_top : admissibleTopWord (seq ++ pad) = [] := by
      obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      dsimp only [pad]; rw [hd', List.replicate_succ', ← List.append_assoc,
        admissibleTopWord_append_singleton]
    exact htop' (by rw [heq_pad, hpad_top])

end Admissible

/-! ### 5. Benchmark Example: The Tribonacci Substitution -/

section TribonacciBenchmark

/-- The Tribonacci substitution `τ : 0 ↦ [0, 1]`, `1 ↦ [0, 2]`, `2 ↦ [0]` on `Fin 3`. -/
def tribonacciSubst : WordMorphism (Fin 3) :=
  ⟨fun | 0 => [0, 1] | 1 => [0, 2] | 2 => [0]⟩
@[simp, grind =]
theorem tribonacciSubst_mapLetter_zero : tribonacciSubst.mapLetter 0 = [0, 1] := rfl
@[simp, grind =] theorem tribonacciSubst_mapLetter_one : tribonacciSubst.mapLetter 1 = [0, 2] := rfl
@[simp, grind =] theorem tribonacciSubst_mapLetter_two : tribonacciSubst.mapLetter 2 = [0] := rfl
theorem isNonerasing_tribonacciSubst : IsNonerasing tribonacciSubst := by
  intro a; fin_cases a <;> decide
theorem isPrimitiveMorph_tribonacciSubst : IsPrimitiveMorph tribonacciSubst := by
  refine ⟨3, fun a b ↦ ?_⟩; fin_cases a <;> fin_cases b <;> decide
theorem isGrowingLetter_tribonacciSubst_zero : IsGrowingLetter tribonacciSubst 0 := by
  refine isNonerasing_tribonacciSubst.isGrowingLetter_iff.2 fun N ↦ ⟨N, ?_⟩
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : tribonacciSubst.iterWord 0 (N + 1) =
        tribonacciSubst.iterWord 0 N ++ tribonacciSubst.iterWord 1 N := by
      rw [iterWord_add, WordMorphism.iterWord_one, tribonacciSubst_mapLetter_zero]
      simp [WordMorphism.iterWord_def]
    have hpos := isNonerasing_tribonacciSubst.length_iterWord_pos 1 N
    rw [hsplit, List.length_append]; omega
theorem isSubstitution_tribonacciSubst : IsSubstitution tribonacciSubst :=
  ⟨inferInstance, isNonerasing_tribonacciSubst, 0, isGrowingLetter_tribonacciSubst_zero⟩
theorem isProlongable_tribonacciSubst_zero : tribonacciSubst.IsProlongable 0 :=
  isNonerasing_tribonacciSubst.isProlongable_iff.2
    ⟨⟨[1], rfl⟩, isGrowingLetter_tribonacciSubst_zero⟩
/-- The right-infinite Tribonacci fixed point starting at `0`. -/
noncomputable def tribonacciFixedPoint : ℕ → Fin 3 :=
  tribonacciSubst.fixedPoint isProlongable_tribonacciSubst_zero
theorem isRightFixedPt_tribonacciFixedPoint :
    IsRightFixedPt tribonacciSubst tribonacciFixedPoint :=
  isNonerasing_tribonacciSubst.isRightFixedPt_fixedPoint isProlongable_tribonacciSubst_zero
theorem tribonacciFixedPoint_zero : tribonacciFixedPoint 0 = 0 :=
  WordMorphism.fixedPoint_zero isProlongable_tribonacciSubst_zero
/-- Concrete check on the Tribonacci substitution: `[([], 0), ([], 0), ([0], 1)]` is
`0`-admissible, corresponds to path `[1, 0, 0]`, and evaluates to `[0, 1, 0, 2]`. -/
theorem tribonacci_example_four :
    IsLetterAdmissible tribonacciSubst 0 [([], 0), ([], 0), ([0], 1)] ∧
      admissibleDigits [([], (0 : Fin 3)), ([], 0), ([0], 1)] = [1, 0, 0] ∧
      admissibleEval tribonacciSubst [([], 0), ([], 0), ([0], 1)] = [0, 1, 0, 2] := by
  refine ⟨?_, by decide, by decide⟩; simp [IsLetterAdmissible]

end TribonacciBenchmark

end Papers.arxiv_2503_04487
