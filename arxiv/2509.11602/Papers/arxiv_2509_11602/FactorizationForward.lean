module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11602.GrammarTree

import Mathlib.Tactic.Linarith

/-!
# ICS-Factorization Definitions and Forward Direction of Lemma 4

This module defines the factorization boundaries `factorStarts`, the Lemma 4 reference
classification (`FactorRef`, `ValidReferenceStructure`, `HasValidReferenceStructure`,
`IsICSFactorization`), and proves the forward direction (`⇒`) of Lemma 4
(`lemma:ics_factorization_and_reference_structure`, `main.tex:385-443`): every internal collage
system `G` deriving `T` induces a valid reference structure `S` on `G.icsFactorization` with
`S.numTypeC ≤ G.numTrunc`.

## Main definitions

* `Papers.arxiv_2509_11602.factorStarts`: 0-indexed prefix-length boundaries `s_k`.
* `Papers.arxiv_2509_11602.IsFactorization`: nonempty factors flattening to `T`.
* `Papers.arxiv_2509_11602.FactorRef`: Type-A, Type-B, and Type-C factor references.
* `Papers.arxiv_2509_11602.ValidReferenceStructure`: witness of Lemma 4 conditions (i)–(iv).
* `Papers.arxiv_2509_11602.HasValidReferenceStructure` and
  `Papers.arxiv_2509_11602.IsICSFactorization`.

## Main results

* `Papers.arxiv_2509_11602.validRefStructure_of_ics`: forward direction (`⇒`) of Lemma 4
  with the Type-C count bound `S.numTypeC ≤ G.numTrunc`.
-/

public section

namespace Papers.arxiv_2509_11602

section FactorizationBasics

variable {α : Type*}

/-- 0-indexed starting position `s_k = ∑_{t < k} |F_t|` of the `k`-th factor in `F`. -/
def factorStarts (F : List (List α)) (k : ℕ) : ℕ :=
  (F.take k).flatten.length

/-- `F` is a factorization of `T` into a nonempty sequence of nonempty factors. -/
def IsFactorization (T : List α) (F : List (List α)) : Prop :=
  F.flatten = T ∧ F ≠ [] ∧ ∀ w ∈ F, w ≠ []

theorem isFactorization_iff (T : List α) (F : List (List α)) :
    IsFactorization T F ↔ F.flatten = T ∧ F ≠ [] ∧ ∀ w ∈ F, w ≠ [] := by rfl

@[simp]
theorem factorStarts_zero (F : List (List α)) : factorStarts F 0 = 0 := by
  simp [factorStarts]

theorem factorStarts_eq_length {T : List α} {F : List (List α)} (hF : IsFactorization T F)
    {k : ℕ} (hk : F.length ≤ k) : factorStarts F k = T.length := by
  simp [factorStarts, List.take_of_length_le hk, hF.1]

theorem factorStarts_succ {F : List (List α)} {k : ℕ} (hk : k < F.length) :
    factorStarts F (k + 1) = factorStarts F k + F[k].length := by
  unfold factorStarts
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.flatten_append, List.flatten_singleton, List.length_append]

theorem factorStarts_le_of_le {F : List (List α)} {i j : ℕ} (hij : i ≤ j) :
    factorStarts F i ≤ factorStarts F j := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    by_cases hmlt : m < F.length
    · rw [factorStarts_succ hmlt]; omega
    · simp only [factorStarts, List.take_of_length_le (by omega : F.length ≤ m),
        List.take_of_length_le (by omega : F.length ≤ m + 1)] at ih ⊢
      exact ih

theorem factorStarts_strictMono {T : List α} {F : List (List α)} (hF : IsFactorization T F)
    {i j : ℕ} (hij : i < j) (hj : j ≤ F.length) :
    factorStarts F i < factorStarts F j := by
  have hstep : factorStarts F i < factorStarts F (i + 1) := by
    rw [factorStarts_succ (by omega)]
    have hne : F[i]'(by omega) ≠ [] := hF.2.2 _ (List.getElem_mem (by omega))
    have hpos : 0 < (F[i]'(by omega)).length := List.length_pos_iff.mpr hne
    omega
  exact lt_of_lt_of_le hstep (factorStarts_le_of_le (by omega))

theorem factorStarts_lt_iff {T : List α} {F : List (List α)} (hF : IsFactorization T F)
    {i j : ℕ} (hj : j ≤ F.length) :
    factorStarts F i < factorStarts F j ↔ i < j := by
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have := factorStarts_le_of_le (F := F) hge
    omega
  · intro hij
    exact factorStarts_strictMono hF hij hj

theorem factorStarts_inj {T : List α} {F : List (List α)} (hF : IsFactorization T F)
    {i j : ℕ} (hi : i ≤ F.length) (hj : j ≤ F.length)
    (heq : factorStarts F i = factorStarts F j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.ne_of_lt (factorStarts_strictMono hF hlt hj) heq
  · exact Nat.ne_of_gt (factorStarts_strictMono hF hgt hi) heq

theorem factorStarts_le_length {T : List α} {F : List (List α)} (hF : IsFactorization T F)
    (k : ℕ) : factorStarts F k ≤ T.length := by
  calc
    factorStarts F k ≤ factorStarts F (max k F.length) := factorStarts_le_of_le (le_max_left _ _)
    _ = T.length := factorStarts_eq_length hF (le_max_right _ _)

theorem slice_factorStarts_eq {T : List α} {F : List (List α)} (hF : IsFactorization T F)
    {i j : ℕ} (hij : i ≤ j) :
    slice T (factorStarts F i) (factorStarts F j) = ((F.drop i).take (j - i)).flatten := by
  have hsplit : F = F.take i ++ (F.drop i).take (j - i) ++ F.drop j := by
    have h1 : F.take j = F.take i ++ (F.drop i).take (j - i) := by
      rw [← List.take_add, Nat.add_sub_cancel' hij]
    rw [← h1, List.take_append_drop]
  have hT : T = (F.take i).flatten ++ ((F.drop i).take (j - i)).flatten ++ (F.drop j).flatten := by
    rw [← hF.1]
    conv_lhs => rw [hsplit]
    simp [List.flatten_append]
  have hlen_j : factorStarts F j =
      factorStarts F i + ((F.drop i).take (j - i)).flatten.length := by
    have h1 : F.take j = F.take i ++ (F.drop i).take (j - i) := by
      rw [← List.take_add, Nat.add_sub_cancel' hij]
    simp only [factorStarts, h1, List.flatten_append, List.length_append]
  rw [hlen_j]
  conv_lhs => rw [hT]
  exact slice_eq_of_append

theorem slice_factorStarts_single {T : List α} {F : List (List α)} (hF : IsFactorization T F)
    {k : ℕ} (hk : k < F.length) :
    slice T (factorStarts F k) (factorStarts F (k + 1)) = F[k] := by
  rw [slice_factorStarts_eq hF (Nat.le_succ k), show k + 1 - k = 1 by omega]
  have h1 : (F.drop k).take 1 = [F[k]] := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi₁ hi₂
      have hi0 : i = 0 := by simp at hi₂; omega
      subst hi0; simp
  rw [h1]; simp

theorem nonCrossing_factorStarts_iff {T : List α} {F : List (List α)} (hF : IsFactorization T F)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ≤ F.length) (hb₁ : b₁ ≤ F.length)
    (ha₂ : a₂ ≤ F.length) (hb₂ : b₂ ≤ F.length) :
    ParseTree.NonCrossing (factorStarts F a₁) (factorStarts F b₁)
      (factorStarts F a₂) (factorStarts F b₂) ↔
      ParseTree.NonCrossing a₁ b₁ a₂ b₂ := by
  simp only [ParseTree.nonCrossing_iff, factorStarts_lt_iff hF ha₁, factorStarts_lt_iff hF hb₁,
    factorStarts_lt_iff hF ha₂, factorStarts_lt_iff hF hb₂]

/-- Reference classification of a factor `F_k` of length `> 1` in Lemma 4 (`main.tex:389-394`):
* `typeA i j`: `F_k = T[s_i..s_{j+1})` with `i ≤ j < k`.
* `typeB i r`: `F_k = (T[s_i..s_k))^{r-1}` with `i ≤ k - 1` (`j = k - 1`) and `r ≥ 3`.
* `typeC i j b`: `F_k = T[s_i + b .. s_i + b + |F_k|)` is a substring of `T[s_i..s_{j+1})`
  with `i ≤ j` and `(k < i ∨ j < k)`. -/
inductive FactorRef : Type
  /-- Type-A factor referencing `[i, j + 1)` strictly to the left (`i ≤ j < k`). -/
  | typeA (i j : ℕ)
  /-- Type-B factor repeating `[i, k)` `(r - 1)` times (`i ≤ k - 1`, `r ≥ 3`). -/
  | typeB (i r : ℕ)
  /-- Type-C factor referencing a substring at offset `b` inside `[i, j + 1)`. -/
  | typeC (i j b : ℕ)
  deriving DecidableEq

/-- Left factor endpoint `i_k` of a reference. -/
@[expose] def FactorRef.leftIdx : FactorRef → ℕ
  | .typeA i _ => i
  | .typeB i _ => i
  | .typeC i _ _ => i

@[simp] theorem FactorRef.leftIdx_typeA (i j : ℕ) : (FactorRef.typeA i j).leftIdx = i := rfl
@[simp] theorem FactorRef.leftIdx_typeB (i r : ℕ) : (FactorRef.typeB i r).leftIdx = i := rfl
@[simp] theorem FactorRef.leftIdx_typeC (i j b : ℕ) : (FactorRef.typeC i j b).leftIdx = i := rfl

/-- Right factor endpoint `j_k` of a reference at factor index `k`. -/
@[expose] def FactorRef.rightIdx (k : ℕ) : FactorRef → ℕ
  | .typeA _ j => j
  | .typeB _ _ => k - 1
  | .typeC _ j _ => j

@[simp] theorem FactorRef.rightIdx_typeA (k i j : ℕ) :
    (FactorRef.typeA i j).rightIdx k = j := rfl
@[simp] theorem FactorRef.rightIdx_typeB (k i r : ℕ) :
    (FactorRef.typeB i r).rightIdx k = k - 1 := rfl
@[simp] theorem FactorRef.rightIdx_typeC (k i j b : ℕ) :
    (FactorRef.typeC i j b).rightIdx k = j := rfl

/-- Boolean test for whether a `FactorRef` is Type B. -/
@[expose] def FactorRef.isTypeB : FactorRef → Bool
  | .typeB _ _ => true
  | _ => false

@[simp] theorem FactorRef.isTypeB_typeA (i j : ℕ) : (FactorRef.typeA i j).isTypeB = false := rfl
@[simp] theorem FactorRef.isTypeB_typeB (i r : ℕ) : (FactorRef.typeB i r).isTypeB = true := rfl
@[simp] theorem FactorRef.isTypeB_typeC (i j b : ℕ) :
    (FactorRef.typeC i j b).isTypeB = false := rfl

/-- Boolean test for whether a `FactorRef` is Type C. -/
@[expose] def FactorRef.isTypeC : FactorRef → Bool
  | .typeC _ _ _ => true
  | _ => false

@[simp] theorem FactorRef.isTypeC_typeA (i j : ℕ) : (FactorRef.typeA i j).isTypeC = false := rfl
@[simp] theorem FactorRef.isTypeC_typeB (i r : ℕ) : (FactorRef.typeB i r).isTypeC = false := rfl
@[simp] theorem FactorRef.isTypeC_typeC (i j b : ℕ) :
    (FactorRef.typeC i j b).isTypeC = true := rfl

/-- The set of leaf-index half-open intervals `I_idx = I₁ ∪ I₂ ∪ I₃ ∪ I₄` associated with a
reference assignment `ref` on `F`, corresponding under `s_a = factorStarts F a` to the character
interval set `I` of Lemma 4 (`main.tex:395-401`). -/
def refLeafIntervals (F : List (List α)) (ref : Fin F.length → FactorRef) (a b : ℕ) : Prop :=
  ∃ k : Fin F.length, 1 < F[k.1].length ∧
    match ref k with
    | .typeA i j => a = i ∧ b = j + 1
    | .typeB i _ => (a = i ∧ b = k.1) ∨ (a = i ∧ b = k.1 + 1)
    | .typeC i j _ => a = i ∧ b = j + 1

/-- The set of character-index half-open intervals `I = I₁ ∪ I₂ ∪ I₃ ∪ I₄` from Lemma 4
(`main.tex:395-401`). -/
def refCharIntervals (F : List (List α)) (ref : Fin F.length → FactorRef) (u v : ℕ) : Prop :=
  ∃ a b, refLeafIntervals F ref a b ∧ u = factorStarts F a ∧ v = factorStarts F b

theorem refLeafIntervals_iff (F : List (List α)) (ref : Fin F.length → FactorRef) (a b : ℕ) :
    refLeafIntervals F ref a b ↔
      ∃ k : Fin F.length, 1 < F[k.1].length ∧
        match ref k with
        | .typeA i j => a = i ∧ b = j + 1
        | .typeB i _ => (a = i ∧ b = k.1) ∨ (a = i ∧ b = k.1 + 1)
        | .typeC i j _ => a = i ∧ b = j + 1 := by rfl

theorem refCharIntervals_iff (F : List (List α)) (ref : Fin F.length → FactorRef) (u v : ℕ) :
    refCharIntervals F ref u v ↔
      ∃ a b, refLeafIntervals F ref a b ∧ u = factorStarts F a ∧ v = factorStarts F b := by rfl

/-- A valid reference structure on a factorization `T = F_0 ⋯ F_{h-1}` satisfying conditions
(i)–(iv) of Lemma 4 (`lemma:ics_factorization_and_reference_structure`, `main.tex:385-408`). -/
structure ValidReferenceStructure (T : List α) (F : List (List α)) where
  /-- `F` is a factorization of `T` into nonempty factors. -/
  isFac : IsFactorization T F
  /-- Type and target specification for every factor `F_k` longer than `1`. -/
  ref : Fin F.length → FactorRef
  /-- Condition (i): type-dependent string and index bounds for every `F_k` with `|F_k| > 1`. -/
  ref_valid : ∀ k : Fin F.length, 1 < F[k.1].length →
    match ref k with
    | .typeA i j =>
        i ≤ j ∧ j < k.1 ∧
          F[k.1] = slice T (factorStarts F i) (factorStarts F (j + 1))
    | .typeB i r =>
        0 < k.1 ∧ i ≤ k.1 - 1 ∧ 3 ≤ r ∧
          F[k.1] = repeatStr (slice T (factorStarts F i) (factorStarts F k.1)) (r - 1)
    | .typeC i j b =>
        i ≤ j ∧ j < F.length ∧ (k.1 < i ∨ j < k.1) ∧
          b + F[k.1].length ≤ factorStarts F (j + 1) - factorStarts F i ∧
          F[k.1] = slice (slice T (factorStarts F i) (factorStarts F (j + 1)))
            b (b + F[k.1].length)
  /-- Condition (ii): the interval set `I = I₁ ∪ I₂ ∪ I₃ ∪ I₄` is laminar (compatible with tree
  structures). -/
  laminar : ∀ u₁ v₁ u₂ v₂,
    refCharIntervals F ref u₁ v₁ → refCharIntervals F ref u₂ v₂ →
      ParseTree.NonCrossing u₁ v₁ u₂ v₂
  /-- Condition (iii): the interval `[s_k, s_{k+1})` of any Type-B factor is not in `I`. -/
  typeB_not_mem : ∀ k : Fin F.length, 1 < F[k.1].length → (ref k).isTypeB = true →
    ¬ refCharIntervals F ref (factorStarts F k.1) (factorStarts F (k.1 + 1))
  /-- Condition (iv): integer reference depth `D_k` for each factor. -/
  depth : Fin F.length → ℕ
  /-- Condition (iv)(a): `D_k = 0` whenever `|F_k| = 1`. -/
  depth_one : ∀ k : Fin F.length, F[k.1].length = 1 → depth k = 0
  /-- Condition (iv)(b): `D_k > max {D_{i_k}, …, D_{j_k}}` whenever `|F_k| > 1`. -/
  depth_gt : ∀ k : Fin F.length, 1 < F[k.1].length →
    ∀ t : Fin F.length, (ref k).leftIdx ≤ t.1 → t.1 ≤ (ref k).rightIdx k.1 →
      depth t < depth k

/-- Number of Type-C factors (with `|F_k| > 1`) in a valid reference structure. -/
def ValidReferenceStructure.numTypeC {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) : ℕ :=
  (Finset.univ.filter fun k : Fin F.length =>
    decide (1 < F[k.1].length) && (S.ref k).isTypeC).card

theorem ValidReferenceStructure.numTypeC_eq_card {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    S.numTypeC = (Finset.univ.filter fun k : Fin F.length =>
      decide (1 < F[k.1].length) && (S.ref k).isTypeC).card := by rfl

/-- Existence of a valid reference structure on `F` (RHS of Lemma 4). -/
def HasValidReferenceStructure (T : List α) (F : List (List α)) : Prop :=
  Nonempty (ValidReferenceStructure T F)

/-- `F` is a valid ICS-factorization of `T`: it is the grammar-tree leaf factorization of some
internal collage system deriving `T` (LHS of Lemma 4). -/
def IsICSFactorization (T : List α) (F : List (List α)) : Prop :=
  ∃ G : CollageSystem α, G.Derives T ∧ G.IsInternal ∧ G.icsFactorization = F

theorem hasValidReferenceStructure_iff (T : List α) (F : List (List α)) :
    HasValidReferenceStructure T F ↔ Nonempty (ValidReferenceStructure T F) := by rfl

theorem isICSFactorization_iff (T : List α) (F : List (List α)) :
    IsICSFactorization T F ↔
      ∃ G : CollageSystem α, G.Derives T ∧ G.IsInternal ∧ G.icsFactorization = F := by rfl

theorem ValidReferenceStructure.leafInterval_bounds {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {a b : ℕ} (h : refLeafIntervals F S.ref a b) :
    a < b ∧ b ≤ F.length := by
  rcases h with ⟨k, hlen, hm⟩
  have hv := S.ref_valid k hlen
  cases hr : S.ref k with
  | typeA i j =>
    rw [hr] at hm hv; rcases hm with ⟨rfl, rfl⟩; omega
  | typeB i r =>
    rw [hr] at hm hv; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  | typeC i j c =>
    rw [hr] at hm hv; rcases hm with ⟨rfl, rfl⟩; omega

theorem ValidReferenceStructure.laminar_leaf {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : refLeafIntervals F S.ref a₁ b₁) (h₂ : refLeafIntervals F S.ref a₂ b₂) :
    ParseTree.NonCrossing a₁ b₁ a₂ b₂ := by
  have hb₁ := S.leafInterval_bounds h₁
  have hb₂ := S.leafInterval_bounds h₂
  have hc := S.laminar _ _ _ _ ⟨a₁, b₁, h₁, rfl, rfl⟩ ⟨a₂, b₂, h₂, rfl, rfl⟩
  exact (nonCrossing_factorStarts_iff S.isFac (by omega) hb₁.2 (by omega) hb₂.2).mp hc

theorem ValidReferenceStructure.typeB_not_mem_leaf {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) {k : Fin F.length}
    (hlen : 1 < F[k.1].length) (hB : (S.ref k).isTypeB = true) :
    ¬ refLeafIntervals F S.ref k.1 (k.1 + 1) := fun h =>
  S.typeB_not_mem k hlen hB ⟨k.1, k.1 + 1, h, rfl, rfl⟩

end FactorizationBasics

/-! ### Direction `⇒` of Lemma 4: from an internal collage system to a valid reference structure -/

section ForwardDirection

variable {α : Type*}

/-- Record of the structural origin of each leaf in `G.grammarTree`. -/
private inductive LeafOrigin (α : Type*) : Type _
  | term (a : α)
  | nt (x : ℕ)
  | rep (p y r leftStart : ℕ)
  | trunc (p y b e : ℕ)

/-- Extract the left-to-right list of `LeafOrigin` records for a subtree placed at starting leaf
index `off`, assuming `t` was produced by pruning a `bptFrom` tree of `G`. -/
private def extractOrigins (G : CollageSystem α) (off : ℕ) :
    ParseTree α → List (LeafOrigin α)
  | .leaf (.term a) => [.term a]
  | .leaf (.nt x) => [.nt x]
  | .leaf (.repSuffix y k) => [.rep 0 y (k + 1) off]
  | .leaf (.truncLeaf y b e) => [.trunc 0 y b e]
  | .unary _ (.leaf (.term a)) => [.term a]
  | .unary p (.leaf (.truncLeaf y b e)) => [.trunc p y b e]
  | .unary _ c => extractOrigins G off c
  | .binary p l (.leaf (.repSuffix y k)) =>
      extractOrigins G off l ++ [.rep p y (k + 1) off]
  | .binary _ l r =>
      extractOrigins G off l ++ extractOrigins G (off + l.leafCount) r

private theorem length_extractOrigins (G : CollageSystem α) (off : ℕ) (t : ParseTree α) :
    (extractOrigins G off t).length = t.leafCount := by
  induction t generalizing off with
  | leaf lbl => cases lbl <;> rfl
  | unary _ c ih =>
    cases c with
    | leaf lbl => cases lbl <;> simp [extractOrigins]
    | unary _ _ => simpa [extractOrigins] using ih off
    | binary _ _ _ => simpa [extractOrigins] using ih off
  | binary _ l r ihl ihr =>
    cases r with
    | leaf lbl =>
      cases lbl with
      | repSuffix _ _ => simp [extractOrigins, ihl off]
      | _ => simp [extractOrigins, ihl off]
    | unary _ _ => simp [extractOrigins, ihl off, ihr (off + l.leafCount)]
    | binary _ _ _ => simp [extractOrigins, ihl off, ihr (off + l.leafCount)]

private def originDepth : LeafOrigin α → ℕ
  | .term _ => 0
  | .nt x => 2 * x + 2
  | .rep p _ _ _ => 2 * p + 1
  | .trunc p _ _ _ => 2 * p + 1

private theorem pruneAux_bptFrom_origins (G : CollageSystem α) (x : Fin G.size)
    (seen : Finset ℕ) (hcl : G.IsNonTruncClosed seen) (off : ℕ) :
    let t := (ParseTree.pruneAux (G.bptFrom x.1) seen).1
    let origs := extractOrigins G off t
    (∀ u a b, (u, a, b) ∈ t.internalSpans off →
      ∃ hu : u < G.size, u ≤ x.1 ∧
        off ≤ a ∧ a < b ∧ b ≤ off + t.leafCount ∧
        ((t.leafStrings G).drop (a - off) |>.take (b - a)).flatten = G.expand ⟨u, hu⟩ ∧
        (∀ idx (hidx : idx < t.leafCount), a ≤ off + idx → off + idx < b →
          originDepth (origs[idx]'(by rw [length_extractOrigins]; exact hidx)) ≤ 2 * u + 1)) ∧
    (∀ idx (hidx : idx < t.leafCount),
      let o := origs[idx]'(by rw [length_extractOrigins]; exact hidx)
      let w := (t.leafStrings G)[idx]'(by rw [ParseTree.length_leafStrings]; exact hidx)
      originDepth o ≤ 2 * x.1 + 2 ∧
      (x.1 ∉ seen → originDepth o ≤ 2 * x.1 + 1) ∧
      match o with
      | .term a => w = [a]
      | .nt z =>
          ∃ hz : z < G.size, z ≤ x.1 ∧ w = G.expand ⟨z, hz⟩ ∧
            (z ∈ seen ∨ ∃ a b, (z, a, b) ∈ t.internalSpans off ∧ b ≤ off + idx)
      | .rep p y r ls =>
          ∃ hp : p < G.size, ∃ hy : y < G.size,
            p ≤ x.1 ∧ y < p ∧ 3 ≤ r ∧ G.rule ⟨p, hp⟩ = .rep y r ∧
            off ≤ ls ∧ ls < off + idx ∧
            (ls, off + idx) ∈ t.subtreeSpans off ∧
            (ls, off + idx + 1) ∈ t.subtreeSpans off ∧
            ((t.leafStrings G).drop (ls - off) |>.take (off + idx - ls)).flatten =
              G.expand ⟨y, hy⟩ ∧
            w = repeatStr (G.expand ⟨y, hy⟩) (r - 1) ∧
            (∀ j (hj : j < t.leafCount), ls ≤ off + j → off + j < off + idx →
              originDepth (origs[j]'(by rw [length_extractOrigins]; exact hj)) < 2 * p + 1) ∧
            (∀ u a b, (u, a, b) ∈ t.internalSpans off → (a, b) ≠ (off + idx, off + idx + 1)) ∧
            (∀ idx' (hidx' : idx' < t.leafCount),
              match origs[idx']'(by rw [length_extractOrigins]; exact hidx') with
              | .rep _ _ _ ls' =>
                  (ls', off + idx') ≠ (off + idx, off + idx + 1) ∧
                  (ls', off + idx' + 1) ≠ (off + idx, off + idx + 1)
              | _ => True)
      | .trunc p y b e =>
          ∃ hp : p < G.size, ∃ hy : y < G.size,
            p ≤ x.1 ∧ y < p ∧ G.rule ⟨p, hp⟩ = .trunc y b e ∧
            (p, off + idx, off + idx + 1) ∈ t.internalSpans off ∧
            b < e ∧ e ≤ (G.expand ⟨y, hy⟩).length ∧
            w = slice (G.expand ⟨y, hy⟩) b e) ∧
    (∀ idx (hidx : idx < t.leafCount),
      match origs[idx]'(by rw [length_extractOrigins]; exact hidx) with
      | .rep _ _ _ _ => (off, off + t.leafCount) ≠ (off + idx, off + idx + 1)
      | _ => True) := by
  rcases x with ⟨n, hn⟩
  induction n using Nat.strong_induction_on generalizing seen off with
  | _ n ih =>
    have hac := G.acyclic ⟨n, hn⟩
    by_cases hseen : n ∈ seen
    · have hp : (ParseTree.pruneAux (G.bptFrom n) seen).1 = .leaf (.nt n) := by
        cases hr : G.rule ⟨n, hn⟩ with
        | atomic _ => rw [G.bptFrom_atomic hr, ParseTree.pruneAux_unary]; simp [hseen]
        | concat _ _ => rw [G.bptFrom_concat hr, ParseTree.pruneAux_binary]; simp [hseen]
        | rep _ _ => rw [G.bptFrom_rep hr, ParseTree.pruneAux_binary]; simp [hseen]
        | trunc _ _ _ => rw [G.bptFrom_trunc hr, ParseTree.pruneAux_unary]; simp [hseen]
      dsimp only; rw [hp]
      refine ⟨fun u a b h => by simp at h, ?_, ?_⟩
      · intro idx hidx
        have hi0 : idx = 0 := by simp at hidx; omega
        subst hi0
        refine ⟨by simp [extractOrigins, originDepth], fun h => absurd hseen h, ?_⟩
        simp only [extractOrigins, List.getElem_cons_zero]
        refine ⟨hn, le_rfl, ?_, Or.inl hseen⟩
        simp [ParseTree.leafStrings_leaf, ParseTree.leafExpand_nt hn]
      · intro idx hidx
        have hi0 : idx = 0 := by simp at hidx; omega
        subst hi0; simp [extractOrigins]
    · cases hr : G.rule ⟨n, hn⟩ with
      | atomic a =>
        have hp : (ParseTree.pruneAux (G.bptFrom n) seen).1 = .unary n (.leaf (.term a)) := by
          rw [G.bptFrom_atomic hr, ParseTree.pruneAux_unary]
          simp [hseen, ParseTree.pruneAux_leaf]
        dsimp only; rw [hp]
        refine ⟨?_, ?_, ?_⟩
        · intro u a' b' h
          simp only [ParseTree.internalSpans_unary, ParseTree.internalSpans_leaf,
            List.mem_singleton, Prod.mk.injEq, ParseTree.leafCount_leaf] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨hn, le_rfl, le_rfl, by omega, le_rfl, ?_, ?_⟩
          · rw [ParseTree.leafStrings_unary, ParseTree.leafStrings_leaf,
              ParseTree.leafExpand_term, G.expand_atomic hr]
            simp
          · intro idx hidx _ _
            have hi0 : idx = 0 := by simp at hidx; omega
            subst hi0; simp [extractOrigins, originDepth]
        · intro idx hidx
          have hi0 : idx = 0 := by simp at hidx; omega
          subst hi0
          simp only [extractOrigins, List.getElem_cons_zero, originDepth,
            ParseTree.leafStrings_unary, ParseTree.leafStrings_leaf, ParseTree.leafExpand_term]
          exact ⟨by omega, fun _ => by omega, trivial⟩
        · intro idx hidx
          have hi0 : idx = 0 := by simp at hidx; omega
          subst hi0; simp [extractOrigins]
      | trunc y b e =>
        rw [hr] at hac; dsimp only at hac
        have hy_lt : y < G.size := lt_trans hac hn
        have htb := G.trunc_bound hr
        have hp : (ParseTree.pruneAux (G.bptFrom n) seen).1 =
            .unary n (.leaf (.truncLeaf y b e)) := by
          rw [G.bptFrom_trunc hr, ParseTree.pruneAux_unary]
          simp [hseen, ParseTree.pruneAux_leaf]
        dsimp only; rw [hp]
        refine ⟨?_, ?_, ?_⟩
        · intro u a' b' h
          simp only [ParseTree.internalSpans_unary, ParseTree.internalSpans_leaf,
            List.mem_singleton, Prod.mk.injEq, ParseTree.leafCount_leaf] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨hn, le_rfl, le_rfl, by omega, le_rfl, ?_, ?_⟩
          · rw [ParseTree.leafStrings_unary, ParseTree.leafStrings_leaf,
              ParseTree.leafExpand_truncLeaf hy_lt, G.expand_trunc hr]
            simp
          · intro idx hidx _ _
            have hi0 : idx = 0 := by simp at hidx; omega
            subst hi0; simp [extractOrigins, originDepth]
        · intro idx hidx
          have hi0 : idx = 0 := by simp at hidx; omega
          subst hi0
          simp only [extractOrigins, List.getElem_cons_zero, originDepth,
            ParseTree.leafStrings_unary, ParseTree.leafStrings_leaf,
            ParseTree.leafExpand_truncLeaf hy_lt]
          refine ⟨by omega, fun _ => by omega, hn, hy_lt, le_rfl, hac, hr,
            by simp, htb.1, by rw [G.length_expand]; exact htb.2, trivial⟩
        · intro idx hidx
          have hi0 : idx = 0 := by simp at hidx; omega
          subst hi0; simp [extractOrigins]
      | rep y r =>
        rw [hr] at hac; dsimp only at hac
        have hy_lt_n : y < n := hac.1
        have hr_ge3 : 3 ≤ r := hac.2
        have hy_lt : y < G.size := lt_trans hy_lt_n hn
        have hnot_n : ∀ w ∈ (G.bptFrom y).internalLabels, w ≠ n := by
          intro w hw heq; subst heq
          have := G.bptFrom_desc_lt (x := ⟨y, hy_lt⟩) hw; dsimp at this; omega
        have hdrop := (ParseTree.pruneAux_insert_of_not_mem (G.bptFrom y) seen n hnot_n).1
        obtain ⟨ihl_int, ihl_leaf, ihl_top⟩ := ih y hy_lt_n seen hcl off hy_lt
        dsimp only at ihl_leaf
        have hspec_l := G.pruneAux_bptFrom_spec ⟨y, hy_lt⟩ seen hcl
        set tl := (ParseTree.pruneAux (G.bptFrom y) seen).1
        have hp : (ParseTree.pruneAux (G.bptFrom n) seen).1 =
            .binary n tl (.leaf (.repSuffix y (r - 1))) := by
          rw [G.bptFrom_rep hr, ParseTree.pruneAux_binary]
          simp [hseen, ParseTree.pruneAux_leaf, tl, hdrop]
        have htl_pos : 0 < tl.leafCount := tl.leafCount_pos
        have hflat_l : (tl.leafStrings G).flatten = G.expand ⟨y, hy_lt⟩ := hspec_l.2.2.2.2.1
        have hls_eq : (ParseTree.binary n tl (.leaf (.repSuffix y (r - 1)))).leafStrings G =
            tl.leafStrings G ++ [repeatStr (G.expand ⟨y, hy_lt⟩) (r - 1)] := by
          rw [ParseTree.leafStrings_binary, ParseTree.leafStrings_leaf,
            ParseTree.leafExpand_repSuffix hy_lt]
        have horig_eq : extractOrigins G off (.binary n tl (.leaf (.repSuffix y (r - 1)))) =
            extractOrigins G off tl ++ [.rep n y r off] := by
          simp only [extractOrigins, Nat.sub_add_cancel (by omega : 1 ≤ r)]
        have hlc_eq : (ParseTree.binary n tl (.leaf (.repSuffix y (r - 1)))).leafCount =
            tl.leafCount + 1 := rfl
        have hget_l : ∀ j (hj : j < tl.leafCount) (hj' : j < (extractOrigins G off
            (.binary n tl (.leaf (.repSuffix y (r - 1))))).length),
            (extractOrigins G off (.binary n tl (.leaf (.repSuffix y (r - 1)))))[j]'hj' =
              (extractOrigins G off tl)[j]'(by rw [length_extractOrigins]; exact hj) := by
          intro j hj hj'
          simp only [horig_eq]
          rw [List.getElem_append_left (by rw [length_extractOrigins]; exact hj)]
        have hget_last : ∀ (hj' : tl.leafCount < (extractOrigins G off
            (.binary n tl (.leaf (.repSuffix y (r - 1))))).length),
            (extractOrigins G off (.binary n tl (.leaf (.repSuffix y (r - 1)))))[tl.leafCount]'hj' =
              .rep n y r off := by
          intro hj'
          simp only [horig_eq]
          rw [List.getElem_append_right (by rw [length_extractOrigins])]
          simp [length_extractOrigins]
        have hslice_l : ∀ a b, off ≤ a → a ≤ b → b ≤ off + tl.leafCount →
            (((tl.leafStrings G ++ [repeatStr (G.expand ⟨y, hy_lt⟩) (r - 1)]).drop
              (a - off)).take (b - a)) =
            ((tl.leafStrings G).drop (a - off)).take (b - a) := by
          intro a b ha hab hb
          have hlen_l : (tl.leafStrings G).length = tl.leafCount :=
            ParseTree.length_leafStrings G tl
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        dsimp only; rw [hp]
        refine ⟨?_, ?_, ?_⟩
        · intro u a b hmem
          simp only [ParseTree.internalSpans_binary, ParseTree.internalSpans_leaf, List.mem_cons,
            List.append_nil, Prod.mk.injEq, ParseTree.leafCount_leaf] at hmem
          rcases hmem with ⟨hu_eq, ha_eq, hb_eq⟩ | hl_mem
          · rw [hu_eq, ha_eq, hb_eq]
            refine ⟨hn, le_rfl, le_rfl, by omega, by rw [hlc_eq]; omega, ?_, ?_⟩
            · rw [hls_eq, Nat.sub_self, List.drop_zero,
                show off + tl.leafCount + 1 - off = (tl.leafStrings G ++
                  [repeatStr (G.expand ⟨y, hy_lt⟩) (r - 1)]).length by
                  simp [ParseTree.length_leafStrings]; omega,
                List.take_length, List.flatten_append, hflat_l, List.flatten_singleton,
                G.expand_rep hr]
              have hrep_eq : repeatStr (G.expand ⟨y, hy_lt⟩) r =
                  G.expand ⟨y, hy_lt⟩ ++ repeatStr (G.expand ⟨y, hy_lt⟩) (r - 1) := by
                conv_lhs => rw [show r = (r - 1) + 1 by omega]
                rw [repeatStr_succ_left]
              exact hrep_eq.symm
            · intro idx hidx _ _
              rw [hlc_eq] at hidx
              by_cases hlt : idx < tl.leafCount
              · rw [hget_l idx hlt]
                have := (ihl_leaf idx hlt).1; omega
              · have hEq : idx = tl.leafCount := by omega
                subst hEq
                rw [hget_last]
                simp [originDepth]
          · obtain ⟨hu, hux, ha, hab, hb, hfl, hdp⟩ := ihl_int u a b hl_mem
            refine ⟨hu, le_trans hux (le_of_lt hac.1), ha, hab, by rw [hlc_eq]; omega, ?_, ?_⟩
            · rw [hls_eq, hslice_l a b ha (le_of_lt hab) hb]; exact hfl
            · intro idx hidx hia hib
              have hlt : idx < tl.leafCount := by omega
              rw [hget_l idx hlt]
              exact hdp idx hlt hia hib
        · intro idx hidx
          rw [hlc_eq] at hidx
          by_cases hlt : idx < tl.leafCount
          · have ho_eq := hget_l idx hlt (by rw [length_extractOrigins, hlc_eq]; exact hidx)
            have hw_eq : ((ParseTree.binary n tl (.leaf (.repSuffix y (r - 1)))).leafStrings
                G)[idx]'(by rw [ParseTree.length_leafStrings, hlc_eq]; exact hidx) =
                (tl.leafStrings G)[idx]'(by rw [ParseTree.length_leafStrings]; exact hlt) := by
              simp only [hls_eq]
              rw [List.getElem_append_left (by rw [ParseTree.length_leafStrings]; exact hlt)]
            obtain ⟨hdp1, _, hbody⟩ := ihl_leaf idx hlt
            refine ⟨by rw [ho_eq]; omega, fun _ => by rw [ho_eq]; omega, ?_⟩
            rw [ho_eq]
            cases ho : (extractOrigins G off tl)[idx]'(by
                rw [length_extractOrigins]; exact hlt) with
            | term a => rw [ho] at hbody; rw [hw_eq]; exact hbody
            | nt z =>
              rw [ho] at hbody
              obtain ⟨hz, hzy, hwe, hloc⟩ := hbody
              refine ⟨hz, le_trans hzy (le_of_lt hac.1), by rw [hw_eq]; exact hwe, ?_⟩
              rcases hloc with hs | ⟨a, b, hmem, hble⟩
              · exact Or.inl hs
              · right
                exact ⟨a, b, (by simp only [ParseTree.internalSpans_binary, List.mem_cons,
                  List.mem_append]; right; left; exact hmem), hble⟩
            | rep p y' r' ls =>
              rw [ho] at hbody
              obtain ⟨hp', hy', hpy, hy'p, hr'3, hrp', hls1, hls2, hsub1, hsub2, hfl, hwe,
                hdp', hni, hnr⟩ := hbody
              refine ⟨hp', hy', le_trans hpy (le_of_lt hac.1), hy'p, hr'3, hrp', hls1, hls2,
                (by simp only [ParseTree.subtreeSpans_binary, List.mem_cons, List.mem_append]
                    right; left; exact hsub1),
                (by simp only [ParseTree.subtreeSpans_binary, List.mem_cons, List.mem_append]
                    right; left; exact hsub2),
                by rw [hls_eq, hslice_l ls (off + idx) hls1 (le_of_lt hls2) (by omega)]; exact hfl,
                by rw [hw_eq]; exact hwe, ?_, ?_, ?_⟩
              · intro j hj h1 h2
                have hjlt : j < tl.leafCount := by omega
                rw [hget_l j hjlt]
                exact hdp' j hjlt h1 h2
              · intro u a b hmem
                simp only [ParseTree.internalSpans_binary, ParseTree.internalSpans_leaf,
                  List.mem_cons, List.append_nil, Prod.mk.injEq, ParseTree.leafCount_leaf] at hmem
                rcases hmem with ⟨rfl, rfl, rfl⟩ | hl_mem
                · intro heq; injection heq with _ h2; omega
                · exact hni u a b hl_mem
              · intro idx' hidx'
                rw [hlc_eq] at hidx'
                by_cases hlt' : idx' < tl.leafCount
                · rw [hget_l idx' hlt']; exact hnr idx' hlt'
                · have heq' : idx' = tl.leafCount := by omega
                  subst heq'
                  rw [hget_last]
                  constructor
                  · have htop := ihl_top idx hlt; rw [ho] at htop; exact htop
                  · intro heq; injection heq with _ h2; omega
            | trunc p y' b' e' =>
              rw [ho] at hbody
              obtain ⟨hp', hy', hpy, hy'p, hrp', hsp', hb'e', he'l, hwe⟩ := hbody
              exact ⟨hp', hy', le_trans hpy (le_of_lt hac.1), hy'p, hrp',
                (by simp only [ParseTree.internalSpans_binary, List.mem_cons, List.mem_append]
                    right; left; exact hsp'), hb'e', he'l, by rw [hw_eq]; exact hwe⟩
          · have hEq : idx = tl.leafCount := by omega
            subst hEq
            have ho_eq := hget_last (by rw [length_extractOrigins, hlc_eq]; exact hidx)
            have hw_eq : ((ParseTree.binary n tl (.leaf (.repSuffix y (r - 1)))).leafStrings
                G)[tl.leafCount]'(by
                rw [ParseTree.length_leafStrings, hlc_eq]; exact hidx) =
                repeatStr (G.expand ⟨y, hy_lt⟩) (r - 1) := by
              simp only [hls_eq]
              rw [List.getElem_append_right (by rw [ParseTree.length_leafStrings])]
              simp [ParseTree.length_leafStrings]
            refine ⟨by rw [ho_eq]; simp [originDepth],
              fun _ => by rw [ho_eq]; simp [originDepth], ?_⟩
            rw [ho_eq]
            refine ⟨hn, hy_lt, le_rfl, hac.1, hac.2, hr, le_rfl, by omega,
              by simp [ParseTree.self_mem_subtreeSpans], by simp, ?_, hw_eq,
              ?_, ?_, ?_⟩
            · rw [hls_eq, hslice_l off (off + tl.leafCount) le_rfl (by omega) le_rfl,
                Nat.sub_self, List.drop_zero,
                show off + tl.leafCount - off = (tl.leafStrings G).length by
                  rw [ParseTree.length_leafStrings]; omega,
                List.take_length, hflat_l]
            · intro j hj _ h2
              have hjlt : j < tl.leafCount := by omega
              rw [hget_l j hjlt]
              have := (ihl_leaf j hjlt).1; omega
            · intro u a b hmem
              simp only [ParseTree.internalSpans_binary, ParseTree.internalSpans_leaf,
                List.mem_cons, List.append_nil, Prod.mk.injEq, ParseTree.leafCount_leaf] at hmem
              rcases hmem with ⟨rfl, rfl, rfl⟩ | hl_mem
              · intro heq; injection heq with h1 _; omega
              · have hb := ParseTree.subtreeSpans_bounds
                  (ParseTree.mem_subtreeSpans_of_mem_internalSpans hl_mem)
                intro heq; injection heq with _ h2; omega
            · intro idx' hidx'
              rw [hlc_eq] at hidx'
              by_cases hlt' : idx' < tl.leafCount
              · rw [hget_l idx' hlt']
                cases (extractOrigins G off tl)[idx']'(by rw [length_extractOrigins]; exact hlt')
                  with
                | rep _ _ _ _ => constructor <;> (intro heq; injection heq with _ h2; omega)
                | _ => trivial
              · have heq' : idx' = tl.leafCount := by omega
                subst heq'
                rw [hget_last]
                constructor <;> (intro heq; injection heq with h1 _; omega)
        · intro idx hidx
          rw [hlc_eq] at hidx
          by_cases hlt : idx < tl.leafCount
          · rw [hget_l idx hlt]
            cases (extractOrigins G off tl)[idx]'(by rw [length_extractOrigins]; exact hlt) with
            | rep _ _ _ _ => intro heq; injection heq with _ h2; omega
            | _ => trivial
          · have hEq : idx = tl.leafCount := by omega
            subst hEq
            rw [hget_last]
            intro heq; injection heq with h1 _; omega
      | concat y z =>
        rw [hr] at hac; dsimp only at hac
        have hy_lt_n : y < n := hac.1
        have hz_lt_n : z < n := hac.2
        have hy_lt : y < G.size := lt_trans hy_lt_n hn
        have hz_lt : z < G.size := lt_trans hz_lt_n hn
        have hnot_ny : ∀ w ∈ (G.bptFrom y).internalLabels, w ≠ n := by
          intro w hw heq; subst heq
          have := G.bptFrom_desc_lt (x := ⟨y, hy_lt⟩) hw; dsimp at this; omega
        have hnot_nz : ∀ w ∈ (G.bptFrom z).internalLabels, w ≠ n := by
          intro w hw heq; subst heq
          have := G.bptFrom_desc_lt (x := ⟨z, hz_lt⟩) hw; dsimp at this; omega
        obtain ⟨hd_y1, hd_y2⟩ :=
          ParseTree.pruneAux_insert_of_not_mem (G.bptFrom y) seen n hnot_ny
        obtain ⟨ihl_int, ihl_leaf, _⟩ := ih y hy_lt_n seen hcl off hy_lt
        dsimp only at ihl_leaf
        have hspec_y := G.pruneAux_bptFrom_spec ⟨y, hy_lt⟩ seen hcl
        set py := ParseTree.pruneAux (G.bptFrom y) seen
        obtain ⟨hd_z1, _⟩ :=
          ParseTree.pruneAux_insert_of_not_mem (G.bptFrom z) py.2 n hnot_nz
        set tl := py.1
        obtain ⟨ihr_int, ihr_leaf, _⟩ :=
          ih z hz_lt_n py.2 hspec_y.2.1 (off + tl.leafCount) hz_lt
        dsimp only at ihr_leaf
        have hspec_z := G.pruneAux_bptFrom_spec ⟨z, hz_lt⟩ py.2 hspec_y.2.1
        set tr := (ParseTree.pruneAux (G.bptFrom z) py.2).1
        have hp : (ParseTree.pruneAux (G.bptFrom n) seen).1 = .binary n tl tr := by
          rw [G.bptFrom_concat hr, ParseTree.pruneAux_binary]
          simp [hseen, tl, tr, py, hd_y1, hd_y2, hd_z1]
        have htr_not_rep : ∀ y' k', tr ≠ .leaf (.repSuffix y' k') := by
          intro y' k' heq
          have htr_def : tr = (ParseTree.pruneAux (G.bptFrom z) py.2).1 := rfl
          by_cases hzs : z ∈ py.2
          · have : tr = .leaf (.nt z) := by
              cases hrz : G.rule ⟨z, hz_lt⟩ with
              | atomic _ =>
                rw [htr_def, G.bptFrom_atomic hrz, ParseTree.pruneAux_unary]; simp [hzs]
              | concat _ _ =>
                rw [htr_def, G.bptFrom_concat hrz, ParseTree.pruneAux_binary]; simp [hzs]
              | rep _ _ =>
                rw [htr_def, G.bptFrom_rep hrz, ParseTree.pruneAux_binary]; simp [hzs]
              | trunc _ _ _ =>
                rw [htr_def, G.bptFrom_trunc hrz, ParseTree.pruneAux_unary]; simp [hzs]
            rw [this] at heq; cases heq
          · cases hrz : G.rule ⟨z, hz_lt⟩ with
            | atomic _ =>
              rw [htr_def, G.bptFrom_atomic hrz, ParseTree.pruneAux_unary] at heq; simp [hzs] at heq
            | concat _ _ =>
              rw [htr_def, G.bptFrom_concat hrz, ParseTree.pruneAux_binary] at heq
              simp [hzs] at heq
            | rep _ _ =>
              rw [htr_def, G.bptFrom_rep hrz, ParseTree.pruneAux_binary] at heq; simp [hzs] at heq
            | trunc _ _ _ =>
              rw [htr_def, G.bptFrom_trunc hrz, ParseTree.pruneAux_unary] at heq; simp [hzs] at heq
        have horig_eq : extractOrigins G off (.binary n tl tr) =
            extractOrigins G off tl ++ extractOrigins G (off + tl.leafCount) tr := by
          cases htr : tr with
          | leaf lbl =>
            cases lbl with
            | repSuffix y' k' => exact False.elim (htr_not_rep y' k' htr)
            | _ => simp [extractOrigins]
          | unary _ _ => simp [extractOrigins]
          | binary _ _ _ => simp [extractOrigins]
        have hls_eq : (ParseTree.binary n tl tr).leafStrings G =
            tl.leafStrings G ++ tr.leafStrings G := ParseTree.leafStrings_binary G n tl tr
        have hlc_eq : (ParseTree.binary n tl tr).leafCount = tl.leafCount + tr.leafCount := rfl
        have hget_l : ∀ j (hj : j < tl.leafCount)
            (hj' : j < (extractOrigins G off (.binary n tl tr)).length),
            (extractOrigins G off (.binary n tl tr))[j]'hj' =
              (extractOrigins G off tl)[j]'(by rw [length_extractOrigins]; exact hj) := by
          intro j hj hj'
          simp only [horig_eq]
          rw [List.getElem_append_left (by rw [length_extractOrigins]; exact hj)]
        have hget_r : ∀ j (hge : tl.leafCount ≤ j) (hj : j - tl.leafCount < tr.leafCount)
            (hj' : j < (extractOrigins G off (.binary n tl tr)).length),
            (extractOrigins G off (.binary n tl tr))[j]'hj' =
              (extractOrigins G (off + tl.leafCount) tr)[j - tl.leafCount]'(by
                rw [length_extractOrigins]; exact hj) := by
          intro j hge hj hj'
          simp only [horig_eq]
          rw [List.getElem_append_right (by rw [length_extractOrigins]; exact hge)]
          simp only [length_extractOrigins]
        have htl_pos : 0 < tl.leafCount := tl.leafCount_pos
        have htr_pos : 0 < tr.leafCount := tr.leafCount_pos
        have hslice_l : ∀ a b, off ≤ a → a ≤ b → b ≤ off + tl.leafCount →
            (((tl.leafStrings G ++ tr.leafStrings G).drop (a - off)).take (b - a)) =
            ((tl.leafStrings G).drop (a - off)).take (b - a) := by
          intro a b ha hab hb
          have hlen_l : (tl.leafStrings G).length = tl.leafCount :=
            ParseTree.length_leafStrings G tl
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        have hslice_r : ∀ a b, off + tl.leafCount ≤ a → a ≤ b →
            b ≤ off + tl.leafCount + tr.leafCount →
            (((tl.leafStrings G ++ tr.leafStrings G).drop (a - off)).take (b - a)) =
            ((tr.leafStrings G).drop (a - (off + tl.leafCount))).take (b - a) := by
          intro a b ha hab hb
          have hlen_l : (tl.leafStrings G).length = tl.leafCount :=
            ParseTree.length_leafStrings G tl
          rw [List.drop_append,
            List.drop_eq_nil_of_le (by omega : (tl.leafStrings G).length ≤ a - off),
            List.nil_append]
          congr 2; omega
        dsimp only; rw [hp]
        refine ⟨?_, ?_, ?_⟩
        · intro u a b hmem
          simp only [ParseTree.internalSpans_binary, List.mem_cons, List.mem_append,
            Prod.mk.injEq] at hmem
          rcases hmem with ⟨hu_eq, ha_eq, hb_eq⟩ | hl_mem | hr_mem
          · rw [hu_eq, ha_eq, hb_eq]
            refine ⟨hn, le_rfl, le_rfl, by omega, by rw [hlc_eq]; omega, ?_, ?_⟩
            · rw [hls_eq, Nat.sub_self, List.drop_zero,
                show off + tl.leafCount + tr.leafCount - off =
                  (tl.leafStrings G ++ tr.leafStrings G).length by
                  simp [ParseTree.length_leafStrings]; omega,
                List.take_length, List.flatten_append, hspec_y.2.2.2.2.1, hspec_z.2.2.2.2.1,
                G.expand_concat hr]
            · intro idx hidx _ _
              rw [hlc_eq] at hidx
              by_cases hlt : idx < tl.leafCount
              · rw [hget_l idx hlt]
                have := (ihl_leaf idx hlt).1; omega
              · have hge : tl.leafCount ≤ idx := by omega
                have hj : idx - tl.leafCount < tr.leafCount := by omega
                rw [hget_r idx hge hj]
                have := (ihr_leaf (idx - tl.leafCount) hj).1; omega
          · obtain ⟨hu, hux, ha, hab, hb, hfl, hdp⟩ := ihl_int u a b hl_mem
            refine ⟨hu, le_trans hux (le_of_lt hac.1), ha, hab, by rw [hlc_eq]; omega, ?_, ?_⟩
            · rw [hls_eq, hslice_l a b ha (le_of_lt hab) hb]; exact hfl
            · intro idx hidx hia hib
              have hlt : idx < tl.leafCount := by omega
              rw [hget_l idx hlt]
              exact hdp idx hlt hia hib
          · obtain ⟨hu, hux, ha, hab, hb, hfl, hdp⟩ := ihr_int u a b hr_mem
            refine ⟨hu, le_trans hux (le_of_lt hac.2), by omega, hab,
              by rw [hlc_eq]; omega, ?_, ?_⟩
            · rw [hls_eq, hslice_r a b ha (le_of_lt hab) hb]; exact hfl
            · intro idx hidx hia hib
              have hge : tl.leafCount ≤ idx := by omega
              have hj : idx - tl.leafCount < tr.leafCount := by omega
              rw [hget_r idx hge hj]
              exact hdp (idx - tl.leafCount) hj (by omega) (by omega)
        · intro idx hidx
          rw [hlc_eq] at hidx
          by_cases hlt : idx < tl.leafCount
          · have ho_eq := hget_l idx hlt (by rw [length_extractOrigins, hlc_eq]; exact hidx)
            have hw_eq : ((ParseTree.binary n tl tr).leafStrings G)[idx]'(by
                rw [ParseTree.length_leafStrings, hlc_eq]; exact hidx) =
                (tl.leafStrings G)[idx]'(by rw [ParseTree.length_leafStrings]; exact hlt) := by
              simp only [hls_eq]
              rw [List.getElem_append_left (by rw [ParseTree.length_leafStrings]; exact hlt)]
            obtain ⟨hdp1, _, hbody⟩ := ihl_leaf idx hlt
            refine ⟨by rw [ho_eq]; omega, fun _ => by rw [ho_eq]; omega, ?_⟩
            rw [ho_eq]
            cases ho : (extractOrigins G off tl)[idx]'(by
                rw [length_extractOrigins]; exact hlt) with
            | term a => rw [ho] at hbody; rw [hw_eq]; exact hbody
            | nt w =>
              rw [ho] at hbody
              obtain ⟨hw, hwy, hwe, hloc⟩ := hbody
              refine ⟨hw, le_trans hwy (le_of_lt hac.1), by rw [hw_eq]; exact hwe, ?_⟩
              rcases hloc with hs | ⟨a, b, hmem, hble⟩
              · exact Or.inl hs
              · right
                exact ⟨a, b, (by simp only [ParseTree.internalSpans_binary, List.mem_cons,
                  List.mem_append]; right; left; exact hmem), hble⟩
            | rep p y' r' ls =>
              rw [ho] at hbody
              obtain ⟨hp', hy', hpy, hy'p, hr'3, hrp', hls1, hls2, hsub1, hsub2, hfl, hwe,
                hdp', hni, hnr⟩ := hbody
              refine ⟨hp', hy', le_trans hpy (le_of_lt hac.1), hy'p, hr'3, hrp', hls1, hls2,
                (by simp only [ParseTree.subtreeSpans_binary, List.mem_cons, List.mem_append]
                    right; left; exact hsub1),
                (by simp only [ParseTree.subtreeSpans_binary, List.mem_cons, List.mem_append]
                    right; left; exact hsub2),
                by rw [hls_eq, hslice_l ls (off + idx) hls1 (le_of_lt hls2) (by omega)]; exact hfl,
                by rw [hw_eq]; exact hwe, ?_, ?_, ?_⟩
              · intro j hj h1 h2
                have hjlt : j < tl.leafCount := by omega
                rw [hget_l j hjlt]
                exact hdp' j hjlt h1 h2
              · intro u a b hmem
                simp only [ParseTree.internalSpans_binary, List.mem_cons, List.mem_append,
                  Prod.mk.injEq] at hmem
                rcases hmem with ⟨rfl, rfl, rfl⟩ | hl_mem | hr_mem
                · intro heq; injection heq with _ h2; omega
                · exact hni u a b hl_mem
                · have hb := ParseTree.subtreeSpans_bounds
                    (ParseTree.mem_subtreeSpans_of_mem_internalSpans hr_mem)
                  intro heq; injection heq with h1 _; omega
              · intro idx' hidx'
                rw [hlc_eq] at hidx'
                by_cases hlt' : idx' < tl.leafCount
                · rw [hget_l idx' hlt']; exact hnr idx' hlt'
                · have hge' : tl.leafCount ≤ idx' := by omega
                  have hj' : idx' - tl.leafCount < tr.leafCount := by omega
                  rw [hget_r idx' hge' hj']
                  cases ho' : (extractOrigins G (off + tl.leafCount) tr)[idx' - tl.leafCount]'(by
                      rw [length_extractOrigins]; exact hj') with
                  | rep p' y'' r'' ls' =>
                    have hbody' := (ihr_leaf (idx' - tl.leafCount) hj').2.2
                    rw [ho'] at hbody'
                    obtain ⟨_, _, _, _, _, _, hls'1, hls'2, _⟩ := hbody'
                    constructor <;> (intro heq; injection heq with _ h2; omega)
                  | _ => trivial
            | trunc p y' b' e' =>
              rw [ho] at hbody
              obtain ⟨hp', hy', hpy, hy'p, hrp', hsp', hb'e', he'l, hwe⟩ := hbody
              exact ⟨hp', hy', le_trans hpy (le_of_lt hac.1), hy'p, hrp',
                (by simp only [ParseTree.internalSpans_binary, List.mem_cons, List.mem_append]
                    right; left; exact hsp'), hb'e', he'l, by rw [hw_eq]; exact hwe⟩
          · have hge : tl.leafCount ≤ idx := by omega
            have hj : idx - tl.leafCount < tr.leafCount := by omega
            have ho_eq := hget_r idx hge hj (by rw [length_extractOrigins, hlc_eq]; exact hidx)
            have hw_eq : ((ParseTree.binary n tl tr).leafStrings G)[idx]'(by
                rw [ParseTree.length_leafStrings, hlc_eq]; exact hidx) =
                (tr.leafStrings G)[idx - tl.leafCount]'(by
                  rw [ParseTree.length_leafStrings]; exact hj) := by
              simp only [hls_eq]
              rw [List.getElem_append_right (by rw [ParseTree.length_leafStrings]; exact hge)]
              simp only [ParseTree.length_leafStrings]
            obtain ⟨hdp1, _, hbody⟩ := ihr_leaf (idx - tl.leafCount) hj
            have hoff_eq : off + tl.leafCount + (idx - tl.leafCount) = off + idx := by omega
            refine ⟨by rw [ho_eq]; omega, fun _ => by rw [ho_eq]; omega, ?_⟩
            rw [ho_eq]
            cases ho : (extractOrigins G (off + tl.leafCount) tr)[idx - tl.leafCount]'(by
                rw [length_extractOrigins]; exact hj) with
            | term a => rw [ho] at hbody; rw [hw_eq]; exact hbody
            | nt w =>
              rw [ho] at hbody
              obtain ⟨hw, hwz, hwe, hloc⟩ := hbody
              refine ⟨hw, le_trans hwz (le_of_lt hac.2), by rw [hw_eq]; exact hwe, ?_⟩
              rcases hloc with hpy2 | ⟨a, b, hmem, hble⟩
              · rw [hspec_y.1, Finset.mem_union] at hpy2
                rcases hpy2 with hs | hwy
                · exact Or.inl hs
                · by_cases hws : w ∈ seen
                  · exact Or.inl hws
                  · right
                    have hwl : w ∈ tl.internalLabels := by
                      rw [← List.mem_toFinset, hspec_y.2.2.2.1, Finset.mem_sdiff]
                      exact ⟨hwy, hws⟩
                    obtain ⟨a, b, hab⟩ :=
                      (ParseTree.mem_internalLabels_iff_exists_internalSpans (off := off)).mp hwl
                    have hb := ParseTree.subtreeSpans_bounds
                      (ParseTree.mem_subtreeSpans_of_mem_internalSpans hab)
                    exact ⟨a, b, by simp [hab], by omega⟩
              · right
                exact ⟨a, b, (by simp only [ParseTree.internalSpans_binary, List.mem_cons,
                  List.mem_append]; right; right; exact hmem), by omega⟩
            | rep p y' r' ls =>
              rw [ho] at hbody
              obtain ⟨hp', hy', hpz, hy'p, hr'3, hrp', hls1, hls2, hsub1, hsub2, hfl, hwe,
                hdp', hni, hnr⟩ := hbody
              rw [hoff_eq] at hls2 hsub1 hsub2 hfl hdp' hni hnr
              refine ⟨hp', hy', le_trans hpz (le_of_lt hac.2), hy'p, hr'3, hrp', by omega, hls2,
                (by simp only [ParseTree.subtreeSpans_binary, List.mem_cons, List.mem_append]
                    right; right; exact hsub1),
                (by simp only [ParseTree.subtreeSpans_binary, List.mem_cons, List.mem_append]
                    right; right; exact hsub2),
                by rw [hls_eq, hslice_r ls (off + idx) hls1 (le_of_lt hls2) (by omega)]; exact hfl,
                by rw [hw_eq]; exact hwe, ?_, ?_, ?_⟩
              · intro j' hj' h1 h2
                have hge' : tl.leafCount ≤ j' := by omega
                have hjr : j' - tl.leafCount < tr.leafCount := by omega
                rw [hget_r j' hge' hjr]
                exact hdp' (j' - tl.leafCount) hjr (by omega) (by omega)
              · intro u a b hmem
                simp only [ParseTree.internalSpans_binary, List.mem_cons, List.mem_append,
                  Prod.mk.injEq] at hmem
                rcases hmem with ⟨rfl, rfl, rfl⟩ | hl_mem | hr_mem
                · intro heq; injection heq with h1 _; omega
                · have hb := ParseTree.subtreeSpans_bounds
                    (ParseTree.mem_subtreeSpans_of_mem_internalSpans hl_mem)
                  intro heq; injection heq with _ h2; omega
                · exact hni u a b hr_mem
              · intro idx' hidx'
                rw [hlc_eq] at hidx'
                by_cases hlt' : idx' < tl.leafCount
                · rw [hget_l idx' hlt']
                  cases (extractOrigins G off tl)[idx']'(by rw [length_extractOrigins]; exact hlt')
                    with
                  | rep _ _ _ _ => constructor <;> (intro heq; injection heq with _ h2; omega)
                  | _ => trivial
                · have hge' : tl.leafCount ≤ idx' := by omega
                  have hj' : idx' - tl.leafCount < tr.leafCount := by omega
                  rw [hget_r idx' hge' hj']
                  have hres := hnr (idx' - tl.leafCount) hj'
                  have hoff' : off + tl.leafCount + (idx' - tl.leafCount) = off + idx' := by omega
                  rw [hoff'] at hres
                  exact hres
            | trunc p y' b' e' =>
              rw [ho] at hbody
              obtain ⟨hp', hy', hpz, hy'p, hrp', hsp', hb'e', he'l, hwe⟩ := hbody
              rw [hoff_eq] at hsp'
              exact ⟨hp', hy', le_trans hpz (le_of_lt hac.2), hy'p, hrp',
                (by simp only [ParseTree.internalSpans_binary, List.mem_cons, List.mem_append]
                    right; right; exact hsp'), hb'e', he'l, by rw [hw_eq]; exact hwe⟩
        · intro idx hidx
          rw [hlc_eq] at hidx
          by_cases hlt : idx < tl.leafCount
          · rw [hget_l idx hlt]
            cases (extractOrigins G off tl)[idx]'(by rw [length_extractOrigins]; exact hlt) with
            | rep _ _ _ _ => intro heq; injection heq with _ h2; omega
            | _ => trivial
          · have hge : tl.leafCount ≤ idx := by omega
            have hj : idx - tl.leafCount < tr.leafCount := by omega
            rw [hget_r idx hge hj]
            cases (extractOrigins G (off + tl.leafCount) tr)[idx - tl.leafCount]'(by
                rw [length_extractOrigins]; exact hj) with
            | rep _ _ _ _ => intro heq; injection heq with h1 _; omega
            | _ => trivial

/-- Forward direction of Lemma 4: every internal collage system `G` deriving `T` induces a valid
reference structure `S` on `G.icsFactorization` with `S.numTypeC ≤ G.numTrunc`. -/
theorem validRefStructure_of_ics {G : CollageSystem α} {T : List α}
    (hD : G.Derives T) (hint : G.IsInternal) :
    ∃ S : ValidReferenceStructure T G.icsFactorization, S.numTypeC ≤ G.numTrunc := by
  classical
  set t := G.grammarTree
  set F := G.icsFactorization
  have ht_eq : t = (ParseTree.pruneAux (G.bptFrom G.start.1) ∅).1 := G.grammarTree_eq_pruneAux
  have hF_eq : F = t.leafStrings G := G.icsFactorization_eq_leafStrings
  have hF_len : F.length = t.leafCount := by rw [hF_eq]; exact ParseTree.length_leafStrings G t
  have hfac : IsFactorization T F :=
    ⟨G.grammarTree_flatten_icsFactorization.trans ((G.derives_iff T).mp hD),
      List.ne_nil_of_length_pos (by rw [hF_len]; exact t.leafCount_pos),
      fun w hw => G.icsFactorization_ne_nil hw⟩
  have hcl0 : G.IsNonTruncClosed ∅ := G.isNonTruncClosed_empty
  obtain ⟨hint_sp, hleaf_sp, _⟩ := pruneAux_bptFrom_origins G G.start ∅ hcl0 0
  rw [← ht_eq] at hint_sp hleaf_sp
  set origs := extractOrigins G 0 t
  have horigs_len : origs.length = F.length := by rw [length_extractOrigins, hF_len]
  have hspan_exists : ∀ u : Fin G.size, ∃ a b, (u.1, a, b) ∈ t.internalSpans 0 := by
    intro u
    have hmem : u.1 ∈ t.internalLabels := by
      rw [← List.mem_toFinset, G.grammarTree_internalLabels_toFinset_of_isInternal hint,
        Finset.mem_range]
      exact u.2
    exact (ParseTree.mem_internalLabels_iff_exists_internalSpans (off := 0)).mp hmem
  let spanA (u : Fin G.size) : ℕ := (hspan_exists u).choose
  let spanB (u : Fin G.size) : ℕ := (hspan_exists u).choose_spec.choose
  have hspan_mem : ∀ u : Fin G.size, (u.1, spanA u, spanB u) ∈ t.internalSpans 0 :=
    fun u => (hspan_exists u).choose_spec.choose_spec
  let refFn : Fin F.length → FactorRef := fun k =>
    match origs[k.1]'(by omega) with
    | .term _ => .typeA 0 0
    | .nt z =>
        if hz : z < G.size then .typeA (spanA ⟨z, hz⟩) (spanB ⟨z, hz⟩ - 1) else .typeA 0 0
    | .rep _ _ r ls => .typeB ls r
    | .trunc _ y b _ =>
        if hy : y < G.size then .typeC (spanA ⟨y, hy⟩) (spanB ⟨y, hy⟩ - 1) b else .typeA 0 0
  have hspan_uniq : ∀ u a₁ b₁ a₂ b₂,
      (u, a₁, b₁) ∈ t.internalSpans 0 → (u, a₂, b₂) ∈ t.internalSpans 0 →
      a₁ = a₂ ∧ b₁ = b₂ := by
    have hnod : t.internalLabels.Nodup := G.grammarTree_internalLabels_nodup
    have hgen : ∀ (tr : ParseTree α) (off : ℕ), tr.internalLabels.Nodup →
        ∀ u a₁ b₁ a₂ b₂,
          (u, a₁, b₁) ∈ tr.internalSpans off → (u, a₂, b₂) ∈ tr.internalSpans off →
          a₁ = a₂ ∧ b₁ = b₂ := by
      intro tr
      induction tr with
      | leaf _ => intro _ _ _ _ _ _ _ h1 _; simp at h1
      | unary x c ih =>
        intro off hnd u a₁ b₁ a₂ b₂ h1 h2
        simp only [ParseTree.internalLabels_unary, List.nodup_cons] at hnd
        simp only [ParseTree.internalSpans_unary, List.mem_cons, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨hu1, ha1, hb1⟩ | hc1 <;> rcases h2 with ⟨hu2, ha2, hb2⟩ | hc2
        · exact ⟨ha1.trans ha2.symm, hb1.trans hb2.symm⟩
        · subst hu1
          exact False.elim (hnd.1 ((ParseTree.mem_internalLabels_iff_exists_internalSpans
            (off := off)).mpr ⟨a₂, b₂, hc2⟩))
        · subst hu2
          exact False.elim (hnd.1 ((ParseTree.mem_internalLabels_iff_exists_internalSpans
            (off := off)).mpr ⟨a₁, b₁, hc1⟩))
        · exact ih off hnd.2 u a₁ b₁ a₂ b₂ hc1 hc2
      | binary x l r ihl ihr =>
        intro off hnd u a₁ b₁ a₂ b₂ h1 h2
        simp only [ParseTree.internalLabels_binary, List.nodup_cons, List.mem_append,
          List.nodup_append] at hnd
        obtain ⟨hnot, hndl, hndr, hdisj⟩ := hnd
        simp only [ParseTree.internalSpans_binary, List.mem_cons, List.mem_append,
          Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨hu1, ha1, hb1⟩ | hl1 | hr1 <;>
          rcases h2 with ⟨hu2, ha2, hb2⟩ | hl2 | hr2
        · exact ⟨ha1.trans ha2.symm, hb1.trans hb2.symm⟩
        · subst hu1
          exact False.elim (hnot (Or.inl ((ParseTree.mem_internalLabels_iff_exists_internalSpans
            (off := off)).mpr ⟨a₂, b₂, hl2⟩)))
        · subst hu1
          exact False.elim (hnot (Or.inr ((ParseTree.mem_internalLabels_iff_exists_internalSpans
            (off := off + l.leafCount)).mpr ⟨a₂, b₂, hr2⟩)))
        · subst hu2
          exact False.elim (hnot (Or.inl ((ParseTree.mem_internalLabels_iff_exists_internalSpans
            (off := off)).mpr ⟨a₁, b₁, hl1⟩)))
        · exact ihl off hndl u a₁ b₁ a₂ b₂ hl1 hl2
        · exact False.elim (hdisj u
            ((ParseTree.mem_internalLabels_iff_exists_internalSpans (off := off)).mpr ⟨a₁, b₁, hl1⟩)
            u
            ((ParseTree.mem_internalLabels_iff_exists_internalSpans
              (off := off + l.leafCount)).mpr ⟨a₂, b₂, hr2⟩) rfl)
        · subst hu2
          exact False.elim (hnot (Or.inr ((ParseTree.mem_internalLabels_iff_exists_internalSpans
            (off := off + l.leafCount)).mpr ⟨a₁, b₁, hr1⟩)))
        · exact False.elim (hdisj u
            ((ParseTree.mem_internalLabels_iff_exists_internalSpans (off := off)).mpr ⟨a₂, b₂, hl2⟩)
            u
            ((ParseTree.mem_internalLabels_iff_exists_internalSpans
              (off := off + l.leafCount)).mpr ⟨a₁, b₁, hr1⟩) rfl)
        · exact ihr (off + l.leafCount) hndr u a₁ b₁ a₂ b₂ hr1 hr2
    exact hgen t 0 hnod
  have href_to_subtree : ∀ a b, refLeafIntervals F refFn a b → (a, b) ∈ t.subtreeSpans 0 := by
    rintro a b ⟨k, hlen, hm⟩
    have hbody := (hleaf_sp k.1 (by omega)).2.2
    dsimp only [refFn] at hm
    cases ho : origs[k.1]'(by omega) with
    | term c =>
      rw [ho] at hbody
      have h1 : F[k.1].length = 1 := by
        have : F[k.1] = [c] := by simpa [hF_eq] using hbody
        rw [this]; rfl
      omega
    | nt z =>
      rw [ho] at hbody hm
      obtain ⟨hz, _, _, _⟩ := hbody
      simp only [hz, ↓reduceDIte] at hm
      rcases hm with ⟨rfl, rfl⟩
      have hsp := hspan_mem ⟨z, hz⟩
      obtain ⟨_, _, _, hlt, _, _, _⟩ := hint_sp z _ _ hsp
      rw [Nat.sub_add_cancel (by omega)]
      exact ParseTree.mem_subtreeSpans_of_mem_internalSpans hsp
    | rep p y r ls =>
      rw [ho] at hbody hm
      obtain ⟨_, _, _, _, _, _, _, _, hsub1, hsub2, _⟩ := hbody
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using hsub1
      · simpa using hsub2
    | trunc p y c e =>
      rw [ho] at hbody hm
      obtain ⟨_, hy, _⟩ := hbody
      simp only [hy, ↓reduceDIte] at hm
      rcases hm with ⟨rfl, rfl⟩
      have hsp := hspan_mem ⟨y, hy⟩
      obtain ⟨_, _, _, hlt, _, _, _⟩ := hint_sp y _ _ hsp
      rw [Nat.sub_add_cancel (by omega)]
      exact ParseTree.mem_subtreeSpans_of_mem_internalSpans hsp
  let depthFn : Fin F.length → ℕ := fun k =>
    if F[k.1].length = 1 then 0 else originDepth (origs[k.1]'(by omega))
  have href_valid : ∀ k : Fin F.length, 1 < F[k.1].length →
      match refFn k with
      | .typeA i j =>
          i ≤ j ∧ j < k.1 ∧
            F[k.1] = slice T (factorStarts F i) (factorStarts F (j + 1))
      | .typeB i r =>
          0 < k.1 ∧ i ≤ k.1 - 1 ∧ 3 ≤ r ∧
            F[k.1] = repeatStr (slice T (factorStarts F i) (factorStarts F k.1)) (r - 1)
      | .typeC i j b =>
          i ≤ j ∧ j < F.length ∧ (k.1 < i ∨ j < k.1) ∧
            b + F[k.1].length ≤ factorStarts F (j + 1) - factorStarts F i ∧
            F[k.1] = slice (slice T (factorStarts F i) (factorStarts F (j + 1)))
              b (b + F[k.1].length) := by
    intro k hlen
    have hbody := (hleaf_sp k.1 (by omega)).2.2
    dsimp only [refFn]
    cases ho : origs[k.1]'(by omega) with
    | term c =>
      rw [ho] at hbody
      have : F[k.1].length = 1 := by
        have h' : F[k.1] = [c] := by simpa [hF_eq] using hbody
        rw [h']; rfl
      omega
    | nt z =>
      rw [ho] at hbody
      obtain ⟨hz, _, hwe, hloc⟩ := hbody
      simp only [hz, ↓reduceDIte]
      rcases hloc with hmem0 | ⟨a, b, hmem, hble⟩
      · simp at hmem0
      · have hsp := hspan_mem ⟨z, hz⟩
        obtain ⟨ha_eq, hb_eq⟩ := hspan_uniq z _ _ a b hsp hmem
        obtain ⟨_, _, _, hab, hbl, hfl, _⟩ := hint_sp z _ _ hsp
        have hsub : spanB ⟨z, hz⟩ - 1 + 1 = spanB ⟨z, hz⟩ := by omega
        refine ⟨by omega, by omega, ?_⟩
        rw [hsub, slice_factorStarts_eq hfac (by omega)]
        have hwe' : F[k.1] = G.expand ⟨z, hz⟩ := by simpa [hF_eq] using hwe
        rw [hwe']
        simpa only [Nat.sub_zero, ← hF_eq] using hfl.symm
    | rep p y r ls =>
      rw [ho] at hbody
      obtain ⟨_, hy, _, _, hr3, _, _, hls2, _, _, hfl, hwe, _⟩ := hbody
      refine ⟨by omega, by omega, hr3, ?_⟩
      rw [slice_factorStarts_eq hfac (by omega)]
      have hwe' : F[k.1] = repeatStr (G.expand ⟨y, hy⟩) (r - 1) := by simpa [hF_eq] using hwe
      have hfl' : ((F.drop ls).take (k.1 - ls)).flatten = G.expand ⟨y, hy⟩ := by
        simpa only [Nat.sub_zero, Nat.zero_add, ← hF_eq] using hfl
      rw [hwe', hfl']
    | trunc p y c e =>
      rw [ho] at hbody
      obtain ⟨hp, hy, _, hyp, hrp, _, hce, hel, hwe⟩ := hbody
      simp only [hy, ↓reduceDIte]
      have hsp := hspan_mem ⟨y, hy⟩
      obtain ⟨_, _, _, hab, hbl, hfl, hdp_y⟩ := hint_sp y _ _ hsp
      have hsub : spanB ⟨y, hy⟩ - 1 + 1 = spanB ⟨y, hy⟩ := by omega
      have hnot_in : k.1 < spanA ⟨y, hy⟩ ∨ spanB ⟨y, hy⟩ - 1 < k.1 := by
        by_contra h
        push Not at h
        have hd := hdp_y k.1 (by omega) (by omega) (by omega)
        rw [ho] at hd
        simp only [originDepth] at hd
        omega
      have hsl : slice T (factorStarts F (spanA ⟨y, hy⟩)) (factorStarts F (spanB ⟨y, hy⟩)) =
          G.expand ⟨y, hy⟩ := by
        rw [slice_factorStarts_eq hfac (by omega)]
        simpa only [Nat.sub_zero, ← hF_eq] using hfl
      have hlen_y : factorStarts F (spanB ⟨y, hy⟩) - factorStarts F (spanA ⟨y, hy⟩) =
          (G.expand ⟨y, hy⟩).length := by
        rw [← hsl, length_slice (factorStarts_le_length hfac _)]
      have hwe' : F[k.1] = slice (G.expand ⟨y, hy⟩) c e := by simpa [hF_eq] using hwe
      have hlen_fk : F[k.1].length = e - c := by rw [hwe', length_slice hel]
      refine ⟨by omega, by omega, hnot_in, ?_, ?_⟩
      · rw [hsub, hlen_y, hlen_fk]; omega
      · rw [hsub, hsl, hlen_fk, Nat.add_sub_cancel' (le_of_lt hce)]
        exact hwe'
  let S : ValidReferenceStructure T F :=
    { isFac := hfac
      ref := refFn
      ref_valid := href_valid
      laminar := by
        rintro u₁ v₁ u₂ v₂ ⟨a₁, b₁, h₁, rfl, rfl⟩ ⟨a₂, b₂, h₂, rfl, rfl⟩
        have hb₁ := ParseTree.subtreeSpans_bounds (href_to_subtree a₁ b₁ h₁)
        have hb₂ := ParseTree.subtreeSpans_bounds (href_to_subtree a₂ b₂ h₂)
        rw [nonCrossing_factorStarts_iff hfac (by omega) (by omega) (by omega) (by omega)]
        exact ParseTree.subtreeSpans_nonCrossing
          (href_to_subtree a₁ b₁ h₁) (href_to_subtree a₂ b₂ h₂)
      typeB_not_mem := by
        rintro k hlen hB ⟨a, b, hab, hsu, hsv⟩
        have hba := ParseTree.subtreeSpans_bounds (href_to_subtree a b hab)
        have ha_eq : a = k.1 := factorStarts_inj hfac (by omega) (by omega) hsu.symm
        have hb_eq : b = k.1 + 1 := factorStarts_inj hfac (by omega) (by omega) hsv.symm
        subst ha_eq hb_eq
        have hbody := (hleaf_sp k.1 (by omega)).2.2
        dsimp only [refFn] at hB
        cases ho : origs[k.1]'(by omega) with
        | term _ => rw [ho] at hB; simp at hB
        | nt z =>
          rw [ho] at hB; dsimp only at hB; split_ifs at hB <;> simp at hB
        | trunc _ y _ _ =>
          rw [ho] at hB; dsimp only at hB; split_ifs at hB <;> simp at hB
        | rep p y r ls =>
          rw [ho] at hbody
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hni, hnr⟩ := hbody
          rcases hab with ⟨k', hlen', hm'⟩
          have hbody' := (hleaf_sp k'.1 (by omega)).2.2
          dsimp only [refFn] at hm'
          cases ho' : origs[k'.1]'(by omega) with
          | term c =>
            rw [ho'] at hbody'
            have : F[k'.1].length = 1 := by
              have h' : F[k'.1] = [c] := by simpa [hF_eq] using hbody'
              rw [h']; rfl
            omega
          | nt z' =>
            rw [ho'] at hbody' hm'
            obtain ⟨hz', _⟩ := hbody'
            simp only [hz', ↓reduceDIte] at hm'
            rcases hm' with ⟨h1, h2⟩
            have hsp := hspan_mem ⟨z', hz'⟩
            obtain ⟨_, _, _, hlt, _, _, _⟩ := hint_sp z' _ _ hsp
            have heq : (spanA ⟨z', hz'⟩, spanB ⟨z', hz'⟩) = (k.1, k.1 + 1) := by
              ext <;> omega
            exact hni z' _ _ hsp (by simpa using heq)
          | rep p' y' r' ls' =>
            rw [ho'] at hm'
            have hnr' := hnr k'.1 (by omega)
            rw [ho'] at hnr'
            rcases hm' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hnr'.1 (by ext <;> omega)
            · exact hnr'.2 (by ext <;> omega)
          | trunc p' y' c' e' =>
            rw [ho'] at hbody' hm'
            obtain ⟨_, hy', _⟩ := hbody'
            simp only [hy', ↓reduceDIte] at hm'
            rcases hm' with ⟨h1, h2⟩
            have hsp := hspan_mem ⟨y', hy'⟩
            obtain ⟨_, _, _, hlt, _, _, _⟩ := hint_sp y' _ _ hsp
            have heq : (spanA ⟨y', hy'⟩, spanB ⟨y', hy'⟩) = (k.1, k.1 + 1) := by
              ext <;> omega
            exact hni y' _ _ hsp (by simpa using heq)
      depth := depthFn
      depth_one := fun k h1 => by simp [depthFn, h1]
      depth_gt := by
        intro k hlen t' ht1 ht2
        have hkne : F[k.1].length ≠ 1 := by omega
        have hbody := (hleaf_sp k.1 (by omega)).2.2
        dsimp only [depthFn]
        simp only [hkne, ↓reduceIte]
        by_cases ht1' : F[t'.1].length = 1
        · simp only [ht1', ↓reduceIte]
          cases ho : origs[k.1]'(by omega) with
          | term c =>
            rw [ho] at hbody
            have : F[k.1].length = 1 := by
              have h' : F[k.1] = [c] := by simpa [hF_eq] using hbody
              rw [h']; rfl
            omega
          | nt _ => simp [originDepth]
          | rep _ _ _ _ => simp [originDepth]
          | trunc _ _ _ _ => simp [originDepth]
        · simp only [ht1', ↓reduceIte]
          dsimp only [refFn] at ht1 ht2
          cases ho : origs[k.1]'(by omega) with
          | term c =>
            rw [ho] at hbody
            have : F[k.1].length = 1 := by
              have h' : F[k.1] = [c] := by simpa [hF_eq] using hbody
              rw [h']; rfl
            omega
          | nt z =>
            rw [ho] at hbody ht1 ht2
            obtain ⟨hz, _⟩ := hbody
            simp only [hz, ↓reduceDIte, FactorRef.leftIdx, FactorRef.rightIdx] at ht1 ht2
            have hsp := hspan_mem ⟨z, hz⟩
            obtain ⟨_, _, _, hlt, _, _, hdp_z⟩ := hint_sp z _ _ hsp
            have := hdp_z t'.1 (by omega) (by omega) (by omega)
            dsimp only [origs, originDepth] at this ⊢; omega
          | rep p y r ls =>
            rw [ho] at hbody ht1 ht2
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hdp_r, _⟩ := hbody
            simp only [FactorRef.leftIdx, FactorRef.rightIdx] at ht1 ht2
            have hpos : 0 < k.1 := by
              have hv := href_valid k hlen
              simp only [refFn, ho] at hv; exact hv.1
            have := hdp_r t'.1 (by omega) (by omega) (by omega)
            dsimp only [origs, originDepth] at this ⊢; omega
          | trunc p y c e =>
            rw [ho] at hbody ht1 ht2
            obtain ⟨_, hy, _, hyp, _⟩ := hbody
            simp only [hy, ↓reduceDIte, FactorRef.leftIdx, FactorRef.rightIdx] at ht1 ht2
            have hsp := hspan_mem ⟨y, hy⟩
            obtain ⟨_, _, _, hlt, _, _, hdp_y⟩ := hint_sp y _ _ hsp
            have := hdp_y t'.1 (by omega) (by omega) (by omega)
            dsimp only [origs, originDepth] at this ⊢; omega }
  refine ⟨S, ?_⟩
  rw [ValidReferenceStructure.numTypeC, G.numTrunc_eq_card]
  have htrunc_parent : ∀ k : Fin F.length,
      k ∈ Finset.univ.filter (fun k : Fin F.length =>
        decide (1 < F[k.1].length) && (S.ref k).isTypeC) →
      ∃ p : Fin G.size, (G.rule p).isTrunc = true ∧
        (p.1, k.1, k.1 + 1) ∈ t.internalSpans 0 := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hk
    have hbody := (hleaf_sp k.1 (by omega)).2.2
    dsimp only [S, refFn] at hk
    cases ho : origs[k.1]'(by omega) with
    | term _ => rw [ho] at hk; simp at hk
    | nt z =>
      rw [ho] at hk; dsimp only at hk; split_ifs at hk <;> simp at hk
    | rep _ _ _ _ => rw [ho] at hk; simp at hk
    | trunc p y c e =>
      rw [ho] at hbody
      obtain ⟨hp, _, _, _, hrp, hsp, _, _, _⟩ := hbody
      exact ⟨⟨p, hp⟩, by simp [hrp], by simpa using hsp⟩
  refine Finset.card_le_card_of_injOn
    (fun k => if hk : k ∈ Finset.univ.filter (fun k : Fin F.length =>
        decide (1 < F[k.1].length) && (S.ref k).isTypeC) then
      (htrunc_parent k hk).choose else G.start) ?_ ?_
  · intro k hk
    simp only [Finset.mem_coe] at hk ⊢
    simp only [hk, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (htrunc_parent k hk).choose_spec.1
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe] at hk₁ hk₂
    simp only [hk₁, hk₂, ↓reduceDIte] at heq
    have h1 := (htrunc_parent k₁ hk₁).choose_spec.2
    have h2 := (htrunc_parent k₂ hk₂).choose_spec.2
    rw [heq] at h1
    exact Fin.ext (hspan_uniq _ _ _ _ _ h1 h2).1

end ForwardDirection

end Papers.arxiv_2509_11602
