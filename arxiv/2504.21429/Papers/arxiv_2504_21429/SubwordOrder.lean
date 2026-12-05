module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Aristote, "Active Learning of
   Upward-Closed Sets of Words", arXiv:2504.21429, https://arxiv.org/abs/2504.21429, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2025.16. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.List.Forall2
public import Mathlib.Order.Ideal
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.WellQuasiOrder

import Mathlib.Data.Finset.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Common

/-!
# Subword Quasi-Ordering, Well Quasi-Orders, Ideals, and `*`-Products

Foundational definitions and order-theoretic results for Quentin Aristote's
*Active Learning of Upward-Closed Sets of Words* (`arXiv:2504.21429`, Sections 1 and 2).

## Main definitions

* `Papers.arxiv_2504_21429.Subword`: finite words over a quasi-ordered alphabet equipped with
  the subword preorder `List.SublistForall₂ (· ≤ ·)` and free-monoid multiplication.
* `Papers.arxiv_2504_21429.IsBasis`, `Papers.arxiv_2504_21429.IsMinimalBasis`, and
  `Papers.arxiv_2504_21429.pruneBasis`: bases, inclusion-minimal bases, and computable
  redundancy pruning in any decidable preorder.
* `Papers.arxiv_2504_21429.AtomicExpr` and `Papers.arxiv_2504_21429.StarProduct`:
  atomic expressions `σ?` and `(Σ')*` and their finite concatenations (`*`-products).

## Main results

* `Papers.arxiv_2504_21429.Subword.instWellQuasiOrderedLE`: Higman's lemma via Mathlib's
  `Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂` (along with subword prefix and
  suffix monotonicity helpers `sublistForall₂_append_left` and `sublistForall₂_append_right`).
* `Papers.arxiv_2504_21429.wellQuasiOrderedLE_iff_forall_exists_finite_basis`: equivalence
  between WQO and finite bases for all upwards-closed sets.
* `Papers.arxiv_2504_21429.isIdeal_iff_joinIrreducible` and
  `Papers.arxiv_2504_21429.exists_finset_ideals_iUnion_eq`: join-irreducibility
  characterization and finite-ideal decomposition of downwards-closed sets in WQOs.
* `Papers.arxiv_2504_21429.StarProduct.isIdeal`: every `*`-product specifies an ideal of
  `(Σ*, ⪯*)`.
* `Papers.arxiv_2504_21429.isRegular_of_isUpperSet_subword`: every upwards-closed subset of
  `(Σ*, ⪯*)` over a finite quasi-ordered alphabet is a regular language.
-/

public section

namespace Papers.arxiv_2504_21429

universe u v

/-! ### Subword quasi-order on finite words -/

/-- Finite words over an alphabet `α` equipped with the subword quasi-order
`List.SublistForall₂ (· ≤ ·)`. -/
@[ext]
structure Subword (α : Type u) where
  /-- The underlying list of letters. -/
  toList : List α
  deriving DecidableEq

namespace Subword

variable {α : Type u}

/-- Embed a list of letters as a `Subword`. -/
@[expose] def ofList (w : List α) : Subword α := ⟨w⟩

@[simp] theorem toList_ofList (w : List α) : (ofList w).toList = w := by rfl

@[simp] theorem ofList_toList (w : Subword α) : ofList w.toList = w := by rfl

/-- Bijection between `Subword α` and `List α`. -/
@[expose, simps]
def equivList : Subword α ≃ List α where
  toFun := toList
  invFun := ofList
  left_inv _ := rfl
  right_inv _ := rfl

instance : Monoid (Subword α) where
  one := ⟨[]⟩
  mul u v := ⟨u.toList ++ v.toList⟩
  mul_assoc u v w := by
    apply Subword.ext
    exact List.append_assoc u.toList v.toList w.toList
  one_mul u := by
    apply Subword.ext
    exact List.nil_append u.toList
  mul_one u := by
    apply Subword.ext
    exact List.append_nil u.toList

@[simp] theorem toList_one : (1 : Subword α).toList = [] := by rfl

@[simp] theorem toList_mul (u v : Subword α) : (u * v).toList = u.toList ++ v.toList := by rfl

/-- Monoid isomorphism between `Subword α` and `FreeMonoid α`. -/
@[expose, simps]
def toFreeMonoid : Subword α ≃* FreeMonoid α where
  toFun w := FreeMonoid.ofList w.toList
  invFun w := ⟨FreeMonoid.toList w⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

section Preorder

variable [Preorder α]

instance instPreorder : Preorder (Subword α) where
  le u v := List.SublistForall₂ (· ≤ ·) u.toList v.toList
  le_refl u := List.SublistForall₂.is_refl.refl u.toList
  le_trans u v w := List.SublistForall₂.is_trans.trans u.toList v.toList w.toList

/-- Subword inequality expressed directly via `List.SublistForall₂`. -/
theorem le_iff (u v : Subword α) :
    u ≤ v ↔ List.SublistForall₂ (· ≤ ·) u.toList v.toList := Iff.rfl

@[simp] theorem one_le (w : Subword α) : (1 : Subword α) ≤ w :=
  List.SublistForall₂.nil

/-- Append monotonicity for `List.SublistForall₂`. -/
theorem sublistForall₂_append {u₁ u₂ v₁ v₂ : List α}
    (hu : List.SublistForall₂ (· ≤ ·) u₁ u₂) (hv : List.SublistForall₂ (· ≤ ·) v₁ v₂) :
    List.SublistForall₂ (· ≤ ·) (u₁ ++ v₁) (u₂ ++ v₂) := by
  induction hu with
  | nil =>
    rename_i l
    induction l with
    | nil => exact hv
    | cons a l ih => exact List.SublistForall₂.cons_right ih
  | cons hab _ ih => exact List.SublistForall₂.cons hab ih
  | cons_right _ ih => exact List.SublistForall₂.cons_right ih

/-- Splitting a subword of a concatenation `u ++ v`. -/
theorem sublistForall₂_append_right_iff {w u v : List α} :
    List.SublistForall₂ (· ≤ ·) w (u ++ v) ↔
      ∃ w₁ w₂ : List α, w = w₁ ++ w₂ ∧
        List.SublistForall₂ (· ≤ ·) w₁ u ∧ List.SublistForall₂ (· ≤ ·) w₂ v := by
  constructor
  · intro h
    induction u generalizing w with
    | nil => exact ⟨[], w, rfl, List.SublistForall₂.nil, h⟩
    | cons a u ih =>
      cases h with
      | nil => exact ⟨[], [], rfl, List.SublistForall₂.nil, List.SublistForall₂.nil⟩
      | @cons b _ w' _ hab h' =>
        obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := ih h'
        exact ⟨b :: w₁, w₂, rfl, List.SublistForall₂.cons hab hw₁, hw₂⟩
      | cons_right h' =>
        obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := ih h'
        exact ⟨w₁, w₂, rfl, List.SublistForall₂.cons_right hw₁, hw₂⟩
  · rintro ⟨w₁, w₂, rfl, hw₁, hw₂⟩
    exact sublistForall₂_append hw₁ hw₂

/-- Prefix is always a subword. -/
theorem sublistForall₂_append_left (u v : List α) :
    List.SublistForall₂ (· ≤ ·) u (u ++ v) := by
  simpa using sublistForall₂_append (List.SublistForall₂.is_refl.refl u) List.SublistForall₂.nil

/-- Suffix is always a subword. -/
theorem sublistForall₂_append_right (u v : List α) :
    List.SublistForall₂ (· ≤ ·) v (u ++ v) := by
  simpa using sublistForall₂_append List.SublistForall₂.nil (List.SublistForall₂.is_refl.refl v)

/-- Subword ordering is monotone under concatenation. -/
theorem mul_mono {u₁ u₂ v₁ v₂ : Subword α} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    u₁ * v₁ ≤ u₂ * v₂ :=
  sublistForall₂_append hu hv

/-- Paper's inductive definition of the subword ordering (`main.tex` lines 253–255). -/
inductive PaperSubwordRel : List α → List α → Prop
  | nil (w : List α) : PaperSubwordRel [] w
  | single {a b : α} : a ≤ b → PaperSubwordRel [a] [b]
  | append {u u' v v' : List α} :
      PaperSubwordRel u u' → PaperSubwordRel v v' → PaperSubwordRel (u ++ v) (u' ++ v')

/-- The paper's inductive subword relation coincides with `List.SublistForall₂ (· ≤ ·)`. -/
theorem paperSubwordRel_iff_sublistForall₂ (u v : List α) :
    PaperSubwordRel u v ↔ List.SublistForall₂ (· ≤ ·) u v := by
  constructor
  · intro h
    induction h with
    | nil w => exact List.SublistForall₂.nil
    | single hab => exact List.SublistForall₂.cons hab List.SublistForall₂.nil
    | append _ _ ih₁ ih₂ => exact sublistForall₂_append ih₁ ih₂
  · intro h
    induction h with
    | nil => exact PaperSubwordRel.nil _
    | @cons a b l₁ l₂ hab _ ih =>
      simpa using PaperSubwordRel.append (PaperSubwordRel.single hab) ih
    | @cons_right a l₁ l₂ _ ih =>
      simpa using PaperSubwordRel.append (PaperSubwordRel.nil [a]) ih

/-- Linear-time computable decision procedure for `List.SublistForall₂ (· ≤ ·)`. -/
def decideLe [DecidableLE α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: u, b :: v =>
    if a ≤ b then decideLe u v else decideLe (a :: u) v

/-- Soundness and completeness of `decideLe`. -/
theorem decideLe_eq_true_iff [DecidableLE α] (u v : List α) :
    decideLe u v = true ↔ List.SublistForall₂ (· ≤ ·) u v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => simp [decideLe, List.SublistForall₂.nil]
    | cons a u =>
      simp only [decideLe, Bool.false_eq_true, false_iff]
      intro h; cases h
  | cons b v ih =>
    cases u with
    | nil => simp [decideLe, List.SublistForall₂.nil]
    | cons a u =>
      simp only [decideLe]
      by_cases hab : a ≤ b
      · simp only [hab, ↓reduceIte, ih]
        constructor
        · intro huv; exact List.SublistForall₂.cons hab huv
        · intro h
          cases h with
          | cons _ huv => exact huv
          | cons_right huv =>
            exact List.SublistForall₂.is_trans.trans u (a :: u) v
              (List.tail_sublistForall₂_self (a :: u)) huv
      · simp only [hab, ↓reduceIte, ih]
        constructor
        · intro huv; exact List.SublistForall₂.cons_right huv
        · intro h
          cases h with
          | cons hab' _ => exact absurd hab' hab
          | cons_right huv => exact huv

instance instDecidableLE [DecidableLE α] : DecidableLE (Subword α) :=
  fun u v => decidable_of_iff (decideLe u.toList v.toList = true)
    (decideLe_eq_true_iff u.toList v.toList)

/-- **Higman's lemma**: if `(α, ≤)` is a WQO, then `(Subword α, ≤)` is a WQO. -/
instance instWellQuasiOrderedLE [WellQuasiOrderedLE α] : WellQuasiOrderedLE (Subword α) := by
  refine ⟨fun f => ?_⟩
  have hpwo : (Set.univ : Set α).PartiallyWellOrderedOn (· ≤ ·) := fun g =>
    wellQuasiOrdered_le (fun n => (g n).1)
  have hlist := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·) hpwo
  exact hlist (fun n => ⟨(f n).toList, fun x _ => Set.mem_univ x⟩)

/-- Finite quasi-ordered alphabets yield well quasi-ordered subword preorders. -/
theorem finite_wellQuasiOrderedLE [Finite α] : WellQuasiOrderedLE (Subword α) := by
  have : WellQuasiOrderedLE α := Finite.to_wellQuasiOrderedLE
  infer_instance

end Preorder

end Subword

/-! ### Bases, minimal bases, and WQO characterizations -/

section Basis

variable {X : Type u} [Preorder X]

/-- `B` is a basis of `U` if `U` is the upward closure of `B`. -/
def IsBasis (U B : Set X) : Prop :=
  (upperClosure B : Set X) = U

/-- Characterization of `IsBasis`. -/
theorem isBasis_iff {U B : Set X} : IsBasis U B ↔ (upperClosure B : Set X) = U :=
  Iff.rfl

/-- `B` is a minimal basis of `U` if it is a basis of `U` containing no strictly smaller basis. -/
def IsMinimalBasis (U B : Set X) : Prop :=
  IsBasis U B ∧ ∀ B' : Set X, B' ⊂ B → ¬ IsBasis U B'

/-- A basis is inclusion-minimal iff it is an antichain. -/
theorem isMinimalBasis_iff_isBasis_antichain {U B : Set X} :
    IsMinimalBasis U B ↔ IsBasis U B ∧ IsAntichain (· ≤ ·) B := by
  constructor
  · rintro ⟨hB, hmin⟩
    refine ⟨hB, fun x hx y hy hne hxy => ?_⟩
    have hss : B \ {y} ⊂ B := ⟨Set.sdiff_subset, fun h => (h hy).2 rfl⟩
    apply hmin (B \ {y}) hss
    rw [IsBasis, ← hB]
    ext z
    simp only [SetLike.mem_coe, mem_upperClosure]
    constructor
    · rintro ⟨b, ⟨hb, _⟩, hbz⟩; exact ⟨b, hb, hbz⟩
    · rintro ⟨b, hb, hbz⟩
      by_cases hby : b = y
      · subst hby
        exact ⟨x, ⟨hx, hne⟩, hxy.trans hbz⟩
      · exact ⟨b, ⟨hb, hby⟩, hbz⟩
  · rintro ⟨hB, hanti⟩
    refine ⟨hB, fun B' hss hB' => ?_⟩
    obtain ⟨b, hb, hb'⟩ := Set.exists_of_ssubset hss
    have hbU : b ∈ U := by
      rw [← hB]
      exact subset_upperClosure hb
    rw [← hB'] at hbU
    obtain ⟨b', hb'mem, hb'le⟩ := hbU
    have hne : b' ≠ b := fun heq => hb' (heq ▸ hb'mem)
    exact hanti (hss.subset hb'mem) hb hne hb'le

/-- A preorder is a WQO iff every upwards-closed subset has a finite basis
(`main.tex` lines 244–246). -/
theorem wellQuasiOrderedLE_iff_forall_exists_finite_basis :
    WellQuasiOrderedLE X ↔ ∀ U : Set X, IsUpperSet U → ∃ B : Set X, B.Finite ∧ IsBasis U B := by
  constructor
  · intro hWQO U hU
    by_contra hno
    push Not at hno
    have hstep : ∀ (xs : List X), (∀ x ∈ xs, x ∈ U) →
        ∃ y ∈ U, ∀ x ∈ xs, ¬ (x ≤ y) := by
      intro xs hxs
      by_contra hall
      push Not at hall
      apply hno {x | x ∈ xs} xs.finite_toSet
      rw [IsBasis]
      ext z
      simp only [SetLike.mem_coe, mem_upperClosure, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, hle⟩; exact hU hle (hxs x hx)
      · intro hz
        obtain ⟨x, hx, hle⟩ := hall z hz
        exact ⟨x, hx, hle⟩
    -- Recursively build an infinite bad sequence stored as reversed prefixes.
    let seq : ∀ n : ℕ, { xs : List X // xs.length = n ∧ (∀ x ∈ xs, x ∈ U) ∧
        ∀ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length), i < j → ¬ (xs[i] ≤ xs[j]) } :=
      Nat.rec
        ⟨[], rfl, (fun _ h => by cases h), (fun _ _ hi => by cases hi)⟩
        (fun n ih =>
          let y := Classical.choose (hstep ih.1 ih.2.2.1)
          let hy := Classical.choose_spec (hstep ih.1 ih.2.2.1)
          ⟨ih.1 ++ [y], by simp [ih.2.1],
            fun x hx => by
              rcases List.mem_append.mp hx with h | h
              · exact ih.2.2.1 x h
              · rw [List.mem_singleton.mp h]; exact hy.1,
            fun i j hi hj hij => by
              have hlen : (ih.1 ++ [y]).length = ih.1.length + 1 := by simp
              have hj' : j < ih.1.length + 1 := by omega
              have hi' : i < ih.1.length := by omega
              rw [List.getElem_append_left hi']
              by_cases hjeq : j = ih.1.length
              · subst hjeq
                rw [List.getElem_append_right (le_refl _)]
                simp only [Nat.sub_self, List.getElem_cons_zero]
                exact hy.2 ih.1[i] (List.getElem_mem hi')
              · have hjlt : j < ih.1.length := by omega
                rw [List.getElem_append_left hjlt]
                exact ih.2.2.2 i j hi' hjlt hij⟩)
    have hcompat : ∀ m n : ℕ, (hmn : m < n) →
        (seq n).1[m]'(by rw [(seq n).2.1]; exact hmn) =
          (seq (m + 1)).1[m]'(by rw [(seq (m + 1)).2.1]; exact Nat.lt_succ_self m) := by
      intro m n hmn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hmk : m = k
        · subst hmk; rfl
        · have hlt : m < k := by omega
          have hm' : m < (seq k).1.length := by rw [(seq k).2.1]; exact hlt
          change ((seq k).1 ++ [_])[m]'(by simp; omega) = _
          rw [List.getElem_append_left hm']
          exact ih hlt
    let f : ℕ → X := fun n =>
      (seq (n + 1)).1[n]'(by rw [(seq (n + 1)).2.1]; exact Nat.lt_succ_self n)
    obtain ⟨m, n, hmn, hle⟩ := hWQO.wqo f
    have hm' : m < (seq (n + 1)).1.length := by rw [(seq (n + 1)).2.1]; omega
    have hn' : n < (seq (n + 1)).1.length := by rw [(seq (n + 1)).2.1]; omega
    have h1 : f m = (seq (n + 1)).1[m]'hm' := (hcompat m (n + 1) (by omega)).symm
    have h2 : f n = (seq (n + 1)).1[n]'hn' := rfl
    rw [h1, h2] at hle
    exact (seq (n + 1)).2.2.2 m n hm' hn' hmn hle
  · intro hbasis
    refine ⟨fun f => ?_⟩
    let U : Set X := (upperClosure (Set.range f) : Set X)
    obtain ⟨B, hBfin, hB⟩ := hbasis U (upperClosure (Set.range f)).upper
    have hBsub : ∀ b ∈ B, ∃ k : ℕ, f k ≤ b := by
      intro b hb
      have hbU : b ∈ U := by rw [← hB]; exact subset_upperClosure hb
      obtain ⟨_, ⟨k, rfl⟩, hkb⟩ := hbU
      exact ⟨k, hkb⟩
    let idx : B → ℕ := fun b => Classical.choose (hBsub b.1 b.2)
    have hidx : ∀ b : B, f (idx b) ≤ b.1 := fun b => Classical.choose_spec (hBsub b.1 b.2)
    have : Finite B := hBfin.to_subtype
    have : Fintype B := Fintype.ofFinite B
    let N : ℕ := (Finset.univ.image idx).sup id + 1
    have hN : ∀ b : B, idx b < N := by
      intro b
      have hle : idx b ≤ (Finset.univ.image idx).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem idx (Finset.mem_univ b))
      omega
    have hfN : f N ∈ U := subset_upperClosure ⟨N, rfl⟩
    rw [← hB] at hfN
    obtain ⟨b, hb, hbfN⟩ := hfN
    exact ⟨idx ⟨b, hb⟩, N, hN ⟨b, hb⟩, (hidx ⟨b, hb⟩).trans hbfN⟩

/-- Auxiliary worker for computable basis minimization on any decidable preorder. -/
private def pruneBasisAux [DecidableLE X] : List X → List X → List X
  | [], acc => acc.reverse
  | x :: xs, acc =>
    if acc.any (fun y => decide (y ≤ x)) then
      pruneBasisAux xs acc
    else
      pruneBasisAux xs (x :: acc.filter (fun y => !decide (x ≤ y)))

/-- Computably removes redundant elements from a finite basis list `B`, yielding a duplicate-free
minimal basis (`main.tex` lines 354–356). -/
def pruneBasis [DecidableLE X] (B : List X) : List X :=
  pruneBasisAux B []

private theorem pruneBasisAux_spec [DecidableLE X] (xs acc : List X)
    (hnd : acc.Nodup) (hanti : IsAntichain (· ≤ ·) {z | z ∈ acc}) :
    let res := pruneBasisAux xs acc
    res.Nodup ∧
      IsAntichain (· ≤ ·) {z | z ∈ res} ∧
      {z | z ∈ res} ⊆ {z | z ∈ xs} ∪ {z | z ∈ acc} ∧
      (upperClosure ({z | z ∈ res} : Set X) : Set X) =
        (upperClosure ({z | z ∈ xs} ∪ {z | z ∈ acc} : Set X) : Set X) := by
  induction xs generalizing acc with
  | nil =>
    refine ⟨List.nodup_reverse.mpr hnd, ?_, ?_, ?_⟩
    · simpa [pruneBasisAux] using hanti
    · intro z hz
      simp only [pruneBasisAux, Set.mem_ofPred_eq, List.mem_reverse] at hz
      exact Or.inr hz
    · ext z
      simp [pruneBasisAux]
  | cons x xs ih =>
    simp only [pruneBasisAux]
    split_ifs with hdom
    · obtain ⟨y, hyacc, hyx⟩ := List.any_eq_true.mp hdom
      have hyx' : y ≤ x := of_decide_eq_true hyx
      obtain ⟨h1, h2, h3, h4⟩ := ih acc hnd hanti
      refine ⟨h1, h2, ?_, ?_⟩
      · intro z hz
        rcases h3 hz with hzs | hza
        · exact Or.inl (List.mem_cons_of_mem x hzs)
        · exact Or.inr hza
      · rw [h4]
        ext z
        simp only [SetLike.mem_coe, mem_upperClosure, Set.mem_union, Set.mem_ofPred_eq,
          List.mem_cons]
        constructor
        · rintro ⟨w, hw | hw, hwz⟩
          · exact ⟨w, Or.inl (Or.inr hw), hwz⟩
          · exact ⟨w, Or.inr hw, hwz⟩
        · rintro ⟨w, (rfl | hw) | hw, hwz⟩
          · exact ⟨y, Or.inr hyacc, hyx'.trans hwz⟩
          · exact ⟨w, Or.inl hw, hwz⟩
          · exact ⟨w, Or.inr hw, hwz⟩
    · have hnodom : ∀ y ∈ acc, ¬ (y ≤ x) := by
        intro y hy hyx
        exact hdom (List.any_eq_true.mpr ⟨y, hy, decide_eq_true hyx⟩)
      let acc' := acc.filter (fun y => !decide (x ≤ y))
      have hnd' : (x :: acc').Nodup := by
        refine List.nodup_cons.mpr ⟨?_, hnd.filter _⟩
        intro hx
        have h1 := (List.mem_filter.mp hx).2
        simp at h1
      have hanti' : IsAntichain (· ≤ ·) {z | z ∈ x :: acc'} := by
        intro a ha b hb hne hab
        simp only [Set.mem_ofPred_eq, List.mem_cons] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · exact hne rfl
        · have h1 := (List.mem_filter.mp hb').2
          simp [hab] at h1
        · exact hnodom a (List.mem_filter.mp ha').1 hab
        · exact hanti (List.mem_filter.mp ha').1 (List.mem_filter.mp hb').1 hne hab
      obtain ⟨h1, h2, h3, h4⟩ := ih (x :: acc') hnd' hanti'
      refine ⟨h1, h2, ?_, ?_⟩
      · intro z hz
        rcases h3 hz with hzs | hza
        · exact Or.inl (List.mem_cons_of_mem x hzs)
        · simp only [Set.mem_ofPred_eq, List.mem_cons] at hza
          rcases hza with rfl | hzf
          · exact Or.inl List.mem_cons_self
          · exact Or.inr (List.mem_filter.mp hzf).1
      · rw [h4]
        ext z
        simp only [SetLike.mem_coe, mem_upperClosure, Set.mem_union, Set.mem_ofPred_eq,
          List.mem_cons]
        constructor
        · rintro ⟨w, hw | (rfl | hw), hwz⟩
          · exact ⟨w, Or.inl (Or.inr hw), hwz⟩
          · exact ⟨w, Or.inl (Or.inl rfl), hwz⟩
          · exact ⟨w, Or.inr (List.mem_filter.mp hw).1, hwz⟩
        · rintro ⟨w, (rfl | hw) | hw, hwz⟩
          · exact ⟨w, Or.inr (Or.inl rfl), hwz⟩
          · exact ⟨w, Or.inl hw, hwz⟩
          · by_cases hxw : x ≤ w
            · exact ⟨x, Or.inr (Or.inl rfl), hxw.trans hwz⟩
            · refine ⟨w, Or.inr (Or.inr ?_), hwz⟩
              exact List.mem_filter.mpr ⟨hw, by simp [hxw]⟩

/-- `pruneBasis B` is duplicate-free. -/
theorem pruneBasis_nodup [DecidableLE X] (B : List X) : (pruneBasis B).Nodup :=
  (pruneBasisAux_spec B [] List.nodup_nil (by simp [IsAntichain])).1

/-- `pruneBasis B` is a subset of `B`. -/
theorem pruneBasis_subset [DecidableLE X] (B : List X) :
    {z | z ∈ pruneBasis B} ⊆ {z | z ∈ B} := by
  have h := (pruneBasisAux_spec B [] List.nodup_nil (by simp [IsAntichain])).2.2.1
  intro z hz
  rcases h hz with h1 | h2
  · exact h1
  · cases h2

/-- `pruneBasis B` preserves the upward closure of `B` and yields an inclusion-minimal basis. -/
theorem pruneBasis_isMinimalBasis [DecidableLE X] {U : Set X} {B : List X}
    (hB : IsBasis U {z | z ∈ B}) :
    IsMinimalBasis U {z | z ∈ pruneBasis B} := by
  have hspec := pruneBasisAux_spec B [] List.nodup_nil (by simp [IsAntichain])
  rw [isMinimalBasis_iff_isBasis_antichain]
  refine ⟨?_, hspec.2.1⟩
  rw [IsBasis]
  have heq : (upperClosure ({z | z ∈ pruneBasis B} : Set X) : Set X) =
      (upperClosure ({z | z ∈ B} ∪ {z | z ∈ ([] : List X)} : Set X) : Set X) :=
    hspec.2.2.2
  rw [heq]
  have hempty : ({z | z ∈ ([] : List X)} : Set X) = ∅ := by ext; simp
  rw [hempty, Set.union_empty]
  exact hB

end Basis

/-! ### Ideal decomposition and join-irreducibility in WQOs -/

section Ideals

variable {X : Type u} [Preorder X]

/-- A downwards-closed set is an ideal iff it is nonempty and join-irreducible among
downwards-closed sets (Goubault-Larrecq 2020, Lemma 2.5). -/
theorem isIdeal_iff_joinIrreducible {D : Set X} (hD : IsLowerSet D) :
    Order.IsIdeal D ↔
      D.Nonempty ∧
        ∀ D₁ D₂ : Set X, IsLowerSet D₁ → IsLowerSet D₂ → D = D₁ ∪ D₂ → D = D₁ ∨ D = D₂ := by
  constructor
  · intro hI
    refine ⟨hI.Nonempty, fun D₁ D₂ h₁ h₂ heq => ?_⟩
    by_contra hneither
    push Not at hneither
    have hsub₁ : D₁ ⊆ D := by rw [heq]; exact Set.subset_union_left
    have hsub₂ : D₂ ⊆ D := by rw [heq]; exact Set.subset_union_right
    have hex₁ : ∃ x ∈ D, x ∉ D₁ := by
      by_contra hall; push Not at hall
      exact hneither.1 (Set.Subset.antisymm hall hsub₁)
    have hex₂ : ∃ y ∈ D, y ∉ D₂ := by
      by_contra hall; push Not at hall
      exact hneither.2 (Set.Subset.antisymm hall hsub₂)
    obtain ⟨x, hxD, hx₁⟩ := hex₁
    obtain ⟨y, hyD, hy₂⟩ := hex₂
    obtain ⟨z, hzD, hxz, hyz⟩ := hI.Directed x hxD y hyD
    rw [heq] at hzD
    rcases hzD with hz₁ | hz₂
    · exact hx₁ (h₁ hxz hz₁)
    · exact hy₂ (h₂ hyz hz₂)
  · rintro ⟨hne, hjirr⟩
    refine ⟨hD, hne, fun x hx y hy => ?_⟩
    by_contra hno
    push Not at hno
    let D₁ : Set X := D \ (upperClosure {x} : Set X)
    let D₂ : Set X := D \ (upperClosure {y} : Set X)
    have h₁ : IsLowerSet D₁ := fun a b hab ha =>
      ⟨hD hab ha.1, fun hxb => ha.2 (UpperSet.upper _ hab hxb)⟩
    have h₂ : IsLowerSet D₂ := fun a b hab ha =>
      ⟨hD hab ha.1, fun hyb => ha.2 (UpperSet.upper _ hab hyb)⟩
    have hunion : D = D₁ ∪ D₂ := by
      ext z
      simp only [D₁, D₂, Set.mem_union, Set.mem_sdiff, SetLike.mem_coe, mem_upperClosure,
        Set.mem_singleton_iff, exists_eq_left]
      constructor
      · intro hz
        by_cases hxz : x ≤ z
        · exact Or.inr ⟨hz, fun hyz => hno z hz hxz hyz⟩
        · exact Or.inl ⟨hz, hxz⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    rcases hjirr D₁ D₂ h₁ h₂ hunion with heq₁ | heq₂
    · have : x ∈ D₁ := heq₁ ▸ hx
      exact this.2 (subset_upperClosure (Set.mem_singleton x))
    · have : y ∈ D₂ := heq₂ ▸ hy
      exact this.2 (subset_upperClosure (Set.mem_singleton y))

/-- Finite-family form of join-irreducibility for ideals (`main.tex` lines 854–858). -/
theorem isIdeal_eq_of_eq_biUnion {ι : Type*} {s : Finset ι} {D : Set X} {F : ι → Set X}
    (hI : Order.IsIdeal D) (hF : ∀ i ∈ s, IsLowerSet (F i))
    (heq : D = ⋃ i ∈ s, F i) :
    ∃ i ∈ s, D = F i := by
  classical
  induction s using Finset.induction_on generalizing D with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at heq
    obtain ⟨x, hx⟩ := hI.Nonempty
    rw [heq] at hx
    exact hx.elim
  | @insert a s ha ih =>
    have hFa : IsLowerSet (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : IsLowerSet (⋃ i ∈ s, F i) :=
      isLowerSet_iUnion₂ (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have heq' : D = F a ∪ ⋃ i ∈ s, F i := by
      simpa [Finset.set_biUnion_insert] using heq
    rcases ((isIdeal_iff_joinIrreducible hI.IsLowerSet).mp hI).2
        (F a) (⋃ i ∈ s, F i) hFa hFs heq' with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, his, hDi⟩ := ih hI (fun j hj => hF j (Finset.mem_insert_of_mem hj)) h2
      exact ⟨i, Finset.mem_insert_of_mem his, hDi⟩

/-- In a WQO, the inclusion order on `LowerSet X` is well-founded (DCC for downwards-closed
sets). -/
theorem lowerSet_wellFounded_lt [WellQuasiOrderedLE X] :
    WellFounded ((· < ·) : LowerSet X → LowerSet X → Prop) := by
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  have hstep : ∀ n : ℕ, ∃ x : X, x ∈ f n ∧ x ∉ f (n + 1) := by
    intro n
    have hlt : f (n + 1) < f n := f.map_rel_iff.mpr (Nat.lt_succ_self n)
    have hss : (f (n + 1) : Set X) ⊂ (f n : Set X) := hlt
    exact Set.exists_of_ssubset hss
  let g : ℕ → X := fun n => Classical.choose (hstep n)
  have hg : ∀ n, g n ∈ f n ∧ g n ∉ f (n + 1) := fun n => Classical.choose_spec (hstep n)
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le g
  have hanti : ∀ a b : ℕ, a ≤ b → (f b : Set X) ⊆ (f a : Set X) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact Set.Subset.rfl
    · exact (f.map_rel_iff.mpr hlt).le
  have hgn_in : g n ∈ f (m + 1) := hanti (m + 1) n hmn (hg n).1
  have hgm_in : g m ∈ f (m + 1) := (f (m + 1)).lower hle hgn_in
  exact (hg m).2 hgm_in

/-- In any WQO, every downwards-closed set is a finite union of ideals
(Goubault-Larrecq 2020, Lemma 2.6(2); `main.tex` lines 373–375, 852–854). -/
theorem exists_finset_ideals_iUnion_eq [WellQuasiOrderedLE X] {D : Set X} (hD : IsLowerSet D) :
    ∃ S : Finset (Order.Ideal X), D = ⋃ I ∈ S, (I : Set X) := by
  classical
  have hmain : ∀ L : LowerSet X, ∃ S : Finset (Order.Ideal X),
      (L : Set X) = ⋃ I ∈ S, (I : Set X) := by
    intro L
    refine lowerSet_wellFounded_lt.induction
      (C := fun L : LowerSet X => ∃ S : Finset (Order.Ideal X), (L : Set X) = ⋃ I ∈ S, (I : Set X))
      L fun L ih => ?_
    by_cases hne : (L : Set X).Nonempty
    · by_cases hI : Order.IsIdeal (L : Set X)
      · exact ⟨{hI.toIdeal}, by simp⟩
      · rw [isIdeal_iff_joinIrreducible L.lower] at hI
        push Not at hI
        obtain ⟨D₁, D₂, h₁, h₂, heq, hne₁, hne₂⟩ := hI hne
        let L₁ : LowerSet X := ⟨D₁, h₁⟩
        let L₂ : LowerSet X := ⟨D₂, h₂⟩
        have hlt₁ : L₁ < L := lt_of_le_of_ne
          (by intro x hx; rw [show (L : Set X) = D₁ ∪ D₂ from heq]; exact Or.inl hx)
          (fun h => hne₁ (congrArg SetLike.coe h).symm)
        have hlt₂ : L₂ < L := lt_of_le_of_ne
          (by intro x hx; rw [show (L : Set X) = D₁ ∪ D₂ from heq]; exact Or.inr hx)
          (fun h => hne₂ (congrArg SetLike.coe h).symm)
        obtain ⟨S₁, hS₁⟩ := ih L₁ hlt₁
        obtain ⟨S₂, hS₂⟩ := ih L₂ hlt₂
        refine ⟨S₁ ∪ S₂, ?_⟩
        rw [heq, show D₁ = (L₁ : Set X) from rfl, show D₂ = (L₂ : Set X) from rfl, hS₁, hS₂]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union]
        constructor
        · rintro (⟨I, hI₁, hxI⟩ | ⟨I, hI₂, hxI⟩)
          · exact ⟨I, Or.inl hI₁, hxI⟩
          · exact ⟨I, Or.inr hI₂, hxI⟩
        · rintro ⟨I, hI₁ | hI₂, hxI⟩
          · exact Or.inl ⟨I, hI₁, hxI⟩
          · exact Or.inr ⟨I, hI₂, hxI⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨∅, by simp [hne]⟩
  exact hmain ⟨D, hD⟩

end Ideals

/-! ### Atomic expressions and `*`-products -/

section StarProducts

/-- Atomic expressions of `*`-products (`main.tex` lines 295–300):
* `opt σ` denotes `σ? = {ε} ∪ {σ' | σ' ≤ σ}`;
* `star S hne hlower` denotes `(S)*` for a non-empty downwards-closed finite subset `S ⊆ α`. -/
inductive AtomicExpr (α : Type u) [Preorder α] where
  | opt (a : α) : AtomicExpr α
  | star (S : Finset α) (hne : S.Nonempty) (hlower : IsLowerSet (S : Set α)) : AtomicExpr α

/-- A `*`-product is a finite concatenation of atomic expressions (`main.tex` lines 294–296). -/
abbrev StarProduct (α : Type u) [Preorder α] := List (AtomicExpr α)

variable {α : Type u} [Preorder α]

namespace AtomicExpr

/-- The language of words specified by an atomic expression. -/
def lang : AtomicExpr α → Language α
  | opt a => {w | w = [] ∨ ∃ b : α, b ≤ a ∧ w = [b]}
  | star S _ _ => {w | ∀ b ∈ w, b ∈ S}

@[simp] theorem mem_lang_opt {a : α} {w : List α} :
    w ∈ (opt a).lang ↔ w = [] ∨ ∃ b : α, b ≤ a ∧ w = [b] := by rfl

@[simp] theorem mem_lang_star {S : Finset α} {hne : S.Nonempty} {hlower : IsLowerSet (S : Set α)}
    {w : List α} :
    w ∈ (star S hne hlower).lang ↔ ∀ b ∈ w, b ∈ S := by rfl

/-- Every atomic expression contains the empty word. -/
theorem nil_mem_lang (A : AtomicExpr α) : [] ∈ A.lang := by
  cases A with
  | opt a => exact Or.inl rfl
  | star S _ _ => intro b hb; cases hb

/-- Every atomic expression specifies an ideal of `(Subword α, ≤)`. -/
theorem isIdeal (A : AtomicExpr α) : Order.IsIdeal (Subword.ofList '' A.lang) := by
  cases A with
  | opt a =>
    refine ⟨?_, ⟨Subword.ofList [], [], Or.inl rfl, rfl⟩, ?_⟩
    · rintro v ⟨u⟩ huv hv
      rcases hv with ⟨w, hw, rfl⟩
      refine ⟨u, ?_, rfl⟩
      rcases hw with rfl | ⟨b, hba, rfl⟩
      · cases huv; exact Or.inl rfl
      · cases huv with
        | nil => exact Or.inl rfl
        | @cons c _ l₁ _ hcb hl =>
          cases hl
          exact Or.inr ⟨c, hcb.trans hba, rfl⟩
        | cons_right hl =>
          cases hl
          exact Or.inl rfl
    · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      refine ⟨Subword.ofList [a], ⟨[a], Or.inr ⟨a, le_rfl, rfl⟩, rfl⟩, ?_, ?_⟩
      · rcases hw₁ with rfl | ⟨b, hba, rfl⟩
        · exact List.SublistForall₂.nil
        · exact List.SublistForall₂.cons hba List.SublistForall₂.nil
      · rcases hw₂ with rfl | ⟨b, hba, rfl⟩
        · exact List.SublistForall₂.nil
        · exact List.SublistForall₂.cons hba List.SublistForall₂.nil
  | star S hne hlower =>
    refine ⟨?_, ⟨Subword.ofList [], [], (fun _ h => by cases h), rfl⟩, ?_⟩
    · rintro v ⟨u⟩ huv hv
      rcases hv with ⟨w, hw, rfl⟩
      refine ⟨u, fun c hc => ?_, rfl⟩
      obtain ⟨l, hfl, hsub⟩ := List.sublistForall₂_iff.mp huv
      obtain ⟨b, hb, hcb⟩ : ∃ b ∈ l, c ≤ b := by
        change List.Forall₂ (· ≤ ·) u l at hfl
        clear huv hsub
        induction hfl with
        | nil => cases hc
        | @cons x y lx ly hxy _ ih =>
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact ⟨y, List.mem_cons_self, hxy⟩
          · obtain ⟨b, hb, hcb⟩ := ih hc'
            exact ⟨b, List.mem_cons_of_mem y hb, hcb⟩
      exact hlower hcb (hw b (hsub.subset hb))
    · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      refine ⟨Subword.ofList (w₁ ++ w₂), ⟨w₁ ++ w₂, fun c hc => ?_, rfl⟩,
        Subword.sublistForall₂_append_left w₁ w₂, Subword.sublistForall₂_append_right w₁ w₂⟩
      rcases List.mem_append.mp hc with h | h
      · exact hw₁ c h
      · exact hw₂ c h

end AtomicExpr

namespace StarProduct

/-- The language specified by a `*`-product (concatenation of its atomic languages). -/
def lang : StarProduct α → Language α
  | [] => 1
  | A :: P => A.lang * lang P

@[simp] theorem lang_nil : lang ([] : StarProduct α) = 1 := by rfl

@[simp] theorem lang_cons (A : AtomicExpr α) (P : StarProduct α) :
    lang (A :: P) = A.lang * lang P := by rfl

/-- Concatenation of `*`-products corresponds to language concatenation. -/
theorem lang_append (P Q : StarProduct α) :
    lang (P ++ Q) = lang P * lang Q := by
  induction P with
  | nil => simp
  | cons A P ih => simp [ih, mul_assoc]

/-- The empty word belongs to every `*`-product. -/
theorem nil_mem_lang (P : StarProduct α) : [] ∈ lang P := by
  induction P with
  | nil => exact Language.nil_mem_one
  | cons A P ih =>
    simpa using Language.append_mem_mul A.nil_mem_lang ih

/-- Helper emitting `[.star S ...]` when `S` is nonempty and `[]` otherwise; its language is
always `{w | ∀ a ∈ w, a ∈ S}`. -/
def starAtoms (S : Finset α) (hlower : IsLowerSet (S : Set α)) : StarProduct α :=
  if h : S.Nonempty then [AtomicExpr.star S h hlower] else []

/-- The language of `starAtoms S hlower` is always `{w | ∀ a ∈ w, a ∈ S}`. -/
theorem lang_starAtoms (S : Finset α) (hlower : IsLowerSet (S : Set α)) :
    lang (starAtoms S hlower) = {w : List α | ∀ a ∈ w, a ∈ S} := by
  unfold starAtoms
  split_ifs with h
  · ext w
    simp [lang]
    rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    ext w
    change w ∈ (1 : Language α) ↔ ∀ a ∈ w, a ∈ (∅ : Finset α)
    rw [Language.mem_one]
    cases w with
    | nil => simp
    | cons a w =>
      exact ⟨(fun h => by cases h),
        fun h => absurd (h a List.mem_cons_self) (Finset.notMem_empty a)⟩

/-- The `*`-product representing the principal ideal `↓w = σ₁? ⋯ σₙ?` (`main.tex` line 363). -/
def downWord (w : List α) : StarProduct α :=
  w.map AtomicExpr.opt

@[simp] theorem downWord_nil : downWord ([] : List α) = [] := by rfl

@[simp] theorem downWord_cons (a : α) (w : List α) :
    downWord (a :: w) = AtomicExpr.opt a :: downWord w := by rfl

/-- `downWord w` specifies exactly the downward closure of `w` in `(α*, ⪯*)`. -/
theorem lang_downWord (w : List α) :
    lang (downWord w) = {u : List α | List.SublistForall₂ (· ≤ ·) u w} := by
  induction w with
  | nil =>
    ext u
    change u ∈ (1 : Language α) ↔ List.SublistForall₂ (· ≤ ·) u []
    rw [Language.mem_one]
    constructor
    · rintro rfl; exact List.SublistForall₂.nil
    · intro h; cases h; rfl
  | cons a w ih =>
    ext u
    change u ∈ (AtomicExpr.opt a).lang * lang (downWord w) ↔
      List.SublistForall₂ (· ≤ ·) u (a :: w)
    rw [Language.mem_mul, ih]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rcases hx with rfl | ⟨b, hba, rfl⟩
      · exact List.SublistForall₂.cons_right hy
      · exact List.SublistForall₂.cons hba hy
    · intro h
      cases h with
      | nil => exact ⟨[], Or.inl rfl, [], List.SublistForall₂.nil, rfl⟩
      | @cons b _ u' _ hba hu' =>
        exact ⟨[b], Or.inr ⟨b, hba, rfl⟩, u', hu', rfl⟩
      | cons_right hu' =>
        exact ⟨[], Or.inl rfl, u, hu', rfl⟩

/-- The `*`-product specifying all of `α*` for a finite alphabet `α`. -/
def univ [Fintype α] : StarProduct α :=
  starAtoms Finset.univ (by rw [Finset.coe_univ]; exact isLowerSet_univ)

/-- `StarProduct.univ` specifies the universal language `Set.univ`. -/
theorem lang_univ [Fintype α] : lang (univ (α := α)) = Set.univ := by
  have h := lang_starAtoms (Finset.univ : Finset α)
    (by rw [Finset.coe_univ]; exact isLowerSet_univ)
  change lang (starAtoms Finset.univ (by rw [Finset.coe_univ]; exact isLowerSet_univ)) = Set.univ
  rw [h]
  ext w
  exact ⟨fun _ => trivial, fun _ a _ => Finset.mem_univ a⟩

/-- Concatenation of two ideals of `(Subword α, ≤)` is an ideal. -/
theorem isIdeal_mul {I J : Language α}
    (hI : Order.IsIdeal (Subword.ofList '' I))
    (hJ : Order.IsIdeal (Subword.ofList '' J)) :
    Order.IsIdeal (Subword.ofList '' (I * J)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v u huv hv
    rcases hv with ⟨w, hw, rfl⟩
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨u₁, u₂, hu_eq, hu₁, hu₂⟩ := Subword.sublistForall₂_append_right_iff.mp huv
    have hu₁' : Subword.ofList u₁ ∈ Subword.ofList '' I :=
      hI.IsLowerSet hu₁ ⟨w₁, hw₁, rfl⟩
    have hu₂' : Subword.ofList u₂ ∈ Subword.ofList '' J :=
      hJ.IsLowerSet hu₂ ⟨w₂, hw₂, rfl⟩
    rcases hu₁' with ⟨u₁', hu₁'I, hu₁eq⟩
    rcases hu₂' with ⟨u₂', hu₂'J, hu₂eq⟩
    have heq₁ : u₁' = u₁ := congrArg Subword.toList hu₁eq
    have heq₂ : u₂' = u₂ := congrArg Subword.toList hu₂eq
    rw [heq₁] at hu₁'I
    rw [heq₂] at hu₂'J
    exact ⟨u₁ ++ u₂, Language.append_mem_mul hu₁'I hu₂'J, Subword.ext hu_eq.symm⟩
  · obtain ⟨_, ⟨w₁, hw₁, rfl⟩⟩ := hI.Nonempty
    obtain ⟨_, ⟨w₂, hw₂, rfl⟩⟩ := hJ.Nonempty
    exact ⟨Subword.ofList (w₁ ++ w₂), w₁ ++ w₂, Language.append_mem_mul hw₁ hw₂, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Language.mem_mul.mp hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Language.mem_mul.mp hy
    obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hxz₁, hyz₁⟩ := hI.Directed _ ⟨x₁, hx₁, rfl⟩ _ ⟨y₁, hy₁, rfl⟩
    obtain ⟨_, ⟨z₂, hz₂, rfl⟩, hxz₂, hyz₂⟩ := hJ.Directed _ ⟨x₂, hx₂, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    exact ⟨Subword.ofList (z₁ ++ z₂), ⟨z₁ ++ z₂, Language.append_mem_mul hz₁ hz₂, rfl⟩,
      Subword.sublistForall₂_append hxz₁ hxz₂, Subword.sublistForall₂_append hyz₁ hyz₂⟩

/-- Every `*`-product specifies an ideal of `(Subword α, ≤)` (`main.tex` lines 291–302). -/
theorem isIdeal (P : StarProduct α) : Order.IsIdeal (Subword.ofList '' lang P) := by
  induction P with
  | nil =>
    refine ⟨?_, ⟨Subword.ofList [], [], Language.nil_mem_one, rfl⟩, ?_⟩
    · rintro v ⟨u⟩ huv hv
      rcases hv with ⟨w, hw, rfl⟩
      have hw' : w = [] := (Language.mem_one w).mp hw
      subst hw'
      cases huv
      exact ⟨[], Language.nil_mem_one, rfl⟩
    · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      have hw₁' : w₁ = [] := (Language.mem_one w₁).mp hw₁
      have hw₂' : w₂ = [] := (Language.mem_one w₂).mp hw₂
      subst hw₁'; subst hw₂'
      exact ⟨Subword.ofList [], ⟨[], Language.nil_mem_one, rfl⟩, le_rfl, le_rfl⟩
  | cons A P ih =>
    exact isIdeal_mul A.isIdeal ih

/-- Every `*`-product language is downwards-closed under `List.SublistForall₂ (· ≤ ·)`. -/
theorem mem_lang_of_sublistForall₂ {P : StarProduct α} {u v : List α}
    (huv : List.SublistForall₂ (· ≤ ·) u v) (hv : v ∈ lang P) : u ∈ lang P := by
  have h := (isIdeal P).IsLowerSet (a := Subword.ofList v) (b := Subword.ofList u) huv ⟨v, hv, rfl⟩
  rcases h with ⟨u', hu', heq⟩
  have : u' = u := congrArg Subword.toList heq
  rwa [← this]

/-- Computable membership test for a `*`-product. -/
def memDecide [DecidableEq α] [DecidableLE α] : StarProduct α → List α → Bool
  | [], w => w.isEmpty
  | AtomicExpr.opt _ :: P, [] => memDecide P []
  | AtomicExpr.opt a :: P, c :: w =>
    memDecide P (c :: w) || (decide (c ≤ a) && memDecide P w)
  | AtomicExpr.star _ _ _ :: P, [] => memDecide P []
  | AtomicExpr.star S hne hlower :: P, c :: w =>
    memDecide P (c :: w) || (decide (c ∈ S) && memDecide (AtomicExpr.star S hne hlower :: P) w)

/-- `memDecide P w = true` iff `w ∈ P.lang`. -/
theorem memDecide_eq_true_iff [DecidableEq α] [DecidableLE α] (P : StarProduct α) (w : List α) :
    memDecide P w = true ↔ w ∈ lang P := by
  induction P generalizing w with
  | nil =>
    cases w <;> simp [memDecide, lang, Language.mem_one]
  | cons A P ih =>
    cases A with
    | opt a =>
      cases w with
      | nil =>
        simp only [memDecide, ih, lang_cons, Language.mem_mul, AtomicExpr.mem_lang_opt]
        constructor
        · intro h; exact ⟨[], Or.inl rfl, [], h, rfl⟩
        · rintro ⟨x, _, y, hy, hxy⟩
          cases List.append_eq_nil_iff.mp hxy with
          | intro _ hy0 => rwa [hy0] at hy
      | cons c w =>
        simp only [memDecide, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih,
          lang_cons, Language.mem_mul, AtomicExpr.mem_lang_opt]
        constructor
        · rintro (h | ⟨hca, hw⟩)
          · exact ⟨[], Or.inl rfl, c :: w, h, rfl⟩
          · exact ⟨[c], Or.inr ⟨c, hca, rfl⟩, w, hw, rfl⟩
        · rintro ⟨x, rfl | ⟨b, hba, rfl⟩, y, hy, hxy⟩
          · exact Or.inl (by simpa using hxy ▸ hy)
          · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hxy
            rcases hxy with ⟨rfl, rfl⟩
            exact Or.inr ⟨hba, hy⟩
    | star S hne hlower =>
      induction w with
      | nil =>
        simp only [memDecide, ih, lang_cons, Language.mem_mul, AtomicExpr.mem_lang_star]
        constructor
        · intro h; exact ⟨[], (fun _ h => by cases h), [], h, rfl⟩
        · rintro ⟨x, _, y, hy, hxy⟩
          cases List.append_eq_nil_iff.mp hxy with
          | intro _ hy0 => rwa [hy0] at hy
      | cons c w ihw =>
        simp only [memDecide, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, ihw,
          lang_cons, Language.mem_mul, AtomicExpr.mem_lang_star]
        constructor
        · rintro (h | ⟨hcS, x, hxS, y, hy, hxy⟩)
          · exact ⟨[], (fun _ h => by cases h), c :: w, h, rfl⟩
          · refine ⟨c :: x, (fun b hb => ?_), y, hy, by simp [hxy]⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact hcS
            · exact hxS b hb'
        · rintro ⟨x, hxS, y, hy, hxy⟩
          cases x with
          | nil =>
            simp only [List.nil_append] at hxy
            exact Or.inl (hxy ▸ hy)
          | cons d x' =>
            simp only [List.cons_append, List.cons.injEq] at hxy
            rcases hxy with ⟨rfl, rfl⟩
            exact Or.inr ⟨hxS d List.mem_cons_self, x',
              fun b hb => hxS b (List.mem_cons_of_mem d hb), y, hy, rfl⟩

end StarProduct

end StarProducts

/-! ### Regularity of upwards-closed languages in `(α*, ⪯*)` -/

section Regularity

variable {α : Type u} [Preorder α]

/-- A `(b.length + 1)`-state DFA recognizing the principal upwards-closed language `↑{b}`
for a single word `b : List α`. -/
def principalUpwardDFA (b : List α) [DecidableLE α] : DFA α (Fin (b.length + 1)) where
  step q a :=
    if h : q.val < b.length then
      if b[q.val] ≤ a then ⟨q.val + 1, by omega⟩ else q
    else q
  start := ⟨0, Nat.zero_lt_succ _⟩
  accept := {⟨b.length, Nat.lt_succ_self _⟩}

private lemma principalUpwardDFA_evalFrom_eq_iff (b : List α) [DecidableLE α]
    (q : Fin (b.length + 1)) (w : List α) :
    (principalUpwardDFA b).evalFrom q w = ⟨b.length, Nat.lt_succ_self _⟩ ↔
      List.SublistForall₂ (· ≤ ·) (b.drop q.val) w := by
  induction w generalizing q with
  | nil =>
    simp only [DFA.evalFrom_nil, Fin.ext_iff]
    constructor
    · intro h
      rw [h, List.drop_length]
      exact List.SublistForall₂.nil
    · intro h
      have hnil : b.drop q.val = [] := by
        generalize hd : b.drop q.val = l at h
        cases h
        rfl
      have hle : b.length ≤ q.val := List.drop_eq_nil_iff.mp hnil
      omega
  | cons a w ih =>
    simp only [DFA.evalFrom_cons, ih]
    by_cases hlt : q.val < b.length
    · have hdrop : b.drop q.val = b[q.val] :: b.drop (q.val + 1) :=
        List.drop_eq_getElem_cons hlt
      simp only [principalUpwardDFA, hlt, ↓reduceDIte]
      by_cases hle : b[q.val] ≤ a
      · simp only [hle, ↓reduceIte, hdrop]
        constructor
        · intro h; exact List.SublistForall₂.cons hle h
        · intro h
          cases h with
          | cons _ h' => exact h'
          | cons_right h' =>
            exact List.SublistForall₂.is_trans.trans _ _ _
              (List.tail_sublistForall₂_self (b[q.val] :: b.drop (q.val + 1))) h'
      · simp only [hle, ↓reduceIte, hdrop]
        constructor
        · intro h; exact List.SublistForall₂.cons_right h
        · intro h
          cases h with
          | cons hba _ => exact absurd hba hle
          | cons_right h' => exact h'
    · have hge : b.length ≤ q.val := Nat.le_of_not_lt hlt
      have hdrop : b.drop q.val = [] := List.drop_eq_nil_iff.mpr hge
      simp only [principalUpwardDFA, hlt, ↓reduceDIte, hdrop]
      exact ⟨fun _ => List.SublistForall₂.nil, fun _ => List.SublistForall₂.nil⟩

/-- `principalUpwardDFA b` recognizes exactly `{w | b ⪯* w}`. -/
theorem accepts_principalUpwardDFA (b : List α) [DecidableLE α] :
    (principalUpwardDFA b).accepts = {w : List α | List.SublistForall₂ (· ≤ ·) b w} := by
  ext w
  change (principalUpwardDFA b).evalFrom ⟨0, Nat.zero_lt_succ _⟩ w =
    ⟨b.length, Nat.lt_succ_self _⟩ ↔ List.SublistForall₂ (· ≤ ·) b w
  rw [principalUpwardDFA_evalFrom_eq_iff]
  simp

/-- Every upwards-closed subset of `(α*, ⪯*)` over a finite quasi-ordered alphabet is a regular
language (`main.tex` lines 262–264). -/
theorem isRegular_of_isUpperSet_subword [Finite α] {U : Language α}
    (hU : IsUpperSet (Subword.ofList '' U)) :
    U.IsRegular := by
  classical
  have : WellQuasiOrderedLE (Subword α) := Subword.finite_wellQuasiOrderedLE
  obtain ⟨B, hBfin, hB⟩ :=
    wellQuasiOrderedLE_iff_forall_exists_finite_basis.mp inferInstance (Subword.ofList '' U) hU
  let S : Finset (Subword α) := hBfin.toFinset
  have hU_eq : U = (⋃ b ∈ S, ({w : List α | List.SublistForall₂ (· ≤ ·) b.toList w} :
      Language α)) := by
    ext w
    change w ∈ U ↔ w ∈ ⋃ b ∈ S, {w : List α | List.SublistForall₂ (· ≤ ·) b.toList w}
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hw
      have hw' : Subword.ofList w ∈ (upperClosure B : Set (Subword α)) := by
        rw [hB]; exact ⟨w, hw, rfl⟩
      obtain ⟨b, hb, hbw⟩ := hw'
      exact ⟨b, hBfin.mem_toFinset.mpr hb, hbw⟩
    · rintro ⟨b, hb, hbw⟩
      have hw' : Subword.ofList w ∈ Subword.ofList '' U := by
        rw [← hB]; exact ⟨b, hBfin.mem_toFinset.mp hb, hbw⟩
      rcases hw' with ⟨w', hw'U, heq⟩
      have : w' = w := congrArg Subword.toList heq
      rwa [← this]
  rw [hU_eq]
  clear hU_eq hB hU
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (⋃ b ∈ (∅ : Finset (Subword α)),
        ({w : List α | List.SublistForall₂ (· ≤ ·) b.toList w} : Language α)) =
        (0 : Language α) := by
      ext w
      change w ∈ ⋃ b ∈ (∅ : Finset (Subword α)), _ ↔ w ∈ (0 : Language α)
      simp [Language.notMem_zero]
    rw [h0]
    exact ⟨Unit, inferInstance, ⟨fun _ _ => (), (), ∅⟩, by
      ext w; simp [DFA.mem_accepts]⟩
  | @insert b s hb ih =>
    let L₁ : Language α := {w : List α | List.SublistForall₂ (· ≤ ·) b.toList w}
    let L₂ : Language α :=
      ⋃ x ∈ s, ({w : List α | List.SublistForall₂ (· ≤ ·) x.toList w} : Language α)
    have hunion : (⋃ x ∈ insert b s,
        ({w : List α | List.SublistForall₂ (· ≤ ·) x.toList w} : Language α)) = L₁ + L₂ := by
      ext w
      change w ∈ ⋃ x ∈ insert b s, _ ↔ w ∈ L₁ + L₂
      rw [Language.mem_add]
      change (w ∈ ⋃ x ∈ insert b s, {w : List α | List.SublistForall₂ (· ≤ ·) x.toList w}) ↔
        (w ∈ {w : List α | List.SublistForall₂ (· ≤ ·) b.toList w}) ∨
          (w ∈ ⋃ x ∈ s, {w : List α | List.SublistForall₂ (· ≤ ·) x.toList w})
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_insert]
      constructor
      · rintro ⟨x, rfl | hx, hw⟩
        · exact Or.inl hw
        · exact Or.inr ⟨x, hx, hw⟩
      · rintro (hw | ⟨x, hx, hw⟩)
        · exact ⟨b, Or.inl rfl, hw⟩
        · exact ⟨x, Or.inr hx, hw⟩
    rw [hunion]
    refine Language.IsRegular.add ?_ ih
    exact ⟨Fin (b.toList.length + 1), inferInstance, principalUpwardDFA b.toList,
      accepts_principalUpwardDFA b.toList⟩

end Regularity

end Papers.arxiv_2504_21429
