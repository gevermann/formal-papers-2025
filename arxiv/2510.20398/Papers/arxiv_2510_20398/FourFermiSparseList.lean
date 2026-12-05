module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Sparse Multivariate List Polynomials, Pfaffian Expansion, and Reduced Operators

Foundational sparse list-polynomial operations, lexicographic ordering invariants, Pfaffian
expansion soundness (`pfAux_eq_pfaffian`), and the reduced-coordinate matrix/operator
(`reducedSkewMat`, `reducedDiffOp`, `reducedEvalFree`) used by `FourFermiSparse`.

## Main declarations

* `listLexCmp`, `mergeMon`, `addPolyBy`, `negPoly`, `mergeSortPolyBy`, `mulPoly`, `sPow`,
  `natCmp`, `pairsNat`, `toffNat`, `pfSkewPoly`, `evalIntPoly`.
* `evalList`, `monToMvR`, `polyToMvR`, `polyToMvR_pfSkewPoly`, `polyToMvR_sPow`.
* `reducedSkewMat`, `isAlternating_reducedSkewMat`, `reducedSkewMat_apply`,
  `reducedDiffOp`, `reducedEvalFree`.
-/

public section

namespace Papers.arxiv_2510_20398

section SparseListDefs

/-- Lexicographic comparator on monomial variable lists `List ℕ`. -/
@[expose] def listLexCmp : List ℕ → List ℕ → Ordering
  | [], ys => match ys with | [] => .eq | _ :: _ => .lt
  | a :: as, ys =>
    match ys with
    | [] => .gt
    | b :: bs => if a < b then .lt else if b < a then .gt else listLexCmp as bs

/-- Insert a variable index into a sorted `List ℕ`, preserving nondecreasing order. -/
@[expose] def insertNat (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertNat a bs

/-- Merge two sorted monomial variable lists, preserving multiplicity and order. -/
@[expose] def mergeMon (as bs : List ℕ) : List ℕ :=
  as.foldr insertNat bs

/-- Fuel-bounded sorted merge of two sparse polynomials under comparator `cmp`. -/
@[expose] def addPolyFuel {α : Type*} (cmp : α → α → Ordering) :
    ℕ → List (α × ℤ) → List (α × ℤ) → List (α × ℤ)
  | 0, as, bs => match as with | [] => bs | _ => as
  | fuel + 1, as, bs =>
    match as with
    | [] => bs
    | (k₁, c₁) :: as' =>
      match bs with
      | [] => as
      | (k₂, c₂) :: bs' =>
        match cmp k₁ k₂ with
        | .lt => (k₁, c₁) :: addPolyFuel cmp fuel as' bs
        | .gt => (k₂, c₂) :: addPolyFuel cmp fuel as bs'
        | .eq =>
          let c := c₁ + c₂
          if c == 0 then addPolyFuel cmp fuel as' bs'
          else (k₁, c) :: addPolyFuel cmp fuel as' bs'

/-- Add two sparse polynomials sorted by `cmp`, cancelling zero-sum coefficients. -/
@[expose] def addPolyBy {α : Type*} (cmp : α → α → Ordering)
    (as bs : List (α × ℤ)) : List (α × ℤ) :=
  addPolyFuel cmp (as.length + bs.length) as bs

/-- Negate all coefficients of a sparse polynomial. -/
@[expose] def negPoly {α : Type*} (P : List (α × ℤ)) : List (α × ℤ) :=
  P.map (fun kv ↦ (kv.1, -kv.2))

/-- Pairwise addition step for balanced sparse merge-sort. -/
@[expose] def pairPolyList {α : Type*} (cmp : α → α → Ordering) :
    List (List (α × ℤ)) → List (List (α × ℤ))
  | [] => []
  | [a] => [a]
  | a :: b :: rest => addPolyBy cmp a b :: pairPolyList cmp rest

/-- Fuel-bounded balanced merge loop for sparse polynomial lists. -/
@[expose] def mergeSortLoop {α : Type*} (cmp : α → α → Ordering) :
    ℕ → List (List (α × ℤ)) → List (α × ℤ)
  | 0, ls => ls.foldr (addPolyBy cmp) []
  | fuel + 1, ls =>
    match ls with
    | [] => []
    | [a] => a
    | _ => mergeSortLoop cmp fuel (pairPolyList cmp ls)

/-- Pairwise balanced merge-sum of sparse polynomial lists sorted by `cmp`. -/
@[expose] def mergeSortPolyBy {α : Type*} (cmp : α → α → Ordering)
    (l : List (List (α × ℤ))) : List (α × ℤ) :=
  mergeSortLoop cmp l.length l

/-- Filter out zero coefficients into singleton sparse polynomials. -/
@[expose] def filterNonzeroSingletons {α : Type*} : List (α × ℤ) → List (List (α × ℤ))
  | [] => []
  | (m, c) :: rest =>
    if c == 0 then filterNonzeroSingletons rest
    else [(m, c)] :: filterNonzeroSingletons rest

/-- Product of two sparse polynomials in `List (List ℕ × ℤ)`. -/
@[expose] def mulPoly (P Q : List (List ℕ × ℤ)) : List (List ℕ × ℤ) :=
  let rows := P.map fun (m₁, c₁) ↦
    mergeSortPolyBy listLexCmp <| filterNonzeroSingletons <|
      Q.map fun t ↦ (mergeMon m₁ t.1, c₁ * t.2)
  mergeSortPolyBy listLexCmp rows

/-- Remove element at index `k` from a list. -/
@[expose] def listRemoveAt {α : Type*} : List α → ℕ → List α
  | [], _ => []
  | a :: t, k => match k with | 0 => t | k' + 1 => a :: listRemoveAt t k'

/-- Row expansion step of recursive Pfaffian algorithm. -/
@[expose] def pfLoop (get : ℕ → ℕ → List (List ℕ × ℤ))
    (subPf : List ℕ → List (List ℕ × ℤ)) (i0 : ℕ) (origRest : List ℕ) (k : ℕ) :
    List ℕ → List (List ℕ × ℤ)
  | [] => []
  | ik :: tl =>
    let entry := get i0 ik
    let rest' := pfLoop get subPf i0 origRest (k + 1) tl
    if entry.isEmpty then rest'
    else
      let sub := mulPoly entry (subPf (listRemoveAt origRest k))
      let signed := if k % 2 == 0 then sub else negPoly sub
      addPolyBy listLexCmp signed rest'

/-- Recursive Pfaffian computation over an index list `l`. -/
@[expose] def pfAux (get : ℕ → ℕ → List (List ℕ × ℤ)) :
    ℕ → List ℕ → List (List ℕ × ℤ)
  | 0, l => match l with | [] => [([], 1)] | _ => []
  | fuel + 1, l =>
    match l with
    | [] => [([], 1)]
    | [_] => []
    | i0 :: rest => pfLoop get (pfAux get fuel) i0 rest 0 rest

/-- Ordered upper-triangular pairs `(i, j)` with `i < j < p`. -/
@[expose] def pairsNat (p : ℕ) : List (ℕ × ℕ) :=
  (List.range p).flatMap fun i ↦ ((List.range p).filter (i < ·)).map (i, ·)

/-- Ordered distinct off-diagonal pairs `(i, j)` with `i ≠ j` below `p`. -/
@[expose] def toffNat (p : ℕ) : List (ℕ × ℕ) :=
  (List.range p).flatMap fun i ↦ ((List.range p).filter (i != ·)).map (i, ·)

/-- Sparse polynomial exponentiation `P ^ k`. -/
@[expose] def sPow (P : List (List ℕ × ℤ)) : ℕ → List (List ℕ × ℤ)
  | 0 => [([], 1)]
  | 1 => P
  | 2 => mulPoly P P
  | 3 => mulPoly P (mulPoly P P)
  | 4 => let s := mulPoly P P; mulPoly s s
  | k + 5 => mulPoly P (sPow P (k + 4))

/-- Comparator on `ℕ`. -/
@[expose] def natCmp (a b : ℕ) : Ordering :=
  if a < b then .lt else if b < a then .gt else .eq

/-- Sparse polynomial entry `(r, c)` of the symbolic `2p × 2p` alternating matrix `K`. -/
@[expose] def pfSkewEntry (p r c : ℕ) : List (List ℕ × ℤ) :=
  let pairs := pairsNat p
  let toffs := toffNat p
  let np := pairs.length
  let nt := toffs.length
  if r < p then
    if c < p then
      if r < c then [([2 * pairs.idxOf (r, c)], 1)]
      else if c < r then [([2 * pairs.idxOf (c, r)], -1)]
      else []
    else
      let j := c - p
      if r == j then [([2 * np + nt + r], -1)]
      else [([2 * np + toffs.idxOf (r, j)], -1)]
  else
    let i := r - p
    if c < p then
      if c == i then [([2 * np + nt + c], 1)]
      else [([2 * np + toffs.idxOf (c, i)], 1)]
    else
      let j := c - p
      if i < j then [([2 * pairs.idxOf (i, j) + 1], 1)]
      else if j < i then [([2 * pairs.idxOf (j, i) + 1], -1)]
      else []

/-- Sparse polynomial representing the Pfaffian of the symbolic `2p × 2p` matrix `K`. -/
@[expose] def pfSkewPoly (p : ℕ) : List (List ℕ × ℤ) :=
  pfAux (pfSkewEntry p) p (List.range (2 * p))

/-- Horner evaluation of an integer coefficient list `[a₀, a₁, ...]` at `c : R`. -/
def evalIntPoly {R : Type*} [CommRing R] (c : R) : List ℤ → R
  | [] => 0
  | a :: as => (a : R) + c * evalIntPoly c as

/-- Empty list evaluates to `0` under `evalIntPoly`. -/
@[simp]
theorem evalIntPoly_nil {R : Type*} [CommRing R] (c : R) :
    evalIntPoly c [] = 0 := by rfl

/-- Cons step for `evalIntPoly`. -/
@[simp]
theorem evalIntPoly_cons {R : Type*} [CommRing R] (c : R) (a : ℤ) (as : List ℤ) :
    evalIntPoly c (a :: as) = (a : R) + c * evalIntPoly c as := by rfl

end SparseListDefs

section OrderAndEval

noncomputable section

private lemma nodup_flatMap_disjoint {α β : Type*} (f : α → List β) :
    ∀ (l : List α), l.Nodup → (∀ a ∈ l, (f a).Nodup) →
      (∀ a b, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) → (l.flatMap f).Nodup
  | [], _, _, _ => by simp
  | a :: l, hl, hnd, hdisj => by
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hnd a (List.mem_cons_self ..),
      nodup_flatMap_disjoint f l (List.nodup_cons.mp hl).2
        (fun x hx ↦ hnd x (List.mem_cons_of_mem _ hx)) hdisj,
      fun y hy1 z hz heq ↦ ?_⟩
    rw [List.mem_flatMap] at hz
    rcases hz with ⟨b, hb, hzb⟩
    exact hdisj a b (fun h ↦ (List.nodup_cons.mp hl).1 (h ▸ hb)) y hy1 (heq ▸ hzb)

/-- Membership characterization for `pairsNat p`. -/
theorem mem_pairsNat {p i j : ℕ} : (i, j) ∈ pairsNat p ↔ i < p ∧ j < p ∧ i < j := by
  simp only [pairsNat, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.ext_iff]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩; exact ⟨ha, hb, hab⟩
  · rintro ⟨hi, hj, hij⟩; exact ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩

/-- `pairsNat p` has no duplicate pairs. -/
theorem pairsNat_nodup (p : ℕ) : (pairsNat p).Nodup := by
  refine nodup_flatMap_disjoint _ (List.range p) List.nodup_range (fun a _ ↦ ?_) ?_
  · exact (List.nodup_range.filter _).map fun _ _ h ↦ (Prod.mk.inj h).2
  · intro a b hab ⟨x, y⟩ hxa hxb
    simp only [List.mem_map, List.mem_filter, Prod.ext_iff] at hxa hxb
    rcases hxa with ⟨_, _, rfl, rfl⟩; rcases hxb with ⟨_, _, heq, _⟩; exact hab heq.symm

/-- Membership characterization for `toffNat p`. -/
theorem mem_toffNat {p i j : ℕ} : (i, j) ∈ toffNat p ↔ i < p ∧ j < p ∧ i ≠ j := by
  simp only [toffNat, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    bne_iff_ne, ne_eq, Prod.ext_iff]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩; exact ⟨ha, hb, hab⟩
  · rintro ⟨hi, hj, hij⟩; exact ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩

/-- `toffNat p` has no duplicate pairs. -/
theorem toffNat_nodup (p : ℕ) : (toffNat p).Nodup := by
  refine nodup_flatMap_disjoint _ (List.range p) List.nodup_range (fun a _ ↦ ?_) ?_
  · exact (List.nodup_range.filter _).map fun _ _ h ↦ (Prod.mk.inj h).2
  · intro a b hab ⟨x, y⟩ hxa hxb
    simp only [List.mem_map, List.mem_filter, Prod.ext_iff] at hxa hxb
    rcases hxa with ⟨_, _, rfl, rfl⟩; rcases hxb with ⟨_, _, heq, _⟩; exact hab heq.symm

/-- `listLexCmp a b = .eq ↔ a = b`. -/
theorem listLexCmp_eq_iff : ∀ a b : List ℕ, listLexCmp a b = .eq ↔ a = b
  | [], [] => by simp [listLexCmp]
  | [], _ :: _ => by simp [listLexCmp]
  | _ :: _, [] => by simp [listLexCmp]
  | x :: xs, y :: ys => by
    simp only [listLexCmp]; split_ifs with h1 h2
    · constructor
      · intro h; cases h
      · intro h; injection h with hx; omega
    · constructor
      · intro h; cases h
      · intro h; injection h with hx; omega
    · have hxy : x = y := by omega
      subst hxy; simpa using listLexCmp_eq_iff xs ys

/-- `listLexCmp a b = .lt ↔ listLexCmp b a = .gt`. -/
theorem listLexCmp_lt_gt : ∀ a b : List ℕ, listLexCmp a b = .lt ↔ listLexCmp b a = .gt
  | [], [] => by simp [listLexCmp]
  | [], _ :: _ => by simp [listLexCmp]
  | _ :: _, [] => by simp [listLexCmp]
  | x :: xs, y :: ys => by
    simp only [listLexCmp]; rcases lt_trichotomy x y with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [listLexCmp_lt_gt xs ys]
    · simp [h, not_lt_of_gt h]

/-- Transitivity of `listLexCmp _ _ = .lt`. -/
theorem listLexCmp_lt_trans :
    ∀ a b c : List ℕ, listLexCmp a b = .lt → listLexCmp b c = .lt → listLexCmp a c = .lt
  | [], _, [], _, hbc => by cases ‹List ℕ› <;> simp [listLexCmp] at hbc
  | [], _, _ :: _, _, _ => by simp [listLexCmp]
  | _ :: _, [], _, hab, _ => by simp [listLexCmp] at hab
  | x :: xs, y :: ys, [], _, hbc => by simp [listLexCmp] at hbc
  | x :: xs, y :: ys, z :: zs, hab, hbc => by
    simp only [listLexCmp] at hab hbc ⊢
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · rcases lt_trichotomy y z with hyz | rfl | hzy
      · simp [lt_trans hxy hyz]
      · simp [hxy]
      · simp [hzy, not_lt_of_gt hzy] at hbc
    · rcases lt_trichotomy x z with hxz | rfl | hzx
      · simp [hxz]
      · simp only [lt_self_iff_false, ↓reduceIte] at hab hbc ⊢
        exact listLexCmp_lt_trans xs ys zs hab hbc
      · simp [hzx, not_lt_of_gt hzx] at hbc
    · simp [hyx, not_lt_of_gt hyx] at hab

/-- `natCmp a b = .eq ↔ a = b`. -/
theorem natCmp_eq_iff (a b : ℕ) : natCmp a b = .eq ↔ a = b := by
  dsimp only [natCmp]; split_ifs with h1 h2
  · exact ⟨by rintro ⟨⟩, fun h ↦ absurd h (ne_of_lt h1)⟩
  · exact ⟨by rintro ⟨⟩, fun h ↦ absurd h.symm (ne_of_lt h2)⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩

/-- `natCmp a b = .lt ↔ natCmp b a = .gt`. -/
theorem natCmp_lt_gt (a b : ℕ) : natCmp a b = .lt ↔ natCmp b a = .gt := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [natCmp, h, not_lt_of_gt h]
  · simp [natCmp]
  · simp [natCmp, h, not_lt_of_gt h]

/-- Transitivity of `natCmp _ _ = .lt`. -/
theorem natCmp_lt_trans (a b c : ℕ) :
    natCmp a b = .lt → natCmp b c = .lt → natCmp a c = .lt := by
  intro ha hb
  have hab : a < b := by
    rcases lt_trichotomy a b with h | rfl | h
    · exact h
    · simp [natCmp] at ha
    · simp [natCmp, h, not_lt_of_gt h] at ha
  have hbc : b < c := by
    rcases lt_trichotomy b c with h | rfl | h
    · exact h
    · simp [natCmp] at hb
    · simp [natCmp, h, not_lt_of_gt h] at hb
  have hac : a < c := lt_trans hab hbc
  simp [natCmp, hac]

/-- Generic linear evaluation of a sparse association list `List (α × ℤ)` into a `CommRing A`. -/
def evalList {α A : Type*} [CommRing A] (ev : α → A) (P : List (α × ℤ)) : A :=
  (P.map fun (k, c) ↦ (c : A) * ev k).sum

/-- Definitional unfolding of `evalList`. -/
theorem evalList_def {α A : Type*} [CommRing A] (ev : α → A) (P : List (α × ℤ)) :
    evalList ev P = (P.map fun (k, c) ↦ (c : A) * ev k).sum := by rfl

/-- Evaluation of the empty sparse list. -/
@[simp]
theorem evalList_nil {α A : Type*} [CommRing A] (ev : α → A) :
    evalList ev ([] : List (α × ℤ)) = 0 := by simp [evalList]

/-- Evaluation of a cons cell in a sparse list. -/
@[simp]
theorem evalList_cons {α A : Type*} [CommRing A] (ev : α → A) (k : α) (c : ℤ)
    (P : List (α × ℤ)) : evalList ev ((k, c) :: P) = (c : A) * ev k + evalList ev P := by
  simp [evalList]

/-- `evalList` commutes with `List.append`. -/
theorem evalList_append {α A : Type*} [CommRing A] (ev : α → A) (P Q : List (α × ℤ)) :
    evalList ev (P ++ Q) = evalList ev P + evalList ev Q := by
  simp [evalList]

/-- `evalList` commutes with `negPoly`. -/
theorem evalList_negPoly {α A : Type*} [CommRing A] (ev : α → A) (P : List (α × ℤ)) :
    evalList ev (negPoly P) = -evalList ev P := by
  induction P with
  | nil => simp [negPoly]
  | cons kv P ih =>
    rcases kv with ⟨k, c⟩
    change evalList ev ((k, -c) :: negPoly P) = -evalList ev ((k, c) :: P)
    rw [evalList_cons, evalList_cons, ih, Int.cast_neg]; ring

private lemma evalList_addPolyFuel {α A : Type*} [CommRing A]
    (cmp : α → α → Ordering) (hcmp : ∀ a b, cmp a b = .eq → a = b) (ev : α → A) :
    ∀ (fuel : ℕ) (as bs : List (α × ℤ)), as.length + bs.length ≤ fuel →
      evalList ev (addPolyFuel cmp fuel as bs) = evalList ev as + evalList ev bs
  | 0, as, bs, h => by
    have ha : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha; subst hb; simp [addPolyFuel]
  | fuel + 1, [], bs, _ => by simp [addPolyFuel]
  | fuel + 1, (_, _) :: _, [], _ => by simp [addPolyFuel]
  | fuel + 1, (k₁, c₁) :: as', (k₂, c₂) :: bs', h => by
    dsimp only [addPolyFuel]
    rcases hc : cmp k₁ k₂ with _ | _ | _
    · rw [evalList_cons,
        evalList_addPolyFuel cmp hcmp ev fuel as' ((k₂, c₂) :: bs') (by simp at h ⊢; omega)]
      simp only [evalList_cons]; ring
    · rw [hcmp k₁ k₂ hc]; split_ifs with h0
      · have hzero : c₁ + c₂ = 0 := by simpa using h0
        rw [evalList_addPolyFuel cmp hcmp ev fuel as' bs' (by simp at h ⊢; omega)]
        simp only [evalList_cons]
        have hc0 : (c₁ : A) * ev k₂ + (c₂ : A) * ev k₂ = 0 := by
          rw [← add_mul, ← Int.cast_add, hzero, Int.cast_zero, zero_mul]
        calc evalList ev as' + evalList ev bs'
            = evalList ev as' + evalList ev bs' +
                ((c₁ : A) * ev k₂ + (c₂ : A) * ev k₂) := by rw [hc0, add_zero]
          _ = (c₁ : A) * ev k₂ + evalList ev as' +
                ((c₂ : A) * ev k₂ + evalList ev bs') := by ring
      · rw [evalList_cons, evalList_addPolyFuel cmp hcmp ev fuel as' bs' (by simp at h ⊢; omega)]
        simp only [evalList_cons, Int.cast_add]; ring
    · rw [evalList_cons,
        evalList_addPolyFuel cmp hcmp ev fuel ((k₁, c₁) :: as') bs' (by simp at h ⊢; omega)]
      simp only [evalList_cons]; ring

/-- `evalList` is additive under `addPolyBy`. -/
theorem evalList_addPolyBy {α A : Type*} [CommRing A]
    (cmp : α → α → Ordering) (hcmp : ∀ a b, cmp a b = .eq → a = b) (ev : α → A)
    (as bs : List (α × ℤ)) :
    evalList ev (addPolyBy cmp as bs) = evalList ev as + evalList ev bs :=
  evalList_addPolyFuel cmp hcmp ev (as.length + bs.length) as bs le_rfl

private lemma evalList_pairPolyList {α A : Type*} [CommRing A]
    (cmp : α → α → Ordering) (hcmp : ∀ a b, cmp a b = .eq → a = b) (ev : α → A) :
    ∀ ls : List (List (α × ℤ)),
      ((pairPolyList cmp ls).map (evalList ev)).sum = (ls.map (evalList ev)).sum
  | [] => by simp [pairPolyList]
  | [a] => by simp [pairPolyList]
  | a :: b :: rest => by
    simp only [pairPolyList, List.map_cons, List.sum_cons, evalList_addPolyBy cmp hcmp ev]
    rw [evalList_pairPolyList cmp hcmp ev rest, add_assoc]

private lemma evalList_mergeSortLoop {α A : Type*} [CommRing A]
    (cmp : α → α → Ordering) (hcmp : ∀ a b, cmp a b = .eq → a = b) (ev : α → A) :
    ∀ (fuel : ℕ) (ls : List (List (α × ℤ))),
      evalList ev (mergeSortLoop cmp fuel ls) = (ls.map (evalList ev)).sum
  | 0, ls => by
    dsimp only [mergeSortLoop]
    induction ls with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons,
        evalList_addPolyBy cmp hcmp ev, ih]
  | fuel + 1, [] => by simp [mergeSortLoop]
  | fuel + 1, [a] => by simp [mergeSortLoop]
  | fuel + 1, a :: b :: rest => by
    dsimp only [mergeSortLoop]
    rw [evalList_mergeSortLoop cmp hcmp ev fuel (pairPolyList cmp (a :: b :: rest)),
      evalList_pairPolyList cmp hcmp ev]

/-- `evalList` converts `mergeSortPolyBy` to the sum of evaluated summands. -/
theorem evalList_mergeSortPolyBy {α A : Type*} [CommRing A]
    (cmp : α → α → Ordering) (hcmp : ∀ a b, cmp a b = .eq → a = b) (ev : α → A)
    (ls : List (List (α × ℤ))) :
    evalList ev (mergeSortPolyBy cmp ls) = (ls.map (evalList ev)).sum :=
  evalList_mergeSortLoop cmp hcmp ev ls.length ls

/-- `evalList` preserves sums across `filterNonzeroSingletons`. -/
theorem evalList_filterNonzeroSingletons {α A : Type*} [CommRing A]
    (ev : α → A) (l : List (α × ℤ)) :
    ((filterNonzeroSingletons l).map (evalList ev)).sum = evalList ev l := by
  induction l with
  | nil => simp [filterNonzeroSingletons]
  | cons kv l ih =>
    rcases kv with ⟨m, c⟩
    dsimp only [filterNonzeroSingletons]
    split_ifs with h
    · have hc : c = 0 := by simpa using h
      subst hc; rw [ih, evalList_cons, Int.cast_zero, zero_mul, zero_add]
    · simp only [List.map_cons, List.sum_cons, ih, evalList_cons, evalList_nil, add_zero]

private lemma addPolyFuel_forall {α : Type*} (cmp : α → α → Ordering) (Q : α → Prop) :
    ∀ (fuel : ℕ) (as bs : List (α × ℤ)),
      (∀ t ∈ as, Q t.1) → (∀ t ∈ bs, Q t.1) →
      ∀ t ∈ addPolyFuel cmp fuel as bs, Q t.1
  | 0, [], _, _, hbs => by simpa [addPolyFuel] using hbs
  | 0, _ :: _, _, has, _ => by simpa [addPolyFuel] using has
  | fuel + 1, [], _, _, hbs => by simpa [addPolyFuel] using hbs
  | fuel + 1, (_, _) :: _, [], has, _ => by simpa [addPolyFuel] using has
  | fuel + 1, (k₁, c₁) :: as', (k₂, c₂) :: bs', has, hbs => by
    dsimp only [addPolyFuel]
    have hk₁ : Q k₁ := has _ (List.mem_cons_self ..)
    have hk₂ : Q k₂ := hbs _ (List.mem_cons_self ..)
    have has' : ∀ t ∈ as', Q t.1 := fun t ht ↦ has t (List.mem_cons_of_mem _ ht)
    have hbs' : ∀ t ∈ bs', Q t.1 := fun t ht ↦ hbs t (List.mem_cons_of_mem _ ht)
    cases cmp k₁ k₂ with
    | lt =>
      intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
      · exact hk₁
      · exact addPolyFuel_forall cmp Q fuel as' ((k₂, c₂) :: bs') has' hbs t ht'
    | gt =>
      intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
      · exact hk₂
      · exact addPolyFuel_forall cmp Q fuel ((k₁, c₁) :: as') bs' has hbs' t ht'
    | eq =>
      split_ifs
      · exact addPolyFuel_forall cmp Q fuel as' bs' has' hbs'
      · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
        · exact hk₁
        · exact addPolyFuel_forall cmp Q fuel as' bs' has' hbs' t ht'

/-- Invariance of a key predicate under `addPolyBy`. -/
theorem addPolyBy_forall {α : Type*} (cmp : α → α → Ordering) (Q : α → Prop)
    {as bs : List (α × ℤ)} (has : ∀ t ∈ as, Q t.1) (hbs : ∀ t ∈ bs, Q t.1) :
    ∀ t ∈ addPolyBy cmp as bs, Q t.1 :=
  addPolyFuel_forall cmp Q _ as bs has hbs

private lemma pairPolyList_forall {α : Type*} (cmp : α → α → Ordering) (Q : α → Prop) :
    ∀ ls : List (List (α × ℤ)),
      (∀ P ∈ ls, ∀ t ∈ P, Q t.1) →
      ∀ P' ∈ pairPolyList cmp ls, ∀ t ∈ P', Q t.1
  | [], _ => by simp [pairPolyList]
  | [x], hx => by simpa [pairPolyList] using hx x (List.mem_cons_self ..)
  | x :: y :: ys, hxy => by
    intro P' hP'; rcases List.mem_cons.mp hP' with rfl | hP''
    · exact addPolyBy_forall cmp Q (hxy x (List.mem_cons_self ..))
        (hxy y (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · exact pairPolyList_forall cmp Q ys
        (fun z hz ↦ hxy z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) P' hP''

private lemma mergeSortLoop_forall {α : Type*} (cmp : α → α → Ordering) (Q : α → Prop) :
    ∀ (fuel : ℕ) (ls : List (List (α × ℤ))),
      (∀ P ∈ ls, ∀ t ∈ P, Q t.1) → ∀ t ∈ mergeSortLoop cmp fuel ls, Q t.1
  | 0, [], _ => by simp [mergeSortLoop]
  | 0, P :: ls, hls => by
    dsimp only [mergeSortLoop] at *
    exact addPolyBy_forall cmp Q (hls P (List.mem_cons_self ..))
      (mergeSortLoop_forall cmp Q 0 ls (fun P' hP' ↦ hls P' (List.mem_cons_of_mem _ hP')))
  | fuel + 1, [], _ => by simp [mergeSortLoop]
  | fuel + 1, [P], hls => by simpa [mergeSortLoop] using hls P (List.mem_cons_self ..)
  | fuel + 1, a :: b :: rest, hls =>
    mergeSortLoop_forall cmp Q fuel _ (pairPolyList_forall cmp Q (a :: b :: rest) hls)

/-- Invariance of a key predicate under `mergeSortPolyBy`. -/
theorem mergeSortPolyBy_forall {α : Type*} (cmp : α → α → Ordering) (Q : α → Prop)
    (ls : List (List (α × ℤ))) (hls : ∀ P ∈ ls, ∀ t ∈ P, Q t.1) :
    ∀ t ∈ mergeSortPolyBy cmp ls, Q t.1 :=
  mergeSortLoop_forall cmp Q ls.length ls hls

private lemma addPolyFuel_pairwise {α : Type*} (cmp : α → α → Ordering)
    (heq : ∀ a b, cmp a b = .eq → a = b)
    (hlt_gt : ∀ a b, cmp a b = .lt ↔ cmp b a = .gt)
    (hlt_trans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt) :
    ∀ (fuel : ℕ) (as bs : List (α × ℤ)),
      as.Pairwise (fun x y ↦ cmp x.1 y.1 = .lt) →
      bs.Pairwise (fun x y ↦ cmp x.1 y.1 = .lt) →
      (addPolyFuel cmp fuel as bs).Pairwise (fun x y ↦ cmp x.1 y.1 = .lt)
  | 0, [], bs, _, hbs => by simpa [addPolyFuel] using hbs
  | 0, _ :: _, _, has, _ => by simpa [addPolyFuel] using has
  | fuel + 1, [], bs, _, hbs => by simpa [addPolyFuel] using hbs
  | fuel + 1, (k₁, c₁) :: as', [], has, _ => by simpa [addPolyFuel] using has
  | fuel + 1, (k₁, c₁) :: as', (k₂, c₂) :: bs', has, hbs => by
    dsimp only [addPolyFuel]
    have hasp := List.pairwise_cons.mp has
    have hbsp := List.pairwise_cons.mp hbs
    rcases hc : cmp k₁ k₂ with _ | _ | _
    · refine List.pairwise_cons.mpr ⟨addPolyFuel_forall cmp (fun k ↦ cmp k₁ k = .lt)
        fuel as' ((k₂, c₂) :: bs') hasp.1 (fun t ht ↦ ?_),
        addPolyFuel_pairwise cmp heq hlt_gt hlt_trans fuel as' ((k₂, c₂) :: bs') hasp.2 hbs⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hc
      · exact hlt_trans k₁ k₂ t.1 hc (hbsp.1 t ht')
    · have hk : k₁ = k₂ := heq k₁ k₂ hc
      subst hk; split_ifs
      · exact addPolyFuel_pairwise cmp heq hlt_gt hlt_trans fuel as' bs' hasp.2 hbsp.2
      · refine List.pairwise_cons.mpr ⟨addPolyFuel_forall cmp (fun k ↦ cmp k₁ k = .lt)
          fuel as' bs' hasp.1 hbsp.1,
          addPolyFuel_pairwise cmp heq hlt_gt hlt_trans fuel as' bs' hasp.2 hbsp.2⟩
    · have hc' : cmp k₂ k₁ = .lt := (hlt_gt k₂ k₁).mpr hc
      refine List.pairwise_cons.mpr ⟨addPolyFuel_forall cmp (fun k ↦ cmp k₂ k = .lt)
        fuel ((k₁, c₁) :: as') bs' (fun t ht ↦ ?_) hbsp.1,
        addPolyFuel_pairwise cmp heq hlt_gt hlt_trans fuel ((k₁, c₁) :: as') bs' has hbsp.2⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hc'
      · exact hlt_trans k₂ k₁ t.1 hc' (hasp.1 t ht')

/-- Strict `cmp`-sortedness preservation for `mergeSortPolyBy`. -/
theorem mergeSortPolyBy_pairwise {α : Type*} (cmp : α → α → Ordering)
    (heq : ∀ a b, cmp a b = .eq → a = b)
    (hlt_gt : ∀ a b, cmp a b = .lt ↔ cmp b a = .gt)
    (hlt_trans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt)
    (ls : List (List (α × ℤ)))
    (hls : ∀ P ∈ ls, P.Pairwise (fun x y ↦ cmp x.1 y.1 = .lt)) :
    (mergeSortPolyBy cmp ls).Pairwise (fun x y ↦ cmp x.1 y.1 = .lt) := by
  have hloop : ∀ (fuel : ℕ) (ms : List (List (α × ℤ))),
      (∀ P ∈ ms, P.Pairwise (fun x y ↦ cmp x.1 y.1 = .lt)) →
      (mergeSortLoop cmp fuel ms).Pairwise (fun x y ↦ cmp x.1 y.1 = .lt) := by
    intro fuel; induction fuel with
    | zero =>
      intro ms hms; induction ms with
      | nil => simp [mergeSortLoop]
      | cons a l ih =>
        dsimp only [mergeSortLoop] at *
        exact addPolyFuel_pairwise cmp heq hlt_gt hlt_trans _ _ _
          (hms a (List.mem_cons_self ..)) (ih fun P hP ↦ hms P (List.mem_cons_of_mem _ hP))
    | succ fuel ih =>
      intro ms hms; cases ms with
      | nil => simp [mergeSortLoop]
      | cons a rest =>
        cases rest with
        | nil => simpa [mergeSortLoop] using hms a (List.mem_cons_self ..)
        | cons b tl =>
          dsimp only [mergeSortLoop]; refine ih _ ?_
          clear hls ih ls; revert hms
          generalize hms0 : a :: b :: tl = zs; clear hms0
          induction zs using List.twoStepInduction with
          | nil => simp [pairPolyList]
          | singleton x => intro h; simpa [pairPolyList] using h x (List.mem_cons_self ..)
          | cons_cons x y zs ihz =>
            intro h P hP; rcases List.mem_cons.mp hP with rfl | hP'
            · exact addPolyFuel_pairwise cmp heq hlt_gt hlt_trans _ _ _
                (h x (List.mem_cons_self ..))
                (h y (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            · exact ihz (fun z hz ↦ h z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) P hP'
  exact hloop ls.length ls hls

/-- Monomial `∏_{i ∈ m} X_i` over any commutative ring `R`. -/
def monToMvR {R : Type*} [CommRing R] (m : List ℕ) : MvPolynomial ℕ R :=
  (m.map MvPolynomial.X).prod

/-- Empty list gives monomial `1`. -/
@[simp]
theorem monToMvR_nil {R : Type*} [CommRing R] :
    (monToMvR [] : MvPolynomial ℕ R) = 1 := by simp [monToMvR]

/-- Cons step for `monToMvR`. -/
@[simp]
theorem monToMvR_cons {R : Type*} [CommRing R] (a : ℕ) (as : List ℕ) :
    (monToMvR (a :: as) : MvPolynomial ℕ R) = MvPolynomial.X a * monToMvR as := by
  simp [monToMvR]

/-- `monToMvR` maps `List.append` to multiplication. -/
theorem monToMvR_append {R : Type*} [CommRing R] (as bs : List ℕ) :
    (monToMvR (as ++ bs) : MvPolynomial ℕ R) = monToMvR as * monToMvR bs := by
  simp [monToMvR]

/-- `monToMvR` maps `List.replicate k u` to `X u ^ k`. -/
theorem monToMvR_replicate {R : Type*} [CommRing R] (k u : ℕ) :
    (monToMvR (List.replicate k u) : MvPolynomial ℕ R) = MvPolynomial.X u ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, monToMvR_cons, ih, pow_succ']

/-- Total degree bound `(monToMvR l).totalDegree ≤ l.length`. -/
theorem monToMvR_totalDegree_le {R : Type*} [CommRing R] :
    ∀ l : List ℕ, (monToMvR l : MvPolynomial ℕ R).totalDegree ≤ l.length
  | [] => by simp
  | a :: as => by
    rw [monToMvR_cons]
    have hX : (MvPolynomial.X a : MvPolynomial ℕ R).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial R with _ | _
      · rw [Subsingleton.elim (MvPolynomial.X a : MvPolynomial ℕ R) 0]; simp
      · simp
    have had := monToMvR_totalDegree_le (R := R) as
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [List.length_cons]; omega)

/-- If `u ∉ l`, then `pderiv u (monToMvR l) = 0`. -/
theorem pderiv_monToMvR_eq_zero {R : Type*} [CommRing R] (u : ℕ) :
    ∀ l : List ℕ, u ∉ l → MvPolynomial.pderiv u (monToMvR l : MvPolynomial ℕ R) = 0
  | [], _ => by simp
  | a :: as, h => by
    have hua : u ≠ a := fun heq ↦ h (heq ▸ List.mem_cons_self ..)
    have huas : u ∉ as := fun hmem ↦ h (List.mem_cons_of_mem _ hmem)
    rw [monToMvR_cons, MvPolynomial.pderiv_mul, pderiv_monToMvR_eq_zero u as huas,
      MvPolynomial.pderiv_X, Pi.single_eq_of_ne hua.symm]
    simp

/-- Evaluation of a sparse `List (List ℕ × ℤ)` into `MvPolynomial ℕ R`. -/
def polyToMvR {R : Type*} [CommRing R] (P : List (List ℕ × ℤ)) : MvPolynomial ℕ R :=
  evalList monToMvR P

/-- Definitional unfolding of `polyToMvR`. -/
theorem polyToMvR_def {R : Type*} [CommRing R] (P : List (List ℕ × ℤ)) :
    (polyToMvR P : MvPolynomial ℕ R) = evalList monToMvR P := by rfl

private lemma monToMvR_insertNat {R : Type*} [CommRing R] (a : ℕ) :
    ∀ bs : List ℕ, (monToMvR (insertNat a bs) : MvPolynomial ℕ R) =
      MvPolynomial.X a * monToMvR bs
  | [] => by simp [insertNat]
  | b :: bs => by
    dsimp only [insertNat]; split_ifs with h
    · simp
    · rw [monToMvR_cons, monToMvR_insertNat a bs, monToMvR_cons]; ring

/-- `monToMvR` maps `mergeMon` to multiplication. -/
theorem monToMvR_mergeMon {R : Type*} [CommRing R] :
    ∀ as bs : List ℕ, (monToMvR (mergeMon as bs) : MvPolynomial ℕ R) =
      monToMvR as * monToMvR bs
  | [], bs => by simp [mergeMon]
  | a :: as, bs => by
    change (monToMvR (insertNat a (mergeMon as bs)) : MvPolynomial ℕ R) =
      monToMvR (a :: as) * monToMvR bs
    rw [monToMvR_insertNat, monToMvR_mergeMon as bs, monToMvR_cons, mul_assoc]

private lemma insertNat_length (a : ℕ) : ∀ bs : List ℕ, (insertNat a bs).length = bs.length + 1
  | [] => by simp [insertNat]
  | b :: bs => by dsimp only [insertNat]; split_ifs <;> simp [insertNat_length a bs]

/-- Length additivity of `mergeMon`. -/
theorem mergeMon_length : ∀ as bs : List ℕ, (mergeMon as bs).length = as.length + bs.length
  | [], bs => by simp [mergeMon]
  | a :: as, bs => by
    change (insertNat a (mergeMon as bs)).length = (a :: as).length + bs.length
    rw [insertNat_length, mergeMon_length as bs]; simp; omega

private lemma insertNat_count (a x : ℕ) :
    ∀ bs : List ℕ, (insertNat a bs).count x = (if a = x then 1 else 0) + bs.count x
  | [] => by simp only [insertNat, List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
  | b :: bs => by
    by_cases h : a ≤ b
    · dsimp only [insertNat]; simp only [h, ↓reduceIte, List.count_cons, beq_iff_eq]
      split_ifs <;> omega
    · dsimp only [insertNat]
      simp only [h, ↓reduceIte, List.count_cons, insertNat_count a x bs]
      omega

/-- Multiplicity additivity of `mergeMon`. -/
theorem mergeMon_count (x : ℕ) :
    ∀ as bs : List ℕ, (mergeMon as bs).count x = as.count x + bs.count x
  | [], bs => by simp [mergeMon]
  | a :: as, bs => by
    change (insertNat a (mergeMon as bs)).count x = (a :: as).count x + bs.count x
    rw [insertNat_count, mergeMon_count x as bs, List.count_cons]
    simp only [beq_iff_eq]; omega

private lemma insertNat_sorted {a : ℕ} :
    ∀ {bs : List ℕ}, bs.Pairwise (· ≤ ·) → (insertNat a bs).Pairwise (· ≤ ·)
  | [], _ => by simp [insertNat]
  | b :: bs, hbs => by
    dsimp only [insertNat]; split_ifs with h
    · exact List.pairwise_cons.mpr ⟨fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h
        · exact le_trans h ((List.pairwise_cons.mp hbs).1 x hx'), hbs⟩
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
        insertNat_sorted (List.pairwise_cons.mp hbs).2⟩
      have hx' : x = a ∨ x ∈ bs := by
        clear hbs; induction bs generalizing x with
        | nil => simpa [insertNat] using hx
        | cons c cs ih =>
          dsimp only [insertNat] at hx; split_ifs at hx with h'
          · rcases List.mem_cons.mp hx with rfl | hc
            · exact Or.inl rfl
            · exact Or.inr hc
          · rcases List.mem_cons.mp hx with rfl | hc
            · exact Or.inr (List.mem_cons_self ..)
            · rcases ih x hc with rfl | hcs
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ hcs)
      rcases hx' with rfl | hx''
      · omega
      · exact (List.pairwise_cons.mp hbs).1 x hx''

/-- Sortedness preservation for `mergeMon`. -/
theorem mergeMon_sorted :
    ∀ {as bs : List ℕ}, bs.Pairwise (· ≤ ·) → (mergeMon as bs).Pairwise (· ≤ ·)
  | [], _, hbs => hbs
  | a :: as, bs, hbs => by
    simpa [mergeMon] using insertNat_sorted (mergeMon_sorted (as := as) hbs)

/-- `polyToMvR` maps `mulPoly` to polynomial multiplication. -/
theorem polyToMvR_mulPoly {R : Type*} [CommRing R] (P Q : List (List ℕ × ℤ)) :
    (polyToMvR (mulPoly P Q) : MvPolynomial ℕ R) = polyToMvR P * polyToMvR Q := by
  have hrow (m₁ : List ℕ) (c₁ : ℤ) (S : List (List ℕ × ℤ)) :
      (polyToMvR (S.map fun t ↦ (mergeMon m₁ t.1, c₁ * t.2)) : MvPolynomial ℕ R) =
        (c₁ : MvPolynomial ℕ R) * monToMvR m₁ * polyToMvR S := by
    induction S with
    | nil => simp [polyToMvR]
    | cons kv S ihS =>
      rw [List.map_cons, polyToMvR_def, evalList_cons, ← polyToMvR_def, ihS, monToMvR_mergeMon,
        Int.cast_mul, polyToMvR_def (kv :: S), evalList_cons, polyToMvR_def S]
      ring
  dsimp only [mulPoly, polyToMvR]
  rw [evalList_mergeSortPolyBy listLexCmp (fun a b h ↦ (listLexCmp_eq_iff a b).mp h), List.map_map]
  simp_rw [Function.comp_def, evalList_mergeSortPolyBy listLexCmp
    (fun a b h ↦ (listLexCmp_eq_iff a b).mp h), evalList_filterNonzeroSingletons]
  induction P with
  | nil => simp
  | cons kv P ih =>
    rw [List.map_cons, List.sum_cons]
    change evalList monToMvR (Q.map fun t ↦ (mergeMon kv.1 t.1, kv.2 * t.2)) + _ = _
    rw [← polyToMvR_def, hrow, ih, evalList_cons, add_mul]; rfl

private lemma mulPoly_inv (Q : List ℕ → Prop)
    (hmerge : ∀ a b, Q a → Q b → Q (mergeMon a b))
    {P S : List (List ℕ × ℤ)} (hP : ∀ t ∈ P, Q t.1) (hS : ∀ t ∈ S, Q t.1) :
    ∀ t ∈ mulPoly P S, Q t.1 := by
  dsimp only [mulPoly]
  refine mergeSortPolyBy_forall listLexCmp Q _ fun row hrow ↦ ?_
  rcases List.mem_map.mp hrow with ⟨⟨m₁, c₁⟩, hm₁, rfl⟩
  refine mergeSortPolyBy_forall listLexCmp Q _ fun T hT ↦ ?_
  have hfnz : ∀ l : List (List ℕ × ℤ), (∀ t ∈ l, Q t.1) →
      ∀ T ∈ filterNonzeroSingletons l, ∀ t ∈ T, Q t.1 := by
    intro l hl; induction l with
    | nil => simp [filterNonzeroSingletons]
    | cons kv l ih =>
      rcases kv with ⟨m, c⟩; dsimp only [filterNonzeroSingletons]; split_ifs
      · exact ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
      · intro T hT; rcases List.mem_cons.mp hT with rfl | hT'
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht
          exact hl _ (List.mem_cons_self ..)
        · exact ih (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)) T hT'
  refine hfnz _ (fun t ht ↦ ?_) T hT
  rcases List.mem_map.mp ht with ⟨⟨m₂, c₂⟩, hm₂, rfl⟩
  exact hmerge m₁ m₂ (hP _ hm₁) (hS _ hm₂)

private lemma mulPoly_len {p₁ p₂ : ℕ} {P S : List (List ℕ × ℤ)}
    (hP : ∀ t ∈ P, t.1.length = p₁) (hS : ∀ t ∈ S, t.1.length = p₂) :
    ∀ t ∈ mulPoly P S, t.1.length = p₁ + p₂ := by
  dsimp only [mulPoly]
  refine mergeSortPolyBy_forall listLexCmp (fun m ↦ m.length = p₁ + p₂) _ fun row hrow ↦ ?_
  rcases List.mem_map.mp hrow with ⟨⟨m₁, c₁⟩, hm₁, rfl⟩
  refine mergeSortPolyBy_forall listLexCmp (fun m ↦ m.length = p₁ + p₂) _ fun T hT ↦ ?_
  have hfnz : ∀ l : List (List ℕ × ℤ), (∀ t ∈ l, t.1.length = p₁ + p₂) →
      ∀ T ∈ filterNonzeroSingletons l, ∀ t ∈ T, t.1.length = p₁ + p₂ := by
    intro l hl; induction l with
    | nil => simp [filterNonzeroSingletons]
    | cons kv l ih =>
      rcases kv with ⟨m, c⟩; dsimp only [filterNonzeroSingletons]; split_ifs
      · exact ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
      · intro T hT; rcases List.mem_cons.mp hT with rfl | hT'
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht
          exact hl _ (List.mem_cons_self ..)
        · exact ih (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)) T hT'
  refine hfnz _ (fun t ht ↦ ?_) T hT
  rcases List.mem_map.mp ht with ⟨⟨m₂, c₂⟩, hm₂, rfl⟩
  rw [mergeMon_length, hP _ hm₁, hS _ hm₂]

/-- `polyToMvR` maps `sPow` to powers. -/
theorem polyToMvR_sPow {R : Type*} [CommRing R] (P : List (List ℕ × ℤ)) :
    ∀ k : ℕ, (polyToMvR (sPow P k) : MvPolynomial ℕ R) = (polyToMvR P) ^ k
  | 0 => by simp [sPow, polyToMvR]
  | 1 => by simp [sPow]
  | 2 => by simp [sPow, polyToMvR_mulPoly, sq]
  | 3 => by simp [sPow, polyToMvR_mulPoly]; ring
  | 4 => by simp [sPow, polyToMvR_mulPoly]; ring
  | k + 5 => by rw [sPow, polyToMvR_mulPoly, polyToMvR_sPow P (k + 4), pow_succ]; ring

/-- Sortedness preservation for `sPow`. -/
theorem sPow_sorted {P : List (List ℕ × ℤ)} (hP : ∀ t ∈ P, t.1.Pairwise (· ≤ ·)) :
    ∀ k : ℕ, ∀ t ∈ sPow P k, t.1.Pairwise (· ≤ ·)
  | 0 => by simp [sPow]
  | 1 => hP
  | 2 => mulPoly_inv _ (fun _ _ _ hb ↦ mergeMon_sorted hb) hP hP
  | 3 => mulPoly_inv _ (fun _ _ _ hb ↦ mergeMon_sorted hb) hP
      (mulPoly_inv _ (fun _ _ _ hb ↦ mergeMon_sorted hb) hP hP)
  | 4 => mulPoly_inv _ (fun _ _ _ hb ↦ mergeMon_sorted hb)
      (mulPoly_inv _ (fun _ _ _ hb ↦ mergeMon_sorted hb) hP hP)
      (mulPoly_inv _ (fun _ _ _ hb ↦ mergeMon_sorted hb) hP hP)
  | k + 5 => mulPoly_inv _ (fun _ _ _ hb ↦ mergeMon_sorted hb) hP (sPow_sorted hP (k + 4))

/-- Monomial length invariant for `sPow`. -/
theorem sPow_len {P : List (List ℕ × ℤ)} {p : ℕ} (hP : ∀ t ∈ P, t.1.length = p) :
    ∀ k : ℕ, ∀ t ∈ sPow P k, t.1.length = k * p
  | 0 => by simp [sPow]
  | 1 => by simpa [sPow] using hP
  | 2 => fun t ht ↦ by
    have := mulPoly_len hP hP t ht; omega
  | 3 => fun t ht ↦ by
    have := mulPoly_len hP (sPow_len hP 2) t ht; omega
  | 4 => fun t ht ↦ by
    have h2 := sPow_len hP 2
    have := mulPoly_len h2 h2 t ht; omega
  | k + 5 => fun t ht ↦ by
    have := mulPoly_len hP (sPow_len hP (k + 4)) t ht
    rw [show (k + 5) * p = p + (k + 4) * p by ring]; exact this

/-- `polyToMvR` maps `negPoly` to negation. -/
theorem polyToMvR_negPoly {R : Type*} [CommRing R] (P : List (List ℕ × ℤ)) :
    (polyToMvR (negPoly P) : MvPolynomial ℕ R) = -polyToMvR P :=
  evalList_negPoly monToMvR P

/-- Negation preserves sortedness of monomials. -/
theorem negPoly_sorted {P : List (List ℕ × ℤ)} (hP : ∀ t ∈ P, t.1.Pairwise (· ≤ ·)) :
    ∀ t ∈ negPoly P, t.1.Pairwise (· ≤ ·) := by
  intro t ht; simp only [negPoly, List.mem_map] at ht
  rcases ht with ⟨⟨m, c⟩, hm, rfl⟩; exact hP (m, c) hm

/-- Negation preserves monomial lengths. -/
theorem negPoly_len {P : List (List ℕ × ℤ)} {n : ℕ} (hP : ∀ t ∈ P, t.1.length = n) :
    ∀ t ∈ negPoly P, t.1.length = n := by
  intro t ht; simp only [negPoly, List.mem_map] at ht
  rcases ht with ⟨⟨m, c⟩, hm, rfl⟩; exact hP (m, c) hm

end

end OrderAndEval

section PfaffianAndReduced

noncomputable section

private lemma val_succAbove_eq {n : ℕ} (k : Fin (n + 1)) (x : Fin n) :
    (k.succAbove x).1 = if x.1 < k.1 then x.1 else x.1 + 1 := by
  dsimp only [Fin.succAbove]; split_ifs with h <;> simp_all [Fin.lt_def]

private lemma listRemoveAt_length {α : Type*} :
    ∀ (l : List α) (k : ℕ), k < l.length → (listRemoveAt l k).length + 1 = l.length
  | _ :: t, 0, _ => by simp [listRemoveAt]
  | _ :: t, k + 1, hk => by
    simp only [listRemoveAt, List.length_cons] at hk ⊢
    have := listRemoveAt_length t k (by omega); omega

private lemma listRemoveAt_get {α : Type*} :
    ∀ (l : List α) (k j : ℕ) (hk : k < l.length) (hj : j < (listRemoveAt l k).length),
      (listRemoveAt l k)[j] = l[if j < k then j else j + 1]'(by
        have := listRemoveAt_length l k hk; split_ifs <;> omega)
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | _ :: t, 0, j, _, hj => by simp [listRemoveAt]
  | _ :: t, k + 1, 0, _, _ => by simp [listRemoveAt]
  | _ :: t, k + 1, j + 1, hk, hj => by
    have hj' : j < (listRemoveAt t k).length := by simpa [listRemoveAt] using hj
    have hk' : k < t.length := by simp at hk; omega
    have ih := listRemoveAt_get t k j hk' hj'
    by_cases hjk : j < k
    · have h1 : j + 1 < k + 1 := by omega
      simpa [listRemoveAt, hjk, h1] using ih
    · have h1 : ¬ (j + 1 < k + 1) := by omega
      simpa [listRemoveAt, hjk, h1] using ih

private lemma pfLoop_eq {R : Type*} [CommRing R] (get : ℕ → ℕ → List (List ℕ × ℤ))
    (subPf : List ℕ → List (List ℕ × ℤ)) (i0 : ℕ) (origRest : List ℕ) :
    ∀ (k : ℕ) (tl : List ℕ) (hlen : k + tl.length = origRest.length),
      (∀ j : Fin tl.length, tl[j.1] = origRest[k + j.1]'(by have := j.isLt; omega)) →
      (polyToMvR (pfLoop get subPf i0 origRest k tl) : MvPolynomial ℕ R) =
        ∑ j : Fin tl.length,
          (-1 : MvPolynomial ℕ R) ^ (k + j.1) *
            polyToMvR (get i0 (origRest[k + j.1]'(by have := j.isLt; omega))) *
            polyToMvR (subPf (listRemoveAt origRest (k + j.1)))
  | _, [], _, _ => by simp [pfLoop, polyToMvR]
  | k, ik :: tl, hlen, hget => by
    have hik : ik = origRest[k]'(by simp at hlen; omega) := by
      have := hget ⟨0, by simp⟩; simpa using this
    have ih := pfLoop_eq (R := R) get subPf i0 origRest (k + 1) tl
      (by simp at hlen; omega) fun j ↦ by
      have := hget ⟨j.1 + 1, by simp⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 j.1] using this
    have hRHS : (∑ j : Fin (ik :: tl).length,
        (-1 : MvPolynomial ℕ R) ^ (k + j.1) *
          polyToMvR (get i0 (origRest[k + j.1]'(by have := j.isLt; omega))) *
          polyToMvR (subPf (listRemoveAt origRest (k + j.1)))) =
        (-1 : MvPolynomial ℕ R) ^ k * polyToMvR (get i0 ik) *
          polyToMvR (subPf (listRemoveAt origRest k)) +
        polyToMvR (pfLoop get subPf i0 origRest (k + 1) tl) := by
      conv_lhs => dsimp only [List.length]; rw [Fin.sum_univ_succ]
      rw [ih]; congr 1
      · simp [hik]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : k + j.succ.1 = k + 1 + j.1 := by simp [Fin.val_succ]; omega
        have hlhs_congr : ∀ {a b : ℕ} (ha : a < origRest.length) (hb : b < origRest.length),
            a = b → (-1 : MvPolynomial ℕ R) ^ a * polyToMvR (get i0 origRest[a]) *
              polyToMvR (subPf (listRemoveAt origRest a)) =
            (-1 : MvPolynomial ℕ R) ^ b * polyToMvR (get i0 origRest[b]) *
              polyToMvR (subPf (listRemoveAt origRest b)) := by
          intro a b _ _ hab; subst hab; rfl
        exact hlhs_congr _ _ hj
    rw [hRHS, pfLoop]; split_ifs with he hpar
    · have hempty : get i0 ik = [] := List.isEmpty_iff.mp he
      simp [hempty, polyToMvR]
    · rw [polyToMvR_def,
        evalList_addPolyBy listLexCmp (fun a b h ↦ (listLexCmp_eq_iff a b).mp h),
        ← polyToMvR_def, ← polyToMvR_def, polyToMvR_mulPoly]
      have hpar' : k % 2 = 0 := by simpa using hpar
      have hpow : (-1 : MvPolynomial ℕ R) ^ k = 1 := by
        rw [← Nat.div_add_mod k 2, hpar', add_zero, pow_mul]; norm_num
      rw [hpow, one_mul]
    · rw [polyToMvR_def,
        evalList_addPolyBy listLexCmp (fun a b h ↦ (listLexCmp_eq_iff a b).mp h),
        evalList_negPoly, ← polyToMvR_def, ← polyToMvR_def, polyToMvR_mulPoly]
      have hpar' : k % 2 = 1 := by simp at hpar; omega
      have hpow : (-1 : MvPolynomial ℕ R) ^ k = -1 := by
        rw [← Nat.div_add_mod k 2, hpar', pow_add, pow_mul]; norm_num
      rw [hpow]; ring

private lemma pfAux_eq_pfaffian {R : Type*} [CommRing R] (get : ℕ → ℕ → List (List ℕ × ℤ))
    (hdiag : ∀ r, (polyToMvR (get r r) : MvPolynomial ℕ R) = 0)
    (hsymm : ∀ r c, (polyToMvR (get c r) : MvPolynomial ℕ R) = -polyToMvR (get r c)) :
    ∀ (n : ℕ) (l : List ℕ) (hl : l.length = 2 * n),
      let M : Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial ℕ R) :=
        Matrix.of fun i j ↦ polyToMvR (get l[i.1] l[j.1])
      have hM : M.IsAlternating := Matrix.isAlternating_iff.mpr
        ⟨Matrix.ext fun _ _ ↦ hsymm _ _, fun _ ↦ hdiag _⟩
      polyToMvR (pfAux get n l) = hM.pfaffian
  | 0, l, hl => by
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [pfAux, polyToMvR, Matrix.IsAlternating.pfaffian_zero]
  | n + 1, [], hl => by simp at hl
  | n + 1, i0 :: rest, hl => by
    intro M hM
    rcases rest with _ | ⟨i1, rest'⟩
    · simp at hl; omega
    · let rest := i1 :: rest'
      have hrest : rest.length = 2 * n + 1 := by simp at hl; exact by simp [rest]; omega
      change (polyToMvR (pfLoop get (pfAux get n) i0 rest 0 rest) : MvPolynomial ℕ R) =
        hM.pfaffian
      rw [pfLoop_eq get (pfAux get n) i0 rest 0 rest (by omega) (fun j ↦ by simp)]
      rw [hM.pfaffian_succ]
      have hk_lt (k : Fin (2 * n + 1)) : k.1 < rest.length := by omega
      have hsum_cast : (∑ j : Fin rest.length,
          (-1 : MvPolynomial ℕ R) ^ (0 + j.1) * polyToMvR (get i0 rest[0 + j.1]) *
            polyToMvR (pfAux get n (listRemoveAt rest (0 + j.1)))) =
          ∑ k : Fin (2 * n + 1),
            (-1 : MvPolynomial ℕ R) ^ k.1 *
              polyToMvR (get i0 (rest.get ⟨k.1, hk_lt k⟩)) *
              polyToMvR (pfAux get n (listRemoveAt rest k.1)) := by
        refine Fintype.sum_equiv (finCongr hrest) _ _ fun j ↦ ?_; simp
      rw [hsum_cast]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hl_len : (listRemoveAt rest k.1).length = 2 * n := by
        have := listRemoveAt_length rest k.1 (hk_lt k); omega
      have hsub := pfAux_eq_pfaffian (R := R) get hdiag hsymm n (listRemoveAt rest k.1) hl_len
      dsimp only at hsub; rw [hsub]
      have hm0 : M 0 (Fin.cast (by omega) k.succ) =
          polyToMvR (get i0 (rest.get ⟨k.1, hk_lt k⟩)) := by simp [M, rest]
      rw [hm0]; congr 1
      refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
      simp only [Matrix.submatrix_apply, Matrix.of_apply, M, Fin.val_cast, Fin.val_succ]
      have get_idx (x : Fin (2 * n)) (hx : x.1 < (listRemoveAt rest k.1).length) :
          (listRemoveAt rest k.1)[x.1]'hx =
            (i0 :: i1 :: rest')[((k.succAbove (Fin.cast rfl x)).1 + 1)]'(by
              have := (k.succAbove (Fin.cast rfl x)).isLt; simp [rest] at hrest ⊢; omega) := by
        rw [List.getElem_cons_succ, listRemoveAt_get rest k.1 x.1 (hk_lt k) hx]
        have helem : ∀ {u v : ℕ} (hu : u < rest.length) (hv : v < rest.length),
            u = v → rest[u] = rest[v] := fun _ _ h ↦ by subst h; rfl
        exact helem _ _ (val_succAbove_eq k (Fin.cast rfl x)).symm
      rw [get_idx a (by omega), get_idx b (by omega)]

private lemma pfSkewEntry_diag {R : Type*} [CommRing R] (p r : ℕ) :
    (polyToMvR (pfSkewEntry p r r) : MvPolynomial ℕ R) = 0 := by
  dsimp only [pfSkewEntry]; by_cases hr : r < p <;> simp [hr, polyToMvR]

private lemma pfSkewEntry_symm {R : Type*} [CommRing R] (p r c : ℕ) :
    (polyToMvR (pfSkewEntry p c r) : MvPolynomial ℕ R) = -polyToMvR (pfSkewEntry p r c) := by
  dsimp only [pfSkewEntry, polyToMvR]
  by_cases hr : r < p <;> by_cases hc : c < p
  · rcases lt_trichotomy r c with h | rfl | h
    · simp [hr, hc, h, not_lt_of_gt h]
    · simp [hr]
    · simp [hr, hc, h, not_lt_of_gt h]
  · by_cases hrc : r = c - p
    · subst hrc; simp [hr, hc]
    · have hcpr : (c - p == r) = false := beq_false_of_ne (Ne.symm hrc)
      have hrcp : (r == c - p) = false := beq_false_of_ne hrc
      simp [hr, hc, hrcp]
  · by_cases hrc : r - p = c
    · subst hrc; simp [hr, hc]
    · have hrcp : (r - p == c) = false := beq_false_of_ne hrc
      have hcpr : (c == r - p) = false := beq_false_of_ne (Ne.symm hrc)
      simp [hr, hc, hcpr]
  · rcases lt_trichotomy (r - p) (c - p) with h | h | h
    · simp [hr, hc, h, not_lt_of_gt h]
    · simp [hr, hc, h]
    · simp [hr, hc, h, not_lt_of_gt h]

/-- Reduced `2p × 2p` alternating matrix `K` over `MvPolynomial ℕ R`. -/
def reducedSkewMat (p : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (2 * p)) (Fin (2 * p)) (MvPolynomial ℕ R) :=
  Matrix.of fun r c ↦ polyToMvR (pfSkewEntry p r.1 c.1)

/-- Definitional unfolding of `reducedSkewMat`. -/
theorem reducedSkewMat_def (p : ℕ) (R : Type*) [CommRing R] :
    reducedSkewMat p R = Matrix.of fun r c ↦ polyToMvR (pfSkewEntry p r.1 c.1) := by rfl

/-- `reducedSkewMat p R` is alternating over every commutative ring `R`. -/
theorem isAlternating_reducedSkewMat (p : ℕ) (R : Type*) [CommRing R] :
    (reducedSkewMat p R).IsAlternating :=
  Matrix.isAlternating_iff.mpr
    ⟨Matrix.ext fun _ _ ↦ pfSkewEntry_symm p _ _, fun _ ↦ pfSkewEntry_diag p _⟩

/-- Entrywise polynomial formula for `reducedSkewMat p R`. -/
theorem reducedSkewMat_apply (p : ℕ) (R : Type*) [CommRing R] (r c : Fin (2 * p)) :
    reducedSkewMat p R r c =
      let pairs := pairsNat p; let toffs := toffNat p
      let np := pairs.length; let nt := toffs.length
      if r.1 < p then
        if c.1 < p then
          if r.1 < c.1 then MvPolynomial.X (2 * pairs.idxOf (r.1, c.1))
          else if c.1 < r.1 then -MvPolynomial.X (2 * pairs.idxOf (c.1, r.1))
          else 0
        else
          let j := c.1 - p
          if r.1 = j then -MvPolynomial.X (2 * np + nt + r.1)
          else -MvPolynomial.X (2 * np + toffs.idxOf (r.1, j))
      else
        let i := r.1 - p
        if c.1 < p then
          if c.1 = i then MvPolynomial.X (2 * np + nt + c.1)
          else MvPolynomial.X (2 * np + toffs.idxOf (c.1, i))
        else
          let j := c.1 - p
          if i < j then MvPolynomial.X (2 * pairs.idxOf (i, j) + 1)
          else if j < i then -MvPolynomial.X (2 * pairs.idxOf (j, i) + 1)
          else 0 := by
  dsimp only [reducedSkewMat, Matrix.of_apply, pfSkewEntry, polyToMvR]
  by_cases hr : r.1 < p <;> by_cases hc : c.1 < p
  · by_cases h1 : r.1 < c.1 <;> by_cases h2 : c.1 < r.1 <;> simp [hr, hc, h1, h2]
  · by_cases h : r.1 = c.1 - p
    · have hbeq : (r.1 == c.1 - p) = true := beq_iff_eq.mpr h
      simp only [hr, hc, ↓reduceIte, hbeq, evalList_cons, evalList_nil, monToMvR_cons,
        monToMvR_nil, mul_one, add_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      split_ifs; rw [h]
    · simp [hr, hc, h]
  · by_cases h : c.1 = r.1 - p
    · have hbeq : (c.1 == r.1 - p) = true := beq_iff_eq.mpr h
      simp only [hr, hc, ↓reduceIte, hbeq, evalList_cons, evalList_nil, monToMvR_cons,
        monToMvR_nil, mul_one, add_zero, Int.cast_one, one_mul]
      split_ifs; rw [h]
    · simp [hr, hc, h]
  · by_cases h1 : r.1 - p < c.1 - p <;> by_cases h2 : c.1 - p < r.1 - p <;>
      simp [hr, hc, h1, h2]

/-- Soundness of `pfSkewPoly p` as the Pfaffian of `reducedSkewMat p R`. -/
theorem polyToMvR_pfSkewPoly (p : ℕ) (R : Type*) [CommRing R] :
    (polyToMvR (pfSkewPoly p) : MvPolynomial ℕ R) =
      (isAlternating_reducedSkewMat p R).pfaffian := by
  have h := pfAux_eq_pfaffian (R := R) (pfSkewEntry p)
    (pfSkewEntry_diag p) (pfSkewEntry_symm p) p (List.range (2 * p)) List.length_range
  dsimp only at h; rw [pfSkewPoly, h]
  refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ ?_
  simp [reducedSkewMat]

private lemma pfSkewEntry_inv (p r c : ℕ) :
    ∀ t ∈ pfSkewEntry p r c, t.1.Pairwise (· ≤ ·) ∧ t.1.length = 1 := by
  intro t ht; dsimp only [pfSkewEntry] at ht
  split_ifs at ht <;> simp only [List.mem_singleton, List.not_mem_nil] at ht
  all_goals (rcases ht with rfl; exact ⟨by simp, rfl⟩)

private lemma pfAux_sorted (p : ℕ) :
    ∀ (n : ℕ) (l : List ℕ), ∀ t ∈ pfAux (pfSkewEntry p) n l, t.1.Pairwise (· ≤ ·)
  | 0, l, t, ht => by
    cases l with
    | nil => simp only [pfAux, List.mem_singleton] at ht; rw [ht]; exact List.Pairwise.nil
    | cons _ _ => simp only [pfAux, List.not_mem_nil] at ht
  | n + 1, [], t, ht => by
    simp only [pfAux, List.mem_singleton] at ht; rw [ht]; exact List.Pairwise.nil
  | n + 1, [_], t, ht => by simp [pfAux] at ht
  | n + 1, i0 :: x :: xs, t, ht => by
    dsimp only [pfAux] at ht
    have hloop : ∀ (k : ℕ) (tl : List ℕ),
        ∀ u ∈ pfLoop (pfSkewEntry p) (pfAux (pfSkewEntry p) n) i0 (x :: xs) k tl,
          u.1.Pairwise (· ≤ ·) := by
      intro k tl; induction tl generalizing k with
      | nil => simp [pfLoop]
      | cons ik tl' ih' =>
        dsimp only [pfLoop]; split_ifs
        · exact ih' (k + 1)
        · exact addPolyBy_forall listLexCmp _
            (mulPoly_inv _ (fun _ _ _ hb ↦ mergeMon_sorted hb)
              (fun u hu ↦ (pfSkewEntry_inv p _ _ u hu).1)
              (fun u hu ↦ pfAux_sorted p n _ u hu)) (ih' (k + 1))
        · refine addPolyBy_forall listLexCmp _ (fun u hu ↦ ?_) (ih' (k + 1))
          simp only [negPoly, List.mem_map] at hu
          rcases hu with ⟨⟨m, c⟩, hm, rfl⟩
          exact mulPoly_inv _ (fun _ _ _ hb ↦ mergeMon_sorted hb)
            (fun u hu ↦ (pfSkewEntry_inv p _ _ u hu).1)
            (fun u hu ↦ pfAux_sorted p n _ u hu) (m, c) hm
    exact hloop 0 (x :: xs) t ht

/-- Monomials in `pfSkewPoly p` are nondecreasing. -/
theorem pfSkewPoly_sorted (p : ℕ) : ∀ t ∈ pfSkewPoly p, t.1.Pairwise (· ≤ ·) :=
  pfAux_sorted p p (List.range (2 * p))

private lemma pfAux_len (p : ℕ) :
    ∀ (n : ℕ) (l : List ℕ), l.length = 2 * n →
      ∀ t ∈ pfAux (pfSkewEntry p) n l, t.1.length = n
  | 0, l, hl, t, ht => by
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp only [pfAux, List.mem_singleton] at ht; rw [ht]; rfl
  | n + 1, [], hl, _, _ => by simp at hl
  | n + 1, [_], hl, _, _ => by simp at hl; omega
  | n + 1, i0 :: x :: xs, hl, t, ht => by
    dsimp only [pfAux] at ht
    have hloop : ∀ (k : ℕ) (tl : List ℕ), k + tl.length = (x :: xs).length →
        ∀ u ∈ pfLoop (pfSkewEntry p) (pfAux (pfSkewEntry p) n) i0 (x :: xs) k tl,
          u.1.length = n + 1 := by
      intro k tl hlen; induction tl generalizing k with
      | nil => simp [pfLoop]
      | cons ik tl' ih' =>
        dsimp only [pfLoop]; split_ifs
        · exact ih' (k + 1) (by simp only [List.length_cons] at hlen ⊢; omega)
        · refine addPolyBy_forall listLexCmp (fun m ↦ m.length = n + 1) ?_
            (ih' (k + 1) (by simp only [List.length_cons] at hlen ⊢; omega))
          intro u hu
          have hlen_u := mulPoly_len (p₁ := 1) (p₂ := n)
            (fun z hz ↦ (pfSkewEntry_inv p _ _ z hz).2)
            (fun z hz ↦ pfAux_len p n _ (by
              have hk : k < (x :: xs).length := by simp only [List.length_cons] at hlen ⊢; omega
              have hrem := listRemoveAt_length (x :: xs) k hk
              simp only [List.length_cons] at hlen hl hrem
              omega) z hz) u hu
          omega
        · refine addPolyBy_forall listLexCmp (fun m ↦ m.length = n + 1)
            (fun u hu ↦ ?_) (ih' (k + 1) (by simp only [List.length_cons] at hlen ⊢; omega))
          simp only [negPoly, List.mem_map] at hu
          rcases hu with ⟨⟨m, c⟩, hm, rfl⟩
          have hlen_mc := mulPoly_len (p₁ := 1) (p₂ := n)
            (fun z hz ↦ (pfSkewEntry_inv p _ _ z hz).2)
            (fun z hz ↦ pfAux_len p n _ (by
              have hk : k < (x :: xs).length := by simp only [List.length_cons] at hlen ⊢; omega
              have hrem := listRemoveAt_length (x :: xs) k hk
              simp only [List.length_cons] at hlen hl hrem
              omega) z hz) (m, c) hm
          dsimp only at hlen_mc ⊢; omega
    exact hloop 0 (x :: xs) (by simp) t ht

/-- Every monomial in `pfSkewPoly p` has length `p`. -/
theorem pfSkewPoly_len (p : ℕ) : ∀ t ∈ pfSkewPoly p, t.1.length = p :=
  pfAux_len p p (List.range (2 * p)) List.length_range

/-- Reduced quadratic differential operator in `2*np + nt + p` variables corresponding to
`fourFermiDiffOp p c`. -/
def reducedDiffOp (p : ℕ) {R : Type*} [CommRing R] (c : R) :
    MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  let pairs := pairsNat p
  let toffs := toffNat p
  let twoNp := 2 * pairs.length
  let offLim := twoNp + toffs.length
  (-2 * c) • (∑ r ∈ Finset.range pairs.length,
    (MvPolynomial.pderiv (2 * r)).toLinearMap ∘ₗ
      (MvPolynomial.pderiv (2 * r + 1)).toLinearMap) +
  c • (∑ l ∈ Finset.range toffs.length,
    (MvPolynomial.pderiv (twoNp + l)).toLinearMap ∘ₗ
      (MvPolynomial.pderiv (twoNp + l)).toLinearMap) +
  (-2 * c) • (pairs.map fun ij ↦
    (MvPolynomial.pderiv (offLim + ij.1)).toLinearMap ∘ₗ
      (MvPolynomial.pderiv (offLim + ij.2)).toLinearMap).sum

/-- Definitional unfolding of `reducedDiffOp`. -/
theorem reducedDiffOp_def (p : ℕ) {R : Type*} [CommRing R] (c : R) :
    reducedDiffOp p c =
      let pairs := pairsNat p
      let toffs := toffNat p
      let twoNp := 2 * pairs.length
      let offLim := twoNp + toffs.length
      (-2 * c) • (∑ r ∈ Finset.range pairs.length,
        (MvPolynomial.pderiv (2 * r)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (2 * r + 1)).toLinearMap) +
      c • (∑ l ∈ Finset.range toffs.length,
        (MvPolynomial.pderiv (twoNp + l)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (twoNp + l)).toLinearMap) +
      (-2 * c) • (pairs.map fun ij ↦
        (MvPolynomial.pderiv (offLim + ij.1)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (offLim + ij.2)).toLinearMap).sum := by rfl

/-- Free-point evaluation in reduced coordinates: `0` below `offLim`, `1` at `offLim + i`. -/
def reducedEvalFree (p : ℕ) {R : Type*} [CommRing R] : ℕ → R :=
  let offLim := 2 * (pairsNat p).length + (toffNat p).length
  fun k ↦ if k < offLim then 0 else 1

/-- Definitional unfolding of `reducedEvalFree`. -/
theorem reducedEvalFree_def (p : ℕ) {R : Type*} [CommRing R] :
    reducedEvalFree (R := R) p =
      fun k ↦ if k < 2 * (pairsNat p).length + (toffNat p).length then 0 else 1 := by rfl

/-- Every entry of `reducedSkewMat p R` has total degree at most `1`. -/
theorem reducedSkewMat_totalDegree_le (p : ℕ) (R : Type*) [CommRing R] (r c : Fin (2 * p)) :
    (reducedSkewMat p R r c).totalDegree ≤ 1 := by
  have hneg (P : MvPolynomial ℕ R) : (-P).totalDegree ≤ P.totalDegree := by
    rw [← neg_one_mul, show (-1 : MvPolynomial ℕ R) = MvPolynomial.C (-1) by simp]
    have hc : (MvPolynomial.C (-1 : R) : MvPolynomial ℕ R).totalDegree = 0 :=
      MvPolynomial.totalDegree_C (-1)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hX (k : ℕ) : (MvPolynomial.X k : MvPolynomial ℕ R).totalDegree ≤ 1 := by
    rcases subsingleton_or_nontrivial R with _ | _
    · rw [Subsingleton.elim (MvPolynomial.X k : MvPolynomial ℕ R) 0]; simp
    · simp
  dsimp only [reducedSkewMat, Matrix.of_apply, pfSkewEntry, polyToMvR]
  split_ifs <;>
    simp only [evalList_cons, evalList_nil, monToMvR_cons, monToMvR_nil, mul_one, add_zero,
      Int.cast_neg, Int.cast_one, neg_mul, one_mul, MvPolynomial.totalDegree_zero, Nat.zero_le] <;>
    first | exact hX _ | exact (hneg _).trans (hX _)

/-- Total degree of a sum is at most the maximum total degree of its summands. -/
theorem totalDegree_sum_le {σ R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) {d : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Total degree of a power `P ^ m` is at most `m * P.totalDegree`. -/
theorem totalDegree_pow_le {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) :
    ∀ m : ℕ, (P ^ m).totalDegree ≤ m * P.totalDegree
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by have := totalDegree_pow_le P m; rw [Nat.succ_mul]; omega)

/-- Total degree of the Pfaffian of an alternating matrix with linear entries is at most `n`. -/
theorem pfaffian_totalDegree_le {σ R : Type*} [CommRing R] :
    ∀ (n : ℕ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial σ R))
      (hM : M.IsAlternating), (∀ i j, (M i j).totalDegree ≤ 1) → hM.pfaffian.totalDegree ≤ n
  | 0, _, hM, _ => by simp
  | n + 1, M, hM, hdeg => by
    rw [hM.pfaffian_succ]
    refine totalDegree_sum_le Finset.univ _ fun k _ ↦ ?_
    have hpow : ((-1 : MvPolynomial σ R) ^ (k : ℕ)).totalDegree = 0 := by
      rw [show (-1 : MvPolynomial σ R) ^ (k : ℕ) = MvPolynomial.C ((-1 : R) ^ (k : ℕ)) by simp]
      exact MvPolynomial.totalDegree_C _
    have h1 := MvPolynomial.totalDegree_mul ((-1 : MvPolynomial σ R) ^ (k : ℕ))
      (M 0 (Fin.cast (by omega) k.succ))
    have h2 := hdeg 0 (Fin.cast (by omega) k.succ)
    have h3 := pfaffian_totalDegree_le n _
      (hM.submatrix (fun j : Fin (2 * n) ↦ Fin.cast (by omega) (k.succAbove j).succ))
      fun i j ↦ hdeg _ _
    have h4 := MvPolynomial.totalDegree_mul
      ((-1 : MvPolynomial σ R) ^ (k : ℕ) * M 0 (Fin.cast (by omega) k.succ))
      (hM.submatrix (fun j : Fin (2 * n) ↦ Fin.cast (by omega) (k.succAbove j).succ)).pfaffian
    omega

end

end PfaffianAndReduced

end Papers.arxiv_2510_20398
