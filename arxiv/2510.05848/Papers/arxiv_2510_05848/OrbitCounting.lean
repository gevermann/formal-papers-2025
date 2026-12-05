module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Civino and Valerio Fedele,
   "Classification of small binary bibraces via bilinear maps", arXiv:2510.05848 (v1),
   https://arxiv.org/abs/2510.05848v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05848.BitmaskLinearAlgebra
public import Papers.arxiv_2510_05848.PrimitiveAlgebras
public import Papers.arxiv_2510_05848.SelfCongruenceClassification

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases

/-!
# Orbit Counting, Affine-Subspace Congruence Bounds, and `tab:class` Bridge

This module provides a verified affine-subspace congruence upper-bound solver (`countSCBound`,
`notCongrCheck`) and the orbit-partition / `tab:class` bridge theorems
(`complete_orbit_partition_of_sum_eq`, `natCard_primitiveAlgIso_eq_nondegOrbitCount`,
`natCard_algIso_eq_sum_nondegOrbitCount`) supporting complete classification of small binary
alternating algebras (`arXiv:2510.05848` v1).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_05848

open Matrix

/-! ### 2. Verified Affine-Subspace Congruence Upper-Bound Engine -/

section AffineCongruenceEngine

private lemma xor_xor_cancel (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private lemma vecBits_lt_256 {m : ℕ} (hm : m ≤ 6) (v : Fin m → ZMod 2) : vecBits v < 256 :=
  lt_trans (vecBits_lt v) (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hm) (by decide))

private lemma sum_toFinset_le_list_sum {α : Type*} [DecidableEq α] (l : List α) (f : α → ℕ) :
    ∑ y ∈ l.toFinset, f y ≤ (l.map f).sum := by
  induction l with | nil => simp | cons x xs ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hx : x ∈ xs.toFinset <;> simp [hx] <;> omega

/-- Linear span membership for a `List ℕ` of bitmask generators over GF(2). -/
@[expose] def xorSpan : List ℕ → ℕ → Prop
  | [], x => x = 0 | b :: bs, x => xorSpan bs x ∨ xorSpan bs (x ^^^ b)

private lemma xorSpan_perm {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) (x : ℕ) :
    xorSpan l₁ x ↔ xorSpan l₂ x := by
  induction hp generalizing x with
  | nil => rfl | cons _ _ ih => simp only [xorSpan, ih]
  | swap a b _ => simp only [xorSpan, Nat.xor_assoc]; rw [Nat.xor_comm b a]; tauto
  | trans _ _ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)

private lemma dotBits_eq_false_of_xorSpan {eqn : ℕ} (heqn : eqn < 256)
    {bs : List ℕ} (hbs : ∀ a ∈ bs, dotBits eqn a = false) {x : ℕ} (hx : xorSpan bs x) :
    dotBits eqn x = false := by
  induction bs generalizing x with
  | nil => rw [xorSpan] at hx; subst hx; rw [dotBits_comm]; exact dotBits_zero_left eqn
  | cons a as ih =>
    have has : ∀ z ∈ as, dotBits eqn z = false := fun z hz ↦ hbs z (List.mem_cons_of_mem a hz)
    rcases hx with h | h; · exact ih has h
    have hxa := ih has h; rwa [dotBits_comm, dotBits_xor_left heqn, dotBits_comm x eqn,
      dotBits_comm a eqn, hbs a List.mem_cons_self, Bool.xor_false] at hxa

/-- Enumerate all bitmasks in `p + span(bs)`. -/
@[expose] def enumAffList (p : ℕ) : List ℕ → List ℕ
  | [] => [p] | b :: bs => let prev := enumAffList p bs; prev ++ prev.map (· ^^^ b)

/-- Enumerate all bitmasks in an affine subspace `Option (ℕ × List ℕ)`. -/
@[expose] def enumAff : Option (ℕ × List ℕ) → List ℕ
  | none => [] | some (p, bs) => enumAffList p bs

theorem mem_enumAff_iff (S : Option (ℕ × List ℕ)) (y : ℕ) :
    y ∈ enumAff S ↔ ∃ p ∈ S, xorSpan p.2 (p.1 ^^^ y) := by
  cases S with | none => simp [enumAff] | some pb =>
    rcases pb with ⟨p, bs⟩; simp only [enumAff, Option.mem_def, Option.some.injEq, exists_eq_left']
    induction bs generalizing y with
    | nil => simp only [enumAffList, List.mem_singleton, xorSpan]; exact ⟨(· ▸ Nat.xor_self y),
        fun h ↦ by simpa [xor_xor_cancel, Nat.zero_xor] using (congrArg (· ^^^ y) h).symm⟩
    | cons b bs ih =>
      simp only [enumAffList, List.mem_append, List.mem_map, xorSpan]
      exact ⟨fun h ↦ h.elim (fun hy ↦ Or.inl ((ih y).mp hy)) fun ⟨z, hz, hzy⟩ ↦
          Or.inr (hzy ▸ by rw [← Nat.xor_assoc, xor_xor_cancel]; exact (ih z).mp hz),
        fun h ↦ h.elim (fun hy ↦ Or.inl ((ih y).mpr hy)) fun hy ↦
          Or.inr ⟨y ^^^ b, (ih _).mpr (by rwa [← Nat.xor_assoc]), xor_xor_cancel y b⟩⟩

/-- Intersect affine subspace `(p, bs)` with `{y | dotBits eqn y = rhs}`. -/
@[expose] def affIntersectAux (eqn p : ℕ) (target : Bool) :
    List ℕ → Option ℕ → List ℕ → Option (ℕ × List ℕ)
  | [], none, acc => if target then none else some (p, acc)
  | [], some b₀, acc => some (if target then p ^^^ b₀ else p, acc)
  | b :: rest, piv, acc => if dotBits eqn b then match piv with
      | none => affIntersectAux eqn p target rest (some b) acc
      | some b₀ => affIntersectAux eqn p target rest (some b₀) ((b ^^^ b₀) :: acc)
    else affIntersectAux eqn p target rest piv (b :: acc)

/-- Intersect an affine subspace `Option (ℕ × List ℕ)` with `{y | dotBits eqn y = rhs}`. -/
@[expose] def affIntersect (eqn : ℕ) (rhs : Bool) :
    Option (ℕ × List ℕ) → Option (ℕ × List ℕ)
  | none => none
  | some (p, bs) => if eqn == 0 then (if rhs then none else some (p, bs))
    else affIntersectAux eqn p (xor rhs (dotBits eqn p)) bs none []

private lemma mem_affIntersectAux_of_mem {eqn p y : ℕ} (heqn : eqn < 256) (target : Bool)
    (bs : List ℕ) (piv : Option ℕ) (acc : List ℕ) (hacc : ∀ a ∈ acc, dotBits eqn a = false)
    (hpiv : ∀ b₀ ∈ piv, dotBits eqn b₀ = true)
    (hspan : xorSpan (bs ++ piv.toList ++ acc) (p ^^^ y)) (hdot : dotBits eqn (p ^^^ y) = target) :
    ∃ r ∈ affIntersectAux eqn p target bs piv acc, xorSpan r.2 (r.1 ^^^ y) := by
  induction bs generalizing piv acc with
  | nil => cases piv with
    | none =>
      simp only [List.nil_append, Option.toList_none, affIntersectAux] at hspan ⊢
      have hf := dotBits_eq_false_of_xorSpan heqn hacc hspan; rw [hdot] at hf; subst hf
      exact ⟨(p, acc), rfl, hspan⟩
    | some b₀ =>
      simp only [List.nil_append, Option.toList_some, List.singleton_append,
        affIntersectAux] at hspan ⊢
      rcases hspan with h0 | h1
      · have hf := dotBits_eq_false_of_xorSpan heqn hacc h0; rw [hdot] at hf; subst hf
        exact ⟨(p, acc), rfl, h0⟩
      · have hf := dotBits_eq_false_of_xorSpan heqn hacc h1
        rw [dotBits_comm, dotBits_xor_left heqn, dotBits_comm _ eqn, dotBits_comm b₀ eqn,
          hpiv b₀ rfl, hdot] at hf
        obtain rfl : target = true := by cases target <;> simp at hf ⊢
        exact ⟨(p ^^^ b₀, acc), rfl, (by rw [Nat.xor_assoc, Nat.xor_comm b₀ y,
          ← Nat.xor_assoc] : (p ^^^ b₀) ^^^ y = (p ^^^ y) ^^^ b₀) ▸ h1⟩
  | cons b rest ih =>
    simp only [affIntersectAux]; cases hb : dotBits eqn b
    · refine ih piv (b :: acc) (fun a ha ↦ (List.mem_cons.mp ha).elim (· ▸ hb) (hacc a)) hpiv
        ((xorSpan_perm (by simpa [List.append_assoc] using (List.perm_middle
          (l₁ := rest ++ piv.toList) (l₂ := acc) (a := b)).symm) _).mp hspan)
    · cases piv with
      | none => exact ih (some b) acc hacc (fun _ h ↦ by cases h; exact hb) ((xorSpan_perm (by
          simpa using (List.perm_middle (l₁ := rest) (l₂ := acc) (a := b)).symm) _).mp hspan)
      | some b₀ =>
        have hc := List.perm_middle (l₁ := rest ++ [b₀]) (l₂ := acc) (a := b ^^^ b₀)
        have hp2 : ((b ^^^ b₀) :: b₀ :: (rest ++ acc)).Perm
            (rest ++ [b₀] ++ ((b ^^^ b₀) :: acc)) := by
          simp only [List.append_assoc, List.singleton_append] at hc ⊢
          exact (List.Perm.cons _ (List.perm_middle (l₁ := rest) (l₂ := acc)
            (a := b₀)).symm).trans hc.symm
        have hx : xorSpan ((b ^^^ b₀) :: b₀ :: (rest ++ acc)) (p ^^^ y) := by
          have := (xorSpan_perm (by simp [List.cons_append, List.append_assoc] :
            ((b :: rest) ++ [b₀] ++ acc).Perm (b :: b₀ :: (rest ++ acc))) _).mp hspan
          simp only [xorSpan, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this ⊢; tauto
        refine ih (some b₀) ((b ^^^ b₀) :: acc) (fun a ha ↦ (List.mem_cons.mp ha).elim
          (fun h ↦ h ▸ by rw [dotBits_comm, dotBits_xor_left heqn, dotBits_comm b eqn,
            dotBits_comm b₀ eqn, hb, hpiv b₀ rfl]; rfl) (hacc a)) hpiv ((xorSpan_perm hp2 _).mp hx)

theorem mem_affIntersect_of_mem {eqn : ℕ} (heqn : eqn < 256) {rhs : Bool}
    {S : Option (ℕ × List ℕ)} {y : ℕ} (hyS : ∃ r ∈ S, xorSpan r.2 (r.1 ^^^ y))
    (hdot : dotBits eqn y = rhs) : ∃ r ∈ affIntersect eqn rhs S, xorSpan r.2 (r.1 ^^^ y) := by
  rcases S with _ | ⟨p, bs⟩; · simp at hyS
  obtain ⟨r, hr, hspan⟩ := hyS; cases hr; simp only [affIntersect]; by_cases he0 : eqn = 0
  · subst he0; rw [dotBits_zero_left y] at hdot; subst hdot
    exact ⟨(p, bs), rfl, hspan⟩
  · simp only [beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte]
    exact mem_affIntersectAux_of_mem heqn (xor rhs (dotBits eqn p)) bs none []
      (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h) (by simpa using hspan)
      (by rw [dotBits_comm, dotBits_xor_left heqn, dotBits_comm p eqn, dotBits_comm y eqn, hdot,
        Bool.xor_comm])

private lemma xorSpan_initBasis {m v : ℕ} (hv : v < 2 ^ m) :
    xorSpan ((List.range m).map (1 <<< ·)) v := by
  induction m generalizing v with
  | zero => obtain rfl : v = 0 := (by simpa using hv); simp [xorSpan]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine (xorSpan_perm (List.perm_append_singleton _ _).symm v).mp ?_; rw [xorSpan]
    by_cases hlt : v < 2 ^ m; · exact Or.inl (ih hlt)
    refine Or.inr (ih ?_); rw [show 1 <<< m = 2 ^ m by simp [Nat.shiftLeft_eq],
      show v ^^^ 2 ^ m = v % 2 ^ m from Nat.eq_of_testBit_eq fun k ↦ by
        rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_mod_two_pow]
        rcases lt_trichotomy k m with hkm | rfl | hmk
        · simp [hkm, show m ≠ k by omega]
        · simp [(by rw [Nat.testBit_eq_decide_div_mod_eq, show v / 2 ^ k = 1 from
            Nat.div_eq_of_lt_le (by omega) (by rw [pow_succ'] at hv; omega)]; decide :
              v.testBit k = true)]
        · simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide)
            (Nat.succ_le_of_lt hmk))), show m ≠ k by omega, show ¬ k < m by omega]]
    exact Nat.mod_lt _ (by positivity)

/-- Choose entry of smallest subspace dimension from `rem`. -/
@[expose] def pickMinRemAux (best : ℕ × List ℕ × ℕ × List ℕ)
    (acc xs : List (ℕ × List ℕ × ℕ × List ℕ)) :
    (ℕ × List ℕ × ℕ × List ℕ) × List (ℕ × List ℕ × ℕ × List ℕ) := match xs with
  | [] => (best, acc)
  | x :: xs => if x.2.2.2.length < best.2.2.2.length ||
        (x.2.2.2.length == best.2.2.2.length && x.1 < best.1) then
      pickMinRemAux x (best :: acc) xs else pickMinRemAux best (x :: acc) xs

/-- Choose entry of smallest subspace dimension from a non-empty `rem`. -/
@[expose] def pickMinRem : List (ℕ × List ℕ × ℕ × List ℕ) →
    Option ((ℕ × List ℕ × ℕ × List ℕ) × List (ℕ × List ℕ × ℕ × List ℕ))
  | [] => none | x :: xs => some (pickMinRemAux x [] xs)

/-- `pickMinRem` returns `none` on the empty list. -/
theorem pickMinRem_nil : pickMinRem [] = none := rfl

/-- `pickMinRem rem` is non-`none` iff `rem` is nonempty. -/
theorem pickMinRem_ne_none_iff {rem : List (ℕ × List ℕ × ℕ × List ℕ)} :
    pickMinRem rem ≠ none ↔ rem ≠ [] := by
  cases rem <;> simp [pickMinRem]

private lemma perm_pickMinRemAux (best : ℕ × List ℕ × ℕ × List ℕ)
    (acc xs : List (ℕ × List ℕ × ℕ × List ℕ)) : (best :: (acc ++ xs)).Perm
      ((pickMinRemAux best acc xs).1 :: (pickMinRemAux best acc xs).2) := by
  induction xs generalizing best acc with | nil => simp [pickMinRemAux] | cons x xs ih =>
    simp only [pickMinRemAux]; split_ifs
    · exact (List.perm_middle (l₁ := best :: acc) (l₂ := xs) (a := x)).trans (ih x (best :: acc))
    · exact (List.Perm.cons best (List.perm_middle (l₁ := acc) (l₂ := xs) (a := x))).trans
        (ih best (x :: acc))

/-- Intersect `S'` with each `(v_r, brow_r.testBit j)` in lockstep without `List.get!`. -/
@[expose] def intersectVecs (j : ℕ) :
    List ℕ → List ℕ → Option (ℕ × List ℕ) → Option (ℕ × List ℕ)
  | [], _, acc | _, [], acc => acc
  | v :: vs, brow :: brows, acc => intersectVecs j vs brows (affIntersect v (brow.testBit j) acc)

/-- Update all remaining row subspaces after fixing row `j` to `y` with products `vecs`. -/
@[expose] def updateRem (j : ℕ) (vecs : List ℕ) :
    List (ℕ × List ℕ × ℕ × List ℕ) → Option (List (ℕ × List ℕ × ℕ × List ℕ))
  | [] => some []
  | (j', b'j', p', bs') :: rest => match intersectVecs j vecs b'j' (some (p', bs')) with
    | none => none | some S' => match updateRem j vecs rest with
      | none => none | some rest' => some ((j', b'j', S') :: rest')

/-- Fast `matMulVecBits` skipping zero matrix rows. -/
@[expose] def matMulVecBitsFast : List ℕ → ℕ → ℕ
  | [], _ => 0 | r :: rs, y => let rest := matMulVecBitsFast rs y <<< 1
    if r == 0 then rest else if dotBits r y then 1 ||| rest else rest

/-- Count nonzero elements in an affine subspace `(p, bs)` without list allocation. -/
@[expose] def countNonzeroAff : ℕ → List ℕ → ℕ
  | p, [] => if p == 0 then 0 else 1
  | p, b :: bs => countNonzeroAff p bs + countNonzeroAff (p ^^^ b) bs

/-- Fold `f` over all nonzero elements of an affine subspace `(p, bs)` without list allocation. -/
@[expose] def foldNonzeroAff (f : ℕ → ℕ) : ℕ → List ℕ → ℕ → ℕ
  | p, [], acc => if p == 0 then acc else acc + f p
  | p, b :: bs, acc => foldNonzeroAff f (p ^^^ b) bs (foldNonzeroAff f p bs acc)

/-- `foldNonzeroAff` shifts linearly in its initial accumulator `acc`. -/
theorem foldNonzeroAff_add (f : ℕ → ℕ) (p : ℕ) (bs : List ℕ) (acc : ℕ) :
    foldNonzeroAff f p bs acc = acc + foldNonzeroAff f p bs 0 := by
  induction bs generalizing p acc with
  | nil =>
    simp only [foldNonzeroAff]
    split_ifs <;> omega
  | cons b bs ih =>
    simp only [foldNonzeroAff]
    rw [ih (p ^^^ b) (foldNonzeroAff f p bs acc), ih p acc,
      ih (p ^^^ b) (foldNonzeroAff f p bs 0)]
    omega

/-- Recursive backtracking counter over affine row subspaces (`fuel` initialized to `m`). -/
@[expose] def countGo (Brows : List (List ℕ)) : List (ℕ × List ℕ × ℕ × List ℕ) → ℕ → ℕ
  | [], _ => 1 | _, 0 => 0
  | rem, fuel + 1 => match pickMinRem rem with
    | none => 1 | some ((j, _, p, bs), rest) => match rest with
      | [] => countNonzeroAff p bs
      | _ => foldNonzeroAff (fun y ↦
          let vecs := Brows.map fun rows ↦ matMulVecBitsFast rows y
          match updateRem j vecs rest with
          | none => 0 | some rest' => countGo Brows rest' fuel) p bs 0

/-- Unfold one recursive branching step of `countGo` when `pickMinRem` leaves a nonempty `rest`. -/
theorem countGo_eq_foldNonzeroAff_of_pickMinRem {Brows : List (List ℕ)}
    {rem rest : List (ℕ × List ℕ × ℕ × List ℕ)} {j : ℕ} {b'j : List ℕ} {p : ℕ} {bs : List ℕ}
    {fuel : ℕ} (hpick : pickMinRem rem = some ((j, b'j, p, bs), rest)) (hne : rest ≠ []) :
    countGo Brows rem (fuel + 1) = foldNonzeroAff (fun y ↦
      let vecs := Brows.map fun rows ↦ matMulVecBitsFast rows y
      match updateRem j vecs rest with
      | none => 0 | some rest' => countGo Brows rest' fuel) p bs 0 := by
  cases rem with
  | nil => simp [pickMinRem] at hpick
  | cons _ _ =>
    cases rest with
    | nil => exact absurd rfl hne
    | cons _ _ => simp only [countGo, hpick]

/-- Intersect an affine subspace with `dotBits r y = false` for each nonzero `r` in `rows`. -/
@[expose] def intersectZeroRows : List ℕ → Option (ℕ × List ℕ) → Option (ℕ × List ℕ)
  | [], S => S
  | r :: rs, S =>
    if r == 0 then intersectZeroRows rs S else intersectZeroRows rs (affIntersect r false S)

/-- Apply radical constraints of linear combination `(combB, combB')` to remaining row spaces. -/
@[expose] def applyCombRadical (combB combB' : List ℕ) :
    List (ℕ × List ℕ × ℕ × List ℕ) → Option (List (ℕ × List ℕ × ℕ × List ℕ))
  | [] => some []
  | (j, b'j, p, bs) :: rest =>
    let S' := if combB'.getD j 0 == 0 then intersectZeroRows combB (some (p, bs)) else some (p, bs)
    match S' with | none => none | some S'' => match applyCombRadical combB combB' rest with
      | none => none | some rest' => some ((j, b'j, S'') :: rest')

/-- Fold `applyCombRadical` across nonzero linear-combination masks `cs`. -/
@[expose] def initRemAux (m : ℕ) (Brows B'rows : List (List ℕ)) :
    List ℕ → List (ℕ × List ℕ × ℕ × List ℕ) → Option (List (ℕ × List ℕ × ℕ × List ℕ))
  | [], rem => some rem
  | c :: cs, rem =>
    match applyCombRadical (linCombRowsBits m Brows c) (linCombRowsBits m B'rows c) rem with
    | none => none | some rem' => initRemAux m Brows B'rows cs rem'

/-- Initialize affine row constraints using radical constraints from all nonzero combinations. -/
@[expose] def initRemBits (m : ℕ) (Brows B'rows : List (List ℕ)) :
    Option (List (ℕ × List ℕ × ℕ × List ℕ)) :=
  let rem0 : List (ℕ × List ℕ × ℕ × List ℕ) := (List.range m).map fun j ↦
    (j, B'rows.map fun rows ↦ rows.getD j 0, (0, (List.range m).map (1 <<< ·)))
  initRemAux m Brows B'rows (List.range (2 ^ Brows.length)).tail rem0

/-- Verified upper bound on the number of `A ∈ GL(m, F_2)` conjugating `B` to `B'`. -/
@[expose] def countCongrBits (m : ℕ) (Brows B'rows : List (List ℕ)) : ℕ :=
  match initRemBits m Brows B'rows with | none => 0 | some rem => countGo Brows rem m

/-- Unfold `countCongrBits` when `initRemBits` succeeds. -/
theorem countCongrBits_of_initRemBits_some {m : ℕ} {Brows B'rows : List (List ℕ)}
    {rem : List (ℕ × List ℕ × ℕ × List ℕ)} (h : initRemBits m Brows B'rows = some rem) :
    countCongrBits m Brows B'rows = countGo Brows rem m := by
  simp [countCongrBits, h]

private abbrev AffEntry := ℕ × List ℕ × ℕ × List ℕ

private def EntrySound {m k : ℕ} (B' : Fin k → AltMatrixF2 m)
    (A : GL (Fin m) (ZMod 2)) (e : AffEntry) : Prop :=
  ∃ hj : e.1 < m, e.2.1 = ((List.finRange k).map fun r ↦ vecBits ((B' r).1 ⟨e.1, hj⟩)) ∧
    xorSpan e.2.2.2 (e.2.2.1 ^^^ vecBits (A.val ⟨e.1, hj⟩))

private lemma row_dot_mulVec_eq_congr {m : ℕ} (A : GL (Fin m) (ZMod 2))
    (M : AltMatrixF2 m) (j j' : Fin m) :
    (M.1 *ᵥ (A.val j)) ⬝ᵥ (A.val j') = (altMatrixCongrEquiv A M).1 j' j := by
  rw [coe_altMatrixCongrEquiv_apply, dotProduct_comm]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma updateRem_sound {m k : ℕ} (hm : m ≤ 6) (B B' : Fin k → AltMatrixF2 m)
    (A : GL (Fin m) (ZMod 2)) (hA : ∀ r, altMatrixCongrEquiv A (B r) = B' r)
    {j : ℕ} (hj : j < m) (rest : List AffEntry) (hrest : ∀ e ∈ rest, EntrySound B' A e) :
    ∃ rest', updateRem j
        ((toSeqRows B).map fun rows ↦ matMulVecBits rows (vecBits (A.val ⟨j, hj⟩))) rest =
        some rest' ∧ rest'.map Prod.fst = rest.map Prod.fst ∧ ∀ e ∈ rest', EntrySound B' A e := by
  have his : ∀ {j' : ℕ} (hj' : j' < m) (rs : List (Fin k)) (S : Option (ℕ × List ℕ)),
      (∃ r ∈ S, xorSpan r.2 (r.1 ^^^ vecBits (A.val ⟨j', hj'⟩))) →
      ∃ r ∈ intersectVecs j (rs.map fun r ↦ matMulVecBits (matRowsBits (B r).1)
          (vecBits (A.val ⟨j, hj⟩))) (rs.map fun r ↦ vecBits ((B' r).1 ⟨j', hj'⟩)) S,
        xorSpan r.2 (r.1 ^^^ vecBits (A.val ⟨j', hj'⟩)) := by
    intro j' hj' rs S hS; induction rs generalizing S with
    | nil => exact hS
    | cons rk rks ih =>
      simp only [List.map_cons, intersectVecs]
      exact ih _ (mem_affIntersect_of_mem
        (by rw [matMulVecBits_vecBits hm (B rk).1]; exact vecBits_lt_256 hm _) hS
        (by rw [matMulVecBits_vecBits hm, dotBits_vecBits hm, row_dot_mulVec_eq_congr, hA rk,
          testBit_vecBits, dite_eq_left hj]))
  induction rest with | nil => exact ⟨[], rfl, rfl, fun _ h ↦ by simp at h⟩ | cons e rest ih =>
    rcases e with ⟨j', b'j', p', bs'⟩
    obtain ⟨hj', hb', hspan⟩ := hrest (j', b'j', p', bs') List.mem_cons_self
    have hvec_eq : (toSeqRows B).map (fun rows ↦ matMulVecBits rows (vecBits (A.val ⟨j, hj⟩))) =
        (List.finRange k).map fun r ↦ matMulVecBits (matRowsBits (B r).1)
          (vecBits (A.val ⟨j, hj⟩)) := by
      rw [toSeqRows_eq_map]; simp [List.map_map, Function.comp_def]
    have h1 := his hj' (List.finRange k) (some (p', bs')) ⟨(p', bs'), rfl, hspan⟩
    rw [← hvec_eq, ← hb'] at h1; obtain ⟨⟨p'', bs''⟩, his_eq, hspan''⟩ := h1
    obtain ⟨rest', hup, hmap, hrest'⟩ := ih fun e' he' ↦ hrest e' (List.mem_cons_of_mem _ he')
    exact ⟨(j', b'j', p'', bs'') :: rest', by simp [updateRem, Option.mem_def.mp his_eq, hup],
      by simp [hmap], fun e' he' ↦ (List.mem_cons.mp he').elim (· ▸ ⟨hj', hb', hspan''⟩)
        (hrest' e')⟩

private lemma enumAffList_map_xor (p b : ℕ) (bs : List ℕ) :
    (enumAffList p bs).map (· ^^^ b) = enumAffList (p ^^^ b) bs := by
  induction bs generalizing p with | nil => simp [enumAffList] | cons b' bs ih =>
    simp only [enumAffList, List.map_append, List.map_map, Function.comp_def]
    have hswap : ((enumAffList p bs).map fun x ↦ x ^^^ b' ^^^ b) =
        ((enumAffList p bs).map (· ^^^ b)).map (· ^^^ b') := by
      rw [List.map_map]; exact List.map_congr_left fun x _ ↦ by
        rw [Nat.xor_assoc, Nat.xor_comm b' b, ← Nat.xor_assoc]; rfl
    exact congrArg₂ (· ++ ·) (ih p) (by rw [hswap, ih p])

private lemma card_le_one_of_nil {m : ℕ} (S : Set (GL (Fin m) (ZMod 2)))
    (hdet : ∀ A₁ ∈ S, ∀ A₂ ∈ S, A₁ = A₂) : Nat.card S ≤ 1 := by
  classical
  rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (hdet a ha b hb)⟩

private lemma natCard_le_countGo {m k : ℕ} (hm : m ≤ 6) (B B' : Fin k → AltMatrixF2 m)
    (S : Set (GL (Fin m) (ZMod 2))) (hSA : ∀ A ∈ S, ∀ r, altMatrixCongrEquiv A (B r) = B' r)
    (rem : List AffEntry) (fuel : ℕ) (hfuel : rem.length ≤ fuel)
    (hrem : ∀ A ∈ S, ∀ e ∈ rem, EntrySound B' A e) (hdet : ∀ A₁ ∈ S, ∀ A₂ ∈ S,
      (∀ e ∈ rem, ∀ hj₁ : e.1 < m, A₁.val ⟨e.1, hj₁⟩ = A₂.val ⟨e.1, hj₁⟩) → A₁ = A₂) :
    Nat.card S ≤ countGo (toSeqRows B) rem fuel := by
  classical
  induction fuel generalizing S rem with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    exact card_le_one_of_nil S fun A₁ h1 A₂ h2 ↦ hdet A₁ h1 A₂ h2 fun _ h ↦ by simp at h
  | succ fuel ih =>
    cases rem with
    | nil => exact card_le_one_of_nil S fun A₁ h1 A₂ h2 ↦ hdet A₁ h1 A₂ h2 fun _ h ↦ by simp at h
    | cons x xs =>
      cases hpr : pickMinRemAux x [] xs with | mk e rest =>
      have hperm : (x :: xs).Perm (e :: rest) := by simpa [hpr] using perm_pickMinRemAux x [] xs
      have hlen_rest : rest.length ≤ fuel := by have := hperm.length_eq; simp at hfuel this; omega
      let ys := (enumAff (some e.2.2)).filter (· != 0)
      dsimp only [countGo, pickMinRem]; rw [hpr]; dsimp only
      by_cases hS_empty : S = ∅; · simp [hS_empty, Nat.card_eq_fintype_card]
      obtain ⟨A₀, hA₀⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
      obtain ⟨hj, _, _⟩ := hrem A₀ hA₀ e (hperm.symm.subset List.mem_cons_self)
      have hy_mem (A : S) : vecBits (A.1.val ⟨e.1, hj⟩) ∈ ys := List.mem_filter.mpr
        ⟨(mem_enumAff_iff _ _).mpr ⟨e.2.2, rfl, (hrem A.1 A.2 e (hperm.symm.subset
          List.mem_cons_self)).2.2⟩, bne_iff_ne.mpr ((vecBits_ne_zero_iff _).mpr fun h0 ↦ by
            simpa [Matrix.mul_apply, h0] using congrFun (congrFun (Units.mul_inv A.1) ⟨e.1, hj⟩)
              ⟨e.1, hj⟩)⟩
      cases rest with
      | nil =>
        have hcnt : ∀ p bs, ((enumAffList p bs).filter (· != 0)).length = countNonzeroAff p bs := by
          intro p bs; induction bs generalizing p with
          | nil =>
            simp only [enumAffList, List.filter_cons, List.filter_nil, countNonzeroAff, bne]
            cases (p == 0) <;> simp
          | cons _ _ ihb => simp only [enumAffList, List.filter_append, List.length_append,
              enumAffList_map_xor, ihb, countNonzeroAff]
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_image_of_injective
            Finset.univ (f := fun A : S ↦ vecBits (A.1.val ⟨e.1, hj⟩)) (fun ⟨A₁, h1⟩ ⟨A₂, h2⟩ heq ↦
              Subtype.ext (hdet A₁ h1 A₂ h2 fun e' he' _ ↦
                (List.mem_cons.mp (hperm.subset he')).elim
                  (fun he ↦ by subst he; exact vecBits_injective heq)
                  fun hnil ↦ by simp at hnil)),
            ← hcnt e.2.2.1 e.2.2.2]
        exact (Finset.card_le_card fun _ hy ↦ let ⟨A, _, hA⟩ := Finset.mem_image.mp hy
          hA ▸ List.mem_toFinset.mpr (hy_mem A)).trans (List.toFinset_card_le ys)
      | cons r₀ rs =>
        have hfast (rows : List ℕ) (y : ℕ) : matMulVecBitsFast rows y = matMulVecBits rows y := by
          induction rows with
          | nil => rfl
          | cons r rs ihr =>
            rw [matMulVecBitsFast, matMulVecBits_cons, ihr]; by_cases hr : r = 0
            · subst hr; simp [dotBits_zero_left y]
            · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
              cases dotBits r y <;> simp
        have hfold (fn : ℕ → ℕ) (p : ℕ) (bs : List ℕ) (acc : ℕ) :
            foldNonzeroAff fn p bs acc =
              acc + (((enumAffList p bs).filter (· != 0)).map fn).sum := by
          induction bs generalizing p acc with
          | nil =>
            simp only [foldNonzeroAff, enumAffList, List.filter_cons, List.filter_nil, bne]
            cases (p == 0) <;> simp
          | cons _ _ ihb => simp only [foldNonzeroAff, enumAffList, List.filter_append,
              List.map_append, List.sum_append, enumAffList_map_xor, ihb]; omega
        let f : ℕ → ℕ := fun y ↦ match updateRem e.1 ((toSeqRows B).map
            fun rows ↦ matMulVecBits rows y) (r₀ :: rs) with
          | none => 0 | some r' => countGo (toSeqRows B) r' fuel
        dsimp only; rw [show (fun y ↦ match updateRem e.1 ((toSeqRows B).map
            fun rows ↦ matMulVecBitsFast rows y) (r₀ :: rs) with
          | none => 0 | some r' => countGo (toSeqRows B) r' fuel) = f from
          funext fun y ↦ by simp [f, hfast], hfold, Nat.zero_add]
        have hup_snd (A : S) := updateRem_sound hm B B' A.1 (hSA A.1 A.2) hj (r₀ :: rs)
          fun e' he' ↦ hrem A.1 A.2 e' (hperm.symm.subset (List.mem_cons_of_mem _ he'))
        have hfiber_le : ∀ y ∈ ys.toFinset,
            Nat.card {A : S // vecBits (A.1.val ⟨e.1, hj⟩) = y} ≤ f y := fun y _ ↦ by
          by_cases hne : Nonempty {A : S // vecBits (A.1.val ⟨e.1, hj⟩) = y}
          · obtain ⟨⟨A₁, hy₁⟩⟩ := hne; obtain ⟨rest', hup, hmap, _⟩ := hup_snd A₁
            rw [hy₁] at hup; rw [show f y = countGo (toSeqRows B) rest' fuel by simp [f, hup]]
            let S' : Set (GL (Fin m) (ZMod 2)) := {A ∈ S | vecBits (A.val ⟨e.1, hj⟩) = y}
            refine (Nat.card_congr (α := {A : S // vecBits (A.1.val ⟨e.1, hj⟩) = y}) (β := S')
              ⟨fun ⟨⟨A, hA⟩, hyA⟩ ↦ ⟨A, hA, hyA⟩, fun ⟨A, hA, hyA⟩ ↦ ⟨⟨A, hA⟩, hyA⟩,
                fun _ ↦ rfl, fun _ ↦ rfl⟩).le.trans (ih S' (fun A hA ↦ hSA A hA.1) rest'
                (by have := congrArg List.length hmap; simp only [List.length_map] at this; omega)
                (fun A ⟨hA, hyA⟩ e' he' ↦ by
                  obtain ⟨_, hupA, _, hrestA⟩ := hup_snd ⟨A, hA⟩
                  rw [hyA, hup] at hupA; cases Option.some.inj hupA; exact hrestA e' he')
                fun A₁' h1' A₂' h2' hagree ↦ hdet A₁' h1'.1 A₂' h2'.1 fun e' he' hj' ↦ by
                  rcases List.mem_cons.mp (hperm.subset he') with rfl | he_rest
                  · exact vecBits_injective (h1'.2.trans h2'.2.symm)
                  · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he_rest
                    have hidx' : idx < rest'.length :=
                      (by simpa using congrArg List.length hmap) ▸ hidx
                    have h1 := congrArg (fun l : List ℕ ↦ l[idx]?.getD 0) hmap
                    simp only [List.getElem?_map, List.getElem?_eq_getElem hidx',
                      List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some] at h1
                    have hfin : (⟨rest'[idx].1, h1.symm ▸ hj'⟩ : Fin m) =
                        ⟨(r₀ :: rs)[idx].1, hj'⟩ := Fin.ext h1
                    rw [← hfin]; exact hagree rest'[idx] (List.getElem_mem hidx') (h1.symm ▸ hj'))
          · rw [not_nonempty_iff] at hne; simp [Nat.card_eq_fintype_card]
        rw [show Nat.card S = ∑ y ∈ ys.toFinset, Nat.card {A : S // vecBits (A.1.val ⟨e.1, hj⟩) = y}
          by rw [Nat.card_eq_fintype_card, ← Finset.card_univ]; simp_rw [Nat.card_eq_fintype_card,
            Fintype.card_subtype]; exact Finset.card_eq_sum_card_fiberwise fun A _ ↦
            List.mem_toFinset.mpr (hy_mem A)]
        exact (Finset.sum_le_sum hfiber_le).trans (sum_toFinset_le_list_sum ys f)

private lemma applyCombRadical_sound {m k : ℕ} (hm : m ≤ 6) (B' : Fin k → AltMatrixF2 m)
    (A : GL (Fin m) (ZMod 2)) {M M' : AltMatrixF2 m}
    (hrad : ∀ {j : ℕ} (hj : j < m), (matRowsBits M'.1).getD j 0 = 0 → M.1 *ᵥ A.val ⟨j, hj⟩ = 0)
    (rem₁ : List AffEntry) (h1 : ∀ e ∈ rem₁, EntrySound B' A e) :
    ∃ rem₂, applyCombRadical (matRowsBits M.1) (matRowsBits M'.1) rem₁ = some rem₂ ∧
      rem₂.length = rem₁.length ∧ (∀ e ∈ rem₂, EntrySound B' A e) ∧
      (∀ j : Fin m, (∃ e ∈ rem₁, e.1 = j.1) → ∃ e ∈ rem₂, e.1 = j.1) := by
  have hizs : ∀ {j : ℕ} (hj : j < m), M.1 *ᵥ A.val ⟨j, hj⟩ = 0 → ∀ (rows : List ℕ),
      (∀ r ∈ rows, ∃ i : Fin m, r = vecBits (M.1 i)) → ∀ (S₀ : Option (ℕ × List ℕ)),
      (∃ q ∈ S₀, xorSpan q.2 (q.1 ^^^ vecBits (A.val ⟨j, hj⟩))) →
      ∃ q ∈ intersectZeroRows rows S₀, xorSpan q.2 (q.1 ^^^ vecBits (A.val ⟨j, hj⟩)) := by
    intro j hj hMj rows; induction rows with
    | nil => exact fun _ _ h ↦ h
    | cons row rs ih =>
      intro hrows S₀ hS₀; have hrows' : ∀ r ∈ rs, ∃ i : Fin m, r = vecBits (M.1 i) :=
        fun r hr ↦ hrows r (List.mem_cons_of_mem _ hr)
      simp only [intersectZeroRows]; split_ifs; · exact ih hrows' S₀ hS₀
      obtain ⟨i, rfl⟩ := hrows row List.mem_cons_self
      refine ih hrows' _ (mem_affIntersect_of_mem (vecBits_lt_256 hm _) hS₀ ?_)
      rw [dotBits_vecBits hm]; change decide ((M.1 *ᵥ A.val ⟨j, hj⟩) i = 1) = false
      rw [hMj, Pi.zero_apply]; decide
  induction rem₁ with
  | nil => exact ⟨[], rfl, rfl, fun _ h ↦ by simp at h, fun _ h ↦ h⟩
  | cons e rrest ih1 =>
    rcases e with ⟨j, b'j, p, bs⟩
    obtain ⟨hj, hb'j, hspan⟩ := h1 (j, b'j, p, bs) List.mem_cons_self
    obtain ⟨rrest', hrr, hlen_r, hs_r, hj_r⟩ := ih1 fun e' he' ↦ h1 e' (List.mem_cons_of_mem _ he')
    obtain ⟨p', bs', hS'_eq, hspan'⟩ : ∃ p' bs', (if (matRowsBits M'.1).getD j 0 == 0 then
          intersectZeroRows (matRowsBits M.1) (some (p, bs)) else some (p, bs)) = some (p', bs') ∧
        xorSpan bs' (p' ^^^ vecBits (A.val ⟨j, hj⟩)) := by
      split_ifs with h0
      · obtain ⟨⟨p', bs'⟩, hiz, hsp⟩ := hizs hj (hrad hj (beq_iff_eq.mp h0)) (matRowsBits M.1)
          (fun r hr ↦ let ⟨i, hi⟩ := mem_matRowsBits_iff.mp hr; ⟨i, hi.symm⟩) (some (p, bs))
          ⟨(p, bs), rfl, hspan⟩
        exact ⟨p', bs', Option.mem_def.mp hiz, hsp⟩
      · exact ⟨p, bs, rfl, hspan⟩
    refine ⟨(j, b'j, p', bs') :: rrest', by simp only [applyCombRadical]; rw [hS'_eq, hrr],
      by simp [hlen_r], fun e' he' ↦ (List.mem_cons.mp he').elim (· ▸ ⟨hj, hb'j, hspan'⟩)
        (hs_r e'), fun j₀ ⟨e', he', hej⟩ ↦ (List.mem_cons.mp he').elim
        (fun h ↦ ⟨(j, b'j, p', bs'), List.mem_cons_self, congrArg Prod.fst h ▸ hej⟩) fun he'' ↦
          let ⟨e'', he'', hej''⟩ := hj_r j₀ ⟨e', he'', hej⟩
          ⟨e'', List.mem_cons_of_mem _ he'', hej''⟩⟩

private lemma initRemBits_sound {m k : ℕ} (hm : m ≤ 6) (B B' : Fin k → AltMatrixF2 m)
    (A : GL (Fin m) (ZMod 2)) (hA : ∀ r, altMatrixCongrEquiv A (B r) = B' r) :
    ∃ rem, initRemBits m (toSeqRows B) (toSeqRows B') = some rem ∧
      rem.length = m ∧ (∀ e ∈ rem, EntrySound B' A e) ∧ (∀ j : Fin m, ∃ e ∈ rem, e.1 = j.1) := by
  let rem0 : List AffEntry := (List.range m).map fun j ↦
    (j, (toSeqRows B').map fun rows ↦ rows.getD j 0, (0, (List.range m).map (1 <<< ·)))
  have hstep : ∀ (cs : List ℕ) (_ : ∀ c ∈ cs, c < 2 ^ k) (rem : List AffEntry),
      rem.length = m → (∀ e ∈ rem, EntrySound B' A e) → (∀ j : Fin m, ∃ e ∈ rem, e.1 = j.1) →
      ∃ rem', initRemAux m (toSeqRows B) (toSeqRows B') cs rem = some rem' ∧ rem'.length = m ∧
        (∀ e ∈ rem', EntrySound B' A e) ∧ (∀ j : Fin m, ∃ e ∈ rem', e.1 = j.1) := by
    intro cs; induction cs with
    | nil => exact fun _ r hl hs hj ↦ ⟨r, rfl, hl, hs, hj⟩
    | cons c cs ih =>
      intro hcs rem hlen hs hjs; let g := ofBits k c
      have hg : vecBits g = c := vecBits_ofBits (hcs c List.mem_cons_self)
      let M : AltMatrixF2 m := ∑ r : Fin k, g r • B r
      let M' : AltMatrixF2 m := ∑ r : Fin k, g r • B' r
      have hcb (X : Fin k → AltMatrixF2 m) : linCombRowsBits m (toSeqRows X) c =
          matRowsBits (∑ r : Fin k, g r • X r).1 := by
        rw [← hg, linCombRowsBits_matRowsBits]; simp [SetLike.val_smul]
      have hrad : ∀ {j : ℕ} (hj : j < m), (matRowsBits M'.1).getD j 0 = 0 →
          M.1 *ᵥ A.val ⟨j, hj⟩ = 0 := fun hj h0 ↦ by
        have hM'j := vecBits_injective (((matRowsBits_getD M'.1 hj).symm.trans h0).trans
          vecBits_zero.symm)
        have hinv := congrArg (A⁻¹.val *ᵥ ·) (by
          ext j'; change (A.val j') ⬝ᵥ (M.1 *ᵥ A.val ⟨_, hj⟩) = 0
          rw [dotProduct_comm, row_dot_mulVec_eq_congr,
            (by simp only [M, M', map_sum, map_smul, hA] : altMatrixCongrEquiv A M = M'),
            coe_altMatrixF2_symm M', congrFun hM'j j']; rfl : A.val *ᵥ (M.1 *ᵥ A.val ⟨_, hj⟩) = 0)
        rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      obtain ⟨rem', happ, hlen', hs', hjs'⟩ := applyCombRadical_sound hm B' A hrad rem hs
      obtain ⟨rem'', haux, hlen'', hs'', hjs''⟩ := ih (fun c' hc' ↦ hcs c'
        (List.mem_cons_of_mem _ hc')) rem' (hlen'.trans hlen) hs' (fun j ↦ hjs' j (hjs j))
      exact ⟨rem'', by rw [initRemAux, show linCombRowsBits m (toSeqRows B) c = matRowsBits M.1 from
        hcb B, show linCombRowsBits m (toSeqRows B') c = matRowsBits M'.1 from hcb B', happ]; exact
        haux, hlen'', hs'', hjs''⟩
  simpa [initRemBits, rem0, toSeqRows_length B] using
    hstep (List.range (2 ^ k)).tail (fun c hc ↦ (mem_tail_range_iff.mp hc).2) rem0 (by simp [rem0])
      (fun e he ↦ let ⟨j, hj, hjr⟩ := List.mem_map.mp he
        hjr ▸ ⟨List.mem_range.mp hj,
          by rw [toSeqRows_eq_map]; simp only [List.map_map, Function.comp_def,
            matRowsBits_getD _ (List.mem_range.mp hj)],
          by rw [Nat.zero_xor]; exact xorSpan_initBasis (vecBits_lt _)⟩)
      fun j ↦ ⟨_, List.mem_map.mpr ⟨j.1, List.mem_range.mpr j.2, rfl⟩, rfl⟩

theorem natCard_congrTuple_le_countCongrBits {m k : ℕ} (hm : m ≤ 6)
    (B B' : Fin k → AltMatrixF2 m) :
    Nat.card {A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2) //
        ∀ r, altMatrixCongrEquiv A (B r) = B' r} ≤
      countCongrBits m (toSeqRows B) (toSeqRows B') := by
  let S : Set (GL (Fin m) (ZMod 2)) := {A | ∀ r, altMatrixCongrEquiv A (B r) = B' r}
  change Nat.card S ≤ _; by_cases hS : S = ∅; · simp [hS, Nat.card_eq_fintype_card]
  obtain ⟨A₀, hA₀⟩ := Set.nonempty_iff_ne_empty.mpr hS
  obtain ⟨rem, hinit, hlen, _, hjs⟩ := initRemBits_sound hm B B' A₀ hA₀
  simp only [countCongrBits, hinit]
  refine natCard_le_countGo hm B B' S (fun _ h ↦ h) rem m (le_of_eq hlen) (fun A hA ↦ ?_)
    fun A₁ _ A₂ _ hagree ↦ Units.ext <| Matrix.ext fun j col ↦
      let ⟨e, he, hej⟩ := hjs j
      congrFun (by simpa [hej] using hagree e he (hej ▸ j.2)) col
  obtain ⟨_, hinitA, _, hremA, _⟩ := initRemBits_sound hm B B' A hA
  rw [hinit] at hinitA; cases Option.some.inj hinitA; exact hremA

/-- Step extending linearly independent `i × k` row-lists with their spans to `(i+1) × k`. -/
@[expose] def glkRowsStep (k : ℕ) (acc : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  let allVecs := List.range (2 ^ k)
  acc.flatMap fun (rows, span) ↦
    (allVecs.filter fun v ↦ !(v ∈ span)).map fun v ↦ (rows ++ [v], span ++ span.map (· ^^^ v))

/-- List of all `k × k` invertible row-bitmask matrices over `GF(2)`. -/
@[expose] def glkRows (k : ℕ) : List (List ℕ) :=
  (Nat.iterate (glkRowsStep k) k [([], [0])]).map Prod.fst

private lemma matRowsBits_mem_glkRows {k : ℕ} (M : GL (Fin k) (ZMod 2)) :
    matRowsBits M.val ∈ glkRows k := by
  have hstep : ∀ i (hi : i ≤ k), ∃ span : List ℕ,
      ((List.finRange i).map fun r ↦ vecBits (M.val ⟨r.1, Nat.lt_of_lt_of_le r.2 hi⟩),
        span) ∈ Nat.iterate (glkRowsStep k) i [([], [0])] ∧
      ∀ x ∈ span, ∃ c : Fin i → ZMod 2,
        x = vecBits (∑ r : Fin i, c r • M.val ⟨r.1, Nat.lt_of_lt_of_le r.2 hi⟩) := by
    intro i; induction i with
    | zero => exact fun _ ↦ ⟨[0], List.mem_singleton.mpr rfl, fun _ hx ↦
        ⟨Fin.elim0, by simp [List.mem_singleton.mp hx]⟩⟩
    | succ i ih =>
      intro hi; obtain ⟨span, hmem, hspan⟩ := ih (Nat.le_of_succ_le hi)
      let v := vecBits (M.val ⟨i, hi⟩)
      have hv_not : !(v ∈ span) = true := by
        rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hvin
        obtain ⟨c, hc⟩ := hspan v (by simpa using hvin)
        let w : Fin k → ZMod 2 := fun j ↦ M⁻¹.val j ⟨i, hi⟩
        have h1 : M.val ⟨i, hi⟩ ⬝ᵥ w = 1 := by
          simpa [dotProduct, w, Matrix.mul_apply] using
            congrFun (congrFun (Units.mul_inv M) ⟨i, hi⟩) ⟨i, hi⟩
        have h0 : (∑ r : Fin i, c r • M.val ⟨r.1, by omega⟩) ⬝ᵥ w = 0 := by
          rw [sum_dotProduct]; refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hr := congrFun (congrFun (Units.mul_inv M) ⟨r.1, by omega⟩) ⟨i, hi⟩
          simp only [Matrix.mul_apply, Matrix.one_apply_ne (show (⟨r.1, by omega⟩ : Fin k) ≠ ⟨i, hi⟩
            from Fin.ne_of_val_ne (Nat.ne_of_lt r.2))] at hr
          rw [smul_dotProduct,
            show M.val ⟨r.1, by omega⟩ ⬝ᵥ w = 0 by simpa [dotProduct, w] using hr, smul_zero]
        exact one_ne_zero (h1.symm.trans ((congrArg (· ⬝ᵥ w) (vecBits_injective hc)).trans h0))
      refine ⟨span ++ span.map (· ^^^ v), ?_, fun x hx ↦ (List.mem_append.mp hx).elim
        (fun h ↦ let ⟨c, hc⟩ := hspan x h
          ⟨Fin.snoc c 0, by rw [Fin.sum_univ_castSucc]; simpa using hc⟩)
        fun h ↦ let ⟨y, hy, hxy⟩ := List.mem_map.mp h; let ⟨c, hcy⟩ := hspan y hy
          ⟨Fin.snoc c 1, by
            rw [← hxy, hcy, Fin.sum_univ_castSucc, Fin.snoc_last, one_smul, vecBits_add]
            simp only [Fin.snoc_castSucc]; rfl⟩⟩
      rw [show ((List.finRange (i + 1)).map fun r ↦
            vecBits (M.val ⟨r.1, Nat.lt_of_lt_of_le r.2 hi⟩)) =
          ((List.finRange i).map fun r ↦ vecBits (M.val ⟨r.1, Nat.lt_of_lt_of_le r.2
            (Nat.le_of_succ_le hi)⟩)) ++ [v] by
          rw [List.finRange_succ_last, List.map_append, List.map_singleton]; simp [v],
        Function.iterate_succ_apply']
      exact List.mem_flatMap.mpr ⟨(_, span), hmem, List.mem_map.mpr ⟨v,
        List.mem_filter.mpr ⟨List.mem_range.mpr (vecBits_lt _), hv_not⟩, rfl⟩⟩
  obtain ⟨span, hmem, _⟩ := hstep k le_rfl
  exact List.mem_map.mpr ⟨(matRowsBits M.val, span), by rw [matRowsBits_eq_map]; exact hmem, rfl⟩

/-- Transform a sequence of bitmask row-lists by a `k × k` matrix `Mrows`. -/
@[expose] def applyMatRowsBits (m : ℕ) (Mrows : List ℕ) (Brows : List (List ℕ)) : List (List ℕ) :=
  Mrows.map fun row ↦ linCombRowsBits m Brows row

/-- Check pairwise compatibility of matrix ranks (via kernel counts) between two tuples. -/
@[expose] def rankCompatBits (m : ℕ) : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | b :: bs, c :: cs => (kerCountBits m b == kerCountBits m c) && rankCompatBits m bs cs
  | _, _ => false

/-- Verified upper bound on `|SC(span(B))|` over all rank-compatible `M ∈ GL(k, F_2)`. -/
@[expose] def countSCBound (m k : ℕ) (Brows : List (List ℕ)) : ℕ :=
  (glkRows k).foldl (fun acc Mrows ↦ let Crows := applyMatRowsBits m Mrows Brows
    acc + if rankCompatBits m Brows Crows then countCongrBits m Brows Crows else 0) 0

/-- Express `countSCBound` as an explicit `List.sum` over `glkRows k`. -/
theorem countSCBound_eq_sum (m k : ℕ) (Brows : List (List ℕ)) :
    countSCBound m k Brows = ((glkRows k).map fun Mrows ↦
      let Crows := applyMatRowsBits m Mrows Brows
      if rankCompatBits m Brows Crows then countCongrBits m Brows Crows else 0).sum := by
  let f : List ℕ → ℕ := fun Mrows ↦
    let Crows := applyMatRowsBits m Mrows Brows
    if rankCompatBits m Brows Crows then countCongrBits m Brows Crows else 0
  have hfl (l : List (List ℕ)) (init : ℕ) : l.foldl (· + f ·) init = init + (l.map f).sum := by
    induction l generalizing init with | nil => simp | cons _ _ ih => simp [ih]; omega
  simpa [countSCBound, f] using hfl (glkRows k) 0

/-- Decidable check ruling out congruence between two `k`-tuples in `Lambda_m`. -/
@[expose] def notCongrCheck (m k : ℕ) (Brows Crows : List (List ℕ)) : Bool :=
  (glkRows k).all fun Mrows ↦ let Drows := applyMatRowsBits m Mrows Crows
    !(rankCompatBits m Brows Drows) || (countCongrBits m Brows Drows == 0)

private lemma exists_gl_mul_of_map_span_eq {m k : ℕ} {B C : Fin k → AltMatrixF2 m}
    (hliB : LinearIndependent (ZMod 2) B) (hliC : LinearIndependent (ZMod 2) C)
    {A : GL (Fin m) (ZMod 2)} (hA : (Submodule.span (ZMod 2) (Set.range B)).map
      (altMatrixCongrEquiv A).toLinearMap = Submodule.span (ZMod 2) (Set.range C)) :
    ∃ M : GL (Fin k) (ZMod 2), ∀ r : Fin k,
      altMatrixCongrEquiv A (B r) = ∑ j : Fin k, M.val r j • C j := by
  let eB := linearEquivSpanOfLI B hliB; let eC := linearEquivSpanOfLI C hliC
  let L : (Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2) := eB.trans
    (((altMatrixCongrEquiv A).submoduleMap _).trans ((LinearEquiv.ofEq _ _ hA).trans eC.symm))
  let N := LinearMap.toMatrix' L.toLinearMap; let Ninv := LinearMap.toMatrix' L.symm.toLinearMap
  have h12 : N * Ninv = 1 := by simpa [N, Ninv] using toMatrix'_symm_mul L.symm
  refine ⟨⟨Nᵀ, Ninvᵀ, by rw [← Matrix.transpose_mul, toMatrix'_symm_mul L, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, h12, Matrix.transpose_one]⟩, fun r ↦ ?_⟩
  have heBr : (eB (Pi.single r 1)).1 = B r := by
    rw [coe_linearEquivSpanOfLI_apply]; simp
  have h1 : altMatrixCongrEquiv A (B r) = (eC (L (Pi.single r 1))).1 := by
    rw [← heBr]; simp [L]
  rw [h1, coe_linearEquivSpanOfLI_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change L.toLinearMap (Pi.single r 1) j • C j = N j r • C j
  rw [← LinearMap.toMatrix'_mulVec L.toLinearMap (Pi.single r 1), Matrix.mulVec, dotProduct,
    Finset.sum_eq_single r (fun _ _ hx ↦ by simp [Pi.single_eq_of_ne hx])
      (fun h ↦ absurd (Finset.mem_univ r) h), Pi.single_eq_same, mul_one]

private lemma applyMatRowsBits_matRowsBits {m k : ℕ} (M : GL (Fin k) (ZMod 2))
    (C : Fin k → AltMatrixF2 m) : applyMatRowsBits m (matRowsBits M.val) (toSeqRows C) =
      toSeqRows (fun r ↦ ∑ j : Fin k, M.val r j • C j) := by
  rw [applyMatRowsBits, matRowsBits_eq_map, toSeqRows_eq_map]; simp only [List.map_map,
    Function.comp_def]
  exact List.map_congr_left fun r _ ↦ by
    change linCombRowsBits m (toSeqRows C) (vecBits (M.val r)) = _
    rw [linCombRowsBits_matRowsBits]; simp [SetLike.val_smul]

private lemma rankCompatBits_of_congr {m k : ℕ} (hm : m ≤ 6) (A : GL (Fin m) (ZMod 2))
    (B D : Fin k → AltMatrixF2 m) (hAD : ∀ r, altMatrixCongrEquiv A (B r) = D r) :
    rankCompatBits m (toSeqRows B) (toSeqRows D) = true := by
  suffices h : ∀ rs : List (Fin k), rankCompatBits m (rs.map fun r ↦ matRowsBits (B r).1)
      (rs.map fun r ↦ matRowsBits (D r).1) = true from h (List.finRange k)
  intro rs; induction rs with | nil => rfl | cons r rs ih =>
    simp only [List.map_cons, rankCompatBits, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [← two_pow_sub_rank_eq_kerCountBits hm, ← two_pow_sub_rank_eq_kerCountBits hm,
      ← hAD r, rank_altMatrixCongrEquiv], ih⟩

theorem natCard_selfCongruenceGroup_le_countSCBound {m k : ℕ} (hm : m ≤ 6)
    {B : Fin k → AltMatrixF2 m} (hli : LinearIndependent (ZMod 2) B) :
    Nat.card (selfCongruenceGroup (Submodule.span (ZMod 2) (Set.range B))) ≤
      countSCBound m k (toSeqRows B) := by
  classical
  let f : List ℕ → ℕ := fun Mrows ↦ let Crows := applyMatRowsBits m Mrows (toSeqRows B)
    if rankCompatBits m (toSeqRows B) Crows then countCongrBits m (toSeqRows B) Crows else 0
  have hfl (l : List (List ℕ)) (init : ℕ) : l.foldl (· + f ·) init = init + (l.map f).sum := by
    induction l generalizing init with | nil => simp | cons _ _ ih => simp [ih]; omega
  rw [show countSCBound m k (toSeqRows B) = ((glkRows k).map f).sum by
    simpa [countSCBound, f] using hfl (glkRows k) 0]
  let Fib (Mrows : List ℕ) := {A : GL (Fin m) (ZMod 2) // ∃ M : GL (Fin k) (ZMod 2),
    matRowsBits M.val = Mrows ∧ ∀ r, altMatrixCongrEquiv A (B r) = ∑ j : Fin k, M.val r j • B j}
  let φ : selfCongruenceGroup (Submodule.span (ZMod 2) (Set.range B)) →
      Σ Mrows : (glkRows k).toFinset, Fib Mrows.1 := fun ⟨A, hA⟩ ↦
    have hM := exists_gl_mul_of_map_span_eq hli hli (mem_selfCongruenceGroup_iff.mp hA)
    ⟨⟨matRowsBits (Classical.choose hM).val,
        List.mem_toFinset.mpr (matRowsBits_mem_glkRows (Classical.choose hM))⟩,
      ⟨A, Classical.choose hM, rfl, Classical.choose_spec hM⟩⟩
  refine ((Nat.card_le_card_of_injective φ fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg
      (fun p : Σ Mrows : (glkRows k).toFinset, Fib Mrows.1 ↦ p.2.1) h)).trans ?_).trans
    (sum_toFinset_le_list_sum (glkRows k) f)
  rw [Nat.card_sigma, Finset.sum_coe_sort (glkRows k).toFinset (fun x ↦ Nat.card (Fib x))]
  refine Finset.sum_le_sum fun Mrows _ ↦ ?_
  by_cases hne : ∃ (A₀ : GL (Fin m) (ZMod 2)) (M₀ : GL (Fin k) (ZMod 2)), matRowsBits M₀.val =
      Mrows ∧ ∀ r, altMatrixCongrEquiv A₀ (B r) = ∑ j : Fin k, M₀.val r j • B j
  · obtain ⟨A₀, M₀, hM₀, hA₀⟩ := hne
    let D : Fin k → AltMatrixF2 m := fun r ↦ ∑ j : Fin k, M₀.val r j • B j
    have hD : applyMatRowsBits m Mrows (toSeqRows B) = toSeqRows D :=
      hM₀ ▸ applyMatRowsBits_matRowsBits M₀ B
    rw [show f Mrows = countCongrBits m (toSeqRows B) (toSeqRows D) by
      simp [f, hD, rankCompatBits_of_congr hm A₀ B D hA₀]]
    have hmem (A : Fib Mrows) (r) : altMatrixCongrEquiv A.1 (B r) = D r := by
      obtain ⟨M, hM, hAM⟩ := A.2
      have hMM : M = M₀ := Units.ext <| Matrix.ext fun i j ↦ congrFun (vecBits_injective (by
        rw [← matRowsBits_getD M.val i.2, ← matRowsBits_getD M₀.val i.2, hM, hM₀])) j
      simpa [D, hMM] using hAM r
    exact (Nat.card_le_card_of_injective (fun A : Fib Mrows ↦ (⟨A.1, hmem A⟩ :
        {A : GL (Fin m) (ZMod 2) // ∀ r, altMatrixCongrEquiv A (B r) = D r}))
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)).trans
      (natCard_congrTuple_le_countCongrBits hm B D)
  · push Not at hne; have : IsEmpty (Fib Mrows) := ⟨fun ⟨A, M, hM, hA⟩ ↦
      let ⟨r, hr⟩ := hne A M hM; hr (hA r)⟩; simp [Nat.card_eq_fintype_card]

theorem not_areCongruentAltSubspaces_of_notCongrCheck {m k : ℕ} (hm : m ≤ 6)
    {B C : Fin k → AltMatrixF2 m} (hliB : LinearIndependent (ZMod 2) B)
    (hliC : LinearIndependent (ZMod 2) C)
    (hcheck : notCongrCheck m k (toSeqRows B) (toSeqRows C) = true) :
    ¬ AreCongruentAltSubspaces
      (Submodule.span (ZMod 2) (Set.range B)) (Submodule.span (ZMod 2) (Set.range C)) := by
  intro hcongr; obtain ⟨A, hA⟩ := areCongruentAltSubspaces_symm hcongr
  obtain ⟨M, hM⟩ := exists_gl_mul_of_map_span_eq hliB hliC hA
  let D : Fin k → AltMatrixF2 m := fun r ↦ ∑ j : Fin k, M.val r j • C j
  have hD : applyMatRowsBits m (matRowsBits M.val) (toSeqRows C) = toSeqRows D :=
    applyMatRowsBits_matRowsBits M C
  have : Nonempty {X : GL (Fin m) (ZMod 2) // ∀ r, altMatrixCongrEquiv X (B r) = D r} := ⟨⟨A, hM⟩⟩
  have hpos := lt_of_lt_of_le Nat.card_pos (natCard_congrTuple_le_countCongrBits hm B D)
  have hall := List.all_eq_true.mp hcheck (matRowsBits M.val) (matRowsBits_mem_glkRows M)
  simp only [hD, rankCompatBits_of_congr hm A B D hM, Bool.not_true, Bool.false_or,
    beq_iff_eq] at hall; omega

end AffineCongruenceEngine

/-! ### 3. Master Orbit-Partition Counting and `tab:class` Bridge -/

section OrbitPartitionAndBridge

private abbrev SubAlt (m : ℕ) := Submodule (ZMod 2) (AltMatrixF2 m)

/-- Congruence equivalence relation on $k$-dimensional nondegenerate subspaces of $\Lambda_m$. -/
@[expose] def nondegSubspaceSetoid (m k : ℕ) : Setoid {ℬ : Submodule (ZMod 2) (AltMatrixF2 m) //
    Module.finrank (ZMod 2) ℬ = k ∧ IsNondegenerateAltSubspace ℬ} where
  r ℬ 𝒞 := AreCongruentAltSubspaces ℬ.1 𝒞.1
  iseqv := ⟨fun ℬ ↦ areCongruentAltSubspaces_refl ℬ.1, fun h ↦ areCongruentAltSubspaces_symm h,
    fun h₁ h₂ ↦ areCongruentAltSubspaces_trans h₁ h₂⟩

/-- Number of $\mathrm{GL}(m, \mathbb{F}_2)$-congruence orbits of $k$-dimensional nondegenerate
subspaces of $\Lambda_m$. -/
@[expose] noncomputable def nondegOrbitCount (m k : ℕ) : ℕ :=
  Nat.card (Quotient (nondegSubspaceSetoid m k))

/-- Definitional equation for `nondegOrbitCount`. -/
theorem nondegOrbitCount_def (m k : ℕ) :
    nondegOrbitCount m k = Nat.card (Quotient (nondegSubspaceSetoid m k)) := rfl

/-- An upper bound $|\mathrm{SC}(\mathcal{B})| \le s$ with $c \cdot s = |\mathrm{GL}(m,
\mathbb{F}_2)|$ implies $|\mathrm{Orbit}(\mathcal{B})| \ge c$. -/
theorem natCard_orbit_ge_of_sc_le {m : ℕ} (ℬ : Submodule (ZMod 2) (AltMatrixF2 m)) {s c : ℕ}
    (hs : Nat.card (selfCongruenceGroup ℬ) ≤ s)
    (hmul : c * s = Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod 2))) :
    c ≤ Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 m) // AreCongruentAltSubspaces 𝒞 ℬ} := by
  have hidx := Subgroup.index_mul_card (selfCongruenceGroup ℬ)
  rw [selfCongruenceGroup_index_eq_natCard_orbit] at hidx
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 ↦
    (Nat.card_pos (α := GL (Fin m) (ZMod 2))).ne' (hmul.symm.trans (by simp [h0]))
  by_contra hlt; have := lt_of_le_of_lt (Nat.mul_le_mul_left _ hs)
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_le hlt) hs_pos); omega

private lemma finrank_eq_of_areCongruentAltSubspaces {m : ℕ} {ℬ 𝒞 : SubAlt m}
    (h : AreCongruentAltSubspaces ℬ 𝒞) : Module.finrank (ZMod 2) ℬ = Module.finrank (ZMod 2) 𝒞 :=
  let ⟨A, hA⟩ := h; hA ▸ ((altMatrixCongrEquiv A).submoduleMap 𝒞).symm.finrank_eq

/-- **Master Orbit-Partition Theorem**: if `r` pairwise non-congruent `k`-dimensional nondegenerate
representatives `reps` have self-congruence upper bounds `s i ∣ |GL(m, F_2)|` whose orbit lower
bounds `|GL(m, F_2)| / s i` sum to `nondegAltSubspaceCount m k`, then each stabilizer bound is
exact, the `r` orbits partition all `k`-dimensional nondegenerate subspaces of `Lambda_m`, and
`nondegOrbitCount m k = r`. -/
theorem complete_orbit_partition_of_sum_eq {m k r : ℕ}
    (reps : Fin r → Submodule (ZMod 2) (AltMatrixF2 m))
    (hdim : ∀ i, Module.finrank (ZMod 2) (reps i) = k)
    (hnd : ∀ i, IsNondegenerateAltSubspace (reps i))
    (hsep : Pairwise fun i j ↦ ¬ AreCongruentAltSubspaces (reps i) (reps j))
    (s : Fin r → ℕ) (hsc : ∀ i, Nat.card (selfCongruenceGroup (reps i)) ≤ s i)
    (hdvd : ∀ i, s i ∣ Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod 2)))
    (hsum : ∑ i : Fin r, Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) / s i =
      nondegAltSubspaceCount m k) :
    (∀ i, Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 m) //
        AreCongruentAltSubspaces 𝒞 (reps i)} =
      Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) / s i) ∧
    (∀ 𝒞 : Submodule (ZMod 2) (AltMatrixF2 m), Module.finrank (ZMod 2) 𝒞 = k →
      IsNondegenerateAltSubspace 𝒞 → ∃! i : Fin r, AreCongruentAltSubspaces 𝒞 (reps i)) ∧
    nondegOrbitCount m k = r := by
  classical
  let U : Finset (SubAlt m) :=
    Finset.univ.filter fun ℬ ↦ Module.finrank (ZMod 2) ℬ = k ∧ IsNondegenerateAltSubspace ℬ
  let orb (i : Fin r) := Finset.univ.filter fun 𝒞 ↦ AreCongruentAltSubspaces 𝒞 (reps i)
  have horb (i) : (orb i).card = Nat.card {𝒞 : SubAlt m // AreCongruentAltSubspaces 𝒞 (reps i)} :=
    by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hge (i) : Nat.card (GL (Fin m) (ZMod 2)) / s i ≤ (orb i).card :=
    horb i ▸ natCard_orbit_ge_of_sc_le (reps i) (hsc i) (Nat.div_mul_cancel (hdvd i))
  have hsub : Finset.univ.biUnion orb ⊆ U := Finset.biUnion_subset.mpr fun i _ 𝒞 h𝒞 ↦ by
    obtain ⟨A, rfl⟩ := (Finset.mem_filter.mp h𝒞).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (finrank_eq_of_areCongruentAltSubspaces ⟨A, rfl⟩).trans (hdim i), ?_⟩
    have hni := hnd i; rw [isNondegenerateAltSubspace_iff, Submodule.eq_bot_iff] at hni ⊢
    intro v hv; have hm := congrArg (A⁻¹.valᵀ *ᵥ ·) (hni (A.valᵀ *ᵥ v)
      (mem_altSubspaceRadical_iff.mpr fun C hC ↦ by
        have hm := congrArg (A⁻¹.val *ᵥ ·) ((mem_altSubspaceRadical_iff.mp hv)
          (altMatrixCongrEquiv A C) (Submodule.mem_map_of_mem hC))
        rwa [coe_altMatrixCongrEquiv_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hm))
    rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hm
  have hbi : (Finset.univ.biUnion orb).card = ∑ i : Fin r, (orb i).card := Finset.card_biUnion
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ hsep hij
      (areCongruentAltSubspaces_trans (areCongruentAltSubspaces_symm (Finset.mem_filter.mp h1).2)
        (Finset.mem_filter.mp h2).2)
  have hU : U.card = nondegAltSubspaceCount m k := by
    rw [nondegAltSubspaceCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpt (i) : Nat.card (GL (Fin m) (ZMod 2)) / s i = (orb i).card :=
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hge j).mp (le_antisymm (Finset.sum_le_sum fun j _ ↦
      hge j) (hsum.symm ▸ hbi ▸ (Finset.card_le_card hsub).trans_eq hU)) i (Finset.mem_univ i)
  have hbi_eq : Finset.univ.biUnion orb = U := Finset.eq_of_subset_of_card_le hsub
    (by rw [hbi, ← Finset.sum_congr rfl fun i _ ↦ hpt i, hsum, hU])
  have hpart : ∀ 𝒞 : SubAlt m, Module.finrank (ZMod 2) 𝒞 = k → IsNondegenerateAltSubspace 𝒞 →
      ∃! i : Fin r, AreCongruentAltSubspaces 𝒞 (reps i) := fun 𝒞 h1 h2 ↦ by
    have hmemU : 𝒞 ∈ Finset.univ.biUnion orb := by
      rw [hbi_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmemU
    exact ⟨i, (Finset.mem_filter.mp hi).2, fun j hj ↦ by_contra fun hji ↦ hsep hji
      (areCongruentAltSubspaces_trans (areCongruentAltSubspaces_symm hj)
        (Finset.mem_filter.mp hi).2)⟩
  refine ⟨fun i ↦ (horb i).symm.trans (hpt i).symm, hpart, ?_⟩
  rw [nondegOrbitCount_def, ← Nat.card_congr (Equiv.ofBijective
    (fun i : Fin r ↦ Quotient.mk (nondegSubspaceSetoid m k) ⟨reps i, hdim i, hnd i⟩)
    ⟨fun _ _ hij ↦ by_contra fun hne ↦ hsep hne (Quotient.exact hij), fun q ↦
      Quotient.inductionOn q fun ⟨𝒞, h1, h2⟩ ↦ let ⟨i, hi, _⟩ := hpart 𝒞 h1 h2
        ⟨i, Quotient.sound (areCongruentAltSubspaces_symm hi)⟩⟩),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Isomorphism equivalence relation on nondegenerate matrix-defined binary alternating algebras on
$\mathbb{F}_2^m \oplus \mathbb{F}_2^d$. -/
@[expose] def algIsoSetoid (m d : ℕ) :
    Setoid {B : Fin d → AltMatrixF2 m // (altHorizConcat B).rank = m} where
  r B C := Nonempty ((alternatingAlgebraOpOfMatrices B.1).AlgSpace ≃+*
    (alternatingAlgebraOpOfMatrices C.1).AlgSpace)
  iseqv := ⟨fun _ ↦ ⟨RingEquiv.refl _⟩, fun ⟨f⟩ ↦ ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩⟩

/-- Isomorphism equivalence relation on primitive nondegenerate matrix-defined binary alternating
algebras on $\mathbb{F}_2^m \oplus \mathbb{F}_2^d$. -/
@[expose] def primitiveAlgIsoSetoid (m d : ℕ) :
    Setoid {B : Fin d → AltMatrixF2 m // (altHorizConcat B).rank = m ∧
      IsPrimitiveBinaryAlternatingAlgebra (alternatingAlgebraOpOfMatrices B).AlgSpace} where
  r B C := Nonempty ((alternatingAlgebraOpOfMatrices B.1).AlgSpace ≃+*
    (alternatingAlgebraOpOfMatrices C.1).AlgSpace)
  iseqv := ⟨fun _ ↦ ⟨RingEquiv.refl _⟩, fun ⟨f⟩ ↦ ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩⟩

private lemma finrank_annihilator_of_rank_eq {m d : ℕ} {B : Fin d → AltMatrixF2 m}
    (hB : (altHorizConcat B).rank = m) : Module.finrank (ZMod 2)
      (BinaryAlternatingAlgebra.annihilator (alternatingAlgebraOpOfMatrices B).AlgSpace) = d := by
  let e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] ((⊥ : Submodule (ZMod 2) (Fin m → ZMod 2)).prod
      (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2))) :=
    ⟨⟨⟨fun y ↦ ⟨(0, y), (Submodule.mem_bot (R := ZMod 2)).mpr rfl, Submodule.mem_top⟩,
      fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩,
      fun p ↦ p.1.2, fun _ ↦ rfl, fun p ↦ Subtype.ext <| Prod.ext
        ((Submodule.mem_bot (R := ZMod 2)).mp p.2.1).symm rfl⟩
  rw [annihilator_alternatingAlgebraOpOfMatrices_eq_prod B hB, LinearEquiv.finrank_map_eq,
    ← e.finrank_eq, Module.finrank_fin_fun]

private lemma isPrimitive_iff_finrank_span_eq {m d : ℕ} {B : Fin d → AltMatrixF2 m}
    (hB : (altHorizConcat B).rank = m) :
    IsPrimitiveBinaryAlternatingAlgebra (alternatingAlgebraOpOfMatrices B).AlgSpace ↔
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) = d := by
  have : FiniteDimensional (ZMod 2) (alternatingAlgebraOpOfMatrices B).AlgSpace :=
    (alternatingAlgebraOpOfMatrices B).toAlgSpaceLinearEquiv.finiteDimensional
  rw [isPrimitiveBinaryAlternatingAlgebra_iff]
  exact ⟨fun h ↦ by rw [← finrank_squareSubspace_alternatingAlgebraOpOfMatrices B, ← h,
      finrank_annihilator_of_rank_eq hB],
    fun h ↦ (Submodule.eq_of_le_of_finrank_eq BinaryAlternatingAlgebra.squareSubspace_le_annihilator
      (by rw [finrank_squareSubspace_alternatingAlgebraOpOfMatrices,
        finrank_annihilator_of_rank_eq hB, h])).symm⟩

private noncomputable def spanRepTuple {m k d : ℕ} (hkd : k ≤ d) (ℬ : SubAlt m)
    (hℬ : Module.finrank (ZMod 2) ℬ = k) : Fin d → AltMatrixF2 m := fun i ↦
  zeroExtendAltSeq (fun r : Fin k ↦ (Module.finBasisOfFinrankEq (ZMod 2) ℬ hℬ r).1)
    (d - k) (i.cast (Nat.add_sub_of_le hkd).symm)

private lemma span_range_spanRepTuple {m k d : ℕ} (hkd : k ≤ d) (ℬ : SubAlt m)
    (hℬ : Module.finrank (ZMod 2) ℬ = k) :
    Submodule.span (ZMod 2) (Set.range (spanRepTuple hkd ℬ hℬ)) = ℬ := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) ℬ hℬ
  rw [show Set.range (spanRepTuple hkd ℬ hℬ) = Set.range (zeroExtendAltSeq (fun r : Fin k ↦
      (b r).1) (d - k)) from (finCongr (Nat.add_sub_of_le hkd).symm).surjective.range_comp _,
    span_range_zeroExtendAltSeq, show (fun r : Fin k ↦ (b r).1) = ℬ.subtype ∘ b from rfl,
    Set.range_comp, ← LinearMap.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

private lemma rank_spanRepTuple {m k d : ℕ} (hkd : k ≤ d) {ℬ : SubAlt m}
    (hℬ : Module.finrank (ZMod 2) ℬ = k) (hnd : IsNondegenerateAltSubspace ℬ) :
    (altHorizConcat (spanRepTuple hkd ℬ hℬ)).rank = m :=
  (isNondegenerateAltSubspace_span_range_iff _).mp ((span_range_spanRepTuple hkd ℬ hℬ).symm ▸ hnd)

private lemma algIso_spanRepTuple {m k₁ k₂ d : ℕ} (hk₁ : k₁ ≤ d) (hk₂ : k₂ ≤ d) {ℬ₁ ℬ₂ : SubAlt m}
    (h₁ : Module.finrank (ZMod 2) ℬ₁ = k₁) (h₂ : Module.finrank (ZMod 2) ℬ₂ = k₂)
    (hnd₁ : IsNondegenerateAltSubspace ℬ₁) (hnd₂ : IsNondegenerateAltSubspace ℬ₂)
    (h : AreCongruentAltSubspaces ℬ₁ ℬ₂) :
    Nonempty ((alternatingAlgebraOpOfMatrices (spanRepTuple hk₁ ℬ₁ h₁)).AlgSpace ≃+*
      (alternatingAlgebraOpOfMatrices (spanRepTuple hk₂ ℬ₂ h₂)).AlgSpace) :=
  (nonempty_ringEquiv_iff_areCongruentAltSubspaces (rank_spanRepTuple hk₁ h₁ hnd₁)
    (rank_spanRepTuple hk₂ h₂ hnd₂)).mpr (by simp only [span_range_spanRepTuple, h])

private lemma algIso_spanRepTuple_self {m k d : ℕ} (hk : k ≤ d) {B : Fin d → AltMatrixF2 m}
    (hB : (altHorizConcat B).rank = m)
    (hk' : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) = k) :
    Nonempty ((alternatingAlgebraOpOfMatrices (spanRepTuple hk _ hk')).AlgSpace ≃+*
      (alternatingAlgebraOpOfMatrices B).AlgSpace) :=
  (nonempty_ringEquiv_iff_areCongruentAltSubspaces (rank_spanRepTuple hk hk'
    ((isNondegenerateAltSubspace_span_range_iff B).mpr hB)) hB).mpr
    (by rw [span_range_spanRepTuple]; exact areCongruentAltSubspaces_refl _)

/-- **`tab:class` Primitive Orbit Bridge**: the number of isomorphism classes of primitive
nondegenerate binary alternating algebras on $\mathbb{F}_2^m \oplus \mathbb{F}_2^d$ equals
`nondegOrbitCount m d` (for all $m, d$, in particular $0 < m, 0 < d$). -/
theorem natCard_primitiveAlgIso_eq_nondegOrbitCount (m d : ℕ) :
    Nat.card (Quotient (primitiveAlgIsoSetoid m d)) = nondegOrbitCount m d :=
  (nondegOrbitCount_def m d).symm ▸ Nat.card_congr ⟨Quotient.lift (fun B ↦ Quotient.mk _
      ⟨Submodule.span (ZMod 2) (Set.range B.1), (isPrimitive_iff_finrank_span_eq B.2.1).mp B.2.2,
        (isNondegenerateAltSubspace_span_range_iff B.1).mpr B.2.1⟩) fun B C hBC ↦
      Quotient.sound ((nonempty_ringEquiv_iff_areCongruentAltSubspaces B.2.1 C.2.1).mp hBC),
    Quotient.lift (fun ℬ ↦ Quotient.mk _ ⟨spanRepTuple le_rfl ℬ.1 ℬ.2.1,
        rank_spanRepTuple le_rfl ℬ.2.1 ℬ.2.2, (isPrimitive_iff_finrank_span_eq
          (rank_spanRepTuple le_rfl ℬ.2.1 ℬ.2.2)).mpr (by rw [span_range_spanRepTuple, ℬ.2.1])⟩)
      fun ℬ 𝒞 h ↦ Quotient.sound (algIso_spanRepTuple le_rfl le_rfl ℬ.2.1 𝒞.2.1 ℬ.2.2 𝒞.2.2 h),
    fun q ↦ Quotient.inductionOn q fun B ↦ Quotient.sound
      (algIso_spanRepTuple_self le_rfl B.2.1 ((isPrimitive_iff_finrank_span_eq B.2.1).mp B.2.2)),
    fun q ↦ Quotient.inductionOn q fun ℬ ↦ Quotient.sound <| by
      change AreCongruentAltSubspaces (Submodule.span (ZMod 2)
        (Set.range (spanRepTuple le_rfl ℬ.1 ℬ.2.1))) ℬ.1
      rw [span_range_spanRepTuple]; exact areCongruentAltSubspaces_refl _⟩

private lemma sigma_orbit_ext {m : ℕ} {s : Finset ℕ} {a₁ a₂ : s} (ha : a₁.1 = a₂.1)
    {ℬ₁ : {ℬ : SubAlt m // Module.finrank (ZMod 2) ℬ = a₁.1 ∧ IsNondegenerateAltSubspace ℬ}}
    {ℬ₂ : {ℬ : SubAlt m // Module.finrank (ZMod 2) ℬ = a₂.1 ∧ IsNondegenerateAltSubspace ℬ}}
    (hcongr : AreCongruentAltSubspaces ℬ₁.1 ℬ₂.1) :
    (⟨a₁, Quotient.mk (nondegSubspaceSetoid m a₁.1) ℬ₁⟩ :
        Σ k : s, Quotient (nondegSubspaceSetoid m k.1)) =
      ⟨a₂, Quotient.mk (nondegSubspaceSetoid m a₂.1) ℬ₂⟩ := by
  obtain rfl : a₁ = a₂ := Subtype.ext ha; exact congrArg (Sigma.mk a₁) (Quotient.sound hcongr)

private noncomputable def algToOrbitSum {m d : ℕ} (hm : 0 < m) :
    Quotient (algIsoSetoid m d) → Σ k : Finset.Icc 1 d, Quotient (nondegSubspaceSetoid m k.1) :=
  Quotient.lift (fun B ↦ let ℬ := Submodule.span (ZMod 2) (Set.range B.1)
      ⟨⟨Module.finrank (ZMod 2) ℬ, Finset.mem_Icc.mpr ⟨by
          by_contra h0; have hbot : ℬ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          have hv0 : (Pi.single ⟨0, hm⟩ (1 : ZMod 2) : Fin m → ZMod 2) ∈ altSeqRadical B.1 :=
            mem_altSeqRadical_iff.mpr fun i ↦ by
              have hB0 : B.1 i = 0 := (Submodule.mem_bot (R := ZMod 2)).mp
                (hbot ▸ Submodule.subset_span ⟨i, rfl⟩)
              rw [hB0, Submodule.coe_zero, Matrix.zero_mulVec]
          rw [(rank_altHorizConcat_eq_iff_radical_eq_bot B.1).mp B.2, Submodule.mem_bot] at hv0
          exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun hv0 ⟨0, hm⟩),
        (finrank_range_le_card (R := ZMod 2) B.1).trans_eq (Fintype.card_fin d)⟩⟩,
        Quotient.mk _ ⟨ℬ, rfl, (isNondegenerateAltSubspace_span_range_iff B.1).mpr B.2⟩⟩)
    fun B C hBC ↦ let hc := (nonempty_ringEquiv_iff_areCongruentAltSubspaces B.2 C.2).mp hBC
      sigma_orbit_ext (finrank_eq_of_areCongruentAltSubspaces hc) hc

private noncomputable def orbitSumToAlg {m d : ℕ} :
    (Σ k : Finset.Icc 1 d, Quotient (nondegSubspaceSetoid m k.1)) → Quotient (algIsoSetoid m d) :=
  fun ⟨⟨_, hk⟩, q⟩ ↦ Quotient.lift (fun ℬ ↦ Quotient.mk _
      ⟨spanRepTuple (Finset.mem_Icc.mp hk).2 ℬ.1 ℬ.2.1,
        rank_spanRepTuple (Finset.mem_Icc.mp hk).2 ℬ.2.1 ℬ.2.2⟩)
    (fun ℬ 𝒞 h ↦ Quotient.sound (algIso_spanRepTuple _ _ ℬ.2.1 𝒞.2.1 ℬ.2.2 𝒞.2.2 h)) q

/-- **`tab:class` Full-Classification Bridge**: for $m > 0$ (in particular $0 < m, 0 < d$), the
number of isomorphism classes of all nondegenerate binary alternating algebras on $\mathbb{F}_2^m
\oplus \mathbb{F}_2^d$ equals $\sum_{k=1}^d \mathrm{nondegOrbitCount}(m, k)$. -/
theorem natCard_algIso_eq_sum_nondegOrbitCount (m d : ℕ) (hm : 0 < m) :
    Nat.card (Quotient (algIsoSetoid m d)) = ∑ k ∈ Finset.Icc 1 d, nondegOrbitCount m k := by
  let hbij : Quotient (algIsoSetoid m d) ≃
      Σ k : Finset.Icc 1 d, Quotient (nondegSubspaceSetoid m k.1) :=
    ⟨algToOrbitSum hm, orbitSumToAlg,
      fun q ↦ Quotient.inductionOn q fun B ↦ Quotient.sound (algIso_spanRepTuple_self _ B.2 rfl),
      fun ⟨k, q⟩ ↦ Quotient.inductionOn q fun ℬ ↦ by
        dsimp only [algToOrbitSum, orbitSumToAlg]
        have hsub := span_range_spanRepTuple (Finset.mem_Icc.mp k.2).2 ℬ.1 ℬ.2.1
        exact sigma_orbit_ext ((congrArg (fun S : SubAlt m ↦ Module.finrank (ZMod 2) S) hsub).trans
            ℬ.2.1) ((congrArg (fun S : SubAlt m ↦ AreCongruentAltSubspaces S ℬ.1) hsub).mpr
            (areCongruentAltSubspaces_refl ℬ.1))⟩
  rw [Nat.card_congr hbij, Nat.card_sigma, Finset.sum_coe_sort (Finset.Icc 1 d)
    (fun k ↦ Nat.card (Quotient (nondegSubspaceSetoid m k)))]
  exact Finset.sum_congr rfl fun k _ ↦ (nondegOrbitCount_def m k).symm

end OrbitPartitionAndBridge

end Papers.arxiv_2510_05848
