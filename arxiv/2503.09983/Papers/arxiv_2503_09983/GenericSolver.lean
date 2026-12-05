module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09983.Encodings
public import Papers.arxiv_2503_09983.GenericBox
public import Papers.arxiv_2503_09983.Languages
public import Papers.arxiv_2503_09983.TropicalNP2
public import Papers.arxiv_2503_09983.TropicalNPBase

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_09983.BinaryPolyTime
import Papers.arxiv_2503_09983.BinaryStream
import Papers.arxiv_2503_09983.TropicalDP

/-!
# Polynomial-Time Bounded Linear Solver for Max-Times Matrix Systems

This module implements and proves polynomial-time computability of the bounded bit-packed solver
`linSolPackBits` for the one-sided tropical max-times linear system $A \otimes X = B$ over
$\mathcal{M}_{\max,\times}^k$ (`linSolMaxTimes A B`), built on the principal-solution integer-box
characterization from `Papers.arxiv_2503_09983.GenericBox`, under standard Lean axioms.

## Main declarations

- **Bit-packed cell reader**: `cellReader` and `cellReader_matPackMaxTimes`.
- **Bounded bit-packed linear solver**: `linSolPackBits`, `linSolPackBits_def`, and
  `linSolPackBits_spec`.
- **Polynomial-time complexity**: `computableInPolyTime_linSolPackBits`.

## Source correspondence

- Section 2, Lemma 1 (`\label{Lemma10}`, lines 284–295) and Section 5, Theorem 3 (`\label{Th3}`,
  lines 895–920): polynomial-time bounded enumeration of $\mathrm{V}(A \otimes X = B)$ when its
  cardinality does not exceed a polynomial cap `cap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

open Computability Turing

section LocalDSL

private lemma gs_pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma gs_psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma gs_pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma gs_peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma ite_decide_eq {α : Type*} (P : Prop) [Decidable P] (a b : α) :
    (if decide P = true then a else b) = if P then a else b := by
  by_cases h : P <;> simp [h]
private lemma ite_decide_fst {α β : Type*} (P : Prop) [Decidable P] (p q : α × β) :
    (if decide P = true then p.1 else q.1) = (if P then p else q).1 := by
  by_cases h : P <;> simp [h]
private lemma ite_decide_snd {α β : Type*} (P : Prop) [Decidable P] (p q : α × β) :
    (if decide P = true then p.2 else q.2) = (if P then p else q).2 := by
  by_cases h : P <;> simp [h]
private lemma ite_and_decide_eq {α : Type*} (P Q : Prop) [Decidable P] [Decidable Q] (a b : α) :
    (if (decide P && decide Q) = true then a else b) = if P ∧ Q then a else b := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
private lemma gs_pbinAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd
private lemma gs_pbinSub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binSub
private lemma gs_pbinMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binMul
private lemma gs_pbinDiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binDiv
private lemma gs_pbinMod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binMod
private lemma gs_pbinMax {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ max (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binMax
private lemma gs_pbinLt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLt
private lemma gs_pbinLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe
private lemma gs_pbinEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binEq
private lemma gs_pfoldAll {α β αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (f : α → β → Bool) (xs : List β)
    (hf : ∀ b ∈ xs, ComputableInPolyTime ea encodeBool (fun x ↦ f x b)) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xs.all (f x)) := by
  induction xs with
  | nil => exact gs_pconst true
  | cons b bs ih =>
    simpa only [List.all_cons] using
      (hf b List.mem_cons_self).and (ih fun c hc ↦ hf c (List.mem_cons_of_mem _ hc))
private lemma gs_pfoldAny {α β αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (f : α → β → Bool) (xs : List β)
    (hf : ∀ b ∈ xs, ComputableInPolyTime ea encodeBool (fun x ↦ f x b)) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xs.any (f x)) := by
  induction xs with
  | nil => exact gs_pconst false
  | cons b bs ih =>
    simpa only [List.any_cons] using
      (hf b List.mem_cons_self).or (ih fun c hc ↦ hf c (List.mem_cons_of_mem _ hc))
private lemma gs_pfoldSum {α β αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (f : α → β → ℕ) (xs : List β)
    (hf : ∀ b ∈ xs, ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x b)) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (xs.map (f x)).sum) := by
  induction xs with
  | nil => exact gs_pconst 0
  | cons b bs ih =>
    simpa only [List.map_cons, List.sum_cons] using
      gs_pbinAdd (hf b List.mem_cons_self) (ih fun c hc ↦ hf c (List.mem_cons_of_mem _ hc))
private lemma gs_pfoldProd {α β αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (f : α → β → ℕ) (xs : List β)
    (hf : ∀ b ∈ xs, ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x b)) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (xs.map (f x)).prod) := by
  induction xs with
  | nil => exact gs_pconst 1
  | cons b bs ih =>
    simpa only [List.map_cons, List.prod_cons] using
      gs_pbinMul (hf b List.mem_cons_self) (ih fun c hc ↦ hf c (List.mem_cons_of_mem _ hc))

private lemma add_mul_div_of_lt {i j k : ℕ} (hj : j < k) : (i * k + j) / k = i := by
  have hk : 0 < k := Nat.zero_lt_of_lt hj
  rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj, zero_add]

private lemma add_mul_mod_of_lt {i j k : ℕ} (hj : j < k) : (i * k + j) % k = j := by
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

end LocalDSL

/-! ### Bit-Packed Polynomial-Time Bounded Linear Solver -/

/-- Reads entry `(i, j)` clamped below by `1` from a `W`-bit-packed matrix bit-list `s`. -/
def cellReader {k : ℕ} (W : ℕ) (s : List Bool) : Fin k → Fin k → ℕ :=
  fun i j ↦ max 1 (matCellRead W s (i.1 * k + j.1))

/-- `cellReader W (matPackMaxTimes W A)` recovers `(A i j : ℕ)` when all entries of `A` fit in
`W` bits. -/
lemma cellReader_matPackMaxTimes {k : ℕ} (W : ℕ) (A : MaxTimesMat k)
    (hA : ∀ i j : Fin k, (encodeBinaryNat (A i j : ℕ)).length ≤ W) :
    cellReader W (matPackMaxTimes W A) = fun i j ↦ (A i j : ℕ) := by
  ext i j
  dsimp only [cellReader]
  rw [matCellRead_matPackMaxTimes W A hA i j]
  exact Nat.max_eq_right (A i j).pos

/-- Bounded bit-packed one-sided linear solver on `(W, cap, sA, sB)`:
- returns `[true]` if `cap < linSolCount` (exceeding the generic cardinality cap),
- otherwise returns `false :: (List.range cap).flatMap ...` packing all solutions `X` in
  `k ^ 2 * W` bits each. -/
def linSolPackBits (k : ℕ) [NeZero k] (q : (ℕ × ℕ) × (List Bool × List Bool)) : List Bool :=
  let W := q.1.1
  let cap := q.1.2
  let a := cellReader (k := k) W q.2.1
  let b := cellReader (k := k) W q.2.2
  let tot := linSolCountFn a b
  if cap < tot then [true]
  else
    false :: (List.range cap).flatMap fun g ↦
      if g < tot then
        matBitsPack W ((List.range (k ^ 2)).map fun r ↦
          if hr : r < k ^ 2 then
            let qi : Fin k := ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
            let qj : Fin k := ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩
            max 1 (decodeGlobalEntryFn a b g qi qj)
          else 1)
      else []

/-- Unfolding lemma for `linSolPackBits`. -/
lemma linSolPackBits_def (k : ℕ) [NeZero k] (q : (ℕ × ℕ) × (List Bool × List Bool)) :
    linSolPackBits k q =
      let W := q.1.1
      let cap := q.1.2
      let a := cellReader (k := k) W q.2.1
      let b := cellReader (k := k) W q.2.2
      let tot := linSolCountFn a b
      if cap < tot then [true]
      else
        false :: (List.range cap).flatMap fun g ↦
          if g < tot then
            matBitsPack W ((List.range (k ^ 2)).map fun r ↦
              if hr : r < k ^ 2 then
                let qi : Fin k := ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
                let qj : Fin k := ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩
                max 1 (decodeGlobalEntryFn a b g qi qj)
              else 1)
          else [] := rfl

/-- Exactness specification of `linSolPackBits` on packed matrices `A, B : MaxTimesMat k`:
signals overflow `[true]` when `cap < (linSolMaxTimes A B).ncard`, and otherwise enumerates
`matPackMaxTimes W (decodeGlobalMaxTimes A B g)` for all `g < (linSolMaxTimes A B).ncard`. -/
lemma linSolPackBits_spec {k : ℕ} [NeZero k] (W cap : ℕ) (A B : MaxTimesMat k)
    (hA : ∀ i j : Fin k, (encodeBinaryNat (A i j : ℕ)).length ≤ W)
    (hB : ∀ i j : Fin k, (encodeBinaryNat (B i j : ℕ)).length ≤ W) :
    (cap < (linSolMaxTimes A B).ncard →
      linSolPackBits k ((W, cap), (matPackMaxTimes W A, matPackMaxTimes W B)) = [true]) ∧
    ((linSolMaxTimes A B).ncard ≤ cap →
      linSolPackBits k ((W, cap), (matPackMaxTimes W A, matPackMaxTimes W B)) =
        false :: ((List.range (linSolMaxTimes A B).ncard).flatMap fun g ↦
          matPackMaxTimes W (decodeGlobalMaxTimes A B g))) := by
  dsimp only [linSolPackBits]
  rw [cellReader_matPackMaxTimes W A hA, cellReader_matPackMaxTimes W B hB]
  have hcnt : linSolCountFn (fun i j ↦ (A i j : ℕ)) (fun i j ↦ (B i j : ℕ)) =
      (linSolMaxTimes A B).ncard := linSolCountMaxTimes_eq_ncard A B
  rw [hcnt]
  constructor
  · intro hlt; rw [ite_eq_left hlt]
  · intro hle
    rw [ite_eq_right (Nat.not_lt.mpr hle)]
    congr 1
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, List.range_add, List.flatMap_append, List.flatMap_map]
    have hfirst : ((List.range (linSolMaxTimes A B).ncard).flatMap fun g ↦
        if g < (linSolMaxTimes A B).ncard then
          matBitsPack W ((List.range (k ^ 2)).map fun r ↦
            if hr : r < k ^ 2 then
              max 1 (decodeGlobalEntryFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) g
                ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
                ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩)
            else 1)
        else []) =
        (List.range (linSolMaxTimes A B).ncard).flatMap fun g ↦
          matPackMaxTimes W (decodeGlobalMaxTimes A B g) := by
      refine List.flatMap_congr fun g hg ↦ ?_
      rw [ite_eq_left (List.mem_range.mp hg), matPackMaxTimes_eq_build]
      congr 1
      refine List.map_congr_left fun r hr ↦ ?_
      have hr2 := List.mem_range.mp hr
      rw [dite_eq_left hr2, dite_eq_left hr2]
      rfl
    have hrest : ((List.range d).flatMap fun x ↦
        if (linSolMaxTimes A B).ncard + x < (linSolMaxTimes A B).ncard then
          matBitsPack W ((List.range (k ^ 2)).map fun r ↦
            if hr : r < k ^ 2 then
              max 1 (decodeGlobalEntryFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ))
                ((linSolMaxTimes A B).ncard + x)
                ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
                ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩)
            else 1)
        else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro x _
      rw [ite_eq_right (by omega)]
    rw [hfirst, hrest, List.append_nil]

private lemma computableInPolyTime_cellReader (k : ℕ) (i j : Fin k) :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) encodeBinaryNat
      (fun q : ℕ × List Bool ↦ cellReader (k := k) q.1 q.2 i j) := by
  have hcell : ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      encodeBinaryNat (fun q : ℕ × List Bool ↦ matCellRead q.1 q.2 (i.1 * k + j.1)) :=
    ((gs_pfst.prodMk gs_psnd).prodMk (gs_pconst (i.1 * k + j.1))).comp
      computableInPolyTime_matCellRead
  exact gs_pbinMax (gs_pconst 1) hcell

/-- For any fixed dimension `k ≥ 1`, `linSolPackBits k` is computable in polynomial time when `W`
and `cap` are given in unary (`unaryUnit`) and the packed matrices `sA, sB` as bit lists (`id`). -/
theorem computableInPolyTime_linSolPackBits (k : ℕ) [NeZero k] :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit)
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (id : List Bool → List Bool)
      (linSolPackBits k) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit)
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
  let encG := encodeProdList enc unaryUnit
  have hW : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1) := gs_pfst.comp gs_pfst
  have hcap : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := gs_pfst.comp gs_psnd
  have hsA : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.2.1) :=
    gs_psnd.comp gs_pfst
  have hsB : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.2.2) :=
    gs_psnd.comp gs_psnd
  have ha : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ}
      (fq : γ → (ℕ × ℕ) × (List Bool × List Bool)),
      ComputableInPolyTime eg enc fq → ∀ i j : Fin k,
      ComputableInPolyTime eg encodeBinaryNat
        (fun x ↦ cellReader (k := k) (fq x).1.1 (fq x).2.1 i j) := fun fq hfq i j ↦
    ((hfq.comp hW).prodMk (hfq.comp hsA)).comp (computableInPolyTime_cellReader k i j)
  have hb : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ}
      (fq : γ → (ℕ × ℕ) × (List Bool × List Bool)),
      ComputableInPolyTime eg enc fq → ∀ i j : Fin k,
      ComputableInPolyTime eg encodeBinaryNat
        (fun x ↦ cellReader (k := k) (fq x).1.1 (fq x).2.2 i j) := fun fq hfq i j ↦
    ((hfq.comp hW).prodMk (hfq.comp hsB)).comp (computableInPolyTime_cellReader k i j)
  have hminNumDen : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ}
      (fq : γ → (ℕ × ℕ) × (List Bool × List Bool)),
      ComputableInPolyTime eg enc fq → ∀ i j : Fin k,
      ComputableInPolyTime eg encodeBinaryNat
        (fun x ↦ (minNumDenFn (cellReader (k := k) (fq x).1.1 (fq x).2.1)
          (cellReader (k := k) (fq x).1.1 (fq x).2.2) i j).1) ∧
      ComputableInPolyTime eg encodeBinaryNat
        (fun x ↦ (minNumDenFn (cellReader (k := k) (fq x).1.1 (fq x).2.1)
          (cellReader (k := k) (fq x).1.1 (fq x).2.2) i j).2) := by
    intro γ γΓ _ eg fq hfq i j
    have ha' := ha fq hfq
    have hb' := hb fq hfq
    have hfold : ∀ (ls : List (Fin k)),
        ComputableInPolyTime eg encodeBinaryNat (fun x ↦
          (ls.foldl (fun acc l ↦
            if cellReader (k := k) (fq x).1.1 (fq x).2.2 l j * acc.2 <
                acc.1 * cellReader (k := k) (fq x).1.1 (fq x).2.1 l i then
              (cellReader (k := k) (fq x).1.1 (fq x).2.2 l j,
               cellReader (k := k) (fq x).1.1 (fq x).2.1 l i)
            else acc)
            (cellReader (k := k) (fq x).1.1 (fq x).2.2 ⟨0, NeZero.pos k⟩ j,
             cellReader (k := k) (fq x).1.1 (fq x).2.1 ⟨0, NeZero.pos k⟩ i)).1) ∧
        ComputableInPolyTime eg encodeBinaryNat (fun x ↦
          (ls.foldl (fun acc l ↦
            if cellReader (k := k) (fq x).1.1 (fq x).2.2 l j * acc.2 <
                acc.1 * cellReader (k := k) (fq x).1.1 (fq x).2.1 l i then
              (cellReader (k := k) (fq x).1.1 (fq x).2.2 l j,
               cellReader (k := k) (fq x).1.1 (fq x).2.1 l i)
            else acc)
            (cellReader (k := k) (fq x).1.1 (fq x).2.2 ⟨0, NeZero.pos k⟩ j,
             cellReader (k := k) (fq x).1.1 (fq x).2.1 ⟨0, NeZero.pos k⟩ i)).2) := by
      intro ls
      induction ls using List.reverseRecOn with
      | nil => exact ⟨hb' ⟨0, NeZero.pos k⟩ j, ha' ⟨0, NeZero.pos k⟩ i⟩
      | append_singleton ls l ih =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hcond := gs_pbinLt (gs_pbinMul (hb' l j) ih.2) (gs_pbinMul ih.1 (ha' l i))
        refine ⟨(ComputableInPolyTime.ite hcond (hb' l j) ih.1).of_eq fun x ↦
            ite_decide_fst _ (_, _) _,
          (ComputableInPolyTime.ite hcond (ha' l i) ih.2).of_eq fun x ↦
            ite_decide_snd _ (_, _) _⟩
    exact hfold (List.finRange k)
  have huBox : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ}
      (fq : γ → (ℕ × ℕ) × (List Bool × List Bool)),
      ComputableInPolyTime eg enc fq → ∀ i j : Fin k,
      ComputableInPolyTime eg encodeBinaryNat
        (fun x ↦ uBoxFn (cellReader (k := k) (fq x).1.1 (fq x).2.1)
          (cellReader (k := k) (fq x).1.1 (fq x).2.2) i j) := fun fq hfq i j ↦
    gs_pbinDiv (hminNumDen fq hfq i j).1 (hminNumDen fq hfq i j).2
  have hcanTight : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ}
      (fq : γ → (ℕ × ℕ) × (List Bool × List Bool)),
      ComputableInPolyTime eg enc fq → ∀ i j : Fin k,
      ComputableInPolyTime eg encodeBool
        (fun x ↦ canTightFn (cellReader (k := k) (fq x).1.1 (fq x).2.1)
          (cellReader (k := k) (fq x).1.1 (fq x).2.2) i j) := fun fq hfq i j ↦
    gs_pbinEq (gs_pbinMod (hminNumDen fq hfq i j).1 (hminNumDen fq hfq i j).2) (gs_pconst 0)
  have hslackHi : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ}
      (fq : γ → (ℕ × ℕ) × (List Bool × List Bool)),
      ComputableInPolyTime eg enc fq → ∀ i j : Fin k,
      ComputableInPolyTime eg encodeBinaryNat
        (fun x ↦ slackHiFn (cellReader (k := k) (fq x).1.1 (fq x).2.1)
          (cellReader (k := k) (fq x).1.1 (fq x).2.2) i j) := fun fq hfq i j ↦
    ComputableInPolyTime.ite (hcanTight fq hfq i j)
      (gs_pbinSub (huBox fq hfq i j) (gs_pconst 1)) (huBox fq hfq i j)
  have hactive : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ}
      (fq : γ → (ℕ × ℕ) × (List Bool × List Bool)),
      ComputableInPolyTime eg enc fq → ∀ i j l : Fin k,
      ComputableInPolyTime eg encodeBool
        (fun x ↦ activeMaskFn (cellReader (k := k) (fq x).1.1 (fq x).2.1)
          (cellReader (k := k) (fq x).1.1 (fq x).2.2) i j l) := fun fq hfq i j l ↦
    gs_pbinEq (gs_pbinMul (hb fq hfq l j) (hminNumDen fq hfq i j).2)
      (gs_pbinMul (hminNumDen fq hfq i j).1 (ha fq hfq l i))
  have hisValid : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ}
      (fq : γ → (ℕ × ℕ) × (List Bool × List Bool)),
      ComputableInPolyTime eg enc fq → ∀ mask : ℕ,
      ComputableInPolyTime eg encodeBool
        (fun x ↦ isValidMaskFn (cellReader (k := k) (fq x).1.1 (fq x).2.1)
          (cellReader (k := k) (fq x).1.1 (fq x).2.2) mask) := by
    intro γ γΓ _ eg fq hfq mask
    refine (gs_pfoldAll _ (List.finRange k) fun i _ ↦
      gs_pfoldAll _ (List.finRange k) fun j _ ↦ ?_).and
      (gs_pfoldAll _ (List.finRange k) fun l _ ↦
        gs_pfoldAll _ (List.finRange k) fun j _ ↦
          gs_pfoldAny _ (List.finRange k) fun i _ ↦ ?_)
    · by_cases hm : maskMem mask i j = true
      · simp only [hm, ↓reduceIte]; exact hcanTight fq hfq i j
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact gs_pbinLe (gs_pconst 1) (hslackHi fq hfq i j)
    · by_cases hm : maskMem mask i j = true
      · simp only [hm, Bool.true_and]; exact hactive fq hfq i j l
      · simp only [hm, Bool.false_and]; exact gs_pconst false
  have hboxRad : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ}
      (fq : γ → (ℕ × ℕ) × (List Bool × List Bool)),
      ComputableInPolyTime eg enc fq → ∀ mask r : ℕ,
      ComputableInPolyTime eg encodeBinaryNat
        (fun x ↦ boxRadixFn (cellReader (k := k) (fq x).1.1 (fq x).2.1)
          (cellReader (k := k) (fq x).1.1 (fq x).2.2) mask r) := by
    intro γ γΓ _ eg fq hfq mask r
    simp only [boxRadixFn_def]
    by_cases hr : r < k ^ 2
    · simp only [hr, ↓reduceDIte]
      by_cases hm : maskMem mask ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
          ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩ = true
      · simp only [hm, ↓reduceIte]; exact gs_pconst 1
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact hslackHi fq hfq _ _
    · simp only [hr, ↓reduceDIte]; exact gs_pconst 1
  have hmaskCnt : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ}
      (fq : γ → (ℕ × ℕ) × (List Bool × List Bool)),
      ComputableInPolyTime eg enc fq → ∀ mask : ℕ,
      ComputableInPolyTime eg encodeBinaryNat
        (fun x ↦ maskCountFn (cellReader (k := k) (fq x).1.1 (fq x).2.1)
          (cellReader (k := k) (fq x).1.1 (fq x).2.2) mask) := fun fq hfq mask ↦
    ComputableInPolyTime.ite (hisValid fq hfq mask)
      (gs_pfoldProd _ (List.range (k ^ 2)) fun r _ ↦ hboxRad fq hfq mask r) (gs_pconst 0)
  have htot : ComputableInPolyTime enc encodeBinaryNat
      (fun q ↦ linSolCountFn (cellReader (k := k) q.1.1 q.2.1)
        (cellReader (k := k) q.1.1 q.2.2)) :=
    gs_pfoldSum _ (List.range (2 ^ (k ^ 2))) fun mask _ ↦
      hmaskCnt id (computableInPolyTime_id enc) mask
  have htotG : ComputableInPolyTime encG encodeBinaryNat
      (fun p : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ ↦
        linSolCountFn (cellReader (k := k) p.1.1.1 p.1.2.1)
          (cellReader (k := k) p.1.1.1 p.1.2.2)) := gs_pfst.comp htot
  have hdecodeCell : ∀ i j : Fin k, ComputableInPolyTime encG encodeBinaryNat
      (fun p : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ ↦
        max 1 (decodeGlobalEntryFn (cellReader (k := k) p.1.1.1 p.1.2.1)
          (cellReader (k := k) p.1.1.1 p.1.2.2) p.2 i j)) := by
    intro i j
    have hgBin : ComputableInPolyTime encG encodeBinaryNat
        (fun p : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ ↦ p.2) :=
      gs_psnd.comp computableInPolyTime_encodeBinaryNat_of_unary
    have hfold : ∀ ls : List ℕ, ComputableInPolyTime encG encodeBinaryNat
        (fun p : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ ↦
          ls.foldl (fun acc mask ↦
            let a := cellReader (k := k) p.1.1.1 p.1.2.1
            let b := cellReader (k := k) p.1.1.1 p.1.2.2
            let p0 := maskPrefixSumFn a b mask
            let cnt := maskCountFn a b mask
            if p0 ≤ p.2 ∧ p.2 < p0 + cnt then decodeMaskEntryFn a b mask (p.2 - p0) i j else acc)
            1) := by
      intro ls
      induction ls using List.reverseRecOn with
      | nil => exact gs_pconst 1
      | append_singleton ls mask ih =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hp0 : ComputableInPolyTime encG encodeBinaryNat
            (fun p : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ ↦
              maskPrefixSumFn (cellReader (k := k) p.1.1.1 p.1.2.1)
                (cellReader (k := k) p.1.1.1 p.1.2.2) mask) :=
          gs_pfoldSum _ (List.range mask) fun m _ ↦ hmaskCnt Prod.fst gs_pfst m
        have hcnt := hmaskCnt (eg := encG) Prod.fst gs_pfst mask
        have hcond := (gs_pbinLe hp0 hgBin).and (gs_pbinLt hgBin (gs_pbinAdd hp0 hcnt))
        have hdecMask : ComputableInPolyTime encG encodeBinaryNat
            (fun p : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ ↦
              decodeMaskEntryFn (cellReader (k := k) p.1.1.1 p.1.2.1)
                (cellReader (k := k) p.1.1.1 p.1.2.2) mask
                (p.2 - maskPrefixSumFn (cellReader (k := k) p.1.1.1 p.1.2.1)
                  (cellReader (k := k) p.1.1.1 p.1.2.2) mask) i j) := by
          simp only [decodeMaskEntryFn_def]
          by_cases hm : maskMem mask i j = true
          · simp only [hm, ↓reduceIte]; exact huBox Prod.fst gs_pfst i j
          · simp only [hm, Bool.false_eq_true, ↓reduceIte]
            have hstride : ComputableInPolyTime encG encodeBinaryNat
                (fun p : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ ↦
                  ((List.range (i.1 * k + j.1)).map
                    (boxRadixFn (cellReader (k := k) p.1.1.1 p.1.2.1)
                      (cellReader (k := k) p.1.1.1 p.1.2.2) mask)).prod) :=
              gs_pfoldProd _ (List.range (i.1 * k + j.1)) fun q _ ↦
                hboxRad Prod.fst gs_pfst mask q
            exact gs_pbinAdd (gs_pconst 1)
              (gs_pbinMod (gs_pbinDiv (gs_pbinSub hgBin hp0) hstride)
                (hslackHi Prod.fst gs_pfst i j))
        exact (ComputableInPolyTime.ite hcond hdecMask ih).of_eq fun p ↦
          ite_and_decide_eq _ _ _ _
    exact gs_pbinMax (gs_pconst 1) (hfold (List.range (2 ^ (k ^ 2))))
  have hcellAtR : ComputableInPolyTime (encodeProdList encG unaryUnit) encodeBinaryNat
      (fun w : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ ↦
        if hr : w.2 < k ^ 2 then
          let qi : Fin k := ⟨w.2 / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
          let qj : Fin k := ⟨w.2 % k, Nat.mod_lt w.2 (NeZero.pos k)⟩
          max 1 (decodeGlobalEntryFn (cellReader (k := k) w.1.1.1.1 w.1.1.2.1)
            (cellReader (k := k) w.1.1.1.1 w.1.1.2.2) w.1.2 qi qj)
        else 1) := by
    have hfin : ∀ ls : List (Fin k × Fin k),
        ComputableInPolyTime (encodeProdList encG unaryUnit) encodeBinaryNat
          (fun w : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ ↦
            ls.foldl (fun acc ij ↦
              if w.2 = ij.1.1 * k + ij.2.1 then
                max 1 (decodeGlobalEntryFn (cellReader (k := k) w.1.1.1.1 w.1.1.2.1)
                  (cellReader (k := k) w.1.1.1.1 w.1.1.2.2) w.1.2 ij.1 ij.2)
              else acc) 1) := by
      intro ls
      induction ls using List.reverseRecOn with
      | nil => exact gs_pconst 1
      | append_singleton ls ij ih =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact (ComputableInPolyTime.ite
          (gs_peq gs_psnd (gs_pconst (ij.1.1 * k + ij.2.1)))
          (gs_pfst.comp (hdecodeCell ij.1 ij.2)) ih).of_eq fun w ↦
            ite_decide_eq _ _ _
    refine (hfin (List.finRange k ×ˢ List.finRange k)).of_eq fun ⟨p, r⟩ ↦ ?_
    dsimp only
    let f (ij : Fin k × Fin k) : ℕ :=
      max 1 (decodeGlobalEntryFn (cellReader (k := k) p.1.1.1 p.1.2.1)
        (cellReader (k := k) p.1.1.1 p.1.2.2) p.2 ij.1 ij.2)
    have hfold_spec : ∀ (ls : List (Fin k × Fin k)) (init : ℕ), ls.Nodup →
        (ls.foldl (fun acc ij ↦ if r = ij.1.1 * k + ij.2.1 then f ij else acc) init) =
        if h : ∃ ij ∈ ls, r = ij.1.1 * k + ij.2.1 then f h.choose else init := by
      intro ls
      induction ls using List.reverseRecOn with
      | nil => intro init _; simp
      | append_singleton ls ij ih =>
        intro init hnd
        rw [List.nodup_append] at hnd
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hcur : r = ij.1.1 * k + ij.2.1
        · have hex : ∃ q ∈ ls ++ [ij], r = q.1.1 * k + q.2.1 := ⟨ij, by simp, hcur⟩
          have hch : hex.choose = ij := by
            have hc := hex.choose_spec
            rcases List.mem_append.mp hc.1 with hls | heq
            · exfalso
              have hinj : hex.choose.1.1 * k + hex.choose.2.1 = ij.1.1 * k + ij.2.1 :=
                hc.2.symm.trans hcur
              have h1 : hex.choose.1.1 = ij.1.1 := by
                have := congrArg (· / k) hinj
                rw [add_mul_div_of_lt hex.choose.2.2, add_mul_div_of_lt ij.2.2] at this
                exact this
              have h2 : hex.choose.2.1 = ij.2.1 := by
                have := congrArg (· % k) hinj
                rw [add_mul_mod_of_lt hex.choose.2.2, add_mul_mod_of_lt ij.2.2] at this
                exact this
              have heq2 : hex.choose = ij := Prod.ext (Fin.ext h1) (Fin.ext h2)
              rw [heq2] at hls
              exact hnd.2.2 ij hls ij (List.mem_singleton_self _) rfl
            · exact List.mem_singleton.mp heq
          rw [ite_eq_left hcur, dite_eq_left hex, hch]
        · rw [ite_eq_right hcur, ih init hnd.1]
          by_cases hex : ∃ q ∈ ls, r = q.1.1 * k + q.2.1
          · have hex2 : ∃ q ∈ ls ++ [ij], r = q.1.1 * k + q.2.1 :=
              ⟨hex.choose, List.mem_append_left _ hex.choose_spec.1, hex.choose_spec.2⟩
            rw [dite_eq_left hex, dite_eq_left hex2]
            congr 1
            have hc := hex2.choose_spec
            have hinj : hex2.choose.1.1 * k + hex2.choose.2.1 =
                hex.choose.1.1 * k + hex.choose.2.1 :=
              hc.2.symm.trans hex.choose_spec.2
            have h1 : hex2.choose.1.1 = hex.choose.1.1 := by
              have := congrArg (· / k) hinj
              rw [add_mul_div_of_lt hex2.choose.2.2, add_mul_div_of_lt hex.choose.2.2] at this
              exact this
            have h2 : hex2.choose.2.1 = hex.choose.2.1 := by
              have := congrArg (· % k) hinj
              rw [add_mul_mod_of_lt hex2.choose.2.2, add_mul_mod_of_lt hex.choose.2.2] at this
              exact this
            exact (Prod.ext (Fin.ext h1) (Fin.ext h2)).symm
          · have hnot : ¬ ∃ q ∈ ls ++ [ij], r = q.1.1 * k + q.2.1 := by
              rintro ⟨q, hq, hr⟩
              rcases List.mem_append.mp hq with hq | hq
              · exact hex ⟨q, hq, hr⟩
              · rw [List.mem_singleton.mp hq] at hr; exact hcur hr
            rw [dite_eq_right hex, dite_eq_right hnot]
    change List.foldl (fun acc ij ↦ if r = ij.1.1 * k + ij.2.1 then f ij else acc) 1
      (List.finRange k ×ˢ List.finRange k) = _
    rw [hfold_spec _ 1 ((List.nodup_finRange k).product (List.nodup_finRange k))]
    by_cases hr : r < k ^ 2
    · let qi : Fin k := ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
      let qj : Fin k := ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩
      have hex : ∃ ij ∈ List.finRange k ×ˢ List.finRange k, r = ij.1.1 * k + ij.2.1 :=
        ⟨(qi, qj), List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩,
          (Nat.div_add_mod' r k).symm⟩
      rw [dite_eq_left hex, dite_eq_left hr]
      have hc := hex.choose_spec.2
      have h1 : hex.choose.1 = qi := Fin.ext (by
        have := congrArg (· / k) hc
        rw [add_mul_div_of_lt hex.choose.2.2] at this
        exact this.symm)
      have h2 : hex.choose.2 = qj := Fin.ext (by
        have := congrArg (· % k) hc
        rw [add_mul_mod_of_lt hex.choose.2.2] at this
        exact this.symm)
      have heq : hex.choose = (qi, qj) := Prod.ext h1 h2
      rw [heq]
    · have hnot : ¬ ∃ ij ∈ List.finRange k ×ˢ List.finRange k, r = ij.1.1 * k + ij.2.1 :=
        fun ⟨ij, _, heq⟩ ↦ hr (heq ▸ flat_idx_lt_sq ij.1 ij.2)
      rw [dite_eq_right hnot, dite_eq_right hr]
  have hpackG : ComputableInPolyTime encG (id : List Bool → List Bool)
      (fun p : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ ↦
        matBitsPack p.1.1.1 ((List.range (k ^ 2)).map fun r ↦
          if hr : r < k ^ 2 then
            let qi : Fin k := ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
            let qj : Fin k := ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩
            max 1 (decodeGlobalEntryFn (cellReader (k := k) p.1.1.1 p.1.2.1)
              (cellReader (k := k) p.1.1.1 p.1.2.2) p.2 qi qj)
          else 1)) :=
    computableInPolyTime_buildMatBitsPack (k ^ 2) (gs_pfst.comp hW) hcellAtR
  have hchunk : ComputableInPolyTime encG (id : List Bool → List Bool)
      (fun p : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ ↦
        if p.2 < linSolCountFn (cellReader (k := k) p.1.1.1 p.1.2.1)
            (cellReader (k := k) p.1.1.1 p.1.2.2) then
          matBitsPack p.1.1.1 ((List.range (k ^ 2)).map fun r ↦
            if hr : r < k ^ 2 then
              let qi : Fin k := ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
              let qj : Fin k := ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩
              max 1 (decodeGlobalEntryFn (cellReader (k := k) p.1.1.1 p.1.2.1)
                (cellReader (k := k) p.1.1.1 p.1.2.2) p.2 qi qj)
            else 1)
        else []) :=
    (ComputableInPolyTime.ite
      (gs_pbinLt (gs_psnd.comp computableInPolyTime_encodeBinaryNat_of_unary) htotG)
      hpackG (gs_pconst [])).of_eq fun p ↦ ite_decide_eq _ _ _
  have hflat := hcap.build_flatMap_bool hchunk
  have hbranch2 := ((gs_pconst false).prodMk hflat).comp computableInPolyTime_list_cons
  have hcond := gs_pbinLt (hcap.comp computableInPolyTime_encodeBinaryNat_of_unary) htot
  exact (ComputableInPolyTime.ite hcond (gs_pconst [true]) hbranch2).of_eq fun q ↦
    ite_decide_eq _ _ _

end Papers.arxiv_2503_09983
