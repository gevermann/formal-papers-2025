module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09832.GraphCodingGeometry
public import Mathlib.Computability.Primrec.List

/-!
# Rigid Graph Coding: Computability and Domain Turing Operators

This module completes the rigid graph coding construction begun in `GraphCodingBase` and
`GraphCodingGeometry`, proving that the class `AllGraphs` of all countable simple graphs is on
top for effective bi-interpretability (`allGraphs_onTopCBF`), infinitary bi-interpretability
(`allGraphs_onTopBBF`), and Borel reducibility (`allGraphs_onTopBorel`).
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory SimpleGraph TauCeti
open TauCeti.RelationalConfiguration
open scoped Pointwise

namespace Papers.arxiv_2512_09832

section CodingComputability

/-! ### 1. Primitive-recursive helpers for slot arithmetic and adjacency -/

private theorem primrec_natPair : Primrec (fun p : ℕ × ℕ => Nat.pair p.1 p.2) :=
  Primrec.encode.of_eq fun _ => rfl

theorem primrec_unpairL : Primrec (fun n : ℕ => n.unpair.1) :=
  Primrec.fst.comp Primrec.unpair

theorem primrec_unpairR : Primrec (fun n : ℕ => n.unpair.2) :=
  Primrec.snd.comp Primrec.unpair

theorem primrec_getD : Primrec (fun p : List ℕ × ℕ => p.1.getD p.2 0) :=
  (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const 0)).of_eq fun p => by simp [List.getD_eq_getElem?_getD]

theorem primrec_decide_eq {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => decide (f a = g a)) :=
  (Primrec.ite (PrimrecRel.comp Primrec.eq hf hg) (.const true) (.const false)).of_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

theorem primrec_decide_ne {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => decide (f a ≠ g a)) :=
  (Primrec.not.comp (primrec_decide_eq hf hg)).of_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

private theorem primrec_decide_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => decide (f a < g a)) :=
  (Primrec.ite (PrimrecRel.comp Primrec.nat_lt hf hg) (.const true) (.const false)).of_eq
    fun a => by by_cases h : f a < g a <;> simp [h]

private theorem primrec_decide_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => decide (f a ≤ g a)) :=
  (Primrec.ite (PrimrecRel.comp Primrec.nat_le hf hg) (.const true) (.const false)).of_eq
    fun a => by by_cases h : f a ≤ g a <;> simp [h]

/-- Bounded universal quantifier over `i < n`. -/
@[expose] def allBelow (n : ℕ) (P : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allBelow k P && P k

theorem allBelow_eq_true_iff (n : ℕ) (P : ℕ → Bool) :
    allBelow n P = true ↔ ∀ i < n, P i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hik : i < k
      · exact h1 i hik
      · have : i = k := by omega
        subst this; exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

theorem primrec_allBelow {α : Type*} [Primcodable α] {n : α → ℕ} {P : α × ℕ → Bool}
    (hn : Primrec n) (hP : Primrec P) :
    Primrec (fun a => allBelow (n a) (fun i => P (a, i))) := by
  have hstep : Primrec (fun p : α × ℕ × Bool => p.2.2 && P (p.1, p.2.1)) :=
    Primrec.and.comp (Primrec.snd.comp Primrec.snd)
      (hP.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
  have hrec := Primrec.nat_rec' hn (.const true) hstep.to₂
  refine hrec.of_eq fun a => ?_
  generalize n a = m
  induction m with
  | zero => rfl
  | succ k ih => simp [allBelow, ih]

/-- Maximum element of a list of natural numbers (`0` if empty), defined via bounded `Nat.rec`. -/
@[expose] def listMaxAux (l : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (listMaxAux l k) (l.getD k 0)

/-- Maximum element of a list of natural numbers (`0` if empty). -/
@[expose] def listMax (l : List ℕ) : ℕ := listMaxAux l l.length

private theorem getD_le_listMaxAux (l : List ℕ) (n i : ℕ) (hi : i < n) :
    l.getD i 0 ≤ listMaxAux l n := by
  induction n with
  | zero => omega
  | succ k ih =>
    dsimp only [listMaxAux]
    by_cases hik : i < k
    · exact (ih hik).trans (le_max_left _ _)
    · have : i = k := by omega
      subst this; exact le_max_right _ _

theorem getElem_le_listMax (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l[i]'hi ≤ listMax l := by
  have h := getD_le_listMaxAux l l.length i hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h

theorem primrec_listMax : Primrec listMax := by
  have hstep : Primrec (fun p : List ℕ × ℕ × ℕ => max p.2.2 (p.1.getD p.2.1 0)) :=
    Primrec.nat_max.comp (Primrec.snd.comp Primrec.snd)
      (primrec_getD.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
  exact (Primrec.nat_rec' Primrec.list_length (.const 0) hstep.to₂).of_eq fun l => by
    dsimp only [listMax]
    generalize l.length = n
    induction n with
    | zero => rfl
    | succ k ih => dsimp only [listMaxAux]; rw [ih]

/-- Boolean nodup test on `List ℕ`. -/
@[expose] def listNodupBool (l : List ℕ) : Bool :=
  allBelow l.length fun i =>
    allBelow i fun j => decide (l.getD j 0 ≠ l.getD i 0)

theorem listNodupBool_eq_true_iff (l : List ℕ) :
    listNodupBool l = true ↔ l.Nodup := by
  simp only [listNodupBool, allBelow_eq_true_iff, decide_eq_true_eq]
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hneq := h j.1 j.2 i.1 hlt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
        List.getElem?_eq_getElem j.2, Option.getD_some] at hneq
      exact hneq hij
    · have hneq := h i.1 i.2 j.1 hgt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
        List.getElem?_eq_getElem j.2, Option.getD_some] at hneq
      exact hneq hij.symm
  · intro hinj i hi j hj heq
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < l.length),
      List.getElem?_eq_getElem hi, Option.getD_some] at heq
    have := congrArg Fin.val (hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i, hi⟩) heq)
    simp only at this; omega

theorem primrec_listNodupBool : Primrec listNodupBool := by
  have hinner : Primrec (fun p : (List ℕ × ℕ) × ℕ =>
      decide (p.1.1.getD p.2 0 ≠ p.1.1.getD p.1.2 0)) :=
    primrec_decide_ne
      (primrec_getD.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (primrec_getD.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst)))
  have hmid : Primrec (fun p : List ℕ × ℕ =>
      allBelow p.2 fun j => decide (p.1.getD j 0 ≠ p.1.getD p.2 0)) :=
    primrec_allBelow Primrec.snd hinner
  exact primrec_allBelow Primrec.list_length hmid

/-- Number-level versions of slot accessors, matching `slotDecode`. -/
@[expose] def slotTupN (s : ℕ) : List ℕ :=
  if s % 2 = 0 then [(s / 2).unpair.2]
  else (s / 2).unpair.2.unpair.1 :: Denumerable.ofNat (List ℕ) (s / 2).unpair.2.unpair.2

theorem slotTupN_eq (s : ℕ) : slotTupN s = slotTup (slotDecode s) := by
  rw [slotDecode_eq]; dsimp only [slotTupN]; split_ifs <;> rfl

theorem primrec_slotTupN : Primrec slotTupN := by
  have hmod : PrimrecPred (fun s : ℕ => s % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (.const 2)) (.const 0)
  have hdiv : Primrec (fun s : ℕ => s / 2) := Primrec.nat_div.comp Primrec.id (.const 2)
  have hp2 : Primrec (fun s : ℕ => (s / 2).unpair.2) := primrec_unpairR.comp hdiv
  have hthen : Primrec (fun s : ℕ => [(s / 2).unpair.2]) :=
    Primrec.list_cons.comp hp2 (.const [])
  have helse : Primrec (fun s : ℕ =>
      (s / 2).unpair.2.unpair.1 :: Denumerable.ofNat (List ℕ) (s / 2).unpair.2.unpair.2) :=
    Primrec.list_cons.comp (primrec_unpairL.comp hp2)
      ((Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp hp2))
  exact Primrec.ite hmod hthen helse

/-- Number of domain vertices referenced by encoded slot `s`. -/
@[expose] def slotMN (s : ℕ) : ℕ := (slotTupN s).length

theorem slotMN_eq_length (s : ℕ) : slotMN s = (slotTupN s).length := rfl

theorem slotMN_eq (s : ℕ) : slotMN s = slotM (slotDecode s) := by
  simp [slotMN, slotM_eq, slotTupN_eq]

theorem primrec_slotMN : Primrec slotMN :=
  Primrec.list_length.comp primrec_slotTupN

/-- Gadget parameter `k` associated with encoded slot `s`. -/
@[expose] def slotKN (s : ℕ) : ℕ :=
  if s % 2 = 0 then 2 * Nat.pair (s / 2).unpair.1 0 + 2
  else 2 * Nat.pair (s / 2).unpair.1
    ((Denumerable.ofNat (List ℕ) (s / 2).unpair.2.unpair.2).length + 1) + 2

theorem slotKN_eq (s : ℕ) : slotKN s = slotK (slotDecode s) := by
  rw [slotDecode_eq]; dsimp only [slotKN]; split_ifs <;> rfl

theorem primrec_slotKN : Primrec slotKN := by
  have hmod : PrimrecPred (fun s : ℕ => s % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (.const 2)) (.const 0)
  have hdiv : Primrec (fun s : ℕ => s / 2) := Primrec.nat_div.comp Primrec.id (.const 2)
  have hp1 : Primrec (fun s : ℕ => (s / 2).unpair.1) := primrec_unpairL.comp hdiv
  have hp2 : Primrec (fun s : ℕ => (s / 2).unpair.2) := primrec_unpairR.comp hdiv
  have hlen : Primrec (fun s : ℕ =>
      (Denumerable.ofNat (List ℕ) (s / 2).unpair.2.unpair.2).length + 1) :=
    Primrec.succ.comp (Primrec.list_length.comp
      ((Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp hp2)))
  have hthen : Primrec (fun s : ℕ => 2 * Nat.pair (s / 2).unpair.1 0 + 2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_natPair.comp (Primrec.pair hp1 (.const 0)))) (.const 2)
  have helse : Primrec (fun s : ℕ => 2 * Nat.pair (s / 2).unpair.1
      ((Denumerable.ofNat (List ℕ) (s / 2).unpair.2.unpair.2).length + 1) + 2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_natPair.comp (Primrec.pair hp1 hlen))) (.const 2)
  exact Primrec.ite hmod hthen helse

private def slotQueryN (s : ℕ) : ℕ :=
  if s % 2 = 0 then Nat.pair (s / 2).unpair.1 (Encodable.encode ([] : List ℕ))
  else Nat.pair (s / 2).unpair.1 (Encodable.encode (slotTupN s))

private theorem slotQueryN_eq (s : ℕ) : slotQueryN s = slotQuery (slotDecode s) := by
  rw [slotDecode_eq]
  dsimp only [slotQueryN, slotTupN]
  split_ifs with h
  · rw [show (s / 2).unpair = ((s / 2).unpair.1, (s / 2).unpair.2) from rfl, slotQuery_inl]
  · simp [slotQuery_inr]

private theorem primrec_slotQueryN : Primrec slotQueryN := by
  have hmod : PrimrecPred (fun s : ℕ => s % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (.const 2)) (.const 0)
  have hdiv : Primrec (fun s : ℕ => s / 2) := Primrec.nat_div.comp Primrec.id (.const 2)
  have hp1 : Primrec (fun s : ℕ => (s / 2).unpair.1) := primrec_unpairL.comp hdiv
  have hthen : Primrec (fun s : ℕ => Nat.pair (s / 2).unpair.1 (Encodable.encode ([] : List ℕ))) :=
    primrec_natPair.comp (Primrec.pair hp1 (.const _))
  have helse : Primrec (fun s : ℕ => Nat.pair (s / 2).unpair.1 (Encodable.encode (slotTupN s))) :=
    primrec_natPair.comp (Primrec.pair hp1 (Primrec.encode.comp primrec_slotTupN))
  exact Primrec.ite hmod hthen helse

/-- Number of auxiliary vertices in the gadget for encoded slot `s`. -/
@[expose] def slotSizeN (s : ℕ) : ℕ := 2 * slotMN s + 2 * slotKN s + 7

theorem slotSizeN_formula (s : ℕ) : slotSizeN s = 2 * slotMN s + 2 * slotKN s + 7 := rfl

theorem slotSizeN_eq (s : ℕ) : slotSizeN s = slotSize (slotDecode s) := by
  simp [slotSizeN, slotSize_eq, slotMN_eq, slotKN_eq]

theorem primrec_slotSizeN : Primrec slotSizeN :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (.const 2) primrec_slotMN)
      (Primrec.nat_mul.comp (.const 2) primrec_slotKN))
    (.const 7)

theorem primrec_cumSize : Primrec cumSize := by
  have hstep : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2 + slotSizeN p.2.1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (primrec_slotSizeN.comp (Primrec.fst.comp Primrec.snd))
  exact (Primrec.nat_rec' Primrec.id (.const 0) hstep.to₂).of_eq fun s => by
    induction s with
    | zero => rfl
    | succ k ih =>
      dsimp only [id_eq] at ih ⊢
      rw [cumSize_succ, ih, slotSizeN_eq]

private theorem primrec_gadFindSlotAux : Primrec (fun p : ℕ × ℕ => gadFindSlotAux p.1 p.2) := by
  have hstep : Primrec (fun q : ℕ × ℕ × ℕ =>
      if q.1 < cumSize (q.2.1 + 1) then q.2.2 else q.2.1 + 1) :=
    Primrec.ite
      (PrimrecRel.comp Primrec.nat_lt Primrec.fst
        (primrec_cumSize.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
  have hrec := Primrec.nat_rec' Primrec.fst (.const 0)
    (hstep.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  refine hrec.of_eq fun ⟨k, q⟩ => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp [gadFindSlotAux_succ, ih]

theorem primrec_gadFindSlot : Primrec gadFindSlot :=
  primrec_gadFindSlotAux.comp (Primrec.pair Primrec.id Primrec.id)

/-- Boolean decidable version of `localAdjDir`. -/
@[expose] def localAdjDirBool (m k : ℕ) (b : Bool) (i j : ℕ) : Bool :=
  (decide (i < m) && decide (j = i + m)) ||
  (decide (m ≤ i) && decide (i + 1 < 2 * m) && decide (j = i + 1)) ||
  (decide (i = m) && decide (j = 2 * m)) ||
  (decide (2 * m ≤ i) && decide (i < 2 * m + k) && decide (j = i + 1)) ||
  (decide (2 * m ≤ i) && decide (i < 2 * m + k) && decide (j = i + k + 1)) ||
  (decide (2 * m + 1 ≤ i) && decide (i ≤ 2 * m + k) && decide (j = i + k)) ||
  (decide (i = 2 * m + k) &&
    (decide (j = 2 * m + 2 * k + 1) || decide (j = 2 * m + 2 * k + 2))) ||
  (decide (i = 2 * m + 2 * k + 1) &&
    (decide (j = 2 * m + 2 * k + 2) || decide (j = 2 * m + 2 * k + 3) ||
     decide (j = 2 * m + 2 * k + 4))) ||
  (decide (i = 2 * m + 2 * k + 2) && decide (j = 2 * m + 2 * k + 3)) ||
  (decide (i = 2 * m + 2 * k + 3) &&
    (decide (j = 2 * m + 2 * k + 4) || decide (j = 2 * m + 2 * k + 5))) ||
  (decide (i = 2 * m + 2 * k + 4) &&
    (decide (j = 2 * m + 2 * k + 5) || decide (j = 2 * m + 2 * k + 6))) ||
  (decide (i = 2 * m + 2 * k + 5) && decide (j = 2 * m + 2 * k + 6)) ||
  (b && decide (i = 2 * m + 2 * k + 2) && decide (j = 2 * m + 2 * k + 6))

private theorem localAdjDirBool_eq_true_iff (m k : ℕ) (b : Bool) (i j : ℕ) :
    localAdjDirBool m k b i j = true ↔ localAdjDir m k b i j := by
  simp only [localAdjDirBool, localAdjDir_iff, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h
    simp only [or_assoc] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr (.inl ⟨h.1.1, h.1.2, h.2⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl ⟨i - 2 * m, by omega, by omega, by omega⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨i - 2 * m, by omega, .inl (by omega), by omega⟩))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨i - (2 * m + 1), by omega, .inr (by omega), by omega⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · rcases h.2 with h2 | h2 | h2
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h.1, .inl h2⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h.1, .inr (.inl h2)⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h.1, .inr (.inr h2)⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨h.1.1, h.1.2, h.2⟩))))))))))
  · intro h
    simp only [or_assoc]
    rcases h with h | h | h | ⟨r, hr, hi, hj⟩ | ⟨r, hr, hi, hj⟩ |
      h | ⟨hi, hj⟩ | h | h | h | h | ⟨hb, hi, hj⟩
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr (.inl ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl ⟨⟨by omega, by omega⟩, by omega⟩)))
    · rcases hi with hi | hi
      · exact .inr (.inr (.inr (.inr (.inl ⟨⟨by omega, by omega⟩, by omega⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨⟨by omega, by omega⟩, by omega⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · rcases hj with hj | hj | hj
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hi, .inl hj⟩)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hi, .inr (.inl hj)⟩)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hi, .inr (.inr hj)⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨⟨hb, hi⟩, hj⟩)))))))))))

/-- Boolean decidable version of `localAdj`. -/
@[expose] def localAdjBool (m k : ℕ) (b : Bool) (i j : ℕ) : Bool :=
  localAdjDirBool m k b i j || localAdjDirBool m k b j i

theorem localAdjBool_eq_true_iff (m k : ℕ) (b : Bool) (i j : ℕ) :
    localAdjBool m k b i j = true ↔ localAdj m k b i j := by
  simp [localAdjBool, localAdj_iff, localAdjDirBool_eq_true_iff]

private theorem primrec_localAdjDirBool :
    Primrec (fun p : (ℕ × ℕ × Bool) × (ℕ × ℕ) =>
      localAdjDirBool p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let pm : Primrec (fun p : (ℕ × ℕ × Bool) × (ℕ × ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  let pk : Primrec (fun p : (ℕ × ℕ × Bool) × (ℕ × ℕ) => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  let pb : Primrec (fun p : (ℕ × ℕ × Bool) × (ℕ × ℕ) => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  let pi : Primrec (fun p : (ℕ × ℕ × Bool) × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  let pj : Primrec (fun p : (ℕ × ℕ × Bool) × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  let p2m := Primrec.nat_mul.comp (.const 2) pm
  let p2mk := Primrec.nat_add.comp p2m pk
  let p2m2k := Primrec.nat_add.comp p2m (Primrec.nat_mul.comp (.const 2) pk)
  let c1 := Primrec.and.comp (primrec_decide_lt pi pm)
    (primrec_decide_eq pj (Primrec.nat_add.comp pi pm))
  let c2 := Primrec.and.comp
    (Primrec.and.comp (primrec_decide_le pm pi) (primrec_decide_lt (Primrec.succ.comp pi) p2m))
    (primrec_decide_eq pj (Primrec.succ.comp pi))
  let c3 := Primrec.and.comp (primrec_decide_eq pi pm) (primrec_decide_eq pj p2m)
  let c4 := Primrec.and.comp
    (Primrec.and.comp (primrec_decide_le p2m pi) (primrec_decide_lt pi p2mk))
    (primrec_decide_eq pj (Primrec.succ.comp pi))
  let c5 := Primrec.and.comp
    (Primrec.and.comp (primrec_decide_le p2m pi) (primrec_decide_lt pi p2mk))
    (primrec_decide_eq pj (Primrec.succ.comp (Primrec.nat_add.comp pi pk)))
  let c6 := Primrec.and.comp
    (Primrec.and.comp (primrec_decide_le (Primrec.succ.comp p2m) pi) (primrec_decide_le pi p2mk))
    (primrec_decide_eq pj (Primrec.nat_add.comp pi pk))
  let pe (r : ℕ) := Primrec.nat_add.comp p2m2k (.const r)
  let c7 := Primrec.and.comp (primrec_decide_eq pi p2mk)
    (Primrec.or.comp (primrec_decide_eq pj (pe 1)) (primrec_decide_eq pj (pe 2)))
  let c8 := Primrec.and.comp (primrec_decide_eq pi (pe 1))
    (Primrec.or.comp (Primrec.or.comp (primrec_decide_eq pj (pe 2)) (primrec_decide_eq pj (pe 3)))
      (primrec_decide_eq pj (pe 4)))
  let c9 := Primrec.and.comp (primrec_decide_eq pi (pe 2)) (primrec_decide_eq pj (pe 3))
  let c10 := Primrec.and.comp (primrec_decide_eq pi (pe 3))
    (Primrec.or.comp (primrec_decide_eq pj (pe 4)) (primrec_decide_eq pj (pe 5)))
  let c11 := Primrec.and.comp (primrec_decide_eq pi (pe 4))
    (Primrec.or.comp (primrec_decide_eq pj (pe 5)) (primrec_decide_eq pj (pe 6)))
  let c12 := Primrec.and.comp (primrec_decide_eq pi (pe 5)) (primrec_decide_eq pj (pe 6))
  let c13 := Primrec.and.comp (Primrec.and.comp pb (primrec_decide_eq pi (pe 2)))
    (primrec_decide_eq pj (pe 6))
  exact Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
    (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
      (Primrec.or.comp (Primrec.or.comp c1 c2) c3) c4) c5) c6) c7) c8) c9) c10) c11) c12) c13

theorem primrec_localAdjBool :
    Primrec (fun p : (ℕ × ℕ × Bool) × (ℕ × ℕ) =>
      localAdjBool p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) :=
  Primrec.or.comp primrec_localAdjDirBool
    (primrec_localAdjDirBool.comp (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))))

/-! ### 2. Computability of `F.obj` (`codeGraphConfig`) and `F.map` (`mapCodePerm`) -/

/-- Decidable check for `codeAdj` on natural-number vertex codes `(u, v)` given an oracle prefix. -/
private def codeAdjNatBool (u v : ℕ) (pref : List ℕ) : Bool :=
  if u % 2 = 0 then
    if v % 2 = 0 then false
    else
      let s := gadFindSlot (v / 2)
      let i := v / 2 - cumSize s
      decide (i < slotMN s) && decide ((slotTupN s).getD i 0 = u / 2)
  else
    if v % 2 = 0 then
      let s := gadFindSlot (u / 2)
      let i := u / 2 - cumSize s
      decide (i < slotMN s) && decide ((slotTupN s).getD i 0 = v / 2)
    else
      let su := gadFindSlot (u / 2)
      let sv := gadFindSlot (v / 2)
      decide (su = sv) &&
        localAdjBool (slotMN su) (slotKN su) (decide (pref.getD (slotQueryN su) 0 ≠ 0))
          (u / 2 - cumSize su) (v / 2 - cumSize sv)

private theorem codeAdjNatBool_eq_true_iff (O : ℕ → ℕ) (u v B : ℕ)
    (hB : slotQueryN (gadFindSlot (u / 2)) < B) :
    codeAdjNatBool u v ((List.range B).map O) = true ↔
      (codeGraphConfig O).eval (adjAtom u v) = true := by
  rw [codeGraphConfig_adj_iff]
  dsimp only [codeAdjNatBool]
  by_cases hu : u % 2 = 0
  · simp only [hu, ↓reduceIte]
    have hcu : codeVertexEquiv.symm u = .dom (u / 2) := by
      have : u = 2 * (u / 2) := by omega
      conv_lhs => rw [this]; rw [codeVertexEquiv_symm_even]
    by_cases hv : v % 2 = 0
    · simp only [hv, ↓reduceIte]
      have hcv : codeVertexEquiv.symm v = .dom (v / 2) := by
        have : v = 2 * (v / 2) := by omega
        conv_lhs => rw [this]; rw [codeVertexEquiv_symm_even]
      simp [hcu, hcv, codeAdj_dom_dom]
    · simp only [hv, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      have hcv : codeVertexEquiv.symm v =
          .gad (slotDecode (gadFindSlot (v / 2)))
            ⟨v / 2 - cumSize (gadFindSlot (v / 2)), by
              have ⟨h1, h2⟩ := gadFindSlot_spec (v / 2)
              rw [cumSize_succ] at h2; omega⟩ := by
        change (if v % 2 = 0 then _ else _) = _; simp [hv]
      rw [hcu, hcv]
      simp only [codeAdj_dom_gad, slotMN_eq, slotTupN_eq]
      constructor
      · rintro ⟨hlt, heq⟩
        refine ⟨hlt, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at heq
        rw [List.getElem?_eq_getElem hlt, heq]
      · rintro ⟨hlt, hget⟩
        refine ⟨hlt, ?_⟩
        rw [List.getElem?_eq_getElem hlt] at hget
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact Option.some.inj hget
  · simp only [hu, ↓reduceIte]
    have hcu : codeVertexEquiv.symm u =
        .gad (slotDecode (gadFindSlot (u / 2)))
          ⟨u / 2 - cumSize (gadFindSlot (u / 2)), by
            have ⟨h1, h2⟩ := gadFindSlot_spec (u / 2)
            rw [cumSize_succ] at h2; omega⟩ := by
      change (if u % 2 = 0 then _ else _) = _; simp [hu]
    by_cases hv : v % 2 = 0
    · simp only [hv, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      have hcv : codeVertexEquiv.symm v = .dom (v / 2) := by
        have : v = 2 * (v / 2) := by omega
        conv_lhs => rw [this]; rw [codeVertexEquiv_symm_even]
      rw [hcu, hcv]
      simp only [codeAdj_gad_dom, slotMN_eq, slotTupN_eq]
      constructor
      · rintro ⟨hlt, heq⟩
        refine ⟨hlt, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at heq
        rw [List.getElem?_eq_getElem hlt, heq]
      · rintro ⟨hlt, hget⟩
        refine ⟨hlt, ?_⟩
        rw [List.getElem?_eq_getElem hlt] at hget
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact Option.some.inj hget
    · simp only [hv, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, localAdjBool_eq_true_iff]
      have hcv : codeVertexEquiv.symm v =
          .gad (slotDecode (gadFindSlot (v / 2)))
            ⟨v / 2 - cumSize (gadFindSlot (v / 2)), by
              have ⟨h1, h2⟩ := gadFindSlot_spec (v / 2)
              rw [cumSize_succ] at h2; omega⟩ := by
        change (if v % 2 = 0 then _ else _) = _; simp [hv]
      rw [hcu, hcv]
      have hget : ((List.range B).map O).getD (slotQueryN (gadFindSlot (u / 2))) 0 =
          O (slotQuery (slotDecode (gadFindSlot (u / 2)))) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hB),
          Option.getD_some, List.getElem_map, List.getElem_range, slotQueryN_eq]
      rw [hget]
      simp only [codeAdj_gad_gad, slotMN_eq, slotKN_eq]
      constructor
      · rintro ⟨hseq, hadj⟩
        exact ⟨congrArg slotDecode hseq, hadj⟩
      · rintro ⟨hσ, hadj⟩
        have hseq : gadFindSlot (u / 2) = gadFindSlot (v / 2) := by
          have := congrArg slotEncode hσ; simpa using this
        exact ⟨hseq, hadj⟩

private theorem primrec_codeAdjNatBool :
    Primrec (fun p : (ℕ × ℕ) × List ℕ => codeAdjNatBool p.1.1 p.1.2 p.2) := by
  let pu : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  let pv : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  let pp : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.2) := Primrec.snd
  let pu2 := Primrec.nat_div.comp pu (.const 2)
  let pv2 := Primrec.nat_div.comp pv (.const 2)
  let psu := primrec_gadFindSlot.comp pu2
  let psv := primrec_gadFindSlot.comp pv2
  let piu := Primrec.nat_sub.comp pu2 (primrec_cumSize.comp psu)
  let piv := Primrec.nat_sub.comp pv2 (primrec_cumSize.comp psv)
  have hu0 : PrimrecPred (fun p : (ℕ × ℕ) × List ℕ => p.1.1 % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp pu (.const 2)) (.const 0)
  have hv0 : PrimrecPred (fun p : (ℕ × ℕ) × List ℕ => p.1.2 % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp pv (.const 2)) (.const 0)
  have h10 : Primrec (fun p : (ℕ × ℕ) × List ℕ =>
      decide (p.1.2 / 2 - cumSize (gadFindSlot (p.1.2 / 2)) < slotMN (gadFindSlot (p.1.2 / 2))) &&
      decide ((slotTupN (gadFindSlot (p.1.2 / 2))).getD
        (p.1.2 / 2 - cumSize (gadFindSlot (p.1.2 / 2))) 0 = p.1.1 / 2)) :=
    Primrec.and.comp (primrec_decide_lt piv (primrec_slotMN.comp psv))
      (primrec_decide_eq (primrec_getD.comp (Primrec.pair (primrec_slotTupN.comp psv) piv)) pu2)
  have h01 : Primrec (fun p : (ℕ × ℕ) × List ℕ =>
      decide (p.1.1 / 2 - cumSize (gadFindSlot (p.1.1 / 2)) < slotMN (gadFindSlot (p.1.1 / 2))) &&
      decide ((slotTupN (gadFindSlot (p.1.1 / 2))).getD
        (p.1.1 / 2 - cumSize (gadFindSlot (p.1.1 / 2))) 0 = p.1.2 / 2)) :=
    Primrec.and.comp (primrec_decide_lt piu (primrec_slotMN.comp psu))
      (primrec_decide_eq (primrec_getD.comp (Primrec.pair (primrec_slotTupN.comp psu) piu)) pv2)
  have hbit : Primrec (fun p : (ℕ × ℕ) × List ℕ =>
      decide (p.2.getD (slotQueryN (gadFindSlot (p.1.1 / 2))) 0 ≠ 0)) :=
    primrec_decide_ne
      (primrec_getD.comp (Primrec.pair pp (primrec_slotQueryN.comp psu))) (.const 0)
  have h11 : Primrec (fun p : (ℕ × ℕ) × List ℕ =>
      decide (gadFindSlot (p.1.1 / 2) = gadFindSlot (p.1.2 / 2)) &&
      localAdjBool (slotMN (gadFindSlot (p.1.1 / 2))) (slotKN (gadFindSlot (p.1.1 / 2)))
        (decide (p.2.getD (slotQueryN (gadFindSlot (p.1.1 / 2))) 0 ≠ 0))
        (p.1.1 / 2 - cumSize (gadFindSlot (p.1.1 / 2)))
        (p.1.2 / 2 - cumSize (gadFindSlot (p.1.2 / 2)))) :=
    Primrec.and.comp (primrec_decide_eq psu psv)
      (primrec_localAdjBool.comp (Primrec.pair
        (Primrec.pair (primrec_slotMN.comp psu) (Primrec.pair (primrec_slotKN.comp psu) hbit))
        (Primrec.pair piu piv)))
  exact Primrec.ite hu0 (Primrec.ite hv0 (.const false) h10) (Primrec.ite hv0 h01 h11)

/-- `O ↦ atomicDiag (codeGraphConfig O)` is a total Turing operator. -/
theorem isTuringOp_atomicDiag_codeGraphConfig :
    IsTuringOp (fun O => atomicDiag (codeGraphConfig O)) := by
  let B : ℕ → ℕ := fun k =>
    let l := Denumerable.ofNat (List ℕ) k.unpair.2
    slotQueryN (gadFindSlot (l.getD 0 0 / 2)) + 1
  let g : ℕ × List ℕ → ℕ := fun p =>
    if p.1.unpair.1 = graphAdjRelCode then
      let l := Denumerable.ofNat (List ℕ) p.1.unpair.2
      if l.length = 2 then
        if codeAdjNatBool (l.getD 0 0) (l.getD 1 0) p.2 then 1 else 0
      else 0
    else 0
  have hB : Computable B :=
    (Primrec.succ.comp (primrec_slotQueryN.comp (primrec_gadFindSlot.comp
      (Primrec.nat_div.comp
        (primrec_getD.comp (Primrec.pair ((Primrec.ofNat (List ℕ)).comp primrec_unpairR)
          (.const 0)))
        (.const 2))))).to_comp
  have hg : Computable g := by
    let hl : Primrec (fun p : ℕ × List ℕ => Denumerable.ofNat (List ℕ) p.1.unpair.2) :=
      (Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp Primrec.fst)
    let hu := primrec_getD.comp (Primrec.pair hl (.const 0))
    let hv := primrec_getD.comp (Primrec.pair hl (.const 1))
    have hr0 : PrimrecPred (fun p : ℕ × List ℕ => p.1.unpair.1 = graphAdjRelCode) :=
      Primrec.eq.comp (primrec_unpairL.comp Primrec.fst) (.const graphAdjRelCode)
    have hlen2 : PrimrecPred (fun p : ℕ × List ℕ =>
        (Denumerable.ofNat (List ℕ) p.1.unpair.2).length = 2) :=
      Primrec.eq.comp (Primrec.list_length.comp hl) (.const 2)
    have hadj : PrimrecPred (fun p : ℕ × List ℕ =>
        codeAdjNatBool ((Denumerable.ofNat (List ℕ) p.1.unpair.2).getD 0 0)
          ((Denumerable.ofNat (List ℕ) p.1.unpair.2).getD 1 0) p.2 = true) :=
      Primrec.eq.comp (primrec_codeAdjNatBool.comp (Primrec.pair (Primrec.pair hu hv) Primrec.snd))
        (.const true)
    exact (Primrec.ite hr0
      (Primrec.ite hlen2 (Primrec.ite hadj (.const 1) (.const 0)) (.const 0))
      (.const 0)).to_comp
  refine (IsTuringOp.of_prefix hB hg).congr fun O k => ?_
  rw [atomicDiag_graph_eq]
  dsimp only [g]
  by_cases h0 : k.unpair.1 = graphAdjRelCode
  · simp only [h0, ↓reduceIte]
    cases hl : Denumerable.ofNat (List ℕ) k.unpair.2 with
    | nil => simp
    | cons u rest =>
      cases rest with
      | nil => simp
      | cons v rest' =>
        cases rest' with
        | nil =>
          have hB' : slotQueryN (gadFindSlot (u / 2)) < B k := by
            dsimp only [B]; rw [hl]; simp
          have hiff := codeAdjNatBool_eq_true_iff O u v (B k) hB'
          dsimp only
          rw [eval_atom_adj_eq_adjAtom_of_isSimpleGraph (codeGraphConfig_mem_allGraphs O)]
          simp only [List.length_cons, List.length_nil, ↓reduceIte, List.getD_cons_zero,
            List.getD_cons_succ]
          cases hcb : codeAdjNatBool u v ((List.range (B k)).map O) <;>
            cases hev : (codeGraphConfig O).eval (adjAtom u v) <;> simp_all
        | cons _ _ => simp
  · simp [h0]

/-- Map a list `l : List ℕ` through the middle component of a triple-oracle prefix. -/
private def mapProj2Aux (l pref : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => mapProj2Aux l pref k ++ [pref.getD (2 * (2 * l.getD k 0) + 1) 0]

private def mapProj2 (l pref : List ℕ) : List ℕ := mapProj2Aux l pref l.length

private theorem mapProj2Aux_eq (l : List ℕ) (O : ℕ → ℕ) (B : ℕ) (n : ℕ) (hn : n ≤ l.length)
    (hB : ∀ i < n, 2 * (2 * l.getD i 0) + 1 < B) :
    mapProj2Aux l ((List.range B).map O) n = (l.take n).map (fun x => O (2 * (2 * x) + 1)) := by
  induction n with
  | zero => simp [mapProj2Aux]
  | succ k ih =>
    have hk : k < l.length := by omega
    rw [mapProj2Aux, ih (by omega) (fun i hi => hB i (by omega))]
    have hidx : 2 * (2 * l.getD k 0) + 1 < B := hB k (by omega)
    have hget : ((List.range B).map O).getD (2 * (2 * l.getD k 0) + 1) 0 =
        O (2 * (2 * l[k]'hk) + 1) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hidx),
        Option.getD_some, List.getElem_map, List.getElem_range]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [hget, List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton]

private theorem mapProj2_eq (l : List ℕ) (O : ℕ → ℕ) (B : ℕ)
    (hB : 2 * (2 * listMax l) + 1 < B) :
    mapProj2 l ((List.range B).map O) = l.map (fun x => O (2 * (2 * x) + 1)) := by
  have h := mapProj2Aux_eq l O B l.length le_rfl (fun i hi => by
    have := getD_le_listMaxAux l l.length i hi
    dsimp only [listMax] at hB; omega)
  simpa [mapProj2] using h

private theorem primrec_mapProj2 : Primrec (fun p : List ℕ × List ℕ => mapProj2 p.1 p.2) := by
  have hval : Primrec (fun q : (List ℕ × List ℕ) × (ℕ × List ℕ) =>
      q.1.2.getD (2 * (2 * q.1.1.getD q.2.1 0) + 1) 0) :=
    primrec_getD.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
        (Primrec.nat_mul.comp (.const 2)
          (primrec_getD.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
            (Primrec.fst.comp Primrec.snd)))))))
  have hstep : Primrec (fun q : (List ℕ × List ℕ) × (ℕ × List ℕ) =>
      q.2.2 ++ [q.1.2.getD (2 * (2 * q.1.1.getD q.2.1 0) + 1) 0]) :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp hval (.const []))
  exact (Primrec.nat_rec' (Primrec.list_length.comp Primrec.fst) (.const []) hstep.to₂).of_eq
    fun ⟨l, pref⟩ => by
      dsimp only [mapProj2]
      generalize l.length = n
      induction n with
      | zero => rfl
      | succ k ih => dsimp only [mapProj2Aux]; rw [ih]

/-- Computing `mapCodePerm f` from a triple oracle `join3 O₁ f O₂` is a total Turing operator. -/
theorem isTuringOp_mapCodePerm :
    ∃ Φs : (ℕ → ℕ) → (ℕ → ℕ), IsTuringOp Φs ∧
      ∀ (O₁ O₂ : ℕ → ℕ) (f : Equiv.Perm ℕ),
        Φs (join3 O₁ f O₂) = (mapCodePerm f : ℕ → ℕ) := by
  let B : ℕ → ℕ := fun u =>
    if u % 2 = 0 then 2 * (2 * (u / 2)) + 2
    else 2 * (2 * listMax (slotTupN (gadFindSlot (u / 2)))) + 2
  let g : ℕ × List ℕ → ℕ := fun p =>
    let u := p.1; let pref := p.2
    if u % 2 = 0 then 2 * pref.getD (2 * (2 * (u / 2)) + 1) 0
    else
      let s := gadFindSlot (u / 2)
      let idx := u / 2 - cumSize s
      let s' :=
        if s % 2 = 0 then
          2 * Nat.pair (s / 2).unpair.1 (pref.getD (2 * (2 * (s / 2).unpair.2) + 1) 0)
        else
          let r := (s / 2).unpair.1
          let q := (s / 2).unpair.2.unpair
          let fv := pref.getD (2 * (2 * q.1) + 1) 0
          let frest := mapProj2 (Denumerable.ofNat (List ℕ) q.2) pref
          2 * Nat.pair r (Nat.pair fv (Encodable.encode frest)) + 1
      2 * (cumSize s' + idx) + 1
  have hB : Computable B := by
    have hmod : PrimrecPred (fun u : ℕ => u % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (.const 2)) (.const 0)
    have hdiv := Primrec.nat_div.comp Primrec.id (.const 2)
    have ht := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
      (Primrec.nat_mul.comp (.const 2) hdiv)) (.const 2)
    have he := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
      (Primrec.nat_mul.comp (.const 2)
        (primrec_listMax.comp (primrec_slotTupN.comp (primrec_gadFindSlot.comp hdiv))))) (.const 2)
    exact (Primrec.ite hmod ht he).to_comp
  have hg : Computable g := by
    let pu : Primrec (fun p : ℕ × List ℕ => p.1) := Primrec.fst
    let pp : Primrec (fun p : ℕ × List ℕ => p.2) := Primrec.snd
    let pu2 := Primrec.nat_div.comp pu (.const 2)
    let ps := primrec_gadFindSlot.comp pu2
    let pidx := Primrec.nat_sub.comp pu2 (primrec_cumSize.comp ps)
    let ps2 := Primrec.nat_div.comp ps (.const 2)
    let pr := primrec_unpairL.comp ps2
    let pq := primrec_unpairR.comp ps2
    let pq1 := primrec_unpairL.comp pq
    let pq2 := primrec_unpairR.comp pq
    let lookup {f : ℕ × List ℕ → ℕ} (h : Primrec f) :=
      primrec_getD.comp (Primrec.pair pp
        (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp (.const 2) h))))
    have hu0 : PrimrecPred (fun p : ℕ × List ℕ => p.1 % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp pu (.const 2)) (.const 0)
    have hs0 : PrimrecPred (fun p : ℕ × List ℕ => gadFindSlot (p.1 / 2) % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp ps (.const 2)) (.const 0)
    have hs'0 := Primrec.nat_mul.comp (.const 2)
      (primrec_natPair.comp (Primrec.pair pr (lookup pq)))
    have hfrest := primrec_mapProj2.comp (Primrec.pair ((Primrec.ofNat (List ℕ)).comp pq2) pp)
    have hs'1 := Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_natPair.comp (Primrec.pair pr
        (primrec_natPair.comp (Primrec.pair (lookup pq1) (Primrec.encode.comp hfrest))))))
    have hs' := Primrec.ite hs0 hs'0 hs'1
    have hodd := Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
      (Primrec.nat_add.comp (primrec_cumSize.comp hs') pidx))
    have heven := Primrec.nat_mul.comp (.const 2) (lookup pu2)
    exact (Primrec.ite hu0 heven hodd).to_comp
  refine ⟨fun O u => g (u, (List.range (B u)).map O), IsTuringOp.of_prefix hB hg,
    fun O₁ O₂ f => funext fun u => ?_⟩
  rw [show (mapCodePerm f : ℕ → ℕ) u = codeVertexEquiv (mapCodeVertex f (codeVertexEquiv.symm u))
    from rfl]
  dsimp only [g]
  by_cases hu : u % 2 = 0
  · simp only [hu, ↓reduceIte]
    have hidx : 2 * (2 * (u / 2)) + 1 < B u := by dsimp only [B]; simp [hu]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hidx),
      Option.getD_some, List.getElem_map, List.getElem_range, join3_proj2]
    have hcu : codeVertexEquiv.symm u = .dom (u / 2) := by
      have : u = 2 * (u / 2) := by omega
      conv_lhs => rw [this]; rw [codeVertexEquiv_symm_even]
    rw [hcu]; rfl
  · simp only [hu, ↓reduceIte]
    set s := gadFindSlot (u / 2) with hs_def
    have hBu : B u = 2 * (2 * listMax (slotTupN s)) + 2 := by
      dsimp only [B]; simp only [hu, ↓reduceIte, hs_def]
    have hcu : codeVertexEquiv.symm u =
        .gad (slotDecode s) ⟨u / 2 - cumSize s, by
          have ⟨h1, h2⟩ := gadFindSlot_spec (u / 2)
          change cumSize s ≤ u / 2 at h1
          change u / 2 < cumSize s + slotSize (slotDecode s) at h2
          omega⟩ := by
      change (if u % 2 = 0 then _ else _) = _; simp [hu, s]
    rw [hcu, mapCodeVertex_gad, codeVertexEquiv_gad]
    by_cases hs : s % 2 = 0
    · simp only [hs, ↓reduceIte]
      have hle : (s / 2).unpair.2 ≤ listMax (slotTupN s) := by
        have hmem := getElem_le_listMax (slotTupN s) 0 (by simp [slotTupN, hs])
        simpa [slotTupN, hs] using hmem
      have hidx : 2 * (2 * (s / 2).unpair.2) + 1 < B u := by rw [hBu]; omega
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hidx),
        Option.getD_some, List.getElem_map, List.getElem_range, join3_proj2]
      simp only [slotDecode_eq, hs, ↓reduceIte]
      rw [show (s / 2).unpair = ((s / 2).unpair.1, (s / 2).unpair.2) from rfl,
        mapSlot_inl, slotEncode_inl]
    · simp only [hs, ↓reduceIte]
      set q := (s / 2).unpair.2.unpair
      set rest := Denumerable.ofNat (List ℕ) q.2
      have htup : slotTupN s = q.1 :: rest := by simp [slotTupN, hs, q, rest]
      have hq1_le : q.1 ≤ listMax (slotTupN s) := by
        have hmem := getElem_le_listMax (slotTupN s) 0 (by rw [htup]; simp)
        simpa [htup] using hmem
      have hrest_le : listMax rest ≤ listMax (slotTupN s) := by
        have haux : ∀ n ≤ rest.length, listMaxAux rest n ≤ listMax (slotTupN s) := by
          intro n hn
          induction n with
          | zero => exact Nat.zero_le _
          | succ k ih =>
            dsimp only [listMaxAux]
            refine max_le (ih (by omega)) ?_
            have hk : k < rest.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
            have hmem := getElem_le_listMax (slotTupN s) (k + 1) (by rw [htup]; simp; omega)
            simpa [htup] using hmem
        exact haux rest.length le_rfl
      have hB1 : 2 * (2 * q.1) + 1 < B u := by rw [hBu]; omega
      have hB2 : 2 * (2 * listMax rest) + 1 < B u := by rw [hBu]; omega
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hB1),
        Option.getD_some, List.getElem_map, List.getElem_range, join3_proj2]
      rw [mapProj2_eq rest (join3 O₁ f O₂) (B u) hB2]
      have hmap : rest.map (fun x => join3 O₁ (⇑f) O₂ (2 * (2 * x) + 1)) = rest.map f := by
        congr 1; funext x; exact join3_proj2 O₁ (⇑f) O₂ x
      rw [hmap]
      simp [slotDecode_eq, hs, mapSlot_inr, slotEncode_inr, q, rest]

/-! ### 3. Turing operators on `isoClosure (codeGraphConfig '' ...)` -/

/-- The set of atomic diagrams of graphs isomorphic to some `codeGraphConfig O'`. -/
@[expose] def codeIsoDiagSet : Set (ℕ → ℕ) :=
  {O | ∃ (O' : ℕ → ℕ) (π : Equiv.Perm ℕ), O = atomicDiag (π • codeGraphConfig O')}

/-- Code of `atom Language.adj ![x, y]` in `atomicDiag`. -/
@[expose] def atomAdjCode (x y : ℕ) : ℕ :=
  Nat.pair graphAdjRelCode (Encodable.encode ([x, y] : List ℕ))

theorem atomAdjCode_eq (x y : ℕ) :
    atomAdjCode x y = atomCodeOf (L := Language.graph) Language.adj ![x, y] :=
  (atomCodeOf_adj x y).symm

theorem primrec_atomAdjCode : Primrec (fun p : ℕ × ℕ => atomAdjCode p.1 p.2) :=
  primrec_natPair.comp (Primrec.pair (.const graphAdjRelCode)
    (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (.const [])))))

/-- Upper bound `> atomAdjCode x y` for all `x, y ∈ l`. -/
@[expose] def pairAdjBoundRow (l : List ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => max (pairAdjBoundRow l x j) (atomAdjCode x (l.getD j 0) + 1)

theorem pairAdjBoundRow_zero (l : List ℕ) (x : ℕ) : pairAdjBoundRow l x 0 = 0 := rfl

theorem pairAdjBoundRow_succ (l : List ℕ) (x j : ℕ) :
    pairAdjBoundRow l x (j + 1) = max (pairAdjBoundRow l x j) (atomAdjCode x (l.getD j 0) + 1) :=
  rfl

/-- Auxiliary recursion computing the maximum `atomAdjCode + 1` over rows `< i` of `l`. -/
@[expose] def pairAdjBoundAux (l : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => max (pairAdjBoundAux l i) (pairAdjBoundRow l (l.getD i 0) l.length)

theorem pairAdjBoundAux_zero (l : List ℕ) : pairAdjBoundAux l 0 = 0 := rfl

theorem pairAdjBoundAux_succ (l : List ℕ) (i : ℕ) :
    pairAdjBoundAux l (i + 1) =
      max (pairAdjBoundAux l i) (pairAdjBoundRow l (l.getD i 0) l.length) := rfl

/-- Strict upper bound on `atomAdjCode u v` for all vertices `u, v` appearing in `l`. -/
@[expose] def pairAdjBound (l : List ℕ) : ℕ := pairAdjBoundAux l l.length

theorem atomAdjCode_lt_pairAdjBound (l : List ℕ) (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length) :
    atomAdjCode (l.getD i 0) (l.getD j 0) < pairAdjBound l := by
  have hrow : ∀ m, j < m → atomAdjCode (l.getD i 0) (l.getD j 0) + 1 ≤
      pairAdjBoundRow l (l.getD i 0) m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      dsimp only [pairAdjBoundRow]
      by_cases hjk : j < k
      · exact (ih hjk).trans (le_max_left _ _)
      · have : j = k := by omega
        subst this; exact le_max_right _ _
  have haux : ∀ n, i < n → pairAdjBoundRow l (l.getD i 0) l.length ≤ pairAdjBoundAux l n := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      dsimp only [pairAdjBoundAux]
      by_cases hik : i < k
      · exact (ih hik).trans (le_max_left _ _)
      · have : i = k := by omega
        subst this; exact le_max_right _ _
  have h1 := hrow l.length hj
  have h2 := haux l.length hi
  dsimp only [pairAdjBound]; omega

theorem primrec_pairAdjBound : Primrec pairAdjBound := by
  have hrowStep : Primrec (fun q : (List ℕ × ℕ) × (ℕ × ℕ) =>
      max q.2.2 (atomAdjCode q.1.2 (q.1.1.getD q.2.1 0) + 1)) :=
    Primrec.nat_max.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.succ.comp (primrec_atomAdjCode.comp (Primrec.pair
        (Primrec.snd.comp Primrec.fst)
        (primrec_getD.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp Primrec.snd))))))
  have hrow : Primrec (fun p : List ℕ × ℕ => pairAdjBoundRow p.1 p.2 p.1.length) :=
    (Primrec.nat_rec' (Primrec.list_length.comp Primrec.fst) (.const 0) hrowStep.to₂).of_eq
      fun ⟨l, x⟩ => by
        have h : ∀ m, Nat.rec 0
            (fun n IH => max IH (atomAdjCode x (l.getD n 0) + 1)) m =
            pairAdjBoundRow l x m := fun m => by
          induction m with
          | zero => rfl
          | succ k ih => dsimp only [pairAdjBoundRow]; rw [ih]
        exact h l.length
  have hauxStep : Primrec (fun q : List ℕ × (ℕ × ℕ) =>
      max q.2.2 (pairAdjBoundRow q.1 (q.1.getD q.2.1 0) q.1.length)) :=
    Primrec.nat_max.comp (Primrec.snd.comp Primrec.snd)
      (hrow.comp (Primrec.pair Primrec.fst
        (primrec_getD.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))))
  exact (Primrec.nat_rec' Primrec.list_length (.const 0) hauxStep.to₂).of_eq fun l => by
    dsimp only [pairAdjBound]
    have h : ∀ n, Nat.rec 0
        (fun i IH => max IH (pairAdjBoundRow l (l.getD i 0) l.length)) n =
        pairAdjBoundAux l n := fun n => by
      induction n with
      | zero => rfl
      | succ k ih => dsimp only [pairAdjBoundAux]; rw [ih]
    exact h l.length

/-- Check edge `(x, y)` inside an oracle prefix `pref` of `atomicDiag d`. -/
private def adjPref (pref : List ℕ) (x y : ℕ) : Bool :=
  decide (pref.getD (atomAdjCode x y) 0 ≠ 0)

private theorem adjPref_eq_eval {d : RelationalConfiguration Language.graph ℕ}
    (hd : IsSimpleGraph d) {B x y : ℕ} (hB : atomAdjCode x y < B) :
    adjPref ((List.range B).map (atomicDiag d)) x y = d.eval (adjAtom x y) := by
  dsimp only [adjPref]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hB),
    Option.getD_some, List.getElem_map, List.getElem_range, atomAdjCode_eq, atomicDiag_atomCodeOf,
    eval_atom_adj_eq_adjAtom_of_isSimpleGraph hd]
  cases d.eval (adjAtom x y) <;> rfl

private theorem primrec_adjPref :
    Primrec (fun p : List ℕ × ℕ × ℕ => adjPref p.1 p.2.1 p.2.2) :=
  primrec_decide_ne
    (primrec_getD.comp (Primrec.pair Primrec.fst (primrec_atomAdjCode.comp Primrec.snd)))
    (.const 0)

/-- Witness verifier for `isCodeDom d u` (`tag = 0`) vs `isCodeNonDom d u` (`tag = 1`). -/
private def domWitCheck (u code : ℕ) (pref : List ℕ) : Bool :=
  let ws := Denumerable.ofNat (List ℕ) code.unpair.2
  if code.unpair.1 = 0 then
    decide (ws.length = 5) && listNodupBool ws &&
      allBelow 5 fun i => adjPref pref u (ws.getD i 0)
  else if code.unpair.1 = 1 then
    (decide (ws.length = 6) && decide (ws.getD 0 0 ≠ u) &&
      allBelow 5 (fun i => allBelow i fun j =>
        decide (ws.getD (j + 1) 0 ≠ ws.getD (i + 1) 0)) &&
      allBelow 5 (fun i => adjPref pref (ws.getD 0 0) (ws.getD (i + 1) 0)) &&
      adjPref pref u (ws.getD 0 0)) ||
    (decide (ws.length = 7) && decide (ws.getD 0 0 ≠ u) &&
      allBelow 5 (fun i => allBelow i fun j =>
        decide (ws.getD (j + 2) 0 ≠ ws.getD (i + 2) 0)) &&
      allBelow 5 (fun i => adjPref pref (ws.getD 0 0) (ws.getD (i + 2) 0)) &&
      adjPref pref u (ws.getD 1 0) && adjPref pref (ws.getD 1 0) (ws.getD 0 0)) ||
    (decide (ws.length = 2) && adjPref pref u (ws.getD 0 0) &&
      adjPref pref u (ws.getD 1 0) && adjPref pref (ws.getD 0 0) (ws.getD 1 0))
  else false

private def domWitBound (u code : ℕ) : ℕ :=
  pairAdjBound (u :: Denumerable.ofNat (List ℕ) code.unpair.2)

private theorem primrec_domWitBound : Primrec (fun p : ℕ × ℕ => domWitBound p.1 p.2) :=
  primrec_pairAdjBound.comp (Primrec.list_cons.comp Primrec.fst
    ((Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp Primrec.snd)))

private theorem primrec_domWitCheck :
    Primrec (fun p : ℕ × ℕ × List ℕ => domWitCheck p.1 p.2.1 p.2.2) := by
  let pu : Primrec (fun p : ℕ × ℕ × List ℕ => p.1) := Primrec.fst
  let pc : Primrec (fun p : ℕ × ℕ × List ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  let pp : Primrec (fun p : ℕ × ℕ × List ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  let pws := (Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp pc)
  let ptag := primrec_unpairL.comp pc
  let wAt (k : ℕ) := primrec_getD.comp (Primrec.pair pws (.const k))
  let adj {f g : ℕ × ℕ × List ℕ → ℕ} (a : Primrec f) (b : Primrec g) :=
    primrec_adjPref.comp (Primrec.pair pp (Primrec.pair a b))
  have ht0 : PrimrecPred (fun p : ℕ × ℕ × List ℕ => p.2.1.unpair.1 = 0) :=
    Primrec.eq.comp ptag (.const 0)
  have ht1 : PrimrecPred (fun p : ℕ × ℕ × List ℕ => p.2.1.unpair.1 = 1) :=
    Primrec.eq.comp ptag (.const 1)
  have h5adj : Primrec (fun p : ℕ × ℕ × List ℕ =>
      allBelow 5 fun i =>
        adjPref p.2.2 p.1 ((Denumerable.ofNat (List ℕ) p.2.1.unpair.2).getD i 0)) :=
    primrec_allBelow (.const 5)
      (primrec_adjPref.comp (Primrec.pair (pp.comp Primrec.fst)
        (Primrec.pair (pu.comp Primrec.fst)
          (primrec_getD.comp (Primrec.pair (pws.comp Primrec.fst) Primrec.snd)))))
  have hcase0 := Primrec.and.comp
    (Primrec.and.comp (primrec_decide_eq (Primrec.list_length.comp pws) (.const 5))
      (primrec_listNodupBool.comp pws))
    h5adj
  let hndShift (sh : ℕ) : Primrec (fun p : ℕ × ℕ × List ℕ =>
      allBelow 5 fun i => allBelow i fun j =>
        decide ((Denumerable.ofNat (List ℕ) p.2.1.unpair.2).getD (j + sh) 0 ≠
          (Denumerable.ofNat (List ℕ) p.2.1.unpair.2).getD (i + sh) 0)) :=
    primrec_allBelow (.const 5)
      (primrec_allBelow Primrec.snd
        (primrec_decide_ne
          (primrec_getD.comp (Primrec.pair (pws.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.nat_add.comp Primrec.snd (.const sh))))
          (primrec_getD.comp (Primrec.pair (pws.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (.const sh))))))
  let hadjShift (sh : ℕ) : Primrec (fun p : ℕ × ℕ × List ℕ =>
      allBelow 5 fun i => adjPref p.2.2
        ((Denumerable.ofNat (List ℕ) p.2.1.unpair.2).getD 0 0)
        ((Denumerable.ofNat (List ℕ) p.2.1.unpair.2).getD (i + sh) 0)) :=
    primrec_allBelow (.const 5)
      (primrec_adjPref.comp (Primrec.pair (pp.comp Primrec.fst)
        (Primrec.pair ((wAt 0).comp Primrec.fst)
          (primrec_getD.comp (Primrec.pair (pws.comp Primrec.fst)
            (Primrec.nat_add.comp Primrec.snd (.const sh)))))))
  have hb1 := Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp (primrec_decide_eq (Primrec.list_length.comp pws) (.const 6))
          (primrec_decide_ne (wAt 0) pu))
        (hndShift 1))
      (hadjShift 1))
    (adj pu (wAt 0))
  have hb2 := Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp (primrec_decide_eq (Primrec.list_length.comp pws) (.const 7))
            (primrec_decide_ne (wAt 0) pu))
          (hndShift 2))
        (hadjShift 2))
      (adj pu (wAt 1)))
    (adj (wAt 1) (wAt 0))
  have hb3 := Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp (primrec_decide_eq (Primrec.list_length.comp pws) (.const 2))
        (adj pu (wAt 0)))
      (adj pu (wAt 1)))
    (adj (wAt 0) (wAt 1))
  exact Primrec.ite ht0 hcase0 (Primrec.ite ht1 (Primrec.or.comp (Primrec.or.comp hb1 hb2) hb3)
    (.const false))

private theorem domWitCheck_sound {d : RelationalConfiguration Language.graph ℕ}
    (hd : IsSimpleGraph d) (u code : ℕ)
    (h : domWitCheck u code ((List.range (domWitBound u code)).map (atomicDiag d)) = true) :
    (code.unpair.1 = 0 ∧ isCodeDom d u) ∨ (code.unpair.1 = 1 ∧ isCodeNonDom d u) := by
  dsimp only [domWitCheck] at h
  set ws := Denumerable.ofNat (List ℕ) code.unpair.2
  set pref := (List.range (domWitBound u code)).map (atomicDiag d)
  have hbd : ∀ a b, a < ws.length + 1 → b < ws.length + 1 →
      atomAdjCode ((u :: ws).getD a 0) ((u :: ws).getD b 0) < domWitBound u code :=
    fun a b ha hb =>
      atomAdjCode_lt_pairAdjBound (u :: ws) a b (by rw [List.length_cons]; exact ha)
        (by rw [List.length_cons]; exact hb)
  have hadj_u : ∀ i < ws.length, adjPref pref u (ws.getD i 0) = d.eval (adjAtom u (ws.getD i 0)) :=
    fun i hi => adjPref_eq_eval hd (by simpa using hbd 0 (i + 1) (by omega) (by omega))
  have hadj_ww : ∀ i < ws.length, ∀ j < ws.length,
      adjPref pref (ws.getD i 0) (ws.getD j 0) = d.eval (adjAtom (ws.getD i 0) (ws.getD j 0)) :=
    fun i hi j hj => adjPref_eq_eval hd (by simpa using hbd (i + 1) (j + 1) (by omega) (by omega))
  split_ifs at h with ht0 ht1
  · left; refine ⟨ht0, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, listNodupBool_eq_true_iff,
      allBelow_eq_true_iff] at h
    rcases h with ⟨⟨hlen, hnd⟩, hadj⟩
    refine ⟨fun i : Fin 5 => ws.getD i.1 0, fun i j hij => ?_, fun i => ?_⟩
    · have hi : i.1 < ws.length := by have := i.2; omega
      have hj : j.1 < ws.length := by have := j.2; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj, Option.getD_some] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
    · have hi : i.1 < ws.length := by have := i.2; omega
      rw [← hadj_u i.1 hi]; exact hadj i.1 i.2
  · right; refine ⟨ht1, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, allBelow_eq_true_iff] at h
    rcases h with (⟨⟨⟨⟨hlen, hne⟩, hnd⟩, h5⟩, huv⟩ | ⟨⟨⟨⟨⟨hlen, hne⟩, hnd⟩, h5⟩, huz⟩, hzv⟩) |
      ⟨⟨⟨hlen, h1⟩, h2⟩, h3⟩
    · refine .inl ⟨ws.getD 0 0, hne, ⟨fun i : Fin 5 => ws.getD (i.1 + 1) 0, fun i j hij => ?_,
        fun i => ?_⟩, .inl ?_⟩
      · by_contra hne_ij
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
        · exact hnd j.1 j.2 i.1 hlt hij
        · exact hnd i.1 i.2 j.1 hgt hij.symm
      · have hi := i.2; rw [← hadj_ww 0 (by omega) (i.1 + 1) (by omega)]; exact h5 i.1 hi
      · rw [← hadj_u 0 (by omega)]; exact huv
    · refine .inl ⟨ws.getD 0 0, hne, ⟨fun i : Fin 5 => ws.getD (i.1 + 2) 0, fun i j hij => ?_,
        fun i => ?_⟩, .inr ⟨ws.getD 1 0, ?_, ?_⟩⟩
      · by_contra hne_ij
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
        · exact hnd j.1 j.2 i.1 hlt hij
        · exact hnd i.1 i.2 j.1 hgt hij.symm
      · have hi := i.2; rw [← hadj_ww 0 (by omega) (i.1 + 2) (by omega)]; exact h5 i.1 hi
      · rw [← hadj_u 1 (by omega)]; exact huz
      · rw [← hadj_ww 1 (by omega) 0 (by omega)]; exact hzv
    · refine .inr ⟨ws.getD 0 0, ws.getD 1 0, ?_, ?_, ?_⟩
      · rw [← hadj_u 0 (by omega)]; exact h1
      · rw [← hadj_u 1 (by omega)]; exact h2
      · rw [← hadj_ww 0 (by omega) 1 (by omega)]; exact h3

private theorem domWitCheck_complete {d : RelationalConfiguration Language.graph ℕ}
    (hd : IsSimpleGraph d) (u : ℕ) (h : isCodeDom d u ∨ isCodeNonDom d u) :
    ∃ code, domWitCheck u code ((List.range (domWitBound u code)).map (atomicDiag d)) = true := by
  have hmk : ∀ (tag : ℕ) (ws : List ℕ),
      (Nat.pair tag (Encodable.encode ws)).unpair.1 = tag ∧
      Denumerable.ofNat (List ℕ) (Nat.pair tag (Encodable.encode ws)).unpair.2 = ws := fun t w => by
    simp
  have hadj_u : ∀ (tag : ℕ) (ws : List ℕ) (i : ℕ), i < ws.length →
      adjPref ((List.range (domWitBound u (Nat.pair tag (Encodable.encode ws)))).map
        (atomicDiag d)) u (ws.getD i 0) = d.eval (adjAtom u (ws.getD i 0)) := by
    intro tag ws i hi
    apply adjPref_eq_eval hd
    have := atomAdjCode_lt_pairAdjBound (u :: ws) 0 (i + 1) (by simp) (by simp; omega)
    simpa [domWitBound] using this
  have hadj_ww : ∀ (tag : ℕ) (ws : List ℕ) (i j : ℕ), i < ws.length → j < ws.length →
      adjPref ((List.range (domWitBound u (Nat.pair tag (Encodable.encode ws)))).map
        (atomicDiag d)) (ws.getD i 0) (ws.getD j 0) =
        d.eval (adjAtom (ws.getD i 0) (ws.getD j 0)) := by
    intro tag ws i j hi hj
    apply adjPref_eq_eval hd
    have := atomAdjCode_lt_pairAdjBound (u :: ws) (i + 1) (j + 1) (by simp; omega) (by simp; omega)
    simpa [domWitBound] using this
  rcases h with ⟨w, hinj, hadj⟩ | (⟨v, hne, ⟨w, hinj, hadj⟩, hdist⟩ | ⟨x, y, h1, h2, h3⟩)
  · let ws : List ℕ := List.ofFn w
    refine ⟨Nat.pair 0 (Encodable.encode ws), ?_⟩
    dsimp only [domWitCheck]
    simp only [(hmk 0 ws).1, (hmk 0 ws).2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      listNodupBool_eq_true_iff, allBelow_eq_true_iff]
    refine ⟨⟨by simp [ws], List.nodup_ofFn.mpr hinj⟩, fun i hi => ?_⟩
    rw [hadj_u 0 ws i (by rw [List.length_ofFn]; exact hi)]
    have hget : ws.getD i 0 = w ⟨i, hi⟩ := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi), Option.getD_some]
      exact List.getElem_ofFn (by rw [List.length_ofFn]; exact hi)
    rw [hget]; exact hadj ⟨i, hi⟩
  · rcases hdist with huv | ⟨z, huz, hzv⟩
    · let ws : List ℕ := v :: List.ofFn w
      refine ⟨Nat.pair 1 (Encodable.encode ws), ?_⟩
      dsimp only [domWitCheck]
      simp only [(hmk 1 ws).1, (hmk 1 ws).2, one_ne_zero, ↓reduceIte, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, allBelow_eq_true_iff]
      left; left
      have hget : ∀ k (hk : k < 5), ws.getD (k + 1) 0 = w ⟨k, hk⟩ := fun k hk => by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp only [ws, List.length_cons, List.length_ofFn]; omega),
          Option.getD_some]
        simp only [ws, List.getElem_cons_succ, List.getElem_ofFn]
      refine ⟨⟨⟨⟨by simp [ws], hne⟩, fun i hi j hj heq => ?_⟩, fun i hi => ?_⟩, ?_⟩
      · rw [hget j (by omega), hget i hi] at heq
        have := congrArg Fin.val (hinj heq); simp at this; omega
      · rw [hadj_ww 1 ws 0 (i + 1) (by simp [ws]) (by simp [ws]; omega)]
        simp only [ws, List.getD_cons_zero]
        have h2 : (v :: List.ofFn w).getD (i + 1) 0 = w ⟨i, hi⟩ := hget i hi
        rw [h2]; exact hadj ⟨i, hi⟩
      · rw [hadj_u 1 ws 0 (by simp [ws])]; simpa [ws] using huv
    · let ws : List ℕ := v :: z :: List.ofFn w
      refine ⟨Nat.pair 1 (Encodable.encode ws), ?_⟩
      dsimp only [domWitCheck]
      simp only [(hmk 1 ws).1, (hmk 1 ws).2, one_ne_zero, ↓reduceIte, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, allBelow_eq_true_iff]
      left; right
      have hget : ∀ k (hk : k < 5), ws.getD (k + 2) 0 = w ⟨k, hk⟩ := fun k hk => by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp only [ws, List.length_cons, List.length_ofFn]; omega),
          Option.getD_some]
        simp only [ws, List.getElem_cons_succ, List.getElem_ofFn]
      refine ⟨⟨⟨⟨⟨by simp [ws], hne⟩, fun i hi j hj heq => ?_⟩, fun i hi => ?_⟩, ?_⟩, ?_⟩
      · rw [hget j (by omega), hget i hi] at heq
        have := congrArg Fin.val (hinj heq); simp at this; omega
      · rw [hadj_ww 1 ws 0 (i + 2) (by simp [ws]) (by simp [ws]; omega)]
        simp only [ws, List.getD_cons_zero]
        have h2 : (v :: z :: List.ofFn w).getD (i + 2) 0 = w ⟨i, hi⟩ := hget i hi
        rw [h2]; exact hadj ⟨i, hi⟩
      · rw [hadj_u 1 ws 1 (by simp [ws])]; simpa [ws] using huz
      · rw [hadj_ww 1 ws 1 0 (by simp [ws]) (by simp [ws])]; simpa [ws] using hzv
  · let ws : List ℕ := [x, y]
    refine ⟨Nat.pair 1 (Encodable.encode ws), ?_⟩
    dsimp only [domWitCheck]
    simp only [(hmk 1 ws).1, (hmk 1 ws).2, one_ne_zero, ↓reduceIte, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    right
    refine ⟨⟨⟨by simp [ws], ?_⟩, ?_⟩, ?_⟩
    · rw [hadj_u 1 ws 0 (by simp [ws])]; simpa [ws] using h1
    · rw [hadj_u 1 ws 1 (by simp [ws])]; simpa [ws] using h2
    · rw [hadj_ww 1 ws 0 1 (by simp [ws]) (by simp [ws])]; simpa [ws] using h3

theorem isSimpleGraph_of_mem_codeIsoDiagSet {O : ℕ → ℕ} (hO : O ∈ codeIsoDiagSet) :
    IsSimpleGraph (ofAtomicDiag (L := Language.graph) O) := by
  rcases hO with ⟨O', π, rfl⟩
  rw [ofAtomicDiag_atomicDiag]
  exact (isomorphismInvariant_iff.mp isomorphismInvariant_allGraphs)
    (isoSetoid_iff_exists_perm_smul_eq.mpr ⟨π, rfl⟩) (codeGraphConfig_mem_allGraphs O')

private theorem dom_xor_nonDom_of_mem_codeIsoDiagSet {O : ℕ → ℕ} (hO : O ∈ codeIsoDiagSet) (u : ℕ) :
    (isCodeDom (ofAtomicDiag (L := Language.graph) O) u ∨
      isCodeNonDom (ofAtomicDiag (L := Language.graph) O) u) ∧
    ¬ (isCodeDom (ofAtomicDiag (L := Language.graph) O) u ∧
      isCodeNonDom (ofAtomicDiag (L := Language.graph) O) u) := by
  rcases hO with ⟨O', π, rfl⟩
  rw [ofAtomicDiag_atomicDiag]
  have h1 : isCodeDom (π • codeGraphConfig O') u ↔ isCodeDom (codeGraphConfig O') (π⁻¹ u) := by
    have := isCodeDom_of_perm_smul (c := codeGraphConfig O') (f := π) rfl (π⁻¹ u)
    simpa using this.symm
  have h2 : isCodeNonDom (π • codeGraphConfig O') u ↔
      isCodeNonDom (codeGraphConfig O') (π⁻¹ u) := by
    have := isCodeNonDom_of_perm_smul (c := codeGraphConfig O') (f := π) rfl (π⁻¹ u)
    simpa using this.symm
  rw [h1, h2, isCodeDom_codeGraphConfig_iff, isCodeNonDom_codeGraphConfig_iff]
  exact ⟨em _, fun ⟨ha, hb⟩ => hb ha⟩

theorem infinite_isCodeDom_of_mem_codeIsoDiagSet {O : ℕ → ℕ} (hO : O ∈ codeIsoDiagSet) :
    {u | isCodeDom (ofAtomicDiag (L := Language.graph) O) u}.Infinite := by
  rcases hO with ⟨O', π, rfl⟩
  rw [ofAtomicDiag_atomicDiag]
  have hEq : {u | isCodeDom (π • codeGraphConfig O') u} =
      π '' {v | isCodeDom (codeGraphConfig O') v} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h; refine ⟨π⁻¹ u, ?_, by simp⟩
      have h1 := isCodeDom_of_perm_smul (c := codeGraphConfig O') (f := π) rfl (π⁻¹ u)
      exact h1.mpr (by simpa using h)
    · rintro ⟨v, hv, rfl⟩
      exact (isCodeDom_of_perm_smul (c := codeGraphConfig O') (f := π) rfl v).mp hv
  rw [hEq]
  exact (infinite_isCodeDom_codeGraphConfig O').image π.injective.injOn

/-- Deciding `isCodeDom d u` from `atomicDiag d` is a Turing operator on `codeIsoDiagSet`. -/
theorem isTuringOpOn_isCodeDom :
    IsTuringOpOn codeIsoDiagSet (fun O u =>
      let _ := Classical.dec
      if isCodeDom (ofAtomicDiag (L := Language.graph) O) u then 1 else 0) := by
  have htot : ∀ O ∈ codeIsoDiagSet, ∀ u,
      ∃ code, domWitCheck u code ((List.range (domWitBound u code)).map O) = true := by
    intro O hO u
    have hsg := isSimpleGraph_of_mem_codeIsoDiagSet hO
    have hxor := (dom_xor_nonDom_of_mem_codeIsoDiagSet hO u).1
    rcases hO with ⟨O', π, rfl⟩
    rw [ofAtomicDiag_atomicDiag] at hsg hxor
    exact domWitCheck_complete hsg u hxor
  have hfind := IsTuringOpOn.of_prefix_rfind primrec_domWitBound.to_comp
    primrec_domWitCheck.to_comp htot
  have hpost : Computable (fun code : ℕ => if code.unpair.1 = 0 then 1 else 0) :=
    (Primrec.ite (Primrec.eq.comp primrec_unpairL (.const 0)) (.const 1) (.const 0)).to_comp
  refine (hfind.postcomp_computable hpost).congr fun O hO u => ?_
  have hex := htot O hO u
  dsimp only [Function.comp_apply]
  simp only [hex, ↓reduceDIte]
  suffices ∀ c, domWitCheck u c ((List.range (domWitBound u c)).map O) = true →
      (if c.unpair.1 = 0 then 1 else 0) =
        let _ := Classical.dec
        if isCodeDom (ofAtomicDiag (L := Language.graph) O) u then 1 else 0 by
    apply this
    exact @Nat.find_spec
      (fun m => domWitCheck u m ((List.range (domWitBound u m)).map O) = true)
      (fun _ => Classical.dec _) _
  intro c hspec
  have hsg := isSimpleGraph_of_mem_codeIsoDiagSet hO
  have hdisj := (dom_xor_nonDom_of_mem_codeIsoDiagSet hO u).2
  rcases hO with ⟨O', π, rfl⟩
  rw [ofAtomicDiag_atomicDiag] at hsg hdisj ⊢
  rcases domWitCheck_sound hsg u c hspec with ⟨ht0, hdom⟩ | ⟨ht1, hndom⟩
  · simp [ht0, hdom]
  · have hnot : ¬ isCodeDom (π • codeGraphConfig O') u := fun h => hdisj ⟨h, hndom⟩
    simp [ht1, hnot]

private def countPrefAux (pref : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countPrefAux pref k + if pref.getD k 0 = 0 then 0 else 1

/-- Counting domain vertices `< u` from `atomicDiag d` is a Turing operator on `codeIsoDiagSet`. -/
theorem isTuringOpOn_domCount :
    IsTuringOpOn codeIsoDiagSet (fun O u =>
      let _ := Classical.dec
      Nat.count (isCodeDom (ofAtomicDiag (L := Language.graph) O)) u) := by
  have hcnt_prim : Primrec (fun p : ℕ × List ℕ => countPrefAux p.2 p.1) := by
    have hstep : Primrec (fun q : (ℕ × List ℕ) × (ℕ × ℕ) =>
        q.2.2 + if q.1.2.getD q.2.1 0 = 0 then 0 else 1) :=
      Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.ite
          (Primrec.eq.comp (primrec_getD.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
            (Primrec.fst.comp Primrec.snd))) (.const 0))
          (.const 0) (.const 1))
    exact (Primrec.nat_rec' Primrec.fst (.const 0) hstep.to₂).of_eq fun ⟨n, pref⟩ => by
      have h : ∀ m, Nat.rec 0 (fun k IH => IH + if pref.getD k 0 = 0 then 0 else 1) m =
          countPrefAux pref m := fun m => by
        induction m with
        | zero => rfl
        | succ k ih => dsimp only [countPrefAux]; rw [ih]
      exact h n
  have hcntOp : IsTuringOp (fun χ n => countPrefAux ((List.range n).map χ) n) :=
    IsTuringOp.of_prefix Computable.id hcnt_prim.to_comp
  refine (hcntOp.toOn.comp isTuringOpOn_isCodeDom (fun _ _ => Set.mem_univ _)).congr
    fun O _ u => ?_
  dsimp only [Function.comp_apply]
  have haux : ∀ m ≤ u, countPrefAux ((List.range u).map fun x =>
      let _ := Classical.dec
      if isCodeDom (ofAtomicDiag (L := Language.graph) O) x then 1 else 0) m =
      let _ := Classical.dec; Nat.count (isCodeDom (ofAtomicDiag (L := Language.graph) O)) m := by
    intro m hm
    induction m with
    | zero => simp [countPrefAux]
    | succ k ih =>
      rw [countPrefAux, ih (by omega), Nat.count_succ]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; omega),
        Option.getD_some, List.getElem_map, List.getElem_range]
      by_cases hk : isCodeDom (ofAtomicDiag (L := Language.graph) O) k <;> simp [hk]
  exact haux u le_rfl

/-- Enumerating domain vertices (`Nat.nth`) from `atomicDiag d` is a Turing operator on
`codeIsoDiagSet`. -/
theorem isTuringOpOn_domNth :
    IsTuringOpOn codeIsoDiagSet (fun O v =>
      Nat.nth (isCodeDom (ofAtomicDiag (L := Language.graph) O)) v) := by
  classical
  let S2 := (fun O => join2 (fun u =>
      if isCodeDom (ofAtomicDiag (L := Language.graph) O) u then 1 else 0)
    (fun u =>
      Nat.count (isCodeDom (ofAtomicDiag (L := Language.graph) O)) u)) '' codeIsoDiagSet
  have hjoin := isTuringOpOn_isCodeDom.join2 isTuringOpOn_domCount
  let B : ℕ × ℕ → ℕ := fun p => 2 * p.2 + 2
  let P : ℕ × ℕ × List ℕ → Bool := fun q =>
    decide (q.2.2.getD (2 * q.2.1) 0 = 1) && decide (q.2.2.getD (2 * q.2.1 + 1) 0 = q.1)
  have hB : Computable B :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) Primrec.snd) (.const 2)).to_comp
  have hP : Computable P :=
    (Primrec.and.comp
      (primrec_decide_eq
        (primrec_getD.comp (Primrec.pair (Primrec.snd.comp Primrec.snd)
          (Primrec.nat_mul.comp (.const 2) (Primrec.fst.comp Primrec.snd))))
        (.const 1))
      (primrec_decide_eq
        (primrec_getD.comp (Primrec.pair (Primrec.snd.comp Primrec.snd)
          (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) (Primrec.fst.comp Primrec.snd)))))
        Primrec.fst)).to_comp
  have htot : ∀ O₂ ∈ S2, ∀ v, ∃ u, P (v, u, (List.range (B (v, u))).map O₂) = true := by
    rintro _ ⟨O, hO, rfl⟩ v
    have hinf := infinite_isCodeDom_of_mem_codeIsoDiagSet hO
    let u := Nat.nth (isCodeDom (ofAtomicDiag (L := Language.graph) O)) v
    refine ⟨u, ?_⟩
    dsimp only [P]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by dsimp only [B]; rw [List.length_map, List.length_range]; omega),
      Option.getD_some, List.getElem_map, List.getElem_range, join2_even]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by dsimp only [B]; rw [List.length_map, List.length_range]; omega),
      Option.getD_some, List.getElem_map, List.getElem_range, join2_odd]
    have hmem : isCodeDom (ofAtomicDiag (L := Language.graph) O) u := Nat.nth_mem_of_infinite hinf v
    have hcnt : Nat.count (isCodeDom (ofAtomicDiag (L := Language.graph) O)) u = v :=
      Nat.count_nth_of_infinite hinf v
    simp [hmem, hcnt]
  have hfind := IsTuringOpOn.of_prefix_rfind hB hP htot
  refine (hfind.comp hjoin (fun O hO => ⟨O, hO, rfl⟩)).congr fun O hO v => ?_
  dsimp only [Function.comp_apply]
  have hex := htot _ ⟨O, hO, rfl⟩ v
  simp only [hex, ↓reduceDIte]
  suffices ∀ u, P (v, u, (List.range (B (v, u))).map (join2
      (fun u => if isCodeDom (ofAtomicDiag (L := Language.graph) O) u then 1 else 0)
      (fun u => Nat.count (isCodeDom (ofAtomicDiag (L := Language.graph) O)) u))) = true →
      u = Nat.nth (isCodeDom (ofAtomicDiag (L := Language.graph) O)) v by
    apply this
    exact @Nat.find_spec
      (fun m => P (v, m, (List.range (B (v, m))).map (join2
        (fun u => if isCodeDom (ofAtomicDiag (L := Language.graph) O) u then 1 else 0)
        (fun u => Nat.count (isCodeDom (ofAtomicDiag (L := Language.graph) O)) u))) = true)
      (fun _ => Classical.dec _) _
  intro u hspec
  dsimp only [P] at hspec
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by dsimp only [B]; rw [List.length_map, List.length_range]; omega),
    Option.getD_some, List.getElem_map, List.getElem_range, join2_even] at hspec
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by dsimp only [B]; rw [List.length_map, List.length_range]; omega),
    Option.getD_some, List.getElem_map, List.getElem_range, join2_odd] at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
  have hdom : isCodeDom (ofAtomicDiag (L := Language.graph) O) u := by
    by_contra hnot
    have h1 := hspec.1
    simp [hnot] at h1
  have hcnt : Nat.count (isCodeDom (ofAtomicDiag (L := Language.graph) O)) u = v := hspec.2
  rw [← hcnt]
  exact (Nat.nth_count hdom).symm

end CodingComputability

end Papers.arxiv_2512_09832
