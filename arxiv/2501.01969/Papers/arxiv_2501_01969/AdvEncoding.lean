module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, Alexander Shen,
   Tomasz Steifer, "Optimal bounds for dissatisfaction in perpetual voting", arXiv:2501.01969,
   https://arxiv.org/abs/2501.01969. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01969.GameDeterminacy
public import Papers.arxiv_2501_01969.KolmogorovEncoding

import CslibFrontier.Foundations.Data.Nat.Primrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Push

/-!
# Computable Adversary Strategy and Padded Parallelepiped Encodings

Provides primitive-recursive encodings of finite Adversary strategies (`AdvAssoc`), the
winning-adversary search `findAdvCode`, and the tuple-injective padded conflict parallelepipeds
`encPi` and `memEncPi` used in Section 4 (`main.tex:554-565`) of Alexander Kozachinskiy,
Alexander Shen, and Tomasz Steifer, *Optimal bounds for dissatisfaction in perpetual voting*
(`arXiv:2501.01969`).

## Main definitions

* `Papers.arxiv_2501_01969.toBits`, `Papers.arxiv_2501_01969.toFinBits`: `nHat`-bit binary
  encodings of agent indices.
* `Papers.arxiv_2501_01969.AdvAssoc`: association-list encoding of a finite-horizon Adversary
  strategy.
* `Papers.arxiv_2501_01969.isValidWinningAdv`, `Papers.arxiv_2501_01969.findAdvCode`:
  primitive-recursive validator and partial-recursive search for a winning tuple `C`-conflict
  Adversary strategy.
* `Papers.arxiv_2501_01969.paddedDisapproving`, `Papers.arxiv_2501_01969.encPi`,
  `Papers.arxiv_2501_01969.memEncPi`: tuple-injective padded disapproving sets and encodings.

## Main results

* `Papers.arxiv_2501_01969.toFinBits_injOn`: injectivity of `toFinBits nHat` on `< 2^nHat`.
* `Papers.arxiv_2501_01969.exists_mem_findAdvCode_of_adv`: completeness of `findAdvCode`.
* `Papers.arxiv_2501_01969.encPi_eq_encSet`, `Papers.arxiv_2501_01969.memEncPi_encTuple_iff`:
  exact equivalence between primitive-recursive encodings and Finset parallelepipeds.
-/

public section

namespace Papers.arxiv_2501_01969

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Encodable Denumerable

/-! ### Basic Primitive-Recursive Combinators -/

theorem primrec_pow2 : Primrec fun m : ℕ ↦ 2 ^ m := by
  have hstep : Primrec₂ fun (_ : ℕ) (p : ℕ × ℕ) ↦ 2 * p.2 :=
    Primrec₂.mk <| Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec' Primrec.id (Primrec.const 1) hstep).of_eq fun m ↦ ?_
  dsimp only [id]
  induction m with
  | zero => rfl
  | succ m ih =>
      change 2 * Nat.rec 1 (fun _ IH ↦ 2 * IH) m = 2 ^ (m + 1)
      rw [ih, pow_succ']

theorem primrec_list_filter₂ {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).filter (p a) := by
  have hstep : Primrec₂ fun (a : α) (xs : β × List β) ↦
      bif p a xs.1 then xs.1 :: xs.2 else xs.2 :=
    Primrec₂.mk <| Primrec.cond
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hf (Primrec.const []) hstep).of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldr_cons, List.filter_cons, ih]
      cases p a x <;> rfl

/-- Extract bit `b` of natural number `m`. -/
@[expose] def bitAt (m b : ℕ) : Bool :=
  decide ((m / 2 ^ b) % 2 = 1)

theorem primrec₂_bitAt : Primrec₂ bitAt :=
  Primrec₂.mk <|
    (Primrec.eq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp Primrec.fst (primrec_pow2.comp Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 1)).decide

/-- `nHat`-bit binary representation of `i` as a `List Bool`. -/
def toBits (nHat i : ℕ) : List Bool :=
  (List.range nHat).map (bitAt i)

theorem primrec₂_toBits : Primrec₂ toBits :=
  Primrec₂.mk <|
    Primrec.list_map (Primrec.list_range.comp Primrec.fst)
      (Primrec₂.mk (primrec₂_bitAt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

/-- `nHat`-bit binary representation of `i` as a function `Fin nHat → Bool`. -/
def toFinBits (nHat i : ℕ) : Fin nHat → Bool :=
  fun b ↦ bitAt i b.val

theorem ofFn_toFinBits (nHat i : ℕ) : List.ofFn (toFinBits nHat i) = toBits nHat i := by
  apply List.ext_getElem
  · simp [toBits]
  · intro j hj _
    simp [toBits, toFinBits]

theorem encStr_toFinBits (nHat i : ℕ) : encStr (toFinBits nHat i) = encode (toBits nHat i) := by
  rw [encStr_eq_encode_ofFn, ofFn_toFinBits]

theorem toFinBits_injOn {nHat i j : ℕ} (hi : i < 2 ^ nHat) (hj : j < 2 ^ nHat)
    (heq : toFinBits nHat i = toFinBits nHat j) : i = j := by
  induction nHat generalizing i j with
  | zero => omega
  | succ nHat ih =>
      have h0 : bitAt i 0 = bitAt j 0 := congrFun heq ⟨0, Nat.succ_pos _⟩
      have hmod : i % 2 = j % 2 := by
        simp only [bitAt, pow_zero, Nat.div_one] at h0
        have hi2 : i % 2 = 0 ∨ i % 2 = 1 := by omega
        have hj2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
        rcases hi2 with hi2 | hi2 <;> rcases hj2 with hj2 | hj2 <;> simp_all
      have hdiv : toFinBits nHat (i / 2) = toFinBits nHat (j / 2) := by
        funext b
        have hb : bitAt i (b.val + 1) = bitAt j (b.val + 1) :=
          congrFun heq ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩
        simpa [toFinBits, bitAt, pow_succ', Nat.div_div_eq_div_mul] using hb
      have hq : i / 2 = j / 2 := ih (by rw [pow_succ'] at hi; omega)
        (by rw [pow_succ'] at hj; omega) hdiv
      omega

/-! ### Insertion Sort with Deduplication (`sortDedup`) -/

private def insSortDedup (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x = y then y :: ys
      else y :: insSortDedup x ys

private def sortDedup : List ℕ → List ℕ
  | [] => []
  | x :: xs => insSortDedup x (sortDedup xs)

private theorem primrec₂_insSortDedup : Primrec₂ insSortDedup := by
  have hstep : Primrec₂ fun (a : ℕ × List ℕ) (yl : ℕ × List ℕ × List ℕ) ↦
      bif decide (a.1 < yl.1) then a.1 :: yl.1 :: yl.2.1
      else bif decide (a.1 = yl.1) then yl.1 :: yl.2.1
      else yl.1 :: yl.2.2 :=
    Primrec₂.mk <|
      Primrec.cond
        ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).decide)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.cond
          ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).decide)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  refine Primrec₂.mk <|
    (Primrec.list_rec Primrec.snd
      (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) hstep).of_eq fun p ↦ ?_
  rcases p with ⟨x, L⟩
  dsimp only
  induction L with
  | nil => rfl
  | cons y ys ih =>
      dsimp only at ih ⊢
      rw [ih]
      simp only [insSortDedup]
      by_cases h1 : x < y
      · simp [h1]
      · by_cases h2 : x = y <;> simp [h1, h2]

private theorem primrec_sortDedup : Primrec sortDedup := by
  have hstep : Primrec₂ fun (_ : List ℕ) (xl : ℕ × List ℕ × List ℕ) ↦
      insSortDedup xl.1 xl.2.2 :=
    Primrec₂.mk <|
      primrec₂_insSortDedup.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_rec Primrec.id (Primrec.const []) hstep).of_eq fun L ↦ ?_
  induction L with
  | nil => rfl
  | cons x xs ih =>
      simp only [id] at ih ⊢
      change insSortDedup x (List.recOn xs [] fun b l IH ↦ insSortDedup b IH) =
        insSortDedup x (sortDedup xs)
      exact congrArg (insSortDedup x) ih

private theorem mem_insSortDedup {x z : ℕ} {L : List ℕ} :
    z ∈ insSortDedup x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insSortDedup]
  | cons y ys ih =>
      simp only [insSortDedup]
      split_ifs with h1 h2
      · simp [List.mem_cons]
      · subst h2; simp [List.mem_cons]
      · simp only [List.mem_cons, ih]; tauto

private theorem pairwise_insSortDedup {x : ℕ} {L : List ℕ} (hL : L.Pairwise (· < ·)) :
    (insSortDedup x L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [insSortDedup]
  | cons y ys ih =>
      rw [List.pairwise_cons] at hL
      simp only [insSortDedup]
      split_ifs with h1 h2
      · rw [List.pairwise_cons, List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, hL.1, hL.2⟩
        rcases List.mem_cons.mp hz with rfl | hys
        · exact h1
        · exact lt_trans h1 (hL.1 z hys)
      · exact List.pairwise_cons.mpr hL
      · rw [List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, ih hL.2⟩
        rcases mem_insSortDedup.mp hz with rfl | hys
        · omega
        · exact hL.1 z hys

private theorem mem_sortDedup {z : ℕ} {L : List ℕ} : z ∈ sortDedup L ↔ z ∈ L := by
  induction L with
  | nil => simp [sortDedup]
  | cons x xs ih => simp [sortDedup, mem_insSortDedup, ih]

private theorem pairwise_sortDedup (L : List ℕ) : (sortDedup L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [sortDedup]
  | cons x xs ih => exact pairwise_insSortDedup ih

private theorem eq_of_pairwise_lt_of_mem_iff :
    ∀ {L₁ L₂ : List ℕ}, L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ z, z ∈ L₁ ↔ z ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | x :: _, [], _, _, h => absurd ((h x).mp (List.mem_cons_self ..)) (List.not_mem_nil)
  | x :: xs, y :: ys, h₁, h₂, h => by
      rw [List.pairwise_cons] at h₁ h₂
      have hxy : x = y := by
        have hx2 := (h x).mp (List.mem_cons_self ..)
        have hy1 := (h y).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp hx2 with rfl | hxys
        · rfl
        · rcases List.mem_cons.mp hy1 with rfl | hyxs
          · rfl
          · have := h₁.1 y hyxs; have := h₂.1 x hxys; omega
      subst hxy
      congr 1
      refine eq_of_pairwise_lt_of_mem_iff h₁.2 h₂.2 fun z ↦ ?_
      have hz := h z
      simp only [List.mem_cons] at hz
      constructor
      · intro hzx
        have hne : z ≠ x := Nat.ne_of_gt (h₁.1 z hzx)
        rcases hz.mp (Or.inr hzx) with rfl | hzy
        · exact absurd rfl hne
        · exact hzy
      · intro hzy
        have hne : z ≠ x := Nat.ne_of_gt (h₂.1 z hzy)
        rcases hz.mpr (Or.inr hzy) with rfl | hzx
        · exact absurd rfl hne
        · exact hzx

/-! ### Finite Enumeration Helpers (`prodLists`, `allSeqs`, `shortProgs`) -/

private def prodLists : List (List (List Bool)) → List (List (List Bool))
  | [] => [[]]
  | L :: Ls => (L.map fun x ↦ (prodLists Ls).map (x :: ·)).flatten

private theorem primrec_prodLists : Primrec prodLists := by
  have hstep : Primrec₂ fun (_ : List (List (List Bool)))
      (p : List (List Bool) × List (List (List Bool)) × List (List (List Bool))) ↦
      (p.1.map fun x ↦ p.2.2.map (x :: ·)).flatten :=
    Primrec₂.mk <|
      Primrec.list_flatten.comp <|
        Primrec.list_map (Primrec.fst.comp Primrec.snd)
          (Primrec₂.mk <|
            Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
              (Primrec₂.mk <| Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  refine (Primrec.list_rec Primrec.id (Primrec.const [[]]) hstep).of_eq fun Ls ↦ ?_
  dsimp only [id]
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
      dsimp only at ih ⊢
      rw [ih]; rfl

private theorem mem_prodLists {Ls : List (List (List Bool))} {ts : List (List Bool)} :
    ts ∈ prodLists Ls ↔
      ts.length = Ls.length ∧ ∀ (j : ℕ) (h1 : j < ts.length) (h2 : j < Ls.length),
        ts[j]'h1 ∈ Ls[j]'h2 := by
  induction Ls generalizing ts with
  | nil =>
      simp only [prodLists, List.mem_singleton, List.length_nil]
      constructor
      · rintro rfl; exact ⟨rfl, fun _ h _ ↦ by omega⟩
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | cons L Ls ih =>
      simp only [prodLists, List.mem_flatten, List.mem_map]
      constructor
      · rintro ⟨_, ⟨x, hxL, rfl⟩, hmem⟩
        rcases List.mem_map.mp hmem with ⟨rest, hrest, rfl⟩
        obtain ⟨hlen, hall⟩ := ih.mp hrest
        refine ⟨by simp [hlen], fun j h1 h2 ↦ ?_⟩
        cases j with
        | zero => simpa using hxL
        | succ j => exact hall j (by simpa using h1) (by simpa using h2)
      · rintro ⟨hlen, hall⟩
        cases ts with
        | nil => simp at hlen
        | cons x rest =>
            have hxL : x ∈ L := hall 0 (by simp) (by simp)
            have hrest : rest ∈ prodLists Ls := ih.mpr
              ⟨by simpa using hlen, fun j h1 h2 ↦
                hall (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩
            exact ⟨(prodLists Ls).map (x :: ·), ⟨x, hxL, rfl⟩,
              List.mem_map.mpr ⟨rest, hrest, rfl⟩⟩

/-- All lists of length `m` with entries in `{0, …, b - 1}`. -/
def allSeqs (b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => ((allSeqs b m).map fun s ↦ (List.range b).map fun x ↦ s ++ [x]).flatten

theorem primrec₂_allSeqs : Primrec₂ allSeqs := by
  have hstep : Primrec₂ fun (b : ℕ) (ms : ℕ × List (List ℕ)) ↦
      (ms.2.map fun s ↦ (List.range b).map fun x ↦ s ++ [x]).flatten :=
    Primrec₂.mk <|
      Primrec.list_flatten.comp <|
        Primrec.list_map (Primrec.snd.comp Primrec.snd)
          (Primrec₂.mk <|
            Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
              (Primrec₂.mk <| Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  refine (Primrec.nat_rec (Primrec.const [[]]) hstep).of_eq fun b m ↦ ?_
  dsimp only
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only at ih ⊢
      rw [ih]; rfl

theorem mem_allSeqs {b m : ℕ} {s : List ℕ} :
    s ∈ allSeqs b m ↔ s.length = m ∧ ∀ x ∈ s, x < b := by
  induction m generalizing s with
  | zero =>
      simp only [allSeqs, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | succ m ih =>
      simp only [allSeqs, List.mem_flatten, List.mem_map]
      constructor
      · rintro ⟨_, ⟨s', hs', rfl⟩, hmem⟩
        rcases List.mem_map.mp hmem with ⟨x, hxr, rfl⟩
        have hxb : x < b := List.mem_range.mp hxr
        obtain ⟨hl, hall⟩ := ih.mp hs'
        refine ⟨by simp [hl], fun y hy ↦ ?_⟩
        rcases List.mem_append.mp hy with h1 | h2
        · exact hall y h1
        · rw [List.mem_singleton.mp h2]; exact hxb
      · rintro ⟨hl, hall⟩
        have hne : s ≠ [] := fun h ↦ by simp [h] at hl
        have hsplit := List.dropLast_append_getLast hne
        let s' := s.dropLast
        let x := s.getLast hne
        have hs'_mem : s' ∈ allSeqs b m := ih.mpr
          ⟨by simp [s', hl], fun y hy ↦ hall y (List.mem_of_mem_dropLast hy)⟩
        have hx_lt : x < b := hall x (List.getLast_mem hne)
        exact ⟨(List.range b).map fun y ↦ s' ++ [y], ⟨s', hs'_mem, rfl⟩,
          List.mem_map.mpr ⟨x, List.mem_range.mpr hx_lt, hsplit⟩⟩

/-- All bitstrings of length `m`. -/
private def bitstringsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => ((bitstringsOfLen m).map (false :: ·)) ++ ((bitstringsOfLen m).map (true :: ·))

private theorem primrec_bitstringsOfLen : Primrec bitstringsOfLen := by
  have hstep : Primrec₂ fun (_ : ℕ) (ml : ℕ × List (List Bool)) ↦
      (ml.2.map (false :: ·)) ++ (ml.2.map (true :: ·)) :=
    Primrec₂.mk <|
      Primrec.list_append.comp
        (Primrec.list_map (Primrec.snd.comp Primrec.snd)
          (Primrec₂.mk (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)))
        (Primrec.list_map (Primrec.snd.comp Primrec.snd)
          (Primrec₂.mk (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)))
  refine (Primrec.nat_rec' Primrec.id (Primrec.const [[]]) hstep).of_eq fun m ↦ ?_
  dsimp only [id]
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only at ih ⊢
      rw [ih]; rfl

private theorem mem_bitstringsOfLen {m : ℕ} {p : List Bool} :
    p ∈ bitstringsOfLen m ↔ p.length = m := by
  induction m generalizing p with
  | zero =>
      simp only [bitstringsOfLen, List.mem_singleton]
      exact ⟨fun h ↦ by simp [h], fun h ↦ List.eq_nil_of_length_eq_zero h⟩
  | succ m ih =>
      simp only [bitstringsOfLen, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;> simp [ih.mp hq]
      · intro hlen
        cases p with
        | nil => simp at hlen
        | cons b q =>
            have hq : q ∈ bitstringsOfLen m := ih.mpr (by simpa using hlen)
            cases b
            · exact Or.inl ⟨q, hq, rfl⟩
            · exact Or.inr ⟨q, hq, rfl⟩

/-- All bitstrings of length strictly less than `l`. -/
def shortProgs (l : ℕ) : List (List Bool) :=
  ((List.range l).map bitstringsOfLen).flatten

theorem primrec_shortProgs : Primrec shortProgs :=
  Primrec.list_flatten.comp <|
    Primrec.list_map Primrec.list_range (primrec_bitstringsOfLen.comp Primrec.snd).to₂

theorem mem_shortProgs {l : ℕ} {p : List Bool} :
    p ∈ shortProgs l ↔ p.length < l := by
  simp only [shortProgs, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨m, hml, rfl⟩, hp⟩
    rw [mem_bitstringsOfLen.mp hp]; exact hml
  · intro hlt
    exact ⟨bitstringsOfLen p.length, ⟨p.length, hlt, rfl⟩, mem_bitstringsOfLen.mpr rfl⟩

/-! ### Finite Association-List Adversary Strategies (`main.tex:554`) -/

/-- Finite association-list representation of a `T`-round Adversary strategy. -/
abbrev AdvAssoc : Type := List (List ℕ × List (List Bool))

/-- Look up the profile played by `assoc` after choice prefix `pref`. -/
def lookupProf : AdvAssoc → List ℕ → List (List Bool)
  | [], _ => []
  | (p, v) :: rest, pref => if p = pref then v else lookupProf rest pref

theorem primrec₂_lookupProf : Primrec₂ lookupProf := by
  have hstep : Primrec₂ fun (a : AdvAssoc × List ℕ)
      (pvr : (List ℕ × List (List Bool)) × AdvAssoc × List (List Bool)) ↦
      bif decide (pvr.1.1 = a.2) then pvr.1.2 else pvr.2.2 :=
    Primrec₂.mk <|
      Primrec.cond
        ((Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst)).decide)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine Primrec₂.mk <|
    (Primrec.list_rec Primrec.fst (Primrec.const []) hstep).of_eq fun a ↦ ?_
  rcases a with ⟨assoc, pref⟩
  dsimp only
  induction assoc with
  | nil => rfl
  | cons pv rest ih =>
      rcases pv with ⟨p, v⟩
      dsimp only at ih ⊢
      rw [ih]
      simp only [lookupProf]
      by_cases h : p = pref <;> simp [h]

/-- Whether agent `i` disapproves option `θ` in an encoded profile `prof`. -/
def disapproves (prof : List (List Bool)) (i θ : ℕ) : Bool :=
  !((prof.getD i []).getD θ false)

theorem primrec_disapproves :
    Primrec fun a : List (List Bool) × (ℕ × ℕ) ↦ disapproves a.1 a.2.1 a.2.2 :=
  Primrec.not.comp <|
    (Primrec.list_getD false).comp
      ((Primrec.list_getD []).comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)

/-- Check whether `k`-tuple `tup` is in conflict in encoded profile `prof`. -/
private def tupleInConfAt (k : ℕ) (prof : List (List Bool)) (tup : List ℕ) : Bool :=
  (List.range k).all fun θ ↦ disapproves prof (tup.getD θ 0) θ

private theorem primrec₂_tupleInConfAt (k : ℕ) : Primrec₂ (tupleInConfAt k) :=
  Primrec₂.mk <|
    Primrec.list_all (Primrec.const (List.range k))
      (Primrec₂.mk <|
        primrec_disapproves.comp
          (Primrec.pair (Primrec.fst.comp Primrec.fst)
            (Primrec.pair ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
              Primrec.snd)))

/-- List of `T` profiles produced by `assoc` against choice sequence `seq`. -/
private def seqProfs (T : ℕ) (assoc : AdvAssoc) (seq : List ℕ) : List (List (List Bool)) :=
  (List.range T).map fun r ↦ lookupProf assoc (seq.take r)

private theorem primrec_seqProfs :
    Primrec fun p : (ℕ × AdvAssoc) × List ℕ ↦ seqProfs p.1.1 p.1.2 p.2 :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
    (Primrec₂.mk <|
      primrec₂_lookupProf.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))

/-- Check tuple conflict bound `≤ C` on profile list `profs` across all `k`-tuples in `Fin N`. -/
private def profsConfOk (k N C : ℕ) (profs : List (List (List Bool))) : Bool :=
  (allSeqs N k).all fun tup ↦ decide ((profs.filter fun prof ↦ tupleInConfAt k prof tup).length ≤ C)

private theorem primrec_profsConfOk (k : ℕ) :
    Primrec fun p : (ℕ × ℕ) × List (List (List Bool)) ↦ profsConfOk k p.1.1 p.1.2 p.2 :=
  Primrec.list_all
    (primrec₂_allSeqs.comp (Primrec.fst.comp Primrec.fst) (Primrec.const k))
    (Primrec₂.mk <|
      (Primrec.nat_le.comp
        (Primrec.list_length.comp
          (primrec_list_filter₂ (Primrec.snd.comp Primrec.fst)
            (Primrec₂.mk <| (primrec₂_tupleInConfAt k).comp
              Primrec.snd (Primrec.snd.comp Primrec.fst))))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).decide)

/-- Check that some agent `i < N` is dissatisfied at least `D` times on `(profs, seq)`. -/
private def profsWinOk (N D : ℕ) (profs : List (List (List Bool))) (seq : List ℕ) : Bool :=
  (List.range N).any fun i ↦
    decide (D ≤ ((List.range profs.length).filter fun r ↦
      disapproves (profs.getD r []) i (seq.getD r 0)).length)

private theorem primrec_profsWinOk :
    Primrec fun p : (ℕ × ℕ) × (List (List (List Bool)) × List ℕ) ↦
      profsWinOk p.1.1 p.1.2 p.2.1 p.2.2 :=
  Primrec.list_any (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
    (Primrec₂.mk <|
      (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.list_length.comp
          (primrec_list_filter₂
            (Primrec.list_range.comp
              (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
            (Primrec₂.mk <|
              primrec_disapproves.comp
                (Primrec.pair
                  ((Primrec.list_getD []).comp
                    (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                    Primrec.snd)
                  (Primrec.pair (Primrec.snd.comp Primrec.fst)
                    ((Primrec.list_getD 0).comp
                      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                      Primrec.snd))))))).decide)

/-- Primitive-recursive validator checking that `assoc` encodes a valid tuple `C`-conflict
Adversary strategy over `T` rounds with `N` agents forcing dissatisfaction at least `D`
(for `params = [N, T, C, D]`). -/
def isValidWinningAdv (k : ℕ) (params : List ℕ) (assoc : AdvAssoc) : Bool :=
  let N := params.getD 0 0
  let T := params.getD 1 0
  let C := params.getD 2 0
  let D := params.getD 3 0
  (allSeqs k T).all fun seq ↦
    let profs := seqProfs T assoc seq
    profsConfOk k N C profs && profsWinOk N D profs seq

theorem isValidWinningAdv_conf {k N T C D : ℕ} {assoc : AdvAssoc}
    (hadv : isValidWinningAdv k [N, T, C, D] assoc = true)
    {seq : List ℕ} (hseq : seq ∈ allSeqs k T) {tup : List ℕ} (htup : tup ∈ allSeqs N k) :
    ((List.range T).filter fun r ↦
      (List.range k).all fun θ ↦
        disapproves (lookupProf assoc (seq.take r)) (tup.getD θ 0) θ).length ≤ C := by
  simp only [isValidWinningAdv, profsConfOk, seqProfs, tupleInConfAt, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hadv
  have h1 := (hadv seq hseq).1 tup htup
  simpa [List.filter_map, Function.comp_def] using h1

theorem isValidWinningAdv_win {k N T C D : ℕ} {assoc : AdvAssoc}
    (hadv : isValidWinningAdv k [N, T, C, D] assoc = true)
    {seq : List ℕ} (hseq : seq ∈ allSeqs k T) :
    ∃ i < N, D ≤ ((List.range T).filter fun r ↦
      disapproves (lookupProf assoc (seq.take r)) i (seq.getD r 0)).length := by
  simp only [isValidWinningAdv, profsWinOk, seqProfs, List.getD_cons_zero, List.getD_cons_succ,
    Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq] at hadv
  obtain ⟨i, hiN, hcnt⟩ := (hadv seq hseq).2
  refine ⟨i, hiN, ?_⟩
  have hfilt :
      ((List.range (((List.range T).map fun r ↦ lookupProf assoc (seq.take r)).length)).filter
        fun r ↦ disapproves (((List.range T).map fun r ↦ lookupProf assoc (seq.take r)).getD r [])
          i (seq.getD r 0)) =
      ((List.range T).filter fun r ↦
        disapproves (lookupProf assoc (seq.take r)) i (seq.getD r 0)) := by
    rw [List.length_map, List.length_range]
    refine List.filter_congr fun r hr ↦ ?_
    have hrT : r < T := List.mem_range.mp hr
    simp [List.getD_eq_getElem?_getD, hrT]
  rwa [← hfilt]

theorem primrec₂_isValidWinningAdv (k : ℕ) : Primrec₂ (isValidWinningAdv k) := by
  have hget : ∀ idx : ℕ, Primrec fun p : List ℕ × AdvAssoc ↦ p.1.getD idx 0 :=
    fun idx ↦ (Primrec.list_getD 0).comp Primrec.fst (Primrec.const idx)
  have hprofs : Primrec fun q : (List ℕ × AdvAssoc) × List ℕ ↦
      seqProfs (q.1.1.getD 1 0) q.1.2 q.2 :=
    primrec_seqProfs.comp
      (Primrec.pair (Primrec.pair (hget 1 |>.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
        Primrec.snd)
  have hseq : Primrec₂ fun (p : List ℕ × AdvAssoc) (seq : List ℕ) ↦
      profsConfOk k (p.1.getD 0 0) (p.1.getD 2 0) (seqProfs (p.1.getD 1 0) p.2 seq) &&
      profsWinOk (p.1.getD 0 0) (p.1.getD 3 0) (seqProfs (p.1.getD 1 0) p.2 seq) seq :=
    Primrec₂.mk <|
      Primrec.and.comp
        ((primrec_profsConfOk k).comp
          (Primrec.pair (Primrec.pair (hget 0 |>.comp Primrec.fst) (hget 2 |>.comp Primrec.fst))
            hprofs))
        (primrec_profsWinOk.comp
          (Primrec.pair (Primrec.pair (hget 0 |>.comp Primrec.fst) (hget 3 |>.comp Primrec.fst))
            (Primrec.pair hprofs Primrec.snd)))
  exact Primrec₂.mk <|
    Primrec.list_all (primrec₂_allSeqs.comp (Primrec.const k) (hget 1)) hseq

private def isValidWinningAdvCode (k : ℕ) (params : List ℕ) (code : ℕ) : Bool :=
  match decode (α := AdvAssoc) code with
  | some assoc => isValidWinningAdv k params assoc
  | Option.none => false

private theorem primrec₂_isValidWinningAdvCode (k : ℕ) :
    Primrec₂ (isValidWinningAdvCode k) :=
  Primrec₂.mk <|
    (Primrec.option_casesOn (Primrec.decode.comp Primrec.snd) (Primrec.const false)
      (Primrec₂.mk <| (primrec₂_isValidWinningAdv k).comp
        (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq fun p ↦ by
      simp only [isValidWinningAdvCode]
      cases decode (α := AdvAssoc) p.2 <;> rfl

/-- Search for the least code of a valid tuple `C`-conflict Adversary strategy forcing
dissatisfaction at least `D` (for `params = [N, T, C, D]`). -/
def findAdvCode (k : ℕ) (params : List ℕ) : Part ℕ :=
  Nat.rfind fun code ↦ Part.some (isValidWinningAdvCode k params code)

theorem partrec_findAdvCode (k : ℕ) : Partrec (findAdvCode k) :=
  Partrec.rfind (primrec₂_isValidWinningAdvCode k).to_comp.partrec

private theorem lookupProf_map_pair (f : List ℕ → List (List Bool)) :
    ∀ (L : List (List ℕ)) (a : List ℕ), a ∈ L →
      lookupProf (L.map fun x ↦ (x, f x)) a = f a
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, a, h => by
      simp only [List.map_cons, lookupProf]
      by_cases hxa : x = a
      · subst hxa; simp
      · simp only [hxa, ↓reduceIte]
        exact lookupProf_map_pair f xs a ((List.mem_cons.mp h).resolve_left (Ne.symm hxa))

/-- Any winning valid tuple `C`-conflict Adversary strategy `τ` yields a code accepted by
`isValidWinningAdvCode`, so `findAdvCode` halts on `[N, T, C, D]`. -/
theorem exists_mem_findAdvCode_of_adv {k N T C D : ℕ} (hk : 0 < k) {τ : AdvStrategy k N}
    (hvalid : IsValidTupleAdvStrategy C T τ)
    (hwin : ∀ θ : Fin T → Fin k, ∃ i : Fin N,
      D ≤ (Finset.univ.filter fun r : Fin T ↦ θ r ∉ profilesOfAdv τ θ r i).card) :
    ∃ code : ℕ, code ∈ findAdvCode k [N, T, C, D] ∧
      isValidWinningAdv k [N, T, C, D] ((decode (α := AdvAssoc) code).getD []) = true := by
  let encProf : Profile k N → List (List Bool) := fun p ↦
    (List.range N).map fun i ↦
      (List.range k).map fun θ ↦
        if hi : i < N then if hθ : θ < k then decide (⟨θ, hθ⟩ ∈ p ⟨i, hi⟩) else false else false
  let toFinList : List ℕ → List (Fin k) := fun pref ↦
    pref.map fun x ↦ if hx : x < k then ⟨x, hx⟩ else ⟨0, hk⟩
  let allPrefs : List (List ℕ) := ((List.range T).map (allSeqs k)).flatten
  let assoc : AdvAssoc := allPrefs.map fun pref ↦ (pref, encProf (τ (toFinList pref)))
  have hlookup : ∀ (seq : List ℕ), seq.length = T → (∀ x ∈ seq, x < k) →
      ∀ r : ℕ, r < T →
        lookupProf assoc (seq.take r) = encProf (τ (toFinList (seq.take r))) := by
    intro seq hslen hsbound r hr
    have hmem : seq.take r ∈ allPrefs := by
      simp only [allPrefs, List.mem_flatten, List.mem_map, List.mem_range]
      refine ⟨allSeqs k r, ⟨r, hr, rfl⟩, mem_allSeqs.mpr ⟨?_, fun x hx ↦
        hsbound x (List.mem_of_mem_take hx)⟩⟩
      rw [List.length_take, hslen, Nat.min_eq_left (Nat.le_of_lt hr)]
    exact lookupProf_map_pair _ allPrefs _ hmem
  have hdis_eq : ∀ (p : Profile k N) (i : ℕ) (hi : i < N) (θ : ℕ) (hθ : θ < k),
      disapproves (encProf p) i θ = decide (⟨θ, hθ⟩ ∉ p ⟨i, hi⟩) := by
    intro p i hi θ hθ
    simp only [disapproves, encProf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, List.getElem?_range hθ, Option.map_some, Option.getD_some,
      hi, hθ, ↓reduceDIte]
    by_cases hm : ⟨θ, hθ⟩ ∈ p ⟨i, hi⟩ <;> simp [hm]
  have hvalid_assoc : isValidWinningAdv k [N, T, C, D] assoc = true := by
    simp only [isValidWinningAdv, profsConfOk, profsWinOk, List.getD_cons_zero, List.getD_cons_succ,
      Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    intro seq hseq
    obtain ⟨hslen, hsbound⟩ := mem_allSeqs.mp hseq
    let θfun : Fin T → Fin k := fun r ↦
      ⟨seq[r.val]'(hslen ▸ r.isLt), hsbound _ (List.getElem_mem (hslen ▸ r.isLt))⟩
    have hpref_eq : ∀ r : Fin T,
        toFinList (seq.take r.val) =
          List.ofFn fun j : Fin r.val ↦ θfun ⟨j.val, lt_trans j.isLt r.isLt⟩ := by
      intro r
      apply List.ext_getElem
      · simp [toFinList, hslen, Nat.le_of_lt r.isLt]
      · intro j hj _
        have hjr : j < r.val := by
          simpa [toFinList, hslen, Nat.le_of_lt r.isLt] using hj
        have hlt : seq[j]'(hslen ▸ lt_trans hjr r.isLt) < k :=
          hsbound _ (List.getElem_mem (hslen ▸ lt_trans hjr r.isLt))
        simp only [toFinList, List.getElem_map, List.getElem_take, List.getElem_ofFn, θfun, hlt,
          ↓reduceDIte]
    have hprof_r : ∀ r : Fin T,
        lookupProf assoc (seq.take r.val) = encProf (profilesOfAdv τ θfun r) := by
      intro r
      rw [hlookup seq hslen hsbound r.val r.isLt, profilesOfAdv_apply, hpref_eq r]
    have hprofs_len : (seqProfs T assoc seq).length = T := by simp [seqProfs]
    constructor
    · intro tup htup
      obtain ⟨htlen, htbound⟩ := mem_allSeqs.mp htup
      let afun : Fin k → Fin N := fun θ ↦
        ⟨tup[θ.val]'(htlen ▸ θ.isLt), htbound _ (List.getElem_mem (htlen ▸ θ.isLt))⟩
      have hfilt_eq :
          ((seqProfs T assoc seq).filter fun prof ↦ tupleInConfAt k prof tup).length =
            ((List.range T).filter fun r ↦
              tupleInConfAt k (lookupProf assoc (seq.take r)) tup).length := by
        simp only [seqProfs, List.filter_map, List.length_map, Function.comp_def]
      rw [hfilt_eq]
      have hcard_eq :
          ((List.range T).filter fun r ↦
            tupleInConfAt k (lookupProf assoc (seq.take r)) tup).length =
          tupleConflictCount (profilesOfAdv τ θfun) afun := by
        rw [tupleConflictCount_eq_card]
        have hnd : ((List.range T).filter fun r ↦
            tupleInConfAt k (lookupProf assoc (seq.take r)) tup).Nodup :=
          List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun r hr ↦ ⟨r, by
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hr; exact hr.1⟩)
          ?_ ?_ ?_
        · intro r hr
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, tupleInConfAt,
            List.all_eq_true] at hr
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun θ ↦ ?_⟩
          have hdis := hr.2 θ.val θ.isLt
          rw [hprof_r ⟨r, hr.1⟩] at hdis
          have hθlt : θ.val < tup.length := by omega
          have htget : tup.getD θ.val 0 = (afun θ).val := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hθlt]
            rfl
          rw [htget, hdis_eq _ (afun θ).val (afun θ).isLt θ.val θ.isLt, decide_eq_true_eq] at hdis
          exact hdis
        · intro r₁ _ r₂ _ heq
          exact congrArg Fin.val heq
        · intro r hr
          rw [Finset.mem_filter] at hr
          refine ⟨r.val, ?_, Fin.ext rfl⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, tupleInConfAt,
            List.all_eq_true]
          refine ⟨r.isLt, fun θ hθ ↦ ?_⟩
          rw [hprof_r r]
          have hθlt : θ < tup.length := by omega
          have htget : tup.getD θ 0 = (afun ⟨θ, hθ⟩).val := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hθlt]
            rfl
          rw [htget, hdis_eq _ (afun ⟨θ, hθ⟩).val (afun ⟨θ, hθ⟩).isLt θ hθ, decide_eq_true_eq]
          exact hr.2 ⟨θ, hθ⟩
      rw [hcard_eq]
      rw [isValidTupleAdvStrategy_iff] at hvalid
      exact (tupleConflictCount_le_tupleConflictNumber _ afun).trans (hvalid θfun)
    · obtain ⟨i, hi⟩ := hwin θfun
      refine ⟨i.val, i.isLt, ?_⟩
      rw [hprofs_len]
      have hcard_eq :
          ((List.range T).filter fun r ↦
            disapproves ((seqProfs T assoc seq).getD r []) i.val (seq.getD r 0)).length =
          (Finset.univ.filter fun r : Fin T ↦ θfun r ∉ profilesOfAdv τ θfun r i).card := by
        have hnd : ((List.range T).filter fun r ↦
            disapproves ((seqProfs T assoc seq).getD r []) i.val (seq.getD r 0)).Nodup :=
          List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun r hr ↦ ⟨r, by
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hr; exact hr.1⟩)
          ?_ ?_ ?_
        · intro r hr
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hr
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hrT : r < T := hr.1
          have hdis := hr.2
          have hgetp : (seqProfs T assoc seq).getD r [] =
              encProf (profilesOfAdv τ θfun ⟨r, hrT⟩) := by
            simp only [seqProfs, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hrT, Option.map_some, Option.getD_some]
            exact hprof_r ⟨r, hrT⟩
          have hrseq : r < seq.length := by omega
          have hsget : seq.getD r 0 = (θfun ⟨r, hrT⟩).val := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrseq]
            rfl
          rw [hgetp, hsget, hdis_eq _ i.val i.isLt _ (θfun ⟨r, hrT⟩).isLt,
            decide_eq_true_eq] at hdis
          exact hdis
        · intro r₁ _ r₂ _ heq
          exact congrArg Fin.val heq
        · intro r hr
          rw [Finset.mem_filter] at hr
          refine ⟨r.val, ?_, Fin.ext rfl⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
          refine ⟨r.isLt, ?_⟩
          have hgetp : (seqProfs T assoc seq).getD r.val [] = encProf (profilesOfAdv τ θfun r) := by
            simp only [seqProfs, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range r.isLt, Option.map_some, Option.getD_some]
            exact hprof_r r
          have hrseq : r.val < seq.length := by omega
          have hsget : seq.getD r.val 0 = (θfun r).val := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrseq]
            rfl
          rw [hgetp, hsget, hdis_eq _ i.val i.isLt _ (θfun r).isLt, decide_eq_true_eq]
          exact hr.2
      rw [hcard_eq]
      exact hi
  have hcode_ok : isValidWinningAdvCode k [N, T, C, D] (encode assoc) = true := by
    simp [isValidWinningAdvCode, hvalid_assoc]
  have hdom : (findAdvCode k [N, T, C, D]).Dom :=
    Nat.rfind_dom.mpr ⟨encode assoc, Part.mem_some_iff.mpr hcode_ok.symm, fun {_} _ ↦ trivial⟩
  refine ⟨(findAdvCode k [N, T, C, D]).get hdom, Part.get_mem hdom, ?_⟩
  have hspec := (Nat.mem_rfind.mp (Part.get_mem hdom)).1
  have htrue : isValidWinningAdvCode k [N, T, C, D] ((findAdvCode k [N, T, C, D]).get hdom) =
      true := (Part.mem_some_iff.mp hspec).symm
  simp only [isValidWinningAdvCode] at htrue
  cases hdec : decode (α := AdvAssoc) ((findAdvCode k [N, T, C, D]).get hdom) with
  | none => rw [hdec] at htrue; simp at htrue
  | some a => rw [hdec] at htrue; simpa using htrue

/-! ### Tuple-Injective Padding and Parallelepiped Encoding (`main.tex:556-565`) -/

/-- List of agent indices disapproving option `θ` in round `r` of the tuple-injective padded game:
original disapproving agents `< N` together with the unique dummy agent `N + r * k + θ`. -/
def disapprovingAgents (k N r θ : ℕ) (prof : List (List Bool)) : List ℕ :=
  ((List.range N).filter fun i ↦ disapproves prof i θ) ++ [N + r * k + θ]

theorem mem_disapprovingAgents {k N r θ i : ℕ} {prof : List (List Bool)} :
    i ∈ disapprovingAgents k N r θ prof ↔
      (i < N ∧ disapproves prof i θ = true) ∨ i = N + r * k + θ := by
  simp [disapprovingAgents]

theorem primrec₂_disapprovingAgents (k : ℕ) :
    Primrec₂ fun (args : List ℕ) (prof : List (List Bool)) ↦
      disapprovingAgents k (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) prof := by
  have hN : Primrec fun p : List ℕ × List (List Bool) ↦ p.1.getD 0 0 :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 0)
  have hr : Primrec fun p : List ℕ × List (List Bool) ↦ p.1.getD 1 0 :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 1)
  have hθ : Primrec fun p : List ℕ × List (List Bool) ↦ p.1.getD 2 0 :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 2)
  have hfilt : Primrec fun p : List ℕ × List (List Bool) ↦
      (List.range (p.1.getD 0 0)).filter fun i ↦ disapproves p.2 i (p.1.getD 2 0) :=
    primrec_list_filter₂ (Primrec.list_range.comp hN)
      (Primrec₂.mk <| primrec_disapproves.comp
        (Primrec.pair (Primrec.snd.comp Primrec.fst)
          (Primrec.pair Primrec.snd (hθ.comp Primrec.fst))))
  have hdummy : Primrec fun p : List ℕ × List (List Bool) ↦
      p.1.getD 0 0 + p.1.getD 1 0 * k + p.1.getD 2 0 :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp hN (Primrec.nat_mul.comp hr (Primrec.const k))) hθ
  exact Primrec₂.mk <| Primrec.list_concat.comp hfilt hdummy

/-- The padded disapproving set `S^r_θ ⊆ Fin nHat → Bool` (`main.tex:563`). -/
def paddedDisapproving (k nHat N r : ℕ) (prof : List (List Bool)) :
    Fin k → Finset (Fin nHat → Bool) :=
  fun θ ↦ ((disapprovingAgents k N r θ.val prof).map (toFinBits nHat)).toFinset

theorem mem_paddedDisapproving {k nHat N r : ℕ} {prof : List (List Bool)} {θ : Fin k}
    {x : Fin nHat → Bool} :
    x ∈ paddedDisapproving k nHat N r prof θ ↔
      ∃ i ∈ disapprovingAgents k N r θ.val prof, toFinBits nHat i = x := by
  simp [paddedDisapproving]

theorem parallelepiped_padded_nonempty (k nHat N r : ℕ) (prof : List (List Bool)) :
    (parallelepiped (paddedDisapproving k nHat N r prof)).Nonempty :=
  ⟨fun θ ↦ toFinBits nHat (N + r * k + θ.val),
    mem_parallelepiped.mpr fun θ ↦
      mem_paddedDisapproving.mpr ⟨N + r * k + θ.val, by simp [disapprovingAgents], rfl⟩⟩

/-- Primitive-recursive computation of `encSet (parallelepiped (paddedDisapproving ...))` for
`args = [nHat, N, r]`. -/
def encPi (k : ℕ) (args : List ℕ) (prof : List (List Bool)) : ℕ :=
  let nHat := args.getD 0 0
  let N := args.getD 1 0
  let r := args.getD 2 0
  let coords : List (List (List Bool)) :=
    (List.range k).map fun θ ↦ (disapprovingAgents k N r θ prof).map (toBits nHat)
  encode (sortDedup ((prodLists coords).map encode))

theorem primrec₂_encPi (k : ℕ) : Primrec₂ (encPi k) := by
  have hnHat : Primrec fun p : List ℕ × List (List Bool) ↦ p.1.getD 0 0 :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 0)
  have hN : Primrec fun p : List ℕ × List (List Bool) ↦ p.1.getD 1 0 :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 1)
  have hr : Primrec fun p : List ℕ × List (List Bool) ↦ p.1.getD 2 0 :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 2)
  have hdis : Primrec₂ fun (p : List ℕ × List (List Bool)) (θ : ℕ) ↦
      disapprovingAgents k (p.1.getD 1 0) (p.1.getD 2 0) θ p.2 :=
    Primrec₂.mk <| (primrec₂_disapprovingAgents k).comp
      (Primrec.list_cons.comp (hN.comp Primrec.fst)
        (Primrec.list_cons.comp (hr.comp Primrec.fst)
          (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
      (Primrec.snd.comp Primrec.fst)
  have hcoords : Primrec fun p : List ℕ × List (List Bool) ↦
      (List.range k).map fun θ ↦
        (disapprovingAgents k (p.1.getD 1 0) (p.1.getD 2 0) θ p.2).map (toBits (p.1.getD 0 0)) :=
    Primrec.list_map (Primrec.const (List.range k))
      (Primrec₂.mk <|
        Primrec.list_map hdis
          (Primrec₂.mk <| primrec₂_toBits.comp
            (hnHat.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
  exact Primrec₂.mk <|
    Primrec.encode.comp <| primrec_sortDedup.comp <|
      Primrec.list_map (primrec_prodLists.comp hcoords) (Primrec.encode.comp Primrec.snd).to₂

theorem encPi_eq_encSet (k nHat N r : ℕ) (prof : List (List Bool)) :
    encPi k [nHat, N, r] prof = encSet (parallelepiped (paddedDisapproving k nHat N r prof)) := by
  rw [encSet_eq_encode_sort]
  unfold encPi
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  congr 1
  set coords : List (List (List Bool)) :=
    (List.range k).map fun θ ↦ (disapprovingAgents k N r θ prof).map (toBits nHat)
  set P := parallelepiped (paddedDisapproving k nHat N r prof)
  have hlt1 : (sortDedup ((prodLists coords).map encode)).Pairwise (· < ·) := pairwise_sortDedup _
  have hlt2 : ((P.image encTuple).sort (· ≤ ·)).Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort (P.image encTuple) (· ≤ ·)
    have hnd := Finset.sort_nodup (P.image encTuple) (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro a b ha hb hab
    exact lt_of_le_of_ne (hle a b ha hb hab) fun heq ↦
      Nat.ne_of_lt hab ((List.Nodup.getElem_inj_iff hnd).mp heq)
  refine eq_of_pairwise_lt_of_mem_iff hlt1 hlt2 fun m ↦ ?_
  rw [mem_sortDedup, Finset.mem_sort, Finset.mem_image, List.mem_map]
  constructor
  · rintro ⟨ts, hts, rfl⟩
    obtain ⟨hlen, hall⟩ := mem_prodLists.mp hts
    have hklen : ts.length = k := by simpa [coords] using hlen
    have hcoord : ∀ j : Fin k, ∃ i ∈ disapprovingAgents k N r j.val prof,
        toBits nHat i = ts[j.val]'(hklen ▸ j.isLt) := by
      intro j
      have hm := hall j.val (hklen ▸ j.isLt) (by simp [coords, j.isLt])
      simp only [coords, List.getElem_map, List.getElem_range, List.mem_map] at hm
      exact hm
    choose ifun hifun_mem hifun_eq using hcoord
    let t : Fin k → (Fin nHat → Bool) := fun j ↦ toFinBits nHat (ifun j)
    refine ⟨t, mem_parallelepiped.mpr fun j ↦
      mem_paddedDisapproving.mpr ⟨ifun j, hifun_mem j, rfl⟩, ?_⟩
    rw [encTuple_eq_encode_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [hklen]
    · intro j hj _
      have hjk : j < k := by simpa using hj
      simp only [List.getElem_ofFn, t, ofFn_toFinBits, hifun_eq ⟨j, hjk⟩]
  · rintro ⟨t, htP, rfl⟩
    refine ⟨List.ofFn fun j : Fin k ↦ List.ofFn (t j), ?_, (encTuple_eq_encode_ofFn t).symm⟩
    refine mem_prodLists.mpr ⟨by simp [coords], fun j h1 h2 ↦ ?_⟩
    have hjk : j < k := by simpa using h1
    simp only [coords, List.getElem_ofFn, List.getElem_map, List.getElem_range, List.mem_map]
    obtain ⟨i, hi, heq⟩ := mem_paddedDisapproving.mp (mem_parallelepiped.mp htP ⟨j, hjk⟩)
    exact ⟨i, hi, by rw [← ofFn_toFinBits, heq]⟩

/-- Primitive-recursive check that encoded tuple `eTup` belongs to `P^r`
(for `args = [nHat, N, r, eTup]`). -/
def memEncPi (k : ℕ) (args : List ℕ) (prof : List (List Bool)) : Bool :=
  let nHat := args.getD 0 0
  let N := args.getD 1 0
  let r := args.getD 2 0
  let eTup := args.getD 3 0
  match decode (α := List (List Bool)) eTup with
  | Option.none => false
  | some bsList =>
      decide (bsList.length = k) &&
      (List.range k).all fun θ ↦
        ((disapprovingAgents k N r θ prof).map (toBits nHat)).any fun bs ↦
          decide (bs = bsList.getD θ [])

theorem primrec₂_memEncPi (k : ℕ) : Primrec₂ (memEncPi k) := by
  have hnHat : Primrec fun p : List ℕ × List (List Bool) ↦ p.1.getD 0 0 :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 0)
  have hN : Primrec fun p : List ℕ × List (List Bool) ↦ p.1.getD 1 0 :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 1)
  have hr : Primrec fun p : List ℕ × List (List Bool) ↦ p.1.getD 2 0 :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 2)
  have heTup : Primrec fun p : List ℕ × List (List Bool) ↦ p.1.getD 3 0 :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 3)
  have hdis : Primrec₂ fun (p : (List ℕ × List (List Bool)) × List (List Bool)) (θ : ℕ) ↦
      (disapprovingAgents k (p.1.1.getD 1 0) (p.1.1.getD 2 0) θ p.1.2).map
        (toBits (p.1.1.getD 0 0)) :=
    Primrec₂.mk <|
      Primrec.list_map
        ((primrec₂_disapprovingAgents k).comp
          (Primrec.list_cons.comp (hN.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.list_cons.comp (hr.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec₂.mk <| primrec₂_toBits.comp
          (hnHat.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)
  have hcheck_θ : Primrec₂ fun (p : (List ℕ × List (List Bool)) × List (List Bool)) (θ : ℕ) ↦
      ((disapprovingAgents k (p.1.1.getD 1 0) (p.1.1.getD 2 0) θ p.1.2).map
        (toBits (p.1.1.getD 0 0))).any fun bs ↦ decide (bs = p.2.getD θ []) :=
    Primrec₂.mk <|
      Primrec.list_any hdis
        (Primrec₂.mk <| (Primrec.eq.comp Primrec.snd
          ((Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst))).decide)
  have hsome : Primrec₂ fun (p : List ℕ × List (List Bool)) (bsList : List (List Bool)) ↦
      decide (bsList.length = k) &&
      (List.range k).all fun θ ↦
        ((disapprovingAgents k (p.1.getD 1 0) (p.1.getD 2 0) θ p.2).map
          (toBits (p.1.getD 0 0))).any fun bs ↦ decide (bs = bsList.getD θ []) :=
    Primrec₂.mk <|
      Primrec.and.comp
        ((Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const k)).decide)
        (Primrec.list_all (Primrec.const (List.range k)) hcheck_θ)
  exact Primrec₂.mk <|
    (Primrec.option_casesOn (Primrec.decode.comp heTup) (Primrec.const false) hsome).of_eq
      fun p ↦ by
        simp only [memEncPi]
        cases decode (α := List (List Bool)) (p.1.getD 3 0) <;> rfl

theorem memEncPi_encTuple_iff {k nHat N r : ℕ} {prof : List (List Bool)}
    {t : Fin k → (Fin nHat → Bool)} :
    memEncPi k [nHat, N, r, encTuple t] prof = true ↔
      t ∈ parallelepiped (paddedDisapproving k nHat N r prof) := by
  rw [encTuple_eq_encode_ofFn]
  simp only [memEncPi, List.getD_cons_zero, List.getD_cons_succ, encodek,
    Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, true_and, List.all_eq_true,
    List.mem_range, List.any_eq_true, List.mem_map, mem_parallelepiped, mem_paddedDisapproving]
  constructor
  · intro h θ
    obtain ⟨bs, ⟨i, hi, rfl⟩, hbs⟩ := h θ.val θ.isLt
    have hget : (List.ofFn fun j : Fin k ↦ List.ofFn (t j)).getD θ.val [] = List.ofFn (t θ) := by
      simp [List.getD_eq_getElem?_getD, θ.isLt]
    rw [hget, ← ofFn_toFinBits] at hbs
    exact ⟨i, hi, List.ofFn_injective hbs⟩
  · intro h θ hθ
    obtain ⟨i, hi, heq⟩ := h ⟨θ, hθ⟩
    refine ⟨toBits nHat i, ⟨i, hi, rfl⟩, ?_⟩
    simp [List.getD_eq_getElem?_getD, hθ, ← ofFn_toFinBits, heq]

end Papers.arxiv_2501_01969
