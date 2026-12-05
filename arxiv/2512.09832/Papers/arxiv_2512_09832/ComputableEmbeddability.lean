/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work):
  Title: Dichotomy results for classes of countable graphs
  Author(s): Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko,
    Dino Rossegger
  Source: https://arxiv.org/abs/2512.09832 (arXiv:2512.09832v2)
  Copyright (c) 2026 Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko,
    Dino Rossegger (retained under CC BY 4.0)
  Source License: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
  Legal Code: https://creativecommons.org/licenses/by/4.0/legalcode
  Warranty Disclaimer: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
  Modifications: Adapted into a Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2512_09832.ExistentialTypes
public import Papers.arxiv_2512_09832.GraphFormulaCode
public import Papers.arxiv_2512_09832.Preliminaries

/-!
# Computable Embeddability Condition for Well-Quasi-Ordered Classes

This module proves **Theorem 3.6** (`theorem:ceccondition`, `theorem:p4freecec`) and
**Proposition 3.3** (`proposition:p3freecec`) of Cipriani–Fokina–Harrison-Trainor–Ko–Rossegger:
- `classHasCEC_of_wqo_computable`: If `K` is a class of countable simple graphs whose finite
  substructures form a computable class (`IsComputableFinClass K`) and whose finite extensions over
  every finite substructure are well-quasi-ordered, then `K` satisfies the computable embeddability
  condition (`ClassHasCEC K`).
- `classHasCEC_free_pathGraph_four`: `Free(P₄)` satisfies c.e.c.
- `classHasCEC_free_pathGraph_three` and `isSigmaSmall_free_pathGraph_three`: `Free(P₃)` satisfies
  c.e.c. and is `Σ`-small.
-/

public section

open FirstOrder FirstOrder.Language SimpleGraph Set List
open TauCeti TauCeti.RelationalConfiguration

namespace Papers.arxiv_2512_09832

/-! ### 1. Primitive recursive combinators and bitmask encoding of finite graphs -/

section BitmaskEncoding

/-- Natural-number exponentiation is primitive recursive. -/
theorem primrec_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) => q.2 * p.1) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hrec : Primrec (fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * p.1) p.2) :=
    Primrec.nat_rec' Primrec.snd (.const 1) hstep
  exact hrec.of_eq fun ⟨a, b⟩ => by
    induction b with
    | zero => rfl
    | succ b ih => simp [pow_succ, ih]

/-- Deciding equality of two primitive recursive functions yields a primitive recursive `Bool`. -/
theorem primrec_decide_eq_val {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a = g a)) := by
  have h : Primrec (fun a => if f a = g a then true else false) :=
    Primrec.ite (PrimrecRel.comp Primrec.eq hf hg) (.const true) (.const false)
  exact h.of_eq fun a => by by_cases heq : f a = g a <;> simp [heq]

/-- Deciding inequality of two primitive recursive functions yields a primitive recursive `Bool`. -/
theorem primrec_decide_ne_val {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a ≠ g a)) :=
  (Primrec.not.comp (primrec_decide_eq_val hf hg)).of_eq fun a => by
    by_cases heq : f a = g a <;> simp [heq]

/-- A finite conjunction (`List.all`) of primitive recursive `Bool` predicates over a fixed finite
list is primitive recursive. -/
theorem primrec_list_all {α β : Type*} [Primcodable α] {l : List β}
    {P : β → α → Bool} (hP : ∀ b ∈ l, Primrec (P b)) :
    Primrec (fun a => l.all fun b => P b a) := by
  induction l with
  | nil => exact Primrec.const true
  | cons b bs ih =>
    have h1 := Primrec.and.comp (hP b (by simp)) (ih fun b' hb' => hP b' (by simp [hb']))
    simpa [List.all_cons] using h1

/-- Extract bit `k` of a natural number `mask`. -/
@[expose] def bitAt (mask k : ℕ) : Bool :=
  decide ((mask / 2 ^ k) % 2 = 1)

/-- Adjacency test on `{0, ..., n - 1}` encoded by `mask`. -/
@[expose] def adjMask (n mask u v : ℕ) : Bool :=
  decide (u ≠ v) && bitAt mask (min u v * n + max u v)

theorem adjMask_eq (n mask u v : ℕ) :
    adjMask n mask u v = (decide (u ≠ v) && bitAt mask (min u v * n + max u v)) := rfl

/-- The simple graph on `Fin n` decoded from bitmask `mask`. -/
@[expose] def finGraphOfMask (n mask : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ bitAt mask (min i.val j.val * n + max i.val j.val) = true
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by simpa [min_comm, max_comm] using h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adjMask_eq_true_iff {n mask : ℕ} (i j : Fin n) :
    adjMask n mask i.val j.val = true ↔ (finGraphOfMask n mask).Adj i j := by
  simp [adjMask, finGraphOfMask, Fin.ext_iff]

/-- Base-`b` digit `i` of `w`. -/
@[expose] def baseDigit (b w i : ℕ) : ℕ :=
  (w / b ^ i) % b

theorem baseDigit_lt {b : ℕ} (hb : 0 < b) (w i : ℕ) : baseDigit b w i < b :=
  Nat.mod_lt _ hb

theorem exists_baseDigits {b : ℕ} (hb : 0 < b) :
    ∀ {r : ℕ} (f : Fin r → Fin b),
      ∃ w < b ^ r, ∀ i : Fin r, baseDigit b w i.val = (f i).val
  | 0, _ => ⟨0, by simp, fun i => i.elim0⟩
  | r + 1, f => by
    obtain ⟨w, hw, hdig⟩ := exists_baseDigits hb (fun i : Fin r => f i.succ)
    refine ⟨(f 0).val + b * w, ?_, ?_⟩
    · have h1 : (f 0).val < b := (f 0).isLt
      have h2 : (f 0).val + b * w < b + b * w := by omega
      have h3 : b + b * w = b * (w + 1) := by ring
      have h4 : b * (w + 1) ≤ b * b ^ r := Nat.mul_le_mul_left b hw
      have h5 : b * b ^ r = b ^ (r + 1) := by rw [pow_succ']
      omega
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp [baseDigit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
      · intro j
        simp only [baseDigit, Fin.val_succ, pow_succ']
        rw [← Nat.div_div_eq_div_mul]
        have hdiv : ((f 0).val + b * w) / b = w := by
          rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (f 0).isLt, zero_add]
        rw [hdiv]
        exact hdig j

private theorem sum_pow_two_lt {N : ℕ} (T : Finset ℕ) (hT : ∀ k ∈ T, k < N) :
    ∑ k ∈ T, 2 ^ k < 2 ^ N := by
  have hsub : T ⊆ Finset.range N := fun k hk => Finset.mem_range.mpr (hT k hk)
  have hle : ∑ k ∈ T, 2 ^ k ≤ ∑ k ∈ Finset.range N, 2 ^ k :=
    Finset.sum_le_sum_of_subset hsub
  have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.range M, 2 ^ k + 1 = 2 ^ M := fun M => by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := hgeom N
  omega

private theorem bitAt_sum_pow_two (T : Finset ℕ) (k : ℕ) :
    bitAt (∑ j ∈ T, 2 ^ j) k = decide (k ∈ T) := by
  classical
  let Tlt := T.filter (· < k)
  let Tgt := T.filter (k < ·)
  let Teq := T.filter (· = k)
  have hpart : ∑ j ∈ T, 2 ^ j =
      (∑ j ∈ Tlt, 2 ^ j) + (∑ j ∈ Teq, 2 ^ j) + (∑ j ∈ Tgt, 2 ^ j) := by
    have h1 : T = Tlt ∪ (Teq ∪ Tgt) := by
      ext j
      simp only [Tlt, Teq, Tgt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        rcases lt_trichotomy j k with h | h | h
        · exact .inl ⟨hj, h⟩
        · exact .inr (.inl ⟨hj, h⟩)
        · exact .inr (.inr ⟨hj, h⟩)
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hd1 : Disjoint Tlt (Teq ∪ Tgt) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Tlt, Teq, Tgt, Finset.mem_union, Finset.mem_filter] at hj1 hj2
      omega
    have hd2 : Disjoint Teq Tgt := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Teq, Tgt, Finset.mem_filter] at hj1 hj2
      omega
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
  have hlt : ∑ j ∈ Tlt, 2 ^ j < 2 ^ k :=
    sum_pow_two_lt Tlt (fun j hj => (Finset.mem_filter.mp hj).2)
  have hdvd : 2 ^ (k + 1) ∣ ∑ j ∈ Tgt, 2 ^ j := by
    refine Finset.dvd_sum fun j hj => ?_
    exact pow_dvd_pow 2 (Finset.mem_filter.mp hj).2
  obtain ⟨q, hq⟩ := hdvd
  have hteq : ∑ j ∈ Teq, 2 ^ j = if k ∈ T then 2 ^ k else 0 := by
    by_cases hk : k ∈ T
    · have : Teq = {k} := by
        ext j; simp only [Teq, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hk, h⟩⟩
      simp [this, hk]
    · have : Teq = ∅ := by
        ext j; simp only [Teq, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hj, rfl⟩; exact hk hj
      simp [this, hk]
  have hpos : 0 < 2 ^ k := by positivity
  rw [bitAt, hpart, hteq, hq]
  by_cases hk : k ∈ T
  · simp only [hk, ↓reduceIte, decide_true, decide_eq_true_eq]
    have heq : (∑ j ∈ Tlt, 2 ^ j) + 2 ^ k + 2 ^ (k + 1) * q =
        (∑ j ∈ Tlt, 2 ^ j) + 2 ^ k * (1 + 2 * q) := by rw [pow_succ]; ring
    rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
    omega
  · simp only [hk, ↓reduceIte, add_zero, decide_false, decide_eq_false_iff_not]
    have heq : (∑ j ∈ Tlt, 2 ^ j) + 2 ^ (k + 1) * q =
        (∑ j ∈ Tlt, 2 ^ j) + 2 ^ k * (2 * q) := by rw [pow_succ]; ring
    rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
    omega

/-- Every finite simple graph on `Fin n` is realized by some bitmask `< 2 ^ (n * n)`. -/
theorem exists_mask_finGraphOfMask {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ mask < 2 ^ (n * n), finGraphOfMask n mask = G := by
  classical
  let pairs : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1.val < p.2.val ∧ G.Adj p.1 p.2
  let codeOf : Fin n × Fin n → ℕ := fun p => p.1.val * n + p.2.val
  let T : Finset ℕ := pairs.image codeOf
  refine ⟨∑ k ∈ T, 2 ^ k, ?_, ?_⟩
  · refine sum_pow_two_lt T fun k hk => ?_
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hk
    have h1 : p.1.val + 1 ≤ n := p.1.isLt
    have h2 : p.2.val < n := p.2.isLt
    dsimp only [codeOf]
    nlinarith
  · ext i j
    simp only [finGraphOfMask, bitAt_sum_pow_two, decide_eq_true_eq]
    constructor
    · rintro ⟨hne, hmem⟩
      obtain ⟨p, hp, hcode⟩ := Finset.mem_image.mp hmem
      have hp' := (Finset.mem_filter.mp hp).2
      have hdiv : (min i.val j.val * n + max i.val j.val) / n = min i.val j.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le _) i.isLt),
          Nat.div_eq_of_lt (max_lt i.isLt j.isLt), add_zero]
      have hdivp : (p.1.val * n + p.2.val) / n = p.1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le _) p.1.isLt),
          Nat.div_eq_of_lt p.2.isLt, add_zero]
      have hmod : (min i.val j.val * n + max i.val j.val) % n = max i.val j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (max_lt i.isLt j.isLt)]
      have hmodp : (p.1.val * n + p.2.val) % n = p.2.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
      have hmin : p.1.val = min i.val j.val := by
        dsimp only [codeOf] at hcode
        rw [← hdivp, hcode, hdiv]
      have hmax : p.2.val = max i.val j.val := by
        dsimp only [codeOf] at hcode
        rw [← hmodp, hcode, hmod]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hi : p.1 = i := Fin.ext (by rw [hmin, min_eq_left hlt.le])
        have hj : p.2 = j := Fin.ext (by rw [hmax, max_eq_right hlt.le])
        exact hi ▸ hj ▸ hp'.2
      · have hj : p.1 = j := Fin.ext (by rw [hmin, min_eq_right hgt.le])
        have hi : p.2 = i := Fin.ext (by rw [hmax, max_eq_left hgt.le])
        exact (hj ▸ hi ▸ hp'.2).symm
    · intro hadj
      have hne : i ≠ j := hadj.ne
      refine ⟨hne, Finset.mem_image.mpr ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, ?_⟩
        simp [codeOf, min_eq_left hlt.le, max_eq_right hlt.le]
      · refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hadj.symm⟩, ?_⟩
        simp [codeOf, min_eq_right hgt.le, max_eq_left hgt.le]

theorem primrec_bitAt : Primrec₂ bitAt := by
  have hpow : Primrec₂ (fun (_ : ℕ) (k : ℕ) => 2 ^ k) :=
    primrec_pow.comp (.const 2) Primrec.snd
  have hdiv : Primrec₂ (fun mask k : ℕ => mask / 2 ^ k) :=
    Primrec.nat_div.comp Primrec.fst hpow
  have hmod : Primrec₂ (fun mask k : ℕ => (mask / 2 ^ k) % 2) :=
    Primrec.nat_mod.comp hdiv (.const 2)
  exact primrec_decide_eq_val hmod (.const 1)

theorem primrec_baseDigit : Primrec (fun p : (ℕ × ℕ) × ℕ => baseDigit p.1.1 p.1.2 p.2) := by
  have hpow : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1 ^ p.2) :=
    primrec_pow.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hdiv : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2 / p.1.1 ^ p.2) :=
    Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) hpow
  exact Primrec.nat_mod.comp hdiv (Primrec.fst.comp Primrec.fst)

theorem primrec_adjMask :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => adjMask p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hmin : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => min p.2.1 p.2.2) :=
    Primrec.nat_min.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hmax : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => max p.2.1 p.2.2) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hidx : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      min p.2.1 p.2.2 * p.1.1 + max p.2.1 p.2.2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hmin (Primrec.fst.comp Primrec.fst)) hmax
  have hne : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.2.1 ≠ p.2.2)) :=
    primrec_decide_ne_val (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hbit : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      bitAt p.1.2 (min p.2.1 p.2.2 * p.1.1 + max p.2.1 p.2.2)) :=
    primrec_bitAt.comp (Primrec.snd.comp Primrec.fst) hidx
  exact Primrec.and.comp hne hbit

/-- Bounded existential search over `i < bound` for a Bool-valued predicate. -/
@[expose] def existsLt {α : Type*} (g : α → ℕ → Bool) (a : α) : ℕ → Bool
  | 0 => false
  | b + 1 => existsLt g a b || g a b

theorem existsLt_eq_true_iff {α : Type*} (g : α → ℕ → Bool) (a : α) :
    ∀ b : ℕ, existsLt g a b = true ↔ ∃ i < b, g a i = true
  | 0 => by simp [existsLt]
  | b + 1 => by
    simp only [existsLt, Bool.or_eq_true, existsLt_eq_true_iff g a b]
    constructor
    · rintro (⟨i, hi, hg⟩ | hg)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hg⟩
      · exact ⟨b, Nat.lt_succ_self b, hg⟩
    · rintro ⟨i, hi, hg⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact .inl ⟨i, hlt, hg⟩
      · exact .inr hg

theorem primrec_existsLt {α : Type*} [Primcodable α] {g : α → ℕ → Bool}
    (hg : Primrec₂ g) : Primrec₂ (existsLt g) := by
  have hstep : Primrec₂ (fun (p : α × ℕ) (q : ℕ × Bool) => q.2 || g p.1 q.1) :=
    Primrec.or.comp (Primrec.snd.comp Primrec.snd)
      (hg.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  have hrec : Primrec (fun p : α × ℕ =>
      Nat.rec (motive := fun _ => Bool) false (fun b acc => acc || g p.1 b) p.2) :=
    Primrec.nat_rec' Primrec.snd (.const false) hstep
  exact hrec.of_eq fun ⟨a, b⟩ => by
    induction b with
    | zero => rfl
    | succ b ih => simp [existsLt, ih]

theorem computable_existsLt {α : Type*} [Primcodable α] {g : α → ℕ → Bool}
    (hg : Computable₂ g) : Computable₂ (existsLt g) := by
  have hle : Primrec (fun p : (α × ℕ) × ℕ => decide (p.1.2 ≤ p.2)) :=
    (Primrec.ite (PrimrecRel.comp Primrec.nat_le (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (.const true) (.const false)).of_eq fun p => by by_cases h : p.1.2 ≤ p.2 <;> simp [h]
  have hpred : Computable₂ (fun (ab : α × ℕ) (i : ℕ) => g ab.1 i || decide (ab.2 ≤ i)) :=
    Primrec.or.to_comp.comp
      (hg.comp (Computable.fst.comp Computable.fst) Computable.snd) hle.to_comp
  have hr : Partrec (fun ab : α × ℕ =>
      Nat.rfind (fun i => Part.some (g ab.1 i || decide (ab.2 ≤ i)))) :=
    Partrec.rfind hpred
  have hlt : Primrec₂ (fun (ab : α × ℕ) (m : ℕ) => decide (m < ab.2)) :=
    (Primrec.ite
      (PrimrecRel.comp Primrec.nat_lt Primrec.snd (Primrec.snd.comp Primrec.fst))
      (.const true) (.const false)).of_eq fun p => by by_cases h : p.2 < p.1.2 <;> simp [h]
  have hbind : Partrec (fun ab : α × ℕ =>
      (Nat.rfind (fun i => Part.some (g ab.1 i || decide (ab.2 ≤ i)))).bind
        fun m => Part.some (decide (m < ab.2))) :=
    hr.bind hlt.to_comp
  exact hbind.of_eq fun ⟨a, b⟩ => by
    obtain ⟨n, hn, hnle⟩ :=
      Nat.rfind_min' (p := fun i => g a i || decide (b ≤ i)) (m := b) (by simp)
    have hrEq : Nat.rfind (fun i => Part.some (g a i || decide (b ≤ i))) = Part.some n :=
      Part.eq_some_iff.mpr hn
    rw [hrEq, Part.bind_some]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, existsLt_eq_true_iff]
    constructor
    · intro hlt_n
      have hspec : (g a n || decide (b ≤ n)) = true :=
        (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hspec
      rcases hspec with hgn | hge
      · exact ⟨n, hlt_n, hgn⟩
      · omega
    · rintro ⟨i, hib, hgi⟩
      by_contra hge
      have hmin : (g a i || decide (b ≤ i)) = false :=
        (Part.mem_some_iff.mp (Nat.rfind_min hn (m := i) (by omega))).symm
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hmin
      exact absurd hgi (by simp [hmin.1])

/-- A class `K` of countable graphs has a computable finite substructure class `K^{fin}` if
testing whether `finGraphOfMask n mask` embeds into some member of `K` is computable. -/
@[expose] def IsComputableFinClass (K : Set (RelationalConfiguration Language.graph ℕ)) : Prop :=
  ComputablePred fun p : ℕ × ℕ =>
    IsFinSubstructOf K ⟨p.1, (finGraphOfMask p.1 p.2).structure⟩

theorem isComputableFinClass_iff (K : Set (RelationalConfiguration Language.graph ℕ)) :
    IsComputableFinClass K ↔
      ComputablePred fun p : ℕ × ℕ =>
        IsFinSubstructOf K ⟨p.1, (finGraphOfMask p.1 p.2).structure⟩ :=
  Iff.rfl

end BitmaskEncoding

/-! ### 2. Linking `IsExistential` to `stripEx` and `evalQFCodes` -/

section ExistentialPrefix

/-- Apply `m` existential quantifiers on the outside of a bounded formula with `n + m` bound
variables. -/
@[expose] def exsFormulaFrom {L : Language} {α : Type*} :
    ∀ (n m : ℕ), L.BoundedFormula α (n + m) → L.BoundedFormula α n
  | _, 0, ψ => ψ
  | n, m + 1, ψ => (exsFormulaFrom (n + 1) m (ψ.castLE (by omega))).ex

private theorem isQF_castLE {L : Language} {α : Type*} {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    {ψ : L.BoundedFormula α n₁} (hqf : ψ.IsQF) : (ψ.castLE h).IsQF := by
  induction hqf with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih1 ih2 => exact ih1.imp ih2

theorem exsFormulaFrom_isExistential {L : Language} {α : Type*} :
    ∀ (n m : ℕ) {ψ : L.BoundedFormula α (n + m)},
      ψ.IsQF → (exsFormulaFrom n m ψ).IsExistential
  | _, 0, _, h => h.isExistential
  | n, m + 1, _, h => (exsFormulaFrom_isExistential (n + 1) m (isQF_castLE (by omega) h)).ex

theorem exists_exsFormulaFrom_of_isExistential {L : Language} {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsExistential →
      ∃ (m : ℕ) (ψ : L.BoundedFormula α (n + m)), ψ.IsQF ∧ exsFormulaFrom n m ψ = φ
  | _, _, .of_isQF h => ⟨0, _, h, rfl⟩
  | n, _, .ex (φ := φ) h => by
    obtain ⟨m, ψ, hqf, hEq⟩ := exists_exsFormulaFrom_of_isExistential h
    refine ⟨m + 1, ψ.castLE (by omega), isQF_castLE (by omega) hqf, ?_⟩
    simp only [exsFormulaFrom, BoundedFormula.castLE_castLE, BoundedFormula.castLE_rfl, hEq]

theorem exsFormulaFrom_realize_iff {L : Language} {α : Type*} {M : Type*} [L.Structure M]
    (v : α → M) :
    ∀ (n m : ℕ) (ψ : L.BoundedFormula α (n + m)) (ys : Fin n → M),
      (exsFormulaFrom n m ψ).Realize v ys ↔
        ∃ xs : Fin m → M, ψ.Realize v (Fin.append ys xs)
  | n, 0, ψ, ys => by
    simp only [exsFormulaFrom]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      have happ : Fin.append ys (Fin.elim0 : Fin 0 → M) = ys := by
        ext ⟨i, hi⟩
        have hi' : i < n := by omega
        simp [Fin.append, Fin.addCases, hi']
      rwa [happ]
    · rintro ⟨xs, h⟩
      have happ : Fin.append ys xs = ys := by
        ext ⟨i, hi⟩
        have hi' : i < n := by omega
        simp [Fin.append, Fin.addCases, hi']
      rwa [happ] at h
  | n, m + 1, ψ, ys => by
    simp only [exsFormulaFrom, BoundedFormula.realize_ex]
    constructor
    · rintro ⟨x, hx⟩
      rw [exsFormulaFrom_realize_iff v (n + 1) m] at hx
      obtain ⟨xs, hxs⟩ := hx
      rw [BoundedFormula.realize_castLE_of_eq (by omega)] at hxs
      refine ⟨Fin.cons x xs, ?_⟩
      have hvec : (Fin.append (Fin.snoc ys x) xs ∘ Fin.cast (by omega)) =
          Fin.append ys (Fin.cons x xs) := by
        refine funext (Fin.addCases (fun i => ?_) (fun j => Fin.cases ?_ (fun j' => ?_) j))
        · have h1 : (Fin.cast (by omega : n + (m + 1) = n + 1 + m) (Fin.castAdd (m + 1) i)) =
              Fin.castAdd m (Fin.castSucc i) := Fin.ext rfl
          simp only [Function.comp_apply, h1, Fin.append_left, Fin.snoc_castSucc]
        · have h1 : (Fin.cast (by omega : n + (m + 1) = n + 1 + m) (Fin.natAdd n 0)) =
              Fin.castAdd m (Fin.last n) := Fin.ext (by simp)
          simp only [Function.comp_apply, h1, Fin.append_left, Fin.append_right,
            Fin.snoc_last, Fin.cons_zero]
        · have h1 : (Fin.cast (by omega : n + (m + 1) = n + 1 + m) (Fin.natAdd n j'.succ)) =
              Fin.natAdd (n + 1) j' := Fin.ext (by simp; omega)
          simp only [Function.comp_apply, h1, Fin.append_right, Fin.cons_succ]
      rwa [hvec] at hxs
    · rintro ⟨xs, hxs⟩
      refine ⟨xs 0, ?_⟩
      rw [exsFormulaFrom_realize_iff v (n + 1) m]
      refine ⟨Fin.tail xs, ?_⟩
      rw [BoundedFormula.realize_castLE_of_eq (by omega)]
      have hvec : (Fin.append (Fin.snoc ys (xs 0)) (Fin.tail xs) ∘ Fin.cast (by omega)) =
          Fin.append ys xs := by
        refine funext (Fin.addCases (fun i => ?_) (fun j => Fin.cases ?_ (fun j' => ?_) j))
        · have h1 : (Fin.cast (by omega : n + (m + 1) = n + 1 + m) (Fin.castAdd (m + 1) i)) =
              Fin.castAdd m (Fin.castSucc i) := Fin.ext rfl
          simp only [Function.comp_apply, h1, Fin.append_left, Fin.snoc_castSucc]
        · have h1 : (Fin.cast (by omega : n + (m + 1) = n + 1 + m) (Fin.natAdd n 0)) =
              Fin.castAdd m (Fin.last n) := Fin.ext (by simp)
          simp only [Function.comp_apply, h1, Fin.append_left, Fin.append_right, Fin.snoc_last]
        · have h1 : (Fin.cast (by omega : n + (m + 1) = n + 1 + m) (Fin.natAdd n j'.succ)) =
              Fin.natAdd (n + 1) j' := Fin.ext (by simp; omega)
          simp only [Function.comp_apply, h1, Fin.append_right, Fin.tail]
      rwa [hvec]

private theorem listEncode_castLE_eq {k r₁ r₂ : ℕ} (he : r₁ = r₂)
    (θ : Language.graph.BoundedFormula (Fin k) r₁) :
    (θ.castLE he.le).listEncode.map Encodable.encode = θ.listEncode.map Encodable.encode := by
  subst he; simp

theorem stripExLoop_exsFormulaFrom {k : ℕ} :
    ∀ (m n fuel : ℕ) {ψ : Language.graph.BoundedFormula (Fin k) (n + m)},
      ψ.IsQF → m ≤ fuel →
      stripExLoop fuel (n, (exsFormulaFrom n m ψ).listEncode.map Encodable.encode) =
        (n + m, ψ.listEncode.map Encodable.encode)
  | 0, n, fuel, ψ, hqf, _ => by
    simp only [exsFormulaFrom, Nat.add_zero]
    exact stripExLoop_eq_of_isQF hqf fuel
  | m + 1, n, 0, _, _, hle => absurd hle (by omega)
  | m + 1, n, fuel + 1, ψ, hqf, hle => by
    have hstep := stripOneEx_ex (exsFormulaFrom (n + 1) m (ψ.castLE (by omega)))
    simp only [exsFormulaFrom, stripExLoop_succ, hstep]
    have ih := stripExLoop_exsFormulaFrom m (n + 1) fuel
      (ψ := ψ.castLE (by omega)) (isQF_castLE (by omega) hqf) (by omega)
    rw [ih]
    refine Prod.ext (by omega) ?_
    exact listEncode_castLE_eq (by omega) ψ

private theorem length_exsFormulaFrom_ge {k : ℕ} :
    ∀ (m n : ℕ) (ψ : Language.graph.BoundedFormula (Fin k) (n + m)),
      m ≤ ((exsFormulaFrom n m ψ).listEncode.map Encodable.encode).length
  | 0, _, _ => Nat.zero_le _
  | m + 1, n, ψ => by
    have hstep := stripOneEx_ex (exsFormulaFrom (n + 1) m (ψ.castLE (by omega)))
    have heq := stripOneEx_eq_some_iff.mp hstep
    have ih := length_exsFormulaFrom_ge m (n + 1) (ψ.castLE (by omega))
    simp only [exsFormulaFrom] at heq ⊢
    rw [heq]
    simp only [List.length_cons, List.length_append]
    omega

/-- `stripEx` recovers the exact existential prefix length `r` and QF body code list of any
existential graph formula `φ`. -/
theorem stripEx_exsFormulaFrom_zero {k r : ℕ}
    {ψ : Language.graph.BoundedFormula (Fin k) r} (hqf : ψ.IsQF) :
    stripEx ((exsFormulaFrom 0 r (ψ.castLE (by omega))).listEncode.map Encodable.encode) =
      (r, ψ.listEncode.map Encodable.encode) := by
  rw [stripEx_eq]
  have hle := length_exsFormulaFrom_ge r 0 (ψ.castLE (by omega))
  have h := stripExLoop_exsFormulaFrom r 0 _ (ψ := ψ.castLE (by omega))
    (isQF_castLE (by omega) hqf) hle
  rw [h]
  exact Prod.ext (Nat.zero_add r) (listEncode_castLE_eq (by omega) ψ)

/-- Conversely, if `stripExLoop fuel (n, L) = (r, L')`, then `r = n + m` and any formula encoding
to `L'` wraps via `exsFormulaFrom n m` to encode to `L`. -/
theorem listEncode_exsFormulaFrom_of_stripExLoop {k : ℕ} :
    ∀ (fuel n : ℕ) (L : List ℕ) (r : ℕ) (L' : List ℕ),
      stripExLoop fuel (n, L) = (r, L') →
      ∃ m : ℕ, r = n + m ∧
        ∀ (ψ : Language.graph.BoundedFormula (Fin k) (n + m)),
          ψ.listEncode.map Encodable.encode = L' →
          (exsFormulaFrom n m ψ).listEncode.map Encodable.encode = L
  | 0, n, L, r, L', h => by
    simp only [stripExLoop, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨0, rfl, fun ψ hψ => by simpa [exsFormulaFrom] using hψ⟩
  | fuel + 1, n, L, r, L', h => by
    simp only [stripExLoop] at h
    cases h1 : stripOneEx n L with
    | none =>
      rw [h1] at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨0, rfl, fun ψ hψ => by simpa [exsFormulaFrom] using hψ⟩
    | some L1 =>
      rw [h1] at h
      have hL := stripOneEx_eq_some_iff.mp h1
      obtain ⟨m, hm, hrec⟩ := listEncode_exsFormulaFrom_of_stripExLoop fuel (n + 1) L1 r L' h
      refine ⟨m + 1, by omega, fun ψ hψ => ?_⟩
      have hψ' : (ψ.castLE (by omega : n + (m + 1) ≤ n + 1 + m)).listEncode.map
          Encodable.encode = L' := by
        rw [listEncode_castLE_eq (by omega) ψ, hψ]
      have hL1eq := hrec (ψ.castLE (by omega)) hψ'
      have hex := stripOneEx_ex (exsFormulaFrom (n + 1) m (ψ.castLE (by omega)))
      have hL2 := stripOneEx_eq_some_iff.mp hex
      simp only [exsFormulaFrom]
      rw [hL2, hL1eq, hL]

end ExistentialPrefix

/-! ### 3. Theorem 3.6 and Proposition 3.3 -/

section Theorem36

/-- Convert a `Language.graph.Embedding` between two `SimpleGraph` structures into a `SimpleGraph`
induced embedding, and vice versa. -/
@[expose] def graphEmbEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    (@FirstOrder.Language.Embedding Language.graph V W G.structure H.structure) ≃ (G ↪g H) where
  toFun f :=
    { toFun := f
      inj' := @FirstOrder.Language.Embedding.injective Language.graph V W G.structure H.structure f
      map_rel_iff' := fun {u v} => by
        let _ : Language.graph.Structure V := G.structure
        let _ : Language.graph.Structure W := H.structure
        have h := f.map_rel' Language.adj ![u, v]
        have hv : (f.toFun ∘ ![u, v]) = ![f u, f v] := by
          ext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl
        rw [hv] at h
        exact h }
  invFun e :=
    let _ : Language.graph.Structure V := G.structure
    let _ : Language.graph.Structure W := H.structure
    { toFun := e
      inj' := e.injective
      map_fun' := fun fn => fn.elim
      map_rel' := fun R t => by cases R; exact e.map_rel_iff }
  left_inv f := by
    let _ : Language.graph.Structure V := G.structure
    let _ : Language.graph.Structure W := H.structure
    exact DFunLike.ext _ _ fun _ => rfl
  right_inv e := by ext x; rfl

/-- Valuation function mapping encoded `Fin k ⊕ Fin r` variables into `{0, ..., n - 1}` using
parameter map `p : Fin k → ℕ` and base-`n` witness code `w` for the `r` bound variables. -/
@[expose] def valOfMask (k : ℕ) (p : Fin k → ℕ) (n w : ℕ) (xCode : ℕ) : ℕ :=
  if xCode % 2 = 0 then ((List.finRange k).map p).getD (xCode / 2) 0
  else baseDigit n w (xCode / 2)

theorem valOfMask_encode {k r m s : ℕ} (p : Fin k → Fin m) (w : ℕ) :
    ∀ x : Fin k ⊕ Fin r,
      valOfMask k (fun j => (p j).val) (m + s) w (Encodable.encode x) =
        Sum.elim (fun j => (p j).val) (fun i => baseDigit (m + s) w i.val) x := by
  rintro (j | i)
  · have henc : Encodable.encode (Sum.inl j : Fin k ⊕ Fin r) = 2 * j.val := by
      change Nat.bit false j.val = 2 * j.val
      simp [Nat.bit]
    have hdiv : 2 * j.val / 2 = j.val := by omega
    have hmod : 2 * j.val % 2 = 0 := by omega
    simp only [valOfMask, henc, hmod, hdiv, ↓reduceIte, Sum.elim_inl]
    simp [List.getD_eq_getElem?_getD, j.isLt]
  · have henc : Encodable.encode (Sum.inr i : Fin k ⊕ Fin r) = 2 * i.val + 1 := by
      change Nat.bit true i.val = 2 * i.val + 1
      simp [Nat.bit]
    have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
    have hmod : (2 * i.val + 1) % 2 = 1 := by omega
    simp [valOfMask, henc, hmod, hdiv]

theorem primrec_valOfMask {k : ℕ} (p : Fin k → ℕ) :
    Primrec (fun q : (ℕ × ℕ) × ℕ => valOfMask k p q.1.1 q.1.2 q.2) := by
  let plist : List ℕ := (List.finRange k).map p
  have hmod : PrimrecPred (fun q : (ℕ × ℕ) × ℕ => q.2 % 2 = 0) :=
    PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.snd (.const 2)) (.const 0)
  have hdiv : Primrec (fun q : (ℕ × ℕ) × ℕ => q.2 / 2) :=
    Primrec.nat_div.comp Primrec.snd (.const 2)
  have hget : Primrec (fun q : (ℕ × ℕ) × ℕ => plist.getD (q.2 / 2) 0) := by
    have hopt : Primrec (fun q : (ℕ × ℕ) × ℕ => (plist[q.2 / 2]?).getD 0) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp (.const plist) hdiv) (.const 0)
    exact hopt.of_eq fun q => by simp [List.getD_eq_getElem?_getD]
  have hdig : Primrec (fun q : (ℕ × ℕ) × ℕ => baseDigit q.1.1 q.1.2 (q.2 / 2)) :=
    primrec_baseDigit.comp (Primrec.pair Primrec.fst hdiv)
  exact Primrec.ite hmod hget hdig

/-- Check if `finGraphOfMask (m + s) mask` agrees with a fixed finite graph adjacency table `adjA`
on `Fin m` via `Fin.castAdd s`. -/
@[expose] def agreesOnBase {m : ℕ} (adjA : Fin m → Fin m → Bool) (s mask : ℕ) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange m).all fun j =>
      decide (adjMask (m + s) mask i.val j.val = adjA i j)

theorem agreesOnBase_eq_true_iff {m : ℕ} {GA : SimpleGraph (Fin m)}
    (adjA : Fin m → Fin m → Bool) (hadjA : ∀ i j, adjA i j = true ↔ GA.Adj i j)
    (s mask : ℕ) :
    agreesOnBase adjA s mask = true ↔
      ∀ i j : Fin m, (finGraphOfMask (m + s) mask).Adj (Fin.castAdd s i) (Fin.castAdd s j) ↔
        GA.Adj i j := by
  simp only [agreesOnBase, List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq]
  constructor
  · intro h i j
    have hij := h i j
    rw [← adjMask_eq_true_iff (Fin.castAdd s i) (Fin.castAdd s j), ← hadjA i j]
    simp [hij]
  · intro h i j
    have hij := h i j
    rw [← adjMask_eq_true_iff (Fin.castAdd s i) (Fin.castAdd s j), ← hadjA i j] at hij
    cases h1 : adjMask (m + s) mask i.val j.val <;> cases h2 : adjA i j <;> simp_all

theorem primrec_agreesOnBase {m : ℕ} (adjA : Fin m → Fin m → Bool) :
    Primrec₂ (agreesOnBase adjA) := by
  refine primrec_list_all fun i _ => primrec_list_all fun j _ => ?_
  have hadj : Primrec (fun p : ℕ × ℕ => adjMask (m + p.1) p.2 i.val j.val) :=
    primrec_adjMask.comp (Primrec.pair
      (Primrec.pair (Primrec.nat_add.comp (.const m) Primrec.fst) Primrec.snd)
      (.const (i.val, j.val)))
  exact primrec_decide_eq_val hadj (.const (adjA i j))

/-- Check if a fixed finite graph `(n₀, adj₀, e₀)` admits an `A`-fixing embedding into
`finGraphOfMask (m + s) mask` (where `A` sits at `Fin.castAdd s`). -/
@[expose] def hasBadEmb {m n₀ : ℕ} (adj₀ : Fin n₀ → Fin n₀ → Bool) (e₀ : Fin m → Fin n₀)
    (s mask : ℕ) : Bool :=
  if m + s = 0 then decide (n₀ = 0)
  else
    existsLt (fun (p : ℕ × ℕ) w =>
      ((List.finRange n₀).all fun i =>
        (List.finRange n₀).all fun j =>
          if i = j then true
          else
            decide (baseDigit (m + p.1) w i.val ≠ baseDigit (m + p.1) w j.val) &&
            decide (adjMask (m + p.1) p.2 (baseDigit (m + p.1) w i.val)
              (baseDigit (m + p.1) w j.val) = adj₀ i j)) &&
      ((List.finRange m).all fun x =>
        decide (baseDigit (m + p.1) w (e₀ x).val = x.val))) (s, mask) ((m + s) ^ n₀)

theorem hasBadEmb_eq_true_iff {m n₀ : ℕ} {G₀ : SimpleGraph (Fin n₀)}
    (adj₀ : Fin n₀ → Fin n₀ → Bool) (hadj₀ : ∀ i j, adj₀ i j = true ↔ G₀.Adj i j)
    (e₀ : Fin m → Fin n₀) (s mask : ℕ) :
    hasBadEmb adj₀ e₀ s mask = true ↔
      ∃ g : G₀ ↪g finGraphOfMask (m + s) mask, ∀ x : Fin m, g (e₀ x) = Fin.castAdd s x := by
  by_cases h0 : m + s = 0
  · have hm : m = 0 := by omega
    have hs : s = 0 := by omega
    subst hm; subst hs
    simp only [hasBadEmb, ↓reduceIte, decide_eq_true_eq]
    constructor
    · rintro rfl
      refine ⟨{ toFun := fun i => i.elim0
                inj' := fun i => i.elim0
                map_rel_iff' := fun {i} => i.elim0 }, fun x => x.elim0⟩
    · rintro ⟨g, _⟩
      by_contra hne
      exact Fin.elim0 (g ⟨0, Nat.pos_of_ne_zero hne⟩)
  · have hpos : 0 < m + s := Nat.pos_of_ne_zero h0
    simp only [hasBadEmb, h0, ↓reduceIte, existsLt_eq_true_iff, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨w, _, hrel, hfix⟩
      let f : Fin n₀ → Fin (m + s) := fun i =>
        ⟨baseDigit (m + s) w i.val, baseDigit_lt hpos w i.val⟩
      have hinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        have h := hrel i j
        simp only [hne, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1 (congrArg Fin.val hij)
      refine ⟨{ toFun := f
                inj' := hinj
                map_rel_iff' := fun {i j} => by
                  by_cases hij : i = j
                  · subst hij; simp
                  · have h := hrel i j
                    simp only [hij, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
                    change (finGraphOfMask (m + s) mask).Adj (f i) (f j) ↔ G₀.Adj i j
                    rw [← adjMask_eq_true_iff (f i) (f j), ← hadj₀ i j]
                    simp [f, h.2] }, fun x => Fin.ext (hfix x)⟩
    · rintro ⟨g, hg⟩
      obtain ⟨w, hw, hdig⟩ := exists_baseDigits hpos (fun i => g i)
      refine ⟨w, hw, fun i j => ?_, fun x => ?_⟩
      · by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨by rw [hdig i, hdig j]; exact fun h => hij (g.injective (Fin.ext h)), ?_⟩
          rw [hdig i, hdig j]
          have h1 : adjMask (m + s) mask (g i).val (g j).val = true ↔ G₀.Adj i j := by
            rw [adjMask_eq_true_iff (g i) (g j)]
            exact g.map_rel_iff
          rw [← hadj₀ i j] at h1
          cases ha : adjMask (m + s) mask (g i).val (g j).val <;>
          cases hb : adj₀ i j <;> simp_all
      · rw [hdig (e₀ x), hg x]
        rfl

theorem primrec_hasBadEmb {m n₀ : ℕ} (adj₀ : Fin n₀ → Fin n₀ → Bool) (e₀ : Fin m → Fin n₀) :
    Primrec₂ (hasBadEmb adj₀ e₀) := by
  have hzero : PrimrecPred (fun p : ℕ × ℕ => m + p.1 = 0) :=
    PrimrecRel.comp Primrec.eq (Primrec.nat_add.comp (.const m) Primrec.fst) (.const 0)
  have hinner : Primrec₂ (fun (p : ℕ × ℕ) (w : ℕ) =>
      ((List.finRange n₀).all fun i =>
        (List.finRange n₀).all fun j =>
          if i = j then true
          else
            decide (baseDigit (m + p.1) w i.val ≠ baseDigit (m + p.1) w j.val) &&
            decide (adjMask (m + p.1) p.2 (baseDigit (m + p.1) w i.val)
              (baseDigit (m + p.1) w j.val) = adj₀ i j)) &&
      ((List.finRange m).all fun x =>
        decide (baseDigit (m + p.1) w (e₀ x).val = x.val))) := by
    have h1 : Primrec (fun q : (ℕ × ℕ) × ℕ =>
        (List.finRange n₀).all fun i =>
          (List.finRange n₀).all fun j =>
            if i = j then true
            else
              decide (baseDigit (m + q.1.1) q.2 i.val ≠ baseDigit (m + q.1.1) q.2 j.val) &&
              decide (adjMask (m + q.1.1) q.1.2 (baseDigit (m + q.1.1) q.2 i.val)
                (baseDigit (m + q.1.1) q.2 j.val) = adj₀ i j)) := by
      refine primrec_list_all fun i _ => primrec_list_all fun j _ => ?_
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        exact Primrec.const true
      · simp only [hij, ↓reduceIte]
        have hdi : Primrec (fun q : (ℕ × ℕ) × ℕ => baseDigit (m + q.1.1) q.2 i.val) :=
          primrec_baseDigit.comp (Primrec.pair
            (Primrec.pair (Primrec.nat_add.comp (.const m) (Primrec.fst.comp Primrec.fst))
              Primrec.snd) (.const i.val))
        have hdj : Primrec (fun q : (ℕ × ℕ) × ℕ => baseDigit (m + q.1.1) q.2 j.val) :=
          primrec_baseDigit.comp (Primrec.pair
            (Primrec.pair (Primrec.nat_add.comp (.const m) (Primrec.fst.comp Primrec.fst))
              Primrec.snd) (.const j.val))
        have hne := primrec_decide_ne_val hdi hdj
        have hadj : Primrec (fun q : (ℕ × ℕ) × ℕ =>
            adjMask (m + q.1.1) q.1.2
              (baseDigit (m + q.1.1) q.2 i.val) (baseDigit (m + q.1.1) q.2 j.val)) :=
          primrec_adjMask.comp (Primrec.pair
            (Primrec.pair (Primrec.nat_add.comp (.const m) (Primrec.fst.comp Primrec.fst))
              (Primrec.snd.comp Primrec.fst))
            (Primrec.pair hdi hdj))
        exact Primrec.and.comp hne (primrec_decide_eq_val hadj (.const (adj₀ i j)))
    have h2 : Primrec (fun q : (ℕ × ℕ) × ℕ =>
        (List.finRange m).all fun x => decide (baseDigit (m + q.1.1) q.2 (e₀ x).val = x.val)) := by
      refine primrec_list_all fun x _ => ?_
      have hdx : Primrec (fun q : (ℕ × ℕ) × ℕ => baseDigit (m + q.1.1) q.2 (e₀ x).val) :=
        primrec_baseDigit.comp (Primrec.pair
          (Primrec.pair (Primrec.nat_add.comp (.const m) (Primrec.fst.comp Primrec.fst))
            Primrec.snd) (.const (e₀ x).val))
      exact primrec_decide_eq_val hdx (.const x.val)
    exact Primrec.and.comp h1 h2
  have hbound : Primrec (fun p : ℕ × ℕ => (m + p.1) ^ n₀) :=
    primrec_pow.comp (Primrec.nat_add.comp (.const m) Primrec.fst) (.const n₀)
  exact Primrec.ite hzero (.const (decide (n₀ = 0)))
    ((primrec_existsLt hinner).comp Primrec.id hbound)

/-- Embed a finite `SimpleGraph (Fin n)` into `SimpleGraph ℕ` by padding all vertices `≥ n` as
isolated vertices. -/
@[expose] def padFinGraph {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph ℕ where
  Adj u v := ∃ (hu : u < n) (hv : v < n), G.Adj ⟨u, hu⟩ ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hu, _, h⟩ => G.loopless.irrefl ⟨_, hu⟩ h⟩

theorem padFinGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (u v : ℕ) :
    (padFinGraph G).Adj u v ↔ ∃ (hu : u < n) (hv : v < n), G.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
  Iff.rfl

/-- Every simple graph configuration satisfies
`c.toStructure = (c.toSimpleGraph hcSG).structure`. -/
theorem toStructure_eq_toSimpleGraph_structure
    (c : RelationalConfiguration Language.graph ℕ) (hcSG : IsSimpleGraph c) :
    c.toStructure = (c.toSimpleGraph hcSG).structure := by
  have hcEq : (c.toSimpleGraph hcSG).toRelationalConfiguration = c := by
    ext at_
    induction at_ using Atom.induction_adjAtom with
    | h u v =>
      rw [SimpleGraph.eval_toRelationalConfiguration_adjAtom]
      simp [toSimpleGraph_adj]
  exact (congrArg RelationalConfiguration.toStructure hcEq).symm.trans
    (toStructure_toRelationalConfiguration (c.toSimpleGraph hcSG))

private theorem graph_structure_ext {n : ℕ} {S₁ S₂ : Language.graph.Structure (Fin n)}
    (h : ∀ t : Fin 2 → Fin n,
      @Structure.RelMap Language.graph (Fin n) S₁ 2 Language.adj t ↔
        @Structure.RelMap Language.graph (Fin n) S₂ 2 Language.adj t) :
    S₁ = S₂ := by
  cases S₁; cases S₂
  congr 1
  · funext m fn; exact fn.elim
  · funext m R t; cases R; exact propext (h t)

/-- Every finite substructure of a simple graph configuration is a `SimpleGraph.structure`. -/
private theorem finGraph_of_emb_simple {n : ℕ} {S : Language.graph.Structure (Fin n)}
    {c : RelationalConfiguration Language.graph ℕ} (hcSG : IsSimpleGraph c)
    (ι : @FirstOrder.Language.Embedding Language.graph (Fin n) ℕ S c.toStructure) :
    ((c.toSimpleGraph hcSG).comap ι).structure = S := by
  let _ : Language.graph.Structure (Fin n) := S
  let _ : Language.graph.Structure ℕ := c.toStructure
  have hcStr := toStructure_eq_toSimpleGraph_structure c hcSG
  apply graph_structure_ext
  intro t
  have h1 := ι.map_rel' Language.adj t
  have h2 : @Structure.RelMap Language.graph ℕ c.toStructure 2 Language.adj (ι ∘ t) ↔
      ((c.toSimpleGraph hcSG).comap ι).Adj (t 0) (t 1) :=
    iff_of_eq (congrArg (fun St : Language.graph.Structure ℕ =>
      @Structure.RelMap Language.graph ℕ St 2 Language.adj (ι ∘ t)) hcStr)
  exact h2.symm.trans h1

/-- **Theorem 3.6** (`theorem:ceccondition`): If `K` is a class of countable simple graphs whose
finite substructures form a computable class (`IsComputableFinClass K`) and whose finite
extensions over every finite substructure are well-quasi-ordered, then `K` satisfies the
computable embeddability condition (`ClassHasCEC K`). -/
theorem classHasCEC_of_wqo_computable {K : Set (RelationalConfiguration Language.graph ℕ)}
    (hsimple : ∀ c ∈ K, IsSimpleGraph c)
    (hwqo : ∀ A : FinStruct Language.graph, IsFinSubstructOf K A →
      WellQuasiOrdered (FinExt.Emb (L := Language.graph) (K := K) (A := A)))
    (hcomp : IsComputableFinClass K) :
    ClassHasCEC K := by
  classical
  intro c hc k a
  have hcSG : IsSimpleGraph c := hsimple c hc
  have hcStr : c.toStructure = (c.toSimpleGraph hcSG).structure :=
    toStructure_eq_toSimpleGraph_structure c hcSG
  let _ : Language.graph.Structure ℕ := c.toStructure
  obtain ⟨A, p, ιA, _, _, hιA⟩ := @exists_factor_finStruct Language.graph _ ℕ c.toStructure k a
  let m : ℕ := A.size
  let GA : SimpleGraph (Fin m) := (c.toSimpleGraph hcSG).comap ιA
  have hAStr : GA.structure = A.str := finGraph_of_emb_simple hcSG ιA
  let adjA : Fin m → Fin m → Bool := fun i j => decide (GA.Adj i j)
  have hadjA : ∀ i j, adjA i j = true ↔ GA.Adj i j := fun i j => by simp [adjA]
  have hAK : IsFinSubstructOf K A := ⟨c, hc, ⟨ιA⟩⟩
  let U : Set (FinExt Language.graph K A) :=
    {B | ¬ ∃ f : @FirstOrder.Language.Embedding Language.graph (Fin B.base.size) ℕ
      B.base.str c.toStructure, ∀ x, f (B.emb x) = ιA x}
  have hup : ∀ {B₁ B₂ : FinExt Language.graph K A}, B₁ ∈ U → FinExt.Emb B₁ B₂ → B₂ ∈ U := by
    intro B₁ B₂ hB₁ ⟨g, hg⟩ ⟨f, hf⟩
    exact hB₁ ⟨f.comp g, fun x => by change f (g (B₁.emb x)) = ιA x; rw [hg x, hf x]⟩
  obtain ⟨lB, hlBU, hlBgen⟩ := exists_finBasis_of_wqo (hwqo A hAK) hup
  have hBGraph : ∀ B₀ : FinExt Language.graph K A,
      ∃ G₀ : SimpleGraph (Fin B₀.base.size), G₀.structure = B₀.base.str := by
    intro B₀
    obtain ⟨c₀, hc₀, ⟨ι₀⟩⟩ := B₀.mem_class
    exact ⟨(c₀.toSimpleGraph (hsimple c₀ hc₀)).comap ι₀, finGraph_of_emb_simple (hsimple c₀ hc₀) ι₀⟩
  choose graphOf hgraphOf using hBGraph
  rw [IsComputableFinClass, ComputablePred.computable_iff] at hcomp
  obtain ⟨fK, hfK, hfK_spec⟩ := hcomp
  have hfK_iff : ∀ n mask, fK (n, mask) = true ↔
      IsFinSubstructOf K ⟨n, (finGraphOfMask n mask).structure⟩ := fun n mask => by
    have := congrFun hfK_spec (n, mask)
    simpa using this.symm
  let avoidsBad : ℕ → ℕ → Bool := fun s mask =>
    lB.all fun B₀ =>
      !hasBadEmb (fun i j => decide ((graphOf B₀).Adj i j)) (fun x => B₀.emb x) s mask
  have havoidsBad_prim : Primrec₂ avoidsBad :=
    primrec_list_all fun B₀ _ => Primrec.not.comp (primrec_hasBadEmb _ _)
  let satQF : (ℕ × List ℕ) → (ℕ × ℕ) → Bool := fun rl sm =>
    if m + sm.1 = 0 then
      if rl.1 = 0 then
        decide (evalQFCodes k 0 (adjMask 0 sm.2)
          (valOfMask k (fun j => (p j).val) 0 0) rl.2 = some true)
      else false
    else
      existsLt (fun (q : (ℕ × List ℕ) × (ℕ × ℕ)) w =>
        decide (evalQFCodes k q.1.1 (adjMask (m + q.2.1) q.2.2)
          (valOfMask k (fun j => (p j).val) (m + q.2.1) w) q.1.2 = some true)) (rl, sm)
        ((m + sm.1) ^ rl.1)
  have hsatQF_prim : Primrec₂ satQF := by
    have hzero : PrimrecPred (fun q : (ℕ × List ℕ) × (ℕ × ℕ) => m + q.2.1 = 0) :=
      PrimrecRel.comp Primrec.eq
        (Primrec.nat_add.comp (.const m) (Primrec.fst.comp Primrec.snd)) (.const 0)
    have hrzero : PrimrecPred (fun q : (ℕ × List ℕ) × (ℕ × ℕ) => q.1.1 = 0) :=
      PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.fst) (.const 0)
    have hev0 : Primrec (fun q : (ℕ × List ℕ) × (ℕ × ℕ) =>
        decide (evalQFCodes k 0 (adjMask 0 q.2.2)
          (valOfMask k (fun j => (p j).val) 0 0) q.1.2 = some true)) := by
      have hadj0 : Primrec (fun p' : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          adjMask 0 p'.1.2.2 p'.2.1 p'.2.2) :=
        primrec_adjMask.comp (Primrec.pair
          (Primrec.pair (.const 0) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)
      have hval0 : Primrec (fun p' : ((ℕ × List ℕ) × (ℕ × ℕ)) × ℕ =>
          valOfMask k (fun j => (p j).val) 0 0 p'.2) :=
        (primrec_valOfMask (fun j => (p j).val)).comp (Primrec.pair (.const (0, 0)) Primrec.snd)
      have hev := primrec_evalQFCodes (α := (ℕ × List ℕ) × (ℕ × ℕ)) k
        (rFn := fun _ => 0) (.const 0)
        (adjFn := fun q => adjMask 0 q.2.2) hadj0
        (valFn := fun _ => valOfMask k (fun j => (p j).val) 0 0) hval0
        (LFn := fun q => q.1.2) (Primrec.snd.comp Primrec.fst)
      exact primrec_decide_eq_val hev (.const (some true))
    have hinner : Primrec₂ (fun (q : (ℕ × List ℕ) × (ℕ × ℕ)) (w : ℕ) =>
        decide (evalQFCodes k q.1.1 (adjMask (m + q.2.1) q.2.2)
          (valOfMask k (fun j => (p j).val) (m + q.2.1) w) q.1.2 = some true)) := by
      have hadj1 : Primrec (fun t : (((ℕ × List ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
          adjMask (m + t.1.1.2.1) t.1.1.2.2 t.2.1 t.2.2) :=
        primrec_adjMask.comp (Primrec.pair
          (Primrec.pair
            (Primrec.nat_add.comp (.const m)
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
          Primrec.snd)
      have hval1 : Primrec (fun t : (((ℕ × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
          valOfMask k (fun j => (p j).val) (m + t.1.1.2.1) t.1.2 t.2) :=
        (primrec_valOfMask (fun j => (p j).val)).comp (Primrec.pair
          (Primrec.pair
            (Primrec.nat_add.comp (.const m)
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
            (Primrec.snd.comp Primrec.fst))
          Primrec.snd)
      have hev := primrec_evalQFCodes (α := ((ℕ × List ℕ) × (ℕ × ℕ)) × ℕ) k
        (rFn := fun q => q.1.1.1) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (adjFn := fun q => adjMask (m + q.1.2.1) q.1.2.2) hadj1
        (valFn := fun q => valOfMask k (fun j => (p j).val) (m + q.1.2.1) q.2) hval1
        (LFn := fun q => q.1.1.2) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      exact primrec_decide_eq_val hev (.const (some true))
    have hbound : Primrec (fun q : (ℕ × List ℕ) × (ℕ × ℕ) => (m + q.2.1) ^ q.1.1) :=
      primrec_pow.comp
        (Primrec.nat_add.comp (.const m) (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)
    exact Primrec.ite hzero
      (Primrec.ite hrzero hev0 (.const false))
      ((primrec_existsLt hinner).comp Primrec.id hbound)
  let decideCode : ℕ → Bool := fun code =>
    let pair := Nat.unpair code
    let L : List ℕ := Denumerable.ofNat (List ℕ) pair.2
    let rl := stripEx L
    decide (pair.1 = 0) &&
    (evalQFCodes k rl.1 (fun _ _ => false) (fun _ => 0) rl.2).isSome &&
    existsLt (fun (rl0 : ℕ × List ℕ) s =>
      existsLt (fun (q : (ℕ × List ℕ) × ℕ) mask =>
        agreesOnBase adjA q.2 mask &&
        fK (m + q.2, mask) &&
        avoidsBad q.2 mask &&
        satQF q.1 (q.2, mask)) (rl0, s) (2 ^ ((m + s) * (m + s)))) rl (rl.1 + 1)
  have hdecide_comp : Computable decideCode := by
    have hpair : Primrec Nat.unpair := Primrec.unpair
    have hL : Primrec (fun code : ℕ => Denumerable.ofNat (List ℕ) (Nat.unpair code).2) :=
      (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp hpair)
    have hrl : Primrec (fun code : ℕ =>
        stripEx (Denumerable.ofNat (List ℕ) (Nat.unpair code).2)) :=
      primrec_stripEx.comp hL
    have hp1 : Primrec (fun code : ℕ => decide ((Nat.unpair code).1 = 0)) :=
      primrec_decide_eq_val (Primrec.fst.comp hpair) (.const 0)
    have hisSome : Primrec (fun rl : ℕ × List ℕ =>
        (evalQFCodes k rl.1 (fun _ _ => false) (fun _ => 0) rl.2).isSome) := by
      have hev : Primrec (fun rl : ℕ × List ℕ =>
          evalQFCodes k rl.1 (fun _ _ => false) (fun _ => 0) rl.2) :=
        primrec_evalQFCodes (α := ℕ × List ℕ) k
          (rFn := Prod.fst) Primrec.fst
          (adjFn := fun _ _ _ => false) (.const false)
          (valFn := fun _ _ => 0) (.const 0)
          (LFn := Prod.snd) Primrec.snd
      exact Primrec.option_isSome.comp hev
    have hmaskBody : Computable₂ (fun (q : (ℕ × List ℕ) × ℕ) (mask : ℕ) =>
        agreesOnBase adjA q.2 mask &&
        fK (m + q.2, mask) &&
        avoidsBad q.2 mask &&
        satQF q.1 (q.2, mask)) := by
      have h1 : Computable (fun t : ((ℕ × List ℕ) × ℕ) × ℕ => agreesOnBase adjA t.1.2 t.2) :=
        (primrec_agreesOnBase adjA).to_comp.comp
          (Computable.snd.comp Computable.fst) Computable.snd
      have h2 : Computable (fun t : ((ℕ × List ℕ) × ℕ) × ℕ => fK (m + t.1.2, t.2)) :=
        hfK.comp (Computable.pair
          (Primrec.nat_add.to_comp.comp (.const m) (Computable.snd.comp Computable.fst))
          Computable.snd)
      have h3 : Computable (fun t : ((ℕ × List ℕ) × ℕ) × ℕ => avoidsBad t.1.2 t.2) :=
        havoidsBad_prim.to_comp.comp
          (Computable.snd.comp Computable.fst) Computable.snd
      have h4 : Computable (fun t : ((ℕ × List ℕ) × ℕ) × ℕ => satQF t.1.1 (t.1.2, t.2)) :=
        hsatQF_prim.to_comp.comp
          (Computable.fst.comp Computable.fst)
          (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)
      exact Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3) h4
    have hsBody : Computable₂ (fun (rl0 : ℕ × List ℕ) (s : ℕ) =>
        existsLt (fun (q : (ℕ × List ℕ) × ℕ) mask =>
          agreesOnBase adjA q.2 mask &&
          fK (m + q.2, mask) &&
          avoidsBad q.2 mask &&
          satQF q.1 (q.2, mask)) (rl0, s) (2 ^ ((m + s) * (m + s)))) := by
      have hbound : Computable (fun q : (ℕ × List ℕ) × ℕ => 2 ^ ((m + q.2) * (m + q.2))) :=
        (primrec_pow.comp (.const 2)
          (Primrec.nat_mul.comp
            (Primrec.nat_add.comp (.const m) Primrec.snd)
            (Primrec.nat_add.comp (.const m) Primrec.snd))).to_comp
      exact (computable_existsLt hmaskBody).comp Computable.id hbound
    have hsearch : Computable (fun rl : ℕ × List ℕ =>
        existsLt (fun (rl0 : ℕ × List ℕ) s =>
          existsLt (fun (q : (ℕ × List ℕ) × ℕ) mask =>
            agreesOnBase adjA q.2 mask &&
            fK (m + q.2, mask) &&
            avoidsBad q.2 mask &&
            satQF q.1 (q.2, mask)) (rl0, s) (2 ^ ((m + s) * (m + s)))) rl (rl.1 + 1)) :=
      (computable_existsLt hsBody).comp Computable.id
        (Primrec.succ.to_comp.comp Computable.fst)
    exact Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp hp1.to_comp (hisSome.to_comp.comp hrl.to_comp))
      (hsearch.comp hrl.to_comp)
  rw [ComputablePred.computable_iff]
  refine ⟨decideCode, hdecide_comp, funext fun code => propext ?_⟩
  constructor
  · rintro ⟨φ, hφcode, hφex, hφreal⟩
    obtain ⟨r, ψ, hψqf, rfl⟩ := exists_exsFormulaFrom_of_isExistential hφex
    have hreal_ex : ∃ xs : Fin r → ℕ,
        @BoundedFormula.Realize Language.graph ℕ c.toStructure (Fin k) (0 + r) ψ a
          (Fin.append (default : Fin 0 → ℕ) xs) := by
      have h0 : (exsFormulaFrom 0 r ψ).Realize a (default : Fin 0 → ℕ) := by
        unfold Formula.Realize at hφreal
        rwa [Subsingleton.elim (default : Fin 0 → ℕ) _]
      exact (exsFormulaFrom_realize_iff a 0 r ψ default).mp h0
    obtain ⟨xs, hxs⟩ := hreal_ex
    let ψ0 : Language.graph.BoundedFormula (Fin k) r := ψ.castLE (by omega)
    have hψ0qf : ψ0.IsQF := isQF_castLE (by omega) hψqf
    have hxs0 : @BoundedFormula.Realize Language.graph ℕ c.toStructure (Fin k) r ψ0 a xs := by
      rw [BoundedFormula.realize_castLE_of_eq (by omega)]
      have hvec : (xs ∘ Fin.cast (by omega)) = Fin.append (default : Fin 0 → ℕ) xs := by
        ext ⟨i, hi⟩; simp [Fin.append, Fin.addCases]
      rwa [hvec]
    let extra : Finset ℕ := (Finset.univ.image xs).filter fun y => y ∉ Finset.univ.image ιA
    let s : ℕ := extra.card
    have hsle : s ≤ r :=
      (Finset.card_filter_le _ _).trans
        (by simpa using Finset.card_image_le (f := xs) (s := Finset.univ))
    let eExtra : Fin s ≃ extra := (Fintype.equivFinOfCardEq (Fintype.card_coe extra)).symm
    let ιB : Fin (m + s) → ℕ := Fin.append ιA (fun i => (eExtra i).1)
    have hιB_inj : Function.Injective ιB := by
      intro x y hxy
      refine Fin.addCases (fun x' => Fin.addCases (fun y' h => ?_) (fun y' h => ?_) y)
        (fun x' => Fin.addCases (fun y' h => ?_) (fun y' h => ?_) y) x hxy
      · simp only [ιB, Fin.append_left] at h
        exact congrArg (Fin.castAdd s) (ιA.injective h)
      · simp only [ιB, Fin.append_left, Fin.append_right] at h
        exfalso
        have hmem := (Finset.mem_filter.mp (eExtra y').2).2
        exact hmem (Finset.mem_image.mpr ⟨x', Finset.mem_univ _, h⟩)
      · simp only [ιB, Fin.append_left, Fin.append_right] at h
        exfalso
        have hmem := (Finset.mem_filter.mp (eExtra x').2).2
        exact hmem (Finset.mem_image.mpr ⟨y', Finset.mem_univ _, h.symm⟩)
      · simp only [ιB, Fin.append_right] at h
        exact congrArg (Fin.natAdd m) (eExtra.injective (Subtype.ext h))
    let GB : SimpleGraph (Fin (m + s)) := (c.toSimpleGraph hcSG).comap ιB
    obtain ⟨mask, hmask_lt, hmask_eq⟩ := exists_mask_finGraphOfMask GB
    let ιBEmb : @FirstOrder.Language.Embedding Language.graph (Fin (m + s)) ℕ
        (finGraphOfMask (m + s) mask).structure c.toStructure :=
      let _ : Language.graph.Structure (Fin (m + s)) := (finGraphOfMask (m + s) mask).structure
      { toFun := ιB
        inj' := hιB_inj
        map_fun' := fun fn => fn.elim
        map_rel' := fun R t => by
          cases R
          have h2 : @Structure.RelMap Language.graph ℕ c.toStructure 2 Language.adj (ιB ∘ t) ↔
              GB.Adj (t 0) (t 1) :=
            iff_of_eq (congrArg (fun S : Language.graph.Structure ℕ =>
              @Structure.RelMap Language.graph ℕ S 2 Language.adj (ιB ∘ t)) hcStr)
          rw [h2, ← hmask_eq]
          rfl }
    have henc_list : ∀ {α : Type} [Encodable α] (l : List α),
        Encodable.encode l = Encodable.encode (l.map Encodable.encode) := by
      intro α _ l
      induction l with
      | nil => rfl
      | cons a rest ih =>
        change Nat.pair (Encodable.encode a) (Encodable.encode rest) + 1 =
          Nat.pair (Encodable.encode a) (Encodable.encode (rest.map Encodable.encode)) + 1
        rw [ih]
    have hpair1 : (Nat.unpair code).1 = 0 := by
      rw [← hφcode, BoundedFormula.code_def]
      change (Nat.unpair (Nat.pair 0 _)).1 = 0
      rw [Nat.unpair_pair]
    have hL_eq : Denumerable.ofNat (List ℕ) (Nat.unpair code).2 =
        (exsFormulaFrom 0 r (ψ0.castLE (by omega))).listEncode.map Encodable.encode := by
      have hψeq : ψ0.castLE (by omega : r ≤ 0 + r) = ψ := by
        simp [ψ0, BoundedFormula.castLE_castLE, BoundedFormula.castLE_rfl]
      rw [hψeq, ← hφcode, BoundedFormula.code_def]
      change Denumerable.ofNat (List ℕ)
        (Nat.unpair (Nat.pair 0 (Encodable.encode (exsFormulaFrom 0 r ψ).listEncode))).2 = _
      rw [Nat.unpair_pair, henc_list, Denumerable.ofNat_encode]
    have hstrip : stripEx (Denumerable.ofNat (List ℕ) (Nat.unpair code).2) =
        (r, ψ0.listEncode.map Encodable.encode) := by
      rw [hL_eq]
      exact stripEx_exsFormulaFrom_zero hψ0qf
    simp only [decideCode, hpair1, hstrip, decide_true, Bool.true_and, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · obtain ⟨b0, hb0, _⟩ := evalQFCodes_of_isQF (G := ⊥) (fun _ _ => false) (by simp)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun x => by cases x <;> rfl) hψ0qf
      simp [hb0]
    · rw [existsLt_eq_true_iff]
      refine ⟨s, Nat.lt_succ_of_le hsle, ?_⟩
      rw [existsLt_eq_true_iff]
      refine ⟨mask, hmask_lt, ?_⟩
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [agreesOnBase_eq_true_iff adjA hadjA s mask, hmask_eq]
        intro i j
        change (c.toSimpleGraph hcSG).Adj (ιB (Fin.castAdd s i)) (ιB (Fin.castAdd s j)) ↔
          (c.toSimpleGraph hcSG).Adj (ιA i) (ιA j)
        simp [ιB]
      · rw [hfK_iff]
        exact ⟨c, hc, ⟨ιBEmb⟩⟩
      · simp only [avoidsBad, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
        intro B₀ hB₀l hbad
        rw [hasBadEmb_eq_true_iff (G₀ := graphOf B₀) (fun i j => decide ((graphOf B₀).Adj i j))
          (fun i j => by simp)] at hbad
        obtain ⟨g, hg⟩ := hbad
        let _ : Language.graph.Structure (Fin (m + s)) := (finGraphOfMask (m + s) mask).structure
        let _ : Language.graph.Structure (Fin B₀.base.size) := B₀.base.str
        let gEmb : @FirstOrder.Language.Embedding Language.graph (Fin B₀.base.size) (Fin (m + s))
            B₀.base.str (finGraphOfMask (m + s) mask).structure :=
          hgraphOf B₀ ▸ graphEmbEquiv.symm g
        exact hlBU B₀ hB₀l ⟨ιBEmb.comp gEmb, fun x => by
          have hfun : ∀ {S₁ S₂ : Language.graph.Structure (Fin B₀.base.size)} (hS : S₁ = S₂)
              (e : @FirstOrder.Language.Embedding Language.graph (Fin B₀.base.size) (Fin (m + s))
                S₁ (finGraphOfMask (m + s) mask).structure) (u : Fin B₀.base.size),
              (hS ▸ e : @FirstOrder.Language.Embedding Language.graph (Fin B₀.base.size)
                (Fin (m + s)) S₂ (finGraphOfMask (m + s) mask).structure) u = e u := by
            intro S₁ S₂ hS e u; subst hS; rfl
          change ιB (gEmb (B₀.emb x)) = ιA x
          rw [hfun (hgraphOf B₀) (graphEmbEquiv.symm g) (B₀.emb x)]
          change ιB (g (B₀.emb x)) = ιA x
          rw [hg x]
          simp [ιB]⟩
      · have hxs_mem : ∀ i : Fin r, ∃ u : Fin (m + s), ιB u = xs i := by
          intro i
          by_cases hmem : xs i ∈ Finset.univ.image ιA
          · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
            exact ⟨Fin.castAdd s x, by simp [ιB, hx]⟩
          · have hex : xs i ∈ extra :=
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem xs (Finset.mem_univ i), hmem⟩
            exact ⟨Fin.natAdd m (eExtra.symm ⟨xs i, hex⟩), by simp [ιB]⟩
        choose qs hqs using hxs_mem
        have hrealGB : @BoundedFormula.Realize Language.graph (Fin (m + s))
            (finGraphOfMask (m + s) mask).structure (Fin k) r ψ0
            (fun j => Fin.castAdd s (p j)) qs := by
          let _ : Language.graph.Structure (Fin (m + s)) := (finGraphOfMask (m + s) mask).structure
          rw [← hψ0qf.realize_embedding ιBEmb]
          have h1 : (ιBEmb ∘ fun j => Fin.castAdd s (p j)) = a := by
            funext j; change ιB (Fin.castAdd s (p j)) = a j; simp [ιB, hιA j]
          have h2 : (ιBEmb ∘ qs) = xs := funext hqs
          rwa [h1, h2]
        let Gpad' : SimpleGraph ℕ :=
          { Adj := fun u v => adjMask (m + s) mask u v = true
            symm := ⟨fun u v h => by
              simp only [adjMask, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
              exact ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
            loopless := ⟨fun u h => by simp [adjMask] at h⟩ }
        have hrealGpad' : @BoundedFormula.Realize Language.graph ℕ Gpad'.structure (Fin k) r ψ0
            (fun j => (p j).val) (fun i => (qs i).val) := by
          let _ : Language.graph.Structure (Fin (m + s)) := (finGraphOfMask (m + s) mask).structure
          let _ : Language.graph.Structure ℕ := Gpad'.structure
          let emb : @FirstOrder.Language.Embedding Language.graph (Fin (m + s)) ℕ
              (finGraphOfMask (m + s) mask).structure Gpad'.structure :=
            { toFun := fun u => u.val
              inj' := fun _ _ h => Fin.ext h
              map_fun' := fun fn => fn.elim
              map_rel' := fun R t => by
                cases R
                change adjMask (m + s) mask (t 0).val (t 1).val = true ↔
                  (finGraphOfMask (m + s) mask).Adj (t 0) (t 1)
                exact adjMask_eq_true_iff (t 0) (t 1) }
          exact (hψ0qf.realize_embedding emb).mpr hrealGB
        by_cases hms0 : m + s = 0
        · have hm0 : m = 0 := by omega
          have hr0 : r = 0 := by
            by_contra hrne
            exact Fin.elim0 (hms0 ▸ qs ⟨0, Nat.pos_of_ne_zero hrne⟩)
          subst hr0
          simp only [satQF, hms0, ↓reduceIte, decide_eq_true_eq]
          obtain ⟨b, hb, hbreal⟩ := evalQFCodes_of_isQF (G := Gpad')
            (adjMask 0 mask) (fun _ _ => by simp [Gpad', hms0])
            (fun j => (p j).val) (fun i => (qs i).val)
            (valOfMask k (fun j => (p j).val) 0 0)
            (fun x => by
              cases x with
              | inl j => exact Fin.elim0 (hm0 ▸ p j)
              | inr i => exact i.elim0) hψ0qf
          have hbt : b = true := hbreal.mpr hrealGpad'
          simpa [hbt] using hb
        · have hpos : 0 < m + s := Nat.pos_of_ne_zero hms0
          obtain ⟨w, hw, hdig⟩ := exists_baseDigits hpos qs
          simp only [satQF, hms0, ↓reduceIte, existsLt_eq_true_iff, decide_eq_true_eq]
          refine ⟨w, hw, ?_⟩
          obtain ⟨b, hb, hbreal⟩ := evalQFCodes_of_isQF (G := Gpad')
            (adjMask (m + s) mask) (fun _ _ => Iff.rfl)
            (fun j => (p j).val) (fun i => (qs i).val)
            (valOfMask k (fun j => (p j).val) (m + s) w)
            (fun x => by
              rw [valOfMask_encode]
              cases x with
              | inl j => rfl
              | inr i => exact hdig i) hψ0qf
          have hbt : b = true := hbreal.mpr hrealGpad'
          simpa [hbt] using hb
  · intro hdec
    simp only [decideCode, Bool.and_eq_true, decide_eq_true_eq] at hdec
    rcases hdec with ⟨⟨hp1, hisSome⟩, hsearch⟩
    set L : List ℕ := Denumerable.ofNat (List ℕ) (Nat.unpair code).2
    set r : ℕ := (stripEx L).1
    set L' : List ℕ := (stripEx L).2
    have hstrip : stripExLoop L.length (0, L) = (r, L') := rfl
    rw [Option.isSome_iff_exists] at hisSome
    obtain ⟨b0, hb0⟩ := hisSome
    obtain ⟨ψ, hψqf, hψenc⟩ := exists_isQF_of_evalQFCodes_eq_some _ _ hb0
    obtain ⟨r', hr', hLrecon⟩ :=
      listEncode_exsFormulaFrom_of_stripExLoop (k := k) L.length 0 L r L' hstrip
    have hr0 : r = r' := by omega
    subst hr0
    let φ : Language.graph.Formula (Fin k) := exsFormulaFrom 0 r (ψ.castLE (by omega))
    have hφex : φ.IsExistential := exsFormulaFrom_isExistential 0 r (isQF_castLE (by omega) hψqf)
    have hφL : φ.listEncode.map Encodable.encode = L := by
      apply hLrecon
      rw [listEncode_castLE_eq (by omega) ψ, hψenc]
    have hφcode : φ.code = code := by
      have henc_list : ∀ {α : Type} [Encodable α] (l : List α),
          Encodable.encode l = Encodable.encode (l.map Encodable.encode) := by
        intro α _ l
        induction l with
        | nil => rfl
        | cons a rest ih =>
          change Nat.pair (Encodable.encode a) (Encodable.encode rest) + 1 =
            Nat.pair (Encodable.encode a) (Encodable.encode (rest.map Encodable.encode)) + 1
          rw [ih]
      rw [BoundedFormula.code_def]
      change Nat.pair 0 (Encodable.encode φ.listEncode) = code
      rw [henc_list, hφL]
      have h2 : Encodable.encode L = (Nat.unpair code).2 := Denumerable.encode_ofNat _
      rw [h2, ← hp1, Nat.pair_unpair]
    refine ⟨φ, hφcode, hφex, ?_⟩
    rw [existsLt_eq_true_iff] at hsearch
    obtain ⟨s, _, hmaskSearch⟩ := hsearch
    rw [existsLt_eq_true_iff] at hmaskSearch
    obtain ⟨mask, _, hconds⟩ := hmaskSearch
    simp only [Bool.and_eq_true] at hconds
    rcases hconds with ⟨⟨⟨hagree, hinK⟩, hnoBad⟩, hsat⟩
    rw [agreesOnBase_eq_true_iff adjA hadjA s mask] at hagree
    rw [hfK_iff] at hinK
    let eABGraph : GA ↪g finGraphOfMask (m + s) mask :=
      { toFun := Fin.castAdd s
        inj' := Fin.castAdd_injective m s
        map_rel_iff' := fun {i j} => hagree i j }
    let eAB : @FirstOrder.Language.Embedding Language.graph (Fin m) (Fin (m + s))
        A.str (finGraphOfMask (m + s) mask).structure :=
      hAStr ▸ graphEmbEquiv.symm eABGraph
    have hfunA : ∀ x : Fin m, eAB x = Fin.castAdd s x := by
      intro x
      have haux : ∀ {S₁ S₂ : Language.graph.Structure (Fin m)} (hS : S₁ = S₂)
          (g : @FirstOrder.Language.Embedding Language.graph (Fin m) (Fin (m + s))
            S₁ (finGraphOfMask (m + s) mask).structure),
          (hS ▸ g : @FirstOrder.Language.Embedding Language.graph (Fin m) (Fin (m + s))
            S₂ (finGraphOfMask (m + s) mask).structure) x = g x := by
        intro S₁ S₂ hS g; subst hS; rfl
      exact haux hAStr (graphEmbEquiv.symm eABGraph)
    let Bext : FinExt Language.graph K A :=
      ⟨⟨m + s, (finGraphOfMask (m + s) mask).structure⟩, eAB, hinK⟩
    have hnotU : Bext ∉ U := by
      intro hBU
      obtain ⟨B₀, hB₀l, ⟨g, hg⟩⟩ := (hlBgen Bext).mp hBU
      simp only [avoidsBad, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at hnoBad
      apply hnoBad B₀ hB₀l
      rw [hasBadEmb_eq_true_iff (G₀ := graphOf B₀) (fun i j => decide ((graphOf B₀).Adj i j))
        (fun i j => by simp)]
      refine ⟨graphEmbEquiv ((hgraphOf B₀).symm ▸ g), fun x => ?_⟩
      have hfun : ∀ {S₁ S₂ : Language.graph.Structure (Fin B₀.base.size)} (hS : S₁ = S₂)
          (e : @FirstOrder.Language.Embedding Language.graph (Fin B₀.base.size) (Fin (m + s))
            S₁ (finGraphOfMask (m + s) mask).structure) (u : Fin B₀.base.size),
          (hS ▸ e : @FirstOrder.Language.Embedding Language.graph (Fin B₀.base.size) (Fin (m + s))
            S₂ (finGraphOfMask (m + s) mask).structure) u = e u := by
        intro S₁ S₂ hS e u; subst hS; rfl
      exact (hfun (hgraphOf B₀).symm g (B₀.emb x)).trans ((hg x).trans (hfunA x))
    have hexF : ∃ f : @FirstOrder.Language.Embedding Language.graph (Fin (m + s)) ℕ
        (finGraphOfMask (m + s) mask).structure c.toStructure, ∀ x, f (eAB x) = ιA x := by
      by_contra hno
      exact hnotU hno
    obtain ⟨f, hf⟩ := hexF
    let Gpad' : SimpleGraph ℕ :=
      { Adj := fun u v => adjMask (m + s) mask u v = true
        symm := ⟨fun u v h => by
          simp only [adjMask, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          exact ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
        loopless := ⟨fun u h => by simp [adjMask] at h⟩ }
    let embPad : @FirstOrder.Language.Embedding Language.graph (Fin (m + s)) ℕ
        (finGraphOfMask (m + s) mask).structure Gpad'.structure :=
      let _ : Language.graph.Structure (Fin (m + s)) := (finGraphOfMask (m + s) mask).structure
      let _ : Language.graph.Structure ℕ := Gpad'.structure
      { toFun := fun u => u.val
        inj' := fun _ _ h => Fin.ext h
        map_fun' := fun fn => fn.elim
        map_rel' := fun R t => by
          cases R
          exact adjMask_eq_true_iff (t 0) (t 1) }
    have hsatB : ∃ qs : Fin r → Fin (m + s),
        @BoundedFormula.Realize Language.graph (Fin (m + s))
          (finGraphOfMask (m + s) mask).structure (Fin k) r ψ
          (fun j => Fin.castAdd s (p j)) qs := by
      by_cases hms0 : m + s = 0
      · have hm0 : m = 0 := by omega
        simp only [satQF, hms0, ↓reduceIte] at hsat
        by_cases hr0 : r = 0
        · have hr0' : (stripEx L).1 = 0 := hr0
          simp only [hr0', ↓reduceIte, decide_eq_true_eq] at hsat
          let qs0 : Fin r → Fin (m + s) := fun i => Fin.elim0 (hr0 ▸ i)
          refine ⟨qs0, ?_⟩
          let _ : Language.graph.Structure (Fin (m + s)) :=
            (finGraphOfMask (m + s) mask).structure
          let _ : Language.graph.Structure ℕ := Gpad'.structure
          rw [← hψqf.realize_embedding embPad]
          obtain ⟨b, hb, hbreal⟩ := evalQFCodes_of_isQF (G := Gpad')
            (adjMask 0 mask) (fun _ _ => by simp [Gpad', hms0])
            (embPad ∘ fun j => Fin.castAdd s (p j)) (embPad ∘ qs0)
            (valOfMask k (fun j => (p j).val) 0 0)
            (fun x => by
              cases x with
              | inl j => exact Fin.elim0 (hm0 ▸ p j)
              | inr i => exact Fin.elim0 (hr0 ▸ i)) hψqf
          rw [hψenc] at hb
          have hsat' : evalQFCodes k r (adjMask 0 mask)
              (valOfMask k (fun j => (p j).val) 0 0) L' = some true := by
            simpa [hr0] using hsat
          have hbeq : b = true := Option.some.inj (hb.symm.trans hsat')
          exact hbreal.mp hbeq
        · change (if r = 0 then _ else false) = true at hsat
          simp only [hr0, ↓reduceIte, Bool.false_eq_true] at hsat
      · have hpos : 0 < m + s := Nat.pos_of_ne_zero hms0
        simp only [satQF, hms0, ↓reduceIte, existsLt_eq_true_iff, decide_eq_true_eq] at hsat
        obtain ⟨w, _, hw⟩ := hsat
        let qs : Fin r → Fin (m + s) := fun i =>
          ⟨baseDigit (m + s) w i.val, baseDigit_lt hpos w i.val⟩
        refine ⟨qs, ?_⟩
        let _ : Language.graph.Structure (Fin (m + s)) := (finGraphOfMask (m + s) mask).structure
        let _ : Language.graph.Structure ℕ := Gpad'.structure
        rw [← hψqf.realize_embedding embPad]
        obtain ⟨b, hb, hbreal⟩ := evalQFCodes_of_isQF (G := Gpad')
          (adjMask (m + s) mask) (fun _ _ => Iff.rfl)
          (embPad ∘ fun j => Fin.castAdd s (p j)) (embPad ∘ qs)
          (valOfMask k (fun j => (p j).val) (m + s) w)
          (fun x => by
            rw [valOfMask_encode]
            cases x with
            | inl j => rfl
            | inr i => rfl) hψqf
        rw [hψenc] at hb
        have hbeq : b = true := Option.some.inj (hb.symm.trans hw)
        exact hbreal.mp hbeq
    obtain ⟨qs, hqs⟩ := hsatB
    have hreal_c : @BoundedFormula.Realize Language.graph ℕ c.toStructure (Fin k) r ψ
        a (f ∘ qs) := by
      let _ : Language.graph.Structure (Fin (m + s)) := (finGraphOfMask (m + s) mask).structure
      have h1 := (hψqf.realize_embedding f).mpr hqs
      have haEq : (f ∘ fun j => Fin.castAdd s (p j)) = a := by
        funext j
        change f (Fin.castAdd s (p j)) = a j
        rw [← hfunA (p j), hf (p j), hιA j]
      rwa [haEq] at h1
    have hforAll : ∀ v0 : Fin 0 → ℕ,
        @BoundedFormula.Realize Language.graph ℕ c.toStructure (Fin k) 0
          (exsFormulaFrom 0 r (ψ.castLE (by omega))) a v0 := by
      intro v0
      rw [exsFormulaFrom_realize_iff]
      refine ⟨f ∘ qs, ?_⟩
      rw [BoundedFormula.realize_castLE_of_eq (by omega)]
      have hvec : (Fin.append v0 (f ∘ qs) ∘ Fin.cast (by omega)) = f ∘ qs := by
        ext ⟨i, hi⟩; simp [Fin.append, Fin.addCases]
      rwa [hvec]
    exact hforAll _

end Theorem36

end Papers.arxiv_2512_09832
