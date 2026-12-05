module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
public import Papers.toc_v021a009.BinaryConversion
public import Papers.toc_v021a009.Defs
public import Papers.toc_v021a009.IntervalProg
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Yao's `O(n α(n))` Semigroup Range-Query and Linear-Operator Upper Bound

This module proves the general semigroup upper bound (Yao [23], Alon–Schieber [2], Section 1.2 and
Section 4 of Kulikov–Mikhailin–Mokhov–Podolskii, *Complexity of Linear Operators*, Theory of
Computing, Vol. 21, Article 9, 2025, `doi:10.4086/toc.2025.v021a009`):

- **Hierarchical block-tower range program** (`yaoBuildOnBlocks`, `yaoIntervalProg`): for every
  `n : ℕ`, there is a regular binary `IntervalProg n` of size at most `16 * n` in which every
  contiguous range `q : Range n` partitions into at most `2 * Nat.inverseAckermann n + 8` strictly
  adjacent wires.
- **Range-query upper bound** (`yao_ranges_dag`, `yao_ranges_upper`): any `m` range queries on `n`
  inputs admit a binary circuit of size `≤ 32 * n + (2 * Nat.inverseAckermann n + 8) * m` computing
  them simultaneously over every semigroup `(S, *)`.
- **Linear-operator upper bound** (`yao_matrix_dag`, `yao_matrix_upper`): any `m × n` `0/1`-matrix
  `A` with nonempty rows admits a regular `SemigroupDAGCircuit` and a `BinSemigroupCircuit` of size
  `≤ 32 * n + (2 * Nat.inverseAckermann n + 8) * (zeroCount A + m)` (`O((n + z) α(n))` for `n × n`
  matrices with `z` zeroes) computing `A x` simultaneously over every semigroup `(S, *)`.
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits

/-! ### Adjacent Wire Partitions inside an `IntervalProg` -/

/-- A nonempty list of wires in `ip` whose ranges partition `[l, r]` into strictly adjacent
disjoint contiguous intervals from left to right. -/
inductive IsAdjacentPartition {n : ℕ} (ip : IntervalProg n) :
    List (Wire n ip.size) → Fin n → Fin n → Prop where
  | single (w : Wire n ip.size) :
      IsAdjacentPartition ip [w] (ip.wireRange w).left (ip.wireRange w).right
  | cons (w : Wire n ip.size) (ws : List (Wire n ip.size)) (l' r : Fin n) :
      (ip.wireRange w).right.val + 1 = l'.val →
      IsAdjacentPartition ip ws l' r →
      IsAdjacentPartition ip (w :: ws) (ip.wireRange w).left r

namespace IsAdjacentPartition

theorem ne_nil {n : ℕ} {ip : IntervalProg n} {ws : List (Wire n ip.size)} {l r : Fin n}
    (h : IsAdjacentPartition ip ws l r) : ws ≠ [] := by
  cases h <;> exact List.cons_ne_nil _ _

theorem le {n : ℕ} {ip : IntervalProg n} {ws : List (Wire n ip.size)} {l r : Fin n}
    (h : IsAdjacentPartition ip ws l r) : l ≤ r := by
  induction h with
  | single w => exact (ip.wireRange w).le
  | cons w _ l' r hadj _ ih =>
    have hw := (ip.wireRange w).le
    change (ip.wireRange w).left.val ≤ r.val
    change (ip.wireRange w).left.val ≤ (ip.wireRange w).right.val at hw
    change l'.val ≤ r.val at ih
    omega

theorem append {n : ℕ} {ip : IntervalProg n} {ws₁ ws₂ : List (Wire n ip.size)}
    {l m₁ m₂ r : Fin n} (h₁ : IsAdjacentPartition ip ws₁ l m₁)
    (h₂ : IsAdjacentPartition ip ws₂ m₂ r) (hadj : m₁.val + 1 = m₂.val) :
    IsAdjacentPartition ip (ws₁ ++ ws₂) l r := by
  induction h₁ with
  | single w => exact .cons w ws₂ m₂ r hadj h₂
  | cons w ws l' r' hstep _ ih => exact .cons w (ws ++ ws₂) l' r hstep (ih hadj)

theorem mono {n : ℕ} {ip ip' : IntervalProg n} (hext : ip.Extends ip')
    {ws : List (Wire n ip.size)} {l r : Fin n} (h : IsAdjacentPartition ip ws l r) :
    ∃ ws' : List (Wire n ip'.size),
      ws'.length = ws.length ∧ IsAdjacentPartition ip' ws' l r := by
  obtain ⟨f, hf⟩ := hext
  induction h with
  | single w =>
    refine ⟨[f w], rfl, ?_⟩
    have h1 := IsAdjacentPartition.single (ip := ip') (f w)
    rwa [hf w] at h1
  | cons w ws l' r hadj _ ih =>
    obtain ⟨ws', hlen, hp'⟩ := ih
    refine ⟨f w :: ws', by simp [hlen], ?_⟩
    have h1 := IsAdjacentPartition.cons (ip := ip') (f w) ws' l' r (by rw [hf w]; exact hadj) hp'
    rwa [hf w] at h1

theorem of_hasRange {n : ℕ} {ip : IntervalProg n} {q : Range n} (hq : ip.HasRange q) :
    ∃ ws : List (Wire n ip.size), ws.length = 1 ∧ IsAdjacentPartition ip ws q.left q.right := by
  obtain ⟨w, hw⟩ := hq
  refine ⟨[w], rfl, ?_⟩
  have h := IsAdjacentPartition.single (ip := ip) w
  rwa [hw] at h

theorem word_eq {n : ℕ} {ip : IntervalProg n} {ws : List (Wire n ip.size)} {l r : Fin n}
    (h : IsAdjacentPartition ip ws l r) :
    listProd (ws.map fun w ↦ (ip.wireRange w).word) (by simpa using h.ne_nil) =
      (⟨l, r, h.le⟩ : Range n).word := by
  induction h with
  | single w =>
    simp only [List.map_cons, List.map_nil, listProd_singleton]
  | cons w ws l' r hadj htail ih =>
    have hne : ws.map (fun w ↦ (ip.wireRange w).word) ≠ [] := by simpa using htail.ne_nil
    simp only [List.map_cons]
    have hcons :
        listProd ((ip.wireRange w).word :: ws.map fun w ↦ (ip.wireRange w).word)
          (List.cons_ne_nil _ _) =
        (ip.wireRange w).word *
          listProd (ws.map fun w ↦ (ip.wireRange w).word) hne := by
      cases ws with
      | nil => exact absurd rfl htail.ne_nil
      | cons w' ws' => exact listProd_cons_cons _ _ _
    rw [hcons, ih]
    exact Range.word_append_adjacent (ip.wireRange w) ⟨l', r, htail.le⟩
      ⟨(ip.wireRange w).left, r, (IsAdjacentPartition.cons w ws l' r hadj htail).le⟩ rfl rfl hadj

theorem pathCount_eq {n : ℕ} {ip : IntervalProg n} {ws : List (Wire n ip.size)} {l r : Fin n}
    (h : IsAdjacentPartition ip ws l r) (j : Fin n) :
    (ws.map fun w ↦
      if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum =
      if l ≤ j ∧ j ≤ r then 1 else 0 := by
  induction h with
  | single w => simp
  | cons w ws l' r hadj htail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hw := (ip.wireRange w).le
    have htl := htail.le
    change (if (ip.wireRange w).left.val ≤ j.val ∧ j.val ≤ (ip.wireRange w).right.val
        then 1 else 0) +
      (if l'.val ≤ j.val ∧ j.val ≤ r.val then 1 else 0) =
      if (ip.wireRange w).left.val ≤ j.val ∧ j.val ≤ r.val then 1 else 0
    change (ip.wireRange w).left.val ≤ (ip.wireRange w).right.val at hw
    change l'.val ≤ r.val at htl
    split_ifs <;> omega

end IsAdjacentPartition

/-! ### Block Arrays and Prefix/Suffix Builders on Blocks -/

/-- A sequence of `b` wires in `ip` covering strictly adjacent disjoint contiguous ranges. -/
private def IsAdjacentBlocks {n b : ℕ} (ip : IntervalProg n) (blk : Fin b → Wire n ip.size) :
    Prop :=
  ∀ t : Fin b, (ht : t.val + 1 < b) →
    (ip.wireRange (blk t)).right.val + 1 = (ip.wireRange (blk ⟨t.val + 1, ht⟩)).left.val

private theorem isAdjacentBlocks_mono {n b : ℕ} {ip : IntervalProg n}
    {blk : Fin b → Wire n ip.size} (hadj : IsAdjacentBlocks ip blk) :
    ∀ t₁ t₂ : Fin b, t₁ ≤ t₂ →
      (ip.wireRange (blk t₁)).left ≤ (ip.wireRange (blk t₂)).right := by
  intro t₁ t₂ hle
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show t₁.val ≤ t₂.val from hle)
  induction k generalizing t₂ with
  | zero =>
    have heq : t₂ = t₁ := Fin.ext (by omega)
    subst heq; exact (ip.wireRange (blk t₂)).le
  | succ k ih =>
    let tPrev : Fin b := ⟨t₁.val + k, by omega⟩
    have hprev := ih tPrev (by change t₁.val ≤ t₁.val + k; omega) rfl
    have hstep := hadj tPrev (by change t₁.val + k + 1 < b; omega)
    have ht2eq : (⟨tPrev.val + 1, by change t₁.val + k + 1 < b; omega⟩ : Fin b) = t₂ :=
      Fin.ext (by change t₁.val + k + 1 = t₂.val; omega)
    rw [ht2eq] at hstep
    have hr := (ip.wireRange (blk t₂)).le
    change (ip.wireRange (blk t₁)).left.val ≤ (ip.wireRange (blk t₂)).right.val
    change (ip.wireRange (blk t₁)).left.val ≤ (ip.wireRange (blk tPrev)).right.val at hprev
    change (ip.wireRange (blk t₂)).left.val ≤ (ip.wireRange (blk t₂)).right.val at hr
    omega

private theorem consecutiveBlockPartition {n b : ℕ} (ip : IntervalProg n)
    (blk : Fin b → Wire n ip.size) (hadj : IsAdjacentBlocks ip blk) :
    ∀ (d : ℕ) (l : Fin b) (hd : l.val + d < b),
      ∃ ws : List (Wire n ip.size),
        ws.length = d + 1 ∧
        IsAdjacentPartition ip ws (ip.wireRange (blk l)).left
          (ip.wireRange (blk ⟨l.val + d, hd⟩)).right
  | 0, l, hd => ⟨[blk l], rfl, IsAdjacentPartition.single (blk l)⟩
  | d + 1, l, hd => by
    let l1 : Fin b := ⟨l.val + 1, by omega⟩
    obtain ⟨ws, hlen, hp⟩ := consecutiveBlockPartition ip blk hadj d l1 (by
      change l.val + 1 + d < b; omega)
    have hstep := hadj l (by omega)
    have hend : (⟨l1.val + d, by change l.val + 1 + d < b; omega⟩ : Fin b) =
        ⟨l.val + (d + 1), hd⟩ := Fin.ext (by change l.val + 1 + d = l.val + (d + 1); omega)
    rw [hend] at hp
    exact ⟨blk l :: ws, by simp [hlen], IsAdjacentPartition.cons (blk l) ws _ _ hstep hp⟩

/-- Build all block-prefixes `[blk lo, ..., blk (lo + r)]` for `0 ≤ r ≤ d` in `d` binary gates. -/
private theorem buildBlockPrefixes {n b : ℕ} (ip : IntervalProg n)
    (blk : Fin b → Wire n ip.size) (hadj : IsAdjacentBlocks ip blk) (lo : Fin b) :
    ∀ (d : ℕ) (hd : lo.val + d < b),
      ∃ (ip' : IntervalProg n) (wFull : Wire n ip'.size),
        ip'.size = ip.size + d ∧
        ip.Extends ip' ∧
        (ip'.wireRange wFull).left = (ip.wireRange (blk lo)).left ∧
        (ip'.wireRange wFull).right = (ip.wireRange (blk ⟨lo.val + d, hd⟩)).right ∧
        ∀ (r : Fin b) (hlo : lo ≤ r) (_hr : r.val ≤ lo.val + d),
          ip'.HasRange ⟨(ip.wireRange (blk lo)).left, (ip.wireRange (blk r)).right,
            isAdjacentBlocks_mono hadj lo r hlo⟩
  | 0, hd => by
    refine ⟨ip, blk lo, by omega, IntervalProg.extends_refl ip, rfl, rfl, fun r hlo hr ↦ ?_⟩
    have hreq : r = lo := Fin.ext (by change lo.val ≤ r.val at hlo; omega)
    subst hreq
    exact ⟨blk r, by ext <;> rfl⟩
  | d + 1, hd => by
    obtain ⟨ip₁, w₁, hsz₁, hext₁, hl₁, hr₁, hpre₁⟩ :=
      buildBlockPrefixes ip blk hadj lo d (by omega)
    obtain ⟨f₁, hf₁⟩ := hext₁
    let nextIdx : Fin b := ⟨lo.val + (d + 1), hd⟩
    let wNext : Wire n ip₁.size := f₁ (blk nextIdx)
    have hstep : (ip₁.wireRange w₁).right.val + 1 = (ip₁.wireRange wNext).left.val := by
      rw [hr₁, hf₁]
      have h := hadj ⟨lo.val + d, by omega⟩ (by change lo.val + d + 1 < b; omega)
      have heq : (⟨lo.val + d + 1, by omega⟩ : Fin b) = nextIdx :=
        Fin.ext (by change lo.val + d + 1 = lo.val + (d + 1); omega)
      rwa [heq] at h
    let ip₂ := ip₁.addGate w₁ wNext hstep
    let w₂ := ip₁.lastWire w₁ wNext hstep
    have hw₂ := ip₁.wireRange_lastWire w₁ wNext hstep
    have hext₂ : ip₁.Extends ip₂ := IntervalProg.extends_addGate ip₁ w₁ wNext hstep
    refine ⟨ip₂, w₂, by rw [IntervalProg.size_addGate, hsz₁]; omega,
      IntervalProg.extends_trans ⟨f₁, hf₁⟩ hext₂, ?_, ?_, fun r hlo hr ↦ ?_⟩
    · rw [hw₂.1, hl₁]
    · rw [hw₂.2, hf₁]
    · by_cases hlast : r.val = lo.val + (d + 1)
      · refine ⟨w₂, ?_⟩
        ext
        · rw [hw₂.1, hl₁]
        · rw [hw₂.2, hf₁]
          have hreq : nextIdx = r := Fin.ext hlast.symm
          rw [hreq]
      · exact (hpre₁ r hlo (by omega)).mono hext₂

/-- Build all block-suffixes `[blk (hi - d), ..., blk hi]` in `d` binary gates. -/
private theorem buildBlockSuffixes {n b : ℕ} (ip : IntervalProg n)
    (blk : Fin b → Wire n ip.size) (hadj : IsAdjacentBlocks ip blk) (hi : Fin b) :
    ∀ (d : ℕ) (_hd : d ≤ hi.val),
      ∃ ip' : IntervalProg n,
        ip'.size = ip.size + d ∧
        ip.Extends ip' ∧
        ∀ (l : Fin b) (_hl : hi.val - d ≤ l.val) (hhi : l ≤ hi),
          ip'.HasRange ⟨(ip.wireRange (blk l)).left, (ip.wireRange (blk hi)).right,
            isAdjacentBlocks_mono hadj l hi hhi⟩
  | 0, _ => by
    refine ⟨ip, by omega, IntervalProg.extends_refl ip, fun l hl hhi ↦ ?_⟩
    have hleq : l = hi := Fin.ext (by change l.val ≤ hi.val at hhi; omega)
    subst hleq
    exact ⟨blk l, by ext <;> rfl⟩
  | d + 1, hd => by
    obtain ⟨ip₁, hsz₁, hext₁, hsuf₁⟩ := buildBlockSuffixes ip blk hadj hi d (by omega)
    obtain ⟨f₁, hf₁⟩ := hext₁
    have hmid_le : (⟨hi.val - d, by omega⟩ : Fin b) ≤ hi := by
      change hi.val - d ≤ hi.val; omega
    obtain ⟨w₁, hw₁⟩ := hsuf₁ ⟨hi.val - d, by omega⟩ (by change hi.val - d ≤ hi.val - d; omega)
      hmid_le
    let prevIdx : Fin b := ⟨hi.val - (d + 1), by omega⟩
    let wPrev : Wire n ip₁.size := f₁ (blk prevIdx)
    have hstep : (ip₁.wireRange wPrev).right.val + 1 = (ip₁.wireRange w₁).left.val := by
      rw [hf₁, hw₁]
      have h := hadj prevIdx (by change hi.val - (d + 1) + 1 < b; omega)
      have heq : (⟨prevIdx.val + 1, by change hi.val - (d + 1) + 1 < b; omega⟩ : Fin b) =
          ⟨hi.val - d, by omega⟩ := Fin.ext (by change hi.val - (d + 1) + 1 = hi.val - d; omega)
      rwa [heq] at h
    let ip₂ := ip₁.addGate wPrev w₁ hstep
    let w₂ := ip₁.lastWire wPrev w₁ hstep
    have hw₂ := ip₁.wireRange_lastWire wPrev w₁ hstep
    have hext₂ : ip₁.Extends ip₂ := IntervalProg.extends_addGate ip₁ wPrev w₁ hstep
    refine ⟨ip₂, by rw [IntervalProg.size_addGate, hsz₁]; omega,
      IntervalProg.extends_trans ⟨f₁, hf₁⟩ hext₂, fun l hl hhi ↦ ?_⟩
    by_cases hfirst : l.val = hi.val - (d + 1)
    · refine ⟨w₂, ?_⟩
      ext
      · rw [hw₂.1, hf₁]
        have hleq : prevIdx = l := Fin.ext hfirst.symm
        rw [hleq]
      · rw [hw₂.2, hw₁]
    · exact (hsuf₁ l (by omega) hhi).mono hext₂

/-! ### Ackermann-Matching Block Tower `yaoF` and `yaoTower` -/

/-- Fast-growing tower matching `Nat.ackermann`:
`yaoF 0 d = 2 ^ d` and `yaoF (k + 1) d = (yaoF k)^[d] 2` (so `yaoF (k + 1) 0 = 2` and
`yaoF (k + 1) (d + 1) = yaoF k (yaoF (k + 1) d)`). -/
@[expose] def yaoF : ℕ → ℕ → ℕ
  | 0, d => 2 ^ d
  | k + 1, d => (yaoF k)^[d] 2

/-- Block-size threshold at level `k` and depth `d`: `yaoTower k d = 4 * yaoF k d`. -/
@[expose] def yaoTower (k d : ℕ) : ℕ := 4 * yaoF k d

private theorem yaoF_zero (d : ℕ) : yaoF 0 d = 2 ^ d := rfl
private theorem yaoF_succ_zero (k : ℕ) : yaoF (k + 1) 0 = 2 := rfl
private theorem yaoF_succ_succ (k d : ℕ) : yaoF (k + 1) (d + 1) = yaoF k (yaoF (k + 1) d) := by
  rw [yaoF, yaoF, Function.iterate_succ_apply']

private theorem yaoF_iter (k d : ℕ) : yaoF (k + 1) d = (yaoF k)^[d] 2 := rfl

private theorem lt_yaoF : ∀ k x : ℕ, x < yaoF k x
  | 0, x => Nat.lt_two_pow_self
  | k + 1, 0 => by rw [yaoF_succ_zero]; omega
  | k + 1, x + 1 => by
    have ihx := lt_yaoF (k + 1) x
    have ihk := lt_yaoF k (yaoF (k + 1) x)
    rw [yaoF_succ_succ]
    omega

private theorem yaoF_strictMono_right : ∀ k : ℕ, StrictMono (yaoF k)
  | 0 => fun _ _ h ↦ Nat.pow_lt_pow_right (by omega) h
  | k + 1 => strictMono_nat_of_lt_succ fun d ↦ by
    rw [yaoF_succ_succ]
    exact lt_yaoF k (yaoF (k + 1) d)

private theorem yaoF_mono_right (k : ℕ) : Monotone (yaoF k) :=
  (yaoF_strictMono_right k).monotone

private theorem yaoF_le_succ_left : ∀ k x : ℕ, yaoF k x ≤ yaoF (k + 1) x
  | 0, 0 => by rw [yaoF_zero, yaoF_succ_zero]; omega
  | 0, x + 1 => by
    rw [yaoF_zero, yaoF_succ_succ, yaoF_zero]
    have h1 := lt_yaoF 1 x
    exact Nat.pow_le_pow_right (by omega) h1
  | k + 1, x => by
    rw [yaoF_iter k x, yaoF_iter (k + 1) x]
    induction x with
    | zero => exact le_refl 2
    | succ x ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (yaoF_mono_right k ih).trans (yaoF_le_succ_left k _)

private theorem yaoF_mono_left (x : ℕ) : Monotone (fun k ↦ yaoF k x) :=
  monotone_nat_of_le_succ fun k ↦ yaoF_le_succ_left k x

private theorem two_le_yaoF_succ (k d : ℕ) : 2 ≤ yaoF (k + 1) d :=
  yaoF_mono_right (k + 1) (Nat.zero_le d)

private theorem yaoF_one_ge_add_two (y : ℕ) : y + 2 ≤ yaoF 1 y := by
  induction y with
  | zero => rw [yaoF_succ_zero]
  | succ y ih =>
    rw [yaoF_succ_succ 0 y, yaoF_zero]
    have hpow : yaoF 1 y < 2 ^ yaoF 1 y := Nat.lt_two_pow_self
    change y + 1 + 2 ≤ 2 ^ yaoF 1 y
    omega

private theorem four_mul_add_three_le_yaoF_one_iter2 (y : ℕ) :
    4 * y + 3 ≤ yaoF 1 (yaoF 1 y) := by
  have h3 : 4 * y + 4 ≤ 2 ^ (y + 2) := by
    induction y with
    | zero => decide
    | succ y ih =>
      have hp : 2 ^ (y + 1 + 2) = 2 ^ (y + 2) * 2 := by
        rw [show y + 1 + 2 = (y + 2) + 1 by omega, Nat.pow_succ]
      rw [hp]
      omega
  have h1 : y + 2 ≤ yaoF 1 y := yaoF_one_ge_add_two y
  have h2 : yaoF 0 (y + 2) ≤ yaoF 1 (yaoF 1 y) :=
    (yaoF_le_succ_left 0 (y + 2)).trans (yaoF_mono_right 1 h1)
  exact (by omega : 4 * y + 3 ≤ 4 * y + 4).trans (h3.trans h2)

private theorem ackermann_two_le_yaoF_zero_iter3 (y : ℕ) :
    Nat.ackermann 2 y ≤ (yaoF 0)^[3] y := by
  rw [Nat.ackermann_two]
  change 2 ^ (y + 1) * (y + 1) - 1 ≤ 2 ^ (2 ^ (2 ^ y))
  have h1 : y + 1 ≤ 2 ^ y := Nat.lt_two_pow_self
  have h2 : 2 ^ (y + 1) * (y + 1) ≤ 2 ^ (2 * y + 1) := by
    calc
      2 ^ (y + 1) * (y + 1) ≤ 2 ^ (y + 1) * 2 ^ y := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (y + 1 + y) := (Nat.pow_add 2 (y + 1) y).symm
      _ = 2 ^ (2 * y + 1) := by congr 1; omega
  have h3 : 2 * y + 1 ≤ 2 ^ (2 ^ y) := by
    have ha : 2 * y + 1 ≤ 2 ^ (y + 1) := by
      induction y with
      | zero => decide
      | succ y ih => rw [Nat.pow_succ]; omega
    exact ha.trans (Nat.pow_le_pow_right (by omega) h1)
  exact (Nat.sub_le _ 1).trans (h2.trans (Nat.pow_le_pow_right (by omega) h3))

private theorem iterate_mono_of_le {f g : ℕ → ℕ} (hg : Monotone g) (hfg : ∀ x, f x ≤ g x) :
    ∀ (t x : ℕ), f^[t] x ≤ g^[t] x
  | 0, _ => le_refl _
  | t + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hfg _).trans (hg (iterate_mono_of_le hg hfg t x))

private theorem ackermann_le_yaoF_iter3 :
    ∀ (k y : ℕ), Nat.ackermann (k + 2) y ≤ (yaoF k)^[3] y
  | 0, y => ackermann_two_le_yaoF_zero_iter3 y
  | k + 1, y => by
    rw [Nat.ackermann_succ]
    have hstep : (Nat.ackermann (k + 2))^[y + 1] y ≤ ((yaoF k)^[3])^[y + 1] y :=
      iterate_mono_of_le ((yaoF_mono_right k).iterate 3) (ackermann_le_yaoF_iter3 k) (y + 1) y
    have hiter_mul : ((yaoF k)^[3])^[y + 1] y = (yaoF k)^[3 * (y + 1)] y := by
      rw [← Function.iterate_mul]
    have hy_le : y ≤ (yaoF k)^[y] 2 := by
      clear hstep hiter_mul
      induction y with
      | zero => omega
      | succ y ih =>
        rw [Function.iterate_succ_apply']
        have hlt := lt_yaoF k ((yaoF k)^[y] 2)
        omega
    have hcomp : (yaoF k)^[3 * (y + 1)] y ≤ yaoF (k + 1) (4 * y + 3) := by
      calc
        (yaoF k)^[3 * (y + 1)] y
            ≤ (yaoF k)^[3 * (y + 1)] ((yaoF k)^[y] 2) :=
              (yaoF_mono_right k).iterate _ hy_le
        _ = (yaoF k)^[3 * (y + 1) + y] 2 := (Function.iterate_add_apply (yaoF k) _ _ 2).symm
        _ = (yaoF k)^[4 * y + 3] 2 := by congr 1; omega
        _ = yaoF (k + 1) (4 * y + 3) := (yaoF_iter k (4 * y + 3)).symm
    have h4y : 4 * y + 3 ≤ yaoF (k + 1) (yaoF (k + 1) y) := by
      have h1 := four_mul_add_three_le_yaoF_one_iter2 y
      have h2 : yaoF 1 y ≤ yaoF (k + 1) y := yaoF_mono_left y (Nat.succ_le_succ (Nat.zero_le k))
      exact h1.trans ((yaoF_mono_left _ (Nat.succ_le_succ (Nat.zero_le k))).trans
        (yaoF_mono_right (k + 1) h2))
    have hfin : yaoF (k + 1) (4 * y + 3) ≤ (yaoF (k + 1))^[3] y := by
      change yaoF (k + 1) (4 * y + 3) ≤ yaoF (k + 1) (yaoF (k + 1) (yaoF (k + 1) y))
      exact yaoF_mono_right (k + 1) h4y
    exact hstep.trans (hiter_mul ▸ hcomp.trans hfin)

theorem le_yaoTower_inverseAckermann (n : ℕ) :
    n ≤ yaoTower (Nat.inverseAckermann n) 4 := by
  by_cases hn : n = 0
  · subst hn; exact Nat.zero_le _
  · set a := Nat.inverseAckermann n
    have ha1 : 1 ≤ a := Nat.one_le_inverseAckermann n
    have hlog : Nat.log 2 n + 1 < Nat.ackermann a 1 :=
      Nat.log_add_one_lt_ackermann_inverseAckermann n
    have hack1 : Nat.ackermann a 1 ≤ Nat.ackermann (a + 1) 1 :=
      Nat.ackermann_le_succ_left a 1
    have hack2 : Nat.ackermann (a + 1) 1 ≤ (yaoF (a - 1))^[3] 1 := by
      have h := ackermann_le_yaoF_iter3 (a - 1) 1
      have heq : a - 1 + 2 = a + 1 := by omega
      rwa [heq] at h
    have hiter : (yaoF (a - 1))^[3] 1 ≤ yaoF a 3 := by
      have h1 : (yaoF (a - 1))^[3] 1 ≤ (yaoF (a - 1))^[3] 2 :=
        (yaoF_mono_right (a - 1)).iterate 3 (by omega)
      have h2 : (yaoF (a - 1))^[3] 2 = yaoF (a - 1 + 1) 3 := (yaoF_iter (a - 1) 3).symm
      have heq : a - 1 + 1 = a := by omega
      rwa [h2, heq] at h1
    have hn_pow : n ≤ 2 ^ (Nat.log 2 n + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by omega) n)
    have hpow_le : 2 ^ (Nat.log 2 n + 1) ≤ yaoF a 4 := by
      have h0 : yaoF 0 (Nat.log 2 n + 1) ≤ yaoF (a - 1) (Nat.log 2 n + 1) :=
        yaoF_mono_left _ (Nat.zero_le _)
      have h1 : yaoF (a - 1) (Nat.log 2 n + 1) ≤ yaoF (a - 1) (yaoF a 3) :=
        yaoF_mono_right (a - 1) (by omega)
      have h2 : yaoF (a - 1) (yaoF a 3) = yaoF a 4 := by
        have heq : a - 1 + 1 = a := by omega
        conv_rhs => rw [← heq, yaoF_succ_succ, heq]
      exact h0.trans (h1.trans (le_of_eq h2))
    have h4 : yaoF a 4 ≤ yaoTower a 4 := by
      dsimp only [yaoTower]; omega
    exact hn_pow.trans (hpow_le.trans h4)

/-! ### Recursive Block-Tower Construction (`yaoBuildOnBlocks`) -/

/-- Step 1 of the level-`k + 1` recursion: build prefixes and suffixes for `q` contiguous chunks
of size `B` covering `Fin b`, collecting the `q` full-chunk wires. -/
private theorem buildChunkPrefixesSuffixes {n b B : ℕ} (hB : 0 < B) (ip : IntervalProg n)
    (blk : Fin b → Wire n ip.size) (hadj : IsAdjacentBlocks ip blk) :
    ∀ (t : ℕ) (ht : t * B ≤ b),
      let r := min (t * B) b
      ∃ (ip' : IntervalProg n) (super : Fin t → Wire n ip'.size),
        ip'.size ≤ ip.size + 2 * r ∧
        ip.Extends ip' ∧
        (∀ c : Fin t,
          let lo := c.val * B
          let hi := min (b - 1) ((c.val + 1) * B - 1)
          ∃ (hlo : lo < b) (hhi : hi < b),
            (ip'.wireRange (super c)).left = (ip.wireRange (blk ⟨lo, hlo⟩)).left ∧
            (ip'.wireRange (super c)).right = (ip.wireRange (blk ⟨hi, hhi⟩)).right) ∧
        (∀ c : Fin t, ∀ x : Fin b, (hxl : c.val * B ≤ x.val) → (hxr : x.val < (c.val + 1) * B) →
          let lo := c.val * B
          let hi := min (b - 1) ((c.val + 1) * B - 1)
          ∃ (hlo : lo < b) (hhi : hi < b),
            ip'.HasRange ⟨(ip.wireRange (blk ⟨lo, hlo⟩)).left, (ip.wireRange (blk x)).right,
              isAdjacentBlocks_mono hadj ⟨lo, hlo⟩ x (by change c.val * B ≤ x.val; omega)⟩ ∧
            ip'.HasRange ⟨(ip.wireRange (blk x)).left, (ip.wireRange (blk ⟨hi, hhi⟩)).right,
              isAdjacentBlocks_mono hadj x ⟨hi, hhi⟩
                (by change x.val ≤ min (b - 1) ((c.val + 1) * B - 1); have := x.isLt; omega)⟩)
  | 0, _ => by
    refine ⟨ip, fun c ↦ c.elim0, by simp, IntervalProg.extends_refl ip,
      fun c ↦ c.elim0, fun c ↦ c.elim0⟩
  | t + 1, ht => by
    obtain ⟨ip₁, super₁, hsz₁, hext₁, hsup₁, hps₁⟩ :=
      buildChunkPrefixesSuffixes hB ip blk hadj t (by
        have : t * B ≤ (t + 1) * B := Nat.mul_le_mul_right B (Nat.le_succ t)
        omega)
    obtain ⟨f₁, hf₁⟩ := hext₁
    have hlt_b : t * B < b := by
      have : t * B + B = (t + 1) * B := by ring
      omega
    let lo : Fin b := ⟨t * B, hlt_b⟩
    let hiVal := min (b - 1) ((t + 1) * B - 1)
    have hhi_lt : hiVal < b := by dsimp only [hiVal]; omega
    let hi : Fin b := ⟨hiVal, hhi_lt⟩
    let d := hiVal - lo.val
    have hlo_le_hi : lo.val ≤ hiVal := by
      dsimp only [lo, hiVal]
      have : t * B + B = (t + 1) * B := by ring
      omega
    have hd_lt : lo.val + d < b := by omega
    let blk₁ : Fin b → Wire n ip₁.size := fun j ↦ f₁ (blk j)
    have hadj₁ : IsAdjacentBlocks ip₁ blk₁ := fun j hj ↦ by
      dsimp only [blk₁]; rw [hf₁, hf₁]; exact hadj j hj
    obtain ⟨ip₂, wFull, hsz₂, hext₂, hwl, hwr, hpre₂⟩ :=
      buildBlockPrefixes ip₁ blk₁ hadj₁ lo d hd_lt
    obtain ⟨f₂, hf₂⟩ := hext₂
    let blk₂ : Fin b → Wire n ip₂.size := fun j ↦ f₂ (blk₁ j)
    have hadj₂ : IsAdjacentBlocks ip₂ blk₂ := fun j hj ↦ by
      dsimp only [blk₂]; rw [hf₂, hf₂]; exact hadj₁ j hj
    obtain ⟨ip₃, hsz₃, hext₃, hsuf₃⟩ :=
      buildBlockSuffixes ip₂ blk₂ hadj₂ hi d (by change d ≤ hiVal; omega)
    obtain ⟨f₃, hf₃⟩ := hext₃
    have hext₁₃ : ip₁.Extends ip₃ := IntervalProg.extends_trans ⟨f₂, hf₂⟩ ⟨f₃, hf₃⟩
    have hext₀₃ : ip.Extends ip₃ := IntervalProg.extends_trans ⟨f₁, hf₁⟩ hext₁₃
    let super₃ : Fin (t + 1) → Wire n ip₃.size :=
      Fin.lastCases (f₃ wFull) (fun c ↦ f₃ (f₂ (super₁ c)))
    have hd_le_B : d + 1 ≤ B := by
      dsimp only [d, lo, hiVal]
      have : t * B + B = (t + 1) * B := by ring
      omega
    have hr_step : min ((t + 1) * B) b = min (t * B) b + B := by
      have h1 : t * B ≤ b := by
        have : t * B + B = (t + 1) * B := by ring
        omega
      have : t * B + B = (t + 1) * B := by ring
      omega
    refine ⟨ip₃, super₃, ?_, hext₀₃, ?_, ?_⟩
    · rw [hsz₃, hsz₂, hr_step]; omega
    · intro c
      refine Fin.lastCases ?_ ?_ c
      · refine ⟨hlt_b, hhi_lt, ?_, ?_⟩
        · simp only [super₃, Fin.lastCases_last, Fin.val_last, hf₃, hwl, blk₁, hf₁, lo]
        · simp only [super₃, Fin.lastCases_last, Fin.val_last, hf₃, hwr, blk₁, hf₁]
          have hhi_eq : (⟨lo.val + d, hd_lt⟩ : Fin b) = ⟨min (b - 1) ((t + 1) * B - 1), hhi_lt⟩ :=
            Fin.ext (by dsimp only [lo, d, hiVal]; omega)
          rw [hhi_eq]
      · intro c'
        obtain ⟨hlo', hhi', hl', hr'⟩ := hsup₁ c'
        refine ⟨hlo', hhi', ?_, ?_⟩
        · simp only [super₃, Fin.lastCases_castSucc, Fin.val_castSucc, hf₃, hf₂, hl']
        · simp only [super₃, Fin.lastCases_castSucc, Fin.val_castSucc, hf₃, hf₂, hr']
    · intro c
      refine Fin.lastCases ?_ ?_ c
      · intro x hxl hxr
        rw [Fin.val_last] at hxl hxr
        refine ⟨hlt_b, hhi_lt, ?_, ?_⟩
        · have hp := (hpre₂ x (by change lo.val ≤ x.val; exact hxl) (by
            have hx := x.isLt; dsimp only [lo, d, hiVal]; omega)).mono ⟨f₃, hf₃⟩
          simpa only [blk₁, hf₁, Fin.val_last, lo] using hp
        · have hs := hsuf₃ x (by change hiVal - d ≤ x.val; dsimp only [d, lo, hiVal]; omega)
            (by change x.val ≤ hiVal; have hx := x.isLt; dsimp only [hiVal]; omega)
          simpa only [blk₂, blk₁, hf₂, hf₁, Fin.val_last, hi, hiVal] using hs
      · intro c' x hxl hxr
        rw [Fin.val_castSucc] at hxl hxr
        obtain ⟨hlo', hhi', hp', hs'⟩ := hps₁ c' x hxl hxr
        exact ⟨hlo', hhi', hp'.mono hext₁₃, hs'.mono hext₁₃⟩

/-- Core Yao / Alon–Schieber block-tower builder: for any `b ≤ yaoTower k d` adjacent blocks in
`ip`, we add at most `4 * d * b` binary gates so that every block-range `[l, r]` is partitioned
into at most `2 * k + 8` strictly adjacent wires. -/
private theorem yaoBuildOnBlocks {n : ℕ} :
    ∀ (k d b : ℕ), b ≤ yaoTower k d →
      ∀ (ip : IntervalProg n) (blk : Fin b → Wire n ip.size),
        IsAdjacentBlocks ip blk →
        ∃ ip' : IntervalProg n,
          ip'.size ≤ ip.size + 4 * d * b ∧
          ip.Extends ip' ∧
          ∀ l r : Fin b, l ≤ r →
            ∃ ws : List (Wire n ip'.size),
              ws.length ≤ 2 * k + 8 ∧
              IsAdjacentPartition ip' ws
                (ip.wireRange (blk l)).left (ip.wireRange (blk r)).right
  | 0, 0, b, hb, ip, blk, hadj => by
    refine ⟨ip, by simp, IntervalProg.extends_refl ip, fun l r hlr ↦ ?_⟩
    obtain ⟨ws, hlen, hp⟩ := consecutiveBlockPartition ip blk hadj (r.val - l.val) l (by
      have := r.isLt; change l.val ≤ r.val at hlr; omega)
    have hreq : (⟨l.val + (r.val - l.val), by
        have := r.isLt; change l.val ≤ r.val at hlr; omega⟩ : Fin b) = r :=
      Fin.ext (by change l.val + (r.val - l.val) = r.val; change l.val ≤ r.val at hlr; omega)
    rw [hreq] at hp
    have hb4 : b ≤ 4 := hb
    have hrl : r.val < b := r.isLt
    exact ⟨ws, by omega, hp⟩
  | 0, d + 1, b, hb, ip, blk, hadj => by
    by_cases hb4 : b ≤ 4
    · obtain ⟨ip', hsz, hext, hans⟩ := yaoBuildOnBlocks 0 d b (by
        have h4 : 4 ≤ yaoTower 0 d := by
          dsimp only [yaoTower, yaoF]
          have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
          omega
        omega) ip blk hadj
      exact ⟨ip', by
        have : 4 * d * b ≤ 4 * (d + 1) * b := Nat.mul_le_mul_right b (by omega)
        omega, hext, hans⟩
    · let mid := b / 2
      have hmid_pos : 0 < mid := by omega
      have hrm_pos : 0 < b - mid := by omega
      have hpow : yaoTower 0 (d + 1) = 2 * yaoTower 0 d := by
        dsimp only [yaoTower, yaoF]; rw [Nat.pow_succ]; ring
      have hmid_le : mid ≤ yaoTower 0 d := by omega
      have hrm_le : b - mid ≤ yaoTower 0 d := by omega
      obtain ⟨ip₁, hsz₁, hext₁, hsuf₁⟩ :=
        buildBlockSuffixes ip blk hadj ⟨mid - 1, by omega⟩ (mid - 1) (le_refl _)
      obtain ⟨f₁, hf₁⟩ := hext₁
      let blk₁ : Fin b → Wire n ip₁.size := fun j ↦ f₁ (blk j)
      have hadj₁ : IsAdjacentBlocks ip₁ blk₁ := fun j hj ↦ by
        dsimp only [blk₁]; rw [hf₁, hf₁]; exact hadj j hj
      obtain ⟨ip₂, _, hsz₂, hext₂, _, _, hpre₂⟩ :=
        buildBlockPrefixes ip₁ blk₁ hadj₁ ⟨mid, by omega⟩ (b - mid - 1) (by
          change mid + (b - mid - 1) < b; omega)
      obtain ⟨f₂, hf₂⟩ := hext₂
      let blkL : Fin mid → Wire n ip₂.size := fun j ↦ f₂ (blk₁ ⟨j.val, by omega⟩)
      have hadjL : IsAdjacentBlocks ip₂ blkL := fun j hj ↦ by
        dsimp only [blkL]; rw [hf₂, hf₂]
        exact hadj₁ ⟨j.val, by have := j.isLt; omega⟩ (by change j.val + 1 < b; omega)
      obtain ⟨ip₃, hsz₃, hext₃, hansL⟩ := yaoBuildOnBlocks 0 d mid hmid_le ip₂ blkL hadjL
      obtain ⟨f₃, hf₃⟩ := hext₃
      let blkR : Fin (b - mid) → Wire n ip₃.size := fun j ↦ f₃ (f₂ (blk₁ ⟨mid + j.val, by omega⟩))
      have hadjR : IsAdjacentBlocks ip₃ blkR := fun j hj ↦ by
        dsimp only [blkR]; rw [hf₃, hf₃, hf₂, hf₂]
        have h := hadj₁ ⟨mid + j.val, by have := j.isLt; omega⟩
          (by change mid + j.val + 1 < b; omega)
        have heq : (⟨mid + j.val + 1, by omega⟩ : Fin b) =
            ⟨mid + (j.val + 1), by omega⟩ :=
          Fin.ext (by change mid + j.val + 1 = mid + (j.val + 1); omega)
        rwa [heq] at h
      obtain ⟨ip₄, hsz₄, hext₄, hansR⟩ := yaoBuildOnBlocks 0 d (b - mid) hrm_le ip₃ blkR hadjR
      have hext₁₄ : ip₁.Extends ip₄ :=
        IntervalProg.extends_trans ⟨f₂, hf₂⟩ (IntervalProg.extends_trans ⟨f₃, hf₃⟩ hext₄)
      have hext₂₄ : ip₂.Extends ip₄ := IntervalProg.extends_trans ⟨f₃, hf₃⟩ hext₄
      have hext₀₄ : ip.Extends ip₄ := IntervalProg.extends_trans ⟨f₁, hf₁⟩ hext₁₄
      refine ⟨ip₄, ?_, hext₀₄, fun l r hlr ↦ ?_⟩
      · have hmul : 4 * d * mid + 4 * d * (b - mid) = 4 * d * b := by
          rw [← Nat.mul_add]; congr 1; omega
        have hmul2 : 4 * (d + 1) * b = 4 * d * b + 4 * b := by ring
        omega
      · by_cases hr_lt : r.val < mid
        · have hl_lt : l.val < mid := by change l.val ≤ r.val at hlr; omega
          obtain ⟨ws, hlen, hp⟩ := hansL ⟨l.val, hl_lt⟩ ⟨r.val, hr_lt⟩ hlr
          obtain ⟨ws', hlen', hp'⟩ := hp.mono hext₄
          refine ⟨ws', by omega, ?_⟩
          simpa only [blkL, blk₁, hf₂, hf₁] using hp'
        · by_cases hl_ge : mid ≤ l.val
          · have hrlt := r.isLt
            have hllt := l.isLt
            obtain ⟨ws, hlen, hp⟩ := hansR ⟨l.val - mid, by omega⟩ ⟨r.val - mid, by omega⟩
              (by change l.val - mid ≤ r.val - mid; change l.val ≤ r.val at hlr; omega)
            refine ⟨ws, hlen, ?_⟩
            have hl_eq : (⟨mid + (l.val - mid), by omega⟩ : Fin b) = l :=
              Fin.ext (by change mid + (l.val - mid) = l.val; omega)
            have hr_eq : (⟨mid + (r.val - mid), by omega⟩ : Fin b) = r :=
              Fin.ext (by change mid + (r.val - mid) = r.val; change l.val ≤ r.val at hlr; omega)
            simpa only [blkR, blk₁, hf₃, hf₂, hf₁, hl_eq, hr_eq] using hp
          · have hsuf := (hsuf₁ l (by change mid - 1 - (mid - 1) ≤ l.val; omega)
              (by change l.val ≤ mid - 1; omega)).mono hext₁₄
            have hpre := (hpre₂ r (by change mid ≤ r.val; omega)
              (by change r.val ≤ mid + (b - mid - 1); have := r.isLt; omega)).mono hext₂₄
            obtain ⟨w₁, hw₁⟩ := hsuf
            obtain ⟨w₂, hw₂⟩ := hpre
            refine ⟨[w₁, w₂], by simp, ?_⟩
            have hadj_m : (ip₄.wireRange w₁).right.val + 1 = (ip₄.wireRange w₂).left.val := by
              rw [hw₁, hw₂]
              dsimp only [blk₁]; rw [hf₁]
              have h := hadj ⟨mid - 1, by omega⟩ (by change mid - 1 + 1 < b; omega)
              have heq : (⟨mid - 1 + 1, by omega⟩ : Fin b) = ⟨mid, by omega⟩ :=
                Fin.ext (by change mid - 1 + 1 = mid; omega)
              rwa [heq] at h
            have hp := IsAdjacentPartition.cons w₁ [w₂] _ _ hadj_m (IsAdjacentPartition.single w₂)
            simpa only [hw₁, hw₂, blk₁, hf₁] using hp
  | k + 1, 0, b, hb, ip, blk, hadj => by
    refine ⟨ip, by simp, IntervalProg.extends_refl ip, fun l r hlr ↦ ?_⟩
    obtain ⟨ws, hlen, hp⟩ := consecutiveBlockPartition ip blk hadj (r.val - l.val) l (by
      have := r.isLt; change l.val ≤ r.val at hlr; omega)
    have hreq : (⟨l.val + (r.val - l.val), by
        have := r.isLt; change l.val ≤ r.val at hlr; omega⟩ : Fin b) = r :=
      Fin.ext (by change l.val + (r.val - l.val) = r.val; change l.val ≤ r.val at hlr; omega)
    rw [hreq] at hp
    have hb8 : b ≤ 8 := hb
    have hrl : r.val < b := r.isLt
    exact ⟨ws, by omega, hp⟩
  | k + 1, d + 1, b, hb, ip, blk, hadj => by
    let dSuper := yaoF (k + 1) d
    let B := yaoTower (k + 1) d
    have hdSuper_ge : 2 ≤ dSuper := two_le_yaoF_succ k d
    have hB_eq : B = 4 * dSuper := rfl
    have hB_pos : 0 < B := by omega
    by_cases hbB : b ≤ B
    · obtain ⟨ip', hsz, hext, hans⟩ := yaoBuildOnBlocks (k + 1) d b hbB ip blk hadj
      exact ⟨ip', by
        have : 4 * d * b ≤ 4 * (d + 1) * b := Nat.mul_le_mul_right b (by omega)
        omega, hext, hans⟩
    · -- `B < b ≤ yaoTower k dSuper`. Split into `q` full chunks of size `B` plus optional tail!
      let qFull := b / B
      let rem := b % B
      have hdiv : qFull * B + rem = b := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod b B
      have hrem_lt : rem < B := Nat.mod_lt b hB_pos
      have hqFull_pos : 0 < qFull := Nat.div_pos (by omega) hB_pos
      -- Build prefixes & suffixes for the `qFull` full chunks, plus the tail chunk if `rem > 0`.
      obtain ⟨ip₁, superFull, hsz₁, hext₁, hsup₁, hps₁⟩ :=
        buildChunkPrefixesSuffixes hB_pos ip blk hadj qFull (by omega)
      obtain ⟨f₁, hf₁⟩ := hext₁
      -- Also build prefixes & suffixes for the tail chunk (if `rem > 0`), getting `q` total chunks!
      let q := if rem = 0 then qFull else qFull + 1
      have hq_le_b : q ≤ b := by
        dsimp only [q]
        split_ifs
        · exact Nat.div_le_self b B
        · have h1 : qFull * B + 1 ≤ b := by omega
          have h2 : qFull * 2 ≤ qFull * B := Nat.mul_le_mul_left qFull (by omega)
          omega
      have htw : yaoTower (k + 1) (d + 1) = yaoTower k dSuper := by
        dsimp only [yaoTower, dSuper]; rw [yaoF_succ_succ]
      have hq_le_tower : q ≤ yaoTower k dSuper := hq_le_b.trans (htw ▸ hb)
      have hBq_le : B * q ≤ 2 * b := by
        dsimp only [q]
        split_ifs
        · have : B * qFull = qFull * B := Nat.mul_comm B qFull
          omega
        · have : B * (qFull + 1) = qFull * B + B := by ring
          omega
      have hstep1 : ∃ (ip₂ : IntervalProg n) (super : Fin q → Wire n ip₂.size),
          ip₂.size ≤ ip.size + 2 * b ∧
          ip.Extends ip₂ ∧
          IsAdjacentBlocks ip₂ super ∧
          (∀ c : Fin q,
            let lo := c.val * B
            let hi := min (b - 1) ((c.val + 1) * B - 1)
            ∃ (hlo : lo < b) (hhi : hi < b),
              (ip₂.wireRange (super c)).left = (ip.wireRange (blk ⟨lo, hlo⟩)).left ∧
              (ip₂.wireRange (super c)).right = (ip.wireRange (blk ⟨hi, hhi⟩)).right) ∧
          (∀ c : Fin q, ∀ x : Fin b, (hxl : c.val * B ≤ x.val) → (hxr : x.val < (c.val + 1) * B) →
            let lo := c.val * B
            let hi := min (b - 1) ((c.val + 1) * B - 1)
            ∃ (hlo : lo < b) (hhi : hi < b),
              ip₂.HasRange ⟨(ip.wireRange (blk ⟨lo, hlo⟩)).left, (ip.wireRange (blk x)).right,
                isAdjacentBlocks_mono hadj ⟨lo, hlo⟩ x (by change c.val * B ≤ x.val; omega)⟩ ∧
              ip₂.HasRange ⟨(ip.wireRange (blk x)).left, (ip.wireRange (blk ⟨hi, hhi⟩)).right,
                isAdjacentBlocks_mono hadj x ⟨hi, hhi⟩
                  (by change x.val ≤ min (b - 1) ((c.val + 1) * B - 1)
                      have := x.isLt; omega)⟩) := by
        by_cases hrem0 : rem = 0
        · have hqeq : q = qFull := by simp [q, hrem0]
          refine ⟨ip₁, fun c ↦ superFull ⟨c.val, by omega⟩, by
            have : min (qFull * B) b ≤ b := min_le_right _ _
            omega, ⟨f₁, hf₁⟩, fun c hc ↦ ?_, fun c ↦ hsup₁ ⟨c.val, by omega⟩,
            fun c ↦ hps₁ ⟨c.val, by omega⟩⟩
          obtain ⟨hlo1, hhi1, _, hr1⟩ := hsup₁ ⟨c.val, by omega⟩
          obtain ⟨hlo2, hhi2, hl2, _⟩ := hsup₁ ⟨c.val + 1, by omega⟩
          dsimp only at hlo2
          rw [hr1, hl2]
          have hpos_c : 1 ≤ (c.val + 1) * B := Nat.mul_pos (Nat.succ_pos _) hB_pos
          have hhi_eq : min (b - 1) ((c.val + 1) * B - 1) = (c.val + 1) * B - 1 := by
            have hle : (c.val + 1) * B ≤ qFull * B :=
              Nat.mul_le_mul_right B (by omega)
            omega
          have hadj_c := hadj ⟨min (b - 1) ((c.val + 1) * B - 1), hhi1⟩ (by
            change min (b - 1) ((c.val + 1) * B - 1) + 1 < b; omega)
          have hnext : (⟨min (b - 1) ((c.val + 1) * B - 1) + 1, by omega⟩ : Fin b) =
              ⟨(c.val + 1) * B, hlo2⟩ :=
            Fin.ext (show min (b - 1) ((c.val + 1) * B - 1) + 1 = (c.val + 1) * B by omega)
          rwa [hnext] at hadj_c
        · have hqeq : q = qFull + 1 := by simp [q, hrem0]
          let loT : Fin b := ⟨qFull * B, by omega⟩
          let hiT : Fin b := ⟨b - 1, by omega⟩
          let dT := rem - 1
          let blk₁ : Fin b → Wire n ip₁.size := fun j ↦ f₁ (blk j)
          have hadj₁ : IsAdjacentBlocks ip₁ blk₁ := fun j hj ↦ by
            dsimp only [blk₁]; rw [hf₁, hf₁]; exact hadj j hj
          obtain ⟨ip₁', wTail, hsz₁', hext₁', htl, htr, hpreT⟩ :=
            buildBlockPrefixes ip₁ blk₁ hadj₁ loT dT (by
              change qFull * B + (rem - 1) < b; omega)
          obtain ⟨f₁', hf₁'⟩ := hext₁'
          let blk₁' : Fin b → Wire n ip₁'.size := fun j ↦ f₁' (blk₁ j)
          have hadj₁' : IsAdjacentBlocks ip₁' blk₁' := fun j hj ↦ by
            dsimp only [blk₁']; rw [hf₁', hf₁']; exact hadj₁ j hj
          obtain ⟨ip₂, hsz₂, hext₂, hsufT⟩ :=
            buildBlockSuffixes ip₁' blk₁' hadj₁' hiT dT (by change rem - 1 ≤ b - 1; omega)
          obtain ⟨f₂, hf₂⟩ := hext₂
          have hext₁₂ : ip₁.Extends ip₂ := IntervalProg.extends_trans ⟨f₁', hf₁'⟩ ⟨f₂, hf₂⟩
          have hext₀₂ : ip.Extends ip₂ := IntervalProg.extends_trans ⟨f₁, hf₁⟩ hext₁₂
          let super : Fin q → Wire n ip₂.size := fun c ↦
            if h : c.val < qFull then f₂ (f₁' (superFull ⟨c.val, h⟩)) else f₂ wTail
          have hsup_spec : ∀ c : Fin q,
              let lo := c.val * B
              let hi := min (b - 1) ((c.val + 1) * B - 1)
              ∃ (hlo : lo < b) (hhi : hi < b),
                (ip₂.wireRange (super c)).left = (ip.wireRange (blk ⟨lo, hlo⟩)).left ∧
                (ip₂.wireRange (super c)).right = (ip.wireRange (blk ⟨hi, hhi⟩)).right := by
            intro c
            dsimp only [super]
            split_ifs with hc
            · obtain ⟨hlo, hhi, hl, hr⟩ := hsup₁ ⟨c.val, hc⟩
              exact ⟨hlo, hhi, by rw [hf₂, hf₁', hl], by rw [hf₂, hf₁', hr]⟩
            · have hceq : c.val = qFull := by omega
              have hhi_eq : min (b - 1) ((c.val + 1) * B - 1) = b - 1 := by
                have : (c.val + 1) * B = qFull * B + B := by rw [hceq]; ring
                omega
              refine ⟨by rw [hceq]; omega, by omega, ?_, ?_⟩
              · rw [hf₂, htl]; dsimp only [blk₁]; rw [hf₁]
                congr 3; exact Fin.ext (show qFull * B = c.val * B by rw [hceq])
              · rw [hf₂, htr]; dsimp only [blk₁]; rw [hf₁]
                congr 3
                exact Fin.ext (show qFull * B + (rem - 1) = min (b - 1) ((c.val + 1) * B - 1) by
                  omega)
          refine ⟨ip₂, super, ?_, hext₀₂, fun c hc ↦ ?_, hsup_spec, fun c x hxl hxr ↦ ?_⟩
          · have hmin : min (qFull * B) b = qFull * B := by omega
            rw [hmin] at hsz₁
            omega
          · obtain ⟨hlo1, hhi1, _, hr1⟩ := hsup_spec c
            obtain ⟨hlo2, hhi2, hl2, _⟩ := hsup_spec ⟨c.val + 1, hc⟩
            rw [hr1, hl2]
            have hc_lt : c.val < qFull := by omega
            have hpos_c : 1 ≤ (c.val + 1) * B := Nat.mul_pos (Nat.succ_pos _) hB_pos
            have hle : (c.val + 1) * B ≤ qFull * B := Nat.mul_le_mul_right B (by omega)
            have hhi_eq : min (b - 1) ((c.val + 1) * B - 1) = (c.val + 1) * B - 1 := by omega
            have hadj_c := hadj ⟨min (b - 1) ((c.val + 1) * B - 1), hhi1⟩ (by
              change min (b - 1) ((c.val + 1) * B - 1) + 1 < b; omega)
            have hnext : (⟨min (b - 1) ((c.val + 1) * B - 1) + 1, by omega⟩ : Fin b) =
                ⟨(c.val + 1) * B, hlo2⟩ :=
              Fin.ext (show min (b - 1) ((c.val + 1) * B - 1) + 1 = (c.val + 1) * B by omega)
            rwa [hnext] at hadj_c
          · by_cases hc : c.val < qFull
            · obtain ⟨hlo, hhi, hp, hs⟩ := hps₁ ⟨c.val, hc⟩ x hxl hxr
              exact ⟨hlo, hhi, hp.mono hext₁₂, hs.mono hext₁₂⟩
            · have hceq : c.val = qFull := by omega
              have hhi_eq : min (b - 1) ((c.val + 1) * B - 1) = b - 1 := by
                have : (c.val + 1) * B = qFull * B + B := by rw [hceq]; ring
                omega
              refine ⟨by rw [hceq]; omega, by omega, ?_, ?_⟩
              · have hp := (hpreT x (by change qFull * B ≤ x.val; rw [← hceq]; exact hxl)
                  (by have hx := x.isLt; change x.val ≤ qFull * B + (rem - 1); omega)).mono
                  ⟨f₂, hf₂⟩
                have heq : (⟨qFull * B, by omega⟩ : Fin b) = ⟨c.val * B, by rw [hceq]; omega⟩ :=
                  Fin.ext (show qFull * B = c.val * B by rw [hceq])
                simpa only [loT, blk₁, hf₁, heq] using hp
              · have hs := hsufT x (by change (b - 1) - (rem - 1) ≤ x.val; rw [hceq] at hxl; omega)
                  (by have hx := x.isLt; change x.val ≤ b - 1; omega)
                have heq : hiT = ⟨min (b - 1) ((c.val + 1) * B - 1), by omega⟩ :=
                  Fin.ext (show b - 1 = min (b - 1) ((c.val + 1) * B - 1) by omega)
                simpa only [blk₁', blk₁, hf₁', hf₁, heq] using hs
      obtain ⟨ip₂, super, hsz₂, hext₀₂, hadjSuper, hsup_spec, hps_spec⟩ := hstep1
      -- Step 2: Apply level `(k, dSuper)` to the `q` super-blocks (`≤ B * q ≤ 2 * b`).
      obtain ⟨ip₃, hsz₃, hext₂₃, hansSuper⟩ :=
        yaoBuildOnBlocks k dSuper q hq_le_tower ip₂ super hadjSuper
      -- Step 3: Recursively apply level `(k + 1, d)` inside each of the `q` chunks!
      have hstep3 : ∀ (t : ℕ) (ht : t ≤ q),
          ∃ ipT : IntervalProg n,
            ipT.size ≤ ip₃.size + 4 * d * min (t * B) b ∧
            ip₃.Extends ipT ∧
            ∀ (c : Fin q), c.val < t →
              ∀ (l r : Fin b), l ≤ r → c.val * B ≤ l.val → r.val < (c.val + 1) * B →
                ∃ ws : List (Wire n ipT.size),
                  ws.length ≤ 2 * (k + 1) + 8 ∧
                  IsAdjacentPartition ipT ws
                    (ip.wireRange (blk l)).left (ip.wireRange (blk r)).right := by
        intro t
        induction t with
        | zero =>
          intro _
          exact ⟨ip₃, by simp, IntervalProg.extends_refl ip₃, fun _ hc ↦ by omega⟩
        | succ t ih =>
          intro ht
          obtain ⟨ipT, hszT, hext₃T, hansT⟩ := ih (by omega)
          obtain ⟨f₀₃, hf₀₃⟩ := IntervalProg.extends_trans hext₀₂ hext₂₃
          obtain ⟨f₃T, hf₃T⟩ := hext₃T
          let loC := t * B
          let hiC := min ((t + 1) * B) b
          have hloC_le : loC ≤ hiC := by
            have h1 : t * B ≤ b := by
              dsimp only [q] at ht
              split_ifs at ht
              · have := Nat.mul_le_mul_right B (show t ≤ qFull by omega); omega
              · have := Nat.mul_le_mul_right B (show t ≤ qFull by omega); omega
            have h2 : t * B ≤ (t + 1) * B := Nat.mul_le_mul_right B (Nat.le_succ t)
            dsimp only [loC, hiC]; omega
          let lenC := hiC - loC
          have hlenC_le : lenC ≤ B := by
            dsimp only [lenC, loC, hiC]
            have : (t + 1) * B = t * B + B := by ring
            omega
          let blkC : Fin lenC → Wire n ipT.size := fun j ↦
            f₃T (f₀₃ (blk ⟨loC + j.val, by have := j.isLt; dsimp only [lenC, hiC] at this; omega⟩))
          have hadjC : IsAdjacentBlocks ipT blkC := fun j hj ↦ by
            dsimp only [blkC]; rw [hf₃T, hf₃T, hf₀₃, hf₀₃]
            have h := hadj ⟨loC + j.val, by dsimp only [lenC, hiC] at hj; omega⟩
              (by change loC + j.val + 1 < b; dsimp only [lenC, hiC] at hj; omega)
            have heq : (⟨loC + j.val + 1, by dsimp only [lenC, hiC] at hj; omega⟩ : Fin b) =
                ⟨loC + (j.val + 1), by dsimp only [lenC, hiC] at hj; omega⟩ :=
              Fin.ext (show loC + j.val + 1 = loC + (j.val + 1) by omega)
            rwa [heq] at h
          obtain ⟨ipT', hszT', hextTT', hansC⟩ :=
            yaoBuildOnBlocks (k + 1) d lenC hlenC_le ipT blkC hadjC
          refine ⟨ipT', ?_, IntervalProg.extends_trans ⟨f₃T, hf₃T⟩ hextTT',
            fun c hc l r hlr hcl hcr ↦ ?_⟩
          · have hmin_add : min (t * B) b + lenC = min ((t + 1) * B) b := by
              dsimp only [lenC, loC, hiC]; omega
            have hmul : 4 * d * min (t * B) b + 4 * d * lenC = 4 * d * min ((t + 1) * B) b := by
              rw [← Nat.mul_add, hmin_add]
            omega
          · by_cases hct : c.val < t
            · obtain ⟨ws, hlen, hp⟩ := hansT c hct l r hlr hcl hcr
              obtain ⟨ws', hlen', hp'⟩ := hp.mono hextTT'
              exact ⟨ws', by omega, hp'⟩
            · have hceq : c.val = t := by omega
              have hl_ge : loC ≤ l.val := by dsimp only [loC]; rw [← hceq]; exact hcl
              have hr_lt : r.val < hiC := by
                have := r.isLt; dsimp only [hiC]; rw [← hceq]; omega
              obtain ⟨ws, hlen, hp⟩ := hansC ⟨l.val - loC, by omega⟩ ⟨r.val - loC, by omega⟩
                (by change l.val - loC ≤ r.val - loC; change l.val ≤ r.val at hlr; omega)
              refine ⟨ws, hlen, ?_⟩
              have hl_eq : (⟨loC + (l.val - loC), by omega⟩ : Fin b) = l :=
                Fin.ext (show loC + (l.val - loC) = l.val by omega)
              have hr_eq : (⟨loC + (r.val - loC), by omega⟩ : Fin b) = r :=
                Fin.ext (show loC + (r.val - loC) = r.val by change l.val ≤ r.val at hlr; omega)
              simpa only [blkC, hf₃T, hf₀₃, hl_eq, hr_eq] using hp
      obtain ⟨ip₄, hsz₄, hext₃₄, hansIn⟩ := hstep3 q (le_refl q)
      have hext₂₄ : ip₂.Extends ip₄ := IntervalProg.extends_trans hext₂₃ hext₃₄
      have hext₀₄ : ip.Extends ip₄ := IntervalProg.extends_trans hext₀₂ hext₂₄
      refine ⟨ip₄, ?_, hext₀₄, fun l r hlr ↦ ?_⟩
      · have hmin_b : min (q * B) b ≤ b := min_le_right _ _
        have h4db : 4 * d * min (q * B) b ≤ 4 * d * b := Nat.mul_le_mul_left _ hmin_b
        have hsup_sz : 4 * dSuper * q = B * q := by rw [hB_eq]
        have h4d1 : 4 * (d + 1) * b = 4 * d * b + 4 * b := by ring
        omega
      · have hcl_lt : l.val / B < q := by
          have hl := l.isLt
          dsimp only [q]
          split_ifs with hrem0
          · have : l.val < qFull * B := by omega
            exact (Nat.div_lt_iff_lt_mul hB_pos).mpr this
          · have : l.val < (qFull + 1) * B := by
              have : (qFull + 1) * B = qFull * B + B := by ring
              omega
            exact (Nat.div_lt_iff_lt_mul hB_pos).mpr this
        have hcr_lt : r.val / B < q := by
          have hr := r.isLt
          dsimp only [q]
          split_ifs with hrem0
          · have : r.val < qFull * B := by omega
            exact (Nat.div_lt_iff_lt_mul hB_pos).mpr this
          · have : r.val < (qFull + 1) * B := by
              have : (qFull + 1) * B = qFull * B + B := by ring
              omega
            exact (Nat.div_lt_iff_lt_mul hB_pos).mpr this
        let c₁ : Fin q := ⟨l.val / B, hcl_lt⟩
        let c₂ : Fin q := ⟨r.val / B, hcr_lt⟩
        have hc₁_le : c₁.val ≤ c₂.val := Nat.div_le_div_right hlr
        have hl_lo : c₁.val * B ≤ l.val := by
          have := Nat.div_mul_le_self l.val B; exact this
        have hl_hi : l.val < (c₁.val + 1) * B := by
          have h1 := Nat.div_add_mod l.val B
          have h2 := Nat.mod_lt l.val hB_pos
          have h3 : (c₁.val + 1) * B = B * (l.val / B) + B := by dsimp only [c₁]; ring
          omega
        have hr_lo : c₂.val * B ≤ r.val := Nat.div_mul_le_self r.val B
        have hr_hi : r.val < (c₂.val + 1) * B := by
          have h1 := Nat.div_add_mod r.val B
          have h2 := Nat.mod_lt r.val hB_pos
          have h3 : (c₂.val + 1) * B = B * (r.val / B) + B := by dsimp only [c₂]; ring
          omega
        by_cases hsame : c₁.val = c₂.val
        · exact hansIn c₁ c₁.isLt l r hlr hl_lo (by rw [hsame]; exact hr_hi)
        · -- `c₁ < c₂`: suffix of `c₁` + optional super-blocks `[c₁+1, c₂-1]` + prefix of `c₂`.
          obtain ⟨_, hhi₁, _, hsuf₁⟩ := hps_spec c₁ l hl_lo hl_hi
          obtain ⟨hlo₂, _, hpre₂, _⟩ := hps_spec c₂ r hr_lo hr_hi
          obtain ⟨wSuf, hwSuf⟩ := hsuf₁.mono hext₂₄
          obtain ⟨wPre, hwPre⟩ := hpre₂.mono hext₂₄
          have hpos_c1 : 1 ≤ (c₁.val + 1) * B := Nat.mul_pos (Nat.succ_pos _) hB_pos
          have hhi₁_eq : min (b - 1) ((c₁.val + 1) * B - 1) = (c₁.val + 1) * B - 1 := by
            have hle : (c₁.val + 1) * B ≤ c₂.val * B := Nat.mul_le_mul_right B (by omega)
            have hrlt := r.isLt
            omega
          by_cases hadj_c : c₁.val + 1 = c₂.val
          · refine ⟨[wSuf, wPre], by simp, ?_⟩
            have hadj_w : (ip₄.wireRange wSuf).right.val + 1 = (ip₄.wireRange wPre).left.val := by
              rw [hwSuf, hwPre]
              have hlt_b1 : (c₁.val + 1) * B < b := by rw [hadj_c]; exact hlo₂
              have h := hadj ⟨min (b - 1) ((c₁.val + 1) * B - 1), hhi₁⟩ (by
                change min (b - 1) ((c₁.val + 1) * B - 1) + 1 < b; omega)
              have hnext : (⟨min (b - 1) ((c₁.val + 1) * B - 1) + 1, by omega⟩ : Fin b) =
                  ⟨c₂.val * B, hlo₂⟩ :=
                Fin.ext (show min (b - 1) ((c₁.val + 1) * B - 1) + 1 = c₂.val * B by
                  rw [← hadj_c]; omega)
              rwa [hnext] at h
            have hp := IsAdjacentPartition.cons wSuf [wPre] _ _ hadj_w
              (IsAdjacentPartition.single wPre)
            simpa only [hwSuf, hwPre] using hp
          · let sL : Fin q := ⟨c₁.val + 1, by omega⟩
            let sR : Fin q := ⟨c₂.val - 1, by omega⟩
            obtain ⟨wsMid₀, hlenMid₀, hpMid₀⟩ := hansSuper sL sR (by
              change c₁.val + 1 ≤ c₂.val - 1; omega)
            obtain ⟨wsMid, hlenMid, hpMid⟩ := hpMid₀.mono hext₃₄
            obtain ⟨hloM, _, hML, _⟩ := hsup_spec sL
            obtain ⟨_, hhiM, _, hMR⟩ := hsup_spec sR
            rw [hML, hMR] at hpMid
            have hpos_c2 : 1 ≤ c₂.val * B := Nat.mul_pos (by omega) hB_pos
            have hhiM_eq : min (b - 1) ((sR.val + 1) * B - 1) = c₂.val * B - 1 := by
              have h1 : sR.val + 1 = c₂.val := by dsimp only [sR]; omega
              have hrlt := r.isLt
              rw [h1]; omega
            have hadj_L : (ip₄.wireRange wSuf).right.val + 1 =
                (ip.wireRange (blk ⟨sL.val * B, hloM⟩)).left.val := by
              rw [hwSuf]
              have hlt_b1 : (c₁.val + 1) * B < b := hloM
              have h := hadj ⟨min (b - 1) ((c₁.val + 1) * B - 1), hhi₁⟩ (by
                change min (b - 1) ((c₁.val + 1) * B - 1) + 1 < b; omega)
              have hnext : (⟨min (b - 1) ((c₁.val + 1) * B - 1) + 1, by omega⟩ : Fin b) =
                  ⟨sL.val * B, hloM⟩ :=
                Fin.ext (show min (b - 1) ((c₁.val + 1) * B - 1) + 1 = sL.val * B by
                  dsimp only [sL]; omega)
              rwa [hnext] at h
            have hadj_R :
                (ip.wireRange (blk ⟨min (b - 1) ((sR.val + 1) * B - 1), hhiM⟩)).right.val + 1 =
                  (ip₄.wireRange wPre).left.val := by
              rw [hwPre]
              have h := hadj ⟨min (b - 1) ((sR.val + 1) * B - 1), hhiM⟩ (by
                change min (b - 1) ((sR.val + 1) * B - 1) + 1 < b; omega)
              have hnext : (⟨min (b - 1) ((sR.val + 1) * B - 1) + 1, by omega⟩ : Fin b) =
                  ⟨c₂.val * B, hlo₂⟩ :=
                Fin.ext (show min (b - 1) ((sR.val + 1) * B - 1) + 1 = c₂.val * B by omega)
              rwa [hnext] at h
            have hp1 : IsAdjacentPartition ip₄ (wSuf :: wsMid)
                (ip.wireRange (blk l)).left
                (ip.wireRange (blk ⟨min (b - 1) ((sR.val + 1) * B - 1), hhiM⟩)).right := by
              have h := IsAdjacentPartition.cons wSuf wsMid _ _ hadj_L hpMid
              simpa only [hwSuf] using h
            have hp2 : IsAdjacentPartition ip₄ ((wSuf :: wsMid) ++ [wPre])
                (ip.wireRange (blk l)).left (ip.wireRange (blk r)).right := by
              have h := hp1.append (IsAdjacentPartition.single wPre) hadj_R
              simpa only [hwPre] using h
            refine ⟨(wSuf :: wsMid) ++ [wPre], ?_, hp2⟩
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega

/-! ### Headline Yao Upper Bounds for Ranges and Linear Operators -/

/-- For every `n : ℕ`, there is a regular binary `IntervalProg n` of size `≤ 16 * n` in which
every contiguous range `q : Range n` partitions into at most `2 * Nat.inverseAckermann n + 8`
strictly adjacent wires. -/
theorem yaoIntervalProg (n : ℕ) :
    ∃ ip : IntervalProg n,
      ip.size ≤ 16 * n ∧
      ∀ q : Range n,
        ∃ ws : List (Wire n ip.size),
          ws.length ≤ 2 * Nat.inverseAckermann n + 8 ∧
          IsAdjacentPartition ip ws q.left q.right := by
  let ip₀ : IntervalProg n := IntervalProg.empty n
  let blk : Fin n → Wire n ip₀.size := fun j ↦ .input j
  have hadj : IsAdjacentBlocks ip₀ blk := fun t ht ↦ by
    dsimp only [blk]; rw [IntervalProg.wireRange_input, IntervalProg.wireRange_input]; rfl
  obtain ⟨ip, hsz, _, hans⟩ :=
    yaoBuildOnBlocks (Nat.inverseAckermann n) 4 n (le_yaoTower_inverseAckermann n) ip₀ blk hadj
  refine ⟨ip, ?_, fun q ↦ ?_⟩
  · simp only [ip₀, IntervalProg.size_empty, zero_add] at hsz
    omega
  · obtain ⟨ws, hlen, hp⟩ := hans q.left q.right q.le
    refine ⟨ws, hlen, ?_⟩
    simp only [blk, IntervalProg.wireRange_input] at hp
    exact hp

private theorem listProd_map_eval_eq_lift {n : ℕ} {S : Type*} [Semigroup S] (x : Fin n → S)
    {α : Type*} (f : α → Range n) :
    ∀ (ws : List α) (hws : ws ≠ []),
      listProd (ws.map fun w ↦ (f w).eval x) (by simpa using hws) =
        FreeSemigroup.lift x (listProd (ws.map fun w ↦ (f w).word) (by simpa using hws))
  | [], hws => absurd rfl hws
  | [w], _ => by
    change listProd [(f w).eval x] _ = FreeSemigroup.lift x (listProd [(f w).word] _)
    rw [listProd_singleton, listProd_singleton, Range.eval_eq]
  | w :: w' :: t, _ => by
    change listProd ((f w).eval x :: (f w').eval x :: t.map fun u ↦ (f u).eval x) _ =
      FreeSemigroup.lift x (listProd ((f w).word :: (f w').word :: t.map fun u ↦ (f u).word) _)
    rw [listProd_cons_cons, listProd_cons_cons, map_mul, Range.eval_eq]
    congr 1
    exact listProd_map_eval_eq_lift x f (w' :: t) (List.cons_ne_nil _ _)

/-- **Yao [23] range-query upper bound (`SemigroupDAGCircuit`)**: any `m` range queries on `n`
inputs admit a regular `SemigroupDAGCircuit n m` of wire size
`≤ 32 * n + (2 * Nat.inverseAckermann n + 8) * m` computing `qs` over every semigroup `(S, *)`. -/
theorem yao_ranges_dag {m n : ℕ} (qs : Fin m → Range n) :
    ∃ C : SemigroupDAGCircuit n m,
      C.wireSize ≤ 32 * n + (2 * Nat.inverseAckermann n + 8) * m ∧
      (∀ i j, C.outPathCount i j = if (qs i).left ≤ j ∧ j ≤ (qs i).right then 1 else 0) ∧
      ∀ (S : Type*) [Semigroup S], C.ComputesRanges (S := S) qs := by
  classical
  obtain ⟨ip, hsz, hans⟩ := yaoIntervalProg n
  choose outWires hlen hp using fun i ↦ hans (qs i)
  have hne : ∀ i, outWires i ≠ [] := fun i ↦ (hp i).ne_nil
  refine ⟨ip.toDAG outWires hne, ?_, ?_, ?_⟩
  · rw [ip.wireSize_toDAG outWires hne]
    have hsum : ∑ i : Fin m, (outWires i).length ≤
        (2 * Nat.inverseAckermann n + 8) * m := by
      calc
        ∑ i : Fin m, (outWires i).length
            ≤ ∑ _ : Fin m, (2 * Nat.inverseAckermann n + 8) :=
              Finset.sum_le_sum fun i _ ↦ hlen i
        _ = (2 * Nat.inverseAckermann n + 8) * m := by simp [mul_comm]
    omega
  · intro i j
    rw [ip.outPathCount_toDAG outWires hne i j]
    exact (hp i).pathCount_eq j
  · intro S _ x
    funext i
    rw [ip.eval_toDAG outWires hne x i,
      listProd_map_eval_eq_lift x ip.wireRange (outWires i) (hne i),
      (hp i).word_eq, Range.eval_eq]

/-- **Yao [23] range-query upper bound (`BinSemigroupCircuit`)**: any `m` range queries on `n`
inputs admit a binary circuit of size `≤ 32 * n + (2 * Nat.inverseAckermann n + 8) * m`
computing `qs` simultaneously over every semigroup `(S, *)`. -/
theorem yao_ranges_upper {m n : ℕ} (qs : Fin m → Range n) :
    ∃ circ : BinSemigroupCircuit n m,
      circ.size ≤ 32 * n + (2 * Nat.inverseAckermann n + 8) * m ∧
      ∀ (S : Type*) [Semigroup S], circ.ComputesRanges (S := S) qs := by
  obtain ⟨C, hsz, _, hcomp⟩ := yao_ranges_dag qs
  refine ⟨C.toBinSemigroupCircuit, C.size_toBinSemigroupCircuit_le.trans hsz, fun S _ x ↦ ?_⟩
  rw [C.eval_toBinSemigroupCircuit x, hcomp S x]

/-- **Yao [23] linear-operator upper bound (`SemigroupDAGCircuit`)**: any `m × n` `0/1`-matrix `A`
with nonempty rows admits a regular `SemigroupDAGCircuit n m` of wire size
`≤ 32 * n + (2 * Nat.inverseAckermann n + 8) * (zeroCount A + m)` computing `A x` over every
semigroup `(S, *)`. -/
theorem yao_matrix_dag {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) :
    ∃ C : SemigroupDAGCircuit n m,
      C.IsRegularFor A ∧
      C.wireSize ≤ 32 * n + (2 * Nat.inverseAckermann n + 8) * (zeroCount A + m) ∧
      ∀ (S : Type*) [Semigroup S], C.ComputesMatrix (S := S) A hA := by
  classical
  obtain ⟨ip, hsz, hans⟩ := yaoIntervalProg n
  choose wOf hw_len hw_part using hans
  have hw_ne : ∀ q : Range n, wOf q ≠ [] := fun q ↦ (hw_part q).ne_nil
  let outWires : Fin m → List (Wire n ip.size) := fun i ↦ (rowRanges A i).flatMap wOf
  have hne_out : ∀ i, outWires i ≠ [] := by
    intro i h
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (rowRanges_ne_nil (hA i))
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (hw_ne q)
    have : w ∈ outWires i := List.mem_flatMap.mpr ⟨q, hq, hw⟩
    rw [h] at this; cases this
  have hsum_flatMap : ∀ {α : Type} (l : List α) (f : α → List ℕ),
      (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
    intro α l f
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
  refine ⟨ip.toDAG outWires hne_out, ?_, ?_, ?_⟩
  · intro i j
    rw [ip.outPathCount_toDAG outWires hne_out i j]
    dsimp only [outWires]
    rw [List.map_flatMap, hsum_flatMap]
    have h1 : ((rowRanges A i).map fun q ↦
        ((wOf q).map fun w ↦
          if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum).sum =
        ((rowRanges A i).map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum := by
      congr 1
      exact List.map_congr_left fun q _ ↦ (hw_part q).pathCount_eq j
    rw [h1]
    have hcnt : ∀ (q : Range n),
        (if q.left ≤ j ∧ j ≤ q.right then 1 else 0) = q.toList.count j := by
      intro q
      have hnd : q.toList.Nodup := by rw [Range.toList_eq]; exact (List.nodup_finRange n).filter _
      rw [List.Nodup.count hnd]
      by_cases h : q.left ≤ j ∧ j ≤ q.right <;> simp [h, Range.mem_toList]
    have h2 : ((rowRanges A i).map fun q ↦ if q.left ≤ j ∧ j ≤ q.right then 1 else 0).sum =
        ((rowRanges A i).flatMap Range.toList).count j := by
      have hcf : ∀ (qs : List (Range n)),
          (qs.flatMap Range.toList).count j = (qs.map fun q ↦ q.toList.count j).sum := by
        intro qs
        induction qs with
        | nil => simp
        | cons q t ih => simp [List.flatMap_cons, List.count_append, ih]
      rw [hcf]; congr 1
      exact List.map_congr_left fun q _ ↦ hcnt q
    rw [h2, rowRanges_flatMap_toList A i, List.Nodup.count (rowTrueList_nodup A i)]
    by_cases hij : A i j = true
    · simp [hij, mem_rowTrueList]
    · have hij' : A i j = false := Bool.eq_false_iff.mpr hij
      simp [hij', mem_rowTrueList]
  · rw [ip.wireSize_toDAG outWires hne_out]
    let B := 2 * Nat.inverseAckermann n + 8
    have hrow_len : ∀ i : Fin m, (outWires i).length ≤ B * (rowZeroCount A i + 1) := by
      intro i
      have hf : ∀ (qs : List (Range n)), (qs.flatMap wOf).length ≤ B * qs.length := by
        intro qs
        induction qs with
        | nil => simp
        | cons q t ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have hq := hw_len q
          have hmul : B * (t.length + 1) = B * t.length + B := by ring
          omega
      exact (hf (rowRanges A i)).trans (Nat.mul_le_mul_left B (length_rowRanges_le A i))
    have hsum : ∑ i : Fin m, (outWires i).length ≤ B * (zeroCount A + m) := by
      calc
        ∑ i : Fin m, (outWires i).length
            ≤ ∑ i : Fin m, B * (rowZeroCount A i + 1) := Finset.sum_le_sum fun i _ ↦ hrow_len i
        _ = B * ∑ i : Fin m, (rowZeroCount A i + 1) := (Finset.mul_sum _ _ _).symm
        _ = B * ((∑ i : Fin m, rowZeroCount A i) + m) := by rw [Finset.sum_add_distrib]; simp
        _ = B * (zeroCount A + m) := by rw [zeroCount_eq_sum_rowZeroCount]
    dsimp only [B] at hsum
    omega
  · intro S _ x
    funext i
    rw [ip.eval_toDAG outWires hne_out x i,
      listProd_map_eval_eq_lift x ip.wireRange (outWires i) (hne_out i)]
    have hrr_ne : rowRanges A i ≠ [] := rowRanges_ne_nil (hA i)
    have hflat_word : ∀ (qs : List (Range n)) (hqs : qs ≠ []),
        listProd ((qs.flatMap wOf).map fun w ↦ (ip.wireRange w).word)
          (by
            intro h
            rw [List.map_eq_nil_iff] at h
            obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hqs
            obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (hw_ne q)
            have : w ∈ qs.flatMap wOf := List.mem_flatMap.mpr ⟨q, hq, hw⟩
            rw [h] at this; cases this) =
        listProd (qs.map Range.word) (by simpa using hqs) := by
      intro qs
      induction qs with
      | nil => intro h; exact absurd rfl h
      | cons q t ih =>
        intro _
        cases t with
        | nil =>
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
            List.map_nil, listProd_singleton]
          exact (hw_part q).word_eq
        | cons q' t' =>
          have htne : (q' :: t') ≠ [] := List.cons_ne_nil _ _
          have h1 :
              ((q :: q' :: t').flatMap wOf).map (fun w ↦ (ip.wireRange w).word) =
                (wOf q).map (fun w ↦ (ip.wireRange w).word) ++
                ((q' :: t').flatMap wOf).map (fun w ↦ (ip.wireRange w).word) := by
            simp [List.flatMap_cons, List.map_append]
          have hcongr : ∀ {l₁ l₂ : List (FreeSemigroup (Fin n))} (h : l₁ = l₂)
              (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), listProd l₁ h₁ = listProd l₂ h₂ := by
            rintro _ _ rfl _ _; rfl
          have hneL : (wOf q).map (fun w ↦ (ip.wireRange w).word) ≠ [] := by simpa using hw_ne q
          have hneR : ((q' :: t').flatMap wOf).map (fun w ↦ (ip.wireRange w).word) ≠ [] := by
            intro h
            rw [List.map_eq_nil_iff] at h
            obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (hw_ne q')
            have : w ∈ (q' :: t').flatMap wOf := List.mem_flatMap.mpr ⟨q', List.mem_cons_self, hw⟩
            rw [h] at this; cases this
          refine (hcongr h1 _ (List.append_ne_nil_of_left_ne_nil hneL _)).trans ?_
          rw [listProd_append _ _ hneL hneR, (hw_part q).word_eq, ih htne]
          change q.word * listProd (q'.word :: t'.map Range.word) _ =
            listProd (q.word :: q'.word :: t'.map Range.word) _
          rw [listProd_cons_cons]
    rw [hflat_word (rowRanges A i) hrr_ne, listProd_rowRanges_word A i (hA i), linearOp_apply]

/-- **Yao [23] linear-operator upper bound (`BinSemigroupCircuit`)**: any `m × n` `0/1`-matrix `A`
with nonempty rows admits a binary semigroup circuit of size
`≤ 32 * n + (2 * Nat.inverseAckermann n + 8) * (zeroCount A + m)` computing `A x` simultaneously
over every semigroup `(S, *)`. -/
theorem yao_matrix_upper {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) :
    ∃ circ : BinSemigroupCircuit n m,
      circ.size ≤ 32 * n + (2 * Nat.inverseAckermann n + 8) * (zeroCount A + m) ∧
      ∀ (S : Type*) [Semigroup S], circ.ComputesMatrix (S := S) A hA := by
  obtain ⟨C, _, hsz, hcomp⟩ := yao_matrix_dag A hA
  refine ⟨C.toBinSemigroupCircuit, C.size_toBinSemigroupCircuit_le.trans hsz, fun S _ x ↦ ?_⟩
  rw [C.eval_toBinSemigroupCircuit x, hcomp S x]

end Papers.toc_v021a009
