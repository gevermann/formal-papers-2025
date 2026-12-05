module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03013.CombinatorialPartitions
public import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Proof of the Bell-Number Formula for $a(a+2)$

This module formalizes the combinatorial proof of formula `\eqref{s=2Qxy}` from Section 6 of
`main.tex` (`arXiv:2504.03013`, lines 682–708):
- $\sum_{k=1}^{n-1} k S(n - 1, k) = B_n - B_{n-1}$,
- the exact non-initial subtraction count `(*)` for $a(a+2)$ in $\mathcal{P}_{n,k}$ and its sum
  over $1 \le k \le n - 1$,
- the initial count $B_n - 3 B_{n-1} + 1$, and
- the combined formula $(n - 3) B_{n-1} - (2n - 5) B_{n-2} + \sum_{i=0}^{n-3} B_i$ for all
  $n \ge 2$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open Combinatorics.RestrictedGrowthSeq

/-! ## Local `BlockSections` editing helpers -/

private noncomputable local instance instFintypeBlockSectionsBell (n k : ℕ) :
    Fintype (BlockSections n k) :=
  Fintype.ofEquiv _ (blockSectionsEquiv n k)

private theorem card_blockSectionsBell (n k : ℕ) :
    Fintype.card (BlockSections n k) = n.stirlingSecond k := by
  rw [← Fintype.card_congr (blockSectionsEquiv n k), Fintype.card_subtype,
    card_filter_numBlocks_eq_stirlingSecond]

private theorem sum_update_add_one_bell {k : ℕ} (len : Fin k → ℕ) (j₀ : Fin k) (v : ℕ) :
    ∑ j : Fin k, (Function.update len j₀ v j + 1) + len j₀ =
      (∑ j : Fin k, (len j + 1)) + v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ (fun j ↦ len j + 1) (Finset.mem_univ j₀)]
  have hrest : ∑ j ∈ Finset.univ.erase j₀, (Function.update len j₀ v j + 1) =
      ∑ j ∈ Finset.univ.erase j₀, (len j + 1) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  omega

private theorem len_le_sub_bell {n k : ℕ} (B : BlockSections n k) (j₀ : Fin k) :
    B.1.1 j₀ + k ≤ n := by
  have hsum := B.1.2
  have hle : ∑ j : Fin k, (if j = j₀ then B.1.1 j₀ + 1 else 1) ≤ ∑ j : Fin k, (B.1.1 j + 1) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with h
    · subst h; exact le_rfl
    · omega
  have hval : ∑ j : Fin k, (if j = j₀ then B.1.1 j₀ + 1 else 1) = B.1.1 j₀ + k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, (if j = j₀ then B.1.1 j₀ + 1 else 1) =
        ∑ _j ∈ Finset.univ.erase j₀, 1 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin, smul_eq_mul, mul_one]
    have hk : 0 < k := Fin.pos j₀
    omega
  omega

private def updateTailBell {k : ℕ} {len : Fin k → ℕ}
    (tail : ∀ j : Fin k, Fin (len j) → Fin (j.1 + 1))
    (j₀ : Fin k) (v : ℕ) (f : Fin v → Fin (j₀.1 + 1)) :
    ∀ j : Fin k, Fin (Function.update len j₀ v j) → Fin (j.1 + 1) :=
  fun j t ↦
    if h : j = j₀ then
      h ▸ f (Fin.cast (by rw [h, Function.update_self]) t)
    else
      tail j (Fin.cast (by rw [Function.update_of_ne h]) t)

private def setSectionBell {n m k : ℕ} (B : BlockSections n k) (j₀ : Fin k) (v : ℕ)
    (f : Fin v → Fin (j₀.1 + 1)) (hm : n + v = m + B.1.1 j₀) : BlockSections m k :=
  ⟨⟨Function.update B.1.1 j₀ v, by
      have h := sum_update_add_one_bell B.1.1 j₀ v
      have hB := B.1.2
      omega⟩,
    updateTailBell B.2 j₀ v f⟩

private theorem setSectionBell_len_self {n m k : ℕ} (B : BlockSections n k) (j₀ : Fin k) (v : ℕ)
    (f : Fin v → Fin (j₀.1 + 1)) (hm : n + v = m + B.1.1 j₀) :
    (setSectionBell B j₀ v f hm).1.1 j₀ = v := by
  simp [setSectionBell]

private theorem setSectionBell_len_ne {n m k : ℕ} (B : BlockSections n k) (j₀ : Fin k) (v : ℕ)
    (f : Fin v → Fin (j₀.1 + 1)) (hm : n + v = m + B.1.1 j₀) {j : Fin k} (hj : j ≠ j₀) :
    (setSectionBell B j₀ v f hm).1.1 j = B.1.1 j := by
  simp [setSectionBell, hj]

private theorem setSectionBell_tail_self {n m k : ℕ} (B : BlockSections n k) (j₀ : Fin k) (v : ℕ)
    (f : Fin v → Fin (j₀.1 + 1)) (hm : n + v = m + B.1.1 j₀)
    (t : Fin ((setSectionBell B j₀ v f hm).1.1 j₀)) :
    (setSectionBell B j₀ v f hm).2 j₀ t =
      f ⟨t.1, lt_of_lt_of_eq t.2 (setSectionBell_len_self B j₀ v f hm)⟩ := by
  change updateTailBell B.2 j₀ v f j₀ t = _
  simp [updateTailBell]
  rfl

private theorem setSectionBell_tail_ne {n m k : ℕ} (B : BlockSections n k) (j₀ : Fin k) (v : ℕ)
    (f : Fin v → Fin (j₀.1 + 1)) (hm : n + v = m + B.1.1 j₀) {j : Fin k} (hj : j ≠ j₀)
    (t : Fin ((setSectionBell B j₀ v f hm).1.1 j)) :
    (setSectionBell B j₀ v f hm).2 j t =
      B.2 j ⟨t.1, lt_of_lt_of_eq t.2 (setSectionBell_len_ne B j₀ v f hm hj)⟩ := by
  change updateTailBell B.2 j₀ v f j t = _
  simp [updateTailBell, hj]
  rfl

private theorem blockSectionsBell_ext {n k : ℕ}
    {B₁ B₂ : BlockSections n k}
    (hlen : ∀ j : Fin k, B₁.1.1 j = B₂.1.1 j)
    (htail : ∀ (j : Fin k) (t : Fin (B₁.1.1 j)),
      B₁.2 j t = B₂.2 j ⟨t.1, lt_of_lt_of_eq t.2 (hlen j)⟩) : B₁ = B₂ := by
  rcases B₁ with ⟨⟨len₁, hsum₁⟩, tail₁⟩
  rcases B₂ with ⟨⟨len₂, hsum₂⟩, tail₂⟩
  have hlen_eq : len₁ = len₂ := funext hlen
  subst hlen_eq
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext j t
  exact htail j t

private theorem setSectionBell_setSectionBell_eq {n m k : ℕ} (B : BlockSections n k) (j₀ : Fin k)
    (v : ℕ) (f : Fin v → Fin (j₀.1 + 1)) (hm : n + v = m + B.1.1 j₀)
    (v' : ℕ) (g : Fin v' → Fin (j₀.1 + 1))
    (hm' : m + v' = n + (setSectionBell B j₀ v f hm).1.1 j₀)
    (hv : v' = B.1.1 j₀)
    (hg : ∀ t : Fin (B.1.1 j₀), g ⟨t.1, lt_of_lt_of_eq t.2 hv.symm⟩ = B.2 j₀ t) :
    setSectionBell (setSectionBell B j₀ v f hm) j₀ v' g hm' = B := by
  refine blockSectionsBell_ext ?_ ?_
  · intro j
    by_cases hj : j = j₀
    · subst hj; rw [setSectionBell_len_self, hv]
    · rw [setSectionBell_len_ne _ _ _ _ _ hj, setSectionBell_len_ne _ _ _ _ _ hj]
  · intro j t
    by_cases hj : j = j₀
    · subst hj
      rw [setSectionBell_tail_self]
      have ht : t.1 < B.1.1 j :=
        lt_of_lt_of_eq t.2 ((setSectionBell_len_self _ _ _ _ _).trans hv)
      exact hg ⟨t.1, ht⟩
    · rw [setSectionBell_tail_ne _ _ _ _ _ hj, setSectionBell_tail_ne _ _ _ _ _ hj]

private theorem sum_tail_eq_sub_bell {n k : ℕ} (B : BlockSections n k) :
    ∑ j : Fin k, B.1.1 j = n - k := by
  have hsum := B.1.2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hsum
  omega

/-! ## Proof 5: Combinatorial proof of `\eqref{s=2Qxy}` (lines 682–708) -/

/-- Combinatorial Stirling–Bell identity $\sum_{k=1}^{n-1} k S(n - 1, k) + B_{n-1} = B_n$ for
$n \ge 1$. -/
theorem sum_mul_stirlingSecond_add_bell {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), k * (n - 1).stirlingSecond k + (n - 1).bell = n.bell := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  rw [Nat.bell_eq_sum_stirlingSecond (m + 1), Nat.bell_eq_sum_stirlingSecond m]
  conv_rhs =>
    rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, add_zero]
  have hrec : ∀ k ∈ Finset.range (m + 1),
      (m + 1).stirlingSecond (k + 1) = (k + 1) * m.stirlingSecond (k + 1) + m.stirlingSecond k :=
    fun k _ ↦ Nat.stirlingSecond_succ_succ m k
  rw [Finset.sum_congr rfl hrec, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m), mul_zero,
    add_zero]
  refine Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
    (fun a ha b hb h ↦ by rw [Finset.mem_Icc] at ha hb; omega)
    (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩,
      by omega⟩)
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1])

/-- Subtraction form $\sum_{k=1}^{n-1} k S(n - 1, k) = B_n - B_{n-1}$ for $n \ge 1$. -/
theorem sum_mul_stirlingSecond_eq_bell_sub {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), k * (n - 1).stirlingSecond k = n.bell - (n - 1).bell := by
  have h := sum_mul_stirlingSecond_add_bell hn
  omega

private abbrev TailPosGe1 (m k : ℕ) :=
  Σ B : BlockSections m k, Σ j : { j : Fin k // 1 ≤ j.1 }, Fin (B.1.1 j.1)

private abbrev GoodTailPos (m k : ℕ) :=
  { p : TailPosGe1 m k // (p.1.2 p.2.1.1 p.2.2).1 + 2 ≤ p.2.1.1.1 }

private abbrev BadTailPos (m k : ℕ) :=
  { p : TailPosGe1 m k // ¬ ((p.1.2 p.2.1.1 p.2.2).1 + 2 ≤ p.2.1.1.1) }

private abbrev PosGe1 (m k : ℕ) :=
  Σ B : BlockSections m k, Σ j : { j : Fin k // 1 ≤ j.1 }, Fin (B.1.1 j.1 + 1)

private theorem sigma_fin_eq {α : Type*} (len : α → ℕ) {a₁ a₂ : α} (ha : a₁ = a₂)
    (u₁ : Fin (len a₁)) (u₂ : Fin (len a₂)) (hu : u₁.1 = u₂.1) :
    (⟨a₁, u₁⟩ : Σ a : α, Fin (len a)) = ⟨a₂, u₂⟩ := by
  subst ha
  cases Fin.ext hu
  rfl

private theorem sigma_ge1_fin_eq {m k : ℕ} (len : BlockSections m k → { j : Fin k // 1 ≤ j.1 } → ℕ)
    {B₁ B₂ : BlockSections m k} (hB : B₁ = B₂)
    {j₁ j₂ : { j : Fin k // 1 ≤ j.1 }} (hj : j₁ = j₂)
    (u₁ : Fin (len B₁ j₁)) (u₂ : Fin (len B₂ j₂)) (hu : u₁.1 = u₂.1) :
    (⟨B₁, j₁, u₁⟩ : Σ B : BlockSections m k, Σ j : { j : Fin k // 1 ≤ j.1 }, Fin (len B j)) =
      ⟨B₂, j₂, u₂⟩ := by
  subst hB
  subst hj
  cases Fin.ext hu
  rfl

private theorem sigma_fin_bell_eq {m k : ℕ}
    {B₁ B₂ : BlockSections m k} (hB : B₁ = B₂)
    (j₁ j₂ : Fin k) (hj : j₁ = j₂)
    (u₁ : Fin (B₁.1.1 j₁)) (u₂ : Fin (B₂.1.1 j₂)) (hu : u₁.1 = u₂.1) :
    (⟨B₁, j₁, u₁⟩ : Σ B : BlockSections m k, Σ j : Fin k, Fin (B.1.1 j)) = ⟨B₂, j₂, u₂⟩ := by
  subst hB
  subst hj
  cases Fin.ext hu
  rfl

private def delTailAt {len m : ℕ} (tail : Fin len → Fin m) (u v : ℕ) (hv : v + 1 ≤ len) :
    Fin v → Fin m :=
  fun r ↦ if r.1 ≤ u then tail ⟨r.1, by omega⟩ else tail ⟨r.1 + 1, by omega⟩

private theorem delTailAt_of_le {len m : ℕ} (tail : Fin len → Fin m) (u v : ℕ) (hv : v + 1 ≤ len)
    (r : Fin v) (hr : r.1 ≤ u) :
    delTailAt tail u v hv r = tail ⟨r.1, by omega⟩ := by
  simp [delTailAt, hr]

private theorem delTailAt_of_gt {len m : ℕ} (tail : Fin len → Fin m) (u v : ℕ) (hv : v + 1 ≤ len)
    (r : Fin v) (hr : ¬ r.1 ≤ u) :
    delTailAt tail u v hv r = tail ⟨r.1 + 1, by omega⟩ := by
  simp [delTailAt, hr]

private def insTwoAt {len j₀ : ℕ} (tail : Fin len → Fin (j₀ + 1)) (u : Fin len)
    (hgood : (tail u).1 + 2 ≤ j₀) (v : ℕ) (hv : v ≤ len + 1) :
    Fin v → Fin (j₀ + 1) :=
  fun r ↦
    if h1 : r.1 ≤ u.1 then tail ⟨r.1, by omega⟩
    else if h2 : r.1 = u.1 + 1 then ⟨(tail u).1 + 2, by omega⟩
    else tail ⟨r.1 - 1, by omega⟩

private theorem insTwoAt_of_le {len j₀ : ℕ} (tail : Fin len → Fin (j₀ + 1)) (u : Fin len)
    (hgood : (tail u).1 + 2 ≤ j₀) (v : ℕ) (hv : v ≤ len + 1) (r : Fin v) (h1 : r.1 ≤ u.1) :
    insTwoAt tail u hgood v hv r = tail ⟨r.1, by omega⟩ := by
  simp [insTwoAt, h1]

private theorem insTwoAt_of_eq {len j₀ : ℕ} (tail : Fin len → Fin (j₀ + 1)) (u : Fin len)
    (hgood : (tail u).1 + 2 ≤ j₀) (v : ℕ) (hv : v ≤ len + 1) (r : Fin v) (h2 : r.1 = u.1 + 1) :
    insTwoAt tail u hgood v hv r = ⟨(tail u).1 + 2, by omega⟩ := by
  simp [insTwoAt, h2]

private theorem insTwoAt_of_gt {len j₀ : ℕ} (tail : Fin len → Fin (j₀ + 1)) (u : Fin len)
    (hgood : (tail u).1 + 2 ≤ j₀) (v : ℕ) (hv : v ≤ len + 1) (r : Fin v)
    (h1 : ¬ r.1 ≤ u.1) (h2 : ¬ r.1 = u.1 + 1) :
    insTwoAt tail u hgood v hv r = tail ⟨r.1 - 1, by omega⟩ := by
  simp [insTwoAt, h1, h2]

private def bsNonInitTwoEquivGoodTail {n k : ℕ} :
    BlockSectionNonInitAsc n k 2 ≃ GoodTailPos (n - 1) k where
  toFun p :=
    let B := p.1.1
    let j := p.1.2.1
    let u := p.1.2.2
    have hu1 : u.1 + 1 < B.1.1 j := p.2.1
    have hdiff : (B.2 j ⟨u.1 + 1, hu1⟩).1 = (B.2 j u).1 + 2 := p.2.2
    have hj1 : 1 ≤ j.1 := by have := (B.2 j ⟨u.1 + 1, hu1⟩).isLt; omega
    have hle := len_le_sub_bell B j
    have hm : n + (B.1.1 j - 1) = (n - 1) + B.1.1 j := by omega
    have hv : (B.1.1 j - 1) + 1 ≤ B.1.1 j := by omega
    let B' := setSectionBell B j (B.1.1 j - 1) (delTailAt (B.2 j) u.1 (B.1.1 j - 1) hv) hm
    have hlen : B'.1.1 j = B.1.1 j - 1 := setSectionBell_len_self B j _ _ hm
    ⟨⟨B', ⟨j, hj1⟩, ⟨u.1, by rw [hlen]; omega⟩⟩, by
      dsimp only [B']
      rw [setSectionBell_tail_self, delTailAt_of_le _ _ _ _ _ (by dsimp only; exact le_rfl)]
      have hu_eq : (⟨u.1, by omega⟩ : Fin (B.1.1 j)) = u := Fin.ext rfl
      rw [hu_eq]
      have hlt := (B.2 j ⟨u.1 + 1, hu1⟩).isLt
      omega⟩
  invFun q :=
    let B' := q.1.1
    let j := q.1.2.1.1
    let u := q.1.2.2
    have hu : u.1 < B'.1.1 j := u.isLt
    have hgood : (B'.2 j u).1 + 2 ≤ j.1 := q.2
    have hle := len_le_sub_bell B' j
    have hk : 0 < k := Fin.pos j
    have hm : (n - 1) + (B'.1.1 j + 1) = n + B'.1.1 j := by omega
    let B := setSectionBell B' j (B'.1.1 j + 1)
      (insTwoAt (B'.2 j) u hgood (B'.1.1 j + 1) le_rfl) hm
    have hlen : B.1.1 j = B'.1.1 j + 1 := setSectionBell_len_self B' j _ _ hm
    have hu1 : u.1 + 1 < B.1.1 j := by rw [hlen]; omega
    ⟨⟨B, j, ⟨u.1, by rw [hlen]; omega⟩⟩, ⟨hu1, by
      dsimp only [B]
      rw [setSectionBell_tail_self, setSectionBell_tail_self,
        insTwoAt_of_eq _ _ _ _ _ _ rfl,
        insTwoAt_of_le _ _ _ _ _ _ (by dsimp only; exact le_rfl)]⟩⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨B, j, u⟩, hu1, hdiff⟩
    dsimp only at hu1 hdiff
    have hj1 : 1 ≤ j.1 := by have := (B.2 j ⟨u.1 + 1, hu1⟩).isLt; omega
    have hle := len_le_sub_bell B j
    have hm1 : n + (B.1.1 j - 1) = (n - 1) + B.1.1 j := by omega
    have hv1 : (B.1.1 j - 1) + 1 ≤ B.1.1 j := by omega
    let B' := setSectionBell B j (B.1.1 j - 1) (delTailAt (B.2 j) u.1 (B.1.1 j - 1) hv1) hm1
    have hlen' : B'.1.1 j = B.1.1 j - 1 := setSectionBell_len_self B j _ _ hm1
    have hm2 : (n - 1) + (B'.1.1 j + 1) = n + B'.1.1 j := by rw [hlen']; omega
    have hu' : u.1 < B'.1.1 j := by rw [hlen']; omega
    have hgood' : (B'.2 j ⟨u.1, hu'⟩).1 + 2 ≤ j.1 := by
      dsimp only [B']
      rw [setSectionBell_tail_self]
      rw [delTailAt_of_le _ _ _ _ _ (by dsimp only; exact le_rfl)]
      have hu_eq : (⟨u.1, by omega⟩ : Fin (B.1.1 j)) = u := Fin.ext rfl
      rw [hu_eq]
      have hlt := (B.2 j ⟨u.1 + 1, hu1⟩).isLt
      omega
    have hB_eq : setSectionBell B' j (B'.1.1 j + 1)
        (insTwoAt (B'.2 j) ⟨u.1, hu'⟩ hgood' (B'.1.1 j + 1) le_rfl) hm2 = B := by
      refine setSectionBell_setSectionBell_eq B j _ _ hm1 _ _ hm2
        (by rw [hlen']; omega) fun r ↦ ?_
      have hr_lt := r.isLt
      by_cases hr1 : r.1 ≤ u.1
      · rw [insTwoAt_of_le _ _ _ _ _ _ (by dsimp only; exact hr1)]
        dsimp only [B']
        rw [setSectionBell_tail_self, delTailAt_of_le _ _ _ _ _ (by dsimp only; exact hr1)]
      · by_cases hr2 : r.1 = u.1 + 1
        · rw [insTwoAt_of_eq _ _ _ _ _ _ (by dsimp only; exact hr2)]
          apply Fin.ext
          dsimp only [B']
          rw [setSectionBell_tail_self, delTailAt_of_le _ _ _ _ _ (by dsimp only; exact le_rfl)]
          have hu_eq : (⟨u.1, by omega⟩ : Fin (B.1.1 j)) = u := Fin.ext rfl
          have hr_eq : r = ⟨u.1 + 1, hu1⟩ := Fin.ext hr2
          rw [hu_eq, hr_eq]
          exact hdiff.symm
        · rw [insTwoAt_of_gt _ _ _ _ _ _ (by dsimp only; exact hr1) (by dsimp only; exact hr2)]
          dsimp only [B']
          rw [setSectionBell_tail_self, delTailAt_of_gt _ _ _ _ _ (by dsimp only; omega)]
          exact congrArg (B.2 j) (Fin.ext (by dsimp only; omega))
    exact sigma_fin_bell_eq hB_eq j j rfl _ u rfl
  right_inv q := by
    apply Subtype.ext
    rcases q with ⟨⟨B', ⟨j, hj1⟩, u⟩, hgood⟩
    have hu : u.1 < B'.1.1 j := u.isLt
    have hle := len_le_sub_bell B' j
    have hk : 0 < k := Fin.pos j
    have hm1 : (n - 1) + (B'.1.1 j + 1) = n + B'.1.1 j := by omega
    let B := setSectionBell B' j (B'.1.1 j + 1)
      (insTwoAt (B'.2 j) u hgood (B'.1.1 j + 1) le_rfl) hm1
    have hlen : B.1.1 j = B'.1.1 j + 1 := setSectionBell_len_self B' j _ _ hm1
    have hm2 : n + (B.1.1 j - 1) = (n - 1) + B.1.1 j := by rw [hlen]; omega
    have hv2 : (B.1.1 j - 1) + 1 ≤ B.1.1 j := by rw [hlen]; omega
    have hB'_eq : setSectionBell B j (B.1.1 j - 1)
        (delTailAt (B.2 j) u.1 (B.1.1 j - 1) hv2) hm2 = B' := by
      refine setSectionBell_setSectionBell_eq B' j _ _ hm1 _ _ hm2
        (by rw [hlen]; omega) fun r ↦ ?_
      have hr_lt := r.isLt
      by_cases hr : r.1 ≤ u.1
      · rw [delTailAt_of_le _ _ _ _ _ (by dsimp only; exact hr)]
        dsimp only [B]
        rw [setSectionBell_tail_self, insTwoAt_of_le _ _ _ _ _ _ (by dsimp only; exact hr)]
      · rw [delTailAt_of_gt _ _ _ _ _ (by dsimp only; exact hr)]
        dsimp only [B]
        rw [setSectionBell_tail_self, insTwoAt_of_gt _ _ _ _ _ _ (by dsimp only; omega)
          (by dsimp only; omega)]
        congr 1
    exact sigma_ge1_fin_eq (fun X x ↦ X.1.1 x.1) hB'_eq rfl _ u rfl

private def delTailLt {len m : ℕ} (tail : Fin len → Fin m) (u v : ℕ) (hv : v + 1 ≤ len) :
    Fin v → Fin m :=
  fun r ↦ if r.1 < u then tail ⟨r.1, by omega⟩ else tail ⟨r.1 + 1, by omega⟩

private theorem delTailLt_of_lt {len m : ℕ} (tail : Fin len → Fin m) (u v : ℕ) (hv : v + 1 ≤ len)
    (r : Fin v) (hr : r.1 < u) :
    delTailLt tail u v hv r = tail ⟨r.1, by omega⟩ := by
  simp [delTailLt, hr]

private theorem delTailLt_of_ge {len m : ℕ} (tail : Fin len → Fin m) (u v : ℕ) (hv : v + 1 ≤ len)
    (r : Fin v) (hr : ¬ r.1 < u) :
    delTailLt tail u v hv r = tail ⟨r.1 + 1, by omega⟩ := by
  simp [delTailLt, hr]

private def insValAt {len m : ℕ} (tail : Fin len → Fin m) (u : ℕ) (val : Fin m)
    (v : ℕ) (hu : u < v) (hv : v ≤ len + 1) :
    Fin v → Fin m :=
  fun r ↦
    if h1 : r.1 < u then tail ⟨r.1, by omega⟩
    else if h2 : r.1 = u then val
    else tail ⟨r.1 - 1, by omega⟩

private theorem insValAt_of_lt {len m : ℕ} (tail : Fin len → Fin m) (u : ℕ) (val : Fin m)
    (v : ℕ) (hu : u < v) (hv : v ≤ len + 1) (r : Fin v) (h1 : r.1 < u) :
    insValAt tail u val v hu hv r = tail ⟨r.1, by omega⟩ := by
  simp [insValAt, h1]

private theorem insValAt_of_eq {len m : ℕ} (tail : Fin len → Fin m) (u : ℕ) (val : Fin m)
    (v : ℕ) (hu : u < v) (hv : v ≤ len + 1) (r : Fin v) (h2 : r.1 = u) :
    insValAt tail u val v hu hv r = val := by
  simp [insValAt, h2]

private theorem insValAt_of_gt {len m : ℕ} (tail : Fin len → Fin m) (u : ℕ) (val : Fin m)
    (v : ℕ) (hu : u < v) (hv : v ≤ len + 1) (r : Fin v) (h1 : ¬ r.1 < u) (h2 : ¬ r.1 = u) :
    insValAt tail u val v hu hv r = tail ⟨r.1 - 1, by omega⟩ := by
  simp [insValAt, h1, h2]

private def badTailEquivBoolProdPos {n k : ℕ} :
    BadTailPos (n - 1) k ≃ Bool × PosGe1 (n - 2) k where
  toFun
    | ⟨⟨B, ⟨j, hj1⟩, u⟩, _⟩ =>
      have hu : u.1 < B.1.1 j := u.isLt
      have hle := len_le_sub_bell B j
      have hk : 2 ≤ k := by have := j.isLt; omega
      have hm : (n - 1) + (B.1.1 j - 1) = (n - 2) + B.1.1 j := by omega
      have hv : (B.1.1 j - 1) + 1 ≤ B.1.1 j := by omega
      let b : Bool := decide ((B.2 j u).1 = j.1)
      let B' := setSectionBell B j (B.1.1 j - 1) (delTailLt (B.2 j) u.1 (B.1.1 j - 1) hv) hm
      have hlen : B'.1.1 j = B.1.1 j - 1 := setSectionBell_len_self B j _ _ hm
      (b, ⟨B', ⟨j, hj1⟩, ⟨u.1, by rw [hlen]; omega⟩⟩)
  invFun
    | (b, ⟨B', ⟨j, hj1⟩, u⟩) =>
      have hu : u.1 < B'.1.1 j + 1 := u.isLt
      have hle := len_le_sub_bell B' j
      have hk : 2 ≤ k := by have := j.isLt; omega
      have hm : (n - 2) + (B'.1.1 j + 1) = (n - 1) + B'.1.1 j := by omega
      let val : Fin (j.1 + 1) := if b then ⟨j.1, Nat.lt_succ_self _⟩ else ⟨j.1 - 1, by omega⟩
      let B := setSectionBell B' j (B'.1.1 j + 1)
        (insValAt (B'.2 j) u.1 val (B'.1.1 j + 1) hu le_rfl) hm
      have hlen : B.1.1 j = B'.1.1 j + 1 := setSectionBell_len_self B' j _ _ hm
      ⟨⟨B, ⟨j, hj1⟩, ⟨u.1, by rw [hlen]; omega⟩⟩, by
        dsimp only [B, val]
        rw [setSectionBell_tail_self, insValAt_of_eq _ _ _ _ _ _ _ rfl]
        cases b <;> simp; omega⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨B, ⟨j, hj1⟩, u⟩, hbad⟩
    have hbad' : ¬ ((B.2 j u).1 + 2 ≤ j.1) := hbad
    have hu : u.1 < B.1.1 j := u.isLt
    have hle := len_le_sub_bell B j
    have hk : 2 ≤ k := by have := j.isLt; omega
    have hm1 : (n - 1) + (B.1.1 j - 1) = (n - 2) + B.1.1 j := by omega
    have hv1 : (B.1.1 j - 1) + 1 ≤ B.1.1 j := by omega
    let B' := setSectionBell B j (B.1.1 j - 1) (delTailLt (B.2 j) u.1 (B.1.1 j - 1) hv1) hm1
    have hlen' : B'.1.1 j = B.1.1 j - 1 := setSectionBell_len_self B j _ _ hm1
    have hm2 : (n - 2) + (B'.1.1 j + 1) = (n - 1) + B'.1.1 j := by rw [hlen']; omega
    have hu' : u.1 < B'.1.1 j + 1 := by rw [hlen']; omega
    let val : Fin (j.1 + 1) :=
      if decide ((B.2 j u).1 = j.1) then ⟨j.1, Nat.lt_succ_self _⟩
      else ⟨j.1 - 1, by omega⟩
    have hB_eq : setSectionBell B' j (B'.1.1 j + 1)
        (insValAt (B'.2 j) u.1 val (B'.1.1 j + 1) hu' le_rfl) hm2 = B := by
      refine setSectionBell_setSectionBell_eq B j _ _ hm1 _ _ hm2
        (by rw [hlen']; omega) fun r ↦ ?_
      have hr_lt := r.isLt
      by_cases hr1 : r.1 < u.1
      · rw [insValAt_of_lt _ _ _ _ _ _ _ (by dsimp only; exact hr1)]
        dsimp only [B']
        rw [setSectionBell_tail_self, delTailLt_of_lt _ _ _ _ _ (by dsimp only; exact hr1)]
      · by_cases hr2 : r.1 = u.1
        · rw [insValAt_of_eq _ _ _ _ _ _ _ (by dsimp only; exact hr2)]
          apply Fin.ext
          have hidx : r = u := Fin.ext hr2
          rw [hidx]
          by_cases heq : (B.2 j u).1 = j.1
          · simp [val, heq]
          · simp only [val, heq, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hlt := (B.2 j u).isLt
            have hlt' : (B.2 j u).1 < j.1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) heq
            omega
        · rw [insValAt_of_gt _ _ _ _ _ _ _ (by dsimp only; exact hr1) (by dsimp only; exact hr2)]
          dsimp only [B']
          rw [setSectionBell_tail_self, delTailLt_of_ge _ _ _ _ _ (by dsimp only; omega)]
          exact congrArg (B.2 j) (Fin.ext (by dsimp only; omega))
    exact sigma_ge1_fin_eq (fun X x ↦ X.1.1 x.1) hB_eq rfl _ u rfl
  right_inv q := by
    rcases q with ⟨b, ⟨B', ⟨j, hj1⟩, u⟩⟩
    have hu : u.1 < B'.1.1 j + 1 := u.isLt
    have hle := len_le_sub_bell B' j
    have hk : 2 ≤ k := by have := j.isLt; omega
    have hm1 : (n - 2) + (B'.1.1 j + 1) = (n - 1) + B'.1.1 j := by omega
    let val : Fin (j.1 + 1) := if b then ⟨j.1, Nat.lt_succ_self _⟩ else ⟨j.1 - 1, by omega⟩
    let B := setSectionBell B' j (B'.1.1 j + 1)
      (insValAt (B'.2 j) u.1 val (B'.1.1 j + 1) hu le_rfl) hm1
    have hlen : B.1.1 j = B'.1.1 j + 1 := setSectionBell_len_self B' j _ _ hm1
    have hm2 : (n - 1) + (B.1.1 j - 1) = (n - 2) + B.1.1 j := by rw [hlen]; omega
    have hv2 : (B.1.1 j - 1) + 1 ≤ B.1.1 j := by rw [hlen]; omega
    refine Prod.ext ?_ ?_
    · dsimp only [B, val]
      rw [setSectionBell_tail_self, insValAt_of_eq _ _ _ _ _ _ _ rfl]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; omega
      · simp
    · have hB'_eq : setSectionBell B j (B.1.1 j - 1)
          (delTailLt (B.2 j) u.1 (B.1.1 j - 1) hv2) hm2 = B' := by
        refine setSectionBell_setSectionBell_eq B' j _ _ hm1 _ _ hm2
          (by rw [hlen]; omega) fun r ↦ ?_
        have hr_lt := r.isLt
        by_cases hr : r.1 < u.1
        · rw [delTailLt_of_lt _ _ _ _ _ (by dsimp only; exact hr)]
          dsimp only [B]
          rw [setSectionBell_tail_self, insValAt_of_lt _ _ _ _ _ _ _ (by dsimp only; exact hr)]
        · rw [delTailLt_of_ge _ _ _ _ _ (by dsimp only; exact hr)]
          dsimp only [B]
          rw [setSectionBell_tail_self, insValAt_of_gt _ _ _ _ _ _ _ (by dsimp only; omega)
            (by dsimp only; omega)]
          congr 1
      exact sigma_ge1_fin_eq (fun X x ↦ X.1.1 x.1 + 1) hB'_eq rfl _ u rfl

private def zeroTailEquivSigma {n k : ℕ} (hk : 1 ≤ k) :
    (Σ B : BlockSections (n - 1) k, Fin (B.1.1 ⟨0, hk⟩)) ≃
      Σ i : Fin (n - k - 1), BlockSections (n - i.1 - 2) k where
  toFun
    | ⟨B, u⟩ =>
      have hle := len_le_sub_bell B ⟨0, hk⟩
      have hu := u.isLt
      have hm : (n - 1) + (B.1.1 ⟨0, hk⟩ - (u.1 + 1)) = (n - u.1 - 2) + B.1.1 ⟨0, hk⟩ := by
        omega
      ⟨⟨u.1, by omega⟩, setSectionBell B ⟨0, hk⟩ (B.1.1 ⟨0, hk⟩ - (u.1 + 1))
        (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) hm⟩
  invFun
    | ⟨i, B'⟩ =>
      have hi := i.isLt
      have hle := len_le_sub_bell B' ⟨0, hk⟩
      have hm : (n - i.1 - 2) + (B'.1.1 ⟨0, hk⟩ + (i.1 + 1)) = (n - 1) + B'.1.1 ⟨0, hk⟩ := by
        omega
      let B := setSectionBell B' ⟨0, hk⟩ (B'.1.1 ⟨0, hk⟩ + (i.1 + 1))
        (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) hm
      have hlen : B.1.1 ⟨0, hk⟩ = B'.1.1 ⟨0, hk⟩ + (i.1 + 1) :=
        setSectionBell_len_self B' ⟨0, hk⟩ _ _ hm
      ⟨B, ⟨i.1, by rw [hlen]; omega⟩⟩
  left_inv p := by
    rcases p with ⟨B, u⟩
    have hu := u.isLt
    have hle := len_le_sub_bell B ⟨0, hk⟩
    have hm1 : (n - 1) + (B.1.1 ⟨0, hk⟩ - (u.1 + 1)) = (n - u.1 - 2) + B.1.1 ⟨0, hk⟩ := by
      omega
    let B' := setSectionBell B ⟨0, hk⟩ (B.1.1 ⟨0, hk⟩ - (u.1 + 1))
      (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) hm1
    have hlen' : B'.1.1 ⟨0, hk⟩ = B.1.1 ⟨0, hk⟩ - (u.1 + 1) :=
      setSectionBell_len_self B ⟨0, hk⟩ _ _ hm1
    have hm2 : (n - u.1 - 2) + (B'.1.1 ⟨0, hk⟩ + (u.1 + 1)) = (n - 1) + B'.1.1 ⟨0, hk⟩ := by
      rw [hlen']; omega
    have hB_eq : setSectionBell B' ⟨0, hk⟩ (B'.1.1 ⟨0, hk⟩ + (u.1 + 1))
        (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) hm2 = B :=
      setSectionBell_setSectionBell_eq B ⟨0, hk⟩ _ _ hm1 _ _ hm2 (by rw [hlen']; omega)
        fun t ↦ Fin.ext (by have h := (B.2 ⟨0, hk⟩ t).isLt; dsimp only at h ⊢; omega)
    refine sigma_fin_eq (fun X ↦ X.1.1 ⟨0, hk⟩) hB_eq _ u ?_
    rfl
  right_inv q := by
    rcases q with ⟨i, B'⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    have hi := i.isLt
    have hle := len_le_sub_bell B' ⟨0, hk⟩
    have hm1 : (n - i.1 - 2) + (B'.1.1 ⟨0, hk⟩ + (i.1 + 1)) = (n - 1) + B'.1.1 ⟨0, hk⟩ := by
      omega
    let B := setSectionBell B' ⟨0, hk⟩ (B'.1.1 ⟨0, hk⟩ + (i.1 + 1))
      (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) hm1
    have hlen : B.1.1 ⟨0, hk⟩ = B'.1.1 ⟨0, hk⟩ + (i.1 + 1) :=
      setSectionBell_len_self B' ⟨0, hk⟩ _ _ hm1
    have hm2 : (n - 1) + (B.1.1 ⟨0, hk⟩ - (i.1 + 1)) = (n - i.1 - 2) + B.1.1 ⟨0, hk⟩ := by
      rw [hlen]; omega
    exact setSectionBell_setSectionBell_eq B' ⟨0, hk⟩ _ _ hm1 _ _ hm2 (by rw [hlen]; omega)
      fun t ↦ Fin.ext (by have h := (B'.2 ⟨0, hk⟩ t).isLt; dsimp only at h ⊢; omega)

private def zeroPosEquivSigma {n k : ℕ} (hk : 1 ≤ k) :
    (Σ B : BlockSections (n - 2) k, Fin (B.1.1 ⟨0, hk⟩ + 1)) ≃
      Σ i : Fin (n - k - 1), BlockSections (n - i.1 - 2) k where
  toFun
    | ⟨B, u⟩ =>
      have hle := len_le_sub_bell B ⟨0, hk⟩
      have hu := u.isLt
      have hm : (n - 2) + (B.1.1 ⟨0, hk⟩ - u.1) = (n - u.1 - 2) + B.1.1 ⟨0, hk⟩ := by omega
      ⟨⟨u.1, by omega⟩, setSectionBell B ⟨0, hk⟩ (B.1.1 ⟨0, hk⟩ - u.1)
        (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) hm⟩
  invFun
    | ⟨i, B'⟩ =>
      have hi := i.isLt
      have hle := len_le_sub_bell B' ⟨0, hk⟩
      have hm : (n - i.1 - 2) + (B'.1.1 ⟨0, hk⟩ + i.1) = (n - 2) + B'.1.1 ⟨0, hk⟩ := by omega
      let B := setSectionBell B' ⟨0, hk⟩ (B'.1.1 ⟨0, hk⟩ + i.1)
        (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) hm
      have hlen : B.1.1 ⟨0, hk⟩ = B'.1.1 ⟨0, hk⟩ + i.1 :=
        setSectionBell_len_self B' ⟨0, hk⟩ _ _ hm
      ⟨B, ⟨i.1, by rw [hlen]; omega⟩⟩
  left_inv p := by
    rcases p with ⟨B, u⟩
    have hu := u.isLt
    have hle := len_le_sub_bell B ⟨0, hk⟩
    have hm1 : (n - 2) + (B.1.1 ⟨0, hk⟩ - u.1) = (n - u.1 - 2) + B.1.1 ⟨0, hk⟩ := by omega
    let B' := setSectionBell B ⟨0, hk⟩ (B.1.1 ⟨0, hk⟩ - u.1)
      (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) hm1
    have hlen' : B'.1.1 ⟨0, hk⟩ = B.1.1 ⟨0, hk⟩ - u.1 :=
      setSectionBell_len_self B ⟨0, hk⟩ _ _ hm1
    have hm2 : (n - u.1 - 2) + (B'.1.1 ⟨0, hk⟩ + u.1) = (n - 2) + B'.1.1 ⟨0, hk⟩ := by
      rw [hlen']; omega
    have hB_eq : setSectionBell B' ⟨0, hk⟩ (B'.1.1 ⟨0, hk⟩ + u.1)
        (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) hm2 = B :=
      setSectionBell_setSectionBell_eq B ⟨0, hk⟩ _ _ hm1 _ _ hm2 (by rw [hlen']; omega)
        fun t ↦ Fin.ext (by have h := (B.2 ⟨0, hk⟩ t).isLt; dsimp only at h ⊢; omega)
    refine sigma_fin_eq (fun X ↦ X.1.1 ⟨0, hk⟩ + 1) hB_eq _ u ?_
    rfl
  right_inv q := by
    rcases q with ⟨i, B'⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    have hi := i.isLt
    have hle := len_le_sub_bell B' ⟨0, hk⟩
    have hm1 : (n - i.1 - 2) + (B'.1.1 ⟨0, hk⟩ + i.1) = (n - 2) + B'.1.1 ⟨0, hk⟩ := by omega
    let B := setSectionBell B' ⟨0, hk⟩ (B'.1.1 ⟨0, hk⟩ + i.1)
      (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) hm1
    have hlen : B.1.1 ⟨0, hk⟩ = B'.1.1 ⟨0, hk⟩ + i.1 :=
      setSectionBell_len_self B' ⟨0, hk⟩ _ _ hm1
    have hm2 : (n - 2) + (B.1.1 ⟨0, hk⟩ - i.1) = (n - i.1 - 2) + B.1.1 ⟨0, hk⟩ := by
      rw [hlen]; omega
    exact setSectionBell_setSectionBell_eq B' ⟨0, hk⟩ _ _ hm1 _ _ hm2 (by rw [hlen]; omega)
      fun t ↦ Fin.ext (by have h := (B'.2 ⟨0, hk⟩ t).isLt; dsimp only at h ⊢; omega)

private theorem card_tailPosGe1_add {n k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (TailPosGe1 (n - 1) k) +
        ∑ i ∈ Finset.range (n - k - 1), (n - i - 2).stirlingSecond k =
      (n - k - 1) * (n - 1).stirlingSecond k := by
  have hzero :
      Fintype.card (Σ B : BlockSections (n - 1) k, Fin (B.1.1 ⟨0, hk⟩)) =
        ∑ i ∈ Finset.range (n - k - 1), (n - i - 2).stirlingSecond k := by
    rw [Fintype.card_congr (zeroTailEquivSigma hk), Fintype.card_sigma,
      Fin.sum_univ_eq_sum_range (fun i ↦ Fintype.card (BlockSections (n - i - 2) k))]
    refine Finset.sum_congr rfl fun i _ ↦ card_blockSectionsBell (n - i - 2) k
  rw [← hzero, Fintype.card_sigma, Fintype.card_sigma, ← Finset.sum_add_distrib]
  have hterm : ∀ B : BlockSections (n - 1) k,
      Fintype.card (Σ j : { j : Fin k // 1 ≤ j.1 }, Fin (B.1.1 j.1)) +
        Fintype.card (Fin (B.1.1 ⟨0, hk⟩)) = n - k - 1 := by
    intro B
    rw [Fintype.card_sigma, Fintype.card_fin]
    have hsplit :
        (∑ j : { j : Fin k // 1 ≤ j.1 }, Fintype.card (Fin (B.1.1 j.1))) + B.1.1 ⟨0, hk⟩ =
        ∑ j : Fin k, B.1.1 j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hk⟩ : Fin k)), add_comm]
      congr 1
      refine Finset.sum_bij (fun (j : { j : Fin k // 1 ≤ j.1 }) _ ↦ j.1)
        (fun j _ ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ by have h' := congrArg Fin.val h; dsimp only at h'; have := j.2; omega,
           Finset.mem_univ _⟩)
        (fun a _ b _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, by
            have hne := Finset.ne_of_mem_erase hj
            have hne' : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
            omega⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ ↦ Fintype.card_fin _)
    rw [hsplit, sum_tail_eq_sub_bell B, Nat.sub_right_comm]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_blockSectionsBell (n - 1) k, smul_eq_mul, mul_comm]

private theorem card_posGe1_add {n k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (PosGe1 (n - 2) k) +
        ∑ i ∈ Finset.range (n - k - 1), (n - i - 2).stirlingSecond k =
      (n - 2) * (n - 2).stirlingSecond k := by
  have hzero :
      Fintype.card (Σ B : BlockSections (n - 2) k, Fin (B.1.1 ⟨0, hk⟩ + 1)) =
        ∑ i ∈ Finset.range (n - k - 1), (n - i - 2).stirlingSecond k := by
    rw [Fintype.card_congr (zeroPosEquivSigma hk), Fintype.card_sigma,
      Fin.sum_univ_eq_sum_range (fun i ↦ Fintype.card (BlockSections (n - i - 2) k))]
    refine Finset.sum_congr rfl fun i _ ↦ card_blockSectionsBell (n - i - 2) k
  rw [← hzero, Fintype.card_sigma, Fintype.card_sigma, ← Finset.sum_add_distrib]
  have hterm : ∀ B : BlockSections (n - 2) k,
      Fintype.card (Σ j : { j : Fin k // 1 ≤ j.1 }, Fin (B.1.1 j.1 + 1)) +
        Fintype.card (Fin (B.1.1 ⟨0, hk⟩ + 1)) = n - 2 := by
    intro B
    rw [Fintype.card_sigma, Fintype.card_fin]
    have hsplit :
        (∑ j : { j : Fin k // 1 ≤ j.1 }, Fintype.card (Fin (B.1.1 j.1 + 1))) +
          (B.1.1 ⟨0, hk⟩ + 1) =
        ∑ j : Fin k, (B.1.1 j + 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hk⟩ : Fin k)), add_comm]
      congr 1
      refine Finset.sum_bij (fun (j : { j : Fin k // 1 ≤ j.1 }) _ ↦ j.1)
        (fun j _ ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ by have h' := congrArg Fin.val h; dsimp only at h'; have := j.2; omega,
           Finset.mem_univ _⟩)
        (fun a _ b _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, by
            have hne := Finset.ne_of_mem_erase hj
            have hne' : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
            omega⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ ↦ Fintype.card_fin _)
    rw [hsplit, B.1.2]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_blockSectionsBell (n - 2) k, smul_eq_mul, mul_comm]

/-- Formula `(*)` (Section 6, line 691) in `ℕ`: for $1 \le k$,
the number of non-initial occurrences of $a(a+2)$ in $\mathcal{P}_{n,k}$ satisfies
$\mathrm{noninit} + 2(n-2) S(n-2, k) = (n-k-1) S(n-1, k) + \sum_{i=0}^{n-k-2} S(n-i-2, k)$. -/
theorem card_markedPartitionAscNonInit_two_add {n k : ℕ} (hk1 : 1 ≤ k) :
    Fintype.card (MarkedPartitionAscNonInit n k 2) + 2 * (n - 2) * (n - 2).stirlingSecond k =
      (n - k - 1) * (n - 1).stirlingSecond k +
        ∑ i ∈ Finset.range (n - k - 1), (n - i - 2).stirlingSecond k := by
  have hgood : Fintype.card (MarkedPartitionAscNonInit n k 2) =
      Fintype.card (GoodTailPos (n - 1) k) := by
    rw [Fintype.card_congr (markedNonInitEquivBlockSection (by omega)),
      Fintype.card_congr bsNonInitTwoEquivGoodTail]
  have hsplit : Fintype.card (GoodTailPos (n - 1) k) + Fintype.card (BadTailPos (n - 1) k) =
      Fintype.card (TailPosGe1 (n - 1) k) := by
    rw [Fintype.card_subtype, Fintype.card_subtype,
      Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hbad : Fintype.card (BadTailPos (n - 1) k) = 2 * Fintype.card (PosGe1 (n - 2) k) := by
    rw [Fintype.card_congr badTailEquivBoolProdPos, Fintype.card_prod, Fintype.card_bool]
  have htail := card_tailPosGe1_add (n := n) hk1
  have hpos := card_posGe1_add (n := n) hk1
  rw [hgood]
  have hmul : 2 * Fintype.card (PosGe1 (n - 2) k) +
      2 * ∑ i ∈ Finset.range (n - k - 1), (n - i - 2).stirlingSecond k =
      2 * (n - 2) * (n - 2).stirlingSecond k := by
    have h1 := congrArg (2 * ·) hpos
    rw [Nat.mul_add, ← Nat.mul_assoc] at h1
    exact h1
  omega

/-- Non-initial occurrences of $a(a+2)$ summed over all $1 \le k \le n - 1$ for $n \ge 4$
(Section 6, line 697). -/
theorem sum_card_markedPartitionAscNonInit_two {n : ℕ} (hn : 4 ≤ n) :
    (∑ k ∈ Finset.Icc 1 (n - 1),
        (Fintype.card (MarkedPartitionAscNonInit n k 2) : ℤ)) =
      (n : ℤ) * ((n - 1).bell : ℤ) - (n.bell : ℤ) -
        (2 * (n : ℤ) - 5) * ((n - 2).bell : ℤ) +
        ∑ i ∈ Finset.Icc 1 (n - 3), (i.bell : ℤ) := by
  have hrow : ∀ k ∈ Finset.Icc 1 (n - 1),
      (Fintype.card (MarkedPartitionAscNonInit n k 2) : ℤ) =
        ((n - 1 : ℕ) : ℤ) * ((n - 1).stirlingSecond k : ℤ) -
          (k : ℤ) * ((n - 1).stirlingSecond k : ℤ) -
          2 * ((n - 2 : ℕ) : ℤ) * ((n - 2).stirlingSecond k : ℤ) +
          ∑ i ∈ Finset.range (n - k - 1), ((n - i - 2).stirlingSecond k : ℤ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h := card_markedPartitionAscNonInit_two_add (n := n) hk.1
    have hZ : (Fintype.card (MarkedPartitionAscNonInit n k 2) : ℤ) +
        2 * ((n - 2 : ℕ) : ℤ) * ((n - 2).stirlingSecond k : ℤ) =
        ((n - k - 1 : ℕ) : ℤ) * ((n - 1).stirlingSecond k : ℤ) +
          ∑ i ∈ Finset.range (n - k - 1), ((n - i - 2).stirlingSecond k : ℤ) := by
      exact_mod_cast h
    have hsub : ((n - k - 1 : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) - (k : ℤ) := by omega
    rw [hsub] at hZ
    linarith
  rw [Finset.sum_congr rfl hrow]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hB1 :
      (∑ k ∈ Finset.Icc 1 (n - 1), ((n - 1).stirlingSecond k : ℤ)) = ((n - 1).bell : ℤ) := by
    rw [← Nat.cast_sum, Nat.bell_eq_sum_stirlingSecond (n - 1)]
    congr 1
    rw [Finset.sum_range_succ']
    have h0 : (n - 1).stirlingSecond 0 = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n - 1)
      rw [hm, Nat.stirlingSecond_succ_zero]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun a ha b hb h ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩,
        by omega⟩)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; omega)
  have hkB1 : (∑ k ∈ Finset.Icc 1 (n - 1), (k : ℤ) * ((n - 1).stirlingSecond k : ℤ)) =
      (n.bell : ℤ) - ((n - 1).bell : ℤ) := by
    have h := sum_mul_stirlingSecond_add_bell (by omega : 1 ≤ n)
    have hZ : (∑ k ∈ Finset.Icc 1 (n - 1), (k : ℤ) * ((n - 1).stirlingSecond k : ℤ)) +
        ((n - 1).bell : ℤ) = (n.bell : ℤ) := by
      exact_mod_cast h
    linarith
  have hB2 :
      (∑ k ∈ Finset.Icc 1 (n - 1), ((n - 2).stirlingSecond k : ℤ)) = ((n - 2).bell : ℤ) := by
    rw [← Nat.cast_sum, Nat.bell_eq_sum_stirlingSecond (n - 2)]
    congr 1
    rw [Finset.sum_range_succ']
    have h0 : (n - 2).stirlingSecond 0 = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n - 2)
      rw [hm, Nat.stirlingSecond_succ_zero]
    rw [h0, add_zero]
    have hsub : Finset.Icc 1 (n - 2) ⊆ Finset.Icc 1 (n - 1) :=
      Finset.Icc_subset_Icc_right (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
        (fun a ha b hb h ↦ by rw [Finset.mem_Icc] at ha hb; omega)
        (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩,
          by omega⟩)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; omega)
    · intro k hk hnot
      rw [Finset.mem_Icc] at hk hnot
      exact Nat.stirlingSecond_eq_zero_of_lt (by omega)
  have hdbl :
      (∑ k ∈ Finset.Icc 1 (n - 1),
        ∑ i ∈ Finset.range (n - k - 1), ((n - i - 2).stirlingSecond k : ℤ)) =
      ((n - 2).bell : ℤ) + ∑ i ∈ Finset.Icc 1 (n - 3), (i.bell : ℤ) := by
    have hnat :
        (∑ k ∈ Finset.Icc 1 (n - 1),
          ∑ i ∈ Finset.range (n - k - 1), (n - i - 2).stirlingSecond k) =
        ∑ m ∈ Finset.Icc 1 (n - 2), m.bell := by
      have hswap :
          (∑ k ∈ Finset.Icc 1 (n - 1),
            ∑ i ∈ Finset.range (n - k - 1), (n - i - 2).stirlingSecond k) =
          ∑ i ∈ Finset.range (n - 2),
            ∑ k ∈ Finset.Icc 1 (n - i - 2), (n - i - 2).stirlingSecond k := by
        have h1 : ∀ k ∈ Finset.Icc 1 (n - 1),
            ∑ i ∈ Finset.range (n - k - 1), (n - i - 2).stirlingSecond k =
            ∑ i ∈ Finset.range (n - 2),
              if k ≤ n - i - 2 then (n - i - 2).stirlingSecond k else 0 := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i
          simp only [Finset.mem_range, Finset.mem_filter]
          omega
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hswap]
      refine Finset.sum_bij (fun i _ ↦ n - i - 2)
        (fun i hi ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hi; omega))
        (fun a ha b hb h ↦ by rw [Finset.mem_range] at ha hb; omega)
        (fun m hm ↦ ⟨n - 2 - m,
          Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
          by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun i hi ↦ by
          rw [Finset.mem_range] at hi
          rw [Nat.bell_eq_sum_stirlingSecond (n - i - 2), Finset.sum_range_succ']
          have h0 : (n - i - 2).stirlingSecond 0 = 0 := by
            obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n - i - 2)
            rw [hr, Nat.stirlingSecond_succ_zero]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun k _ ↦ k - 1)
            (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
            (fun a ha b hb h ↦ by rw [Finset.mem_Icc] at ha hb; omega)
            (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega,
              by rw [Finset.mem_range] at hr; omega⟩, by omega⟩)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; omega))
    have hsplit : ∑ m ∈ Finset.Icc 1 (n - 2), m.bell =
        (n - 2).bell + ∑ m ∈ Finset.Icc 1 (n - 3), m.bell := by
      have hsub : n - 2 = (n - 3) + 1 := by omega
      rw [hsub, Finset.sum_Icc_succ_top (by omega : 1 ≤ n - 3 + 1), add_comm]
    rw [hsplit] at hnat
    exact_mod_cast hnat
  rw [hB1, hkB1, hB2, hdbl]
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  rw [hn1, hn2]
  ring

private theorem stirlingSecond_pos_one {m : ℕ} (hm : 1 ≤ m) : m.stirlingSecond 1 = 1 := by
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact Nat.stirlingSecond_self 1
    | succ s =>
      rw [Nat.stirlingSecond_succ_succ, ih (Nat.succ_pos s), Nat.stirlingSecond_succ_zero]

/-- Initial occurrences of $a(a+2)$ summed over all $1 \le k \le n - 1$ for $n \ge 4$
(Section 6, line 702): $\sum_{k=2}^{n-1} (k - 2) S(n - 1, k) = B_n - 3 B_{n-1} + 1$. -/
theorem sum_card_markedPartitionAscInit_two {n : ℕ} (hn : 4 ≤ n) :
    (∑ k ∈ Finset.Icc 1 (n - 1),
        (Fintype.card (MarkedPartitionAscInit n k 2) : ℤ)) =
      (n.bell : ℤ) - 3 * ((n - 1).bell : ℤ) + 1 := by
  have hterm : ∀ k ∈ Finset.Icc 1 (n - 1),
      (Fintype.card (MarkedPartitionAscInit n k 2) : ℤ) =
        (((k - 2) * (n - 1).stirlingSecond k : ℕ) : ℤ) := by
    intro k _
    rw [card_markedPartitionAscInit (by omega)]
  rw [Finset.sum_congr rfl hterm]
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [← Finset.add_sum_erase _ _ h1_mem]
  have hfirst : (((1 - 2) * (n - 1).stirlingSecond 1 : ℕ) : ℤ) = 0 := by simp
  rw [hfirst, zero_add]
  have herase : (Finset.Icc 1 (n - 1)).erase 1 = Finset.Icc 2 (n - 1) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [herase]
  have hsub : ∀ k ∈ Finset.Icc 2 (n - 1),
      (((k - 2) * (n - 1).stirlingSecond k : ℕ) : ℤ) =
        (k : ℤ) * ((n - 1).stirlingSecond k : ℤ) - 2 * ((n - 1).stirlingSecond k : ℤ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    push_cast [Nat.cast_sub hk.1]
    ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hS1 : (n - 1).stirlingSecond 1 = 1 := stirlingSecond_pos_one (by omega)
  have hsum1 : (∑ k ∈ Finset.Icc 2 (n - 1), ((n - 1).stirlingSecond k : ℤ)) =
      ((n - 1).bell : ℤ) - 1 := by
    have hfull : (∑ k ∈ Finset.Icc 1 (n - 1), ((n - 1).stirlingSecond k : ℤ)) =
        ((n - 1).bell : ℤ) := by
      rw [← Nat.cast_sum, Nat.bell_eq_sum_stirlingSecond (n - 1)]
      congr 1
      rw [Finset.sum_range_succ']
      have h0 : (n - 1).stirlingSecond 0 = 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n - 1)
        rw [hm, Nat.stirlingSecond_succ_zero]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
        (fun a ha b hb h ↦ by rw [Finset.mem_Icc] at ha hb; omega)
        (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩,
          by omega⟩)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; omega)
    rw [← Finset.add_sum_erase _ _ h1_mem, herase, hS1, Nat.cast_one] at hfull
    linarith
  have hsumk : (∑ k ∈ Finset.Icc 2 (n - 1), (k : ℤ) * ((n - 1).stirlingSecond k : ℤ)) =
      (n.bell : ℤ) - ((n - 1).bell : ℤ) - 1 := by
    have hfull : (∑ k ∈ Finset.Icc 1 (n - 1), (k : ℤ) * ((n - 1).stirlingSecond k : ℤ)) =
        (n.bell : ℤ) - ((n - 1).bell : ℤ) := by
      have h := sum_mul_stirlingSecond_add_bell (by omega : 1 ≤ n)
      have hZ : (∑ k ∈ Finset.Icc 1 (n - 1), (k : ℤ) * ((n - 1).stirlingSecond k : ℤ)) +
          ((n - 1).bell : ℤ) = (n.bell : ℤ) := by
        exact_mod_cast h
      linarith
    rw [← Finset.add_sum_erase _ _ h1_mem, herase, hS1, Nat.cast_one, mul_one] at hfull
    linarith
  rw [hsumk, hsum1]
  ring

private theorem sum_partitionAscDiffCount_eq_sum_total (n s : ℕ) :
    (∑ P : Finpartition (Finset.univ : Finset (Fin n)), partitionAscDiffCount s P) =
      ∑ k ∈ Finset.range (n + 1), totalPartitionAscDiff n k s := by
  have hcard : ∀ P : Finpartition (Finset.univ : Finset (Fin n)),
      P.parts.card ∈ Finset.range (n + 1) := by
    intro P
    rw [Finset.mem_range, ← Finpartition.numBlocks_equivRestrictedGrowthSeq]
    exact Nat.lt_succ_of_le (Finpartition.equivRestrictedGrowthSeq n P).numBlocks_le
  rw [← Finset.sum_fiberwise_of_maps_to (fun P _ ↦ hcard P)]
  refine Finset.sum_congr rfl fun k _ ↦ (totalPartitionAscDiff_def n k s).symm

/-- Combinatorial proof of formula `\eqref{s=2Qxy}` (Section 6, lines 682–708): for all $n \ge 2$,
the total number of occurrences of $a(a+2)$ across all set partitions of $[n]$ equals
$(n - 3) B_{n-1} - (2n - 5) B_{n-2} + \sum_{i=0}^{n-3} B_i$. -/
theorem sum_partitionAscDiffCount_two_eq_comb {n : ℕ} (hn : 2 ≤ n) :
    ((∑ P : Finpartition (Finset.univ : Finset (Fin n)), partitionAscDiffCount 2 P : ℕ) : ℤ) =
      ((n : ℤ) - 3) * ((n - 1).bell : ℤ) - (2 * (n : ℤ) - 5) * ((n - 2).bell : ℤ) +
        ∑ i ∈ Finset.range (n - 2), (i.bell : ℤ) := by
  rw [sum_partitionAscDiffCount_eq_sum_total]
  by_cases hn4 : 4 ≤ n
  · have hsplit :
        (∑ k ∈ Finset.range (n + 1), totalPartitionAscDiff n k 2) =
        ∑ k ∈ Finset.Icc 1 (n - 1), totalPartitionAscDiff n k 2 := by
      have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.range (n + 1) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      intro k hk hnot
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc] at hnot
      by_cases hk0 : k = 0
      · subst hk0; exact totalPartitionAscDiff_eq_zero_of_le (by omega)
      · have hkn : k = n := by omega
        subst hkn
        rw [totalPartitionAscDiff_eq_card_marked, card_markedPartitionAsc_eq_add,
          card_markedPartitionAscInit (by omega), card_markedPartitionAscNonInit (by omega)]
        rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), mul_zero, zero_add]
        simp
    rw [hsplit]
    have hsplit_k : ∀ k ∈ Finset.Icc 1 (n - 1),
        (totalPartitionAscDiff n k 2 : ℤ) =
          (Fintype.card (MarkedPartitionAscInit n k 2) : ℤ) +
            (Fintype.card (MarkedPartitionAscNonInit n k 2) : ℤ) := by
      intro k _
      rw [totalPartitionAscDiff_eq_card_marked, card_markedPartitionAsc_eq_add, Nat.cast_add]
    rw [Nat.cast_sum, Finset.sum_congr rfl hsplit_k, Finset.sum_add_distrib,
      sum_card_markedPartitionAscInit_two hn4, sum_card_markedPartitionAscNonInit_two hn4]
    have hrange :
        (∑ i ∈ Finset.range (n - 2), (i.bell : ℤ)) =
          1 + ∑ i ∈ Finset.Icc 1 (n - 3), (i.bell : ℤ) := by
      have hsub : n - 2 = (n - 3) + 1 := by omega
      rw [hsub, Finset.sum_range_succ', Nat.bell_zero, Nat.cast_one, add_comm]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
        (fun a _ b _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
          by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hrange]
    ring
  · have hcases : n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl
    · have hlhs : ∑ k ∈ Finset.range 3, totalPartitionAscDiff 2 k 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ totalPartitionAscDiff_eq_zero_of_le
          (by rw [Finset.mem_range] at hk; omega)
      rw [hlhs]
      simp [Nat.bell_zero, Nat.bell_one]
    · have hlhs : ∑ k ∈ Finset.range 4, totalPartitionAscDiff 3 k 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        by_cases hk2 : k ≤ 2
        · exact totalPartitionAscDiff_eq_zero_of_le hk2
        · have hk3 : k = 3 := by omega
          subst hk3
          rw [totalPartitionAscDiff_eq_card_marked, card_markedPartitionAsc_eq_add,
            card_markedPartitionAscInit (by omega), card_markedPartitionAscNonInit (by omega)]
          simp [Nat.stirlingSecond_eq_zero_of_lt]
      rw [hlhs]
      simp [Nat.bell_zero, Nat.bell_one]

end Papers.arxiv_2504_03013
