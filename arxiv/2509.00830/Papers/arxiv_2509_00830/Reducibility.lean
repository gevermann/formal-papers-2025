module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunghyun Lee, "Multispecies totally
   asymmetric simple exclusion process with long-range swap", arXiv:2509.00830 (v1),
   https://arxiv.org/abs/2509.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00830.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# General-n Ordered Matrix Products and Swap Ket Actions

This module formalizes the ordered noncommutative interval products, ket-basis rotation actions,
and within-cluster swap matrices from Section 3.1.2 ("Extension to General $n$") of Eunghyun
Lee, *Multispecies totally asymmetric simple exclusion process with long-range swap*
(`arXiv:2509.00830v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00830.descProd`, `Papers.arxiv_2509_00830.ascProd`: ordered descending
  and ascending noncommutative products over integer index intervals.
* `Papers.arxiv_2509_00830.rotLeft`, `Papers.arxiv_2509_00830.rotRight`: cyclic index-window
  rotations on species words, together with `descProd_matBNat_mulVec_ket`,
  `ascProd_matB'Nat_mulVec_ket`, `descProd_matB'Nat_mulVec_ket`, and `ascProd_matBNat_mulVec_ket`.
* `Papers.arxiv_2509_00830.matMForward`, `Papers.arxiv_2509_00830.matMSwap`,
  `Papers.arxiv_2509_00830.matMZero`: the $n$-particle jump matrices $\mathbf{M}_i$ and
  within-cluster swap matrices $\mathbf{M}_{ij}$ and $\mathbf{M}_0$.
* `Papers.arxiv_2509_00830.matB_mul_matMSwap_mul_matB'`: the recurrence identity
  `\eqref{1216am815}` ($\mathbf{B}_j \mathbf{M}_{ij} \mathbf{B}'_j = \mathbf{M}_{i(j+1)}$).

## Source correspondence

* Section 3.1.2 (`\eqref{1001pm814}`, `\eqref{1216am815}`, and the general-$n$ definitions of
  $\mathbf{M}_i$, $\mathbf{M}_{ij}$, and $\mathbf{M}_0$,
  `Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:1351-1375`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_00830

open Matrix BigOperators Finset TauCeti.BraidGroup

/-! ### Ordered noncommutative products `descProd` and `ascProd` -/

/-- Descending ordered product $f(\mathrm{hi}) \cdots f(\mathrm{lo})$ in a monoid, defaulting to
$1$ when $\mathrm{hi} < \mathrm{lo}$. -/
def descProd {M : Type*} [Mul M] [One M] (f : ℕ → M) (lo hi : ℕ) : M :=
  match hi with
  | 0 => if lo = 0 then f 0 else 1
  | k + 1 =>
    if k + 1 < lo then 1
    else if k + 1 = lo then f lo
    else f (k + 1) * descProd f lo k

/-- Ascending ordered product $f(\mathrm{lo}) \cdots f(\mathrm{hi})$ in a monoid, defaulting to
$1$ when $\mathrm{hi} < \mathrm{lo}$. -/
def ascProd {M : Type*} [Mul M] [One M] (f : ℕ → M) (lo hi : ℕ) : M :=
  match hi with
  | 0 => if lo = 0 then f 0 else 1
  | k + 1 =>
    if k + 1 < lo then 1
    else if k + 1 = lo then f lo
    else ascProd f lo k * f (k + 1)

theorem descProd_eq_one_of_lt {M : Type*} [Mul M] [One M] (f : ℕ → M) {lo hi : ℕ}
    (h : hi < lo) : descProd f lo hi = 1 := by
  cases hi with
  | zero => simp [descProd, show lo ≠ 0 by omega]
  | succ k => simp [descProd, h]

theorem ascProd_eq_one_of_lt {M : Type*} [Mul M] [One M] (f : ℕ → M) {lo hi : ℕ}
    (h : hi < lo) : ascProd f lo hi = 1 := by
  cases hi with
  | zero => simp [ascProd, show lo ≠ 0 by omega]
  | succ k => simp [ascProd, h]

@[simp]
theorem descProd_self {M : Type*} [Mul M] [One M] (f : ℕ → M) (lo : ℕ) :
    descProd f lo lo = f lo := by
  cases lo with
  | zero => simp [descProd]
  | succ k => simp [descProd]

@[simp]
theorem ascProd_self {M : Type*} [Mul M] [One M] (f : ℕ → M) (lo : ℕ) :
    ascProd f lo lo = f lo := by
  cases lo with
  | zero => simp [ascProd]
  | succ k => simp [ascProd]

theorem descProd_succ_right {M : Type*} [MulOneClass M] (f : ℕ → M) {lo hi : ℕ}
    (h : lo ≤ hi + 1) : descProd f lo (hi + 1) = f (hi + 1) * descProd f lo hi := by
  rcases eq_or_lt_of_le h with hle | hlt
  · subst hle
    rw [descProd_self, descProd_eq_one_of_lt f (Nat.lt_succ_self hi), mul_one]
  · simp [descProd, show ¬ hi + 1 < lo by omega, show hi + 1 ≠ lo by omega]

theorem ascProd_succ_right {M : Type*} [MulOneClass M] (f : ℕ → M) {lo hi : ℕ}
    (h : lo ≤ hi + 1) : ascProd f lo (hi + 1) = ascProd f lo hi * f (hi + 1) := by
  rcases eq_or_lt_of_le h with hle | hlt
  · subst hle
    rw [ascProd_self, ascProd_eq_one_of_lt f (Nat.lt_succ_self hi), one_mul]
  · simp [ascProd, show ¬ hi + 1 < lo by omega, show hi + 1 ≠ lo by omega]

theorem descProd_succ_left {M : Type*} [Monoid M] (f : ℕ → M) {lo hi : ℕ} (h : lo ≤ hi) :
    descProd f lo hi = descProd f (lo + 1) hi * f lo := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    rw [Nat.add_zero, descProd_self, descProd_eq_one_of_lt f (Nat.lt_succ_self lo), one_mul]
  | succ d ih =>
    rw [← Nat.add_assoc, descProd_succ_right f (by omega), descProd_succ_right f (by omega),
      ih (by omega), mul_assoc]

theorem ascProd_succ_left {M : Type*} [Monoid M] (f : ℕ → M) {lo hi : ℕ} (h : lo ≤ hi) :
    ascProd f lo hi = f lo * ascProd f (lo + 1) hi := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    rw [Nat.add_zero, ascProd_self, ascProd_eq_one_of_lt f (Nat.lt_succ_self lo), mul_one]
  | succ d ih =>
    rw [← Nat.add_assoc, ascProd_succ_right f (by omega), ascProd_succ_right f (by omega),
      ih (by omega), mul_assoc]

/-! ### Ket actions of `matBNat`, `matB'Nat`, `descProd`, and `ascProd` -/

/-- Cyclically shift positions `a .. b` left by one step (`a ↦ a + 1 ↦ ... ↦ b ↦ a`). -/
def rotLeft {n N : ℕ} (ν : Word n N) (a b : ℕ) : Word n N :=
  fun k ↦
    if h1 : a ≤ k.1 ∧ k.1 < b ∧ k.1 + 1 < n then ν ⟨k.1 + 1, h1.2.2⟩
    else if h2 : k.1 = b ∧ a < n then ν ⟨a, h2.2⟩
    else ν k

/-- Cyclically shift positions `a .. b` right by one step (`b ↦ a ↦ a + 1 ↦ ... ↦ b`). -/
def rotRight {n N : ℕ} (ν : Word n N) (a b : ℕ) : Word n N :=
  fun k ↦
    if h1 : k.1 = a ∧ b < n then ν ⟨b, h1.2⟩
    else if h2 : a < k.1 ∧ k.1 ≤ b then ν ⟨k.1 - 1, by omega⟩
    else ν k

theorem rotLeft_def {n N : ℕ} (ν : Word n N) (a b : ℕ) (k : Fin n) :
    rotLeft ν a b k =
      if h1 : a ≤ k.1 ∧ k.1 < b ∧ k.1 + 1 < n then ν ⟨k.1 + 1, h1.2.2⟩
      else if h2 : k.1 = b ∧ a < n then ν ⟨a, h2.2⟩
      else ν k := by
  rfl

theorem rotRight_def {n N : ℕ} (ν : Word n N) (a b : ℕ) (k : Fin n) :
    rotRight ν a b k =
      if h1 : k.1 = a ∧ b < n then ν ⟨b, h1.2⟩
      else if h2 : a < k.1 ∧ k.1 ≤ b then ν ⟨k.1 - 1, by omega⟩
      else ν k := by
  rfl

private theorem rotLeft_self {n N : ℕ} (ν : Word n N) (a : ℕ) : rotLeft ν a a = ν := by
  funext k
  rw [rotLeft_def]
  split_ifs with h1 h2
  · omega
  · congr 1; ext; exact h2.1.symm
  · rfl

private theorem rotRight_self {n N : ℕ} (ν : Word n N) (a : ℕ) : rotRight ν a a = ν := by
  funext k
  rw [rotRight_def]
  split_ifs with h1 h2
  · congr 1; ext; exact h1.1.symm
  · omega
  · rfl

private theorem rotLeft_at_of_lt {n N : ℕ} (ν : Word n N) {a b : ℕ} (hab : a ≤ b) (k : Fin n)
    (hk : k.1 < a) : rotLeft ν a b k = ν k := by
  rw [rotLeft_def]
  split_ifs with h1 h2 <;> [omega; omega; rfl]

private theorem rotLeft_at_of_ge_lt {n N : ℕ} (ν : Word n N) {a b : ℕ} (k : Fin n)
    (h1 : a ≤ k.1) (h2 : k.1 < b) (hn : k.1 + 1 < n) :
    rotLeft ν a b k = ν ⟨k.1 + 1, hn⟩ := by
  rw [rotLeft_def]
  split_ifs with ha hb
  · rfl
  · omega
  · exact absurd ⟨h1, h2, hn⟩ ha

private theorem rotLeft_at_end {n N : ℕ} (ν : Word n N) {a b : ℕ} (hb : b < n) (ha : a < n) :
    rotLeft ν a b ⟨b, hb⟩ = ν ⟨a, ha⟩ := by
  rw [rotLeft_def]
  split_ifs with h1 h2
  · dsimp at h1; omega
  · rfl
  · exact absurd ⟨rfl, ha⟩ h2

private theorem rotLeft_at_gt {n N : ℕ} (ν : Word n N) {a b : ℕ} (k : Fin n) (hk : b < k.1) :
    rotLeft ν a b k = ν k := by
  rw [rotLeft_def]
  split_ifs with h1 h2 <;> [omega; omega; rfl]

private theorem rotRight_at_start {n N : ℕ} (ν : Word n N) {a b : ℕ} (ha : a < n) (hb : b < n) :
    rotRight ν a b ⟨a, ha⟩ = ν ⟨b, hb⟩ := by
  rw [rotRight_def]
  split_ifs with h1 h2
  · rfl
  · dsimp at h2; omega
  · exact absurd ⟨rfl, hb⟩ h1

private theorem rotRight_at_of_gt_le {n N : ℕ} (ν : Word n N) {a b : ℕ} (k : Fin n)
    (h1 : a < k.1) (h2 : k.1 ≤ b) :
    rotRight ν a b k = ν ⟨k.1 - 1, by omega⟩ := by
  rw [rotRight_def]
  split_ifs with ha hb
  · omega
  · rfl
  · exact absurd ⟨h1, h2⟩ hb

private theorem rotRight_at_lt {n N : ℕ} (ν : Word n N) {a b : ℕ} (k : Fin n) (hk : k.1 < a) :
    rotRight ν a b k = ν k := by
  rw [rotRight_def]
  split_ifs with h1 h2 <;> [omega; omega; rfl]

private theorem rotRight_at_gt {n N : ℕ} (ν : Word n N) {a b : ℕ} (hab : a ≤ b) (k : Fin n)
    (hk : b < k.1) : rotRight ν a b k = ν k := by
  rw [rotRight_def]
  split_ifs with h1 h2 <;> [omega; omega; rfl]

private theorem rotLeft_comp_transposition {n N : ℕ} (ν : Word n N) {a b : ℕ} (hab : a ≤ b)
    (hb : b + 1 < n) :
    rotLeft ν a b ∘ transposition ⟨b, by omega⟩ = rotLeft ν a (b + 1) := by
  funext k
  simp only [Function.comp_apply]
  let i : Fin (n - 1) := ⟨b, by omega⟩
  have hs : strand i = ⟨b, by omega⟩ := Fin.ext (by rw [val_strand])
  have hss : strandSucc i = ⟨b + 1, hb⟩ := Fin.ext (by rw [val_strandSucc])
  by_cases hkb : k.1 = b
  · have hkeq : k = strand i := Fin.ext (by rw [hs]; exact hkb)
    conv_lhs => rw [hkeq]
    rw [transposition_apply_strand, hss, rotLeft_at_gt ν _ (by dsimp; omega),
      rotLeft_at_of_ge_lt ν k (by omega) (by omega) (by omega)]
    congr 1; ext; dsimp; omega
  · by_cases hkb1 : k.1 = b + 1
    · have hkeq : k = strandSucc i := Fin.ext (by rw [hss]; exact hkb1)
      conv_lhs => rw [hkeq]
      rw [transposition_apply_strandSucc, hs, rotLeft_at_end ν (by omega) (by omega)]
      have hkeq' : k = ⟨b + 1, hb⟩ := Fin.ext hkb1
      conv_rhs => rw [hkeq']
      rw [rotLeft_at_end ν hb (by omega)]
    · have hne1 : k ≠ strand i := fun h ↦ hkb (by rw [h, hs])
      have hne2 : k ≠ strandSucc i := fun h ↦ hkb1 (by rw [h, hss])
      rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      by_cases hklt : k.1 < b
      · rw [rotLeft_def, rotLeft_def]
        split_ifs with h1 h2 h3 h4 <;> first | rfl | omega
      · rw [rotLeft_at_gt ν k (by omega), rotLeft_at_gt ν k (by omega)]

private theorem rotRight_comp_transposition {n N : ℕ} (ν : Word n N) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hb : b < n) :
    rotRight ν a b ∘ transposition ⟨a - 1, by omega⟩ = rotRight ν (a - 1) b := by
  funext k
  simp only [Function.comp_apply]
  let i : Fin (n - 1) := ⟨a - 1, by omega⟩
  have hs : strand i = ⟨a - 1, by omega⟩ := Fin.ext (by rw [val_strand])
  have hss : strandSucc i = ⟨a, by omega⟩ :=
    Fin.ext (by rw [val_strandSucc]; dsimp [i]; omega)
  by_cases hka1 : k.1 = a - 1
  · have hkeq : k = strand i := Fin.ext (by rw [hs]; exact hka1)
    conv_lhs => rw [hkeq]
    rw [transposition_apply_strand, hss, rotRight_at_start ν (by omega) hb]
    have hkeq' : k = ⟨a - 1, by omega⟩ := Fin.ext hka1
    conv_rhs => rw [hkeq']
    rw [rotRight_at_start ν (by omega) hb]
  · by_cases hka : k.1 = a
    · have hkeq : k = strandSucc i := Fin.ext (by rw [hss]; exact hka)
      conv_lhs => rw [hkeq]
      rw [transposition_apply_strandSucc, hs, rotRight_at_lt ν _ (by dsimp; omega),
        rotRight_at_of_gt_le ν k (by omega) (by omega)]
      congr 1; ext; dsimp; omega
    · have hne1 : k ≠ strand i := fun h ↦ hka1 (by rw [h, hs])
      have hne2 : k ≠ strandSucc i := fun h ↦ hka (by rw [h, hss])
      rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      by_cases hkgt : a < k.1
      · rw [rotRight_def, rotRight_def]
        split_ifs with h1 h2 h3 h4 <;> first | rfl | omega
      · rw [rotRight_at_lt ν k (by omega), rotRight_at_lt ν k (by omega)]

theorem matBNat_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) (ν : Word n N) :
    matBNat n N R j *ᵥ ket R ν =
      if ν ⟨j - 1, by omega⟩ ≤ ν ⟨j, by omega⟩ then
        ket R (ν ∘ transposition ⟨j - 1, by omega⟩)
      else 0 := by
  rw [matBNat_eq_matBOp R hj1 hj2, matBOp_mulVec_ket]
  have hs : strand (⟨j - 1, by omega⟩ : Fin (n - 1)) = ⟨j - 1, by omega⟩ :=
    Fin.ext (by rw [val_strand])
  have hss : strandSucc (⟨j - 1, by omega⟩ : Fin (n - 1)) = ⟨j, by omega⟩ :=
    Fin.ext (by rw [val_strandSucc]; dsimp; omega)
  split_ifs with h1 h2 h2
  · rfl
  · rw [hs, hss] at h1; exact absurd h1 h2
  · rw [hs, hss] at h1; exact absurd h2 h1
  · rfl

theorem matB'Nat_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) (ν : Word n N) :
    matB'Nat n N R j *ᵥ ket R ν =
      if ν ⟨j, by omega⟩ < ν ⟨j - 1, by omega⟩ then
        ket R (ν ∘ transposition ⟨j - 1, by omega⟩)
      else 0 := by
  rw [matB'Nat_eq_matB'Op R hj1 hj2, matB'Op_mulVec_ket]
  have hs : strand (⟨j - 1, by omega⟩ : Fin (n - 1)) = ⟨j - 1, by omega⟩ :=
    Fin.ext (by rw [val_strand])
  have hss : strandSucc (⟨j - 1, by omega⟩ : Fin (n - 1)) = ⟨j, by omega⟩ :=
    Fin.ext (by rw [val_strandSucc]; dsimp; omega)
  split_ifs with h1 h2 h2
  · rfl
  · rw [hs, hss] at h1; exact absurd h1 h2
  · rw [hs, hss] at h1; exact absurd h2 h1
  · rfl

theorem descProd_matBNat_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] {lo hi : ℕ}
    (h1 : 1 ≤ lo) (hle : lo ≤ hi) (h2 : hi ≤ n - 1) (ν : Word n N) :
    descProd (matBNat n N R) lo hi *ᵥ ket R ν =
      if ∀ p : Fin n, lo ≤ p.1 → p.1 ≤ hi → ν ⟨lo - 1, by omega⟩ ≤ ν p then
        ket R (rotLeft ν (lo - 1) hi)
      else 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing hi with
  | zero =>
    have hhieq : hi = lo := by omega
    clear hd; subst hi
    rw [descProd_self, matBNat_mulVec_ket R h1 h2]
    have hiff : (ν ⟨lo - 1, by omega⟩ ≤ ν ⟨lo, by omega⟩) ↔
        ∀ p : Fin n, lo ≤ p.1 → p.1 ≤ lo → ν ⟨lo - 1, by omega⟩ ≤ ν p :=
      ⟨fun h p hp1 hp2 ↦ by
         have hpeq : p = ⟨lo, by omega⟩ := Fin.ext (by dsimp; omega)
         rwa [hpeq],
       fun h ↦ h ⟨lo, by omega⟩ le_rfl le_rfl⟩
    have hrot :
        ν ∘ transposition (⟨lo - 1, by omega⟩ : Fin (n - 1)) = rotLeft ν (lo - 1) lo := by
      have hcomp :=
        rotLeft_comp_transposition ν (a := lo - 1) (b := lo - 1) le_rfl (by omega)
      simpa [rotLeft_self, show lo - 1 + 1 = lo by omega] using hcomp
    split_ifs with ha hb hb
    · rw [hrot]
    · exact absurd (hiff.mp ha) hb
    · exact absurd (hiff.mpr hb) ha
    · rfl
  | succ d ih =>
    have hhi : hi = (lo + d) + 1 := by omega
    conv_lhs =>
      rw [hhi, descProd_succ_right (matBNat n N R) (by omega), ← Matrix.mulVec_mulVec]
    rw [ih (by omega) (by omega) rfl]
    have hidx : (⟨lo + d + 1 - 1, by omega⟩ : Fin n) = ⟨lo + d, by omega⟩ :=
      Fin.ext rfl
    have hat1 :
        rotLeft ν (lo - 1) (lo + d) ⟨lo + d + 1 - 1, by omega⟩ = ν ⟨lo - 1, by omega⟩ := by
      rw [hidx]
      exact rotLeft_at_end ν (by omega) (by omega)
    have hat2 :
        rotLeft ν (lo - 1) (lo + d) ⟨lo + d + 1, by omega⟩ = ν ⟨lo + d + 1, by omega⟩ :=
      rotLeft_at_gt ν _ (by dsimp; omega)
    split_ifs with hprev hfull hfull
    · rw [matBNat_mulVec_ket R (by omega) (by omega)]
      split_ifs with hlast
      · have hcomp :=
          rotLeft_comp_transposition ν (a := lo - 1) (b := lo + d) (by omega) (by omega)
        conv_rhs => rw [hhi]
        exact congrArg (ket R) hcomp
      · rw [hat1, hat2] at hlast
        exact absurd (hfull ⟨lo + d + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)) hlast
    · rw [matBNat_mulVec_ket R (by omega) (by omega)]
      split_ifs with hlast
      · rw [hat1, hat2] at hlast
        exact absurd (fun (p : Fin n) hp1 hp2 ↦ by
          rcases eq_or_lt_of_le (show p.1 ≤ lo + d + 1 by omega) with hpeq | hlt
          · have hpf : p = ⟨lo + d + 1, by omega⟩ := Fin.ext hpeq
            rw [hpf]
            exact hlast
          · exact hprev p hp1 (by omega)) hfull
      · rfl
    · rw [Matrix.mulVec_zero]
      exact absurd (fun (p : Fin n) hp1 hp2 ↦ hfull p hp1 (by omega)) hprev
    · rw [Matrix.mulVec_zero]

theorem ascProd_matB'Nat_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] {lo hi : ℕ}
    (h1 : 1 ≤ lo) (hle : lo ≤ hi) (h2 : hi ≤ n - 1) (ν : Word n N) :
    ascProd (matB'Nat n N R) lo hi *ᵥ ket R ν =
      if ∀ p : Fin n, lo - 1 ≤ p.1 → p.1 < hi → ν ⟨hi, by omega⟩ < ν p then
        ket R (rotRight ν (lo - 1) hi)
      else 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing lo with
  | zero =>
    have hloeq : hi = lo := by omega
    clear hd; subst hi
    rw [ascProd_self, matB'Nat_mulVec_ket R h1 h2]
    have hiff : (ν ⟨lo, by omega⟩ < ν ⟨lo - 1, by omega⟩) ↔
        ∀ p : Fin n, lo - 1 ≤ p.1 → p.1 < lo → ν ⟨lo, by omega⟩ < ν p :=
      ⟨fun h p hp1 hp2 ↦ by
         have hpeq : p = ⟨lo - 1, by omega⟩ := Fin.ext (by dsimp; omega)
         rwa [hpeq],
       fun h ↦ h ⟨lo - 1, by omega⟩ le_rfl (by dsimp; omega)⟩
    have hrot :
        ν ∘ transposition (⟨lo - 1, by omega⟩ : Fin (n - 1)) = rotRight ν (lo - 1) lo := by
      rw [← rotRight_comp_transposition ν h1 le_rfl (by omega), rotRight_self]
    split_ifs with ha hb hb
    · rw [hrot]
    · exact absurd (hiff.mp ha) hb
    · exact absurd (hiff.mpr hb) ha
    · rfl
  | succ d ih =>
    rw [ascProd_succ_left (matB'Nat n N R) (by omega), ← Matrix.mulVec_mulVec,
      ih (by omega) (by omega) (by omega)]
    have heq : lo + 1 - 1 = lo := by omega
    have hat1 : rotRight ν (lo + 1 - 1) hi ⟨lo, by omega⟩ = ν ⟨hi, by omega⟩ := by
      simpa [heq] using rotRight_at_start ν (a := lo) (b := hi) (by omega) (by omega)
    have hat2 : rotRight ν (lo + 1 - 1) hi ⟨lo - 1, by omega⟩ = ν ⟨lo - 1, by omega⟩ := by
      simpa [heq] using
        rotRight_at_lt ν (a := lo) (b := hi) ⟨lo - 1, by omega⟩ (by dsimp; omega)
    split_ifs with hprev hfull hfull
    · rw [matB'Nat_mulVec_ket R h1 (by omega)]
      split_ifs with hfirst
      · have hcomp := rotRight_comp_transposition ν (a := lo) (b := hi) h1 (by omega) (by omega)
        simpa [heq] using congrArg (ket R) hcomp
      · rw [hat1, hat2] at hfirst
        exact absurd (hfull ⟨lo - 1, by omega⟩ le_rfl (by dsimp; omega)) hfirst
    · rw [matB'Nat_mulVec_ket R h1 (by omega)]
      split_ifs with hfirst
      · rw [hat1, hat2] at hfirst
        exact absurd (fun (p : Fin n) hp1 hp2 ↦ by
          rcases eq_or_lt_of_le hp1 with hpeq | hgt
          · have hpf : p = ⟨lo - 1, by omega⟩ := Fin.ext hpeq.symm
            rw [hpf]
            exact hfirst
          · exact hprev p (by omega) hp2) hfull
      · rfl
    · rw [Matrix.mulVec_zero]
      exact absurd (fun (p : Fin n) hp1 hp2 ↦ hfull p (by omega) hp2) hprev
    · rw [Matrix.mulVec_zero]

theorem descProd_matB'Nat_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] {lo hi : ℕ}
    (h1 : 1 ≤ lo) (hle : lo ≤ hi) (h2 : hi ≤ n - 1) (ν : Word n N) :
    descProd (matB'Nat n N R) lo hi *ᵥ ket R ν =
      if ∀ p : Fin n, lo ≤ p.1 → p.1 ≤ hi → ν p < ν ⟨lo - 1, by omega⟩ then
        ket R (rotLeft ν (lo - 1) hi)
      else 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing hi with
  | zero =>
    have hhieq : hi = lo := by omega
    clear hd; subst hi
    rw [descProd_self, matB'Nat_mulVec_ket R h1 h2]
    have hiff : (ν ⟨lo, by omega⟩ < ν ⟨lo - 1, by omega⟩) ↔
        ∀ p : Fin n, lo ≤ p.1 → p.1 ≤ lo → ν p < ν ⟨lo - 1, by omega⟩ :=
      ⟨fun h p hp1 hp2 ↦ by
         have hpeq : p = ⟨lo, by omega⟩ := Fin.ext (by dsimp; omega)
         rwa [hpeq],
       fun h ↦ h ⟨lo, by omega⟩ le_rfl le_rfl⟩
    have hrot :
        ν ∘ transposition (⟨lo - 1, by omega⟩ : Fin (n - 1)) = rotLeft ν (lo - 1) lo := by
      have hcomp :=
        rotLeft_comp_transposition ν (a := lo - 1) (b := lo - 1) le_rfl (by omega)
      simpa [rotLeft_self, show lo - 1 + 1 = lo by omega] using hcomp
    split_ifs with ha hb hb
    · rw [hrot]
    · exact absurd (hiff.mp ha) hb
    · exact absurd (hiff.mpr hb) ha
    · rfl
  | succ d ih =>
    have hhi : hi = (lo + d) + 1 := by omega
    conv_lhs =>
      rw [hhi, descProd_succ_right (matB'Nat n N R) (by omega), ← Matrix.mulVec_mulVec]
    rw [ih (by omega) (by omega) rfl]
    have hidx : (⟨lo + d + 1 - 1, by omega⟩ : Fin n) = ⟨lo + d, by omega⟩ :=
      Fin.ext rfl
    have hat1 :
        rotLeft ν (lo - 1) (lo + d) ⟨lo + d + 1 - 1, by omega⟩ = ν ⟨lo - 1, by omega⟩ := by
      rw [hidx]
      exact rotLeft_at_end ν (by omega) (by omega)
    have hat2 :
        rotLeft ν (lo - 1) (lo + d) ⟨lo + d + 1, by omega⟩ = ν ⟨lo + d + 1, by omega⟩ :=
      rotLeft_at_gt ν _ (by dsimp; omega)
    split_ifs with hprev hfull hfull
    · rw [matB'Nat_mulVec_ket R (by omega) (by omega)]
      split_ifs with hlast
      · have hcomp :=
          rotLeft_comp_transposition ν (a := lo - 1) (b := lo + d) (by omega) (by omega)
        conv_rhs => rw [hhi]
        exact congrArg (ket R) hcomp
      · rw [hat1, hat2] at hlast
        exact absurd (hfull ⟨lo + d + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)) hlast
    · rw [matB'Nat_mulVec_ket R (by omega) (by omega)]
      split_ifs with hlast
      · rw [hat1, hat2] at hlast
        exact absurd (fun (p : Fin n) hp1 hp2 ↦ by
          rcases eq_or_lt_of_le (show p.1 ≤ lo + d + 1 by omega) with hpeq | hlt
          · have hpf : p = ⟨lo + d + 1, by omega⟩ := Fin.ext hpeq
            rw [hpf]
            exact hlast
          · exact hprev p hp1 (by omega)) hfull
      · rfl
    · rw [Matrix.mulVec_zero]
      exact absurd (fun (p : Fin n) hp1 hp2 ↦ hfull p hp1 (by omega)) hprev
    · rw [Matrix.mulVec_zero]

theorem ascProd_matBNat_mulVec_ket {n N : ℕ} (R : Type*) [Semiring R] {lo hi : ℕ}
    (h1 : 1 ≤ lo) (hle : lo ≤ hi) (h2 : hi ≤ n - 1) (ν : Word n N) :
    ascProd (matBNat n N R) lo hi *ᵥ ket R ν =
      if ∀ p : Fin n, lo - 1 ≤ p.1 → p.1 < hi → ν p ≤ ν ⟨hi, by omega⟩ then
        ket R (rotRight ν (lo - 1) hi)
      else 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing lo with
  | zero =>
    have hloeq : hi = lo := by omega
    clear hd; subst hi
    rw [ascProd_self, matBNat_mulVec_ket R h1 h2]
    have hiff : (ν ⟨lo - 1, by omega⟩ ≤ ν ⟨lo, by omega⟩) ↔
        ∀ p : Fin n, lo - 1 ≤ p.1 → p.1 < lo → ν p ≤ ν ⟨lo, by omega⟩ :=
      ⟨fun h p hp1 hp2 ↦ by
         have hpeq : p = ⟨lo - 1, by omega⟩ := Fin.ext (by dsimp; omega)
         rwa [hpeq],
       fun h ↦ h ⟨lo - 1, by omega⟩ le_rfl (by dsimp; omega)⟩
    have hrot :
        ν ∘ transposition (⟨lo - 1, by omega⟩ : Fin (n - 1)) = rotRight ν (lo - 1) lo := by
      rw [← rotRight_comp_transposition ν h1 le_rfl (by omega), rotRight_self]
    split_ifs with ha hb hb
    · rw [hrot]
    · exact absurd (hiff.mp ha) hb
    · exact absurd (hiff.mpr hb) ha
    · rfl
  | succ d ih =>
    rw [ascProd_succ_left (matBNat n N R) (by omega), ← Matrix.mulVec_mulVec,
      ih (by omega) (by omega) (by omega)]
    have heq : lo + 1 - 1 = lo := by omega
    have hat1 : rotRight ν (lo + 1 - 1) hi ⟨lo, by omega⟩ = ν ⟨hi, by omega⟩ := by
      simpa [heq] using rotRight_at_start ν (a := lo) (b := hi) (by omega) (by omega)
    have hat2 : rotRight ν (lo + 1 - 1) hi ⟨lo - 1, by omega⟩ = ν ⟨lo - 1, by omega⟩ := by
      simpa [heq] using
        rotRight_at_lt ν (a := lo) (b := hi) ⟨lo - 1, by omega⟩ (by dsimp; omega)
    split_ifs with hprev hfull hfull
    · rw [matBNat_mulVec_ket R h1 (by omega)]
      split_ifs with hfirst
      · have hcomp := rotRight_comp_transposition ν (a := lo) (b := hi) h1 (by omega) (by omega)
        simpa [heq] using congrArg (ket R) hcomp
      · rw [hat1, hat2] at hfirst
        exact absurd (hfull ⟨lo - 1, by omega⟩ le_rfl (by dsimp; omega)) hfirst
    · rw [matBNat_mulVec_ket R h1 (by omega)]
      split_ifs with hfirst
      · rw [hat1, hat2] at hfirst
        exact absurd (fun (p : Fin n) hp1 hp2 ↦ by
          rcases eq_or_lt_of_le hp1 with hpeq | hgt
          · have hpf : p = ⟨lo - 1, by omega⟩ := Fin.ext hpeq.symm
            rw [hpf]
            exact hfirst
          · exact hprev p (by omega) hp2) hfull
      · rfl
    · rw [Matrix.mulVec_zero]
      exact absurd (fun (p : Fin n) hp1 hp2 ↦ hfull p (by omega) hp2) hprev
    · rw [Matrix.mulVec_zero]

/-! ### Section 3.1.2 matrices $\mathbf{M}_i$, $\mathbf{M}_{ij}$, $\mathbf{M}_0$ and identities -/

/-- Forward-jump cluster matrix $\mathbf{M}_i = \mathbf{B}_{i-1} \cdots \mathbf{B}_1$ for
$2 \le i$, and $\mathbb{I}$ for $i \le 1$. -/
def matMForward (n N : ℕ) (R : Type*) [Semiring R] (i : ℕ) :
    Matrix (Word n N) (Word n N) R :=
  descProd (matBNat n N R) 1 (i - 1)

theorem matMForward_def (n N : ℕ) (R : Type*) [Semiring R] (i : ℕ) :
    matMForward n N R i = descProd (matBNat n N R) 1 (i - 1) := by
  rfl

/-- Pairwise species-interchange matrix $\mathbf{M}_{ij} = \mathbf{B}_{j-1}\cdots\mathbf{B}_{i+1}
\mathbf{B}'_i\cdots\mathbf{B}'_{j-1}$ (`\eqref{1001pm814}`). -/
def matMSwap (n N : ℕ) (R : Type*) [Semiring R] (i j : ℕ) :
    Matrix (Word n N) (Word n N) R :=
  descProd (matBNat n N R) (i + 1) (j - 1) * ascProd (matB'Nat n N R) i (j - 1)

theorem matMSwap_def (n N : ℕ) (R : Type*) [Semiring R] (i j : ℕ) :
    matMSwap n N R i j =
      descProd (matBNat n N R) (i + 1) (j - 1) * ascProd (matB'Nat n N R) i (j - 1) := by
  rfl

/-- Total within-cluster species-interchange matrix
$\mathbf{M}_0 = \sum_{i=1}^{n-1}\sum_{j=i+1}^n \mathbf{M}_{ij}$. -/
def matMZero (n N : ℕ) (R : Type*) [Semiring R] : Matrix (Word n N) (Word n N) R :=
  ∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc (i + 1) n, matMSwap n N R i j

theorem matMZero_def (n N : ℕ) (R : Type*) [Semiring R] :
    matMZero n N R =
      ∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc (i + 1) n, matMSwap n N R i j := by
  rfl

/-- Equation `\eqref{1216am815}`: $\mathbf{B}_j \mathbf{M}_{ij} \mathbf{B}'_j =
\mathbf{M}_{i(j+1)}$ for $1 \le i < j$. -/
theorem matB_mul_matMSwap_mul_matB' (n N : ℕ) (R : Type*) [Semiring R] {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) :
    matBNat n N R j * matMSwap n N R i j * matB'Nat n N R j = matMSwap n N R i (j + 1) := by
  rw [matMSwap_def, matMSwap_def]
  have hj1 : j - 1 + 1 = j := by omega
  have h1 : descProd (matBNat n N R) (i + 1) j =
      matBNat n N R j * descProd (matBNat n N R) (i + 1) (j - 1) := by
    have h := descProd_succ_right (matBNat n N R) (lo := i + 1) (hi := j - 1) (by omega)
    rwa [hj1] at h
  have h2 : ascProd (matB'Nat n N R) i j =
      ascProd (matB'Nat n N R) i (j - 1) * matB'Nat n N R j := by
    have h := ascProd_succ_right (matB'Nat n N R) (lo := i) (hi := j - 1) (by omega)
    rwa [hj1] at h
  calc
    matBNat n N R j * (descProd (matBNat n N R) (i + 1) (j - 1) *
        ascProd (matB'Nat n N R) i (j - 1)) * matB'Nat n N R j
      = (matBNat n N R j * descProd (matBNat n N R) (i + 1) (j - 1)) *
          (ascProd (matB'Nat n N R) i (j - 1) * matB'Nat n N R j) := by
          simp only [Matrix.mul_assoc]
    _ = descProd (matBNat n N R) (i + 1) j * ascProd (matB'Nat n N R) i j := by rw [← h1, ← h2]
    _ = descProd (matBNat n N R) (i + 1) (j + 1 - 1) *
          ascProd (matB'Nat n N R) i (j + 1 - 1) := by simp

end Papers.arxiv_2509_00830
