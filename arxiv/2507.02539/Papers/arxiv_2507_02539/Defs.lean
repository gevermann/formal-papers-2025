module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Semisimple algebras
   related to immaculate tableaux", arXiv:2507.02539, https://arxiv.org/abs/2507.02539v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.ImmaculateTableau
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import TauCeti.Algebra.Matrix.Pi
public import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Immaculate Algebras, Matrix Unit Bases, and Enumerative Recurrences

This module sets up the core algebraic and enumerative objects for the immaculate algebra
$\mathbb{C}\mathcal{I}_n$:

1. The immaculate tableau counts $g^\alpha = \lvert \mathrm{SIT}(\alpha) \rvert$ and the
   semisimple immaculate algebra $\mathbb{C}\mathcal{I}_n = \bigoplus_{\alpha \vDash n}
   \mathcal{M}_{g^\alpha}(\mathbb{C})$.
2. The matrix-unit Wedderburn decomposition theorem: any finite-dimensional $k$-algebra admitting
   a basis $\{e_{i,j}^\lambda\}$ satisfying the matrix unit multiplication rules is isomorphic to
   $\bigoplus_{\lambda} \mathcal{M}_{\lvert I_2(\lambda) \rvert}(k)$, is semisimple, and has
   dimension $\sum_{\lambda} \lvert I_2(\lambda) \rvert^2$.
3. The explicit matrix unit basis $\{e_{T_1, T_2}^\alpha\}$ of $\mathbb{C}\mathcal{I}_n$ and its
   dimension formula $\dim_{\mathbb{C}} \mathbb{C}\mathcal{I}_n = \sum_{\alpha \vDash n}
   (g^\alpha)^2$.
4. The recursive integer sequences $a(n)$ (`aSeq`, OEIS A101514) and $b(n) = n!$ (`bSeq`).

## Main declarations

- `Papers.arxiv_2507_02539.immaculateCount`, `Papers.arxiv_2507_02539.ImmaculateTableau`,
  `Papers.arxiv_2507_02539.kostkaImmaculate`,
  `Papers.arxiv_2507_02539.immaculateTableauOnesEquiv`,
  `Papers.arxiv_2507_02539.SITPair`,
  `Papers.arxiv_2507_02539.ImmaculateAlgebra`,
  `Papers.arxiv_2507_02539.immaculateAlgebraEquivPiFin`.
- `Papers.arxiv_2507_02539.SatisfiesMatrixUnitRules`,
  `Papers.arxiv_2507_02539.algEquivOfMatrixUnitBasis`,
  `Papers.arxiv_2507_02539.algEquivOfMatrixUnitBasis_fin`,
  `Papers.arxiv_2507_02539.isSemisimpleRing_of_matrixUnitBasis`,
  `Papers.arxiv_2507_02539.finrank_of_matrixUnitBasis`.
- `Papers.arxiv_2507_02539.immaculateMatrixUnit`,
  `Papers.arxiv_2507_02539.immaculateMatrixUnit_ne_zero`,
  `Papers.arxiv_2507_02539.immaculateMatrixUnitBasis`,
  `Papers.arxiv_2507_02539.instIsSemisimpleRingImmaculateAlgebra`,
  `Papers.arxiv_2507_02539.finrank_immaculateAlgebra`.
- `Papers.arxiv_2507_02539.aSeq`, `Papers.arxiv_2507_02539.aSeq_values`,
  `Papers.arxiv_2507_02539.bSeq`, `Papers.arxiv_2507_02539.bSeq_eq_factorial`.

## Source correspondence

- Source file: `ImmaculateV617.tex`.
- Immaculate tableaux of arbitrary content: `ImmaculateTableau`,
  `kostkaImmaculate`, `immaculateTableauOnesEquiv`, `kostkaImmaculate_ones`.
- Immaculate algebra and matrix-unit Wedderburn decomposition: `ImmaculateAlgebra`,
  `SatisfiesMatrixUnitRules`, `algEquivOfMatrixUnitBasis`, `algEquivOfMatrixUnitBasis_fin`,
  `isSemisimpleRing_of_matrixUnitBasis`, `finrank_of_matrixUnitBasis`, `immaculateMatrixUnit`,
  `immaculateMatrixUnit_ne_zero`, `immaculateMatrixUnitBasis`, `finrank_immaculateAlgebra`.
- Combinatorial sequences $a(n)$ and $b(n) = n!$: `aSeq`,
  `aSeq_values`, `bSeq`, `bSeq_eq_factorial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_02539

open Finset Module

/-! ### Standard immaculate tableau counts and pairs -/

section TableauCounts

/-- The number $g^\alpha = \lvert \mathrm{SIT}(\alpha) \rvert$ of standard immaculate tableaux of
composition shape $\alpha \vDash n$. -/
def immaculateCount {n : ℕ} (α : Composition n) : ℕ :=
  Fintype.card (StandardImmaculateTableau α)

/-- Definitional unfolding of `immaculateCount`. -/
theorem immaculateCount_def {n : ℕ} (α : Composition n) :
    immaculateCount α = Fintype.card (StandardImmaculateTableau α) :=
  rfl

/-- Every composition $\alpha \vDash n$ has at least one standard immaculate tableau ($g^\alpha >
0$). -/
theorem immaculateCount_pos {n : ℕ} (α : Composition n) : 0 < immaculateCount α :=
  StandardImmaculateTableau.card_pos α

/-- Instance wrapper for `NeZero (immaculateCount α)`. -/
instance instNeZeroImmaculateCount {n : ℕ} (α : Composition n) :
    NeZero (immaculateCount α) :=
  ⟨(immaculateCount_pos α).ne'⟩

/-- Every composition $\alpha \vDash n$ satisfies $g^\alpha \le n!$. -/
theorem immaculateCount_le_factorial {n : ℕ} (α : Composition n) :
    immaculateCount α ≤ Nat.factorial n :=
  StandardImmaculateTableau.card_le_factorial α

/-- For any composition $\alpha \vDash 0$ (the empty composition), there is a unique standard
immaculate tableau. -/
noncomputable scoped instance instUniqueStandardImmaculateTableauZero (α : Composition 0) :
    Unique (StandardImmaculateTableau α) where
  default := StandardImmaculateTableau.source α
  uniq T := by
    ext ⟨p, hp⟩
    have hcard := α.card_compDiagram
    rw [Finset.card_eq_zero] at hcard
    rw [hcard] at hp
    exact False.elim (notMem_empty p hp)

/-- At $n = 0$, $g^\alpha = 1$ for the unique empty composition $\alpha \vDash 0$. -/
@[simp]
theorem immaculateCount_zero (α : Composition 0) : immaculateCount α = 1 := by
  rw [immaculateCount_def, Fintype.card_unique]

/-- A standard immaculate tableau of vertical shape $(1^n)$ is unique, because every box lies in
the first column. -/
noncomputable scoped instance instUniqueStandardImmaculateTableauOnes (n : ℕ) :
    Unique (StandardImmaculateTableau (Composition.ones n)) where
  default := StandardImmaculateTableau.source (Composition.ones n)
  uniq T := by
    let α := Composition.ones n
    have hlen : α.length = n := Composition.ones_length n
    have hget : ∀ (i : ℕ) (hi : i < n), α.blocks.getD i 0 = 1 := by
      intro i hi
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [Composition.ones_blocks, List.length_replicate]; exact hi),
        Option.getD_some]
      simp [α]
    have hcol : ∀ (p : α.compDiagram), p.1.2 = 0 := by
      rintro ⟨⟨i, j⟩, hp⟩
      have hp' := (α.mem_compDiagram_iff (i, j)).mp hp
      have hi : i < n := hlen ▸ hp'.1
      have hp2 : j < α.blocks.getD i 0 := hp'.2
      rw [hget i hi] at hp2
      exact Nat.lt_one_iff.mp hp2
    have hm_of : ∀ (i : ℕ) (hi : i < n), (i, 0) ∈ α.compDiagram := by
      intro i hi
      rw [α.mem_compDiagram_iff]
      exact ⟨hlen.symm ▸ hi, by rw [hget i hi]; exact Nat.one_pos⟩
    have hval : ∀ (i : ℕ) (hi : i < n),
        ((T ⟨(i, 0), hm_of i hi⟩ : Fin n) : ℕ) = i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        have hm := hm_of i hi
        have hlt_rest : ∀ (q : α.compDiagram), i ≤ q.1.1 →
            (T ⟨(i, 0), hm⟩ : ℕ) ≤ (T q : ℕ) := by
          intro q hle
          have hq0 : q.1.2 = 0 := hcol q
          have hqe : q = ⟨(q.1.1, 0), by convert q.2; exact hq0.symm⟩ := by
            ext <;> simp [hq0]
          rw [hqe]
          exact Fin.le_iff_val_le_val.mp (T.firstCol_mono hm _ hle)
        obtain ⟨q, hq⟩ := T.surjective ⟨i, hi⟩
        have hq0 : q.1.2 = 0 := hcol q
        have hq_ge : i ≤ q.1.1 := by
          by_contra hlt
          push Not at hlt
          have hq_mem : (q.1.1, 0) ∈ α.compDiagram := by
            convert q.2; exact hq0.symm
          have heq := ih q.1.1 hlt (hlt.trans hi)
          have hqq : (T ⟨(q.1.1, 0), hq_mem⟩ : ℕ) = (T q : ℕ) := by
            congr 1; apply congrArg T; ext <;> simp [hq0]
          have hvalq : (T q : ℕ) = i := congrArg Fin.val hq
          omega
        have hle_i : (T ⟨(i, 0), hm⟩ : ℕ) ≤ i :=
          (hlt_rest q hq_ge).trans_eq (congrArg Fin.val hq)
        have hge_i : i ≤ (T ⟨(i, 0), hm⟩ : ℕ) := by
          by_cases hi0 : i = 0
          · subst hi0; exact Nat.zero_le _
          · have hm_prev := hm_of (i - 1) (by omega)
            have hprev := ih (i - 1) (by omega) (by omega)
            have hstep : T ⟨(i - 1, 0), hm_prev⟩ < T ⟨(i, 0), hm⟩ :=
              T.firstCol_strictMono hm_prev hm (by omega)
            have hstep' : (T ⟨(i - 1, 0), hm_prev⟩ : ℕ) < (T ⟨(i, 0), hm⟩ : ℕ) := hstep
            omega
        omega
    ext ⟨⟨i, j⟩, hp⟩
    have hj : j = 0 := hcol ⟨(i, j), hp⟩
    subst hj
    have hi_n : i < n := hlen ▸ ((α.mem_compDiagram_iff (i, 0)).mp hp).1
    have h1 := hval i hi_n
    have h2 : ((StandardImmaculateTableau.source α ⟨(i, 0), hp⟩ : Fin n) : ℕ) = i := by
      simp only [StandardImmaculateTableau.source_apply, Composition.sourceEquiv_apply, add_zero]
      change (Composition.ones n).sizeUpTo i = i
      rw [Composition.ones_sizeUpTo, min_eq_left hi_n.le]
    exact h1.trans h2.symm

/-- For the vertical composition $(1^n) \vDash n$, $g^{(1^n)} = 1$. -/
@[simp]
theorem immaculateCount_ones (n : ℕ) : immaculateCount (Composition.ones n) = 1 := by
  rw [immaculateCount_def, Fintype.card_unique]

/-- A standard immaculate tableau of single-row horizontal shape $(n)$ is unique, because every
box lies in row $0$. -/
noncomputable scoped instance instUniqueStandardImmaculateTableauSingle (n : ℕ) (hn : 0 < n) :
    Unique (StandardImmaculateTableau (Composition.single n hn)) where
  default := StandardImmaculateTableau.source (Composition.single n hn)
  uniq T := by
    let α := Composition.single n hn
    have hlen : α.length = 1 := Composition.single_length hn
    have hget0 : α.blocks.getD 0 0 = n := rfl
    have hrow : ∀ (p : α.compDiagram), p.1.1 = 0 := by
      rintro ⟨⟨i, j⟩, hp⟩
      have hp1 : i < α.length := ((α.mem_compDiagram_iff (i, j)).mp hp).1
      rw [hlen] at hp1
      exact Nat.lt_one_iff.mp hp1
    have hm_of : ∀ (j : ℕ) (hj : j < n), (0, j) ∈ α.compDiagram := by
      intro j hj
      rw [α.mem_compDiagram_iff, hlen, hget0]
      exact ⟨Nat.one_pos, hj⟩
    have hval : ∀ (j : ℕ) (hj : j < n),
        ((T ⟨(0, j), hm_of j hj⟩ : Fin n) : ℕ) = j := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj
        have hm := hm_of j hj
        have hlt_rest : ∀ (q : α.compDiagram), j ≤ q.1.2 →
            (T ⟨(0, j), hm⟩ : ℕ) ≤ (T q : ℕ) := by
          intro q hle
          have hq0 : q.1.1 = 0 := hrow q
          have hqe : q = ⟨(0, q.1.2), by convert q.2; exact hq0.symm⟩ := by
            ext <;> simp [hq0]
          rw [hqe]
          exact Fin.le_iff_val_le_val.mp (T.row_mono hm _ hle)
        obtain ⟨q, hq⟩ := T.surjective ⟨j, hj⟩
        have hq0 : q.1.1 = 0 := hrow q
        have hq_ge : j ≤ q.1.2 := by
          by_contra hlt
          push Not at hlt
          have hq_mem : (0, q.1.2) ∈ α.compDiagram := by
            convert q.2; exact hq0.symm
          have heq := ih q.1.2 hlt (hlt.trans hj)
          have hqq : (T ⟨(0, q.1.2), hq_mem⟩ : ℕ) = (T q : ℕ) := by
            congr 1; apply congrArg T; ext <;> simp [hq0]
          have hvalq : (T q : ℕ) = j := congrArg Fin.val hq
          omega
        have hle_j : (T ⟨(0, j), hm⟩ : ℕ) ≤ j :=
          (hlt_rest q hq_ge).trans_eq (congrArg Fin.val hq)
        have hge_j : j ≤ (T ⟨(0, j), hm⟩ : ℕ) := by
          by_cases hj0 : j = 0
          · subst hj0; exact Nat.zero_le _
          · have hm_prev := hm_of (j - 1) (by omega)
            have hprev := ih (j - 1) (by omega) (by omega)
            have hstep : T ⟨(0, j - 1), hm_prev⟩ < T ⟨(0, j), hm⟩ :=
              T.row_strictMono hm_prev hm (by omega)
            have hstep' : (T ⟨(0, j - 1), hm_prev⟩ : ℕ) < (T ⟨(0, j), hm⟩ : ℕ) := hstep
            omega
        omega
    ext ⟨⟨i, j⟩, hp⟩
    have hi : i = 0 := hrow ⟨(i, j), hp⟩
    subst hi
    have hj_n : j < n := by
      have hp' := ((α.mem_compDiagram_iff (0, j)).mp hp).2
      rwa [hget0] at hp'
    have h1 := hval j hj_n
    have h2 : ((StandardImmaculateTableau.source α ⟨(0, j), hp⟩ : Fin n) : ℕ) = j := by
      simp [α]
    exact h1.trans h2.symm

/-- For the horizontal single-row composition $(n) \vDash n$ ($n > 0$), $g^{(n)} = 1$. -/
@[simp]
theorem immaculateCount_single (n : ℕ) (hn : 0 < n) :
    immaculateCount (Composition.single n hn) = 1 := by
  rw [immaculateCount_def, Fintype.card_unique]

/-- An immaculate tableau of composition shape $\alpha \vDash n$ and content $\beta \vDash m$
(0-indexed labels $0, 1, \dots$ representing positive integers $1, 2, \dots$), having $\beta_i$
cells labeled with $i$, weakly increasing rows from left to right, and strictly increasing first
column from top to bottom. -/
@[ext]
structure ImmaculateTableau {n m : ℕ} (α : Composition n) (β : Composition m) where
  /-- The underlying filling assigning a 0-indexed label in $\mathbb{N}$ to each box. -/
  toFun : α.compDiagram → ℕ
  /-- Each 0-indexed label $i$ occurs $\beta_i$ times (and $0$ times for $i \ge \ell(\beta)$). -/
  content_eq' :
    ∀ i : ℕ, (Finset.univ.filter (fun p : α.compDiagram ↦ toFun p = i)).card = β.blocks.getD i 0
  /-- Each row is weakly increasing from left to right. -/
  row_mono' :
    ∀ (i j₁ j₂ : ℕ) (h₁ : (i, j₁) ∈ α.compDiagram) (h₂ : (i, j₂) ∈ α.compDiagram),
      j₁ ≤ j₂ → toFun ⟨(i, j₁), h₁⟩ ≤ toFun ⟨(i, j₂), h₂⟩
  /-- The first column is strictly increasing from top to bottom. -/
  firstCol_strictMono' :
    ∀ (i₁ i₂ : ℕ) (h₁ : (i₁, 0) ∈ α.compDiagram) (h₂ : (i₂, 0) ∈ α.compDiagram),
      i₁ < i₂ → toFun ⟨(i₁, 0), h₁⟩ < toFun ⟨(i₂, 0), h₂⟩

namespace ImmaculateTableau

/-- Coercion of an `ImmaculateTableau` to its filling function. -/
instance instFunLike {n m : ℕ} {α : Composition n} {β : Composition m} :
    FunLike (ImmaculateTableau α β) α.compDiagram ℕ where
  coe := toFun
  coe_injective T₁ T₂ h := by cases T₁; cases T₂; congr

/-- Coercing `T : ImmaculateTableau α β` agrees with `T.toFun`. -/
@[simp, grind =]
theorem toFun_eq_coe {n m : ℕ} {α : Composition n} {β : Composition m}
    (T : ImmaculateTableau α β) : T.toFun = ⇑T :=
  rfl

/-- Number of boxes in `T` labeled `i` equals `β.blocks.getD i 0`. -/
theorem content_eq {n m : ℕ} {α : Composition n} {β : Composition m}
    (T : ImmaculateTableau α β) (i : ℕ) :
    (Finset.univ.filter (fun p : α.compDiagram ↦ T p = i)).card = β.blocks.getD i 0 :=
  T.content_eq' i

/-- Entries of `T : ImmaculateTableau α β` increase weakly along each row. -/
theorem row_mono {n m : ℕ} {α : Composition n} {β : Composition m}
    (T : ImmaculateTableau α β) {i j₁ j₂ : ℕ}
    (h₁ : (i, j₁) ∈ α.compDiagram) (h₂ : (i, j₂) ∈ α.compDiagram) (hj : j₁ ≤ j₂) :
    T ⟨(i, j₁), h₁⟩ ≤ T ⟨(i, j₂), h₂⟩ :=
  T.row_mono' i j₁ j₂ h₁ h₂ hj

/-- Entries of `T : ImmaculateTableau α β` increase strictly down the first column. -/
theorem firstCol_strictMono {n m : ℕ} {α : Composition n} {β : Composition m}
    (T : ImmaculateTableau α β) {i₁ i₂ : ℕ}
    (h₁ : (i₁, 0) ∈ α.compDiagram) (h₂ : (i₂, 0) ∈ α.compDiagram) (hi : i₁ < i₂) :
    T ⟨(i₁, 0), h₁⟩ < T ⟨(i₂, 0), h₂⟩ :=
  T.firstCol_strictMono' i₁ i₂ h₁ h₂ hi

/-- Every entry of `T : ImmaculateTableau α β` is strictly less than `β.length`. -/
theorem lt_length {n m : ℕ} {α : Composition n} {β : Composition m}
    (T : ImmaculateTableau α β) (p : α.compDiagram) : T p < β.length := by
  by_contra hle
  have hge : β.blocks.length ≤ T p := Nat.le_of_not_lt hle
  have hzero : β.blocks.getD (T p) 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
  have hcard : (Finset.univ.filter (fun q : α.compDiagram ↦ T q = T p)).card = 0 :=
    (T.content_eq (T p)).trans hzero
  have hpos : 0 < (Finset.univ.filter (fun q : α.compDiagram ↦ T q = T p)).card :=
    Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
  omega

/-- Finite type instance on `ImmaculateTableau α β`. -/
noncomputable instance instFintype {n m : ℕ} (α : Composition n) (β : Composition m) :
    Fintype (ImmaculateTableau α β) :=
  Fintype.ofInjective (fun (T : ImmaculateTableau α β) (p : α.compDiagram) ↦
    (⟨T p, T.lt_length p⟩ : Fin β.length)) fun T₁ T₂ h ↦ by
    ext p
    exact congrArg Fin.val (congrFun h p)

/-- Decidable equality on `ImmaculateTableau α β`. -/
instance instDecidableEq {n m : ℕ} (α : Composition n) (β : Composition m) :
    DecidableEq (ImmaculateTableau α β) := fun T₁ T₂ ↦
  decidable_of_iff (T₁.toFun = T₂.toFun) ImmaculateTableau.ext_iff.symm

end ImmaculateTableau

private lemma sum_range_getD_eq_sum (L : List ℕ) :
    ∑ i ∈ Finset.range L.length, L.getD i 0 = L.sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    exact congrArg (a + ·) ih

/-- No immaculate tableau exists of shape $\alpha \vDash n$ and content $\beta \vDash m$ when
$n \ne m$. -/
theorem isEmpty_immaculateTableau_of_ne {n m : ℕ} (α : Composition n) (β : Composition m)
    (h : n ≠ m) : IsEmpty (ImmaculateTableau α β) := by
  refine ⟨fun T ↦ h ?_⟩
  have hcard : Fintype.card α.compDiagram = n := by
    rw [Fintype.card_coe, Composition.card_compDiagram]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun p : α.compDiagram ↦ T p)
    (s := Finset.univ) (t := Finset.range β.length) fun p _ ↦
      Finset.mem_range.mpr (T.lt_length p)
  rw [Finset.card_univ, hcard] at hfib
  rw [hfib]
  have hsum : ∑ i ∈ Finset.range β.length,
      (Finset.univ.filter (fun p : α.compDiagram ↦ T p = i)).card =
      ∑ i ∈ Finset.range β.length, β.blocks.getD i 0 :=
    Finset.sum_congr rfl fun i _ ↦ T.content_eq i
  rw [hsum, Composition.length, sum_range_getD_eq_sum, β.blocks_sum]

/-- The immaculate Kostka number $\mathcal{K}_{\alpha, \beta}$ counting immaculate tableaux of
shape $\alpha$ and content $\beta$. -/
noncomputable def kostkaImmaculate {n m : ℕ} (α : Composition n) (β : Composition m) : ℕ :=
  Fintype.card (ImmaculateTableau α β)

/-- Definitional unfolding of `kostkaImmaculate`. -/
theorem kostkaImmaculate_def {n m : ℕ} (α : Composition n) (β : Composition m) :
    kostkaImmaculate α β = Fintype.card (ImmaculateTableau α β) :=
  rfl

private lemma ones_blocks_getD {n i : ℕ} :
    (Composition.ones n).blocks.getD i 0 = if i < n then 1 else 0 := by
  by_cases hi : i < n
  · rw [ite_eq_left hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [Composition.ones_blocks, List.length_replicate]; exact hi),
      Option.getD_some]
    simp
  · rw [ite_eq_right hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [Composition.ones_blocks, List.length_replicate]; omega),
      Option.getD_none]

private lemma unique_box_of_ones {n : ℕ} {α : Composition n}
    (T : ImmaculateTableau α (Composition.ones n)) (y : Fin n) :
    ∃! p : α.compDiagram, T p = y.1 := by
  have hcard : (Finset.univ.filter (fun p : α.compDiagram ↦ T p = y.1)).card = 1 := by
    rw [T.content_eq, ones_blocks_getD, ite_eq_left y.2]
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hp_mem : p ∈ Finset.univ.filter (fun r : α.compDiagram ↦ T r = y.1) := by
    rw [hp]; exact Finset.mem_singleton_self p
  refine ⟨p, (Finset.mem_filter.mp hp_mem).2, fun q hq ↦ ?_⟩
  have hmem : q ∈ Finset.univ.filter (fun r : α.compDiagram ↦ T r = y.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
  rw [hp, Finset.mem_singleton] at hmem
  exact hmem

/-- An immaculate tableau of shape $\alpha \vDash n$ and content $(1^n)$ is canonically
equivalent to a `StandardImmaculateTableau α`. -/
noncomputable def immaculateTableauOnesEquiv {n : ℕ} (α : Composition n) :
    ImmaculateTableau α (Composition.ones n) ≃ StandardImmaculateTableau α where
  toFun T :=
    { toFun := fun p ↦ ⟨T p, by simpa [Composition.ones_length] using T.lt_length p⟩
      bijective' := by
        refine ⟨fun p₁ p₂ h ↦ ?_, fun y ↦ ?_⟩
        · obtain ⟨p, _, hp⟩ := unique_box_of_ones T
            ⟨T p₁, by simpa [Composition.ones_length] using T.lt_length p₁⟩
          exact (hp p₁ rfl).trans (hp p₂ (congrArg Fin.val h).symm).symm
        · obtain ⟨p, hp, _⟩ := unique_box_of_ones T y
          exact ⟨p, Fin.ext hp⟩
      row_strictMono' := fun i j₁ j₂ h₁ h₂ hj ↦ by
        have hle : T ⟨(i, j₁), h₁⟩ ≤ T ⟨(i, j₂), h₂⟩ := T.row_mono h₁ h₂ hj.le
        have hne : T ⟨(i, j₁), h₁⟩ ≠ T ⟨(i, j₂), h₂⟩ := fun heq ↦ by
          obtain ⟨p, _, hp⟩ := unique_box_of_ones T
            ⟨T ⟨(i, j₁), h₁⟩, by simpa [Composition.ones_length] using T.lt_length _⟩
          have hbox : (⟨(i, j₁), h₁⟩ : α.compDiagram) = ⟨(i, j₂), h₂⟩ :=
            (hp _ rfl).trans (hp _ heq.symm).symm
          have hj_eq : j₁ = j₂ := congrArg (fun x : α.compDiagram ↦ x.1.2) hbox
          omega
        exact Fin.mk_lt_mk.mpr (lt_of_le_of_ne hle hne)
      firstCol_strictMono' := fun i₁ i₂ h₁ h₂ hi ↦
        Fin.mk_lt_mk.mpr (T.firstCol_strictMono h₁ h₂ hi) }
  invFun S :=
    { toFun := fun p ↦ (S p : ℕ)
      content_eq' := fun i ↦ by
        rw [ones_blocks_getD]
        by_cases hi : i < n
        · rw [ite_eq_left hi]
          have hfilt : Finset.univ.filter (fun p : α.compDiagram ↦ (S p : ℕ) = i) =
              {S.toEquiv.symm ⟨i, hi⟩} := by
            ext p
            rw [Finset.mem_filter, Finset.mem_singleton]
            simp only [Finset.mem_univ, true_and]
            constructor
            · intro hp
              exact S.injective ((Fin.ext hp).trans (S.apply_toEquiv_symm ⟨i, hi⟩).symm)
            · rintro rfl
              exact congrArg Fin.val (S.apply_toEquiv_symm ⟨i, hi⟩)
          rw [hfilt, Finset.card_singleton]
        · rw [ite_eq_right hi, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p _ hp
          exact hi (hp ▸ (S p).2)
      row_mono' := fun i j₁ j₂ h₁ h₂ hj ↦
        Fin.le_iff_val_le_val.mp (S.row_mono h₁ h₂ hj)
      firstCol_strictMono' := fun i₁ i₂ h₁ h₂ hi ↦
        Fin.lt_def.mp (S.firstCol_strictMono h₁ h₂ hi) }
  left_inv T := by ext p; rfl
  right_inv S := by ext p; rfl

/-- Evaluating `immaculateTableauOnesEquiv` at a box `p`. -/
@[simp, grind =]
theorem immaculateTableauOnesEquiv_apply {n : ℕ} (α : Composition n)
    (T : ImmaculateTableau α (Composition.ones n)) (p : α.compDiagram) :
    (immaculateTableauOnesEquiv α T p : ℕ) = T p :=
  rfl

/-- Evaluating the inverse of `immaculateTableauOnesEquiv` at a box `p`. -/
@[simp, grind =]
theorem immaculateTableauOnesEquiv_symm_apply {n : ℕ} (α : Composition n)
    (S : StandardImmaculateTableau α) (p : α.compDiagram) :
    (immaculateTableauOnesEquiv α).symm S p = (S p : ℕ) :=
  rfl

/-- Standard immaculate tableaux equal content-$(1^n)$ immaculate tableaux:
$\mathcal{K}_{\alpha, (1^n)} = g^\alpha$. -/
theorem kostkaImmaculate_ones {n : ℕ} (α : Composition n) :
    kostkaImmaculate α (Composition.ones n) = immaculateCount α := by
  rw [kostkaImmaculate_def, immaculateCount_def,
    Fintype.card_congr (immaculateTableauOnesEquiv α)]

/-- The set $\mathcal{B}_n$ of pairs $(T_1, T_2)$ of standard immaculate tableaux of the same
composition shape $\alpha \vDash n$. -/
abbrev SITPair (n : ℕ) : Type :=
  (α : Composition n) × StandardImmaculateTableau α × StandardImmaculateTableau α

/-- The cardinality of $\mathcal{B}_n$ equals $\sum_{\alpha \vDash n} (g^\alpha)^2$. -/
theorem card_sitPair (n : ℕ) :
    Fintype.card (SITPair n) = ∑ α : Composition n, immaculateCount α ^ 2 := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fintype.card_prod, immaculateCount_def, sq]

end TableauCounts

/-! ### Immaculate algebras and matrix unit bases -/

section ImmaculateAlgebra

/-- The immaculate algebra $\mathbb{C}\mathcal{I}_n := \bigoplus_{\alpha \vDash n}
\mathcal{M}_{g^\alpha}(\mathbb{C})$, modeled over the canonical finite tableau index sets
$\mathrm{SIT}(\alpha)$. -/
abbrev ImmaculateAlgebra (n : ℕ) : Type :=
  ∀ α : Composition n, Matrix (StandardImmaculateTableau α) (StandardImmaculateTableau α) ℂ

/-- Equivalence between `ImmaculateAlgebra n` and $\bigoplus_{\alpha \vDash n}
\mathcal{M}_{g^\alpha}(\mathbb{C})$ with `Fin (immaculateCount α)` indices. -/
noncomputable def immaculateAlgebraEquivPiFin (n : ℕ) :
    ImmaculateAlgebra n ≃ₐ[ℂ]
      ∀ α : Composition n, Matrix (Fin (immaculateCount α)) (Fin (immaculateCount α)) ℂ :=
  AlgEquiv.piCongrRight fun α ↦
    Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (StandardImmaculateTableau α))

/-- Evaluation of `immaculateAlgebraEquivPiFin` at a composition block $\alpha$. -/
@[simp]
theorem immaculateAlgebraEquivPiFin_apply (n : ℕ) (x : ImmaculateAlgebra n)
    (α : Composition n) :
    immaculateAlgebraEquivPiFin n x α =
      Matrix.reindex (Fintype.equivFin (StandardImmaculateTableau α))
        (Fintype.equivFin (StandardImmaculateTableau α)) (x α) :=
  rfl

/-- An explicit family of nonzero elements $\{e_{i,j}^l\}$ satisfies the matrix unit
multiplication rules. -/
def SatisfiesMatrixUnitRules {A : Type*} [Mul A] [Zero A]
    {I₁ : Type*} {I₂ : I₁ → Type*} (e : ((l : I₁) × I₂ l × I₂ l) → A) : Prop :=
  (∀ (l : I₁) (i₁ i₂ i₄ : I₂ l), e ⟨l, i₁, i₂⟩ * e ⟨l, i₂, i₄⟩ = e ⟨l, i₁, i₄⟩) ∧
    (∀ (l : I₁) (i₁ i₂ i₃ i₄ : I₂ l), i₂ ≠ i₃ → e ⟨l, i₁, i₂⟩ * e ⟨l, i₃, i₄⟩ = 0) ∧
    (∀ (l μ : I₁) (i₁ i₂ : I₂ l) (i₃ i₄ : I₂ μ),
      l ≠ μ → e ⟨l, i₁, i₂⟩ * e ⟨μ, i₃, i₄⟩ = 0)

/-- Any basis of a $k$-algebra satisfying the matrix unit multiplication rules resolves the
multiplicative identity as the sum of its diagonal matrix units:
$1_A = \sum_{l \in I_1} \sum_{i \in I_2(l)} e_{i, i}^l$. -/
theorem one_eq_sum_diag_of_matrixUnitBasis {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {I₁ : Type*} {I₂ : I₁ → Type*} [Fintype I₁] [∀ l, Fintype (I₂ l)]
    (b : Module.Basis ((l : I₁) × I₂ l × I₂ l) k A)
    (hb : SatisfiesMatrixUnitRules b) :
    (1 : A) = ∑ l : I₁, ∑ i : I₂ l, b ⟨l, i, i⟩ := by
  classical
  let c := b.repr (1 : A)
  have h1 : (1 : A) = ∑ x : (l : I₁) × I₂ l × I₂ l, c x • b x := (b.sum_repr 1).symm
  have hcoeff : ∀ (l : I₁) (i j : I₂ l), c ⟨l, i, j⟩ = if i = j then 1 else 0 := by
    intro l i j
    have hmul : b ⟨l, i, i⟩ * (1 : A) = b ⟨l, i, i⟩ := mul_one _
    have hrepr := congrArg (fun z ↦ b.repr z ⟨l, i, j⟩) hmul
    have hmul_sum : b ⟨l, i, i⟩ * 1 =
        ∑ x : (l : I₁) × I₂ l × I₂ l, c x • (b ⟨l, i, i⟩ * b x) := by
      conv_lhs => rw [h1, Finset.mul_sum]
      simp_rw [Algebra.mul_smul_comm]
    rw [hmul_sum, map_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single ⟨l, i, j⟩] at hrepr
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hb.1 l i i j,
        b.repr_self, Finsupp.single_eq_same, mul_one] at hrepr
      rw [hrepr, b.repr_self]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ↓reduceIte]
        rw [Finsupp.single_eq_of_ne]
        intro h; cases h; exact hij rfl
    · rintro ⟨μ, r, s⟩ _ hne
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hlm : l = μ
      · subst hlm
        by_cases hir : i = r
        · subst hir
          have hsj : s ≠ j := fun h ↦ hne (by subst h; rfl)
          rw [hb.1 l i i s, b.repr_self, Finsupp.single_eq_of_ne]
          · ring
          · intro h; cases h; exact hsj rfl
        · rw [hb.2.1 l i i r s hir, map_zero, Finsupp.zero_apply, mul_zero]
      · rw [hb.2.2 l μ i i r s hlm, map_zero, Finsupp.zero_apply, mul_zero]
    · simp
  rw [h1, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [hcoeff l i i]
  · intro j _ hj
    simp [hcoeff l i j, Ne.symm hj]
  · simp

/-- Standard basis of $\bigoplus_{l \in I_1} \mathcal{M}_{I_2(l)}(k)$ formed by the
single-entry block matrices. -/
noncomputable def piMatrixBasis {k : Type*} [Semiring k]
    {I₁ : Type*} (I₂ : I₁ → Type*) [Fintype I₁] [∀ l, Fintype (I₂ l)] :
    Module.Basis ((l : I₁) × I₂ l × I₂ l) k (∀ l : I₁, Matrix (I₂ l) (I₂ l) k) :=
  Pi.basis fun l ↦ Matrix.stdBasis k (I₂ l) (I₂ l)

/-- Evaluating `piMatrixBasis` at `⟨l, i, j⟩` returns `Pi.single l (Matrix.single i j 1)`. -/
@[simp]
theorem piMatrixBasis_apply {k : Type*} [Semiring k]
    {I₁ : Type*} (I₂ : I₁ → Type*) [Fintype I₁] [∀ l, Fintype (I₂ l)]
    [DecidableEq I₁] [∀ l, DecidableEq (I₂ l)] (p : (l : I₁) × I₂ l × I₂ l) :
    piMatrixBasis (k := k) I₂ p = Pi.single p.1 (Matrix.single p.2.1 p.2.2 1) := by
  rcases p with ⟨l, i, j⟩
  simp [piMatrixBasis, Matrix.stdBasis_eq_single]

/-- Matrix-unit Wedderburn decomposition: any algebra $A$ over a field $k$ with a basis satisfying
the matrix unit multiplication rules is $k$-algebra isomorphic to
$\bigoplus_{l \in I_1} \mathcal{M}_{I_2(l)}(k)$. -/
noncomputable def algEquivOfMatrixUnitBasis {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {I₁ : Type*} {I₂ : I₁ → Type*} [Fintype I₁] [∀ l, Fintype (I₂ l)]
    [DecidableEq I₁] [∀ l, DecidableEq (I₂ l)]
    (b : Module.Basis ((l : I₁) × I₂ l × I₂ l) k A)
    (hb : SatisfiesMatrixUnitRules b) :
    A ≃ₐ[k] ∀ l : I₁, Matrix (I₂ l) (I₂ l) k := by
  let eLin : A ≃ₗ[k] ∀ l : I₁, Matrix (I₂ l) (I₂ l) k :=
    b.equiv (piMatrixBasis (k := k) I₂) (Equiv.refl _)
  have he (μ : I₁) (r s : I₂ μ) :
      eLin (b ⟨μ, r, s⟩) = Pi.single μ (Matrix.single r s (1 : k)) := by
    simp [eLin]
  refine AlgEquiv.ofLinearEquiv eLin ?_ ?_
  · rw [one_eq_sum_diag_of_matrixUnitBasis b hb]
    simp_rw [map_sum, he]
    refine funext fun l ↦ ?_
    rw [Pi.one_apply, Finset.sum_apply, Finset.sum_eq_single l]
    · rw [Finset.sum_apply]
      simp_rw [Pi.single_eq_same]
      ext i j
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i] <;> simp
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp only [ite_and, ite_eq_right_iff, one_ne_zero, imp_false]
        intro hir hrj; exact hij (hir.symm.trans hrj)
    · intro μ _ hμ
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun r _ ↦ Pi.single_eq_of_ne (Ne.symm hμ) _
    · simp
  · intro x y
    have hx : x = ∑ p, b.repr x p • b p := (b.sum_repr x).symm
    have hy : y = ∑ q, b.repr y q • b q := (b.sum_repr y).symm
    conv_lhs => rw [hx, hy, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_sum, map_smul]
    conv_rhs => rw [hx, hy, map_sum, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    refine Finset.sum_congr rfl fun ⟨l, i₁, i₂⟩ _ ↦
      Finset.sum_congr rfl fun ⟨μ, i₃, i₄⟩ _ ↦ ?_
    congr 2
    simp only [he]
    by_cases hlm : l = μ
    · subst hlm
      by_cases hi : i₂ = i₃
      · subst hi
        rw [hb.1 l i₁ i₂ i₄, he, ← Pi.single_mul, Matrix.single_mul_single_same, mul_one]
      · rw [hb.2.1 l i₁ i₂ i₃ i₄ hi, map_zero, ← Pi.single_mul,
          Matrix.single_mul_single_of_ne _ _ _ _ hi, Pi.single_zero]
    · rw [hb.2.2 l μ i₁ i₂ i₃ i₄ hlm, map_zero, ← Pi.single_mul_left,
        Pi.single_eq_of_ne hlm, mul_zero, Pi.single_zero]

/-- Evaluating `algEquivOfMatrixUnitBasis` at a matrix unit $b_{l, i, j}$. -/
@[simp]
theorem algEquivOfMatrixUnitBasis_apply {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {I₁ : Type*} {I₂ : I₁ → Type*} [Fintype I₁] [∀ l, Fintype (I₂ l)]
    [DecidableEq I₁] [∀ l, DecidableEq (I₂ l)]
    (b : Module.Basis ((l : I₁) × I₂ l × I₂ l) k A) (hb : SatisfiesMatrixUnitRules b)
    (l : I₁) (i j : I₂ l) :
    algEquivOfMatrixUnitBasis b hb (b ⟨l, i, j⟩) = Pi.single l (Matrix.single i j 1) := by
  change (b.equiv (piMatrixBasis (k := k) I₂) (Equiv.refl _)) (b ⟨l, i, j⟩) = _
  simp

/-- Finite-index form of the matrix-unit Wedderburn decomposition:
$A \cong \bigoplus_{l \in I_1} \mathcal{M}_{\lvert I_2(l) \rvert}(k)$. -/
noncomputable def algEquivOfMatrixUnitBasis_fin {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {I₁ : Type*} {I₂ : I₁ → Type*} [Fintype I₁] [∀ l, Fintype (I₂ l)]
    [DecidableEq I₁] [∀ l, DecidableEq (I₂ l)]
    (b : Module.Basis ((l : I₁) × I₂ l × I₂ l) k A)
    (hb : SatisfiesMatrixUnitRules b) :
    A ≃ₐ[k]
      ∀ l : I₁, Matrix (Fin (Fintype.card (I₂ l))) (Fin (Fintype.card (I₂ l))) k :=
  (algEquivOfMatrixUnitBasis b hb).trans
    (AlgEquiv.piCongrRight fun l ↦ Matrix.reindexAlgEquiv k k (Fintype.equivFin (I₂ l)))

private instance instIsSemisimpleRingPiMatrix (k : Type*) [Field k]
    {I₁ : Type*} (I₂ : I₁ → Type*) [Finite I₁] [∀ l, Fintype (I₂ l)]
    [∀ l, DecidableEq (I₂ l)] :
    IsSemisimpleRing (∀ l : I₁, Matrix (I₂ l) (I₂ l) k) := by
  classical
  let e : (∀ l : I₁, Matrix (I₂ l) (I₂ l) k) ≃+*
      ∀ l : {l : I₁ // Nonempty (I₂ l)}, Matrix (I₂ l.1) (I₂ l.1) k :=
    { toFun f l := f l.1
      invFun g l := if h : Nonempty (I₂ l) then g ⟨l, h⟩ else 0
      left_inv f := by
        ext l i j
        have h : Nonempty (I₂ l) := ⟨i⟩
        simp [h]
      right_inv g := by
        ext ⟨l, h⟩ i j
        simp [h]
      map_mul' f g := rfl
      map_add' f g := rfl }
  have (l : {l : I₁ // Nonempty (I₂ l)}) : Nonempty (I₂ l.1) := l.2
  have (l : {l : I₁ // Nonempty (I₂ l)}) : IsSimpleRing (Matrix (I₂ l.1) (I₂ l.1) k) :=
    inferInstance
  have (l : {l : I₁ // Nonempty (I₂ l)}) : IsArtinianRing (Matrix (I₂ l.1) (I₂ l.1) k) :=
    IsArtinianRing.of_finite k _
  have (l : {l : I₁ // Nonempty (I₂ l)}) : IsSemisimpleRing (Matrix (I₂ l.1) (I₂ l.1) k) :=
    IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr inferInstance
  exact e.symm.isSemisimpleRing

/-- Any algebra admitting a matrix unit basis over a field $k$ is semisimple. -/
theorem isSemisimpleRing_of_matrixUnitBasis {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {I₁ : Type*} {I₂ : I₁ → Type*} [Finite I₁] [∀ l, Finite (I₂ l)]
    (b : Module.Basis ((l : I₁) × I₂ l × I₂ l) k A)
    (hb : SatisfiesMatrixUnitRules b) :
    IsSemisimpleRing A := by
  have := Fintype.ofFinite I₁
  have (l : I₁) := Fintype.ofFinite (I₂ l)
  classical
  exact (algEquivOfMatrixUnitBasis b hb).symm.toRingEquiv.isSemisimpleRing

/-- Dimension formula for an algebra with a matrix unit basis:
$\dim_k A = \sum_{l \in I_1} \lvert I_2(l) \rvert^2$. -/
theorem finrank_of_matrixUnitBasis {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {I₁ : Type*} {I₂ : I₁ → Type*} [Fintype I₁] [∀ l, Fintype (I₂ l)]
    (b : Module.Basis ((l : I₁) × I₂ l × I₂ l) k A) :
    Module.finrank k A = ∑ l : I₁, Fintype.card (I₂ l) ^ 2 := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.card_prod, sq]

/-- The matrix unit $e_{T_1, T_2}^\alpha \in \mathbb{C}\mathcal{I}_n$ corresponding to a pair
$(T_1, T_2)$ of standard immaculate tableaux of the same shape $\alpha \vDash n$. -/
noncomputable def immaculateMatrixUnit {n : ℕ} (p : SITPair n) : ImmaculateAlgebra n :=
  Pi.single p.1 (Matrix.single p.2.1 p.2.2 1)

/-- Definitional unfolding of `immaculateMatrixUnit`. -/
theorem immaculateMatrixUnit_def {n : ℕ} (p : SITPair n) :
    immaculateMatrixUnit p = Pi.single p.1 (Matrix.single p.2.1 p.2.2 1) :=
  rfl

/-- Evaluating `immaculateMatrixUnit` on block $\beta$. -/
@[simp]
theorem immaculateMatrixUnit_apply {n : ℕ} (p : SITPair n) (β : Composition n) :
    immaculateMatrixUnit p β =
      if h : p.1 = β then h ▸ Matrix.single p.2.1 p.2.2 1 else 0 := by
  by_cases h : p.1 = β
  · subst h; simp [immaculateMatrixUnit]
  · simp [immaculateMatrixUnit, h]

/-- Every matrix unit $e_{T_1, T_2}^\alpha \in \mathbb{C}\mathcal{I}_n$ is nonzero. -/
theorem immaculateMatrixUnit_ne_zero {n : ℕ} (p : SITPair n) :
    immaculateMatrixUnit p ≠ 0 := by
  intro h
  have h1 : (immaculateMatrixUnit p p.1) p.2.1 p.2.2 = (1 : ℂ) := by
    simp [immaculateMatrixUnit]
  have h0 : (immaculateMatrixUnit p p.1) p.2.1 p.2.2 = 0 := by
    rw [h]; rfl
  exact one_ne_zero (h1.symm.trans h0)

/-- The family $\{e_{T_1, T_2}^\alpha\}$ forms a $\mathbb{C}$-basis of
$\mathbb{C}\mathcal{I}_n$. -/
noncomputable def immaculateMatrixUnitBasis (n : ℕ) :
    Module.Basis (SITPair n) ℂ (ImmaculateAlgebra n) :=
  piMatrixBasis (k := ℂ) (fun α : Composition n ↦ StandardImmaculateTableau α)

/-- Evaluating `immaculateMatrixUnitBasis` returns `immaculateMatrixUnit`. -/
@[simp]
theorem immaculateMatrixUnitBasis_apply (n : ℕ) (p : SITPair n) :
    immaculateMatrixUnitBasis n p = immaculateMatrixUnit p := by
  simp [immaculateMatrixUnitBasis, immaculateMatrixUnit]

/-- The basis $\{e_{T_1, T_2}^\alpha\}$ of $\mathbb{C}\mathcal{I}_n$ satisfies the matrix unit
multiplication rules. -/
theorem satisfiesMatrixUnitRules_immaculateMatrixUnit (n : ℕ) :
    SatisfiesMatrixUnitRules (immaculateMatrixUnit (n := n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α T₁ T₂ T₄
    rw [immaculateMatrixUnit_def, immaculateMatrixUnit_def, immaculateMatrixUnit_def,
      ← Pi.single_mul, Matrix.single_mul_single_same, mul_one]
  · intro α T₁ T₂ T₃ T₄ hne
    rw [immaculateMatrixUnit_def, immaculateMatrixUnit_def, ← Pi.single_mul,
      Matrix.single_mul_single_of_ne _ _ _ _ hne, Pi.single_zero]
  · intro α β T₁ T₂ T₃ T₄ hne
    rw [immaculateMatrixUnit_def, immaculateMatrixUnit_def, ← Pi.single_mul_left,
      Pi.single_eq_of_ne hne, mul_zero, Pi.single_zero]

/-- The immaculate algebra $\mathbb{C}\mathcal{I}_n$ is semisimple for every $n$. -/
scoped instance instIsSemisimpleRingImmaculateAlgebra (n : ℕ) :
    IsSemisimpleRing (ImmaculateAlgebra n) :=
  instIsSemisimpleRingPiMatrix ℂ fun α : Composition n ↦ StandardImmaculateTableau α

/-- The immaculate algebra $\mathbb{C}\mathcal{I}_n$ is finite-dimensional over $\mathbb{C}$ for
every $n$. -/
scoped instance instFiniteDimensionalImmaculateAlgebra (n : ℕ) :
    FiniteDimensional ℂ (ImmaculateAlgebra n) :=
  Module.Finite.of_basis (immaculateMatrixUnitBasis n)

/-- The immaculate algebra $\mathbb{C}\mathcal{I}_n$ is nontrivial for every $n$. -/
scoped instance instNontrivialImmaculateAlgebra (n : ℕ) : Nontrivial (ImmaculateAlgebra n) := by
  let α := Composition.ones n
  let T := StandardImmaculateTableau.source α
  refine ⟨⟨immaculateMatrixUnit ⟨α, T, T⟩, 0, fun h ↦ ?_⟩⟩
  have h1 : (immaculateMatrixUnit ⟨α, T, T⟩ α) T T = (1 : ℂ) := by simp [immaculateMatrixUnit]
  have h0 : (immaculateMatrixUnit ⟨α, T, T⟩ α) T T = 0 := by rw [h]; rfl
  exact one_ne_zero (h1.symm.trans h0)

/-- Dimension of the immaculate algebra:
$\dim_{\mathbb{C}} \mathbb{C}\mathcal{I}_n = \sum_{\alpha \vDash n} (g^\alpha)^2$. -/
theorem finrank_immaculateAlgebra (n : ℕ) :
    Module.finrank ℂ (ImmaculateAlgebra n) = ∑ α : Composition n, immaculateCount α ^ 2 := by
  rw [finrank_of_matrixUnitBasis (immaculateMatrixUnitBasis n)]
  rfl

/-- Connection between $\dim_{\mathbb{C}} \mathbb{C}\mathcal{I}_n$ and
$\lvert \mathcal{B}_n \rvert$. -/
theorem finrank_immaculateAlgebra_eq_card_sitPair (n : ℕ) :
    Module.finrank ℂ (ImmaculateAlgebra n) = Fintype.card (SITPair n) := by
  rw [finrank_immaculateAlgebra, card_sitPair]

/-- The sum of diagonal matrix units over all shapes and tableaux equals $1$ in
$\mathbb{C}\mathcal{I}_n$. -/
theorem one_immaculateAlgebra_eq_sum (n : ℕ) :
    (1 : ImmaculateAlgebra n) =
      ∑ α : Composition n, ∑ T : StandardImmaculateTableau α,
        immaculateMatrixUnit ⟨α, T, T⟩ := by
  have hb : SatisfiesMatrixUnitRules (immaculateMatrixUnitBasis n) := by
    simpa only [SatisfiesMatrixUnitRules, immaculateMatrixUnitBasis_apply] using
      satisfiesMatrixUnitRules_immaculateMatrixUnit n
  simpa only [immaculateMatrixUnitBasis_apply] using
    one_eq_sum_diag_of_matrixUnitBasis (immaculateMatrixUnitBasis n) hb

end ImmaculateAlgebra

/-! ### Recursive sequences $a(n)$ and $b(n)$ -/

section Sequences

/-- The integer sequence $a(n)$ (OEIS A101514), defined recursively by $a(0) = 1$ and
$a(n) = \sum_{k=0}^{n-1} \binom{n-1}{k}^2 a(k)$ for $n \ge 1$. -/
def aSeq : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), (Nat.choose n k.1) ^ 2 * aSeq k.1
termination_by n => n

/-- Base case $a(0) = 1$. -/
@[simp]
theorem aSeq_zero : aSeq 0 = 1 := by
  rw [aSeq]

/-- Successor recurrence $a(n + 1) = \sum_{k=0}^{n} \binom{n}{k}^2 a(k)$. -/
theorem aSeq_succ (n : ℕ) :
    aSeq (n + 1) = ∑ k ∈ range (n + 1), (Nat.choose n k) ^ 2 * aSeq k := by
  rw [aSeq, Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose n k) ^ 2 * aSeq k)]

/-- Positivity-indexed recurrence $a(n) = \sum_{k=0}^{n-1} \binom{n-1}{k}^2 a(k)$ for $n > 0$. -/
theorem aSeq_pos_eq {n : ℕ} (hn : 0 < n) :
    aSeq n = ∑ k ∈ range n, (Nat.choose (n - 1) k) ^ 2 * aSeq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact aSeq_succ m

/-- Exact initial values $(a(0), \dots, a(10)) =
(1, 1, 2, 7, 35, 236, 2037, 21695, 277966, 4198635, 73558135)$. -/
theorem aSeq_values :
    [aSeq 0, aSeq 1, aSeq 2, aSeq 3, aSeq 4, aSeq 5,
      aSeq 6, aSeq 7, aSeq 8, aSeq 9, aSeq 10] =
      [1, 1, 2, 7, 35, 236, 2037, 21695, 277966, 4198635, 73558135] := by
  have h0 : aSeq 0 = 1 := aSeq_zero
  have h1 : aSeq 1 = 1 := by rw [aSeq_succ, Finset.sum_range_one]; simp [h0]
  have h2 : aSeq 2 = 2 := by
    rw [aSeq_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp [h0, h1]
  have h3 : aSeq 3 = 7 := by
    rw [aSeq_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0, h1, h2]
  have h4 : aSeq 4 = 35 := by
    rw [aSeq_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3]
    norm_num [Nat.choose]
  have h5 : aSeq 5 = 236 := by
    rw [aSeq_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4]
    norm_num [Nat.choose]
  have h6 : aSeq 6 = 2037 := by
    rw [aSeq_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5]
    norm_num [Nat.choose]
  have h7 : aSeq 7 = 21695 := by
    rw [aSeq_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5, h6]
    norm_num [Nat.choose]
  have h8 : aSeq 8 = 277966 := by
    rw [aSeq_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5, h6,
      h7]
    norm_num [Nat.choose]
  have h9 : aSeq 9 = 4198635 := by
    rw [aSeq_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5, h6,
      h7, h8]
    norm_num [Nat.choose]
  have h10 : aSeq 10 = 73558135 := by
    rw [aSeq_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5, h6,
      h7, h8, h9]
    norm_num [Nat.choose]
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- The factorial recurrence $b(0) = 1$, $b(n) = \sum_{k=0}^{n-1} \frac{(n-1)!}{k!} b(k)$. -/
def bSeq : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), (Nat.factorial n / Nat.factorial k.1) * bSeq k.1
termination_by n => n

/-- Base case $b(0) = 1$. -/
@[simp]
theorem bSeq_zero : bSeq 0 = 1 := by
  rw [bSeq]

/-- Closed form $b(n) = n!$ for all $n$. -/
theorem bSeq_eq_factorial (n : ℕ) : bSeq n = Nat.factorial n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [bSeq, Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.factorial m / Nat.factorial k) * bSeq k)]
      have hterm : ∀ k ∈ range (m + 1),
          (Nat.factorial m / Nat.factorial k) * bSeq k = Nat.factorial m := by
        intro k hk
        rw [Finset.mem_range, Nat.lt_succ_iff] at hk
        rw [ih k (Nat.lt_succ_of_le hk), Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Nat.factorial_succ]

end Sequences

end Papers.arxiv_2507_02539
