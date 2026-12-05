module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Funani Sinethemba, Ndiweni Odilo, Nkonkobe
   Sithembele, "Higher Order r-Dowling polynomials", arXiv:2510.20684,
   https://arxiv.org/abs/2510.20684. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20684.GeneratingFunctions
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Combinatorial Models for Unfair Distributions

Combinatorial formalization of the ordered and unordered colored unfair ball-compartment
distribution models of Bényi--Nkonkobe--Shattuck in *Higher Order $r$-Dowling polynomials*
(`arXiv:2510.20684`), connecting finite ball-compartment distributions on `Fin n` to the
Hsu--Shiue generalized Stirling numbers `genStirling`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20684.ColoredUnfairDistribution`,
  `Papers.arxiv_2510_20684.UnfairDistribution`: `k`-block colored (`Fin x`) and uncolored
  (`x = 1`) unfair distributions on `Fin n` with `m`-compartment ordinary blocks, an
  `r`-compartment special cell, and step parameter `α`.
- `Papers.arxiv_2510_20684.OrderedUnfairDistribution`: ordered `k`-cell unfair distributions with
  explicit favorite-compartment choices in each ordinary cell.
- `Papers.arxiv_2510_20684.coloredUnfairDistributionEquivProd`,
  `Papers.arxiv_2510_20684.orderedUnfairDistributionEquiv`: canonical equivalences separating
  block colors, block orderings, and favorite-compartment choices from `UnfairDistribution`.
- `Papers.arxiv_2510_20684.unfairDistributionZeroEquiv`,
  `Papers.arxiv_2510_20684.unfairDistributionSuccSuccEquiv`: explicit base-case and triangular
  inductive bijections according to the placement of `Fin.last n`.
- `Papers.arxiv_2510_20684.card_unfairDistribution_succ`,
  `Papers.arxiv_2510_20684.cast_card_unfairDistribution_succ`,
  `Papers.arxiv_2510_20684.card_unfairDistribution`,
  `Papers.arxiv_2510_20684.card_coloredUnfairDistribution`,
  `Papers.arxiv_2510_20684.card_orderedUnfairDistribution`,
  `Papers.arxiv_2510_20684.card_orderedUnfairDistribution_nondeg`: recurrence and enumerations.
- `Papers.arxiv_2510_20684.coloredUnfairDistribution_m_zero_erratum_counterexample`: genuine
  counterexample at `(2, 1, 1, 1, 0, 0)` showing why `1 ≤ m ∨ α = 0` is required.

## Source correspondence

Source file: `Dowling.tex` (`arXiv:2510.20684`):
- Section 1 (`Dowling.tex:161-176`): `OrderedUnfairDistribution`,
  `orderedUnfairDistributionEquiv`, `card_orderedUnfairDistribution`.
- Section 2 (`\label{definition:2021}`, `Dowling.tex:293-310`): `ColoredUnfairDistribution`,
  `UnfairDistribution`, `coloredUnfairDistributionEquivProd`, `card_unfairDistribution`,
  `card_coloredUnfairDistribution`, `coloredUnfairDistribution_m_zero_erratum_counterexample`.
- Section 2 (`\label{UnfairD}`, `Dowling.tex:312-316`): `unfairDistributionSuccSuccEquiv`,
  `card_unfairDistribution_succ`, `cast_card_unfairDistribution_succ`.

## Formalization Notes

- `Dowling.tex:162` prints "$\alpha$ divides both $\gamma$ and $r$" for $\beta$ and $r$.
- Definition `\label{definition:2021}` (`Dowling.tex:300-310`) omits $m \ge 1$ (when $\alpha \ge 1$)
  stated in `\label{UnfairD}` and `\label{UnfairD2}`; at $(n, k, x, \alpha, m, r) = (2, 1, 1, 1, 0,
  0)$, $1 \mid 0$, yet `Fintype.card (ColoredUnfairDistribution 2 1 1 1 0 0) = 0` whereas
  `genStirling (1 : ℤ) 0 0 2 1 = -1` (`coloredUnfairDistribution_m_zero_erratum_counterexample`).
-/

public section

namespace Papers.arxiv_2510_20684

open Finset

/-! ### Canonical combinatorial models -/

/-- Colored unfair distributions of `Fin n` into `k` ordinary nonempty blocks (partitioning
`Finset.univ \ special`) and one special cell `special`. Each ball `b ∈ special` chooses an open
compartment in `Fin (r - #{a ∈ special | a < b} * α)`; each ordinary block receives a color in
`Fin x`, its smallest ball enters the favorite compartment, and each subsequent ball `b ∈ B`
chooses an open compartment in `Fin (m - #{a ∈ B | a < b} * α)`. -/
structure ColoredUnfairDistribution (n k x α m r : ℕ) where
  /-- The special cell of balls from `Fin n` (possibly empty). -/
  special : Finset (Fin n)
  /-- Set partition of the non-special balls into nonempty ordinary blocks. -/
  blocks : Finpartition (Finset.univ \ special)
  /-- Exact count of ordinary blocks. -/
  blocks_card : #blocks.parts = k
  /-- Independent color assignment in `Fin x` for each ordinary block. -/
  color : ∀ B ∈ blocks.parts, Fin x
  /-- Open-compartment choice for each ball in the special cell. -/
  specialChoice : ∀ b ∈ special, Fin (r - #(special.filter (· < b)) * α)
  /-- Open-compartment choice for each non-minimal ball in each ordinary block. -/
  ordinaryChoice : ∀ (B : Finset (Fin n)) (hB : B ∈ blocks.parts) (b : Fin n),
    b ∈ B → B.min' (blocks.nonempty_of_mem_parts hB) < b →
    Fin (m - #(B.filter (· < b)) * α)

/-- Extensionality for `ColoredUnfairDistribution`, comparing compartment indices as natural
numbers to avoid dependent `Fin.cast` transports. -/
@[ext]
theorem ColoredUnfairDistribution.ext {n k x α m r : ℕ}
    {d₁ d₂ : ColoredUnfairDistribution n k x α m r}
    (hsp : d₁.special = d₂.special) (hbl : d₁.blocks.parts = d₂.blocks.parts)
    (hcol : ∀ B (h₁ : B ∈ d₁.blocks.parts) (h₂ : B ∈ d₂.blocks.parts),
      d₁.color B h₁ = d₂.color B h₂)
    (hspc : ∀ b (h₁ : b ∈ d₁.special) (h₂ : b ∈ d₂.special),
      (d₁.specialChoice b h₁ : ℕ) = (d₂.specialChoice b h₂ : ℕ))
    (hord : ∀ B (hB₁ : B ∈ d₁.blocks.parts) (hB₂ : B ∈ d₂.blocks.parts) b (hb₁ : b ∈ B)
      (hb₂ : b ∈ B) (hm₁ : B.min' (d₁.blocks.nonempty_of_mem_parts hB₁) < b)
      (hm₂ : B.min' (d₂.blocks.nonempty_of_mem_parts hB₂) < b),
      (d₁.ordinaryChoice B hB₁ b hb₁ hm₁ : ℕ) = (d₂.ordinaryChoice B hB₂ b hb₂ hm₂ : ℕ)) :
    d₁ = d₂ := by
  rcases d₁ with ⟨sp₁, bl₁, hc₁, col₁, sc₁, oc₁⟩; rcases d₂ with ⟨sp₂, bl₂, hc₂, col₂, sc₂, oc₂⟩
  dsimp only at hsp hbl hcol hspc hord; subst hsp; obtain rfl : bl₁ = bl₂ := Finpartition.ext hbl
  have hcol_eq : col₁ = col₂ := funext fun B ↦ funext fun hB ↦ hcol B hB hB
  have hsc_eq : sc₁ = sc₂ := funext fun b ↦ funext fun hb ↦ Fin.ext (hspc b hb hb)
  have hoc_eq : oc₁ = oc₂ := funext fun B ↦ funext fun hB ↦ funext fun b ↦ funext fun hb ↦
    funext fun hm ↦ Fin.ext (hord B hB hB b hb hb hm hm)
  simp only [hcol_eq, hsc_eq, hoc_eq]

/-- Dependent-product representation of `ColoredUnfairDistribution` for finite enumeration. -/
def coloredUnfairDistributionSigmaEquiv (n k x α m r : ℕ) :
    ColoredUnfairDistribution n k x α m r ≃
      Σ (sp : Finset (Fin n)) (bl : {P : Finpartition (Finset.univ \ sp) // #P.parts = k}),
        (bl.1.parts → Fin x) × (∀ b : sp, Fin (r - #(sp.filter (· < b.1)) * α)) ×
        (∀ B : bl.1.parts, ∀ b : {b ∈ B.1 | B.1.min' (bl.1.nonempty_of_mem_parts B.2) < b},
          Fin (m - #(B.1.filter (· < b.1)) * α)) where
  toFun d := ⟨d.special, ⟨d.blocks, d.blocks_card⟩, (fun B ↦ d.color B.1 B.2),
    (fun b ↦ d.specialChoice b.1 b.2),
    (fun B b ↦ d.ordinaryChoice B.1 B.2 b.1 (Finset.mem_filter.mp b.2).1
      (Finset.mem_filter.mp b.2).2)⟩
  invFun p := { special := p.1, blocks := p.2.1.1, blocks_card := p.2.1.2
                color := fun B hB ↦ p.2.2.1 ⟨B, hB⟩
                specialChoice := fun b hb ↦ p.2.2.2.1 ⟨b, hb⟩
                ordinaryChoice := fun B hB b hb hm ↦
                  p.2.2.2.2 ⟨B, hB⟩ ⟨b, Finset.mem_filter.mpr ⟨hb, hm⟩⟩ }
  left_inv d := by ext <;> rfl
  right_inv p := by rcases p with ⟨sp, ⟨bl, hc⟩, col, sc, oc⟩; rfl

/-- Finite enumeration instance for `ColoredUnfairDistribution`. -/
instance instFintypeColoredUnfairDistribution (n k x α m r : ℕ) :
    Fintype (ColoredUnfairDistribution n k x α m r) :=
  Fintype.ofEquiv _ (coloredUnfairDistributionSigmaEquiv n k x α m r).symm

/-- Decidable equality instance for `ColoredUnfairDistribution`. -/
instance instDecidableEqColoredUnfairDistribution (n k x α m r : ℕ) :
    DecidableEq (ColoredUnfairDistribution n k x α m r) :=
  (coloredUnfairDistributionSigmaEquiv n k x α m r).decidableEq

/-- Uncolored unfair distributions (`x = 1`), enumerating `genStirling (α : ℤ) m r n k`. -/
abbrev UnfairDistribution (n k α m r : ℕ) : Type := ColoredUnfairDistribution n k 1 α m r

/-- Unfolding identity for `UnfairDistribution`. -/
theorem UnfairDistribution_def (n k α m r : ℕ) :
    UnfairDistribution n k α m r = ColoredUnfairDistribution n k 1 α m r := rfl

/-- Ordered unfair distributions of `Fin n` into `k` labelled nonempty ordinary cells and one
special cell. Every ball (including the minimal ball in each ordinary cell) chooses an open
compartment in `Fin (β - #{a ∈ cell i | a < b} * α)`; when `α = 0`, each compartment has unlimited
capacity (`β` choices per ball). -/
structure OrderedUnfairDistribution (n k α β r : ℕ) where
  /-- The special cell of balls from `Fin n` (possibly empty). -/
  special : Finset (Fin n)
  /-- The `k` labelled ordinary cells. -/
  cell : Fin k → Finset (Fin n)
  /-- Each ordinary cell is nonempty. -/
  cell_nonempty : ∀ i : Fin k, (cell i).Nonempty
  /-- Distinct ordinary cells are pairwise disjoint. -/
  cell_pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (cell i) (cell j)
  /-- The ordinary cells partition `Finset.univ \ special`. -/
  biUnion_cell : Finset.univ.biUnion cell = Finset.univ \ special
  /-- Open-compartment choice for each ball in the special cell. -/
  specialChoice : ∀ b ∈ special, Fin (r - #(special.filter (· < b)) * α)
  /-- Open-compartment choice for each ball (including the first) in each ordinary cell. -/
  cellChoice : ∀ (i : Fin k) (b : Fin n), b ∈ cell i → Fin (β - #((cell i).filter (· < b)) * α)

/-- Extensionality for `OrderedUnfairDistribution`. -/
@[ext]
theorem OrderedUnfairDistribution.ext {n k α β r : ℕ}
    {d₁ d₂ : OrderedUnfairDistribution n k α β r}
    (hsp : d₁.special = d₂.special) (hcell : ∀ i : Fin k, d₁.cell i = d₂.cell i)
    (hspc : ∀ b (h₁ : b ∈ d₁.special) (h₂ : b ∈ d₂.special),
      (d₁.specialChoice b h₁ : ℕ) = (d₂.specialChoice b h₂ : ℕ))
    (hcc : ∀ (i : Fin k) (b : Fin n) (h₁ : b ∈ d₁.cell i) (h₂ : b ∈ d₂.cell i),
      (d₁.cellChoice i b h₁ : ℕ) = (d₂.cellChoice i b h₂ : ℕ)) :
    d₁ = d₂ := by
  rcases d₁ with ⟨sp₁, c₁, hne₁, hdisj₁, hbu₁, sc₁, cc₁⟩
  rcases d₂ with ⟨sp₂, c₂, hne₂, hdisj₂, hbu₂, sc₂, cc₂⟩
  dsimp only at hsp hcell hspc hcc; subst hsp; obtain rfl : c₁ = c₂ := funext hcell
  have hsc_eq : sc₁ = sc₂ := funext fun b ↦ funext fun hb ↦ Fin.ext (hspc b hb hb)
  have hcc_eq : cc₁ = cc₂ := funext fun i ↦ funext fun b ↦ funext fun hb ↦ Fin.ext (hcc i b hb hb)
  simp only [hsc_eq, hcc_eq]

/-! ### Finset filters, congruence helpers, and canonical block ordering -/

private lemma ordinaryChoice_val_congr {n k x α m r : ℕ}
    (d : ColoredUnfairDistribution n k x α m r) {B₁ B₂ : Finset (Fin n)} (hB : B₁ = B₂)
    (hB₁ : B₁ ∈ d.blocks.parts) (hB₂ : B₂ ∈ d.blocks.parts)
    {b₁ b₂ : Fin n} (hb : b₁ = b₂) (hb₁ : b₁ ∈ B₁) (hb₂ : b₂ ∈ B₂)
    (hm₁ : B₁.min' (d.blocks.nonempty_of_mem_parts hB₁) < b₁)
    (hm₂ : B₂.min' (d.blocks.nonempty_of_mem_parts hB₂) < b₂) :
    (d.ordinaryChoice B₁ hB₁ b₁ hb₁ hm₁ : ℕ) = (d.ordinaryChoice B₂ hB₂ b₂ hb₂ hm₂ : ℕ) := by
  subst hB; subst hb; rfl

private lemma unfair_ext {n k α m r : ℕ} {d₁ d₂ : UnfairDistribution n k α m r}
    (hsp : d₁.special = d₂.special) (hbl : d₁.blocks.parts = d₂.blocks.parts)
    (hspc : ∀ b (h₁ : b ∈ d₁.special) (h₂ : b ∈ d₂.special),
      (d₁.specialChoice b h₁ : ℕ) = (d₂.specialChoice b h₂ : ℕ))
    (hord : ∀ B (hB₁ : B ∈ d₁.blocks.parts) (hB₂ : B ∈ d₂.blocks.parts) b (hb₁ : b ∈ B)
      (hb₂ : b ∈ B) (hm₁ : B.min' (d₁.blocks.nonempty_of_mem_parts hB₁) < b)
      (hm₂ : B.min' (d₂.blocks.nonempty_of_mem_parts hB₂) < b),
      (d₁.ordinaryChoice B hB₁ b hb₁ hm₁ : ℕ) = (d₂.ordinaryChoice B hB₂ b hb₂ hm₂ : ℕ)) :
    d₁ = d₂ :=
  ColoredUnfairDistribution.ext hsp hbl (fun _ _ _ ↦ Subsingleton.elim _ _) hspc hord

private lemma card_filter_lt_univ {n : ℕ} (b : Fin n) :
    #((Finset.univ : Finset (Fin n)).filter (· < b)) = b.1 := by
  have h : (Finset.univ : Finset (Fin n)).filter (· < b) = Finset.Iio b := by ext; simp
  rw [h, Fin.card_Iio]
private lemma card_filter_lt_eq_zero_of_min' {γ : Type*} [LinearOrder γ] {s : Finset γ}
    (hs : s.Nonempty) : #(s.filter (· < s.min' hs)) = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a ha ↦ not_lt_of_ge (s.min'_le a ha))
private lemma card_filter_lt_eq_erase_card {γ : Type*} [LinearOrder γ] {s : Finset γ}
    (hs : s.Nonempty) : #(s.filter (· < s.max' hs)) = #s - 1 := by
  have hfilt : s.filter (· < s.max' hs) = s.erase (s.max' hs) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨ha, hlt⟩ ↦ ⟨ne_of_lt hlt, ha⟩,
      fun ⟨hne, ha⟩ ↦ ⟨ha, lt_of_le_of_ne (s.le_max' a ha) hne⟩⟩
  rw [hfilt, Finset.card_erase_of_mem (s.max'_mem hs)]

private lemma cast_prod_sub_mul_eq_degenerateDescFactorial {α x : ℕ}
    (hdiv : α ≠ 0 → α ∣ x) (N : ℕ) :
    ((∏ i ∈ Finset.range N, (x - i * α) : ℕ) : ℤ) =
      degenerateDescFactorial (α : ℤ) (x : ℤ) N := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [degenerateDescFactorial_def]
  · obtain ⟨q, hq⟩ := exists_eq_mul_left_of_dvd (hdiv hα)
    rcases le_or_gt N q with hNq | hqN
    · rw [degenerateDescFactorial_def, Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Nat.cast_sub (hq ▸ Nat.mul_le_mul_right α (le_trans (Finset.mem_range.mp hi).le hNq)),
        Nat.cast_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hqN) (by rw [hq, Nat.sub_self]), Nat.cast_zero,
        degenerateDescFactorial_def, Finset.prod_eq_zero (Finset.mem_range.mpr hqN)]
      have hxZ : (x : ℤ) = (q : ℤ) * (α : ℤ) := by exact_mod_cast hq
      rw [hxZ, sub_self]

private def minOfPart {n : ℕ} {s : Finset (Fin n)} (P : Finpartition s) (B : P.parts) : Fin n :=
  B.1.min' (P.nonempty_of_mem_parts B.2)
private lemma minOfPart_injective {n : ℕ} {s : Finset (Fin n)} (P : Finpartition s) :
    Function.Injective (minOfPart P) := fun B₁ B₂ h ↦ Subtype.ext <| by
  dsimp only [minOfPart] at h
  exact P.eq_of_mem_parts B₁.2 B₂.2 (Finset.min'_mem B₁.1 (P.nonempty_of_mem_parts B₁.2))
    (h ▸ Finset.min'_mem B₂.1 (P.nonempty_of_mem_parts B₂.2))

private def blockOrderEquiv {n k : ℕ} {s : Finset (Fin n)}
    (P : Finpartition s) (hcard : #P.parts = k) : Fin k ≃ P.parts := by
  let mins : Finset (Fin n) := P.parts.attach.image (minOfPart P)
  have hmins : #mins = k := by
    rw [Finset.card_image_of_injective _ (minOfPart_injective P), Finset.card_attach, hcard]
  refine (mins.orderIsoOfFin hmins).toEquiv.trans
    ({ toFun := fun B ↦ ⟨minOfPart P B, Finset.mem_image_of_mem _ (Finset.mem_attach _ B)⟩
       invFun := fun x ↦ ⟨P.part x.1, by
         obtain ⟨B, -, hBx⟩ := Finset.mem_image.mp x.2; rw [← hBx]
         exact P.part_mem.mpr (P.le B.2 (Finset.min'_mem B.1 (P.nonempty_of_mem_parts B.2)))⟩
       left_inv := fun B ↦
         Subtype.ext (P.part_eq_of_mem B.2 (Finset.min'_mem B.1 (P.nonempty_of_mem_parts B.2)))
       right_inv := fun x ↦ Subtype.ext (by
         obtain ⟨B, -, hBx⟩ := Finset.mem_image.mp x.2
         have hpart : P.part x.1 = B.1 := hBx ▸
           P.part_eq_of_mem B.2 (Finset.min'_mem B.1 (P.nonempty_of_mem_parts B.2))
         dsimp only [minOfPart]; simp_rw [hpart]; exact hBx) } : P.parts ≃ mins).symm

/-- Canonical equivalence decomposing a colored unfair distribution into a `k`-tuple of block
colors (ordered by block minimum) and an uncolored `UnfairDistribution`. -/
def coloredUnfairDistributionEquivProd (n k x α m r : ℕ) :
    ColoredUnfairDistribution n k x α m r ≃ (Fin k → Fin x) × UnfairDistribution n k α m r where
  toFun d := (fun i ↦ d.color _ (blockOrderEquiv d.blocks d.blocks_card i).2,
    { special := d.special, blocks := d.blocks, blocks_card := d.blocks_card, color := fun _ _ ↦ 0
      specialChoice := d.specialChoice, ordinaryChoice := d.ordinaryChoice })
  invFun p := { special := p.2.special, blocks := p.2.blocks, blocks_card := p.2.blocks_card
                color := fun B hB ↦ p.1 ((blockOrderEquiv p.2.blocks p.2.blocks_card).symm ⟨B, hB⟩)
                specialChoice := p.2.specialChoice, ordinaryChoice := p.2.ordinaryChoice }
  left_inv d := by ext <;> simp
  right_inv := fun ⟨c, u⟩ ↦ Prod.ext
    (funext fun i ↦ congrArg c ((blockOrderEquiv u.blocks u.blocks_card).symm_apply_apply i))
    (by ext <;> simp)

/-- Cardinality relation between colored and uncolored unfair distributions:
$|U_x(n, k; \alpha, m, r)| = x^k |U(n, k; \alpha, m, r)|$. -/
theorem card_coloredUnfairDistribution_eq (n k x α m r : ℕ) :
    Fintype.card (ColoredUnfairDistribution n k x α m r) =
      x ^ k * Fintype.card (UnfairDistribution n k α m r) := by
  rw [Fintype.card_congr (coloredUnfairDistributionEquivProd n k x α m r), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma cell_injective_of_ordered {n k α β r : ℕ}
    (d : OrderedUnfairDistribution n k α β r) : Function.Injective d.cell := fun i j hij ↦ by
  by_contra hne; obtain ⟨a, ha⟩ := d.cell_nonempty i
  exact (Finset.disjoint_left.mp (d.cell_pairwiseDisjoint hne) ha (hij ▸ ha)).elim

private def orderedBlocks {n k α β r : ℕ}
    (d : OrderedUnfairDistribution n k α β r) : Finpartition (Finset.univ \ d.special) where
  parts := Finset.univ.image d.cell
  supIndep := Set.PairwiseDisjoint.supIndep fun A hA B hB hne ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    exact d.cell_pairwiseDisjoint fun hij ↦ hne (congrArg d.cell hij)
  sup_parts := by
    rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion]; exact d.biUnion_cell
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨i, -, hemp⟩
    exact (d.cell_nonempty i).ne_empty hemp

private lemma orderedBlocks_card {n k α β r : ℕ}
    (d : OrderedUnfairDistribution n k α β r) : #(orderedBlocks d).parts = k := by
  dsimp only [orderedBlocks]; rw [Finset.card_image_of_injective _ (cell_injective_of_ordered d),
    Finset.card_univ, Fintype.card_fin]
private noncomputable def orderedCellEquiv {n k α β r : ℕ}
    (d : OrderedUnfairDistribution n k α β r) : Fin k ≃ (orderedBlocks d).parts where
  toFun i := ⟨d.cell i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  invFun B := (Finset.mem_image.mp B.2).choose
  left_inv i := cell_injective_of_ordered d
    (Finset.mem_image.mp (Finset.mem_image_of_mem _ (Finset.mem_univ i))).choose_spec.2
  right_inv B := Subtype.ext (Finset.mem_image.mp B.2).choose_spec.2

private noncomputable def orderedToFun {n k α β r : ℕ} (d : OrderedUnfairDistribution n k α β r) :
    Equiv.Perm (Fin k) × (Fin k → Fin β) × UnfairDistribution n k α β r :=
  ((orderedCellEquiv d).trans (blockOrderEquiv (orderedBlocks d) (orderedBlocks_card d)).symm,
    fun i ↦ Fin.cast
      (by rw [card_filter_lt_eq_zero_of_min' (d.cell_nonempty i), zero_mul, Nat.sub_zero])
      (d.cellChoice i ((d.cell i).min' (d.cell_nonempty i))
        (Finset.min'_mem _ (d.cell_nonempty i))),
    { special := d.special, blocks := orderedBlocks d, blocks_card := orderedBlocks_card d
      color := fun _ _ ↦ 0, specialChoice := d.specialChoice
      ordinaryChoice := fun B hB b hb _ ↦
        let i := (orderedCellEquiv d).symm ⟨B, hB⟩
        have hBi : d.cell i = B :=
          congrArg Subtype.val ((orderedCellEquiv d).apply_symm_apply ⟨B, hB⟩)
        Fin.cast (by rw [hBi]) (d.cellChoice i b (hBi.symm ▸ hb)) })

private def orderedInvFun {n k α β r : ℕ}
    (p : Equiv.Perm (Fin k) × (Fin k → Fin β) × UnfairDistribution n k α β r) :
    OrderedUnfairDistribution n k α β r :=
  let e := blockOrderEquiv p.2.2.blocks p.2.2.blocks_card
  { special := p.2.2.special, cell := fun i ↦ (e (p.1 i)).1
    cell_nonempty := fun i ↦ p.2.2.blocks.nonempty_of_mem_parts (e (p.1 i)).2
    cell_pairwiseDisjoint := fun i j hij ↦ p.2.2.blocks.disjoint (e (p.1 i)).2 (e (p.1 j)).2
      fun heq ↦ hij (p.1.injective (e.injective (Subtype.ext heq)))
    biUnion_cell := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hx⟩ ↦ p.2.2.blocks.le (e (p.1 i)).2 hx, fun hx ↦ ?_⟩
      obtain ⟨B, hB, hxB⟩ := p.2.2.blocks.exists_mem hx
      exact ⟨p.1.symm (e.symm ⟨B, hB⟩), by simpa only [Equiv.apply_symm_apply] using hxB⟩
    specialChoice := p.2.2.specialChoice
    cellChoice := fun i b hb ↦
      let B := (e (p.1 i)).1; have hB : B ∈ p.2.2.blocks.parts := (e (p.1 i)).2
      if hlt : B.min' (p.2.2.blocks.nonempty_of_mem_parts hB) < b then
        p.2.2.ordinaryChoice B hB b hb hlt
      else
        have heq := le_antisymm (not_lt.mp hlt) (B.min'_le b hb)
        Fin.cast (by rw [heq, card_filter_lt_eq_zero_of_min', zero_mul, Nat.sub_zero]) (p.2.1 i) }
private lemma orderedInvFun_orderedToFun_cell {n k α β r : ℕ}
    (d : OrderedUnfairDistribution n k α β r) (i : Fin k) :
    (orderedInvFun (orderedToFun d)).cell i = d.cell i := by
  dsimp only [orderedInvFun, orderedToFun]; rw [Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
private lemma orderedToFun_fav {n k α β r : ℕ} (d : OrderedUnfairDistribution n k α β r)
    (i : Fin k) : ((orderedToFun d).2.1 i : ℕ) = (d.cellChoice i
      ((d.cell i).min' (d.cell_nonempty i)) (Finset.min'_mem _ (d.cell_nonempty i)) : ℕ) := by
  dsimp only [orderedToFun]; rw [Fin.val_cast]
private lemma orderedToFun_oc {n k α β r : ℕ} (d : OrderedUnfairDistribution n k α β r)
    (B : Finset (Fin n)) (hB : B ∈ (orderedToFun d).2.2.blocks.parts) (b : Fin n) (hb : b ∈ B)
    (hm : B.min' ((orderedToFun d).2.2.blocks.nonempty_of_mem_parts hB) < b)
    (i : Fin k) (hi : d.cell i = B) (hb' : b ∈ d.cell i) :
    ((orderedToFun d).2.2.ordinaryChoice B hB b hb hm : ℕ) = (d.cellChoice i b hb' : ℕ) := by
  dsimp only [orderedToFun]; rw [Fin.val_cast]
  have hi_eq : (orderedCellEquiv d).symm ⟨B, hB⟩ = i :=
    (orderedCellEquiv d).symm_apply_eq.mpr (Subtype.ext hi.symm)
  exact (by rintro _ rfl _; rfl : ∀ (i' : Fin k) (_ : i' = i) (hb₁ : b ∈ d.cell i'),
    (d.cellChoice i' b hb₁ : ℕ) = (d.cellChoice i b hb' : ℕ)) _ hi_eq _

/-- Canonical equivalence between `OrderedUnfairDistribution n k α β r` and
`Equiv.Perm (Fin k) × (Fin k → Fin β) × UnfairDistribution n k α β r`, witnessing that ordering
the `k` ordinary blocks (`k!` ways) and assigning favorite compartments for each block's minimal
ball (`β ^ k` ways) accounts for the factor `β ^ k * k!`. -/
noncomputable def orderedUnfairDistributionEquiv (n k α β r : ℕ) :
    OrderedUnfairDistribution n k α β r ≃
      Equiv.Perm (Fin k) × (Fin k → Fin β) × UnfairDistribution n k α β r where
  toFun := orderedToFun
  invFun := orderedInvFun
  left_inv d := by
    refine OrderedUnfairDistribution.ext rfl (orderedInvFun_orderedToFun_cell d) (fun _ _ _ ↦ rfl)
      fun i b h₁ h₂ ↦ ?_
    set p := orderedToFun d
    have hB_eq : (blockOrderEquiv p.2.2.blocks p.2.2.blocks_card (p.1 i)).1 = d.cell i :=
      orderedInvFun_orderedToFun_cell d i
    change ((orderedInvFun p).cellChoice i b h₁ : ℕ) = _; dsimp only [orderedInvFun]
    split_ifs with hlt
    · exact orderedToFun_oc d _ _ b h₁ hlt i hB_eq.symm h₂
    · rw [Fin.val_cast, orderedToFun_fav]
      have hmin_eq : (blockOrderEquiv p.2.2.blocks p.2.2.blocks_card (p.1 i)).1.min'
          (p.2.2.blocks.nonempty_of_mem_parts
            (blockOrderEquiv p.2.2.blocks p.2.2.blocks_card (p.1 i)).2) =
          (d.cell i).min' ⟨b, h₂⟩ := by congr 1
      have hb_eq := le_antisymm ((d.cell i).min'_le b h₂) (hmin_eq ▸ not_lt.mp hlt)
      exact (by rintro _ _ rfl _ _; rfl :
        ∀ (x y : Fin n) (_ : x = y) (hx : x ∈ d.cell i) (hy : y ∈ d.cell i),
          (d.cellChoice i x hx : ℕ) = (d.cellChoice i y hy : ℕ)) _ _ hb_eq _ _
  right_inv := fun ⟨σ, fav, u⟩ ↦ by
    have hparts_eq : (orderedBlocks (orderedInvFun (σ, fav, u))).parts = u.blocks.parts := by
      dsimp only [orderedBlocks, orderedInvFun]; ext B
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨i, rfl⟩; exact (blockOrderEquiv u.blocks u.blocks_card (σ i)).2,
        fun hB ↦ ⟨σ.symm ((blockOrderEquiv u.blocks u.blocks_card).symm ⟨B, hB⟩),
          by simp only [Equiv.apply_symm_apply]⟩⟩
    have hbl_eq : orderedBlocks (orderedInvFun (σ, fav, u)) = u.blocks := Finpartition.ext hparts_eq
    have he_val : ∀ i : Fin k, (blockOrderEquiv (orderedBlocks (orderedInvFun (σ, fav, u)))
        (orderedBlocks_card (orderedInvFun (σ, fav, u))) i).1 =
        (blockOrderEquiv u.blocks u.blocks_card i).1 := fun i ↦
      (by rintro P₁ _ rfl _ _; rfl :
        ∀ (P₁ P₂ : Finpartition (Finset.univ \ u.special)) (_ : P₁ = P₂)
          (hc₁ : #P₁.parts = k) (hc₂ : #P₂.parts = k),
          (blockOrderEquiv P₁ hc₁ i).1 = (blockOrderEquiv P₂ hc₂ i).1) _ _ hbl_eq _ _
    refine Prod.ext (Equiv.ext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_)
    · set e' := blockOrderEquiv (orderedBlocks (orderedInvFun (σ, fav, u)))
        (orderedBlocks_card (orderedInvFun (σ, fav, u)))
      apply e'.injective; apply Subtype.ext
      have h1 : (e' ((orderedToFun (orderedInvFun (σ, fav, u))).1 i)).1 =
          (orderedInvFun (σ, fav, u)).cell i := by
        dsimp only [orderedToFun, e']; rw [Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
      rw [h1, he_val]; rfl
    · apply Fin.ext; dsimp only [orderedToFun, orderedInvFun]; rw [Fin.val_cast]
      split_ifs with hlt
      · exact absurd hlt (lt_irrefl _)
      · rw [Fin.val_cast]
    · refine unfair_ext rfl hparts_eq (fun _ _ _ ↦ rfl) fun B hB₁ hB₂ b hb₁ hb₂ hm₁ hm₂ ↦ ?_
      dsimp only [orderedToFun]; rw [Fin.val_cast]
      set d' := orderedInvFun (σ, fav, u); set i := (orderedCellEquiv d').symm ⟨B, hB₁⟩
      have hBi : d'.cell i = B := congrArg Subtype.val ((orderedCellEquiv d').apply_symm_apply _)
      dsimp only [d', orderedInvFun]; split_ifs with hlt
      · exact ordinaryChoice_val_congr u hBi _ hB₂ rfl _ hb₂ hlt hm₂
      · have hmin_eq : (d'.cell i).min' (d'.cell_nonempty i) =
            B.min' (u.blocks.nonempty_of_mem_parts hB₂) := by congr 1
        exact absurd (hmin_eq ▸ hm₂) hlt

/-- Finite enumeration instance for `OrderedUnfairDistribution`. -/
noncomputable instance instFintypeOrderedUnfairDistribution (n k α β r : ℕ) :
    Fintype (OrderedUnfairDistribution n k α β r) :=
  Fintype.ofEquiv _ (orderedUnfairDistributionEquiv n k α β r).symm
/-- Decidable equality instance for `OrderedUnfairDistribution`. -/
noncomputable instance instDecidableEqOrderedUnfairDistribution (n k α β r : ℕ) :
    DecidableEq (OrderedUnfairDistribution n k α β r) :=
  (orderedUnfairDistributionEquiv n k α β r).decidableEq

/-- Exact cardinality relation for ordered unfair distributions:
$|O(n, k; \alpha, \beta, r)| = \beta^k k!\, |U(n, k; \alpha, \beta, r)|$. -/
theorem card_orderedUnfairDistribution_eq (n k α β r : ℕ) :
    Fintype.card (OrderedUnfairDistribution n k α β r) =
      β ^ k * k.factorial * Fintype.card (UnfairDistribution n k α β r) := by
  rw [Fintype.card_congr (orderedUnfairDistributionEquiv n k α β r), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  ring

/-! ### Base cases (`k = 0` and `n = 0`) -/

private lemma eq_univ_of_parts_eq_empty {n : ℕ} {sp : Finset (Fin n)}
    {P : Finpartition (Finset.univ \ sp)} (hp : P.parts = ∅) : sp = Finset.univ := by
  have hsdiff : Finset.univ \ sp = ∅ := Finpartition.parts_eq_empty_iff.mp hp
  exact Finset.eq_univ_of_forall fun a ↦ Classical.byContradiction fun ha ↦
    Finset.notMem_empty a (hsdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)

/-- When `k = 0`, all balls occupy the special cell sequentially. -/
def unfairDistributionZeroEquiv (n α m r : ℕ) :
    UnfairDistribution n 0 α m r ≃ ∀ b : Fin n, Fin (r - b.1 * α) where
  toFun d b :=
    have hsp := eq_univ_of_parts_eq_empty (Finset.card_eq_zero.mp d.blocks_card)
    Fin.cast (by rw [hsp, card_filter_lt_univ]) (d.specialChoice b (hsp ▸ Finset.mem_univ b))
  invFun f := { special := Finset.univ, blocks := (Finpartition.empty (Finset (Fin n))).copy
                  (by simp), blocks_card := by simp, color := fun _ h ↦ by simp at h
                specialChoice := fun b _ ↦ Fin.cast (by rw [card_filter_lt_univ]) (f b)
                ordinaryChoice := fun _ h _ _ _ ↦ by simp at h }
  left_inv d :=
    have hempty := Finset.card_eq_zero.mp d.blocks_card
    unfair_ext (eq_univ_of_parts_eq_empty hempty).symm (by simp [hempty])
      (fun _ _ _ ↦ by simp) (fun _ h₁ _ _ _ _ _ _ ↦ by simp at h₁)
  right_inv f := by funext b; ext; simp

/-- Enumeration of `UnfairDistribution n 0 α m r` in `ℕ`. -/
theorem card_unfairDistribution_zero (n α m r : ℕ) :
    Fintype.card (UnfairDistribution n 0 α m r) = ∏ b ∈ Finset.range n, (r - b * α) := by
  rw [Fintype.card_congr (unfairDistributionZeroEquiv n α m r), Fintype.card_pi,
    Finset.prod_congr rfl (fun b _ ↦ Fintype.card_fin _)]
  exact Fin.prod_univ_eq_prod_range (fun b ↦ r - b * α) n
/-- Cast to `ℤ` of `Fintype.card (UnfairDistribution n 0 α m r)` equals
`genStirling (α : ℤ) m r n 0` whenever `α` divides `r` in the degenerate case `α ≠ 0`. -/
theorem cast_card_unfairDistribution_zero (n α m r : ℕ) (hαr : α ≠ 0 → α ∣ r) :
    (Fintype.card (UnfairDistribution n 0 α m r) : ℤ) = genStirling (α : ℤ) m r n 0 := by
  rw [card_unfairDistribution_zero, cast_prod_sub_mul_eq_degenerateDescFactorial hαr n,
    genStirling_zero_right]
/-- Base case `n = 0` for `UnfairDistribution`. -/
theorem card_unfairDistribution_zero_left (k α m r : ℕ) :
    Fintype.card (UnfairDistribution 0 k α m r) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => rw [ite_eq_left rfl, card_unfairDistribution_zero, Finset.range_zero, Finset.prod_empty]
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k)]; refine Fintype.card_eq_zero_iff.mpr ⟨fun d ↦ ?_⟩
    have hp : d.blocks.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr (by simp)
    have h0 := d.blocks_card; rw [hp, Finset.card_empty] at h0; omega

/-! ### Computable `Fin.castSucc` pullback and triangular inductive bijection -/

private lemma fin_last_or_castSucc {n : ℕ} (y : Fin (n + 1)) :
    y = Fin.last n ∨ ∃ x : Fin n, y = Fin.castSucc x :=
  Fin.lastCases (Or.inl rfl) (fun x ↦ Or.inr ⟨x, rfl⟩) y
private def pullCastSucc {n : ℕ} (s : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ Fin.castSucc x ∈ s
private lemma mem_pullCastSucc {n : ℕ} {s : Finset (Fin (n + 1))} {x : Fin n} :
    x ∈ pullCastSucc s ↔ Fin.castSucc x ∈ s := by simp [pullCastSucc]
private lemma pullCastSucc_map {n : ℕ} (s : Finset (Fin n)) :
    pullCastSucc (s.map Fin.castSuccEmb) = s := by ext x; simp [mem_pullCastSucc]
private lemma pullCastSucc_insert_last {n : ℕ} (s : Finset (Fin (n + 1))) :
    pullCastSucc (insert (Fin.last n) s) = pullCastSucc s := by
  ext x; simp [mem_pullCastSucc, (Fin.castSucc_lt_last x).ne]
private lemma pullCastSucc_sdiff_last {n : ℕ} (s : Finset (Fin (n + 1))) :
    pullCastSucc (s \ {Fin.last n}) = pullCastSucc s := by
  ext x; simp [mem_pullCastSucc, (Fin.castSucc_lt_last x).ne]
private lemma pullCastSucc_univ_sdiff {n : ℕ} (s : Finset (Fin (n + 1))) :
    pullCastSucc (Finset.univ \ s) = Finset.univ \ pullCastSucc s := by
  ext x; simp [mem_pullCastSucc]
private lemma last_notMem_map_castSucc {n : ℕ} (s : Finset (Fin n)) :
    Fin.last n ∉ s.map Fin.castSuccEmb := by
  simp only [Finset.mem_map, Fin.castSuccEmb_apply]; rintro ⟨a, _, ha⟩
  exact (Fin.castSucc_lt_last a).ne ha
private lemma map_pullCastSucc_of_notMem {n : ℕ} {s : Finset (Fin (n + 1))}
    (hlast : Fin.last n ∉ s) : (pullCastSucc s).map Fin.castSuccEmb = s := by
  ext y; simp only [Finset.mem_map, mem_pullCastSucc, Fin.castSuccEmb_apply]
  rcases fin_last_or_castSucc y with rfl | ⟨x, rfl⟩
  · exact ⟨fun ⟨a, _, ha⟩ ↦ absurd ha (Fin.castSucc_lt_last a).ne, fun h ↦ absurd h hlast⟩
  · exact ⟨fun ⟨a, ha, hae⟩ ↦ Fin.castSuccEmb.injective hae ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
private lemma insert_last_map_pullCastSucc_of_mem {n : ℕ} {s : Finset (Fin (n + 1))}
    (hlast : Fin.last n ∈ s) : insert (Fin.last n) ((pullCastSucc s).map Fin.castSuccEmb) = s := by
  ext y; simp only [Finset.mem_insert, Finset.mem_map, mem_pullCastSucc, Fin.castSuccEmb_apply]
  rcases fin_last_or_castSucc y with rfl | ⟨x, rfl⟩
  · exact ⟨fun _ ↦ hlast, fun _ ↦ Or.inl rfl⟩
  · exact ⟨by rintro (h | ⟨a, ha, hae⟩); exacts [absurd h (Fin.castSucc_lt_last x).ne,
      Fin.castSuccEmb.injective hae ▸ ha], fun hx ↦ Or.inr ⟨x, hx, rfl⟩⟩
private lemma card_filter_lt_pullCastSucc {n : ℕ} (s : Finset (Fin (n + 1))) (b : Fin n) :
    #((pullCastSucc s).filter (· < b)) = #(s.filter (· < Fin.castSucc b)) := by
  have h : s.filter (· < Fin.castSucc b) =
      ((pullCastSucc s).filter (· < b)).map Fin.castSuccEmb := by
    ext y; simp only [Finset.mem_filter, Finset.mem_map, mem_pullCastSucc, Fin.castSuccEmb_apply]
    rcases fin_last_or_castSucc y with rfl | ⟨x, rfl⟩
    · exact ⟨fun ⟨_, hlt⟩ ↦ absurd hlt (not_lt_of_ge (Fin.le_last _)),
        fun ⟨a, _, ha⟩ ↦ absurd ha (Fin.castSucc_lt_last a).ne⟩
    · simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj, exists_eq_right]
  rw [h, Finset.card_map]
private lemma card_filter_lt_last_eq_card_pullCastSucc {n : ℕ} (s : Finset (Fin (n + 1))) :
    #(s.filter (· < Fin.last n)) = #(pullCastSucc s) := by
  have h : s.filter (· < Fin.last n) = (pullCastSucc s).map Fin.castSuccEmb := by
    ext y; simp only [Finset.mem_filter, Finset.mem_map, mem_pullCastSucc, Fin.castSuccEmb_apply]
    rcases fin_last_or_castSucc y with rfl | ⟨x, rfl⟩
    · exact ⟨fun ⟨_, hlt⟩ ↦ absurd hlt (lt_irrefl _),
        fun ⟨a, _, ha⟩ ↦ absurd ha (Fin.castSucc_lt_last a).ne⟩
    · simp only [Fin.castSucc_lt_last, and_true, Fin.castSucc_inj, exists_eq_right]
  rw [h, Finset.card_map]
private lemma min'_eq_castSucc_min'_pullCastSucc {n : ℕ} {B : Finset (Fin (n + 1))}
    (hB : B.Nonempty) (hB₀ : (pullCastSucc B).Nonempty) :
    B.min' hB = Fin.castSucc ((pullCastSucc B).min' hB₀) := by
  refine le_antisymm (Finset.min'_le B _ (mem_pullCastSucc.mp (Finset.min'_mem _ hB₀)))
    (Finset.le_min' _ _ _ fun y hy ↦ ?_)
  rcases fin_last_or_castSucc y with rfl | ⟨x, rfl⟩
  · exact Fin.le_last _
  · exact Fin.castSucc_le_castSucc_iff.mpr ((pullCastSucc B).min'_le x (mem_pullCastSucc.mpr hy))
private lemma min'_pullCastSucc_lt_iff {n : ℕ} {B : Finset (Fin (n + 1))} {b : Fin n}
    (hB : B.Nonempty) (hB₀ : (pullCastSucc B).Nonempty) :
    (pullCastSucc B).min' hB₀ < b ↔ B.min' hB < Fin.castSucc b := by
  rw [min'_eq_castSucc_min'_pullCastSucc hB hB₀, Fin.castSucc_lt_castSucc_iff]
private lemma min'_lt_castSucc_of_pull {n : ℕ} {B' : Finset (Fin (n + 1))} {B : Finset (Fin n)}
    {b : Fin n} (hB' : B'.Nonempty) (hB : B.Nonempty) (hpull : pullCastSucc B' = B)
    (hlt : B.min' hB < b) : B'.min' hB' < Fin.castSucc b := by
  subst hpull; exact (min'_pullCastSucc_lt_iff hB' hB).mp hlt

private def mapCastSuccPartition {n : ℕ} {s : Finset (Fin n)}
    (P : Finpartition s) : Finpartition (s.map Fin.castSuccEmb) where
  parts := P.parts.map ⟨fun B ↦ B.map Fin.castSuccEmb, Finset.map_injective Fin.castSuccEmb⟩
  supIndep := Set.PairwiseDisjoint.supIndep fun A hA B hB hne ↦ by
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hA hB
    rcases hA with ⟨A₀, hA₀, rfl⟩; rcases hB with ⟨B₀, hB₀, rfl⟩
    refine Finset.disjoint_left.mpr fun z hzA hzB ↦ ?_
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hzA; obtain ⟨y, hyB, hxy⟩ := Finset.mem_map.mp hzB
    obtain rfl := Fin.castSuccEmb.injective hxy
    exact Finset.disjoint_left.mp
      (P.disjoint hA₀ hB₀ fun h ↦ hne (congrArg (·.map Fin.castSuccEmb) h)) hxA hyB
  sup_parts := by
    ext y; simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, id_eq, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨_, ⟨A₀, hA₀, rfl⟩, hmem⟩; obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hmem
              exact ⟨x, P.le hA₀ hxA, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; obtain ⟨A₀, hA₀, hxA⟩ := P.exists_mem hx
         exact ⟨A₀.map Fin.castSuccEmb, ⟨A₀, hA₀, rfl⟩, Finset.mem_map.mpr ⟨x, hxA, rfl⟩⟩⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_map, Function.Embedding.coeFn_mk]
    rintro ⟨A₀, hA₀, hemp⟩; exact P.empty_notMem_parts (Finset.map_eq_empty.mp hemp ▸ hA₀)

private lemma mem_parts_mapCastSuccPartition {n : ℕ} {s : Finset (Fin n)}
    (P : Finpartition s) {B' : Finset (Fin (n + 1))} :
    B' ∈ (mapCastSuccPartition P).parts ↔ ∃ B ∈ P.parts, B.map Fin.castSuccEmb = B' := by
  simp only [mapCastSuccPartition, Finset.mem_map, Function.Embedding.coeFn_mk]
private lemma sdiff_singleton_nonempty_of_ne {γ : Type*} [DecidableEq γ] {s : Finset γ} {a : γ}
    (ha : a ∈ s) (hne : s ≠ {a}) : (s \ {a}).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hne; ext x; simp only [Finset.mem_singleton]
  exact ⟨fun hx ↦ Classical.byContradiction fun hxa ↦ Finset.notMem_empty x
    (hemp ▸ Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxa⟩), fun hx ↦ hx ▸ ha⟩

private def pullCastSuccPartition {n : ℕ} {t : Finset (Fin (n + 1))}
    (P : Finpartition t) (hno_sing : {Fin.last n} ∉ P.parts) : Finpartition (pullCastSucc t) where
  parts := P.parts.image pullCastSucc
  supIndep := Set.PairwiseDisjoint.supIndep fun A hA B hB hne ↦ by
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hA hB
    rcases hA with ⟨A₁, hA₁, rfl⟩; rcases hB with ⟨B₁, hB₁, rfl⟩
    exact Finset.disjoint_left.mpr fun x hxA hxB ↦
      Finset.disjoint_left.mp (P.disjoint hA₁ hB₁ fun h ↦ hne (congrArg pullCastSucc h))
        (mem_pullCastSucc.mp hxA) (mem_pullCastSucc.mp hxB)
  sup_parts := by
    ext x; simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, id_eq, Finset.mem_image,
      mem_pullCastSucc]
    exact ⟨fun ⟨_, ⟨B₁, hB₁, rfl⟩, hxB⟩ ↦ P.le hB₁ (mem_pullCastSucc.mp hxB),
      fun hx ↦ (let ⟨B₁, hB₁, hxB⟩ := P.exists_mem hx
        ⟨pullCastSucc B₁, ⟨B₁, hB₁, rfl⟩, mem_pullCastSucc.mpr hxB⟩)⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨B₁, hB₁, hemp⟩
    by_cases hl : Fin.last n ∈ B₁
    · obtain ⟨y, hy⟩ := sdiff_singleton_nonempty_of_ne hl (fun h ↦ hno_sing (h ▸ hB₁))
      rcases fin_last_or_castSucc y with rfl | ⟨x, rfl⟩
      · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_singleton_self _)
      · exact Finset.notMem_empty x (hemp ▸ mem_pullCastSucc.mpr (Finset.mem_sdiff.mp hy).1)
    · obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hB₁
      rcases fin_last_or_castSucc y with rfl | ⟨x, rfl⟩
      · exact hl hy
      · exact Finset.notMem_empty x (hemp ▸ mem_pullCastSucc.mpr hy)
private lemma pullCastSucc_injOn_parts {n : ℕ} {t : Finset (Fin (n + 1))}
    (P : Finpartition t) (hno_sing : {Fin.last n} ∉ P.parts) :
    Set.InjOn pullCastSucc (P.parts : Set (Finset (Fin (n + 1)))) := fun B₁ hB₁ B₂ hB₂ heq ↦ by
  have hB₁' := Finset.mem_coe.mp hB₁; have hB₂' := Finset.mem_coe.mp hB₂
  obtain ⟨x, hx₁⟩ : (pullCastSucc B₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
    (pullCastSuccPartition P hno_sing).empty_notMem_parts
      (hemp ▸ Finset.mem_image_of_mem pullCastSucc hB₁')
  exact P.eq_of_mem_parts hB₁' hB₂' (mem_pullCastSucc.mp hx₁) (mem_pullCastSucc.mp (heq ▸ hx₁))
private lemma card_parts_pullCastSuccPartition {n : ℕ} {t : Finset (Fin (n + 1))}
    (P : Finpartition t) (hno_sing : {Fin.last n} ∉ P.parts) :
    #(pullCastSuccPartition P hno_sing).parts = #P.parts :=
  Finset.card_image_of_injOn (pullCastSucc_injOn_parts P hno_sing)
private def insertLastIntoPart {n : ℕ} {s : Finset (Fin n)}
    (P : Finpartition (s.map Fin.castSuccEmb)) (B : Finset (Fin (n + 1))) (hB : B ∈ P.parts) :
    Finpartition (insert (Fin.last n) (s.map Fin.castSuccEmb)) where
  parts := insert (insert (Fin.last n) B) (P.parts.erase B)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨P.disjoint.subset (Finset.coe_subset.2 (Finset.erase_subset _ _)), fun D hD _ ↦ ?_⟩
    obtain ⟨hDB, hDP⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hD)
    refine Finset.disjoint_insert_left.mpr ⟨fun h ↦ ?_, P.disjoint hB hDP hDB.symm⟩
    obtain ⟨x, _, hfx⟩ := Finset.mem_map.mp (P.le hDP h); exact (Fin.castSucc_lt_last x).ne hfx
  sup_parts := by
    ext x; simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, id_eq, Finset.mem_insert,
      Finset.mem_erase]
    refine ⟨by rintro ⟨D, rfl | ⟨_, hDP⟩, hx⟩
               · exact (Finset.mem_insert.mp hx).imp id fun h ↦ P.le hB h
               · exact Or.inr (P.le hDP hx), fun h ↦ ?_⟩
    rcases h with rfl | hx
    · exact ⟨insert (Fin.last n) B, Or.inl rfl, Finset.mem_insert_self _ _⟩
    · obtain ⟨D, hDP, hxD⟩ := P.exists_mem hx; rcases eq_or_ne D B with rfl | hDB
      · exact ⟨insert (Fin.last n) D, Or.inl rfl, Finset.mem_insert_of_mem hxD⟩
      · exact ⟨D, Or.inr ⟨hDB, hDP⟩, hxD⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_insert]; rintro (h | h)
    · exact Finset.insert_ne_empty _ _ h.symm
    · exact P.empty_notMem_parts (Finset.mem_of_mem_erase h)
private lemma card_parts_insertLastIntoPart {n : ℕ} {s : Finset (Fin n)}
    (P : Finpartition (s.map Fin.castSuccEmb)) (B : Finset (Fin (n + 1))) (hB : B ∈ P.parts) :
    #(insertLastIntoPart P B hB).parts = #P.parts := by
  have hnotMem : insert (Fin.last n) B ∉ P.parts.erase B := fun h ↦ by
    obtain ⟨x, _, hfx⟩ := Finset.mem_map.mp
      (P.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self _ _))
    exact (Fin.castSucc_lt_last x).ne hfx
  rw [insertLastIntoPart, Finset.card_insert_of_notMem hnotMem, Finset.card_erase_add_one hB]

private def pushOrdCastSucc {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    {B : Finset (Fin (n + 1))} (hBne : B.Nonempty) (hB₀_mem : pullCastSucc B ∈ d₀.blocks.parts)
    (b : Fin n) (hb : Fin.castSucc b ∈ B) (hmin : B.min' hBne < Fin.castSucc b) :
    Fin (m - #(B.filter (· < Fin.castSucc b)) * α) :=
  Fin.cast (by rw [← card_filter_lt_pullCastSucc])
    (d₀.ordinaryChoice (pullCastSucc B) hB₀_mem b (mem_pullCastSucc.mpr hb)
      ((min'_pullCastSucc_lt_iff hBne (d₀.blocks.nonempty_of_mem_parts hB₀_mem)).mpr hmin))

private def pullOrdChoice {n k α m r : ℕ} (d : UnfairDistribution (n + 1) (k + 1) α m r)
    (bl₀ : Finpartition (Finset.univ \ pullCastSucc d.special))
    (himg : ∀ B ∈ d.blocks.parts, B ≠ {Fin.last n} → pullCastSucc B ∈ bl₀.parts)
    (B₀ : Finset (Fin n)) (hB₀ : B₀ ∈ bl₀.parts) (b : Fin n) (hb : b ∈ B₀)
    (hmin : B₀.min' (bl₀.nonempty_of_mem_parts hB₀) < b) : Fin (m - #(B₀.filter (· < b)) * α) :=
  have hb_sdiff : Fin.castSucc b ∈ Finset.univ \ d.special := by
    have hb_u := bl₀.le hB₀ hb; rwa [← pullCastSucc_univ_sdiff, mem_pullCastSucc] at hb_u
  let B := d.blocks.part (Fin.castSucc b)
  have hB : B ∈ d.blocks.parts := d.blocks.part_mem.mpr hb_sdiff
  have hB_ne : B ≠ {Fin.last n} := fun h ↦
    (Fin.castSucc_lt_last b).ne (Finset.mem_singleton.mp (h ▸ d.blocks.mem_part hb_sdiff))
  have hpull : pullCastSucc B = B₀ := bl₀.eq_of_mem_parts (himg B hB hB_ne) hB₀
    (mem_pullCastSucc.mpr (d.blocks.mem_part hb_sdiff)) hb
  Fin.cast (by rw [← card_filter_lt_pullCastSucc, hpull])
    (d.ordinaryChoice B hB (Fin.castSucc b) (d.blocks.mem_part hb_sdiff)
      (min'_lt_castSucc_of_pull (d.blocks.nonempty_of_mem_parts hB)
        (bl₀.nonempty_of_mem_parts hB₀) hpull hmin))

private def insertNewSingleton {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r) :
    UnfairDistribution (n + 1) (k + 1) α m r :=
  have hdisj := Finset.disjoint_singleton_right.mpr
    (last_notMem_map_castSucc (Finset.univ \ d₀.special))
  have hsup : ((Finset.univ \ d₀.special).map Fin.castSuccEmb) ⊔ {Fin.last n} =
      Finset.univ \ d₀.special.map Fin.castSuccEmb := by
    rw [← pullCastSucc_map d₀.special, ← pullCastSucc_univ_sdiff]
    ext y; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_map, mem_pullCastSucc,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
    rcases fin_last_or_castSucc y with rfl | ⟨x, rfl⟩
    · exact ⟨fun _ ⟨a, _, ha⟩ ↦ (Fin.castSucc_lt_last a).ne ha, fun _ ↦ Or.inr rfl⟩
    · simp only [Fin.castSucc_inj, exists_eq_right, (Fin.castSucc_lt_last x).ne, or_false]
  let bl := (mapCastSuccPartition d₀.blocks).extend (Finset.singleton_ne_empty _) hdisj hsup
  { special := d₀.special.map Fin.castSuccEmb, blocks := bl
    blocks_card := by
      dsimp only [bl, mapCastSuccPartition]; rw [Finpartition.card_extend, Finset.card_map,
        d₀.blocks_card]
    color := fun _ _ ↦ 0
    specialChoice := fun y hy ↦ Fin.lastCases (fun h ↦ absurd h (last_notMem_map_castSucc _))
      (fun b hb ↦ Fin.cast (by rw [← card_filter_lt_pullCastSucc, pullCastSucc_map])
        (d₀.specialChoice b (by simpa [pullCastSucc_map] using mem_pullCastSucc.mpr hb))) y hy
    ordinaryChoice := fun B hB y hy hmin ↦ Fin.lastCases
      (fun hl hmin_l ↦ by
        exfalso; dsimp only [bl, Finpartition.extend_parts] at hB
        rcases Finset.mem_insert.mp hB with hBs | hB_map
        · exact lt_irrefl _ (by subst hBs; exact hmin_l :
            ({Fin.last n} : Finset (Fin (n + 1))).min' (Finset.singleton_nonempty _) < Fin.last n)
        · obtain ⟨B₀, _, rfl⟩ := (mem_parts_mapCastSuccPartition d₀.blocks).mp hB_map
          exact last_notMem_map_castSucc B₀ hl)
      (fun b hb hmin_b ↦ pushOrdCastSucc d₀ (bl.nonempty_of_mem_parts hB)
        (by dsimp only [bl, Finpartition.extend_parts] at hB
            rcases Finset.mem_insert.mp hB with rfl | hB_map
            · exact absurd hb (by simp [(Fin.castSucc_lt_last b).ne])
            · obtain ⟨B₀, hB₀, rfl⟩ := (mem_parts_mapCastSuccPartition d₀.blocks).mp hB_map
              rwa [pullCastSucc_map]) b hb hmin_b) y hy hmin }

private def insertSpecialLast {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (c : Fin (r - #d₀.special * α)) : UnfairDistribution (n + 1) k α m r :=
  let sp := insert (Fin.last n) (d₀.special.map Fin.castSuccEmb)
  have hsup : (Finset.univ \ d₀.special).map Fin.castSuccEmb = Finset.univ \ sp := by
    have hp : pullCastSucc (Finset.univ \ sp) = Finset.univ \ d₀.special := by
      rw [pullCastSucc_univ_sdiff]; dsimp only [sp]; rw [pullCastSucc_insert_last, pullCastSucc_map]
    rw [← hp]
    exact map_pullCastSucc_of_notMem fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
  let bl := (mapCastSuccPartition d₀.blocks).copy hsup
  { special := sp, blocks := bl
    blocks_card := by
      dsimp only [bl, mapCastSuccPartition]; rw [Finpartition.copy_parts, Finset.card_map,
        d₀.blocks_card]
    color := fun _ _ ↦ 0
    specialChoice := fun y hy ↦ Fin.lastCases
      (fun _ ↦ Fin.cast (by dsimp only [sp]; rw [card_filter_lt_last_eq_card_pullCastSucc,
        pullCastSucc_insert_last, pullCastSucc_map]) c)
      (fun b hb ↦ Fin.cast (by dsimp only [sp]; rw [← card_filter_lt_pullCastSucc,
        pullCastSucc_insert_last, pullCastSucc_map]) (d₀.specialChoice b (by
          have hb' := mem_pullCastSucc.mpr hb; dsimp only [sp] at hb'
          rwa [pullCastSucc_insert_last, pullCastSucc_map] at hb'))) y hy
    ordinaryChoice := fun B hB y hy hmin ↦ Fin.lastCases
      (fun hl _ ↦ by
        exfalso; dsimp only [bl] at hB; rw [Finpartition.copy_parts] at hB
        obtain ⟨B₀, _, rfl⟩ := (mem_parts_mapCastSuccPartition d₀.blocks).mp hB
        exact last_notMem_map_castSucc B₀ hl)
      (fun b hb hmin_b ↦ pushOrdCastSucc d₀ (bl.nonempty_of_mem_parts hB)
        (by dsimp only [bl] at hB; rw [Finpartition.copy_parts] at hB
            obtain ⟨B₀, hB₀, rfl⟩ := (mem_parts_mapCastSuccPartition d₀.blocks).mp hB
            rwa [pullCastSucc_map]) b hb hmin_b) y hy hmin }

private def insertBlockLast {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (B₀ : Finset (Fin n)) (hB₀ : B₀ ∈ d₀.blocks.parts) (c : Fin (m - #B₀ * α)) :
    UnfairDistribution (n + 1) k α m r :=
  let sp := d₀.special.map Fin.castSuccEmb
  have hsup : insert (Fin.last n) ((Finset.univ \ d₀.special).map Fin.castSuccEmb) =
      Finset.univ \ sp := by
    have hp : pullCastSucc (Finset.univ \ sp) = Finset.univ \ d₀.special := by
      rw [pullCastSucc_univ_sdiff]; dsimp only [sp]; rw [pullCastSucc_map]
    rw [← hp]; exact insert_last_map_pullCastSucc_of_mem
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, last_notMem_map_castSucc _⟩)
  have hB₀' := (mem_parts_mapCastSuccPartition d₀.blocks).mpr ⟨B₀, hB₀, rfl⟩
  let bl := (insertLastIntoPart (mapCastSuccPartition d₀.blocks) _ hB₀').copy hsup
  { special := sp, blocks := bl
    blocks_card := by
      dsimp only [bl]; rw [Finpartition.copy_parts, card_parts_insertLastIntoPart]
      dsimp only [mapCastSuccPartition]; rw [Finset.card_map, d₀.blocks_card]
    color := fun _ _ ↦ 0
    specialChoice := fun y hy ↦ Fin.lastCases (fun h ↦ absurd h (last_notMem_map_castSucc _))
      (fun b hb ↦ Fin.cast
        (by dsimp only [sp]; rw [← card_filter_lt_pullCastSucc, pullCastSucc_map])
        (d₀.specialChoice b (by
          have hb' := mem_pullCastSucc.mpr hb; dsimp only [sp] at hb'
          rwa [pullCastSucc_map] at hb'))) y hy
    ordinaryChoice := fun B hB y hy hmin ↦ Fin.lastCases
      (fun hl _ ↦ by
        have hBeq : B = insert (Fin.last n) (B₀.map Fin.castSuccEmb) := by
          dsimp only [bl] at hB; rw [Finpartition.copy_parts, insertLastIntoPart] at hB
          rcases Finset.mem_insert.mp hB with rfl | hB_er
          · rfl
          · obtain ⟨C₀, _, rfl⟩ :=
              (mem_parts_mapCastSuccPartition d₀.blocks).mp (Finset.mem_of_mem_erase hB_er)
            exact absurd hl (last_notMem_map_castSucc C₀)
        exact Fin.cast (by rw [card_filter_lt_last_eq_card_pullCastSucc, hBeq,
          pullCastSucc_insert_last, pullCastSucc_map]) c)
      (fun b hb hmin_b ↦ pushOrdCastSucc d₀ (bl.nonempty_of_mem_parts hB)
        (by dsimp only [bl] at hB; rw [Finpartition.copy_parts, insertLastIntoPart] at hB
            rcases Finset.mem_insert.mp hB with rfl | hB_er
            · rwa [pullCastSucc_insert_last, pullCastSucc_map]
            · obtain ⟨C₀, hC₀, rfl⟩ :=
                (mem_parts_mapCastSuccPartition d₀.blocks).mp (Finset.mem_of_mem_erase hB_er)
              rwa [pullCastSucc_map]) b hb hmin_b) y hy hmin }

private def eraseBase {n k α m r : ℕ} (d : UnfairDistribution (n + 1) (k + 1) α m r)
    (hno_sing : {Fin.last n} ∉ d.blocks.parts) : UnfairDistribution n (k + 1) α m r :=
  let bl₀ := (pullCastSuccPartition d.blocks hno_sing).copy (pullCastSucc_univ_sdiff d.special)
  { special := pullCastSucc d.special, blocks := bl₀
    blocks_card := by
      dsimp only [bl₀]; rw [Finpartition.copy_parts, card_parts_pullCastSuccPartition,
        d.blocks_card]
    color := fun _ _ ↦ 0
    specialChoice := fun b hb ↦ Fin.cast (by rw [card_filter_lt_pullCastSucc])
      (d.specialChoice (Fin.castSucc b) (mem_pullCastSucc.mp hb))
    ordinaryChoice := pullOrdChoice d bl₀ fun B hB _ ↦ by
      dsimp only [bl₀]; rw [Finpartition.copy_parts]; exact Finset.mem_image_of_mem _ hB }

private def eraseSpecialLast {n k α m r : ℕ} (d : UnfairDistribution (n + 1) (k + 1) α m r)
    (hlast : Fin.last n ∈ d.special) :
    Σ d₀ : UnfairDistribution n (k + 1) α m r, Fin (r - #d₀.special * α) :=
  ⟨eraseBase d fun hs ↦
     (Finset.mem_sdiff.mp (d.blocks.le hs (Finset.mem_singleton_self _))).2 hlast,
   Fin.cast (by dsimp only [eraseBase]; rw [card_filter_lt_last_eq_card_pullCastSucc])
     (d.specialChoice _ hlast)⟩

private def eraseSingletonLast {n k α m r : ℕ} (d : UnfairDistribution (n + 1) (k + 1) α m r)
    (hlast : Fin.last n ∉ d.special) (hsing : d.blocks.part (Fin.last n) = {Fin.last n}) :
    UnfairDistribution n k α m r :=
  have hlast_in := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlast⟩
  have hPa : {Fin.last n} ∈ d.blocks.parts := hsing ▸ d.blocks.part_mem.mpr hlast_in
  have hsup_er : (d.blocks.parts.erase {Fin.last n}).sup id =
      (Finset.univ \ d.special) \ {Fin.last n} := by
    ext y; simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, id_eq, Finset.mem_erase]
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨D, ⟨hDne, hDP⟩, hyD⟩ ↦ ⟨d.blocks.le hDP hyD, fun hyl ↦
        hDne (d.blocks.eq_of_mem_parts hDP hPa (hyl ▸ hyD) (Finset.mem_singleton_self _))⟩,
      fun ⟨hys, hyne⟩ ↦ (let ⟨D, hDP, hyD⟩ := d.blocks.exists_mem hys
        ⟨D, ⟨fun hD ↦ hyne (Finset.mem_singleton.mp (hD ▸ hyD)), hDP⟩, hyD⟩)⟩
  let P_er := d.blocks.ofSubset (Finset.erase_subset _ _) hsup_er
  have hno_sing : {Fin.last n} ∉ P_er.parts := by
    rw [Finpartition.ofSubset_parts]; exact Finset.notMem_erase _ _
  let bl₀ := (pullCastSuccPartition P_er hno_sing).copy
    (by rw [pullCastSucc_sdiff_last, pullCastSucc_univ_sdiff])
  { special := pullCastSucc d.special, blocks := bl₀
    blocks_card := by
      dsimp only [bl₀]; rw [Finpartition.copy_parts, card_parts_pullCastSuccPartition,
        Finpartition.ofSubset_parts, Finset.card_erase_of_mem hPa, d.blocks_card,
        Nat.add_sub_cancel]
    color := fun _ _ ↦ 0
    specialChoice := fun b hb ↦ Fin.cast (by rw [card_filter_lt_pullCastSucc])
      (d.specialChoice (Fin.castSucc b) (mem_pullCastSucc.mp hb))
    ordinaryChoice := pullOrdChoice d bl₀ fun B hB hBne ↦ by
      dsimp only [bl₀]; rw [Finpartition.copy_parts]; refine Finset.mem_image_of_mem _ ?_
      rw [Finpartition.ofSubset_parts]; exact Finset.mem_erase.mpr ⟨hBne, hB⟩ }

private def eraseBlockLast {n k α m r : ℕ} (d : UnfairDistribution (n + 1) (k + 1) α m r)
    (hlast : Fin.last n ∉ d.special) (hsing : d.blocks.part (Fin.last n) ≠ {Fin.last n}) :
    Σ d₀ : UnfairDistribution n (k + 1) α m r, Σ B : d₀.blocks.parts, Fin (m - #B.1 * α) :=
  have hlast_in := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlast⟩
  have hno_sing : {Fin.last n} ∉ d.blocks.parts := fun hs ↦
    hsing (d.blocks.part_eq_of_mem hs (Finset.mem_singleton_self _))
  let d₀ := eraseBase d hno_sing
  let B_last := d.blocks.part (Fin.last n)
  have hB_last : B_last ∈ d.blocks.parts := d.blocks.part_mem.mpr hlast_in
  have hB₀_mem : pullCastSucc B_last ∈ d₀.blocks.parts := by
    dsimp only [d₀, eraseBase]; rw [Finpartition.copy_parts]
    exact Finset.mem_image_of_mem _ hB_last
  have hmin_last : B_last.min' (d.blocks.nonempty_of_mem_parts hB_last) < Fin.last n := by
    rw [min'_eq_castSucc_min'_pullCastSucc (d.blocks.nonempty_of_mem_parts hB_last)
      (d₀.blocks.nonempty_of_mem_parts hB₀_mem)]; exact Fin.castSucc_lt_last _
  ⟨d₀, ⟨pullCastSucc B_last, hB₀_mem⟩, Fin.cast (by rw [card_filter_lt_last_eq_card_pullCastSucc])
    (d.ordinaryChoice B_last hB_last (Fin.last n) (d.blocks.mem_part hlast_in) hmin_last)⟩

private lemma insertNewSingleton_parts {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r) :
    (insertNewSingleton d₀).blocks.parts =
      insert {Fin.last n} (mapCastSuccPartition d₀.blocks).parts := by
  dsimp only [insertNewSingleton]; rw [Finpartition.extend_parts]
private lemma insertNewSingleton_sc {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r) {b : Fin n}
    (hy : Fin.castSucc b ∈ (insertNewSingleton d₀).special) (hb : b ∈ d₀.special) :
    ((insertNewSingleton d₀).specialChoice (Fin.castSucc b) hy : ℕ) = (d₀.specialChoice b hb : ℕ) :=
  by dsimp only [insertNewSingleton]; rw [Fin.lastCases_castSucc, Fin.val_cast]
private lemma insertNewSingleton_oc {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    {B : Finset (Fin (n + 1))} (hB : B ∈ (insertNewSingleton d₀).blocks.parts)
    {B₀ : Finset (Fin n)} (hB₀ : B₀ ∈ d₀.blocks.parts) (hpull : pullCastSucc B = B₀) {b : Fin n}
    (hy : Fin.castSucc b ∈ B) (hb : b ∈ B₀)
    (hm : B.min' ((insertNewSingleton d₀).blocks.nonempty_of_mem_parts hB) < Fin.castSucc b)
    (hm₀ : B₀.min' (d₀.blocks.nonempty_of_mem_parts hB₀) < b) :
    ((insertNewSingleton d₀).ordinaryChoice B hB (Fin.castSucc b) hy hm : ℕ) =
      (d₀.ordinaryChoice B₀ hB₀ b hb hm₀ : ℕ) := by
  dsimp only [insertNewSingleton, pushOrdCastSucc]; rw [Fin.lastCases_castSucc, Fin.val_cast]
  exact ordinaryChoice_val_congr d₀ hpull _ hB₀ rfl _ hb _ hm₀
private lemma insertSpecialLast_parts {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (c : Fin (r - #d₀.special * α)) :
    (insertSpecialLast d₀ c).blocks.parts = (mapCastSuccPartition d₀.blocks).parts := rfl
private lemma insertSpecialLast_sc_last {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (c : Fin (r - #d₀.special * α)) (hy : Fin.last n ∈ (insertSpecialLast d₀ c).special) :
    ((insertSpecialLast d₀ c).specialChoice (Fin.last n) hy : ℕ) = (c : ℕ) := by
  dsimp only [insertSpecialLast]; rw [Fin.lastCases_last, Fin.val_cast]
private lemma insertSpecialLast_sc_cast {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (c : Fin (r - #d₀.special * α)) {b : Fin n}
    (hy : Fin.castSucc b ∈ (insertSpecialLast d₀ c).special) (hb : b ∈ d₀.special) :
    ((insertSpecialLast d₀ c).specialChoice (Fin.castSucc b) hy : ℕ) =
      (d₀.specialChoice b hb : ℕ) := by
  dsimp only [insertSpecialLast]; rw [Fin.lastCases_castSucc, Fin.val_cast]
private lemma insertSpecialLast_oc {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (c : Fin (r - #d₀.special * α)) {B : Finset (Fin (n + 1))}
    (hB : B ∈ (insertSpecialLast d₀ c).blocks.parts) {B₀ : Finset (Fin n)}
    (hB₀ : B₀ ∈ d₀.blocks.parts) (hpull : pullCastSucc B = B₀) {b : Fin n}
    (hy : Fin.castSucc b ∈ B) (hb : b ∈ B₀)
    (hm : B.min' ((insertSpecialLast d₀ c).blocks.nonempty_of_mem_parts hB) < Fin.castSucc b)
    (hm₀ : B₀.min' (d₀.blocks.nonempty_of_mem_parts hB₀) < b) :
    ((insertSpecialLast d₀ c).ordinaryChoice B hB (Fin.castSucc b) hy hm : ℕ) =
      (d₀.ordinaryChoice B₀ hB₀ b hb hm₀ : ℕ) := by
  dsimp only [insertSpecialLast, pushOrdCastSucc]; rw [Fin.lastCases_castSucc, Fin.val_cast]
  exact ordinaryChoice_val_congr d₀ hpull _ hB₀ rfl _ hb _ hm₀
private lemma insertBlockLast_parts {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (B₀ : Finset (Fin n)) (hB₀ : B₀ ∈ d₀.blocks.parts) (c : Fin (m - #B₀ * α)) :
    (insertBlockLast d₀ B₀ hB₀ c).blocks.parts =
      insert (insert (Fin.last n) (B₀.map Fin.castSuccEmb))
        ((mapCastSuccPartition d₀.blocks).parts.erase (B₀.map Fin.castSuccEmb)) := rfl
private lemma insertBlockLast_sc {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (B₀ : Finset (Fin n)) (hB₀ : B₀ ∈ d₀.blocks.parts) (c : Fin (m - #B₀ * α)) {b : Fin n}
    (hy : Fin.castSucc b ∈ (insertBlockLast d₀ B₀ hB₀ c).special) (hb : b ∈ d₀.special) :
    ((insertBlockLast d₀ B₀ hB₀ c).specialChoice (Fin.castSucc b) hy : ℕ) =
      (d₀.specialChoice b hb : ℕ) := by
  dsimp only [insertBlockLast]; rw [Fin.lastCases_castSucc, Fin.val_cast]
private lemma insertBlockLast_oc_last {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (B₀ : Finset (Fin n)) (hB₀ : B₀ ∈ d₀.blocks.parts) (c : Fin (m - #B₀ * α))
    {B : Finset (Fin (n + 1))} (hB : B ∈ (insertBlockLast d₀ B₀ hB₀ c).blocks.parts)
    (hl : Fin.last n ∈ B)
    (hm : B.min' ((insertBlockLast d₀ B₀ hB₀ c).blocks.nonempty_of_mem_parts hB) < Fin.last n) :
    ((insertBlockLast d₀ B₀ hB₀ c).ordinaryChoice B hB (Fin.last n) hl hm : ℕ) = (c : ℕ) := by
  dsimp only [insertBlockLast]; rw [Fin.lastCases_last, Fin.val_cast]
private lemma insertBlockLast_oc_cast {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (B₀ : Finset (Fin n)) (hB₀ : B₀ ∈ d₀.blocks.parts) (c : Fin (m - #B₀ * α))
    {B : Finset (Fin (n + 1))} (hB : B ∈ (insertBlockLast d₀ B₀ hB₀ c).blocks.parts)
    {C₀ : Finset (Fin n)} (hC₀ : C₀ ∈ d₀.blocks.parts) (hpull : pullCastSucc B = C₀) {b : Fin n}
    (hy : Fin.castSucc b ∈ B) (hb : b ∈ C₀)
    (hm : B.min' ((insertBlockLast d₀ B₀ hB₀ c).blocks.nonempty_of_mem_parts hB) < Fin.castSucc b)
    (hm₀ : C₀.min' (d₀.blocks.nonempty_of_mem_parts hC₀) < b) :
    ((insertBlockLast d₀ B₀ hB₀ c).ordinaryChoice B hB (Fin.castSucc b) hy hm : ℕ) =
      (d₀.ordinaryChoice C₀ hC₀ b hb hm₀ : ℕ) := by
  dsimp only [insertBlockLast, pushOrdCastSucc]; rw [Fin.lastCases_castSucc, Fin.val_cast]
  exact ordinaryChoice_val_congr d₀ hpull _ hC₀ rfl _ hb _ hm₀
private lemma eraseBase_sc {n k α m r : ℕ} (d : UnfairDistribution (n + 1) (k + 1) α m r)
    (hn : {Fin.last n} ∉ d.blocks.parts) {b : Fin n} (hb : b ∈ (eraseBase d hn).special) :
    ((eraseBase d hn).specialChoice b hb : ℕ) =
      (d.specialChoice (Fin.castSucc b) (mem_pullCastSucc.mp hb) : ℕ) := by
  dsimp only [eraseBase]; rw [Fin.val_cast]
private lemma eraseBase_oc {n k α m r : ℕ} (d : UnfairDistribution (n + 1) (k + 1) α m r)
    (hn : {Fin.last n} ∉ d.blocks.parts) {B₀ : Finset (Fin n)}
    (hB₀ : B₀ ∈ (eraseBase d hn).blocks.parts) {B : Finset (Fin (n + 1))} (hB : B ∈ d.blocks.parts)
    {b : Fin n} (hb₀ : b ∈ B₀) (hb : Fin.castSucc b ∈ B)
    (hm₀ : B₀.min' ((eraseBase d hn).blocks.nonempty_of_mem_parts hB₀) < b)
    (hm : B.min' (d.blocks.nonempty_of_mem_parts hB) < Fin.castSucc b) :
    ((eraseBase d hn).ordinaryChoice B₀ hB₀ b hb₀ hm₀ : ℕ) =
      (d.ordinaryChoice B hB (Fin.castSucc b) hb hm : ℕ) := by
  dsimp only [eraseBase, pullOrdChoice]; rw [Fin.val_cast]
  exact ordinaryChoice_val_congr d (d.blocks.part_eq_of_mem hB hb) _ hB rfl _ hb _ hm
private lemma eraseSpecialLast_parts {n k α m r : ℕ} (d : UnfairDistribution (n + 1) (k + 1) α m r)
    (hlast : Fin.last n ∈ d.special) :
    (eraseSpecialLast d hlast).1.blocks.parts = d.blocks.parts.image pullCastSucc := rfl
private lemma eraseSpecialLast_snd {n k α m r : ℕ} (d : UnfairDistribution (n + 1) (k + 1) α m r)
    (hlast : Fin.last n ∈ d.special) :
    ((eraseSpecialLast d hlast).2 : ℕ) = (d.specialChoice (Fin.last n) hlast : ℕ) := by
  dsimp only [eraseSpecialLast]; rw [Fin.val_cast]
private lemma eraseSingletonLast_parts {n k α m r : ℕ}
    (d : UnfairDistribution (n + 1) (k + 1) α m r) (hlast : Fin.last n ∉ d.special)
    (hsing : d.blocks.part (Fin.last n) = {Fin.last n}) :
    (eraseSingletonLast d hlast hsing).blocks.parts =
      (d.blocks.parts.erase {Fin.last n}).image pullCastSucc := rfl
private lemma eraseSingletonLast_sc {n k α m r : ℕ} (d : UnfairDistribution (n + 1) (k + 1) α m r)
    (hlast : Fin.last n ∉ d.special) (hsing : d.blocks.part (Fin.last n) = {Fin.last n}) {b : Fin n}
    (hb : b ∈ (eraseSingletonLast d hlast hsing).special) :
    ((eraseSingletonLast d hlast hsing).specialChoice b hb : ℕ) =
      (d.specialChoice (Fin.castSucc b) (mem_pullCastSucc.mp hb) : ℕ) := by
  dsimp only [eraseSingletonLast]; rw [Fin.val_cast]
private lemma eraseSingletonLast_oc {n k α m r : ℕ} (d : UnfairDistribution (n + 1) (k + 1) α m r)
    (hlast : Fin.last n ∉ d.special) (hsing : d.blocks.part (Fin.last n) = {Fin.last n})
    {B₀ : Finset (Fin n)} (hB₀ : B₀ ∈ (eraseSingletonLast d hlast hsing).blocks.parts)
    {B : Finset (Fin (n + 1))} (hB : B ∈ d.blocks.parts) {b : Fin n} (hb₀ : b ∈ B₀)
    (hb : Fin.castSucc b ∈ B)
    (hm₀ : B₀.min' ((eraseSingletonLast d hlast hsing).blocks.nonempty_of_mem_parts hB₀) < b)
    (hm : B.min' (d.blocks.nonempty_of_mem_parts hB) < Fin.castSucc b) :
    ((eraseSingletonLast d hlast hsing).ordinaryChoice B₀ hB₀ b hb₀ hm₀ : ℕ) =
      (d.ordinaryChoice B hB (Fin.castSucc b) hb hm : ℕ) := by
  dsimp only [eraseSingletonLast, pullOrdChoice]; rw [Fin.val_cast]
  exact ordinaryChoice_val_congr d (d.blocks.part_eq_of_mem hB hb) _ hB rfl _ hb _ hm
private lemma eraseBlockLast_parts {n k α m r : ℕ} (d : UnfairDistribution (n + 1) (k + 1) α m r)
    (hlast : Fin.last n ∉ d.special) (hsing : d.blocks.part (Fin.last n) ≠ {Fin.last n}) :
    (eraseBlockLast d hlast hsing).1.blocks.parts = d.blocks.parts.image pullCastSucc := rfl
private lemma eraseBlockLast_snd_val {n k α m r : ℕ} (d : UnfairDistribution (n + 1) (k + 1) α m r)
    (hlast : Fin.last n ∉ d.special) (hsing : d.blocks.part (Fin.last n) ≠ {Fin.last n})
    {B : Finset (Fin (n + 1))} (hB : B ∈ d.blocks.parts) (hl : Fin.last n ∈ B)
    (hm : B.min' (d.blocks.nonempty_of_mem_parts hB) < Fin.last n) :
    ((eraseBlockLast d hlast hsing).2.2 : ℕ) = (d.ordinaryChoice B hB (Fin.last n) hl hm : ℕ) := by
  dsimp only [eraseBlockLast]; rw [Fin.val_cast]
  exact ordinaryChoice_val_congr d (d.blocks.part_eq_of_mem hB hl) _ hB rfl _ hl _ hm

/-- Inductive combinatorial equivalence decomposing `UnfairDistribution (n + 1) (k + 1) α m r`
according to the placement of ball `Fin.last n`:
1. `Fin.last n` forms a new singleton ordinary block (`UnfairDistribution n k α m r`), or
2. `Fin.last n` enters an open compartment of the special cell or an existing ordinary block of
   some `d₀ : UnfairDistribution n (k + 1) α m r`. -/
def unfairDistributionSuccSuccEquiv (n k α m r : ℕ) :
    UnfairDistribution (n + 1) (k + 1) α m r ≃
      UnfairDistribution n k α m r ⊕ Σ d₀ : UnfairDistribution n (k + 1) α m r,
        Fin (r - #d₀.special * α) ⊕ Σ B : d₀.blocks.parts, Fin (m - #B.1 * α) where
  toFun d :=
    if hlast : Fin.last n ∈ d.special then
      Sum.inr ⟨(eraseSpecialLast d hlast).1, Sum.inl (eraseSpecialLast d hlast).2⟩
    else if hsing : d.blocks.part (Fin.last n) = {Fin.last n} then
      Sum.inl (eraseSingletonLast d hlast hsing)
    else Sum.inr ⟨(eraseBlockLast d hlast hsing).1, Sum.inr (eraseBlockLast d hlast hsing).2⟩
  invFun
    | Sum.inl d₀ => insertNewSingleton d₀
    | Sum.inr ⟨d₀, Sum.inl c⟩ => insertSpecialLast d₀ c
    | Sum.inr ⟨d₀, Sum.inr ⟨⟨B₀, hB₀⟩, c⟩⟩ => insertBlockLast d₀ B₀ hB₀ c
  left_inv d := by
    by_cases hlast : Fin.last n ∈ d.special
    · dsimp only; rw [dite_eq_left hlast]; dsimp only
      refine unfair_ext (insert_last_map_pullCastSucc_of_mem hlast) ?_ ?_ ?_
      · rw [insertSpecialLast_parts]; ext B
        simp only [mem_parts_mapCastSuccPartition, eraseSpecialLast_parts, Finset.mem_image]
        exact ⟨by rintro ⟨_, ⟨B₁, hB₁, rfl⟩, rfl⟩; rwa [map_pullCastSucc_of_notMem fun h ↦
          (Finset.mem_sdiff.mp (d.blocks.le hB₁ h)).2 hlast],
          fun hB ↦ ⟨pullCastSucc B, ⟨B, hB, rfl⟩, map_pullCastSucc_of_notMem fun h ↦
            (Finset.mem_sdiff.mp (d.blocks.le hB h)).2 hlast⟩⟩
      · intro b h₁ h₂; rcases fin_last_or_castSucc b with rfl | ⟨x, rfl⟩
        · rw [insertSpecialLast_sc_last, eraseSpecialLast_snd]
        · have hx : x ∈ (eraseSpecialLast d hlast).1.special := mem_pullCastSucc.mpr h₂
          rw [insertSpecialLast_sc_cast _ _ h₁ hx]; exact eraseBase_sc d _ hx
      · intro B h₁ h₂ b hb₁ hb₂ hm₁ hm₂; rcases fin_last_or_castSucc b with rfl | ⟨x, rfl⟩
        · exact absurd hlast (Finset.mem_sdiff.mp (d.blocks.le h₂ hb₂)).2
        · have hB₀ : pullCastSucc B ∈ (eraseSpecialLast d hlast).1.blocks.parts := by
            rw [eraseSpecialLast_parts]; exact Finset.mem_image_of_mem _ h₂
          have hm₀ := (min'_pullCastSucc_lt_iff (d.blocks.nonempty_of_mem_parts h₂)
            ((eraseSpecialLast d hlast).1.blocks.nonempty_of_mem_parts hB₀)).mpr hm₂
          rw [insertSpecialLast_oc _ _ h₁ hB₀ rfl hb₁ (mem_pullCastSucc.mpr hb₂) hm₁ hm₀]
          exact eraseBase_oc d _ hB₀ h₂ _ hb₂ hm₀ hm₂
    · dsimp only; rw [dite_eq_right hlast]
      have hlast_in := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlast⟩
      have hPa := d.blocks.part_mem.mpr hlast_in; have hmem := d.blocks.mem_part hlast_in
      by_cases hsing : d.blocks.part (Fin.last n) = {Fin.last n}
      · rw [dite_eq_left hsing]; dsimp only
        refine unfair_ext (map_pullCastSucc_of_notMem hlast) ?_ ?_ ?_
        · rw [insertNewSingleton_parts]; ext B
          simp only [Finset.mem_insert, mem_parts_mapCastSuccPartition, eraseSingletonLast_parts,
            Finset.mem_image, Finset.mem_erase]
          refine ⟨by rintro (rfl | ⟨_, ⟨B₁, ⟨hB₁_ne, hB₁⟩, rfl⟩, rfl⟩)
                     · exact hsing ▸ hPa
                     · rwa [map_pullCastSucc_of_notMem fun hl ↦
                         hB₁_ne ((d.blocks.eq_of_mem_parts hB₁ hPa hl hmem).trans hsing)],
            fun hB ↦ ?_⟩
          rcases eq_or_ne B {Fin.last n} with rfl | hBne
          · exact Or.inl rfl
          · exact Or.inr ⟨pullCastSucc B, ⟨B, ⟨hBne, hB⟩, rfl⟩, map_pullCastSucc_of_notMem fun hl ↦
              hBne ((d.blocks.eq_of_mem_parts hB hPa hl hmem).trans hsing)⟩
        · intro b h₁ h₂; rcases fin_last_or_castSucc b with rfl | ⟨x, rfl⟩
          · exact absurd h₂ hlast
          · have hx : x ∈ (eraseSingletonLast d hlast hsing).special := mem_pullCastSucc.mpr h₂
            rw [insertNewSingleton_sc _ h₁ hx, eraseSingletonLast_sc]
        · intro B h₁ h₂ b hb₁ hb₂ hm₁ hm₂; rcases fin_last_or_castSucc b with rfl | ⟨x, rfl⟩
          · have hB_eq := (d.blocks.eq_of_mem_parts h₂ hPa hb₂ hmem).trans hsing
            exact absurd (by subst hB_eq; exact hm₂ :
              ({Fin.last n} : Finset (Fin (n + 1))).min' (Finset.singleton_nonempty _) <
                Fin.last n) (lt_irrefl _)
          · have hBne : B ≠ {Fin.last n} := fun h ↦
              (Fin.castSucc_lt_last x).ne (Finset.mem_singleton.mp (h ▸ hb₂))
            have hB₀ : pullCastSucc B ∈ (eraseSingletonLast d hlast hsing).blocks.parts := by
              rw [eraseSingletonLast_parts]
              exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hBne, h₂⟩)
            have hm₀ := (min'_pullCastSucc_lt_iff (d.blocks.nonempty_of_mem_parts h₂)
              ((eraseSingletonLast d hlast hsing).blocks.nonempty_of_mem_parts hB₀)).mpr hm₂
            rw [insertNewSingleton_oc _ h₁ hB₀ rfl hb₁ (mem_pullCastSucc.mpr hb₂) hm₁ hm₀,
              eraseSingletonLast_oc d hlast hsing hB₀ h₂ _ hb₂ hm₀ hm₂]
      · rw [dite_eq_right hsing]; dsimp only
        refine unfair_ext (map_pullCastSucc_of_notMem hlast) ?_ ?_ ?_
        · rw [insertBlockLast_parts]; ext B
          simp only [Finset.mem_insert, Finset.mem_erase, mem_parts_mapCastSuccPartition,
            eraseBlockLast_parts, Finset.mem_image]
          have hB_last_eq := insert_last_map_pullCastSucc_of_mem hmem
          refine ⟨by rintro (rfl | ⟨hB_ne, _, ⟨B₁, hB₁, rfl⟩, rfl⟩)
                     · change insert (Fin.last n) ((pullCastSucc
                         (d.blocks.part (Fin.last n))).map Fin.castSuccEmb) ∈ d.blocks.parts
                       rw [hB_last_eq]; exact hPa
                     · have hB₁_ne : B₁ ≠ d.blocks.part (Fin.last n) :=
                         fun h ↦ hB_ne (by rw [h]; rfl)
                       rwa [map_pullCastSucc_of_notMem fun hl ↦
                         hB₁_ne (d.blocks.eq_of_mem_parts hB₁ hPa hl hmem)], fun hB ↦ ?_⟩
          rcases eq_or_ne B (d.blocks.part (Fin.last n)) with rfl | hBne
          · exact Or.inl hB_last_eq.symm
          · have hmap_eq := map_pullCastSucc_of_notMem fun hl ↦
              hBne (d.blocks.eq_of_mem_parts hB hPa hl hmem)
            refine Or.inr ⟨fun h ↦ ?_, pullCastSucc B, ⟨B, hB, rfl⟩, hmap_eq⟩
            have hno_s : {Fin.last n} ∉ d.blocks.parts := fun hs ↦
              hsing (d.blocks.part_eq_of_mem hs (Finset.mem_singleton_self _))
            have hp_eq : pullCastSucc B = pullCastSucc (d.blocks.part (Fin.last n)) := by
              rw [← pullCastSucc_map (pullCastSucc B), hmap_eq, h]; exact pullCastSucc_map _
            exact hBne (pullCastSucc_injOn_parts d.blocks hno_s
              (Finset.mem_coe.mpr hB) (Finset.mem_coe.mpr hPa) hp_eq)
        · intro b h₁ h₂; rcases fin_last_or_castSucc b with rfl | ⟨x, rfl⟩
          · exact absurd h₂ hlast
          · have hx : x ∈ (eraseBlockLast d hlast hsing).1.special := mem_pullCastSucc.mpr h₂
            rw [insertBlockLast_sc _ _ _ _ h₁ hx]; exact eraseBase_sc d _ hx
        · intro B h₁ h₂ b hb₁ hb₂ hm₁ hm₂; rcases fin_last_or_castSucc b with rfl | ⟨x, rfl⟩
          · rw [insertBlockLast_oc_last _ _ _ _ h₁ hb₁ hm₁,
              eraseBlockLast_snd_val d hlast hsing h₂ hb₂ hm₂]
          · have hB₀ : pullCastSucc B ∈ (eraseBlockLast d hlast hsing).1.blocks.parts := by
              rw [eraseBlockLast_parts]; exact Finset.mem_image_of_mem _ h₂
            have hm₀ := (min'_pullCastSucc_lt_iff (d.blocks.nonempty_of_mem_parts h₂)
              ((eraseBlockLast d hlast hsing).1.blocks.nonempty_of_mem_parts hB₀)).mpr hm₂
            rw [insertBlockLast_oc_cast _ _ _ _ h₁ hB₀ rfl hb₁ (mem_pullCastSucc.mpr hb₂) hm₁ hm₀]
            exact eraseBase_oc d _ hB₀ h₂ _ hb₂ hm₀ hm₂
  right_inv
    | Sum.inl d₀ => by
      dsimp only
      have hnot_sp : Fin.last n ∉ (insertNewSingleton d₀).special :=
        last_notMem_map_castSucc d₀.special
      have hpart_sing : (insertNewSingleton d₀).blocks.part (Fin.last n) = {Fin.last n} :=
        Finpartition.part_eq_of_mem _
          (by rw [insertNewSingleton_parts]; exact Finset.mem_insert_self _ _)
          (Finset.mem_singleton_self _)
      rw [dite_eq_right hnot_sp, dite_eq_left hpart_sing]; congr 1
      refine unfair_ext (pullCastSucc_map d₀.special) ?_
        (fun b _ hb₂ ↦ by rw [eraseSingletonLast_sc, insertNewSingleton_sc d₀ _ hb₂]) ?_
      · rw [eraseSingletonLast_parts]; ext B
        simp only [Finset.mem_image, Finset.mem_erase, insertNewSingleton_parts, Finset.mem_insert,
          mem_parts_mapCastSuccPartition]
        refine ⟨by rintro ⟨B₁, ⟨hB₁_ne, rfl | ⟨B₂, hB₂, rfl⟩⟩, rfl⟩
                   · exact absurd rfl hB₁_ne
                   · rwa [pullCastSucc_map],
          fun hB ↦ ⟨B.map Fin.castSuccEmb,
            ⟨fun h ↦ last_notMem_map_castSucc B (h ▸ Finset.mem_singleton_self _),
             Or.inr ⟨B, hB, rfl⟩⟩, pullCastSucc_map B⟩⟩
      · intro B hB₁ hB₂ b hb₁ hb₂ hm₁ hm₂
        have hB_in : B.map Fin.castSuccEmb ∈ (insertNewSingleton d₀).blocks.parts := by
          rw [insertNewSingleton_parts]
          exact Finset.mem_insert_of_mem ((mem_parts_mapCastSuccPartition _).mpr ⟨B, hB₂, rfl⟩)
        have hb' : Fin.castSucc b ∈ B.map Fin.castSuccEmb := Finset.mem_map.mpr ⟨b, hb₂, rfl⟩
        have hm' := min'_lt_castSucc_of_pull
          ((insertNewSingleton d₀).blocks.nonempty_of_mem_parts hB_in)
          (d₀.blocks.nonempty_of_mem_parts hB₂) (pullCastSucc_map B) hm₂
        rw [eraseSingletonLast_oc _ _ _ hB₁ hB_in hb₁ hb' hm₁ hm',
          insertNewSingleton_oc d₀ hB_in hB₂ (pullCastSucc_map B) hb' hb₂ hm' hm₂]
    | Sum.inr ⟨d₀, Sum.inl c⟩ => by
      dsimp only
      have hmem_sp : Fin.last n ∈ (insertSpecialLast d₀ c).special := Finset.mem_insert_self _ _
      rw [dite_eq_left hmem_sp]
      have hsp_eq : (eraseSpecialLast (insertSpecialLast d₀ c) hmem_sp).1.special = d₀.special := by
        change pullCastSucc (insert (Fin.last n) (d₀.special.map Fin.castSuccEmb)) = d₀.special
        rw [pullCastSucc_insert_last, pullCastSucc_map]
      have hd_eq : (eraseSpecialLast (insertSpecialLast d₀ c) hmem_sp).1 = d₀ := by
        refine unfair_ext hsp_eq ?_ (fun b hb₁ hb₂ ↦ by
          rw [← insertSpecialLast_sc_cast d₀ c _ hb₂]; exact eraseBase_sc _ _ hb₁) ?_
        · rw [eraseSpecialLast_parts]; ext B
          simp only [Finset.mem_image, insertSpecialLast_parts, mem_parts_mapCastSuccPartition]
          exact ⟨by rintro ⟨_, ⟨B₂, hB₂, rfl⟩, rfl⟩; rwa [pullCastSucc_map],
            fun hB ↦ ⟨B.map Fin.castSuccEmb, ⟨B, hB, rfl⟩, pullCastSucc_map B⟩⟩
        · intro B hB₁ hB₂ b hb₁ hb₂ hm₁ hm₂
          have hB_in : B.map Fin.castSuccEmb ∈ (insertSpecialLast d₀ c).blocks.parts := by
            rw [insertSpecialLast_parts]; exact (mem_parts_mapCastSuccPartition _).mpr ⟨B, hB₂, rfl⟩
          have hb' : Fin.castSucc b ∈ B.map Fin.castSuccEmb := Finset.mem_map.mpr ⟨b, hb₂, rfl⟩
          have hm' := min'_lt_castSucc_of_pull
            ((insertSpecialLast d₀ c).blocks.nonempty_of_mem_parts hB_in)
            (d₀.blocks.nonempty_of_mem_parts hB₂) (pullCastSucc_map B) hm₂
          rw [← insertSpecialLast_oc d₀ c hB_in hB₂ (pullCastSucc_map B) hb' hb₂ hm' hm₂]
          exact eraseBase_oc _ _ hB₁ hB_in hb₁ hb' hm₁ hm'
      have hc_val : ((eraseSpecialLast (insertSpecialLast d₀ c) hmem_sp).2 : ℕ) = (c : ℕ) := by
        rw [eraseSpecialLast_snd, insertSpecialLast_sc_last]
      refine congrArg Sum.inr (Sigma.ext hd_eq ?_)
      exact (by rintro u₁ _ rfl c₁ c₂ hc; rw [Fin.ext hc] :
        ∀ {u₁ u₂ : UnfairDistribution n (k + 1) α m r} (_ : u₁ = u₂)
          (c₁ : Fin (r - #u₁.special * α)) (c₂ : Fin (r - #u₂.special * α)), (c₁ : ℕ) = (c₂ : ℕ) →
          HEq (Sum.inl c₁ : _ ⊕ Σ B : u₁.blocks.parts, Fin (m - #B.1 * α))
              (Sum.inl c₂ : _ ⊕ Σ B : u₂.blocks.parts, Fin (m - #B.1 * α))) hd_eq _ _ hc_val
    | Sum.inr ⟨d₀, Sum.inr ⟨⟨B₀, hB₀⟩, c⟩⟩ => by
      dsimp only
      have hnot_sp : Fin.last n ∉ (insertBlockLast d₀ B₀ hB₀ c).special :=
        last_notMem_map_castSucc d₀.special
      have hB_ins_mem : insert (Fin.last n) (B₀.map Fin.castSuccEmb) ∈
          (insertBlockLast d₀ B₀ hB₀ c).blocks.parts := by
        rw [insertBlockLast_parts]; exact Finset.mem_insert_self _ _
      have hpart_last : (insertBlockLast d₀ B₀ hB₀ c).blocks.part (Fin.last n) =
          insert (Fin.last n) (B₀.map Fin.castSuccEmb) :=
        Finpartition.part_eq_of_mem _ hB_ins_mem (Finset.mem_insert_self _ _)
      have hne_part : (insertBlockLast d₀ B₀ hB₀ c).blocks.part (Fin.last n) ≠ {Fin.last n} := by
        rw [hpart_last]; intro h; obtain ⟨y, hy⟩ := d₀.blocks.nonempty_of_mem_parts hB₀
        exact (Fin.castSucc_lt_last y).ne (Finset.mem_singleton.mp
          (h ▸ Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨y, hy, rfl⟩)))
      rw [dite_eq_right hnot_sp, dite_eq_right hne_part]
      have hd_eq : (eraseBlockLast (insertBlockLast d₀ B₀ hB₀ c) hnot_sp hne_part).1 = d₀ := by
        refine unfair_ext (pullCastSucc_map d₀.special) ?_ (fun b hb₁ hb₂ ↦ by
          rw [← insertBlockLast_sc d₀ B₀ hB₀ c _ hb₂]; exact eraseBase_sc _ _ hb₁) ?_
        · rw [eraseBlockLast_parts]; ext B
          simp only [Finset.mem_image, insertBlockLast_parts, Finset.mem_insert, Finset.mem_erase,
            mem_parts_mapCastSuccPartition]
          refine ⟨by rintro ⟨_, (rfl | ⟨_, B₂, hB₂, rfl⟩), rfl⟩
                     · rwa [pullCastSucc_insert_last, pullCastSucc_map]
                     · rwa [pullCastSucc_map], fun hB ↦ ?_⟩
          rcases eq_or_ne B B₀ with rfl | hBne
          · exact ⟨insert (Fin.last n) (B.map Fin.castSuccEmb), Or.inl rfl,
              by rw [pullCastSucc_insert_last, pullCastSucc_map]⟩
          · exact ⟨B.map Fin.castSuccEmb,
              Or.inr ⟨fun h ↦ hBne (Finset.map_injective Fin.castSuccEmb h), B, hB, rfl⟩,
              pullCastSucc_map B⟩
        · intro B hB₁ hB₂ b hb₁ hb₂ hm₁ hm₂; rcases eq_or_ne B B₀ with rfl | hBne
          · have hb' : Fin.castSucc b ∈ insert (Fin.last n) (B.map Fin.castSuccEmb) :=
              Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b, hb₂, rfl⟩)
            have hpull : pullCastSucc (insert (Fin.last n) (B.map Fin.castSuccEmb)) = B := by
              rw [pullCastSucc_insert_last, pullCastSucc_map]
            have hm' := min'_lt_castSucc_of_pull
              ((insertBlockLast d₀ B hB₀ c).blocks.nonempty_of_mem_parts hB_ins_mem)
              (d₀.blocks.nonempty_of_mem_parts hB₂) hpull hm₂
            rw [← insertBlockLast_oc_cast d₀ B hB₀ c hB_ins_mem hB₂ hpull hb' hb₂ hm' hm₂]
            exact eraseBase_oc _ _ hB₁ hB_ins_mem hb₁ hb' hm₁ hm'
          · have hB_in : B.map Fin.castSuccEmb ∈ (insertBlockLast d₀ B₀ hB₀ c).blocks.parts := by
              rw [insertBlockLast_parts]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun h ↦ hBne (Finset.map_injective Fin.castSuccEmb h),
                 (mem_parts_mapCastSuccPartition d₀.blocks).mpr ⟨B, hB₂, rfl⟩⟩)
            have hb' : Fin.castSucc b ∈ B.map Fin.castSuccEmb := Finset.mem_map.mpr ⟨b, hb₂, rfl⟩
            have hm' := min'_lt_castSucc_of_pull
              ((insertBlockLast d₀ B₀ hB₀ c).blocks.nonempty_of_mem_parts hB_in)
              (d₀.blocks.nonempty_of_mem_parts hB₂) (pullCastSucc_map B) hm₂
            rw [← insertBlockLast_oc_cast d₀ B₀ hB₀ c hB_in hB₂ (pullCastSucc_map B) hb' hb₂ hm'
              hm₂]
            exact eraseBase_oc _ _ hB₁ hB_in hb₁ hb' hm₁ hm'
      have hB₀_val : (eraseBlockLast (insertBlockLast d₀ B₀ hB₀ c) hnot_sp hne_part).2.1.1 = B₀ :=
        by change pullCastSucc ((insertBlockLast d₀ B₀ hB₀ c).blocks.part (Fin.last n)) = B₀
           rw [hpart_last, pullCastSucc_insert_last, pullCastSucc_map]
      have hmin_l : (insert (Fin.last n) (B₀.map Fin.castSuccEmb)).min'
          ((insertBlockLast d₀ B₀ hB₀ c).blocks.nonempty_of_mem_parts hB_ins_mem) < Fin.last n := by
        obtain ⟨y, hy⟩ := d₀.blocks.nonempty_of_mem_parts hB₀
        exact lt_of_le_of_lt (Finset.min'_le _ _
          (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨y, hy, rfl⟩))) (Fin.castSucc_lt_last y)
      have hc_val : ((eraseBlockLast (insertBlockLast d₀ B₀ hB₀ c) hnot_sp hne_part).2.2 : ℕ) =
          (c : ℕ) := by
        rw [eraseBlockLast_snd_val _ _ _ hB_ins_mem (Finset.mem_insert_self _ _) hmin_l,
          insertBlockLast_oc_last]
      refine congrArg Sum.inr (Sigma.ext hd_eq ?_)
      exact (by rintro u₁ _ rfl ⟨⟨B₁, hB₁⟩, c₁⟩ ⟨⟨B₂, hB₂⟩, c₂⟩ hB hc
                dsimp only at hB hc; subst hB; obtain rfl : c₁ = c₂ := Fin.ext hc; rfl :
        ∀ {u₁ u₂ : UnfairDistribution n (k + 1) α m r} (_ : u₁ = u₂)
          (p₁ : Σ B : u₁.blocks.parts, Fin (m - #B.1 * α))
          (p₂ : Σ B : u₂.blocks.parts, Fin (m - #B.1 * α)),
          p₁.1.1 = p₂.1.1 → (p₁.2 : ℕ) = (p₂.2 : ℕ) →
          HEq (Sum.inr p₁ : Fin (r - #u₁.special * α) ⊕ _)
              (Sum.inr p₂ : Fin (r - #u₂.special * α) ⊕ _)) hd_eq _ _ hB₀_val hc_val

/-! ### Open-compartment count and recurrence enumeration -/

private lemma card_univ_sdiff {n : ℕ} (s : Finset (Fin n)) : #(Finset.univ \ s) = n - #s := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
private lemma block_mul_le_of_unfair {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (hαm : α ≠ 0 → α ∣ m) (hm : 1 ≤ m ∨ α = 0) {B : Finset (Fin n)} (hB : B ∈ d₀.blocks.parts) :
    #B * α ≤ m := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · have hm1 := hm.resolve_right hα; have hne := d₀.blocks.nonempty_of_mem_parts hB
    rcases eq_or_ne #B 1 with h1 | hgt1
    · rw [h1, one_mul]; exact Nat.le_of_dvd hm1 (hαm hα)
    · have hcard2 : 2 ≤ #B := by have := Finset.card_pos.mpr hne; omega
      let b := B.max' hne
      have hmin_lt : B.min' hne < b := lt_of_le_of_ne (B.min'_le b (Finset.max'_mem B hne))
        fun heq ↦ by
          have hle1 := Finset.card_le_card (t := {b}) fun x hx ↦ Finset.mem_singleton.mpr
            (le_antisymm (B.le_max' x hx) (heq ▸ B.min'_le x hx))
          simp at hle1; omega
      have hc := d₀.ordinaryChoice B hB b (Finset.max'_mem B hne) hmin_lt
      rw [card_filter_lt_eq_erase_card hne] at hc; obtain ⟨q, hq⟩ :=
        exists_eq_mul_left_of_dvd (hαm hα)
      have hlt_q := (Nat.mul_lt_mul_right (Nat.pos_of_ne_zero hα)).mp
        (by have := Fin.pos hc; omega : (#B - 1) * α < q * α)
      exact (Nat.mul_le_mul_right α (by omega : #B ≤ q)).trans_eq hq.symm
private lemma special_mul_le_of_unfair {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (hαr : α ≠ 0 → α ∣ r) : #d₀.special * α ≤ r := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · rcases eq_or_ne #d₀.special 0 with h0 | hpos
    · simp [h0]
    · have hne : d₀.special.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
      have hc := d₀.specialChoice (d₀.special.max' hne) (Finset.max'_mem d₀.special hne)
      rw [card_filter_lt_eq_erase_card hne] at hc; obtain ⟨q, hq⟩ :=
        exists_eq_mul_left_of_dvd (hαr hα)
      have hlt_q := (Nat.mul_lt_mul_right (Nat.pos_of_ne_zero hα)).mp
        (by have := Fin.pos hc; omega : (#d₀.special - 1) * α < q * α)
      exact (Nat.mul_le_mul_right α (by omega : #d₀.special ≤ q)).trans_eq hq.symm
private lemma mul_le_card_mul_add {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (hαm : α ≠ 0 → α ∣ m) (hαr : α ≠ 0 → α ∣ r) (hm : 1 ≤ m ∨ α = 0) : n * α ≤ k * m + r := by
  have hsp_le := special_mul_le_of_unfair d₀ hαr
  have hsum_parts : ∑ B ∈ d₀.blocks.parts, #B = n - #d₀.special := by
    rw [d₀.blocks.sum_card_parts, card_univ_sdiff]
  have hsp_le_n : #d₀.special ≤ n := by simpa using Finset.card_le_univ d₀.special
  have h1 : (∑ B ∈ d₀.blocks.parts, #B) * α ≤ k * m := calc
    (∑ B ∈ d₀.blocks.parts, #B) * α = ∑ B ∈ d₀.blocks.parts, #B * α := Finset.sum_mul _ _ _
    _ ≤ ∑ _B ∈ d₀.blocks.parts, m :=
      Finset.sum_le_sum fun _ hB ↦ block_mul_le_of_unfair d₀ hαm hm hB
    _ = k * m := by rw [Finset.sum_const, d₀.blocks_card, smul_eq_mul]
  have h2 : n * α = #d₀.special * α + (∑ B ∈ d₀.blocks.parts, #B) * α := by
    rw [← Nat.add_mul, hsum_parts, Nat.add_sub_of_le hsp_le_n]
  omega
private lemma sum_open_compartments_eq {n k α m r : ℕ} (d₀ : UnfairDistribution n k α m r)
    (hαm : α ≠ 0 → α ∣ m) (hαr : α ≠ 0 → α ∣ r) (hm : 1 ≤ m ∨ α = 0) :
    (r - #d₀.special * α) + ∑ B ∈ d₀.blocks.parts, (m - #B * α) = k * m + r - n * α := by
  have hsp_le := special_mul_le_of_unfair d₀ hαr; have hle_tot := mul_le_card_mul_add d₀ hαm hαr hm
  have hsum_parts : ∑ B ∈ d₀.blocks.parts, #B = n - #d₀.special := by
    rw [d₀.blocks.sum_card_parts, card_univ_sdiff]
  have hsp_le_n : #d₀.special ≤ n := by simpa using Finset.card_le_univ d₀.special
  have hsum_cast : (∑ B ∈ d₀.blocks.parts, ((m - #B * α : ℕ) : ℤ)) =
      ∑ B ∈ d₀.blocks.parts, ((m : ℤ) - (#B : ℤ) * (α : ℤ)) := Finset.sum_congr rfl fun B hB ↦ by
    rw [Nat.cast_sub (block_mul_le_of_unfair d₀ hαm hm hB), Nat.cast_mul]
  zify [hsp_le, hle_tot]
  rw [hsum_cast, Finset.sum_sub_distrib, Finset.sum_const, d₀.blocks_card, nsmul_eq_mul,
    ← Finset.sum_mul, ← Nat.cast_sum, hsum_parts, Nat.cast_sub hsp_le_n]; ring

/-- Combinatorial recurrence for `Fintype.card (UnfairDistribution (n + 1) k α m r)` in `ℕ`:
$|U(n+1, k; \alpha, m, r)| = |U(n, k-1; \alpha, m, r)| + (km + r - n\alpha)|U(n, k; \alpha, m, r)|$
for $k \ge 1$ under divisibility and $1 \le m \lor \alpha = 0$. -/
theorem card_unfairDistribution_succ (n k α m r : ℕ)
    (hαm : α ≠ 0 → α ∣ m) (hαr : α ≠ 0 → α ∣ r) (hm : 1 ≤ m ∨ α = 0) :
    Fintype.card (UnfairDistribution (n + 1) k α m r) =
      (if k = 0 then 0 else Fintype.card (UnfairDistribution n (k - 1) α m r)) +
        (k * m + r - n * α) * Fintype.card (UnfairDistribution n k α m r) := by
  cases k with
  | zero => simp only [↓reduceIte, zero_add, mul_zero, card_unfairDistribution_zero,
      Finset.prod_range_succ, mul_comm]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [Fintype.card_congr (unfairDistributionSuccSuccEquiv n k α m r), Fintype.card_sum,
      Fintype.card_sigma]; congr 1
    have hfib : ∀ d₀ : UnfairDistribution n (k + 1) α m r,
        Fintype.card (Fin (r - #d₀.special * α) ⊕ Σ B : d₀.blocks.parts, Fin (m - #B.1 * α)) =
          (k + 1) * m + r - n * α := fun d₀ ↦ by
      rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
        Finset.sum_congr rfl (fun B _ ↦ Fintype.card_fin _), Finset.univ_eq_attach,
        Finset.sum_attach d₀.blocks.parts (fun B ↦ m - #B * α)]
      exact sum_open_compartments_eq d₀ hαm hαr hm
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
/-- Integer recurrence for `Fintype.card (UnfairDistribution (n + 1) k α m r)`. -/
theorem cast_card_unfairDistribution_succ (n k α m r : ℕ)
    (hαm : α ≠ 0 → α ∣ m) (hαr : α ≠ 0 → α ∣ r) (hm : 1 ≤ m ∨ α = 0) :
    (Fintype.card (UnfairDistribution (n + 1) k α m r) : ℤ) =
      (if k = 0 then 0 else (Fintype.card (UnfairDistribution n (k - 1) α m r) : ℤ)) +
        ((k : ℤ) * (m : ℤ) - (n : ℤ) * (α : ℤ) + (r : ℤ)) *
          (Fintype.card (UnfairDistribution n k α m r) : ℤ) := by
  have hnat := card_unfairDistribution_succ n k α m r hαm hαr hm
  by_cases hempty : IsEmpty (UnfairDistribution n k α m r)
  · rw [hnat, Fintype.card_eq_zero (α := UnfairDistribution n k α m r), mul_zero, add_zero]
    split_ifs <;> simp
  · obtain ⟨d₀⟩ := not_isEmpty_iff.mp hempty; have hcast := congrArg (Nat.cast (R := ℤ)) hnat
    push_cast [Nat.cast_sub (mul_le_card_mul_add d₀ hαm hαr hm)] at hcast
    rw [hcast]; split_ifs <;> ring
/-- Combinatorial enumeration of uncolored unfair distributions (`genStirling`). -/
theorem card_unfairDistribution (n k α m r : ℕ)
    (hαm : α ≠ 0 → α ∣ m) (hαr : α ≠ 0 → α ∣ r) (hm : 1 ≤ m ∨ α = 0) :
    (Fintype.card (UnfairDistribution n k α m r) : ℤ) = genStirling (α : ℤ) m r n k := by
  induction n generalizing k with
  | zero => rw [card_unfairDistribution_zero_left]; cases k <;> simp
  | succ n ih =>
    rw [cast_card_unfairDistribution_succ n k α m r hαm hαr hm,
      genStirling_recurrence (α : ℤ) m r n k, ih k]; cases k <;> simp [ih _]
/-- Non-degenerate specialization ($\alpha = 0$) of `card_unfairDistribution`. -/
theorem card_unfairDistribution_nondeg (n k m r : ℕ) :
    (Fintype.card (UnfairDistribution n k 0 m r) : ℤ) = genStirling (0 : ℤ) m r n k :=
  card_unfairDistribution n k 0 m r (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (Or.inr rfl)
/-- Combinatorial enumeration of colored unfair distributions:
$|U_x(n, k; \alpha, m, r)| = x^k S(n, k; \alpha, m, r)$ under divisibility and
$1 \le m \lor \alpha = 0$. -/
theorem card_coloredUnfairDistribution (n k x α m r : ℕ)
    (hαm : α ≠ 0 → α ∣ m) (hαr : α ≠ 0 → α ∣ r) (hm : 1 ≤ m ∨ α = 0) :
    (Fintype.card (ColoredUnfairDistribution n k x α m r) : ℤ) =
      (x : ℤ) ^ k * genStirling (α : ℤ) m r n k := by
  rw [card_coloredUnfairDistribution_eq, Nat.cast_mul, Nat.cast_pow,
    card_unfairDistribution n k α m r hαm hαr hm]
/-- Non-degenerate specialization ($\alpha = 0$) of `card_coloredUnfairDistribution`. -/
theorem card_coloredUnfairDistribution_nondeg (n k x m r : ℕ) :
    (Fintype.card (ColoredUnfairDistribution n k x 0 m r) : ℤ) =
      (x : ℤ) ^ k * genStirling (0 : ℤ) m r n k :=
  card_coloredUnfairDistribution n k x 0 m r
    (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (Or.inr rfl)

/-- Enumeration of ordered unfair distributions:
$|O(n, k; \alpha, \beta, r)| = \beta^k k!\, S(n, k; \alpha, \beta, r)$ when $\alpha \mid \beta, r$
in the degenerate case $\alpha \ne 0$. -/
theorem card_orderedUnfairDistribution (n k α β r : ℕ)
    (hαβ : α ≠ 0 → α ∣ β) (hαr : α ≠ 0 → α ∣ r) :
    (Fintype.card (OrderedUnfairDistribution n k α β r) : ℤ) =
      (β : ℤ) ^ k * (k.factorial : ℤ) * genStirling (α : ℤ) β r n k := by
  by_cases hβ : 1 ≤ β ∨ α = 0
  · rw [card_orderedUnfairDistribution_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      card_unfairDistribution n k α β r hαβ hαr hβ]
  · push Not at hβ; obtain ⟨hβ0, _⟩ := hβ; obtain rfl : β = 0 := by omega
    cases k with
    | zero => simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul,
        card_orderedUnfairDistribution_eq, card_unfairDistribution_zero,
        cast_prod_sub_mul_eq_degenerateDescFactorial hαr n, genStirling_zero_right]
    | succ k =>
      have hempty : IsEmpty (OrderedUnfairDistribution n (k + 1) α 0 r) := ⟨fun d ↦ by
        obtain ⟨b, hb⟩ := d.cell_nonempty 0
        have hc := d.cellChoice 0 b hb; simp only [Nat.zero_sub] at hc; exact Fin.elim0 hc⟩
      rw [Fintype.card_eq_zero, Nat.cast_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_mul]
/-- Non-degenerate specialization ($\alpha = 0$) of `card_orderedUnfairDistribution`. -/
theorem card_orderedUnfairDistribution_nondeg (n k β r : ℕ) :
    (Fintype.card (OrderedUnfairDistribution n k 0 β r) : ℤ) =
      (β : ℤ) ^ k * (k.factorial : ℤ) * genStirling (0 : ℤ) β r n k :=
  card_orderedUnfairDistribution n k 0 β r (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)

/-- Counterexample showing that $m \ge 1$ (or $\alpha = 0$) cannot be omitted in the combinatorial
interpretation of `ColoredUnfairDistribution`: at $(n, k, x, \alpha, m, r) = (2, 1, 1, 1, 0, 0)$,
$\alpha = 1$ divides both $m = 0$ and $r = 0$, yet `ColoredUnfairDistribution 2 1 1 1 0 0` is
empty (`Fintype.card = 0`) while `genStirling (1 : ℤ) 0 0 2 1 = -1`. -/
theorem coloredUnfairDistribution_m_zero_erratum_counterexample :
    Fintype.card (ColoredUnfairDistribution 2 1 1 1 0 0) = 0 ∧ genStirling (1 : ℤ) 0 0 2 1 = -1 ∧
      (Fintype.card (ColoredUnfairDistribution 2 1 1 1 0 0) : ℤ) ≠
        (1 : ℤ) ^ 1 * genStirling (1 : ℤ) 0 0 2 1 := by
  have hempty : IsEmpty (ColoredUnfairDistribution 2 1 1 1 0 0) := ⟨fun d ↦ by
    have hsp_empty : d.special = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
      have hc := d.specialChoice b hb; simp only [Nat.zero_sub] at hc; exact Fin.elim0 hc
    obtain ⟨B, hB_eq⟩ := Finset.card_eq_one.mp d.blocks_card
    have hB_mem : B ∈ d.blocks.parts := hB_eq ▸ Finset.mem_singleton_self B
    have hB_univ : B = Finset.univ := by
      have hsup := d.blocks.sup_parts
      rwa [hB_eq, Finset.sup_singleton, id_eq, hsp_empty, Finset.sdiff_empty] at hsup
    have hc := d.ordinaryChoice B hB_mem 1 (hB_univ ▸ Finset.mem_univ _)
      (lt_of_le_of_lt (B.min'_le 0 (hB_univ ▸ Finset.mem_univ _)) (by decide))
    simp only [Nat.zero_sub] at hc; exact Fin.elim0 hc⟩
  have hcard : Fintype.card (ColoredUnfairDistribution 2 1 1 1 0 0) = 0 := Fintype.card_eq_zero
  have hstirl : genStirling (1 : ℤ) 0 0 2 1 = -1 := by simp
  refine ⟨hcard, hstirl, ?_⟩; rw [hcard, hstirl]; decide

/-- Counterexample to omitting the coloring factor $x^k$ in `\label{definition:2021}`
(`Dowling.tex:300-310`): at $(n, k, x, \alpha, m, r) = (1, 1, 2, 0, 1, 0)$, coloring the single
non-empty ordinary cell in $x = 2$ colors gives $2$ distributions, whereas $S(1, 1; 0, 1, 0) = 1$.
-/
theorem coloredUnfairDistribution_xk_erratum_counterexample :
    (Fintype.card (ColoredUnfairDistribution 1 1 2 0 1 0) : ℤ) = 2 ∧
      genStirling (0 : ℤ) 1 0 1 1 = 1 ∧
      (Fintype.card (ColoredUnfairDistribution 1 1 2 0 1 0) : ℤ) ≠
        genStirling (0 : ℤ) 1 0 1 1 := by
  have hcard : (Fintype.card (ColoredUnfairDistribution 1 1 2 0 1 0) : ℤ) = 2 := by
    rw [card_coloredUnfairDistribution_nondeg]
    simp
  have hstirl : genStirling (0 : ℤ) 1 0 1 1 = 1 := by simp
  exact ⟨hcard, hstirl, by rw [hcard, hstirl]; decide⟩

end Papers.arxiv_2510_20684
