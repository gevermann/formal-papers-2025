module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin R. Saoub, Michael Weselcouch, Trey
   Wilhoit, Jackson Wills, "The Flood Polynomial of a Graph", arXiv:2504.04233,
   https://arxiv.org/abs/2504.04233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04233.Compositions
public import Papers.arxiv_2504_04233.LeafReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Centipede Graphs and Factorization into Path Flood Polynomials

Formalizes Section 5.2 (`\label{centipede}`) of `arXiv:2504.04233` under standard Lean axioms:

- **Centipede graphs (`centipedeGraph`)**: starting from `pathGraph (s + 1)` and attaching four
  leaves to spine vertex $v_{d + 1}$ (0-based index `d`) for each descent $d \in D(\alpha)$ of
  $\alpha \vDash s$.
- **Theorem `\label{Cent Polynomial}`**: inductive leaf reduction proves that
  $F_{\mathrm{CEN}_\alpha}(x)$ equals the flood polynomial of a disjoint union of
  $2\ell(\alpha) - 1$ path graphs
  $(F_{P_3}(x))^{\ell(\alpha) - 1} \prod_{j=1}^{\ell(\alpha)} F_{P_{\alpha_j + 1}}(x)$.
- **Corollaries**: partition invariance ($\alpha, \beta \sim \lambda$) and the Fibonacci-product
  cardinality formula
  $|\mathcal{F}(\mathrm{CEN}_\alpha)| = f_3^{\ell(\alpha) - 1} \prod_j f_{\alpha_j + 1}$.

## Main declarations

- `Papers.«arxiv-2504.04233».centipedeGraph`, `card_centipedeGraph`, `tailComposition`,
  `centipedePathLen`, `floodPolynomial_centipedeGraph_step`,
  `floodPolynomial_centipedeGraph_eq_sigmaGraph`, `floodPolynomial_centipedeGraph`,
  `floodPolynomial_centipedeGraph_eq_of_compHasPartition`, `card_floodFinsets_centipedeGraph`.

## Source correspondence

Formalizes Section 5.2 (`\label{centipede}`, `\label{Cent Polynomial}` and its two corollaries)
of `arXiv:2504.04233` (`main.tex`).

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv-2504.04233/OpenQuestions.lean` for
a remark on applying Lemma `\label{Shaboingboing}` inside the proof of Theorem
`\label{Cent Polynomial}` when $\alpha_1 = 1$; both Lemma `\label{Shaboingboing}` and Theorem
`\label{Cent Polynomial}` hold as stated.
-/

@[expose] public section

namespace Papers.arxiv_2504_04233

open SimpleGraph

section CompositionHelpers

private lemma length_pos_of_pos {s : ℕ} (hs : 1 ≤ s) (α : Composition s) : 1 ≤ α.length := by
  have := card_compDescentFinset hs α; omega

private lemma blocksFun_eq_sum_of_length_eq_one {s : ℕ} (α : Composition s)
    (h : α.length = 1) : α.blocksFun ⟨0, by omega⟩ = s := by
  have h1 := α.sizeUpTo_succ' ⟨0, by omega⟩
  simp only [α.sizeUpTo_zero, zero_add] at h1
  rw [← h1, show (1 : ℕ) = α.length from h.symm, α.sizeUpTo_length]

lemma prod_blocksFun_eq_list_map_prod {M : Type*} [CommMonoid M] {s : ℕ}
    (α : Composition s) (f : ℕ → M) :
    (∏ j : Fin α.length, f (α.blocksFun j)) = (α.blocks.map f).prod := by
  have hlen : (List.finRange α.length).map (fun j : Fin α.length ↦ α.blocksFun j) = α.blocks := by
    refine List.ext_getElem (by simp [α.blocks_length]) fun i hi1 hi2 ↦ ?_
    simp [Composition.blocksFun]
  have hmap : (List.finRange α.length).map (fun j : Fin α.length ↦ f (α.blocksFun j)) =
      α.blocks.map f := by
    rw [← hlen, List.map_map]; rfl
  rw [Finset.prod_eq_multiset_prod, Fin.univ_def]
  simp only [Multiset.map_coe, Multiset.prod_coe, hmap]

lemma prod_blocksFun_eq_of_compHasPartition {M : Type*} [CommMonoid M] {s : ℕ}
    {α β : Composition s} {μ : Nat.Partition s}
    (hα : CompHasPartition α μ) (hβ : CompHasPartition β μ) (f : ℕ → M) :
    (∏ j : Fin α.length, f (α.blocksFun j)) = ∏ j : Fin β.length, f (β.blocksFun j) := by
  rw [prod_blocksFun_eq_list_map_prod, prod_blocksFun_eq_list_map_prod]
  exact ((blocks_perm_of_compHasPartition hα hβ).map f).prod_eq

end CompositionHelpers

section CentipedeGraph

/-- The centipede graph $\mathrm{CEN}_\alpha$ associated with `α : Composition s`: spine vertices
`Fin (s + 1)` forming `pathGraph (s + 1)` with four leaves attached to spine vertex `d` for each
`d ∈ compDescentFinset α`. -/
def centipedeGraph {s : ℕ} (α : Composition s) :
    SimpleGraph (Fin (s + 1) ⊕ (compDescentFinset α × Fin 4)) where
  Adj u v := match u, v with
    | .inl i, .inl j => (pathGraph (s + 1)).Adj i j
    | .inl i, .inr (d, _) => (i : ℕ) = d.1
    | .inr (d, _), .inl j => (j : ℕ) = d.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (i | ⟨d, r⟩) (j | ⟨d', r'⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (i | ⟨d, r⟩) h
    · exact (pathGraph (s + 1)).loopless.irrefl i h
    · exact h⟩

lemma centipedeGraph_def {s : ℕ} (α : Composition s) :
    (centipedeGraph α).Adj = fun u v ↦ match u, v with
      | .inl i, .inl j => (pathGraph (s + 1)).Adj i j
      | .inl i, .inr (d, _) => (i : ℕ) = d.1
      | .inr (d, _), .inl j => (j : ℕ) = d.1
      | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma centipedeGraph_adj_inl_inl {s : ℕ} {α : Composition s} {i j : Fin (s + 1)} :
    (centipedeGraph α).Adj (.inl i) (.inl j) ↔ (pathGraph (s + 1)).Adj i j := Iff.rfl

@[simp, grind =] lemma centipedeGraph_adj_inl_inr {s : ℕ} {α : Composition s} {i : Fin (s + 1)}
    {x : compDescentFinset α × Fin 4} :
    (centipedeGraph α).Adj (.inl i) (.inr x) ↔ (i : ℕ) = x.1.1 := Iff.rfl

@[simp, grind =] lemma centipedeGraph_adj_inr_inl {s : ℕ} {α : Composition s}
    {x : compDescentFinset α × Fin 4} {j : Fin (s + 1)} :
    (centipedeGraph α).Adj (.inr x) (.inl j) ↔ (j : ℕ) = x.1.1 := Iff.rfl

@[simp] lemma centipedeGraph_adj_inr_inr {s : ℕ} {α : Composition s}
    {x y : compDescentFinset α × Fin 4} :
    ¬ (centipedeGraph α).Adj (.inr x) (.inr y) := id

/- Global `DecidableRel` instance on `(centipedeGraph α).Adj` is safe because it is keyed on the
project constant `centipedeGraph`. -/
/-- Adjacency in `centipedeGraph α` is decidable. -/
instance instDecidableRelCentipedeGraphAdj {s : ℕ} (α : Composition s) :
    DecidableRel (centipedeGraph α).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((pathGraph (s + 1)).Adj i j))
  | .inl i, .inr x => inferInstanceAs (Decidable ((i : ℕ) = x.1.1))
  | .inr x, .inl j => inferInstanceAs (Decidable ((j : ℕ) = x.1.1))
  | .inr _, .inr _ => instDecidableFalse

/-- Vertex count of `centipedeGraph α` (`1 ≤ s`): `(s + 1) + 4 * (α.length - 1)`. -/
theorem card_centipedeGraph {s : ℕ} (hs : 1 ≤ s) (α : Composition s) :
    Fintype.card (Fin (s + 1) ⊕ (compDescentFinset α × Fin 4)) =
      (s + 1) + 4 * (α.length - 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have hc := card_compDescentFinset hs α
  omega

lemma isLeaf_centipedeGraph_inr {s : ℕ} (α : Composition s) (x : compDescentFinset α × Fin 4) :
    (centipedeGraph α).IsLeaf (.inr x) := by
  have hd := Finset.mem_Icc.mp (compDescentFinset_subset_Icc α x.1.2)
  refine ⟨.inl ⟨x.1.1, by omega⟩, by simp, fun w hw ↦ ?_⟩
  rcases w with j | y
  · simp only [centipedeGraph_adj_inr_inl] at hw
    exact congrArg Sum.inl (Fin.ext hw)
  · exact False.elim (centipedeGraph_adj_inr_inr hw)

/-- When `α.length = 1`, `compDescentFinset α` is empty and
`centipedeGraph α ≃g pathGraph (s + 1)`. -/
def centipedeLengthOneIso {s : ℕ} (hs : 1 ≤ s) (α : Composition s) (h : α.length = 1) :
    centipedeGraph α ≃g pathGraph (s + 1) where
  toEquiv :=
    have hcard : (compDescentFinset α).card = 0 := by have := card_compDescentFinset hs α; omega
    have hemp : compDescentFinset α = ∅ := Finset.card_eq_zero.mp hcard
    { toFun := Sum.elim id fun x ↦ absurd x.1.2 (by simp [hemp])
      invFun := Sum.inl
      left_inv := fun u ↦ by
        rcases u with i | x
        · rfl
        · exact absurd x.1.2 (by simp [hemp])
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {a b} ↦ by
    have hcard : (compDescentFinset α).card = 0 := by have := card_compDescentFinset hs α; omega
    have hemp : compDescentFinset α = ∅ := Finset.card_eq_zero.mp hcard
    rcases a with i | x
    · rcases b with j | y
      · rfl
      · exact absurd y.1.2 (by simp [hemp])
    · exact absurd x.1.2 (by simp [hemp])

/-- The tail composition $(\alpha_2, \dots, \alpha_{\ell(\alpha)})$ of `s - α₁` when
`2 ≤ α.length`. -/
def tailComposition {s : ℕ} (α : Composition s) (h : 2 ≤ α.length) :
    Composition (s - α.blocksFun ⟨0, by omega⟩) where
  blocks := α.blocks.tail
  blocks_pos := fun hx ↦ α.blocks_pos (List.mem_of_mem_tail hx)
  blocks_sum := by
    have hne : α.blocks ≠ [] := List.ne_nil_of_length_pos (by rw [α.blocks_length]; omega)
    have hcons := List.cons_head_tail hne
    have hhead : α.blocks.head hne = α.blocksFun ⟨0, by omega⟩ := by
      simp [List.head_eq_getElem, Composition.blocksFun]
    have hsum : α.blocks.head hne + α.blocks.tail.sum = s := by
      calc α.blocks.head hne + α.blocks.tail.sum
          = (α.blocks.head hne :: α.blocks.tail).sum := (List.sum_cons).symm
        _ = α.blocks.sum := by rw [hcons]
        _ = s := α.blocks_sum
    omega

lemma tailComposition_length {s : ℕ} (α : Composition s) (h : 2 ≤ α.length) :
    (tailComposition α h).length = α.length - 1 := by
  rw [← Composition.blocks_length, tailComposition, List.length_tail, α.blocks_length]

lemma tailComposition_blocksFun {s : ℕ} (α : Composition s) (h : 2 ≤ α.length)
    (k : Fin (tailComposition α h).length) :
    (tailComposition α h).blocksFun k = α.blocksFun ⟨k.1 + 1, by
      have hk := k.isLt; have hlen := tailComposition_length α h; omega⟩ := by
  have hk := k.isLt; have hlen := tailComposition_length α h; have hbl := α.blocks_length
  change α.blocks.tail[k.1] = α.blocks[k.1 + 1]'(by omega)
  exact List.getElem_tail _

lemma tailComposition_sizeUpTo {s : ℕ} (α : Composition s) (h : 2 ≤ α.length) (k : ℕ) :
    (tailComposition α h).sizeUpTo k + α.blocksFun ⟨0, by omega⟩ = α.sizeUpTo (k + 1) := by
  induction k with
  | zero =>
    have h1 := α.sizeUpTo_succ' ⟨0, by omega⟩
    simp only [α.sizeUpTo_zero, zero_add] at h1
    rw [Composition.sizeUpTo_zero, zero_add, h1]
  | succ k ih =>
    by_cases hk : k < (tailComposition α h).length
    · have hk' : k + 1 < α.length := by rw [tailComposition_length] at hk; omega
      rw [(tailComposition α h).sizeUpTo_succ' ⟨k, hk⟩,
        α.sizeUpTo_succ' ⟨k + 1, hk'⟩, tailComposition_blocksFun]
      change (tailComposition α h).sizeUpTo k + α.blocksFun ⟨k + 1, hk'⟩ +
          α.blocksFun ⟨0, by omega⟩ =
        α.sizeUpTo (k + 1) + α.blocksFun ⟨k + 1, hk'⟩
      omega
    · have hlen := tailComposition_length α h
      have h1 : (tailComposition α h).sizeUpTo (k + 1) = s - α.blocksFun ⟨0, by omega⟩ :=
        (tailComposition α h).sizeUpTo_ofLength_le (k + 1) (by omega)
      have h2 : α.sizeUpTo (k + 2) = s := α.sizeUpTo_ofLength_le (k + 2) (by omega)
      have hle : α.blocksFun ⟨0, by omega⟩ ≤ s := α.blocksFun_le _
      rw [h1, show k + 1 + 1 = k + 2 from rfl, h2]
      exact Nat.sub_add_cancel hle

private lemma first_block_lt_sum {s : ℕ} (α : Composition s) (h : 2 ≤ α.length) :
    α.blocksFun ⟨0, by omega⟩ < s := by
  have h1 := α.sizeUpTo_succ' ⟨0, by omega⟩
  simp only [α.sizeUpTo_zero, zero_add] at h1
  have hst := α.sizeUpTo_strict_mono (by omega : 1 < α.length)
  rw [show (1 : ℕ) + 1 = 2 from rfl] at hst
  have hle := α.monotone_sizeUpTo (by omega : 2 ≤ α.length)
  rw [α.sizeUpTo_length] at hle
  omega

private lemma first_block_pos {s : ℕ} (α : Composition s) (h : 2 ≤ α.length) :
    1 ≤ α.blocksFun ⟨0, by omega⟩ :=
  α.blocks_pos (α.blocksFun_mem_blocks ⟨0, by omega⟩)

private lemma first_block_mem_compDescentFinset {s : ℕ} (α : Composition s) (h : 2 ≤ α.length) :
    α.blocksFun ⟨0, by omega⟩ ∈ compDescentFinset α := by
  refine mem_compDescentFinset_iff.mpr ⟨1, le_rfl, h, ?_⟩
  have h1 := α.sizeUpTo_succ' ⟨0, by omega⟩
  simp only [α.sizeUpTo_zero, zero_add] at h1
  exact h1

private lemma first_block_le_mem_compDescentFinset {s : ℕ} {α : Composition s}
    (h : 2 ≤ α.length) {d : ℕ} (hd : d ∈ compDescentFinset α) :
    α.blocksFun ⟨0, by omega⟩ ≤ d := by
  obtain ⟨k, hk1, _, rfl⟩ := mem_compDescentFinset_iff.mp hd
  have h1 := α.sizeUpTo_succ' ⟨0, by omega⟩
  simp only [α.sizeUpTo_zero, zero_add] at h1
  rw [← h1]
  exact α.monotone_sizeUpTo hk1

private lemma mem_compDescentFinset_tailComposition {s : ℕ} {α : Composition s}
    (h : 2 ≤ α.length) {x : ℕ} (hx : 1 ≤ x) :
    x ∈ compDescentFinset (tailComposition α h) ↔
      x + α.blocksFun ⟨0, by omega⟩ ∈ compDescentFinset α := by
  simp only [mem_compDescentFinset_iff, tailComposition_length]
  constructor
  · rintro ⟨k, hk1, hklen, rfl⟩
    exact ⟨k + 1, by omega, by omega, (tailComposition_sizeUpTo α h k).symm⟩
  · rintro ⟨k, hk1, hklen, heq⟩
    by_cases hk1' : k = 1
    · subst hk1'
      have h1 := α.sizeUpTo_succ' ⟨0, by omega⟩
      simp only [α.sizeUpTo_zero, zero_add] at h1
      omega
    · refine ⟨k - 1, by omega, by omega, ?_⟩
      have hsub := tailComposition_sizeUpTo α h (k - 1)
      rw [show k - 1 + 1 = k by omega] at hsub
      omega

private noncomputable def centipedeLeafReductionIso {s : ℕ} (α : Composition s)
    (h : 2 ≤ α.length) :
    let a₀ := α.blocksFun ⟨0, by omega⟩
    let d₀ : compDescentFinset α := ⟨a₀, first_block_mem_compDescentFinset α h⟩
    let v : Fin (s + 1) ⊕ (compDescentFinset α × Fin 4) :=
      .inl ⟨a₀, by have := first_block_lt_sum α h; omega⟩
    let l : Fin 2 → Fin (s + 1) ⊕ (compDescentFinset α × Fin 4) :=
      ![.inr (d₀, 0), .inr (d₀, 1)]
    let g : Fin 2 → Fin (s + 1) ⊕ (compDescentFinset α × Fin 4) :=
      ![.inl ⟨a₀ - 1, by have := first_block_lt_sum α h; omega⟩,
        .inl ⟨a₀ + 1, by have := first_block_lt_sum α h; omega⟩]
    let lp : Fin 2 → Fin (s + 1) ⊕ (compDescentFinset α × Fin 4) :=
      ![.inr (d₀, 2), .inr (d₀, 3)]
    leafReducedGraph (centipedeGraph α) v l g lp ≃g
      (pathGraph (a₀ + 1) ⊕g centipedeGraph (tailComposition α h)) := by
  classical
  intro a₀ d₀ v l g lp
  have ha0_pos : 1 ≤ a₀ := first_block_pos α h
  have ha0_lt : a₀ < s := first_block_lt_sum α h
  let s' := s - a₀
  let α' := tailComposition α h
  let V := Fin (s + 1) ⊕ (compDescentFinset α × Fin 4)
  let V' := {x : V // x ≠ v ∧ x ≠ lp 0 ∧ x ≠ lp 1}
  let W := Fin (a₀ + 1) ⊕ (Fin (s' + 1) ⊕ (compDescentFinset α' × Fin 4))
  let toFun : V' → W := fun ⟨x, hx⟩ ↦
    match x with
    | .inl i =>
      if hi : (i : ℕ) < a₀ then .inl ⟨i.1, by omega⟩
      else .inr (.inl ⟨i.1 - a₀, by omega⟩)
    | .inr (d, r) =>
      if hd : d.1 = a₀ then
        if r = 0 then .inl ⟨a₀, by omega⟩
        else .inr (.inl ⟨0, Nat.succ_pos _⟩)
      else
        have hgt : a₀ < d.1 :=
          lt_of_le_of_ne (first_block_le_mem_compDescentFinset h d.2) (Ne.symm hd)
        have hmem : d.1 - a₀ ∈ compDescentFinset α' :=
          (mem_compDescentFinset_tailComposition h (by omega)).mpr <| by
            rw [Nat.sub_add_cancel hgt.le]; exact d.2
        .inr (.inr (⟨d.1 - a₀, hmem⟩, r))
  let invFun : W → V' := fun y ↦
    match y with
    | .inl j =>
      if hj : (j : ℕ) < a₀ then
        ⟨.inl ⟨j.1, by omega⟩, by
          refine ⟨fun heq ↦ ?_, by simp [lp], by simp [lp]⟩
          have hv := congrArg (fun z : V ↦ match z with | .inl i => (i : ℕ) | .inr _ => 0) heq
          dsimp [v] at hv; omega⟩
      else
        ⟨.inr (d₀, 0), by
          refine ⟨by simp [v], fun heq ↦ ?_, fun heq ↦ ?_⟩ <;>
            have hv := congrArg (fun z : V ↦ match z with | .inl _ => 0 | .inr p => (p.2 : ℕ))
              heq <;>
            dsimp [lp] at hv <;> omega⟩
    | .inr (.inl j) =>
      if hj : (j : ℕ) = 0 then
        ⟨.inr (d₀, 1), by
          refine ⟨by simp [v], fun heq ↦ ?_, fun heq ↦ ?_⟩ <;>
            have hv := congrArg (fun z : V ↦ match z with | .inl _ => 0 | .inr p => (p.2 : ℕ))
              heq <;>
            dsimp [lp] at hv <;> omega⟩
      else
        ⟨.inl ⟨a₀ + j.1, by omega⟩, by
          refine ⟨fun heq ↦ ?_, by simp [lp], by simp [lp]⟩
          have hv := congrArg (fun z : V ↦ match z with | .inl i => (i : ℕ) | .inr _ => 0) heq
          dsimp [v] at hv; omega⟩
    | .inr (.inr (d', r)) =>
      have hd'_pos : 1 ≤ d'.1 := (Finset.mem_Icc.mp (compDescentFinset_subset_Icc α' d'.2)).1
      have hmem : d'.1 + a₀ ∈ compDescentFinset α :=
        (mem_compDescentFinset_tailComposition h hd'_pos).mp d'.2
      ⟨.inr (⟨d'.1 + a₀, hmem⟩, r), by
        refine ⟨by simp [v], ?_, ?_⟩ <;> intro heq <;>
          have hv := congrArg (fun z : V ↦ match z with | .inl _ => 0 | .inr p => p.1.1) heq <;>
          dsimp [lp, d₀] at hv <;> omega⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨x, hxv, hx0, hx1⟩
    rcases x with i | ⟨d, r⟩
    · have hine : (i : ℕ) ≠ a₀ := fun hval ↦ hxv (congrArg Sum.inl (Fin.ext hval))
      dsimp only [toFun]
      split_ifs with hi
      · simp only [invFun]
        have hlt : ((⟨i.1, by omega⟩ : Fin (a₀ + 1)) : ℕ) < a₀ := hi
        simp only [hlt, ↓reduceDIte]
      · simp only [invFun]
        have hne : ((⟨i.1 - a₀, by omega⟩ : Fin (s' + 1)) : ℕ) ≠ 0 := by dsimp; omega
        simp only [hne, ↓reduceDIte]
        exact Subtype.ext (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
    · dsimp only [toFun]
      split_ifs with hd hr
      · subst hr
        simp only [invFun, lt_irrefl, ↓reduceDIte]
        exact Subtype.ext (congrArg Sum.inr (Prod.ext (Subtype.ext hd.symm) rfl))
      · have hd0 : d = d₀ := Subtype.ext hd
        subst hd0
        have hr1 : r = 1 := by
          fin_cases r
          · exact absurd rfl hr
          · rfl
          · exact absurd rfl hx0
          · exact absurd rfl hx1
        subst hr1
        simp only [invFun, ↓reduceDIte]
      · simp only [invFun]
        have hgt : a₀ < d.1 :=
          lt_of_le_of_ne (first_block_le_mem_compDescentFinset h d.2) (Ne.symm hd)
        exact Subtype.ext (congrArg Sum.inr (Prod.ext (Subtype.ext (by dsimp; omega)) rfl))
  have hright : Function.RightInverse invFun toFun := by
    rintro (j | (j | ⟨d', r⟩))
    · dsimp only [invFun]
      split_ifs with hj
      · simp only [toFun, hj, ↓reduceDIte]
      · have hj_eq : (j : ℕ) = a₀ := by have := j.isLt; omega
        simp only [toFun, d₀, ↓reduceDIte]; exact congrArg Sum.inl (Fin.ext hj_eq.symm)
    · dsimp only [invFun]
      split_ifs with hj
      · simp only [toFun, d₀, ↓reduceDIte]
        exact congrArg Sum.inr (congrArg Sum.inl (Fin.ext hj.symm))
      · have hnot : ¬ (a₀ + j.1 < a₀) := by omega
        simp only [toFun, hnot, ↓reduceDIte]
        exact congrArg Sum.inr (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
    · dsimp only [invFun, toFun]
      have hd'_pos : 1 ≤ d'.1 := (Finset.mem_Icc.mp (compDescentFinset_subset_Icc α' d'.2)).1
      have hne : d'.1 + a₀ ≠ a₀ := by omega
      simp only [hne, ↓reduceDIte]
      exact congrArg Sum.inr (congrArg Sum.inr (Prod.ext (Subtype.ext (by dsimp; omega)) rfl))
  let toAdj := fun a b : V' ↦
    (pathGraph (a₀ + 1) ⊕g centipedeGraph α').Adj (toFun a) (toFun b)
  have hto_inl_lt : ∀ (i : Fin (s + 1)) (hxi) (hi : (i : ℕ) < a₀),
      toFun ⟨.inl i, hxi⟩ = .inl ⟨i.1, by omega⟩ := fun i hxi hi ↦ by
    simp only [toFun, hi, ↓reduceDIte]
  have hto_inl_ge : ∀ (i : Fin (s + 1)) (hxi) (hi : ¬ (i : ℕ) < a₀),
      toFun ⟨.inl i, hxi⟩ = .inr (.inl ⟨i.1 - a₀, by omega⟩) := fun i hxi hi ↦ by
    simp only [toFun, hi, ↓reduceDIte]
  have hto_inr_zero : ∀ hxi,
      toFun ⟨.inr (d₀, 0), hxi⟩ = .inl ⟨a₀, by omega⟩ := fun hxi ↦ by
    simp only [toFun, d₀, ↓reduceDIte, ↓reduceIte]
  have hto_inr_one : ∀ hxi,
      toFun ⟨.inr (d₀, 1), hxi⟩ = .inr (.inl ⟨0, Nat.succ_pos _⟩) := fun hxi ↦ by
    simp only [toFun, d₀, ↓reduceDIte, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have hto_inr_ne : ∀ (d : compDescentFinset α) (r : Fin 4) (hxi) (hd : d.1 ≠ a₀),
      ∃ hmem : d.1 - a₀ ∈ compDescentFinset α',
        toFun ⟨.inr (d, r), hxi⟩ = .inr (.inr (⟨d.1 - a₀, hmem⟩, r)) := fun d r hxi hd ↦ by
    have hgt : a₀ < d.1 :=
      lt_of_le_of_ne (first_block_le_mem_compDescentFinset h d.2) (Ne.symm hd)
    have hmem : d.1 - a₀ ∈ compDescentFinset α' :=
      (mem_compDescentFinset_tailComposition h (by omega)).mpr <| by
        rw [Nat.sub_add_cancel hgt.le]; exact d.2
    exact ⟨hmem, by simp only [toFun, hd, ↓reduceDIte]⟩
  have hL : ∀ u v' : V,
      (∃ k : Fin 2, (u = l k ∧ v' = g k) ∨ (u = g k ∧ v' = l k)) ↔
        ((u = .inr (d₀, 0) ∧ v' = .inl ⟨a₀ - 1, by omega⟩) ∨
         (u = .inl ⟨a₀ - 1, by omega⟩ ∧ v' = .inr (d₀, 0))) ∨
        ((u = .inr (d₀, 1) ∧ v' = .inl ⟨a₀ + 1, by omega⟩) ∨
         (u = .inl ⟨a₀ + 1, by omega⟩ ∧ v' = .inr (d₀, 1))) := by
    intro u v'; simp only [Fin.exists_fin_two, l, g, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hinl_inr : ∀ (ia : Fin (s + 1)) (hxa : (.inl ia : V) ≠ v ∧ _ ∧ _)
      (db : compDescentFinset α) (rb : Fin 4) (hxb : (.inr (db, rb) : V) ≠ v ∧ _ ∧ _),
      toAdj ⟨.inl ia, hxa⟩ ⟨.inr (db, rb), hxb⟩ ↔
        (leafReducedGraph (centipedeGraph α) v l g lp).Adj
          ⟨.inl ia, hxa⟩ ⟨.inr (db, rb), hxb⟩ := by
    intro ia hxa db rb hxb
    have hia : (ia : ℕ) ≠ a₀ := fun heq ↦ hxa.1 (congrArg Sum.inl (Fin.ext heq))
    dsimp only [toAdj]
    by_cases ha : (ia : ℕ) < a₀ <;> by_cases hdb : db.1 = a₀
    · have hdb0 : db = d₀ := Subtype.ext hdb
      subst hdb0
      have hrb : rb = 0 ∨ rb = 1 := by
        fin_cases rb
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hxb.2.1
        · exact absurd rfl hxb.2.2
      rcases hrb with rfl | rfl
      · rw [hto_inl_lt ia hxa ha, hto_inr_zero hxb]
        simp only [sum_adj, pathGraph_adj, leafReducedGraph_adj, centipedeGraph_adj_inl_inr, hL]
        constructor
        · intro hp; right; refine ⟨by simp, Or.inl (Or.inr ⟨?_, trivial⟩)⟩
          exact congrArg Sum.inl (Fin.ext (by dsimp at hp ⊢; omega))
        · rintro (had | ⟨_, (⟨h', _⟩ | ⟨hi_eq, _⟩) | (⟨h', _⟩ | ⟨_, h'⟩)⟩)
          · dsimp [d₀] at had; omega
          · cases h'
          · have hv := congrArg
              (fun z : V ↦ match z with | .inl i => (i : ℕ) | .inr _ => 0) hi_eq
            dsimp at hv ⊢; omega
          · cases h'
          · cases h'
      · rw [hto_inl_lt ia hxa ha, hto_inr_one hxb]
        simp only [sum_adj, leafReducedGraph_adj, centipedeGraph_adj_inl_inr, hL]
        refine iff_of_false id ?_
        rintro (had | ⟨_, (⟨h', _⟩ | ⟨_, h'⟩) | (⟨h', _⟩ | ⟨hi_eq, _⟩)⟩)
        · dsimp [d₀] at had; omega
        · cases h'
        · cases h'
        · cases h'
        · have hv := congrArg
            (fun z : V ↦ match z with | .inl i => (i : ℕ) | .inr _ => 0) hi_eq
          dsimp at hv; omega
    · have hgt : a₀ < db.1 :=
        lt_of_le_of_ne (first_block_le_mem_compDescentFinset h db.2) (Ne.symm hdb)
      obtain ⟨_, hto⟩ := hto_inr_ne db rb hxb hdb
      rw [hto_inl_lt ia hxa ha, hto]
      simp only [sum_adj, leafReducedGraph_adj, centipedeGraph_adj_inl_inr, hL]
      refine iff_of_false id ?_
      rintro (had | ⟨_, (⟨h', _⟩ | ⟨_, h'⟩) | (⟨h', _⟩ | ⟨_, h'⟩)⟩)
      · omega
      · cases h'
      · have hv := congrArg (fun z : V ↦ match z with | .inl _ => 0 | .inr p => p.1.1) h'
        dsimp [d₀] at hv; exact hdb hv
      · cases h'
      · have hv := congrArg (fun z : V ↦ match z with | .inl _ => 0 | .inr p => p.1.1) h'
        dsimp [d₀] at hv; exact hdb hv
    · have hdb0 : db = d₀ := Subtype.ext hdb
      subst hdb0
      have ha_gt : a₀ < ia.1 := by omega
      have hrb : rb = 0 ∨ rb = 1 := by
        fin_cases rb
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hxb.2.1
        · exact absurd rfl hxb.2.2
      rcases hrb with rfl | rfl
      · rw [hto_inl_ge ia hxa ha, hto_inr_zero hxb]
        simp only [sum_adj, leafReducedGraph_adj, centipedeGraph_adj_inl_inr, hL]
        refine iff_of_false id ?_
        rintro (had | ⟨_, (⟨h', _⟩ | ⟨hi_eq, _⟩) | (⟨h', _⟩ | ⟨_, h'⟩)⟩)
        · dsimp [d₀] at had; omega
        · cases h'
        · have hv := congrArg
            (fun z : V ↦ match z with | .inl i => (i : ℕ) | .inr _ => 0) hi_eq
          dsimp at hv; omega
        · cases h'
        · cases h'
      · rw [hto_inl_ge ia hxa ha, hto_inr_one hxb]
        simp only [sum_adj, centipedeGraph_adj_inl_inl, pathGraph_adj, leafReducedGraph_adj,
          centipedeGraph_adj_inl_inr, hL]
        constructor
        · intro hp; right; refine ⟨by simp, Or.inr (Or.inr ⟨?_, trivial⟩)⟩
          exact congrArg Sum.inl (Fin.ext (by dsimp at hp ⊢; omega))
        · rintro (had | ⟨_, (⟨h', _⟩ | ⟨_, h'⟩) | (⟨h', _⟩ | ⟨hi_eq, _⟩)⟩)
          · dsimp [d₀] at had; omega
          · cases h'
          · cases h'
          · cases h'
          · have hv := congrArg
              (fun z : V ↦ match z with | .inl i => (i : ℕ) | .inr _ => 0) hi_eq
            dsimp at hv ⊢; omega
    · have ha_gt : a₀ < ia.1 := by omega
      have hgt : a₀ < db.1 :=
        lt_of_le_of_ne (first_block_le_mem_compDescentFinset h db.2) (Ne.symm hdb)
      obtain ⟨_, hto⟩ := hto_inr_ne db rb hxb hdb
      rw [hto_inl_ge ia hxa ha, hto]
      simp only [sum_adj, centipedeGraph_adj_inl_inr, leafReducedGraph_adj, hL]
      constructor
      · intro heq; left; omega
      · rintro (heq | ⟨_, (⟨h', _⟩ | ⟨_, h'⟩) | (⟨h', _⟩ | ⟨_, h'⟩)⟩)
        · omega
        · cases h'
        · have hv := congrArg (fun z : V ↦ match z with | .inl _ => 0 | .inr p => p.1.1) h'
          dsimp [d₀] at hv; exact absurd hv hdb
        · cases h'
        · have hv := congrArg (fun z : V ↦ match z with | .inl _ => 0 | .inr p => p.1.1) h'
          dsimp [d₀] at hv; exact absurd hv hdb
  refine { toEquiv := { toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright }
           map_rel_iff' := fun {a b} ↦ ?_ }
  rcases a with ⟨xa, hxa⟩; rcases b with ⟨xb, hxb⟩
  change toAdj ⟨xa, hxa⟩ ⟨xb, hxb⟩ ↔
    (leafReducedGraph (centipedeGraph α) v l g lp).Adj ⟨xa, hxa⟩ ⟨xb, hxb⟩
  rcases xa with ia | ⟨da, ra⟩ <;> rcases xb with ib | ⟨db, rb⟩
  · have hia : (ia : ℕ) ≠ a₀ := fun heq ↦ hxa.1 (congrArg Sum.inl (Fin.ext heq))
    have hib : (ib : ℕ) ≠ a₀ := fun heq ↦ hxb.1 (congrArg Sum.inl (Fin.ext heq))
    dsimp only [toAdj]
    by_cases h1 : (ia : ℕ) < a₀ <;> by_cases h2 : (ib : ℕ) < a₀
    · rw [hto_inl_lt ia hxa h1, hto_inl_lt ib hxb h2]
      simp only [sum_adj, pathGraph_adj, leafReducedGraph_adj, centipedeGraph_adj_inl_inl, hL]
      refine ⟨fun hp ↦ Or.inl hp, fun hp ↦ hp.elim id fun ⟨_, hadd⟩ ↦ ?_⟩
      rcases hadd with (⟨h', _⟩ | ⟨_, h'⟩) | (⟨h', _⟩ | ⟨_, h'⟩) <;> cases h'
    · have hib_gt : a₀ < ib.1 := by omega
      rw [hto_inl_lt ia hxa h1, hto_inl_ge ib hxb h2]
      simp only [sum_adj, leafReducedGraph_adj, centipedeGraph_adj_inl_inl, pathGraph_adj, hL]
      refine iff_of_false id ?_
      rintro (hp | ⟨_, (⟨h', _⟩ | ⟨_, h'⟩) | (⟨h', _⟩ | ⟨_, h'⟩)⟩)
      · omega
      · cases h'
      · cases h'
      · cases h'
      · cases h'
    · have hia_gt : a₀ < ia.1 := by omega
      rw [hto_inl_ge ia hxa h1, hto_inl_lt ib hxb h2]
      simp only [sum_adj, leafReducedGraph_adj, centipedeGraph_adj_inl_inl, pathGraph_adj, hL]
      refine iff_of_false id ?_
      rintro (hp | ⟨_, (⟨h', _⟩ | ⟨_, h'⟩) | (⟨h', _⟩ | ⟨_, h'⟩)⟩)
      · omega
      · cases h'
      · cases h'
      · cases h'
      · cases h'
    · have hia_gt : a₀ < ia.1 := by omega
      have hib_gt : a₀ < ib.1 := by omega
      rw [hto_inl_ge ia hxa h1, hto_inl_ge ib hxb h2]
      simp only [sum_adj, centipedeGraph_adj_inl_inl, pathGraph_adj, leafReducedGraph_adj, hL]
      constructor
      · intro hp; left; omega
      · rintro (hp | ⟨_, (⟨h', _⟩ | ⟨_, h'⟩) | (⟨h', _⟩ | ⟨_, h'⟩)⟩)
        · omega
        · cases h'
        · cases h'
        · cases h'
        · cases h'
  · exact hinl_inr ia hxa db rb hxb
  · rw [show toAdj ⟨.inr (da, ra), hxa⟩ ⟨.inl ib, hxb⟩ ↔
          toAdj ⟨.inl ib, hxb⟩ ⟨.inr (da, ra), hxa⟩ from SimpleGraph.adj_comm _ _ _,
      SimpleGraph.adj_comm (leafReducedGraph (centipedeGraph α) v l g lp)]
    exact hinl_inr ib hxb da ra hxa
  · have hleft_false : ¬ toAdj ⟨.inr (da, ra), hxa⟩ ⟨.inr (db, rb), hxb⟩ := by
      dsimp only [toAdj, toFun]
      by_cases hda : da.1 = a₀ <;> by_cases hdb : db.1 = a₀
      · simp only [hda, hdb, ↓reduceDIte]
        split_ifs <;> simp [sum_adj]
      · have hdb_gt : a₀ < db.1 :=
          lt_of_le_of_ne (first_block_le_mem_compDescentFinset h db.2) (Ne.symm hdb)
        simp only [hda, hdb, ↓reduceDIte]
        split_ifs <;> simp [sum_adj]; omega
      · have hda_gt : a₀ < da.1 :=
          lt_of_le_of_ne (first_block_le_mem_compDescentFinset h da.2) (Ne.symm hda)
        simp only [hda, hdb, ↓reduceDIte]
        split_ifs <;> simp [sum_adj]; omega
      · simp [hda, hdb, sum_adj]
    have hright_false : ¬ (leafReducedGraph (centipedeGraph α) v l g lp).Adj
        ⟨.inr (da, ra), hxa⟩ ⟨.inr (db, rb), hxb⟩ := by
      simp only [leafReducedGraph_adj, centipedeGraph_adj_inr_inr, hL, false_or, not_and]
      intro _ hadd
      rcases hadd with (⟨_, h'⟩ | ⟨h', _⟩) | (⟨_, h'⟩ | ⟨h', _⟩) <;> cases h'
    exact iff_of_false hleft_false hright_false

/-- Single leaf-reduction step for `centipedeGraph α` (`2 ≤ α.length`):
$F_{\mathrm{CEN}_\alpha}(x) = F_{P_3}(x) \cdot F_{P_{\alpha_1 + 1}}(x) \cdot
F_{\mathrm{CEN}_{\alpha'}}(x)$. -/
theorem floodPolynomial_centipedeGraph_step {s : ℕ} (α : Composition s) (h : 2 ≤ α.length) :
    floodPolynomial (centipedeGraph α) =
      floodPolynomial (pathGraph 3) *
        floodPolynomial (pathGraph (α.blocksFun ⟨0, by omega⟩ + 1)) *
        floodPolynomial (centipedeGraph (tailComposition α h)) := by
  have ha0_pos := first_block_pos α h
  have ha0_lt := first_block_lt_sum α h
  let a₀ := α.blocksFun ⟨0, by omega⟩
  let d₀ : compDescentFinset α := ⟨a₀, first_block_mem_compDescentFinset α h⟩
  let v : Fin (s + 1) ⊕ (compDescentFinset α × Fin 4) := .inl ⟨a₀, by omega⟩
  let l : Fin 2 → Fin (s + 1) ⊕ (compDescentFinset α × Fin 4) := ![.inr (d₀, 0), .inr (d₀, 1)]
  let g : Fin 2 → Fin (s + 1) ⊕ (compDescentFinset α × Fin 4) :=
    ![.inl ⟨a₀ - 1, by omega⟩, .inl ⟨a₀ + 1, by omega⟩]
  let lp : Fin 2 → Fin (s + 1) ⊕ (compDescentFinset α × Fin 4) := ![.inr (d₀, 2), .inr (d₀, 3)]
  have hred := floodPolynomial_leafReducedGraph (G := centipedeGraph α) (v := v) (l := l)
    (g := g) (lp := lp)
    (fun k ↦ by fin_cases k <;> simp [v, l, d₀])
    (fun k ↦ by fin_cases k <;> exact isLeaf_centipedeGraph_inr α _)
    (fun j ↦ by fin_cases j <;> simp [v, lp, d₀])
    (fun j ↦ by fin_cases j <;> exact isLeaf_centipedeGraph_inr α _)
    (fun k ↦ by
      fin_cases k
      · simp [v, g, pathGraph_adj]; omega
      · simp [v, g, pathGraph_adj])
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [l])
    (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | exact absurd (congrArg (fun z : Fin (s + 1) ⊕ (compDescentFinset α × Fin 4) ↦
            match z with | .inl i => (i : ℕ) | .inr _ => 0) hab) (by dsimp [g]; omega))
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [lp])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [l, lp])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [l, g])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [lp, g])
    (fun w hw ↦ by
      rcases w with j | ⟨d, r⟩
      · simp only [mem_neighborSet, centipedeGraph_adj_inl_inl, pathGraph_adj, v] at hw
        rcases hw with hj | hj
        · exact Or.inr ⟨1, congrArg Sum.inl (Fin.ext (by dsimp [g] at *; omega))⟩
        · exact Or.inr ⟨0, congrArg Sum.inl (Fin.ext (by dsimp [g] at *; omega))⟩
      · simp only [mem_neighborSet, centipedeGraph_adj_inl_inr, v] at hw
        have hd : d = d₀ := Subtype.ext hw.symm
        subst hd
        fin_cases r
        · exact Or.inl (Or.inl ⟨0, rfl⟩)
        · exact Or.inl (Or.inl ⟨1, rfl⟩)
        · exact Or.inl (Or.inr ⟨0, rfl⟩)
        · exact Or.inl (Or.inr ⟨1, rfl⟩))
  rw [hred, iso_floodPolynomial_eq (centipedeLeafReductionIso α h), floodPolynomial_sum, mul_assoc]

/-- Path lengths for the $2\ell(\alpha) - 1$ disjoint path components of `centipedeGraph α`. -/
def centipedePathLen {s : ℕ} (α : Composition s) (i : Fin (2 * α.length - 1)) : ℕ :=
  if h : (i : ℕ) < α.length then α.blocksFun ⟨i.1, h⟩ + 1 else 3

private lemma prod_centipedePathLen {s : ℕ} (hs : 1 ≤ s) (α : Composition s) :
    (∏ i : Fin (2 * α.length - 1), floodPolynomial (pathGraph (centipedePathLen α i))) =
      floodPolynomial (pathGraph 3) ^ (α.length - 1) *
        ∏ j : Fin α.length, floodPolynomial (pathGraph (α.blocksFun j + 1)) := by
  have hlen : 1 ≤ α.length := length_pos_of_pos hs α
  let e : Fin α.length ⊕ Fin (α.length - 1) ≃ Fin (2 * α.length - 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  rw [← Fintype.prod_equiv e (fun x ↦ floodPolynomial (pathGraph (centipedePathLen α (e x))))
    (fun i ↦ floodPolynomial (pathGraph (centipedePathLen α i))) (fun _ ↦ rfl)]
  rw [Fintype.prod_sum_type]
  have hL : (∏ j : Fin α.length, floodPolynomial (pathGraph (centipedePathLen α (e (.inl j))))) =
      ∏ j : Fin α.length, floodPolynomial (pathGraph (α.blocksFun j + 1)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (e (.inl j) : ℕ) = j.1 := rfl
    have hlen_eq : centipedePathLen α (e (.inl j)) = α.blocksFun j + 1 := by
      dsimp only [centipedePathLen]
      split_ifs with hjlt
      · exact congrArg (· + 1) (congrArg α.blocksFun (Fin.ext hj))
      · exact absurd (hj ▸ j.isLt) hjlt
    rw [hlen_eq]
  have hR : (∏ k : Fin (α.length - 1),
        floodPolynomial (pathGraph (centipedePathLen α (e (.inr k))))) =
      floodPolynomial (pathGraph 3) ^ (α.length - 1) := by
    have hconst : ∀ k : Fin (α.length - 1), centipedePathLen α (e (.inr k)) = 3 := fun k ↦ by
      have hk : (e (.inr k) : ℕ) = α.length + k.1 := rfl
      have hnot : ¬ (e (.inr k) : ℕ) < α.length := by omega
      dsimp only [centipedePathLen]
      split_ifs
      rfl
    rw [Finset.prod_congr rfl fun k _ ↦ by rw [hconst k], Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hL, hR, mul_comm]

/-- Theorem `\label{Cent Polynomial}` (explicit product form): for `1 ≤ s` and
`α : Composition s`,
$F_{\mathrm{CEN}_\alpha}(x) = (F_{P_3}(x))^{\ell(\alpha) - 1} \prod_{j=1}^{\ell(\alpha)}
F_{P_{\alpha_j + 1}}(x)$. -/
theorem floodPolynomial_centipedeGraph {s : ℕ} (hs : 1 ≤ s) (α : Composition s) :
    floodPolynomial (centipedeGraph α) =
      floodPolynomial (pathGraph 3) ^ (α.length - 1) *
        ∏ j : Fin α.length, floodPolynomial (pathGraph (α.blocksFun j + 1)) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    have hlen : 1 ≤ α.length := length_pos_of_pos hs α
    by_cases h1 : α.length = 1
    · have hpow : α.length - 1 = 0 := by omega
      rw [iso_floodPolynomial_eq (centipedeLengthOneIso hs α h1), hpow, pow_zero, one_mul]
      let _ : Unique (Fin α.length) := ⟨⟨⟨0, by omega⟩⟩, fun i ↦ Fin.ext (by omega)⟩
      rw [Fintype.prod_unique (fun j : Fin α.length ↦
          floodPolynomial (pathGraph (α.blocksFun j + 1)))]
      have h0 : default = (⟨0, by omega⟩ : Fin α.length) := Subsingleton.elim _ _
      rw [h0, blocksFun_eq_sum_of_length_eq_one α h1]
    · have h2 : 2 ≤ α.length := by omega
      have ha0_pos := first_block_pos α h2
      have ha0_lt := first_block_lt_sum α h2
      have ih_tail := ih (s - α.blocksFun ⟨0, by omega⟩) (by omega) (by omega)
        (tailComposition α h2)
      rw [floodPolynomial_centipedeGraph_step α h2, ih_tail]
      let eLen : Fin ((tailComposition α h2).length + 1) ≃ Fin α.length :=
        finCongr (by rw [tailComposition_length]; omega)
      have hsplit : (∏ j : Fin α.length, floodPolynomial (pathGraph (α.blocksFun j + 1))) =
          floodPolynomial (pathGraph (α.blocksFun ⟨0, by omega⟩ + 1)) *
            ∏ k : Fin (tailComposition α h2).length,
              floodPolynomial (pathGraph ((tailComposition α h2).blocksFun k + 1)) := by
        rw [← Fintype.prod_equiv eLen
          (fun j ↦ floodPolynomial (pathGraph (α.blocksFun (eLen j) + 1)))
          (fun j ↦ floodPolynomial (pathGraph (α.blocksFun j + 1))) (fun _ ↦ rfl)]
        rw [Fin.prod_univ_succ]
        refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun k _ ↦ ?_)
        · exact congrArg (fun idx ↦ floodPolynomial (pathGraph (α.blocksFun idx + 1)))
            (Fin.ext rfl)
        · rw [tailComposition_blocksFun]
          exact congrArg (fun idx ↦ floodPolynomial (pathGraph (α.blocksFun idx + 1)))
            (Fin.ext rfl)
      have hlen_tail : (tailComposition α h2).length - 1 = α.length - 1 - 1 := by
        rw [tailComposition_length]
      have hpow : floodPolynomial (pathGraph 3) ^ (α.length - 1) =
          floodPolynomial (pathGraph 3) * floodPolynomial (pathGraph 3) ^ (α.length - 1 - 1) := by
        conv_lhs => rw [show α.length - 1 = (α.length - 1 - 1) + 1 by omega, pow_succ']
      rw [hsplit, hlen_tail, hpow]
      ring

/-- Theorem `\label{Cent Polynomial}` (`sigmaGraph` path-union form): for `1 ≤ s` and
`α : Composition s`, `centipedeGraph α` has the same flood polynomial as the disjoint union of
`2 * α.length - 1` path graphs. -/
theorem floodPolynomial_centipedeGraph_eq_sigmaGraph {s : ℕ} (hs : 1 ≤ s) (α : Composition s) :
    floodPolynomial (centipedeGraph α) =
      floodPolynomial (sigmaGraph fun i : Fin (2 * α.length - 1) ↦
        pathGraph (centipedePathLen α i)) := by
  rw [floodPolynomial_centipedeGraph hs α, floodPolynomial_sigmaGraph, prod_centipedePathLen hs α]

/-- Corollary 1 (Section 5.2): if compositions `α, β : Composition s` (`1 ≤ s`) share the same
underlying partition `μ : Nat.Partition s`, then
$F_{\mathrm{CEN}_\alpha}(x) = F_{\mathrm{CEN}_\beta}(x)$. -/
theorem floodPolynomial_centipedeGraph_eq_of_compHasPartition {s : ℕ} (hs : 1 ≤ s)
    {α β : Composition s} {μ : Nat.Partition s}
    (hα : CompHasPartition α μ) (hβ : CompHasPartition β μ) :
    floodPolynomial (centipedeGraph α) = floodPolynomial (centipedeGraph β) := by
  rw [floodPolynomial_centipedeGraph hs α, floodPolynomial_centipedeGraph hs β]
  have hlen : α.length - 1 = β.length - 1 := by rw [length_eq_of_compHasPartition hα hβ]
  have hprod :=
    prod_blocksFun_eq_of_compHasPartition hα hβ fun m ↦ floodPolynomial (pathGraph (m + 1))
  rw [hlen, hprod]

/-- Corollary 2 (Section 5.2): for `1 ≤ s` and `α : Composition s`,
$|\mathcal{F}(\mathrm{CEN}_\alpha)| = f_3^{\ell(\alpha) - 1} \prod_{j=1}^{\ell(\alpha)}
f_{\alpha_j + 1}$. -/
theorem card_floodFinsets_centipedeGraph {s : ℕ} (hs : 1 ≤ s) (α : Composition s) :
    (floodFinsets (centipedeGraph α)).card =
      Nat.fib 3 ^ (α.length - 1) * ∏ j : Fin α.length, Nat.fib (α.blocksFun j + 1) := by
  have h := congrArg (Polynomial.eval (1 : ℤ)) (floodPolynomial_centipedeGraph hs α)
  rw [eval_one_floodPolynomial, Polynomial.eval_mul, Polynomial.eval_pow,
    eval_one_floodPolynomial, card_floodFinsets_pathGraph (by decide),
    Polynomial.eval_prod] at h
  have hprod : (∏ x : Fin α.length, (floodPolynomial (pathGraph (α.blocksFun x + 1))).eval 1) =
      ((∏ j : Fin α.length, Nat.fib (α.blocksFun j + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [eval_one_floodPolynomial, card_floodFinsets_pathGraph (by omega)]
  rw [hprod, ← Nat.cast_pow, ← Nat.cast_mul] at h
  exact Int.ofNat.inj h

end CentipedeGraph

end Papers.arxiv_2504_04233
