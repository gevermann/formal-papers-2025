module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Li, Weichan Liu, Bjarne Schülke,
   Wanting Sun, "Infinitely many accumulation points of codegree Turán densities",
   arXiv:2502.13485, https://arxiv.org/abs/2502.13485. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Papers.arxiv_2502_13485.Defs
public import Papers.arxiv_2502_13485.CodegreeTuran
public import Papers.arxiv_2502_13485.HrHypergraph

import Papers.arxiv_2502_13485.AlgebraicGraph
import Papers.arxiv_2502_13485.Supersaturation
import Papers.arxiv_2502_13485.ZycleBounds

/-!
# Inductive Hypergraph Construction `G_ℓ^r` and Properties (1) and (2)

This module constructs the inductive family of `k`-uniform hypergraphs `gGraph k r l` (`G_ℓ^r`) on
finite vertex types `GVert k r l` and establishes the two key inductive properties used in the
proof of the accumulation-point theorem for codegree Turán densities:

1. **Vertex types and inductive hypergraphs**: `@[expose] def GVert` (with `DecidableEq` and
   `Fintype` instances `instDecidableEqGVert` and `instFintypeGVert`, plus constructors `gInl` and
   `gInr`) and `gGraph k r l`, setting `gGraph k 1 l` to `zycle k l` and forming
   `gGraph k (r + 2) l` from `blowup (gGraph k (r + 1) l) (k - 1)` by attaching disjoint copies
   of `zycle k l` together with complete cross edges for every `(r + 1)`-subset
   `S ⊆ GVert k (r + 1) l`.
2. **Nonemptiness and zycle containment**: `nonempty_gVert` and `zycle_embeds_gGraph` show that
   every `GVert k r l` (`3 ≤ k`, `1 ≤ r`, `2 ≤ l`) is nonempty and `gGraph k r l` contains a copy
   of `zycle k l`.
3. **Codegree Turán density upper bound (Property (1))**: `gGraph_density_le` proves that for any
   `k ≥ 3`, `r ≥ 1`, and `ε > 0`, there exists `l ≥ 2` such that for every `m ≥ 1`,
   `γ(G_{m ⋅ l}^r) ≤ (r - 1) / r + ε`.
4. **Non-embeddability into `H^r_{𝔽_p}(η, n)` (Property (2))**: `gGraph_not_embeds_hrFp` proves
   that for any `k ≥ 3`, `r ≥ 1`, and `l ≥ 2`, there exists `p₀` such that for every prime
   `p ≥ p₀`, `η > 0`, and `n` with `p ∣ n - (r - 1) * ⌊(1 - η) * n / r⌋`, `gGraph k r l` does
   not embed into `hrFpHypergraph k r p η n hr`.

## Main declarations

- `Papers.arxiv_2502_13485.GVert`, `instDecidableEqGVert`, `instFintypeGVert`, `gInl`, `gInr`
- `Papers.arxiv_2502_13485.gGraph`, `gGraph_zero`, `gGraph_one`, `edges_gGraph_succ_succ`,
  `edges_gGraph_succ_succ_of_lt`, `mem_edges_gGraph_succ_succ_iff`
- `Papers.arxiv_2502_13485.nonempty_gVert`, `zycle_embeds_gGraph`
- `Papers.arxiv_2502_13485.gGraph_density_le`
- `Papers.arxiv_2502_13485.gGraph_not_embeds_hrFp`

## Source correspondence

All references below refer to `main.tex`
(`arXiv:2502.13485`, 2026-02-03), Section 3:

- Properties (1) and (2) (`main.tex:710-714`): `gGraph_density_le` and `gGraph_not_embeds_hrFp`.
- Construction of `G_ℓ^r` (`main.tex:730-744` and Figure `\ref{FIGHRE:G_L^R}`): `GVert`, `gGraph`,
  `gGraph_one`, `mem_edges_gGraph_succ_succ_iff`, `nonempty_gVert`, `zycle_embeds_gGraph`.
- Inductive proof of Property (1) (`main.tex:961-975`): `gGraph_density_le`.
- Inductive proof of Property (2) (`main.tex:977-990`): `gGraph_not_embeds_hrFp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_13485

open Finset Filter TauCeti TauCeti.UniformHypergraph

/-! ### Inductive vertex type `GVert` and hypergraph `gGraph` -/

section Construction

/-- Vertex type of the inductive `k`-uniform hypergraph `G_l^r`, defined recursively on `r`:
`Empty` at `r = 0`, `Fin l × Fin (k - 1)` at `r = 1`, and at `r + 2` the disjoint union of the
`(k - 1)`-fold blow-up vertices `GVert k (r + 1) l × Fin (k - 1)` with disjoint copies of
`Fin l × Fin (k - 1)` indexed by `(r + 1)`-element subsets `S ⊆ GVert k (r + 1) l`. -/
@[expose] def GVert (k : ℕ) : ℕ → ℕ → Type
  | 0, _ => Empty
  | 1, l => Fin l × Fin (k - 1)
  | r + 2, l =>
      (GVert k (r + 1) l × Fin (k - 1)) ⊕
        ({S : Finset (GVert k (r + 1) l) // #S = r + 1} × (Fin l × Fin (k - 1)))

/-- Decidable equality on `GVert k r l`, defined recursively on `r`. -/
instance instDecidableEqGVert (k : ℕ) : ∀ r l : ℕ, DecidableEq (GVert k r l)
  | 0, _ => inferInstanceAs (DecidableEq Empty)
  | 1, l => inferInstanceAs (DecidableEq (Fin l × Fin (k - 1)))
  | r + 2, l =>
      have : DecidableEq (GVert k (r + 1) l) := instDecidableEqGVert k (r + 1) l
      inferInstanceAs (DecidableEq ((GVert k (r + 1) l × Fin (k - 1)) ⊕
        ({S : Finset (GVert k (r + 1) l) // #S = r + 1} × (Fin l × Fin (k - 1)))))

/-- Finiteness of `GVert k r l`, defined recursively on `r`. -/
instance instFintypeGVert (k : ℕ) : ∀ r l : ℕ, Fintype (GVert k r l)
  | 0, _ => inferInstanceAs (Fintype Empty)
  | 1, l => inferInstanceAs (Fintype (Fin l × Fin (k - 1)))
  | r + 2, l =>
      have : Fintype (GVert k (r + 1) l) := instFintypeGVert k (r + 1) l
      inferInstanceAs (Fintype ((GVert k (r + 1) l × Fin (k - 1)) ⊕
        ({S : Finset (GVert k (r + 1) l) // #S = r + 1} × (Fin l × Fin (k - 1)))))

/-- Left inclusion of blow-up vertices into `GVert k (r + 2) l`. -/
@[expose] def gInl {k r l : ℕ} (p : GVert k (r + 1) l × Fin (k - 1)) : GVert k (r + 2) l :=
  Sum.inl p

/-- Definitional unfolding of `gInl p`. -/
lemma gInl_def {k r l : ℕ} (p : GVert k (r + 1) l × Fin (k - 1)) :
    gInl p = (Sum.inl p : GVert k (r + 2) l) := by rfl

/-- Right inclusion of per-`S` zycle copy vertices into `GVert k (r + 2) l`. -/
@[expose] def gInr {k r l : ℕ}
    (S : {S : Finset (GVert k (r + 1) l) // #S = r + 1}) (y : Fin l × Fin (k - 1)) :
    GVert k (r + 2) l :=
  Sum.inr (S, y)

/-- Definitional unfolding of `gInr S y`. -/
lemma gInr_def {k r l : ℕ}
    (S : {S : Finset (GVert k (r + 1) l) // #S = r + 1}) (y : Fin l × Fin (k - 1)) :
    gInr S y = (Sum.inr (S, y) : GVert k (r + 2) l) := by rfl

private lemma gInl_injective {k r l : ℕ} :
    Function.Injective (gInl (k := k) (r := r) (l := l)) :=
  fun _ _ h ↦ Sum.inl.inj h

private lemma gInr_injective {k r l : ℕ}
    (S : {S : Finset (GVert k (r + 1) l) // #S = r + 1}) :
    Function.Injective (gInr S) :=
  fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2

private lemma gInl_ne_gInr {k r l : ℕ} (p : GVert k (r + 1) l × Fin (k - 1))
    (S : {S : Finset (GVert k (r + 1) l) // #S = r + 1}) (y : Fin l × Fin (k - 1)) :
    gInl p ≠ gInr S y :=
  Sum.inl_ne_inr

private lemma card_crossEdge {k r l : ℕ} (hk : 2 ≤ k)
    (S : {S : Finset (GVert k (r + 1) l) // #S = r + 1}) (v : GVert k (r + 1) l)
    (y : Fin l × Fin (k - 1)) :
    #(insert (gInr S y) ((univ : Finset (Fin (k - 1))).image fun j ↦ gInl (v, j))) = k := by
  have hnotMem : gInr S y ∉ (univ : Finset (Fin (k - 1))).image fun j ↦ gInl (v, j) := by
    intro hmem
    rcases mem_image.mp hmem with ⟨j, _, hEq⟩
    exact gInl_ne_gInr (v, j) S y hEq
  have hinj : Function.Injective (fun j : Fin (k - 1) ↦ gInl (v, j)) :=
    fun _ _ h ↦ (Prod.mk.inj (gInl_injective h)).2
  rw [card_insert_of_notMem hnotMem, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  omega

/-- The inductive `k`-uniform hypergraph `G_l^r` (`gGraph k r l`) on `GVert k r l`:
`empty k Empty` for `r = 0`, `zycle k l` for `r = 1`, and for `r + 2` (when `2 ≤ k`) the union of
the `gInl`-lifted `blowup (gGraph k (r + 1) l) (k - 1)`, per-`S` `gInr`-lifted copies of
`zycle k l`, and cross edges `{x_v^1, …, x_v^{k-1}, y}` for `v ∈ S` and `y ∈ V_S`. -/
def gGraph (k : ℕ) : ∀ r l : ℕ, UniformHypergraph k (GVert k r l)
  | 0, _ => empty k Empty
  | 1, l => zycle k l
  | r + 2, l =>
      if hk : 2 ≤ k then
        let Gprev := gGraph k (r + 1) l
        let blowupEdges : Finset (Finset (GVert k (r + 2) l)) :=
          (blowup Gprev (k - 1)).edges.image (Finset.image gInl)
        let zycleEdges : Finset (Finset (GVert k (r + 2) l)) :=
          (univ : Finset {S : Finset (GVert k (r + 1) l) // #S = r + 1}).biUnion fun S ↦
            (zycle k l).edges.image fun e ↦ e.image (gInr S)
        let crossEdges : Finset (Finset (GVert k (r + 2) l)) :=
          (univ : Finset {S : Finset (GVert k (r + 1) l) // #S = r + 1}).biUnion fun S ↦
            S.1.biUnion fun v ↦
              (univ : Finset (Fin l × Fin (k - 1))).image fun y ↦
                insert (gInr S y)
                  ((univ : Finset (Fin (k - 1))).image fun j ↦ gInl (v, j))
        { edges := blowupEdges ∪ zycleEdges ∪ crossEdges
          edge_card := fun e he ↦ by
            rcases mem_union.mp he with he12 | he3
            · rcases mem_union.mp he12 with he1 | he2
              · rcases mem_image.mp he1 with ⟨e₀, he₀, rfl⟩
                rw [card_image_of_injective _ gInl_injective]
                exact (blowup Gprev (k - 1)).edge_card e₀ he₀
              · rcases mem_biUnion.mp he2 with ⟨S, _, heS⟩
                rcases mem_image.mp heS with ⟨e₀, he₀, rfl⟩
                rw [card_image_of_injective _ (gInr_injective S)]
                exact (zycle k l).edge_card e₀ he₀
            · rcases mem_biUnion.mp he3 with ⟨S, _, heS⟩
              rcases mem_biUnion.mp heS with ⟨v, _, hev⟩
              rcases mem_image.mp hev with ⟨y, _, rfl⟩
              exact card_crossEdge hk S v y }
      else empty k (GVert k (r + 2) l)

/-- At `r = 0`, `gGraph k 0 l` is the empty `k`-uniform hypergraph on `Empty`. -/
lemma gGraph_zero (k l : ℕ) : gGraph k 0 l = empty k Empty := by rfl

/-- At `r = 1`, `gGraph k 1 l` coincides with `zycle k l`. -/
@[simp] theorem gGraph_one (k l : ℕ) : gGraph k 1 l = zycle k l := by rfl

/-- When `¬ 2 ≤ k`, `gGraph k (r + 2) l` has no hyperedges. -/
lemma edges_gGraph_succ_succ_of_lt {k r l : ℕ} (hk : ¬ 2 ≤ k) :
    (gGraph k (r + 2) l).edges = ∅ := by
  change (if hk' : 2 ≤ k then _ else empty k (GVert k (r + 2) l)).edges = ∅
  split_ifs
  exact edges_empty

/-- Explicit edge finset of `gGraph k (r + 2) l` when `2 ≤ k`. -/
lemma edges_gGraph_succ_succ {k r l : ℕ} (hk : 2 ≤ k) :
    (gGraph k (r + 2) l).edges =
      ((blowup (gGraph k (r + 1) l) (k - 1)).edges.image (Finset.image gInl)) ∪
        ((univ : Finset {S : Finset (GVert k (r + 1) l) // #S = r + 1}).biUnion fun S ↦
          (zycle k l).edges.image fun e ↦ e.image (gInr S)) ∪
        ((univ : Finset {S : Finset (GVert k (r + 1) l) // #S = r + 1}).biUnion fun S ↦
          S.1.biUnion fun v ↦
            (univ : Finset (Fin l × Fin (k - 1))).image fun y ↦
              insert (gInr S y)
                ((univ : Finset (Fin (k - 1))).image fun j ↦ gInl (v, j))) := by
  change (if hk' : 2 ≤ k then _ else empty k (GVert k (r + 2) l)).edges = _
  split_ifs
  rfl

/-- Membership characterization for edges of `gGraph k (r + 2) l` when `2 ≤ k`. -/
@[simp, grind =] lemma mem_edges_gGraph_succ_succ_iff {k r l : ℕ} (hk : 2 ≤ k)
    {e : Finset (GVert k (r + 2) l)} :
    e ∈ (gGraph k (r + 2) l).edges ↔
      (∃ e₀ ∈ (blowup (gGraph k (r + 1) l) (k - 1)).edges, e₀.image gInl = e) ∨
      (∃ S : {S : Finset (GVert k (r + 1) l) // #S = r + 1},
        ∃ e₀ ∈ (zycle k l).edges, e₀.image (gInr S) = e) ∨
      (∃ (S : {S : Finset (GVert k (r + 1) l) // #S = r + 1})
        (v : GVert k (r + 1) l) (y : Fin l × Fin (k - 1)),
        v ∈ S.1 ∧
        insert (gInr S y)
          ((univ : Finset (Fin (k - 1))).image fun j ↦ gInl (v, j)) = e) := by
  rw [edges_gGraph_succ_succ hk, mem_union, mem_union, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · simp [mem_image]
  · simp [mem_biUnion, mem_image]
  · constructor
    · intro h
      rcases mem_biUnion.mp h with ⟨S, _, hS⟩
      rcases mem_biUnion.mp hS with ⟨v, hv, hv'⟩
      rcases mem_image.mp hv' with ⟨y, _, hy⟩
      exact ⟨S, v, y, hv, hy⟩
    · rintro ⟨S, v, y, hv, rfl⟩
      exact mem_biUnion.mpr ⟨S, mem_univ S, mem_biUnion.mpr
        ⟨v, hv, mem_image.mpr ⟨y, mem_univ y, rfl⟩⟩⟩

/-- Every vertex type `GVert k r l` with `3 ≤ k`, `1 ≤ r`, and `2 ≤ l` is nonempty. -/
theorem nonempty_gVert {k r l : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (hl : 2 ≤ l) :
    Nonempty (GVert k r l) := by
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero => exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    | succ r'' =>
      obtain ⟨v⟩ := ih (by omega)
      exact ⟨gInl (v, ⟨0, by omega⟩)⟩

private lemma embeds_trans' {k : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph k U} {G : UniformHypergraph k V} {H : UniformHypergraph k W}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩
  rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

/-- For `3 ≤ k`, `1 ≤ r`, and `2 ≤ l`, `zycle k l` embeds into `gGraph k r l`. -/
theorem zycle_embeds_gGraph {k r l : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (_hl : 2 ≤ l) :
    (zycle k l).Embeds (gGraph k r l) := by
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero =>
      rw [gGraph_one]
      exact embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, isHom_id _⟩⟩
    | succ r'' =>
      have h1 : (zycle k l).Embeds (gGraph k (r'' + 1) l) := ih (by omega)
      have h2 : (gGraph k (r'' + 1) l).Embeds (blowup (gGraph k (r'' + 1) l) (k - 1)) :=
        embeds_blowup_self (by omega : 1 ≤ k - 1)
      have h3 : (blowup (gGraph k (r'' + 1) l) (k - 1)).Embeds (gGraph k (r'' + 2) l) := by
        refine embeds_iff.mpr ⟨gInl, isEmbed_iff.mpr ⟨gInl_injective, isHom_iff.mpr ?_⟩⟩
        intro e he
        exact (mem_edges_gGraph_succ_succ_iff (by omega)).mpr (Or.inl ⟨e, he, rfl⟩)
      exact embeds_trans' h1 (embeds_trans' h2 h3)

end Construction

/-! ### Property (1): upper bound on `singleCodegreeTuranDensity (gGraph k r (m * l))` -/

section PropertyOne

private lemma commonConeighborhood_card_ge {k r' n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {H : UniformHypergraph k (Fin n)} {ε' : ℝ} (hε' : 0 < ε')
    (hmin : (((r' : ℝ) + 1) / ((r' : ℝ) + 2) + ε') * (n : ℝ) ≤ (minCodegree H : ℝ))
    (P : V → Finset (Fin n)) (hP : ∀ v, #(P v) = k - 1)
    (S : Finset V) (hS : #S = r' + 1) :
    (1 / ((r' : ℝ) + 2) + ε') * (n : ℝ) ≤
      (#(univ.filter fun w : Fin n ↦ ∀ v ∈ S, w ∈ coneighborhood H (P v)) : ℝ) := by
  set Vint : Finset (Fin n) := univ.filter fun w ↦ ∀ v ∈ S, w ∈ coneighborhood H (P v)
  have hcov : univ \ Vint ⊆ S.biUnion fun v ↦ univ \ coneighborhood H (P v) := by
    intro w hw
    have hw_not : ¬ ∀ v ∈ S, w ∈ coneighborhood H (P v) := by
      intro hall
      exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ w, hall⟩)
    push Not at hw_not
    rcases hw_not with ⟨v, hvS, hwnot⟩
    exact mem_biUnion.mpr ⟨v, hvS, mem_sdiff.mpr ⟨mem_univ w, hwnot⟩⟩
  have hterm : ∀ v : V, (#(univ \ coneighborhood H (P v)) : ℝ) ≤
      (n : ℝ) - (((r' : ℝ) + 1) / ((r' : ℝ) + 2) + ε') * (n : ℝ) := fun v ↦ by
    have hsub : coneighborhood H (P v) ⊆ univ := subset_univ _
    have hcard_le : #(coneighborhood H (P v)) ≤ n := by
      simpa only [card_univ, Fintype.card_fin] using card_le_univ (coneighborhood H (P v))
    have hsdiff : (#(univ \ coneighborhood H (P v)) : ℝ) =
        (n : ℝ) - (#(coneighborhood H (P v)) : ℝ) := by
      have hnat : #(univ \ coneighborhood H (P v)) = n - #(coneighborhood H (P v)) := by
        rw [card_sdiff_of_subset hsub, card_univ, Fintype.card_fin]
      rw [hnat, Nat.cast_sub hcard_le]
    have hcon_ge : (minCodegree H : ℝ) ≤ (#(coneighborhood H (P v)) : ℝ) := by
      exact_mod_cast (minCodegree_le_codegree (hP v)).trans_eq
        (card_coneighborhood_eq_codegree (by omega) (hP v)).symm
    linarith
  have hsum_le : (#(univ \ Vint) : ℝ) ≤
      ((r' : ℝ) + 1) * ((n : ℝ) - (((r' : ℝ) + 1) / ((r' : ℝ) + 2) + ε') * (n : ℝ)) := by
    have hnat : #(univ \ Vint) ≤ ∑ v ∈ S, #(univ \ coneighborhood H (P v)) :=
      (card_le_card hcov).trans card_biUnion_le
    have hR : (#(univ \ Vint) : ℝ) ≤ ∑ v ∈ S, (#(univ \ coneighborhood H (P v)) : ℝ) := by
      exact_mod_cast hnat
    calc (#(univ \ Vint) : ℝ)
        ≤ ∑ _v ∈ S, ((n : ℝ) - (((r' : ℝ) + 1) / ((r' : ℝ) + 2) + ε') * (n : ℝ)) :=
            hR.trans (sum_le_sum fun v _ ↦ hterm v)
      _ = ((r' : ℝ) + 1) * ((n : ℝ) - (((r' : ℝ) + 1) / ((r' : ℝ) + 2) + ε') * (n : ℝ)) := by
            rw [sum_const, hS, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hVint_eq : (#Vint : ℝ) = (n : ℝ) - (#(univ \ Vint) : ℝ) := by
    have hcard_le : #Vint ≤ n := by
      simpa only [card_univ, Fintype.card_fin] using card_le_univ Vint
    have hnat : #(univ \ Vint) = n - #Vint := by
      rw [card_sdiff_of_subset (subset_univ Vint), card_univ, Fintype.card_fin]
    rw [hnat, Nat.cast_sub hcard_le]
    ring
  have hden : ((r' : ℝ) + 2) ≠ 0 := by positivity
  have hid : (n : ℝ) - ((r' : ℝ) + 1) *
      ((n : ℝ) - (((r' : ℝ) + 1) / ((r' : ℝ) + 2) + ε') * (n : ℝ)) =
      (1 / ((r' : ℝ) + 2) + ((r' : ℝ) + 1) * ε') * (n : ℝ) := by
    field_simp
    ring
  have hge_eps : ε' * (n : ℝ) ≤ ((r' : ℝ) + 1) * ε' * (n : ℝ) := by
    have hr'0 : (0 : ℝ) ≤ (r' : ℝ) := Nat.cast_nonneg r'
    nlinarith [mul_nonneg hε'.le (Nat.cast_nonneg n)]
  linarith

private lemma exists_zycle_embed_sdiff {k r' len n N₂ : ℕ} (hk : 3 ≤ k)
    {H : UniformHypergraph k (Fin n)} {ε' : ℝ} (hε' : 0 < ε')
    (hmin : (((r' : ℝ) + 1) / ((r' : ℝ) + 2) + ε') * (n : ℝ) ≤ (minCodegree H : ℝ))
    (hdens : singleCodegreeTuranDensity (zycle k len) ≤ ε' / 2)
    (hsup : ∀ {m : ℕ}, N₂ ≤ m → ∀ K : UniformHypergraph k (Fin m),
      (singleCodegreeTuranDensity (zycle k len) + ε' / 4) * (m : ℝ) ≤ (minCodegree K : ℝ) →
      (blowup (zycle k len) 1).Embeds K)
    (hn_N₂ : (r' + 2) * max N₂ (k - 1) ≤ n)
    {Vint X : Finset (Fin n)}
    (hVint : (1 / ((r' : ℝ) + 2) + ε') * (n : ℝ) ≤ (#Vint : ℝ))
    (hX : (#X : ℝ) ≤ (ε' / 4) * (n : ℝ)) :
    ∃ g : Fin len × Fin (k - 1) → Fin n, (zycle k len).IsEmbed H g ∧ ∀ y, g y ∈ Vint \ X := by
  let U : Finset (Fin n) := Vint \ X
  have hU_ge_Vint : (#Vint : ℝ) - (#X : ℝ) ≤ (#U : ℝ) := by
    have hsub : Vint ⊆ U ∪ X := by
      dsimp only [U]
      rw [sdiff_union_self_eq_union]
      exact subset_union_left
    have hnat : #Vint ≤ #U + #X := (card_le_card hsub).trans (card_union_le U X)
    have hR : (#Vint : ℝ) ≤ (#U : ℝ) + (#X : ℝ) := by exact_mod_cast hnat
    linarith
  have hU_lb : (1 / ((r' : ℝ) + 2) + 3 / 4 * ε') * (n : ℝ) ≤ (#U : ℝ) := by linarith
  have hU_lb' : (1 / ((r' : ℝ) + 2)) * (n : ℝ) ≤ (#U : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ 3 / 4 * ε' * (n : ℝ) := by positivity
    linarith
  have hU_ge_max : max N₂ (k - 1) ≤ #U := by
    have h1 : ((max N₂ (k - 1) : ℕ) : ℝ) * ((r' : ℝ) + 2) ≤ (n : ℝ) := by
      exact_mod_cast (mul_comm (r' + 2) (max N₂ (k - 1)) ▸ hn_N₂)
    have hpos : (0 : ℝ) < (r' : ℝ) + 2 := by positivity
    have h2 : ((max N₂ (k - 1) : ℕ) : ℝ) ≤ (1 / ((r' : ℝ) + 2)) * (n : ℝ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hpos]
      exact h1
    exact_mod_cast h2.trans hU_lb'
  have hN₂U : N₂ ≤ #U := (le_max_left N₂ (k - 1)).trans hU_ge_max
  have hkU : k - 1 ≤ Fintype.card ↥U := by
    rw [Fintype.card_coe]
    exact (le_max_right N₂ (k - 1)).trans hU_ge_max
  let R := restrictToFinset H U
  obtain ⟨T, hTcard, hTeq⟩ := exists_codegree_eq_minCodegree (H := R) hkU
  have hR_min_eq : (minCodegree R : ℝ) =
      (#(coneighborhood H (T.image Subtype.val) ∩ U) : ℝ) := by
    rw [← hTeq, coneighborhood_restrictToFinset_card (by omega) hTcard]
  have hTimg_card : #(T.image Subtype.val) = k - 1 := by
    rwa [card_image_of_injective T Subtype.val_injective]
  have hcon_ge : (((r' : ℝ) + 1) / ((r' : ℝ) + 2) + ε') * (n : ℝ) ≤
      (#(coneighborhood H (T.image Subtype.val)) : ℝ) := by
    have h1 : (minCodegree H : ℝ) ≤ (#(coneighborhood H (T.image Subtype.val)) : ℝ) := by
      exact_mod_cast (minCodegree_le_codegree hTimg_card).trans_eq
        (card_coneighborhood_eq_codegree (by omega) hTimg_card).symm
    exact hmin.trans h1
  have hU_split : #U = #(coneighborhood H (T.image Subtype.val) ∩ U) +
      #(U \ coneighborhood H (T.image Subtype.val)) := by
    rw [inter_comm, card_inter_add_card_sdiff]
  have hsdiff_sub : U \ coneighborhood H (T.image Subtype.val) ⊆
      univ \ coneighborhood H (T.image Subtype.val) :=
    fun w hw ↦ mem_sdiff.mpr ⟨mem_univ w, (mem_sdiff.mp hw).2⟩
  have hsdiff_ub : (#(U \ coneighborhood H (T.image Subtype.val)) : ℝ) ≤
      (n : ℝ) - (((r' : ℝ) + 1) / ((r' : ℝ) + 2) + ε') * (n : ℝ) := by
    have hle1 : (#(U \ coneighborhood H (T.image Subtype.val)) : ℝ) ≤
        (#(univ \ coneighborhood H (T.image Subtype.val)) : ℝ) := by
      exact_mod_cast card_le_card hsdiff_sub
    have hle2 : #(coneighborhood H (T.image Subtype.val)) ≤ n := by
      simpa only [card_univ, Fintype.card_fin] using
        card_le_univ (coneighborhood H (T.image Subtype.val))
    have hnat : #(univ \ coneighborhood H (T.image Subtype.val)) =
        n - #(coneighborhood H (T.image Subtype.val)) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have heq : (#(univ \ coneighborhood H (T.image Subtype.val)) : ℝ) =
        (n : ℝ) - (#(coneighborhood H (T.image Subtype.val)) : ℝ) := by
      rw [hnat, Nat.cast_sub hle2]
    linarith
  have hU_le_n : (#U : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (card_le_univ U).trans_eq (Fintype.card_fin n)
  have hR_min_lb : (singleCodegreeTuranDensity (zycle k len) + ε' / 4) * (#U : ℝ) ≤
      (minCodegree R : ℝ) := by
    have hU_cast : (#U : ℝ) = (#(coneighborhood H (T.image Subtype.val) ∩ U) : ℝ) +
        (#(U \ coneighborhood H (T.image Subtype.val)) : ℝ) := by
      exact_mod_cast hU_split
    have hid : (1 / ((r' : ℝ) + 2) + 3 / 4 * ε') * (n : ℝ) -
        ((n : ℝ) - (((r' : ℝ) + 1) / ((r' : ℝ) + 2) + ε') * (n : ℝ)) =
        (7 / 4 * ε') * (n : ℝ) := by
      have hden : ((r' : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      ring
    have hmin_n : (3 / 4 * ε') * (n : ℝ) ≤ (minCodegree R : ℝ) := by linarith
    have hmin_U : (3 / 4 * ε') * (#U : ℝ) ≤ (3 / 4 * ε') * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hU_le_n (by positivity)
    have hdens_le : (singleCodegreeTuranDensity (zycle k len) + ε' / 4) * (#U : ℝ) ≤
        (3 / 4 * ε') * (#U : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact hdens_le.trans (hmin_U.trans hmin_n)
  let eU : ↥U ≃ Fin #U :=
    (Fintype.equivFin ↥U).trans (Fin.castOrderIso (Fintype.card_coe U)).toEquiv
  let HU : UniformHypergraph k (Fin #U) := R.mapEquiv eU
  have hHU_min : (singleCodegreeTuranDensity (zycle k len) + ε' / 4) * (#U : ℝ) ≤
      (minCodegree HU : ℝ) := by
    simpa only [HU, minCodegree_mapEquiv] using hR_min_lb
  have hblow : (blowup (zycle k len) 1).Embeds HU := hsup hN₂U HU hHU_min
  have hzy_blow : (zycle k len).Embeds (blowup (zycle k len) 1) := embeds_blowup_self le_rfl
  have hHU_R : HU.Embeds R := (R.isoMapEquiv eU).symm.isInducedEmbed.isEmbed.embeds
  have hzy_R : (zycle k len).Embeds R := embeds_trans' hzy_blow (embeds_trans' hblow hHU_R)
  rcases embeds_iff.mp hzy_R with ⟨gR, hgR⟩
  have hval : R.IsEmbed H Subtype.val := isInducedEmbed_restrictToFinset_val.isEmbed
  exact ⟨Subtype.val ∘ gR, hval.comp hgR, fun y ↦ (gR y).2⟩

/-- **Property (1)**: for every `k ≥ 3`, `r ≥ 1`, and `ε > 0`, there exists `l ≥ 2` such that
`singleCodegreeTuranDensity (gGraph k r (m * l)) ≤ (r - 1) / r + ε` holds for all `m ≥ 1`. -/
theorem gGraph_density_le {k r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, 2 ≤ l ∧ ∀ m : ℕ, 1 ≤ m →
      singleCodegreeTuranDensity (gGraph k r (m * l)) ≤ ((r : ℝ) - 1) / (r : ℝ) + ε := by
  induction r generalizing ε with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero =>
      obtain ⟨l, hl2, hl_dens⟩ :=
        lem_zyclesupper hk (d := min ε 1) (lt_min hε zero_lt_one) (min_le_right ε 1)
      refine ⟨l, hl2, fun m hm ↦ ?_⟩
      rw [gGraph_one]
      have h1 : singleCodegreeTuranDensity (zycle k (m * l)) ≤
          singleCodegreeTuranDensity (zycle k l) :=
        singleCodegreeTuranDensity_zycle_mul_le (by omega) hl2 hm
      have h2 : singleCodegreeTuranDensity (zycle k l) ≤ ε := hl_dens.trans (min_le_left ε 1)
      have h3 : singleCodegreeTuranDensity (zycle k (m * l)) ≤ ε := h1.trans h2
      have h4 : (((1 : ℕ) : ℝ) - 1) / ((1 : ℕ) : ℝ) + ε = ε := by norm_num
      exact h3.trans_eq h4.symm
    | succ r' =>
      let ε' : ℝ := min ε (1 / (2 * ((r' : ℝ) + 2)))
      have hε'0 : 0 < ε' := lt_min hε (by positivity)
      have hε'_le : ε' ≤ ε := min_le_left _ _
      have hε'_half_le : ε' / 2 ≤ 1 := by
        have hbd : ε' ≤ 1 / (2 * ((r' : ℝ) + 2)) := min_le_right _ _
        have hr2 : (2 : ℝ) ≤ (r' : ℝ) + 2 := by
          have : (0 : ℝ) ≤ (r' : ℝ) := Nat.cast_nonneg r'
          linarith
        have h1 : 1 / (2 * ((r' : ℝ) + 2)) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      let ε_IH : ℝ := 1 / (((r' : ℝ) + 1) * ((r' : ℝ) + 2))
      have hε_IH0 : 0 < ε_IH := by positivity
      obtain ⟨l₁, hl₁2, hl₁_prop⟩ := ih (by omega) hε_IH0
      obtain ⟨l₂, hl₂2, hl₂_dens⟩ :=
        lem_zyclesupper hk (d := ε' / 2) (half_pos hε'0) hε'_half_le
      refine ⟨l₁ * l₂, by nlinarith, fun m hm ↦ ?_⟩
      let l : ℕ := l₁ * l₂
      have hm_l₂ : 1 ≤ m * l₂ := Nat.mul_pos hm (by omega)
      have hm_l₁ : 1 ≤ m * l₁ := Nat.mul_pos hm (by omega)
      have hIH_mul : singleCodegreeTuranDensity (gGraph k (r' + 1) (m * l)) ≤
          ((r' : ℝ) + 1) / ((r' : ℝ) + 2) := by
        have hmul_eq : m * l = (m * l₂) * l₁ := by dsimp only [l]; ring
        have hbd := hl₁_prop (m * l₂) hm_l₂
        have hid : (((r' + 1 : ℕ) : ℝ) - 1) / ((r' + 1 : ℕ) : ℝ) + ε_IH =
            ((r' : ℝ) + 1) / ((r' : ℝ) + 2) := by
          have hr1 : ((r' : ℝ) + 1) ≠ 0 := by positivity
          have hr2 : ((r' : ℝ) + 2) ≠ 0 := by positivity
          push_cast [ε_IH]
          field_simp
          ring
        rw [hmul_eq]
        exact hbd.trans_eq hid
      have hzy_mul : singleCodegreeTuranDensity (zycle k (m * l)) ≤ ε' / 2 := by
        have hmul_eq : m * l = (m * l₁) * l₂ := by dsimp only [l]; ring
        rw [hmul_eq]
        exact (singleCodegreeTuranDensity_zycle_mul_le (by omega) hl₂2 hm_l₁).trans hl₂_dens
      let q : ℝ := ((r' : ℝ) + 1) / ((r' : ℝ) + 2) + ε'
      have hq_nonneg : 0 ≤ q := by positivity
      suffices hmain : singleCodegreeTuranDensity (gGraph k (r' + 2) (m * l)) ≤ q by
        have hnum : (((r' + 2 : ℕ) : ℝ) - 1) / ((r' + 2 : ℕ) : ℝ) =
            ((r' : ℝ) + 1) / ((r' : ℝ) + 2) := by
          push_cast
          ring
        have hq_le : q ≤ (((r' + 2 : ℕ) : ℝ) - 1) / ((r' + 2 : ℕ) : ℝ) + ε := by
          rw [hnum]
          dsimp only [q]
          linarith
        exact hmain.trans hq_le
      refine singleCodegreeTuranDensity_le_of_eventually_embeds (by omega) hq_nonneg ?_
      let Gprev := gGraph k (r' + 1) (m * l)
      let Vprev := GVert k (r' + 1) (m * l)
      obtain ⟨_, N₁, _, hsup₁⟩ :=
        prop_supersaturation_single (by omega : 2 ≤ k) (k - 1) Gprev hε'0
      obtain ⟨_, N₂, _, hsup₂⟩ := prop_supersaturation_single (by omega : 2 ≤ k) 1
        (zycle k (m * l)) (by positivity : 0 < ε' / 4)
      let S_type := {S : Finset Vprev // #S = r' + 1}
      let B : ℕ := Fintype.card (Vprev × Fin (k - 1)) +
        Fintype.card S_type * Fintype.card (Fin (m * l) × Fin (k - 1))
      let N : ℕ := max (max N₁ ⌈4 * (B : ℝ) / ε'⌉₊) ((r' + 2) * max N₂ (k - 1))
      filter_upwards [eventually_ge_atTop N] with n hn H hmin
      have hn_N₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
      have hn_B_nat : ⌈4 * (B : ℝ) / ε'⌉₊ ≤ n :=
        (le_max_right _ _).trans ((le_max_left _ _).trans hn)
      have hn_N₂ : (r' + 2) * max N₂ (k - 1) ≤ n := (le_max_right _ _).trans hn
      have hB_real : (B : ℝ) ≤ (ε' / 4) * (n : ℝ) := by
        have h1 : 4 * (B : ℝ) / ε' ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_B_nat)
        rw [div_le_iff₀ hε'0] at h1
        linarith
      have hmin₁ : (singleCodegreeTuranDensity Gprev + ε') * (n : ℝ) ≤ (minCodegree H : ℝ) :=
        (mul_le_mul_of_nonneg_right (by dsimp only [q]; linarith) (Nat.cast_nonneg n)).trans hmin
      have hblow₁ : (blowup Gprev (k - 1)).Embeds H := (hsup₁ hn_N₁ H hmin₁).2
      rcases embeds_iff.mp hblow₁ with ⟨φ₀, hφ₀⟩
      rcases isEmbed_iff.mp hφ₀ with ⟨hφ₀_inj, hφ₀_hom⟩
      let X₀ : Finset (Fin n) := univ.image φ₀
      have hX₀_card : #X₀ ≤ Fintype.card (Vprev × Fin (k - 1)) := by
        rw [card_image_of_injective _ hφ₀_inj, card_univ]
      let P : Vprev → Finset (Fin n) := fun v ↦
        (univ : Finset (Fin (k - 1))).image fun j ↦ φ₀ (v, j)
      have hP_card : ∀ v : Vprev, #(P v) = k - 1 := fun v ↦ by
        have hinj : Function.Injective (fun j : Fin (k - 1) ↦ φ₀ (v, j)) :=
          fun _ _ h ↦ (Prod.mk.inj (hφ₀_inj h)).2
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      let NS : ℕ := Fintype.card S_type
      let eS : Fin NS ≃ S_type := (Fintype.equivFin S_type).symm
      have hdisj_all : ∀ t : ℕ, t ≤ NS →
          ∃ ψ : Fin t → (Fin (m * l) × Fin (k - 1) → Fin n),
            (∀ i : Fin t, (zycle k (m * l)).IsEmbed H (ψ i)) ∧
            (∀ (i : Fin t) (y : Fin (m * l) × Fin (k - 1)) (ht : t ≤ NS),
              ψ i y ∉ X₀ ∧
                ∀ v ∈ (eS (Fin.castLE ht i)).1, ψ i y ∈ coneighborhood H (P v)) ∧
            (Pairwise fun i₁ i₂ : Fin t ↦
              Disjoint (univ.image (ψ i₁)) (univ.image (ψ i₂))) := by
        intro t
        induction t with
        | zero =>
          intro _
          exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
        | succ t ih_t =>
          intro ht_succ
          obtain ⟨ψprev, hψ_emb, hψ_mem, hψ_disj⟩ := ih_t (Nat.le_of_succ_le ht_succ)
          let S : S_type := eS ⟨t, ht_succ⟩
          let X : Finset (Fin n) :=
            X₀ ∪ (univ : Finset (Fin t)).biUnion fun i ↦ univ.image (ψprev i)
          have hX_card : #X ≤ B := by
            have hbi : #((univ : Finset (Fin t)).biUnion fun i ↦ univ.image (ψprev i)) ≤
                t * Fintype.card (Fin (m * l) × Fin (k - 1)) := by
              calc #((univ : Finset (Fin t)).biUnion fun i ↦ univ.image (ψprev i))
                  ≤ ∑ i ∈ (univ : Finset (Fin t)), #(univ.image (ψprev i)) := card_biUnion_le
                _ ≤ ∑ _i ∈ (univ : Finset (Fin t)), Fintype.card (Fin (m * l) × Fin (k - 1)) :=
                    sum_le_sum fun i _ ↦ (card_image_le.trans_eq (by rw [card_univ]))
                _ = t * Fintype.card (Fin (m * l) × Fin (k - 1)) := by
                    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
            calc #X ≤ #X₀ + #((univ : Finset (Fin t)).biUnion fun i ↦ univ.image (ψprev i)) :=
                  card_union_le _ _
              _ ≤ Fintype.card (Vprev × Fin (k - 1)) +
                    t * Fintype.card (Fin (m * l) × Fin (k - 1)) := Nat.add_le_add hX₀_card hbi
              _ ≤ Fintype.card (Vprev × Fin (k - 1)) +
                    NS * Fintype.card (Fin (m * l) × Fin (k - 1)) := by
                  gcongr
                  exact Nat.le_of_succ_le ht_succ
          let Vint : Finset (Fin n) := univ.filter fun w ↦ ∀ v ∈ S.1, w ∈ coneighborhood H (P v)
          have hVint_ge : (1 / ((r' : ℝ) + 2) + ε') * (n : ℝ) ≤ (#Vint : ℝ) :=
            commonConeighborhood_card_ge (by omega) hε'0 hmin P hP_card S.1 S.2
          have hX_real : (#X : ℝ) ≤ (ε' / 4) * (n : ℝ) :=
            (by exact_mod_cast hX_card : (#X : ℝ) ≤ (B : ℝ)).trans hB_real
          obtain ⟨g, hg_emb, hg_mem⟩ :=
            exists_zycle_embed_sdiff hk hε'0 hmin hzy_mul (fun hm₀ K hK ↦ (hsup₂ hm₀ K hK).2)
              hn_N₂ hVint_ge hX_real
          let ψ : Fin (t + 1) → (Fin (m * l) × Fin (k - 1) → Fin n) := fun i ↦
            if h : i.val < t then ψprev ⟨i.val, h⟩ else g
          refine ⟨ψ, ?_, ?_, ?_⟩
          · intro i
            dsimp only [ψ]
            split_ifs
            · exact hψ_emb _
            · exact hg_emb
          · intro i y ht'
            dsimp only [ψ]
            split_ifs with hlt
            · have hcast : Fin.castLE ht' i =
                  Fin.castLE (Nat.le_of_succ_le ht_succ) ⟨i.val, hlt⟩ :=
                Fin.ext rfl
              rw [hcast]
              exact hψ_mem ⟨i.val, hlt⟩ y (Nat.le_of_succ_le ht_succ)
            · have hi_eq : i.val = t := by omega
              have hcast : eS (Fin.castLE ht' i) = S := by
                dsimp only [S]
                congr 1
                exact Fin.ext hi_eq
              rw [hcast]
              rcases mem_sdiff.mp (hg_mem y) with ⟨hgV, hgX⟩
              refine ⟨fun hmem ↦ hgX (mem_union_left _ hmem), ?_⟩
              exact (mem_filter.mp hgV).2
          · intro i₁ i₂ hne
            dsimp only [ψ]
            split_ifs with h1 h2 h2'
            · have hne' : (⟨i₁.val, h1⟩ : Fin t) ≠ ⟨i₂.val, h2⟩ := fun hEq ↦
                hne (Fin.ext (congrArg (Fin.val : Fin t → ℕ) hEq))
              exact hψ_disj hne'
            · refine disjoint_left.mpr fun w hw1 hw2 ↦ ?_
              rcases mem_image.mp hw2 with ⟨y, _, rfl⟩
              have hmemX : g y ∈ X := mem_union_right _
                (mem_biUnion.mpr ⟨⟨i₁.val, h1⟩, mem_univ _, hw1⟩)
              exact (mem_sdiff.mp (hg_mem y)).2 hmemX
            · refine disjoint_right.mpr fun w hw2 hw1 ↦ ?_
              rcases mem_image.mp hw1 with ⟨y, _, rfl⟩
              have hmemX : g y ∈ X := mem_union_right _
                (mem_biUnion.mpr ⟨⟨i₂.val, h2'⟩, mem_univ _, hw2⟩)
              exact (mem_sdiff.mp (hg_mem y)).2 hmemX
            · exfalso
              have := i₁.isLt
              have := i₂.isLt
              exact hne (Fin.ext (by omega))
      obtain ⟨ψ, hψ_emb, hψ_mem, hψ_disj⟩ := hdisj_all NS le_rfl
      let F : GVert k (r' + 2) (m * l) → Fin n := fun x ↦ match x with
        | Sum.inl p => φ₀ p
        | Sum.inr (S, y) => ψ (eS.symm S) y
      have hFinj : Function.Injective F := by
        intro x₁ x₂ hEq
        rcases x₁ with p₁ | ⟨S₁, y₁⟩ <;> rcases x₂ with p₂ | ⟨S₂, y₂⟩
        · exact congrArg Sum.inl (hφ₀_inj hEq)
        · exfalso
          have hmem : ψ (eS.symm S₂) y₂ ∈ X₀ := by
            change F (Sum.inr (S₂, y₂)) ∈ X₀
            rw [← hEq]
            exact mem_image_of_mem φ₀ (mem_univ p₁)
          exact (hψ_mem (eS.symm S₂) y₂ le_rfl).1 hmem
        · exfalso
          have hmem : ψ (eS.symm S₁) y₁ ∈ X₀ := by
            change F (Sum.inr (S₁, y₁)) ∈ X₀
            rw [hEq]
            exact mem_image_of_mem φ₀ (mem_univ p₂)
          exact (hψ_mem (eS.symm S₁) y₁ le_rfl).1 hmem
        · by_cases hS : S₁ = S₂
          · subst hS
            have hinj := (isEmbed_iff.mp (hψ_emb (eS.symm S₁))).1
            exact congrArg Sum.inr (Prod.ext rfl (hinj hEq))
          · exfalso
            have hne : eS.symm S₁ ≠ eS.symm S₂ := fun h ↦ hS (eS.symm.injective h)
            have hw1 : F (Sum.inr (S₁, y₁)) ∈ univ.image (ψ (eS.symm S₁)) :=
              mem_image_of_mem _ (mem_univ y₁)
            have hw2 : F (Sum.inr (S₁, y₁)) ∈ univ.image (ψ (eS.symm S₂)) := by
              rw [hEq]
              exact mem_image_of_mem _ (mem_univ y₂)
            exact disjoint_left.mp (hψ_disj hne) hw1 hw2
      refine embeds_iff.mpr ⟨F, isEmbed_iff.mpr ⟨hFinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
      rcases (mem_edges_gGraph_succ_succ_iff (by omega)).mp he with
        ⟨e₀, he₀, rfl⟩ | ⟨S, e₀, he₀, rfl⟩ | ⟨S, v, y, hvS, rfl⟩
      · have himg : (e₀.image gInl).image F = e₀.image φ₀ := by
          rw [image_image]; rfl
        rw [himg]
        exact (isHom_iff.mp hφ₀_hom) e₀ he₀
      · have himg : (e₀.image (gInr S)).image F = e₀.image (ψ (eS.symm S)) := by
          rw [image_image]; rfl
        rw [himg]
        exact (isHom_iff.mp (isEmbed_iff.mp (hψ_emb (eS.symm S))).2) e₀ he₀
      · have himg : (insert (gInr S y)
            ((univ : Finset (Fin (k - 1))).image fun j ↦ gInl (v, j))).image F =
            insert (ψ (eS.symm S) y) (P v) := by
          rw [image_insert, image_image]
          rfl
        rw [himg, ← mem_coneighborhood_iff]
        have hv' : v ∈ (eS (Fin.castLE le_rfl (eS.symm S))).1 := by
          simpa only [Fin.castLE_refl, Equiv.apply_symm_apply] using hvS
        exact (hψ_mem (eS.symm S) y le_rfl).2 v hv'

end PropertyOne

/-! ### Property (2): non-embeddability of `gGraph k r l` into `hrFpHypergraph k r p η n hr` -/

section PropertyTwo

/-- **Property (2)**: for every `k ≥ 3`, `r ≥ 1`, and `l ≥ 2`, there exists `p₀` such that
for every prime `p ≥ p₀`, `η > 0`, and `n : ℕ` with `p ∣ n - (r - 1) * hrPartSize r η n`,
`gGraph k r l` does not embed into `hrFpHypergraph k r p η n hr`. -/
theorem gGraph_not_embeds_hrFp {k r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) {l : ℕ} (hl : 2 ≤ l) :
    ∃ p₀ : ℕ, ∀ p : ℕ, Nat.Prime p → p₀ ≤ p → ∀ (η : ℝ) (n : ℕ), 0 < η →
      p ∣ (n - (r - 1) * hrPartSize r η n) →
      ¬ (gGraph k r l).Embeds (hrFpHypergraph k r p η n hr) := by
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero =>
      refine ⟨(k - 1) ^ l + 2, fun p hp_prime hp_ge η n _ _ hemb ↦ ?_⟩
      rw [gGraph_one, hrFpHypergraph_one] at hemb
      exact not_zycle_embeds_fpHypergraph hk hl hp_prime (by omega) hemb
    | succ r'' =>
      let r₁ : ℕ := r'' + 1
      obtain ⟨p₀_IH, hp₀_IH⟩ := ih (by omega : 1 ≤ r₁)
      refine ⟨max p₀_IH ((k - 1) ^ l + 2), fun p hp_prime hp_ge η n hη hdvd hemb ↦ ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · rcases embeds_iff.mp hemb with ⟨f, _⟩
        obtain ⟨x⟩ := nonempty_gVert hk hr hl
        exact Fin.elim0 (f x)
      · rcases embeds_iff.mp hemb with ⟨f, hf⟩
        rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
        let H := hrFpHypergraph (k := k) (r := r₁ + 1) (p := p) η n hr
        by_cases hmiss : ∃ i : Fin (r₁ + 1), i.val < r₁ ∧
            ∀ v : GVert k r₁ l, ∃ j : Fin (k - 1),
              f (gInl (v, j)) ∉ hrPart (r₁ + 1) η n hr i
        · rcases hmiss with ⟨i, hi_lt, hfor⟩
          let U : Finset (Fin n) := univ \ hrPart (r₁ + 1) η n hr i
          let jOf : GVert k r₁ l → Fin (k - 1) := fun v ↦ (hfor v).choose
          have hjOf : ∀ v, f (gInl (v, jOf v)) ∈ U := fun v ↦
            mem_sdiff.mpr ⟨mem_univ _, (hfor v).choose_spec⟩
          let g : GVert k r₁ l → ↥U := fun v ↦ ⟨f (gInl (v, jOf v)), hjOf v⟩
          have hg_inj : Function.Injective g := fun v₁ v₂ hEq ↦ by
            have hval : f (gInl (v₁, jOf v₁)) = f (gInl (v₂, jOf v₂)) :=
              congrArg Subtype.val hEq
            exact (Prod.mk.inj (gInl_injective (hfinj hval))).1
          have hg_emb : (gGraph k r₁ l).Embeds (restrictToFinset H U) := by
            refine embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hg_inj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
            rw [mem_edges_restrictToFinset_iff]
            let e' : Finset (GVert k r₁ l × Fin (k - 1)) := e.image fun v ↦ (v, jOf v)
            have hinj' : Function.Injective (fun v : GVert k r₁ l ↦ (v, jOf v)) :=
              fun _ _ h ↦ (Prod.mk.inj h).1
            have he'_card : #e' = k := by
              rw [card_image_of_injective _ hinj', (gGraph k r₁ l).edge_card e he]
            have he'_fst : e'.image Prod.fst = e := by
              rw [image_image]
              exact image_id
            have he'_mem : e' ∈ (blowup (gGraph k r₁ l) (k - 1)).edges :=
              mem_edges_blowup_iff.mpr ⟨he'_card, he'_fst ▸ he⟩
            have he_succ : e'.image gInl ∈ (gGraph k (r'' + 2) l).edges :=
              (mem_edges_gGraph_succ_succ_iff (by omega)).mpr (Or.inl ⟨e', he'_mem, rfl⟩)
            have himg : (e.image g).image Subtype.val = (e'.image gInl).image f := by
              rw [image_image, image_image, image_image]
              rfl
            rw [himg]
            exact (isHom_iff.mp hfhom) _ he_succ
          have hiso := delete_part_hrFpHypergraph_isIso (k := k) (r := r₁) (p := p)
            (by omega : 1 ≤ r₁) hi_lt hη hn_pos
          rcases hiso with ⟨hη'_pos, _, hm_eq, hiso_rel⟩
          rcases isIso_iff.mp hiso_rel with ⟨φ⟩
          have hIH_emb : (gGraph k r₁ l).Embeds
              (hrFpHypergraph k r₁ p (1 - (r₁ : ℝ) * (hrPartSize (r₁ + 1) η n : ℝ) /
                ((n - hrPartSize (r₁ + 1) η n : ℕ) : ℝ))
                (n - hrPartSize (r₁ + 1) η n) (by omega)) :=
            embeds_trans' hg_emb φ.isInducedEmbed.isEmbed.embeds
          have hdvd' : p ∣ (n - hrPartSize (r₁ + 1) η n) -
              (r₁ - 1) * hrPartSize r₁
                (1 - (r₁ : ℝ) * (hrPartSize (r₁ + 1) η n : ℝ) /
                  ((n - hrPartSize (r₁ + 1) η n : ℕ) : ℝ))
                (n - hrPartSize (r₁ + 1) η n) := by
            rw [hm_eq]
            simpa only [Nat.add_sub_cancel] using hdvd
          exact hp₀_IH p hp_prime ((le_max_left _ _).trans hp_ge) _ _ hη'_pos hdvd' hIH_emb
        · push Not at hmiss
          have hex_v : ∀ i : Fin r₁, ∃ v : GVert k r₁ l, ∀ j : Fin (k - 1),
              f (gInl (v, j)) ∈ hrPart (r₁ + 1) η n hr i.castSucc :=
            fun i ↦ hmiss i.castSucc i.isLt
          let v : Fin r₁ → GVert k r₁ l := fun i ↦ (hex_v i).choose
          have hv_mem : ∀ (i : Fin r₁) (j : Fin (k - 1)),
              f (gInl (v i, j)) ∈ hrPart (r₁ + 1) η n hr i.castSucc :=
            fun i ↦ (hex_v i).choose_spec
          have hv_inj : Function.Injective v := fun i₁ i₂ hEq ↦ by
            let j₀ : Fin (k - 1) := ⟨0, by omega⟩
            have h1 := hv_mem i₁ j₀
            have h2 := hv_mem i₂ j₀
            rw [hEq] at h1
            by_contra hne
            have hcast_ne : i₁.castSucc ≠ i₂.castSucc := fun h ↦
              hne (Fin.castSucc_injective r₁ h)
            exact disjoint_left.mp (hrPart_disjoint hcast_ne) h1 h2
          let Sset : Finset (GVert k r₁ l) := univ.image v
          have hSset_card : #Sset = r'' + 1 := by
            rw [card_image_of_injective _ hv_inj, card_univ, Fintype.card_fin]
          let S : {S : Finset (GVert k (r'' + 1) l) // #S = r'' + 1} := ⟨Sset, hSset_card⟩
          let Vlast : Finset (Fin n) := hrPart (r₁ + 1) η n hr ⟨r₁, by omega⟩
          have hy_last : ∀ y : Fin l × Fin (k - 1), f (gInr S y) ∈ Vlast := by
            intro y
            have huniv : f (gInr S y) ∈ (univ : Finset (Fin (r₁ + 1))).biUnion
                (hrPart (r₁ + 1) η n hr) := by
              rw [biUnion_hrPart]
              exact mem_univ _
            rcases mem_biUnion.mp huniv with ⟨a, _, ha_mem⟩
            by_cases ha_lt : a.val < r₁
            · exfalso
              let i : Fin r₁ := ⟨a.val, ha_lt⟩
              have hi_eq : i.castSucc = a := Fin.ext rfl
              let eCross : Finset (GVert k (r'' + 2) l) :=
                insert (gInr S y)
                  ((univ : Finset (Fin (k - 1))).image fun j ↦ gInl (v i, j))
              have heCross_mem : eCross ∈ (gGraph k (r'' + 2) l).edges :=
                (mem_edges_gGraph_succ_succ_iff (by omega)).mpr
                  (Or.inr (Or.inr ⟨S, v i, y, mem_image_of_mem v (mem_univ i), rfl⟩))
              have himg_edge : eCross.image f ∈ H.edges := (isHom_iff.mp hfhom) eCross heCross_mem
              have himg_sub : eCross.image f ⊆ hrPart (r₁ + 1) η n hr a := by
                intro w hw
                rcases mem_image.mp hw with ⟨x, hx, rfl⟩
                rcases mem_insert.mp hx with rfl | hx_inl
                · exact ha_mem
                · rcases mem_image.mp hx_inl with ⟨j, _, rfl⟩
                  rw [← hi_eq]
                  exact hv_mem i j
              rcases (mem_edges_hrFpHypergraph_iff.mp himg_edge).2 with hcross | htype2
              · exact hcross a himg_sub
              · rcases htype2 with ⟨E, _, hEeq⟩
                have hy_img : f (gInr S y) ∈ eCross.image f :=
                  mem_image_of_mem f (mem_insert_self _ _)
                rw [← hEeq] at hy_img
                rcases mem_image.mp hy_img with ⟨x, _, hx_eq⟩
                have hx_last : f (gInr S y) ∈ Vlast := by
                  rw [← hx_eq]
                  refine mem_hrPart_last_iff.mpr ?_
                  change (r₁ + 1 - 1) * hrPartSize (r₁ + 1) η n ≤
                    (r₁ + 1 - 1) * hrPartSize (r₁ + 1) η n + x.val
                  omega
                have ha_ne : a ≠ ⟨r₁, by omega⟩ := fun h ↦ by
                  have hval : a.val = r₁ := congrArg Fin.val h
                  omega
                exact disjoint_left.mp (hrPart_disjoint ha_ne) ha_mem hx_last
            · have ha_eq : a = ⟨r₁, by omega⟩ := by
                apply Fin.ext
                change a.val = r₁
                have := a.isLt
                omega
              dsimp only [Vlast]
              rwa [← ha_eq]
          let g : Fin l × Fin (k - 1) → ↥Vlast := fun y ↦ ⟨f (gInr S y), hy_last y⟩
          have hg_inj : Function.Injective g := fun y₁ y₂ hEq ↦
            gInr_injective S (hfinj (congrArg Subtype.val hEq))
          have hzy_R : (zycle k l).Embeds (restrictToFinset H Vlast) := by
            refine embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hg_inj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
            rw [mem_edges_restrictToFinset_iff]
            have himg : (e.image g).image Subtype.val =
                (e.image (gInr S)).image f := by
              rw [image_image, image_image]
              rfl
            have he_g : e.image (gInr S) ∈ (gGraph k (r'' + 2) l).edges :=
              (mem_edges_gGraph_succ_succ_iff (by omega)).mpr (Or.inr (Or.inl ⟨S, e, he, rfl⟩))
            rw [himg]
            exact (isHom_iff.mp hfhom) _ he_g
          rcases isIso_iff.mp (restrict_last_hrFpHypergraph_isIso (k := k) (r := r₁ + 1) (p := p)
              hη.le) with ⟨φ⟩
          have hzy_fp : (zycle k l).Embeds
              (fpHypergraph k p (n - (r₁ + 1 - 1) * hrPartSize (r₁ + 1) η n)) :=
            embeds_trans' hzy_R φ.isInducedEmbed.isEmbed.embeds
          exact not_zycle_embeds_fpHypergraph hk hl hp_prime
            (by have := (le_max_right p₀_IH ((k - 1) ^ l + 2)).trans hp_ge; omega) hzy_fp

end PropertyTwo

end Papers.arxiv_2502_13485
