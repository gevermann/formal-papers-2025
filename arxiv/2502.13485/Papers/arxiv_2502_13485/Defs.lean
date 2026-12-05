module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Li, Weichan Liu, Bjarne Schülke,
   Wanting Sun, "Infinitely many accumulation points of codegree Turán densities",
   arXiv:2502.13485, https://arxiv.org/abs/2502.13485. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Data.ZMod.Basic

/-!
# Minimum Codegree, Blow-Ups, Zycles, and Algebraic Hypergraphs

Core definitions and structural lemmas for studying accumulation points of codegree Turán densities
of `k`-uniform hypergraphs over `TauCeti.UniformHypergraph`:

1. **Coneighborhoods and minimum codegree**: `coneighborhood`, `minCodegree`, cardinality and
   extremal characterizations, codegree handshaking (`sum_codegree_powersetCard_eq`,
   `choose_mul_minCodegree_le`), and hypergraph isomorphism invariance (`iso_codegree_eq`,
   `iso_minCodegree_eq`, `minCodegree_mapEquiv`).
2. **Induced restriction onto a finite vertex subset**: `restrictToFinset`, induced embedding into
   the ambient hypergraph (`isInducedEmbed_restrictToFinset_val`, `restrictToFinset_embeds`), and
   restricted codegree/coneighborhood formulas (`codegree_restrictToFinset_eq`,
   `coneighborhood_restrictToFinset_card`).
3. **Hypergraph `t`-blow-ups**: `blowup`, projection homomorphism (`isHom_blowup_fst`), monotonicity
   (`embeds_blowup_self`, `blowup_embeds_mono`), and homomorphism lifting into a blow-up
   (`embeds_blowup_of_isHom`).
4. **`k`-uniform zycles**: cyclic successor `zycleSucc`, hyperedges `zycleEdge`, the `k`-uniform
   zycle `zycle k l`, and embedding of `zycle k (m * l)` into `blowup (zycle k l) m`
   (`zycle_embeds_blowup_mul`).
5. **Algebraic extremal hypergraphs over `ZMod p`**: cyclic residue labeling `fpLabel`, balanced
   residue classes `fpPart` (`card_fpPart`), and the `k`-uniform hypergraph `fpHypergraph k p n`
   together with characterization of its second edge family (`fpHypergraph_type_two_iff`).

## Main declarations

- `Papers.arxiv_2502_13485.coneighborhood`, `card_coneighborhood_eq_codegree`,
  `codegree_le_card_sub`
- `Papers.arxiv_2502_13485.minCodegree`, `minCodegree_le_codegree`,
  `exists_codegree_eq_minCodegree`, `le_minCodegree_iff`, `minCodegree_complete`,
  `sum_codegree_powersetCard_eq`, `choose_mul_minCodegree_le`, `iso_codegree_eq`,
  `iso_minCodegree_eq`, `minCodegree_mapEquiv`
- `Papers.arxiv_2502_13485.restrictToFinset`, `isInducedEmbed_restrictToFinset_val`,
  `restrictToFinset_embeds`, `codegree_restrictToFinset_eq`,
  `coneighborhood_restrictToFinset_card`
- `Papers.arxiv_2502_13485.blowup`, `isHom_blowup_fst`, `embeds_blowup_self`,
  `blowup_embeds_mono`, `embeds_blowup_of_isHom`
- `Papers.arxiv_2502_13485.zycleSucc`, `zycleEdge`, `zycle`, `zycle_embeds_blowup_mul`
- `Papers.arxiv_2502_13485.fpLabel`, `fpPart`, `card_fpPart`, `fpHypergraph`,
  `fpHypergraph_type_two_iff`

## Source correspondence

All references below refer to `main.tex`
(`arXiv:2502.13485`, 2026-02-03):

- Section 1 (`\label{SEC:Introduction}`, minimum codegree `δ(H)`): `minCodegree`,
  `minCodegree_le_codegree`, `exists_codegree_eq_minCodegree`, `le_minCodegree_iff`,
  `sum_codegree_powersetCard_eq`, `choose_mul_minCodegree_le`, `iso_codegree_eq`,
  `iso_minCodegree_eq`, `minCodegree_mapEquiv`.
- Section 2 (Preliminaries: coneighborhoods, `t`-blow-ups `F(t)`, homomorphisms, and induced
  restrictions): `coneighborhood`, `card_coneighborhood_eq_codegree`, `restrictToFinset`,
  `coneighborhood_restrictToFinset_card`, `blowup`, `isHom_blowup_fst`, `embeds_blowup_self`,
  `blowup_embeds_mono`, `embeds_blowup_of_isHom`.
- `\label{dfn:Zell}` and Section 3 (`Z_{m ⋅ ℓ}^{(k)} ⊆ Z_ℓ^{(k)}(m)`): `zycleSucc`, `zycleEdge`,
  `zycle`, `card_zycleEdge`, `zycle_embeds_blowup_mul`.
- `\label{dfn:alggraph}`: `fpLabel`, `fpPart`, `card_fpPart`, `fpHypergraph`,
  `fpHypergraph_type_two_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_13485

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Coneighborhoods -/

section Coneighborhood

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The coneighborhood `N_H(S) = {v ∈ V | insert v S ∈ H.edges}` of a vertex subset `S` in a
`k`-uniform hypergraph `H`. -/
def coneighborhood (H : UniformHypergraph k V) (S : Finset V) : Finset V :=
  univ.filter fun v ↦ insert v S ∈ H.edges

/-- Definitional unfolding of `coneighborhood H S`. -/
lemma coneighborhood_def (H : UniformHypergraph k V) (S : Finset V) :
    coneighborhood H S = univ.filter fun v ↦ insert v S ∈ H.edges := by rfl

/-- Membership characterization of `coneighborhood H S`. -/
@[simp, grind =] lemma mem_coneighborhood_iff {H : UniformHypergraph k V} {S : Finset V} {v : V} :
    v ∈ coneighborhood H S ↔ insert v S ∈ H.edges := by
  rw [coneighborhood_def, mem_filter]
  simp

/-- When `#S = k - 1`, no element of `S` belongs to `coneighborhood H S`. -/
theorem notMem_coneighborhood_of_mem {H : UniformHypergraph k V} {S : Finset V} (hS : #S = k - 1)
    {v : V} (hv : v ∈ S) : v ∉ coneighborhood H S := by
  rw [mem_coneighborhood_iff, insert_eq_of_mem hv]
  intro he
  have hpos : 0 < #S := card_pos.mpr ⟨v, hv⟩
  have hk : #S = k := H.edge_card S he
  omega

/-- For `1 ≤ k` and `#S = k - 1`, the cardinality of `coneighborhood H S` equals `H.codegree S`. -/
theorem card_coneighborhood_eq_codegree {H : UniformHypergraph k V} {S : Finset V}
    (hk : 1 ≤ k) (hS : #S = k - 1) : #(coneighborhood H S) = H.codegree S := by
  rw [codegree_def]
  refine card_bij (fun v _ ↦ insert v S) ?_ ?_ ?_
  · intro v hv
    exact mem_filter.mpr ⟨mem_coneighborhood_iff.mp hv, subset_insert v S⟩
  · intro v₁ hv₁ v₂ _ hEq
    have hmem : v₁ ∈ insert v₂ S := hEq ▸ mem_insert_self v₁ S
    rcases mem_insert.mp hmem with rfl | hv₁_in_S
    · rfl
    · exact absurd hv₁ (notMem_coneighborhood_of_mem hS hv₁_in_S)
  · intro e he
    rcases mem_filter.mp he with ⟨heH, hSe⟩
    have hcard : #(e \ S) = 1 := by
      rw [card_sdiff_of_subset hSe, H.edge_card e heH, hS]
      omega
    rcases card_eq_one.mp hcard with ⟨v, hv⟩
    have hins : insert v S = e := by
      rw [← singleton_union, ← hv, sdiff_union_of_subset hSe]
    exact ⟨v, mem_coneighborhood_iff.mpr (hins.symm ▸ heH), hins⟩

/-- For `1 ≤ k` and `#S = k - 1`, the codegree `H.codegree S` is at most `|V| - (k - 1)`. -/
theorem codegree_le_card_sub {H : UniformHypergraph k V} {S : Finset V}
    (hk : 1 ≤ k) (hS : #S = k - 1) : H.codegree S ≤ Fintype.card V - (k - 1) := by
  rw [← card_coneighborhood_eq_codegree hk hS]
  have hsub : coneighborhood H S ⊆ univ \ S := fun v hv ↦
    mem_sdiff.mpr ⟨mem_univ v, fun hvS ↦ notMem_coneighborhood_of_mem hS hvS hv⟩
  calc #(coneighborhood H S)
      ≤ #(univ \ S) := card_le_card hsub
    _ = Fintype.card V - (k - 1) := by rw [card_sdiff_of_subset (subset_univ S), card_univ, hS]

end Coneighborhood

/-! ### Minimum codegree and handshaking -/

section MinCodegree

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The minimum `(k - 1)`-codegree `δ_{k-1}(H) = min_{S ∈ V^{(k-1)}} d_H(S)` of a `k`-uniform
hypergraph `H`, defaulting to `0` when `|V| < k - 1`. -/
def minCodegree (H : UniformHypergraph k V) : ℕ :=
  if h : ((univ : Finset V).powersetCard (k - 1)).Nonempty then
    ((univ : Finset V).powersetCard (k - 1)).inf' h H.codegree
  else 0

/-- Definitional unfolding of `minCodegree H`. -/
lemma minCodegree_def (H : UniformHypergraph k V) :
    minCodegree H = if h : ((univ : Finset V).powersetCard (k - 1)).Nonempty then
      ((univ : Finset V).powersetCard (k - 1)).inf' h H.codegree
    else 0 := by rfl

/-- When `|V| < k - 1`, there are no `(k - 1)`-subsets of `V` and `minCodegree H = 0`. -/
theorem minCodegree_eq_zero_of_card_lt {H : UniformHypergraph k V}
    (h : Fintype.card V < k - 1) : minCodegree H = 0 := by
  have hnot : ¬ ((univ : Finset V).powersetCard (k - 1)).Nonempty := by
    rw [powersetCard_nonempty, card_univ]
    omega
  rw [minCodegree_def]
  split_ifs
  rfl

/-- Every `(k - 1)`-element vertex subset `S` has codegree at least `minCodegree H`. -/
theorem minCodegree_le_codegree {H : UniformHypergraph k V} {S : Finset V} (hS : #S = k - 1) :
    minCodegree H ≤ H.codegree S := by
  have hmem : S ∈ (univ : Finset V).powersetCard (k - 1) :=
    mem_powersetCard.mpr ⟨subset_univ S, hS⟩
  rw [minCodegree_def]
  split_ifs with hne
  · exact inf'_le _ hmem
  · exact absurd ⟨S, hmem⟩ hne

/-- When `k - 1 ≤ |V|`, some `(k - 1)`-element subset `S` attains
`H.codegree S = minCodegree H`. -/
theorem exists_codegree_eq_minCodegree {H : UniformHypergraph k V}
    (hcard : k - 1 ≤ Fintype.card V) :
    ∃ S : Finset V, #S = k - 1 ∧ H.codegree S = minCodegree H := by
  have hne : ((univ : Finset V).powersetCard (k - 1)).Nonempty := by
    rwa [powersetCard_nonempty, card_univ]
  rcases exists_mem_eq_inf' hne H.codegree with ⟨S, hS, hEq⟩
  refine ⟨S, (mem_powersetCard.mp hS).2, ?_⟩
  rw [minCodegree_def]
  split_ifs
  exact hEq.symm

/-- When `k - 1 ≤ |V|`, `d ≤ minCodegree H` holds if and only if `d ≤ H.codegree S` for every
`S` with `#S = k - 1`. -/
theorem le_minCodegree_iff {H : UniformHypergraph k V} (hcard : k - 1 ≤ Fintype.card V) {d : ℕ} :
    d ≤ minCodegree H ↔ ∀ S : Finset V, #S = k - 1 → d ≤ H.codegree S := by
  have hne : ((univ : Finset V).powersetCard (k - 1)).Nonempty := by
    rwa [powersetCard_nonempty, card_univ]
  refine ⟨fun hd S hS ↦ hd.trans (minCodegree_le_codegree hS), fun hall ↦ ?_⟩
  rw [minCodegree_def]
  split_ifs
  exact le_inf' _ _ fun S hS ↦ hall S (mem_powersetCard.mp hS).2

/-- When `1 ≤ k` and `k - 1 ≤ |V|`, `minCodegree H ≤ |V| - (k - 1)`. -/
theorem minCodegree_le_card_sub {H : UniformHypergraph k V} (hk : 1 ≤ k)
    (hcard : k - 1 ≤ Fintype.card V) : minCodegree H ≤ Fintype.card V - (k - 1) := by
  rcases exists_codegree_eq_minCodegree (H := H) hcard with ⟨S, hS, hEq⟩
  rw [← hEq]
  exact codegree_le_card_sub hk hS

/-- For `1 ≤ k`, `minCodegree H ≤ |V|`. -/
theorem minCodegree_le_card {H : UniformHypergraph k V} (hk : 1 ≤ k) :
    minCodegree H ≤ Fintype.card V := by
  by_cases hcard : k - 1 ≤ Fintype.card V
  · exact (minCodegree_le_card_sub hk hcard).trans (Nat.sub_le _ _)
  · rw [minCodegree_eq_zero_of_card_lt (not_le.mp hcard)]
    exact Nat.zero_le _

/-- For `1 ≤ k` and `k - 1 ≤ |V|`, the complete `k`-uniform hypergraph on `V` has minimum codegree
`|V| - (k - 1)`. -/
theorem minCodegree_complete (hk : 1 ≤ k) (hcard : k - 1 ≤ Fintype.card V) :
    minCodegree (complete k V) = Fintype.card V - (k - 1) := by
  refine le_antisymm (minCodegree_le_card_sub hk hcard) ((le_minCodegree_iff hcard).mpr ?_)
  intro S hS
  rw [← card_coneighborhood_eq_codegree hk hS]
  have hcon : coneighborhood (complete k V) S = univ \ S := by
    ext v
    rw [mem_coneighborhood_iff, mem_edges_complete, mem_sdiff]
    simp only [mem_univ, true_and]
    by_cases hv : v ∈ S
    · simp [insert_eq_of_mem hv, hS, show k - 1 ≠ k by omega, hv]
    · rw [card_insert_of_notMem hv, hS, show k - 1 + 1 = k by omega]
      exact ⟨fun _ ↦ hv, fun _ ↦ rfl⟩
  rw [hcon, card_sdiff_of_subset (subset_univ S), card_univ, hS]

/-- **Codegree handshaking identity**: for `1 ≤ k`, summing `H.codegree S` over all `(k - 1)`-sets
`S ⊆ V` equals `k * #H.edges`. -/
theorem sum_codegree_powersetCard_eq (hk : 1 ≤ k) (H : UniformHypergraph k V) :
    ∑ S ∈ (univ : Finset V).powersetCard (k - 1), H.codegree S = k * #H.edges := by
  have hcod : ∀ S : Finset V, H.codegree S = ∑ e ∈ H.edges, if S ⊆ e then 1 else 0 := fun S ↦ by
    rw [codegree_def, card_eq_sum_ones, sum_filter]
  simp_rw [hcod]
  rw [sum_comm]
  have hch : k.choose (k - 1) = k := by
    cases k with
    | zero => omega
    | succ m => exact Nat.choose_succ_self_right m
  have he : ∀ e ∈ H.edges,
      (∑ S ∈ (univ : Finset V).powersetCard (k - 1), if S ⊆ e then 1 else 0) = k := by
    intro e heH
    rw [← sum_filter, ← card_eq_sum_ones]
    have hfilt : ((univ : Finset V).powersetCard (k - 1)).filter (· ⊆ e) =
        e.powersetCard (k - 1) := by
      ext S
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      exact and_comm
    rw [hfilt, card_powersetCard, H.edge_card e heH, hch]
  rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_comm]

/-- Lower bound on `k * #H.edges` in terms of `minCodegree H`:
`(|V|.choose (k - 1)) * minCodegree H ≤ k * #H.edges`. -/
theorem choose_mul_minCodegree_le (hk : 1 ≤ k) (H : UniformHypergraph k V) :
    (Fintype.card V).choose (k - 1) * minCodegree H ≤ k * #H.edges := by
  calc (Fintype.card V).choose (k - 1) * minCodegree H
      = ∑ _S ∈ (univ : Finset V).powersetCard (k - 1), minCodegree H := by
          rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]
    _ ≤ ∑ S ∈ (univ : Finset V).powersetCard (k - 1), H.codegree S :=
          sum_le_sum fun S hS ↦ minCodegree_le_codegree (mem_powersetCard.mp hS).2
    _ = k * #H.edges := sum_codegree_powersetCard_eq hk H

end MinCodegree

/-- The empty `k`-uniform hypergraph has minimum codegree `0`. -/
@[simp] theorem minCodegree_empty (k : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    minCodegree (empty k V) = 0 := by
  rw [minCodegree_def]
  split_ifs with h
  · rcases h with ⟨S, hS⟩
    refine Nat.eq_zero_of_le_zero ((inf'_le _ hS).trans_eq ?_)
    simp [codegree_def]
  · rfl

/-! ### Isomorphism invariance of codegrees -/

section CodegreeIso

variable {k : ℕ} {U V : Type*}

/-- Hypergraph isomorphisms preserve subset codegrees: `H.codegree (S.image φ) = F.codegree S`. -/
theorem iso_codegree_eq [DecidableEq U] [DecidableEq V] {F : UniformHypergraph k U}
    {H : UniformHypergraph k V} (φ : F.Iso H) (S : Finset U) :
    H.codegree (S.image φ) = F.codegree S := by
  have himg : S.image φ = S.map φ.toEquiv.toEmbedding := by
    rw [← Iso.coe_toEquiv]
    exact (map_eq_image φ.toEquiv.toEmbedding S).symm
  rw [himg, codegree_def, codegree_def]
  refine card_bij (fun e _ ↦ e.map φ.toEquiv.symm.toEmbedding)
    (fun e he ↦ ?_)
    (fun _ _ _ _ hEq ↦ (Finset.mapEmbedding φ.toEquiv.symm.toEmbedding).injective hEq)
    (fun f hf ↦ ?_)
  · rcases mem_filter.mp he with ⟨heH, hSe⟩
    have hmemF : e.map φ.toEquiv.symm.toEmbedding ∈ F.edges := by
      simpa only [Iso.symm_toEquiv] using (φ.symm.map_mem_edges_iff (e := e)).mpr heH
    refine mem_filter.mpr ⟨hmemF, fun u hu ↦ ?_⟩
    exact mem_map.mpr ⟨φ.toEquiv u, hSe (mem_map.mpr ⟨u, hu, rfl⟩), φ.toEquiv.symm_apply_apply u⟩
  · rcases mem_filter.mp hf with ⟨hfF, hSf⟩
    refine ⟨f.map φ.toEquiv.toEmbedding,
      mem_filter.mpr ⟨φ.map_mem_edges_iff.mpr hfF, map_subset_map.mpr hSf⟩, ?_⟩
    ext u
    simp only [mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hux⟩ ↦ (φ.toEquiv.symm_apply_apply x).symm.trans hux ▸ hx,
      fun hu ↦ ⟨φ.toEquiv u, ⟨u, hu, rfl⟩, φ.toEquiv.symm_apply_apply u⟩⟩

private lemma iso_minCodegree_le [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H)
    (hV : k - 1 ≤ Fintype.card V) : minCodegree F ≤ minCodegree H := by
  refine (le_minCodegree_iff hV).mpr fun T hT ↦ ?_
  let S : Finset U := T.image φ.toEquiv.symm
  have hS : #S = k - 1 := by
    rw [card_image_of_injective _ φ.toEquiv.symm.injective, hT]
  have himg : S.image φ = T := by
    ext v
    simp only [S, mem_image, ← Iso.coe_toEquiv]
    exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hvw⟩ ↦ by rwa [← hvw, φ.toEquiv.apply_symm_apply],
      fun hv ↦ ⟨φ.toEquiv.symm v, ⟨v, hv, rfl⟩, φ.toEquiv.apply_symm_apply v⟩⟩
  calc minCodegree F
      ≤ F.codegree S := minCodegree_le_codegree hS
    _ = H.codegree (S.image φ) := (iso_codegree_eq φ S).symm
    _ = H.codegree T := by rw [himg]

/-- Isomorphic `k`-uniform hypergraphs on finite vertex types have equal minimum codegrees. -/
theorem iso_minCodegree_eq [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H) :
    minCodegree F = minCodegree H := by
  have hcardUV : Fintype.card U = Fintype.card V := Fintype.card_congr φ.toEquiv
  by_cases hcard : k - 1 ≤ Fintype.card U
  · exact le_antisymm (iso_minCodegree_le φ (hcardUV ▸ hcard)) (iso_minCodegree_le φ.symm hcard)
  · rw [minCodegree_eq_zero_of_card_lt (not_le.mp hcard),
      minCodegree_eq_zero_of_card_lt (hcardUV ▸ not_le.mp hcard)]

/-- Pushing forward a `k`-uniform hypergraph along a bijection preserves `minCodegree`. -/
@[simp] theorem minCodegree_mapEquiv [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph k U} {e : U ≃ V} :
    minCodegree (F.mapEquiv e) = minCodegree F :=
  iso_minCodegree_eq (F.isoMapEquiv e).symm

end CodegreeIso

/-! ### Induced restriction onto a `Finset` subtype -/

section RestrictToFinset

variable {k : ℕ} {V : Type*} [DecidableEq V]

private lemma subtype_image_val_eq {U f : Finset V} (hfU : f ⊆ U) :
    (f.subtype (· ∈ U)).image Subtype.val = f := by
  ext x
  simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfU hx, hx⟩⟩

private lemma image_val_subtype_eq {U : Finset V} (e : Finset ↥U) :
    (e.image Subtype.val).subtype (· ∈ U) = e := by
  ext ⟨x, hxU⟩
  simp only [mem_subtype, mem_image, Subtype.exists]
  exact ⟨fun ⟨y, hyU, hy, hxy⟩ ↦ by subst hxy; exact hy, fun hx ↦ ⟨x, hxU, hx, rfl⟩⟩

private lemma image_val_subset {U : Finset V} (e : Finset ↥U) : e.image Subtype.val ⊆ U := by
  intro x hx
  rcases mem_image.mp hx with ⟨y, _, rfl⟩
  exact y.2

/-- The induced `k`-uniform hypergraph on the subtype `↥U` of a finite vertex subset `U : Finset V`.
-/
def restrictToFinset (H : UniformHypergraph k V) (U : Finset V) : UniformHypergraph k ↥U where
  edges := (H.induce U).edges.image (Finset.subtype (· ∈ U))
  edge_card e he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
    rw [← card_image_of_injective _ Subtype.val_injective, subtype_image_val_eq hfU]
    exact H.edge_card f hfH

/-- Definitional unfolding of `restrictToFinset H U`. -/
lemma restrictToFinset_def (H : UniformHypergraph k V) (U : Finset V) :
    restrictToFinset H U = ⟨(H.induce U).edges.image (Finset.subtype (· ∈ U)), fun e he ↦ by
      rcases mem_image.mp he with ⟨f, hf, rfl⟩
      rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
      rw [← card_image_of_injective _ Subtype.val_injective, subtype_image_val_eq hfU]
      exact H.edge_card f hfH⟩ := by rfl

/-- The edge finset of `restrictToFinset H U` is the subtype image of `(H.induce U).edges`. -/
lemma edges_restrictToFinset (H : UniformHypergraph k V) (U : Finset V) :
    (restrictToFinset H U).edges = (H.induce U).edges.image (Finset.subtype (· ∈ U)) := by rfl

/-- A subset `e : Finset ↥U` is an edge of `restrictToFinset H U` iff `e.image Subtype.val` is an
edge of `H`. -/
@[simp, grind =] lemma mem_edges_restrictToFinset_iff {H : UniformHypergraph k V} {U : Finset V}
    {e : Finset ↥U} :
    e ∈ (restrictToFinset H U).edges ↔ e.image Subtype.val ∈ H.edges := by
  rw [edges_restrictToFinset, mem_image]
  refine ⟨?_, fun heH ↦ ⟨e.image Subtype.val,
    mem_induce_edges_iff.mpr ⟨heH, image_val_subset e⟩, image_val_subtype_eq e⟩⟩
  rintro ⟨f, hf, rfl⟩
  rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
  rwa [subtype_image_val_eq hfU]

/-- The edge count of `restrictToFinset H U` equals that of `H.induce U`. -/
theorem card_edges_restrictToFinset {H : UniformHypergraph k V} {U : Finset V} :
    #(restrictToFinset H U).edges = #(H.induce U).edges := by
  rw [edges_restrictToFinset]
  refine card_image_of_injOn fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_
  rw [← subtype_image_val_eq (mem_induce_edges_iff.mp hf₁).2,
    ← subtype_image_val_eq (mem_induce_edges_iff.mp hf₂).2, hEq]

/-- Coercion `Subtype.val : ↥U → V` is an induced embedding of `restrictToFinset H U` into `H`. -/
theorem isInducedEmbed_restrictToFinset_val {H : UniformHypergraph k V} {U : Finset V} :
    (restrictToFinset H U).IsInducedEmbed H Subtype.val :=
  isInducedEmbed_iff.mpr ⟨Subtype.val_injective, fun _ _ ↦ mem_edges_restrictToFinset_iff⟩

/-- The induced restriction `restrictToFinset H U` embeds into `H`. -/
theorem restrictToFinset_embeds {H : UniformHypergraph k V} {U : Finset V} :
    (restrictToFinset H U).Embeds H :=
  isInducedEmbed_restrictToFinset_val.isEmbed.embeds

/-- The codegree of `S : Finset ↥U` in `restrictToFinset H U` equals the codegree of
`S.image Subtype.val` in `H.induce U`. -/
theorem codegree_restrictToFinset_eq {H : UniformHypergraph k V} {U : Finset V}
    (S : Finset ↥U) :
    (restrictToFinset H U).codegree S = (H.induce U).codegree (S.image Subtype.val) := by
  rw [codegree_def, codegree_def]
  refine card_bij (fun e _ ↦ e.image Subtype.val)
    (fun e he ↦ ?_)
    (fun _ _ _ _ hEq ↦ Finset.image_injective Subtype.val_injective hEq)
    (fun f hf ↦ ?_)
  · rcases mem_filter.mp he with ⟨heR, hSe⟩
    exact mem_filter.mpr
      ⟨mem_induce_edges_iff.mpr ⟨mem_edges_restrictToFinset_iff.mp heR, image_val_subset e⟩,
        image_subset_image hSe⟩
  · rcases mem_filter.mp hf with ⟨hfI, hSf⟩
    rcases mem_induce_edges_iff.mp hfI with ⟨hfH, hfU⟩
    refine ⟨f.subtype (· ∈ U), mem_filter.mpr
      ⟨mem_edges_restrictToFinset_iff.mpr (by rwa [subtype_image_val_eq hfU]), ?_⟩,
      subtype_image_val_eq hfU⟩
    intro x hx
    exact mem_subtype.mpr (hSf (mem_image_of_mem Subtype.val hx))

/-- For `1 ≤ k` and `#S = k - 1`, the codegree of `S : Finset ↥U` in `restrictToFinset H U` equals
`#(coneighborhood H (S.image Subtype.val) ∩ U)`. -/
theorem coneighborhood_restrictToFinset_card [Fintype V] {H : UniformHypergraph k V}
    {U : Finset V} (hk : 1 ≤ k) {S : Finset ↥U} (hS : #S = k - 1) :
    (restrictToFinset H U).codegree S = #(coneighborhood H (S.image Subtype.val) ∩ U) := by
  have hScard : #(S.image Subtype.val) = k - 1 := by
    rwa [card_image_of_injective S Subtype.val_injective]
  rw [codegree_restrictToFinset_eq S, ← card_coneighborhood_eq_codegree (H := H.induce U) hk hScard]
  congr 1
  ext v
  simp only [mem_coneighborhood_iff, mem_induce_edges_iff, mem_inter, insert_subset_iff]
  exact ⟨fun ⟨he, hvU, _⟩ ↦ ⟨he, hvU⟩, fun ⟨he, hvU⟩ ↦ ⟨he, hvU, image_val_subset S⟩⟩

end RestrictToFinset

/-! ### Hypergraph `t`-blow-ups -/

section Blowup

variable {k : ℕ}

/-- The **`t`-blow-up** `F(t)` of a `k`-uniform hypergraph `F` on `V`, with vertex type `V × Fin t`
and hyperedges consisting of all `k`-element subsets whose first-coordinate projection has size `k`
and lies in `F.edges`. -/
def blowup {V : Type*} [Fintype V] [DecidableEq V] (F : UniformHypergraph k V) (t : ℕ) :
    UniformHypergraph k (V × Fin t) where
  edges := ((univ : Finset (V × Fin t)).powersetCard k).filter fun e ↦ e.image Prod.fst ∈ F.edges
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `blowup F t`. -/
lemma blowup_def {V : Type*} [Fintype V] [DecidableEq V] (F : UniformHypergraph k V) (t : ℕ) :
    blowup F t = ⟨((univ : Finset (V × Fin t)).powersetCard k).filter
      fun e ↦ e.image Prod.fst ∈ F.edges,
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- The hyperedge finset of `blowup F t`. -/
lemma edges_blowup {V : Type*} [Fintype V] [DecidableEq V] (F : UniformHypergraph k V) (t : ℕ) :
    (blowup F t).edges =
      ((univ : Finset (V × Fin t)).powersetCard k).filter fun e ↦ e.image Prod.fst ∈ F.edges := by
  rfl

/-- Membership characterization for edges of `blowup F t`. -/
@[simp, grind =] lemma mem_edges_blowup_iff {V : Type*} [Fintype V] [DecidableEq V]
    {F : UniformHypergraph k V} {t : ℕ} {e : Finset (V × Fin t)} :
    e ∈ (blowup F t).edges ↔ #e = k ∧ e.image Prod.fst ∈ F.edges := by
  rw [edges_blowup, mem_filter, mem_powersetCard]
  simp

/-- First-coordinate projection `Prod.fst : V × Fin t → V` is a homomorphism from `blowup F t` to
`F`. -/
theorem isHom_blowup_fst {V : Type*} [Fintype V] [DecidableEq V] {F : UniformHypergraph k V}
    {t : ℕ} : (blowup F t).IsHom F Prod.fst :=
  isHom_iff.mpr fun _ he ↦ (mem_edges_blowup_iff.mp he).2

/-- When `1 ≤ t`, `F` embeds into its `t`-blow-up `blowup F t`. -/
theorem embeds_blowup_self {V : Type*} [Fintype V] [DecidableEq V] {F : UniformHypergraph k V}
    {t : ℕ} (ht : 1 ≤ t) : F.Embeds (blowup F t) := by
  let f : V → V × Fin t := fun v ↦ (v, ⟨0, ht⟩)
  have hfinj : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj h).1
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  refine mem_edges_blowup_iff.mpr ⟨by rw [card_image_of_injective e hfinj, F.edge_card e he], ?_⟩
  have himg : (e.image f).image Prod.fst = e := by
    rw [image_image]
    exact image_id
  rwa [himg]

/-- Blow-up monotonicity: if `t₁ ≤ t₂`, then `blowup F t₁` embeds into `blowup F t₂`. -/
theorem blowup_embeds_mono {V : Type*} [Fintype V] [DecidableEq V] {F : UniformHypergraph k V}
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) : (blowup F t₁).Embeds (blowup F t₂) := by
  let f : V × Fin t₁ → V × Fin t₂ := fun p ↦ (p.1, Fin.castLE ht p.2)
  have hfinj : Function.Injective f := fun p q h ↦
    Prod.ext (Prod.mk.inj h).1 (Fin.castLE_injective ht (Prod.mk.inj h).2)
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rcases mem_edges_blowup_iff.mp he with ⟨hecard, heF⟩
  refine mem_edges_blowup_iff.mpr ⟨by rw [card_image_of_injective e hfinj, hecard], ?_⟩
  rwa [image_image]

/-- Any homomorphism `φ : U → V` from `F` to `G` lifts to an injective embedding of `F` into the
`|U|`-blow-up `blowup G (Fintype.card U)`. -/
theorem embeds_blowup_of_isHom {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph k U} {G : UniformHypergraph k V} {φ : U → V} (hφ : F.IsHom G φ) :
    F.Embeds (blowup G (Fintype.card U)) := by
  let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let ψ : U → V × Fin (Fintype.card U) := fun u ↦ (φ u, eU u)
  have hψinj : Function.Injective ψ := fun _ _ h ↦ eU.injective (Prod.mk.inj h).2
  refine embeds_iff.mpr ⟨ψ, isEmbed_iff.mpr ⟨hψinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  refine mem_edges_blowup_iff.mpr ⟨by rw [card_image_of_injective e hψinj, F.edge_card e he], ?_⟩
  rw [image_image]
  exact (isHom_iff.mp hφ) e he

end Blowup

/-! ### `k`-uniform zycles `zycle k l` -/

section Zycle

/-- Cyclic successor `i ↦ (i + 1) mod l` on `Fin l`. -/
def zycleSucc {l : ℕ} (i : Fin l) : Fin l :=
  ⟨(i.val + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Definitional unfolding of `zycleSucc i`. -/
lemma zycleSucc_def {l : ℕ} (i : Fin l) :
    zycleSucc i = ⟨(i.val + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by rfl

/-- Value of `zycleSucc i` in `ℕ`. -/
@[simp, grind =] lemma val_zycleSucc {l : ℕ} (i : Fin l) :
    (zycleSucc i).val = (i.val + 1) % l := by rfl

/-- When `2 ≤ l`, the cyclic successor `zycleSucc i` has no fixed points. -/
theorem zycleSucc_ne_self {l : ℕ} (hl : 2 ≤ l) (i : Fin l) : zycleSucc i ≠ i := by
  intro h
  have hval : (i.val + 1) % l = i.val := congrArg Fin.val h
  by_cases hlt : i.val + 1 < l
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have hEq : i.val + 1 = l := by have := i.isLt; omega
    rw [hEq, Nat.mod_self] at hval
    omega

/-- The hyperedge `{(i, 0), …, (i, k - 2), (zycleSucc i, j₀)}` of the `k`-uniform zycle of length
`l`. -/
def zycleEdge (k l : ℕ) (i : Fin l) (j₀ : Fin (k - 1)) : Finset (Fin l × Fin (k - 1)) :=
  insert (zycleSucc i, j₀) ((univ : Finset (Fin (k - 1))).image fun j ↦ (i, j))

/-- Definitional unfolding of `zycleEdge k l i j₀`. -/
lemma zycleEdge_def (k l : ℕ) (i : Fin l) (j₀ : Fin (k - 1)) :
    zycleEdge k l i j₀ =
      insert (zycleSucc i, j₀) ((univ : Finset (Fin (k - 1))).image fun j ↦ (i, j)) := by rfl

/-- Membership characterization for `zycleEdge k l i j₀`. -/
@[simp, grind =] lemma mem_zycleEdge_iff {k l : ℕ} {i : Fin l} {j₀ : Fin (k - 1)}
    {p : Fin l × Fin (k - 1)} :
    p ∈ zycleEdge k l i j₀ ↔ p = (zycleSucc i, j₀) ∨ p.1 = i := by
  rw [zycleEdge_def, mem_insert, mem_image]
  refine or_congr_right ⟨?_, fun hp ↦ ⟨p.2, mem_univ _, Prod.ext hp.symm rfl⟩⟩
  rintro ⟨_, _, rfl⟩
  rfl

/-- For `2 ≤ k` and `2 ≤ l`, every `zycleEdge k l i j₀` has cardinality `k`. -/
theorem card_zycleEdge {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (i : Fin l) (j₀ : Fin (k - 1)) :
    #(zycleEdge k l i j₀) = k := by
  rw [zycleEdge_def]
  have hnotMem : (zycleSucc i, j₀) ∉ (univ : Finset (Fin (k - 1))).image fun j ↦ (i, j) := by
    intro hmem
    rcases mem_image.mp hmem with ⟨_, _, hEq⟩
    exact zycleSucc_ne_self hl i (Prod.mk.inj hEq).1.symm
  have hinj : Function.Injective (fun j : Fin (k - 1) ↦ (i, j)) :=
    fun _ _ h ↦ (Prod.mk.inj h).2
  rw [card_insert_of_notMem hnotMem, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  omega

/-- The **`k`-uniform zycle of length `l`** (`Z_l^{(k)}`) on vertex type `Fin l × Fin (k - 1)`,
with empty edge set in the degenerate regimes `k < 2` or `l < 2`. -/
def zycle (k l : ℕ) : UniformHypergraph k (Fin l × Fin (k - 1)) where
  edges :=
    if 2 ≤ k then
      if 2 ≤ l then
        (univ : Finset (Fin l × Fin (k - 1))).image fun p ↦ zycleEdge k l p.1 p.2
      else ∅
    else ∅
  edge_card e he := by
    split_ifs at he with hk hl
    · rcases mem_image.mp he with ⟨p, _, rfl⟩
      exact card_zycleEdge hk hl p.1 p.2
    · exact absurd he (notMem_empty e)
    · exact absurd he (notMem_empty e)

/-- Definitional unfolding of `zycle k l`. -/
lemma zycle_def (k l : ℕ) :
    zycle k l = ⟨if 2 ≤ k then
        if 2 ≤ l then
          (univ : Finset (Fin l × Fin (k - 1))).image fun p ↦ zycleEdge k l p.1 p.2
        else ∅
      else ∅, fun e he ↦ by
        split_ifs at he with hk hl
        · rcases mem_image.mp he with ⟨p, _, rfl⟩
          exact card_zycleEdge hk hl p.1 p.2
        · exact absurd he (notMem_empty e)
        · exact absurd he (notMem_empty e)⟩ := by rfl

/-- For `2 ≤ k` and `2 ≤ l`, the edge set of `zycle k l` is the image of `(i, j₀) ↦ zycleEdge`. -/
lemma edges_zycle_of_ge {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    (zycle k l).edges =
      (univ : Finset (Fin l × Fin (k - 1))).image fun p ↦ zycleEdge k l p.1 p.2 := by
  rw [zycle_def]
  simp [hk, hl]

/-- Membership characterization for edges of `zycle k l` when `2 ≤ k` and `2 ≤ l`. -/
@[simp, grind =] lemma mem_edges_zycle_iff {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {e : Finset (Fin l × Fin (k - 1))} :
    e ∈ (zycle k l).edges ↔ ∃ (i : Fin l) (j₀ : Fin (k - 1)), zycleEdge k l i j₀ = e := by
  rw [edges_zycle_of_ge hk hl, mem_image]
  simp [Prod.exists]

/-- Every `zycleEdge k l i j₀` is an edge of `zycle k l` when `2 ≤ k` and `2 ≤ l`. -/
theorem zycleEdge_mem_edges {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (i : Fin l)
    (j₀ : Fin (k - 1)) : zycleEdge k l i j₀ ∈ (zycle k l).edges :=
  (mem_edges_zycle_iff hk hl).mpr ⟨i, j₀, rfl⟩

/-- For `2 ≤ k`, `2 ≤ l`, and `1 ≤ m`, the `k`-uniform zycle `zycle k (m * l)` embeds into the
`m`-blow-up `blowup (zycle k l) m`. -/
theorem zycle_embeds_blowup_mul {k l m : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) :
    (zycle k (m * l)).Embeds (blowup (zycle k l) m) := by
  have hml : 2 ≤ m * l := le_trans hl (Nat.le_mul_of_pos_left l hm)
  let modFin : Fin (m * l) → Fin l := fun i ↦ ⟨i.val % l, Nat.mod_lt _ (by omega)⟩
  let divFin : Fin (m * l) → Fin m := fun i ↦
    ⟨i.val / l, Nat.div_lt_of_lt_mul (mul_comm m l ▸ i.isLt)⟩
  let f : Fin (m * l) × Fin (k - 1) → (Fin l × Fin (k - 1)) × Fin m :=
    fun p ↦ ((modFin p.1, p.2), divFin p.1)
  have hfinj : Function.Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    have hfst := (Prod.mk.inj hEq).1
    have hsnd := (Prod.mk.inj hEq).2
    have hmod : i₁.val % l = i₂.val % l := congrArg Fin.val (Prod.mk.inj hfst).1
    have hj : j₁ = j₂ := (Prod.mk.inj hfst).2
    have hdiv : i₁.val / l = i₂.val / l := congrArg Fin.val hsnd
    refine Prod.ext (Fin.ext ?_) hj
    rw [← Nat.div_add_mod i₁.val l, ← Nat.div_add_mod i₂.val l, hdiv, hmod]
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  refine mem_edges_blowup_iff.mpr
    ⟨by rw [card_image_of_injective e hfinj, (zycle k (m * l)).edge_card e he], ?_⟩
  rcases (mem_edges_zycle_iff hk hml).mp he with ⟨i, j₀, rfl⟩
  have hsucc : modFin (zycleSucc i) = zycleSucc (modFin i) := by
    ext
    dsimp only [modFin]
    rw [val_zycleSucc, val_zycleSucc, Nat.mod_mod_of_dvd _ (dvd_mul_left l m), Nat.mod_add_mod]
  have himg : ((zycleEdge k (m * l) i j₀).image f).image Prod.fst =
      zycleEdge k l (modFin i) j₀ := by
    rw [image_image, zycleEdge_def, zycleEdge_def, image_insert, image_image]
    dsimp only [Function.comp_def, f]
    rw [hsucc]
  rw [himg]
  exact zycleEdge_mem_edges hk hl (modFin i) j₀

end Zycle

/-! ### Algebraic hypergraph `fpHypergraph k p n` over `ZMod p` -/

section FpHypergraph

/-- Residue-class vertex labeling `v ↦ (v.val : ZMod p)` on `Fin n`. -/
def fpLabel (p : ℕ) {n : ℕ} (v : Fin n) : ZMod p := (v.val : ZMod p)

/-- Definitional unfolding of `fpLabel p v`. -/
lemma fpLabel_def (p : ℕ) {n : ℕ} (v : Fin n) : fpLabel p v = (v.val : ZMod p) := by rfl

/-- Evaluation of `fpLabel p v` as `(v.val : ZMod p)`. -/
@[simp, grind =] lemma fpLabel_apply (p : ℕ) {n : ℕ} (v : Fin n) :
    fpLabel p v = (v.val : ZMod p) := by rfl

/-- The `a`-th residue part `V_a = {v ∈ Fin n | fpLabel p v = a}` for `a : ZMod p`. -/
def fpPart (p n : ℕ) (a : ZMod p) : Finset (Fin n) :=
  univ.filter fun v ↦ fpLabel p v = a

/-- Definitional unfolding of `fpPart p n a`. -/
lemma fpPart_def (p n : ℕ) (a : ZMod p) :
    fpPart p n a = univ.filter fun v ↦ fpLabel p v = a := by rfl

/-- Membership characterization for `fpPart p n a`. -/
@[simp, grind =] lemma mem_fpPart_iff {p n : ℕ} {a : ZMod p} {v : Fin n} :
    v ∈ fpPart p n a ↔ fpLabel p v = a := by
  rw [fpPart_def, mem_filter]
  simp

/-- When `1 ≤ p` and `p ∣ n`, each residue part `fpPart p n a` has cardinality `n / p`. -/
theorem card_fpPart {p n : ℕ} (hp : 1 ≤ p) (hdvd : p ∣ n) (a : ZMod p) :
    #(fpPart p n a) = n / p := by
  have : NeZero p := ⟨by omega⟩
  rcases hdvd with ⟨t, rfl⟩
  rw [Nat.mul_div_cancel_left t (by omega)]
  have hal : a.val < p := ZMod.val_lt a
  have hmod : ∀ v : Fin (p * t), v ∈ fpPart p (p * t) a ↔ v.val % p = a.val := by
    intro v
    rw [mem_fpPart_iff, fpLabel_apply, ← (ZMod.val_injective p).eq_iff, ZMod.val_natCast]
  simpa using card_bij (s := fpPart p (p * t) a) (t := (univ : Finset (Fin t)))
    (fun v _ ↦ ⟨v.val / p, Nat.div_lt_of_lt_mul v.isLt⟩)
    (fun _ _ ↦ mem_univ _)
    (fun v₁ hv₁ v₂ hv₂ hEq ↦ by
      have hq : v₁.val / p = v₂.val / p := congrArg Fin.val hEq
      exact Fin.ext (by
        rw [← Nat.div_add_mod v₁.val p, ← Nat.div_add_mod v₂.val p, hq, (hmod v₁).mp hv₁,
          (hmod v₂).mp hv₂]))
    (fun q _ ↦ by
      have hlt : q.val * p + a.val < p * t :=
        lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hal _)
          ((Nat.mul_le_mul_right p q.isLt).trans_eq (mul_comm t p))
      refine ⟨⟨q.val * p + a.val, hlt⟩, (hmod _).mpr ?_, Fin.ext ?_⟩
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hal]
      · change (q.val * p + a.val) / p = q.val
        rw [mul_comm q.val p, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hal, add_zero])

/-- The algebraic `k`-uniform hypergraph `𝔽_p^{(k)}(n)` on `Fin n` whose edges `e` (`#e = k`)
either have zero `ZMod p`-sum with at least one nonzero vertex label, or consist of `k - 1`
vertices of label `0` and `1` vertex of label `1`. -/
def fpHypergraph (k p n : ℕ) : UniformHypergraph k (Fin n) where
  edges := ((univ : Finset (Fin n)).powersetCard k).filter fun e ↦
    ((∑ v ∈ e, fpLabel p v = 0) ∧ ∃ v ∈ e, fpLabel p v ≠ 0) ∨
      (#(e.filter fun v ↦ fpLabel p v = 0) = k - 1 ∧
        #(e.filter fun v ↦ fpLabel p v = 1) = 1)
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `fpHypergraph k p n`. -/
lemma fpHypergraph_def (k p n : ℕ) :
    fpHypergraph k p n = ⟨((univ : Finset (Fin n)).powersetCard k).filter fun e ↦
      ((∑ v ∈ e, fpLabel p v = 0) ∧ ∃ v ∈ e, fpLabel p v ≠ 0) ∨
        (#(e.filter fun v ↦ fpLabel p v = 0) = k - 1 ∧
          #(e.filter fun v ↦ fpLabel p v = 1) = 1),
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- The hyperedge finset of `fpHypergraph k p n`. -/
lemma edges_fpHypergraph (k p n : ℕ) :
    (fpHypergraph k p n).edges = ((univ : Finset (Fin n)).powersetCard k).filter fun e ↦
      ((∑ v ∈ e, fpLabel p v = 0) ∧ ∃ v ∈ e, fpLabel p v ≠ 0) ∨
        (#(e.filter fun v ↦ fpLabel p v = 0) = k - 1 ∧
          #(e.filter fun v ↦ fpLabel p v = 1) = 1) := by rfl

/-- Membership characterization for edges of `fpHypergraph k p n`. -/
@[simp, grind =] lemma mem_edges_fpHypergraph_iff {k p n : ℕ} {e : Finset (Fin n)} :
    e ∈ (fpHypergraph k p n).edges ↔
      #e = k ∧ (((∑ v ∈ e, fpLabel p v = 0) ∧ ∃ v ∈ e, fpLabel p v ≠ 0) ∨
        (#(e.filter fun v ↦ fpLabel p v = 0) = k - 1 ∧
          #(e.filter fun v ↦ fpLabel p v = 1) = 1)) := by
  rw [edges_fpHypergraph, mem_filter, mem_powersetCard]
  simp

/-- For `1 ≤ k`, `2 ≤ p`, and `#e = k`, `e` has `k - 1` vertices of `fpLabel = 0` and `1` vertex
of `fpLabel = 1` if and only if some `u ∈ e` has `fpLabel p u = 1` and all other vertices of `e`
have `fpLabel = 0`. -/
theorem fpHypergraph_type_two_iff {k p n : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) {e : Finset (Fin n)}
    (he : #e = k) :
    (#(e.filter fun v ↦ fpLabel p v = 0) = k - 1 ∧
      #(e.filter fun v ↦ fpLabel p v = 1) = 1) ↔
      ∃ u ∈ e, fpLabel p u = 1 ∧ ∀ v ∈ e, v ≠ u → fpLabel p v = 0 := by
  have : Fact (1 < p) := ⟨hp⟩
  have hdisj : Disjoint (e.filter fun v ↦ fpLabel p v = 0) (e.filter fun v ↦ fpLabel p v = 1) :=
    disjoint_filter.mpr fun _ _ h0 h1 ↦ one_ne_zero (h1.symm.trans h0)
  refine ⟨fun ⟨hc0, hc1⟩ ↦ ?_, fun ⟨u, hu, hu1, hrest⟩ ↦ ?_⟩
  · rcases card_eq_one.mp hc1 with ⟨u, hu_eq⟩
    have hu_mem : u ∈ e.filter fun v ↦ fpLabel p v = 1 := by
      rw [hu_eq]
      exact mem_singleton_self u
    rcases mem_filter.mp hu_mem with ⟨hu, hu1⟩
    have hunion :
        (e.filter fun v ↦ fpLabel p v = 0) ∪ (e.filter fun v ↦ fpLabel p v = 1) = e :=
      eq_of_subset_of_card_le
        (union_subset (filter_subset _ _) (filter_subset _ _))
        (by rw [card_union_of_disjoint hdisj, hc0, hc1, he]; omega)
    refine ⟨u, hu, hu1, fun v hv hvu ↦ ?_⟩
    have hv_union : v ∈ (e.filter fun w ↦ fpLabel p w = 0) ∪ {u} := by
      rwa [← hu_eq, hunion]
    rcases mem_union.mp hv_union with hv0 | hvu'
    · exact (mem_filter.mp hv0).2
    · exact absurd (mem_singleton.mp hvu') hvu
  · have he₁ : (e.filter fun v ↦ fpLabel p v = 1) = {u} := by
      ext v
      simp only [mem_filter, mem_singleton]
      refine ⟨fun ⟨hv, hv1⟩ ↦ ?_, fun hvu ↦ hvu ▸ ⟨hu, hu1⟩⟩
      by_contra hvu
      exact one_ne_zero (hv1.symm.trans (hrest v hv hvu))
    have he₀ : (e.filter fun v ↦ fpLabel p v = 0) = e.erase u := by
      ext v
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hv, hv0⟩ ↦ ⟨fun hvu ↦ one_ne_zero (hu1.symm.trans (hvu ▸ hv0)), hv⟩,
        fun ⟨hvu, hv⟩ ↦ ⟨hv, hrest v hv hvu⟩⟩
    exact ⟨by rw [he₀, card_erase_of_mem hu, he], by rw [he₁, card_singleton]⟩

end FpHypergraph

end Papers.arxiv_2502_13485
