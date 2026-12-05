module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasia Halfpap, "A note on the rainbow
   Turán number of brooms with length 2 handles", arXiv:2512.15978,
   https://arxiv.org/abs/2512.15978. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2512_15978.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card

/-!
# Structural Component Dichotomy, General Upper Bound, and Odd-$k$ Extremal Theory

This module proves the degenerate $B_{2,2}$ case, the connected-component star versus
order-$(k + 1)$ dichotomy for rainbow-$B_{k,2}$-free graphs ($k \ge 3$), the general upper bound
$\mathrm{ex}^*(n, B_{k,2}) \le \lfloor kn / 2 \rfloor$, and the tight odd-$k$ lower bound and
unique extremal characterization (disjoint copies of $K_{k+1}$ when $(k + 1) \mid n$) from
`arXiv:2512.15978`. All proofs use standard Lean axioms.

## Main declarations

- `hasRainbowFreeProperColoring_broomGraph_two_two_iff_maxDegree_le_one`,
  `extremalNumber_broomGraph_two_two`, `rainbowExtremalNumber_broomGraph_two_two`: exact
  characterization and Turán / rainbow Turán values $\lfloor n / 2 \rfloor$ for $B_{2,2}$.
- `no_adj_neighbor_nonneighbor_of_degree_ge`, `isStar_of_connected_of_degree_gt`,
  `card_le_add_one_of_connected_of_degree_eq`,
  `two_mul_card_edgeFinset_le_mul_card_of_connected`: connected-component dichotomy and edge bound
  for $k \ge 3$.
- `two_mul_card_edgeFinset_le_of_hasRainbowFreeProperColoring`,
  `rainbowExtremalNumber_broomGraph_two_le_mul_div_two`: general upper bound
  $2\,\mathrm{ex}^*(n, B_{k,2}) \le kn$ for $k \ge 3$.
- `hasRainbowFreeProperColoring_top_of_odd`,
  `div_mul_card_edgeFinset_top_le_rainbowExtremalNumber_of_odd`,
  `rainbowExtremalNumber_broomGraph_two_of_odd_of_dvd`,
  `two_mul_card_edgeFinset_eq_mul_iff_components_iso_top`,
  `isExtremal_odd_broomGraph_two_iff_components_iso_top`: odd-$k$ tightness and unique extremal
  characterization when $(k + 1) \mid n$.

## Source correspondence

- `main.tex`, lines 236–240, 328–331, and 369–370.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_15978

open Finset SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Degenerate case $B_{2,2}$ -/

section BroomTwoTwo

variable {V : Type*}

/-- Every proper edge-coloring of a copy of `broomGraph 2 2` is rainbow, so a finite graph
admits a rainbow-`B_{2,2}`-free proper edge-coloring if and only if every vertex has degree at
most `1`. -/
theorem hasRainbowFreeProperColoring_broomGraph_two_two_iff_maxDegree_le_one
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasRainbowFreeProperColoring (broomGraph 2 2) G ↔ ∀ v : V, G.degree v ≤ 1 := by
  classical
  constructor
  · rintro ⟨c, hprop, hrf⟩ v
    by_contra hgt
    have hge : 2 ≤ #(G.neighborFinset v) := by
      rw [card_neighborFinset_eq_degree]
      omega
    obtain ⟨w, hw, z, hz, hwz⟩ := Finset.one_lt_card.1 (Nat.lt_of_succ_le hge)
    rw [mem_neighborFinset] at hw hz
    obtain ⟨f, hf⟩ := exists_rainbowCopy_broomGraph_two_of_handle_bristles hprop le_rfl hwz
      hw.symm hz (∅ : Finset V) (by simp) (by simp) (by simp) (by simp) (by simp)
    exact hrf f hf
  · intro hdeg
    refine hasRainbowFreeProperColoring_of_free ?_
    rintro ⟨f⟩
    let i0 : Fin 3 := ⟨0, by decide⟩
    let i1 : Fin 3 := ⟨1, by decide⟩
    let i2 : Fin 3 := ⟨2, by decide⟩
    have h01 : (broomGraph 2 2).Adj i0 i1 := by
      rw [broomGraph_adj]; exact Or.inl ⟨rfl, by decide⟩
    have h12 : (broomGraph 2 2).Adj i1 i2 := by
      rw [broomGraph_adj]; exact Or.inl ⟨rfl, by decide⟩
    have h0_mem : f i0 ∈ G.neighborFinset (f i1) :=
      (G.mem_neighborFinset _ _).2 (f.toHom.map_rel h01).symm
    have h2_mem : f i2 ∈ G.neighborFinset (f i1) :=
      (G.mem_neighborFinset _ _).2 (f.toHom.map_rel h12)
    have hne : f i0 ≠ f i2 := f.injective.ne (by decide)
    have hlt : 1 < #(G.neighborFinset (f i1)) :=
      Finset.one_lt_card.2 ⟨f i0, h0_mem, f i2, h2_mem, hne⟩
    rw [card_neighborFinset_eq_degree] at hlt
    exact absurd (hdeg (f i1)) (not_le_of_gt hlt)

/-- Disjoint-edge matching graph on `Fin n` with edges `s(2i, 2i + 1)` for `2i + 1 < n`. -/
private def matchingGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := (a.val % 2 = 0 ∧ b.val = a.val + 1) ∨ (b.val % 2 = 0 ∧ a.val = b.val + 1)
  symm := ⟨fun {_ _} h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩

private lemma matchingGraph_degree_le_one (n : ℕ) [DecidableRel (matchingGraph n).Adj]
    (v : Fin n) : (matchingGraph n).degree v ≤ 1 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
  intro a ha b hb
  rw [mem_neighborFinset] at ha hb
  dsimp [matchingGraph] at ha hb
  exact Fin.ext (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)

private lemma card_edgeFinset_matchingGraph (n : ℕ) [DecidableRel (matchingGraph n).Adj] :
    n / 2 ≤ #(matchingGraph n).edgeFinset := by
  let emb : Fin (n / 2) → Sym2 (Fin n) := fun i ↦
    s(⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩)
  have hmaps : Set.MapsTo emb (Finset.univ : Finset (Fin (n / 2)))
      ((matchingGraph n).edgeFinset : Set (Sym2 (Fin n))) := by
    intro i _
    rw [Finset.mem_coe, mem_edgeFinset]
    exact Or.inl ⟨by simp, rfl⟩
  have hinj : Set.InjOn emb (Finset.univ : Finset (Fin (n / 2))) := by
    intro i _ j _ h
    dsimp [emb] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hv := congrArg Fin.val h1; dsimp at hv; exact Fin.ext (by omega)
    · have hv := congrArg Fin.val h1; dsimp at hv; omega
  have hle := Finset.card_le_card_of_injOn emb hmaps hinj
  simpa using hle

/-- The Turán number of $B_{2,2}$ is $\lfloor n / 2 \rfloor$. -/
theorem extremalNumber_broomGraph_two_two (n : ℕ) :
    extremalNumber n (broomGraph 2 2) = n / 2 := by
  classical
  apply le_antisymm
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hfree
    have hdeg : ∀ v : Fin n, G.degree v ≤ 1 :=
      (hasRainbowFreeProperColoring_broomGraph_two_two_iff_maxDegree_le_one G).1
        (hasRainbowFreeProperColoring_of_free hfree)
    have hsum : 2 * #G.edgeFinset ≤ n := by
      rw [← sum_degrees_eq_twice_card_edges]
      calc
        ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, 1 := Finset.sum_le_sum fun v _ ↦ hdeg v
        _ = n := by simp
    rw [Fintype.card_fin]
    omega
  · have hfree : (broomGraph 2 2).Free (matchingGraph n) := by
      rintro ⟨f⟩
      let i0 : Fin 3 := ⟨0, by decide⟩
      let i1 : Fin 3 := ⟨1, by decide⟩
      let i2 : Fin 3 := ⟨2, by decide⟩
      have h01 : (broomGraph 2 2).Adj i0 i1 := by
        rw [broomGraph_adj]; exact Or.inl ⟨rfl, by decide⟩
      have h12 : (broomGraph 2 2).Adj i1 i2 := by
        rw [broomGraph_adj]; exact Or.inl ⟨rfl, by decide⟩
      have hlt : 1 < #((matchingGraph n).neighborFinset (f i1)) :=
        Finset.one_lt_card.2 ⟨f i0, ((matchingGraph n).mem_neighborFinset _ _).2
          (f.toHom.map_rel h01).symm, f i2,
          ((matchingGraph n).mem_neighborFinset _ _).2 (f.toHom.map_rel h12),
          f.injective.ne (by decide)⟩
      rw [card_neighborFinset_eq_degree] at hlt
      exact absurd (matchingGraph_degree_le_one n (f i1)) (not_le_of_gt hlt)
    have hle := card_edgeFinset_le_extremalNumber hfree
    rw [Fintype.card_fin] at hle
    exact le_trans (card_edgeFinset_matchingGraph n) hle

/-- The rainbow Turán number of $B_{2,2}$ equals $\mathrm{ex}(n, B_{2,2}) = \lfloor n / 2
\rfloor$. -/
theorem rainbowExtremalNumber_broomGraph_two_two (n : ℕ) :
    rainbowExtremalNumber n (broomGraph 2 2) = n / 2 := by
  classical
  apply le_antisymm
  · rw [← Fintype.card_fin n, rainbowExtremalNumber_le_iff]
    intro G _ hG
    have hdeg := (hasRainbowFreeProperColoring_broomGraph_two_two_iff_maxDegree_le_one G).1 hG
    have hsum : 2 * #G.edgeFinset ≤ n := by
      rw [← sum_degrees_eq_twice_card_edges]
      calc
        ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, 1 := Finset.sum_le_sum fun v _ ↦ hdeg v
        _ = n := by simp
    rw [Fintype.card_fin]
    omega
  · rw [← extremalNumber_broomGraph_two_two n]
    exact extremalNumber_le_rainbowExtremalNumber n (broomGraph 2 2)

end BroomTwoTwo

/-! ### 2. Connected-component dichotomy for $k \ge 3$ -/

section ComponentDichotomy

variable {U : Type*}

/-- Helper: given a set `T` of at least `k - 1` neighbors of `v` not containing `w` or `u`,
under a proper edge-coloring `c` there is a `(k - 2)`-subset `S ⊆ T` none of whose edges to `v`
has color `col`. -/
private lemma exists_bristles_avoiding_color {H : SimpleGraph U} {α : Type*}
    {c : H.EdgeLabeling α} (hprop : H.IsProperEdgeColoring c) {k : ℕ}
    {v : U} (T : Finset U) (hT_card : k - 1 ≤ #T) (col : α) :
    ∃ S : Finset U, S ⊆ T ∧ #S = k - 2 ∧
      ∀ z ∈ S, (hz : H.Adj v z) → c.get v z hz ≠ col := by
  classical
  let bad := T.filter fun z ↦ ∃ hz : H.Adj v z, c.get v z hz = col
  have hbad_le : #bad ≤ 1 := by
    rw [Finset.card_le_one]
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨_, h₁, hc₁⟩ := Finset.mem_filter.1 hz₁
    obtain ⟨_, h₂, hc₂⟩ := Finset.mem_filter.1 hz₂
    exact (isProperEdgeColoring_iff_forall_adj.1 hprop) v z₁ z₂ h₁ h₂ (hc₁.trans hc₂.symm)
  have hgood_ge : k - 2 ≤ #(T \ bad) := by
    have hsub : bad ⊆ T := Finset.filter_subset _ _
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hgood_ge
  refine ⟨S, hS_sub.trans Finset.sdiff_subset, hS_card, fun z hzS hz hceq ↦ ?_⟩
  have hmem := Finset.mem_sdiff.1 (hS_sub hzS)
  exact hmem.2 (Finset.mem_filter.2 ⟨hmem.1, hz, hceq⟩)

/-- In a rainbow-$B_{k,2}$-free graph ($k \ge 3$), no neighbor of a vertex $v$ of degree at least
$k$ can be adjacent to a non-neighbor of $v$ distinct from $v$. -/
theorem no_adj_neighbor_nonneighbor_of_degree_ge [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hH : HasRainbowFreeProperColoring (broomGraph k 2) H)
    {v u w : U} (hdeg : k ≤ H.degree v)
    (hvu : H.Adj v u) (hnvw : ¬ H.Adj v w) (hwv : w ≠ v) :
    ¬ H.Adj u w := by
  classical
  intro huw
  obtain ⟨c, hprop, hrf⟩ := hH
  let T := (H.neighborFinset v).erase u
  have hu_mem : u ∈ H.neighborFinset v := (H.mem_neighborFinset v u).2 hvu
  have hT_card : k - 1 ≤ #T := by
    rw [Finset.card_erase_of_mem hu_mem, card_neighborFinset_eq_degree]
    omega
  have hT_adj : ∀ z ∈ T, H.Adj v z := fun z hz ↦
    (H.mem_neighborFinset v z).1 (Finset.mem_of_mem_erase hz)
  obtain ⟨S, hS_sub, hS_card, hS_col⟩ :=
    exists_bristles_avoiding_color hprop T hT_card (c.get w u huw.symm)
  have hw_not : w ∉ S := fun hwS ↦ hnvw (hT_adj w (hS_sub hwS))
  have hu_not : u ∉ S := fun huS ↦ (Finset.notMem_erase u _) (hS_sub huS)
  obtain ⟨f, hf⟩ := exists_rainbowCopy_broomGraph_two_of_handle_bristles hprop (by omega)
    hwv huw.symm hvu.symm S hS_card (fun z hz ↦ hT_adj z (hS_sub hz)) hw_not hu_not hS_col
  exact hrf f hf

/-- Helper: in a connected graph `H`, if a vertex `v` satisfies `no_adj_neighbor_nonneighbor`,
then every vertex distinct from `v` is adjacent to `v`. -/
private lemma adj_of_ne_of_no_adj_neighbor_nonneighbor {H : SimpleGraph U}
    (hconn : H.Connected) {v : U}
    (hno : ∀ u w : U, H.Adj v u → ¬ H.Adj v w → w ≠ v → ¬ H.Adj u w)
    {x : U} (hxv : x ≠ v) : H.Adj v x := by
  obtain ⟨p⟩ := hconn v x
  induction p with
  | nil => exact absurd rfl hxv
  | @cons a b d hab p' _ =>
    have hreach : ∀ {y z : U} (q : H.Walk y z), (y = a ∨ H.Adj a y) → z ≠ a → H.Adj a z := by
      intro y z q
      induction q with
      | nil =>
        intro hy hz
        rcases hy with rfl | hadj
        · exact absurd rfl hz
        · exact hadj
      | @cons y₁ y₂ y₃ hy₁₂ q' ihq =>
        intro hy₁ hz
        have hy₂ : y₂ = a ∨ H.Adj a y₂ := by
          rcases hy₁ with rfl | hadj
          · exact Or.inr hy₁₂
          · by_cases hy₂a : y₂ = a
            · exact Or.inl hy₂a
            · by_contra hnot
              push Not at hnot
              exact hno y₁ y₂ hadj hnot.2 hy₂a hy₁₂
        exact ihq hy₂ hz
    exact hreach p' (Or.inr hab) hxv

/-- If a connected rainbow-$B_{k,2}$-free graph ($k \ge 3$) contains a vertex $v$ of degree
strictly greater than $k$, then it is the star centered at $v$. -/
theorem isStar_of_connected_of_degree_gt [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hconn : H.Connected) (hH : HasRainbowFreeProperColoring (broomGraph k 2) H)
    {v : U} (hdeg : k < H.degree v) :
    H = starGraph v := by
  classical
  have hno : ∀ u w : U, H.Adj v u → ¬ H.Adj v w → w ≠ v → ¬ H.Adj u w :=
    fun _ _ hvu hnvw hwv ↦
      no_adj_neighbor_nonneighbor_of_degree_ge hk hH (le_of_lt hdeg) hvu hnvw hwv
  have hall : ∀ x : U, x ≠ v → H.Adj v x := fun x hx ↦
    adj_of_ne_of_no_adj_neighbor_nonneighbor hconn hno hx
  obtain ⟨c, hprop, hrf⟩ := hH
  ext x y
  rw [starGraph_adj]
  constructor
  · intro hxy
    refine ⟨hxy.ne, ?_⟩
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hxv, hyv⟩
    have hvx : H.Adj v x := hall x hxv
    have hvy : H.Adj v y := hall y hyv
    let T := ((H.neighborFinset v).erase x).erase y
    have hx_mem : x ∈ H.neighborFinset v := (H.mem_neighborFinset v x).2 hvx
    have hy_mem : y ∈ (H.neighborFinset v).erase x :=
      Finset.mem_erase.2 ⟨hxy.ne.symm, (H.mem_neighborFinset v y).2 hvy⟩
    have hT_card : k - 1 ≤ #T := by
      rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem hx_mem,
        card_neighborFinset_eq_degree]
      omega
    have hT_adj : ∀ z ∈ T, H.Adj v z := fun z hz ↦
      (H.mem_neighborFinset v z).1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
    obtain ⟨S, hS_sub, hS_card, hS_col⟩ :=
      exists_bristles_avoiding_color hprop T hT_card (c.get y x hxy.symm)
    have hy_not : y ∉ S := fun hyS ↦ (Finset.notMem_erase y _) (hS_sub hyS)
    have hx_not : x ∉ S := fun hxS ↦
      (Finset.notMem_erase x _) (Finset.mem_of_mem_erase (hS_sub hxS))
    obtain ⟨f, hf⟩ := exists_rainbowCopy_broomGraph_two_of_handle_bristles hprop (by omega)
      hyv hxy.symm hvx.symm S hS_card (fun z hz ↦ hT_adj z (hS_sub hz)) hy_not hx_not hS_col
    exact hrf f hf
  · rintro ⟨hne, rfl | rfl⟩
    · exact hall y hne.symm
    · exact (hall x hne).symm

/-- If a connected rainbow-$B_{k,2}$-free graph ($k \ge 3$) contains a vertex $v$ of degree $k$,
then its vertex set has cardinality at most $k + 1$ (in fact equal to $k + 1$). -/
theorem card_le_add_one_of_connected_of_degree_eq [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hconn : H.Connected) (hH : HasRainbowFreeProperColoring (broomGraph k 2) H)
    {v : U} (hdeg : H.degree v = k) :
    Fintype.card U ≤ k + 1 := by
  classical
  have hno : ∀ u w : U, H.Adj v u → ¬ H.Adj v w → w ≠ v → ¬ H.Adj u w :=
    fun _ _ hvu hnvw hwv ↦
      no_adj_neighbor_nonneighbor_of_degree_ge hk hH (le_of_eq hdeg.symm) hvu hnvw hwv
  have hall : ∀ x : U, x ≠ v → H.Adj v x := fun x hx ↦
    adj_of_ne_of_no_adj_neighbor_nonneighbor hconn hno hx
  have huniv : (Finset.univ : Finset U) ⊆ insert v (H.neighborFinset v) := by
    intro x _
    by_cases hxv : x = v
    · rw [hxv]; exact Finset.mem_insert_self v _
    · exact Finset.mem_insert_of_mem ((H.mem_neighborFinset v x).2 (hall x hxv))
  have hcard : Fintype.card U ≤ #(insert v (H.neighborFinset v)) := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card huniv
  have hnotmem : v ∉ H.neighborFinset v := by
    rw [mem_neighborFinset]
    exact H.loopless.irrefl v
  rw [Finset.card_insert_of_notMem hnotmem, card_neighborFinset_eq_degree, hdeg] at hcard
  omega

/-- Edge count of `starGraph v` on a finite vertex type `U`: `2 * #(starGraph v).edgeFinset =
2 * (Fintype.card U - 1)`. -/
private lemma card_edgeFinset_starGraph [Fintype U] (v : U)
    [DecidableRel (starGraph v).Adj] :
    #(starGraph v).edgeFinset = Fintype.card U - 1 := by
  classical
  have hsum := sum_degrees_eq_twice_card_edges (G := starGraph v)
  have hdeg_v : (starGraph v).degree v = Fintype.card U - 1 := by
    rw [← card_neighborFinset_eq_degree]
    have heq : (starGraph v).neighborFinset v = Finset.univ.erase v := by
      ext w
      rw [mem_neighborFinset, starGraph_adj_center_iff, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨h.symm, Finset.mem_univ w⟩, fun h ↦ h.1.symm⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hdeg_ne : ∀ w : U, w ≠ v → (starGraph v).degree w = 1 := by
    intro w hw
    rw [← card_neighborFinset_eq_degree]
    have heq : (starGraph v).neighborFinset w = {v} := by
      ext z
      rw [mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩
        · exact absurd rfl hw
        · rfl
      · rintro rfl
        exact ⟨hw, Or.inr rfl⟩
    rw [heq, Finset.card_singleton]
  have hsplit : ∑ w : U, (starGraph v).degree w =
      (starGraph v).degree v + ∑ w ∈ Finset.univ.erase v, (starGraph v).degree w := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have hsum_er : ∑ w ∈ Finset.univ.erase v, (starGraph v).degree w = Fintype.card U - 1 := by
    calc
      ∑ w ∈ Finset.univ.erase v, (starGraph v).degree w
          = ∑ _w ∈ Finset.univ.erase v, 1 :=
            Finset.sum_congr rfl fun w hw ↦ hdeg_ne w (Finset.ne_of_mem_erase hw)
      _ = #(Finset.univ.erase v) := by simp
      _ = Fintype.card U - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [hsplit, hdeg_v, hsum_er] at hsum
  omega

/-- Every connected rainbow-$B_{k,2}$-free graph ($k \ge 3$) satisfies
$2 |E(H)| \le k |V(H)|$. -/
theorem two_mul_card_edgeFinset_le_mul_card_of_connected [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hconn : H.Connected) (hH : HasRainbowFreeProperColoring (broomGraph k 2) H) :
    2 * #H.edgeFinset ≤ k * Fintype.card U := by
  classical
  by_cases hex : ∃ v : U, k < H.degree v
  · obtain ⟨v, hv⟩ := hex
    have hstar : H = starGraph v := isStar_of_connected_of_degree_gt hk hconn hH hv
    have hedge : #H.edgeFinset = Fintype.card U - 1 := by
      convert card_edgeFinset_starGraph v
    rw [hedge]
    have hpos : 1 ≤ Fintype.card U := Fintype.card_pos_iff.2 ⟨v⟩
    have hmul : 2 * Fintype.card U ≤ k * Fintype.card U :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · push Not at hex
    rw [← sum_degrees_eq_twice_card_edges]
    calc
      ∑ v : U, H.degree v ≤ ∑ _v : U, k := Finset.sum_le_sum fun v _ ↦ hex v
      _ = k * Fintype.card U := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

end ComponentDichotomy

/-! ### 3. General upper bound $\mathrm{ex}^*(n, B_{k,2}) \le \lfloor kn / 2 \rfloor$ -/

section GeneralUpperBound

variable {V : Type*}

/-- Sum of vertex cardinalities across connected components equals `Fintype.card V`. -/
private lemma sum_card_connectedComponents [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C] :
    ∑ C : G.ConnectedComponent, Fintype.card C = Fintype.card V := by
  classical
  have hbij : (Σ C : G.ConnectedComponent, C) ≃ V :=
    { toFun := fun p ↦ p.2.1
      invFun := fun v ↦ ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨C, ⟨v, hv⟩⟩ ↦ by
        subst hv
        rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr hbij

/-- Degree of a vertex in its connected component equals its degree in `G`. -/
private lemma degree_toSimpleGraph_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) [Fintype C] [DecidableRel C.toSimpleGraph.Adj] (u : C) :
    C.toSimpleGraph.degree u = G.degree u.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro w hw
    rw [mem_neighborFinset] at hw
    have hwC : w ∈ C := by
      have hmk := ConnectedComponent.connectedComponentMk_eq_of_adj hw
      exact hmk.symm.trans u.2
    exact ⟨⟨w, hwC⟩, (C.toSimpleGraph.mem_neighborFinset u ⟨w, hwC⟩).2 hw, rfl⟩

/-- Sum of `2 * #C.toSimpleGraph.edgeFinset` across connected components equals
`2 * #G.edgeFinset`. -/
private lemma sum_twice_card_edgeFinset_connectedComponents [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C]
    [∀ C : G.ConnectedComponent, DecidableRel C.toSimpleGraph.Adj] :
    ∑ C : G.ConnectedComponent, 2 * #C.toSimpleGraph.edgeFinset = 2 * #G.edgeFinset := by
  classical
  have h1 : ∀ C : G.ConnectedComponent,
      2 * #C.toSimpleGraph.edgeFinset = ∑ u : C, G.degree u.1 := by
    intro C
    rw [← sum_degrees_eq_twice_card_edges]
    exact Finset.sum_congr rfl fun u _ ↦ degree_toSimpleGraph_eq G C u
  simp_rw [h1]
  rw [← sum_degrees_eq_twice_card_edges]
  let e : (Σ C : G.ConnectedComponent, C) ≃ V :=
    { toFun := fun p ↦ p.2.1
      invFun := fun v ↦ ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨C, ⟨v, hv⟩⟩ ↦ by subst hv; rfl
      right_inv := fun _ ↦ rfl }
  have hsig : ∑ C : G.ConnectedComponent, ∑ u : C, G.degree u.1 =
      ∑ p : Σ C : G.ConnectedComponent, C, G.degree p.2.1 :=
    (Fintype.sum_sigma (fun p : Σ C : G.ConnectedComponent, C ↦ G.degree p.2.1)).symm
  rw [hsig]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Any finite graph admitting a rainbow-$B_{k,2}$-free proper edge-coloring ($k \ge 3$) satisfies
$2 |E(G)| \le k |V(G)|$. -/
theorem two_mul_card_edgeFinset_le_of_hasRainbowFreeProperColoring [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hG : HasRainbowFreeProperColoring (broomGraph k 2) G) :
    2 * #G.edgeFinset ≤ k * Fintype.card V := by
  classical
  rw [← sum_twice_card_edgeFinset_connectedComponents G, ← sum_card_connectedComponents G,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  exact two_mul_card_edgeFinset_le_mul_card_of_connected hk C.connected_toSimpleGraph
    (hG.connectedComponent C)

/-- General upper bound: for all $k \ge 3$ and all $n$,
$2\,\mathrm{ex}^*(n, B_{k,2}) \le k n$ (equivalently $\mathrm{ex}^*(n, B_{k,2}) \le \lfloor kn / 2
\rfloor$). -/
theorem rainbowExtremalNumber_broomGraph_two_le_mul_div_two {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    2 * rainbowExtremalNumber n (broomGraph k 2) ≤ k * n := by
  have hle : rainbowExtremalNumber n (broomGraph k 2) ≤ k * n / 2 := by
    rw [← Fintype.card_fin n, rainbowExtremalNumber_le_iff]
    intro G _ hG
    have h2 := two_mul_card_edgeFinset_le_of_hasRainbowFreeProperColoring hk hG
    rw [Fintype.card_fin] at h2 ⊢
    omega
  omega

end GeneralUpperBound

/-! ### 4. Odd $k \ge 3$: tight bound and unique extremal characterization -/

section OddCase

/-- Universal claim from `main.tex`, line 330: for every odd $k \ge 3$ (in fact every $k \ge 3$),
any proper $k$-edge-coloring of $K_{k+1}$ is rainbow-$B_{k,2}$-free. -/
theorem isRainbowFree_top_of_odd_of_isProperEdgeColoring {k : ℕ} (hk : 3 ≤ k)
    {c : (⊤ : SimpleGraph (Fin (k + 1))).EdgeLabeling (Fin k)}
    (hprop : (⊤ : SimpleGraph (Fin (k + 1))).IsProperEdgeColoring c) :
    IsRainbowFree (broomGraph k 2) (⊤ : SimpleGraph (Fin (k + 1))) c := by
  classical
  intro f hf
  obtain ⟨w, u, v, hwu, huv, S, hw_ne_u, hu_ne_v, hwv, hS_card, hw_not, hu_not, hv_not,
    _, hcol_wu_uv, hcol_S, _⟩ :=
    exists_handle_bristles_of_rainbowCopy_broomGraph_two (by omega) hf
  let colAtV : {z : Fin (k + 1) // z ≠ v} → Fin k :=
    fun z ↦ c.get v z.1 z.2.symm
  have hcolAtV_inj : Function.Injective colAtV := by
    intro z₁ z₂ heq
    apply Subtype.ext
    exact (isProperEdgeColoring_iff_forall_adj.1 hprop) v z₁.1 z₂.1 z₁.2.symm z₂.2.symm heq
  have hcard_sub : Fintype.card {z : Fin (k + 1) // z ≠ v} = Fintype.card (Fin k) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin]
    simp
  have hcolAtV_surj : Function.Surjective colAtV :=
    (Fintype.bijective_iff_injective_and_card colAtV).2 ⟨hcolAtV_inj, hcard_sub⟩ |>.2
  obtain ⟨⟨z, hzv⟩, hz_col⟩ := hcolAtV_surj (c.get w u hwu)
  have hcover : insert v (insert w (insert u S)) =
      (Finset.univ : Finset (Fin (k + 1))) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin]
    have hv_not1 : v ∉ insert w (insert u S) := by
      simp [hwv.symm, hu_ne_v.symm, hv_not]
    have hw_not1 : w ∉ insert u S := by
      simp [hw_ne_u, hw_not]
    rw [Finset.card_insert_of_notMem hv_not1, Finset.card_insert_of_notMem hw_not1,
      Finset.card_insert_of_notMem hu_not, hS_card]
    omega
  have hz_mem : z ∈ insert v (insert w (insert u S)) := by
    rw [hcover]; exact Finset.mem_univ z
  simp only [Finset.mem_insert] at hz_mem
  rcases hz_mem with hzv' | hzw | hzu | hzS
  · exact hzv hzv'
  · subst hzw
    have hc1 : c ⟨s(z, v), hwv⟩ = c ⟨s(z, u), hwu⟩ := by
      have hswap : c ⟨s(z, v), hwv⟩ = c.get v z hzv.symm :=
        congrArg c (Subtype.ext Sym2.eq_swap)
      exact hswap.trans hz_col
    exact hu_ne_v.symm ((isProperEdgeColoring_iff_forall_adj.1 hprop) z v u hwv hwu hc1)
  · subst hzu
    have hswap : c.get v z hzv.symm = c.get z v huv :=
      congrArg c (Subtype.ext Sym2.eq_swap)
    exact hcol_wu_uv (hz_col.symm.trans hswap)
  · exact (hcol_S z hzS hzv.symm).1 hz_col

/-- For every odd $k \ge 3$, the complete graph $K_{k+1}$ admits a proper $k$-edge-coloring (via
its round-robin $1$-factorization) which is rainbow-$B_{k,2}$-free. -/
theorem hasRainbowFreeProperColoring_top_of_odd {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k) :
    HasRainbowFreeProperColoring (broomGraph k 2) (⊤ : SimpleGraph (Fin (k + 1))) := by
  classical
  rcases hodd with ⟨m, rfl⟩
  have hcard : Fintype.card (Fin (2 * m + 1 + 1)) = 2 * m + 2 := by
    rw [Fintype.card_fin]
  have hcol : (⊤ : SimpleGraph (Fin (2 * m + 1 + 1))).lineGraph.Colorable (2 * m + 1) :=
    (isKFactorable_top_of_card_eq_two_mul_add_two hcard).colorable_lineGraph
  obtain ⟨c, hprop⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.1 hcol
  exact hasRainbowFreeProperColoring_of_color hprop
    (isRainbowFree_top_of_odd_of_isProperEdgeColoring hk hprop)

/-- Exact edge count of the complete graph on `Fin (k + 1)`: `2 * #(⊤).edgeFinset = k * (k + 1)`.
-/
private lemma two_mul_card_edgeFinset_top (k : ℕ) :
    2 * #(⊤ : SimpleGraph (Fin (k + 1))).edgeFinset = k * (k + 1) := by
  rw [← sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ v : Fin (k + 1), (⊤ : SimpleGraph (Fin (k + 1))).degree v = k := by
    intro v
    rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
      Finset.card_singleton, Fintype.card_fin]
    omega
  simp_rw [hdeg]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- For odd $k \ge 3$, disjoint copies of $K_{k+1}$ yield the lower bound
$\lfloor n / (k + 1) \rfloor \cdot \frac{k(k+1)}{2} \le \mathrm{ex}^*(n, B_{k,2})$. -/
theorem div_mul_card_edgeFinset_top_le_rainbowExtremalNumber_of_odd {k : ℕ}
    (hodd : Odd k) (hk : 3 ≤ k) (n : ℕ) :
    (n / (k + 1)) * (k * (k + 1) / 2) ≤ rainbowExtremalNumber n (broomGraph k 2) := by
  have hle := div_mul_card_edgeFinset_le_rainbowExtremalNumber
    (broomGraph_connected k 2) (hasRainbowFreeProperColoring_top_of_odd hodd hk) n
  rw [Fintype.card_fin] at hle
  have htop : #(⊤ : SimpleGraph (Fin (k + 1))).edgeFinset = k * (k + 1) / 2 := by
    have h2 := two_mul_card_edgeFinset_top k
    omega
  rwa [htop] at hle

/-- For odd $k \ge 3$ and $(k + 1) \mid n$, the rainbow Turán number of $B_{k,2}$ is exactly
$kn / 2$. -/
theorem rainbowExtremalNumber_broomGraph_two_of_odd_of_dvd {k n : ℕ}
    (hodd : Odd k) (hk : 3 ≤ k) (hdvd : k + 1 ∣ n) :
    rainbowExtremalNumber n (broomGraph k 2) = k * n / 2 := by
  apply le_antisymm
  · have hup := rainbowExtremalNumber_broomGraph_two_le_mul_div_two hk n
    omega
  · have hlo := div_mul_card_edgeFinset_top_le_rainbowExtremalNumber_of_odd hodd hk n
    obtain ⟨q, rfl⟩ := hdvd
    have hpos : 0 < k + 1 := Nat.succ_pos k
    rw [Nat.mul_div_cancel_left q hpos] at hlo
    rcases hodd with ⟨m, rfl⟩
    have heq : q * ((2 * m + 1) * (2 * m + 1 + 1) / 2) =
        (2 * m + 1) * ((2 * m + 1 + 1) * q) / 2 := by
      have h1 : (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) := by ring
      have h2 : (2 * m + 1) * ((2 * m + 1 + 1) * q) = 2 * (q * ((2 * m + 1) * (m + 1))) := by ring
      rw [h1, h2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    rwa [heq] at hlo

/-- A connected rainbow-$B_{k,2}$-free graph ($k \ge 3$) achieving $2 |E(H)| = k |V(H)|$ must be
isomorphic to $K_{k+1}$. -/
private lemma nonempty_iso_top_of_connected_of_two_mul_edges_eq {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hconn : H.Connected) (hH : HasRainbowFreeProperColoring (broomGraph k 2) H)
    (heq : 2 * #H.edgeFinset = k * Fintype.card U) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin (k + 1)))) := by
  classical
  have hno_gt : ∀ v : U, H.degree v ≤ k := by
    intro v
    by_contra hgt
    push Not at hgt
    have hstar : H = starGraph v := isStar_of_connected_of_degree_gt hk hconn hH hgt
    have hedge : #H.edgeFinset = Fintype.card U - 1 := by
      convert card_edgeFinset_starGraph v
    rw [hedge] at heq
    have hpos : 1 ≤ Fintype.card U := Fintype.card_pos_iff.2 ⟨v⟩
    have hmul : 3 * Fintype.card U ≤ k * Fintype.card U := Nat.mul_le_mul_right _ hk
    omega
  have hall_eq : ∀ v : U, H.degree v = k := by
    have hsum : ∑ v : U, H.degree v = ∑ _v : U, k := by
      rw [sum_degrees_eq_twice_card_edges, heq, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_comm]
    intro v
    by_contra hne
    have hlt : H.degree v < k := lt_of_le_of_ne (hno_gt v) hne
    have hstrict : ∑ u : U, H.degree u < ∑ _u : U, k :=
      Finset.sum_lt_sum (fun u _ ↦ hno_gt u) ⟨v, Finset.mem_univ v, hlt⟩
    exact (ne_of_lt hstrict) hsum
  obtain ⟨v₀⟩ := hconn.nonempty
  have hle_card : Fintype.card U ≤ k + 1 :=
    card_le_add_one_of_connected_of_degree_eq hk hconn hH (hall_eq v₀)
  have hge_card : k + 1 ≤ Fintype.card U := by
    have hlt : H.degree v₀ < Fintype.card U := H.degree_lt_card_verts v₀
    rw [hall_eq v₀] at hlt
    omega
  have hcard : Fintype.card U = k + 1 := le_antisymm hle_card hge_card
  have htop : H = ⊤ := by
    ext u w
    constructor
    · intro huw; exact huw.ne
    · intro hne
      by_contra hnadj
      have hsub : H.neighborFinset u ⊆ (Finset.univ.erase u).erase w := by
        intro z hz
        rw [mem_neighborFinset] at hz
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨hz.ne.symm, Finset.mem_univ z⟩⟩
        rintro rfl
        exact hnadj hz
      have hcle := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree, hall_eq u,
        Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ w⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard] at hcle
      omega
  subst htop
  exact ⟨Iso.completeGraph (Fintype.equivFinOfCardEq hcard)⟩

/-- Edge-sum equality form of the unique extremal characterization: for $k \ge 3$, a
rainbow-$B_{k,2}$-free graph $G$ on `Fin n` satisfies $2 |E(G)| = k n$ if and only if every
connected component of $G$ is isomorphic to $K_{k+1}$. -/
theorem two_mul_card_edgeFinset_eq_mul_iff_components_iso_top {k n : ℕ} (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : HasRainbowFreeProperColoring (broomGraph k 2) G) :
    2 * #G.edgeFinset = k * n ↔
      ∀ C : G.ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin (k + 1)))) := by
  classical
  constructor
  · intro heq C
    have hsum_eq :
        ∑ D : G.ConnectedComponent, 2 * #D.toSimpleGraph.edgeFinset =
        ∑ D : G.ConnectedComponent, k * Fintype.card D := by
      rw [sum_twice_card_edgeFinset_connectedComponents G, ← Finset.mul_sum,
        sum_card_connectedComponents G, Fintype.card_fin]
      exact heq
    have hle_all : ∀ D : G.ConnectedComponent,
        2 * #D.toSimpleGraph.edgeFinset ≤ k * Fintype.card D := fun D ↦
      two_mul_card_edgeFinset_le_mul_card_of_connected hk D.connected_toSimpleGraph
        (hG.connectedComponent D)
    have hC_eq : 2 * #C.toSimpleGraph.edgeFinset = k * Fintype.card C := by
      by_contra hne
      have hlt : 2 * #C.toSimpleGraph.edgeFinset < k * Fintype.card C :=
        lt_of_le_of_ne (hle_all C) hne
      have hstrict :
          ∑ D : G.ConnectedComponent, 2 * #D.toSimpleGraph.edgeFinset <
          ∑ D : G.ConnectedComponent, k * Fintype.card D :=
        Finset.sum_lt_sum (fun D _ ↦ hle_all D) ⟨C, Finset.mem_univ C, hlt⟩
      exact (ne_of_lt hstrict) hsum_eq
    exact nonempty_iso_top_of_connected_of_two_mul_edges_eq hk C.connected_toSimpleGraph
      (hG.connectedComponent C) hC_eq
  · intro hiso
    have hcomp :
        ∑ C : G.ConnectedComponent, 2 * #C.toSimpleGraph.edgeFinset =
        ∑ C : G.ConnectedComponent, k * Fintype.card C := by
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      obtain ⟨e⟩ := hiso C
      rw [Iso.card_edgeFinset_eq e, Fintype.card_congr e.toEquiv, Fintype.card_fin]
      exact two_mul_card_edgeFinset_top k
    rw [sum_twice_card_edgeFinset_connectedComponents G, ← Finset.mul_sum,
      sum_card_connectedComponents G, Fintype.card_fin] at hcomp
    exact hcomp

/-- Unique extremal characterization for odd $k \ge 3$ and $(k + 1) \mid n$: a
rainbow-$B_{k,2}$-free graph $G$ on `Fin n` achieves $|E(G)| = \mathrm{ex}^*(n, B_{k,2})$
(equivalently $2 |E(G)| = k n$) if and only if every connected component of $G$ is isomorphic to
$K_{k+1}$. -/
theorem isExtremal_odd_broomGraph_two_iff_components_iso_top {k n : ℕ}
    (hodd : Odd k) (hk : 3 ≤ k) (hdvd : k + 1 ∣ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : HasRainbowFreeProperColoring (broomGraph k 2) G) :
    #G.edgeFinset = rainbowExtremalNumber n (broomGraph k 2) ↔
      ∀ C : G.ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin (k + 1)))) := by
  have hrex := rainbowExtremalNumber_broomGraph_two_of_odd_of_dvd hodd hk hdvd
  have heven_kn : Even (k * n) := by
    obtain ⟨m, rfl⟩ := hodd
    obtain ⟨q, rfl⟩ := hdvd
    refine ⟨(2 * m + 1) * (m + 1) * q, ?_⟩
    ring
  have hiff_two : #G.edgeFinset = rainbowExtremalNumber n (broomGraph k 2) ↔
      2 * #G.edgeFinset = k * n := by
    rw [hrex]
    obtain ⟨t, ht⟩ := heven_kn
    omega
  exact hiff_two.trans (two_mul_card_edgeFinset_eq_mul_iff_components_iso_top hk G hG)

end OddCase

end Papers.arxiv_2512_15978
