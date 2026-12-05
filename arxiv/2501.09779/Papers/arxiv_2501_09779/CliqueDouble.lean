module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Haslegrave, "Graphs with given
   automorphism group and large clique number", arXiv:2501.09779,
   https://arxiv.org/abs/2501.09779. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SurfaceCrossing
public import PaperLib.Combinatorics.SurfaceEmbedding.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 1: Clique-Doubling Automorphism Preservation

Formalizes the clique-doubling construction `G'` of `arXiv:2501.09779` Proposition 1: for a
non-complete finite simple graph `G` on `V`,
`cliqueDouble G : SimpleGraph (V ⊕ V)` places `G` on `Sum.inl '' univ`, a complete graph `K_n` on
`Sum.inr '' univ`, and a perfect matching `Sum.inl v — Sum.inr v`.

## Main declarations

- `Papers.arxiv_2501_09779.cliqueDouble`: the doubled graph `G'` on `V ⊕ V`.
- `Papers.arxiv_2501_09779.iteratedCliqueDouble`,
  `Papers.arxiv_2501_09779.iteratedCliqueDoubleVert`: `t`-fold iteration of `cliqueDouble`.
- `Papers.arxiv_2501_09779.cliqueDouble_connected`,
  `Papers.arxiv_2501_09779.cliqueDouble_ne_top`: connectivity and non-completeness.
- `Papers.arxiv_2501_09779.card_le_cliqueNum_cliqueDouble`,
  `Papers.arxiv_2501_09779.cliqueNum_lt_cliqueNum_cliqueDouble`: clique number growth.
- `Papers.arxiv_2501_09779.cliqueDoubleAutMulEquiv`: canonical group isomorphism
  `(cliqueDouble G ≃g cliqueDouble G) ≃* (G ≃g G)` when `G ≠ ⊤`.
- `Papers.arxiv_2501_09779.proposition_one`: bundled statement of Proposition 1.
- `Papers.arxiv_2501_09779.cliqueDouble_degree_ge_one`,
  `Papers.arxiv_2501_09779.cliqueDouble_degree_ge_two_of_one_le`,
  `Papers.arxiv_2501_09779.iteratedCliqueDouble_degree_ge_two`: minimum degree bounds for
  doubled graphs.
- `Papers.arxiv_2501_09779.card_edgeSet_cliqueDouble_ge`,
  `Papers.arxiv_2501_09779.card_edgeSet_iteratedCliqueDouble_succ_ge`,
  `Papers.arxiv_2501_09779.card_edgeSet_add_six_le_of_surfaceEmbedding`,
  `Papers.arxiv_2501_09779.exists_iteratedCliqueDouble_all_ge`: quadratic-edge genus and
  chromatic lower bounds (`graphGenus`, `orientableGenus`, `nonorientableGenus`, and
  `SurfaceEmbedding.genus`) under iterated clique-doubling.

## Source correspondence

Anchored to `main.tex` Proposition 1 (`\label{prop}`, line 20).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_09779

open SimpleGraph

/-! ### 1. Clique-Doubling Construction and Adjacency API -/

section CliqueDoubleDef

variable {V : Type*} (G : SimpleGraph V)

/-- Symmetric adjacency relation for `cliqueDouble G` on `V ⊕ V`: `G` on `Sum.inl`, a clique on
`Sum.inr`, and a perfect matching `{Sum.inl v, Sum.inr v}`. -/
@[expose] def cliqueDoubleAdj : V ⊕ V → V ⊕ V → Prop
  | .inl u, .inl v => G.Adj u v
  | .inr u, .inr v => u ≠ v
  | .inl u, .inr v => u = v
  | .inr u, .inl v => u = v

/-- The graph `G'` obtained from `G` by adding a disjoint clique of the same vertex cardinality and
a perfect matching between corresponding vertices (`arXiv:2501.09779`, Proposition 1). -/
@[expose] def cliqueDouble : SimpleGraph (V ⊕ V) where
  Adj := cliqueDoubleAdj G
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact G.loopless.irrefl u h
    · exact h rfl⟩

/-- Definitional characterization of adjacency in `cliqueDouble G`. -/
lemma cliqueDouble_def : (cliqueDouble G).Adj = cliqueDoubleAdj G := rfl

@[simp, grind =] lemma cliqueDouble_adj_inl_inl (u v : V) :
    (cliqueDouble G).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =] lemma cliqueDouble_adj_inr_inr (u v : V) :
    (cliqueDouble G).Adj (Sum.inr u) (Sum.inr v) ↔ u ≠ v := Iff.rfl

@[simp, grind =] lemma cliqueDouble_adj_inl_inr (u v : V) :
    (cliqueDouble G).Adj (Sum.inl u) (Sum.inr v) ↔ u = v := Iff.rfl

@[simp, grind =] lemma cliqueDouble_adj_inr_inl (u v : V) :
    (cliqueDouble G).Adj (Sum.inr u) (Sum.inl v) ↔ u = v := Iff.rfl

/-- Decidable adjacency instance for `cliqueDouble G`. -/
instance [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (cliqueDouble G).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inr u, .inr v => inferInstanceAs (Decidable (u ≠ v))
  | .inl u, .inr v => inferInstanceAs (Decidable (u = v))
  | .inr u, .inl v => inferInstanceAs (Decidable (u = v))

/-- Iterated vertex type obtained by doubling `V` `t` times. -/
@[expose] def iteratedCliqueDoubleVert (V : Type*) : ℕ → Type _
  | 0 => V
  | t + 1 => iteratedCliqueDoubleVert V t ⊕ iteratedCliqueDoubleVert V t

/-- `t`-fold iteration of `cliqueDouble` starting from `G`. -/
@[expose] def iteratedCliqueDouble {V : Type*} (G : SimpleGraph V) :
    (t : ℕ) → SimpleGraph (iteratedCliqueDoubleVert V t)
  | 0 => G
  | t + 1 => cliqueDouble (iteratedCliqueDouble G t)

/-- Definitional unfolding of `iteratedCliqueDouble` at `0`. -/
@[simp] theorem iteratedCliqueDouble_zero {V : Type*} (G : SimpleGraph V) :
    iteratedCliqueDouble G 0 = G := rfl

/-- Definitional unfolding of `iteratedCliqueDouble` at `t + 1`. -/
@[simp] theorem iteratedCliqueDouble_succ {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    iteratedCliqueDouble G (t + 1) = cliqueDouble (iteratedCliqueDouble G t) := rfl

/-- Equivalence converting `iteratedCliqueDoubleVert V t` to `V` at `t = 0`. -/
@[expose] def iteratedCliqueDoubleVertZeroEquiv (V : Type*) :
    iteratedCliqueDoubleVert V 0 ≃ V :=
  Equiv.refl V

/-- Equivalence unfolding `iteratedCliqueDoubleVert V (t + 1)` to a disjoint sum. -/
@[expose] def iteratedCliqueDoubleVertSuccEquiv (V : Type*) (t : ℕ) :
    iteratedCliqueDoubleVert V (t + 1) ≃
      iteratedCliqueDoubleVert V t ⊕ iteratedCliqueDoubleVert V t :=
  Equiv.refl _

/-- Recursive `Fintype` instance for `iteratedCliqueDoubleVert V t`. -/
instance instFintypeIteratedCliqueDoubleVert {V : Type*} [Fintype V] :
    ∀ t : ℕ, Fintype (iteratedCliqueDoubleVert V t)
  | 0 => ‹Fintype V›
  | t + 1 => @instFintypeSum _ _
      (instFintypeIteratedCliqueDoubleVert t) (instFintypeIteratedCliqueDoubleVert t)

/-- Recursive `DecidableEq` instance for `iteratedCliqueDoubleVert V t`. -/
instance instDecidableEqIteratedCliqueDoubleVert {V : Type*} [DecidableEq V] :
    ∀ t : ℕ, DecidableEq (iteratedCliqueDoubleVert V t)
  | 0 => ‹DecidableEq V›
  | t + 1 => @instDecidableEqSum _ _
      (instDecidableEqIteratedCliqueDoubleVert t) (instDecidableEqIteratedCliqueDoubleVert t)

/-- Exact vertex cardinality formula for `iteratedCliqueDoubleVert V t`: `2 ^ t * |V|`. -/
theorem card_iteratedCliqueDoubleVert {V : Type*} [Fintype V] (t : ℕ) :
    Fintype.card (iteratedCliqueDoubleVert V t) = 2 ^ t * Fintype.card V := by
  induction t with
  | zero =>
    rw [Fintype.card_congr (iteratedCliqueDoubleVertZeroEquiv V)]
    simp
  | succ t ih =>
    rw [Fintype.card_congr (iteratedCliqueDoubleVertSuccEquiv V t), Fintype.card_sum, ih]
    ring

end CliqueDoubleDef

/-! ### 2. Structural Properties: Non-Completeness, Connectivity, Cliques -/

section StructuralProps

variable {V : Type*} {G : SimpleGraph V}

private lemma two_le_card_of_ne_top [Fintype V] (hne : G ≠ ⊤) : 2 ≤ Fintype.card V := by
  obtain ⟨u, v, huv, _⟩ := ne_top_iff_exists_not_adj.mp hne
  exact Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩

/-- `cliqueDouble G` is never complete when `G ≠ ⊤` because `Sum.inl` preserves non-edges. -/
theorem cliqueDouble_ne_top (hne : G ≠ ⊤) : cliqueDouble G ≠ ⊤ := by
  obtain ⟨u, v, huv, hnadj⟩ := ne_top_iff_exists_not_adj.mp hne
  exact ne_top_iff_exists_not_adj.mpr ⟨Sum.inl u, Sum.inl v, Sum.inl_injective.ne huv, hnadj⟩

/-- `cliqueDouble G` is connected whenever `Nontrivial V`. -/
theorem cliqueDouble_connected_of_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    (cliqueDouble G).Connected := by
  obtain ⟨v₀, _, _⟩ := exists_pair_ne V
  refine (connected_iff (cliqueDouble G)).mpr ⟨fun a b ↦ ?_, ⟨Sum.inr v₀⟩⟩
  have hreach_inr : ∀ x : V, (cliqueDouble G).Reachable (Sum.inr v₀) (Sum.inr x) := fun x ↦ by
    by_cases hx : v₀ = x
    · subst hx; exact Reachable.refl _
    · exact Adj.reachable (by simp [hx])
  have hreach_from_v0 : ∀ z : V ⊕ V, (cliqueDouble G).Reachable (Sum.inr v₀) z := by
    rintro (x | x)
    · exact (hreach_inr x).trans (Adj.reachable (by simp))
    · exact hreach_inr x
  exact (hreach_from_v0 a).symm.trans (hreach_from_v0 b)

/-- `cliqueDouble G` is connected whenever `G ≠ ⊤`. -/
theorem cliqueDouble_connected (hne : G ≠ ⊤) : (cliqueDouble G).Connected := by
  obtain ⟨u, v, huv, _⟩ := ne_top_iff_exists_not_adj.mp hne
  have _ : Nontrivial V := ⟨u, v, huv⟩
  exact cliqueDouble_connected_of_nontrivial G

/-- The `Sum.inr` half forms a clique of cardinality `Fintype.card V` in `cliqueDouble G`. -/
theorem isNClique_inr [Fintype V] (G : SimpleGraph V) :
    (cliqueDouble G).IsNClique (Fintype.card V)
      (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  refine ⟨?_, by simp⟩
  rintro x hx y hy hxy
  rw [Finset.coe_map, Set.mem_image] at hx hy
  obtain ⟨u, _, rfl⟩ := hx
  obtain ⟨w, _, rfl⟩ := hy
  exact Sum.inr_injective.ne_iff.mp hxy

/-- The clique number of `cliqueDouble G` is at least `Fintype.card V`. -/
theorem card_le_cliqueNum_cliqueDouble [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ (cliqueDouble G).cliqueNum := by
  simpa using (isNClique_inr G).isClique.card_le_cliqueNum

/-- When `G` is finite and non-complete, doubling strictly increases the clique number:
`G.cliqueNum < (cliqueDouble G).cliqueNum`. -/
theorem cliqueNum_lt_cliqueNum_cliqueDouble [Finite V] (hne : G ≠ ⊤) :
    G.cliqueNum < (cliqueDouble G).cliqueNum := by
  have _ := Fintype.ofFinite V
  have hlt : G.cliqueNum < Fintype.card V := by
    have hle := G.cliqueNum_le_natCard
    rw [Nat.card_eq_fintype_card] at hle
    exact lt_of_le_of_ne hle (fun heq ↦
      hne (cliqueNum_eq_natCard.mp (heq.trans (Nat.card_eq_fintype_card (α := V)).symm)))
  exact hlt.trans_le (card_le_cliqueNum_cliqueDouble G)

end StructuralProps

/-! ### 3. Uniqueness of the `n`-Clique and Automorphism Group Isomorphism -/

section AutomorphismIso

variable {V : Type*}

/-- Extending an automorphism of `G` to `cliqueDouble G` via `Sum.map ψ ψ`. -/
@[expose] def liftAutCliqueDouble (G : SimpleGraph V) (ψ : G ≃g G) :
    cliqueDouble G ≃g cliqueDouble G where
  toEquiv := Equiv.sumCongr ψ.toEquiv ψ.toEquiv
  map_rel_iff' := by
    rintro (u | u) (v | v)
    · exact ψ.map_rel_iff
    · exact ψ.injective.eq_iff
    · exact ψ.injective.eq_iff
    · exact ψ.injective.ne_iff

@[simp, grind =] lemma liftAutCliqueDouble_inl (G : SimpleGraph V) (ψ : G ≃g G) (u : V) :
    liftAutCliqueDouble G ψ (Sum.inl u) = Sum.inl (ψ u) := rfl

@[simp, grind =] lemma liftAutCliqueDouble_inr (G : SimpleGraph V) (ψ : G ≃g G) (u : V) :
    liftAutCliqueDouble G ψ (Sum.inr u) = Sum.inr (ψ u) := rfl

/-- The group homomorphism embedding `(G ≃g G)` into `(cliqueDouble G ≃g cliqueDouble G)`. -/
@[expose] def liftAutCliqueDoubleHom (G : SimpleGraph V) :
    (G ≃g G) →* (cliqueDouble G ≃g cliqueDouble G) where
  toFun := liftAutCliqueDouble G
  map_one' := RelIso.ext fun x ↦ by cases x <;> rfl
  map_mul' _ _ := RelIso.ext fun x ↦ by cases x <;> rfl

@[simp, grind =] lemma liftAutCliqueDoubleHom_apply (G : SimpleGraph V) (ψ : G ≃g G) :
    liftAutCliqueDoubleHom G ψ = liftAutCliqueDouble G ψ := rfl

/-- For `G` on `2` vertices with `G ≠ ⊤`, `G = ⊥` and `cliqueDouble G` is `P_4`, whose unique
non-identity automorphism swaps the two matching pairs. -/
private lemma cliqueDouble_aut_inr_mem_of_card_eq_two [Fintype V] {G : SimpleGraph V}
    (hne : G ≠ ⊤) (hcard : Fintype.card V = 2) (φ : cliqueDouble G ≃g cliqueDouble G)
    (v : V) : ∃ w : V, φ (Sum.inr v) = Sum.inr w := by
  classical
  have hbot : G = ⊥ := by
    obtain ⟨a, b, hab, hnadj⟩ := ne_top_iff_exists_not_adj.mp hne
    have huniv : ∀ x : V, x = a ∨ x = b := fun x ↦ by
      by_contra hx
      push Not at hx
      have h3 : 3 ≤ Fintype.card V := by
        have hfin : ({x, a, b} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hx.1, hx.2]), Finset.card_pair hab]
        simpa [hfin] using Finset.card_le_univ ({x, a, b} : Finset V)
      omega
    ext x y
    simp only [bot_adj, iff_false]
    intro hxy
    rcases huniv x with rfl | rfl <;> rcases huniv y with rfl | rfl
    · exact G.loopless.irrefl _ hxy
    · exact hnadj hxy
    · exact hnadj hxy.symm
    · exact G.loopless.irrefl _ hxy
  have hdeg_inl : ∀ x : V, (cliqueDouble G).degree (Sum.inl x) = 1 := fun x ↦ by
    have hnb : (cliqueDouble G).neighborFinset (Sum.inl x) = {Sum.inr x} := by
      ext z
      rw [mem_neighborFinset, Finset.mem_singleton]
      rcases z with y | y
      · simp [hbot]
      · simp [eq_comm]
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  have hdeg_inr : ∀ x : V, (cliqueDouble G).degree (Sum.inr x) = 2 := fun x ↦ by
    have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hy⟩ := exists_ne x
    have hall : ∀ z : V, z = x ∨ z = y := fun z ↦ by
      by_contra hz
      push Not at hz
      have h3 : ({z, x, y} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hz.1, hz.2]), Finset.card_pair hy.symm]
      have hle := Finset.card_le_univ ({z, x, y} : Finset V)
      omega
    have hnb : (cliqueDouble G).neighborFinset (Sum.inr x) = {Sum.inl x, Sum.inr y} := by
      ext z
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases z with w | w
      · simp [eq_comm]
      · refine ⟨fun hwx ↦ .inr ?_, fun h ↦ ?_⟩
        · rcases hall w with rfl | rfl
          · exact (hwx rfl).elim
          · rfl
        · rcases h with h | h
          · cases h
          · rw [Sum.inr.inj h]
            exact hy.symm
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair (by simp)]
  have hdeg_eq : (cliqueDouble G).degree (φ (Sum.inr v)) = 2 := by
    rw [φ.degree_eq, hdeg_inr]
  cases h : φ (Sum.inr v) with
  | inl w =>
    rw [h, hdeg_inl] at hdeg_eq
    omega
  | inr w => exact ⟨w, rfl⟩

private lemma isNClique_eq_inr_of_three_le_card [Fintype V] {G : SimpleGraph V}
    (hne : G ≠ ⊤) (hV : 3 ≤ Fintype.card V) {K : Finset (V ⊕ V)}
    (hK : (cliqueDouble G).IsNClique (Fintype.card V) K) :
    K = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  classical
  let L : Finset V := K.preimage Sum.inl Sum.inl_injective.injOn
  let R : Finset V := K.preimage Sum.inr Sum.inr_injective.injOn
  have hsum : L.card + R.card = Fintype.card V := by
    have hsplit : K = L.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        R.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (x | x) <;> simp [L, R]
    have hdisj : Disjoint (L.map ⟨Sum.inl, Sum.inl_injective⟩)
        (R.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      rintro z hz1 hz2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hz1 hz2
      obtain ⟨a, _, rfl⟩ := hz1
      obtain ⟨b, _, hb⟩ := hz2
      cases hb
    have hcard := congrArg Finset.card hsplit
    rw [hK.card_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at hcard
    exact hcard.symm
  have hLR : ∀ u ∈ L, ∀ w ∈ R, u = w := fun u hu w hw ↦ by
    have huK : Sum.inl u ∈ K := Finset.mem_preimage.mp hu
    have hwK : Sum.inr w ∈ K := Finset.mem_preimage.mp hw
    have hadj := hK.isClique huK hwK (by simp)
    simpa using hadj
  have hL_le1 : L.Nonempty → R.Nonempty → L.card = 1 ∧ R.card = 1 := by
    rintro ⟨u, hu⟩ ⟨w, hw⟩
    have huw : u = w := hLR u hu w hw
    subst huw
    have hL1 : L = {u} := by
      ext x
      rw [Finset.mem_singleton]
      exact ⟨fun hx ↦ hLR x hx u hw, fun hx ↦ hx ▸ hu⟩
    have hR1 : R = {u} := by
      ext x
      rw [Finset.mem_singleton]
      exact ⟨fun hx ↦ (hLR u hu x hx).symm, fun hx ↦ hx ▸ hw⟩
    simp [hL1, hR1]
  by_cases hL : L.Nonempty
  · by_cases hR : R.Nonempty
    · obtain ⟨hL1, hR1⟩ := hL_le1 hL hR
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      have hLcard : L.card = Fintype.card V := by
        rw [hR, Finset.card_empty, add_zero] at hsum
        exact hsum
      have hLuniv : L = Finset.univ := Finset.eq_univ_of_card L hLcard
      exfalso
      apply hne
      rw [← isClique_univ]
      intro a _ b _ hab
      have haK : Sum.inl a ∈ K := Finset.mem_preimage.mp (hLuniv ▸ Finset.mem_univ a)
      have hbK : Sum.inl b ∈ K := Finset.mem_preimage.mp (hLuniv ▸ Finset.mem_univ b)
      exact hK.isClique haK hbK (Sum.inl_injective.ne hab)
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    have hRcard : R.card = Fintype.card V := by
      rw [hL, Finset.card_empty, zero_add] at hsum
      exact hsum
    have hRuniv : R = Finset.univ := Finset.eq_univ_of_card R hRcard
    ext (x | x)
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun hx ↦ ?_, by rintro ⟨_, _, hy⟩; cases hy⟩
      have hxL : x ∈ L := Finset.mem_preimage.mpr hx
      rw [hL] at hxL
      exact absurd hxL (Finset.notMem_empty x)
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_univ, true_and,
        Sum.inr.injEq]
      exact ⟨fun _ ↦ ⟨x, rfl⟩,
        fun _ ↦ (Finset.mem_preimage (f := Sum.inr)).mp (hRuniv ▸ Finset.mem_univ x)⟩

private lemma cliqueDouble_aut_inr_mem [Finite V] {G : SimpleGraph V} (hne : G ≠ ⊤)
    (φ : cliqueDouble G ≃g cliqueDouble G) (v : V) :
    ∃ w : V, φ (Sum.inr v) = Sum.inr w := by
  classical
  have _ := Fintype.ofFinite V
  have h2 := two_le_card_of_ne_top hne
  by_cases h3 : 3 ≤ Fintype.card V
  · let K0 : Finset (V ⊕ V) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    have hK0 : (cliqueDouble G).IsNClique (Fintype.card V) K0 := isNClique_inr G
    let K1 : Finset (V ⊕ V) := K0.map φ.toEquiv.toEmbedding
    have hK1 : (cliqueDouble G).IsNClique (Fintype.card V) K1 := by
      refine ⟨?_, by simp [K1, hK0.card_eq]⟩
      rintro _ hx _ hy hne_xy
      rw [Finset.coe_map, Set.mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact φ.map_rel_iff.mpr (hK0.isClique ha hb (φ.injective.ne_iff.mp hne_xy))
    have hEq : K1 = K0 := isNClique_eq_inr_of_three_le_card hne h3 hK1
    have hvK1 : φ (Sum.inr v) ∈ K1 := by
      rw [Finset.mem_map]
      exact ⟨Sum.inr v, by simp [K0], rfl⟩
    rw [hEq] at hvK1
    simp only [K0, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hvK1
    obtain ⟨w, hw⟩ := hvK1
    exact ⟨w, hw.symm⟩
  · have hcard2 : Fintype.card V = 2 := by omega
    exact cliqueDouble_aut_inr_mem_of_card_eq_two hne hcard2 φ v

private lemma cliqueDouble_aut_inr_eq_map [Finite V] {G : SimpleGraph V} (hne : G ≠ ⊤)
    (φ : cliqueDouble G ≃g cliqueDouble G) :
    ∃ ψ : G ≃g G, φ = liftAutCliqueDouble G ψ := by
  classical
  have hinr : ∀ v : V, ∃ w : V, φ (Sum.inr v) = Sum.inr w := cliqueDouble_aut_inr_mem hne φ
  have hinr_inv : ∀ w : V, ∃ v : V, φ.symm (Sum.inr w) = Sum.inr v :=
    cliqueDouble_aut_inr_mem hne φ.symm
  let g : V → V := fun v ↦ (hinr v).choose
  let g_inv : V → V := fun w ↦ (hinr_inv w).choose
  have hg : ∀ v : V, φ (Sum.inr v) = Sum.inr (g v) := fun v ↦ (hinr v).choose_spec
  have hg_inv : ∀ w : V, φ.symm (Sum.inr w) = Sum.inr (g_inv w) :=
    fun w ↦ (hinr_inv w).choose_spec
  have hg_bij : Function.LeftInverse g_inv g ∧ Function.RightInverse g_inv g := by
    refine ⟨fun v ↦ Sum.inr.inj (α := V) (β := V) ?_, fun w ↦ Sum.inr.inj (α := V) (β := V) ?_⟩
    · rw [← hg_inv (g v), ← hg v, φ.symm_apply_apply]
    · rw [← hg (g_inv w), ← hg_inv w, φ.apply_symm_apply]
  let e : V ≃ V := ⟨g, g_inv, hg_bij.1, hg_bij.2⟩
  have hinl : ∀ v : V, φ (Sum.inl v) = Sum.inl (g v) := by
    intro v
    have hadj : (cliqueDouble G).Adj (φ (Sum.inl v)) (Sum.inr (g v)) := by
      rw [← hg v, φ.map_rel_iff]
      simp
    have hnot_inr : ∀ w : V, φ (Sum.inl v) ≠ Sum.inr w := fun w hw ↦ by
      have hvw := congrArg φ.symm (hw.trans (congrArg Sum.inr rfl))
      rw [φ.symm_apply_apply, hg_inv w] at hvw
      cases hvw
    cases hφv : φ (Sum.inl v) with
    | inl u =>
      rw [hφv] at hadj
      simp only [cliqueDouble_adj_inl_inr] at hadj
      rw [hadj]
    | inr w => exact (hnot_inr w hφv).elim
  let ψ : G ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        have h := φ.map_rel_iff (a := Sum.inl u) (b := Sum.inl v)
        rw [hinl u, hinl v] at h
        exact h }
  refine ⟨ψ, RelIso.ext fun x ↦ ?_⟩
  cases x with
  | inl u => exact hinl u
  | inr u => exact hg u

/-- **Proposition 1 (`\label{prop}`, automorphism group isomorphism)**:
For any finite non-complete simple graph `G`, `cliqueDoubleAutMulEquiv` gives a canonical group
isomorphism `(cliqueDouble G ≃g cliqueDouble G) ≃* (G ≃g G)`. -/
@[expose] noncomputable def cliqueDoubleAutMulEquiv [Finite V] {G : SimpleGraph V}
    (hne : G ≠ ⊤) :
    (cliqueDouble G ≃g cliqueDouble G) ≃* (G ≃g G) :=
  (MulEquiv.ofBijective (liftAutCliqueDoubleHom G)
    ⟨fun ψ₁ ψ₂ h ↦ RelIso.ext fun v ↦ Sum.inl.inj (DFunLike.congr_fun h (Sum.inl v)),
      fun φ ↦ by
        obtain ⟨ψ, hψ⟩ := cliqueDouble_aut_inr_eq_map hne φ
        exact ⟨ψ, hψ.symm⟩⟩).symm

/-- Action of the inverse of `cliqueDoubleAutMulEquiv` on automorphisms of `G`. -/
@[simp, grind =] theorem cliqueDoubleAutMulEquiv_symm_apply [Finite V] {G : SimpleGraph V}
    (hne : G ≠ ⊤) (ψ : G ≃g G) :
    (cliqueDoubleAutMulEquiv hne).symm ψ = liftAutCliqueDouble G ψ :=
  RelIso.ext fun x ↦ by cases x <;> rfl

/-- Evaluating `(cliqueDoubleAutMulEquiv hne φ)` via its action on `Sum.inl`. -/
@[simp, grind =] theorem cliqueDoubleAutMulEquiv_inl [Finite V] {G : SimpleGraph V}
    (hne : G ≠ ⊤) (φ : cliqueDouble G ≃g cliqueDouble G) (v : V) :
    Sum.inl (cliqueDoubleAutMulEquiv hne φ v) = φ (Sum.inl v) := by
  calc Sum.inl (cliqueDoubleAutMulEquiv hne φ v)
      = liftAutCliqueDouble G (cliqueDoubleAutMulEquiv hne φ) (Sum.inl v) := rfl
    _ = (cliqueDoubleAutMulEquiv hne).symm (cliqueDoubleAutMulEquiv hne φ) (Sum.inl v) := by
        rw [cliqueDoubleAutMulEquiv_symm_apply]
    _ = φ (Sum.inl v) := by rw [MulEquiv.symm_apply_apply]

/-- Evaluating `(cliqueDoubleAutMulEquiv hne φ)` via its action on `Sum.inr`. -/
@[simp, grind =] theorem cliqueDoubleAutMulEquiv_inr [Finite V] {G : SimpleGraph V}
    (hne : G ≠ ⊤) (φ : cliqueDouble G ≃g cliqueDouble G) (v : V) :
    Sum.inr (cliqueDoubleAutMulEquiv hne φ v) = φ (Sum.inr v) := by
  calc Sum.inr (cliqueDoubleAutMulEquiv hne φ v)
      = liftAutCliqueDouble G (cliqueDoubleAutMulEquiv hne φ) (Sum.inr v) := rfl
    _ = (cliqueDoubleAutMulEquiv hne).symm (cliqueDoubleAutMulEquiv hne φ) (Sum.inr v) := by
        rw [cliqueDoubleAutMulEquiv_symm_apply]
    _ = φ (Sum.inr v) := by rw [MulEquiv.symm_apply_apply]

/-- **Proposition 1 (`arXiv:2501.09779`, line 20)** bundled theorem:
if `G` is a finite non-complete simple graph, then `cliqueDouble G` is connected, non-complete,
satisfies `G.cliqueNum < (cliqueDouble G).cliqueNum` and
`Fintype.card V ≤ (cliqueDouble G).cliqueNum`,
and has automorphism group isomorphic to `(G ≃g G)`. -/
theorem proposition_one [Fintype V] {G : SimpleGraph V} (hne : G ≠ ⊤) :
    (cliqueDouble G).Connected ∧ cliqueDouble G ≠ ⊤ ∧
      G.cliqueNum < (cliqueDouble G).cliqueNum ∧
      Fintype.card V ≤ (cliqueDouble G).cliqueNum ∧
      Nonempty ((cliqueDouble G ≃g cliqueDouble G) ≃* (G ≃g G)) :=
  ⟨cliqueDouble_connected hne, cliqueDouble_ne_top hne, cliqueNum_lt_cliqueNum_cliqueDouble hne,
    card_le_cliqueNum_cliqueDouble G, ⟨cliqueDoubleAutMulEquiv hne⟩⟩

end AutomorphismIso

/-! ### 4. Chromatic Number, Degree Bounds, and Genus Growth Under Iteration -/

section ChromaticAndGenusFromClique

private lemma natCast_le_chromaticNumber_of_cliqueNum {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (hk : k ≤ H.cliqueNum) : (k : ℕ∞) ≤ H.chromaticNumber :=
  (Nat.cast_le.mpr hk).trans H.cliqueNum_le_chromaticNumber

/-- Every vertex in `cliqueDouble G` has degree at least `1` via the perfect matching. -/
theorem cliqueDouble_degree_ge_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel (cliqueDouble G).Adj] (x : V ⊕ V) :
    1 ≤ (cliqueDouble G).degree x := by
  rw [← card_neighborFinset_eq_degree]
  rcases x with u | u
  · exact Finset.card_pos.mpr ⟨Sum.inr u, (mem_neighborFinset _ _ _).mpr rfl⟩
  · exact Finset.card_pos.mpr ⟨Sum.inl u, (mem_neighborFinset _ _ _).mpr rfl⟩

/-- If `2 ≤ Fintype.card V` and every vertex of `G` has degree at least `1`, then every vertex of
`cliqueDouble G` has degree at least `2`. -/
theorem cliqueDouble_degree_ge_two_of_one_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (cliqueDouble G).Adj]
    (hV : 2 ≤ Fintype.card V) (hdeg : ∀ v : V, 1 ≤ G.degree v) (x : V ⊕ V) :
    2 ≤ (cliqueDouble G).degree x := by
  classical
  rw [← card_neighborFinset_eq_degree]
  rcases x with u | u
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp
      ((card_neighborFinset_eq_degree G u).symm ▸ hdeg u)
    have hadj_w : (cliqueDouble G).Adj (Sum.inl u) (Sum.inl w) := (mem_neighborFinset G u w).mp hw
    have hadj_m : (cliqueDouble G).Adj (Sum.inl u) (Sum.inr u) := rfl
    let pair : Finset (V ⊕ V) := {(Sum.inl w : V ⊕ V), Sum.inr u}
    have hpair : pair ⊆ (cliqueDouble G).neighborFinset (Sum.inl u) := by
      intro z hz
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hadj_w
      · rw [Finset.mem_singleton.mp hz']
        exact hadj_m
    have hcard := Finset.card_le_card hpair
    dsimp only [pair] at hcard
    rw [Finset.card_pair (by simp)] at hcard
    exact hcard
  · obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hV u
    have hadj_m : (cliqueDouble G).Adj (Sum.inr u) (Sum.inl u) := rfl
    have hadj_w : (cliqueDouble G).Adj (Sum.inr u) (Sum.inr w) := hw.symm
    let pair : Finset (V ⊕ V) := {(Sum.inl u : V ⊕ V), Sum.inr w}
    have hpair : pair ⊆ (cliqueDouble G).neighborFinset (Sum.inr u) := by
      intro z hz
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hadj_m
      · rw [Finset.mem_singleton.mp hz']
        exact hadj_w
    have hcard := Finset.card_le_card hpair
    dsimp only [pair] at hcard
    rw [Finset.card_pair (by simp)] at hcard
    exact hcard

private lemma degree_eq_degree_of_fintype {V : Type*} (H : SimpleGraph V) (x : V)
    (h₁ h₂ : Fintype (H.neighborSet x)) :
    @SimpleGraph.degree V H x h₁ = @SimpleGraph.degree V H x h₂ := by
  cases Subsingleton.elim h₁ h₂
  rfl

/-- Every vertex in `iteratedCliqueDouble G t` has degree at least `2` (for any `[DecidableRel]`)
when `2 ≤ t` and `G ≠ ⊤`. -/
theorem iteratedCliqueDouble_degree_ge_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : G ≠ ⊤) {t : ℕ} (ht : 2 ≤ t)
    [DecidableRel (iteratedCliqueDouble G t).Adj] (x : iteratedCliqueDoubleVert V t) :
    2 ≤ (iteratedCliqueDouble G t).degree x := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  have hind : ∀ (n : ℕ) (x : iteratedCliqueDoubleVert V (n + 2)),
      ∀ [DecidableRel (iteratedCliqueDouble G (n + 2)).Adj],
        2 ≤ (iteratedCliqueDouble G (n + 2)).degree x := by
    intro n
    induction n with
    | zero =>
      intro y instd
      have hcard : 2 ≤ Fintype.card (V ⊕ V) := by
        have h2 := two_le_card_of_ne_top hne
        rw [Fintype.card_sum]
        omega
      have hdeg1 : ∀ v : V ⊕ V, 1 ≤ (cliqueDouble G).degree v :=
        fun v ↦ cliqueDouble_degree_ge_one G v
      have h2 := cliqueDouble_degree_ge_two_of_one_le hcard hdeg1 y
      exact h2.trans_eq (degree_eq_degree_of_fintype (cliqueDouble (cliqueDouble G)) y _ _)
    | succ n ih =>
      intro y instd
      have hcard : 2 ≤ Fintype.card (iteratedCliqueDoubleVert V (n + 2)) := by
        have h2 := two_le_card_of_ne_top hne
        rw [card_iteratedCliqueDoubleVert]
        have hpow : 1 ≤ 2 ^ (n + 2) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hdeg1 : ∀ v : iteratedCliqueDoubleVert V (n + 2),
          1 ≤ (iteratedCliqueDouble G (n + 2)).degree v :=
        fun v ↦ le_trans (by decide : 1 ≤ 2) (ih v)
      have h2 := cliqueDouble_degree_ge_two_of_one_le hcard hdeg1 y
      exact h2.trans_eq
        (degree_eq_degree_of_fintype (cliqueDouble (iteratedCliqueDouble G (n + 2))) y _ _)
  exact hind k x

/-- In `cliqueDouble G`, every right vertex `Sum.inr u` has degree at least `Fintype.card V`,
giving `(Fintype.card V) ^ 2 ≤ 2 * (cliqueDouble G).edgeSet.ncard`. -/
theorem card_edgeSet_cliqueDouble_ge {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V) ^ 2 ≤ 2 * (cliqueDouble G).edgeSet.ncard := by
  classical
  have hdeg_inr : ∀ u : V, Fintype.card V ≤ (cliqueDouble G).degree (Sum.inr u) := fun u ↦ by
    rw [← card_neighborFinset_eq_degree]
    let f : V → V ⊕ V := fun w ↦ if w = u then Sum.inl u else Sum.inr w
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      dsimp only [f] at hab
      by_cases ha : a = u <;> by_cases hb : b = u
      · rw [ha, hb]
      · simp [ha, hb] at hab
      · simp [ha, hb] at hab
      · simp only [ha, hb, ↓reduceIte, Sum.inr.injEq] at hab
        exact hab
    have hf_mem : ∀ w : V, f w ∈ (cliqueDouble G).neighborFinset (Sum.inr u) := fun w ↦ by
      rw [mem_neighborFinset]
      dsimp only [f]
      split_ifs with hw
      · subst hw; exact rfl
      · exact Ne.symm hw
    have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset V)) f
      (fun w _ ↦ hf_mem w) (fun a _ b _ h ↦ hf_inj h)
    rwa [Finset.card_univ] at hcard
  have hsum : (Fintype.card V) ^ 2 ≤
      ∑ u : V, (cliqueDouble G).degree (Sum.inr u) := by
    calc (Fintype.card V) ^ 2 = ∑ _u : V, Fintype.card V := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]
      _ ≤ ∑ u : V, (cliqueDouble G).degree (Sum.inr u) :=
          Finset.sum_le_sum fun u _ ↦ hdeg_inr u
  have hle_total : (∑ u : V, (cliqueDouble G).degree (Sum.inr u)) ≤
      ∑ x : V ⊕ V, (cliqueDouble G).degree x := by
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_left _ _
  rw [sum_degrees_eq_twice_card_edges] at hle_total
  have hncard : (cliqueDouble G).edgeFinset.card = (cliqueDouble G).edgeSet.ncard := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [hncard] at hle_total
  exact hsum.trans hle_total

/-- Unconditional quadratic edge bound on `iteratedCliqueDouble G (t + 1)`: letting
`m = 2 ^ t * Fintype.card V`, we have `Fintype.card = 2 * m` and `m ^ 2 ≤ 2 * edgeSet.ncard`. -/
theorem card_edgeSet_iteratedCliqueDouble_succ_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) (t : ℕ) :
    (2 ^ t * Fintype.card V) ^ 2 ≤
      2 * (iteratedCliqueDouble G (t + 1)).edgeSet.ncard := by
  have h := card_edgeSet_cliqueDouble_ge (iteratedCliqueDouble G t)
  rw [card_iteratedCliqueDoubleVert t] at h
  exact h

/-- Any closed 2-cell surface embedding `Φ` of a finite simple graph `H` whose minimum degree is
at least `2` satisfies the combinatorial Euler edge-genus bound
`|E(H)| + 6 ≤ 3 * |V| + 6 * Φ.genus` (valid for both orientable and nonorientable embeddings). -/
theorem card_edgeSet_add_six_le_of_surfaceEmbedding {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hdeg : ∀ v : V, 2 ≤ H.degree v)
    (Φ : H.SurfaceEmbedding.{_, 0}) :
    H.edgeSet.ncard + 6 ≤ 3 * Fintype.card V + 6 * Φ.genus := by
  have hsides : ∀ f : Φ.Face, 3 ≤ Φ.sides f := fun f ↦ by
    have hg := SimpleGraph.three_le_egirth (G := H)
    have hf := Φ.egirth_le_sides_of_two_le_degree hdeg f
    exact ENat.natCast_le_natCast.mp (hg.trans hf)
  have hface := Φ.mul_faceCard_le_two_mul_edgeCard hsides
  have hgeom := SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet H
  have hchi : Φ.eulerChar =
      (Fintype.card V : ℤ) - (H.edgeSet.ncard : ℤ) + (Nat.card Φ.Face : ℤ) := by
    rw [Φ.eulerChar_def, TauCeti.PolygonalComplex.eulerChar_def]
    change (Nat.card V : ℤ) - Nat.card H.toSerreGraph.GeomEdge + Nat.card Φ.Face = _
    rw [hgeom, Nat.card_eq_fintype_card]
  by_cases ho : Φ.IsOrientable
  · have h2 := Φ.eulerChar_eq_two_sub_two_mul_genus ho
    omega
  · have h1 := Φ.eulerChar_eq_two_sub_genus ho
    omega

/-- Combined Proposition 1 iteration for any finite non-complete simple graph `G`: for every
threshold `k : ℕ`, there exists `t : ℕ` such that `H = iteratedCliqueDouble G t` is connected,
non-complete, has clique number `≥ k`, chromatic number `≥ k`, minimum degree `≥ 2`,
`graphGenus ≥ k`, `orientableGenus ≥ k`, `nonorientableGenus ≥ k`, `Φ.genus ≥ k` for every
closed 2-cell surface embedding `Φ`, and automorphism group isomorphic to `(G ≃g G)`. -/
theorem exists_iteratedCliqueDouble_all_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : G ≠ ⊤) (k : ℕ) :
    ∃ t : ℕ,
      let H := iteratedCliqueDouble G t
      H.Connected ∧ H ≠ ⊤ ∧ k ≤ H.cliqueNum ∧ (k : ℕ∞) ≤ H.chromaticNumber ∧
        (∀ [DecidableRel H.Adj] (x : iteratedCliqueDoubleVert V t), 2 ≤ H.degree x) ∧
        k ≤ H.graphGenus ∧ (∀ Φ : H.SurfaceEmbedding.{_, 0}, k ≤ Φ.genus) ∧
        (k : ℕ∞) ≤ H.orientableGenus ∧ (k : ℕ∞) ≤ H.nonorientableGenus ∧
        Nonempty ((H ≃g H) ≃* (G ≃g G)) := by
  classical
  have hV2 : 2 ≤ Fintype.card V := two_le_card_of_ne_top hne
  let s : ℕ := max 2 (k + 13)
  have hs2 : 2 ≤ s := le_max_left _ _
  let t : ℕ := s + 1
  have ht_ge2 : 2 ≤ t := by omega
  have hpow_s_ge : s ≤ 2 ^ s := (Nat.lt_pow_self (by omega : 1 < 2)).le
  have hm_ge : 2 * k + 26 ≤ 2 ^ s * Fintype.card V := by
    have h1 : k + 13 ≤ s := le_max_right _ _
    nlinarith
  let m : ℕ := 2 ^ s * Fintype.card V
  have hH_conn_ne_aut : ∀ n : ℕ,
      (iteratedCliqueDouble G (n + 1)).Connected ∧
      iteratedCliqueDouble G (n + 1) ≠ ⊤ ∧
      Nonempty ((iteratedCliqueDouble G (n + 1) ≃g iteratedCliqueDouble G (n + 1)) ≃*
        (G ≃g G)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨cliqueDouble_connected hne, cliqueDouble_ne_top hne, ⟨cliqueDoubleAutMulEquiv hne⟩⟩
    | succ n ih =>
      obtain ⟨_, hne_prev, ⟨iso_prev⟩⟩ := ih
      exact ⟨cliqueDouble_connected hne_prev, cliqueDouble_ne_top hne_prev,
        ⟨(cliqueDoubleAutMulEquiv hne_prev).trans iso_prev⟩⟩
  obtain ⟨hconn, hne_top, haut⟩ := hH_conn_ne_aut s
  let H := iteratedCliqueDouble G t
  have hV_card : Fintype.card (iteratedCliqueDoubleVert V t) = 2 * m := by
    rw [card_iteratedCliqueDoubleVert]
    dsimp [t, m]
    ring
  have hclique : k ≤ H.cliqueNum := by
    have hle := card_le_cliqueNum_cliqueDouble (iteratedCliqueDouble G s)
    rw [card_iteratedCliqueDoubleVert] at hle
    change m ≤ H.cliqueNum at hle
    omega
  have hchrom : (k : ℕ∞) ≤ H.chromaticNumber :=
    natCast_le_chromaticNumber_of_cliqueNum hclique
  have hdeg : ∀ [DecidableRel H.Adj] x, 2 ≤ H.degree x :=
    fun x ↦ iteratedCliqueDouble_degree_ge_two hne ht_ge2 x
  have hedge : m ^ 2 ≤ 2 * H.edgeSet.ncard :=
    card_edgeSet_iteratedCliqueDouble_succ_ge G s
  have hedge_fin : m ^ 2 ≤ 2 * H.edgeFinset.card := by
    simpa only [← coe_edgeFinset, Set.ncard_coe_finset] using hedge
  have hquad : 12 * m + 12 * k ≤ m ^ 2 := by
    have h12 : 12 ≤ m := by omega
    have hmk : 12 * m + 12 * k ≤ m * m := by
      have hm_le : 12 + k ≤ m := by omega
      calc 12 * m + 12 * k ≤ (12 + k) * m := by nlinarith
        _ ≤ m * m := Nat.mul_le_mul_right m hm_le
    simpa [sq] using hmk
  have hgen_bound : ∀ e g : ℕ, m ^ 2 ≤ 2 * e → e + 6 ≤ 3 * (2 * m) + 6 * g → k ≤ g := by
    intro e g he hg
    nlinarith
  have hgraphGenus : k ≤ H.graphGenus := by
    apply hgen_bound H.edgeFinset.card H.graphGenus hedge_fin
    rw [← hV_card]
    exact card_edgeFinset_add_six_le_of_graphGenus H (by omega)
  have hsurf : ∀ Φ : H.SurfaceEmbedding.{_, 0}, k ≤ Φ.genus := fun Φ ↦ by
    apply hgen_bound H.edgeSet.ncard Φ.genus hedge
    rw [← hV_card]
    exact card_edgeSet_add_six_le_of_surfaceEmbedding (fun x ↦ hdeg x) Φ
  have horient : (k : ℕ∞) ≤ H.orientableGenus := by
    by_contra hlt
    push Not at hlt
    have hnt : H.orientableGenus ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne_top
    obtain ⟨g, hge⟩ := ENat.ne_top_iff_exists.mp hnt
    have hle : H.orientableGenus ≤ g := hge.symm.le
    obtain ⟨Φ, _, hΦ⟩ := (H.hasOrientableEmbedding_iff g).mp ((H.orientableGenus_le_iff g).mp hle)
    have hkg := hsurf Φ
    have hg_lt : g < k := ENat.natCast_lt_natCast.mp (hge.symm ▸ hlt)
    omega
  have hnonorient : (k : ℕ∞) ≤ H.nonorientableGenus := by
    by_contra hlt
    push Not at hlt
    have hnt : H.nonorientableGenus ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne_top
    obtain ⟨g, hge⟩ := ENat.ne_top_iff_exists.mp hnt
    have hle : H.nonorientableGenus ≤ g := hge.symm.le
    obtain ⟨Φ, _, hΦ⟩ := (H.hasNonorientableEmbedding_iff g).mp
      ((H.nonorientableGenus_le_iff g).mp hle)
    have hkg := hsurf Φ
    have hg_lt : g < k := ENat.natCast_lt_natCast.mp (hge.symm ▸ hlt)
    omega
  exact ⟨t, hconn, hne_top, hclique, hchrom, hdeg, hgraphGenus, hsurf, horient, hnonorient, haut⟩

end ChromaticAndGenusFromClique

end Papers.arxiv_2501_09779
