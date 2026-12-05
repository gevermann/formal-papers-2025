module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonwabile Mafunda, "Size of bipartite
   graphs with given diameter and connectivity constraints", arXiv:2509.01825,
   https://arxiv.org/abs/2509.01825. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01825.EdgeConnectivityBounds
public import Papers.arxiv_2509_01825.VertexConnectivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples for Source Discrepancies (`arXiv:2509.01825v1`)

This module provides compiling, `sorry`-free Lean 4 counterexamples on genuine `SimpleGraph`
instances (`SeqGraph X` and `completeBipartiteGraph (Fin 3) (Fin 3)`) verifying each of the
eleven source discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2509_01825.erratum1_seqGraph_121_not_diameter_critical`: `G((1, 2, 1)) ≅ C_4` is
  bipartite of diameter `2` (`n_0 = n_2 = 1`), yet adding the diagonal non-edge leaves diameter `2`
  and destroys bipartiteness (`Definition 3.1`, `Proposition 3.1`).
- `Papers.arxiv_2509_01825.erratum1_k33_bipartite_diameter_critical_not_seqGraph`:
  `K_{3,3}` is vacuously `IsBipartiteDiameterCritical` of diameter `2`, yet is not isomorphic to
  any `SeqGraph X` with `X 0 = X 2 = 1` (`Proposition 3.1`).
- `Papers.arxiv_2509_01825.erratum2_seqGraph_1222_last_layer_ne_one`: `G((1, 2, 2, 2))` is a
  `2`-vertex-connected and `2`-edge-connected bipartite graph of order `7` and diameter `3` whose
  distance degree sequence from `⟨0, ⟨0, _⟩⟩` has `n_3 = 2 ≠ 1` (`Proposition 3.4`,
  `Proposition 4.4`).
- `Papers.arxiv_2509_01825.erratum3_diam4_kappa3_exceeds_kappaExtremalSeq`: `G((1, 3, 6, 4, 1))`
  is a `3`-vertex-connected bipartite graph of order `15` and diameter `4` with `49` edges,
  strictly exceeding `m(G(X_{15,4}^{3})) = 48` (`Lemma 3.6`, `Theorem 3.7`).
- `Papers.arxiv_2509_01825.erratum4_lam2_even_d6_n12`: at `d = 6, n = 12, \lambda = 2`,
  `G(X_{12,6}^{2}) = G((1, 2, 1, 2, 3, 2, 1))` is `2`-edge-connected and bipartite of order `12`
  and diameter `6` with `20` edges, strictly exceeding the source's `2n - 3d - 4` formula value `8`
  (`Definition 4.1`, `Corollary 4.8`(d)).
- `Papers.arxiv_2509_01825.erratum5_lam4_even_d6_n20`: at `d = 6, n = 20, \lambda = 4`, the
  source's `(n - 2d - 20)/2` formula gives `-6 < 0`, whereas
  `G(X_{20,6}^{4}) = G((1, 4, 3, 2, 5, 4, 1))` is `4`-edge-connected and bipartite of order `20`
  and diameter `6` with `56` edges (`Definition 4.1`, `Lemma 4.6` Claim 9, `Corollary 4.8`(d)).
- `Papers.arxiv_2509_01825.erratum6_lam4_odd_d6_n21`: at `d = 6, n = 21, \lambda = 4`,
  `G(X_{21,6}^{4}) = G((1, 4, 3, 3, 5, 4, 1))` has `64` edges, strictly exceeding the source's
  `3(n - 1) - 2d + (n - 2d - 3)(n - 2d + 1)/4` formula value `63` (`Corollary 4.8`(d)).
- `Papers.arxiv_2509_01825.erratum7_lam4_d6_n18`: at `d = 6, n = 18, \lambda = 4`,
  `G(X_{18,6}^{4}) = G((1, 4, 3, 2, 3, 4, 1))` has `44` edges, strictly exceeding the source's
  `2(2d + 9) = 42` (`Corollary 4.8`(d)).
- `Papers.arxiv_2509_01825.erratum8_diam4_lam3_n15_odd`: at `d = 4, \lambda = 3, n = 15`,
  `(n - \lambda - 1) = 11` is odd (`1 + 3 + (15 - 3)/2 + (15 - 3 - 1)/2 + 1 = 16 ≠ 15`), whereas
  `G((1, 3, 6, 4, 1))` is `3`-edge-connected and bipartite of order `15`, diameter `4`, and size
  `49` (`Theorem 4.5`(b)).
- `Papers.arxiv_2509_01825.erratum9_diam5_lam2_n10_n9`: at `d = 5, \lambda = 2`,
  `G((1, 2, 2, 2, 2, 1))` (`n = 10`) has `16 < 36` edges and `G((1, 2, 1, 2, 2, 1))` (`n = 9`) has
  `12 < 30` edges (`Corollary 4.8`(c)).
- `Papers.arxiv_2509_01825.erratum10_lam3_d9_n26_interior_one`: at `\lambda = 3, d = 9, n = 26`,
  `G((1, 3, 2, 4, 5, 3, 1, 3, 3, 1))` is `3`-edge-connected and bipartite of order `26` and
  diameter `9` with `70` edges and interior layer `X 6 = 1`, refuting `Lemma 4.6` Claims 3–4
  (`n_i ≥ 2` for `0 < i < d` from `(B1)`–`(B6)` alone).
- `Papers.arxiv_2509_01825.erratum11_lam4_d6_n20_exceeds_lambdaExtremalSeq`: at
  `\lambda = 4, d = 6, n = 20`, `G((1, 4, 3, 3, 4, 4, 1))` is `4`-edge-connected and bipartite of
  order `20` and diameter `6` with `57` edges, strictly exceeding `m(G(X_{20,6}^{4})) = 56`
  (`Lemma 4.6` Claim 9, `Theorem 4.7`, `Corollary 4.8`(d)).
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-! ### Erratum 1: `Definition 3.1` & `Proposition 3.1` (`d = 2`) -/

/-- **Erratum 1(a)** (`Definition 3.1` & `Proposition 3.1`, Section 3): `G((1, 2, 1)) ≅ C_4` is
bipartite of diameter `2` with `n_0 = n_2 = 1`, yet adding the diagonal non-edge between the two
middle-layer vertices produces a graph of diameter `2` (`¬ (G + e).diam < 2`) that is not
bipartite. -/
theorem erratum1_seqGraph_121_not_diameter_critical :
    let X : Fin 3 → ℕ := ![1, 2, 1]
    let G := SeqGraph X
    let u : SeqVert X := ⟨⟨1, by omega⟩, ⟨0, by simp [X]⟩⟩
    let v : SeqVert X := ⟨⟨1, by omega⟩, ⟨1, by simp [X]⟩⟩
    G.IsBipartite ∧ G.diam = 2 ∧ u ≠ v ∧ ¬ G.Adj u v ∧
      ¬ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsBipartite ∧
      ¬ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).diam < 2 := by
  intro X G u v
  have hpos : ∀ i : Fin 3, 0 < X i := by intro i; fin_cases i <;> simp [X]
  refine ⟨isBipartite_seqGraph X, diam_seqGraph (by omega) hpos, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg (fun x : SeqVert X ↦ x.2.val) h; simp [u, v] at this
  · simp [G, u, v]
  · intro hbip
    obtain ⟨c, hc⟩ := hbip
    let w : SeqVert X := ⟨⟨0, by omega⟩, ⟨0, by simp [X]⟩⟩
    have huw : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u w :=
      Or.inl (by simp [G, u, w])
    have hvw : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj v w :=
      Or.inl (by simp [G, v, w])
    have huv : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v := by
      right; simp [SimpleGraph.fromEdgeSet, u, v]
    have h1 := hc huw
    have h2 := hc hvw
    have h3 := hc huv
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
      rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hfin2 (c u) with h1' | h1' <;> rcases hfin2 (c v) with h2' | h2' <;>
      rcases hfin2 (c w) with h3' | h3' <;> simp_all
  · intro hlt
    let w0 : SeqVert X := ⟨⟨0, by omega⟩, ⟨0, by simp [X]⟩⟩
    let w2 : SeqVert X := ⟨⟨2, by omega⟩, ⟨0, by simp [X]⟩⟩
    let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    change G'.diam < 2 at hlt
    have hediam_le2 : G'.ediam ≤ 2 :=
      iSup₂_le fun x y ↦
        (SimpleGraph.edist_anti le_sup_left).trans
          (SimpleGraph.edist_le_ediam.trans_eq (ediam_seqGraph (by omega) hpos))
    have hne02 : w0 ≠ w2 := by
      intro h; have := congrArg (fun x : SeqVert X ↦ x.1.val) h; simp [w0, w2] at this
    have hadj02 : ¬ G'.Adj w0 w2 := by
      simp [G', G, SimpleGraph.fromEdgeSet, w0, w2, u, v]
    have hdist0 : G'.edist w0 w2 ≠ 0 := by simp [SimpleGraph.edist_eq_zero_iff, hne02]
    have hdist1 : G'.edist w0 w2 ≠ 1 := by
      rw [ne_eq, SimpleGraph.edist_eq_one_iff_adj]; exact hadj02
    have hle : G'.edist w0 w2 ≤ 1 := by
      have hd_le := SimpleGraph.edist_le_ediam (G := G') (u := w0) (v := w2)
      have hdiam_eq : G'.diam = G'.ediam.toNat := rfl
      have hfin : G'.ediam ≠ ⊤ := fun htop ↦ by rw [htop] at hediam_le2; simp at hediam_le2
      rcases ENat.ne_top_iff_exists.mp hfin with ⟨k, hk⟩
      rw [hdiam_eq, ← hk] at hlt; simp at hlt
      rw [← hk] at hd_le
      exact le_trans hd_le (by exact_mod_cast (by omega : k ≤ 1))
    have hfin_w : G'.edist w0 w2 ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle (by decide))
    rcases ENat.ne_top_iff_exists.mp hfin_w with ⟨m, hm⟩
    rw [← hm] at hle hdist0 hdist1
    norm_cast at hle hdist0 hdist1; omega

/-- **Erratum 1(b)** (`Proposition 3.1`, Section 3): Even under the intended bipartite-preserving
criticality (`IsBipartiteDiameterCritical`), `K_{3,3}` (`completeBipartiteGraph (Fin 3) (Fin 3)`)
is bipartite of diameter `2` and `IsBipartiteDiameterCritical` (vacuously, as every non-edge joins
two vertices in the same part and destroys bipartiteness), yet is not isomorphic to any
`SeqGraph X` with `X 0 = 1` and `X 2 = 1`. -/
theorem erratum1_k33_bipartite_diameter_critical_not_seqGraph :
    let K33 := completeBipartiteGraph (Fin 3) (Fin 3)
    K33.IsBipartite ∧ K33.diam = 2 ∧ IsBipartiteDiameterCritical K33 ∧
      ¬ ∃ (X : Fin 3 → ℕ) (f : (Fin 3 ⊕ Fin 3) ≃ SeqVert X),
        X 0 = 1 ∧ X 2 = 1 ∧ ∀ u v, K33.Adj u v ↔ (SeqGraph X).Adj (f u) (f v) := by
  intro K33
  have hbip : K33.IsBipartite := ⟨fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr _ => 1, by
    intro u v huv; cases u <;> cases v <;> simp [K33, completeBipartiteGraph] at huv ⊢⟩
  have hdiam : K33.diam = 2 := by
    have hadj : ∀ (a b : Fin 3), K33.Adj (Sum.inl a) (Sum.inr b) := fun a b ↦ by
      simp [K33, completeBipartiteGraph]
    have hediam2 : K33.ediam = 2 := by
      apply le_antisymm
      · refine iSup₂_le fun u v ↦ ?_
        cases u with
        | inl a =>
          cases v with
          | inl b =>
            by_cases hab : a = b
            · subst hab; simp
            · calc K33.edist (Sum.inl a) (Sum.inl b)
                _ ≤ K33.edist (Sum.inl a) (Sum.inr 0) + K33.edist (Sum.inr 0) (Sum.inl b) :=
                    SimpleGraph.edist_triangle
                _ = 1 + 1 := by
                    rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hadj a 0),
                      SimpleGraph.edist_eq_one_iff_adj.mpr (hadj b 0).symm]
                _ = 2 := rfl
          | inr b =>
            calc K33.edist (Sum.inl a) (Sum.inr b) = 1 :=
                SimpleGraph.edist_eq_one_iff_adj.mpr (hadj a b)
              _ ≤ 2 := by decide
        | inr a =>
          cases v with
          | inl b =>
            calc K33.edist (Sum.inr a) (Sum.inl b) = 1 :=
                SimpleGraph.edist_eq_one_iff_adj.mpr (hadj b a).symm
              _ ≤ 2 := by decide
          | inr b =>
            by_cases hab : a = b
            · subst hab; simp
            · calc K33.edist (Sum.inr a) (Sum.inr b)
                _ ≤ K33.edist (Sum.inr a) (Sum.inl 0) + K33.edist (Sum.inl 0) (Sum.inr b) :=
                    SimpleGraph.edist_triangle
                _ = 1 + 1 := by
                    rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hadj 0 a).symm,
                      SimpleGraph.edist_eq_one_iff_adj.mpr (hadj 0 b)]
                _ = 2 := rfl
      · have hne : (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin 3) ≠ Sum.inl 1 := by decide
        have hadj' : ¬ K33.Adj (Sum.inl 0) (Sum.inl 1) := by simp [K33, completeBipartiteGraph]
        have h0 : K33.edist (Sum.inl 0) (Sum.inl 1) ≠ 0 := by
          simp [SimpleGraph.edist_eq_zero_iff, hne]
        have h1 : K33.edist (Sum.inl 0) (Sum.inl 1) ≠ 1 := by
          rw [ne_eq, SimpleGraph.edist_eq_one_iff_adj]; exact hadj'
        have hle2 : K33.edist (Sum.inl 0) (Sum.inl 1) ≤ 2 := by
          calc K33.edist (Sum.inl 0) (Sum.inl 1)
            _ ≤ K33.edist (Sum.inl 0) (Sum.inr 0) + K33.edist (Sum.inr 0) (Sum.inl 1) :=
                SimpleGraph.edist_triangle
            _ = 1 + 1 := by
                rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hadj 0 0),
                  SimpleGraph.edist_eq_one_iff_adj.mpr (hadj 1 0).symm]
            _ = 2 := rfl
        have hfin : K33.edist (Sum.inl 0) (Sum.inl 1) ≠ ⊤ := by
          intro htop; rw [htop] at hle2; simp at hle2
        have hle := SimpleGraph.edist_le_ediam (G := K33) (u := Sum.inl 0) (v := Sum.inl 1)
        rcases ENat.ne_top_iff_exists.mp hfin with ⟨m, hm⟩
        rw [← hm] at h0 h1
        norm_cast at h0 h1
        have hm2 : (2 : ℕ∞) ≤ K33.edist (Sum.inl 0) (Sum.inl 1) := by
          rw [← hm]; exact_mod_cast (by omega : 2 ≤ m)
        exact hm2.trans hle
    change K33.ediam.toNat = 2
    rw [hediam2]; rfl
  refine ⟨hbip, hdiam, ?_, ?_⟩
  · intro u v huv hnonedge hbip'
    exfalso
    obtain ⟨c, hc⟩ := hbip'
    have huv' : (K33 ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v := by
      right; simp [SimpleGraph.fromEdgeSet, huv]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
      rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    cases u with
    | inl a =>
      cases v with
      | inl b =>
        have h1 : (K33 ⊔ SimpleGraph.fromEdgeSet {s(Sum.inl a, Sum.inl b)}).Adj
            (Sum.inl a) (Sum.inr 0) :=
          Or.inl (by simp [K33, completeBipartiteGraph])
        have h2 : (K33 ⊔ SimpleGraph.fromEdgeSet {s(Sum.inl a, Sum.inl b)}).Adj
            (Sum.inl b) (Sum.inr 0) :=
          Or.inl (by simp [K33, completeBipartiteGraph])
        have c1 := hc h1; have c2 := hc h2; have c3 := hc huv'
        rcases hfin2 (c (Sum.inl a)) with h1' | h1' <;>
          rcases hfin2 (c (Sum.inl b)) with h2' | h2' <;>
          rcases hfin2 (c (Sum.inr 0)) with h3' | h3' <;> simp_all
      | inr b => exact hnonedge (by simp [K33, completeBipartiteGraph])
    | inr a =>
      cases v with
      | inl b => exact hnonedge (by simp [K33, completeBipartiteGraph])
      | inr b =>
        have h1 : (K33 ⊔ SimpleGraph.fromEdgeSet {s(Sum.inr a, Sum.inr b)}).Adj
            (Sum.inl 0) (Sum.inr a) :=
          Or.inl (by simp [K33, completeBipartiteGraph])
        have h2 : (K33 ⊔ SimpleGraph.fromEdgeSet {s(Sum.inr a, Sum.inr b)}).Adj
            (Sum.inl 0) (Sum.inr b) :=
          Or.inl (by simp [K33, completeBipartiteGraph])
        have c1 := hc h1; have c2 := hc h2; have c3 := hc huv'
        rcases hfin2 (c (Sum.inr a)) with h1' | h1' <;>
          rcases hfin2 (c (Sum.inr b)) with h2' | h2' <;>
          rcases hfin2 (c (Sum.inl 0)) with h3' | h3' <;> simp_all
  · rintro ⟨X, f, hx0, hx2, hiso⟩
    have hcard : Fintype.card (SeqVert X) = 6 := by
      rw [← Fintype.card_congr f]; simp
    rw [card_seqVert, Fin.sum_univ_three, hx0, hx2] at hcard
    have hx1 : X 1 = 4 := by omega
    let v0 : SeqVert X := ⟨0, ⟨0, by omega⟩⟩
    have hadj_seq : ∀ j : Fin (X 1), K33.Adj (f.symm v0) (f.symm ⟨1, j⟩) := by
      intro j
      rw [hiso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      left; simp [v0]
    let g : Fin (X 1) → Fin 3 := fun j ↦
      match f.symm ⟨1, j⟩ with
      | Sum.inl a => a
      | Sum.inr b => b
    have hg_inj : Function.Injective g := by
      intro j1 j2 h
      have h1 := hadj_seq j1
      have h2 := hadj_seq j2
      cases hv : f.symm v0 with
      | inl a =>
        rw [hv] at h1 h2
        cases hj1 : f.symm ⟨1, j1⟩ with
        | inl a1 => rw [hj1] at h1; simp [K33, completeBipartiteGraph] at h1
        | inr b1 =>
          cases hj2 : f.symm ⟨1, j2⟩ with
          | inl a2 => rw [hj2] at h2; simp [K33, completeBipartiteGraph] at h2
          | inr b2 =>
            have hb : b1 = b2 := by dsimp [g] at h; rw [hj1, hj2] at h; exact h
            have hseq : (⟨1, j1⟩ : SeqVert X) = ⟨1, j2⟩ :=
              f.symm.injective (hj1.trans ((congrArg Sum.inr hb).trans hj2.symm))
            exact eq_of_heq (Sigma.mk.inj_iff.mp hseq).2
      | inr b =>
        rw [hv] at h1 h2
        cases hj1 : f.symm ⟨1, j1⟩ with
        | inr b1 => rw [hj1] at h1; simp [K33, completeBipartiteGraph] at h1
        | inl a1 =>
          cases hj2 : f.symm ⟨1, j2⟩ with
          | inr b2 => rw [hj2] at h2; simp [K33, completeBipartiteGraph] at h2
          | inl a2 =>
            have ha : a1 = a2 := by dsimp [g] at h; rw [hj1, hj2] at h; exact h
            have hseq : (⟨1, j1⟩ : SeqVert X) = ⟨1, j2⟩ :=
              f.symm.injective (hj1.trans ((congrArg Sum.inl ha).trans hj2.symm))
            exact eq_of_heq (Sigma.mk.inj_iff.mp hseq).2
    have hle3 := Fintype.card_le_of_injective g hg_inj
    simp [hx1] at hle3

/-! ### Erratum 2: `Proposition 3.4` & `Proposition 4.4` (`n_d ≠ 1`) -/

/-- **Erratum 2** (`Proposition 3.4` & `Proposition 4.4`, Sections 4–5): `G((1, 2, 2, 2))` is a
`2`-vertex-connected and `2`-edge-connected bipartite graph of order `7` and diameter `3` whose
distance degree sequence from `⟨0, ⟨0, _⟩⟩` has `n_3 = 2 ≠ 1`. -/
theorem erratum2_seqGraph_1222_last_layer_ne_one :
    let X : Fin 4 → ℕ := ![1, 2, 2, 2]
    Fintype.card (SeqVert X) = 7 ∧
      (SeqGraph X).IsBipartite ∧
      (SeqGraph X).diam = 3 ∧
      (SeqGraph X).IsVertexConnected 2 ∧
      (SeqGraph X).IsEdgeConnected 2 ∧
      distDegreeSeq (SeqGraph X) ⟨0, ⟨0, by simp [X]⟩⟩ 3 ⟨3, by omega⟩ = 2 := by
  intro X
  have hpos : ∀ i : Fin 4, 0 < X i := by intro i; fin_cases i <;> simp [X]
  have hA4 : ∀ i : Fin 4, 0 < i.val → i.val < 3 → 2 ≤ X i := by
    intro i hi0 hi3; fin_cases i <;> simp [X] at hi0 hi3 ⊢
  have hB4 : ∀ i : Fin 3, 2 ≤ X i.castSucc * X i.succ := by intro i; fin_cases i <;> simp [X]
  have hB5 : ∀ i : Fin 4, 2 ≤ seqPrev X i + seqNext X i := by
    intro i; fin_cases i <;> simp [seqPrev_def, seqNext_def, X]
  refine ⟨?_, isBipartite_seqGraph X, diam_seqGraph (by omega) hpos,
    isVertexConnected_seqGraph (by omega) hpos hA4,
    isEdgeConnected_seqGraph hpos hB4 hB5, ?_⟩
  · rw [card_seqVert, Fin.sum_univ_four]; simp [X]
  · rw [distDegreeSeq_apply, distLayer_def]
    let u0 : SeqVert X := ⟨0, ⟨0, by simp [X]⟩⟩
    have hmem : ∀ w : SeqVert X,
        (SeqGraph X).dist u0 w = 3 ↔ w.1 = ⟨3, by omega⟩ := by
      intro w
      rcases w with ⟨layer, idx⟩
      by_cases hl : layer.val = 0
      · have : layer = 0 := Fin.ext hl; subst this
        have hid0 : idx = ⟨0, by simp [X]⟩ :=
          Fin.ext (by have := idx.isLt; simp [X] at this; omega)
        subst hid0; simp [u0]
      · have hne : u0.1 ≠ layer := by
          intro h; exact hl (congrArg Fin.val h).symm
        have hed := edist_seqGraph_of_ne_layer (X := X) hpos (u := u0) (v := ⟨layer, idx⟩) hne
        have hdist : (SeqGraph X).dist u0 ⟨layer, idx⟩ = layer.val := by
          unfold SimpleGraph.dist; rw [hed]; simp
        rw [hdist, Fin.ext_iff]
    have hcard : #{w : SeqVert X | (SeqGraph X).dist u0 w = 3} =
        #{w : SeqVert X | w.1 = ⟨3, by omega⟩} := by
      congr 1; ext w; simp [hmem]
    rw [hcard]
    have heq : Finset.univ.filter (fun w : SeqVert X ↦ w.1 = ⟨3, by omega⟩) =
        Finset.univ.image (fun j : Fin (X ⟨3, by omega⟩) ↦ (⟨⟨3, by omega⟩, j⟩ : SeqVert X)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨h ▸ w.2, Sigma.ext h.symm (by simp)⟩
      · rintro ⟨j, rfl⟩; rfl
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h), Finset.card_fin]
    simp [X]

/-! ### Erratum 3: `Lemma 3.6` & `Theorem 3.7` at `d = 4` (`n = 15, \kappa = 3`) -/

/-- **Erratum 3** (`Lemma 3.6` & `Theorem 3.7`, Section 4): `G((1, 3, 6, 4, 1))` is a
`3`-vertex-connected bipartite graph of order `15` and diameter `4` with `49` edges, strictly
exceeding `m(G(X_{15,4}^{3})) = 48` (where `49 = (15 - 1)^2 / 4` matches our repaired `d = 4`
bound `diam_four_vertex_connected_le`). -/
theorem erratum3_diam4_kappa3_exceeds_kappaExtremalSeq :
    let X : Fin 5 → ℕ := ![1, 3, 6, 4, 1]
    Fintype.card (SeqVert X) = 15 ∧
      (SeqGraph X).IsBipartite ∧
      (SeqGraph X).diam = 4 ∧
      (SeqGraph X).IsVertexConnected 3 ∧
      #(SeqGraph X).edgeFinset = 49 ∧
      #(SeqGraph (kappaExtremalSeq 15 4 3)).edgeFinset = 48 := by
  intro X
  have hpos : ∀ i : Fin 5, 0 < X i := by intro i; fin_cases i <;> simp [X]
  have hA4 : ∀ i : Fin 5, 0 < i.val → i.val < 4 → 3 ≤ X i := by
    intro i hi0 hi4; fin_cases i <;> simp [X] at hi0 hi4 ⊢
  refine ⟨?_, isBipartite_seqGraph X, diam_seqGraph (by omega) hpos,
    isVertexConnected_seqGraph (by omega) hpos hA4, ?_, ?_⟩
  · rw [card_seqVert, Fin.sum_univ_five]; simp [X]
  · rw [card_edgeFinset_seqGraph, seqF_def, Fin.sum_univ_four]; simp [X]
  · rw [card_edgeFinset_seqGraph]; decide

/-! ### Errata 4–7: `Definition 4.1`, `Lemma 4.6` Claim 9, & `Corollary 4.8`(d) (`d \ge 6`) -/

/-- **Erratum 4** (`Definition 4.1` & `Corollary 4.8`(d), Section 5): at `d = 6, n = 12,
\lambda = 2`, `G(X_{12,6}^{2}) = G((1, 2, 1, 2, 3, 2, 1))` is `2`-edge-connected and bipartite of
order `12` and diameter `6` with `20` edges, whereas the source's `2n - 3d - 4` formula yields
`8`. -/
theorem erratum4_lam2_even_d6_n12 :
    let X := lambdaExtremalSeq 12 6 2
    Fintype.card (SeqVert X) = 12 ∧
      (SeqGraph X).IsBipartite ∧
      (SeqGraph X).diam = 6 ∧
      (SeqGraph X).IsEdgeConnected 2 ∧
      #(SeqGraph X).edgeFinset = 20 ∧
      2 * (6 - 3) + (2 * 12 - 3 * 6 - 4) / 4 + 2 * ((2 * 12 - 3 * 6 - 4 + 3) / 4) +
        ((2 * 12 - 3 * 6 - 4) / 4) * ((2 * 12 - 3 * 6 - 4 + 3) / 4) = 8 := by
  have hadm : EdgeExtremalAdmissible 12 6 2 :=
    ⟨le_rfl, Or.inl ⟨rfl, Or.inr ⟨⟨3, rfl⟩, by omega⟩⟩⟩
  have hreal := seqGraph_lambdaExtremalSeq_realizes hadm
  refine ⟨hreal.1, hreal.2.1, hreal.2.2.1, hreal.2.2.2, ?_, rfl⟩
  rw [card_edgeFinset_seqGraph, seqF_lambdaExtremalSeq hadm]
  have hodd6 : ¬ Odd 6 := Nat.not_odd_iff_even.mpr ⟨3, rfl⟩
  simp [hodd6]

/-- **Erratum 5** (`Definition 4.1`, `Lemma 4.6` Claim 9, & `Corollary 4.8`(d), Section 5): at
`d = 6, n = 20, \lambda = 4`, `n - 2d - 20 = -12 < 0` in $\mathbb{Z}$ and the source's
`Corollary 4.8`(d) formula evaluates to `0 ≠ 56`, whereas
`G(X_{20,6}^{4}) = G((1, 4, 3, 2, 5, 4, 1))` is `4`-edge-connected and bipartite of order `20` and
diameter `6` with `56` edges. -/
theorem erratum5_lam4_even_d6_n20 :
    let X := lambdaExtremalSeq 20 6 4
    Fintype.card (SeqVert X) = 20 ∧
      (SeqGraph X).IsBipartite ∧
      (SeqGraph X).diam = 6 ∧
      (SeqGraph X).IsEdgeConnected 4 ∧
      #(SeqGraph X).edgeFinset = 56 ∧
      (20 : ℤ) - 2 * 6 - 20 = -12 ∧
      (3 * ((20 : ℤ) - 6) - 2 * 6) +
        (((20 : ℤ) - 2 * 6 - 20) * ((20 : ℤ) - 2 * 6 + 2)) / 4 = 0 ∧
      (0 : ℤ) ≠ 56 := by
  have hreal := seqGraph_lambdaExtremalSeq_realizes (n := 20) (d := 6) (lam := 4)
    ⟨le_rfl, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩
  refine ⟨hreal.1, hreal.2.1, hreal.2.2.1, hreal.2.2.2, ?_, rfl, rfl, by decide⟩
  rw [card_edgeFinset_seqGraph, seqF_lambdaExtremalSeq ⟨le_rfl, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩]
  simp [show ¬ Odd 20 by decide]

/-- **Erratum 6** (`Corollary 4.8`(d), Section 5): at `d = 6, n = 21, \lambda = 4`,
`G(X_{21,6}^{4}) = G((1, 4, 3, 3, 5, 4, 1))` is `4`-edge-connected and bipartite of order `21` and
diameter `6` with `64` edges, strictly exceeding the source's `d ≥ 7` formula value `63`. -/
theorem erratum6_lam4_odd_d6_n21 :
    let X := lambdaExtremalSeq 21 6 4
    Fintype.card (SeqVert X) = 21 ∧
      (SeqGraph X).IsBipartite ∧
      (SeqGraph X).diam = 6 ∧
      (SeqGraph X).IsEdgeConnected 4 ∧
      #(SeqGraph X).edgeFinset = 64 ∧
      3 * (21 - 1) - 2 * 6 + ((21 - 2 * 6 - 3) * (21 - 2 * 6 + 1)) / 4 = 63 := by
  have hreal := seqGraph_lambdaExtremalSeq_realizes (n := 21) (d := 6) (lam := 4)
    ⟨le_rfl, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩
  refine ⟨hreal.1, hreal.2.1, hreal.2.2.1, hreal.2.2.2, ?_, rfl⟩
  rw [card_edgeFinset_seqGraph, seqF_lambdaExtremalSeq ⟨le_rfl, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩]
  simp [show Odd 21 by decide]

/-- **Erratum 7** (`Corollary 4.8`(d), Section 5): at `d = 6, n = 18, \lambda = 4` (`n = 2d + 6`),
`G(X_{18,6}^{4}) = G((1, 4, 3, 2, 3, 4, 1))` is `4`-edge-connected and bipartite of order `18` and
diameter `6` with `44` edges, strictly exceeding the source's `2(2d + 9) = 42`. -/
theorem erratum7_lam4_d6_n18 :
    let X := lambdaExtremalSeq 18 6 4
    Fintype.card (SeqVert X) = 18 ∧
      (SeqGraph X).IsBipartite ∧
      (SeqGraph X).diam = 6 ∧
      (SeqGraph X).IsEdgeConnected 4 ∧
      #(SeqGraph X).edgeFinset = 44 ∧
      2 * (2 * 6 + 9) = 42 := by
  have hreal := seqGraph_lambdaExtremalSeq_realizes (n := 18) (d := 6) (lam := 4)
    ⟨le_rfl, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩
  refine ⟨hreal.1, hreal.2.1, hreal.2.2.1, hreal.2.2.2, ?_, rfl⟩
  rw [card_edgeFinset_seqGraph, seqF_lambdaExtremalSeq ⟨le_rfl, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩]
  simp

/-! ### Erratum 8: `Theorem 4.5`(b) (`d = 4`, odd `n \ge 4\lambda + 2`) -/

/-- **Erratum 8** (`Theorem 4.5`(b), Section 5): at `d = 4, \lambda = 3, n = 15`,
`(n - \lambda - 1) = 11` is odd (`1 + 3 + (15 - 3)/2 + (15 - 3 - 1)/2 + 1 = 16 ≠ 15`), whereas the
repaired sequence `![1, 3, 6, 4, 1]` has order `15` and realizes a `3`-edge-connected bipartite
graph of diameter `4` and size `(15 - 1)^2 / 4 = 49`. -/
theorem erratum8_diam4_lam3_n15_odd :
    let X : Fin 5 → ℕ := ![1, 3, 6, 4, 1]
    Odd (15 - 3 - 1) ∧
      1 + 3 + (15 - 3) / 2 + (15 - 3 - 1) / 2 + 1 = 16 ∧
      Fintype.card (SeqVert X) = 15 ∧
      (SeqGraph X).IsBipartite ∧
      (SeqGraph X).diam = 4 ∧
      (SeqGraph X).IsEdgeConnected 3 ∧
      #(SeqGraph X).edgeFinset = 49 := by
  intro X
  have hpos : ∀ i : Fin 5, 0 < X i := by intro i; fin_cases i <;> simp [X]
  have hB4 : ∀ i : Fin 4, 3 ≤ X i.castSucc * X i.succ := by intro i; fin_cases i <;> simp [X]
  have hB5 : ∀ i : Fin 5, 3 ≤ seqPrev X i + seqNext X i := by
    intro i; fin_cases i <;> simp [seqPrev_def, seqNext_def, X]
  refine ⟨⟨5, rfl⟩, rfl, ?_, isBipartite_seqGraph X, diam_seqGraph (by omega) hpos,
    isEdgeConnected_seqGraph hpos hB4 hB5, ?_⟩
  · rw [card_seqVert, Fin.sum_univ_five]; simp [X]
  · rw [card_edgeFinset_seqGraph, seqF_def, Fin.sum_univ_four]; simp [X]

/-! ### Erratum 9: `Corollary 4.8`(c) (`d = 5`, `\lambda \in \{2, 3, 4\}`) -/

/-- **Erratum 9** (`Corollary 4.8`(c), Section 5): at `d = 5, \lambda = 2`,
`G((1, 2, 2, 2, 2, 1))` (`n = 10` even) is `2`-edge-connected and bipartite of diameter `5` with
`16` edges (`(10 - 2)^2 / 4 = 16 < 36 = (10 + 2)^2 / 4`), and `G((1, 2, 1, 2, 2, 1))` (`n = 9` odd)
is `2`-edge-connected and bipartite of diameter `5` with `12` edges
(`(9 - 1)(9 - 3)/4 = 12 < 30 = (9 + 7)(9 - 3)/4 + 6`). -/
theorem erratum9_diam5_lam2_n10_n9 :
    let X10 : Fin 6 → ℕ := ![1, 2, 2, 2, 2, 1]
    let X9 : Fin 6 → ℕ := ![1, 2, 1, 2, 2, 1]
    Fintype.card (SeqVert X10) = 10 ∧
      (SeqGraph X10).IsBipartite ∧
      (SeqGraph X10).diam = 5 ∧
      (SeqGraph X10).IsEdgeConnected 2 ∧
      #(SeqGraph X10).edgeFinset = 16 ∧
      (10 + 2) ^ 2 / 4 = 36 ∧
    Fintype.card (SeqVert X9) = 9 ∧
      (SeqGraph X9).IsBipartite ∧
      (SeqGraph X9).diam = 5 ∧
      (SeqGraph X9).IsEdgeConnected 2 ∧
      #(SeqGraph X9).edgeFinset = 12 ∧
      (9 + 7) * (9 - 3) / 4 + 6 = 30 := by
  intro X10 X9
  have hpos10 : ∀ i : Fin 6, 0 < X10 i := by intro i; fin_cases i <;> simp [X10]
  have hB4_10 : ∀ i : Fin 5, 2 ≤ X10 i.castSucc * X10 i.succ :=
    by intro i; fin_cases i <;> simp [X10]
  have hB5_10 : ∀ i : Fin 6, 2 ≤ seqPrev X10 i + seqNext X10 i := by
    intro i; fin_cases i <;> simp [seqPrev_def, seqNext_def, X10]
  have hpos9 : ∀ i : Fin 6, 0 < X9 i := by intro i; fin_cases i <;> simp [X9]
  have hB4_9 : ∀ i : Fin 5, 2 ≤ X9 i.castSucc * X9 i.succ := by intro i; fin_cases i <;> simp [X9]
  have hB5_9 : ∀ i : Fin 6, 2 ≤ seqPrev X9 i + seqNext X9 i := by
    intro i; fin_cases i <;> simp [seqPrev_def, seqNext_def, X9]
  refine ⟨?_, isBipartite_seqGraph X10, diam_seqGraph (by omega) hpos10,
    isEdgeConnected_seqGraph hpos10 hB4_10 hB5_10, ?_, rfl,
    ?_, isBipartite_seqGraph X9, diam_seqGraph (by omega) hpos9,
    isEdgeConnected_seqGraph hpos9 hB4_9 hB5_9, ?_, rfl⟩
  · rw [card_seqVert, Fin.sum_univ_six]; simp [X10]
  · rw [card_edgeFinset_seqGraph, seqF_def, Fin.sum_univ_five]; simp [X10]
  · rw [card_seqVert, Fin.sum_univ_six]; simp [X9]
  · rw [card_edgeFinset_seqGraph, seqF_def, Fin.sum_univ_five]; simp [X9]

/-! ### Erratum 10: `Lemma 4.6` Claims 3–4
  (`\lambda \in \{3, 4\}`, `d \ge 9`, interior `n_i = 1`) -/

/-- **Erratum 10** (`Lemma 4.6` Claims 3–4, Section 5): at `\lambda = 3`, `d = 9`, `n = 26`, the
sequence `X = ![1, 3, 2, 4, 5, 3, 1, 3, 3, 1]` has an interior layer `X 6 = 1` (`0 < 6 < 9`),
satisfies `(B1)`–`(B6)`, and realizes a `3`-edge-connected bipartite graph `G(X)` of order `26` and
diameter `9` with `70` edges (`#(SeqGraph (lambdaExtremalSeq 26 9 3)).edgeFinset = 74`), refuting
Claims 3–4 (`n_i ≥ 2` for `0 < i < d` from `(B1)`–`(B6)` alone without `G.IsVertexConnected 2`). -/
theorem erratum10_lam3_d9_n26_interior_one :
    let X : Fin 10 → ℕ := ![1, 3, 2, 4, 5, 3, 1, 3, 3, 1]
    X ⟨6, by omega⟩ = 1 ∧
      EdgeConnLayerSeq 26 9 3 X ∧
      Fintype.card (SeqVert X) = 26 ∧
      (SeqGraph X).IsBipartite ∧
      (SeqGraph X).diam = 9 ∧
      (SeqGraph X).IsEdgeConnected 3 ∧
      #(SeqGraph X).edgeFinset = 70 ∧
      #(SeqGraph (lambdaExtremalSeq 26 9 3)).edgeFinset = 74 := by
  intro X
  have hpos : ∀ i : Fin 10, 0 < X i := by intro i; fin_cases i <;> simp [X]
  have hB4 : ∀ i : Fin 9, 3 ≤ X i.castSucc * X i.succ := by intro i; fin_cases i <;> simp [X]
  have hB5 : ∀ i : Fin 10, 3 ≤ seqPrev X i + seqNext X i := by
    intro i; fin_cases i <;> simp [seqPrev_def, seqNext_def, X]
  have hsum : ∑ i : Fin 10, X i = 26 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]; simp [X]
  refine ⟨rfl, ⟨rfl, hsum, fun _ _ _ _ _ ↦ hpos _, hB4, hB5, rfl⟩, ?_, isBipartite_seqGraph X,
    diam_seqGraph (by omega) hpos, isEdgeConnected_seqGraph hpos hB4 hB5, ?_, ?_⟩
  · rw [card_seqVert, hsum]
  · rw [card_edgeFinset_seqGraph, seqF_def, Fin.sum_univ_succ, Fin.sum_univ_eight]; simp [X]
  · rw [card_edgeFinset_seqGraph, seqF_lambdaExtremalSeq ⟨by omega, Or.inr (Or.inl ⟨rfl,
      by omega⟩)⟩]
    simp [show ¬ Odd 26 by decide]

/-! ### Erratum 11: `Lemma 4.6` Claim 9, `Theorem 4.7`,
  & `Corollary 4.8`(d) (`(d, \lambda) = (6, 4)`, `n ≥ 20`) -/

/-- **Erratum 11** (`Lemma 4.6` Claim 9, `Theorem 4.7`, & `Corollary 4.8`(d), Section 5):
at `\lambda = 4`, `d = 6`, `n = 20`, the sequence `X = ![1, 4, 3, 3, 4, 4, 1]` satisfies
`(B1)`–`(B6)` and realizes a `4`-edge-connected bipartite graph `G(X)` of order `20` and diameter
`6` with `57` edges, strictly exceeding `#(SeqGraph (lambdaExtremalSeq 20 6 4)).edgeFinset = 56`.
-/
theorem erratum11_lam4_d6_n20_exceeds_lambdaExtremalSeq :
    let X : Fin 7 → ℕ := ![1, 4, 3, 3, 4, 4, 1]
    Fintype.card (SeqVert X) = 20 ∧
      (SeqGraph X).IsBipartite ∧
      (SeqGraph X).diam = 6 ∧
      (SeqGraph X).IsEdgeConnected 4 ∧
      #(SeqGraph X).edgeFinset = 57 ∧
      #(SeqGraph (lambdaExtremalSeq 20 6 4)).edgeFinset = 56 := by
  intro X
  have hpos : ∀ i : Fin 7, 0 < X i := by intro i; fin_cases i <;> simp [X]
  have hB4 : ∀ i : Fin 6, 4 ≤ X i.castSucc * X i.succ := by intro i; fin_cases i <;> simp [X]
  have hB5 : ∀ i : Fin 7, 4 ≤ seqPrev X i + seqNext X i := by
    intro i; fin_cases i <;> simp [seqPrev_def, seqNext_def, X]
  refine ⟨?_, isBipartite_seqGraph X, diam_seqGraph (by omega) hpos,
    isEdgeConnected_seqGraph hpos hB4 hB5, ?_, ?_⟩
  · rw [card_seqVert, Fin.sum_univ_seven]; simp [X]
  · rw [card_edgeFinset_seqGraph, seqF_def, Fin.sum_univ_six]; simp [X]
  · rw [card_edgeFinset_seqGraph, seqF_lambdaExtremalSeq ⟨le_rfl, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩]
    simp [show ¬ Odd 20 by decide]

end Papers.arxiv_2509_01825
