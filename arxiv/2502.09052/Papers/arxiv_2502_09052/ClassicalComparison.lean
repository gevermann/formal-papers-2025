module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Balázs Patkós, Zsolt Tuza,
   "Bipartite Turán number of trees", arXiv:2502.09052, https://arxiv.org/abs/2502.09052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09052.Defs

import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of Bipartite and Classical Turán Numbers

This module formalizes Theorem 2 of Caro, Patkós, and Tuza
(`arXiv:2502.09052`):

1. `ex_b(n, F) ≤ ex(2n, F)` for all `n` and `F`.
2. `2 * ex(n, F) ≤ ex(2n, F)` for connected `F`.
3. The Bylka–Idzik–Tuza (1999) local-switching balanced cut inequality:
   `(2n - 1) * ex_b(n, F) ≥ n * ex(2n, F)`.
4. Strict lower bound `ex(n, F) < ex_b(n, F)` for connected `F` with `2 ≤ #F.edgeFinset` and
   `1 ≤ n` (with the sharp connectivity and size hypotheses; see `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_le_extremalNumber`:
  `ex_b(n, F) ≤ ex(2n, F)`.
- `Papers.arxiv_2502_09052.two_mul_extremalNumber_le_extremalNumber_two_mul`:
  `2 * ex(n, F) ≤ ex(2n, F)` for connected `F`.
- `Papers.arxiv_2502_09052.inducedBipartiteCut`,
  `Papers.arxiv_2502_09052.exists_balanced_cut_bylka_idzik_tuza`,
  `Papers.arxiv_2502_09052.bylka_idzik_tuza_bipartite_bound`: Bylka–Idzik–Tuza balanced
  bipartition argument giving `(2n - 1) * ex_b(n, F) ≥ n * ex(2n, F)`.
- `Papers.arxiv_2502_09052.extremalNumber_lt_bipartiteExtremalNumberSymm`:
  strict inequality `ex(n, F) < ex_b(n, F)` (Theorem 2 `\label{p:old-1-3}`).
- `Papers.arxiv_2502_09052.extremalNumber_eq_bipartiteExtremalNumberSymm_two_K2_three`:
  Case-1 counterexample `ex(3, 2K₂) = 3 = ex_b(3, 2K₂)` for disconnected `F = 2K₂`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`), Section 1.1 &
Section 2, Theorem 2.

## Formalization Notes

Theorem 2 in `arXiv:2502.09052` states `ex(n, F) < ex_b(n, F)` for any
graph `F` and any `n`; for disconnected `F = 2K₂` at `n = 3`, `ex(3, 2K₂) = 3 = ex_b(3, 2K₂)`.
`extremalNumber_lt_bipartiteExtremalNumberSymm` includes the sharp hypotheses `F.Connected` and
`2 ≤ #F.edgeFinset`. See `README.md#formalization-notes`.
-/

@[expose] public section

open Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-- **Theorem 2, symmetric upper bound**:
`ex_b(n, F) ≤ ex(2n, F)` for all `n, F`. -/
theorem bipartiteExtremalNumberSymm_le_extremalNumber (n : ℕ) {W : Type*} (F : SimpleGraph W) :
    bipartiteExtremalNumberSymm n F ≤ F.extremalNumber (2 * n) := by
  have h := bipartiteExtremalNumber_le_extremalNumber n n F
  rwa [show n + n = 2 * n by ring] at h

/-- **Theorem 2, superadditivity of `ex(n, F)`**:
For connected `F`, `2 * ex(n, F) ≤ ex(2n, F)`. -/
theorem two_mul_extremalNumber_le_extremalNumber_two_mul {W : Type*}
    {F : SimpleGraph W} (hconn : F.Connected) (n : ℕ) :
    2 * F.extremalNumber n ≤ F.extremalNumber (2 * n) := by
  classical
  by_cases hF_bot : F = ⊥
  · have h0 : F.extremalNumber n = 0 := by
      subst hF_bot
      rw [← Fintype.card_fin n, ← Nat.le_zero, SimpleGraph.extremalNumber_le_iff]
      intro G _ hfree
      have hsub : Subsingleton W := by
        refine ⟨fun w₁ w₂ ↦ ?_⟩
        obtain ⟨p⟩ := hconn.preconnected w₁ w₂
        cases p with
        | nil => rfl
        | cons hadj _ => exact False.elim hadj
      rcases eq_or_ne n 0 with rfl | hn0
      · exact (Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)).le
      · exfalso
        exact hfree ⟨⟨⟨fun _ ↦ ⟨0, Nat.pos_of_ne_zero hn0⟩, fun hadj ↦ False.elim hadj⟩,
          fun w₁ w₂ _ ↦ Subsingleton.elim w₁ w₂⟩⟩
    omega
  obtain ⟨G, hG_dec, hG_ext⟩ := SimpleGraph.exists_isExtremal_free (V := Fin n) hF_bot
  obtain ⟨hG_free, hG_card⟩ := SimpleGraph.isExtremal_free_iff.mp hG_ext
  rw [Fintype.card_fin] at hG_card
  let H : SimpleGraph (Fin n ⊕ Fin n) := G ⊕g G
  have hH_free : F.Free H := by
    rintro ⟨f⟩
    obtain ⟨w₀⟩ := hconn.nonempty
    rcases h0 : f.toHom w₀ with i₀ | j₀
    · have hall : ∀ w : W, ∃ i : Fin n, f.toHom w = .inl i := by
        intro w
        obtain ⟨p⟩ := hconn.preconnected w₀ w
        have hstep : ∀ {u v : W} (q : F.Walk u v),
            (∃ i, f.toHom u = .inl i) → (∃ i, f.toHom v = .inl i) := by
          intro u v q
          induction q with
          | nil => exact id
          | @cons a b c hadj _ ih =>
            rintro ⟨ia, hfa⟩
            apply ih
            have hadjH := f.toHom.map_adj hadj
            rcases hfb : f.toHom b with ib | jb <;> simp [H, hfa, hfb] at hadjH
            exact ⟨ib, rfl⟩
        exact hstep p ⟨i₀, h0⟩
      let g : W → Fin n := fun w ↦ (hall w).choose
      have hg_spec : ∀ w : W, f.toHom w = .inl (g w) := fun w ↦ (hall w).choose_spec
      apply hG_free
      refine ⟨⟨⟨g, fun {w₁ w₂} hadj ↦ ?_⟩, fun w₁ w₂ h ↦ ?_⟩⟩
      · have hadjH := f.toHom.map_adj hadj
        rw [hg_spec w₁, hg_spec w₂] at hadjH
        simpa [H] using hadjH
      · change g w₁ = g w₂ at h
        apply f.injective
        rw [hg_spec w₁, hg_spec w₂, h]
    · have hall : ∀ w : W, ∃ j : Fin n, f.toHom w = .inr j := by
        intro w
        obtain ⟨p⟩ := hconn.preconnected w₀ w
        have hstep : ∀ {u v : W} (q : F.Walk u v),
            (∃ j, f.toHom u = .inr j) → (∃ j, f.toHom v = .inr j) := by
          intro u v q
          induction q with
          | nil => exact id
          | @cons a b c hadj _ ih =>
            rintro ⟨ja, hfa⟩
            apply ih
            have hadjH := f.toHom.map_adj hadj
            rcases hfb : f.toHom b with ib | jb <;> simp [H, hfa, hfb] at hadjH
            exact ⟨jb, rfl⟩
        exact hstep p ⟨j₀, h0⟩
      let g : W → Fin n := fun w ↦ (hall w).choose
      have hg_spec : ∀ w : W, f.toHom w = .inr (g w) := fun w ↦ (hall w).choose_spec
      apply hG_free
      refine ⟨⟨⟨g, fun {w₁ w₂} hadj ↦ ?_⟩, fun w₁ w₂ h ↦ ?_⟩⟩
      · have hadjH := f.toHom.map_adj hadj
        rw [hg_spec w₁, hg_spec w₂] at hadjH
        simpa [H] using hadjH
      · change g w₁ = g w₂ at h
        apply f.injective
        rw [hg_spec w₁, hg_spec w₂, h]
  have hH_card : #H.edgeFinset = 2 * #G.edgeFinset := by
    have hsum : H.edgeFinset =
        G.edgeFinset.map ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩ ∪
        G.edgeFinset.map ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [H, mem_edgeFinset, mem_edgeSet, sum_adj, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        rcases u with u | u <;> rcases v with v | v
        · refine ⟨fun h ↦ Or.inl ⟨s(u, v), h, rfl⟩, ?_⟩
          rintro (⟨e', he', heq⟩ | ⟨e', _, heq⟩)
          · induction e' using Sym2.ind with
            | _ x y =>
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · cases Sum.inl.inj h1; cases Sum.inl.inj h2; exact he'
              · cases Sum.inl.inj h1; cases Sum.inl.inj h2; exact he'.symm
          · induction e' using Sym2.ind with
            | _ x y =>
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1
        · refine ⟨fun h ↦ False.elim h, ?_⟩
          rintro (⟨e', _, heq⟩ | ⟨e', _, heq⟩)
          · induction e' using Sym2.ind with
            | _ x y =>
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · cases h2
              · cases h1
          · induction e' using Sym2.ind with
            | _ x y =>
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · cases h1
              · cases h2
        · refine ⟨fun h ↦ False.elim h, ?_⟩
          rintro (⟨e', _, heq⟩ | ⟨e', _, heq⟩)
          · induction e' using Sym2.ind with
            | _ x y =>
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · cases h1
              · cases h2
          · induction e' using Sym2.ind with
            | _ x y =>
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · cases h2
              · cases h1
        · refine ⟨fun h ↦ Or.inr ⟨s(u, v), h, rfl⟩, ?_⟩
          rintro (⟨e', _, heq⟩ | ⟨e', he', heq⟩)
          · induction e' using Sym2.ind with
            | _ x y =>
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1
          · induction e' using Sym2.ind with
            | _ x y =>
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · cases Sum.inr.inj h1; cases Sum.inr.inj h2; exact he'
              · cases Sum.inr.inj h1; cases Sum.inr.inj h2; exact he'.symm
    have hdisj : Disjoint
        (G.edgeFinset.map ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩)
        (G.edgeFinset.map ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp he1
      obtain ⟨e₂, _, heq⟩ := Finset.mem_map.mp he2
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d => simp at heq
    rw [hsum, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    omega
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let H' : SimpleGraph (Fin (2 * n)) := H.map e
  have hH'_free : F.Free H' := by
    rw [← free_congr (.refl (G := F)) (.map e H)]
    exact hH_free
  have hH'_card : #H'.edgeFinset = #H.edgeFinset :=
    ((Iso.map e H).card_edgeFinset_eq).symm
  have hle := card_edgeFinset_le_extremalNumber hH'_free
  simp only [Fintype.card_fin] at hle
  omega

/-- Balanced cut subgraph of `G : SimpleGraph (Fin (2 * n))` induced by
`e : Fin n ⊕ Fin n ≃ Fin (2 * n)`. -/
def inducedBipartiteCut {n : ℕ} (G : SimpleGraph (Fin (2 * n)))
    (e : Fin n ⊕ Fin n ≃ Fin (2 * n)) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inr j => G.Adj (e (.inl i)) (e (.inr j))
    | .inr j, .inl i => G.Adj (e (.inr j)) (e (.inl i))
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _, h | .inr _, .inr _, h => h
    | .inl _, .inr _, h | .inr _, .inl _, h => h.symm
  loopless.irrefl | .inl _ | .inr _ => id

instance instDecidableRelInducedBipartiteCut {n : ℕ} (G : SimpleGraph (Fin (2 * n)))
    [DecidableRel G.Adj] (e : Fin n ⊕ Fin n ≃ Fin (2 * n)) :
    DecidableRel (inducedBipartiteCut G e).Adj
  | .inl i, .inr j => inferInstanceAs (Decidable (G.Adj (e (.inl i)) (e (.inr j))))
  | .inr j, .inl i => inferInstanceAs (Decidable (G.Adj (e (.inr j)) (e (.inl i))))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse not_false

/-- `inducedBipartiteCut G e` is a spanning subgraph of `completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem inducedBipartiteCut_le_complete {n : ℕ} (G : SimpleGraph (Fin (2 * n)))
    (e : Fin n ⊕ Fin n ≃ Fin (2 * n)) :
    inducedBipartiteCut G e ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro u v hadj
  rcases u with u | u <;> rcases v with v | v <;> simp [inducedBipartiteCut] at hadj ⊢

/-- `inducedBipartiteCut G e` is a subgraph of `G.comap e.toEmbedding`. -/
theorem inducedBipartiteCut_le_comap {n : ℕ} (G : SimpleGraph (Fin (2 * n)))
    (e : Fin n ⊕ Fin n ≃ Fin (2 * n)) :
    inducedBipartiteCut G e ≤ G.comap e.toEmbedding := by
  intro u v hadj
  rcases u with u | u <;> rcases v with v | v <;>
    simp only [inducedBipartiteCut, Function.Embedding.coeFn_mk, comap_adj] at hadj ⊢
  all_goals exact hadj

/-- **Bylka–Idzik–Tuza (1999) local-switching balanced cut inequality** (used in Theorem 2
`\label{p:old-1-3}`): every graph `G` on `2n` vertices admits a balanced bipartition with cut
size `c` satisfying `(2n - 1) * c ≥ n * #G.edgeFinset`. -/
theorem exists_balanced_cut_bylka_idzik_tuza {n : ℕ} (G : SimpleGraph (Fin (2 * n)))
    [DecidableRel G.Adj] :
    ∃ e : Fin n ⊕ Fin n ≃ Fin (2 * n),
      n * #G.edgeFinset ≤ (2 * n - 1) * #(inducedBipartiteCut G e).edgeFinset := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨finSumFinEquiv, by simp⟩
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have huniv : (univ : Finset (Fin n ⊕ Fin n ≃ Fin (2 * n))).Nonempty :=
    ⟨finSumFinEquiv.trans (finCongr (by omega)), mem_univ _⟩
  obtain ⟨e, _, he_max⟩ := Finset.exists_max_image univ
    (fun φ : Fin n ⊕ Fin n ≃ Fin (2 * n) ↦ #(inducedBipartiteCut G φ).edgeFinset) huniv
  refine ⟨e, ?_⟩
  let degAA : Fin n → ℕ := fun i ↦ #{i' : Fin n | G.Adj (e (.inl i)) (e (.inl i'))}
  let degAB : Fin n → ℕ := fun i ↦ #{j : Fin n | G.Adj (e (.inl i)) (e (.inr j))}
  let degBB : Fin n → ℕ := fun j ↦ #{j' : Fin n | G.Adj (e (.inr j)) (e (.inr j'))}
  let degBA : Fin n → ℕ := fun j ↦ #{i : Fin n | G.Adj (e (.inr j)) (e (.inl i))}
  let cut := #(inducedBipartiteCut G e).edgeFinset
  have hcut_inl : ∑ i : Fin n, degAB i = cut := by
    have hsum := sum_degree_inl_eq_card_edgeFinset (inducedBipartiteCut_le_complete G e)
    change _ = #(inducedBipartiteCut G e).edgeFinset
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    let f : Fin n ↪ Fin n ⊕ Fin n := Function.Embedding.inr
    have hf : (inducedBipartiteCut G e).neighborFinset (.inl i) =
        (univ.filter fun j : Fin n ↦ G.Adj (e (.inl i)) (e (.inr j))).map f := by
      ext x
      rw [mem_neighborFinset]
      rcases x with u | j <;> simp [inducedBipartiteCut, f]
    rw [hf, Finset.card_map]
  have hcut_inr : ∑ j : Fin n, degBA j = cut := by
    have hsum := sum_degree_inr_eq_card_edgeFinset (inducedBipartiteCut_le_complete G e)
    change _ = #(inducedBipartiteCut G e).edgeFinset
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    let f : Fin n ↪ Fin n ⊕ Fin n := Function.Embedding.inl
    have hf : (inducedBipartiteCut G e).neighborFinset (.inr j) =
        (univ.filter fun i : Fin n ↦ G.Adj (e (.inr j)) (e (.inl i))).map f := by
      ext x
      rw [mem_neighborFinset]
      rcases x with i | v <;> simp [inducedBipartiteCut, f]
    rw [hf, Finset.card_map]
  have htotal : 2 * #G.edgeFinset =
      (∑ i : Fin n, degAA i) + (∑ j : Fin n, degBB j) + 2 * cut := by
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hpart := Fintype.sum_equiv e (fun x ↦ G.degree (e x)) (fun y ↦ G.degree y) (fun _ ↦ rfl)
    rw [Fintype.sum_sum_type] at hpart
    have hdeg_inl : ∀ i : Fin n, G.degree (e (.inl i)) = degAA i + degAB i := by
      intro i
      rw [← card_neighborFinset_eq_degree]
      have hpre : G.neighborFinset (e (.inl i)) =
          (univ.filter fun x : Fin n ⊕ Fin n ↦ G.Adj (e (.inl i)) (e x)).map e.toEmbedding := by
        ext y
        simp only [mem_neighborFinset, Finset.mem_map, mem_filter, mem_univ, true_and,
          Equiv.coe_toEmbedding]
        exact ⟨fun h ↦ ⟨e.symm y, by simpa using h, e.apply_symm_apply y⟩,
          fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx⟩
      rw [hpre, Finset.card_map, ← Fintype.card_subtype,
        Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
      simp [degAA, degAB, Fintype.card_subtype]
    have hdeg_inr : ∀ j : Fin n, G.degree (e (.inr j)) = degBA j + degBB j := by
      intro j
      rw [← card_neighborFinset_eq_degree]
      have hpre : G.neighborFinset (e (.inr j)) =
          (univ.filter fun x : Fin n ⊕ Fin n ↦ G.Adj (e (.inr j)) (e x)).map e.toEmbedding := by
        ext y
        simp only [mem_neighborFinset, Finset.mem_map, mem_filter, mem_univ, true_and,
          Equiv.coe_toEmbedding]
        exact ⟨fun h ↦ ⟨e.symm y, by simpa using h, e.apply_symm_apply y⟩,
          fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx⟩
      rw [hpre, Finset.card_map, ← Fintype.card_subtype,
        Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
      simp [degBA, degBB, Fintype.card_subtype]
    simp_rw [hdeg_inl, hdeg_inr, Finset.sum_add_distrib] at hpart
    omega
  have hswap : ∀ (i₀ j₀ : Fin n),
      degAA i₀ + degBB j₀ + (if G.Adj (e (.inl i₀)) (e (.inr j₀)) then 2 else 0) ≤
        degAB i₀ + degBA j₀ := by
    intro i₀ j₀
    let e' : Fin n ⊕ Fin n ≃ Fin (2 * n) := (Equiv.swap (.inl i₀) (.inr j₀)).trans e
    have hmax : #(inducedBipartiteCut G e').edgeFinset ≤ cut := he_max e' (mem_univ e')
    let degAB' : Fin n → ℕ := fun i ↦
      #(univ.filter fun j : Fin n ↦ (inducedBipartiteCut G e').Adj (.inl i) (.inr j))
    have hcut' : #(inducedBipartiteCut G e').edgeFinset = ∑ i : Fin n, degAB' i := by
      rw [← sum_degree_inl_eq_card_edgeFinset (inducedBipartiteCut_le_complete G e')]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← card_neighborFinset_eq_degree]
      let f : Fin n ↪ Fin n ⊕ Fin n := Function.Embedding.inr
      have hf : (inducedBipartiteCut G e').neighborFinset (.inl i) =
          (univ.filter fun j : Fin n ↦ (inducedBipartiteCut G e').Adj (.inl i) (.inr j)).map f := by
        ext x
        rw [mem_neighborFinset]
        rcases x with u | j
        · simp [inducedBipartiteCut, f]
        · refine ⟨fun h ↦ Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, ?_⟩
          intro h; obtain ⟨j', hj', heq⟩ := Finset.mem_map.mp h
          cases Sum.inr.inj heq; exact (Finset.mem_filter.mp hj').2
      rw [hf, Finset.card_map]
    have hi0 : degAB' i₀ =
        degBB j₀ + (if G.Adj (e (.inl i₀)) (e (.inr j₀)) then 1 else 0) := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := univ.filter fun j : Fin n ↦ (inducedBipartiteCut G e').Adj (.inl i₀) (.inr j))
        (fun j : Fin n ↦ j = j₀)
      simp only [Finset.filter_filter] at hsplit
      have h1 : #(univ.filter fun j : Fin n ↦
          (inducedBipartiteCut G e').Adj (.inl i₀) (.inr j) ∧ j = j₀) =
          if G.Adj (e (.inr j₀)) (e (.inl i₀)) then 1 else 0 := by
        split_ifs with h
        · rw [Finset.card_eq_one]; refine ⟨j₀, ?_⟩
          ext j
          simp only [mem_filter, mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨?_, h2⟩⟩
          rw [h2]
          simp [inducedBipartiteCut, e', h]
        · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          have hadj := hj.1
          rw [hj.2] at hadj
          exact h (by simpa [inducedBipartiteCut, e'] using hadj)
      have h2 : #(univ.filter fun j : Fin n ↦
          (inducedBipartiteCut G e').Adj (.inl i₀) (.inr j) ∧ ¬ j = j₀) = degBB j₀ := by
        dsimp only [degBB]
        congr 1; ext j
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [inducedBipartiteCut, e', Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h ↦ hj (Sum.inr.inj h)), hj]
      have hadj_symm : (if G.Adj (e (.inl i₀)) (e (.inr j₀)) then 1 else 0) =
          (if G.Adj (e (.inr j₀)) (e (.inl i₀)) then 1 else 0) := by simp [adj_comm]
      change _ + _ = degAB' i₀ at hsplit
      rw [h1, h2, ← hadj_symm] at hsplit
      omega
    have hother : ∀ i : Fin n, i ≠ i₀ →
        degAB' i +
          (if G.Adj (e (.inl i)) (e (.inr j₀)) then 1 else 0) =
          degAB i + (if G.Adj (e (.inl i)) (e (.inl i₀)) then 1 else 0) := by
      intro i hi
      have hsplit1 := Finset.card_filter_add_card_filter_not
        (s := univ.filter fun j : Fin n ↦ (inducedBipartiteCut G e').Adj (.inl i) (.inr j))
        (fun j : Fin n ↦ j = j₀)
      have hsplit2 := Finset.card_filter_add_card_filter_not
        (s := univ.filter fun j : Fin n ↦ G.Adj (e (.inl i)) (e (.inr j)))
        (fun j : Fin n ↦ j = j₀)
      simp only [Finset.filter_filter] at hsplit1 hsplit2
      have ha : #(univ.filter fun j : Fin n ↦
          (inducedBipartiteCut G e').Adj (.inl i) (.inr j) ∧ j = j₀) =
          if G.Adj (e (.inl i)) (e (.inl i₀)) then 1 else 0 := by
        split_ifs with h
        · rw [Finset.card_eq_one]; refine ⟨j₀, ?_⟩
          ext j
          simp only [mem_filter, mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨?_, h2⟩⟩
          rw [h2]
          simp [inducedBipartiteCut, e',
            Equiv.swap_apply_of_ne_of_ne (fun h' ↦ hi (Sum.inl.inj h')) Sum.inl_ne_inr, h]
        · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          have hadj := hj.1
          rw [hj.2] at hadj
          exact h (by simpa [inducedBipartiteCut, e',
            Equiv.swap_apply_of_ne_of_ne (fun h' ↦ hi (Sum.inl.inj h')) Sum.inl_ne_inr] using hadj)
      have hb : #(univ.filter fun j : Fin n ↦
          G.Adj (e (.inl i)) (e (.inr j)) ∧ j = j₀) =
          if G.Adj (e (.inl i)) (e (.inr j₀)) then 1 else 0 := by
        split_ifs with h
        · rw [Finset.card_eq_one]; refine ⟨j₀, ?_⟩
          ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨h2 ▸ h, h2⟩⟩
        · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
          exact h (hj.2 ▸ hj.1)
      have hsame : (univ.filter fun j : Fin n ↦
          (inducedBipartiteCut G e').Adj (.inl i) (.inr j) ∧ ¬ j = j₀) =
          (univ.filter fun j : Fin n ↦
            G.Adj (e (.inl i)) (e (.inr j)) ∧ ¬ j = j₀) := by
        ext j
        by_cases hj : j = j₀
        · simp [hj]
        · simp [inducedBipartiteCut, e',
            Equiv.swap_apply_of_ne_of_ne (fun h' ↦ hi (Sum.inl.inj h')) Sum.inl_ne_inr,
            Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h' ↦ hj (Sum.inr.inj h')), hj]
      change _ = degAB' i at hsplit1
      change _ = degAB i at hsplit2
      rw [hsame, ha] at hsplit1
      rw [hb] at hsplit2
      omega
    have hsum_er := Finset.sum_congr rfl fun i (hi : i ∈ univ.erase i₀) ↦
      hother i (Finset.ne_of_mem_erase hi)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_er
    have hcut'_er := Finset.add_sum_erase univ degAB' (mem_univ i₀)
    rw [hcut', ← hcut'_er] at hmax
    have hdegAB_er := Finset.add_sum_erase univ degAB (mem_univ i₀)
    have hdegBA_er := Finset.add_sum_erase univ
      (fun i : Fin n ↦ if G.Adj (e (.inl i)) (e (.inr j₀)) then 1 else 0) (mem_univ i₀)
    have hdegAA_er := Finset.add_sum_erase univ
      (fun i : Fin n ↦ if G.Adj (e (.inl i)) (e (.inl i₀)) then 1 else 0) (mem_univ i₀)
    simp only [G.loopless.irrefl, ↓reduceIte, zero_add] at hdegAA_er
    have hdegBA_eq :
        ∑ i : Fin n, (if G.Adj (e (.inl i)) (e (.inr j₀)) then 1 else 0) = degBA j₀ := by
      dsimp only [degBA]; rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [adj_comm]
    have hdegAA_eq :
        ∑ i : Fin n, (if G.Adj (e (.inl i)) (e (.inl i₀)) then 1 else 0) = degAA i₀ := by
      dsimp only [degAA]; rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [adj_comm]
    have hadj_symm : (if G.Adj (e (.inl i₀)) (e (.inr j₀)) then 1 else 0) =
        (if G.Adj (e (.inr j₀)) (e (.inl i₀)) then 1 else 0) := by simp [adj_comm]
    have hif2 : (if G.Adj (e (.inl i₀)) (e (.inr j₀)) then 2 else 0) =
        2 * (if G.Adj (e (.inl i₀)) (e (.inr j₀)) then 1 else 0) := by split_ifs <;> rfl
    rw [← hcut_inl, ← hdegAB_er] at hmax
    omega
  have hsum_all : ∑ i₀ : Fin n, ∑ j₀ : Fin n,
      (degAA i₀ + degBB j₀ + (if G.Adj (e (.inl i₀)) (e (.inr j₀)) then 2 else 0)) ≤
      ∑ i₀ : Fin n, ∑ j₀ : Fin n, (degAB i₀ + degBA j₀) :=
    Finset.sum_le_sum fun i₀ _ ↦ Finset.sum_le_sum fun j₀ _ ↦ hswap i₀ j₀
  have hL1 : ∑ i₀ : Fin n, ∑ j₀ : Fin n, degAA i₀ = n * ∑ i₀ : Fin n, degAA i₀ := by
    simp [Finset.sum_const, smul_eq_mul, Finset.mul_sum]
  have hL2 : ∑ i₀ : Fin n, ∑ j₀ : Fin n, degBB j₀ = n * ∑ j₀ : Fin n, degBB j₀ := by
    rw [Finset.sum_comm]; simp [Finset.sum_const, smul_eq_mul, Finset.mul_sum]
  have hL3 : ∑ i₀ : Fin n, ∑ j₀ : Fin n,
      (if G.Adj (e (.inl i₀)) (e (.inr j₀)) then 2 else 0) = 2 * cut := by
    have h1 : ∀ i₀ : Fin n, ∑ j₀ : Fin n,
        (if G.Adj (e (.inl i₀)) (e (.inr j₀)) then 2 else 0) = 2 * degAB i₀ := fun i₀ ↦ by
      dsimp only [degAB]; rw [Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_; split_ifs <;> rfl
    simp_rw [h1, ← Finset.mul_sum, hcut_inl]
  have hR1 : ∑ i₀ : Fin n, ∑ j₀ : Fin n, degAB i₀ = n * cut := by
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum,
      hcut_inl]
  have hR2 : ∑ i₀ : Fin n, ∑ j₀ : Fin n, degBA j₀ = n * cut := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum,
      hcut_inr]
  simp_rw [Finset.sum_add_distrib] at hsum_all
  rw [hL1, hL2, hL3, hR1, hR2] at hsum_all
  have htotal_n : 2 * (n * #G.edgeFinset) =
      n * ∑ i : Fin n, degAA i + n * ∑ j : Fin n, degBB j + 2 * (n * cut) := by
    calc 2 * (n * #G.edgeFinset) = n * (2 * #G.edgeFinset) := by ring
      _ = n * ((∑ i : Fin n, degAA i) + (∑ j : Fin n, degBB j) + 2 * cut) := by rw [htotal]
      _ = n * ∑ i : Fin n, degAA i + n * ∑ j : Fin n, degBB j + 2 * (n * cut) := by ring
  have h4n_cut : 2 * ((2 * n - 1) * cut) + 2 * cut = 4 * (n * cut) := by
    cases n with
    | zero => omega
    | succ m =>
      have hm : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hm]; ring
  change n * #G.edgeFinset ≤ (2 * n - 1) * cut
  omega

/-- **Theorem 2, Bylka–Idzik–Tuza bipartite bound**:
`(2n - 1) * ex_b(n, F) ≥ n * ex(2n, F)` for all `n` and `F`. -/
theorem bylka_idzik_tuza_bipartite_bound (n : ℕ) {W : Type*} (F : SimpleGraph W) :
    n * F.extremalNumber (2 * n) ≤ (2 * n - 1) * bipartiteExtremalNumberSymm n F := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  by_cases hF_bot : F = ⊥
  · subst hF_bot
    have h_of_Knn_free :
        (⊥ : SimpleGraph W).Free (completeBipartiteGraph (Fin n) (Fin n)) →
        n * (⊥ : SimpleGraph W).extremalNumber (2 * n) ≤
          (2 * n - 1) * bipartiteExtremalNumberSymm n (⊥ : SimpleGraph W) := by
      intro hKnn_free
      have hle_b := card_edgeFinset_le_bipartiteExtremalNumber
        (G := completeBipartiteGraph (Fin n) (Fin n)) le_rfl hKnn_free
      have hcard_Knn : #(completeBipartiteGraph (Fin n) (Fin n)).edgeFinset = n * n := by
        rw [← sum_degree_inl_eq_card_edgeFinset le_rfl]
        have hdeg : ∀ i : Fin n, (completeBipartiteGraph (Fin n) (Fin n)).degree (.inl i) = n := by
          intro i
          rw [← card_neighborFinset_eq_degree]
          have heq : (completeBipartiteGraph (Fin n) (Fin n)).neighborFinset (.inl i) =
              (univ : Finset (Fin n)).map Function.Embedding.inr := by
            ext x; rw [mem_neighborFinset]; rcases x with _ | _ <;> simp
          rw [heq, Finset.card_map, Finset.card_fin]
        simp [hdeg]
      simp only [Fintype.card_fin, hcard_Knn] at hle_b
      have hle_ex : (⊥ : SimpleGraph W).extremalNumber (2 * n) ≤ n * (2 * n - 1) := by
        rw [← Fintype.card_fin (2 * n), SimpleGraph.extremalNumber_le_iff]
        simp only [Fintype.card_fin]
        intro G _ _
        have hhand := G.sum_degrees_eq_twice_card_edges
        have hdeg_le : ∀ v : Fin (2 * n), G.degree v ≤ 2 * n - 1 := fun v ↦ by
          have := G.degree_lt_card_verts v
          rw [Fintype.card_fin] at this
          omega
        have hsum : ∑ v : Fin (2 * n), G.degree v ≤ ∑ _ : Fin (2 * n), (2 * n - 1) :=
          Finset.sum_le_sum fun v _ ↦ hdeg_le v
        simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
        have h2n : 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
        omega
      have hm1 : n * (⊥ : SimpleGraph W).extremalNumber (2 * n) ≤ n * (n * (2 * n - 1)) :=
        Nat.mul_le_mul_left n hle_ex
      have hm2 : (2 * n - 1) * (n * n) ≤
          (2 * n - 1) * bipartiteExtremalNumberSymm n (⊥ : SimpleGraph W) :=
        Nat.mul_le_mul_left (2 * n - 1) hle_b
      have hring : n * (n * (2 * n - 1)) = (2 * n - 1) * (n * n) := by ring
      omega
    by_cases hfin : Finite W
    · have := Fintype.ofFinite W
      by_cases hcardW : Fintype.card W ≤ 2 * n
      · have h0 : (⊥ : SimpleGraph W).extremalNumber (2 * n) = 0 := by
          rw [← Fintype.card_fin (2 * n), ← Nat.le_zero, SimpleGraph.extremalNumber_le_iff]
          intro G _ hfree
          obtain ⟨eW⟩ := Fintype.truncEquivFin W
          let emb : W → Fin (2 * n) := fun w ↦ Fin.castLE hcardW (eW w)
          exfalso
          exact hfree ⟨⟨⟨emb, fun hadj ↦ False.elim hadj⟩,
            fun u v h ↦ eW.injective (Fin.ext (Fin.mk.inj h))⟩⟩
        rw [h0, Nat.mul_zero]
        exact Nat.zero_le _
      · push Not at hcardW
        refine h_of_Knn_free ?_
        rintro ⟨f⟩
        have hc := Fintype.card_le_of_injective f f.injective
        simp only [Fintype.card_sum, Fintype.card_fin] at hc
        omega
    · refine h_of_Knn_free ?_
      rintro ⟨f⟩
      exact hfin (Finite.of_injective f f.injective)
  obtain ⟨G, hG_dec, hG_ext⟩ := SimpleGraph.exists_isExtremal_free (V := Fin (2 * n)) hF_bot
  obtain ⟨hG_free, hG_card⟩ := SimpleGraph.isExtremal_free_iff.mp hG_ext
  rw [Fintype.card_fin] at hG_card
  obtain ⟨e, hcut⟩ := exists_balanced_cut_bylka_idzik_tuza G
  let H := inducedBipartiteCut G e
  have hH_free : F.Free H := by
    rintro ⟨f⟩
    exact hG_free ⟨⟨⟨fun w ↦ e (f w), fun hadj ↦
      (inducedBipartiteCut_le_comap G e) (f.toHom.map_adj hadj)⟩,
      e.injective.comp f.injective⟩⟩
  have hle :=
    card_edgeFinset_le_bipartiteExtremalNumber (inducedBipartiteCut_le_complete G e) hH_free
  simp only [Fintype.card_fin] at hle
  have hmul := Nat.mul_le_mul_left (2 * n - 1) hle
  have hG_eq : F.extremalNumber (2 * n) = #G.edgeFinset := by
    convert hG_card.symm
  have hcut' : n * F.extremalNumber (2 * n) ≤
      (2 * n - 1) * #(inducedBipartiteCut G e).edgeFinset := by
    convert (Nat.mul_le_mul_left n hG_eq.le).trans hcut
  change n * F.extremalNumber (2 * n) ≤ (2 * n - 1) * bipartiteExtremalNumber n n F
  omega

/-- **Theorem 2, strict lower bound**:
For any connected graph `F` with `2 ≤ #F.edgeFinset` and any `1 ≤ n`,
`ex(n, F) < ex_b(n, F)`. -/
theorem extremalNumber_lt_bipartiteExtremalNumberSymm {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] (hconn : F.Connected)
    (hF : 2 ≤ #F.edgeFinset) {n : ℕ} (hn : 1 ≤ n) :
    F.extremalNumber n < bipartiteExtremalNumberSymm n F := by
  have hF_bot : F ≠ ⊥ := by
    rintro rfl
    rw [Finset.card_eq_zero.mpr (by ext; simp [mem_edgeFinset])] at hF
    omega
  classical
  rcases eq_or_ne n 1 with rfl | hn1
  · have hex1 : F.extremalNumber 1 = 0 := by
      obtain ⟨G, hG_dec, hG_ext⟩ := SimpleGraph.exists_isExtremal_free (V := Fin 1) hF_bot
      obtain ⟨_, hG_card⟩ := SimpleGraph.isExtremal_free_iff.mp hG_ext
      rw [Fintype.card_fin] at hG_card
      have hemp : G.edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he; induction e using Sym2.ind with
        | _ u v =>
          rw [mem_edgeFinset] at he
          exact G.loopless.irrefl u ((Subsingleton.elim u v) ▸ he)
      simp [hemp] at hG_card
      exact hG_card.symm
    have hexb1 : 1 ≤ bipartiteExtremalNumberSymm 1 F := by
      let K11 := completeBipartiteGraph (Fin 1) (Fin 1)
      have hcard : #K11.edgeFinset = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨s(.inl 0, .inr 0), ?_⟩
        ext e; induction e using Sym2.ind with
        | _ u v =>
          rcases u with i | i <;> rcases v with j | j <;>
            fin_cases i <;> fin_cases j <;>
            simp [K11, completeBipartiteGraph_adj]
      have hfree : F.Free K11 := by
        rintro ⟨f⟩
        have hle_e : #F.edgeFinset ≤ #K11.edgeFinset := by
          refine Finset.card_le_card_of_injOn (Sym2.map f) ?_
            (Sym2.map.injective f.injective).injOn
          intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Finset.mem_coe, mem_edgeFinset] at he ⊢
            exact f.toHom.map_adj he
        omega
      have hle := card_edgeFinset_le_bipartiteExtremalNumber le_rfl hfree
      rw [Fintype.card_fin, hcard] at hle
      exact hle
    omega
  · have hn2 : 2 ≤ n := by omega
    have hex_pos : 1 ≤ F.extremalNumber n := by
      let E1 : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(⟨0, by omega⟩, ⟨1, by omega⟩)}
      have hE1_free : F.Free E1 := by
        rintro ⟨f⟩
        obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hF
        induction e₁ using Sym2.ind with
        | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ v₂ =>
            rw [mem_edgeFinset] at he₁ he₂
            have h1 := f.toHom.map_adj he₁
            have h2 := f.toHom.map_adj he₂
            simp only [E1, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq] at h1 h2
            rcases h1.1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
              rcases h2.1 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
            · have hu := f.injective (ha1.trans ha2.symm)
              have hv := f.injective (hb1.trans hb2.symm)
              subst hu hv; exact hne rfl
            · have hu := f.injective (ha1.trans hb2.symm)
              have hv := f.injective (hb1.trans ha2.symm)
              subst hu hv; exact hne Sym2.eq_swap
            · have hu := f.injective (ha1.trans hb2.symm)
              have hv := f.injective (hb1.trans ha2.symm)
              subst hu hv; exact hne Sym2.eq_swap
            · have hu := f.injective (ha1.trans ha2.symm)
              have hv := f.injective (hb1.trans hb2.symm)
              subst hu hv; exact hne rfl
      have hcard1 : #E1.edgeFinset = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
        ext e; induction e using Sym2.ind with
        | _ u v =>
          simp only [mem_edgeFinset, E1, Finset.mem_singleton]
          constructor
          · exact fun h ↦ h.1
          · intro h
            refine ⟨h, ?_⟩
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [Fin.ext_iff]
      have hle := card_edgeFinset_le_extremalNumber hE1_free
      rw [Fintype.card_fin] at hle
      calc (1 : ℕ) = _ := by convert hcard1.symm
        _ ≤ F.extremalNumber n := hle
    have h2mul := two_mul_extremalNumber_le_extremalNumber_two_mul hconn n
    have hbit := bylka_idzik_tuza_bipartite_bound n F
    have hn_sub : (2 * n - 1) + 1 = 2 * n := by omega
    have hmul :
        (2 * n - 1) * F.extremalNumber n < (2 * n - 1) * bipartiteExtremalNumberSymm n F := by
      have h1 : (2 * n - 1) * F.extremalNumber n < 2 * n * F.extremalNumber n := by
        calc (2 * n - 1) * F.extremalNumber n
            < ((2 * n - 1) + 1) * F.extremalNumber n :=
              Nat.mul_lt_mul_of_pos_right (by omega) hex_pos
          _ = 2 * n * F.extremalNumber n := by rw [hn_sub]
      have h2 : 2 * n * F.extremalNumber n = n * (2 * F.extremalNumber n) := by ring
      have h3 : n * (2 * F.extremalNumber n) ≤ n * F.extremalNumber (2 * n) :=
        Nat.mul_le_mul_left n h2mul
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Theorem 2, Case-1 counterexample for disconnected `F`**:
For $F = 2K_2$ (`pathGraph 2 ⊕g pathGraph 2`) and $n = 3$, $\mathrm{ex}(3, 2K_2) = 3 =
\mathrm{ex}_{\mathrm{b}}(3, 2K_2)$, refuting strict inequality `ex(n, F) < ex_b(n, F)` when `F` is
disconnected (`main.tex:260`, `arXiv:2502.09052`). -/
theorem extremalNumber_eq_bipartiteExtremalNumberSymm_two_K2_three :
    let F := pathGraph 2 ⊕g pathGraph 2
    F.extremalNumber 3 = 3 ∧ bipartiteExtremalNumberSymm 3 F = 3 := by
  classical
  intro F
  have hno2K2 : ∀ {V : Type} {G : SimpleGraph V}, F.Free G →
      ∀ u₁ u₂ v₁ v₂ : V, G.Adj u₁ u₂ → G.Adj v₁ v₂ →
        u₁ = v₁ ∨ u₁ = v₂ ∨ u₂ = v₁ ∨ u₂ = v₂ := by
    intro V G hfree u₁ u₂ v₁ v₂ h12 h34
    by_contra hno
    push Not at hno
    rcases hno with ⟨h13, h14, h23, h24⟩
    let φ : Fin 2 ⊕ Fin 2 → V
      | .inl ⟨0, _⟩ => u₁ | .inl ⟨1, _⟩ => u₂
      | .inr ⟨0, _⟩ => v₁ | .inr ⟨1, _⟩ => v₂
    have hinj : Function.Injective φ := by
      intro x y h
      rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
        dsimp only [φ] at h <;>
        first | rfl | exact absurd h h12.ne | exact absurd h.symm h12.ne
              | exact absurd h h34.ne | exact absurd h.symm h34.ne
              | exact absurd h h13 | exact absurd h.symm h13
              | exact absurd h h14 | exact absurd h.symm h14
              | exact absurd h h23 | exact absurd h.symm h23
              | exact absurd h h24 | exact absurd h.symm h24
    have hhom : ∀ {x y}, F.Adj x y → G.Adj (φ x) (φ y) := by
      intro x y hadj
      rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
        first
        | exact h12 | exact h12.symm | exact h34 | exact h34.symm
        | (exfalso; simp [F] at hadj)
    exact hfree ⟨⟨⟨φ, hhom⟩, hinj⟩⟩
  have hbip_free : ∀ {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj],
      G ≤ completeBipartiteGraph (Fin a) (Fin b) → F.Free G →
      #G.edgeFinset ≤ max a b := by
    intro a b G _ h_le hfree
    by_cases hex : ∃ z : Fin a ⊕ Fin b, ∀ e ∈ G.edgeFinset, z ∈ e
    · obtain ⟨z, hz⟩ := hex
      have hsub : G.edgeFinset ⊆ (G.neighborFinset z).image (fun w ↦ s(z, w)) := by
        intro e he
        induction e using Sym2.ind with | _ u v =>
        have hmem := hz s(u, v) he
        rw [mem_edgeFinset, G.mem_edgeSet] at he
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact Finset.mem_image.mpr ⟨v, (mem_neighborFinset _ _ _).mpr he, rfl⟩
        · exact Finset.mem_image.mpr
            ⟨u, (mem_neighborFinset _ _ _).mpr he.symm, Sym2.eq_swap⟩
      have hdeg : G.degree z ≤ max a b := by
        rw [← card_neighborFinset_eq_degree]
        rcases z with i | j
        · have hsub2 : G.neighborFinset (.inl i) ⊆ (univ : Finset (Fin b)).map .inr := by
            intro y hy; rw [mem_neighborFinset] at hy
            have hcb := h_le hy; rcases y with _ | y; · simp at hcb
            · exact Finset.mem_map.mpr ⟨y, mem_univ _, rfl⟩
          exact (Finset.card_le_card hsub2).trans (by simp)
        · have hsub2 : G.neighborFinset (.inr j) ⊆ (univ : Finset (Fin a)).map .inl := by
            intro y hy; rw [mem_neighborFinset] at hy
            have hcb := h_le hy; rcases y with y | _
            · exact Finset.mem_map.mpr ⟨y, mem_univ _, rfl⟩
            · simp at hcb
          exact (Finset.card_le_card hsub2).trans (by simp)
      have hc1 := Finset.card_le_card hsub
      have hc2 : #((G.neighborFinset z).image (fun w ↦ s(z, w))) ≤ #(G.neighborFinset z) :=
        Finset.card_image_le
      rw [card_neighborFinset_eq_degree] at hc2; omega
    · push Not at hex
      rcases eq_or_ne #G.edgeFinset 0 with h0 | hne
      · omega
      · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        induction e₀ using Sym2.ind with | _ u v =>
        rw [mem_edgeFinset, G.mem_edgeSet] at he₀
        obtain ⟨e₁, he₁, hu_not⟩ := hex u
        obtain ⟨e₂, he₂, hv_not⟩ := hex v
        induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        rw [mem_edgeFinset, G.mem_edgeSet] at he₁ he₂
        have heq_other : ∀ {p q r s : Fin a ⊕ Fin b},
            p ≠ q → (p = r ∨ p = s ∨ q = r ∨ q = s) → p ∉ s(r, s) →
            q = r ∨ q = s := by
          intro p q r s _ h hp; rcases h with rfl | rfl | rfl | rfl
          · exact absurd (Sym2.mem_mk_left p s) hp
          · exact absurd (Sym2.mem_mk_right r p) hp
          · exact Or.inl rfl
          · exact Or.inr rfl
        have h1 : v = x₁ ∨ v = y₁ :=
          heq_other (G.ne_of_adj he₀) (hno2K2 hfree u v x₁ y₁ he₀ he₁) hu_not
        have h2 : u = x₂ ∨ u = y₂ :=
          heq_other (G.ne_of_adj he₀).symm (hno2K2 hfree v u x₂ y₂ he₀.symm he₂) hv_not
        have hw₁ : ∃ w₁, G.Adj v w₁ ∧ w₁ ≠ u := by
          rcases h1 with rfl | rfl
          · exact ⟨y₁, he₁, fun h ↦ hu_not (h ▸ Sym2.mem_mk_right _ _)⟩
          · exact ⟨x₁, he₁.symm, fun h ↦ hu_not (h ▸ Sym2.mem_mk_left _ _)⟩
        have hw₂ : ∃ w₂, G.Adj u w₂ ∧ w₂ ≠ v := by
          rcases h2 with rfl | rfl
          · exact ⟨y₂, he₂, fun h ↦ hv_not (h ▸ Sym2.mem_mk_right _ _)⟩
          · exact ⟨x₂, he₂.symm, fun h ↦ hv_not (h ▸ Sym2.mem_mk_left _ _)⟩
        obtain ⟨w₁, hvw₁, hw₁u⟩ := hw₁
        obtain ⟨w₂, huw₂, hw₂v⟩ := hw₂
        have htri : ∃ w, G.Adj u w ∧ G.Adj v w := by
          rcases hno2K2 hfree v w₁ u w₂ hvw₁ huw₂ with h | h | h | rfl
          · exact absurd h.symm he₀.ne
          · exact absurd h.symm hw₂v
          · exact absurd h hw₁u
          · exact ⟨w₁, huw₂, hvw₁⟩
        obtain ⟨w, huw, hvw⟩ := htri
        exfalso
        have hcb1 := h_le he₀; have hcb2 := h_le huw; have hcb3 := h_le hvw
        rcases u with _ | _ <;> rcases v with _ | _ <;> rcases w with _ | _ <;>
          simp at hcb1 hcb2 hcb3
  have hex_top3 : F.Free (⊤ : SimpleGraph (Fin 3)) := by
    rintro ⟨f⟩
    have hinj : Function.Injective f := f.injective
    have hcard := Fintype.card_le_of_injective f hinj
    simp at hcard
  have hle_top3 : #((⊤ : SimpleGraph (Fin 3)).edgeFinset) = 3 := by decide
  have hex3_ge : 3 ≤ F.extremalNumber 3 := by
    rw [← Fintype.card_fin 3]
    exact hle_top3.symm.trans_le (card_edgeFinset_le_extremalNumber hex_top3)
  have hex3_le : F.extremalNumber 3 ≤ 3 := by
    rw [← Fintype.card_fin 3, extremalNumber_le_iff]
    intro G _ _
    calc #G.edgeFinset ≤ #((⊤ : SimpleGraph (Fin 3)).edgeFinset) :=
          Finset.card_le_card fun e he ↦ by
            induction e using Sym2.ind with | _ u v =>
            rw [mem_edgeFinset] at he ⊢; exact he.ne
      _ = 3 := hle_top3
  have hb_le : bipartiteExtremalNumberSymm 3 F ≤ 3 := by
    rw [bipartiteExtremalNumberSymm_def, ← Fintype.card_fin 3, bipartiteExtremalNumber_le_iff]
    intro G _ h_le hfree
    simpa [Nat.max_self] using hbip_free h_le hfree
  have hb_ge : 3 ≤ bipartiteExtremalNumberSymm 3 F := by
    classical
    let S : SimpleGraph (Fin 3 ⊕ Fin 3) := SimpleGraph.fromEdgeSet
      {s(.inl 0, .inr 0), s(.inl 0, .inr 1), s(.inl 0, .inr 2)}
    have hS_le : S ≤ completeBipartiteGraph (Fin 3) (Fin 3) := by
      intro u v hadj
      simp only [S, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hadj
      rcases hadj.1 with h | h | h <;> rw [Sym2.eq_iff] at h <;>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hS_free : F.Free S := by
      rintro ⟨f⟩
      have h01 : F.Adj (.inl ⟨0, by omega⟩) (.inl ⟨1, by omega⟩) := by simp [F, pathGraph_adj]
      have h23 : F.Adj (.inr ⟨0, by omega⟩) (.inr ⟨1, by omega⟩) := by simp [F, pathGraph_adj]
      have hinc : ∀ u v, S.Adj u v → u = .inl 0 ∨ v = .inl 0 := by
        intro u v hadj
        simp only [S, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hadj
        rcases hadj.1 with h | h | h <;> rw [Sym2.eq_iff] at h <;>
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      rcases hinc _ _ (f.toHom.map_adj h01) with ha | ha <;>
        rcases hinc _ _ (f.toHom.map_adj h23) with hb | hb <;>
        exact absurd (f.injective (ha.trans hb.symm)) (by decide)
    have hS_card : #S.edgeFinset = 3 := by
      rw [show S.edgeFinset = {s(.inl 0, .inr 0), s(.inl 0, .inr 1), s(.inl 0, .inr 2)} from by
        ext e; induction e using Sym2.ind with | _ u v =>
        simp only [mem_edgeFinset, S, mem_edgeSet, fromEdgeSet_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        rcases h with h | h | h <;> rw [Sym2.eq_iff] at h <;>
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp]
      decide
    have hle : #S.edgeFinset ≤ bipartiteExtremalNumberSymm 3 F := by
      have h1 := card_edgeFinset_le_bipartiteExtremalNumber hS_le hS_free
      simp only [Fintype.card_fin] at h1
      rw [← bipartiteExtremalNumberSymm_def] at h1
      convert h1
    exact hS_card.symm.trans_le hle
  exact ⟨le_antisymm hex3_le hex3_ge, le_antisymm hb_le hb_ge⟩

end Papers.arxiv_2502_09052
