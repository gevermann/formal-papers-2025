module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Automorphisms and
   quotients of 2-colored quasi best match graphs", arXiv:2502.18944 (v1),
   https://arxiv.org/abs/2502.18944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18944.QuotientWitnesses

import Mathlib.Tactic.FinCases

/-!
# Repaired Figure 3 Witnesses for Nontrivial Full `Aut_I`-Quotient Automorphisms

This module constructs repaired 2-qBMGs (both disconnected on `8` vertices matching the `|Aut_I| =
36` orbit profile of Figure 3 and connected on `6` vertices) whose full `Aut_I`-quotient admits a
nontrivial color-preserving automorphism, repairing the Figure 3 caption erratum (`L214`) of
Annachiara Korchmaros, "Automorphisms and quotients of 2-colored quasi best match graphs"
(`arXiv:2502.18944v1`), placed in `namespace Papers.arxiv_2502_18944`:

1. **Repaired `8`-vertex witness (`fig3Digraph`, `fig3Digraph_nontrivial_aut_quotient`)**:
   replacing the literal caption quotient `{o₁o₂, o₁o₄, o₃o₂, o₄o₃}` by `{o₁o₂, o₂o₁, o₃o₄, o₄o₃}`
   produces the 2-qBMG `0 ↔ 7 ⊔ {1,2,3} ↔ {4,5,6}` with `|Aut_I| = 36`, exact orbits `{0}`,
   `{7}`, `{1,2,3}`, `{4,5,6}`, and nontrivial `(o₁ o₃)(o₂ o₄) ∈ Aut_I(D / Aut_I(D))`.
2. **Connected `6`-vertex witness (`fig3ConnectedDigraph`,
   `fig3ConnectedDigraph_nontrivial_aut_quotient`)**: `0 → 5, 1 → {3,4}, 2 → {0,1}` is connected,
   has orbits `{0}`, `{1}`, `{2}`, `{3,4}`, `{5}`, and admits `(0 1)(3 4)` on its quotient.

## Main declarations

- `Papers.arxiv_2502_18944.fig3Digraph`,
  `Papers.arxiv_2502_18944.fig3Digraph_nontrivial_aut_quotient`
- `Papers.arxiv_2502_18944.fig3ConnectedDigraph`,
  `Papers.arxiv_2502_18944.fig3ConnectedDigraph_nontrivial_aut_quotient`

## Source correspondence (`main_arxiv.tex`)

- `L211-216` (`Figure 3`, `figura9`, repaired witnesses): `fig3Digraph`,
  `fig3Digraph_nontrivial_aut_quotient`, `fig3ConnectedDigraph`,
  `fig3ConnectedDigraph_nontrivial_aut_quotient`.

## Formalization Notes

- Companion repaired witnesses to `fig3Caption_trivial_quotient_aut` in `QuotientWitnesses.lean`
  for the Figure 3 caption (`L214`, `arXiv:2502.18944v1`).
-/

@[expose] public section

namespace Papers.arxiv_2502_18944

open Digraph

/-! ### 1. Repaired `8`-Vertex Witness (`|Aut_I| = 36`, Disconnected) -/

section RepairedFigure3

/-- Repaired `8`-vertex 2-qBMG (`0 ↔ 7 ⊔ {1,2,3} ↔ {4,5,6}`) matching Figure 3's `|Aut_I| = 36`
orbit profile `{0}`, `{7}`, `{1,2,3}`, `{4,5,6}`, whose full `Aut_I`-quotient is `0 ↔ 2 ⊔ 1 ↔ 3`
admitting the nontrivial color-preserving automorphism `(o₁ o₃)(o₂ o₄)`. -/
def fig3Digraph : Digraph (Fin 8) where
  Adj u v :=
    (u = 0 ∧ v = 7) ∨ (u = 7 ∧ v = 0) ∨
    ((u = 1 ∨ u = 2 ∨ u = 3) ∧ (v = 4 ∨ v = 5 ∨ v = 6)) ∨
    ((u = 4 ∨ u = 5 ∨ u = 6) ∧ (v = 1 ∨ v = 2 ∨ v = 3))

private instance : DecidableRel fig3Digraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ v = 7) ∨ (u = 7 ∧ v = 0) ∨
    ((u = 1 ∨ u = 2 ∨ u = 3) ∧ (v = 4 ∨ v = 5 ∨ v = 6)) ∨
    ((u = 4 ∨ u = 5 ∨ u = 6) ∧ (v = 1 ∨ v = 2 ∨ v = 3))))

private def fig3Quot : Digraph (Fin 4) where
  Adj a b := (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)

private instance : DecidableRel fig3Quot.Adj := fun a b ↦
  inferInstanceAs (Decidable (
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)))

private lemma fig3_adj_iff (u v : Fin 8) :
    fig3Digraph.Adj u v ↔ fig3Quot.Adj (fig3Cls u) (fig3Cls v) := by revert u v; decide

private lemma isTwoQBMG_fig3Quot : IsTwoQBMG fig3Quot {0, 1} {2, 3} := by
  have hbip : fig3Quot.IsBipartiteWith {0, 1} {2, 3} :=
    ⟨Set.disjoint_left.mpr fun v h1 h2 ↦ by fin_cases v <;> simp_all,
      by ext v; fin_cases v <;> simp, fun u v hadj ↦ by
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
  · exact fun u v w t hut hvw htw ↦ by revert u v w t hut hvw htw; decide
  · exact fun u v w t huv hvw hwt ↦ by revert u v w t huv hvw hwt; decide
  · intro u v w huw hvw
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      first | exact absurd huw (by decide) | exact absurd hvw (by decide) | exact .inl (fun _ h ↦ h)

/-- `fig3Digraph` is a 2-qBMG with `|Aut_I| = 36` and a nontrivial color-preserving automorphism on
its full `Aut_I`-quotient. -/
theorem fig3Digraph_nontrivial_aut_quotient :
    IsTwoQBMG fig3Digraph {0, 1, 2, 3} {4, 5, 6, 7} ∧
    Nat.card (fig3Digraph.colorPreservingAut {0, 1, 2, 3}) = 36 ∧
    Nontrivial ((fig3Digraph.orbitQuotient
        (fig3Digraph.colorPreservingAut {0, 1, 2, 3})).colorPreservingAut
      (fig3Digraph.orbitQuotientHom
        (fig3Digraph.colorPreservingAut {0, 1, 2, 3}) '' {0, 1, 2, 3})) := by
  let G₃ := fig3Digraph.colorPreservingAut {0, 1, 2, 3}
  have hbip : fig3Digraph.IsBipartiteWith {0, 1, 2, 3} {4, 5, 6, 7} :=
    ⟨Set.disjoint_left.mpr fun v h1 h2 ↦ by fin_cases v <;> simp_all,
      by ext v; fin_cases v <;> simp, fun u v hadj ↦ by
        fin_cases u <;> fin_cases v <;> revert hadj <;> decide⟩
  have hD : IsTwoQBMG fig3Digraph {0, 1, 2, 3} {4, 5, 6, 7} := by
    refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
    · intro u v w t hut hvw htw
      rcases isTwoQBMG_fig3Quot.hasN1 ((fig3_adj_iff u t).mp hut) ((fig3_adj_iff v w).mp hvw)
          ((fig3_adj_iff t w).mp htw) with h | h
      · exact .inl ((fig3_adj_iff u v).mpr h)
      · exact .inr ((fig3_adj_iff v u).mpr h)
    · exact fun u v w t huv hvw hwt ↦ (fig3_adj_iff u t).mpr (isTwoQBMG_fig3Quot.hasN2
        ((fig3_adj_iff u v).mp huv) ((fig3_adj_iff v w).mp hvw) ((fig3_adj_iff w t).mp hwt))
    · intro u v w huw hvw
      rcases (hasN3_iff_adj.mp isTwoQBMG_fig3Quot.hasN3) ((fig3_adj_iff u w).mp huw)
          ((fig3_adj_iff v w).mp hvw) with hsub | hsub
      · exact .inl fun x hx ↦ (fig3_adj_iff v x).mpr (hsub (fig3Cls x) ((fig3_adj_iff u x).mp hx))
      · exact .inr fun x hx ↦ (fig3_adj_iff u x).mpr (hsub (fig3Cls x) ((fig3_adj_iff v x).mp hx))
  have hin0 : ∀ u : Fin 8, fig3Digraph.Adj u 0 → u = 7 := fun u hu ↦ by
    fin_cases u <;> revert hu <;> decide
  have hfix0 : ∀ g : G₃, g.1 0 = 0 := fun g ↦ by
    have hk : ∀ k ∈ ({1, 2, 3} : Set (Fin 8)), g.1 0 ≠ k := fun k hk hgk ↦ by
      have h4k : fig3Digraph.Adj 4 k := by rcases hk with rfl | rfl | rfl <;> decide
      have h5k : fig3Digraph.Adj 5 k := by rcases hk with rfl | rfl | rfl <;> decide
      have h4 : fig3Digraph.Adj (g⁻¹.1 4) 0 := by simpa [← hgk] using g⁻¹.1.map_rel_iff.mpr h4k
      have h5 : fig3Digraph.Adj (g⁻¹.1 5) 0 := by simpa [← hgk] using g⁻¹.1.map_rel_iff.mpr h5k
      exact absurd ((hin0 _ h4).trans (hin0 _ h5).symm) (g⁻¹.1.injective.ne (by decide))
    rcases (g.2 0).mpr (by simp) with h | h | h | h
    · exact h
    · exact absurd h (hk 1 (by simp))
    · exact absurd h (hk 2 (by simp))
    · exact absurd h (hk 3 (by simp))
  have hfix7 : ∀ g : G₃, g.1 7 = 7 := fun g ↦ by
    have h70 : fig3Digraph.Adj (g.1 7) 0 := by
      simpa [hfix0 g] using g.1.map_rel_iff.mpr (by decide : fig3Digraph.Adj 7 0)
    exact hin0 _ h70
  let U₁ : Finset (Fin 8) := {1, 2, 3}
  let W₁ : Finset (Fin 8) := {4, 5, 6}
  have hdisjUW : Disjoint U₁ W₁ := by decide
  have hclsU : ∀ x ∈ U₁, fig3Cls x = 1 := fun x hx ↦ by revert x hx; decide
  have hclsW : ∀ x ∈ W₁, fig3Cls x = 3 := fun x hx ↦ by revert x hx; decide
  let mkFun (a : Equiv.Perm U₁) (b : Equiv.Perm W₁) (x : Fin 8) : Fin 8 :=
    if hxU : x ∈ U₁ then (a ⟨x, hxU⟩).1
    else if hxW : x ∈ W₁ then (b ⟨x, hxW⟩).1 else x
  have mkFun_U (a : Equiv.Perm U₁) (b : Equiv.Perm W₁) {x : Fin 8} (hx : x ∈ U₁) :
      mkFun a b x = (a ⟨x, hx⟩).1 := dite_eq_left_of_eq_true (eq_true hx)
  have mkFun_W' (a : Equiv.Perm U₁) (b : Equiv.Perm W₁) {x : Fin 8} (hx : x ∈ W₁) :
      mkFun a b x = (b ⟨x, hx⟩).1 := by
    have hnotU : x ∉ U₁ := Finset.disjoint_right.mp hdisjUW hx
    simp only [mkFun, hnotU, ↓reduceDIte, hx]
  have mkFun_other (a : Equiv.Perm U₁) (b : Equiv.Perm W₁) {x : Fin 8}
      (hxU : x ∉ U₁) (hxW : x ∉ W₁) : mkFun a b x = x := by
    simp only [mkFun, hxU, hxW, ↓reduceDIte]
  let mkAut (pq : Equiv.Perm U₁ × Equiv.Perm W₁) : G₃ :=
    have hleft (a : Equiv.Perm U₁) (b : Equiv.Perm W₁) (x : Fin 8) :
        mkFun a⁻¹ b⁻¹ (mkFun a b x) = x := by
      by_cases hxU : x ∈ U₁
      · rw [mkFun_U a b hxU, mkFun_U a⁻¹ b⁻¹ (a ⟨x, hxU⟩).2]; simp
      · by_cases hxW : x ∈ W₁
        · rw [mkFun_W' a b hxW, mkFun_W' a⁻¹ b⁻¹ (b ⟨x, hxW⟩).2]; simp
        · rw [mkFun_other a b hxU hxW, mkFun_other a⁻¹ b⁻¹ hxU hxW]
    let f : Equiv.Perm (Fin 8) :=
      { toFun := mkFun pq.1 pq.2, invFun := mkFun pq.1⁻¹ pq.2⁻¹
        left_inv := hleft pq.1 pq.2, right_inv := hleft pq.1⁻¹ pq.2⁻¹ }
    have hcls : ∀ x : Fin 8, fig3Cls (f x) = fig3Cls x := fun x ↦ by
      by_cases hxU : x ∈ U₁
      · change fig3Cls (mkFun pq.1 pq.2 x) = fig3Cls x
        rw [mkFun_U _ _ hxU, hclsU _ (pq.1 ⟨x, hxU⟩).2, hclsU x hxU]
      · by_cases hxW : x ∈ W₁
        · change fig3Cls (mkFun pq.1 pq.2 x) = fig3Cls x
          rw [mkFun_W' _ _ hxW, hclsW _ (pq.2 ⟨x, hxW⟩).2, hclsW x hxW]
        · change fig3Cls (mkFun pq.1 pq.2 x) = fig3Cls x
          rw [mkFun_other _ _ hxU hxW]
    have hmemU : ∀ x ∈ U₁, x ∈ ({0, 1, 2, 3} : Set (Fin 8)) := by decide
    have hmemW : ∀ x ∈ W₁, x ∉ ({0, 1, 2, 3} : Set (Fin 8)) := by decide
    ⟨⟨f, fun {u v} ↦ by rw [fig3_adj_iff, fig3_adj_iff, hcls u, hcls v]⟩, fun v ↦ by
      by_cases hvU : v ∈ U₁
      · change mkFun pq.1 pq.2 v ∈ _ ↔ _
        rw [mkFun_U _ _ hvU]
        exact iff_of_true (hmemU _ (pq.1 ⟨v, hvU⟩).2) (hmemU _ hvU)
      · by_cases hvW : v ∈ W₁
        · change mkFun pq.1 pq.2 v ∈ _ ↔ _
          rw [mkFun_W' _ _ hvW]
          exact iff_of_false (hmemW _ (pq.2 ⟨v, hvW⟩).2) (hmemW _ hvW)
        · change mkFun pq.1 pq.2 v ∈ _ ↔ _
          rw [mkFun_other _ _ hvU hvW]⟩
  have hgU₁ : ∀ (g : G₃) (x : Fin 8), g.1 x ∈ U₁ ↔ x ∈ U₁ := fun g x ↦ by
    have hmem := g.2 x
    have h0 : g.1 x ≠ 0 ↔ x ≠ 0 := not_congr
      ⟨fun hx ↦ g.1.injective (hx.trans (hfix0 g).symm), fun hx ↦ hx ▸ hfix0 g⟩
    have hunion : ({0, 1, 2, 3} : Set (Fin 8)) = insert 0 (U₁ : Set (Fin 8)) := by
      ext y; fin_cases y <;> decide
    have hnot0 : ∀ y ∈ U₁, y ≠ 0 := by decide
    rw [hunion, Set.mem_insert_iff, Set.mem_insert_iff] at hmem
    exact ⟨fun hgx ↦ (hmem.mp (.inr hgx)).resolve_left (h0.mp (hnot0 _ hgx)),
      fun hx ↦ (hmem.mpr (.inr hx)).resolve_left (h0.mpr (hnot0 _ hx))⟩
  have hgW₁ : ∀ (g : G₃) (x : Fin 8), g.1 x ∈ W₁ ↔ x ∈ W₁ := fun g x ↦ by
    have hmem := hbip.mem_colorPreservingAut_iff_right.mp g.2 x
    have h7 : g.1 x ≠ 7 ↔ x ≠ 7 := not_congr
      ⟨fun hx ↦ g.1.injective (hx.trans (hfix7 g).symm), fun hx ↦ hx ▸ hfix7 g⟩
    have hunion : ({4, 5, 6, 7} : Set (Fin 8)) = insert 7 (W₁ : Set (Fin 8)) := by
      ext y; fin_cases y <;> decide
    have hnot7 : ∀ y ∈ W₁, y ≠ 7 := by decide
    rw [hunion, Set.mem_insert_iff, Set.mem_insert_iff] at hmem
    exact ⟨fun hgx ↦ (hmem.mp (.inr hgx)).resolve_left (h7.mp (hnot7 _ hgx)),
      fun hx ↦ (hmem.mpr (.inr hx)).resolve_left (h7.mpr (hnot7 _ hx))⟩
  let eqv : G₃ ≃ Equiv.Perm U₁ × Equiv.Perm W₁ :=
    { toFun := fun g ↦
        (Equiv.Perm.subtypePerm g.1.toEquiv (hgU₁ g),
          Equiv.Perm.subtypePerm g.1.toEquiv (hgW₁ g))
      invFun := mkAut
      left_inv := fun g ↦ Subtype.ext (RelIso.ext fun x ↦ by
        by_cases hxU : x ∈ U₁
        · change mkFun _ _ x = g.1 x; rw [mkFun_U _ _ hxU]; rfl
        · by_cases hxW : x ∈ W₁
          · change mkFun _ _ x = g.1 x; rw [mkFun_W' _ _ hxW]; rfl
          · have h07 : x = 0 ∨ x = 7 := by fin_cases x <;> simp_all [U₁, W₁]
            change mkFun _ _ x = g.1 x; rw [mkFun_other _ _ hxU hxW]
            rcases h07 with rfl | rfl
            · exact (hfix0 g).symm
            · exact (hfix7 g).symm)
      right_inv := fun pq ↦ Prod.ext
        (Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (mkFun_U pq.1 pq.2 hx))
        (Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (mkFun_W' pq.1 pq.2 hx)) }
  have hcard36 : Nat.card G₃ = 36 := by
    rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_perm, (by decide : Fintype.card U₁ = 3),
      (by decide : Fintype.card W₁ = 3)]
    decide
  have hcase3 : ∀ u v : Fin 8, fig3Cls u = fig3Cls v →
      u = v ∨ (u ∈ U₁ ∧ v ∈ U₁) ∨ (u ∈ W₁ ∧ v ∈ W₁) := by decide
  have hcls_eq : ∀ u v : Fin 8, MulAction.orbitRel G₃ (Fin 8) u v ↔ fig3Cls u = fig3Cls v :=
    fun u v ↦ by
    constructor
    · rintro ⟨g, hg⟩; rw [← hg]; fin_cases v
      · change fig3Cls (g.1 0) = fig3Cls 0; rw [hfix0 g]
      · exact hclsU _ ((hgU₁ g 1).mpr (by decide))
      · exact hclsU _ ((hgU₁ g 2).mpr (by decide))
      · exact hclsU _ ((hgU₁ g 3).mpr (by decide))
      · exact hclsW _ ((hgW₁ g 4).mpr (by decide))
      · exact hclsW _ ((hgW₁ g 5).mpr (by decide))
      · exact hclsW _ ((hgW₁ g 6).mpr (by decide))
      · change fig3Cls (g.1 7) = fig3Cls 7; rw [hfix7 g]
    · intro h; rcases hcase3 u v h with rfl | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨1, rfl⟩
      · refine ⟨mkAut (Equiv.swap ⟨v, hv⟩ ⟨u, hu⟩, 1), ?_⟩
        change mkFun _ _ v = u; rw [mkFun_U _ _ hv]; simp
      · refine ⟨mkAut (1, Equiv.swap ⟨v, hv⟩ ⟨u, hu⟩), ?_⟩
        change mkFun _ _ v = u; rw [mkFun_W' _ _ hv]; simp
  let iso : (fig3Digraph.orbitQuotient G₃).Iso fig3Quot :=
    { toFun := Quotient.lift fig3Cls fun u v h ↦ (hcls_eq u v).mp h
      invFun := fun i ↦ match i with | 0 => ⟦0⟧ | 1 => ⟦1⟧ | 2 => ⟦7⟧ | 3 => ⟦4⟧
      left_inv := fun q ↦ Quotient.inductionOn' q fun v ↦ by
        fin_cases v <;> exact Quotient.sound ((hcls_eq _ _).mpr rfl)
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂' a b fun u v ↦ by
        change fig3Quot.Adj (fig3Cls u) (fig3Cls v) ↔ (fig3Digraph.orbitQuotient G₃).Adj ⟦u⟧ ⟦v⟧
        rw [orbitQuotient_adj_mk]
        exact ⟨fun h ↦ ⟨1, (fig3_adj_iff u v).mpr h⟩, fun ⟨g, hg⟩ ↦ by
          have hcl := (hcls_eq _ v).mp ⟨g, rfl⟩
          change fig3Cls (g.1 v) = fig3Cls v at hcl
          have hg' : fig3Quot.Adj (fig3Cls u) (fig3Cls (g.1 v)) := (fig3_adj_iff _ _).mp hg
          rwa [hcl] at hg'⟩ }
  let sw : fig3Quot.Iso fig3Quot :=
    { toEquiv := Equiv.swap 0 1 * Equiv.swap 2 3
      map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide }
  let τ : (fig3Digraph.orbitQuotient G₃).colorPreservingAut (fig3Digraph.orbitQuotientHom G₃ ''
      {0, 1, 2, 3}) :=
    ⟨RelIso.trans (RelIso.trans iso sw) (RelIso.symm iso), fun q ↦ by
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      have hcls0123 : ∀ v : Fin 8, v ∈ ({0, 1, 2, 3} : Set (Fin 8)) ↔
          fig3Cls v ∈ ({0, 1} : Set (Fin 4)) := by decide
      have himg : iso '' (fig3Digraph.orbitQuotientHom G₃ '' {0, 1, 2, 3}) = {0, 1} := by
        ext i; constructor
        · rintro ⟨q, ⟨v, hv, rfl⟩, rfl⟩
          exact (hcls0123 v).mp hv
        · intro hi
          fin_cases i
          · exact ⟨⟦0⟧, ⟨0, by simp, rfl⟩, rfl⟩
          · exact ⟨⟦1⟧, ⟨1, by simp, rfl⟩, rfl⟩
          · simp at hi
          · simp at hi
      have hmem_iff : ∀ x, x ∈ fig3Digraph.orbitQuotientHom G₃ '' {0, 1, 2, 3} ↔
          iso x ∈ ({0, 1} : Set (Fin 4)) := fun x ↦ by
        rw [← himg]; exact (iso.injective.mem_set_image).symm
      rw [hmem_iff, hmem_iff]
      simp only [RelIso.trans_apply, RelIso.apply_symm_apply]
      generalize ha : iso ⟦v⟧ = a; fin_cases a <;> decide⟩
  refine ⟨hD, hcard36, ⟨⟨τ, 1, fun h ↦ ?_⟩⟩⟩
  have h1 : iso (τ.1 ⟦0⟧) =
      iso ((1 : (fig3Digraph.orbitQuotient G₃).colorPreservingAut _).1 ⟦0⟧) :=
    congrArg (fun g ↦ iso (g.1 ⟦0⟧)) h
  simp only [τ, RelIso.trans_apply, RelIso.apply_symm_apply, Subgroup.coe_one, RelIso.coe_one,
    id_eq, iso, sw, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
    Quotient.lift_mk] at h1
  exact absurd h1 (by decide)

end RepairedFigure3

/-! ### 2. Connected `6`-Vertex Witness -/

section ConnectedFigure3

/-- Connected `6`-vertex 2-qBMG (`0→5`, `1→3`, `1→4`, `2→0`, `2→1`) whose full `Aut_I`-quotient
(`5` vertices) is connected and has a nontrivial color-preserving automorphism `(0 1)(3 4)`. -/
def fig3ConnectedDigraph : Digraph (Fin 6) where
  Adj u v := (u = 0 ∧ v = 5) ∨ (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (u = 2 ∧ (v = 0 ∨ v = 1))

private instance : DecidableRel fig3ConnectedDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ v = 5) ∨ (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (u = 2 ∧ (v = 0 ∨ v = 1))))

private def fig3ConnCls : Fin 6 → Fin 5
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 4

private def fig3ConnQuot : Digraph (Fin 5) where
  Adj a b := (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ (b = 0 ∨ b = 1))

private instance : DecidableRel fig3ConnQuot.Adj := fun a b ↦
  inferInstanceAs (Decidable ((a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ (b = 0 ∨ b = 1))))

/-- `fig3ConnectedDigraph` is connected and a 2-qBMG whose full `Aut_I`-quotient admits a
nontrivial color-preserving automorphism. -/
theorem fig3ConnectedDigraph_nontrivial_aut_quotient :
    fig3ConnectedDigraph.toSimpleGraphInclusive.Connected ∧
    IsTwoQBMG fig3ConnectedDigraph {0, 1} {2, 3, 4, 5} ∧
    Nontrivial ((fig3ConnectedDigraph.orbitQuotient
        (fig3ConnectedDigraph.colorPreservingAut {0, 1})).colorPreservingAut
      (fig3ConnectedDigraph.orbitQuotientHom
        (fig3ConnectedDigraph.colorPreservingAut {0, 1}) '' {0, 1})) := by
  let Gc := fig3ConnectedDigraph.colorPreservingAut {0, 1}
  have hconn : fig3ConnectedDigraph.toSimpleGraphInclusive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h20 : fig3ConnectedDigraph.toSimpleGraphInclusive.Adj 2 0 := by
      simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, fig3ConnectedDigraph]
    have h21 : fig3ConnectedDigraph.toSimpleGraphInclusive.Adj 2 1 := by
      simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, fig3ConnectedDigraph]
    have h05 : fig3ConnectedDigraph.toSimpleGraphInclusive.Adj 0 5 := by
      simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, fig3ConnectedDigraph]
    have h13 : fig3ConnectedDigraph.toSimpleGraphInclusive.Adj 1 3 := by
      simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, fig3ConnectedDigraph]
    have h14 : fig3ConnectedDigraph.toSimpleGraphInclusive.Adj 1 4 := by
      simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, fig3ConnectedDigraph]
    have hr : ∀ x : Fin 6, fig3ConnectedDigraph.toSimpleGraphInclusive.Reachable 2 x := fun x ↦ by
      fin_cases x
      · exact h20.reachable
      · exact h21.reachable
      · exact .refl _
      · exact h21.reachable.trans h13.reachable
      · exact h21.reachable.trans h14.reachable
      · exact h20.reachable.trans h05.reachable
    exact (hr u).symm.trans (hr v)
  have hbip : fig3ConnectedDigraph.IsBipartiteWith {0, 1} {2, 3, 4, 5} :=
    ⟨Set.disjoint_left.mpr fun v h1 h2 ↦ by fin_cases v <;> simp_all,
      by ext v; fin_cases v <;> simp, fun u v hadj ↦ by
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp⟩
  have hD : IsTwoQBMG fig3ConnectedDigraph {0, 1} {2, 3, 4, 5} := by
    refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
    · intro u v w t hut hvw htw
      rcases hut with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
        rcases htw with ⟨h1, rfl⟩ | ⟨h1, rfl | rfl⟩ | ⟨h1, rfl | rfl⟩ <;> simp at h1
      · rcases hvw with ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact .inl (by decide)
        · simp at h
        · simp at h
      · rcases hvw with ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩
        · simp at h
        · exact .inl (by decide)
        · simp at h
      · rcases hvw with ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩
        · simp at h
        · exact .inl (by decide)
        · simp at h
    · intro u v w t huv hvw hwt
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
        rcases hvw with ⟨h1, rfl⟩ | ⟨h1, rfl | rfl⟩ | ⟨h1, rfl | rfl⟩ <;> simp at h1 <;>
        rcases hwt with ⟨h2, rfl⟩ | ⟨h2, rfl | rfl⟩ | ⟨h2, rfl | rfl⟩ <;> simp at h2
    · intro u v w huw hvw
      rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      · rcases hvw with ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact .inl fun _ h ↦ h
        · simp at h
        · simp at h
      · rcases hvw with ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩
        · simp at h
        · exact .inl fun _ h ↦ h
        · simp at h
      · rcases hvw with ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩
        · simp at h
        · exact .inl fun _ h ↦ h
        · simp at h
      · rcases hvw with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩
        · simp at h
        · simp at h
        · exact .inl fun _ h ↦ h
      · rcases hvw with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩
        · simp at h
        · simp at h
        · exact .inl fun _ h ↦ h
  have hadj_iff : ∀ u v : Fin 6,
      fig3ConnectedDigraph.Adj u v ↔ fig3ConnQuot.Adj (fig3ConnCls u) (fig3ConnCls v) := by
    intro u v; fin_cases u <;> fin_cases v <;> decide
  let sw34 : Gc :=
    ⟨⟨Equiv.swap 3 4, fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide⟩,
      fun v ↦ by fin_cases v <;> decide⟩
  have hfix : ∀ g : Gc,
      g.1 0 = 0 ∧ g.1 1 = 1 ∧ g.1 2 = 2 ∧ g.1 5 = 5 := by
    intro g
    have hg0 : g.1 0 = 0 := by
      rcases (g.2 0).mpr (by simp) with h | h
      · exact h
      · have h5 := g.1.map_rel_iff.mpr (by decide : fig3ConnectedDigraph.Adj 0 5)
        have h3 := g.1.map_rel_iff.mpr (by decide : fig3ConnectedDigraph.Adj 1 3)
        have h4 := g.1.map_rel_iff.mpr (by decide : fig3ConnectedDigraph.Adj 1 4)
        rw [h] at h5
        have h10 : g.1 1 = 0 := by
          rcases (g.2 1).mpr (by simp) with h1 | h1
          · exact h1
          · exact absurd (h1.trans h.symm) (g.1.injective.ne (by decide))
        rw [h10] at h3 h4
        have : ∀ y : Fin 6, fig3ConnectedDigraph.Adj 0 y → y = 5 := by decide
        exact absurd ((this _ h3).trans (this _ h4).symm) (g.1.injective.ne (by decide))
    have hg1 : g.1 1 = 1 := by
      rcases (g.2 1).mpr (by simp) with h | h
      · exact absurd (h.trans hg0.symm) (g.1.injective.ne (by decide))
      · exact h
    have hg5 : g.1 5 = 5 := by
      have h05 := g.1.map_rel_iff.mpr (by decide : fig3ConnectedDigraph.Adj 0 5)
      rw [hg0] at h05
      have : ∀ y : Fin 6, fig3ConnectedDigraph.Adj 0 y → y = 5 := by decide
      exact this _ h05
    have hg2 : g.1 2 = 2 := by
      have h20 := g.1.map_rel_iff.mpr (by decide : fig3ConnectedDigraph.Adj 2 0)
      rw [hg0] at h20
      have : ∀ y : Fin 6, fig3ConnectedDigraph.Adj y 0 → y = 2 := by decide
      exact this _ h20
    exact ⟨hg0, hg1, hg2, hg5⟩
  have hcls_eq : ∀ u v : Fin 6, MulAction.orbitRel Gc (Fin 6) u v ↔
      fig3ConnCls u = fig3ConnCls v := fun u v ↦ by
    constructor
    · rintro ⟨g, hg⟩; rw [← hg]
      obtain ⟨h0, h1, h2, h5⟩ := hfix g
      fin_cases v
      · change fig3ConnCls (g.1 0) = fig3ConnCls 0; rw [h0]
      · change fig3ConnCls (g.1 1) = fig3ConnCls 1; rw [h1]
      · change fig3ConnCls (g.1 2) = fig3ConnCls 2; rw [h2]
      · have : g.1 3 ∈ ({3, 4} : Set (Fin 6)) := by
          rcases (hbip.mem_colorPreservingAut_iff_right.mp g.2 3).mpr (by simp) with h | h | h | h
          · exact absurd (h.trans h2.symm) (g.1.injective.ne (by decide))
          · exact .inl h
          · exact .inr h
          · exact absurd (h.trans h5.symm) (g.1.injective.ne (by decide))
        change fig3ConnCls (g.1 3) = fig3ConnCls 3
        rcases this with h | h <;> rw [h]; rfl
      · have : g.1 4 ∈ ({3, 4} : Set (Fin 6)) := by
          rcases (hbip.mem_colorPreservingAut_iff_right.mp g.2 4).mpr (by simp) with h | h | h | h
          · exact absurd (h.trans h2.symm) (g.1.injective.ne (by decide))
          · exact .inl h
          · exact .inr h
          · exact absurd (h.trans h5.symm) (g.1.injective.ne (by decide))
        change fig3ConnCls (g.1 4) = fig3ConnCls 4
        rcases this with h | h <;> rw [h]; rfl
      · change fig3ConnCls (g.1 5) = fig3ConnCls 5; rw [h5]
    · intro h
      have hc : (u = v) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by
        fin_cases u <;> fin_cases v <;> revert h <;> decide
      rcases hc with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨sw34, by decide⟩
      · exact ⟨sw34, by decide⟩
  let iso : (fig3ConnectedDigraph.orbitQuotient Gc).Iso fig3ConnQuot :=
    { toFun := Quotient.lift fig3ConnCls fun u v h ↦ (hcls_eq u v).mp h
      invFun := fun i ↦ match i with | 0 => ⟦0⟧ | 1 => ⟦1⟧ | 2 => ⟦2⟧ | 3 => ⟦3⟧ | 4 => ⟦5⟧
      left_inv := fun q ↦ Quotient.inductionOn' q fun v ↦ by
        fin_cases v <;> exact Quotient.sound ((hcls_eq _ _).mpr rfl)
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂' a b fun u v ↦ by
        change fig3ConnQuot.Adj (fig3ConnCls u) (fig3ConnCls v) ↔
          (fig3ConnectedDigraph.orbitQuotient Gc).Adj ⟦u⟧ ⟦v⟧
        rw [orbitQuotient_adj_mk]
        exact ⟨fun h ↦ ⟨1, (hadj_iff u v).mpr h⟩, fun ⟨g, hg⟩ ↦ by
          have hcl := (hcls_eq _ v).mp ⟨g, rfl⟩
          change fig3ConnCls (g.1 v) = fig3ConnCls v at hcl
          have hg' : fig3ConnQuot.Adj (fig3ConnCls u) (fig3ConnCls (g.1 v)) :=
            (hadj_iff _ _).mp hg
          rwa [hcl] at hg'⟩ }
  let swQ : fig3ConnQuot.Iso fig3ConnQuot :=
    { toEquiv := Equiv.swap 0 1 * Equiv.swap 3 4
      map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide }
  let τ : (fig3ConnectedDigraph.orbitQuotient Gc).colorPreservingAut
      (fig3ConnectedDigraph.orbitQuotientHom Gc '' {0, 1}) :=
    ⟨RelIso.trans (RelIso.trans iso swQ) (RelIso.symm iso), fun q ↦ by
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      have himg : iso '' (fig3ConnectedDigraph.orbitQuotientHom Gc '' {0, 1}) = {0, 1} := by
        ext i; fin_cases i <;> simp [iso, fig3ConnCls]
      have hmem_iff : ∀ x, x ∈ fig3ConnectedDigraph.orbitQuotientHom Gc '' {0, 1} ↔
          iso x ∈ ({0, 1} : Set (Fin 5)) := fun x ↦ by
        rw [← himg]; exact (iso.injective.mem_set_image).symm
      rw [hmem_iff, hmem_iff]
      simp only [RelIso.trans_apply, RelIso.apply_symm_apply]
      generalize ha : iso ⟦v⟧ = a; fin_cases a <;> decide⟩
  refine ⟨hconn, hD, ⟨⟨τ, 1, fun h ↦ ?_⟩⟩⟩
  have h1 : iso (τ.1 ⟦0⟧) =
      iso ((1 : (fig3ConnectedDigraph.orbitQuotient Gc).colorPreservingAut _).1 ⟦0⟧) :=
    congrArg (fun g ↦ iso (g.1 ⟦0⟧)) h
  simp only [τ, RelIso.trans_apply, RelIso.apply_symm_apply, Subgroup.coe_one, RelIso.coe_one,
    id_eq, iso, swQ, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
    Quotient.lift_mk, fig3ConnCls] at h1
  exact absurd h1 (by decide)

end ConnectedFigure3

end Papers.arxiv_2502_18944
