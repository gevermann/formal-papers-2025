module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Huang, Ying Ying Ye, "Chordal signed
   graphs and signed bigraphs", arXiv:2512.14886, https://arxiv.org/abs/2512.14886. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14886.Forbidden
public import Papers.arxiv_2512_14886.NonSeparableZ

import Papers.arxiv_2512_14886.ForbiddenBip
import Papers.arxiv_2512_14886.ForbiddenProps
import Mathlib.Tactic.FinCases

/-!
# Separator-Aware `Z₁`/`Z₂` Elimination and Cases 1–2 for Tadpole Witnesses

Proves separator-aware versions of the `Z₁` and `Z₂` elimination lemmas (`nonseparableZ1_with_sep`,
`nonseparableZ2_with_sep`) together with Cases 1–2 (`s1_case1`, `s1_case2`) of Lemma `s1` from
Section 4.2 of Huang and Ye (`arXiv:2512.14886`).
-/

public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

section Helpers

private lemma coe_ne {V : Type*} {S : Set V} {n : ℕ} {e : Fin n ≃ S}
    {i j : Fin n} (h : i ≠ j) : (e i).1 ≠ (e j).1 :=
  Subtype.coe_ne_coe.mpr (e.injective.ne h)

private lemma lt_left_of_adj_not_adj {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y} (hord : G.IsCanonicalOrdering x y)
    {i₁ i₂ : Fin α} {w : V} (h₁ : G.Adj (x i₁).1 w) (h₂ : ¬ G.Adj (x i₂).1 w) : i₁ < i₂ := by
  by_contra hle; push Not at hle; exact h₂ (hord.2.2.1 hle h₁)

private lemma lt_right_of_adj_not_adj {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y} (hord : G.IsCanonicalOrdering x y)
    {u : V} {j₁ j₂ : Fin β} (h₁ : G.Adj u (y j₁).1) (h₂ : ¬ G.Adj u (y j₂).1) : j₂ < j₁ := by
  by_contra hle; push Not at hle; exact h₂ ((hord.2.2.2 hle h₁.symm).symm)

private lemma notMem_S_of_negAdj {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (hS : G.IsPositiveBiclique X Y S)
    {u v : V} (hneg : G.NegAdj u v) (hu : u ∈ S) : v ∉ S := by
  intro hv
  rcases hXY.mem_of_adj hneg.adj with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
  · exact hneg.not_posAdj (hS ⟨hu, huX⟩ ⟨hv, hvY⟩)
  · exact hneg.not_posAdj (hS ⟨hv, hvX⟩ ⟨hu, huY⟩).symm

private lemma notMem_S_of_not_adj_left {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    (hS : G.IsPositiveBiclique X Y S) {u v : V} (hu : u ∈ X) (hv : v ∈ Y)
    (hnadj : ¬ G.Adj u v) (hvS : v ∈ S) : u ∉ S :=
  fun huS ↦ hnadj (hS ⟨huS, hu⟩ ⟨hvS, hv⟩).adj

private lemma isSimplicialAdj_of_forall_adj {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y}
    (hord : G.toSimpleGraph.IsCanonicalOrdering x y) {u : Fin α} {r : Fin β}
    (hadj : G.Adj (x u).1 (y r).1)
    (huniv : ∀ (a : Fin α) (b : Fin β), G.Adj (x a).1 (y r).1 → G.Adj (x a).1 (y b).1) :
    G.toSimpleGraph.IsSimplicialAdj (x u).1 (y r).1 := by
  refine ⟨hadj, fun p hp q hq ↦ ?_⟩
  let i : Fin α := x.symm ⟨p, hord.1.mem_of_mem_adj' (y r).2 hp.1.symm⟩
  let j : Fin β := y.symm ⟨q, hord.1.mem_of_mem_adj (x u).2 hq.1⟩
  have hpi : (x i).1 = p := by simp [i]
  have hqj : (y j).1 = q := by simp [j]
  exact hpi ▸ hqj ▸ huniv i j (hpi.symm ▸ hp.1.symm)

private lemma exists_witness_of_not_all {V : Type*} {G : SignedSimpleGraph V}
    {X Y : Set V} {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y}
    (hord : G.toSimpleGraph.IsCanonicalOrdering x y) {R : V → V → Prop} {i : Fin α} {j : Fin β}
    (hnot : ¬ ∀ ⦃u⦄, u ∈ G.neighborSet (y j).1 \ {(x i).1} →
      ∀ ⦃w⦄, w ∈ G.neighborSet (x i).1 \ {(y j).1} → R u w) :
    ∃ (a : Fin α) (b : Fin β), a ≠ i ∧ b ≠ j ∧
      G.Adj (x a).1 (y j).1 ∧ G.Adj (x i).1 (y b).1 ∧ ¬ R (x a).1 (y b).1 := by
  push Not at hnot; obtain ⟨u, hu, w, hw, hnr⟩ := hnot
  let a : Fin α := x.symm ⟨u, hord.1.mem_of_mem_adj' (y j).2 hu.1.symm⟩
  let b : Fin β := y.symm ⟨w, hord.1.mem_of_mem_adj (x i).2 hw.1⟩
  have hua : (x a).1 = u := by simp [a]
  have hwb : (y b).1 = w := by simp [b]
  exact ⟨a, b, fun h ↦ hu.2 (hua.symm.trans (congrArg (fun t ↦ (x t).1) h)),
    fun h ↦ hw.2 (hwb.symm.trans (congrArg (fun t ↦ (y t).1) h)),
    hua ▸ hu.1.symm, hwb ▸ hw.1, fun hr ↦ hnr (hua ▸ hwb ▸ hr)⟩

private lemma exists_not_posAdj_of_not_isSignedSimplicialAdj {V : Type*} {G : SignedSimpleGraph V}
    {X Y : Set V} {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y}
    (hord : G.toSimpleGraph.IsCanonicalOrdering x y) {i : Fin α} {j : Fin β}
    (hadj : G.Adj (x i).1 (y j).1) (hnosim : ¬ G.IsSignedSimplicialAdj (x i).1 (y j).1) :
    ∃ (a : Fin α) (b : Fin β), a ≠ i ∧ b ≠ j ∧
      G.Adj (x a).1 (y j).1 ∧ G.Adj (x i).1 (y b).1 ∧ ¬ G.PosAdj (x a).1 (y b).1 :=
  exists_witness_of_not_all hord fun h ↦ hnosim ⟨hadj, h⟩

private lemma exists_max_fin {n : ℕ} (P : Fin n → Prop)
    (hex : ∃ i, P i) : ∃ m, P m ∧ ∀ {i}, P i → i ≤ m := by
  classical
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Fin.val
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  exact ⟨m, (Finset.mem_filter.mp hm).2,
    fun hi ↦ Fin.le_def.mpr (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))⟩

end Helpers

section SeparatorZ

/-- Separator-aware `Z₁` elimination: if `Z₁` embeds with `xᵢ, xⱼ, xₖ, yᵣ ∉ S` and
`xᵢ, xⱼ ∈ N(y₀)` into a chordal non-separable signed bigraph whose edges outside `S` are never
signed simplicial, then `G` contains `W₂` with exactly its degree-`1` leaf in `S`. -/
theorem nonseparableZ1_with_sep {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y}
    (hG : G.IsChordalSignedBigraph) (hns : G.IsNonSeparableBigraph)
    (hXY_ord : G.toSimpleGraph.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ G.toSimpleGraph.IsIsolated v) (hβ : 0 < β)
    (hS_bic : G.IsPositiveBiclique X Y S)
    (hGc_nosim : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → ¬ G.IsSignedSimplicialAdj u v)
    {i j k : Fin α} {l r : Fin β}
    (hiS : (x i).1 ∉ S) (hjS : (x j).1 ∉ S) (hkS : (x k).1 ∉ S) (hrS : (y r).1 ∉ S)
    (hi0 : G.Adj (x i).1 (y ⟨0, hβ⟩).1) (hj0 : G.Adj (x j).1 (y ⟨0, hβ⟩).1)
    (hm : G.MatchesTemplate Z1 ![(y l).1, (y r).1, (x i).1, (x j).1, (x k).1]) :
    ContainsTemplateAt G W2 S {2} := by
  classical
  have hfree := IsChordalSignedBigraph.isCalFFree hG
  obtain ⟨k, ⟨hkS, hm⟩, hk_le⟩ := exists_max_fin (fun k' : Fin α ↦ (x k').1 ∉ S ∧
    G.MatchesTemplate Z1 ![(y l).1, (y r).1, (x i).1, (x j).1, (x k').1]) ⟨k, hkS, hm⟩
  have ne_lr : l ≠ r := fun h ↦ (hm.1.ne (by decide : (0 : Fin 5) ≠ 1)) (by simp [h])
  have ne_ij : i ≠ j := fun h ↦ (hm.1.ne (by decide : (2 : Fin 5) ≠ 3)) (by simp [h])
  have ne_ik : i ≠ k := fun h ↦ (hm.1.ne (by decide : (2 : Fin 5) ≠ 4)) (by simp [h])
  have ne_jk : j ≠ k := fun h ↦ (hm.1.ne (by decide : (3 : Fin 5) ≠ 4)) (by simp [h])
  have nadj_kl : ¬ G.Adj (x k).1 (y l).1 :=
    fun h ↦ ((hm.2.1 0 4).not.mp (by rw [Z1_adj_iff, edgesZ1_def]; decide)) h.symm
  have neg_ir : G.NegAdj (x i).1 (y r).1 :=
    ((hm.2.2.2 1 2) (by rw [Z1_reqNeg_adj, negZ1_def]; decide)).symm
  have neg_jr : G.NegAdj (x j).1 (y r).1 :=
    ((hm.2.2.2 1 3) (by rw [Z1_reqNeg_adj, negZ1_def]; decide)).symm
  have adj_kr : G.Adj (x k).1 (y r).1 :=
    ((hm.2.1 1 4).mp (by rw [Z1_adj_iff, edgesZ1_def]; decide)).symm
  have hbasic := basic_non_sep hns hXY_ord hiso (Fin.pos k) hβ
  have hi_all : ∀ q : Fin β, G.Adj (x i).1 (y q).1 := fun q ↦
    (hbasic.2.1 i hi0).symm.subset (y q).2
  have hj_all : ∀ q : Fin β, G.Adj (x j).1 (y q).1 := fun q ↦
    (hbasic.2.1 j hj0).symm.subset (y q).2
  have witnessW2 : ∀ {u : Fin α}, ¬ G.Adj (x u).1 (y l).1 → G.Adj (x u).1 (y r).1 →
      ((x u).1 ∈ S → ContainsTemplateAt G W2 S {2}) := by
    intro u hnul hur huS
    have hlS : (y l).1 ∉ S := fun h ↦ hnul (hS_bic ⟨huS, (x u).2⟩ ⟨h, (y l).2⟩).adj
    have hui : i ≠ u := fun h ↦ hnul (h ▸ hi_all l)
    have huj : j ≠ u := fun h ↦ hnul (h ▸ hj_all l)
    exact containsTemplateAt_W2_of hXY_ord.1.symm (y l).2 (y r).2 (x u).2 (x i).2 (x j).2
      (coe_ne ne_lr) (coe_ne hui.symm) (coe_ne huj.symm) (coe_ne ne_ij) hlS hrS huS hiS hjS
      (fun h ↦ hnul h.symm) neg_ir.symm neg_jr.symm (hi_all l).symm (hj_all l).symm hur.symm
  by_cases hsim_kr : G.toSimpleGraph.IsSimplicialAdj (x k).1 (y r).1; swap
  · obtain ⟨k', _, hkk', _, hk'r, _, _⟩ := hbasic.2.2.2.2 k r adj_kr hsim_kr
    have hnk'l : ¬ G.Adj (x k').1 (y l).1 := fun h ↦ nadj_kl (hXY_ord.2.2.1 hkk'.le h)
    by_cases hk'S : (x k').1 ∈ S
    · exact witnessW2 hnk'l hk'r hk'S
    · have hk'i : i ≠ k' := fun h ↦ hnk'l (h ▸ hi_all l)
      have hk'j : j ≠ k' := fun h ↦ hnk'l (h ▸ hj_all l)
      have hm' := matchesTemplate_Z1_of hXY_ord.1 (y l).2 (y r).2 (x i).2 (x j).2 (x k').2
        (coe_ne ne_lr) (coe_ne ne_ij) (coe_ne hk'i) (coe_ne hk'j)
        hnk'l neg_ir.symm neg_jr.symm (hi_all l).symm (hj_all l).symm hk'r.symm
      exact False.elim (hkk'.not_ge (hk_le ⟨hk'S, hm'⟩))
  obtain ⟨a, b, hak, hbr, har, hkb, hab⟩ :=
    exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_kr
      (hGc_nosim _ _ hkS hrS adj_kr)
  have hbl : b ≠ l := fun h ↦ nadj_kl (h ▸ hkb)
  by_cases hal : G.Adj (x a).1 (y l).1
  · refine False.elim (hfree.2.2.2.2.1 ?_)
    by_cases hai : a ≠ i
    · exact containsTemplate_F5_of hXY_ord.1 (x k).2 (x i).2 (x a).2 (y r).2 (y b).2 (y l).2
        (coe_ne ne_ik.symm) (coe_ne hak.symm) (coe_ne hai.symm) (coe_ne hbr.symm)
        (coe_ne ne_lr.symm) (coe_ne hbl) nadj_kl neg_ir hab adj_kr hkb (hi_all b) (hi_all l) har hal
    · push Not at hai
      exact containsTemplate_F5_of hXY_ord.1 (x k).2 (x j).2 (x a).2 (y r).2 (y b).2 (y l).2
        (coe_ne ne_jk.symm) (coe_ne hak.symm) (coe_ne (hai ▸ ne_ij).symm) (coe_ne hbr.symm)
        (coe_ne ne_lr.symm) (coe_ne hbl) nadj_kl neg_jr hab adj_kr hkb (hj_all b) (hj_all l) har hal
  · by_cases haS : (x a).1 ∈ S
    · exact witnessW2 hal har haS
    · have hai : a ≠ i := fun h ↦ hal (h ▸ hi_all l)
      have haj : a ≠ j := fun h ↦ hal (h ▸ hj_all l)
      by_cases hsim_ar : G.toSimpleGraph.IsSimplicialAdj (x a).1 (y r).1
      · obtain ⟨c, d, hca, hdr, hcr, had, hcd⟩ :=
          exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_ar
            (hGc_nosim _ _ haS hrS har)
        by_cases hcb : G.Adj (x c).1 (y b).1
        · by_cases hdb : d = b
          · by_cases hci : c = i
            · exact False.elim (hfree.2.1 (containsTemplate_F2_of hXY_ord.1.symm
                (y r).2 (y b).2 (x j).2 (x i).2 (x a).2 (coe_ne hbr.symm) (coe_ne ne_ij.symm)
                (coe_ne haj.symm) (coe_ne hai.symm) neg_jr.symm neg_ir.symm
                (hdb ▸ hci ▸ hcd).symm hab.symm har.symm (hj_all b).symm))
            · by_cases hcj : c = j
              · exact False.elim (hfree.2.1 (containsTemplate_F2_of hXY_ord.1.symm
                  (y r).2 (y b).2 (x i).2 (x j).2 (x a).2 (coe_ne hbr.symm) (coe_ne ne_ij)
                  (coe_ne hai.symm) (coe_ne haj.symm) neg_ir.symm neg_jr.symm
                  (hdb ▸ hcj ▸ hcd).symm hab.symm har.symm (hi_all b).symm))
              · exact False.elim (hfree.2.2.1 (containsTemplate_F3_of hXY_ord.1.symm
                  (y r).2 (y b).2 (x i).2 (x j).2 (x c).2 (x a).2
                  (coe_ne hbr.symm) (coe_ne ne_ij) (coe_ne (Ne.symm hci)) (coe_ne hai.symm)
                  (coe_ne (Ne.symm hcj)) (coe_ne haj.symm) (coe_ne hca) neg_ir.symm neg_jr.symm
                  (hdb ▸ hcd).symm hab.symm hcr.symm har.symm (hi_all b).symm (hj_all b).symm))
          · refine False.elim (hfree.2.2.2.1 ?_)
            by_cases hci : c ≠ i
            · exact containsTemplate_F4_of hXY_ord.1 (x i).2 (x c).2 (x a).2 (y r).2 (y d).2 (y b).2
                (coe_ne hci.symm) (coe_ne hai.symm) (coe_ne hca) (coe_ne hdr.symm)
                (coe_ne hbr.symm) (coe_ne hdb) neg_ir hcd hab (hi_all d) (hi_all b) hcr hcb har had
            · push Not at hci
              exact containsTemplate_F4_of hXY_ord.1 (x j).2 (x c).2 (x a).2 (y r).2 (y d).2 (y b).2
                (coe_ne (hci ▸ ne_ij).symm) (coe_ne haj.symm) (coe_ne hca) (coe_ne hdr.symm)
                (coe_ne hbr.symm) (coe_ne hdb) neg_jr hcd hab (hj_all d) (hj_all b) hcr hcb har had
        · have hkc : k < c := lt_left_of_adj_not_adj hXY_ord hkb hcb
          have hncl : ¬ G.Adj (x c).1 (y l).1 := fun h ↦ nadj_kl (hXY_ord.2.2.1 hkc.le h)
          by_cases hcS : (x c).1 ∈ S
          · exact witnessW2 hncl hcr hcS
          · have hm' := matchesTemplate_Z1_of hXY_ord.1 (y l).2 (y r).2 (x i).2 (x j).2 (x c).2
              (coe_ne ne_lr) (coe_ne ne_ij) (coe_ne fun h ↦ hncl (h ▸ hi_all l))
              (coe_ne fun h ↦ hncl (h ▸ hj_all l))
              hncl neg_ir.symm neg_jr.symm (hi_all l).symm (hj_all l).symm hcr.symm
            exact False.elim (hkc.not_ge (hk_le ⟨hcS, hm'⟩))
      · obtain ⟨c, d, hac, hdr, hcr, had, hncd⟩ := hbasic.2.2.2.2 a r har hsim_ar
        by_cases hck : c ≤ k
        · have hcb : G.Adj (x c).1 (y b).1 := hXY_ord.2.2.1 hck hkb
          exact False.elim (hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
            (x c).2 (x j).2 (x a).2 (y r).2 (y b).2 (y d).2
            (coe_ne fun h ↦ hncd (h ▸ hj_all d)) (coe_ne hac.ne') (coe_ne haj.symm)
            (coe_ne hbr.symm) (coe_ne hdr.ne') (coe_ne fun h ↦ hncd (h ▸ hcb))
            hncd neg_jr hab hcr hcb (hj_all b) (hj_all d) har had))
        · push Not at hck
          have hncl : ¬ G.Adj (x c).1 (y l).1 := fun h ↦ nadj_kl (hXY_ord.2.2.1 hck.le h)
          by_cases hcS : (x c).1 ∈ S
          · exact witnessW2 hncl hcr hcS
          · have hm' := matchesTemplate_Z1_of hXY_ord.1 (y l).2 (y r).2 (x i).2 (x j).2 (x c).2
              (coe_ne ne_lr) (coe_ne ne_ij) (coe_ne fun h ↦ hncl (h ▸ hi_all l))
              (coe_ne fun h ↦ hncl (h ▸ hj_all l))
              hncl neg_ir.symm neg_jr.symm (hi_all l).symm (hj_all l).symm hcr.symm
            exact False.elim (hck.not_ge (hk_le ⟨hcS, hm'⟩))

/-- Separator-aware `Z₂` elimination: if `Z₂` embeds with `xᵢ, xⱼ, xₖ, yᵣ ∉ S` and
`xᵢ, xⱼ ∈ N(y₀)` into a chordal non-separable signed bigraph whose edges outside `S` are never
signed simplicial, then `G` contains `W₄` with exactly its degree-`1` leaf in `S`. -/
theorem nonseparableZ2_with_sep {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y}
    (hG : G.IsChordalSignedBigraph) (hns : G.IsNonSeparableBigraph)
    (hXY_ord : G.toSimpleGraph.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ G.toSimpleGraph.IsIsolated v) (hβ : 0 < β)
    (hS_bic : G.IsPositiveBiclique X Y S)
    (hGc_nosim : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → ¬ G.IsSignedSimplicialAdj u v)
    {i j k : Fin α} {l q r : Fin β}
    (hiS : (x i).1 ∉ S) (hjS : (x j).1 ∉ S) (hkS : (x k).1 ∉ S) (hrS : (y r).1 ∉ S)
    (hi0 : G.Adj (x i).1 (y ⟨0, hβ⟩).1) (hj0 : G.Adj (x j).1 (y ⟨0, hβ⟩).1)
    (hm : G.MatchesTemplate Z2 ![(y l).1, (y q).1, (y r).1, (x i).1, (x j).1, (x k).1]) :
    ContainsTemplateAt G W4 S {5} := by
  classical
  have hfree := IsChordalSignedBigraph.isCalFFree hG
  obtain ⟨k, ⟨hkS, hm⟩, hk_le⟩ := exists_max_fin (fun k' : Fin α ↦ (x k').1 ∉ S ∧
    G.MatchesTemplate Z2 ![(y l).1, (y q).1, (y r).1, (x i).1, (x j).1, (x k').1]) ⟨k, hkS, hm⟩
  have ne_lq : l ≠ q := fun h ↦ (hm.1.ne (by decide : (0 : Fin 6) ≠ 1)) (by simp [h])
  have ne_lr : l ≠ r := fun h ↦ (hm.1.ne (by decide : (0 : Fin 6) ≠ 2)) (by simp [h])
  have ne_qr : q ≠ r := fun h ↦ (hm.1.ne (by decide : (1 : Fin 6) ≠ 2)) (by simp [h])
  have ne_ij : i ≠ j := fun h ↦ (hm.1.ne (by decide : (3 : Fin 6) ≠ 4)) (by simp [h])
  have ne_jk : j ≠ k := fun h ↦ (hm.1.ne (by decide : (4 : Fin 6) ≠ 5)) (by simp [h])
  have nadj_kl : ¬ G.Adj (x k).1 (y l).1 :=
    fun h ↦ ((hm.2.1 0 5).not.mp (by rw [Z2_adj_iff, edgesZ2_def]; decide)) h.symm
  have nadj_kq : ¬ G.Adj (x k).1 (y q).1 :=
    fun h ↦ ((hm.2.1 1 5).not.mp (by rw [Z2_adj_iff, edgesZ2_def]; decide)) h.symm
  have neg_il : G.NegAdj (x i).1 (y l).1 :=
    ((hm.2.2.2 0 3) (by rw [Z2_reqNeg_adj, negZ2_def]; decide)).symm
  have neg_iq : G.NegAdj (x i).1 (y q).1 :=
    ((hm.2.2.2 1 3) (by rw [Z2_reqNeg_adj, negZ2_def]; decide)).symm
  have neg_jr : G.NegAdj (x j).1 (y r).1 :=
    ((hm.2.2.2 2 4) (by rw [Z2_reqNeg_adj, negZ2_def]; decide)).symm
  have adj_jl : G.Adj (x j).1 (y l).1 :=
    ((hm.2.1 0 4).mp (by rw [Z2_adj_iff, edgesZ2_def]; decide)).symm
  have adj_jq : G.Adj (x j).1 (y q).1 :=
    ((hm.2.1 1 4).mp (by rw [Z2_adj_iff, edgesZ2_def]; decide)).symm
  have adj_ir : G.Adj (x i).1 (y r).1 :=
    ((hm.2.1 2 3).mp (by rw [Z2_adj_iff, edgesZ2_def]; decide)).symm
  have adj_kr : G.Adj (x k).1 (y r).1 :=
    ((hm.2.1 2 5).mp (by rw [Z2_adj_iff, edgesZ2_def]; decide)).symm
  have hbasic := basic_non_sep hns hXY_ord hiso (Fin.pos k) hβ
  have hi_all : ∀ p : Fin β, G.Adj (x i).1 (y p).1 := fun p ↦
    (hbasic.2.1 i hi0).symm.subset (y p).2
  have hj_all : ∀ p : Fin β, G.Adj (x j).1 (y p).1 := fun p ↦
    (hbasic.2.1 j hj0).symm.subset (y p).2
  have witnessW4 : ∀ {u : Fin α}, ¬ G.Adj (x u).1 (y l).1 → ¬ G.Adj (x u).1 (y q).1 →
      G.Adj (x u).1 (y r).1 → ((x u).1 ∈ S → ContainsTemplateAt G W4 S {5}) := by
    intro u hnul hnuq hur huS
    have hlS : (y l).1 ∉ S := fun h ↦ hnul (hS_bic ⟨huS, (x u).2⟩ ⟨h, (y l).2⟩).adj
    have hqS : (y q).1 ∉ S := fun h ↦ hnuq (hS_bic ⟨huS, (x u).2⟩ ⟨h, (y q).2⟩).adj
    exact containsTemplateAt_W4_of hXY_ord.1 (x j).2 (x i).2 (x u).2 (y r).2 (y l).2 (y q).2
      (coe_ne ne_ij.symm) (coe_ne fun h ↦ hnul (h ▸ hj_all l))
      (coe_ne fun h ↦ hnul (h ▸ hi_all l)) (coe_ne ne_lr.symm) (coe_ne ne_qr.symm) (coe_ne ne_lq)
      hjS hiS hrS hlS hqS huS hnul hnuq neg_il neg_iq neg_jr adj_jl adj_jq adj_ir hur.symm
  by_cases hsim_kr : G.toSimpleGraph.IsSimplicialAdj (x k).1 (y r).1; swap
  · obtain ⟨a, b, hka, _, har, hkb, hnab⟩ := hbasic.2.2.2.2 k r adj_kr hsim_kr
    have hlb : l < b := lt_right_of_adj_not_adj hXY_ord hkb (show ¬ G.Adj _ _ from nadj_kl)
    have hqb : q < b := lt_right_of_adj_not_adj hXY_ord hkb (show ¬ G.Adj _ _ from nadj_kq)
    have hnal : ¬ G.Adj (x a).1 (y l).1 := fun h ↦ hnab ((hXY_ord.2.2.2 hlb.le h.symm).symm)
    have hnaq : ¬ G.Adj (x a).1 (y q).1 := fun h ↦ hnab ((hXY_ord.2.2.2 hqb.le h.symm).symm)
    by_cases haS : (x a).1 ∈ S
    · exact witnessW4 hnal hnaq har haS
    · have hm' := matchesTemplate_Z2_of hXY_ord.1 (y l).2 (y q).2 (y r).2
        (x i).2 (x j).2 (x a).2 (coe_ne ne_lq) (coe_ne ne_lr) (coe_ne ne_qr)
        (coe_ne ne_ij) (coe_ne fun h ↦ hnal (h ▸ hi_all l)) (coe_ne fun h ↦ hnal (h ▸ hj_all l))
        hnal hnaq neg_il.symm neg_iq.symm neg_jr.symm adj_jl.symm adj_jq.symm adj_ir.symm har.symm
      exact False.elim (hka.not_ge (hk_le ⟨haS, hm'⟩))
  obtain ⟨a, b, hak, hbr, har, hkb, hab⟩ :=
    exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_kr
      (hGc_nosim _ _ hkS hrS adj_kr)
  have hbl : b ≠ l := fun h ↦ nadj_kl (h ▸ hkb)
  have hbq : b ≠ q := fun h ↦ nadj_kq (h ▸ hkb)
  by_cases hai : a = i
  · exact False.elim (hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
      (x k).2 (x j).2 (x a).2 (y r).2 (y b).2 (y l).2 (coe_ne ne_jk.symm) (coe_ne hak.symm)
      (coe_ne (hai ▸ ne_ij.symm)) (coe_ne hbr.symm) (coe_ne ne_lr.symm) (coe_ne hbl)
      nadj_kl neg_jr hab adj_kr hkb (hj_all b) adj_jl har (hai ▸ neg_il.adj)))
  by_cases haj : a = j
  · exact False.elim (hfree.2.2.1 (containsTemplate_F3_of hXY_ord.1
      (x i).2 (x j).2 (y l).2 (y q).2 (y b).2 (y r).2 (coe_ne ne_ij) (coe_ne ne_lq)
      (coe_ne hbl.symm) (coe_ne ne_lr) (coe_ne hbq.symm) (coe_ne ne_qr) (coe_ne hbr)
      neg_il neg_iq (haj ▸ hab) neg_jr (hi_all b) adj_ir adj_jl adj_jq))
  by_cases haq : G.Adj (x a).1 (y q).1
  · exact False.elim (hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
      (x k).2 (x j).2 (x a).2 (y r).2 (y b).2 (y q).2 (coe_ne ne_jk.symm) (coe_ne hak.symm)
      (coe_ne (Ne.symm haj)) (coe_ne hbr.symm) (coe_ne ne_qr.symm) (coe_ne hbq)
      nadj_kq neg_jr hab adj_kr hkb (hj_all b) adj_jq har haq))
  by_cases hal : G.Adj (x a).1 (y l).1
  · exact False.elim (hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
      (x k).2 (x j).2 (x a).2 (y r).2 (y b).2 (y l).2 (coe_ne ne_jk.symm) (coe_ne hak.symm)
      (coe_ne (Ne.symm haj)) (coe_ne hbr.symm) (coe_ne ne_lr.symm) (coe_ne hbl)
      nadj_kl neg_jr hab adj_kr hkb (hj_all b) adj_jl har hal))
  by_cases haS : (x a).1 ∈ S
  · exact witnessW4 hal haq har haS
  have max_or_W4 : ∀ {c : Fin α}, c ≠ i → c ≠ j → G.Adj (x c).1 (y r).1 →
      G.Adj (x c).1 (y b).1 ∨ ContainsTemplateAt G W4 S {5} := by
    intro c hci hcj hcr
    by_cases hcb : G.Adj (x c).1 (y b).1
    · exact .inl hcb
    · have hkc : k < c := lt_left_of_adj_not_adj hXY_ord hkb hcb
      have hncl : ¬ G.Adj (x c).1 (y l).1 := fun h ↦ nadj_kl (hXY_ord.2.2.1 hkc.le h)
      have hncq : ¬ G.Adj (x c).1 (y q).1 := fun h ↦ nadj_kq (hXY_ord.2.2.1 hkc.le h)
      by_cases hcS : (x c).1 ∈ S
      · exact .inr (witnessW4 hncl hncq hcr hcS)
      · have hm' := matchesTemplate_Z2_of hXY_ord.1 (y l).2 (y q).2 (y r).2
          (x i).2 (x j).2 (x c).2 (coe_ne ne_lq) (coe_ne ne_lr) (coe_ne ne_qr)
          (coe_ne ne_ij) (coe_ne hci.symm) (coe_ne hcj.symm)
          hncl hncq neg_il.symm neg_iq.symm neg_jr.symm adj_jl.symm adj_jq.symm adj_ir.symm hcr.symm
        exact False.elim (hkc.not_ge (hk_le ⟨hcS, hm'⟩))
  by_cases hsim_ar : G.toSimpleGraph.IsSimplicialAdj (x a).1 (y r).1
  · obtain ⟨c, d, hca, hdr, hcr, had, hcd⟩ :=
      exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_ar
        (hGc_nosim _ _ haS hrS har)
    have hdl : d ≠ l := fun h ↦ hal (h ▸ had)
    have hdq : d ≠ q := fun h ↦ haq (h ▸ had)
    by_cases hci : c = i
    · exact False.elim (hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
        (x a).2 (x j).2 (x c).2 (y r).2 (y d).2 (y l).2 (coe_ne haj) (coe_ne hca.symm)
        (coe_ne (hci ▸ ne_ij.symm)) (coe_ne hdr.symm) (coe_ne ne_lr.symm) (coe_ne hdl)
        hal neg_jr hcd har had (hj_all d) adj_jl hcr (hci ▸ neg_il.adj)))
    by_cases hcj : c = j
    · exact False.elim (hfree.2.2.1 (containsTemplate_F3_of hXY_ord.1
        (x i).2 (x j).2 (y l).2 (y q).2 (y d).2 (y r).2 (coe_ne ne_ij) (coe_ne ne_lq)
        (coe_ne hdl.symm) (coe_ne ne_lr) (coe_ne hdq.symm) (coe_ne ne_qr) (coe_ne hdr)
        neg_il neg_iq (hcj ▸ hcd) neg_jr (hi_all d) adj_ir adj_jl adj_jq))
    rcases max_or_W4 hci hcj hcr with hcb | hw4
    · by_cases hcq : G.Adj (x c).1 (y q).1
      · exact False.elim (hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
          (x a).2 (x j).2 (x c).2 (y r).2 (y d).2 (y q).2 (coe_ne haj) (coe_ne hca.symm)
          (coe_ne (Ne.symm hcj)) (coe_ne hdr.symm) (coe_ne ne_qr.symm) (coe_ne hdq)
          haq neg_jr hcd har had (hj_all d) adj_jq hcr hcq))
      by_cases hbd : b = d
      · by_cases hcl : G.Adj (x c).1 (y l).1
        · exact False.elim (hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
            (x a).2 (x j).2 (x c).2 (y r).2 (y b).2 (y l).2 (coe_ne haj) (coe_ne hca.symm)
            (coe_ne (Ne.symm hcj)) (coe_ne hbr.symm) (coe_ne ne_lr.symm) (coe_ne hbl)
            hal neg_jr (hbd ▸ hcd) har hab.adj (hj_all b) adj_jl hcr hcl))
        · exact False.elim (hfree.2.2.2.2.2.1 (containsTemplate_F6_of hXY_ord.1
            (x a).2 (x c).2 (x j).2 (x i).2 (y b).2 (y r).2 (y l).2 (y q).2
            (coe_ne hca.symm) (coe_ne haj) (coe_ne hai) (coe_ne hcj) (coe_ne hci)
            (coe_ne ne_ij.symm) (coe_ne hbr) (coe_ne hbl) (coe_ne hbq) (coe_ne ne_lr.symm)
            (coe_ne ne_qr.symm) (coe_ne ne_lq) hal haq hcl hcq hab (hbd ▸ hcd) neg_jr neg_il neg_iq
            har hcr (hj_all b) adj_jl adj_jq (hi_all b) adj_ir))
      · exact False.elim (hfree.2.2.2.1 (containsTemplate_F4_of hXY_ord.1
          (x j).2 (x a).2 (x c).2 (y r).2 (y b).2 (y d).2 (coe_ne (Ne.symm haj))
          (coe_ne (Ne.symm hcj)) (coe_ne hca.symm) (coe_ne hbr.symm) (coe_ne hdr.symm) (coe_ne hbd)
          neg_jr hab hcd (hj_all b) (hj_all d) har had hcr hcb))
    · exact hw4
  · obtain ⟨c, d, hac, hdr, hcr, had, hncd⟩ := hbasic.2.2.2.2 a r har hsim_ar
    have hcj : c ≠ j := fun h ↦ hncd (h ▸ hj_all d)
    have hci : c ≠ i := fun h ↦ hncd (h ▸ hi_all d)
    rcases max_or_W4 hci hcj hcr with hcb | hw4
    · exact False.elim (hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
        (x c).2 (x j).2 (x a).2 (y r).2 (y b).2 (y d).2 (coe_ne hcj) (coe_ne hac.ne')
        (coe_ne (Ne.symm haj)) (coe_ne hbr.symm) (coe_ne hdr.ne')
        (coe_ne fun h ↦ hncd (h ▸ hcb)) hncd neg_jr hab hcr hcb (hj_all b) (hj_all d) har had))
    · exact hw4

end SeparatorZ

section Case1And2

private lemma w1_of_x_mem_S {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y} (hXY : G.IsSignedBigraphWith X Y)
    {a k : Fin α} {b d : Fin β} (hdb : d ≠ b) (hak : a ≠ k)
    (hkS : (x k).1 ∉ S) (haS : (x a).1 ∈ S) (hbS : (y b).1 ∉ S) (hdS : (y d).1 ∉ S)
    (hab : G.NegAdj (x a).1 (y b).1) (had : G.NegAdj (x a).1 (y d).1)
    (hkb : G.Adj (x k).1 (y b).1) (hkd : G.Adj (x k).1 (y d).1) :
    ContainsTemplateAt G W1 S {1} :=
  containsTemplateAt_W1_of hXY (x k).2 (x a).2 (y b).2 (y d).2
    (coe_ne hak.symm) (coe_ne hdb.symm) hkS haS hbS hdS hab had hkb hkd

private lemma w1_of_y_mem_S {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y} (hXY : G.IsSignedBigraphWith X Y)
    {a c : Fin α} {b d : Fin β} (hdb : d ≠ b) (hca : c ≠ a)
    (hbS : (y b).1 ∉ S) (hdS : (y d).1 ∈ S) (haS : (x a).1 ∉ S) (hcS : (x c).1 ∉ S)
    (had : G.NegAdj (x a).1 (y d).1) (hcd : G.NegAdj (x c).1 (y d).1)
    (hab : G.Adj (x a).1 (y b).1) (hcb : G.Adj (x c).1 (y b).1) :
    ContainsTemplateAt G W1 S {1} :=
  containsTemplateAt_W1_of hXY.symm (y b).2 (y d).2 (x a).2 (x c).2
    (coe_ne hdb.symm) (coe_ne hca.symm) hbS hdS haS hcS had.symm hcd.symm hab.symm hcb.symm

/-- Case 1 of Lemma `s1` (`\label{s1}`, L1153–1250): given a negative edge `(x_a, y_b)` in
`N(x_k y_0)` with `x_k, y_0, y_b ∉ S` and `x_a ∈ S`, `G` contains `W₁`, `W₃`, `W₅`, or `W₆` with
the prescribed `S`-intersections. -/
theorem s1_case1 {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y}
    (hG : G.IsChordalSignedBigraph) (hns : G.IsNonSeparableBigraph)
    (hXY_ord : G.toSimpleGraph.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ G.toSimpleGraph.IsIsolated v) (hβ : 0 < β)
    (hS_bic : G.IsPositiveBiclique X Y S)
    (hGc_nosim : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → ¬ G.IsSignedSimplicialAdj u v)
    (hy0S : (y ⟨0, hβ⟩).1 ∉ S) {k a : Fin α} {b : Fin β}
    (hkS : (x k).1 ∉ S) (haS : (x a).1 ∈ S) (hbS : (y b).1 ∉ S) (hb0 : b ≠ ⟨0, hβ⟩)
    (hk0 : G.Adj (x k).1 (y ⟨0, hβ⟩).1) (ha0 : G.Adj (x a).1 (y ⟨0, hβ⟩).1)
    (hkb : G.Adj (x k).1 (y b).1) (hab : G.NegAdj (x a).1 (y b).1) :
    ContainsTemplateAt G W1 S {1} ∨ ContainsTemplateAt G W3 S {2} ∨
      ContainsTemplateAt G W5 S {2, 3} ∨ ContainsTemplateAt G W6 S {2, 3} := by
  classical
  have hfree := IsChordalSignedBigraph.isCalFFree hG
  have hbasic := basic_non_sep hns hXY_ord hiso (Fin.pos k) hβ
  have hk_all : ∀ q : Fin β, G.Adj (x k).1 (y q).1 := fun q ↦ (hbasic.2.1 k hk0).symm.subset (y q).2
  have ha_all : ∀ q : Fin β, G.Adj (x a).1 (y q).1 := fun q ↦ (hbasic.2.1 a ha0).symm.subset (y q).2
  have hak : a ≠ k := fun h ↦ hkS (h ▸ haS)
  by_cases hsim_kb : G.toSimpleGraph.IsSimplicialAdj (x k).1 (y b).1
  · obtain ⟨c, d, hck, hdb, hcb, hkd, hcd⟩ :=
      exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_kb
        (hGc_nosim _ _ hkS hbS hkb)
    have had : G.Adj (x a).1 (y d).1 := ha_all d
    by_cases hcS : (x c).1 ∈ S
    · have hdS : (y d).1 ∉ S := notMem_S_of_negAdj hXY_ord.1 hS_bic hcd hcS
      by_cases hca : c = a
      · exact .inl (w1_of_x_mem_S hXY_ord.1 hdb hak hkS haS hbS hdS hab (hca ▸ hcd) hkb hkd)
      · exact .inr (.inr (.inl (containsTemplateAt_W5_of hXY_ord.1.symm
          (y b).2 (y d).2 (x a).2 (x c).2 (x k).2 (coe_ne hdb.symm) (coe_ne (Ne.symm hca))
          (coe_ne hak) (coe_ne hck) hbS hdS haS hcS hkS
          hab.symm hcd.symm hcb.symm hkb.symm had.symm hkd.symm)))
    · have hca : c ≠ a := fun h ↦ hcS (h ▸ haS)
      have hall_of_b : ∀ {u : Fin α}, G.Adj (x u).1 (y b).1 → ∀ q : Fin β, G.Adj (x u).1 (y q).1 :=
        fun {u} hub q ↦ by
          by_cases huk : u = k
          · exact huk ▸ hk_all q
          · have hu0 : G.Adj (x u).1 (y ⟨0, hβ⟩).1 :=
              hsim_kb.2 ⟨(G.toSimpleGraph.mem_neighborSet _ _).mpr hub.symm, coe_ne huk⟩
                ⟨(G.toSimpleGraph.mem_neighborSet _ _).mpr hk0, coe_ne hb0.symm⟩
            exact (hbasic.2.1 u hu0).symm.subset (y q).2
      have hc_all : ∀ q : Fin β, G.Adj (x c).1 (y q).1 := hall_of_b hcb
      have hsim_cb : G.toSimpleGraph.IsSimplicialAdj (x c).1 (y b).1 :=
        isSimplicialAdj_of_forall_adj hXY_ord hcb fun u q hub ↦ hall_of_b hub q
      obtain ⟨e, f, hec, hfb, heb, hcf, hef⟩ :=
        exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_cb
          (hGc_nosim _ _ hcS hbS hcb)
      have he_all : ∀ q : Fin β, G.Adj (x e).1 (y q).1 := hall_of_b heb
      by_cases hea : e = a
      · exact .inl (w1_of_x_mem_S hXY_ord.1 hfb hak hkS haS hbS
          (notMem_S_of_negAdj hXY_ord.1 hS_bic (hea ▸ hef) haS) hab (hea ▸ hef) hkb (hk_all f))
      · by_cases hfd : f = d
        · subst hfd
          by_cases hdS : (y f).1 ∈ S
          · exact .inl (w1_of_y_mem_S hXY_ord.1 (fun h : f = ⟨0, hβ⟩ ↦ hy0S (h ▸ hdS)) hec
              hy0S hdS hcS (notMem_S_of_negAdj hXY_ord.1 hS_bic hef.symm hdS)
              hcd hef (hc_all ⟨0, hβ⟩) (he_all ⟨0, hβ⟩))
          · by_cases heS : (x e).1 ∈ S
            · exact .inr (.inr (.inl (containsTemplateAt_W5_of hXY_ord.1.symm
                (y b).2 (y f).2 (x a).2 (x e).2 (x k).2 (coe_ne hfb.symm) (coe_ne (Ne.symm hea))
                (coe_ne hak) (coe_ne fun h ↦ hkS (h ▸ heS)) hbS hdS haS heS hkS
                hab.symm hef.symm heb.symm hkb.symm had.symm hkd.symm)))
            · exact .inr (.inl (containsTemplateAt_W3_of hXY_ord.1.symm
                (y b).2 (y f).2 (x a).2 (x c).2 (x e).2 (coe_ne hfb.symm) (coe_ne hca.symm)
                (coe_ne (Ne.symm hea)) (coe_ne hec.symm) hbS hdS haS hcS heS
                hcd.symm hef.symm hab.symm hcb.symm heb.symm had.symm))
        · exact False.elim (hfree.2.2.2.1 (containsTemplate_F4_of hXY_ord.1
            (x e).2 (x c).2 (x a).2 (y f).2 (y d).2 (y b).2 (coe_ne hec) (coe_ne hea)
            (coe_ne hca) (coe_ne hfd) (coe_ne hfb) (coe_ne hdb)
            hef hcd hab (he_all d) (he_all b) hcf hcb (ha_all f) had))
  · obtain ⟨c, ⟨hcb, d, hkd, hncd⟩, hc_le⟩ := exists_max_fin
      (fun c' : Fin α ↦ G.Adj (x c').1 (y b).1 ∧
        ∃ d' : Fin β, G.Adj (x k).1 (y d').1 ∧ ¬ G.Adj (x c').1 (y d').1)
      (let ⟨c₀, d₀, _, _, hc₀b, hkd₀, hnc₀d₀⟩ := hbasic.2.2.2.2 k b hkb hsim_kb
       ⟨c₀, hc₀b, d₀, hkd₀, hnc₀d₀⟩)
    have had : G.Adj (x a).1 (y d).1 := ha_all d
    have hdb : d ≠ b := fun h ↦ hncd (h ▸ hcb)
    have hca : c ≠ a := fun h ↦ hncd (h ▸ had)
    have hck : c ≠ k := fun h ↦ hncd (h ▸ hkd)
    have hnc0 : ¬ G.Adj (x c).1 (y ⟨0, hβ⟩).1 := fun h ↦ hncd ((hbasic.2.1 c h).symm.subset (y d).2)
    by_cases hcS : (x c).1 ∈ S
    · exact .inr (.inr (.inr (containsTemplateAt_W6_of hXY_ord.1.symm
        (y ⟨0, hβ⟩).2 (y b).2 (x c).2 (x a).2 (x k).2 (coe_ne hb0.symm) (coe_ne hca)
        (coe_ne hck) (coe_ne hak) hy0S hbS hcS haS hkS
        (fun h ↦ hnc0 h.symm) hab.symm ha0.symm hk0.symm hcb.symm hkb.symm)))
    · have hsim_cb : G.toSimpleGraph.IsSimplicialAdj (x c).1 (y b).1 := by
        by_contra hnsim
        obtain ⟨e', f', hce', _, he'b, hcf', hne'f'⟩ := hbasic.2.2.2.2 c b hcb hnsim
        exact hce'.not_ge (hc_le ⟨he'b, f', hk_all f', hne'f'⟩)
      obtain ⟨e, f, hec, hfb, heb, hcf, hef⟩ :=
        exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_cb
          (hGc_nosim _ _ hcS hbS hcb)
      by_cases hed : G.Adj (x e).1 (y d).1
      · by_cases hea : e = a
        · exact .inl (w1_of_x_mem_S hXY_ord.1 hfb hak hkS haS hbS
            (notMem_S_of_negAdj hXY_ord.1 hS_bic (hea ▸ hef) haS) hab (hea ▸ hef) hkb (hk_all f))
        · exact False.elim (hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
            (x c).2 (x e).2 (x a).2 (y f).2 (y b).2 (y d).2 (coe_ne hec.symm) (coe_ne hca)
            (coe_ne hea) (coe_ne hfb) (coe_ne fun h : f = d ↦ hncd (h ▸ hcf)) (coe_ne hdb.symm)
            hncd hef hab hcf hcb heb hed (ha_all f) had))
      · have hne0 : ¬ G.Adj (x e).1 (y ⟨0, hβ⟩).1 :=
          fun h ↦ hed ((hbasic.2.1 e h).symm.subset (y d).2)
        by_cases heS : (x e).1 ∈ S
        · exact .inr (.inr (.inr (containsTemplateAt_W6_of hXY_ord.1.symm
            (y ⟨0, hβ⟩).2 (y b).2 (x e).2 (x a).2 (x k).2 (coe_ne hb0.symm)
            (coe_ne fun h ↦ hed (h ▸ had)) (coe_ne fun h ↦ hne0 (h ▸ hk0)) (coe_ne hak)
            hy0S hbS heS haS hkS
            (fun h ↦ hne0 h.symm) hab.symm ha0.symm hk0.symm heb.symm hkb.symm)))
        · have hsim_eb : G.toSimpleGraph.IsSimplicialAdj (x e).1 (y b).1 := by
            by_contra hnsim
            obtain ⟨g', h', heg', _, hg'b, heh', hng'h'⟩ := hbasic.2.2.2.2 e b heb hnsim
            have hg'f : G.Adj (x g').1 (y f).1 :=
              hXY_ord.2.2.1 (hc_le ⟨hg'b, h', hk_all h', hng'h'⟩) hcf
            exact hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
              (x g').2 (x e).2 (x a).2 (y f).2 (y b).2 (y h').2 (coe_ne heg'.ne')
              (coe_ne fun h ↦ hng'h' (h ▸ ha_all h')) (coe_ne fun h ↦ hed (h ▸ had))
              (coe_ne hfb) (coe_ne fun h ↦ hng'h' (h ▸ hg'f)) (coe_ne fun h ↦ hng'h' (h ▸ hg'b))
              hng'h' hef hab hg'f hg'b heb heh' (ha_all f) (ha_all h'))
          obtain ⟨g, h, hge, hhb, hgb, heh, hgh⟩ :=
            exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_eb
              (hGc_nosim _ _ heS hbS heb)
          have hgc : g ≤ c := by
            by_contra hcg; push Not at hcg
            exact hcg.not_ge (hc_le ⟨hgb, d, hkd, fun hgd ↦ hncd (hXY_ord.2.2.1 hcg.le hgd)⟩)
          have hgf : G.Adj (x g).1 (y f).1 := hXY_ord.2.2.1 hgc hcf
          by_cases hga : g = a
          · exact .inl (w1_of_x_mem_S hXY_ord.1 hhb hak hkS haS hbS
              (notMem_S_of_negAdj hXY_ord.1 hS_bic (hga ▸ hgh) haS) hab (hga ▸ hgh) hkb (hk_all h))
          · by_cases hhf : h = f
            · subst hhf
              by_cases hfS : (y h).1 ∈ S
              · exact .inl (w1_of_y_mem_S hXY_ord.1 hhb hge.symm hbS hfS
                  (notMem_S_of_negAdj hXY_ord.1 hS_bic hgh.symm hfS) heS hgh hef hgb heb)
              · by_cases hgS : (x g).1 ∈ S
                · exact .inr (.inr (.inl (containsTemplateAt_W5_of hXY_ord.1.symm
                    (y b).2 (y h).2 (x a).2 (x g).2 (x c).2 (coe_ne hhb.symm)
                    (coe_ne (Ne.symm hga)) (coe_ne hca.symm) (coe_ne fun h' ↦ hcS (h' ▸ hgS))
                    hbS hfS haS hgS hcS
                    hab.symm hgh.symm hgb.symm hcb.symm (ha_all h).symm hcf.symm)))
                · exact .inr (.inl (containsTemplateAt_W3_of hXY_ord.1.symm
                    (y b).2 (y h).2 (x a).2 (x e).2 (x g).2 (coe_ne hhb.symm)
                    (coe_ne fun h' ↦ hed (h' ▸ had)) (coe_ne (Ne.symm hga)) (coe_ne (Ne.symm hge))
                    hbS hfS haS heS hgS
                    hef.symm hgh.symm hab.symm heb.symm hgb.symm (ha_all h).symm))
            · exact False.elim (hfree.2.2.2.1 (containsTemplate_F4_of hXY_ord.1
                (x e).2 (x g).2 (x a).2 (y f).2 (y h).2 (y b).2 (coe_ne hge.symm)
                (coe_ne fun h' ↦ hed (h' ▸ had)) (coe_ne hga) (coe_ne (Ne.symm hhf))
                (coe_ne hfb) (coe_ne hhb) hef hgh hab heh heb hgf hgb (ha_all f) (ha_all h)))

/-- Case 2 of Lemma `s1` (`\label{s1}`, L1251–1342): given a negative edge `(x_a, y_b)` in
`N(x_k y_0)` with `x_a, y_0 ∉ S` and `y_b ∈ S`, `G` contains `W₁`, `W₂`, `W₃`, `W₄`, or `W₅`
with the prescribed `S`-intersections. -/
theorem s1_case2 {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y}
    (hG : G.IsChordalSignedBigraph) (hns : G.IsNonSeparableBigraph)
    (hXY_ord : G.toSimpleGraph.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ G.toSimpleGraph.IsIsolated v) (hβ : 0 < β)
    (hS_bic : G.IsPositiveBiclique X Y S)
    (hGc_nosim : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → ¬ G.IsSignedSimplicialAdj u v)
    (hy0S : (y ⟨0, hβ⟩).1 ∉ S) {a : Fin α} {b : Fin β}
    (haS : (x a).1 ∉ S) (hbS : (y b).1 ∈ S)
    (ha0 : G.Adj (x a).1 (y ⟨0, hβ⟩).1) (hab : G.NegAdj (x a).1 (y b).1) :
    ContainsTemplateAt G W1 S {1} ∨ ContainsTemplateAt G W2 S {2} ∨
      ContainsTemplateAt G W3 S {2} ∨ ContainsTemplateAt G W4 S {5} ∨
      ContainsTemplateAt G W5 S {2, 3} := by
  classical
  have hfree := IsChordalSignedBigraph.isCalFFree hG
  have hbasic := basic_non_sep hns hXY_ord hiso (Fin.pos a) hβ
  have ha_all : ∀ q : Fin β, G.Adj (x a).1 (y q).1 := fun q ↦ (hbasic.2.1 a ha0).symm.subset (y q).2
  have hb0 : b ≠ ⟨0, hβ⟩ := fun h ↦ hy0S (h ▸ hbS)
  obtain ⟨c, d, hca, hd0, hc0, had, hcd⟩ :=
    exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord
      (hbasic.2.2.1.1 a ha0) (hGc_nosim _ _ haS hy0S ha0)
  have hc_all : ∀ q : Fin β, G.Adj (x c).1 (y q).1 := fun q ↦ (hbasic.2.1 c hc0).symm.subset (y q).2
  by_cases hbd : b = d
  · subst hbd
    exact .inl (w1_of_y_mem_S (b := ⟨0, hβ⟩) (d := b) hXY_ord.1 hb0 hca hy0S hbS haS
      (notMem_S_of_negAdj hXY_ord.1 hS_bic hcd.symm hbS) hab hcd ha0 hc0)
  by_cases hdS : (y d).1 ∈ S
  · exact .inr (.inr (.inr (.inr (containsTemplateAt_W5_of hXY_ord.1
      (x a).2 (x c).2 (y b).2 (y d).2 (y ⟨0, hβ⟩).2 (coe_ne hca.symm) (coe_ne hbd)
      (coe_ne hb0) (coe_ne hd0) haS (notMem_S_of_negAdj hXY_ord.1 hS_bic hcd.symm hdS)
      hbS hdS hy0S hab hcd had ha0 (hc_all b) hc0))))
  by_cases hsim_ad : G.toSimpleGraph.IsSimplicialAdj (x a).1 (y d).1
  · obtain ⟨e, f, hea, hfd, hed, haf, hef⟩ :=
      exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_ad
        (hGc_nosim _ _ haS hdS had)
    by_cases hfb : f = b
    · subst hfb
      exact .inl (w1_of_y_mem_S (b := d) (d := f) hXY_ord.1 hfd hea hdS hbS haS
        (notMem_S_of_negAdj hXY_ord.1 hS_bic hef.symm hbS) hab hef had hed)
    by_cases hce : c = e
    · subst hce
      by_cases hcS : (x c).1 ∈ S
      · exact .inl (w1_of_x_mem_S hXY_ord.1 hfd hca haS hcS hdS
          (notMem_S_of_negAdj hXY_ord.1 hS_bic hef hcS) hcd hef had haf)
      by_cases hfS : (y f).1 ∈ S
      · exact .inr (.inr (.inr (.inr (containsTemplateAt_W5_of hXY_ord.1
          (x a).2 (x c).2 (y b).2 (y f).2 (y ⟨0, hβ⟩).2 (coe_ne hca.symm) (coe_ne (Ne.symm hfb))
          (coe_ne hb0) (coe_ne fun h ↦ hy0S (h ▸ hfS)) haS hcS hbS hfS hy0S
          hab hef haf ha0 (hc_all b) hc0))))
      · exact .inr (.inr (.inl (containsTemplateAt_W3_of hXY_ord.1
          (x a).2 (x c).2 (y b).2 (y d).2 (y f).2 (coe_ne hca.symm) (coe_ne hbd)
          (coe_ne (Ne.symm hfb)) (coe_ne hfd.symm) haS hcS hbS hdS hfS
          hcd hef hab had haf (hc_all b))))
    · have heb : G.Adj (x e).1 (y b).1 :=
        hsim_ad.2 ⟨hed.symm, coe_ne hea⟩ ⟨ha_all b, coe_ne hbd⟩
      exact False.elim (hfree.2.2.2.1 (containsTemplate_F4_of hXY_ord.1
        (x a).2 (x c).2 (x e).2 (y b).2 (y d).2 (y f).2 (coe_ne hca.symm) (coe_ne hea.symm)
        (coe_ne hce) (coe_ne hbd) (coe_ne (Ne.symm hfb)) (coe_ne hfd.symm)
        hab hcd hef had haf (hc_all b) (hc_all f) heb hed))
  · obtain ⟨e, f, _, _, hed, haf, hef_adj⟩ :=
      exists_witness_of_not_all (R := G.Adj) hXY_ord fun h ↦ hsim_ad ⟨had, h⟩
    obtain ⟨e, ⟨hed, f, haf, hnef⟩, he_le⟩ := exists_max_fin
      (fun e' : Fin α ↦ G.Adj (x e').1 (y d).1 ∧
        ∃ f' : Fin β, G.Adj (x a).1 (y f').1 ∧ ¬ G.Adj (x e').1 (y f').1)
      ⟨e, hed, f, haf, hef_adj⟩
    have hneb : ¬ G.Adj (x e).1 (y b).1 := fun heb ↦
      hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
        (x e).2 (x c).2 (x a).2 (y d).2 (y b).2 (y f).2
        (coe_ne fun h ↦ hnef (h ▸ hc_all f)) (coe_ne fun h ↦ hnef (h ▸ haf)) (coe_ne hca)
        (coe_ne (Ne.symm hbd)) (coe_ne fun h ↦ hnef (h ▸ hed)) (coe_ne fun h ↦ hnef (h ▸ heb))
        hnef hcd hab hed heb (hc_all b) (hc_all f) had haf)
    have heS : (x e).1 ∉ S := notMem_S_of_not_adj_left hS_bic (x e).2 (y b).2 hneb hbS
    have hsim_ed : G.toSimpleGraph.IsSimplicialAdj (x e).1 (y d).1 := by
      by_contra hnsim
      obtain ⟨g', h', heg', _, hg'd, _, hng'f⟩ := hbasic.2.2.2.2 e d hed hnsim
      exact heg'.not_ge (he_le ⟨hg'd, h', ha_all h', hng'f⟩)
    obtain ⟨g, h, hge, hhd, hgd, heh, hgh⟩ :=
      exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_ed
        (hGc_nosim _ _ heS hdS hed)
    have hhb : h ≠ b := fun eq ↦ hneb (eq ▸ heh)
    by_cases hgb : G.Adj (x g).1 (y b).1
    · by_cases hgc : g = c
      · subst hgc
        by_cases hcS : (x g).1 ∈ S
        · exact .inl (w1_of_x_mem_S hXY_ord.1 hhd hca haS hcS hdS
            (notMem_S_of_negAdj hXY_ord.1 hS_bic hgh hcS) hcd hgh had (ha_all h))
        by_cases hhS : (y h).1 ∈ S
        · exact .inr (.inr (.inr (.inr (containsTemplateAt_W5_of hXY_ord.1
            (x a).2 (x g).2 (y b).2 (y h).2 (y ⟨0, hβ⟩).2 (coe_ne hca.symm)
            (coe_ne hhb.symm) (coe_ne hb0) (coe_ne fun eq ↦ hy0S (eq ▸ hhS))
            haS hcS hbS hhS hy0S hab hgh (ha_all h) ha0 (hc_all b) hc0))))
        · exact .inr (.inl (containsTemplateAt_W2_of hXY_ord.1
            (x e).2 (x g).2 (y b).2 (y d).2 (y h).2 (coe_ne hge.symm) (coe_ne hbd)
            (coe_ne hhb.symm) (coe_ne hhd.symm) heS hcS hbS hdS hhS
            hneb hcd hgh hed heh hgb))
      · exact False.elim (hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
          (x e).2 (x c).2 (x g).2 (y d).2 (y h).2 (y b).2
          (coe_ne fun eq ↦ hneb (eq ▸ hc_all b)) (coe_ne hge.symm) (coe_ne (Ne.symm hgc))
          (coe_ne hhd.symm) (coe_ne (Ne.symm hbd)) (coe_ne hhb)
          hneb hcd hgh hed heh (hc_all h) (hc_all b) hgd hgb))
    · have hgS : (x g).1 ∉ S := notMem_S_of_not_adj_left hS_bic (x g).2 (y b).2 hgb hbS
      obtain ⟨i, j, hig, hjd, hgd_i, hgj, hne_ij⟩ :=
        exists_not_posAdj_of_not_isSignedSimplicialAdj hXY_ord hgd (hGc_nosim _ _ hgS hdS hgd)
      have hia : i ≠ a := fun eq ↦ hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
        (x g).2 (x c).2 (x i).2 (y d).2 (y j).2 (y b).2
        (coe_ne fun eqc ↦ hgb (eqc ▸ hc_all b)) (coe_ne hig.symm) (coe_ne (eq ▸ hca))
        (coe_ne hjd.symm) (coe_ne (Ne.symm hbd)) (coe_ne fun eqj ↦ hgb (eqj ▸ hgj))
        hgb hcd ⟨eq ▸ ha_all j, hne_ij⟩ hgd hgj (hc_all j) (hc_all b) (eq ▸ had) (eq ▸ ha_all b))
      by_cases hic : i = c
      · subst hic
        by_cases hiS : (x i).1 ∈ S
        · exact .inl (w1_of_x_mem_S hXY_ord.1 hjd hca haS hiS hdS
            (notMem_S_of_negAdj hXY_ord.1 hS_bic ⟨hc_all j, hne_ij⟩ hiS)
            hcd ⟨hc_all j, hne_ij⟩ had (ha_all j))
        by_cases hjS : (y j).1 ∈ S
        · exact .inr (.inr (.inr (.inr (containsTemplateAt_W5_of hXY_ord.1
            (x a).2 (x i).2 (y b).2 (y j).2 (y ⟨0, hβ⟩).2 (coe_ne hca.symm)
            (coe_ne fun eq ↦ hgb (eq ▸ hgj)) (coe_ne hb0) (coe_ne fun eq ↦ hy0S (eq ▸ hjS))
            haS hiS hbS hjS hy0S hab ⟨hc_all j, hne_ij⟩ (ha_all j) ha0 (hc_all b) hc0))))
        · exact .inr (.inl (containsTemplateAt_W2_of hXY_ord.1
            (x g).2 (x i).2 (y b).2 (y d).2 (y j).2 (coe_ne hig.symm) (coe_ne hbd)
            (coe_ne fun eq ↦ hgb (eq ▸ hgj)) (coe_ne hjd.symm) hgS hiS hbS hdS hjS
            hgb hcd ⟨hc_all j, hne_ij⟩ hgd hgj (hc_all b)))
      by_cases hib : G.Adj (x i).1 (y b).1
      · by_cases hjb : j = b
        · subst hjb; exact .inl (w1_of_y_mem_S (b := d) (d := j) hXY_ord.1 hbd hia hdS hbS haS
            (notMem_S_of_negAdj hXY_ord.1 hS_bic ⟨hib.symm, fun h ↦ hne_ij h.symm⟩ hbS)
            hab ⟨hib, hne_ij⟩ had hgd_i)
        · by_cases hij_adj : G.Adj (x i).1 (y j).1
          · exact False.elim (hfree.2.2.2.1 (containsTemplate_F4_of hXY_ord.1
              (x a).2 (x c).2 (x i).2 (y b).2 (y d).2 (y j).2 (coe_ne hca.symm)
              (coe_ne hia.symm) (coe_ne (Ne.symm hic)) (coe_ne hbd) (coe_ne (Ne.symm hjb))
              (coe_ne hjd.symm) hab hcd ⟨hij_adj, hne_ij⟩ had (ha_all j)
              (hc_all b) (hc_all j) hib hgd_i))
          · exact False.elim (hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
              (x i).2 (x c).2 (x a).2 (y d).2 (y b).2 (y j).2 (coe_ne hic) (coe_ne hia)
              (coe_ne hca) (coe_ne (Ne.symm hbd)) (coe_ne hjd.symm) (coe_ne (Ne.symm hjb))
              hij_adj hcd hab hgd_i hib (hc_all b) (hc_all j) had (ha_all j)))
      · have hie_le : i ≤ e := by
          by_contra hei; push Not at hei
          exact hei.not_ge (he_le ⟨hgd_i, f, haf, fun hif ↦ hnef (hXY_ord.2.2.1 hei.le hif)⟩)
        have hih : G.Adj (x i).1 (y h).1 := hXY_ord.2.2.1 hie_le heh
        by_cases hjh : j = h
        · subst hjh
          have hiS : (x i).1 ∉ S := notMem_S_of_not_adj_left hS_bic (x i).2 (y b).2 hib hbS
          by_cases hjS : (y j).1 ∈ S
          · exact .inl (w1_of_y_mem_S (b := d) (d := j) hXY_ord.1
              hjd hig hdS hjS hgS hiS hgh ⟨hih, hne_ij⟩ hgd hgd_i)
          · by_cases hcS : (x c).1 ∈ S
            · by_cases hcj_pos : G.PosAdj (x c).1 (y j).1
              · exact .inr (.inr (.inl (containsTemplateAt_W3_of hXY_ord.1.symm
                  (y d).2 (y j).2 (x c).2 (x g).2 (x i).2 (coe_ne hjd.symm)
                  (coe_ne fun eq ↦ hgb (eq ▸ hc_all b)) (coe_ne (Ne.symm hic)) (coe_ne hig.symm)
                  hdS hjS hcS hgS hiS hgh.symm ⟨hih.symm, fun h ↦ hne_ij h.symm⟩
                  hcd.symm hgd.symm hgd_i.symm (hc_all j).symm)))
              · exact .inl (w1_of_x_mem_S hXY_ord.1 hjd hca haS hcS hdS hjS
                  hcd ⟨hc_all j, hcj_pos⟩ had (ha_all j))
            · exact .inr (.inr (.inr (.inl (containsTemplateAt_W4_of hXY_ord.1.symm
                (y d).2 (y j).2 (y b).2 (x c).2 (x g).2 (x i).2 (coe_ne hjd.symm)
                (coe_ne (Ne.symm hbd)) (coe_ne hhb) (coe_ne fun eq ↦ hgb (eq ▸ hc_all b))
                (coe_ne (Ne.symm hic)) (coe_ne hig.symm) hdS hjS hcS hgS hiS hbS
                (fun eq ↦ hgb eq.symm) (fun eq ↦ hib eq.symm) hgh.symm
                ⟨hih.symm, fun h ↦ hne_ij h.symm⟩ hcd.symm hgd.symm hgd_i.symm
                (hc_all j).symm (hc_all b)))))
        · by_cases hij_adj : G.Adj (x i).1 (y j).1
          · exact False.elim (hfree.2.2.2.1 (containsTemplate_F4_of hXY_ord.1
              (x c).2 (x g).2 (x i).2 (y d).2 (y h).2 (y j).2
              (coe_ne fun eq ↦ hgb (eq ▸ hc_all b)) (coe_ne (Ne.symm hic)) (coe_ne hig.symm)
              (coe_ne hhd.symm) (coe_ne hjd.symm) (coe_ne (Ne.symm hjh))
              hcd hgh ⟨hij_adj, hne_ij⟩ (hc_all h) (hc_all j) hgd hgj hgd_i hih))
          · exact False.elim (hfree.2.2.2.2.1 (containsTemplate_F5_of hXY_ord.1
              (x i).2 (x c).2 (x g).2 (y d).2 (y h).2 (y j).2
              (coe_ne hic) (coe_ne hig) (coe_ne fun eq ↦ hgb (eq ▸ hc_all b))
              (coe_ne hhd.symm) (coe_ne hjd.symm) (coe_ne (Ne.symm hjh))
              hij_adj hcd hgh hgd_i hih (hc_all h) (hc_all j) hgd hgj))
end Case1And2
end Papers.arxiv_2512_14886
