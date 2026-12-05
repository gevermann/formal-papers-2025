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

import Papers.arxiv_2512_14886.TadpoleCases
import Papers.arxiv_2512_14886.ForbiddenBip
import Papers.arxiv_2512_14886.ForbiddenProps
import Mathlib.Tactic.FinCases

/-!
# Tadpole Witnesses for Non-Separable Chordal Signed Bigraphs

Formalizes Lemma `s1` (`\label{s1}`, lines 1066–1625) of Huang and Ye (`arXiv:2512.14886`),
producing an induced tadpole witness in `W₁ ∪ W₂ ∪ W₃ ∪ W₄ ∪ W₅ ∪ W₆` with the prescribed
`S`-intersections (`exists_W_of_nonSeparable_chordal`, together with the complete-bigraph
specialization `exists_W_complete_of_nonSeparable_chordal` and Case 3 `s1_case3`).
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

private lemma notMem_S_of_negAdj {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (hS : G.IsPositiveBiclique X Y S)
    {u v : V} (hneg : G.NegAdj u v) (hu : u ∈ S) : v ∉ S := by
  intro hv
  rcases hXY.mem_of_adj hneg.adj with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
  · exact hneg.not_posAdj (hS ⟨hu, huX⟩ ⟨hv, hvY⟩)
  · exact hneg.not_posAdj (hS ⟨hv, hvX⟩ ⟨hu, huY⟩).symm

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

private abbrev WDisj {V : Type*} (G : SignedSimpleGraph V) (S : Set V) : Prop :=
  ContainsTemplateAt G W1 S {1} ∨ ContainsTemplateAt G W2 S {2} ∨
    ContainsTemplateAt G W3 S {2} ∨ ContainsTemplateAt G W4 S {5} ∨
    ContainsTemplateAt G W5 S {2, 3} ∨ ContainsTemplateAt G W6 S {2, 3}

private lemma exists_min_fin {n : ℕ} (P : Fin n → Prop)
    (hex : ∃ i, P i) : ∃ m, P m ∧ ∀ {i}, P i → m ≤ i := by
  classical
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.univ.filter P) Fin.val
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  exact ⟨m, (Finset.mem_filter.mp hm).2,
    fun hi ↦ Fin.le_def.mpr (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))⟩

private lemma cases12_of_neg_in_N_zero {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y}
    (hG : G.IsChordalSignedBigraph) (hns : G.IsNonSeparableBigraph)
    (hXY_ord : G.toSimpleGraph.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ G.toSimpleGraph.IsIsolated v) (hβ : 0 < β)
    (hS_bic : G.IsPositiveBiclique X Y S)
    (hGc_nosim : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → ¬ G.IsSignedSimplicialAdj u v)
    (hy0S : (y ⟨0, hβ⟩).1 ∉ S) {k p u w : Fin α} {q r s : Fin β}
    (hkS : (x k).1 ∉ S) (huS : (x u).1 ∉ S) (hwS : (x w).1 ∉ S)
    (hrS : (y r).1 ∉ S) (hsS : (y s).1 ∉ S)
    (huw : u ≠ w) (hr0 : r ≠ ⟨0, hβ⟩) (hs0 : s ≠ ⟨0, hβ⟩)
    (hk0 : G.Adj (x k).1 (y ⟨0, hβ⟩).1) (hp0 : G.Adj (x p).1 (y ⟨0, hβ⟩).1)
    (hu0 : G.Adj (x u).1 (y ⟨0, hβ⟩).1) (hw0 : G.Adj (x w).1 (y ⟨0, hβ⟩).1)
    (hkq : G.Adj (x k).1 (y q).1) (hpq : G.NegAdj (x p).1 (y q).1)
    (hwr : G.NegAdj (x w).1 (y r).1) (hus : G.NegAdj (x u).1 (y s).1)
    (hur : G.Adj (x u).1 (y r).1) (hws : G.Adj (x w).1 (y s).1)
    (hcont : (x p).1 ∉ S → (y q).1 ∉ S → WDisj G S) : WDisj G S := by
  by_cases hq0 : q = ⟨0, hβ⟩
  · subst hq0
    by_cases hpS : (x p).1 ∈ S
    · have hfree := IsChordalSignedBigraph.isCalFFree hG
      have hbasic := basic_non_sep hns hXY_ord hiso (Fin.pos p) hβ
      have hp_all : ∀ t : Fin β, G.Adj (x p).1 (y t).1 :=
        fun t ↦ (hbasic.2.1 p hp0).symm.subset (y t).2
      by_cases hrs : r = s
      · subst hrs
        exact .inr (.inr (.inl (containsTemplateAt_W3_of hXY_ord.1.symm
          (y ⟨0, hβ⟩).2 (y r).2 (x p).2 (x w).2 (x u).2 (coe_ne hr0.symm)
          (coe_ne fun h ↦ hwS (h ▸ hpS)) (coe_ne fun h ↦ huS (h ▸ hpS)) (coe_ne huw.symm)
          hy0S hrS hpS hwS huS hwr.symm hus.symm hpq.symm hw0.symm hu0.symm (hp_all r).symm)))
      · exact False.elim (hfree.2.2.2.1 (containsTemplate_F4_of hXY_ord.1
          (x p).2 (x u).2 (x w).2 (y ⟨0, hβ⟩).2 (y s).2 (y r).2
          (coe_ne fun h ↦ huS (h ▸ hpS)) (coe_ne fun h ↦ hwS (h ▸ hpS)) (coe_ne huw)
          (coe_ne hs0.symm) (coe_ne hr0.symm) (coe_ne (Ne.symm hrs))
          hpq hus hwr (hp_all s) (hp_all r) hu0 hur hw0 hws))
    · exact hcont hpS hy0S
  · by_cases hpS : (x p).1 ∈ S
    · have hqS : (y q).1 ∉ S := notMem_S_of_negAdj hXY_ord.1 hS_bic hpq hpS
      rcases s1_case1 hG hns hXY_ord hiso hβ hS_bic hGc_nosim hy0S hkS hpS hqS hq0 hk0 hp0 hkq hpq
        with h | h | h | h
      exacts [.inl h, .inr (.inr (.inl h)),
        .inr (.inr (.inr (.inr (.inl h)))), .inr (.inr (.inr (.inr (.inr h))))]
    · by_cases hqS : (y q).1 ∈ S
      · rcases s1_case2 hG hns hXY_ord hiso hβ hS_bic hGc_nosim hy0S hpS hqS hp0 hpq
          with h | h | h | h | h
        exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)),
          .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr (.inl h))))]
      · exact hcont hpS hqS

private lemma w2_of_nadj_in_biclique {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y}
    (hG : G.IsChordalSignedBigraph) (hns : G.IsNonSeparableBigraph)
    (hXY_ord : G.toSimpleGraph.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ G.toSimpleGraph.IsIsolated v) (hβ : 0 < β)
    (hS_bic : G.IsPositiveBiclique X Y S)
    (hGc_nosim : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → ¬ G.IsSignedSimplicialAdj u v)
    {yl yr : Fin β} {xi xj xg : Fin α} (hlr : yl ≠ yr) (hij : xi ≠ xj)
    (hylS : (y yl).1 ∉ S) (hyrS : (y yr).1 ∉ S) (hxiS : (x xi).1 ∉ S) (hxjS : (x xj).1 ∉ S)
    (hxi0 : G.Adj (x xi).1 (y ⟨0, hβ⟩).1) (hxj0 : G.Adj (x xj).1 (y ⟨0, hβ⟩).1)
    (hneg_ir : G.NegAdj (x xi).1 (y yr).1) (hneg_jr : G.NegAdj (x xj).1 (y yr).1)
    (hadj_il : G.Adj (x xi).1 (y yl).1) (hadj_jl : G.Adj (x xj).1 (y yl).1)
    (hadj_gr : G.Adj (x xg).1 (y yr).1) (hnadj_gl : ¬ G.Adj (x xg).1 (y yl).1) :
    ContainsTemplateAt G W2 S {2} := by
  have hgi : xg ≠ xi := fun h ↦ hnadj_gl (h ▸ hadj_il)
  have hgj : xg ≠ xj := fun h ↦ hnadj_gl (h ▸ hadj_jl)
  by_cases hxgS : (x xg).1 ∈ S
  · exact containsTemplateAt_W2_of hXY_ord.1.symm (y yl).2 (y yr).2 (x xg).2 (x xi).2 (x xj).2
      (coe_ne hlr) (coe_ne hgi) (coe_ne hgj) (coe_ne hij) hylS hyrS hxgS hxiS hxjS
      (fun h ↦ hnadj_gl h.symm) hneg_ir.symm hneg_jr.symm hadj_il.symm hadj_jl.symm hadj_gr.symm
  · exact nonseparableZ1_with_sep hG hns hXY_ord hiso hβ hS_bic hGc_nosim hxiS hxjS hxgS hyrS
      hxi0 hxj0 (matchesTemplate_Z1_of hXY_ord.1 (y yl).2 (y yr).2 (x xi).2 (x xj).2 (x xg).2
        (coe_ne hlr) (coe_ne hij) (coe_ne hgi.symm) (coe_ne hgj.symm)
        hnadj_gl hneg_ir.symm hneg_jr.symm hadj_il.symm hadj_jl.symm hadj_gr.symm)

private lemma w4_of_nadj_pair {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y}
    (hG : G.IsChordalSignedBigraph) (hns : G.IsNonSeparableBigraph)
    (hXY_ord : G.toSimpleGraph.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ G.toSimpleGraph.IsIsolated v) (hβ : 0 < β)
    (hS_bic : G.IsPositiveBiclique X Y S)
    (hGc_nosim : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → ¬ G.IsSignedSimplicialAdj u v)
    {yl yq yr : Fin β} {xi xj xg : Fin α}
    (hlq : yl ≠ yq) (hlr : yl ≠ yr) (hqr : yq ≠ yr) (hij : xi ≠ xj)
    (hylS : (y yl).1 ∉ S) (hyqS : (y yq).1 ∉ S) (hyrS : (y yr).1 ∉ S)
    (hxiS : (x xi).1 ∉ S) (hxjS : (x xj).1 ∉ S)
    (hxi0 : G.Adj (x xi).1 (y ⟨0, hβ⟩).1) (hxj0 : G.Adj (x xj).1 (y ⟨0, hβ⟩).1)
    (hneg_il : G.NegAdj (x xi).1 (y yl).1) (hneg_iq : G.NegAdj (x xi).1 (y yq).1)
    (hneg_jr : G.NegAdj (x xj).1 (y yr).1)
    (hadj_ir : G.Adj (x xi).1 (y yr).1) (hadj_jl : G.Adj (x xj).1 (y yl).1)
    (hadj_jq : G.Adj (x xj).1 (y yq).1) (hadj_gr : G.Adj (x xg).1 (y yr).1)
    (hnadj_gl : ¬ G.Adj (x xg).1 (y yl).1) (hnadj_gq : ¬ G.Adj (x xg).1 (y yq).1) :
    ContainsTemplateAt G W4 S {5} := by
  have hgi : xg ≠ xi := fun h ↦ hnadj_gl (h ▸ hneg_il.adj)
  have hgj : xg ≠ xj := fun h ↦ hnadj_gl (h ▸ hadj_jl)
  by_cases hxgS : (x xg).1 ∈ S
  · exact containsTemplateAt_W4_of hXY_ord.1 (x xj).2 (x xi).2 (x xg).2 (y yr).2 (y yl).2 (y yq).2
      (coe_ne hij.symm) (coe_ne hgj.symm) (coe_ne hgi.symm) (coe_ne hlr.symm) (coe_ne hqr.symm)
      (coe_ne hlq) hxjS hxiS hyrS hylS hyqS hxgS hnadj_gl hnadj_gq
      hneg_il hneg_iq hneg_jr hadj_jl hadj_jq hadj_ir hadj_gr.symm
  · exact nonseparableZ2_with_sep hG hns hXY_ord hiso hβ hS_bic hGc_nosim hxiS hxjS hxgS hyrS
      hxi0 hxj0 (matchesTemplate_Z2_of hXY_ord.1 (y yl).2 (y yq).2 (y yr).2 (x xi).2 (x xj).2
        (x xg).2 (coe_ne hlq) (coe_ne hlr) (coe_ne hqr) (coe_ne hij) (coe_ne hgi.symm)
        (coe_ne hgj.symm) hnadj_gl hnadj_gq hneg_il.symm hneg_iq.symm hneg_jr.symm
        hadj_jl.symm hadj_jq.symm hadj_ir.symm hadj_gr.symm)

private lemma false_of_F2 {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hfree : IsCalFFree G) (hXY : G.IsSignedBigraphWith X Y) {x0 x1 y0 y1 y2 : V}
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y)
    (hx : x0 ≠ x1) (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy12 : y1 ≠ y2)
    (h00 : G.NegAdj x0 y0) (h01 : G.NegAdj x0 y1) (h11 : G.NegAdj x1 y1) (h12 : G.NegAdj x1 y2)
    (h02 : G.Adj x0 y2) (h10 : G.Adj x1 y0) : False :=
  hfree.2.1 (containsTemplate_F2_of hXY hx0 hx1 hy0 hy1 hy2 hx hy01 hy02 hy12
    h00 h01 h11 h12 h02 h10)

private lemma false_of_F4 {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hfree : IsCalFFree G) (hXY : G.IsSignedBigraphWith X Y) {x0 x1 x2 y0 y1 y2 : V}
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y)
    (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx12 : x1 ≠ x2)
    (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy12 : y1 ≠ y2)
    (h00 : G.NegAdj x0 y0) (h11 : G.NegAdj x1 y1) (h22 : G.NegAdj x2 y2)
    (h01 : G.Adj x0 y1) (h02 : G.Adj x0 y2) (h10 : G.Adj x1 y0)
    (h12 : G.Adj x1 y2) (h20 : G.Adj x2 y0) (h21 : G.Adj x2 y1) : False :=
  hfree.2.2.2.1 (containsTemplate_F4_of hXY hx0 hx1 hx2 hy0 hy1 hy2
    hx01 hx02 hx12 hy01 hy02 hy12 h00 h11 h22 h01 h02 h10 h12 h20 h21)

private lemma false_of_F5 {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hfree : IsCalFFree G) (hXY : G.IsSignedBigraphWith X Y) {x0 x1 x2 y0 y1 y2 : V}
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y)
    (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx12 : x1 ≠ x2)
    (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy12 : y1 ≠ y2)
    (hn02 : ¬ G.Adj x0 y2) (h10 : G.NegAdj x1 y0) (h21 : G.NegAdj x2 y1)
    (h00 : G.Adj x0 y0) (h01 : G.Adj x0 y1) (h11 : G.Adj x1 y1)
    (h12 : G.Adj x1 y2) (h20 : G.Adj x2 y0) (h22 : G.Adj x2 y2) : False :=
  hfree.2.2.2.2.1 (containsTemplate_F5_of hXY hx0 hx1 hx2 hy0 hy1 hy2
    hx01 hx02 hx12 hy01 hy02 hy12 hn02 h10 h21 h00 h01 h11 h12 h20 h22)

private lemma false_of_two_left_one_right_neg {V : Type*} {G : SignedSimpleGraph V} {U W : Set V}
    (hfree : IsCalFFree G) (hUW : G.IsSignedBigraphWith U W)
    {u1 u2 u3 g v1 v2 h : V} (hu1 : u1 ∈ U) (hu2 : u2 ∈ U) (hu3 : u3 ∈ U) (hg : g ∈ U)
    (hv1 : v1 ∈ W) (hv2 : v2 ∈ W) (hh : h ∈ W)
    (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hv12 : v1 ≠ v2) (hhv1 : h ≠ v1) (hgu3 : g ≠ u3)
    (h11 : G.NegAdj u1 v1) (h21 : G.NegAdj u2 v1)
    (h32 : G.NegAdj u3 v2) (hgh : G.NegAdj g h)
    (h12 : G.Adj u1 v2) (h22 : G.Adj u2 v2) (h31 : G.Adj u3 v1)
    (hg1 : G.Adj g v1) (hg2 : G.Adj g v2)
    (h1h : G.Adj u1 h) (h2h : G.Adj u2 h) (h3h : G.Adj u3 h) : False := by
  by_cases hh2 : h = v2
  · subst h
    by_cases hg1' : g = u1
    · subst g
      by_cases hu23 : u2 = u3
      · subst u3; exact hfree.1
          (containsTemplate_F1_of hUW hu1 hu2 hv1 hv2 hu12 hv12 h11 hgh h21 h32)
      · exact false_of_F2 hfree hUW.symm hv1 hv2 hu2 hu1 hu3 hv12 hu12.symm hu23 hu13
          h21.symm h11.symm hgh.symm h32.symm h31.symm h22.symm
    · by_cases hg2' : g = u2
      · by_cases hu23 : u2 = u3
        · exact hgu3 (hg2'.trans hu23)
        · subst g; exact false_of_F2 hfree hUW.symm hv1 hv2 hu1 hu2 hu3 hv12 hu12 hu13 hu23
            h11.symm h21.symm hgh.symm h32.symm h31.symm h12.symm
      · by_cases hu23 : u2 = u3
        · subst u3; exact false_of_F2 hfree hUW.symm hv1 hv2 hu1 hu2 hg hv12
            hu12 (Ne.symm hg1') (Ne.symm hg2')
            h11.symm h21.symm h32.symm hgh.symm hg1.symm h12.symm
        · exact hfree.2.2.1 (containsTemplate_F3_of hUW.symm hv1 hv2 hu1 hu2 hg hu3
            hv12 hu12 (Ne.symm hg1') hu13 (Ne.symm hg2') hu23 hgu3
            h11.symm h21.symm hgh.symm h32.symm hg1.symm h31.symm h12.symm h22.symm)
  · by_cases hg1' : g = u1
    · subst g
      by_cases hu23 : u2 = u3
      · subst u3; exact false_of_F2 hfree hUW hu1 hu2 hh hv1 hv2 hu12 hhv1 hh2 hv12
          hgh h11 h21 h32 h12 h2h
      · exact false_of_F4 hfree hUW hu1 hu2 hu3 hh hv1 hv2 hu12 hu13 hu23 hhv1 hh2 hv12
          hgh h21 h32 h11.adj h12 h2h h22 h3h h31
    · by_cases hg2' : g = u2
      · by_cases hu23 : u2 = u3
        · exact hgu3 (hg2'.trans hu23)
        · subst g; exact false_of_F4 hfree hUW hu2 hu1 hu3 hh hv1 hv2
            hu12.symm hu23 hu13 hhv1 hh2 hv12 hgh h11 h32 h21.adj h22 h1h h12 h3h h31
      · by_cases hu23 : u2 = u3
        · subst u3; exact false_of_F4 hfree hUW hg hu1 hu2 hh hv1 hv2
            hg1' hg2' hu12 hhv1 hh2 hv12 hgh h11 h32 hg1 hg2 h1h h12 h2h h21.adj
        · exact false_of_F4 hfree hUW hg hu2 hu3 hh hv1 hv2 hg2' hgu3 hu23 hhv1 hh2 hv12
            hgh h21 h32 hg1 hg2 h2h h22 h3h h31

end Helpers

section CompleteCase

private lemma complete_isSignedSimplicialAdj_iff {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (hcomp : G.toSimpleGraph.IsCompleteBetween X Y)
    {u v : V} (hu : u ∈ X) (hv : v ∈ Y) :
    G.IsSignedSimplicialAdj u v ↔ ∀ a ∈ X, ∀ b ∈ Y, a ≠ u → b ≠ v → G.PosAdj a b :=
  ⟨fun h _ ha _ hb hau hbv ↦ h.2 ⟨(hcomp ha hv).symm, hau⟩ ⟨hcomp hu hb, hbv⟩,
   fun h ↦ ⟨hcomp hu hv, fun _ ha _ hb ↦
     h _ (hXY.mem_of_mem_adj' hv ha.1.symm) _ (hXY.mem_of_mem_adj hu hb.1) ha.2 hb.2⟩⟩

private lemma s1_complete_of_left_neg {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    (hG : G.IsChordalSignedBigraph) (hXY : G.IsSignedBigraphWith X Y)
    (hcomp : G.toSimpleGraph.IsCompleteBetween X Y) (hS_bic : G.IsPositiveBiclique X Y S)
    (hGc_nt : (G.induce Sᶜ).IsNontrivial)
    (hGc_nosim : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → ¬ G.IsSignedSimplicialAdj u v)
    (hex : ∃ x ∈ S ∩ X, ∃ y ∉ S, G.NegAdj x y) :
    ContainsTemplateAt G W1 S {1} ∨ ContainsTemplateAt G W3 S {2} ∨
      ContainsTemplateAt G W5 S {2, 3} := by
  classical
  have neg_of_np : ∀ {a b}, a ∈ X → b ∈ Y → ¬ G.PosAdj a b → G.NegAdj a b := fun ha hb hnp ↦ by
    rcases G.adj_iff_posAdj_or_negAdj.mp (hcomp ha hb) with hp | hn
    exacts [absurd hp hnp, hn]
  obtain ⟨u₀, v₀, hadj₀⟩ := SignedSimpleGraph.isNontrivial_iff.mp hGc_nt
  obtain ⟨x_f, hx_fX, hx_fS, y_f, hy_fY, hy_fS⟩ : ∃ a ∈ X, a ∉ S ∧ ∃ b ∈ Y, b ∉ S := by
    rcases hXY.mem_of_adj hadj₀ with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    exacts [⟨u₀.1, huX, u₀.2, v₀.1, hvY, v₀.2⟩, ⟨v₀.1, hvX, v₀.2, u₀.1, huY, u₀.2⟩]
  have neg_Y : ∀ {a b}, a ∈ X → G.NegAdj a b → b ∈ Y := fun ha h ↦ hXY.mem_of_mem_adj ha h.adj
  have neg_X : ∀ {a b}, b ∈ Y → G.NegAdj b a → a ∈ X :=
    fun hb h ↦ hXY.mem_of_mem_adj' hb h.adj.symm
  by_cases h2X : ∃ x ∈ S ∩ X, ∃ y₁ y₂, y₁ ≠ y₂ ∧ y₁ ∉ S ∧ y₂ ∉ S ∧ G.NegAdj x y₁ ∧ G.NegAdj x y₂
  · obtain ⟨x, ⟨hxS, hxX⟩, y₁, y₂, hy12, hy1S, hy2S, hxy1, hxy2⟩ := h2X
    exact .inl (containsTemplateAt_W1_of hXY hx_fX hxX (neg_Y hxX hxy1) (neg_Y hxX hxy2)
      (fun h ↦ hx_fS (h ▸ hxS)) hy12 hx_fS hxS hy1S hy2S hxy1 hxy2
      (hcomp hx_fX (neg_Y hxX hxy1)) (hcomp hx_fX (neg_Y hxX hxy2)))
  by_cases h2Y : ∃ y ∈ S ∩ Y, ∃ x₁ x₂, x₁ ≠ x₂ ∧ x₁ ∉ S ∧ x₂ ∉ S ∧ G.NegAdj y x₁ ∧ G.NegAdj y x₂
  · obtain ⟨y, ⟨hyS, hyY⟩, x₁, x₂, hx12, hx1S, hx2S, hyx1, hyx2⟩ := h2Y
    exact .inl (containsTemplateAt_W1_of hXY.symm hy_fY hyY (neg_X hyY hyx1) (neg_X hyY hyx2)
      (fun h ↦ hy_fS (h ▸ hyS)) hx12 hy_fS hyS hx1S hx2S hyx1 hyx2
      (hcomp (neg_X hyY hyx1) hy_fY).symm (hcomp (neg_X hyY hyx2) hy_fY).symm)
  obtain ⟨x, ⟨hxS, hxX⟩, y, hyS, hxy⟩ := hex
  have hyY := neg_Y hxX hxy
  have hsim_cross : ∀ {x' y'}, x' ∈ X → y' ∈ Y → x' ∉ S → y' ≠ y →
      G.NegAdj x' y' → G.IsSignedSimplicialAdj x y' := by
    intro x' y' hx'X hy'Y hx'S hy'y hx'y'
    obtain ⟨e, he⟩ := hG.exists_isSignedSimplicialEdge ⟨s(u₀.1, v₀.1), hadj₀⟩
    induction e using Sym2.ind with | _ u v =>
      rw [isSignedSimplicialEdge_mk] at he
      wlog hux : u ∈ X ∧ v ∈ Y generalizing u v
      · rcases hXY.mem_of_adj he.adj with h | h
        exacts [absurd h hux, this v u he.symm ⟨h.2, h.1⟩]
      rcases hux with ⟨huX, hvY⟩
      by_cases hux' : u = x
      · subst u; have hvy' : v = y' := by
          by_contra hvy'; exact hx'y'.not_posAdj
            (he.2 ⟨(hcomp hx'X hvY).symm, fun h ↦ hx'S (h ▸ hxS)⟩ ⟨hcomp hxX hy'Y, Ne.symm hvy'⟩)
        exact hvy' ▸ he
      · have hvy : v = y := by
          by_contra hvy; exact hxy.not_posAdj
            (he.2 ⟨(hcomp hxX hvY).symm, Ne.symm hux'⟩ ⟨hcomp huX hyY, Ne.symm hvy⟩)
        subst v; have hux'2 : u = x' := by
          by_contra hux'2; exact hx'y'.not_posAdj
            (he.2 ⟨(hcomp hx'X hyY).symm, Ne.symm hux'2⟩ ⟨hcomp huX hy'Y, hy'y⟩)
        subst u; exact False.elim (hGc_nosim x' y hx'S hyS he.adj he)
  by_cases hYneg : ∃ y₀ ∈ S ∩ Y, ∃ x₀ ∉ S, G.NegAdj y₀ x₀
  · obtain ⟨y₀, ⟨hy0S, hy0Y⟩, x₀, hx0S, hy0x0⟩ := hYneg
    have hx0X := neg_X hy0Y hy0x0
    have hsim_xy0 := hsim_cross hx0X hy0Y hx0S (fun eq ↦ hyS (eq ▸ hy0S)) hy0x0.symm
    refine False.elim (hGc_nosim x₀ y hx0S hyS (hcomp hx0X hyY)
      ((complete_isSignedSimplicialAdj_iff hXY hcomp hx0X hyY).mpr fun a ha b hb hax0 hby ↦ ?_))
    by_contra hnp; have hab_neg := neg_of_np ha hb hnp
    by_cases hax : a = x
    · subst a; exact h2X ⟨x, ⟨hxS, hxX⟩, y, b, hby.symm, hyS,
        notMem_S_of_negAdj hXY hS_bic hab_neg hxS, hxy, hab_neg⟩
    · by_cases hby0 : b = y₀
      · subst b; exact h2Y ⟨y₀, ⟨hy0S, hy0Y⟩, x₀, a, hax0.symm, hx0S,
          notMem_S_of_negAdj hXY hS_bic hab_neg.symm hy0S, hy0x0, hab_neg.symm⟩
      · exact hab_neg.not_posAdj
          (((complete_isSignedSimplicialAdj_iff hXY hcomp hxX hy0Y).mp hsim_xy0) a ha b hb hax hby0)
  by_cases h1X : ∀ x' ∈ S ∩ X, ∀ y' ∉ S, G.NegAdj x' y' → x' = x
  · have hnoS_neg : ∀ {p q}, G.NegAdj p q →
        (p = x ∧ q = y) ∨ (p = y ∧ q = x) ∨ (p ∉ S ∧ q ∉ S) := by
      intro p q hpq
      by_cases hpS : p ∈ S
      · have hqS := notMem_S_of_negAdj hXY hS_bic hpq hpS
        rcases hXY.mem_of_adj hpq.adj with ⟨hpX, _⟩ | ⟨hpY, _⟩
        · have hpx : p = x := h1X p ⟨hpS, hpX⟩ q hqS hpq; subst p
          by_cases hqy : q = y
          · exact .inl ⟨rfl, hqy⟩
          · exact False.elim (h2X ⟨x, ⟨hxS, hxX⟩, y, q, Ne.symm hqy, hyS, hqS, hxy, hpq⟩)
        · exact False.elim (hYneg ⟨p, ⟨hpS, hpY⟩, q, hqS, hpq⟩)
      · by_cases hqS : q ∈ S
        · rcases hXY.mem_of_adj hpq.symm.adj with ⟨hqX, _⟩ | ⟨hqY, _⟩
          · have hqx : q = x := h1X q ⟨hqS, hqX⟩ p hpS hpq.symm; subst q
            by_cases hpy : p = y
            · exact .inr (.inl ⟨hpy, rfl⟩)
            · exact False.elim (h2X ⟨x, ⟨hxS, hxX⟩, y, p, Ne.symm hpy, hyS, hpS, hxy, hpq.symm⟩)
          · exact False.elim (hYneg ⟨q, ⟨hqS, hqY⟩, p, hpS, hpq.symm⟩)
        · exact .inr (.inr ⟨hpS, hqS⟩)
    have hxf_nosim := hGc_nosim x_f y hx_fS hyS (hcomp hx_fX hyY)
    rw [complete_isSignedSimplicialAdj_iff hXY hcomp hx_fX hyY] at hxf_nosim
    push Not at hxf_nosim
    obtain ⟨x'', hx''X, y'', hy''Y, hx''xf, hy''y, hnp''⟩ := hxf_nosim
    have hx''y'' := neg_of_np hx''X hy''Y hnp''
    have hx''S : x'' ∉ S := fun h ↦ by
      rcases hnoS_neg hx''y'' with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨hn, _⟩
      exacts [hy''y rfl, Set.disjoint_left.mp hXY.disjoint hx''X hyY, hn h]
    have hy''S : y'' ∉ S := fun h ↦ by
      rcases hnoS_neg hx''y'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, hn⟩
      exacts [hyS h, Set.disjoint_left.mp hXY.disjoint hxX hy''Y, hn h]
    have hsim_xy'' := hsim_cross hx''X hy''Y hx''S hy''y hx''y''
    have hx''y_nosim := hGc_nosim x'' y hx''S hyS (hcomp hx''X hyY)
    rw [complete_isSignedSimplicialAdj_iff hXY hcomp hx''X hyY] at hx''y_nosim
    push Not at hx''y_nosim
    obtain ⟨x''', hx'''X, y''', hy'''Y, hx'''x'', hy'''y, hnp'''⟩ := hx''y_nosim
    have hx'''y''' := neg_of_np hx'''X hy'''Y hnp'''
    have hy'''_eq : y''' = y'' := by
      by_contra hne; exact hx'''y'''.not_posAdj
        (((complete_isSignedSimplicialAdj_iff hXY hcomp hxX hy''Y).mp hsim_xy'')
          x''' hx'''X y''' hy'''Y (fun h ↦ h2X ⟨x, ⟨hxS, hxX⟩, y, y''', hy'''y.symm, hyS,
            notMem_S_of_negAdj hXY hS_bic (h ▸ hx'''y''') hxS, hxy, h ▸ hx'''y'''⟩) hne)
    subst y'''
    have hx'''S : x''' ∉ S := fun h ↦ by
      rcases hnoS_neg hx'''y''' with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨hn, _⟩
      exacts [hy'''y rfl, Set.disjoint_left.mp hXY.disjoint hx'''X hyY, hn h]
    exact .inr (.inl (containsTemplateAt_W3_of hXY.symm hyY hy''Y hxX hx''X hx'''X
      hy''y.symm (fun h ↦ hx''S (h ▸ hxS)) (fun h ↦ hx'''S (h ▸ hxS)) hx'''x''.symm
      hyS hy''S hxS hx''S hx'''S hx''y''.symm hx'''y'''.symm hxy.symm
      (hcomp hx''X hyY).symm (hcomp hx'''X hyY).symm (hcomp hxX hy''Y).symm))
  · push Not at h1X
    obtain ⟨x', ⟨hx'S, hx'X⟩, y', hy'S, hx'y', hx'x⟩ := h1X
    have hy'Y := neg_Y hx'X hx'y'
    by_cases hy'y : y' = y
    · rw [hy'y] at hy'S hx'y'
      by_cases hall_y : ∀ a ∈ S ∩ X, ∀ b ∉ S, G.NegAdj a b → b = y
      · obtain ⟨e, he⟩ := hG.exists_isSignedSimplicialEdge ⟨s(u₀.1, v₀.1), hadj₀⟩
        have hinc_y : ∀ {p q}, G.NegAdj p q → p = y ∨ q = y := by
          induction e using Sym2.ind with | _ u v =>
            rw [isSignedSimplicialEdge_mk] at he
            have hv_eq_y : (u ∈ X ∧ v = y) ∨ (v ∈ X ∧ u = y) := by
              rcases hXY.mem_of_adj he.adj with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
              · refine .inl ⟨huX, ?_⟩
                by_contra hvy
                by_cases hux : u = x
                · subst u; exact hx'y'.not_posAdj
                    (he.2 ⟨(hcomp hx'X hvY).symm, hx'x⟩ ⟨hcomp hxX hyY, Ne.symm hvy⟩)
                · exact hxy.not_posAdj
                    (he.2 ⟨(hcomp hxX hvY).symm, Ne.symm hux⟩ ⟨hcomp huX hyY, Ne.symm hvy⟩)
              · refine .inr ⟨hvX, ?_⟩
                by_contra huy
                by_cases hvx : v = x
                · subst v; exact hx'y'.not_posAdj
                    (he.2 ⟨hcomp hxX hyY, Ne.symm huy⟩ ⟨(hcomp hx'X huY).symm, hx'x⟩).symm
                · exact hxy.not_posAdj
                    (he.2 ⟨hcomp hvX hyY, Ne.symm huy⟩ ⟨(hcomp hxX huY).symm, Ne.symm hvx⟩).symm
            obtain ⟨w, hwX, hwS, hsim_wy⟩ : ∃ w ∈ X, w ∈ S ∧ G.IsSignedSimplicialAdj w y := by
              rcases hv_eq_y with ⟨huX, hvy⟩ | ⟨hvX, huy⟩
              · rw [hvy] at he; by_cases huS : u ∈ S
                exacts [⟨u, huX, huS, he⟩, False.elim (hGc_nosim u y huS hyS he.adj he)]
              · rw [huy] at he; by_cases hvS : v ∈ S
                exacts [⟨v, hvX, hvS, he.symm⟩, False.elim (hGc_nosim y v hyS hvS he.adj he)]
            intro p q hpq; by_contra hnoty; push Not at hnoty
            rcases hXY.mem_of_adj hpq.adj with ⟨hpX, hqY⟩ | ⟨hpY, hqX⟩
            · by_cases hpw : p = w
              · subst p; exact hnoty.2 (hall_y w ⟨hwS, hwX⟩ q
                  (notMem_S_of_negAdj hXY hS_bic hpq hwS) hpq)
              · exact hpq.not_posAdj
                  (((complete_isSignedSimplicialAdj_iff hXY hcomp hwX hyY).mp hsim_wy)
                    p hpX q hqY hpw hnoty.2)
            · by_cases hqw : q = w
              · subst q; exact hnoty.1 (hall_y w ⟨hwS, hwX⟩ p
                  (notMem_S_of_negAdj hXY hS_bic hpq.symm hwS) hpq.symm)
              · exact hpq.symm.not_posAdj
                  (((complete_isSignedSimplicialAdj_iff hXY hcomp hwX hyY).mp hsim_wy)
                    q hqX p hpY hqw hnoty.1)
        refine False.elim (hGc_nosim x_f y hx_fS hyS (hcomp hx_fX hyY)
          ((complete_isSignedSimplicialAdj_iff hXY hcomp hx_fX hyY).mpr fun a ha b hb _ hby ↦ ?_))
        by_contra hnp
        rcases hinc_y (neg_of_np ha hb hnp) with rfl | rfl
        exacts [Set.disjoint_left.mp hXY.disjoint ha hyY, hby rfl]
      · push Not at hall_y
        obtain ⟨x'', ⟨hx''S, hx''X⟩, y'', hy''S, hx''y'', hy''y⟩ := hall_y
        have hy''Y := neg_Y hx''X hx''y''
        have hx''x : x'' ≠ x := fun h ↦ by
          subst h; exact h2X ⟨x'', ⟨hx''S, hx''X⟩, y, y'', hy''y.symm, hyS, hy''S, hxy, hx''y''⟩
        exact .inr (.inr (containsTemplateAt_W5_of hXY.symm hyY hy''Y hxX hx''X hx_fX
          (Ne.symm hy''y) hx''x.symm (fun h ↦ hx_fS (h ▸ hxS)) (fun h ↦ hx_fS (h ▸ hx''S))
          hyS hy''S hxS hx''S hx_fS hxy.symm hx''y''.symm
          (hcomp hx''X hyY).symm (hcomp hx_fX hyY).symm
          (hcomp hxX hy''Y).symm (hcomp hx_fX hy''Y).symm))
    · exact .inr (.inr (containsTemplateAt_W5_of hXY.symm hyY hy'Y hxX hx'X hx_fX
        (Ne.symm hy'y) (fun h ↦ hx'x h.symm)
        (fun h ↦ hx_fS (h ▸ hxS)) (fun h ↦ hx_fS (h ▸ hx'S))
        hyS hy'S hxS hx'S hx_fS hxy.symm hx'y'.symm (hcomp hx'X hyY).symm (hcomp hx_fX hyY).symm
        (hcomp hxX hy'Y).symm (hcomp hx_fX hy'Y).symm))

/-- Complete-bigraph specialization of Lemma `s1` (`\label{s1}`, L1087–1137): if `G` is a chordal
non-separable signed complete bigraph satisfying the separator conditions of Lemma `s1`, then `G`
contains `W₁`, `W₃`, or `W₅` as an induced subgraph with the prescribed `S`-intersections. -/
theorem exists_W_complete_of_nonSeparable_chordal {V : Type*}
    {G : SignedSimpleGraph V} {X Y S : Set V}
    (hG : G.IsChordalSignedBigraph)
    (hXY : G.IsSignedBigraphWith X Y)
    (hcomp : G.toSimpleGraph.IsCompleteBetween X Y)
    (hS_bic : G.IsPositiveBiclique X Y S)
    (hGc_nt : (G.induce Sᶜ).IsNontrivial)
    (hGc_nosim : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → ¬ G.IsSignedSimplicialAdj u v) :
    ContainsTemplateAt G W1 S {1} ∨ ContainsTemplateAt G W3 S {2} ∨
      ContainsTemplateAt G W5 S {2, 3} := by
  have hadj_of_adj : ∀ {p q r s}, G.Adj p q → G.Adj q r → G.Adj p s → G.Adj r s := by
    intro p q r s hpq hqr hps
    rcases hXY.mem_of_adj hpq with ⟨hpX, hqY⟩ | ⟨hpY, hqX⟩
    · exact hcomp (hXY.mem_of_mem_adj' hqY hqr.symm) (hXY.mem_of_mem_adj hpX hps)
    · exact (hcomp (hXY.mem_of_mem_adj' hpY hps.symm) (hXY.mem_of_mem_adj hqX hqr)).symm
  have hadj_cross : ∀ {p q r s}, G.Adj p q → G.Adj r s →
      (G.Adj q r ∧ G.Adj p s) ∨ (G.Adj p r ∧ G.Adj q s) := by
    intro p q r s hpq hrs
    rcases hXY.mem_of_adj hpq with ⟨hpX, hqY⟩ | ⟨hpY, hqX⟩ <;>
      rcases hXY.mem_of_adj hrs with ⟨hrX, hsY⟩ | ⟨hrY, hsX⟩
    exacts [.inl ⟨(hcomp hrX hqY).symm, hcomp hpX hsY⟩,
      .inr ⟨hcomp hpX hrY, (hcomp hsX hqY).symm⟩,
      .inr ⟨(hcomp hrX hpY).symm, hcomp hqX hsY⟩,
      .inl ⟨hcomp hqX hrY, (hcomp hsX hpY).symm⟩]
  obtain ⟨u₀, v₀, hadj₀⟩ := SignedSimpleGraph.isNontrivial_iff.mp hGc_nt
  have hex_cross : ∃ s ∈ S, ∃ t ∉ S, G.NegAdj s t := by
    by_contra hno; push Not at hno
    obtain ⟨e, he⟩ := hG.exists_isSignedSimplicialEdge ⟨s(u₀.1, v₀.1), hadj₀⟩
    induction e using Sym2.ind with | _ u₁ v₁ =>
      rw [isSignedSimplicialEdge_mk] at he
      have hS_or : u₁ ∈ S ∨ v₁ ∈ S := by
        by_contra hnot; push Not at hnot; exact hGc_nosim u₁ v₁ hnot.1 hnot.2 he.adj he
      wlog hu₁S : u₁ ∈ S generalizing u₁ v₁
      · exact this v₁ u₁ he.symm hS_or.symm (hS_or.resolve_left hu₁S)
      have hall_pos_of_S : ∀ p ∈ S, ∀ q, G.Adj p q → G.PosAdj p q := by
        intro p hp q hpq
        by_cases hqS : q ∈ S
        · rcases hXY.mem_of_adj hpq with ⟨hpX, hqY⟩ | ⟨hpY, hqX⟩
          exacts [hS_bic ⟨hp, hpX⟩ ⟨hqS, hqY⟩, (hS_bic ⟨hqS, hqX⟩ ⟨hp, hpY⟩).symm]
        · exact (G.adj_iff_posAdj_or_negAdj.mp hpq).resolve_right (hno p hp q hqS)
      have hv₁S : v₁ ∉ S := fun hv₁S ↦ by
        refine hGc_nosim u₀.1 v₀.1 u₀.2 v₀.2 hadj₀ ⟨hadj₀, fun a ha b hb ↦ ?_⟩
        have hadj_ab : G.Adj a b := hadj_of_adj hadj₀ ha.1 hb.1
        by_cases hau : a = u₁
        · subst a; exact hall_pos_of_S u₁ hu₁S b hadj_ab
        · by_cases hbv : b = v₁
          · subst b; exact (hall_pos_of_S v₁ hv₁S a hadj_ab.symm).symm
          · rcases hadj_cross he.adj hadj_ab with ⟨hv1a, hu1b⟩ | ⟨hu1a, hv1b⟩
            · exact he.2 ⟨hv1a, hau⟩ ⟨hu1b, hbv⟩
            · by_cases hbu1 : b = u₁
              · subst b; exact (hall_pos_of_S u₁ hu₁S a hadj_ab.symm).symm
              · by_cases hav1 : a = v₁
                · subst a; exact hall_pos_of_S v₁ hv₁S b hadj_ab
                · exact (he.2 ⟨hv1b, hbu1⟩ ⟨hu1a, hav1⟩).symm
      have hneg_v₁ : ∀ p q, G.NegAdj p q → p = v₁ ∨ q = v₁ := by
        intro p q hpq; by_contra hnot; push Not at hnot
        by_cases hpu : p = u₁
        · subst p; exact hpq.not_posAdj (hall_pos_of_S u₁ hu₁S q hpq.adj)
        · by_cases hqu : q = u₁
          · subst q; exact hpq.symm.not_posAdj (hall_pos_of_S u₁ hu₁S p hpq.symm.adj)
          · rcases hadj_cross he.adj hpq.adj with ⟨hv1p, hu1q⟩ | ⟨hu1p, hv1q⟩
            exacts [hpq.not_posAdj (he.2 ⟨hv1p, hpu⟩ ⟨hu1q, hnot.2⟩),
              hpq.symm.not_posAdj (he.2 ⟨hv1q, hqu⟩ ⟨hu1p, hnot.1⟩)]
      have hv₁_nadj : ∃ w ∉ S, G.NegAdj v₁ w := by
        by_contra hnov; push Not at hnov
        refine hGc_nosim u₀.1 v₀.1 u₀.2 v₀.2 hadj₀ ⟨hadj₀, fun a ha b hb ↦ ?_⟩
        refine (G.adj_iff_posAdj_or_negAdj.mp (hadj_of_adj hadj₀ ha.1 hb.1)).resolve_right
          fun hneg ↦ ?_
        rcases hneg_v₁ a b hneg with ha_eq | hb_eq
        · exact hnov b (fun hbS ↦ (ha_eq ▸ hneg).not_posAdj
            (hall_pos_of_S b hbS v₁ (ha_eq ▸ hneg).symm.adj).symm) (ha_eq ▸ hneg)
        · exact hnov a (fun haS ↦ (hb_eq ▸ hneg).symm.not_posAdj
            (hall_pos_of_S a haS v₁ (hb_eq ▸ hneg).adj).symm) (hb_eq ▸ hneg).symm
      obtain ⟨w, hwS, hv₁w⟩ := hv₁_nadj
      refine hGc_nosim v₁ w hv₁S hwS hv₁w.adj ⟨hv₁w.adj, fun a ha b hb ↦ ?_⟩
      refine (G.adj_iff_posAdj_or_negAdj.mp (hadj_of_adj hv₁w.adj ha.1 hb.1)).resolve_right
        fun hneg ↦ ?_
      rcases hneg_v₁ a b hneg with rfl | rfl
      exacts [ha.2 rfl, G.not_adj_self a (hadj_of_adj hv₁w.adj.symm hneg.adj.symm ha.1)]
  obtain ⟨s₀, hs₀S, t₀, ht₀S, hst₀⟩ := hex_cross
  rcases hXY.mem_of_adj hst₀.adj with ⟨hs₀X, _⟩ | ⟨hs₀Y, _⟩
  · exact s1_complete_of_left_neg hG hXY hcomp hS_bic hGc_nt hGc_nosim
      ⟨s₀, ⟨hs₀S, hs₀X⟩, t₀, ht₀S, hst₀⟩
  · exact s1_complete_of_left_neg hG hXY.symm hcomp.symm
      (fun a ha b hb ↦ (hS_bic hb ha).symm) hGc_nt hGc_nosim
      ⟨s₀, ⟨hs₀S, hs₀Y⟩, t₀, ht₀S, hst₀⟩

end CompleteCase

section Case3AndMain

/-- Case 3 of Lemma `s1` (`\label{s1}`, L1343–1625): given a negative edge `(x_a, y_b)` in
`N(x_k y_0)` with `y_0, x_a, y_b ∉ S`, `G` contains `W₁`, `W₂`, `W₃`, `W₄`, `W₅`, or `W₆` with
the prescribed `S`-intersections. -/
theorem s1_case3 {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y}
    (hG : G.IsChordalSignedBigraph) (hns : G.IsNonSeparableBigraph)
    (hXY_ord : G.toSimpleGraph.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ G.toSimpleGraph.IsIsolated v) (hβ : 0 < β)
    (hS_bic : G.IsPositiveBiclique X Y S)
    (hGc_nosim : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → ¬ G.IsSignedSimplicialAdj u v)
    (hy0S : (y ⟨0, hβ⟩).1 ∉ S)
    {a : Fin α} {b : Fin β} (haS : (x a).1 ∉ S) (hbS : (y b).1 ∉ S)
    (hb0 : b ≠ ⟨0, hβ⟩) (ha0 : G.Adj (x a).1 (y ⟨0, hβ⟩).1) (hab : G.NegAdj (x a).1 (y b).1) :
    ContainsTemplateAt G W1 S {1} ∨ ContainsTemplateAt G W2 S {2} ∨
      ContainsTemplateAt G W3 S {2} ∨ ContainsTemplateAt G W4 S {5} ∨
      ContainsTemplateAt G W5 S {2, 3} ∨ ContainsTemplateAt G W6 S {2, 3} := by
  classical
  have hfree := IsChordalSignedBigraph.isCalFFree hG
  have hbasic := basic_non_sep hns hXY_ord hiso (Fin.pos a) hβ
  have all_Y : ∀ {u}, G.Adj (x u).1 (y ⟨0, hβ⟩).1 → ∀ q : Fin β, G.Adj (x u).1 (y q).1 :=
    fun hu0 q ↦ (hbasic.2.1 _ hu0).symm.subset (y q).2
  have ng_0 : ∀ {g h}, ¬ G.Adj (x g).1 (y h).1 → ¬ G.Adj (x g).1 (y ⟨0, hβ⟩).1 :=
    fun hngh hg0 ↦ hngh (all_Y hg0 _)
  obtain ⟨c, d, hca, hd0, hc0, had, hcd⟩ :=
    exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord
      (hbasic.2.2.1.1 a ha0) (hGc_nosim _ _ haS hy0S ha0)
  by_cases hcS : (x c).1 ∈ S
  · have hdS := notMem_S_of_negAdj hXY_ord.1 hS_bic hcd hcS
    rcases s1_case1 hG hns hXY_ord hiso hβ hS_bic hGc_nosim hy0S haS hcS hdS hd0 ha0 hc0 had hcd
      with h | h | h | h
    exacts [.inl h, .inr (.inr (.inl h)),
      .inr (.inr (.inr (.inr (.inl h)))), .inr (.inr (.inr (.inr (.inr h))))]
  by_cases hdS : (y d).1 ∈ S
  · rcases s1_case2 hG hns hXY_ord hiso hβ hS_bic hGc_nosim hy0S hcS hdS hc0 hcd
      with h | h | h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)),
      .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr (.inl h))))]
  by_cases hsim_ad : G.toSimpleGraph.IsSimplicialAdj (x a).1 (y d).1
  · obtain ⟨e, f, hea, hfd, hed, _, hef⟩ :=
      exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_ad
        (hGc_nosim _ _ haS hdS had)
    have he0 : G.Adj (x e).1 (y ⟨0, hβ⟩).1 :=
      hsim_ad.2 ⟨hed.symm, coe_ne hea⟩ ⟨ha0, coe_ne hd0.symm⟩
    refine cases12_of_neg_in_N_zero hG hns hXY_ord hiso hβ hS_bic hGc_nosim
      hy0S haS haS hcS hdS hbS hca.symm hd0 hb0 ha0 he0 ha0 hc0 (all_Y ha0 f)
      hef hcd hab had (all_Y hc0 b) fun heS hfS ↦ ?_
    by_cases hbd : b = d
    · subst d
      by_cases hsim_eb : G.toSimpleGraph.IsSimplicialAdj (x e).1 (y b).1
      · obtain ⟨g, h, hge, hhb, hgb, _, hgh⟩ :=
          exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_eb
            (hGc_nosim _ _ heS hbS hed)
        have hg0 : G.Adj (x g).1 (y ⟨0, hβ⟩).1 :=
          hsim_eb.2 ⟨hgb.symm, coe_ne hge⟩ ⟨he0, coe_ne hb0.symm⟩
        exact False.elim (false_of_two_left_one_right_neg hfree hXY_ord.1
          (x a).2 (x c).2 (x e).2 (x g).2 (y b).2 (y f).2 (y h).2
          (coe_ne hca.symm) (coe_ne hea.symm) (coe_ne hfd.symm) (coe_ne hhb) (coe_ne hge)
          hab hcd hef hgh (all_Y ha0 f) (all_Y hc0 f) hed (all_Y hg0 b) (all_Y hg0 f)
          (all_Y ha0 h) (all_Y hc0 h) (all_Y he0 h))
      · obtain ⟨g, h, _, _, hgb, _, hngh⟩ :=
          exists_witness_of_not_all (R := G.Adj) hXY_ord fun h ↦ hsim_eb ⟨hed, h⟩
        exact .inr (.inl (w2_of_nadj_in_biclique hG hns hXY_ord hiso hβ hS_bic hGc_nosim
          hb0.symm hca.symm hy0S hbS haS hcS ha0 hc0 hab hcd ha0 hc0 hgb (ng_0 hngh)))
    · by_cases hec : e = c
      · subst e
        by_cases hsim_eb : G.toSimpleGraph.IsSimplicialAdj (x c).1 (y b).1
        · obtain ⟨g, h, hgc, hhb, hgb, _, hgh⟩ :=
            exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_eb
              (hGc_nosim _ _ heS hbS (all_Y hc0 b))
          have hg0 : G.Adj (x g).1 (y ⟨0, hβ⟩).1 :=
            hsim_eb.2 ⟨hgb.symm, coe_ne hgc⟩ ⟨he0, coe_ne hb0.symm⟩
          exact False.elim (false_of_two_left_one_right_neg hfree hXY_ord.1.symm
            (y d).2 (y f).2 (y b).2 (y h).2 (x c).2 (x a).2 (x g).2
            (coe_ne hfd.symm) (coe_ne (Ne.symm hbd)) (coe_ne hea) (coe_ne hgc) (coe_ne hhb)
            hcd.symm hef.symm hab.symm hgh.symm
            (all_Y ha0 d).symm (all_Y ha0 f).symm (all_Y he0 b).symm
            (all_Y he0 h).symm (all_Y ha0 h).symm
            (all_Y hg0 d).symm (all_Y hg0 f).symm hgb.symm)
        · obtain ⟨g, h, _, _, hgb, _, hngh⟩ :=
            exists_witness_of_not_all (R := G.Adj) hXY_ord fun h ↦ hsim_eb ⟨all_Y hc0 b, h⟩
          have hga : g ≠ a := fun eq ↦ hngh (eq ▸ all_Y ha0 h)
          have hge : g ≠ c := fun eq ↦ hngh (eq ▸ all_Y he0 h)
          have hngd : ¬ G.Adj (x g).1 (y d).1 := fun hgd ↦
            false_of_F5 hfree hXY_ord.1 (x g).2 (x a).2 (x c).2 (y b).2 (y d).2 (y h).2
              (coe_ne hga) (coe_ne hge) (coe_ne hca.symm) (coe_ne hbd)
              (coe_ne fun eq ↦ hngh (eq ▸ hgb)) (coe_ne fun eq ↦ hngh (eq ▸ hgd))
              hngh hab hcd hgb hgd (all_Y ha0 d) (all_Y ha0 h) (all_Y he0 b) (all_Y he0 h)
          by_cases hfb : f = b
          · subst f; exact .inr (.inl (w2_of_nadj_in_biclique hG hns hXY_ord hiso hβ hS_bic
              hGc_nosim (Ne.symm hbd) hca.symm hdS hbS haS heS ha0 he0 hab hef
              (all_Y ha0 d) (all_Y he0 d) hgb hngd))
          · have hngf : ¬ G.Adj (x g).1 (y f).1 := fun hgf ↦
              false_of_F5 hfree hXY_ord.1 (x g).2 (x a).2 (x c).2 (y b).2 (y f).2 (y h).2
                (coe_ne hga) (coe_ne hge) (coe_ne hca.symm) (coe_ne (Ne.symm hfb))
                (coe_ne fun eq ↦ hngh (eq ▸ hgb)) (coe_ne fun eq ↦ hngh (eq ▸ hgf))
                hngh hab hef hgb hgf (all_Y ha0 f) (all_Y ha0 h) (all_Y he0 b) (all_Y he0 h)
            exact .inr (.inr (.inr (.inl (w4_of_nadj_pair hG hns hXY_ord hiso hβ hS_bic
              hGc_nosim hfd hfb (Ne.symm hbd) hca hfS hdS hbS hcS haS hc0 ha0
              hef hcd hab (all_Y he0 b) (all_Y ha0 f) (all_Y ha0 d) hgb hngf hngd))))
      · have hfb : f = b := by
          by_contra hfb; exact false_of_F4 hfree hXY_ord.1
            (x a).2 (x c).2 (x e).2 (y b).2 (y d).2 (y f).2
            (coe_ne hca.symm) (coe_ne hea.symm) (coe_ne (Ne.symm hec))
            (coe_ne hbd) (coe_ne (Ne.symm hfb)) (coe_ne (Ne.symm hfd))
            hab hcd hef (all_Y ha0 d) (all_Y ha0 f) (all_Y hc0 b) (all_Y hc0 f)
            (all_Y he0 b) hed
        subst f
        by_cases hsim_cb : G.toSimpleGraph.IsSimplicialAdj (x c).1 (y b).1
        · obtain ⟨g, h, hgc, hhb, hgb, _, hgh⟩ :=
            exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_cb
              (hGc_nosim _ _ hcS hbS (all_Y hc0 b))
          have hg0 : G.Adj (x g).1 (y ⟨0, hβ⟩).1 :=
            hsim_cb.2 ⟨hgb.symm, coe_ne hgc⟩ ⟨hc0, coe_ne hb0.symm⟩
          exact False.elim (false_of_two_left_one_right_neg hfree hXY_ord.1
            (x a).2 (x e).2 (x c).2 (x g).2 (y b).2 (y d).2 (y h).2
            (coe_ne hea.symm) (coe_ne hca.symm) (coe_ne hbd) (coe_ne hhb) (coe_ne hgc)
            hab hef hcd hgh (all_Y ha0 d) (all_Y he0 d) (all_Y hc0 b) hgb (all_Y hg0 d)
            (all_Y ha0 h) (all_Y he0 h) (all_Y hc0 h))
        · obtain ⟨g, h, _, _, hgb, _, hngh⟩ :=
            exists_witness_of_not_all (R := G.Adj) hXY_ord fun h ↦ hsim_cb ⟨all_Y hc0 b, h⟩
          exact .inr (.inl (w2_of_nadj_in_biclique hG hns hXY_ord hiso hβ hS_bic hGc_nosim
            hb0.symm hea.symm hy0S hbS haS heS ha0 he0 hab hef ha0 he0 hgb (ng_0 hngh)))
  · obtain ⟨e, f, _, _, hed, haf, hnef⟩ :=
      exists_witness_of_not_all (R := G.Adj) hXY_ord fun h ↦ hsim_ad ⟨had, h⟩
    have hne0 := ng_0 hnef
    have hea : e ≠ a := fun eq ↦ hnef (eq ▸ haf)
    have hec : e ≠ c := fun eq ↦ hnef (eq ▸ all_Y hc0 f)
    by_cases hbd : b = d
    · subst d; exact .inr (.inl (w2_of_nadj_in_biclique hG hns hXY_ord hiso hβ hS_bic
        hGc_nosim hb0.symm hca.symm hy0S hbS haS hcS ha0 hc0 hab hcd ha0 hc0 hed hne0))
    · have hneb : ¬ G.Adj (x e).1 (y b).1 := fun heb ↦
        false_of_F5 hfree hXY_ord.1 (x e).2 (x a).2 (x c).2 (y b).2 (y d).2 (y f).2
          (coe_ne hea) (coe_ne hec) (coe_ne hca.symm)
          (coe_ne hbd) (coe_ne fun eq ↦ hnef (eq ▸ heb)) (coe_ne fun eq ↦ hnef (eq ▸ hed))
          hnef hab hcd heb hed (all_Y ha0 d) haf (all_Y hc0 b) (all_Y hc0 f)
      by_cases hsim_cb : G.toSimpleGraph.IsSimplicialAdj (x c).1 (y b).1
      · obtain ⟨g, h, hgc, hhb, hgb, _, hgh⟩ :=
          exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_cb
            (hGc_nosim _ _ hcS hbS (all_Y hc0 b))
        have hg0 : G.Adj (x g).1 (y ⟨0, hβ⟩).1 :=
          hsim_cb.2 ⟨hgb.symm, coe_ne hgc⟩ ⟨hc0, coe_ne hb0.symm⟩
        refine cases12_of_neg_in_N_zero hG hns hXY_ord hiso hβ hS_bic hGc_nosim
          hy0S hcS haS hcS hdS hbS hca.symm hd0 hb0 hc0 hg0 ha0 hc0 (all_Y hc0 h) hgh
          hcd hab (all_Y ha0 d) (all_Y hc0 b) fun hgS hhS ↦ ?_
        by_cases hhd : h = d
        · subst h; exact .inr (.inl (w2_of_nadj_in_biclique hG hns hXY_ord hiso hβ hS_bic
            hGc_nosim hd0.symm hgc.symm hy0S hdS hcS hgS hc0 hg0 hcd hgh hc0 hg0 hed hne0))
        · have hneh : ¬ G.Adj (x e).1 (y h).1 := fun heh ↦
            false_of_F5 hfree hXY_ord.1 (x e).2 (x c).2 (x g).2 (y d).2 (y h).2 (y b).2
              (coe_ne hec) (coe_ne fun eq ↦ (eq ▸ hneb) hgb) (coe_ne hgc.symm)
              (coe_ne (Ne.symm hhd)) (coe_ne (Ne.symm hbd)) (coe_ne hhb)
              hneb hcd hgh hed heh (all_Y hc0 h) (all_Y hc0 b) (all_Y hg0 d) (all_Y hg0 b)
          by_cases hga : g = a
          · subst g; exact .inr (.inr (.inr (.inl (w4_of_nadj_pair hG hns hXY_ord hiso hβ
              hS_bic hGc_nosim (Ne.symm hhb) hbd hhd hca.symm hbS hhS hdS haS hcS ha0 hc0
              hab hgh hcd (all_Y ha0 d) (all_Y hc0 b) (all_Y hc0 h) hed hneb hneh))))
          · exact False.elim (false_of_F4 hfree hXY_ord.1
              (x a).2 (x c).2 (x g).2 (y b).2 (y d).2 (y h).2
              (coe_ne hca.symm) (coe_ne (Ne.symm hga)) (coe_ne hgc.symm)
              (coe_ne hbd) (coe_ne (Ne.symm hhb)) (coe_ne (Ne.symm hhd))
              hab hcd hgh (all_Y ha0 d) (all_Y ha0 h) (all_Y hc0 b) (all_Y hc0 h)
              (all_Y hg0 b) (all_Y hg0 d))
      · obtain ⟨g, h, _, _, hgb, _, hngh⟩ :=
          exists_witness_of_not_all (R := G.Adj) hXY_ord fun h ↦ hsim_cb ⟨all_Y hc0 b, h⟩
        have hgd : G.Adj (x g).1 (y d).1 :=
          hXY_ord.2.2.1 (lt_left_of_adj_not_adj hXY_ord hgb hneb).le hed
        exact False.elim (false_of_F5 hfree hXY_ord.1
          (x g).2 (x a).2 (x c).2 (y b).2 (y d).2 (y h).2
          (coe_ne fun eq ↦ hngh (eq ▸ all_Y ha0 h)) (coe_ne fun eq ↦ hngh (eq ▸ all_Y hc0 h))
          (coe_ne hca.symm) (coe_ne hbd) (coe_ne fun eq ↦ hngh (eq ▸ hgb))
          (coe_ne fun eq ↦ hngh (eq ▸ hgd))
          hngh hab hcd hgb hgd (all_Y ha0 d) (all_Y ha0 h) (all_Y hc0 b) (all_Y hc0 h))

/-- **Lemma `s1`** (`\label{s1}`, L1066–1625): if `G` is a finite chordal non-separable signed
bigraph with bipartition `(X, Y)` and `S` induces a positive biclique such that every vertex of
`S` has a neighbor outside `S` and `G - S` is connected, nontrivial, and contains no signed
simplicial edge of `G`, then `G` contains an induced subgraph in `W₁ ∪ W₂ ∪ W₃ ∪ W₄ ∪ W₅ ∪ W₆`
with the prescribed `S`-intersections. -/
theorem exists_W_of_nonSeparable_chordal {V : Type*} [Finite V]
    {G : SignedSimpleGraph V} {X Y S : Set V}
    (hG : G.IsChordalSignedBigraph) (hns : G.IsNonSeparableBigraph)
    (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    (hS_bic : G.IsPositiveBiclique X Y S)
    (hS_nb : ∀ s ∈ S, ∃ w ∉ S, G.Adj s w)
    (hGc_conn : (G.toSimpleGraph.induce Sᶜ).Connected)
    (hGc_nt : (G.induce Sᶜ).IsNontrivial)
    (hGc_nosim : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → ¬ G.IsSignedSimplicialAdj u v) :
    ContainsTemplateAt G W1 S {1} ∨ ContainsTemplateAt G W2 S {2} ∨
      ContainsTemplateAt G W3 S {2} ∨ ContainsTemplateAt G W4 S {5} ∨
      ContainsTemplateAt G W5 S {2, 3} ∨ ContainsTemplateAt G W6 S {2, 3} := by
  classical
  by_cases hcomp : G.toSimpleGraph.IsCompleteBetween X Y
  · rcases exists_W_complete_of_nonSeparable_chordal hG hXY hcomp hS_bic hGc_nt hGc_nosim
      with h | h | h
    exacts [.inl h, .inr (.inr (.inl h)), .inr (.inr (.inr (.inr (.inl h))))]
  · obtain ⟨u₀, v₀, hadj₀⟩ := SignedSimpleGraph.isNontrivial_iff.mp hGc_nt
    have hne_uv : u₀ ≠ v₀ := (G.induce Sᶜ).toSimpleGraph.ne_of_adj hadj₀
    have hiso : ∀ v : V, ¬ G.toSimpleGraph.IsIsolated v := by
      intro v hv
      by_cases hvS : v ∈ S
      · obtain ⟨w, _, hvw⟩ := hS_nb v hvS; exact hv w hvw
      · obtain ⟨z, hz⟩ : ∃ z : (Sᶜ : Set V), z ≠ ⟨v, hvS⟩ :=
          if h : (⟨v, hvS⟩ : (Sᶜ : Set V)) = u₀ then ⟨v₀, fun eq ↦ hne_uv (h.symm.trans eq.symm)⟩
          else ⟨u₀, Ne.symm h⟩
        obtain ⟨p⟩ := hGc_conn ⟨v, hvS⟩ z
        rcases p with _ | @⟨_, w, _, hvw, _⟩
        exacts [hz rfl, hv w.1 hvw]
    obtain ⟨α, β, x, y, hord⟩ :=
      ((tfae_isNonSeparableBigraph_of_bipartiteWith hXY huniv).out 1 3).mp hns
    have hα : 0 < α := by
      rcases hXY.mem_of_adj hadj₀ with ⟨huX, _⟩ | ⟨_, hvX⟩
      exacts [Fin.pos (x.symm ⟨u₀.1, huX⟩), Fin.pos (x.symm ⟨v₀.1, hvX⟩)]
    have hβ : 0 < β := by
      rcases hXY.mem_of_adj hadj₀ with ⟨_, hvY⟩ | ⟨huY, _⟩
      exacts [Fin.pos (y.symm ⟨v₀.1, hvY⟩), Fin.pos (y.symm ⟨u₀.1, huY⟩)]
    have hlast_nadj : ¬ G.Adj (x ⟨α - 1, Nat.sub_lt hα zero_lt_one⟩).1 (y ⟨0, hβ⟩).1 := by
      intro hadj; apply hcomp; intro u hu w hw
      have hi : x.symm ⟨u, hu⟩ ≤ ⟨α - 1, Nat.sub_lt hα zero_lt_one⟩ :=
        Fin.le_def.mpr (Nat.le_sub_one_of_lt (x.symm ⟨u, hu⟩).isLt)
      have hj : (⟨0, hβ⟩ : Fin β) ≤ y.symm ⟨w, hw⟩ := Fin.le_def.mpr (Nat.zero_le _)
      have h1 : G.toSimpleGraph.Adj u (y ⟨0, hβ⟩).1 := by simpa using hord.2.2.1 hi hadj
      simpa using (hord.2.2.2 hj h1.symm).symm
    have hor_notS : (x ⟨α - 1, Nat.sub_lt hα zero_lt_one⟩).1 ∉ S ∨ (y ⟨0, hβ⟩).1 ∉ S := by
      by_contra hboth; push Not at hboth
      exact hlast_nadj (hS_bic ⟨hboth.1, (x _).2⟩ ⟨hboth.2, (y _).2⟩).adj
    wlog hy0S : (y ⟨0, hβ⟩).1 ∉ S generalizing X Y α β x y
    · push Not at hy0S
      have hxlastS := hor_notS.resolve_right (not_not.mpr hy0S)
      let x' : Fin β ≃ Y := Fin.revPerm.trans y
      let y' : Fin α ≃ X := Fin.revPerm.trans x
      have hord' : G.toSimpleGraph.IsCanonicalOrdering x' y' :=
        ⟨hXY.symm, Set.union_comm X Y ▸ huniv,
          fun _ _ hle ↦ hord.2.2.2 (Fin.rev_le_rev.mpr hle),
          fun _ _ hle ↦ hord.2.2.1 (Fin.rev_le_rev.mpr hle)⟩
      have hy0' : (y' ⟨0, hα⟩).1 = (x ⟨α - 1, Nat.sub_lt hα zero_lt_one⟩).1 := by
        simp [y', Fin.rev]
      exact this (X := Y) (Y := X) (α := β) (β := α) (x := x') (y := y')
        hXY.symm (Set.union_comm X Y ▸ huniv) (fun a ha b hb ↦ (hS_bic hb ha).symm)
        (fun h ↦ hcomp h.symm) hord' hβ hα
        (fun h ↦ by
          have hx'last : (x' ⟨β - 1, Nat.sub_lt hβ zero_lt_one⟩).1 = (y ⟨0, hβ⟩).1 := by
            congr 1; exact congrArg y (Fin.ext (by simp [Fin.rev]; omega))
          exact hlast_nadj (hy0' ▸ hx'last ▸ h.symm))
        (.inr (hy0' ▸ hxlastS)) (hy0' ▸ hxlastS)
    have hex_k : ∃ i : Fin α, (x i).1 ∉ S ∧ G.Adj (x i).1 (y ⟨0, hβ⟩).1 := by
      obtain ⟨z, hz⟩ : ∃ z : (Sᶜ : Set V), z ≠ ⟨(y ⟨0, hβ⟩).1, hy0S⟩ :=
        if h : (⟨(y ⟨0, hβ⟩).1, hy0S⟩ : (Sᶜ : Set V)) = u₀ then
          ⟨v₀, fun eq ↦ hne_uv (h.symm.trans eq.symm)⟩
        else ⟨u₀, Ne.symm h⟩
      obtain ⟨p⟩ := hGc_conn ⟨(y ⟨0, hβ⟩).1, hy0S⟩ z
      rcases p with _ | @⟨_, w, _, hyw, _⟩
      · exact False.elim (hz rfl)
      · have hwX : w.1 ∈ X := hXY.mem_of_mem_adj' (y ⟨0, hβ⟩).2 (show G.Adj w.1 _ from hyw.symm)
        have hxw : (x (x.symm ⟨w.1, hwX⟩)).1 = w.1 :=
          congrArg Subtype.val (x.apply_symm_apply ⟨w.1, hwX⟩)
        exact ⟨x.symm ⟨w.1, hwX⟩, hxw.symm ▸ w.2, hxw.symm ▸ (show G.Adj w.1 _ from hyw.symm)⟩
    obtain ⟨k, ⟨hkS, hk0⟩, _⟩ := exists_min_fin
      (fun i : Fin α ↦ (x i).1 ∉ S ∧ G.Adj (x i).1 (y ⟨0, hβ⟩).1) hex_k
    have hbasic := basic_non_sep hns hord hiso (Fin.pos k) hβ
    obtain ⟨a, b, _, hb0, ha0, hkb, hab⟩ :=
      exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hord
        (hbasic.2.2.1.1 k hk0) (hGc_nosim _ _ hkS hy0S hk0)
    by_cases haS : (x a).1 ∈ S
    · have hbS := notMem_S_of_negAdj hXY hS_bic hab haS
      rcases s1_case1 hG hns hord hiso hβ hS_bic hGc_nosim hy0S hkS haS hbS hb0 hk0 ha0 hkb hab
        with h | h | h | h
      exacts [.inl h, .inr (.inr (.inl h)),
        .inr (.inr (.inr (.inr (.inl h)))), .inr (.inr (.inr (.inr (.inr h))))]
    · by_cases hbS : (y b).1 ∈ S
      · rcases s1_case2 hG hns hord hiso hβ hS_bic hGc_nosim hy0S haS hbS ha0 hab
          with h | h | h | h | h
        exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)),
          .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr (.inl h))))]
      · exact s1_case3 hG hns hord hiso hβ hS_bic hGc_nosim hy0S haS hbS hb0 ha0 hab

end Case3AndMain

end Papers.arxiv_2512_14886
