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

import Mathlib.Tactic.FinCases

/-!
# Bipartite Template-Matching Constructors

Provides convenient constructors `containsTemplate_*_of` and `containsTemplateAt_*_of` for
embedding the finite templates `F1..F6`, `D`, `Z1`, `Z2`, and `W1..W6` into any signed bigraph
equipped with an explicit bipartition `G.IsSignedBigraphWith X Y`.
-/

public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

private def templateBipBool {n : ℕ} (edges nonEdges : List (Fin n × Fin n))
    (part : Fin n → Fin 2) : Bool :=
  (List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
    (!(pairSym edges u v) || (part u != part v)) &&
    (!((u < v) && (part u != part v) && !(pairSym edges u v)) || pairSym nonEdges u v)

private lemma forall_pairSym_of_forall_mem {n : ℕ} {P : Fin n → Fin n → Prop}
    (hsym : ∀ u v, P u v → P v u) (L : List (Fin n × Fin n))
    (hL : ∀ p ∈ L, P p.1 p.2) : ∀ u v, pairSym L u v = true → P u v := by
  intro u v huv
  rw [pairSym_def] at huv
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at huv
  rcases huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hL p hp
  · exact hsym _ _ (hL p hp)

private lemma matchesTemplate_of_bip {V : Type*} {n : ℕ} {G : SignedSimpleGraph V}
    {T : Template (Fin n)} {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y)
    (edges negEdges nonEdges : List (Fin n × Fin n))
    (hadjT : ∀ u v, T.toSimpleGraph.Adj u v ↔ pairSym edges u v = true)
    (hposT : ∀ u v, ¬ T.reqPos.Adj u v)
    (hnegT : ∀ u v, T.reqNeg.Adj u v ↔ pairSym negEdges u v = true)
    (part : Fin n → Fin 2)
    (hchk : templateBipBool edges nonEdges part = true)
    (φ : Fin n → V)
    (hmem : ∀ u : Fin n, if part u = 0 then φ u ∈ X else φ u ∈ Y)
    (hinj : ∀ u v : Fin n, u < v → part u = part v → φ u ≠ φ v)
    (hadj : ∀ p ∈ edges, G.Adj (φ p.1) (φ p.2))
    (hnadj : ∀ p ∈ nonEdges, ¬ G.Adj (φ p.1) (φ p.2))
    (hneg : ∀ p ∈ negEdges, G.NegAdj (φ p.1) (φ p.2)) :
    G.MatchesTemplate T φ := by
  have hmemX : ∀ u, part u = 0 → φ u ∈ X := fun u hu ↦ by simpa [hu] using hmem u
  have hmemY : ∀ u, part u = 1 → φ u ∈ Y := fun u hu ↦ by simpa [hu] using hmem u
  have fin2_cases : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c ↦ by fin_cases c <;> simp
  have hpart_edges : ∀ u v : Fin n, pairSym edges u v = true → part u ≠ part v := by
    intro u v huv heq
    have h1 := List.all_eq_true.mp hchk u (List.mem_finRange u)
    have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h2
    rcases h2.1 with hnot | hne
    · exact Bool.false_ne_true (hnot.symm.trans huv)
    · exact hne heq
  have hadj_sym : ∀ u v : Fin n, pairSym edges u v = true → G.Adj (φ u) (φ v) :=
    forall_pairSym_of_forall_mem (fun _ _ h ↦ h.symm) edges hadj
  have hnadj_sym : ∀ u v : Fin n, pairSym nonEdges u v = true → ¬ G.Adj (φ u) (φ v) :=
    forall_pairSym_of_forall_mem (fun _ _ h ha ↦ h ha.symm) nonEdges hnadj
  have hnadj_lt : ∀ u v : Fin n, u < v → part u ≠ part v → pairSym edges u v = false →
      ¬ G.Adj (φ u) (φ v) := by
    intro u v huv hne hfalse
    have h1 := List.all_eq_true.mp hchk u (List.mem_finRange u)
    have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
    have htrue : (decide (u < v) && part u != part v && !pairSym edges u v) = true := by
      simp [huv, hne, hfalse]
    simp only [Bool.and_eq_true, htrue, Bool.not_true, Bool.false_or] at h2
    exact hnadj_sym u v h2.2
  have hdisj : ∀ u v : Fin n, part u ≠ part v → φ u ≠ φ v := fun u v hne heq ↦ by
    rcases fin2_cases (part u) with hu | hu <;> rcases fin2_cases (part v) with hv | hv
    · exact hne (hu.trans hv.symm)
    · exact Set.disjoint_left.mp hXY.disjoint (hmemX u hu) (heq ▸ hmemY v hv)
    · exact Set.disjoint_left.mp hXY.disjoint (heq ▸ hmemX v hv) (hmemY u hu)
    · exact hne (hu.trans hv.symm)
  have hsame : ∀ u v : Fin n, part u = part v → ¬ G.Adj (φ u) (φ v) := fun u v heq had ↦ by
    rcases fin2_cases (part u) with hu | hu
    · exact Set.disjoint_left.mp hXY.disjoint (hmemX v (heq.symm.trans hu))
        (hXY.mem_of_mem_adj (hmemX u hu) had)
    · exact Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj' (hmemY u hu) had.symm)
        (hmemY v (heq.symm.trans hu))
  refine ⟨fun u v heq ↦ ?_, fun u v ↦ ?_, fun u v h ↦ False.elim (hposT u v h), fun u v hn ↦ ?_⟩
  · rcases lt_trichotomy u v with huv | rfl | hvu
    · by_cases hp : part u = part v
      exacts [absurd heq (hinj u v huv hp), absurd heq (hdisj u v hp)]
    · rfl
    · by_cases hp : part v = part u
      exacts [absurd heq.symm (hinj v u hvu hp), absurd heq.symm (hdisj v u hp)]
  · rw [hadjT u v]
    rcases lt_trichotomy u v with huv | rfl | hvu
    · by_cases hp : part u = part v
      · exact ⟨fun h ↦ absurd hp (hpart_edges u v h), fun h ↦ absurd h (hsame u v hp)⟩
      · cases hpair : pairSym edges u v
        · exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h (hnadj_lt u v huv hp hpair)⟩
        · exact ⟨fun _ ↦ hadj_sym u v hpair, fun _ ↦ rfl⟩
    · refine ⟨fun h ↦ absurd (T.toSimpleGraph.loopless.irrefl u ((hadjT u u).mpr h)) id,
        fun h ↦ absurd h (G.not_adj_self (φ u))⟩
    · rw [pairSym_comm, G.adj_comm]
      by_cases hp : part v = part u
      · exact ⟨fun h ↦ absurd hp (hpart_edges v u h), fun h ↦ absurd h (hsame v u hp)⟩
      · cases hpair : pairSym edges v u
        · exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h (hnadj_lt v u hvu hp hpair)⟩
        · exact ⟨fun _ ↦ hadj_sym v u hpair, fun _ ↦ rfl⟩
  · exact forall_pairSym_of_forall_mem (P := fun u v ↦ G.NegAdj (φ u) (φ v))
      (fun _ _ h ↦ h.symm) negEdges hneg u v ((hnegT u v).mp hn)

private lemma containsTemplate_of_bip {V : Type*} {n : ℕ} {G : SignedSimpleGraph V}
    {T : Template (Fin n)} {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y)
    (edges negEdges nonEdges : List (Fin n × Fin n))
    (hadjT : ∀ u v, T.toSimpleGraph.Adj u v ↔ pairSym edges u v = true)
    (hposT : ∀ u v, ¬ T.reqPos.Adj u v)
    (hnegT : ∀ u v, T.reqNeg.Adj u v ↔ pairSym negEdges u v = true)
    (part : Fin n → Fin 2)
    (hchk : templateBipBool edges nonEdges part = true)
    (φ : Fin n → V)
    (hmem : ∀ u : Fin n, if part u = 0 then φ u ∈ X else φ u ∈ Y)
    (hinj : ∀ u v : Fin n, u < v → part u = part v → φ u ≠ φ v)
    (hadj : ∀ p ∈ edges, G.Adj (φ p.1) (φ p.2))
    (hnadj : ∀ p ∈ nonEdges, ¬ G.Adj (φ p.1) (φ p.2))
    (hneg : ∀ p ∈ negEdges, G.NegAdj (φ p.1) (φ p.2)) :
    G.ContainsTemplate T :=
  let hm := matchesTemplate_of_bip hXY edges negEdges nonEdges hadjT hposT hnegT part hchk φ hmem
    hinj hadj hnadj hneg
  ⟨hm.pullback, hm.pullback_realizes, ⟨hm.pullbackEmbedding⟩⟩

private def part22 : Fin 4 → Fin 2 | 0 | 1 => 0 | 2 | 3 => 1
private def part23 : Fin 5 → Fin 2 | 0 | 1 => 0 | 2 | 3 | 4 => 1
private def part24 : Fin 6 → Fin 2 | 0 | 1 => 0 | 2 | 3 | 4 | 5 => 1
private def part33 : Fin 6 → Fin 2 | 0 | 1 | 2 => 0 | 3 | 4 | 5 => 1
private def part44 : Fin 8 → Fin 2 | 0 | 1 | 2 | 3 => 0 | 4 | 5 | 6 | 7 => 1

private lemma bip_2_2 {V : Type*} {G : SignedSimpleGraph V} {T : Template (Fin 4)} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {x0 x1 y0 y1 : V}
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y)
    (hx : x0 ≠ x1) (hy : y0 ≠ y1)
    (edges negEdges nonEdges : List (Fin 4 × Fin 4))
    (hadjT : ∀ u v, T.toSimpleGraph.Adj u v ↔ pairSym edges u v = true)
    (hposT : ∀ u v, ¬ T.reqPos.Adj u v)
    (hnegT : ∀ u v, T.reqNeg.Adj u v ↔ pairSym negEdges u v = true)
    (hchk : templateBipBool edges nonEdges part22 = true)
    (letφ : (φ : Fin 4 → V) → φ = (![x0, x1, y0, y1] : Fin 4 → V) →
      (∀ p ∈ edges, G.Adj (φ p.1) (φ p.2)) ∧
      (∀ p ∈ nonEdges, ¬ G.Adj (φ p.1) (φ p.2)) ∧
      (∀ p ∈ negEdges, G.NegAdj (φ p.1) (φ p.2))) :
    G.MatchesTemplate T ![x0, x1, y0, y1] :=
  have ⟨hadj, hnadj, hneg⟩ := letφ ![x0, x1, y0, y1] rfl
  matchesTemplate_of_bip hXY edges negEdges nonEdges hadjT hposT hnegT part22 hchk ![x0, x1, y0, y1]
    (fun u ↦ by fin_cases u <;> assumption)
    (fun u v huv heq ↦ by fin_cases u <;> fin_cases v <;> simp_all [part22])
    hadj hnadj hneg

private lemma bip_2_3 {V : Type*} {G : SignedSimpleGraph V} {T : Template (Fin 5)} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {x0 x1 y0 y1 y2 : V}
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y)
    (hx : x0 ≠ x1) (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy12 : y1 ≠ y2)
    (edges negEdges nonEdges : List (Fin 5 × Fin 5))
    (hadjT : ∀ u v, T.toSimpleGraph.Adj u v ↔ pairSym edges u v = true)
    (hposT : ∀ u v, ¬ T.reqPos.Adj u v)
    (hnegT : ∀ u v, T.reqNeg.Adj u v ↔ pairSym negEdges u v = true)
    (hchk : templateBipBool edges nonEdges part23 = true)
    (letφ : (φ : Fin 5 → V) → φ = (![x0, x1, y0, y1, y2] : Fin 5 → V) →
      (∀ p ∈ edges, G.Adj (φ p.1) (φ p.2)) ∧
      (∀ p ∈ nonEdges, ¬ G.Adj (φ p.1) (φ p.2)) ∧
      (∀ p ∈ negEdges, G.NegAdj (φ p.1) (φ p.2))) :
    G.MatchesTemplate T ![x0, x1, y0, y1, y2] :=
  have ⟨hadj, hnadj, hneg⟩ := letφ ![x0, x1, y0, y1, y2] rfl
  matchesTemplate_of_bip hXY edges negEdges nonEdges hadjT hposT hnegT part23 hchk
    ![x0, x1, y0, y1, y2]
    (fun u ↦ by fin_cases u <;> assumption)
    (fun u v huv heq ↦ by fin_cases u <;> fin_cases v <;> simp_all [part23])
    hadj hnadj hneg

private lemma bip_3_3 {V : Type*} {G : SignedSimpleGraph V} {T : Template (Fin 6)} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {x0 x1 x2 y0 y1 y2 : V}
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y)
    (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx12 : x1 ≠ x2)
    (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy12 : y1 ≠ y2)
    (edges negEdges nonEdges : List (Fin 6 × Fin 6))
    (hadjT : ∀ u v, T.toSimpleGraph.Adj u v ↔ pairSym edges u v = true)
    (hposT : ∀ u v, ¬ T.reqPos.Adj u v)
    (hnegT : ∀ u v, T.reqNeg.Adj u v ↔ pairSym negEdges u v = true)
    (hchk : templateBipBool edges nonEdges part33 = true)
    (letφ : (φ : Fin 6 → V) → φ = (![x0, x1, x2, y0, y1, y2] : Fin 6 → V) →
      (∀ p ∈ edges, G.Adj (φ p.1) (φ p.2)) ∧
      (∀ p ∈ nonEdges, ¬ G.Adj (φ p.1) (φ p.2)) ∧
      (∀ p ∈ negEdges, G.NegAdj (φ p.1) (φ p.2))) :
    G.MatchesTemplate T ![x0, x1, x2, y0, y1, y2] :=
  have ⟨hadj, hnadj, hneg⟩ := letφ ![x0, x1, x2, y0, y1, y2] rfl
  matchesTemplate_of_bip hXY edges negEdges nonEdges hadjT hposT hnegT part33 hchk
    ![x0, x1, x2, y0, y1, y2]
    (fun u ↦ by fin_cases u <;> assumption)
    (fun u v huv heq ↦ by fin_cases u <;> fin_cases v <;> simp_all [part33])
    hadj hnadj hneg

theorem containsTemplate_F1_of {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {x0 x1 y0 y1 : V}
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y)
    (hx : x0 ≠ x1) (hy : y0 ≠ y1)
    (h00 : G.NegAdj x0 y0) (h01 : G.NegAdj x0 y1) (h10 : G.NegAdj x1 y0) (h11 : G.NegAdj x1 y1) :
    G.ContainsTemplate F1 := by
  have hm := bip_2_2 hXY hx0 hx1 hy0 hy1 hx hy edgesF1 edgesF1 []
    F1_adj_iff F1_reqPos_adj F1_reqNeg_adj (by rw [edgesF1_def]; decide)
    fun φ hφ ↦ by
      subst hφ; rw [edgesF1_def]
      simp [h00, h01, h10, h11, h00.adj, h01.adj, h10.adj, h11.adj]
  exact ⟨hm.pullback, hm.pullback_realizes, ⟨hm.pullbackEmbedding⟩⟩

theorem containsTemplate_F2_of {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {x0 x1 y0 y1 y2 : V}
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y)
    (hx : x0 ≠ x1) (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy12 : y1 ≠ y2)
    (h00 : G.NegAdj x0 y0) (h01 : G.NegAdj x0 y1) (h11 : G.NegAdj x1 y1) (h12 : G.NegAdj x1 y2)
    (h02 : G.Adj x0 y2) (h10 : G.Adj x1 y0) : G.ContainsTemplate F2 := by
  have hm := bip_2_3 hXY hx0 hx1 hy0 hy1 hy2 hx hy01 hy02 hy12 edgesF2 negF2 []
    F2_adj_iff F2_reqPos_adj F2_reqNeg_adj (by rw [edgesF2_def]; decide)
    fun φ hφ ↦ by
      subst hφ; rw [edgesF2_def, negF2_def]
      simp [h00, h01, h11, h12, h00.adj, h01.adj, h02, h10, h11.adj, h12.adj]
  exact ⟨hm.pullback, hm.pullback_realizes, ⟨hm.pullbackEmbedding⟩⟩

theorem containsTemplate_F3_of {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {x0 x1 y0 y1 y2 y3 : V}
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y) (hy3 : y3 ∈ Y)
    (hx : x0 ≠ x1) (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy03 : y0 ≠ y3)
    (hy12 : y1 ≠ y2) (hy13 : y1 ≠ y3) (hy23 : y2 ≠ y3)
    (h00 : G.NegAdj x0 y0) (h01 : G.NegAdj x0 y1) (h12 : G.NegAdj x1 y2) (h13 : G.NegAdj x1 y3)
    (h02 : G.Adj x0 y2) (h03 : G.Adj x0 y3) (h10 : G.Adj x1 y0) (h11 : G.Adj x1 y1) :
    G.ContainsTemplate F3 := by
  let φ : Fin 6 → V := ![x0, x1, y0, y1, y2, y3]
  refine containsTemplate_of_bip hXY edgesF3 negF3 [] F3_adj_iff F3_reqPos_adj F3_reqNeg_adj
    part24 (by rw [edgesF3_def]; decide) φ
    (fun u ↦ by fin_cases u <;> assumption)
    (fun u v huv heq ↦ by fin_cases u <;> fin_cases v <;> simp_all [φ, part24])
    (by rw [edgesF3_def]; simp [φ, h00.adj, h01.adj, h02, h03, h10, h11, h12.adj, h13.adj])
    (by simp)
    (by rw [negF3_def]; simp [φ, h00, h01, h12, h13])

theorem containsTemplate_F4_of {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {x0 x1 x2 y0 y1 y2 : V}
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y)
    (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx12 : x1 ≠ x2)
    (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy12 : y1 ≠ y2)
    (h00 : G.NegAdj x0 y0) (h11 : G.NegAdj x1 y1) (h22 : G.NegAdj x2 y2)
    (h01 : G.Adj x0 y1) (h02 : G.Adj x0 y2) (h10 : G.Adj x1 y0)
    (h12 : G.Adj x1 y2) (h20 : G.Adj x2 y0) (h21 : G.Adj x2 y1) :
    G.ContainsTemplate F4 := by
  have hm := bip_3_3 hXY hx0 hx1 hx2 hy0 hy1 hy2 hx01 hx02 hx12 hy01 hy02 hy12
    edgesF4 negF4 [] F4_adj_iff F4_reqPos_adj F4_reqNeg_adj (by rw [edgesF4_def]; decide)
    fun φ hφ ↦ by
      subst hφ; rw [edgesF4_def, negF4_def]
      simp [h00, h11, h22, h00.adj, h01, h02, h10, h11.adj, h12, h20, h21, h22.adj]
  exact ⟨hm.pullback, hm.pullback_realizes, ⟨hm.pullbackEmbedding⟩⟩

theorem containsTemplate_F5_of {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {x0 x1 x2 y0 y1 y2 : V}
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y)
    (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx12 : x1 ≠ x2)
    (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy12 : y1 ≠ y2)
    (hn02 : ¬ G.Adj x0 y2) (h10 : G.NegAdj x1 y0) (h21 : G.NegAdj x2 y1)
    (h00 : G.Adj x0 y0) (h01 : G.Adj x0 y1) (h11 : G.Adj x1 y1)
    (h12 : G.Adj x1 y2) (h20 : G.Adj x2 y0) (h22 : G.Adj x2 y2) :
    G.ContainsTemplate F5 := by
  have hm := bip_3_3 hXY hx0 hx1 hx2 hy0 hy1 hy2 hx01 hx02 hx12 hy01 hy02 hy12
    edgesF5 negF5 [(0, 5)] F5_adj_iff F5_reqPos_adj F5_reqNeg_adj
    (by rw [edgesF5_def]; decide)
    fun φ hφ ↦ by
      subst hφ; rw [edgesF5_def, negF5_def]
      simp [hn02, h10, h21, h00, h01, h10.adj, h11, h12, h20, h21.adj, h22]
  exact ⟨hm.pullback, hm.pullback_realizes, ⟨hm.pullbackEmbedding⟩⟩

theorem containsTemplate_F6_of {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {x0 x1 x2 x3 y0 y1 y2 y3 : V}
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hx3 : x3 ∈ X)
    (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y) (hy3 : y3 ∈ Y)
    (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx03 : x0 ≠ x3)
    (hx12 : x1 ≠ x2) (hx13 : x1 ≠ x3) (hx23 : x2 ≠ x3)
    (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy03 : y0 ≠ y3)
    (hy12 : y1 ≠ y2) (hy13 : y1 ≠ y3) (hy23 : y2 ≠ y3)
    (hn02 : ¬ G.Adj x0 y2) (hn03 : ¬ G.Adj x0 y3) (hn12 : ¬ G.Adj x1 y2) (hn13 : ¬ G.Adj x1 y3)
    (h00 : G.NegAdj x0 y0) (h10 : G.NegAdj x1 y0) (h21 : G.NegAdj x2 y1)
    (h32 : G.NegAdj x3 y2) (h33 : G.NegAdj x3 y3)
    (h01 : G.Adj x0 y1) (h11 : G.Adj x1 y1) (h20 : G.Adj x2 y0)
    (h22 : G.Adj x2 y2) (h23 : G.Adj x2 y3) (h30 : G.Adj x3 y0) (h31 : G.Adj x3 y1) :
    G.ContainsTemplate F6 := by
  let φ : Fin 8 → V := ![x0, x1, x2, x3, y0, y1, y2, y3]
  refine containsTemplate_of_bip hXY edgesF6 negF6 [(0, 6), (0, 7), (1, 6), (1, 7)]
    F6_adj_iff F6_reqPos_adj F6_reqNeg_adj part44 (by rw [edgesF6_def]; decide) φ
    (fun u ↦ by fin_cases u <;> assumption)
    (fun u v huv heq ↦ by fin_cases u <;> fin_cases v <;> simp_all [φ, part44])
    (by rw [edgesF6_def]; simp [φ, h00.adj, h01, h10.adj, h11, h20, h21.adj, h22, h23, h30, h31,
      h32.adj, h33.adj])
    (by simp [φ, hn02, hn03, hn12, hn13])
    (by rw [negF6_def]; simp [φ, h00, h10, h21, h32, h33])

theorem containsTemplate_D_of {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {x0 x1 x2 y0 y1 y2 : V}
    (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hy0 : y0 ∈ Y) (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y)
    (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx12 : x1 ≠ x2)
    (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy12 : y1 ≠ y2)
    (hn02 : ¬ G.Adj x0 y2) (hn20 : ¬ G.Adj x2 y0) (h11 : G.NegAdj x1 y1)
    (h00 : G.Adj x0 y0) (h01 : G.Adj x0 y1) (h10 : G.Adj x1 y0)
    (h12 : G.Adj x1 y2) (h21 : G.Adj x2 y1) (h22 : G.Adj x2 y2) :
    G.ContainsTemplate D := by
  have hm := bip_3_3 hXY hx0 hx1 hx2 hy0 hy1 hy2 hx01 hx02 hx12 hy01 hy02 hy12
    edgesD negD [(0, 5), (2, 3)] D_adj_iff D_reqPos_adj D_reqNeg_adj
    (by rw [edgesD_def]; decide)
    fun φ hφ ↦ by
      subst hφ; rw [edgesD_def, negD_def]
      simp [hn02, hn20, h11, h00, h01, h10, h11.adj, h12, h21, h22]
  exact ⟨hm.pullback, hm.pullback_realizes, ⟨hm.pullbackEmbedding⟩⟩

theorem containsTemplate_Z1_of {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {yl yr xi xj xk : V}
    (hyl : yl ∈ Y) (hyr : yr ∈ Y) (hxi : xi ∈ X) (hxj : xj ∈ X) (hxk : xk ∈ X)
    (hy : yl ≠ yr) (hij : xi ≠ xj) (hik : xi ≠ xk) (hjk : xj ≠ xk)
    (hnkl : ¬ G.Adj xk yl) (hri : G.NegAdj yr xi) (hrj : G.NegAdj yr xj)
    (hli : G.Adj yl xi) (hlj : G.Adj yl xj) (hrk : G.Adj yr xk) :
    G.ContainsTemplate Z1 := by
  have hnly : ¬ G.Adj yl xk := fun h ↦ hnkl h.symm
  have hm := bip_2_3 hXY.symm hyl hyr hxi hxj hxk hy hij hik hjk
    edgesZ1 negZ1 [(0, 4)] Z1_adj_iff Z1_reqPos_adj Z1_reqNeg_adj
    (by rw [edgesZ1_def]; decide)
    fun φ hφ ↦ by
      subst hφ; rw [edgesZ1_def, negZ1_def]
      simp [hnly, hri, hrj, hli, hlj, hri.adj, hrj.adj, hrk]
  exact ⟨hm.pullback, hm.pullback_realizes, ⟨hm.pullbackEmbedding⟩⟩

theorem containsTemplate_Z2_of {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {yl yq yr xi xj xk : V}
    (hyl : yl ∈ Y) (hyq : yq ∈ Y) (hyr : yr ∈ Y) (hxi : xi ∈ X) (hxj : xj ∈ X) (hxk : xk ∈ X)
    (hylq : yl ≠ yq) (hylr : yl ≠ yr) (hyqr : yq ≠ yr)
    (hij : xi ≠ xj) (hik : xi ≠ xk) (hjk : xj ≠ xk)
    (hnkl : ¬ G.Adj xk yl) (hnkq : ¬ G.Adj xk yq)
    (hli : G.NegAdj yl xi) (hqi : G.NegAdj yq xi) (hrj : G.NegAdj yr xj)
    (hlj : G.Adj yl xj) (hqj : G.Adj yq xj) (hri : G.Adj yr xi) (hrk : G.Adj yr xk) :
    G.ContainsTemplate Z2 := by
  have hnly : ¬ G.Adj yl xk := fun h ↦ hnkl h.symm
  have hnqy : ¬ G.Adj yq xk := fun h ↦ hnkq h.symm
  have hm := bip_3_3 hXY.symm hyl hyq hyr hxi hxj hxk hylq hylr hyqr hij hik hjk
    edgesZ2 negZ2 [(0, 5), (1, 5)] Z2_adj_iff Z2_reqPos_adj Z2_reqNeg_adj
    (by rw [edgesZ2_def]; decide)
    fun φ hφ ↦ by
      subst hφ; rw [edgesZ2_def, negZ2_def]
      simp [hnly, hnqy, hli, hqi, hrj, hli.adj, hlj, hqi.adj, hqj, hri, hrj.adj, hrk]
  exact ⟨hm.pullback, hm.pullback_realizes, ⟨hm.pullbackEmbedding⟩⟩

theorem containsTemplateAt_W1_of {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {w x y z : V}
    (hw : w ∈ X) (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Y)
    (hwx : w ≠ x) (hyz : y ≠ z)
    (hwS : w ∉ S) (hxS : x ∈ S) (hyS : y ∉ S) (hzS : z ∉ S)
    (hxy : G.NegAdj x y) (hxz : G.NegAdj x z) (hwy : G.Adj w y) (hwz : G.Adj w z) :
    ContainsTemplateAt G W1 S {1} := by
  have hm := bip_2_2 hXY hw hx hy hz hwx hyz edgesW1 negW1 []
    W1_adj_iff W1_reqPos_adj W1_reqNeg_adj (by rw [edgesW1_def]; decide)
    fun φ hφ ↦ by subst hφ; rw [edgesW1_def, negW1_def]; simp [hwy, hwz, hxy, hxz, hxy.adj, hxz.adj]
  exact ⟨![w, x, y, z], hm, fun u ↦ by fin_cases u <;> simp [hwS, hxS, hyS, hzS]⟩

theorem containsTemplateAt_W2_of {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {w x2 x y z : V}
    (hw : w ∈ X) (hx2 : x2 ∈ X) (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y)
    (hwx2 : w ≠ x2) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hwS : w ∉ S) (hx2S : x2 ∉ S) (hxS : x ∈ S) (hyS : y ∉ S) (hzS : z ∉ S)
    (hnwx : ¬ G.Adj w x) (hx2y : G.NegAdj x2 y) (hx2z : G.NegAdj x2 z)
    (hwy : G.Adj w y) (hwz : G.Adj w z) (hx2x : G.Adj x2 x) :
    ContainsTemplateAt G W2 S {2} := by
  have hm := bip_2_3 hXY hw hx2 hx hy hz hwx2 hxy hxz hyz edgesW2 negW2 [(0, 2)]
    W2_adj_iff W2_reqPos_adj W2_reqNeg_adj (by rw [edgesW2_def]; decide)
    fun φ hφ ↦ by
      subst hφ; rw [edgesW2_def, negW2_def]
      simp [hnwx, hwy, hwz, hx2x, hx2y, hx2z, hx2y.adj, hx2z.adj]
  exact ⟨![w, x2, x, y, z], hm, fun u ↦ by fin_cases u <;> simp [hwS, hx2S, hxS, hyS, hzS]⟩

theorem containsTemplateAt_W3_of {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {w x2 x y z : V}
    (hw : w ∈ X) (hx2 : x2 ∈ X) (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y)
    (hwx2 : w ≠ x2) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hwS : w ∉ S) (hx2S : x2 ∉ S) (hxS : x ∈ S) (hyS : y ∉ S) (hzS : z ∉ S)
    (hx2y : G.NegAdj x2 y) (hx2z : G.NegAdj x2 z) (hwx : G.NegAdj w x)
    (hwy : G.Adj w y) (hwz : G.Adj w z) (hx2x : G.Adj x2 x) :
    ContainsTemplateAt G W3 S {2} := by
  have hm := bip_2_3 hXY hw hx2 hx hy hz hwx2 hxy hxz hyz edgesW3 negW3 []
    W3_adj_iff W3_reqPos_adj W3_reqNeg_adj (by rw [edgesW3_def]; decide)
    fun φ hφ ↦ by
      subst hφ; rw [edgesW3_def, negW3_def]
      simp [hwy, hwz, hx2x, hwx, hx2y, hx2z, hwx.adj, hx2y.adj, hx2z.adj]
  exact ⟨![w, x2, x, y, z], hm, fun u ↦ by fin_cases u <;> simp [hwS, hx2S, hxS, hyS, hzS]⟩

theorem containsTemplateAt_W4_of {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {w x3 x2 y z x : V}
    (hw : w ∈ X) (hx3 : x3 ∈ X) (hx : x ∈ X) (hx2 : x2 ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y)
    (hwx3 : w ≠ x3) (hwx : w ≠ x) (hx3x : x3 ≠ x) (hx2y : x2 ≠ y) (hx2z : x2 ≠ z) (hyz : y ≠ z)
    (hwS : w ∉ S) (hx3S : x3 ∉ S) (hx2S : x2 ∉ S) (hyS : y ∉ S) (hzS : z ∉ S) (hxS : x ∈ S)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z)
    (hx3y : G.NegAdj x3 y) (hx3z : G.NegAdj x3 z) (hwx2 : G.NegAdj w x2)
    (hwy : G.Adj w y) (hwz : G.Adj w z) (hx3x2 : G.Adj x3 x2) (hx2x : G.Adj x2 x) :
    ContainsTemplateAt G W4 S {5} := by
  let φ : Fin 6 → V := ![w, x3, x2, y, z, x]
  let part : Fin 6 → Fin 2 | 0 | 1 | 5 => 0 | 2 | 3 | 4 => 1
  refine ⟨φ, matchesTemplate_of_bip hXY edgesW4 negW4 [(5, 3), (5, 4)]
    W4_adj_iff W4_reqPos_adj W4_reqNeg_adj part (by rw [edgesW4_def]; decide) φ
    (fun u ↦ by fin_cases u <;> assumption)
    (fun u v huv heq ↦ by fin_cases u <;> fin_cases v <;> simp_all [φ, part])
    (by rw [edgesW4_def]; simp [φ, hwy, hwz, hx3x2, hx2x, hwx2.adj, hx3y.adj, hx3z.adj])
    (by simp [φ, hnxy, hnxz])
    (by rw [negW4_def]; simp [φ, hwx2, hx3y, hx3z]),
    fun u ↦ by fin_cases u <;> simp [φ, hwS, hx3S, hx2S, hyS, hzS, hxS]⟩

theorem containsTemplateAt_W5_of {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {w x2 x x' y : V}
    (hw : w ∈ X) (hx2 : x2 ∈ X) (hx : x ∈ Y) (hx' : x' ∈ Y) (hy : y ∈ Y)
    (hwx2 : w ≠ x2) (hxx' : x ≠ x') (hxy : x ≠ y) (hx'y : x' ≠ y)
    (hwS : w ∉ S) (hx2S : x2 ∉ S) (hxS : x ∈ S) (hx'S : x' ∈ S) (hyS : y ∉ S)
    (hwx : G.NegAdj w x) (hx2x' : G.NegAdj x2 x')
    (hwx' : G.Adj w x') (hwy : G.Adj w y) (hx2x : G.Adj x2 x) (hx2y : G.Adj x2 y) :
    ContainsTemplateAt G W5 S {2, 3} := by
  have hm := bip_2_3 hXY hw hx2 hx hx' hy hwx2 hxx' hxy hx'y edgesW5 negW5 []
    W5_adj_iff W5_reqPos_adj W5_reqNeg_adj (by rw [edgesW5_def]; decide)
    fun φ hφ ↦ by
      subst hφ; rw [edgesW5_def, negW5_def]
      simp [hwx, hx2x', hwx.adj, hwx', hwy, hx2x, hx2x'.adj, hx2y]
  exact ⟨![w, x2, x, x', y], hm, fun u ↦ by fin_cases u <;> simp [hwS, hx2S, hxS, hx'S, hyS]⟩

theorem containsTemplateAt_W6_of {V : Type*} {G : SignedSimpleGraph V} {X Y S : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {w x2 x x' y : V}
    (hw : w ∈ X) (hx2 : x2 ∈ X) (hx : x ∈ Y) (hx' : x' ∈ Y) (hy : y ∈ Y)
    (hwx2 : w ≠ x2) (hxx' : x ≠ x') (hxy : x ≠ y) (hx'y : x' ≠ y)
    (hwS : w ∉ S) (hx2S : x2 ∉ S) (hxS : x ∈ S) (hx'S : x' ∈ S) (hyS : y ∉ S)
    (hnwx : ¬ G.Adj w x) (hx2x' : G.NegAdj x2 x')
    (hwx' : G.Adj w x') (hwy : G.Adj w y) (hx2x : G.Adj x2 x) (hx2y : G.Adj x2 y) :
    ContainsTemplateAt G W6 S {2, 3} := by
  have hm := bip_2_3 hXY hw hx2 hx hx' hy hwx2 hxx' hxy hx'y edgesW6 negW6 [(0, 2)]
    W6_adj_iff W6_reqPos_adj W6_reqNeg_adj (by rw [edgesW6_def]; decide)
    fun φ hφ ↦ by
      subst hφ; rw [edgesW6_def, negW6_def]
      simp [hnwx, hwx', hwy, hx2x, hx2x', hx2x'.adj, hx2y]
  exact ⟨![w, x2, x, x', y], hm, fun u ↦ by fin_cases u <;> simp [hwS, hx2S, hxS, hx'S, hyS]⟩

end Papers.arxiv_2512_14886
