module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.LayeredCutApproximation
public import Papers.arxiv_2502_15982.TwoStepHunting
public import Papers.arxiv_2502_15982.UnitMaxFlow

import Papers.arxiv_2502_15982.BipartiteAlgorithm
import Papers.arxiv_2502_15982.PolyHelpers
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Algorithms via Max-Flow / Min-Cut (`arXiv:2502.15982`, Section 5)

Formalizes the polynomial-time network-flow algorithms of Section 5:
- Corollary 5.7: polynomial-time decidability of `h(G, 2) ≤ k` on bipartite graphs
  (`bipartiteHuntingFixedTwoLanguage_inP`, `exists_polyTime_bipartite_boundedHuntingTwo`);
- Proposition 5.12: polynomial-time decidability and computation of the layered `s-t` vertex-cut
  approximation bound `ca(G, l)` (`exists_polyTime_stCutNum`, `stCutLanguage_inP`).
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

private lemma flatMap_range_getD {N : ℕ} (f : ℕ → ℕ → Bool) {u v : Fin N} :
    ((List.range N).flatMap fun a ↦ (List.range N).map fun b ↦ f a b).getD
      (u.1 * N + v.1) false = f u.1 v.1 := by
  rw [List.getD_eq_getElem?_getD,
    getElem?_flatMap_const (m := N) (fun _ ↦ by simp) _ u.1 v.1 v.2]
  simp [u.2, v.2]

section BipartiteTwoStepAlgorithm

private noncomputable def bipCapEntry (G : SimpleGraph.FinGraph) (b : List Bool)
    (u' v' : ℕ) : Bool :=
  (decide (u' = 0) && decide (2 ≤ v') && decide (v' - 2 < G.1) && b.getD (v' - 2) false) ||
  (decide (v' = 1) && decide (2 ≤ u') && decide (u' - 2 < G.1) &&
    b.getD (G.1 + (u' - 2)) false) ||
  (decide (2 ≤ u') && decide (u' - 2 < G.1) && decide (2 ≤ v') && decide (v' - 2 < G.1) &&
    b.getD (u' - 2) false && b.getD (G.1 + (v' - 2)) false &&
    (SimpleGraph.encodeFinGraph G).getD ((u' - 2) * G.1 + (v' - 2)) false)

private noncomputable def bipCapMatrix (G : SimpleGraph.FinGraph) (b : List Bool) : List Bool :=
  let N := 2 + G.1
  (List.range N).flatMap fun u' ↦ (List.range N).map fun v' ↦ bipCapEntry G b u' v'

private lemma polyTime_bipCapMatrix :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ bipCapMatrix p.1 p.2) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hn0 : ComputableInPolyTime enc unaryUnit
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.1.1) :=
    pfst.comp polyTime_finGraph_n
  have hb0 : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hN0 : ComputableInPolyTime enc unaryUnit
      (fun p : SimpleGraph.FinGraph × List Bool ↦ 2 + p.1.1) := padd (pconst 2) hn0
  have hG : ComputableInPolyTime encUV (id : List Bool → List Bool)
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦
        SimpleGraph.encodeFinGraph q.1.1.1) :=
    (pfst.comp pfst).comp (pfst.comp polyTime_finGraph_bits)
  have hn : ComputableInPolyTime encUV unaryUnit
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.1.1.1.1) :=
    (pfst.comp pfst).comp hn0
  have hb : ComputableInPolyTime encUV (id : List Bool → List Bool)
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp hb0
  have hu : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.2) := psnd
  have hu2 := psub hu (pconst 2)
  have hv2 := psub hv (pconst 2)
  have he1 := (((peq hu (pconst 0)).and (ple (pconst 2) hv)).and (plt hv2 hn)).and
    (pgetD hb hv2)
  have he2 := (((peq hv (pconst 1)).and (ple (pconst 2) hu)).and (plt hu2 hn)).and
    (pgetD hb (padd hn hu2))
  have he3 := ((((((ple (pconst 2) hu).and (plt hu2 hn)).and (ple (pconst 2) hv)).and
    (plt hv2 hn)).and (pgetD hb hu2)).and (pgetD hb (padd hn hv2))).and
    (pgetD hG (padd (pmul hu2 hn) hv2))
  exact (hN0.build_flatMap_bool ((pfst.comp hN0).build_bool_list ((he1.or he2).or he3))).of_eq
    fun _ ↦ rfl

private lemma bipCapMatrix_getD_iff (G : SimpleGraph.FinGraph) (b : List Bool)
    (x y : Fin (2 + G.1)) :
    (bipCapMatrix G b).getD (x.1 * (2 + G.1) + y.1) false = true ↔
      (x.1 = 0 ∧ ∃ u : Fin G.1, y.1 = 2 + u.1 ∧ b.getD u.1 false = true) ∨
      (y.1 = 1 ∧ ∃ v : Fin G.1, x.1 = 2 + v.1 ∧ b.getD (G.1 + v.1) false = true) ∨
      (∃ u v : Fin G.1, x.1 = 2 + u.1 ∧ y.1 = 2 + v.1 ∧
        b.getD u.1 false = true ∧ b.getD (G.1 + v.1) false = true ∧ G.2.Adj u v) := by
  rw [bipCapMatrix, flatMap_range_getD]
  dsimp only [bipCapEntry]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((⟨⟨⟨hx0, hy2⟩, hyG⟩, hby⟩ | ⟨⟨⟨hy1, hx2⟩, hxG⟩, hbx⟩) |
      ⟨⟨⟨⟨⟨⟨hx2, hxG⟩, hy2⟩, hyG⟩, hbx⟩, hby⟩, hadj⟩)
    · exact Or.inl ⟨hx0, ⟨y.1 - 2, hyG⟩, by dsimp; omega, hby⟩
    · exact Or.inr (Or.inl ⟨hy1, ⟨x.1 - 2, hxG⟩, by dsimp; omega, hbx⟩)
    · let u : Fin G.1 := ⟨x.1 - 2, hxG⟩
      let v : Fin G.1 := ⟨y.1 - 2, hyG⟩
      rw [encodeFinGraph_getD_entry G u v] at hadj
      let _ := Classical.decRel G.2.Adj
      exact Or.inr (Or.inr ⟨u, v, by dsimp [u]; omega, by dsimp [v]; omega, hbx, hby,
        of_decide_eq_true hadj⟩)
  · rintro (⟨hx0, u, hyu, hbu⟩ | ⟨hy1, v, hxv, hbv⟩ | ⟨u, v, hxu, hyv, hbu, hbv, huv⟩)
    · left; left; refine ⟨⟨⟨hx0, by omega⟩, by simp [hyu, u.2]⟩, ?_⟩
      simpa [hyu] using hbu
    · left; right; refine ⟨⟨⟨hy1, by omega⟩, by simp [hxv, v.2]⟩, ?_⟩
      simpa [hxv] using hbv
    · right
      have hadj : (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + v.1) false = true := by
        rw [encodeFinGraph_getD_entry G u v]
        let _ := Classical.decRel G.2.Adj
        exact decide_eq_true huv
      refine ⟨⟨⟨⟨⟨⟨by omega, by simp [hxu, u.2]⟩, by omega⟩, by simp [hyv, v.2]⟩,
        by simpa [hxu] using hbu⟩, by simpa [hyv] using hbv⟩, by simpa [hxu, hyv] using hadj⟩

private lemma bipCap_minCut_eq_vertexCoverNum (G : SimpleGraph.FinGraph) (b : List Bool)
    (hb : let S : Set (Fin G.1) := {u | b.getD u.1 false = true}
      let T : Set (Fin G.1) := {u | b.getD (G.1 + u.1) false = true}
      G.2.IsBipartiteWith S T ∧ S ∪ T = Set.univ)
    {M : ℕ}
    (hM1 : ∃ K : Set (Fin (2 + G.1)), ⟨0, by omega⟩ ∈ K ∧ ⟨1, by omega⟩ ∉ K ∧
      M = unitSTCutCap (fun x y ↦ (bipCapMatrix G b).getD (x.1 * (2 + G.1) + y.1) false) K)
    (hM2 : ∀ K : Set (Fin (2 + G.1)), ⟨0, by omega⟩ ∈ K → ⟨1, by omega⟩ ∉ K →
      M ≤ unitSTCutCap (fun x y ↦ (bipCapMatrix G b).getD (x.1 * (2 + G.1) + y.1) false) K) :
    M = G.2.vertexCoverNum.toNat := by
  classical
  let N := 2 + G.1
  let s0 : Fin N := ⟨0, by omega⟩
  let t1 : Fin N := ⟨1, by omega⟩
  let emb : Fin G.1 → Fin N := fun u ↦ ⟨2 + u.1, by omega⟩
  have hemb_inj : Function.Injective emb := fun u v h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
  have hemb_s0 : ∀ u, emb u ≠ s0 := fun u h ↦ by
    have := congrArg Fin.val h; dsimp [emb, s0] at this; omega
  have hemb_t1 : ∀ u, emb u ≠ t1 := fun u h ↦ by
    have := congrArg Fin.val h; dsimp [emb, t1] at this; omega
  let S : Set (Fin G.1) := {u | b.getD u.1 false = true}
  let T : Set (Fin G.1) := {u | b.getD (G.1 + u.1) false = true}
  have hST : G.2.IsBipartiteWith S T := hb.1
  let capFn : Fin N → Fin N → Bool := fun x y ↦ (bipCapMatrix G b).getD (x.1 * N + y.1) false
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC_eq, hC_cov⟩ := G.2.vertexCoverNum_exists
    have hC_ncard : C.ncard = G.2.vertexCoverNum.toNat := by rw [Set.ncard_def, hC_eq]
    let K : Set (Fin N) :=
      {x | x = s0 ∨ ∃ u : Fin G.1, x = emb u ∧ ((u ∈ S ∧ u ∉ C) ∨ (u ∈ T ∧ u ∈ C))}
    have hs0 : s0 ∈ K := Or.inl rfl
    have ht1 : t1 ∉ K := by
      rintro (h | ⟨u, h, _⟩)
      · exact absurd (congrArg Fin.val h) (by dsimp [s0, t1]; omega)
      · exact hemb_t1 u h.symm
    let E_K : Set (Fin N × Fin N) := {e | e.1 ∈ K ∧ e.2 ∉ K ∧ capFn e.1 e.2 = true}
    let g : Fin G.1 → Fin N × Fin N := fun u ↦ if u ∈ S then (s0, emb u) else (emb u, t1)
    have hsub : E_K ⊆ g '' C := by
      rintro ⟨p, q⟩ ⟨hpK, hqK, hcap⟩
      rcases (bipCapMatrix_getD_iff G b p q).mp hcap with
        ⟨hp0, u, hqu, huS⟩ | ⟨hq1, v, hpv, hvT⟩ | ⟨u, v, hpu, hqv, huS, hvT, huv⟩
      · have hpe : p = s0 := Fin.ext hp0
        have hqe : q = emb u := Fin.ext hqu
        have huS' : u ∈ S := huS
        have huC : u ∈ C := by
          by_contra huC
          exact hqK (Or.inr ⟨u, hqe, Or.inl ⟨huS', huC⟩⟩)
        exact ⟨u, huC, by
          dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ (h huS').elim, hpe, hqe]⟩
      · have hqe : q = t1 := Fin.ext hq1
        have hpe : p = emb v := Fin.ext hpv
        have hvC : v ∈ C := by
          rcases hpK with h | ⟨w, hw, hcases⟩
          · exact False.elim (hemb_s0 v (hpe.symm.trans h))
          · obtain rfl : w = v := hemb_inj (hw.symm.trans hpe)
            rcases hcases with ⟨hwS, _⟩ | ⟨_, hvC⟩
            · exact False.elim (Set.disjoint_left.mp hST.disjoint hwS hvT)
            · exact hvC
        have hvS : v ∉ S := fun h ↦ Set.disjoint_left.mp hST.disjoint h hvT
        exact ⟨v, hvC, by
          dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ (hvS h).elim, hpe, hqe]⟩
      · have hpe : p = emb u := Fin.ext hpu
        have hqe : q = emb v := Fin.ext hqv
        have huC : u ∉ C := by
          rcases hpK with h | ⟨w, hw, hcases⟩
          · exact False.elim (hemb_s0 u (hpe.symm.trans h))
          · obtain rfl : w = u := hemb_inj (hw.symm.trans hpe)
            rcases hcases with ⟨_, huC⟩ | ⟨huT, _⟩
            · exact huC
            · exact False.elim (Set.disjoint_left.mp hST.disjoint huS huT)
        have hvC : v ∉ C := fun hvC ↦ hqK (Or.inr ⟨v, hqe, Or.inr ⟨hvT, hvC⟩⟩)
        exact False.elim ((hC_cov huv).elim huC hvC)
    have hle_cut := hM2 K hs0 ht1
    have hcard_cut : unitSTCutCap capFn K ≤ C.ncard := by
      rw [unitSTCutCap_def]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite C))
    exact hle_cut.trans (hcard_cut.trans_eq hC_ncard)
  · obtain ⟨K, hs0, ht1, rfl⟩ := hM1
    let C : Set (Fin G.1) :=
      {u | (u ∈ S ∧ emb u ∉ K) ∨ (u ∈ T ∧ emb u ∈ K) ∨
        (u ∈ S ∧ emb u ∈ K ∧ ∃ v : Fin G.1, v ∈ T ∧ emb v ∉ K ∧ G.2.Adj u v)}
    have hC_cov : G.2.IsVertexCover C := by
      intro u v huv
      rcases hST.mem_of_adj huv with ⟨huS, hvT⟩ | ⟨huT, hvS⟩
      · by_cases huK : emb u ∈ K
        · by_cases hvK : emb v ∈ K
          · exact Or.inr (Or.inr (Or.inl ⟨hvT, hvK⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨huS, huK, v, hvT, hvK, huv⟩))
        · exact Or.inl (Or.inl ⟨huS, huK⟩)
      · by_cases hvK : emb v ∈ K
        · by_cases huK : emb u ∈ K
          · exact Or.inl (Or.inr (Or.inl ⟨huT, huK⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hvS, hvK, u, huT, huK, huv.symm⟩))
        · exact Or.inr (Or.inl ⟨hvS, hvK⟩)
    have hvc_le : G.2.vertexCoverNum.toNat ≤ C.ncard := ENat.toNat_le_of_le_natCast (by
      simpa [(Set.toFinite C).cast_ncard_eq] using hC_cov.vertexCoverNum_le)
    let E_K : Set (Fin N × Fin N) := {e | e.1 ∈ K ∧ e.2 ∉ K ∧ capFn e.1 e.2 = true}
    let φ : Fin G.1 → Fin N × Fin N := fun u ↦
      if u ∈ S ∧ emb u ∉ K then (s0, emb u)
      else if u ∈ T ∧ emb u ∈ K then (emb u, t1)
      else if h : ∃ v : Fin G.1, v ∈ T ∧ emb v ∉ K ∧ G.2.Adj u v then
        (emb u, emb (Classical.choose h))
      else (emb u, emb u)
    have hφ_inj : Function.Injective φ := fun u₁ u₂ h ↦ by
      dsimp only [φ] at h
      split_ifs at h with h1a h2a h2b h3a h3b h4a h4b
      · exact hemb_inj (Prod.ext_iff.mp h).2
      · exact False.elim (hemb_s0 u₂ (Prod.ext_iff.mp h).1.symm)
      · exact False.elim (hemb_s0 u₂ (Prod.ext_iff.mp h).1.symm)
      · exact False.elim (hemb_s0 u₂ (Prod.ext_iff.mp h).1.symm)
      · exact False.elim (hemb_s0 u₁ (Prod.ext_iff.mp h).1)
      · exact hemb_inj (Prod.ext_iff.mp h).1
      · exact hemb_inj (Prod.ext_iff.mp h).1
      · exact hemb_inj (Prod.ext_iff.mp h).1
      · exact False.elim (hemb_s0 u₁ (Prod.ext_iff.mp h).1)
      · exact hemb_inj (Prod.ext_iff.mp h).1
      · exact hemb_inj (Prod.ext_iff.mp h).1
      · exact hemb_inj (Prod.ext_iff.mp h).1
      · exact False.elim (hemb_s0 u₁ (Prod.ext_iff.mp h).1)
      · exact hemb_inj (Prod.ext_iff.mp h).1
      · exact hemb_inj (Prod.ext_iff.mp h).1
      · exact hemb_inj (Prod.ext_iff.mp h).1
    have hφ_sub : φ '' C ⊆ E_K := by
      rintro _ ⟨u, huC, rfl⟩
      rcases huC with ⟨huS, huK⟩ | ⟨huT, huK⟩ | ⟨huS, huK, hex⟩
      · have hφu : φ u = (s0, emb u) := ite_eq_left_iff.mpr fun h ↦ (h ⟨huS, huK⟩).elim
        rw [hφu]
        exact ⟨hs0, huK, (bipCapMatrix_getD_iff G b s0 (emb u)).mpr (Or.inl ⟨rfl, u, rfl, huS⟩)⟩
      · have huS : u ∉ S := fun h ↦ Set.disjoint_left.mp hST.disjoint h huT
        have hφu : φ u = (emb u, t1) := by
          dsimp only [φ]
          rw [ite_eq_right_iff.mpr fun h ↦ (huS h.1).elim,
            ite_eq_left_iff.mpr fun h ↦ (h ⟨huT, huK⟩).elim]
        rw [hφu]
        exact ⟨huK, ht1, (bipCapMatrix_getD_iff G b (emb u) t1).mpr
          (Or.inr (Or.inl ⟨rfl, u, rfl, huT⟩))⟩
      · have huT : u ∉ T := fun h ↦ Set.disjoint_left.mp hST.disjoint huS h
        have hφu : φ u = (emb u, emb (Classical.choose hex)) := by
          dsimp only [φ]
          rw [ite_eq_right_iff.mpr fun h ↦ (h.2 huK).elim,
            ite_eq_right_iff.mpr fun h ↦ (huT h.1).elim,
            dite_eq_left hex]
        rw [hφu]
        obtain ⟨hvT, hvK, huv⟩ := Classical.choose_spec hex
        exact ⟨huK, hvK, (bipCapMatrix_getD_iff G b (emb u) (emb (Classical.choose hex))).mpr
          (Or.inr (Or.inr ⟨u, Classical.choose hex, rfl, rfl, huS, hvT, huv⟩))⟩
    have hC_le : C.ncard ≤ unitSTCutCap capFn K := by
      rw [unitSTCutCap_def, ← Set.ncard_image_of_injective C hφ_inj]
      exact Set.ncard_le_ncard hφ_sub (Set.toFinite _)
    exact hvc_le.trans hC_le

/-- **Corollary 5.7 (algorithmic part)**: there is a deterministic polynomial-time algorithm
computing `h(G, 2)` on every bipartite finite simple graph `G`. -/
theorem exists_polyTime_bipartite_boundedHuntingTwo :
    ∃ alg : SimpleGraph.FinGraph → ℕ,
      ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit alg ∧
      ∀ G : SimpleGraph.FinGraph, G.2.IsBipartite →
        alg G = boundedHuntingNumber G.2.toDigraph 2 := by
  obtain ⟨bip, hbip_poly, hbip_spec⟩ := exists_polyTime_bipartition
  obtain ⟨flowAlg, hflow_poly, hflow_spec⟩ := exists_polyTime_unitMaxFlow_minCut
  let alg : SimpleGraph.FinGraph → ℕ := fun G ↦ flowAlg (2 + G.1, bipCapMatrix G (bip G))
  have halg_poly : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit alg := by
    have hN := padd (pconst 2) polyTime_finGraph_n
    have hcap := ((computableInPolyTime_id SimpleGraph.encodeFinGraph).prodMk hbip_poly).comp
      polyTime_bipCapMatrix
    exact (hN.prodMk hcap).comp hflow_poly
  refine ⟨alg, halg_poly, fun G hG ↦ ?_⟩
  obtain ⟨hflow1, hflow2⟩ := (hflow_spec (2 + G.1) (bipCapMatrix G (bip G)) (by omega)).2
  have hvc := bipCap_minCut_eq_vertexCoverNum G (bip G) (hbip_spec G hG) hflow1 hflow2
  change alg G = G.2.vertexCoverNum.toNat at hvc
  obtain ⟨h1, h2⟩ := IsBipartite.boundedHuntingNumber_two_eq hG
  omega

/-- **Corollary 5.7 (decision problem in P)**: deciding `h(G, 2) ≤ k` restricted to bipartite
graphs belongs to `P`. -/
theorem bipartiteHuntingFixedTwoLanguage_inP :
    InP encodeSimpleHunting
      {I : SimpleHuntingInstance | I.1.2.IsBipartite ∧ I ∈ boundedHuntingFixedLanguage 2} := by
  obtain ⟨dbip, hdbip_spec, hdbip_poly⟩ := inP_iff.mp inP_isBipartite
  obtain ⟨alg, halg_poly, halg_spec⟩ := exists_polyTime_bipartite_boundedHuntingTwo
  have hfst : ComputableInPolyTime encodeSimpleHunting SimpleGraph.encodeFinGraph Prod.fst :=
    polyTime_comp_encode encodeSimpleHunting_def pfst
  have hsnd : ComputableInPolyTime encodeSimpleHunting unaryUnit Prod.snd :=
    polyTime_comp_encode encodeSimpleHunting_def psnd
  refine inP_iff.mpr ⟨fun I ↦ dbip I.1 && decide (alg I.1 ≤ I.2), fun I ↦ ?_,
    (hfst.comp hdbip_poly).and (ple (hfst.comp halg_poly) hsnd)⟩
  simp only [Set.mem_ofPred_eq, mem_boundedHuntingFixedLanguage_iff, Nat.one_le_ofNat, true_and,
    Bool.and_eq_true, decide_eq_true_eq, ← hdbip_spec]
  exact and_congr_right fun hbip ↦ by rw [halg_spec I.1 hbip]

end BipartiteTwoStepAlgorithm

section LayeredSTCutAlgorithm

/-- Decision language `{((G, l), k) | 1 ≤ l ∧ ca(G, l) ≤ k}` for the layered `s-t` vertex-cut
approximation bound of Proposition 5.12. -/
def stCutLanguage : Set BoundedHuntingInstance :=
  {I | 1 ≤ I.1.2 ∧ stCutNum I.1.1.2.toDigraph I.1.2 ≤ I.2}

@[simp]
lemma mem_stCutLanguage_iff (I : BoundedHuntingInstance) :
    I ∈ stCutLanguage ↔ 1 ≤ I.1.2 ∧ stCutNum I.1.1.2.toDigraph I.1.2 ≤ I.2 := Iff.rfl

private noncomputable def stCapEntry (G : SimpleGraph.FinGraph) (l p q : ℕ) : Bool :=
  let n := G.1
  let N := 2 + 2 * l * n
  let kp := (p - 2) / 2
  let kq := (q - 2) / 2
  (decide (1 ≤ l) && decide (p = 0) && decide (2 ≤ q) &&
    decide ((q - 2) % 2 = 0) && decide (kq < n)) ||
  (decide (2 ≤ p) && decide (p + 1 = q) && decide ((p - 2) % 2 = 0) && decide (q < N)) ||
  (decide (2 ≤ p) && decide (p < N) && decide ((p - 2) % 2 = 1) &&
    decide (2 ≤ q) && decide (q < N) && decide ((q - 2) % 2 = 0) &&
    decide (kp / n + 1 = kq / n) &&
    (SimpleGraph.encodeFinGraph G).getD ((kp % n) * n + kq % n) false) ||
  (decide (1 ≤ l) && decide (q = 1) && decide (2 ≤ p) && decide (p < N) &&
    decide ((p - 2) % 2 = 1) && decide (kp / n + 1 = l))

private noncomputable def stCapMatrix (G : SimpleGraph.FinGraph) (l : ℕ) : List Bool :=
  let N := 2 + 2 * l * G.1
  (List.range N).flatMap fun p ↦ (List.range N).map fun q ↦ stCapEntry G l p q

private lemma polyTime_stCapMatrix :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
      (id : List Bool → List Bool) (fun x ↦ stCapMatrix x.1 x.2) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encP := encodeProdList enc unaryUnit
  let encPQ := encodeProdList encP unaryUnit
  have hn0 : ComputableInPolyTime enc unaryUnit (fun x : SimpleGraph.FinGraph × ℕ ↦ x.1.1) :=
    pfst.comp polyTime_finGraph_n
  have hl0 : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hN0 : ComputableInPolyTime enc unaryUnit
      (fun x : SimpleGraph.FinGraph × ℕ ↦ 2 + 2 * x.2 * x.1.1) :=
    padd (pconst 2) (pmul (pmul (pconst 2) hl0) hn0)
  have hG : ComputableInPolyTime encPQ (id : List Bool → List Bool)
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    (pfst.comp pfst).comp (pfst.comp polyTime_finGraph_bits)
  have hn : ComputableInPolyTime encPQ unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1) :=
    (pfst.comp pfst).comp hn0
  have hl : ComputableInPolyTime encPQ unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp hl0
  have hN : ComputableInPolyTime encPQ unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ 2 + 2 * q.1.1.2 * q.1.1.1.1) :=
    (pfst.comp pfst).comp hN0
  have hp : ComputableInPolyTime encPQ unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hq : ComputableInPolyTime encPQ unaryUnit (fun q ↦ q.2) := psnd
  have hkp := pdiv (psub hp (pconst 2)) (pconst 2)
  have hkq := pdiv (psub hq (pconst 2)) (pconst 2)
  have hp2 := pmod (psub hp (pconst 2)) (pconst 2)
  have hq2 := pmod (psub hq (pconst 2)) (pconst 2)
  have heA := ((((ple (pconst 1) hl).and (peq hp (pconst 0))).and (ple (pconst 2) hq)).and
    (peq hq2 (pconst 0))).and (plt hkq hn)
  have heB := (((ple (pconst 2) hp).and (peq (padd hp (pconst 1)) hq)).and
    (peq hp2 (pconst 0))).and (plt hq hN)
  have heC := (((((((ple (pconst 2) hp).and (plt hp hN)).and (peq hp2 (pconst 1))).and
    (ple (pconst 2) hq)).and (plt hq hN)).and (peq hq2 (pconst 0))).and
    (peq (padd (pdiv hkp hn) (pconst 1)) (pdiv hkq hn))).and
    (pgetD hG (padd (pmul (pmod hkp hn) hn) (pmod hkq hn)))
  have heD := (((((ple (pconst 1) hl).and (peq hq (pconst 1))).and (ple (pconst 2) hp)).and
    (plt hp hN)).and (peq hp2 (pconst 1))).and (peq (padd (pdiv hkp hn) (pconst 1)) hl)
  exact (hN0.build_flatMap_bool
    ((pfst.comp hN0).build_bool_list (((heA.or heB).or heC).or heD))).of_eq fun _ ↦ rfl

private lemma decode_pair_of_lt {l n x : ℕ} (hx2 : 2 ≤ x) (hxN : x < 2 + 2 * l * n) :
    (x - 2) / 2 / n < l ∧ (x - 2) / 2 % n < n ∧ 0 < n ∧
      ((x - 2) % 2 = 0 → x = 2 + 2 * (((x - 2) / 2 / n) * n + (x - 2) / 2 % n)) ∧
      ((x - 2) % 2 = 1 → x = 2 + 2 * (((x - 2) / 2 / n) * n + (x - 2) / 2 % n) + 1) := by
  rw [mul_assoc 2 l n] at hxN
  have hlt : (x - 2) / 2 < l * n := by omega
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hlt
  have hdiv : (x - 2) / 2 / n < l := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hmod : (x - 2) / 2 % n < n := Nat.mod_lt _ hn
  have hdecomp : ((x - 2) / 2 / n) * n + (x - 2) / 2 % n = (x - 2) / 2 := by
    rw [mul_comm]; exact Nat.div_add_mod _ n
  refine ⟨hdiv, hmod, hn, fun h0 ↦ ?_, fun h1 ↦ ?_⟩ <;> rw [hdecomp] <;> omega

private lemma div_mod_inOut {n i v : ℕ} (hv : v < n) :
    let a := 2 + 2 * (i * n + v)
    (a - 2) % 2 = 0 ∧ (a - 2) / 2 = i * n + v ∧
    (a + 1 - 2) % 2 = 1 ∧ (a + 1 - 2) / 2 = i * n + v ∧
    (i * n + v) / n = i ∧ (i * n + v) % n = v := by
  have hn : 0 < n := by omega
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

private lemma stCapMatrix_getD_iff (G : SimpleGraph.FinGraph) {l : ℕ} (hl : 1 ≤ l)
    (p q : Fin (2 + 2 * l * G.1)) :
    (stCapMatrix G l).getD (p.1 * (2 + 2 * l * G.1) + q.1) false = true ↔
      (p.1 = 0 ∧ ∃ v : Fin G.1, q.1 = 2 + 2 * (0 * G.1 + v.1)) ∨
      (∃ (v : Fin G.1) (i : Fin l),
        p.1 = 2 + 2 * (i.1 * G.1 + v.1) ∧ q.1 = 2 + 2 * (i.1 * G.1 + v.1) + 1) ∨
      (∃ (v w : Fin G.1) (i j : Fin l),
        p.1 = 2 + 2 * (i.1 * G.1 + v.1) + 1 ∧ q.1 = 2 + 2 * (j.1 * G.1 + w.1) ∧
        i.1 + 1 = j.1 ∧ G.2.Adj v w) ∨
      (∃ (v : Fin G.1) (i : Fin l),
        p.1 = 2 + 2 * (i.1 * G.1 + v.1) + 1 ∧ q.1 = 1 ∧ i.1 + 1 = l) := by
  rw [stCapMatrix, flatMap_range_getD]
  dsimp only [stCapEntry]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (((⟨⟨⟨⟨_, hp0⟩, _⟩, hq2⟩, hkqn⟩ | ⟨⟨⟨hp2, hpq⟩, hp0⟩, hqN⟩) |
      ⟨⟨⟨⟨⟨⟨⟨hp2, hpN⟩, hp1⟩, hq2⟩, hqN⟩, hq0⟩, hij⟩, hadj⟩) |
      ⟨⟨⟨⟨⟨_, hq1⟩, hp2⟩, hpN⟩, hp1⟩, hil⟩)
    · exact Or.inl ⟨hp0, ⟨(q.1 - 2) / 2, hkqn⟩, by dsimp; rw [zero_mul, zero_add]; omega⟩
    · obtain ⟨hi, hv, _, heq, _⟩ := decode_pair_of_lt hp2 (by omega : p.1 < 2 + 2 * l * G.1)
      exact Or.inr (Or.inl ⟨⟨_, hv⟩, ⟨_, hi⟩, heq hp0, by dsimp; omega⟩)
    · obtain ⟨hi, hv, _, _, hpeq⟩ := decode_pair_of_lt hp2 hpN
      obtain ⟨hj, hw, _, hqeq, _⟩ := decode_pair_of_lt hq2 hqN
      let v : Fin G.1 := ⟨(p.1 - 2) / 2 % G.1, hv⟩
      let w : Fin G.1 := ⟨(q.1 - 2) / 2 % G.1, hw⟩
      rw [encodeFinGraph_getD_entry G v w] at hadj
      let _ := Classical.decRel G.2.Adj
      exact Or.inr (Or.inr (Or.inl ⟨v, w, ⟨_, hi⟩, ⟨_, hj⟩, hpeq hp1, hqeq hq0, hij,
        of_decide_eq_true hadj⟩))
    · obtain ⟨hi, hv, _, _, hpeq⟩ := decode_pair_of_lt hp2 hpN
      exact Or.inr (Or.inr (Or.inr ⟨⟨_, hv⟩, ⟨_, hi⟩, hpeq hp1, hq1, hil⟩))
  · rintro (⟨hp0, v, hqv⟩ | ⟨v, i, hp, hq⟩ | ⟨v, w, i, j, hp, hq, hij, hvw⟩ | ⟨v, i, hp, hq, hil⟩)
    · have dm := div_mod_inOut (i := 0) v.2
      simp only [zero_mul] at hqv dm
      left; left; left; exact ⟨⟨⟨⟨hl, hp0⟩, by omega⟩, by omega⟩, by omega⟩
    · have dm := div_mod_inOut (i := i.1) v.2
      left; left; right; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, q.2⟩
    · have dmp := div_mod_inOut (i := i.1) v.2
      have dmq := div_mod_inOut (i := j.1) w.2
      have hadj : (SimpleGraph.encodeFinGraph G).getD (v.1 * G.1 + w.1) false = true := by
        rw [encodeFinGraph_getD_entry G v w]
        let _ := Classical.decRel G.2.Adj; exact decide_eq_true hvw
      have h1 : (p.1 - 2) % 2 = 1 := hp ▸ dmp.2.2.1
      have h2 : (p.1 - 2) / 2 = i.1 * G.1 + v.1 := hp ▸ dmp.2.2.2.1
      have h3 : (q.1 - 2) % 2 = 0 := hq ▸ dmq.1
      have h4 : (q.1 - 2) / 2 = j.1 * G.1 + w.1 := hq ▸ dmq.2.1
      left; right
      refine ⟨⟨⟨⟨⟨⟨⟨by omega, p.2⟩, h1⟩, by omega⟩, q.2⟩, h3⟩, ?_⟩, ?_⟩
      · rw [h2, h4, dmp.2.2.2.2.1, dmq.2.2.2.2.1]; exact hij
      · rw [h2, h4, dmp.2.2.2.2.2, dmq.2.2.2.2.2]; exact hadj
    · have dm := div_mod_inOut (i := i.1) v.2
      have h1 : (p.1 - 2) % 2 = 1 := hp ▸ dm.2.2.1
      have h2 : (p.1 - 2) / 2 = i.1 * G.1 + v.1 := hp ▸ dm.2.2.2.1
      right; refine ⟨⟨⟨⟨⟨hl, hq⟩, by omega⟩, p.2⟩, h1⟩, ?_⟩
      rw [h2, dm.2.2.2.2.1]; exact hil

private lemma stCut_minCut_eq_stCutNum (G : SimpleGraph.FinGraph) {l : ℕ} (hl : 1 ≤ l) {M : ℕ}
    (hM1 : ∃ K : Set (Fin (2 + 2 * l * G.1)), ⟨0, by omega⟩ ∈ K ∧ ⟨1, by omega⟩ ∉ K ∧
      M = unitSTCutCap
        (fun p q ↦ (stCapMatrix G l).getD (p.1 * (2 + 2 * l * G.1) + q.1) false) K)
    (hM2 : ∀ K : Set (Fin (2 + 2 * l * G.1)), ⟨0, by omega⟩ ∈ K → ⟨1, by omega⟩ ∉ K →
      M ≤ unitSTCutCap
        (fun p q ↦ (stCapMatrix G l).getD (p.1 * (2 + 2 * l * G.1) + q.1) false) K) :
    M = stCutNum G.2.toDigraph l := by
  classical
  let n := G.1
  let N := 2 + 2 * l * n
  let s0 : Fin N := ⟨0, by omega⟩
  let t1 : Fin N := ⟨1, by omega⟩
  have hbound : ∀ (v : Fin n) (i : Fin l), 2 + 2 * (i.1 * n + v.1) + 1 < N := fun v i ↦ by
    have hlt : i.1 * n + v.1 < l * n := calc
      i.1 * n + v.1 < i.1 * n + n := Nat.add_lt_add_left v.2 _
      _ = (i.1 + 1) * n := (Nat.succ_mul i.1 n).symm
      _ ≤ l * n := Nat.mul_le_mul_right n i.2
    change 2 + 2 * (i.1 * n + v.1) + 1 < 2 + 2 * l * n
    rw [mul_assoc 2 l n]; omega
  let inV : Fin n → Fin l → Fin N := fun v i ↦ ⟨2 + 2 * (i.1 * n + v.1), by
    have := hbound v i; omega⟩
  let outV : Fin n → Fin l → Fin N := fun v i ↦ ⟨2 + 2 * (i.1 * n + v.1) + 1, hbound v i⟩
  have hin_inj : ∀ {v₁ v₂ : Fin n} {i₁ i₂ : Fin l},
      inV v₁ i₁ = inV v₂ i₂ → v₁ = v₂ ∧ i₁ = i₂ := fun {v₁ v₂ i₁ i₂} h ↦ by
    have hv := congrArg Fin.val h; dsimp [inV] at hv
    obtain ⟨hi, hvv⟩ := mul_add_inj v₁.2 v₂.2 (by omega : i₁.1 * n + v₁.1 = i₂.1 * n + v₂.1)
    exact ⟨Fin.ext hvv, Fin.ext hi⟩
  have hout_inj : ∀ {v₁ v₂ : Fin n} {i₁ i₂ : Fin l},
      outV v₁ i₁ = outV v₂ i₂ → v₁ = v₂ ∧ i₁ = i₂ := fun {v₁ v₂ i₁ i₂} h ↦ by
    have hv := congrArg Fin.val h; dsimp [outV] at hv
    obtain ⟨hi, hvv⟩ := mul_add_inj v₁.2 v₂.2 (by omega : i₁.1 * n + v₁.1 = i₂.1 * n + v₂.1)
    exact ⟨Fin.ext hvv, Fin.ext hi⟩
  have hin_ne_out : ∀ v₁ v₂ i₁ i₂, inV v₁ i₁ ≠ outV v₂ i₂ := fun v₁ v₂ i₁ i₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp [inV, outV] at hv; omega
  have hin_ne0 : ∀ v i, inV v i ≠ s0 := fun v i h ↦ by
    have hv := congrArg Fin.val h; dsimp [inV, s0] at hv; omega
  have hout_ne0 : ∀ v i, outV v i ≠ s0 := fun v i h ↦ by
    have hv := congrArg Fin.val h; dsimp [outV, s0] at hv; omega
  have hin_ne1 : ∀ v i, inV v i ≠ t1 := fun v i h ↦ by
    have hv := congrArg Fin.val h; dsimp [inV, t1] at hv; omega
  have hout_ne1 : ∀ v i, outV v i ≠ t1 := fun v i h ↦ by
    have hv := congrArg Fin.val h; dsimp [outV, t1] at hv; omega
  let capFn : Fin N → Fin N → Bool := fun p q ↦ (stCapMatrix G l).getD (p.1 * N + q.1) false
  refine le_antisymm ?_ ?_
  · obtain ⟨C, -, hCcard, hCcut⟩ := (stCutNum_le_iff G.2.toDigraph hl (stCutNum G.2.toDigraph l)).mp
      le_rfl
    rw [isLayeredSTCut_iff] at hCcut
    let Pre : Fin n → Fin l → Prop := fun v i ↦
      ∃ u : Fin (i.1 + 1) → Fin n, u ⟨i.1, Nat.lt_succ_self i.1⟩ = v ∧
        (∀ j : Fin i.1, G.2.Adj (u ⟨j.1, by omega⟩) (u ⟨j.1 + 1, by omega⟩)) ∧
        (∀ j : Fin i.1, (u ⟨j.1, by omega⟩, ⟨j.1, by omega⟩) ∉ C)
    have hPre0 : ∀ v : Fin n, Pre v ⟨0, hl⟩ := fun v ↦
      ⟨fun _ ↦ v, rfl, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
    let K : Set (Fin N) :=
      {x | x = s0 ∨
        (∃ (v : Fin n) (i : Fin l), x = inV v i ∧ Pre v i) ∨
        (∃ (v : Fin n) (i : Fin l), x = outV v i ∧ Pre v i ∧ (v, i) ∉ C)}
    have hs0 : s0 ∈ K := Or.inl rfl
    have ht1 : t1 ∉ K := by
      rintro (h | ⟨v, i, h, _⟩ | ⟨v, i, h, _⟩)
      · exact absurd (congrArg Fin.val h) (by dsimp [s0, t1]; omega)
      · exact hin_ne1 v i h.symm
      · exact hout_ne1 v i h.symm
    let E_K : Set (Fin N × Fin N) := {e | e.1 ∈ K ∧ e.2 ∉ K ∧ capFn e.1 e.2 = true}
    let f : Fin n × Fin l → Fin N × Fin N := fun p ↦ (inV p.1 p.2, outV p.1 p.2)
    have hsub : E_K ⊆ f '' C := by
      rintro ⟨p, q⟩ ⟨hpK, hqK, hcap⟩
      rcases (stCapMatrix_getD_iff G hl p q).mp hcap with
        ⟨hp0, v, hqv⟩ | ⟨v, i, hp, hq⟩ | ⟨v, w, i, j, hp, hq, hij, hvw⟩ | ⟨v, i, hp, hq, hil⟩
      · have hqe : q = inV v ⟨0, hl⟩ := Fin.ext hqv
        exact False.elim (hqK (Or.inr (Or.inl ⟨v, ⟨0, hl⟩, hqe, hPre0 v⟩)))
      · have hpe : p = inV v i := Fin.ext hp
        have hqe : q = outV v i := Fin.ext hq
        have hpre : Pre v i := by
          rcases hpK with h | ⟨v', i', hv', hpre'⟩ | ⟨v', i', hv', _⟩
          · exact False.elim (hin_ne0 v i (hpe.symm.trans h))
          · obtain ⟨rfl, rfl⟩ := hin_inj (hv'.symm.trans hpe); exact hpre'
          · exact False.elim (hin_ne_out v v' i i' (hpe.symm.trans hv'))
        have hvC : (v, i) ∈ C := by
          by_contra hvC
          exact hqK (Or.inr (Or.inr ⟨v, i, hqe, hpre, hvC⟩))
        exact ⟨(v, i), hvC, by simp [f, hpe, hqe]⟩
      · have hpe : p = outV v i := Fin.ext hp
        have hqe : q = inV w j := Fin.ext hq
        obtain ⟨hpre, hvC⟩ : Pre v i ∧ (v, i) ∉ C := by
          rcases hpK with h | ⟨v', i', hv', _⟩ | ⟨v', i', hv', h1, h2⟩
          · exact False.elim (hout_ne0 v i (hpe.symm.trans h))
          · exact False.elim (hin_ne_out v' v i' i (hv'.symm.trans hpe))
          · obtain ⟨rfl, rfl⟩ := hout_inj (hv'.symm.trans hpe); exact ⟨h1, h2⟩
        obtain ⟨u, hu_end, hu_adj, hu_avoid⟩ := hpre
        let u' : Fin (j.1 + 1) → Fin n := fun k ↦
          if hk : k.1 ≤ i.1 then u ⟨k.1, by omega⟩ else w
        have hpre_w : Pre w j := by
          refine ⟨u', ?_, fun k ↦ ?_, fun k ↦ ?_⟩
          · have hnot : ¬ j.1 ≤ i.1 := by omega
            simp [u', hnot]
          · by_cases hk : k.1 < i.1
            · simp only [u', show k.1 ≤ i.1 by omega, show k.1 + 1 ≤ i.1 by omega, ↓reduceDIte]
              exact hu_adj ⟨k.1, hk⟩
            · have hki : k.1 = i.1 := by omega
              simp only [u', show k.1 ≤ i.1 by omega, show ¬ k.1 + 1 ≤ i.1 by omega, ↓reduceDIte]
              rw [show (⟨k.1, by omega⟩ : Fin (i.1 + 1)) = ⟨i.1, Nat.lt_succ_self i.1⟩ from
                Fin.ext hki, hu_end]
              exact hvw
          · by_cases hk : k.1 < i.1
            · simp only [u', show k.1 ≤ i.1 by omega, ↓reduceDIte]
              exact hu_avoid ⟨k.1, hk⟩
            · have hki : k.1 = i.1 := by omega
              simp only [u', show k.1 ≤ i.1 by omega, ↓reduceDIte]
              rw [show (⟨k.1, by omega⟩ : Fin (i.1 + 1)) = ⟨i.1, Nat.lt_succ_self i.1⟩ from
                Fin.ext hki, hu_end, show (⟨k.1, by omega⟩ : Fin l) = i from Fin.ext hki]
              exact hvC
        exact False.elim (hqK (Or.inr (Or.inl ⟨w, j, hqe, hpre_w⟩)))
      · have hpe : p = outV v i := Fin.ext hp
        obtain ⟨⟨u, hu_end, hu_adj, hu_avoid⟩, hvC⟩ : Pre v i ∧ (v, i) ∉ C := by
          rcases hpK with h | ⟨v', i', hv', _⟩ | ⟨v', i', hv', h1, h2⟩
          · exact False.elim (hout_ne0 v i (hpe.symm.trans h))
          · exact False.elim (hin_ne_out v' v i' i (hv'.symm.trans hpe))
          · obtain ⟨rfl, rfl⟩ := hout_inj (hv'.symm.trans hpe); exact ⟨h1, h2⟩
        let seq : ℕ → Fin n := fun t ↦ if ht : t ≤ i.1 then u ⟨t, by omega⟩ else v
        have hseq : ∀ t, t + 1 < l → G.2.toDigraph.Adj (seq t) (seq (t + 1)) := fun t ht ↦ by
          rw [SimpleGraph.toDigraph_adj]
          simp only [seq, show t ≤ i.1 by omega, show t + 1 ≤ i.1 by omega, ↓reduceDIte]
          exact hu_adj ⟨t, by omega⟩
        obtain ⟨⟨x, j⟩, hjC, hjmem⟩ := hCcut (layeredWalkOfSeq hl seq hseq)
        have hxj : x = seq j.1 := (mem_layeredWalkOfSeq_vertices_iff hl seq hseq x j).mp hjmem
        subst hxj
        have hji : j.1 ≤ i.1 := by omega
        simp only [seq, hji, ↓reduceDIte] at hjC
        by_cases hjlt : j.1 < i.1
        · exact False.elim (hu_avoid ⟨j.1, hjlt⟩ (by simpa [Fin.ext_iff] using hjC))
        · have hij_val : j.1 = i.1 := by omega
          have h1 : (⟨j.1, by omega⟩ : Fin (i.1 + 1)) = ⟨i.1, Nat.lt_succ_self i.1⟩ :=
            Fin.ext hij_val
          have h2 : (u ⟨j.1, by omega⟩, j) = (v, i) :=
            Prod.ext (h1 ▸ hu_end) (Fin.ext hij_val)
          exact False.elim (hvC (h2 ▸ hjC))
    have hle := hM2 K hs0 ht1
    have hcard_le : unitSTCutCap capFn K ≤ C.ncard := by
      rw [unitSTCutCap_def]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite C))
    exact hle.trans (hcard_le.trans hCcard)
  · obtain ⟨K, hs0, ht1, rfl⟩ := hM1
    let C : Set (Fin n × Fin l) :=
      {p | (inV p.1 p.2 ∈ K ∧ outV p.1 p.2 ∉ K) ∨
        (p.2.1 = 0 ∧ inV p.1 p.2 ∉ K) ∨
        (p.2.1 + 1 = l ∧ outV p.1 p.2 ∈ K) ∨
        (outV p.1 p.2 ∈ K ∧ ∃ w : Fin n, G.2.Adj p.1 w ∧
          ∃ h : p.2.1 + 1 < l, inV w ⟨p.2.1 + 1, h⟩ ∉ K)}
    have hCcut : IsLayeredSTCut G.2.toDigraph l C := by
      rw [isLayeredSTCut_iff]
      intro w
      obtain ⟨v, hv_adj, -, hw_mem⟩ := bounded_walks_of_layered_walk w
      by_contra hnone
      push Not at hnone
      have hreach : ∀ t (ht : t < l), inV (v t) ⟨t, ht⟩ ∈ K ∧ outV (v t) ⟨t, ht⟩ ∈ K := by
        intro t; induction t with
        | zero =>
          intro ht
          have h0 : (v 0, ⟨0, ht⟩) ∉ C := fun hm ↦ hnone _ hm (hw_mem ⟨0, ht⟩)
          have hin : inV (v 0) ⟨0, ht⟩ ∈ K := by
            by_contra h; exact h0 (Or.inr (Or.inl ⟨rfl, h⟩))
          have hout : outV (v 0) ⟨0, ht⟩ ∈ K := by
            by_contra h; exact h0 (Or.inl ⟨hin, h⟩)
          exact ⟨hin, hout⟩
        | succ t ih =>
          intro ht
          have ht0 : t < l := by omega
          have hout_t : outV (v t) ⟨t, ht0⟩ ∈ K := (ih ht0).2
          have ht_nmem : (v t, ⟨t, ht0⟩) ∉ C := fun hm ↦ hnone _ hm (hw_mem ⟨t, ht0⟩)
          have hts_nmem : (v (t + 1), ⟨t + 1, ht⟩) ∉ C :=
            fun hm ↦ hnone _ hm (hw_mem ⟨t + 1, ht⟩)
          have hadj : G.2.Adj (v t) (v (t + 1)) :=
            (SimpleGraph.toDigraph_adj G.2 _ _).mp (hv_adj t ht)
          have hin : inV (v (t + 1)) ⟨t + 1, ht⟩ ∈ K := by
            by_contra h; exact ht_nmem (Or.inr (Or.inr (Or.inr ⟨hout_t, v (t + 1), hadj, ht, h⟩)))
          have hout : outV (v (t + 1)) ⟨t + 1, ht⟩ ∈ K := by
            by_contra h; exact hts_nmem (Or.inl ⟨hin, h⟩)
          exact ⟨hin, hout⟩
      have hl1 : l - 1 < l := by omega
      exact hnone (v (l - 1), ⟨l - 1, hl1⟩)
        (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, (hreach (l - 1) hl1).2⟩)))
        (hw_mem ⟨l - 1, hl1⟩)
    have hst_le : stCutNum G.2.toDigraph l ≤ C.ncard :=
      (stCutNum_le_iff G.2.toDigraph hl C.ncard).mpr ⟨C, Set.toFinite _, le_rfl, hCcut⟩
    let E_K : Set (Fin N × Fin N) := {e | e.1 ∈ K ∧ e.2 ∉ K ∧ capFn e.1 e.2 = true}
    have hC_le : C.ncard ≤ unitSTCutCap capFn K := by
      by_cases hn0 : n = 0
      · have hCe : C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p _ ↦
          Fin.elim0 (hn0 ▸ p.1)
        rw [hCe, Set.ncard_empty]; exact Nat.zero_le _
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        let decV : ℕ → Fin n × Fin l := fun x ↦
          let k := (x - 2) / 2
          if hk : k < l * n then
            (⟨k % n, Nat.mod_lt _ hn_pos⟩, ⟨k / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩)
          else (⟨0, hn_pos⟩, ⟨0, hl⟩)
        have hdec_in : ∀ (v : Fin n) (i : Fin l), decV (inV v i).1 = (v, i) := fun v i ↦ by
          have dm := div_mod_inOut (i := i.1) v.2
          have hlt : i.1 * n + v.1 < l * n := calc
            i.1 * n + v.1 < i.1 * n + n := Nat.add_lt_add_left v.2 _
            _ = (i.1 + 1) * n := (Nat.succ_mul i.1 n).symm
            _ ≤ l * n := Nat.mul_le_mul_right n i.2
          dsimp only [decV, inV]
          rw [dm.2.1, dite_eq_left hlt]
          exact Prod.ext (Fin.ext dm.2.2.2.2.2) (Fin.ext dm.2.2.2.2.1)
        have hdec_out : ∀ (v : Fin n) (i : Fin l), decV (outV v i).1 = (v, i) := fun v i ↦ by
          have dm := div_mod_inOut (i := i.1) v.2
          have hlt : i.1 * n + v.1 < l * n := calc
            i.1 * n + v.1 < i.1 * n + n := Nat.add_lt_add_left v.2 _
            _ = (i.1 + 1) * n := (Nat.succ_mul i.1 n).symm
            _ ≤ l * n := Nat.mul_le_mul_right n i.2
          dsimp only [decV, outV]
          rw [dm.2.2.2.1, dite_eq_left hlt]
          exact Prod.ext (Fin.ext dm.2.2.2.2.2) (Fin.ext dm.2.2.2.2.1)
        let g : Fin N × Fin N → Fin n × Fin l := fun e ↦
          if e.1.1 = 0 then decV e.2.1 else decV e.1.1
        have hsub : C ⊆ g '' E_K := by
          rintro ⟨v, i⟩ (⟨h1, h2⟩ | ⟨hi0, hin⟩ | ⟨hil, hout⟩ | ⟨hout, w, hvw, hlt, hin⟩)
          · refine ⟨(inV v i, outV v i), ⟨h1, h2, (stCapMatrix_getD_iff G hl _ _).mpr
              (Or.inr (Or.inl ⟨v, i, rfl, rfl⟩))⟩, ?_⟩
            have hne : (inV v i).1 ≠ 0 := by dsimp [inV]; omega
            dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, hdec_in]
          · refine ⟨(s0, inV v i), ⟨hs0, hin, (stCapMatrix_getD_iff G hl _ _).mpr
              (Or.inl ⟨rfl, v, by dsimp [inV]; rw [hi0, zero_mul]⟩)⟩, ?_⟩
            dsimp only [g, s0]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hdec_in]
          · refine ⟨(outV v i, t1), ⟨hout, ht1, (stCapMatrix_getD_iff G hl _ _).mpr
              (Or.inr (Or.inr (Or.inr ⟨v, i, rfl, rfl, hil⟩)))⟩, ?_⟩
            have hne : (outV v i).1 ≠ 0 := by dsimp [outV]; omega
            dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, hdec_out]
          · refine ⟨(outV v i, inV w ⟨i.1 + 1, hlt⟩), ⟨hout, hin,
              (stCapMatrix_getD_iff G hl _ _).mpr
                (Or.inr (Or.inr (Or.inl ⟨v, w, i, ⟨i.1 + 1, hlt⟩, rfl, rfl, rfl, hvw⟩)))⟩, ?_⟩
            have hne : (outV v i).1 ≠ 0 := by dsimp [outV]; omega
            dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, hdec_out]
        rw [unitSTCutCap_def]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    exact hst_le.trans hC_le

/-- **Proposition 5.12 (algorithmic part)**: there is a deterministic polynomial-time algorithm
computing `ca(G, l)` for every finite simple graph `G` and time limit `l ≥ 1`. -/
theorem exists_polyTime_stCutNum :
    ∃ alg : SimpleGraph.FinGraph × ℕ → ℕ,
      ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit alg ∧
      ∀ (G : SimpleGraph.FinGraph) (l : ℕ), 1 ≤ l →
        alg (G, l) = stCutNum G.2.toDigraph l := by
  obtain ⟨flowAlg, hflow_poly, hflow_spec⟩ := exists_polyTime_unitMaxFlow_minCut
  let alg : SimpleGraph.FinGraph × ℕ → ℕ :=
    fun x ↦ flowAlg (2 + 2 * x.2 * x.1.1, stCapMatrix x.1 x.2)
  have halg_poly :
      ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
        unaryUnit alg := by
    let enc := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
    have hn : ComputableInPolyTime enc unaryUnit (fun x : SimpleGraph.FinGraph × ℕ ↦ x.1.1) :=
      pfst.comp polyTime_finGraph_n
    have hl : ComputableInPolyTime enc unaryUnit (fun x : SimpleGraph.FinGraph × ℕ ↦ x.2) := psnd
    have hN := padd (pconst 2) (pmul (pmul (pconst 2) hl) hn)
    exact (hN.prodMk polyTime_stCapMatrix).comp hflow_poly
  refine ⟨alg, halg_poly, fun G l hl ↦ ?_⟩
  obtain ⟨hflow1, hflow2⟩ := (hflow_spec (2 + 2 * l * G.1) (stCapMatrix G l) (by omega)).2
  exact stCut_minCut_eq_stCutNum G hl hflow1 hflow2

/-- **Proposition 5.12 (decision problem in P)**: `stCutLanguage` (`1 ≤ l ∧ ca(G, l) ≤ k`)
belongs to `P` under `encodeBoundedHunting`. -/
theorem stCutLanguage_inP : InP encodeBoundedHunting stCutLanguage := by
  obtain ⟨alg, halg_poly, halg_spec⟩ := exists_polyTime_stCutNum
  have hfst : ComputableInPolyTime encodeBoundedHunting
      (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) Prod.fst :=
    polyTime_comp_encode encodeBoundedHunting_def pfst
  have hsnd : ComputableInPolyTime encodeBoundedHunting unaryUnit Prod.snd :=
    polyTime_comp_encode encodeBoundedHunting_def psnd
  refine inP_iff.mpr ⟨fun I ↦ decide (1 ≤ I.1.2) && decide (alg I.1 ≤ I.2), fun I ↦ ?_,
    (ple (pconst 1) (hfst.comp psnd)).and (ple (hfst.comp halg_poly) hsnd)⟩
  simp only [mem_stCutLanguage_iff, Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr_right fun hl ↦ by rw [halg_spec I.1.1 I.1.2 hl]

end LayeredSTCutAlgorithm

end Papers.arxiv_2502_15982
