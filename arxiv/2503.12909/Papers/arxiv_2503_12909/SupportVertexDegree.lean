module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12909.SigmaSwitching

/-!
# Maximum-Degree Adjacency and Support-Vertex Degree Bounds for Extremal $\sigma$-Graphs

This module formalizes under standard Lean axioms the structural intermediate lemmas characterizing
connected graphs with a prescribed number of pendant vertices ($1 \le p \le |V| - 3$) that maximize
$\sigma$-irregularity:
1. Deleting an edge between two vertices of degree $\ge 3$ disjoint from a maximum-degree vertex
   preserves connectivity (`delEdge_connected_of_nonadj_vDelta`).
2. Any maximum-degree vertex maximizing `fZ G` is adjacent to every non-leaf vertex other than
   itself (`adj_vDelta_of_nonLeaf`).
3. Every support vertex adjacent to a pendant vertex has degree at least `3`
   (`three_le_degree_of_adj_leaf`).

## Main declarations

- `delEdge_connected_of_nonadj_vDelta`: non-bridge property of edges between vertices of degree
  `≥ 3` avoiding a maximum-degree vertex in a $\sigma$-extremal graph.
- `adj_vDelta_of_nonLeaf`: universal adjacency of an `fZ`-maximal maximum-degree vertex to all
  other non-leaf vertices.
- `three_le_degree_of_adj_leaf`: every support vertex adjacent to a leaf in a $\sigma$-extremal
  connected graph with `1 ≤ p ≤ |V| - 3` leaves has degree `≥ 3`.

## Source correspondence

Supports Lemma 2.3 (`\label{le2.1}`, `main.tex` L145–147, Yang & Deng) of
`main.tex`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2503_12909

private lemma delEdge_comm {V : Type*} (H : SimpleGraph V) (a b : V) :
    delEdge H a b = delEdge H b a := by
  ext u v; simp only [delEdge_adj]; tauto

/-- In a connected graph `G` on `≥ 4` vertices maximizing `SimpleGraph.sigmaIrregularity` for its
leaf count, deleting any edge `{x, w}` between two vertices of degree `≥ 3` distinct from a
maximum-degree vertex `vΔ` preserves connectivity. -/
theorem delEdge_connected_of_nonadj_vDelta {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 4 ≤ Fintype.card V)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → H.leafFinset.card = G.leafFinset.card →
      H.sigmaIrregularity ≤ G.sigmaIrregularity)
    {vΔ x w : V} (hvΔ : G.degree vΔ = G.maxDegree)
    (hxw : G.Adj x w) (hx : 3 ≤ G.degree x) (hw : 3 ≤ G.degree w)
    (hxv : x ≠ vΔ) (hwv : w ≠ vΔ) :
    (delEdge G x w).Connected := by
  classical
  by_contra hnotconn
  have hnot_rw : ¬ (delEdge G x w).Reachable x w := fun hr ↦ hnotconn <| by
    have : Nonempty V := ⟨vΔ⟩
    refine ⟨fun p q ↦ ?_⟩
    obtain ⟨γ⟩ := hconn.preconnected p q
    induction γ with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases hp : (a = x ∧ b = w) ∨ (a = w ∧ b = x)
      · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hr, hr.symm]
      · exact SimpleGraph.Adj.reachable ((delEdge_adj G).mpr ⟨hab, hp⟩)
  have hrefute : ∀ (r₀ s₀ : V), G.Adj r₀ s₀ → 3 ≤ G.degree r₀ → 3 ≤ G.degree s₀ →
      r₀ ≠ vΔ → s₀ ≠ vΔ → ¬ (delEdge G r₀ s₀).Reachable r₀ s₀ →
      ¬ (delEdge G r₀ s₀).Reachable vΔ r₀ → False := by
    intro r₀ s₀ hrs hr3 _ hrv hsv hnrs hnvr
    let G₀ := delEdge G r₀ s₀
    let C : Finset V := Finset.univ.filter fun z ↦ G₀.Reachable r₀ z
    let M : Finset V := Finset.univ.filter fun z ↦ 2 ≤ G.degree z
    let CM : Finset V := C ∩ M
    let Δ : ℤ := G.maxDegree
    have hΔ_ge : 3 ≤ G.maxDegree := hr3.trans (G.degree_le_maxDegree r₀)
    have hf_vΔ : Δ ≤ fZ G vΔ := by
      have h := fZ_ge_degree_of_max G hvΔ; simpa [Δ, hvΔ] using h
    have hr_C : r₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
    have hr_CM : r₀ ∈ CM :=
      Finset.mem_inter.mpr ⟨hr_C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    have hv_not_C : vΔ ∉ C := fun h ↦ hnvr (Finset.mem_filter.mp h).2.symm
    have hs_not_C : s₀ ∉ C := fun h ↦ hnrs (Finset.mem_filter.mp h).2
    have hcut : ∀ {u v : V}, u ∈ C → v ∉ C → G.Adj u v → u = r₀ ∧ v = s₀ := by
      intro u v hu hv huv
      by_cases hp : (u = r₀ ∧ v = s₀) ∨ (u = s₀ ∧ v = r₀)
      · rcases hp with h1 | ⟨rfl, _⟩; exacts [h1, absurd hu hs_not_C]
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hu).2.trans
            (SimpleGraph.Adj.reachable ((delEdge_adj G).mpr ⟨huv, hp⟩))⟩) hv
    have hf_ub : ∀ z ∈ CM, fZ G z ≤ -Δ - (Δ - (G.degree z : ℤ)) ^ 2 := fun z hz ↦ by
      have hzC : z ∈ C := (Finset.mem_inter.mp hz).1
      have hzM : 2 ≤ G.degree z := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
      have hzv : z ≠ vΔ := fun h ↦ hv_not_C (h ▸ hzC)
      have hnadj : ¬ G.Adj vΔ z := fun hadj ↦ hsv (hcut hzC hv_not_C hadj.symm).2.symm
      have hqz := qz_le_zero_of_nonLeaf hconn hmax (by omega : 2 ≤ G.degree vΔ) hzM hzv.symm hnadj
      rw [QZ_def, hvΔ] at hqz; linarith
    have hcard_pos : 1 ≤ CM.card := Finset.one_le_card.mpr ⟨r₀, hr_CM⟩
    rcases eq_or_lt_of_le hcard_pos with hcard1 | hcard2
    · have honly : ∀ y ∈ CM, y = r₀ := fun y hy ↦
        Finset.card_le_one.mp hcard1.symm.le y hy r₀ hr_CM
      have hs_mem : s₀ ∈ G.neighborFinset r₀ := (G.mem_neighborFinset r₀ s₀).mpr hrs
      have hleaf_rest : ∀ y ∈ (G.neighborFinset r₀).erase s₀, G.degree y = 1 := fun y hy ↦ by
        have hys : y ≠ s₀ := (Finset.mem_erase.mp hy).1
        have hry : G.Adj r₀ y := (G.mem_neighborFinset r₀ y).mp (Finset.mem_of_mem_erase hy)
        have hyC : y ∈ C := by by_contra hy_not; exact hys (hcut hr_C hy_not hry).2
        have hy_not_M : y ∉ M := fun hyM ↦
          G.ne_of_adj hry (honly y (Finset.mem_inter.mpr ⟨hyC, hyM⟩)).symm
        have hy_lt : ¬ (2 ≤ G.degree y) := fun h ↦
          hy_not_M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hy_ge : 1 ≤ G.degree y := one_le_degree_of_connected hconn (by omega) y
        omega
      have hfr₀ : fZ G r₀ = (2 * ((G.degree r₀ : ℤ) - (G.degree s₀ : ℤ)) + 1) +
          ((G.degree r₀ : ℤ) - 1) * (2 * (G.degree r₀ : ℤ) - 1) := by
        rw [fZ_def, ← Finset.add_sum_erase _ _ hs_mem]
        have hsum : ∑ z ∈ (G.neighborFinset r₀).erase s₀,
            (2 * ((G.degree r₀ : ℤ) - (G.degree z : ℤ)) + 1) =
            ∑ _z ∈ (G.neighborFinset r₀).erase s₀, (2 * (G.degree r₀ : ℤ) - 1) :=
          Finset.sum_congr rfl fun y hy ↦ by rw [hleaf_rest y hy]; ring
        have hcard_er : (((G.neighborFinset r₀).erase s₀).card : ℤ) = (G.degree r₀ : ℤ) - 1 := by
          have hc := Finset.card_erase_of_mem hs_mem
          rw [G.card_neighborFinset_eq_degree] at hc; omega
        rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard_er]
      have hub₀ := hf_ub r₀ hr_CM
      have hds_le : (G.degree s₀ : ℤ) ≤ Δ := Nat.cast_le.mpr (G.degree_le_maxDegree s₀)
      have hdr_ge : (3 : ℤ) ≤ G.degree r₀ := Nat.cast_le.mpr hr3
      nlinarith [sq_nonneg (2 * (Δ - (G.degree r₀ : ℤ)) - 1)]
    · have hub_sum : ∑ z ∈ CM, fZ G z ≤ -2 * Δ := by
        calc ∑ z ∈ CM, fZ G z ≤ ∑ _z ∈ CM, (-Δ) :=
              Finset.sum_le_sum fun z hz ↦ by nlinarith [hf_ub z hz, sq_nonneg (Δ - G.degree z)]
          _ = -(CM.card : ℤ) * Δ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ -2 * Δ := by
              have hc2 : (2 : ℤ) ≤ CM.card := Nat.cast_le.mpr hcard2
              have hΔ0 : (0 : ℤ) ≤ Δ := by positivity
              nlinarith
      have hsplit : ∑ z ∈ CM, fZ G z =
          (∑ z ∈ CM, ∑ y ∈ G.neighborFinset z ∩ CM,
            (2 * ((G.degree z : ℤ) - (G.degree y : ℤ)) + 1)) +
          (∑ z ∈ CM, ∑ y ∈ G.neighborFinset z \ CM,
            (2 * ((G.degree z : ℤ) - (G.degree y : ℤ)) + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hdisj : Disjoint (G.neighborFinset z ∩ CM) (G.neighborFinset z \ CM) :=
          Finset.disjoint_left.mpr fun _ h1 h2 ↦
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hunion : (G.neighborFinset z ∩ CM) ∪ (G.neighborFinset z \ CM) =
            G.neighborFinset z := by
          ext y
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hy : y ∈ CM <;> simp [hy]
        rw [fZ_def, ← Finset.sum_union hdisj, hunion]
      have hS1_nn : 0 ≤ ∑ z ∈ CM, ∑ y ∈ G.neighborFinset z ∩ CM,
          (2 * ((G.degree z : ℤ) - (G.degree y : ℤ)) + 1) := by
        let term : V → V → ℤ := fun z y ↦
          if G.Adj z y then 2 * ((G.degree z : ℤ) - (G.degree y : ℤ)) + 1 else 0
        have hrew : ∑ z ∈ CM, ∑ y ∈ G.neighborFinset z ∩ CM,
            (2 * ((G.degree z : ℤ) - (G.degree y : ℤ)) + 1) =
            ∑ z ∈ CM, ∑ y ∈ CM, term z y :=
          Finset.sum_congr rfl fun z _ ↦ by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext y; simp [Finset.mem_inter, G.mem_neighborFinset, and_comm]
        rw [hrew]
        have hflip : ∑ z ∈ CM, ∑ y ∈ CM, term z y = ∑ z ∈ CM, ∑ y ∈ CM, term y z :=
          Finset.sum_comm
        have h2nn : 0 ≤ ∑ z ∈ CM, ∑ y ∈ CM, (term z y + term y z) :=
          Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun y _ ↦ by
            dsimp [term]
            by_cases hzy : G.Adj z y
            · simp [hzy, hzy.symm]; omega
            · have hyz : ¬ G.Adj y z := fun h ↦ hzy h.symm
              simp [hzy, hyz]
        have hadd : ∑ z ∈ CM, ∑ y ∈ CM, (term z y + term y z) =
            2 * ∑ z ∈ CM, ∑ y ∈ CM, term z y := by
          simp_rw [Finset.sum_add_distrib]; linarith [hflip]
        linarith
      let g : V → ℤ := fun z ↦
        ∑ y ∈ G.neighborFinset z \ CM, (2 * ((G.degree z : ℤ) - (G.degree y : ℤ)) + 1)
      have hg_other : ∀ z ∈ CM.erase r₀, 0 ≤ g z := fun z hz ↦ by
        have hzr : z ≠ r₀ := (Finset.mem_erase.mp hz).1
        have hzCM : z ∈ CM := (Finset.mem_erase.mp hz).2
        have hzC : z ∈ C := (Finset.mem_inter.mp hzCM).1
        have hzM : 2 ≤ G.degree z := (Finset.mem_filter.mp (Finset.mem_inter.mp hzCM).2).2
        refine Finset.sum_nonneg fun y hy ↦ ?_
        have hzy : G.Adj z y := (G.mem_neighborFinset z y).mp (Finset.mem_sdiff.mp hy).1
        have hy_not_CM : y ∉ CM := (Finset.mem_sdiff.mp hy).2
        have hyC : y ∈ C := by by_contra hy_not; exact hzr (hcut hzC hy_not hzy).1
        have hy_not_M : ¬ (2 ≤ G.degree y) := fun h ↦
          hy_not_CM (Finset.mem_inter.mpr ⟨hyC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
        have hy1 : 1 ≤ G.degree y := one_le_degree_of_connected hconn (by omega) y
        omega
      have hgr₀ : 7 - 2 * Δ ≤ g r₀ := by
        have hs_sdiff : s₀ ∈ G.neighborFinset r₀ \ CM :=
          Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset r₀ s₀).mpr hrs,
            fun h ↦ hs_not_C (Finset.mem_inter.mp h).1⟩
        dsimp [g]
        rw [← Finset.add_sum_erase _ _ hs_sdiff]
        have hrest_nn : 0 ≤ ∑ y ∈ (G.neighborFinset r₀ \ CM).erase s₀,
            (2 * ((G.degree r₀ : ℤ) - (G.degree y : ℤ)) + 1) :=
          Finset.sum_nonneg fun y hy ↦ by
            have hys : y ≠ s₀ := (Finset.mem_erase.mp hy).1
            have hy_sd := (Finset.mem_erase.mp hy).2
            have hry : G.Adj r₀ y := (G.mem_neighborFinset r₀ y).mp (Finset.mem_sdiff.mp hy_sd).1
            have hy_not_CM : y ∉ CM := (Finset.mem_sdiff.mp hy_sd).2
            have hyC : y ∈ C := by by_contra hy_not; exact hys (hcut hr_C hy_not hry).2
            have hy_not_M : ¬ (2 ≤ G.degree y) := fun h ↦
              hy_not_CM (Finset.mem_inter.mpr ⟨hyC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
            have hy1 : 1 ≤ G.degree y := one_le_degree_of_connected hconn (by omega) y
            omega
        have hds_le : (G.degree s₀ : ℤ) ≤ Δ := Nat.cast_le.mpr (G.degree_le_maxDegree s₀)
        have hdr_ge : (3 : ℤ) ≤ G.degree r₀ := Nat.cast_le.mpr hr3
        linarith
      have hS2 : 7 - 2 * Δ ≤ ∑ z ∈ CM, g z := by
        rw [← Finset.add_sum_erase _ _ hr_CM]
        linarith [hgr₀, Finset.sum_nonneg hg_other]
      linarith [hub_sum, hsplit, hS1_nn, hS2]
  by_cases hvx : (delEdge G x w).Reachable vΔ x
  · have hnvw : ¬ (delEdge G w x).Reachable vΔ w := by
      rw [← delEdge_comm G x w]; exact fun hvw ↦ hnot_rw (hvx.symm.trans hvw)
    have hnot_wx : ¬ (delEdge G w x).Reachable w x := by
      rw [← delEdge_comm G x w]; exact fun h ↦ hnot_rw h.symm
    exact hrefute w x hxw.symm hw hx hwv hxv hnot_wx hnvw
  · exact hrefute x w hxw hx hw hxv hwv hnot_rw hvx

/-- **Step 1**: in a connected graph `G` on `≥ 4` vertices maximizing
`SimpleGraph.sigmaIrregularity` for its leaf count, any vertex `vΔ` maximizing `fZ G` among
maximum-degree vertices is adjacent to every non-leaf vertex `w ≠ vΔ`. -/
theorem adj_vDelta_of_nonLeaf {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 4 ≤ Fintype.card V)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → H.leafFinset.card = G.leafFinset.card →
      H.sigmaIrregularity ≤ G.sigmaIrregularity)
    {vΔ : V} (hvΔ_deg : G.degree vΔ = G.maxDegree) (hvΔ_ge2 : 2 ≤ G.maxDegree)
    (hvΔ_fZ : ∀ v : V, G.degree v = G.maxDegree → fZ G v ≤ fZ G vΔ)
    {w : V} (hw_deg : 2 ≤ G.degree w) (hw_ne : w ≠ vΔ) :
    G.Adj vΔ w := by
  classical
  by_contra hnadj_vw
  let Δ : ℤ := G.maxDegree
  have hf_vΔ : Δ ≤ fZ G vΔ := by
    have h := fZ_ge_degree_of_max G hvΔ_deg; simpa [Δ, hvΔ_deg] using h
  have hqz_vw : fZ G vΔ + fZ G w + (Δ - (G.degree w : ℤ)) ^ 2 ≤ 0 := by
    have h := qz_le_zero_of_nonLeaf hconn hmax (hvΔ_deg ▸ hvΔ_ge2) hw_deg hw_ne.symm hnadj_vw
    simpa [QZ_def, Δ, hvΔ_deg] using h
  have hw_ge3 : 3 ≤ G.degree w := by
    by_contra hw_lt3
    have hw2 : G.degree w = 2 := by omega
    have hfw_lb : 10 - 4 * Δ ≤ fZ G w := by
      rw [fZ_def]
      calc 10 - 4 * Δ = ∑ _z ∈ G.neighborFinset w, (5 - 2 * Δ) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hw2, nsmul_eq_mul]; ring
        _ ≤ ∑ z ∈ G.neighborFinset w, (2 * ((G.degree w : ℤ) - (G.degree z : ℤ)) + 1) :=
            Finset.sum_le_sum fun z _ ↦ by
              have hdz : (G.degree z : ℤ) ≤ Δ := Nat.cast_le.mpr (G.degree_le_maxDegree z)
              rw [hw2]; push_cast; linarith
    have hdw_cast : (G.degree w : ℤ) = 2 := by exact_mod_cast hw2
    rw [hdw_cast] at hqz_vw
    nlinarith [sq_nonneg (2 * Δ - 7)]
  have hnbw_ne : (G.neighborFinset w).Nonempty :=
    Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega)
  obtain ⟨x, hx_mem, hx_max⟩ :=
    Finset.exists_max_image (G.neighborFinset w) (fun v ↦ G.degree v) hnbw_ne
  have hxw : G.Adj x w := ((G.mem_neighborFinset w x).mp hx_mem).symm
  have hxw_lt : G.degree w < G.degree x := by
    by_contra hle; push Not at hle
    have hfw_pos : (0 : ℤ) < fZ G w := by
      rw [fZ_def]
      calc (0 : ℤ) < (G.degree w : ℤ) := by omega
        _ = ∑ _z ∈ G.neighborFinset w, (1 : ℤ) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
        _ ≤ ∑ z ∈ G.neighborFinset w, (2 * ((G.degree w : ℤ) - (G.degree z : ℤ)) + 1) :=
            Finset.sum_le_sum fun z hz ↦ by have := hx_max z hz; omega
    have hΔ_pos : (0 : ℤ) < Δ := by omega
    nlinarith [sq_nonneg (Δ - (G.degree w : ℤ))]
  have hx_ge4 : 4 ≤ G.degree x := by omega
  have hx_ne_vΔ : x ≠ vΔ := fun h ↦ hnadj_vw (h ▸ hxw)
  have hconn₀ : (delEdge G x w).Connected :=
    delEdge_connected_of_nonadj_vDelta hconn hcard hmax hvΔ_deg hxw (by omega) hw_ge3
      hx_ne_vΔ hw_ne
  have hdel := two_mul_deg_le_qz_of_delEdge_connected hmax hxw (by omega) hw_ge3 hconn₀
  rw [QZ_def] at hdel
  have hdx_le_Δ : (G.degree x : ℤ) ≤ Δ := Nat.cast_le.mpr (G.degree_le_maxDegree x)
  have hdw_lt_dx : (G.degree w : ℤ) < (G.degree x : ℤ) := Nat.cast_lt.mpr hxw_lt
  have hfx_gt : fZ G vΔ < fZ G x := by
    have hprod : 0 ≤ (Δ - (G.degree x : ℤ)) * (Δ + (G.degree x : ℤ) - 2 * (G.degree w : ℤ)) :=
      mul_nonneg (by linarith) (by linarith)
    have hdw3 : (3 : ℤ) ≤ G.degree w := Nat.cast_le.mpr hw_ge3
    nlinarith
  have hx_lt_max : G.degree x < G.maxDegree := by
    by_contra hge
    have heq : G.degree x = G.maxDegree := le_antisymm (G.degree_le_maxDegree x) (by omega)
    linarith [hvΔ_fZ x heq]
  have hdx_lt_Δ : (G.degree x : ℤ) < Δ := Nat.cast_lt.mpr hx_lt_max
  have hadj_vx : G.Adj vΔ x := by
    by_contra hnadj_vx
    have hqz_vx := qz_le_zero_of_nonLeaf hconn hmax (hvΔ_deg ▸ hvΔ_ge2) (by omega)
      hx_ne_vΔ.symm hnadj_vx
    rw [QZ_def] at hqz_vx
    have hΔ_pos : (0 : ℤ) < Δ := by omega
    nlinarith [sq_nonneg ((G.degree vΔ : ℤ) - (G.degree x : ℤ))]
  let C : Finset V := G.neighborFinset vΔ ∩ G.neighborFinset x
  let A : Finset V := ((G.neighborFinset vΔ).erase x) \ C
  let B : Finset V := ((G.neighborFinset x).erase vΔ) \ C
  have hsub_C_v : C ⊆ (G.neighborFinset vΔ).erase x := fun z hz ↦
    Finset.mem_erase.mpr ⟨G.ne_of_adj ((G.mem_neighborFinset x z).mp
      (Finset.mem_inter.mp hz).2) |>.symm, (Finset.mem_inter.mp hz).1⟩
  have hsub_C_x : C ⊆ (G.neighborFinset x).erase vΔ := fun z hz ↦
    Finset.mem_erase.mpr ⟨G.ne_of_adj ((G.mem_neighborFinset vΔ z).mp
      (Finset.mem_inter.mp hz).1) |>.symm, (Finset.mem_inter.mp hz).2⟩
  have hcard_CA : C.card + A.card = G.maxDegree - 1 := by
    rw [(add_comm C.card A.card).trans (Finset.card_sdiff_add_card_eq_card hsub_C_v),
      Finset.card_erase_of_mem ((G.mem_neighborFinset vΔ x).mpr hadj_vx),
      G.card_neighborFinset_eq_degree, hvΔ_deg]
  have hcard_CB : C.card + B.card = G.degree x - 1 := by
    rw [(add_comm C.card B.card).trans (Finset.card_sdiff_add_card_eq_card hsub_C_x),
      Finset.card_erase_of_mem ((G.mem_neighborFinset x vΔ).mpr hadj_vx.symm),
      G.card_neighborFinset_eq_degree]
  have hB_lt_A : B.card < A.card := by omega
  have hw_in_B : w ∈ B := Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨hw_ne, (G.mem_neighborFinset x w).mpr hxw⟩,
      fun h ↦ hnadj_vw ((G.mem_neighborFinset vΔ w).mp (Finset.mem_inter.mp h).1)⟩
  obtain ⟨b₀, hb₀_mem, hb₀_min⟩ :=
    Finset.exists_min_image B (fun v ↦ G.degree v) ⟨w, hw_in_B⟩
  have hb₀_er := (Finset.mem_sdiff.mp hb₀_mem).1
  have hb₀_not_C := (Finset.mem_sdiff.mp hb₀_mem).2
  have hb₀_ne_v : b₀ ≠ vΔ := (Finset.mem_erase.mp hb₀_er).1
  have hxb₀ : G.Adj x b₀ := (G.mem_neighborFinset x b₀).mp (Finset.mem_erase.mp hb₀_er).2
  have hnvb₀ : ¬ G.Adj vΔ b₀ := fun h ↦ hb₀_not_C (Finset.mem_inter.mpr
    ⟨(G.mem_neighborFinset vΔ b₀).mpr h, (G.mem_neighborFinset x b₀).mpr hxb₀⟩)
  have hb₀_le_w : G.degree b₀ ≤ G.degree w := hb₀_min w hw_in_B
  have ha_le_b₀ : ∀ a ∈ A, G.degree a ≤ G.degree b₀ := fun a ha ↦ by
    have ha_er := (Finset.mem_sdiff.mp ha).1
    have ha_not_C := (Finset.mem_sdiff.mp ha).2
    have ha_ne_x : a ≠ x := (Finset.mem_erase.mp ha_er).1
    have hva : G.Adj vΔ a := (G.mem_neighborFinset vΔ a).mp (Finset.mem_erase.mp ha_er).2
    have hnxa : ¬ G.Adj x a := fun h ↦ ha_not_C (Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset vΔ a).mpr hva, (G.mem_neighborFinset x a).mpr h⟩)
    have hsw := twoSwitch_mul_le_zero hconn hmax hadj_vx hxb₀ hb₀_ne_v hnvb₀ hva ha_ne_x hnxa
    rw [hvΔ_deg] at hsw
    have hpos : (0 : ℤ) < Δ - (G.degree x : ℤ) := by linarith
    have hle : (G.degree a : ℤ) - (G.degree b₀ : ℤ) ≤ 0 := by nlinarith
    omega
  have hfx_split : fZ G x = (2 * ((G.degree x : ℤ) - Δ) + 1) +
      (∑ z ∈ C, (2 * ((G.degree x : ℤ) - (G.degree z : ℤ)) + 1)) +
      (∑ b ∈ B, (2 * ((G.degree x : ℤ) - (G.degree b : ℤ)) + 1)) := by
    rw [fZ_def, ← Finset.add_sum_erase _ _ ((G.mem_neighborFinset x vΔ).mpr hadj_vx.symm),
      ← Finset.sum_sdiff hsub_C_x, hvΔ_deg]
    dsimp [Δ, B]; ring
  have hfv_split : fZ G vΔ = (2 * (Δ - (G.degree x : ℤ)) + 1) +
      (∑ z ∈ C, (2 * (Δ - (G.degree z : ℤ)) + 1)) +
      (∑ a ∈ A, (2 * (Δ - (G.degree a : ℤ)) + 1)) := by
    rw [fZ_def, ← Finset.add_sum_erase _ _ ((G.mem_neighborFinset vΔ x).mpr hadj_vx),
      ← Finset.sum_sdiff hsub_C_v, hvΔ_deg]
    dsimp [Δ, A]; ring
  have hC_le : ∑ z ∈ C, (2 * ((G.degree x : ℤ) - (G.degree z : ℤ)) + 1) ≤
      ∑ z ∈ C, (2 * (Δ - (G.degree z : ℤ)) + 1) :=
    Finset.sum_le_sum fun _ _ ↦ by linarith
  have hB_ub : ∑ b ∈ B, (2 * ((G.degree x : ℤ) - (G.degree b : ℤ)) + 1) ≤
      (B.card : ℤ) * (2 * ((G.degree x : ℤ) - (G.degree b₀ : ℤ)) + 1) := by
    calc ∑ b ∈ B, (2 * ((G.degree x : ℤ) - (G.degree b : ℤ)) + 1)
        ≤ ∑ _b ∈ B, (2 * ((G.degree x : ℤ) - (G.degree b₀ : ℤ)) + 1) :=
          Finset.sum_le_sum fun b hb ↦ by have := hb₀_min b hb; omega
      _ = (B.card : ℤ) * (2 * ((G.degree x : ℤ) - (G.degree b₀ : ℤ)) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hA_lb : (A.card : ℤ) * (2 * (Δ - (G.degree b₀ : ℤ)) + 1) ≤
      ∑ a ∈ A, (2 * (Δ - (G.degree a : ℤ)) + 1) := by
    calc (A.card : ℤ) * (2 * (Δ - (G.degree b₀ : ℤ)) + 1)
        = ∑ _a ∈ A, (2 * (Δ - (G.degree b₀ : ℤ)) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ A, (2 * (Δ - (G.degree a : ℤ)) + 1) :=
          Finset.sum_le_sum fun a ha ↦ by
            have : (G.degree a : ℤ) ≤ (G.degree b₀ : ℤ) := Nat.cast_le.mpr (ha_le_b₀ a ha)
            linarith
  have hBA_le : (B.card : ℤ) * (2 * ((G.degree x : ℤ) - (G.degree b₀ : ℤ)) + 1) ≤
      (A.card : ℤ) * (2 * (Δ - (G.degree b₀ : ℤ)) + 1) := by
    have hcard_le : (B.card : ℤ) ≤ (A.card : ℤ) := Nat.cast_le.mpr hB_lt_A.le
    have hterm_pos : (0 : ℤ) ≤ 2 * ((G.degree x : ℤ) - (G.degree b₀ : ℤ)) + 1 := by omega
    have hB_nn : (0 : ℤ) ≤ B.card := Nat.cast_nonneg _
    nlinarith
  linarith

/-- **Step 2**: in a connected graph `G` with `1 ≤ p ≤ |V| - 3` leaves maximizing
`SimpleGraph.sigmaIrregularity` for its leaf count, every support vertex `z` adjacent to a leaf
has degree `≥ 3`. -/
theorem three_le_degree_of_adj_leaf {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hp_pos : 1 ≤ G.leafFinset.card)
    (hp_le : G.leafFinset.card ≤ Fintype.card V - 3)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → H.leafFinset.card = G.leafFinset.card →
      H.sigmaIrregularity ≤ G.sigmaIrregularity)
    {z ℓ : V} (hzℓ : G.Adj z ℓ) (hℓ : G.degree ℓ = 1) :
    3 ≤ G.degree z := by
  classical
  have hcard : 4 ≤ Fintype.card V := by omega
  have hncard3 : 3 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card]; omega
  have hleaf_ℓ : G.IsLeaf ℓ := G.isLeaf_iff_degree_eq_one.mpr hℓ
  have hz_ge2 : 2 ≤ G.degree z :=
    G.isNonLeaf_iff_two_le_degree.mp (hconn.isNonLeaf_of_adj_isLeaf hncard3 hzℓ hleaf_ℓ)
  by_contra hz_lt3
  have hz2 : G.degree z = 2 := by omega
  let M : Finset V := Finset.univ \ G.leafFinset
  have hmem_M : ∀ v : V, v ∈ M ↔ 2 ≤ G.degree v := fun v ↦ by
    simp only [M, Finset.mem_sdiff, Finset.mem_univ, true_and, SimpleGraph.mem_leafFinset,
      G.isLeaf_iff_degree_eq_one]
    have hv1 : 1 ≤ G.degree v := one_le_degree_of_connected hconn (by omega) v
    omega
  have hM_card : 3 ≤ M.card := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G.leafFinset)
    rw [Finset.card_univ] at hc; dsimp [M]; omega
  have hmax_ge2 : 2 ≤ G.maxDegree := hz_ge2.trans (G.degree_le_maxDegree z)
  let Smax : Finset V := Finset.univ.filter fun v ↦ G.degree v = G.maxDegree
  have hSmax_ne : Smax.Nonempty := by
    have : Nonempty V := ⟨z⟩
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm⟩⟩
  obtain ⟨vΔ, hvΔ_mem, hvΔ_fZ_raw⟩ := Finset.exists_max_image Smax (fZ G) hSmax_ne
  have hvΔ_deg : G.degree vΔ = G.maxDegree := (Finset.mem_filter.mp hvΔ_mem).2
  have hvΔ_fZ : ∀ v : V, G.degree v = G.maxDegree → fZ G v ≤ fZ G vΔ := fun v hv ↦
    hvΔ_fZ_raw v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  have hℓ_in_nb : ℓ ∈ G.neighborFinset z := (G.mem_neighborFinset z ℓ).mpr hzℓ
  have hcard_er : ((G.neighborFinset z).erase ℓ).card = 1 := by
    rw [Finset.card_erase_of_mem hℓ_in_nb, G.card_neighborFinset_eq_degree, hz2]
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard_er
  have ha_mem_er : a ∈ (G.neighborFinset z).erase ℓ := ha_eq ▸ Finset.mem_singleton_self a
  have ha_ne_ℓ : a ≠ ℓ := (Finset.mem_erase.mp ha_mem_er).1
  have hza : G.Adj z a := (G.mem_neighborFinset z a).mp (Finset.mem_erase.mp ha_mem_er).2
  have hz_nb_iff : ∀ w : V, G.Adj z w ↔ w = ℓ ∨ w = a := fun w ↦ by
    rw [← G.mem_neighborFinset]
    by_cases hwℓ : w = ℓ
    · rw [hwℓ]; simp [hℓ_in_nb]
    · refine ⟨fun hw ↦ Or.inr ?_, fun h ↦ ?_⟩
      · have hwe : w ∈ (G.neighborFinset z).erase ℓ := Finset.mem_erase.mpr ⟨hwℓ, hw⟩
        rw [ha_eq, Finset.mem_singleton] at hwe; exact hwe
      · rcases h with hw | hw
        · exact absurd hw hwℓ
        · rw [hw]; exact (G.mem_neighborFinset z a).mpr hza
  have ha_ge2 : 2 ≤ G.degree a := by
    by_contra ha_lt2
    have ha1 : G.degree a = 1 := by
      have := one_le_degree_of_connected hconn (by omega) a; omega
    have hleaf_a : G.IsLeaf a := G.isLeaf_iff_degree_eq_one.mpr ha1
    let T : Finset V := {z, ℓ, a}
    have hclosed : ∀ x y : V, x ∈ T → G.Adj x y → y ∈ T := by
      intro x y hx hxy
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · rcases (hz_nb_iff y).mp hxy with hy | hy
        · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr hy)
      · exact Or.inl (hleaf_ℓ.eq_of_adj hxy hzℓ.symm)
      · exact Or.inl (hleaf_a.eq_of_adj hxy hza.symm)
    have huniv_sub : (Finset.univ : Finset V) ⊆ T := fun w _ ↦ by
      obtain ⟨p⟩ := hconn.preconnected z w
      have hwalk : ∀ {p₁ p₂ : V}, G.Walk p₁ p₂ → p₁ ∈ T → p₂ ∈ T := by
        intro p₁ p₂ γ
        induction γ with
        | nil => exact id
        | @cons r s t hrs _ ih => exact fun hr ↦ ih (hclosed r s hr hrs)
      exact hwalk p (by simp [T])
    have hT_le : T.card ≤ 3 :=
      (Finset.card_insert_le z {ℓ, a}).trans
        (Nat.add_le_add_right ((Finset.card_insert_le ℓ {a}).trans (by simp)) 1)
    have := (Finset.card_le_card huniv_sub).trans hT_le
    rw [Finset.card_univ] at this; omega
  have ha_max : G.degree a = G.maxDegree := by
    by_cases hzv : z = vΔ
    · have hm2 : G.maxDegree = 2 := by rw [← hvΔ_deg, ← hzv, hz2]
      have := G.degree_le_maxDegree a; omega
    · have hvz : G.Adj vΔ z :=
        adj_vDelta_of_nonLeaf hconn hcard hmax hvΔ_deg hmax_ge2 hvΔ_fZ hz_ge2 hzv
      rcases (hz_nb_iff vΔ).mp hvz.symm with hvℓ | hva
      · rw [hvℓ, hℓ] at hvΔ_deg; omega
      · rw [← hva, hvΔ_deg]
  have hM_rem_ne : ((M.erase z).erase a).Nonempty := by
    have hc1 : 2 ≤ (M.erase z).card := by
      by_cases hzm : z ∈ M
      · rw [Finset.card_erase_of_mem hzm]; omega
      · rw [Finset.erase_eq_of_notMem hzm]; omega
    exact Finset.card_pos.mp <| by
      by_cases ham : a ∈ M.erase z
      · rw [Finset.card_erase_of_mem ham]; omega
      · rw [Finset.erase_eq_of_notMem ham]; omega
  obtain ⟨u, hu_mem, hu_max⟩ :=
    Finset.exists_max_image ((M.erase z).erase a) (fun v ↦ G.degree v) hM_rem_ne
  have hu_ne_a : u ≠ a := (Finset.mem_erase.mp hu_mem).1
  have hu_ne_z : u ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hu_mem).2).1
  have hu_ge2 : 2 ≤ G.degree u :=
    (hmem_M u).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu_mem).2).2
  have hu_ne_ℓ : u ≠ ℓ := fun h ↦ by rw [h] at hu_ge2; omega
  have hnzu : ¬ G.Adj z u := fun h ↦ (hz_nb_iff u).mp h |>.elim hu_ne_ℓ hu_ne_a
  obtain ⟨hconn₁, hda₁, hdz₁_raw, hdℓ₁, hdw₁, hnbw₁, hsig₁⟩ :=
    leafShift_props hconn hzℓ hℓ (G.ne_of_adj hza).symm ha_ne_ℓ
  let G₁ := leafShift G z a ℓ ha_ne_ℓ
  have hdz₁ : G₁.degree z = 1 := by rw [hdz₁_raw, hz2]
  have hnadj₁_zu : ¬ G₁.Adj z u := by
    rw [SimpleGraph.adj_comm, ← G₁.mem_neighborFinset,
      hnbw₁ u hu_ne_z hu_ne_a hu_ne_ℓ, G.mem_neighborFinset, SimpleGraph.adj_comm]
    exact hnzu
  let G₂ := addEdge G₁ z u hu_ne_z.symm
  have hconn₂ : G₂.Connected :=
    hconn₁.mono fun _ _ h ↦ (addEdge_adj G₁ hu_ne_z.symm).mpr (Or.inl h)
  have hleaf₂ : G₂.leafFinset = G.leafFinset := by
    ext v
    rw [SimpleGraph.mem_leafFinset, SimpleGraph.mem_leafFinset,
      G₂.isLeaf_iff_degree_eq_one, G.isLeaf_iff_degree_eq_one]
    by_cases hvz : v = z
    · rw [hvz, degree_addEdge_left G₁ hu_ne_z.symm hnadj₁_zu, hdz₁, hz2]
    · by_cases hvu : v = u
      · rw [hvu, degree_addEdge_right G₁ hu_ne_z.symm hnadj₁_zu,
          hdw₁ u hu_ne_z hu_ne_a hu_ne_ℓ]; omega
      · rw [degree_addEdge_other G₁ hu_ne_z.symm hvz hvu]
        by_cases hva : v = a
        · rw [hva, hda₁]; omega
        · by_cases hvℓ : v = ℓ
          · rw [hvℓ, hdℓ₁, hℓ]
          · rw [hdw₁ v hvz hva hvℓ]
  have hle : sigmaZ G₂ ≤ sigmaZ G :=
    (sigmaIrregularity_le_iff_sigmaZ_le G₂ G).mp (hmax G₂ hconn₂ (congrArg Finset.card hleaf₂))
  have hsig₂ : sigmaZ G₂ - sigmaZ G₁ = QZ G₁ z u := sigmaZ_addEdge G₁ hu_ne_z.symm hnadj₁_zu
  have hfa_ge : (G.degree a : ℤ) ≤ fZ G a := fZ_ge_degree_of_max G ha_max
  have hfz_eq : fZ G z = 8 - 2 * (G.degree a : ℤ) := by
    have hnbz : G.neighborFinset z = insert ℓ {a} := by
      rw [← ha_eq, Finset.insert_erase hℓ_in_nb]
    rw [fZ_def, hnbz, Finset.sum_insert (Finset.notMem_singleton.mpr ha_ne_ℓ.symm),
      Finset.sum_singleton, hz2, hℓ]
    push_cast; ring
  have hsig₁_lb : (G.degree a : ℤ) ^ 2 + 3 * (G.degree a : ℤ) - 2 ≤ sigmaZ G₁ - sigmaZ G := by
    rw [hsig₁, hfz_eq, hz2]; simp only [hza.symm, ↓reduceIte]; push_cast; linarith
  have hnb₁_z : G₁.neighborFinset z = {a} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, leafShift_adj, hz_nb_iff]
    refine ⟨fun h ↦ ?_, fun hwa ↦ ?_⟩
    · rcases h with ⟨h1, h2⟩ | ⟨hza', _⟩ | ⟨hzℓ', _⟩
      · exact h1.elim (fun hℓ' ↦ absurd (Or.inl ⟨rfl, hℓ'⟩) h2) id
      · exact absurd hza' (G.ne_of_adj hza)
      · exact absurd hzℓ' (G.ne_of_adj hzℓ)
    · rw [hwa]; refine Or.inl ⟨Or.inr rfl, ?_⟩
      rintro (⟨_, haℓ⟩ | ⟨hzℓ', _⟩); exacts [ha_ne_ℓ haℓ, G.ne_of_adj hzℓ hzℓ']
  have hqz₁_zu : (G.degree u : ℤ) ^ 2 + (G.degree u : ℤ) - 4 * (G.degree a : ℤ) ≤
      QZ G₁ z u := by
    rw [QZ_def, hdz₁, hdw₁ u hu_ne_z hu_ne_a hu_ne_ℓ]
    have hfz₁ : fZ G₁ z = 1 - 2 * (G.degree a : ℤ) := by
      rw [fZ_def, hnb₁_z, Finset.sum_singleton, hdz₁, hda₁]; push_cast; ring
    have hfu₁ : 3 * (G.degree u : ℤ) - 2 * (G.degree a : ℤ) - 2 ≤ fZ G₁ u := by
      rw [fZ_def, hnbw₁ u hu_ne_z hu_ne_a hu_ne_ℓ, hdw₁ u hu_ne_z hu_ne_a hu_ne_ℓ]
      have hterm_other : ∀ w ∈ (G.neighborFinset u).erase a,
          (1 : ℤ) ≤ 2 * ((G.degree u : ℤ) - (G₁.degree w : ℤ)) + 1 := fun w hw ↦ by
        have hwa : w ≠ a := (Finset.mem_erase.mp hw).1
        have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_erase.mp hw).2
        have hwz : w ≠ z := fun h ↦ hnzu (h ▸ huw.symm)
        by_cases hwℓ : w = ℓ
        · rw [hwℓ, hdℓ₁]; omega
        · rw [hdw₁ w hwz hwa hwℓ]
          by_cases hw_ge2 : 2 ≤ G.degree w
          · have := hu_max w (Finset.mem_erase.mpr ⟨hwa,
              Finset.mem_erase.mpr ⟨hwz, (hmem_M w).mpr hw_ge2⟩⟩)
            omega
          · omega
      by_cases hua : G.Adj u a
      · have ha_in : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr hua
        rw [← Finset.add_sum_erase _ _ ha_in, hda₁]
        have hc : (((G.neighborFinset u).erase a).card : ℤ) = (G.degree u : ℤ) - 1 := by
          have := Finset.card_erase_of_mem ha_in
          rw [G.card_neighborFinset_eq_degree] at this; omega
        have hsum_ge : (G.degree u : ℤ) - 1 ≤
            ∑ w ∈ (G.neighborFinset u).erase a,
              (2 * ((G.degree u : ℤ) - (G₁.degree w : ℤ)) + 1) := by
          rw [← hc]
          calc (((G.neighborFinset u).erase a).card : ℤ)
              = ∑ _w ∈ (G.neighborFinset u).erase a, (1 : ℤ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ _ := Finset.sum_le_sum hterm_other
        push_cast; linarith
      · have her : (G.neighborFinset u).erase a = G.neighborFinset u :=
          Finset.erase_eq_of_notMem ((G.mem_neighborFinset u a).not.mpr hua)
        have hsum_ge : (G.degree u : ℤ) ≤
            ∑ w ∈ G.neighborFinset u, (2 * ((G.degree u : ℤ) - (G₁.degree w : ℤ)) + 1) := by
          calc (G.degree u : ℤ) = ∑ _w ∈ G.neighborFinset u, (1 : ℤ) := by
                rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
            _ ≤ _ := Finset.sum_le_sum fun w hw ↦ hterm_other w (her.symm ▸ hw)
        have hdu_le_da : G.degree u ≤ G.degree a := ha_max ▸ G.degree_le_maxDegree u
        omega
    rw [hfz₁]; push_cast
    have hsq : ((1 : ℤ) - (G.degree u : ℤ)) ^ 2 =
        (G.degree u : ℤ) ^ 2 - 2 * (G.degree u : ℤ) + 1 := by ring
    linarith
  have hda2 : (2 : ℤ) ≤ G.degree a := Nat.cast_le.mpr ha_ge2
  have hdu2 : (2 : ℤ) ≤ G.degree u := Nat.cast_le.mpr hu_ge2
  nlinarith

end Papers.arxiv_2503_12909
