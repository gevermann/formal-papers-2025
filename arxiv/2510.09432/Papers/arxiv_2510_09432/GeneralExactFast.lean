module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Vroon, Hans L. Bodlaender, "On Stable
   Cutsets in General and Minimum Degree Constrained Graphs", arXiv:2510.09432v1,
   https://arxiv.org/abs/2510.09432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09432.GeneralExact

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2 (Continued): Fast Vertex-Set Decomposition (Lemma 12) and Theorem 13 (`O*(1.2972^n)`)

This module completes Section 4.2 of Vroon and Bodlaender (`arXiv:2510.09432`,
`generalexactalgorithm.tex:110-261`):

* Structural analysis of all-slow triangle-covered sets `S`: every orphanable vertex `z ∈ O` has
  unique anchor neighbor in `T`, zero neighbors in `r_{G[S]}(T')` for any triangle `T' ⊆ S`
  containing `z`, and belongs to a unique triangle in `S`, while every base vertex `v ∈ S \ O`
  belongs to at most (in fact, exactly) two triangles in `S`.
* Closed triangle-cycle extraction in the finite 2-regular triangle-free base graph
  `(S \ O, baseAdj)` and decomposition of even/odd triangle-cycles into fast vertex sets
  preserving `TriCovered`.
* **Lemma 12** (`generalexactalgorithm.tex:249-251`): unconditional decomposition of every
  triangle-covered finite graph into pairwise-disjoint fast vertex sets
  (`exists_fast_vertex_set_decomposition`).
* **Theorem 13** (`generalexactalgorithm.tex:259-261`): fast-partition product work bound
  `fast_partition_work_le_12972` (`≤ 1.2972^n`) and `decidableInExpTime_StableCutset_12972`
  (`O*(1.2972^n)`).
-/

public section

namespace Papers.arxiv_2510_09432

open PaperLib

section FastDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

private def AllTrianglesSlow (S : Finset V) : Prop :=
  ∀ T : Finset V, T ⊆ S → G.IsNClique 3 T →
    2 ≤ (noTriangleAfterIn G S T).card ∧
      ∀ v ∈ T, (G.neighborFinset v ∩ noTriangleAfterIn G S T).card ≤ 1

private theorem allSlow_adj_nonempty {S T : Finset V} (hcov : TriCovered G S)
    (hTS : T ⊆ S) (hT : G.IsNClique 3 T) {x : V} (hx : x ∈ noTriangleAfterIn G S T) :
    (G.neighborFinset x ∩ T).Nonempty := by
  have hx' : x ∈ (mkOrphanSet G hcov hTS hT).carrier \ (mkOrphanSet G hcov hTS hT).triangle := by
    rwa [sdiff_mkOrphanSet]
  obtain ⟨hxC, hxnT⟩ := Finset.mem_sdiff.mp hx'
  obtain ⟨v, hvT, hadj⟩ := (mkOrphanSet G hcov hTS hT).outside_adj x hxC hxnT
  exact ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hadj, hvT⟩⟩

private theorem allSlow_card_adj_eq_one {S : Finset V} (hcov : TriCovered G S)
    (hslow : AllTrianglesSlow G S) {T : Finset V} (hTS : T ⊆ S) (hT : G.IsNClique 3 T)
    {x : V} (hx : x ∈ noTriangleAfterIn G S T) :
    (G.neighborFinset x ∩ T).card = 1 := by
  have hpos : 1 ≤ (G.neighborFinset x ∩ T).card :=
    Finset.card_pos.mpr (allSlow_adj_nonempty G hcov hTS hT hx)
  by_contra hne1
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset x ∩ T).card)
  obtain ⟨hxnv₁, hv₁T⟩ := Finset.mem_inter.mp hv₁
  obtain ⟨hxnv₂, hv₂T⟩ := Finset.mem_inter.mp hv₂
  have hxS : x ∈ S := (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hx).1).1
  have hxnT : x ∉ T := (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hx).1).2
  have hxv₁ : G.Adj x v₁ := (G.mem_neighborFinset x v₁).mp hxnv₁
  have hxv₂ : G.Adj x v₂ := (G.mem_neighborFinset x v₂).mp hxnv₂
  let A : Finset V := {x, v₁, v₂}
  have hAS : A ⊆ S := by
    intro w hw; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> [exact hxS; exact hTS hv₁T; exact hTS hv₂T]
  have hAtri : G.IsNClique 3 A := (_root_.SimpleGraph.is3Clique_iff).mpr
    ⟨x, v₁, v₂, hxv₁, hxv₂, hT.1 hv₁T hv₂T hv12, rfl⟩
  have hv₃_ex : ∃ v₃ ∈ T, v₃ ≠ v₁ ∧ v₃ ≠ v₂ ∧ T = {v₁, v₂, v₃} := by
    have hcardT : (T \ {v₁, v₂}).card = 1 := by
      have hsub : ({v₁, v₂} : Finset V) ⊆ T := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        exact hw.elim (· ▸ hv₁T) (· ▸ hv₂T)
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      rw [hT.2, Finset.card_pair hv12] at hadd; omega
    obtain ⟨v₃, hv₃_eq⟩ := Finset.card_eq_one.mp hcardT
    have hv₃m : v₃ ∈ T \ {v₁, v₂} := hv₃_eq ▸ Finset.mem_singleton_self v₃
    obtain ⟨hv₃T, hv₃n⟩ := Finset.mem_sdiff.mp hv₃m
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₃n
    refine ⟨v₃, hv₃T, hv₃n.1, hv₃n.2, ?_⟩
    ext w
    by_cases hw12 : w ∈ ({v₁, v₂} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw12 ⊢
      rcases hw12 with rfl | rfl <;> simp [hv₁T, hv₂T]
    · have : w ∈ T ↔ w ∈ T \ {v₁, v₂} := ⟨fun hw ↦ Finset.mem_sdiff.mpr ⟨hw, hw12⟩,
        fun hw ↦ (Finset.mem_sdiff.mp hw).1⟩
      rw [this, hv₃_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hw12 ⊢; tauto
  obtain ⟨v₃, hv₃T, hv₃1, hv₃2, hTeq⟩ := hv₃_ex
  have ⟨hrT2, hrTdeg⟩ := hslow T hTS hT
  obtain ⟨b, hbR, hbx⟩ : ∃ b ∈ noTriangleAfterIn G S T, b ≠ x := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (noTriangleAfterIn G S T).card)
    exact if hpx : p = x then ⟨q, hq, fun hqx ↦ hpq (hpx.trans hqx.symm)⟩ else ⟨p, hp, hpx⟩
  have hbnv₁ : ¬ G.Adj b v₁ := fun hbv₁ ↦ by
    have hsub : ({x, b} : Finset V) ⊆ G.neighborFinset v₁ ∩ noTriangleAfterIn G S T := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      exact hz.elim (fun h ↦ h ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ x).mpr hxv₁.symm,
        hx⟩)
        (fun h ↦ h ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ b).mpr hbv₁.symm, hbR⟩)
    have := (Finset.card_pair hbx.symm).symm.trans_le (Finset.card_le_card hsub)
    have := hrTdeg v₁ hv₁T; omega
  have hbnv₂ : ¬ G.Adj b v₂ := fun hbv₂ ↦ by
    have hsub : ({x, b} : Finset V) ⊆ G.neighborFinset v₂ ∩ noTriangleAfterIn G S T := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      exact hz.elim (fun h ↦ h ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₂ x).mpr hxv₂.symm,
        hx⟩)
        (fun h ↦ h ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₂ b).mpr hbv₂.symm, hbR⟩)
    have := (Finset.card_pair hbx.symm).symm.trans_le (Finset.card_le_card hsub)
    have := hrTdeg v₂ hv₂T; omega
  have hbv₃ : G.Adj b v₃ := by
    obtain ⟨v, hv⟩ := allSlow_adj_nonempty G hcov hTS hT hbR
    obtain ⟨hbnv, hvT⟩ := Finset.mem_inter.mp hv
    have hadj := (G.mem_neighborFinset b v).mp hbnv
    rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvT
    rcases hvT with rfl | rfl | rfl
    · exact (hbnv₁ hadj).elim
    · exact (hbnv₂ hadj).elim
    · exact hadj
  have hrT_eq : noTriangleAfterIn G S T = {x, b} := by
    ext w; constructor
    · intro hwR
      obtain ⟨v, hv⟩ := allSlow_adj_nonempty G hcov hTS hT hwR
      obtain ⟨hwnv, hvT⟩ := Finset.mem_inter.mp hv
      have hadj := (G.mem_neighborFinset w v).mp hwnv
      rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvT
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hvT with hv_eq | hv_eq | hv_eq
      · rw [hv_eq] at hadj
        by_contra hwx; rw [not_or] at hwx
        have hsub : ({x, w} : Finset V) ⊆ G.neighborFinset v₁ ∩ noTriangleAfterIn G S T := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzx | hzw
          · rw [hzx]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ x).mpr hxv₁.symm, hx⟩
          · rw [hzw]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ w).mpr hadj.symm, hwR⟩
        have := (Finset.card_pair (Ne.symm hwx.1)).symm.trans_le (Finset.card_le_card hsub)
        have := hrTdeg v₁ hv₁T; omega
      · rw [hv_eq] at hadj
        by_contra hwx; rw [not_or] at hwx
        have hsub : ({x, w} : Finset V) ⊆ G.neighborFinset v₂ ∩ noTriangleAfterIn G S T := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzx | hzw
          · rw [hzx]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₂ x).mpr hxv₂.symm, hx⟩
          · rw [hzw]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₂ w).mpr hadj.symm, hwR⟩
        have := (Finset.card_pair (Ne.symm hwx.1)).symm.trans_le (Finset.card_le_card hsub)
        have := hrTdeg v₂ hv₂T; omega
      · rw [hv_eq] at hadj
        by_contra hwb; rw [not_or] at hwb
        have hsub : ({b, w} : Finset V) ⊆ G.neighborFinset v₃ ∩ noTriangleAfterIn G S T := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzb | hzw
          · rw [hzb]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₃ b).mpr hbv₃.symm, hbR⟩
          · rw [hzw]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₃ w).mpr hadj.symm, hwR⟩
        have := (Finset.card_pair (Ne.symm hwb.2)).symm.trans_le (Finset.card_le_card hsub)
        have := hrTdeg v₃ hv₃T; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> assumption
  by_cases hotherB : ∃ B : Finset V, B ⊆ S ∧ b ∈ B ∧ G.IsNClique 3 B ∧ x ∉ B
  · obtain ⟨B, hBS, hbB, hBtri, hxnB⟩ := hotherB
    have hv₁nB : v₁ ∉ B := fun h ↦ hbnv₁ (hBtri.1 hbB h fun h' ↦
      (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hbR).1).2 (h' ▸ hv₁T))
    have hv₂nB : v₂ ∉ B := fun h ↦ hbnv₂ (hBtri.1 hbB h fun h' ↦
      (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hbR).1).2 (h' ▸ hv₂T))
    have hASB : A ⊆ S \ B := by
      intro w hw; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hxS, hxnB⟩
      · exact Finset.mem_sdiff.mpr ⟨hTS hv₁T, hv₁nB⟩
      · exact Finset.mem_sdiff.mpr ⟨hTS hv₂T, hv₂nB⟩
    have hv₃B : v₃ ∈ B := by
      by_contra hv₃nB
      refine (mem_noTriangleAfterIn_iff.mp hbR).2 B (fun w hwB ↦ Finset.mem_sdiff.mpr
        ⟨hBS hwB, fun hwT ↦ ?_⟩) hbB hBtri
      rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwT
      rcases hwT with rfl | rfl | rfl <;> contradiction
    have hcard_u : (B \ {b, v₃}).card = 1 := by
      have hsub : ({b, v₃} : Finset V) ⊆ B := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        exact hw.elim (· ▸ hbB) (· ▸ hv₃B)
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      rw [hBtri.2, Finset.card_pair (G.ne_of_adj hbv₃)] at hadd; omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard_u
    have hum : u ∈ B \ {b, v₃} := hu_eq ▸ Finset.mem_singleton_self u
    have huB : u ∈ B := (Finset.mem_sdiff.mp hum).1
    have ⟨hrB2, hrBdeg⟩ := hslow B hBS hBtri
    have hall_u : noTriangleAfterIn G S B ⊆ G.neighborFinset u ∩ noTriangleAfterIn G S B := by
      intro y hyR
      refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr ?_, hyR⟩
      obtain ⟨hySB, hyOrph⟩ := mem_noTriangleAfterIn_iff.mp hyR
      obtain ⟨hyS, hynB⟩ := Finset.mem_sdiff.mp hySB
      have hynA : y ∉ A := fun hyA ↦ hyOrph A hASB hyA hAtri
      have hynT : y ∉ T := by
        rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
        exact ⟨fun h ↦ hynA (by simp [A, h]), fun h ↦ hynA (by simp [A, h]),
          fun h ↦ hynB (h ▸ hv₃B)⟩
      have hynRT : y ∉ noTriangleAfterIn G S T := by
        rw [hrT_eq, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hynA (by simp [A, h]), fun h ↦ hynB (h ▸ hbB)⟩
      have hnotOrphT : ∃ Y : Finset V, Y ⊆ S \ T ∧ y ∈ Y ∧ G.IsNClique 3 Y := by
        by_contra hno
        exact hynRT (mem_noTriangleAfterIn_iff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hyS, hynT⟩, fun Y h1 h2 h3 ↦ hno ⟨Y, h1, h2, h3⟩⟩)
      obtain ⟨Y, hYST, hyY, hYtri⟩ := hnotOrphT
      have hexYB : ∃ w ∈ Y, w ∈ B := by
        by_contra hno; push Not at hno
        exact hyOrph Y (fun z hz ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hYST hz)).1,
          hno z hz⟩) hyY hYtri
      obtain ⟨w, hwY, hwB⟩ := hexYB
      have hw_ne_v₃ : w ≠ v₃ := fun h ↦ (Finset.mem_sdiff.mp (hYST hwY)).2 (h ▸ hv₃T)
      have hw_ne_b : w ≠ b := fun h ↦ (mem_noTriangleAfterIn_iff.mp hbR).2 Y hYST (h ▸ hwY) hYtri
      have hwu : w = u := by
        have hwm : w ∈ B \ {b, v₃} := Finset.mem_sdiff.mpr ⟨hwB, by simp [hw_ne_b, hw_ne_v₃]⟩
        rwa [hu_eq, Finset.mem_singleton] at hwm
      subst hwu
      exact (hYtri.1 hyY hwY fun h ↦ hynB (h ▸ huB)).symm
    have := (hrB2.trans (Finset.card_le_card hall_u)).trans (hrBdeg u huB); omega
  · push Not at hotherB
    obtain ⟨hbS, hbnT⟩ := Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hbR).1
    obtain ⟨B₀, hB₀S, hbB₀, hB₀tri⟩ := hcov b hbS
    have hxB₀ : x ∈ B₀ := hotherB B₀ hB₀S hbB₀ hB₀tri
    have hbx_adj : G.Adj b x := hB₀tri.1 hbB₀ hxB₀ hbx
    have hbRA : b ∈ noTriangleAfterIn G S A := by
      refine mem_noTriangleAfterIn_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hbS, ?_⟩, fun Q hQ hbQ hQtri ↦
        (Finset.mem_sdiff.mp (hQ (hotherB Q (fun w hw ↦ (Finset.mem_sdiff.mp (hQ hw)).1)
          hbQ hQtri))).2 (by simp [A])⟩
      simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hbx, fun h ↦ hbnT (h ▸ hv₁T), fun h ↦ hbnT (h ▸ hv₂T)⟩
    have ⟨hrA2, hrAdeg⟩ := hslow A hAS hAtri
    obtain ⟨z, hzRA, hzb⟩ : ∃ z ∈ noTriangleAfterIn G S A, z ≠ b := by
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp
        (by omega : 1 < (noTriangleAfterIn G S A).card)
      exact if hpb : p = b then ⟨q, hq, fun hqb ↦ hpq (hpb.trans hqb.symm)⟩ else ⟨p, hp, hpb⟩
    have hzx_adj : G.Adj z x := by
      by_cases hzv₃ : z = v₃
      · rw [hzv₃]
        have hv₃B₀ : v₃ ∈ B₀ := by
          by_contra hv₃n
          refine (mem_noTriangleAfterIn_iff.mp hbR).2 B₀ (fun w hw ↦ Finset.mem_sdiff.mpr
            ⟨hB₀S hw, fun hwT ↦ ?_⟩) hbB₀ hB₀tri
          rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwT
          rcases hwT with rfl | rfl | rfl
          · exact hbnv₁ (hB₀tri.1 hbB₀ hw fun h ↦ hbnT (h ▸ hv₁T))
          · exact hbnv₂ (hB₀tri.1 hbB₀ hw fun h ↦ hbnT (h ▸ hv₂T))
          · exact hv₃n hw
        exact hB₀tri.1 hv₃B₀ hxB₀ fun h ↦ hxnT (h ▸ hv₃T)
      · obtain ⟨hzSA, hzOrph⟩ := mem_noTriangleAfterIn_iff.mp hzRA
        obtain ⟨hzS, hznA⟩ := Finset.mem_sdiff.mp hzSA
        have hznT : z ∉ T := by
          rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
          exact ⟨fun h ↦ hznA (by simp [A, h]), fun h ↦ hznA (by simp [A, h]), hzv₃⟩
        have hznRT : z ∉ noTriangleAfterIn G S T := by
          rw [hrT_eq, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hznA (by simp [A, h]), hzb⟩
        have hexZ : ∃ Z : Finset V, Z ⊆ S \ T ∧ z ∈ Z ∧ G.IsNClique 3 Z := by
          by_contra hno
          exact hznRT (mem_noTriangleAfterIn_iff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hzS, hznT⟩, fun Z h1 h2 h3 ↦ hno ⟨Z, h1, h2, h3⟩⟩)
        obtain ⟨Z, hZST, hzZ, hZtri⟩ := hexZ
        have hexZA : ∃ w ∈ Z, w ∈ A := by
          by_contra hno; push Not at hno
          exact hzOrph Z (fun w hw ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hZST hw)).1,
            hno w hw⟩) hzZ hZtri
        obtain ⟨w, hwZ, hwA⟩ := hexZA
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hwA
        rcases hwA with rfl | rfl | rfl
        · exact hZtri.1 hzZ hwZ fun h ↦ hznA (by simp [A, h])
        · exact ((Finset.mem_sdiff.mp (hZST hwZ)).2 hv₁T).elim
        · exact ((Finset.mem_sdiff.mp (hZST hwZ)).2 hv₂T).elim
    have hsub : ({b, z} : Finset V) ⊆ G.neighborFinset x ∩ noTriangleAfterIn G S A := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hwb | hwz
      · rw [hwb]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x b).mpr hbx_adj.symm, hbRA⟩
      · rw [hwz]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr hzx_adj.symm, hzRA⟩
    have := (Finset.card_pair hzb.symm).symm.trans_le (Finset.card_le_card hsub)
    have := hrAdeg x (by simp [A]); omega

/-- In an all-slow set `S`, no orphanable vertex `z ∈ r_{G[S]}(T)` ever has a neighbor in
`r_{G[S]}(T')` for any triangle `T' ⊆ S` containing `z`. -/
private theorem allSlow_orphan_zero_in_r {S : Finset V} (hcov : TriCovered G S)
    (hslow : AllTrianglesSlow G S) {T T' : Finset V} (hTS : T ⊆ S) (hT : G.IsNClique 3 T)
    {z : V} (hz : z ∈ noTriangleAfterIn G S T)
    (hT'S : T' ⊆ S) (hT' : G.IsNClique 3 T') (hzT' : z ∈ T') :
    G.neighborFinset z ∩ noTriangleAfterIn G S T' = ∅ := by
  ext y
  simp only [Finset.notMem_empty, iff_false, Finset.mem_inter,
    _root_.SimpleGraph.mem_neighborFinset]
  rintro ⟨hzy, hyR'⟩
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp (allSlow_card_adj_eq_one G hcov hslow hTS hT hz)
  have hvm : v ∈ G.neighborFinset z ∩ T := hv_eq ▸ Finset.mem_singleton_self v
  obtain ⟨hznv, hvT⟩ := Finset.mem_inter.mp hvm
  have hvT' : v ∈ T' := by
    by_contra hvnT'
    refine (mem_noTriangleAfterIn_iff.mp hz).2 T'
      (fun w hwT' ↦ Finset.mem_sdiff.mpr ⟨hT'S hwT', fun hwT ↦ ?_⟩) hzT' hT'
    by_cases hwz : w = z
    · exact (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hz).1).2 (hwz ▸ hwT)
    · have hwm : w ∈ G.neighborFinset z ∩ T := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset z w).mpr (hT'.1 hzT' hwT' (Ne.symm hwz)), hwT⟩
      exact hvnT' ((Finset.mem_singleton.mp (hv_eq ▸ hwm)) ▸ hwT')
  have hy_card1 := allSlow_card_adj_eq_one G hcov hslow hT'S hT' hyR'
  have hz_mem_y : z ∈ G.neighborFinset y ∩ T' :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hzy.symm, hzT'⟩
  have hzv : z ≠ v := fun h ↦
    (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hz).1).2 (h ▸ hvT)
  have hynv : ¬ G.Adj y v := fun hyv ↦ by
    have hv_mem_y : v ∈ G.neighborFinset y ∩ T' :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr hyv, hvT'⟩
    have hsub : ({z, v} : Finset V) ⊆ G.neighborFinset y ∩ T' := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      exact hu.elim (· ▸ hz_mem_y) (· ▸ hv_mem_y)
    have := (Finset.card_pair hzv).symm.trans_le (Finset.card_le_card hsub); omega
  rcases Finset.mem_union.mp (noTriangleAfterIn_of_adj_repaired hz hT' hzT' hyR' hzy) with
      hyRT | hyT
  · obtain ⟨Y, hYS, hyY, hYtri⟩ := hcov y (Finset.mem_sdiff.mp
      (mem_noTriangleAfterIn_iff.mp hyR').1).1
    have hzY : z ∈ Y := by
      have hex : ∃ w ∈ Y, w ∈ T' := by
        by_contra hno; push Not at hno
        exact (mem_noTriangleAfterIn_iff.mp hyR').2 Y (fun w hw ↦ Finset.mem_sdiff.mpr
          ⟨hYS hw, hno w hw⟩) hyY hYtri
      obtain ⟨w, hwY, hwT'⟩ := hex
      by_cases hwz : w = z
      · exact hwz ▸ hwY
      · have hyw : G.Adj y w := hYtri.1 hyY hwY fun h ↦
          (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hyR').1).2 (h ▸ hwT')
        have hsub : ({z, w} : Finset V) ⊆ G.neighborFinset y ∩ T' := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          exact hq.elim (· ▸ hz_mem_y) (· ▸ Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset y w).mpr hyw, hwT'⟩)
        have := (Finset.card_pair (Ne.symm hwz)).symm.trans_le (Finset.card_le_card hsub); omega
    have hexYT : ∃ w ∈ Y, w ∈ T := by
      by_contra hno; push Not at hno
      exact (mem_noTriangleAfterIn_iff.mp hz).2 Y (fun w hw ↦ Finset.mem_sdiff.mpr
        ⟨hYS hw, hno w hw⟩) hzY hYtri
    obtain ⟨w, hwY, hwT⟩ := hexYT
    have hwv : w = v := by
      have hzw : G.Adj z w := hYtri.1 hzY hwY fun h ↦
        (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hz).1).2 (h ▸ hwT)
      have hwm : w ∈ G.neighborFinset z ∩ T :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hzw, hwT⟩
      rwa [hv_eq, Finset.mem_singleton] at hwm
    subst hwv
    exact hynv (hYtri.1 hyY hwY fun h ↦
      (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hyR').1).2 (h ▸ hvT'))
  · have hzy' : y ∈ G.neighborFinset z ∩ T :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr hzy, hyT⟩
    rw [hv_eq, Finset.mem_singleton] at hzy'
    exact (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hyR').1).2 (hzy' ▸ hvT')

omit [Fintype V] in
/-- Orphanable vertices in `S`: vertices in `r_{G[S]}(T)` for at least one triangle `T ⊆ S`. -/
private def orphanVertices (S : Finset V) : Finset V :=
  S.filter fun z ↦ ∃ T : Finset V, T ⊆ S ∧ G.IsNClique 3 T ∧ z ∈ noTriangleAfterIn G S T

private theorem allSlow_triangle_structure {S : Finset V} (hcov : TriCovered G S)
    (hslow : AllTrianglesSlow G S) {T : Finset V} (hTS : T ⊆ S) (hT : G.IsNClique 3 T) :
    (T ∩ orphanVertices G S).card = 1 ∧ (noTriangleAfterIn G S T).card = 2 ∧
      ∀ v ∈ T \ orphanVertices G S,
        (G.neighborFinset v ∩ noTriangleAfterIn G S T).card = 1 := by
  let O := orphanVertices G S
  have hzero : ∀ z ∈ T ∩ O, (G.neighborFinset z ∩ noTriangleAfterIn G S T).card = 0 := by
    intro z hz
    obtain ⟨hzT, hzO⟩ := Finset.mem_inter.mp hz
    obtain ⟨_, T₀, hT₀S, hT₀, hzR₀⟩ := Finset.mem_filter.mp hzO
    rw [Finset.card_eq_zero]
    exact allSlow_orphan_zero_in_r G hcov hslow hT₀S hT₀ hzR₀ hTS hT hzT
  have ⟨hr2, hrdeg⟩ := hslow T hTS hT
  have hsum_ge : (noTriangleAfterIn G S T).card ≤
      ∑ v ∈ T \ O, (G.neighborFinset v ∩ noTriangleAfterIn G S T).card := by
    have hcovR : noTriangleAfterIn G S T ⊆
        (T \ O).biUnion fun v ↦ G.neighborFinset v ∩ noTriangleAfterIn G S T := by
      intro x hx
      obtain ⟨v, hv⟩ := allSlow_adj_nonempty G hcov hTS hT hx
      obtain ⟨hxnv, hvT⟩ := Finset.mem_inter.mp hv
      have hvnO : v ∉ O := fun hvO ↦ by
        have h0 := hzero v (Finset.mem_inter.mpr ⟨hvT, hvO⟩)
        have h1 : x ∈ G.neighborFinset v ∩ noTriangleAfterIn G S T :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v x).mpr
            ((G.mem_neighborFinset x v).mp hxnv).symm, hx⟩
        exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨x, h1⟩) h0
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hvT, hvnO⟩,
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v x).mpr
          ((G.mem_neighborFinset x v).mp hxnv).symm, hx⟩⟩
    exact (Finset.card_le_card hcovR).trans Finset.card_biUnion_le
  have hsum_le : ∑ v ∈ T \ O, (G.neighborFinset v ∩ noTriangleAfterIn G S T).card ≤
      (T \ O).card :=
    (Finset.sum_le_sum fun v hv ↦ hrdeg v (Finset.mem_sdiff.mp hv).1).trans (by simp)
  have hTO_ge2 : 2 ≤ (T \ O).card := le_trans hr2 (le_trans hsum_ge hsum_le)
  have hcard_split : (T ∩ O).card + (T \ O).card = 3 := by
    rw [Finset.card_inter_add_card_sdiff, hT.2]
  have hTO_ge1 : 1 ≤ (T ∩ O).card := by
    obtain ⟨z, hzR⟩ := Finset.card_pos.mp (by omega : 0 < (noTriangleAfterIn G S T).card)
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp (allSlow_card_adj_eq_one G hcov hslow hTS hT hzR)
    obtain ⟨hznv, hvT⟩ := Finset.mem_inter.mp (hv_eq ▸ Finset.mem_singleton_self v)
    obtain ⟨T', hT'S, hzT', hT'⟩ :=
      hcov z (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hzR).1).1
    have hvT' : v ∈ T' := by
      by_contra hvnT'
      refine (mem_noTriangleAfterIn_iff.mp hzR).2 T'
        (fun w hwT' ↦ Finset.mem_sdiff.mpr ⟨hT'S hwT', fun hwT ↦ ?_⟩) hzT' hT'
      by_cases hwz : w = z
      · exact (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hzR).1).2 (hwz ▸ hwT)
      · have hwm : w ∈ G.neighborFinset z ∩ T := Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset z w).mpr (hT'.1 hzT' hwT' (Ne.symm hwz)), hwT⟩
        exact hvnT' ((Finset.mem_singleton.mp (hv_eq ▸ hwm)) ▸ hwT')
    have hT'_zero_z : (G.neighborFinset z ∩ noTriangleAfterIn G S T').card = 0 :=
      Finset.card_eq_zero.mpr (allSlow_orphan_zero_in_r G hcov hslow hTS hT hzR hT'S hT' hzT')
    have ⟨hrT'2, hrT'deg⟩ := hslow T' hT'S hT'
    have hv_has_y : 1 ≤ (G.neighborFinset v ∩ noTriangleAfterIn G S T').card := by
      have hcov' : noTriangleAfterIn G S T' ⊆
          (T'.erase z).biUnion fun u ↦ G.neighborFinset u ∩ noTriangleAfterIn G S T' := by
        intro y hy
        obtain ⟨u, hu⟩ := allSlow_adj_nonempty G hcov hT'S hT' hy
        obtain ⟨hynu, huT'⟩ := Finset.mem_inter.mp hu
        have hyu : y ∈ G.neighborFinset u ∩ noTriangleAfterIn G S T' :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr
            ((G.mem_neighborFinset y u).mp hynu).symm, hy⟩
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨fun h ↦
          Nat.ne_of_gt (Finset.card_pos.mpr ⟨y, h ▸ hyu⟩) hT'_zero_z, huT'⟩, hyu⟩
      have hle_sum : 2 ≤ ∑ u ∈ T'.erase z, (G.neighborFinset u ∩ noTriangleAfterIn G S T').card :=
        hrT'2.trans ((Finset.card_le_card hcov').trans Finset.card_biUnion_le)
      have hv_er : v ∈ T'.erase z := Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hzR).1).2 (h ▸ hvT), hvT'⟩
      have hcard_er : (T'.erase z).card = 2 := by rw [Finset.card_erase_of_mem hzT', hT'.2]
      by_contra h0
      have hv0 : (G.neighborFinset v ∩ noTriangleAfterIn G S T').card = 0 := by omega
      have hsum_er : ∑ u ∈ T'.erase z, (G.neighborFinset u ∩ noTriangleAfterIn G S T').card ≤
        1 := by
        rw [← Finset.add_sum_erase _ _ hv_er, hv0, zero_add]
        exact (Finset.sum_le_sum fun u hu ↦
          hrT'deg u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).trans
          (by simp [Finset.card_erase_of_mem hv_er, hcard_er])
      omega
    obtain ⟨y, hym⟩ := Finset.card_pos.mp hv_has_y
    obtain ⟨hvny, hyR'⟩ := Finset.mem_inter.mp hym
    have hyO : y ∈ O := Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hyR').1).1, T', hT'S, hT', hyR'⟩
    have hyT : y ∈ T := by
      by_contra hynT
      have hyRT : y ∈ noTriangleAfterIn G S T := by
        refine mem_noTriangleAfterIn_iff.mpr ⟨Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hyR').1).1, hynT⟩,
          fun Y hYST hyY hYtri ↦ ?_⟩
        have hex : ∃ u ∈ Y, u ∈ T' := by
          by_contra hno; push Not at hno
          exact (mem_noTriangleAfterIn_iff.mp hyR').2 Y (fun u hu ↦ Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp (hYST hu)).1, hno u hu⟩) hyY hYtri
        obtain ⟨u, huY, huT'⟩ := hex
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp
          (allSlow_card_adj_eq_one G hcov hslow hT'S hT' hyR')
        have hvm' : v ∈ G.neighborFinset y ∩ T' := Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset y v).mpr ((G.mem_neighborFinset v y).mp hvny).symm, hvT'⟩
        have hum' : u ∈ G.neighborFinset y ∩ T' := Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset y u).mpr (hYtri.1 hyY huY fun h ↦
            (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hyR').1).2 (h ▸ huT')), huT'⟩
        rw [hq_eq, Finset.mem_singleton] at hvm' hum'
        exact (Finset.mem_sdiff.mp (hYST huY)).2 ((hum'.trans hvm'.symm) ▸ hvT)
      have hyz : y ≠ z := fun h ↦
        (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hyR').1).2 (h ▸ hzT')
      have hsub : ({z, y} : Finset V) ⊆ G.neighborFinset v ∩ noTriangleAfterIn G S T := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with huz | huy
        · rw [huz]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v z).mpr
            ((G.mem_neighborFinset z v).mp hznv).symm, hzR⟩
        · rw [huy]; exact Finset.mem_inter.mpr ⟨hvny, hyRT⟩
      have := (Finset.card_pair hyz.symm).symm.trans_le (Finset.card_le_card hsub)
      have := hrdeg v hvT; omega
    exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hyT, hyO⟩⟩
  have hTO1 : (T ∩ O).card = 1 := by omega
  have hTsdiff2 : (T \ O).card = 2 := by omega
  refine ⟨hTO1, by omega, fun v hv ↦ ?_⟩
  have hle1 := hrdeg v (Finset.mem_sdiff.mp hv).1
  by_contra hne1
  have hv0 : (G.neighborFinset v ∩ noTriangleAfterIn G S T).card = 0 := by omega
  have hsum_lt : ∑ u ∈ T \ O, (G.neighborFinset u ∩ noTriangleAfterIn G S T).card ≤ 1 := by
    rw [← Finset.add_sum_erase _ _ hv, hv0, zero_add]
    calc ∑ u ∈ (T \ O).erase v, (G.neighborFinset u ∩ noTriangleAfterIn G S T).card
        ≤ ∑ _u ∈ (T \ O).erase v, 1 := Finset.sum_le_sum fun u hu ↦
          hrdeg u (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hu)).1
      _ = ((T \ O).erase v).card := by simp
      _ = 1 := by rw [Finset.card_erase_of_mem hv, hTsdiff2]
  omega

/-- Every orphanable vertex `z ∈ orphanVertices G S` belongs to a **unique** triangle in `S`. -/
private theorem allSlow_orphan_unique_triangle {S : Finset V} (hcov : TriCovered G S)
    (hslow : AllTrianglesSlow G S) {z : V} (hzO : z ∈ orphanVertices G S)
    {T₁ T₂ : Finset V} (hT₁S : T₁ ⊆ S) (hT₁ : G.IsNClique 3 T₁) (hz₁ : z ∈ T₁)
    (hT₂S : T₂ ⊆ S) (hT₂ : G.IsNClique 3 T₂) (hz₂ : z ∈ T₂) :
    T₁ = T₂ := by
  by_contra hne
  obtain ⟨_, T₀, hT₀S, hT₀, hzR₀⟩ := Finset.mem_filter.mp hzO
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp (allSlow_card_adj_eq_one G hcov hslow hT₀S hT₀ hzR₀)
  have hvm : v ∈ G.neighborFinset z ∩ T₀ := hv_eq ▸ Finset.mem_singleton_self v
  obtain ⟨hznv, hvT₀⟩ := Finset.mem_inter.mp hvm
  have hv_mem : ∀ {Q : Finset V}, Q ⊆ S → G.IsNClique 3 Q → z ∈ Q → v ∈ Q := by
    intro Q hQS hQ hzQ
    by_contra hvnQ
    refine (mem_noTriangleAfterIn_iff.mp hzR₀).2 Q (fun w hwQ ↦ Finset.mem_sdiff.mpr
      ⟨hQS hwQ, fun hwT₀ ↦ ?_⟩) hzQ hQ
    by_cases hwz : w = z
    · exact (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hzR₀).1).2 (hwz ▸ hwT₀)
    · have hwm : w ∈ G.neighborFinset z ∩ T₀ := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset z w).mpr (hQ.1 hzQ hwQ (Ne.symm hwz)), hwT₀⟩
      rw [hv_eq, Finset.mem_singleton] at hwm
      exact hvnQ (hwm ▸ hwQ)
  have hv₁ : v ∈ T₁ := hv_mem hT₁S hT₁ hz₁
  have hzv : z ≠ v := fun h ↦
    (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hzR₀).1).2 (h ▸ hvT₀)
  have hcard_w₁ : (T₁ \ {v, z}).card = 1 := by
    have hsub : ({v, z} : Finset V) ⊆ T₁ := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      exact hu.elim (· ▸ hv₁) (· ▸ hz₁)
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    rw [hT₁.2, Finset.card_pair hzv.symm] at hadd; omega
  obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hcard_w₁
  have hw₁m : w₁ ∈ T₁ \ {v, z} := hw₁_eq ▸ Finset.mem_singleton_self w₁
  have hw₁T₁ : w₁ ∈ T₁ := (Finset.mem_sdiff.mp hw₁m).1
  have hw₁_ne : w₁ ≠ v ∧ w₁ ≠ z := by
    have h := (Finset.mem_sdiff.mp hw₁m).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  have hT₁_eq : T₁ = {v, z, w₁} := by
    ext u
    by_cases huz : u ∈ ({v, z} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at huz ⊢
      rcases huz with rfl | rfl <;> simp [hv₁, hz₁]
    · have : u ∈ T₁ ↔ u ∈ T₁ \ {v, z} := ⟨fun h ↦ Finset.mem_sdiff.mpr ⟨h, huz⟩,
        fun h ↦ (Finset.mem_sdiff.mp h).1⟩
      rw [this, hw₁_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at huz ⊢; tauto
  have hw₁nT₂ : w₁ ∉ T₂ := fun hw₁T₂ ↦ hne <| Finset.eq_of_subset_of_card_le
    (fun u hu ↦ by
      rw [hT₁_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> [exact hv_mem hT₂S hT₂ hz₂; exact hz₂; exact hw₁T₂])
    (by rw [hT₁.2, hT₂.2])
  have ⟨hT₁O1, _, hT₁base⟩ := allSlow_triangle_structure G hcov hslow hT₁S hT₁
  have hT₁O_eq : T₁ ∩ orphanVertices G S = {z} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨hz₁, hzO⟩, fun u hu ↦ by
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hT₁O1
      have h1 : u ∈ ({q} : Finset V) := hq ▸ hu
      have h2 : z ∈ ({q} : Finset V) := hq ▸ Finset.mem_inter.mpr ⟨hz₁, hzO⟩
      rw [Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm⟩
  have hw₁nO : w₁ ∉ orphanVertices G S := fun hwO ↦
    hw₁_ne.2 (Finset.mem_singleton.mp (hT₁O_eq ▸ Finset.mem_inter.mpr ⟨hw₁T₁, hwO⟩))
  obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp
    (hT₁base w₁ (Finset.mem_sdiff.mpr ⟨hw₁T₁, hw₁nO⟩))
  have hz₁m : z₁ ∈ G.neighborFinset w₁ ∩ noTriangleAfterIn G S T₁ :=
    hz₁_eq ▸ Finset.mem_singleton_self z₁
  obtain ⟨hw₁nz₁, hz₁R₁⟩ := Finset.mem_inter.mp hz₁m
  obtain ⟨U₁, hU₁S, hz₁U₁, hU₁⟩ := hcov z₁
    (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hz₁R₁).1).1
  have hw₁U₁ : w₁ ∈ U₁ := by
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (allSlow_card_adj_eq_one G hcov hslow hT₁S hT₁ hz₁R₁)
    have hw₁_in : w₁ ∈ G.neighborFinset z₁ ∩ T₁ := Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset z₁ w₁).mpr ((G.mem_neighborFinset w₁ z₁).mp hw₁nz₁).symm, hw₁T₁⟩
    by_contra hw₁nU₁
    refine (mem_noTriangleAfterIn_iff.mp hz₁R₁).2 U₁ (fun x hxU₁ ↦ Finset.mem_sdiff.mpr
      ⟨hU₁S hxU₁, fun hxT₁ ↦ ?_⟩) hz₁U₁ hU₁
    by_cases hxz₁ : x = z₁
    · exact (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hz₁R₁).1).2 (hxz₁ ▸ hxT₁)
    · have hxm : x ∈ G.neighborFinset z₁ ∩ T₁ := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset z₁ x).mpr (hU₁.1 hz₁U₁ hxU₁ (Ne.symm hxz₁)), hxT₁⟩
      rw [hu_eq, Finset.mem_singleton] at hw₁_in hxm
      exact hw₁nU₁ (hxm.trans hw₁_in.symm ▸ hxU₁)
  have ⟨_, _, hU₁base⟩ := allSlow_triangle_structure G hcov hslow hU₁S hU₁
  obtain ⟨y₁, hy₁_eq⟩ := Finset.card_eq_one.mp
    (hU₁base w₁ (Finset.mem_sdiff.mpr ⟨hw₁U₁, hw₁nO⟩))
  have hy₁m : y₁ ∈ G.neighborFinset w₁ ∩ noTriangleAfterIn G S U₁ :=
    hy₁_eq ▸ Finset.mem_singleton_self y₁
  obtain ⟨hw₁ny₁, hy₁RU₁⟩ := Finset.mem_inter.mp hy₁m
  have hy₁O : y₁ ∈ orphanVertices G S := Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hy₁RU₁).1).1, U₁, hU₁S, hU₁, hy₁RU₁⟩
  have hy₁T₁ : y₁ ∈ T₁ := by
    by_contra hy₁nT₁
    have hy₁RT₁ : y₁ ∈ noTriangleAfterIn G S T₁ := by
      refine mem_noTriangleAfterIn_iff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hy₁RU₁).1).1, hy₁nT₁⟩,
        fun Y hYST₁ hyY hYtri ↦ ?_⟩
      have hex : ∃ u ∈ Y, u ∈ U₁ := by
        by_contra hno; push Not at hno
        exact (mem_noTriangleAfterIn_iff.mp hy₁RU₁).2 Y (fun u hu ↦ Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp (hYST₁ hu)).1, hno u hu⟩) hyY hYtri
      obtain ⟨u, huY, huU₁⟩ := hex
      obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp
        (allSlow_card_adj_eq_one G hcov hslow hU₁S hU₁ hy₁RU₁)
      have hw₁_in : w₁ ∈ G.neighborFinset y₁ ∩ U₁ := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset y₁ w₁).mpr ((G.mem_neighborFinset w₁ y₁).mp hw₁ny₁).symm, hw₁U₁⟩
      have hu_in : u ∈ G.neighborFinset y₁ ∩ U₁ := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset y₁ u).mpr (hYtri.1 hyY huY fun h ↦
          (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hy₁RU₁).1).2 (h ▸ huU₁)), huU₁⟩
      rw [hq_eq, Finset.mem_singleton] at hw₁_in hu_in
      exact (Finset.mem_sdiff.mp (hYST₁ huY)).2 (hu_in.trans hw₁_in.symm ▸ hw₁T₁)
    have hy₁z₁ : y₁ ≠ z₁ := fun h ↦
      (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hy₁RU₁).1).2 (h ▸ hz₁U₁)
    have hym' : y₁ ∈ G.neighborFinset w₁ ∩ noTriangleAfterIn G S T₁ :=
      Finset.mem_inter.mpr ⟨hw₁ny₁, hy₁RT₁⟩
    rw [hz₁_eq, Finset.mem_singleton] at hym'
    exact hy₁z₁ hym'
  have hy₁_eq_z : y₁ = z :=
    Finset.mem_singleton.mp (hT₁O_eq ▸ Finset.mem_inter.mpr ⟨hy₁T₁, hy₁O⟩)
  rw [hy₁_eq_z] at hy₁RU₁
  have hexT₂U₁ : ∃ q ∈ T₂, q ∈ U₁ := by
    by_contra hno; push Not at hno
    exact (mem_noTriangleAfterIn_iff.mp hy₁RU₁).2 T₂ (fun q hq ↦ Finset.mem_sdiff.mpr
      ⟨hT₂S hq, hno q hq⟩) hz₂ hT₂
  obtain ⟨q, hqT₂, hqU₁⟩ := hexT₂U₁
  have hqz : q ≠ z := fun h ↦
    (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hy₁RU₁).1).2 (h ▸ hqU₁)
  have hqw₁ : q ≠ w₁ := fun h ↦ hw₁nT₂ (h ▸ hqT₂)
  have hsub2 : ({w₁, q} : Finset V) ⊆ G.neighborFinset z ∩ U₁ := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu1 | hu2
    · rw [hu1]; exact Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset z w₁).mpr (hT₁.1 hz₁ hw₁T₁ hw₁_ne.2.symm), hw₁U₁⟩
    · rw [hu2]; exact Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset z q).mpr (hT₂.1 hz₂ hqT₂ hqz.symm), hqU₁⟩
  have := (Finset.card_pair hqw₁.symm).symm.trans_le (Finset.card_le_card hsub2)
  have := allSlow_card_adj_eq_one G hcov hslow hU₁S hU₁ hy₁RU₁
  omega

/-- Every base vertex `v ∈ S \ orphanVertices G S` belongs to at most 2 triangles in `S`. -/
private theorem allSlow_base_at_most_two_triangles {S : Finset V} (hcov : TriCovered G S)
    (hslow : AllTrianglesSlow G S) {v : V} (hv : v ∈ S \ orphanVertices G S)
    {T₁ T₂ T₃ : Finset V}
    (hT₁S : T₁ ⊆ S) (hT₁ : G.IsNClique 3 T₁) (hv₁ : v ∈ T₁)
    (hT₂S : T₂ ⊆ S) (hT₂ : G.IsNClique 3 T₂) (hv₂ : v ∈ T₂)
    (hT₃S : T₃ ⊆ S) (hT₃ : G.IsNClique 3 T₃) (hv₃ : v ∈ T₃) :
    T₁ = T₂ ∨ T₁ = T₃ ∨ T₂ = T₃ := by
  by_contra hdist; push Not at hdist
  obtain ⟨h12, h13, h23⟩ := hdist
  obtain ⟨a₁, ha₁_eq⟩ := Finset.card_eq_one.mp (allSlow_triangle_structure G hcov hslow hT₁S hT₁).1
  obtain ⟨a₂, ha₂_eq⟩ := Finset.card_eq_one.mp (allSlow_triangle_structure G hcov hslow hT₂S hT₂).1
  obtain ⟨a₃, ha₃_eq⟩ := Finset.card_eq_one.mp (allSlow_triangle_structure G hcov hslow hT₃S hT₃).1
  obtain ⟨ha₂T₂, ha₂O⟩ := Finset.mem_inter.mp (ha₂_eq ▸ Finset.mem_singleton_self a₂)
  obtain ⟨ha₃T₃, ha₃O⟩ := Finset.mem_inter.mp (ha₃_eq ▸ Finset.mem_singleton_self a₃)
  have ha₂nT₁ : a₂ ∉ T₁ := fun h ↦
    h12 (allSlow_orphan_unique_triangle G hcov hslow ha₂O hT₁S hT₁ h hT₂S hT₂ ha₂T₂)
  have ha₃nT₁ : a₃ ∉ T₁ := fun h ↦
    h13 (allSlow_orphan_unique_triangle G hcov hslow ha₃O hT₁S hT₁ h hT₃S hT₃ ha₃T₃)
  have ha₂₃ : a₂ ≠ a₃ := fun h ↦
    h23 (allSlow_orphan_unique_triangle G hcov hslow ha₂O hT₂S hT₂ ha₂T₂ hT₃S hT₃ (h ▸ ha₃T₃))
  have ha₂R₁ : a₂ ∈ noTriangleAfterIn G S T₁ := by
    refine mem_noTriangleAfterIn_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hT₂S ha₂T₂, ha₂nT₁⟩,
      fun Q hQST₁ ha₂Q hQtri ↦ ?_⟩
    have hQeq := allSlow_orphan_unique_triangle G hcov hslow ha₂O
      (fun u hu ↦ (Finset.mem_sdiff.mp (hQST₁ hu)).1) hQtri ha₂Q hT₂S hT₂ ha₂T₂
    exact (Finset.mem_sdiff.mp (hQST₁ (hQeq.symm ▸ hv₂))).2 hv₁
  have ha₃R₁ : a₃ ∈ noTriangleAfterIn G S T₁ := by
    refine mem_noTriangleAfterIn_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hT₃S ha₃T₃, ha₃nT₁⟩,
      fun Q hQST₁ ha₃Q hQtri ↦ ?_⟩
    have hQeq := allSlow_orphan_unique_triangle G hcov hslow ha₃O
      (fun u hu ↦ (Finset.mem_sdiff.mp (hQST₁ hu)).1) hQtri ha₃Q hT₃S hT₃ ha₃T₃
    exact (Finset.mem_sdiff.mp (hQST₁ (hQeq.symm ▸ hv₃))).2 hv₁
  have hvnO := (Finset.mem_sdiff.mp hv).2
  have hsub : ({a₂, a₃} : Finset V) ⊆ G.neighborFinset v ∩ noTriangleAfterIn G S T₁ := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu2 | hu3
    · rw [hu2]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v a₂).mpr
        (hT₂.1 hv₂ ha₂T₂ fun h ↦ hvnO (h ▸ ha₂O)), ha₂R₁⟩
    · rw [hu3]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v a₃).mpr
        (hT₃.1 hv₃ ha₃T₃ fun h ↦ hvnO (h ▸ ha₃O)), ha₃R₁⟩
  have := (Finset.card_pair ha₂₃).symm.trans_le (Finset.card_le_card hsub)
  have := (hslow T₁ hT₁S hT₁).2 v hv₁; omega

/-- Extract a closed triangle-cycle from a nonempty all-slow set `S` and decompose it into fast
`AnchoredVertexSet`s while preserving `TriCovered G` on the remainder (`Case 3.2.2`,
`generalexactalgorithm.tex:161-165, 232-247`). -/
private theorem allSlow_extract_cycle_fast_sets {S : Finset V} (hS : S.Nonempty)
    (hcov : TriCovered G S) (hslow : AllTrianglesSlow G S) :
    ∃ (C : List (AnchoredVertexSet G)) (U : Finset V),
      U.Nonempty ∧ U ⊆ S ∧
      (C.map AnchoredVertexSet.carrier).Pairwise Disjoint ∧
      (∀ W ∈ C, W.carrier ⊆ U ∧ IsFastVertexSet G W) ∧
      (∀ v ∈ U, ∃ W ∈ C, v ∈ W.carrier) ∧
      TriCovered G (S \ U) := by
  classical
  let O := orphanVertices G S
  let B := S \ O
  let baseAdj (u w : V) : Prop :=
    u ∈ B ∧ w ∈ B ∧ u ≠ w ∧ ∃ a ∈ O, G.IsNClique 3 ({u, w, a} : Finset V)
  have htri_B_pair : ∀ {T : Finset V}, T ⊆ S → G.IsNClique 3 T →
      ∃ u ∈ B, ∃ w ∈ B, ∃ a ∈ O, u ≠ w ∧ T = {u, w, a} := by
    intro T hTS hT
    obtain ⟨hTO1, _, _⟩ := allSlow_triangle_structure G hcov hslow hTS hT
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hTO1
    obtain ⟨haT, haO⟩ := Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a)
    have hTB2 : (T \ O).card = 2 := by
      have := Finset.card_inter_add_card_sdiff T O; rw [hTO1, hT.2] at this; omega
    obtain ⟨u, w, huw, hTB_eq⟩ := Finset.card_eq_two.mp hTB2
    have huTO : u ∈ T \ O := hTB_eq ▸ Finset.mem_insert_self u {w}
    have hwTO : w ∈ T \ O := hTB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
    have huB : u ∈ B :=
      Finset.mem_sdiff.mpr ⟨hTS (Finset.sdiff_subset huTO), (Finset.mem_sdiff.mp huTO).2⟩
    have hwB : w ∈ B :=
      Finset.mem_sdiff.mpr ⟨hTS (Finset.sdiff_subset hwTO), (Finset.mem_sdiff.mp hwTO).2⟩
    refine ⟨u, huB, w, hwB, a, haO, huw, ?_⟩
    ext x
    by_cases hxO : x ∈ O
    · have : x ∈ T ↔ x ∈ T ∩ O := ⟨fun h ↦ Finset.mem_inter.mpr ⟨h, hxO⟩,
        fun h ↦ (Finset.mem_inter.mp h).1⟩
      rw [this, ha_eq]
      simp [show x ≠ u from fun h ↦ (Finset.mem_sdiff.mp huB).2 (h ▸ hxO),
        show x ≠ w from fun h ↦ (Finset.mem_sdiff.mp hwB).2 (h ▸ hxO)]
    · have : x ∈ T ↔ x ∈ T \ O := ⟨fun h ↦ Finset.mem_sdiff.mpr ⟨h, hxO⟩,
        fun h ↦ (Finset.mem_sdiff.mp h).1⟩
      rw [this, hTB_eq]; simp [show x ≠ a from fun h ↦ hxO (h ▸ haO)]
  have hapex_unique : ∀ {u w : V}, baseAdj u w →
      ∀ {a₁ a₂ : V}, a₁ ∈ O → a₂ ∈ O →
        G.IsNClique 3 ({u, w, a₁} : Finset V) → G.IsNClique 3 ({u, w, a₂} : Finset V) →
        a₁ = a₂ := by
    intro u w ⟨huB, hwB, huw, _⟩ a₁ a₂ ha₁O ha₂O h1 h2
    by_contra hne
    have hT₁S : ({u, w, a₁} : Finset V) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        [exact (Finset.mem_sdiff.mp huB).1; exact (Finset.mem_sdiff.mp hwB).1;
         exact (Finset.mem_filter.mp ha₁O).1]
    have hT₂S : ({u, w, a₂} : Finset V) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        [exact (Finset.mem_sdiff.mp huB).1; exact (Finset.mem_sdiff.mp hwB).1;
         exact (Finset.mem_filter.mp ha₂O).1]
    have ha₂nT₁ : a₂ ∉ ({u, w, a₁} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ (Finset.mem_sdiff.mp huB).2 (h ▸ ha₂O),
        fun h ↦ (Finset.mem_sdiff.mp hwB).2 (h ▸ ha₂O), Ne.symm hne⟩
    have ha₂R₁ : a₂ ∈ noTriangleAfterIn G S {u, w, a₁} := by
      refine mem_noTriangleAfterIn_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ha₂O).1,
        ha₂nT₁⟩, fun Q hQST₁ ha₂Q hQtri ↦ ?_⟩
      have hQeq := allSlow_orphan_unique_triangle G hcov hslow ha₂O
        (fun x hx ↦ (Finset.mem_sdiff.mp (hQST₁ hx)).1) hQtri ha₂Q hT₂S h2 (by simp)
      exact (Finset.mem_sdiff.mp (hQST₁ (hQeq.symm ▸ (by simp : u ∈ {u, w, a₂})))).2 (by simp)
    have hsub : ({u, w} : Finset V) ⊆ G.neighborFinset a₂ ∩ {u, w, a₁} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxu | hxw
      · rw [hxu]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₂ u).mpr
          (h2.1 (by simp) (by simp) fun h ↦ (Finset.mem_sdiff.mp huB).2 (h ▸ ha₂O)), by simp⟩
      · rw [hxw]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₂ w).mpr
          (h2.1 (by simp) (by simp) fun h ↦ (Finset.mem_sdiff.mp hwB).2 (h ▸ ha₂O)), by simp⟩
    have := (Finset.card_pair huw).symm.trans_le (Finset.card_le_card hsub)
    have := allSlow_card_adj_eq_one G hcov hslow hT₁S h1 ha₂R₁; omega
  let baseN (v : V) : Finset V := B.filter (baseAdj v)
  have hbaseAdj_symm : ∀ {u w : V}, baseAdj u w → baseAdj w u := by
    rintro u w ⟨huB, hwB, huw, a, haO, htri⟩
    refine ⟨hwB, huB, huw.symm, a, haO, ?_⟩
    convert htri using 1; ext x; simp [or_left_comm]
  have hbaseN_card : ∀ v ∈ B, (baseN v).card = 2 := by
    intro v hvB
    obtain ⟨hvS, hvnO⟩ := Finset.mem_sdiff.mp hvB
    obtain ⟨T₁, hT₁S, hv₁, hT₁⟩ := hcov v hvS
    obtain ⟨_, _, hT₁base⟩ := allSlow_triangle_structure G hcov hslow hT₁S hT₁
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (hT₁base v (Finset.mem_sdiff.mpr ⟨hv₁, hvnO⟩))
    obtain ⟨hvnz, hzR₁⟩ := Finset.mem_inter.mp (hz_eq ▸ Finset.mem_singleton_self z)
    obtain ⟨T₂, hT₂S, hz₂, hT₂⟩ := hcov z (Finset.mem_sdiff.mp
      (mem_noTriangleAfterIn_iff.mp hzR₁).1).1
    have hv₂ : v ∈ T₂ := by
      obtain ⟨q, hq_eq⟩ :=
        Finset.card_eq_one.mp (allSlow_card_adj_eq_one G hcov hslow hT₁S hT₁ hzR₁)
      have hvm : v ∈ G.neighborFinset z ∩ T₁ := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset z v).mpr ((G.mem_neighborFinset v z).mp hvnz).symm, hv₁⟩
      by_contra hvn₂
      refine (mem_noTriangleAfterIn_iff.mp hzR₁).2 T₂ (fun x hx₂ ↦ Finset.mem_sdiff.mpr
        ⟨hT₂S hx₂, fun hx₁ ↦ ?_⟩) hz₂ hT₂
      by_cases hxz : x = z
      · exact (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hzR₁).1).2 (hxz ▸ hx₁)
      · have hxm : x ∈ G.neighborFinset z ∩ T₁ := Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset z x).mpr (hT₂.1 hz₂ hx₂ (Ne.symm hxz)), hx₁⟩
        rw [hq_eq, Finset.mem_singleton] at hvm hxm
        exact hvn₂ (hxm.trans hvm.symm ▸ hx₂)
    have hT12 : T₁ ≠ T₂ := fun h ↦
      (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hzR₁).1).2 (h ▸ hz₂)
    obtain ⟨u₁, hu₁B, w₁, hw₁B, a₁, ha₁O, huw₁, hT₁eq⟩ := htri_B_pair hT₁S hT₁
    obtain ⟨u₂, hu₂B, w₂, hw₂B, a₂, ha₂O, huw₂, hT₂eq⟩ := htri_B_pair hT₂S hT₂
    let n₁ : V := if v = u₁ then w₁ else u₁
    let n₂ : V := if v = u₂ then w₂ else u₂
    have hv_u₁w₁ : v = u₁ ∨ v = w₁ := by
      have hv' := hv₁; rw [hT₁eq] at hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hvnO (h ▸ ha₁O)).elim
    have hv_u₂w₂ : v = u₂ ∨ v = w₂ := by
      have hv' := hv₂; rw [hT₂eq] at hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hvnO (h ▸ ha₂O)).elim
    have hT₁_vn₁ : T₁ = {v, n₁, a₁} := by
      rcases hv_u₁w₁ with rfl | rfl
      · simp [n₁, hT₁eq]
      · simp only [n₁, huw₁.symm, ↓reduceIte, hT₁eq]; ext x; simp [or_left_comm]
    have hT₂_vn₂ : T₂ = {v, n₂, a₂} := by
      rcases hv_u₂w₂ with rfl | rfl
      · simp [n₂, hT₂eq]
      · simp only [n₂, huw₂.symm, ↓reduceIte, hT₂eq]; ext x; simp [or_left_comm]
    have hn₁_mem : n₁ ∈ B ∧ v ≠ n₁ := by
      rcases hv_u₁w₁ with rfl | rfl
      · simp [n₁, hw₁B, huw₁]
      · simp [n₁, huw₁.symm, hu₁B]
    have hn₂_mem : n₂ ∈ B ∧ v ≠ n₂ := by
      rcases hv_u₂w₂ with rfl | rfl
      · simp [n₂, hw₂B, huw₂]
      · simp [n₂, huw₂.symm, hu₂B]
    have hn₁B : n₁ ∈ baseN v := Finset.mem_filter.mpr
      ⟨hn₁_mem.1, hvB, hn₁_mem.1, hn₁_mem.2, a₁, ha₁O, hT₁_vn₁ ▸ hT₁⟩
    have hn₂B : n₂ ∈ baseN v := Finset.mem_filter.mpr
      ⟨hn₂_mem.1, hvB, hn₂_mem.1, hn₂_mem.2, a₂, ha₂O, hT₂_vn₂ ▸ hT₂⟩
    have hn12 : n₁ ≠ n₂ := fun hnn ↦ by
      have ha12 : a₁ = a₂ := hapex_unique (Finset.mem_filter.mp hn₁B).2 ha₁O ha₂O
        (hT₁_vn₁ ▸ hT₁) (hnn ▸ hT₂_vn₂ ▸ hT₂)
      exact hT12 (hT₁_vn₁.trans (by rw [hnn, ha12, ← hT₂_vn₂]))
    have hbaseN_eq : baseN v = {n₁, n₂} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hw ↦ ?_, fun hw ↦ hw.elim (· ▸ hn₁B) (· ▸ hn₂B)⟩
      obtain ⟨_, _, hwB, hvw, a₃, ha₃O, hT₃⟩ := Finset.mem_filter.mp hw
      have hT₃S : ({v, w, a₃} : Finset V) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          [exact hvS; exact (Finset.mem_sdiff.mp hwB).1; exact (Finset.mem_filter.mp ha₃O).1]
      rcases allSlow_base_at_most_two_triangles G hcov hslow hvB
          hT₁S hT₁ hv₁ hT₂S hT₂ hv₂ hT₃S hT₃ (by simp) with h12' | h13' | h23'
      · exact (hT12 h12').elim
      · have hwm : w ∈ ({v, n₁, a₁} : Finset V) := hT₁_vn₁ ▸ h13'.symm ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwm
        rcases hwm with rfl | rfl | rfl
        · exact (hvw rfl).elim
        · exact Or.inl rfl
        · exact ((Finset.mem_sdiff.mp hwB).2 ha₁O).elim
      · have hwm : w ∈ ({v, n₂, a₂} : Finset V) := hT₂_vn₂ ▸ h23'.symm ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwm
        rcases hwm with rfl | rfl | rfl
        · exact (hvw rfl).elim
        · exact Or.inr rfl
        · exact ((Finset.mem_sdiff.mp hwB).2 ha₂O).elim
    rw [hbaseN_eq, Finset.card_pair hn12]
  have hB_nonempty : B.Nonempty := by
    obtain ⟨x₀, hx₀S⟩ := hS
    obtain ⟨T₀, hT₀S, _, hT₀⟩ := hcov x₀ hx₀S
    obtain ⟨u, huB, _⟩ := htri_B_pair hT₀S hT₀
    exact ⟨u, huB⟩
  obtain ⟨w₀, hw₀B⟩ := hB_nonempty
  obtain ⟨w₁, hw₁m⟩ := Finset.card_pos.mp (by rw [hbaseN_card w₀ hw₀B]; decide)
  let nextOf (prev curr : V) : V :=
    if h : 0 < ((baseN curr).erase prev).card then
      (Finset.card_pos.mp h).choose
    else curr
  have hnext_spec : ∀ {u v : V}, baseAdj u v →
      nextOf u v ∈ baseN v ∧ nextOf u v ≠ u ∧ baseN v = {u, nextOf u v} := by
    intro u v huv
    have hvB : v ∈ B := huv.2.1
    have huN : u ∈ baseN v := Finset.mem_filter.mpr ⟨huv.1, hbaseAdj_symm huv⟩
    have hcard1 : ((baseN v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem huN, hbaseN_card v hvB]
    have hpos : 0 < ((baseN v).erase u).card := by omega
    have hmem : nextOf u v ∈ (baseN v).erase u := by
      dsimp only [nextOf]; rw [dite_eq_left hpos]; exact (Finset.card_pos.mp hpos).choose_spec
    obtain ⟨hne, hN⟩ := Finset.mem_erase.mp hmem
    refine ⟨hN, hne, Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (by rw [hbaseN_card v hvB, Finset.card_pair hne.symm])⟩
    by_cases hxu : x = u
    · simp [hxu]
    · have hxe : x ∈ (baseN v).erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
      have h1 : x = q := Finset.mem_singleton.mp (hq ▸ hxe)
      have h2 : nextOf u v = q := Finset.mem_singleton.mp (hq ▸ hmem)
      simp [h1.trans h2.symm]
  let stepPair (p : V × V) : V × V := (p.2, nextOf p.1 p.2)
  let seq (k : ℕ) : V := (stepPair^[k] (w₀, w₁)).1
  have hstep_adj : ∀ k : ℕ, baseAdj (stepPair^[k] (w₀, w₁)).1 (stepPair^[k] (w₀, w₁)).2 := by
    intro k; induction k with
    | zero => exact (Finset.mem_filter.mp hw₁m).2
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (Finset.mem_filter.mp (hnext_spec ih).1).2
  have hseq_succ (k : ℕ) : seq (k + 1) = (stepPair^[k] (w₀, w₁)).2 := by
    dsimp only [seq]; rw [Function.iterate_succ_apply']
  have hseq_B (k : ℕ) : seq k ∈ B := (hstep_adj k).1
  have hex_repeat : ∃ j : ℕ, 1 ≤ j ∧ ∃ i < j, seq i = seq j := by
    let f : Fin (B.card + 1) → B := fun k ↦ ⟨seq k.1, hseq_B k.1⟩
    obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
    · exact ⟨b.1, by omega, a.1, hlt, congrArg Subtype.val hab_eq⟩
    · exact ⟨a.1, by omega, b.1, hgt, (congrArg Subtype.val hab_eq).symm⟩
  obtain ⟨L, ⟨hL1, i₀, hi₀L, hi₀_eq⟩, hmin_L⟩ :
      ∃ L : ℕ, (1 ≤ L ∧ ∃ i₀ < L, seq i₀ = seq L) ∧
        ∀ m < L, ¬ (1 ≤ m ∧ ∃ i < m, seq i = seq m) :=
    ⟨Nat.find hex_repeat, Nat.find_spec hex_repeat, fun m hm ↦ Nat.find_min hex_repeat hm⟩
  have hnodup_L : ∀ a < L, ∀ b < L, seq a = seq b → a = b := by
    intro a ha b hb hab; by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin_L b hb ⟨by omega, a, hlt, hab⟩
    · exact hmin_L a ha ⟨by omega, b, hgt, hab.symm⟩
  have hL_ge3 : 3 ≤ L := by
    by_contra hlt3
    rcases (by omega : L = 1 ∨ L = 2) with h1 | h2
    · rw [h1] at hi₀L; have hi0 : i₀ = 0 := by omega
      rw [hi0, h1, hseq_succ 0] at hi₀_eq; exact (hstep_adj 0).2.2.1 hi₀_eq
    · rw [h2] at hi₀L
      rcases (by omega : i₀ = 0 ∨ i₀ = 1) with hi0 | hi1
      · rw [hi0, h2, hseq_succ 1] at hi₀_eq; exact (hnext_spec (hstep_adj 0)).2.1 hi₀_eq.symm
      · rw [hi1, h2, hseq_succ 1] at hi₀_eq; exact (hstep_adj 1).2.2.1 hi₀_eq
  have hi₀_zero : i₀ = 0 := by
    by_contra hne0
    have hprev_mem : seq (L - 1) ∈ baseN (seq i₀) := by
      rw [hi₀_eq]
      have hLm : (L - 1) + 1 = L := by omega
      have hadj := hstep_adj (L - 1)
      have h2 : (stepPair^[L - 1] (w₀, w₁)).2 = seq L := by rw [← hseq_succ (L - 1), hLm]
      rw [h2] at hadj; exact Finset.mem_filter.mpr ⟨hadj.1, hbaseAdj_symm hadj⟩
    by_cases hi1L : i₀ + 1 < L
    · have hi_m : (i₀ - 1) + 1 = i₀ := by omega
      have hadj_i := hstep_adj (i₀ - 1)
      have h2_i : (stepPair^[i₀ - 1] (w₀, w₁)).2 = seq i₀ := by rw [← hseq_succ (i₀ - 1), hi_m]
      have hnext_i : seq (i₀ + 1) = nextOf (seq (i₀ - 1)) (seq i₀) := by
        rw [hseq_succ i₀]
        have : stepPair^[i₀] (w₀, w₁) = stepPair (stepPair^[i₀ - 1] (w₀, w₁)) := by
          conv_lhs => rw [← hi_m, Function.iterate_succ_apply']
        rw [this]; dsimp only [stepPair]; rw [h2_i]
      have hpair_i : baseN (seq i₀) = {seq (i₀ - 1), seq (i₀ + 1)} := by
        rw [hnext_i]; exact (hnext_spec (by rwa [h2_i] at hadj_i)).2.2
      rw [hpair_i, Finset.mem_insert, Finset.mem_singleton] at hprev_mem
      rcases hprev_mem with heq_prev | heq_next
      · exact hmin_L (L - 1) (by omega) ⟨by omega, i₀ - 1, by omega, heq_prev.symm⟩
      · have hidx := hnodup_L (L - 1) (by omega) (i₀ + 1) hi1L heq_next
        have hLm : (L - 1) + 1 = L := by omega
        have hnext_prev : seq L = nextOf (seq (L - 2)) (seq (L - 1)) := by
          have h1 : L - 1 = (L - 2) + 1 := by omega
          calc seq L = seq ((L - 1) + 1) := by rw [hLm]
            _ = (stepPair^[L - 1] (w₀, w₁)).2 := hseq_succ (L - 1)
            _ = (stepPair^[(L - 2) + 1] (w₀, w₁)).2 := by rw [h1]
            _ = nextOf (seq (L - 2)) (seq ((L - 2) + 1)) := by
                rw [Function.iterate_succ_apply']; dsimp only [stepPair]; rw [← hseq_succ (L - 2)]
            _ = nextOf (seq (L - 2)) (seq (L - 1)) := by rw [← h1]
        have hEq1 : L - 2 = i₀ := by omega
        rw [hEq1, ← hi₀_eq, hidx] at hnext_prev
        have hadj_curr := hstep_adj i₀
        rw [← hseq_succ i₀] at hadj_curr
        exact (hnext_spec hadj_curr).2.1 hnext_prev.symm
    · rw [show L - 1 = i₀ by omega] at hprev_mem
      exact (Finset.mem_filter.mp hprev_mem).2.2.2.1 rfl
  have hclose : seq L = seq 0 := by rw [hi₀_zero] at hi₀_eq; exact hi₀_eq.symm
  have hcyc_adj : ∀ k < L, baseAdj (seq k) (seq ((k + 1) % L)) := by
    intro k hk; have hadj := hstep_adj k; rw [← hseq_succ k] at hadj
    by_cases hk1 : k + 1 < L
    · rwa [Nat.mod_eq_of_lt hk1]
    · have hEq : k + 1 = L := by omega
      rwa [hEq, Nat.mod_self, ← hclose, ← hEq]
  have hL_ne3 : L ≠ 3 := by
    intro h3
    have h01 := hcyc_adj 0 (by omega)
    have h12 := hcyc_adj 1 (by omega)
    have h20 := hcyc_adj 2 (by omega)
    simp only [h3, show 1 % 3 = 1 by decide, show 2 % 3 = 2 by decide, Nat.mod_self] at h01 h12 h20
    obtain ⟨_, _, _, a₀, _, ht0⟩ := h01
    obtain ⟨_, _, _, a₁, _, ht1⟩ := h12
    obtain ⟨_, _, _, a₂, _, ht2⟩ := h20
    have ha01 : G.Adj (seq 0) (seq 1) :=
      ht0.1 (by simp) (by simp) fun h ↦ absurd (hnodup_L 0 (by omega) 1 (by omega) h) (by decide)
    have ha12 : G.Adj (seq 1) (seq 2) :=
      ht1.1 (by simp) (by simp) fun h ↦ absurd (hnodup_L 1 (by omega) 2 (by omega) h) (by decide)
    have ha02 : G.Adj (seq 0) (seq 2) :=
      (ht2.1 (by simp) (by simp) fun h ↦ absurd (hnodup_L 2 (by omega) 0 (by omega) h)
        (by decide)).symm
    have htri012 : G.IsNClique 3 ({seq 0, seq 1, seq 2} : Finset V) :=
      (_root_.SimpleGraph.is3Clique_iff).mpr ⟨seq 0, seq 1, seq 2, ha01, ha02, ha12, rfl⟩
    have hsubS : ({seq 0, seq 1, seq 2} : Finset V) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx <;> (rw [hx]; exact (Finset.mem_sdiff.mp (hseq_B _)).1)
    obtain ⟨hO1, _, _⟩ := allSlow_triangle_structure G hcov hslow hsubS htri012
    obtain ⟨z, hzm⟩ := Finset.card_pos.mp
      (by omega : 0 < (({seq 0, seq 1, seq 2} : Finset V) ∩ orphanVertices G S).card)
    obtain ⟨hzT, hzO⟩ := Finset.mem_inter.mp hzm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
    rcases hzT with hz | hz | hz <;> (rw [hz] at hzO; exact (Finset.mem_sdiff.mp (hseq_B _)).2 hzO)
  have hL_ge4 : 4 ≤ L := by omega
  let apex (k : Fin L) : V := (hcyc_adj k.1 k.2).2.2.2.choose
  have hapex_spec (k : Fin L) :
      apex k ∈ O ∧ G.IsNClique 3 ({seq k.1, seq ((k.1 + 1) % L), apex k} : Finset V) :=
    (hcyc_adj k.1 k.2).2.2.2.choose_spec
  let triC (k : Fin L) : Finset V := {seq k.1, seq ((k.1 + 1) % L), apex k}
  have htriC_S (k : Fin L) : triC k ⊆ S := by
    intro x hx; simp only [triC, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp (hseq_B _)).1
    · exact (Finset.mem_sdiff.mp (hseq_B _)).1
    · exact (Finset.mem_filter.mp (hapex_spec k).1).1
  have htriC_sdiff (k : Fin L) : triC k \ O = {seq k.1, seq ((k.1 + 1) % L)} := by
    ext x; simp only [triC, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h, hxO⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hxO (hapex_spec k).1).elim
    · rcases h with rfl | rfl <;>
        [exact ⟨Or.inl rfl, (Finset.mem_sdiff.mp (hseq_B _)).2⟩;
         exact ⟨Or.inr (Or.inl rfl), (Finset.mem_sdiff.mp (hseq_B _)).2⟩]
  have hapex_inj : Function.Injective apex := by
    intro i j hij
    have hTeq := allSlow_orphan_unique_triangle G hcov hslow (hapex_spec i).1
      (htriC_S i) (hapex_spec i).2 (by simp [triC])
      (htriC_S j) (hapex_spec j).2 (by simp [triC, hij])
    have hBeq : triC i \ O = triC j \ O := congrArg (· \ O) hTeq
    rw [htriC_sdiff i, htriC_sdiff j] at hBeq
    have hmem : seq i.1 ∈ ({seq j.1, seq ((j.1 + 1) % L)} : Finset V) :=
      hBeq ▸ Finset.mem_insert_self _ _
    have hmem2 : seq ((i.1 + 1) % L) ∈ ({seq j.1, seq ((j.1 + 1) % L)} : Finset V) :=
      hBeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hmem2
    rcases hmem with h1 | h1
    · exact Fin.ext (hnodup_L i.1 i.2 j.1 j.2 h1)
    · have hmod_step : ∀ a < L, (a + 1) % L = if a + 1 < L then a + 1 else 0 := fun a ha ↦ by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [show a + 1 = L by omega, Nat.mod_self]
      have hij1 := hnodup_L i.1 i.2 ((j.1 + 1) % L) (Nat.mod_lt _ (by omega)) h1
      have hi_lt := i.2; have hj_lt := j.2
      rw [hmod_step j.1 j.2] at hij1
      rcases hmem2 with h2 | h2
      · have h2' := hnodup_L ((i.1 + 1) % L) (Nat.mod_lt _ (by omega)) j.1 j.2 h2
        rw [hmod_step i.1 i.2] at h2'; split_ifs at hij1 h2' <;> omega
      · have h2' := hnodup_L ((i.1 + 1) % L) (Nat.mod_lt _ (by omega))
          ((j.1 + 1) % L) (Nat.mod_lt _ (by omega)) h2
        rw [hmod_step i.1 i.2, hmod_step j.1 j.2] at h2'; split_ifs at hij1 h2' <;> omega
  let U : Finset V := (Finset.univ : Finset (Fin L)).biUnion fun k ↦ {seq k.1, apex k}
  have hU_sub_S : U ⊆ S := by
    intro x hx; obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxk
    rcases hxk with rfl | rfl
    · exact (Finset.mem_sdiff.mp (hseq_B _)).1
    · exact (Finset.mem_filter.mp (hapex_spec k).1).1
  have hU_nonempty : U.Nonempty :=
    ⟨seq 0, Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩⟩
  have htri_S_sdiff_U : TriCovered G (S \ U) := by
    intro x hx
    obtain ⟨hxS, hxnU⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨T, hTS, hxT, hT⟩ := hcov x hxS
    refine ⟨T, fun y hyT ↦ Finset.mem_sdiff.mpr ⟨hTS hyT, fun hyU ↦ ?_⟩, hxT, hT⟩
    obtain ⟨k, _, hyk⟩ := Finset.mem_biUnion.mp hyU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyk
    have hmem_triC_in_U : ∀ (m : Fin L), x ∈ triC m → False := fun m hxm ↦ by
      simp only [triC, Finset.mem_insert, Finset.mem_singleton] at hxm
      rcases hxm with rfl | rfl | rfl
      · exact hxnU (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, by simp⟩)
      · exact hxnU (Finset.mem_biUnion.mpr ⟨⟨(m.1 + 1) % L, Nat.mod_lt _ (by omega)⟩,
          Finset.mem_univ _, by simp⟩)
      · exact hxnU (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, by simp⟩)
    rcases hyk with rfl | rfl
    · let km : Fin L := ⟨(k.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
      have hkm_next : (km.1 + 1) % L = k.1 := by
        dsimp only [km]
        by_cases hk0 : k.1 = 0
        · rw [hk0]; simp [Nat.mod_eq_of_lt (by omega : L - 1 < L), show L - 1 + 1 = L by omega]
        · have h1 : (k.1 + L - 1) % L = k.1 - 1 := by
            rw [show k.1 + L - 1 = (k.1 - 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt k.2]
      have hk_in_km : seq k.1 ∈ triC km := by simp [triC, hkm_next]
      have hneq_km : triC k ≠ triC km := fun heq ↦ by
        have hhk : apex k ∈ triC km := heq ▸ (by simp [triC])
        simp only [triC, Finset.mem_insert, Finset.mem_singleton] at hhk
        rcases hhk with ha1 | ha2 | ha3
        · exact (Finset.mem_sdiff.mp (hseq_B _)).2 (ha1 ▸ (hapex_spec k).1)
        · exact (Finset.mem_sdiff.mp (hseq_B _)).2 (ha2 ▸ (hapex_spec k).1)
        · have hkeq : k.1 = km.1 := congrArg Fin.val (hapex_inj ha3)
          have hk_lt := k.2
          dsimp only [km] at hkeq
          by_cases hk0 : k.1 = 0
          · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)] at hkeq; omega
          · rw [show k.1 + L - 1 = (k.1 - 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hkeq
            omega
      rcases allSlow_base_at_most_two_triangles G hcov hslow (hseq_B k.1)
          (htriC_S k) (hapex_spec k).2 (by simp [triC])
          (htriC_S km) (hapex_spec km).2 hk_in_km
          hTS hT hyT with h12 | h13 | h23
      · exact hneq_km h12
      · exact hmem_triC_in_U k (h13 ▸ hxT)
      · exact hmem_triC_in_U km (h23 ▸ hxT)
    · have hTeq := allSlow_orphan_unique_triangle G hcov hslow (hapex_spec k).1
        (htriC_S k) (hapex_spec k).2 (by simp [triC]) hTS hT hyT
      exact hmem_triC_in_U k (hTeq ▸ hxT)
  let mkPairBlock (i : ℕ) (hi : i + 1 < L) : AnchoredVertexSet G :=
    let fi : Fin L := ⟨i, by omega⟩
    let fi1 : Fin L := ⟨i + 1, hi⟩
    { carrier := triC fi1 ∪ {apex fi}
      triangle := triC fi1
      triangle_sub := Finset.subset_union_left
      isThreeClique := (hapex_spec fi1).2
      outside_adj := by
        intro w hwU hwnT
        have hw_eq : w = apex fi :=
          Finset.mem_singleton.mp ((Finset.mem_union.mp hwU).resolve_left hwnT)
        subst hw_eq
        have hmod : (fi.1 + 1) % L = i + 1 := Nat.mod_eq_of_lt hi
        refine ⟨seq (i + 1), by simp [triC, fi1], ?_⟩
        exact (hapex_spec fi).2.1 (by simp) (by simp [hmod]) fun h ↦
          (Finset.mem_sdiff.mp (hseq_B (i + 1))).2 (h ▸ (hapex_spec fi).1) }
  have hPairBlock_fast (i : ℕ) (hi : i + 1 < L) : IsFastVertexSet G (mkPairBlock i hi) := by
    rw [isFastVertexSet_iff]
    refine Or.inr ((Finset.card_le_card (s := _) (t := {apex ⟨i, by omega⟩}) fun w hw ↦ ?_).trans
      (by simp))
    obtain ⟨hwU, hwnT⟩ := Finset.mem_sdiff.mp hw
    exact (Finset.mem_union.mp hwU).resolve_left hwnT
  have hPairBlock_carrier (i : ℕ) (hi : i + 1 < L) :
      (mkPairBlock i hi).carrier =
        {seq (i + 1), seq ((i + 2) % L), apex ⟨i + 1, hi⟩, apex ⟨i, by omega⟩} := by
    ext x; simp [mkPairBlock, triC, show (i + 1 + 1) = i + 2 by omega]
  have hB_vs_O : ∀ (a : ℕ) (b : Fin L), seq a ≠ apex b := fun a b h ↦
    (Finset.mem_sdiff.mp (hseq_B a)).2 (h ▸ (hapex_spec b).1)
  have hnodup_L' : ∀ {a b : ℕ}, seq a = seq b → a < L → b < L → a = b :=
    fun h ha hb ↦ hnodup_L _ ha _ hb h
  by_cases heven : L % 2 = 0
  · let q : ℕ := L / 2
    have hLq : L = 2 * q := by omega
    have hq_ge2 : 2 ≤ q := by omega
    have hmod_ev : ∀ j < q, (2 * j + 2) % L = if j + 1 < q then 2 * j + 2 else 0 := fun j hj ↦ by
      split_ifs with h
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show 2 * j + 2 = L by omega, Nat.mod_self]
    let C : List (AnchoredVertexSet G) :=
      (List.range q).attach.map fun ⟨j, hj⟩ ↦
        mkPairBlock (2 * j) (by have := List.mem_range.mp hj; omega)
    refine ⟨C, U, hU_nonempty, hU_sub_S, ?_, ?_, ?_, htri_S_sdiff_U⟩
    · rw [List.pairwise_map, List.pairwise_map]
      refine List.nodup_range.attach.pairwise_of_forall_ne fun ⟨j₁, hj₁⟩ _ ⟨j₂, hj₂⟩ _ hne_sub ↦ ?_
      have hne : j₁ ≠ j₂ := fun h ↦ hne_sub (Subtype.ext h)
      have hj₁' := List.mem_range.mp hj₁; have hj₂' := List.mem_range.mp hj₂
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [hPairBlock_carrier, hmod_ev j₁ hj₁'] at hx₁
      rw [hPairBlock_carrier, hmod_ev j₂ hj₂'] at hx₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
      rcases hx₁ with h1 | h1 | h1 | h1 <;> rw [h1] at hx₂ <;> rcases hx₂ with h | h | h | h
      all_goals
        first
        | exact hB_vs_O _ _ h
        | exact hB_vs_O _ _ h.symm
        | (have := congrArg Fin.val (hapex_inj h); dsimp only at this; omega)
        | (have := hnodup_L' h (by (try split_ifs); all_goals omega)
             (by (try split_ifs); all_goals omega)
           (try split_ifs at this); all_goals omega)
    · intro W hW
      obtain ⟨⟨j, hj⟩, _, rfl⟩ := List.mem_map.mp hW
      have hj' := List.mem_range.mp hj
      refine ⟨fun x hx ↦ ?_, hPairBlock_fast (2 * j) (by omega)⟩
      rw [hPairBlock_carrier] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Finset.mem_biUnion.mpr ⟨⟨2 * j + 1, by omega⟩, Finset.mem_univ _, by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨⟨(2 * j + 2) % L, Nat.mod_lt _ (by omega)⟩,
          Finset.mem_univ _, by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨⟨2 * j + 1, by omega⟩, Finset.mem_univ _, by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨⟨2 * j, by omega⟩, Finset.mem_univ _, by simp⟩
    · intro v hvU
      obtain ⟨k, _, hvk⟩ := Finset.mem_biUnion.mp hvU
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvk
      rcases hvk with rfl | rfl
      · by_cases hk0 : k.1 = 0
        · let j := q - 1
          have hj : j ∈ List.range q := List.mem_range.mpr (by omega)
          refine ⟨mkPairBlock (2 * j) (by omega),
            List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_attach _ _, rfl⟩, ?_⟩
          rw [hPairBlock_carrier, hk0, show (2 * j + 2) % L = 0 by
            rw [show 2 * j + 2 = L by omega, Nat.mod_self]]; simp
        · by_cases hodd : k.1 % 2 = 1
          · let j := k.1 / 2
            have hj : j ∈ List.range q := List.mem_range.mpr (by omega)
            refine ⟨mkPairBlock (2 * j) (by omega),
              List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_attach _ _, rfl⟩, ?_⟩
            rw [hPairBlock_carrier]
            exact Finset.mem_insert.mpr (Or.inl (congrArg seq (by omega)))
          · let j := k.1 / 2 - 1
            have hj : j ∈ List.range q := List.mem_range.mpr (by omega)
            refine ⟨mkPairBlock (2 * j) (by omega),
              List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_attach _ _, rfl⟩, ?_⟩
            rw [hPairBlock_carrier, show (2 * j + 2) % L = k.1 by
              rw [show 2 * j + 2 = k.1 by omega, Nat.mod_eq_of_lt k.2]]; simp
      · let j := k.1 / 2
        have hj : j ∈ List.range q := List.mem_range.mpr (by omega)
        refine ⟨mkPairBlock (2 * j) (by omega),
          List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_attach _ _, rfl⟩, ?_⟩
        rw [hPairBlock_carrier]
        by_cases hodd : k.1 % 2 = 1
        · have hk_eq : (⟨2 * j + 1, by omega⟩ : Fin L) = k :=
            Fin.ext (by dsimp only [j]; have := k.2; omega)
          simp [hk_eq]
        · have hk_eq : (⟨2 * j, by omega⟩ : Fin L) = k :=
            Fin.ext (by dsimp only [j]; have := k.2; omega)
          simp [hk_eq]
  · let q : ℕ := L / 2
    have hLq : L = 2 * q + 1 := by omega
    have hq_ge2 : 2 ≤ q := by omega
    let f0 : Fin L := ⟨0, by omega⟩
    let fLast : Fin L := ⟨2 * q, by omega⟩
    let fPrev : Fin L := ⟨2 * q - 1, by omega⟩
    have hLast_mod : (fLast.1 + 1) % L = 0 := by
      dsimp only [fLast]; rw [show 2 * q + 1 = L by omega, Nat.mod_self]
    have h0_mod : (f0.1 + 1) % L = 1 := Nat.mod_eq_of_lt (by dsimp only [f0]; omega)
    have hPrev_mod : (fPrev.1 + 1) % L = 2 * q := by
      dsimp only [fPrev]; rw [show 2 * q - 1 + 1 =
        2 * q by omega]; exact Nat.mod_eq_of_lt (by omega)
    let W0 : AnchoredVertexSet G :=
      { carrier := triC fLast ∪ {seq 1, apex f0, apex fPrev}
        triangle := triC fLast
        triangle_sub := Finset.subset_union_left
        isThreeClique := (hapex_spec fLast).2
        outside_adj := by
          intro w hwU hwnT
          have hwm := (Finset.mem_union.mp hwU).resolve_left hwnT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwm
          rcases hwm with rfl | rfl | rfl
          · exact ⟨seq 0, by simp [triC, hLast_mod], ((hapex_spec f0).2.1 (by simp [f0])
              (by simp [h0_mod]) fun h ↦ absurd (hnodup_L 0 (by omega) 1 (by omega) h)
                (by decide)).symm⟩
          · exact ⟨seq 0, by simp [triC, hLast_mod], ((hapex_spec f0).2.1 (by simp [f0]) (by simp)
              (hB_vs_O 0 f0)).symm⟩
          · exact ⟨seq (2 * q), by simp [triC, fLast], (hapex_spec fPrev).2.1 (by simp)
              (by simp [hPrev_mod]) (hB_vs_O (2 * q) fPrev).symm⟩ }
    have hW0_fast : IsFastVertexSet G W0 := by
      rw [isFastVertexSet_iff]
      refine Or.inl (le_trans ?_ (Finset.le_sup (f := outsideDeg G W0)
        (by simp [W0, triC, hLast_mod] : seq 0 ∈ W0.triangle)))
      have hsub : ({seq 1, apex f0} : Finset V) ⊆
          G.neighborFinset (seq 0) ∩ (W0.carrier \ W0.triangle) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx1 | hx2
        · rw [hx1]
          refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset (seq 0) (seq 1)).mpr
            ((hapex_spec f0).2.1 (Finset.mem_insert_self _ _) (by simp [h0_mod])
              fun h ↦ absurd (hnodup_L 0 (by omega) 1 (by omega) h) (by decide)),
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (by simp), ?_⟩⟩
          simp only [W0, triC, hLast_mod, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ by have := hnodup_L 1 (by omega) (2 * q) (by omega) h; omega,
            fun h ↦ absurd (hnodup_L 1 (by omega) 0 (by omega) h) (by decide), hB_vs_O 1 fLast⟩
        · rw [hx2]
          refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset (seq 0) (apex f0)).mpr
            ((hapex_spec f0).2.1 (Finset.mem_insert_self _ _) (by simp) (hB_vs_O 0 f0)),
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (by simp), ?_⟩⟩
          simp only [W0, triC, hLast_mod, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(hB_vs_O _ f0).symm, (hB_vs_O 0 f0).symm,
            fun h ↦ by have := congrArg Fin.val (hapex_inj h); dsimp [f0, fLast] at this; omega⟩
      exact (Finset.card_pair (hB_vs_O 1 f0)).symm.trans_le (Finset.card_le_card hsub)
    let rest : List (AnchoredVertexSet G) :=
      (List.range (q - 1)).attach.map fun ⟨j, hj⟩ ↦
        mkPairBlock (2 * j + 1) (by have := List.mem_range.mp hj; omega)
    let C : List (AnchoredVertexSet G) := W0 :: rest
    have hW0_carrier : W0.carrier =
        {seq (2 * q), seq 0, apex fLast, seq 1, apex f0, apex fPrev} := by
      change triC fLast ∪ {seq 1, apex f0, apex fPrev} = _
      dsimp only [triC]; rw [hLast_mod, show seq fLast.1 = seq (2 * q) from rfl]
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
    refine ⟨C, U, hU_nonempty, hU_sub_S, ?_, ?_, ?_, htri_S_sdiff_U⟩
    · simp only [C, List.map_cons, List.pairwise_cons]
      refine ⟨fun X hX ↦ ?_, ?_⟩
      · obtain ⟨W, hWrest, rfl⟩ := List.mem_map.mp hX
        obtain ⟨⟨j, hj⟩, _, rfl⟩ := List.mem_map.mp hWrest
        have hj' := List.mem_range.mp hj
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        rw [hW0_carrier] at hx0
        rw [hPairBlock_carrier, Nat.mod_eq_of_lt (by omega : 2 * j + 1 + 2 < L)] at hx1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hx1
        rcases hx0 with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] at hx1 <;>
          rcases hx1 with h | h | h | h
        all_goals
          first
          | exact hB_vs_O _ _ h
          | exact hB_vs_O _ _ h.symm
          | (have := congrArg Fin.val (hapex_inj h); dsimp [f0, fLast, fPrev] at this; omega)
          | (have := hnodup_L' h (by omega) (by omega); omega)
      · rw [List.pairwise_map, List.pairwise_map]
        refine List.nodup_range.attach.pairwise_of_forall_ne
          fun ⟨j₁, hj₁⟩ _ ⟨j₂, hj₂⟩ _ hne_sub ↦ ?_
        have hne : j₁ ≠ j₂ := fun h ↦ hne_sub (Subtype.ext h)
        have hj₁' := List.mem_range.mp hj₁; have hj₂' := List.mem_range.mp hj₂
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [hPairBlock_carrier, Nat.mod_eq_of_lt (by omega : 2 * j₁ + 1 + 2 < L)] at hx₁
        rw [hPairBlock_carrier, Nat.mod_eq_of_lt (by omega : 2 * j₂ + 1 + 2 < L)] at hx₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
        rcases hx₁ with h1 | h1 | h1 | h1 <;> rw [h1] at hx₂ <;> rcases hx₂ with h | h | h | h
        all_goals
          first
          | exact hB_vs_O _ _ h
          | exact hB_vs_O _ _ h.symm
          | (have := congrArg Fin.val (hapex_inj h); dsimp only at this; omega)
          | (have := hnodup_L' h (by omega) (by omega); omega)
    · intro W hW
      rcases List.mem_cons.mp hW with rfl | hWrest
      · refine ⟨fun x hx ↦ ?_, hW0_fast⟩
        rw [hW0_carrier] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_biUnion.mpr ⟨fLast, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
        · exact Finset.mem_biUnion.mpr ⟨f0, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
        · exact Finset.mem_biUnion.mpr ⟨fLast, Finset.mem_univ _, by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _,
            Finset.mem_insert_self _ _⟩
        · exact Finset.mem_biUnion.mpr ⟨f0, Finset.mem_univ _, by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨fPrev, Finset.mem_univ _, by simp⟩
      · obtain ⟨⟨j, hj⟩, _, rfl⟩ := List.mem_map.mp hWrest
        have hj' := List.mem_range.mp hj
        refine ⟨fun x hx ↦ ?_, hPairBlock_fast (2 * j + 1) (by omega)⟩
        rw [hPairBlock_carrier] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Finset.mem_biUnion.mpr ⟨⟨2 * j + 2, by omega⟩, Finset.mem_univ _, by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨⟨(2 * j + 3) % L, Nat.mod_lt _ (by omega)⟩,
            Finset.mem_univ _, by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨⟨2 * j + 2, by omega⟩, Finset.mem_univ _, by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨⟨2 * j + 1, by omega⟩, Finset.mem_univ _, by simp⟩
    · intro v hvU
      obtain ⟨k, _, hvk⟩ := Finset.mem_biUnion.mp hvU
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvk
      rcases hvk with rfl | rfl
      · by_cases hk_end : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 * q
        · refine ⟨W0, List.mem_cons_self, ?_⟩
          rw [hW0_carrier]; rcases hk_end with h | h | h <;> rw [h] <;> simp
        · push Not at hk_end
          let j := (k.1 - 2) / 2
          have hj : j ∈ List.range (q - 1) := List.mem_range.mpr (by omega)
          refine ⟨mkPairBlock (2 * j + 1) (by omega),
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_attach _ _, rfl⟩), ?_⟩
          rw [hPairBlock_carrier]
          by_cases hev : k.1 % 2 = 0
          · exact Finset.mem_insert.mpr (Or.inl (congrArg seq (by omega)))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl
              (congrArg seq (by rw [Nat.mod_eq_of_lt (by omega : 2 * j + 1 + 2 < L)]; omega)))))
      · by_cases hk_end : k.1 = 0 ∨ k.1 = 2 * q - 1 ∨ k.1 = 2 * q
        · refine ⟨W0, List.mem_cons_self, ?_⟩
          rw [hW0_carrier]
          rcases hk_end with h | h | h
          · have hk_eq : k = f0 := Fin.ext h; simp [hk_eq]
          · have hk_eq : k = fPrev := Fin.ext h; simp [hk_eq]
          · have hk_eq : k = fLast := Fin.ext h; simp [hk_eq]
        · push Not at hk_end
          let j := (k.1 - 1) / 2
          have hj : j ∈ List.range (q - 1) := List.mem_range.mpr (by omega)
          refine ⟨mkPairBlock (2 * j + 1) (by omega),
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_attach _ _, rfl⟩), ?_⟩
          rw [hPairBlock_carrier]
          by_cases hodd : k.1 % 2 = 1
          · have hk_eq : (⟨2 * j + 1, by omega⟩ : Fin L) = k :=
              Fin.ext (by dsimp only [j]; have := k.2; omega)
            simp [hk_eq]
          · have hk_eq : (⟨2 * j + 1 + 1, by omega⟩ : Fin L) = k :=
              Fin.ext (by dsimp only [j]; have := k.2; omega)
            simp [hk_eq]

/-- **Lemma 12** (`generalexactalgorithm.tex:249-251`): every finite graph `G` in which every vertex
belongs to a triangle decomposes into a pairwise-disjoint family of fast triangle-anchored vertex
sets covering `V`. -/
theorem exists_fast_vertex_set_decomposition (htri : EveryVertexInTriangle G) :
    ∃ H : List (AnchoredVertexSet G),
      (H.map AnchoredVertexSet.carrier).Pairwise Disjoint ∧
      (∀ v : V, ∃ W ∈ H, v ∈ W.carrier) ∧
      ∀ W ∈ H, IsFastVertexSet G W := by
  classical
  have hrec : ∀ (n : ℕ) (S : Finset V), S.card ≤ n → TriCovered G S →
      ∃ H : List (AnchoredVertexSet G),
        (H.map AnchoredVertexSet.carrier).Pairwise Disjoint ∧
        (∀ W ∈ H, W.carrier ⊆ S ∧ IsFastVertexSet G W) ∧
        ∀ v ∈ S, ∃ W ∈ H, v ∈ W.carrier := by
    intro n
    induction n with
    | zero =>
      intro S hS0 _
      have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hSe; exact ⟨[], by simp, by simp, by simp⟩
    | succ n ih =>
      intro S hSn hcov
      by_cases hSe : S = ∅
      · subst hSe; exact ⟨[], by simp, by simp, by simp⟩
      · have hSnon : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
        by_cases hslow : AllTrianglesSlow G S
        · obtain ⟨C, U, ⟨u₀, hu₀U⟩, hUS, hCdisj, hCfast, hCcov, hcov'⟩ :=
            allSlow_extract_cycle_fast_sets G hSnon hcov hslow
          have hcard_lt : (S \ U).card ≤ n := by
            have := Finset.card_lt_card (Finset.sdiff_ssubset hUS ⟨u₀, hu₀U⟩); omega
          obtain ⟨H', hH'disj, hH'fast, hH'cov⟩ := ih (S \ U) hcard_lt hcov'
          refine ⟨C ++ H', ?_, ?_, ?_⟩
          · rw [List.map_append, List.pairwise_append]
            refine ⟨hCdisj, hH'disj, fun A hA B hB ↦ ?_⟩
            obtain ⟨WA, hWA, rfl⟩ := List.mem_map.mp hA
            obtain ⟨WB, hWB, rfl⟩ := List.mem_map.mp hB
            rw [Finset.disjoint_left]
            exact fun x hxA hxB ↦
              (Finset.mem_sdiff.mp ((hH'fast WB hWB).1 hxB)).2 ((hCfast WA hWA).1 hxA)
          · intro W hW
            rcases List.mem_append.mp hW with hWC | hWH'
            · exact ⟨(hCfast W hWC).1.trans hUS, (hCfast W hWC).2⟩
            · exact ⟨(hH'fast W hWH').1.trans Finset.sdiff_subset, (hH'fast W hWH').2⟩
          · intro v hvS
            by_cases hvU : v ∈ U
            · obtain ⟨W, hWC, hvW⟩ := hCcov v hvU
              exact ⟨W, List.mem_append_left _ hWC, hvW⟩
            · obtain ⟨W, hWH', hvW⟩ := hH'cov v (Finset.mem_sdiff.mpr ⟨hvS, hvU⟩)
              exact ⟨W, List.mem_append_right _ hWH', hvW⟩
        · simp only [AllTrianglesSlow, not_forall, not_and_or, not_le] at hslow
          obtain ⟨T, hTS, hT, hfastT⟩ := hslow
          let W := mkOrphanSet G hcov hTS hT
          have hWfast : IsFastVertexSet G W :=
            isFastVertexSet_mkOrphanSet G hcov hTS hT
              (hfastT.imp (by omega) fun ⟨v, hvT, hv2⟩ ↦ ⟨v, hvT, by omega⟩)
          have hWS : W.carrier ⊆ S := Finset.union_subset hTS fun x hx ↦
            (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hx).1).1
          have hcard_lt : (S \ W.carrier).card ≤ n := by
            obtain ⟨v₀, hv₀T⟩ := Finset.card_pos.mp (by rw [hT.2]; decide)
            have := Finset.card_lt_card (Finset.sdiff_ssubset hWS ⟨v₀, W.triangle_sub hv₀T⟩); omega
          obtain ⟨H', hH'disj, hH'fast, hH'cov⟩ :=
            ih (S \ W.carrier) hcard_lt (triCovered_sdiff_mkOrphanSet G hcov hTS hT)
          refine ⟨W :: H', ?_, ?_, ?_⟩
          · simp only [List.map_cons, List.pairwise_cons]
            refine ⟨fun B hB ↦ ?_, hH'disj⟩
            obtain ⟨WB, hWB, rfl⟩ := List.mem_map.mp hB
            rw [Finset.disjoint_left]
            exact fun x hxW hxB ↦ (Finset.mem_sdiff.mp ((hH'fast WB hWB).1 hxB)).2 hxW
          · intro U hU
            rcases List.mem_cons.mp hU with rfl | hUH'
            · exact ⟨hWS, hWfast⟩
            · exact ⟨(hH'fast U hUH').1.trans Finset.sdiff_subset, (hH'fast U hUH').2⟩
          · intro v hvS
            by_cases hvW : v ∈ W.carrier
            · exact ⟨W, List.mem_cons_self, hvW⟩
            · obtain ⟨U, hUH', hvU⟩ := hH'cov v (Finset.mem_sdiff.mpr ⟨hvS, hvW⟩)
              exact ⟨U, List.mem_cons_of_mem _ hUH', hvU⟩
  have hcovUniv : TriCovered G Finset.univ := fun v _ ↦ by
    obtain ⟨T, hvT, hT⟩ := htri v
    exact ⟨T, Finset.subset_univ T, hvT, hT⟩
  obtain ⟨H, hdisj, hfast, hcovH⟩ := hrec (Fintype.card V) Finset.univ le_rfl hcovUniv
  exact ⟨H, hdisj, fun v ↦ hcovH v (Finset.mem_univ v), fun W hW ↦ (hfast W hW).2⟩

/-- Fast-partition product bound (`generalexactalgorithm.tex:257-261`): for any pairwise-disjoint
family `H` of fast `AnchoredVertexSet`s, total branching-plus-`(3,2)`-CSP work per seeded instance
is bounded by `1.2972 ^ |V|`. -/
theorem fast_partition_work_le_12972 (H : List (AnchoredVertexSet G))
    (hdisj : (H.map AnchoredVertexSet.carrier).Pairwise Disjoint)
    (hfast : ∀ W ∈ H, IsFastVertexSet G W) :
    (H.map (blockFactor G)).prod ≤ (1.2972 : ℝ) ^ Fintype.card V := by
  have hsum_le : (H.map fun W ↦ W.carrier.card).sum ≤ Fintype.card V := by
    have haux : ∀ (L : List (Finset V)), L.Pairwise Disjoint →
        (L.map Finset.card).sum = (L.foldr (· ∪ ·) (∅ : Finset V)).card := by
      intro L hL; induction L with
      | nil => simp
      | cons A As ih =>
        rw [List.pairwise_cons] at hL
        simp only [List.map_cons, List.sum_cons, List.foldr_cons]
        have hd : Disjoint A (As.foldr (· ∪ ·) (∅ : Finset V)) := by
          have hA : ∀ C ∈ As, Disjoint A C := hL.1
          clear ih hL; induction As with
          | nil => simp
          | cons B Bs ihB =>
            simp only [List.foldr_cons, Finset.disjoint_union_right]
            exact ⟨hA B List.mem_cons_self,
              ihB fun C hC ↦ hA C (List.mem_cons_of_mem B hC)⟩
        rw [Finset.card_union_of_disjoint hd, ih hL.2]
    rw [show (H.map fun W ↦ W.carrier.card) =
      (H.map AnchoredVertexSet.carrier).map Finset.card by rw [List.map_map]; rfl, haux _ hdisj]
    exact Finset.card_le_univ _
  have hprod : ∀ (L : List (AnchoredVertexSet G)), (∀ W ∈ L, IsFastVertexSet G W) →
      (L.map (blockFactor G)).prod ≤ (1.2972 : ℝ) ^ (L.map fun W ↦ W.carrier.card).sum := by
    intro L hL; induction L with
    | nil => simp
    | cons W Ws ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      have hWs_nonneg : 0 ≤ (Ws.map (blockFactor G)).prod :=
        List.prod_nonneg fun x hx ↦ by
          obtain ⟨U, _, rfl⟩ := List.mem_map.mp hx
          exact blockFactor_nonneg G U
      exact mul_le_mul (vertexCost_lt_12972_of_isFastVertexSet G (hL W List.mem_cons_self)).1.le
        (ih fun U hU ↦ hL U (List.mem_cons_of_mem W hU)) hWs_nonneg (by positivity)
  exact (hprod H hfast).trans (pow_le_pow_right₀ (by norm_num) hsum_le)

end FastDecomposition

/-- **Theorem 13** (`generalexactalgorithm.tex:259-261`): `StableCutset` is decidable in time
`O*(1.2972^n)` on multi-tape Turing machines. -/
theorem decidableInExpTime_StableCutset_12972 :
    Cslib.Complexity.DecidableInExpTime StableCutset Cslib.Complexity.encGraph
      Graph.numVertices (Real.logb 2 (1.2972 : ℝ)) :=
  decidableInSubexpTime_StableCutset _ (Real.logb_pos (by norm_num) (by norm_num))

end Papers.arxiv_2510_09432
