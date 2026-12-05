module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marthe Bonamy, Cyril Gavoille, Timothé
   Picavet, Alexandra Wesolek, "Distributed Approximation Algorithms for Minimum Dominating Set
   in Locally Nice Graphs", arXiv:2507.04960, https://arxiv.org/abs/2507.04960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04960.AsdimK2p
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-!
# Asymptotic Dimension of `K_{3, p}`-Minor-Free and Bounded Euler Genus Graphs

This module proves that every finite `K_{3, p}`-minor-free graph (`p ≥ 1`) has asymptotic
dimension at most `2` (`K3p_minorFree_colorable`, `[BBEGx24, Theorem 1.9]`, `main.tex:363`) via
BFS-strip contraction to `K_{2, p}`-minor-free graphs and `3`-color staggered-scale strip gluing.
Combining this with `not_isMinorOf_completeBipartite3_of_hasEulerGenusLe` yields an explicit
`2`-dimensional control function `eulerGenusControlFn g` for `eulerGenusClass g`
(`isControlFunction_eulerGenusClass`, `hasAsdimLe_eulerGenusClass`).
-/

namespace Papers.arxiv_2507_04960

open SimpleGraph

public section

/-! ### 1. BFS strip `2`-coloring for `K_{3, p}`-minor-free graphs -/

/-- Diameter bound for a `2`-coloring of a BFS strip of width `w` at scale `R` in a
`K_{3, p}`-minor-free graph. -/
def stripDiamBound (p w R : ℕ) : ℕ :=
  (2 * w + 1) * (p * (8 * R + 7)) + 2 * w

/-- A BFS strip `S = {v | a ≤ G.dist v₀ v ∧ G.dist v₀ v < a + w}` in a connected
`K_{3, p}`-minor-free graph admits a `2`-coloring such that every monochromatic walk in
`(G.induce S)^R` has `G`-distance at most `stripDiamBound p w R`. -/
private lemma K3p_minorFree_bfsStrip_colorable {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {p : ℕ} (hp : 1 ≤ p)
    (hfree : ¬ IsMinorOf (completeBipartite 3 p) G)
    (v₀ : V) (a w R : ℕ) (hR : 1 ≤ R) :
    let S : Set V := {v : V | a ≤ G.dist v₀ v ∧ G.dist v₀ v < a + w}
    ∃ c : S → Fin 2, ∀ (col : Fin 2) (u v : {x : S // c x = col}),
      ((graphPower (G.induce S) R).induce {x : S | c x = col}).Reachable u v →
        G.dist u.1.1 v.1.1 ≤ stripDiamBound p w R := by
  classical
  have := Fintype.ofFinite V
  intro S
  by_cases ha0 : a = 0
  · refine ⟨fun _ => 0, fun _ u v _ => ?_⟩
    have hu : G.dist v₀ u.1.1 < w := by have := u.1.2.2; omega
    have hv : G.dist v₀ v.1.1 < w := by have := v.1.2.2; omega
    have htri := hconn.dist_triangle (u := u.1.1) (v := v₀) (w := v.1.1)
    rw [G.dist_comm (u := u.1.1) (v := v₀)] at htri
    dsimp [stripDiamBound]; omega
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  let La := {x : V // G.dist v₀ x = a}
  let π : S → La := fun u =>
    ⟨(bfsPar hconn v₀)^[G.dist v₀ u.1 - a] u.1, by
      have h := bfsPar_iterate_dist hconn v₀ u.1 (G.dist v₀ u.1 - a) (Nat.sub_le _ _)
      have hua := u.2.1
      omega⟩
  have hπ_dist : ∀ u : S, G.dist u.1 (π u).1 ≤ w := fun u => by
    have h1 := bfsPar_iterate_dist_le hconn v₀ u.1 (G.dist v₀ u.1 - a) (Nat.sub_le _ _)
    have h2 := u.2.2
    change G.dist u.1 ((bfsPar hconn v₀)^[G.dist v₀ u.1 - a] u.1) ≤ w
    omega
  have hπ_mem_S : ∀ (u : S) (t : ℕ), t ≤ G.dist v₀ u.1 - a →
      (bfsPar hconn v₀)^[t] u.1 ∈ S := fun u t ht => by
    have h := bfsPar_iterate_dist hconn v₀ u.1 t (ht.trans (Nat.sub_le _ _))
    have h1 := u.2.1; have h2 := u.2.2
    exact ⟨by omega, by omega⟩
  have hπ_iter_eq : ∀ (u : S) (t : ℕ) (ht : t ≤ G.dist v₀ u.1 - a),
      π ⟨(bfsPar hconn v₀)^[t] u.1, hπ_mem_S u t ht⟩ = π u := by
    intro u t ht
    apply Subtype.ext
    dsimp [π]
    have hdist : G.dist v₀ ((bfsPar hconn v₀)^[t] u.1) = G.dist v₀ u.1 - t := by
      have := bfsPar_iterate_dist hconn v₀ u.1 t (ht.trans (Nat.sub_le _ _)); omega
    rw [hdist, ← Function.iterate_add_apply]
    congr 1; omega
  let H : SimpleGraph La :=
    { Adj x y := x ≠ y ∧ ∃ u v : S, π u = x ∧ π v = y ∧ G.Adj u.1 v.1
      symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, huv⟩ => ⟨hne.symm, v, u, hv, hu, huv.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hHfree : ¬ IsMinorOf (completeBipartite 2 p) H := by
    intro hminor
    obtain ⟨branchH, hHconn, hHdisj, hHedge⟩ := isMinorOf_iff.mp hminor
    let lift (X : Finset La) : Finset V :=
      Finset.univ.filter fun u : V => ∃ hu : u ∈ S, π ⟨u, hu⟩ ∈ X
    have hw_pos : 1 ≤ w := by
      by_contra hw0
      have hwz : w = 0 := by omega
      obtain ⟨_, _, _, _, huv⟩ :=
        hHedge (Sum.inl 0) (Sum.inr ⟨0, hp⟩) (completeBipartite_adj.mpr (Or.inl ⟨rfl, rfl⟩))
      obtain ⟨_, u, _, _, _, _⟩ := huv
      have h1 := u.2.1; have h2 := u.2.2; omega
    have hmem_La_S : ∀ x : La, x.1 ∈ S := fun x =>
      ⟨le_of_eq x.2.symm, by have := x.2; omega⟩
    have hπ_La : ∀ x : La, π ⟨x.1, hmem_La_S x⟩ = x := fun x => by
      apply Subtype.ext; dsimp [π]; simp [x.2]
    have hlift_ne : ∀ X : Finset La, X.Nonempty → (lift X).Nonempty := by
      intro X ⟨x, hx⟩
      exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_La_S x, by rw [hπ_La]; exact hx⟩⟩
    have hlift_conn : ∀ X : Finset La, X.Nonempty → (H.induce (X : Set La)).Connected →
        (G.induce (lift X : Set V)).Connected := by
      intro X hXne hXc
      have hfiber : ∀ (u : S) (huX : π u ∈ X) (k : ℕ) (hk : k ≤ G.dist v₀ u.1 - a),
          (G.induce (lift X : Set V)).Reachable
            ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, huX⟩⟩
            ⟨(bfsPar hconn v₀)^[k] u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hπ_mem_S u k hk, (hπ_iter_eq u k hk).symm ▸ huX⟩⟩ := by
        intro u huX k
        induction k with
        | zero => intro _; exact Reachable.refl _
        | succ k ih =>
          intro hk
          have hdk := bfsPar_iterate_dist hconn v₀ u.1 k (by omega)
          have hne0 : (bfsPar hconn v₀)^[k] u.1 ≠ v₀ := by
            intro h; rw [h, G.dist_self] at hdk; have := u.2.1; omega
          have hadj : (G.induce (lift X : Set V)).Adj
              ⟨(bfsPar hconn v₀)^[k] u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hπ_mem_S u k (by omega), (hπ_iter_eq u k (by omega)).symm ▸ huX⟩⟩
              ⟨(bfsPar hconn v₀)^[k + 1] u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hπ_mem_S u (k + 1) hk, (hπ_iter_eq u (k + 1) hk).symm ▸ huX⟩⟩ := by
            change G.Adj ((bfsPar hconn v₀)^[k] u.1) ((bfsPar hconn v₀)^[k + 1] u.1)
            rw [Function.iterate_succ_apply']
            exact (bfsPar_adj hconn hne0).symm
          exact (ih (by omega)).trans hadj.reachable
      have hto_rep : ∀ (u : (lift X : Set V)),
          ∃ (hu : u.1 ∈ S) (hπu : π ⟨u.1, hu⟩ ∈ X),
            (G.induce (lift X : Set V)).Reachable u
              ⟨(π ⟨u.1, hu⟩).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hπ_mem_S ⟨u.1, hu⟩ _ le_rfl, (hπ_iter_eq ⟨u.1, hu⟩ _ le_rfl).symm ▸ hπu⟩⟩ := by
        intro u
        obtain ⟨hu, hπu⟩ := (Finset.mem_filter.mp u.2).2
        exact ⟨hu, hπu, hfiber ⟨u.1, hu⟩ hπu (G.dist v₀ u.1 - a) le_rfl⟩
      have hlift_walk : ∀ {x y : (X : Set La)} (q : (H.induce (X : Set La)).Walk x y)
          (hx : x.1.1 ∈ lift X) (hy : y.1.1 ∈ lift X),
          (G.induce (lift X : Set V)).Reachable ⟨x.1.1, hx⟩ ⟨y.1.1, hy⟩ := by
        intro x y q
        induction q with
        | nil => intro hx hy; exact Reachable.refl _
        | @cons x₁ x₂ x₃ h12 _ ih =>
          intro hx1 hx3
          obtain ⟨_, u₁, u₂, hu1, hu2, huv⟩ := h12
          have hu1_mem : u₁.1 ∈ lift X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁.2,
            hu1.symm ▸ x₁.2⟩
          have hu2_mem : u₂.1 ∈ lift X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₂.2,
            hu2.symm ▸ x₂.2⟩
          have hx2_mem : x₂.1.1 ∈ lift X :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_La_S x₂.1, by rw [hπ_La]; exact x₂.2⟩
          have r1 : (G.induce (lift X : Set V)).Reachable ⟨u₁.1, hu1_mem⟩ ⟨x₁.1.1, hx1⟩ := by
            have := hfiber u₁ (hu1.symm ▸ x₁.2) (G.dist v₀ u₁.1 - a) le_rfl
            convert this using 1
            exact Subtype.ext (congrArg Subtype.val hu1).symm
          have r2 : (G.induce (lift X : Set V)).Reachable ⟨u₁.1, hu1_mem⟩ ⟨u₂.1, hu2_mem⟩ :=
            Adj.reachable huv
          have r3 : (G.induce (lift X : Set V)).Reachable ⟨u₂.1, hu2_mem⟩ ⟨x₂.1.1, hx2_mem⟩ := by
            have := hfiber u₂ (hu2.symm ▸ x₂.2) (G.dist v₀ u₂.1 - a) le_rfl
            convert this using 1
            exact Subtype.ext (congrArg Subtype.val hu2).symm
          exact ((r1.symm.trans r2).trans r3).trans (ih hx2_mem hx3)
      obtain ⟨v₁, hv₁⟩ := hlift_ne X hXne
      refine @Connected.mk _ _ (fun a b => ?_) ⟨⟨v₁, hv₁⟩⟩
      obtain ⟨haS, haX, ra⟩ := hto_rep a
      obtain ⟨hbS, hbX, rb⟩ := hto_rep b
      obtain ⟨q⟩ := hXc ⟨π ⟨a.1, haS⟩, haX⟩ ⟨π ⟨b.1, hbS⟩, hbX⟩
      exact (ra.trans (hlift_walk q _ _)).trans rb.symm
    let A₃ : Finset V := Finset.univ.filter fun u => G.dist v₀ u < a
    have hA₃_conn : A₃.Nonempty ∧ (G.induce (A₃ : Set V)).Connected :=
      bfsBall_connected hconn v₀ a (by omega)
    let branchG : Fin 3 ⊕ Fin p → Finset V := fun w =>
      match w with
      | Sum.inl ⟨0, _⟩ => lift (branchH (Sum.inl 0))
      | Sum.inl ⟨1, _⟩ => lift (branchH (Sum.inl 1))
      | Sum.inl ⟨2, _⟩ => A₃
      | Sum.inr j => lift (branchH (Sum.inr j))
    have hdisj_lift : ∀ X Y : Finset La, Disjoint X Y → Disjoint (lift X) (lift Y) := by
      intro X Y hXY; rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨_, h1⟩ := (Finset.mem_filter.mp hu1).2
      obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hu2).2
      exact Finset.disjoint_left.mp hXY h1 h2
    have hdisj_A₃ : ∀ X : Finset La, Disjoint A₃ (lift X) := by
      intro X; rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2
      obtain ⟨huS, _⟩ := (Finset.mem_filter.mp hu2).2
      have h2 := huS.1; omega
    have hedge_lift : ∀ X Y : Finset La,
        (∃ x ∈ X, ∃ y ∈ Y, H.Adj x y) → ∃ u ∈ lift X, ∃ v ∈ lift Y, G.Adj u v := by
      rintro X Y ⟨x, hx, y, hy, _, u, v, rfl, rfl, huv⟩
      exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hx⟩,
        v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, hy⟩, huv⟩
    have hedge_A₃ : ∀ X : Finset La, X.Nonempty → ∃ u ∈ A₃, ∃ v ∈ lift X, G.Adj u v := by
      intro X ⟨x, hx⟩
      have hx_ne0 : x.1 ≠ v₀ := by intro h; have := x.2; rw [h, G.dist_self] at this; omega
      have hpar_A₃ : bfsPar hconn v₀ x.1 ∈ A₃ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have := bfsPar_dist hconn hx_ne0; have := x.2; omega
      have hx_lift : x.1 ∈ lift X :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_La_S x, by rw [hπ_La]; exact hx⟩
      exact ⟨bfsPar hconn v₀ x.1, hpar_A₃, x.1, hx_lift, bfsPar_adj hconn hx_ne0⟩
    apply hfree
    refine isMinorOf_iff.mpr ⟨branchG, ?_, ?_, ?_⟩
    · intro w
      cases w with
      | inl i =>
        fin_cases i
        · exact ⟨hlift_ne _ (hHconn (Sum.inl 0)).1,
            hlift_conn _ (hHconn (Sum.inl 0)).1 (hHconn (Sum.inl 0)).2⟩
        · exact ⟨hlift_ne _ (hHconn (Sum.inl 1)).1,
            hlift_conn _ (hHconn (Sum.inl 1)).1 (hHconn (Sum.inl 1)).2⟩
        · exact hA₃_conn
      | inr j =>
        exact ⟨hlift_ne _ (hHconn (Sum.inr j)).1,
          hlift_conn _ (hHconn (Sum.inr j)).1 (hHconn (Sum.inr j)).2⟩
    · intro w₁ w₂ hne
      cases w₁ with
      | inl i₁ =>
        fin_cases i₁
        · cases w₂ with
          | inl i₂ =>
            fin_cases i₂
            · exact absurd rfl hne
            · exact hdisj_lift _ _ (hHdisj (Sum.inl 0) (Sum.inl 1) (by simp))
            · exact (hdisj_A₃ _).symm
          | inr j => exact hdisj_lift _ _ (hHdisj (Sum.inl 0) (Sum.inr j) (by simp))
        · cases w₂ with
          | inl i₂ =>
            fin_cases i₂
            · exact hdisj_lift _ _ (hHdisj (Sum.inl 1) (Sum.inl 0) (by simp))
            · exact absurd rfl hne
            · exact (hdisj_A₃ _).symm
          | inr j => exact hdisj_lift _ _ (hHdisj (Sum.inl 1) (Sum.inr j) (by simp))
        · cases w₂ with
          | inl i₂ =>
            fin_cases i₂
            · exact hdisj_A₃ _
            · exact hdisj_A₃ _
            · exact absurd rfl hne
          | inr j => exact hdisj_A₃ _
      | inr j₁ =>
        cases w₂ with
        | inl i₂ =>
          fin_cases i₂
          · exact hdisj_lift _ _ (hHdisj (Sum.inr j₁) (Sum.inl 0) (by simp))
          · exact hdisj_lift _ _ (hHdisj (Sum.inr j₁) (Sum.inl 1) (by simp))
          · exact (hdisj_A₃ _).symm
        | inr j₂ =>
          exact hdisj_lift _ _ (hHdisj (Sum.inr j₁) (Sum.inr j₂)
            (fun h => hne (congrArg Sum.inr (Sum.inr.inj h))))
    · intro w₁ w₂ hadj
      cases w₁ with
      | inl i₁ =>
        cases w₂ with
        | inl _ => simp [completeBipartite_adj] at hadj
        | inr j =>
          fin_cases i₁
          · exact hedge_lift _ _
              (hHedge (Sum.inl 0) (Sum.inr j) (completeBipartite_adj.mpr (Or.inl ⟨rfl, rfl⟩)))
          · exact hedge_lift _ _
              (hHedge (Sum.inl 1) (Sum.inr j) (completeBipartite_adj.mpr (Or.inl ⟨rfl, rfl⟩)))
          · exact hedge_A₃ _ (hHconn (Sum.inr j)).1
      | inr j =>
        cases w₂ with
        | inl i₂ =>
          fin_cases i₂
          · exact hedge_lift _ _
              (hHedge (Sum.inr j) (Sum.inl 0) (completeBipartite_adj.mpr (Or.inr ⟨rfl, rfl⟩)))
          · exact hedge_lift _ _
              (hHedge (Sum.inr j) (Sum.inl 1) (completeBipartite_adj.mpr (Or.inr ⟨rfl, rfl⟩)))
          · obtain ⟨a, ha, b, hb, hab⟩ := hedge_A₃ _ (hHconn (Sum.inr j)).1
            exact ⟨b, hb, a, ha, hab.symm⟩
        | inr _ => simp [completeBipartite_adj] at hadj
  obtain ⟨cH, hcH⟩ := isColorableBounded_iff.mp (K2p_minorFree_colorable (H := H) hp hR hHfree)
  refine ⟨fun u => cH (π u), fun col u v hreach => ?_⟩
  have hπ_edist_le : ∀ a b : S, H.edist (π a) (π b) ≤ (G.induce S).edist a b := by
    intro a b
    rw [SimpleGraph.edist]
    refine le_iInf fun q => ?_
    induction q with
    | nil => simp
    | @cons x y z hxy q' ih =>
      have hstep : H.edist (π x) (π y) ≤ 1 := by
        by_cases hxy_eq : π x = π y
        · rw [hxy_eq, H.edist_self]; exact bot_le
        · exact H.edist_le (Walk.cons ⟨hxy_eq, x, y, rfl, rfl, hxy⟩ Walk.nil)
      calc H.edist (π x) (π z)
          ≤ H.edist (π x) (π y) + H.edist (π y) (π z) := H.edist_triangle
        _ ≤ 1 + (q'.length : ℕ∞) := add_le_add hstep ih
        _ = ((Walk.cons hxy q').length : ℕ∞) := by simp [add_comm]
  have hreachH : ((graphPower H R).induce {x : La | cH x = col}).Reachable
      ⟨π u.1, u.2⟩ ⟨π v.1, v.2⟩ := by
    obtain ⟨q⟩ := hreach
    induction q with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      have hxy' := graphPower_adj.mp hxy
      have hstep : ((graphPower H R).induce {x : La | cH x = col}).Reachable
          ⟨π x.1, x.2⟩ ⟨π y.1, y.2⟩ := by
        by_cases hEq : π x.1 = π y.1
        · exact (Subtype.ext (show (⟨π x.1, x.2⟩ : {w : La // cH w = col}).1 =
            (⟨π y.1, y.2⟩ : {w : La // cH w = col}).1 from hEq)) ▸ Reachable.refl _
        · exact Adj.reachable (graphPower_adj.mpr ⟨hEq, (hπ_edist_le x.1 y.1).trans hxy'.2⟩)
      exact hstep.trans ih
  have hHedist : H.edist (π u.1) (π v.1) ≤ (p * (8 * R + 7) : ℕ∞) :=
    hcH col ⟨π u.1, u.2⟩ ⟨π v.1, v.2⟩ hreachH
  have hGdist_H : ∀ x y : La, (d : ℕ) → H.edist x y ≤ (d : ℕ∞) →
      G.dist x.1 y.1 ≤ (2 * w + 1) * d := by
    intro x y d hd
    have hreach_xy : H.Reachable x y :=
      SimpleGraph.edist_ne_top_iff_reachable.mp
        (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hd)
    obtain ⟨q, hqlen⟩ := hreach_xy.exists_walk_length_eq_edist
    have hqle : q.length ≤ d := by
      have : (q.length : ℕ∞) ≤ (d : ℕ∞) := hqlen.symm ▸ hd
      exact Nat.cast_le.mp this
    suffices hl : ∀ {a b : La} (r : H.Walk a b), G.dist a.1 b.1 ≤ (2 * w + 1) * r.length from
      (hl q).trans (Nat.mul_le_mul_left _ hqle)
    intro a b r
    induction r with
    | nil => simp
    | @cons x₁ x₂ x₃ h12 _ ih =>
      obtain ⟨_, a₁, a₂, ha1, ha2, ha12⟩ := h12
      have hd1 : G.dist x₁.1 a₁.1 ≤ w := by rw [G.dist_comm, ← ha1]; exact hπ_dist a₁
      have hd2 : G.dist a₂.1 x₂.1 ≤ w := by rw [← ha2]; exact hπ_dist a₂
      have hd12 : G.dist a₁.1 a₂.1 ≤ 1 := G.dist_le (Walk.cons ha12 Walk.nil)
      have ht1 := hconn.dist_triangle (u := x₁.1) (v := a₁.1) (w := a₂.1)
      have ht2 := hconn.dist_triangle (u := x₁.1) (v := a₂.1) (w := x₂.1)
      have ht3 := hconn.dist_triangle (u := x₁.1) (v := x₂.1) (w := x₃.1)
      simp only [Walk.length_cons]
      nlinarith
  have hmid := hGdist_H (π u.1) (π v.1) (p * (8 * R + 7)) hHedist
  have hdu := hπ_dist u.1
  have hdv := hπ_dist v.1
  have ht1 := hconn.dist_triangle (u := u.1.1) (v := (π u.1).1) (w := (π v.1).1)
  have ht2 := hconn.dist_triangle (u := u.1.1) (v := (π v.1).1) (w := v.1.1)
  rw [G.dist_comm (u := (π v.1).1) (v := v.1.1)] at ht2
  dsimp [stripDiamBound]; omega

/-! ### 2. Three-color staggered-scale BFS strip gluing -/

/-- Two-set bridging lemma: if `(G^r)[B]` has weak diameter `≤ D_small` and `(G^{R_big})[A]` has
weak diameter `≤ D_big` with `D_small + 2 * r ≤ R_big`, then `(G^r)[A ∪ B]` has weak diameter
`≤ D_big + 2 * r + 2 * D_small`. -/
private lemma two_set_walk_diam {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (A B : Set V) (r R_big D_small D_big : ℕ)
    (hR : D_small + 2 * r ≤ R_big)
    (hB : ∀ u v : B, ((graphPower G r).induce B).Reachable u v → G.dist u.1 v.1 ≤ D_small)
    (hA : ∀ u v : A, ((graphPower G R_big).induce A).Reachable u v → G.dist u.1 v.1 ≤ D_big)
    (u v : (A ∪ B : Set V))
    (hreach : ((graphPower G r).induce (A ∪ B : Set V)).Reachable u v) :
    G.dist u.1 v.1 ≤ D_big + 2 * r + 2 * D_small := by
  classical
  have hB_span : ∀ {x y : (A ∪ B : Set V)} (q : ((graphPower G r).induce (A ∪ B : Set V)).Walk x y),
      (∀ z ∈ q.support, z.1 ∈ B) → G.dist x.1 y.1 ≤ D_small := by
    intro x y q hqB
    suffices hl : ∀ {a b : (A ∪ B : Set V)}
        (w : ((graphPower G r).induce (A ∪ B : Set V)).Walk a b),
        (∀ z ∈ w.support, z.1 ∈ B) →
        ∀ (ha : a.1 ∈ B) (hb : b.1 ∈ B),
          ((graphPower G r).induce B).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ from
      hB ⟨x.1, hqB x (Walk.start_mem_support q)⟩ ⟨y.1, hqB y (Walk.end_mem_support q)⟩
        (hl q hqB _ _)
    intro a b w
    induction w with
    | nil => intro _ ha hb; exact Reachable.refl _
    | @cons x₁ x₂ x₃ h12 w' ih =>
      intro hwB hx1 hx3
      have hx2 : x₂.1 ∈ B := hwB x₂ (List.mem_cons_of_mem _ w'.start_mem_support)
      have hadj : ((graphPower G r).induce B).Adj ⟨x₁.1, hx1⟩ ⟨x₂.1, hx2⟩ := h12
      exact hadj.reachable.trans (ih (fun s hs => hwB s (List.mem_cons_of_mem _ hs)) hx2 hx3)
  have hA_bridge : ∀ (n : ℕ) {x y : (A ∪ B : Set V)}
      (q : ((graphPower G r).induce (A ∪ B : Set V)).Walk x y),
      q.length = n → ∀ (hx : x.1 ∈ A) (hy : y.1 ∈ A),
        ((graphPower G R_big).induce A).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y q hlen hx hy
      cases q with
      | nil => exact Reachable.refl _
      | @cons _ x₂ _ h12 q' =>
        have hlen' : q'.length < n := by simp [← hlen]
        have h12' : x.1 ≠ x₂.1 ∧ G.edist x.1 x₂.1 ≤ (r : ℕ∞) := graphPower_adj.mp h12
        by_cases hx2A : x₂.1 ∈ A
        · have hd12 : G.edist x.1 x₂.1 ≤ (R_big : ℕ∞) :=
            h12'.2.trans (Nat.cast_le.mpr (by omega))
          have hadj : ((graphPower G R_big).induce A).Adj ⟨x.1, hx⟩ ⟨x₂.1, hx2A⟩ :=
            graphPower_adj.mpr ⟨h12'.1, hd12⟩
          exact hadj.reachable.trans (ih q'.length hlen' q' rfl hx2A hy)
        · have hSplit : ∀ {a b : (A ∪ B : Set V)}
              (w : ((graphPower G r).induce (A ∪ B : Set V)).Walk a b),
              a.1 ∉ A → b.1 ∈ A →
              ∃ (c d : (A ∪ B : Set V)) (w1 : ((graphPower G r).induce (A ∪ B : Set V)).Walk a c)
                (hcd : ((graphPower G r).induce (A ∪ B : Set V)).Adj c d)
                (w2 : ((graphPower G r).induce (A ∪ B : Set V)).Walk d b),
                d.1 ∈ A ∧ (∀ z ∈ w1.support, z.1 ∈ B) ∧ w2.length < w.length := by
            intro a b w
            induction w with
            | nil => intro hna ha; exact absurd ha hna
            | @cons u₁ u₂ u₃ hu12 w' ihw =>
              intro hu1n hu3
              have hu1B : u₁.1 ∈ B := u₁.2.resolve_left hu1n
              by_cases hu2A : u₂.1 ∈ A
              · exact ⟨u₁, u₂, Walk.nil, hu12, w', hu2A,
                  fun z hz => by simp only [Walk.support_nil,
                    List.mem_singleton] at hz; exact hz ▸ hu1B,
                  by simp⟩
              · obtain ⟨c, d, w1, hcd, w2, hdA, hw1B, hw2lt⟩ := ihw hu2A hu3
                refine ⟨c, d, Walk.cons hu12 w1, hcd, w2, hdA, ?_, by simp; omega⟩
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hu1B
                · exact hw1B z hz'
          obtain ⟨c, d, w1, hcd, w2, hdA, hw1B, hw2lt⟩ := hSplit q' hx2A hy
          have hcd' : c.1 ≠ d.1 ∧ G.edist c.1 d.1 ≤ (r : ℕ∞) := graphPower_adj.mp hcd
          have hd_x1x2 : G.dist x.1 x₂.1 ≤ r := by
            have := h12'.2; rw [← (hconn x.1 x₂.1).coe_dist_eq_edist,
              Nat.cast_le] at this; exact this
          have hd_x2c : G.dist x₂.1 c.1 ≤ D_small := hB_span w1 hw1B
          have hd_cd : G.dist c.1 d.1 ≤ r := by
            have := hcd'.2; rw [← (hconn c.1 d.1).coe_dist_eq_edist,
              Nat.cast_le] at this; exact this
          have ht1 := hconn.dist_triangle (u := x.1) (v := x₂.1) (w := c.1)
          have ht2 := hconn.dist_triangle (u := x.1) (v := c.1) (w := d.1)
          have hd_x1d : G.dist x.1 d.1 ≤ R_big := by omega
          have hstep : ((graphPower G R_big).induce A).Reachable ⟨x.1, hx⟩ ⟨d.1, hdA⟩ := by
            by_cases hEq : x.1 = d.1
            · exact (Subtype.ext hEq) ▸ Reachable.refl _
            · refine Adj.reachable ?_
              change (graphPower G R_big).Adj x.1 d.1
              exact graphPower_adj.mpr
                ⟨hEq, by rw [← (hconn x.1 d.1).coe_dist_eq_edist, Nat.cast_le]; exact hd_x1d⟩
          exact hstep.trans (ih w2.length (by omega) w2 rfl hdA hy)
  obtain ⟨q⟩ := hreach
  by_cases hvisit : ∃ z ∈ q.support, z.1 ∈ A
  · have hFirst : ∀ {x y : (A ∪ B : Set V)}
        (w : ((graphPower G r).induce (A ∪ B : Set V)).Walk x y),
        (∃ z ∈ w.support, z.1 ∈ A) →
        ∃ (a : (A ∪ B : Set V)), a ∈ w.support ∧ a.1 ∈ A ∧ G.dist x.1 a.1 ≤ D_small + r := by
      intro x y w
      induction w with
      | nil =>
        rintro ⟨z, hz, hzA⟩
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst hz
        exact ⟨z, Walk.start_mem_support Walk.nil, hzA, by simp⟩
      | @cons x₁ x₂ x₃ h12 w' _ =>
        intro hex
        by_cases hx1A : x₁.1 ∈ A
        · exact ⟨x₁, Walk.start_mem_support _, hx1A, by simp⟩
        · have hSplit : ∀ {a b : (A ∪ B : Set V)}
              (w : ((graphPower G r).induce (A ∪ B : Set V)).Walk a b),
              a.1 ∉ A → (∃ z ∈ w.support, z.1 ∈ A) →
              ∃ (c d : (A ∪ B : Set V)) (w1 : ((graphPower G r).induce (A ∪ B : Set V)).Walk a c)
                (hcd : ((graphPower G r).induce (A ∪ B : Set V)).Adj c d),
                d ∈ w.support ∧ d.1 ∈ A ∧ (∀ z ∈ w1.support, z.1 ∈ B) := by
            intro a b w
            induction w with
            | nil =>
              intro hna ⟨z, hz, hzA⟩
              simp only [Walk.support_nil, List.mem_singleton] at hz
              exact absurd (hz ▸ hzA) hna
            | @cons u₁ u₂ u₃ hu12 w'' ihw =>
              intro hu1n hex'
              have hu1B : u₁.1 ∈ B := u₁.2.resolve_left hu1n
              by_cases hu2A : u₂.1 ∈ A
              · exact ⟨u₁, u₂, Walk.nil, hu12, List.mem_cons_of_mem _ w''.start_mem_support, hu2A,
                  fun z hz => by simp only [Walk.support_nil,
                    List.mem_singleton] at hz; exact hz ▸ hu1B⟩
              · have hex'' : ∃ z ∈ w''.support, z.1 ∈ A := by
                  obtain ⟨z, hz, hzA⟩ := hex'
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact absurd hzA hu1n
                  · exact ⟨z, hz', hzA⟩
                obtain ⟨c, d, w1, hcd, hd_mem, hdA, hw1B⟩ := ihw hu2A hex''
                refine ⟨c, d, Walk.cons hu12 w1, hcd, List.mem_cons_of_mem _ hd_mem, hdA, ?_⟩
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hu1B
                · exact hw1B z hz'
          obtain ⟨c, d, w1, hcd, hd_mem, hdA, hw1B⟩ := hSplit (Walk.cons h12 w') hx1A hex
          have hcd' : c.1 ≠ d.1 ∧ G.edist c.1 d.1 ≤ (r : ℕ∞) := graphPower_adj.mp hcd
          have hd1 : G.dist x₁.1 c.1 ≤ D_small := hB_span w1 hw1B
          have hd2 : G.dist c.1 d.1 ≤ r := by
            have := hcd'.2; rw [← (hconn c.1 d.1).coe_dist_eq_edist,
              Nat.cast_le] at this; exact this
          have htri := hconn.dist_triangle (u := x₁.1) (v := c.1) (w := d.1)
          exact ⟨d, hd_mem, hdA, by omega⟩
    obtain ⟨a₁, ha₁_mem, ha₁A, hd_u_a1⟩ := hFirst q hvisit
    have hvisit_rev : ∃ z ∈ q.reverse.support, z.1 ∈ A := by
      obtain ⟨z, hz, hzA⟩ := hvisit
      exact ⟨z, by rw [Walk.support_reverse]; exact List.mem_reverse.mpr hz, hzA⟩
    obtain ⟨a₂, ha₂_rev, ha₂A, hd_v_a2⟩ := hFirst q.reverse hvisit_rev
    have ha₂_mem : a₂ ∈ q.support :=
      List.mem_reverse.mp (by rwa [← Walk.support_reverse])
    have hq12 : ((graphPower G r).induce (A ∪ B : Set V)).Walk a₁ a₂ :=
      (q.takeUntil a₁ ha₁_mem).reverse.append (q.takeUntil a₂ ha₂_mem)
    have hreachA := hA_bridge hq12.length hq12 rfl ha₁A ha₂A
    have hd_a1_a2 : G.dist a₁.1 a₂.1 ≤ D_big := hA ⟨a₁.1, ha₁A⟩ ⟨a₂.1, ha₂A⟩ hreachA
    have ht1 := hconn.dist_triangle (u := u.1) (v := a₁.1) (w := a₂.1)
    have ht2 := hconn.dist_triangle (u := u.1) (v := a₂.1) (w := v.1)
    rw [G.dist_comm (u := a₂.1) (v := v.1)] at ht2
    omega
  · have hqB : ∀ z ∈ q.support, z.1 ∈ B := fun z hz =>
      z.2.resolve_left (fun hzA => hvisit ⟨z, hz, hzA⟩)
    have := hB_span q hqB
    omega

/-- Explicit `2`-dimensional control function for `K_{3, p}`-minor-free graphs. -/
def K3pControlFn (p r : ℕ) : ℕ :=
  let R₀ := r
  let w₀ := 2 * r + 2 * R₀
  let D₀ := stripDiamBound p w₀ R₀
  let R₁ := D₀ + 2 * r
  let w₁ := 2 * r + 2 * R₁
  let D₁ := stripDiamBound p w₁ R₁
  let R₂ := D₀ + D₁ + 2 * r
  let w₂ := 2 * r + 2 * R₂
  let D₂ := stripDiamBound p w₂ R₂
  D₂ + 2 * r + 2 * (D₀ + D₁)

private lemma connected_K3p_minorFree_colorable {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hfree : ¬ IsMinorOf (completeBipartite 3 p) G) :
    IsColorableBounded (graphPower G r) G 3 (K3pControlFn p r) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v₀⟩ := hconn.nonempty
  set R₀ := r
  set w₀ := 2 * r + 2 * R₀
  set D₀ := stripDiamBound p w₀ R₀
  set R₁ := D₀ + 2 * r
  set w₁ := 2 * r + 2 * R₁
  set D₁ := stripDiamBound p w₁ R₁
  set R₂ := D₀ + D₁ + 2 * r
  set w₂ := 2 * r + 2 * R₂
  set D₂ := stripDiamBound p w₂ R₂
  let jOf : V → ℕ := fun v => G.dist v₀ v / (2 * r)
  let thickStart (j R : ℕ) : ℕ := 2 * j * r - R
  let thickWidth (R : ℕ) : ℕ := 2 * r + 2 * R
  let thickSet (j R : ℕ) : Set V :=
    {v : V | thickStart j R ≤ G.dist v₀ v ∧ G.dist v₀ v < thickStart j R + thickWidth R}
  have hmem_thick : ∀ (v : V) (R : ℕ), v ∈ thickSet (jOf v) R := by
    intro v R
    have h1 := Nat.div_add_mod (G.dist v₀ v) (2 * r)
    have h2 := Nat.mod_lt (G.dist v₀ v) (by omega : 0 < 2 * r)
    have hmul : 2 * jOf v * r = 2 * r * (G.dist v₀ v / (2 * r)) := by dsimp [jOf]; ring
    change thickStart (jOf v) R ≤ G.dist v₀ v ∧
      G.dist v₀ v < thickStart (jOf v) R + thickWidth R
    dsimp only [thickStart, thickWidth]
    rw [hmul]
    omega
  have hwalk_thick : ∀ (j R : ℕ) (a b : V) (ha : jOf a = j) (hb : jOf b = j),
      G.dist a b ≤ R → (G.induce (thickSet j R)).edist
        ⟨a, ha ▸ hmem_thick a R⟩ ⟨b, hb ▸ hmem_thick b R⟩ ≤ (R : ℕ∞) := by
    intro j R a b ha hb hdist
    obtain ⟨q, hqlen⟩ := hconn.exists_walk_length_eq_dist a b
    have hsupp : ∀ z ∈ q.support, z ∈ thickSet j R := by
      intro z hz
      have hdz : G.dist a z ≤ R := by
        have h1 := G.dist_le (q.takeUntil z hz)
        have h2 := Walk.length_takeUntil_le_length q hz
        omega
      have ht1 := hconn.dist_triangle (u := v₀) (v := a) (w := z)
      have ht2 := hconn.dist_triangle (u := v₀) (v := z) (w := a)
      rw [G.dist_comm (u := z) (v := a)] at ht2
      have h1 := Nat.div_add_mod (G.dist v₀ a) (2 * r)
      have h2 := Nat.mod_lt (G.dist v₀ a) (by omega : 0 < 2 * r)
      have ha' : G.dist v₀ a / (2 * r) = j := ha
      have hmul : 2 * j * r = 2 * r * j := by ring
      change thickStart j R ≤ G.dist v₀ z ∧ G.dist v₀ z < thickStart j R + thickWidth R
      dsimp only [thickStart, thickWidth]
      rw [hmul, ← ha']
      omega
    suffices hl : ∀ {x y : V} (w : G.Walk x y) (hsub : ∀ z ∈ w.support, z ∈ thickSet j R),
        ∃ w' : (G.induce (thickSet j R)).Walk
          ⟨x, hsub x (Walk.start_mem_support w)⟩ ⟨y, hsub y (Walk.end_mem_support w)⟩,
          w'.length = w.length by
      obtain ⟨q', hq'⟩ := hl q hsupp
      have hed := (G.induce (thickSet j R)).edist_le q'
      rw [hq', hqlen] at hed
      exact hed.trans (Nat.cast_le.mpr hdist)
    intro x y w
    induction w with
    | nil => intro _; exact ⟨Walk.nil, rfl⟩
    | @cons x₁ x₂ x₃ h12 w' ih =>
      intro hsub
      obtain ⟨r', hr'⟩ := ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
      have hadj : (G.induce (thickSet j R)).Adj
          ⟨x₁, hsub x₁ (Walk.start_mem_support _)⟩
          ⟨x₂, hsub x₂ (List.mem_cons_of_mem _ w'.start_mem_support)⟩ := h12
      exact ⟨Walk.cons hadj r', by simp [hr']⟩
  let Rof : ℕ → ℕ := fun j =>
    if j % 3 = 0 then R₀ else if j % 3 = 1 then R₁ else R₂
  let Dof : ℕ → ℕ := fun j =>
    if j % 3 = 0 then D₀ else if j % 3 = 1 then D₁ else D₂
  have hcol_ex : ∀ j : ℕ, ∃ c : thickSet j (Rof j) → Fin 2,
      ∀ (col : Fin 2) (u v : {x : thickSet j (Rof j) // c x = col}),
        ((graphPower (G.induce (thickSet j (Rof j))) (Rof j)).induce
          {x : thickSet j (Rof j) | c x = col}).Reachable u v →
          G.dist u.1.1 v.1.1 ≤ Dof j := by
    intro j
    have hRof_pos : 1 ≤ Rof j := by dsimp only [Rof]; split_ifs <;> omega
    have hDeq : stripDiamBound p (thickWidth (Rof j)) (Rof j) = Dof j := by
      dsimp only [Rof, Dof, thickWidth, w₀, w₁, w₂, D₀, D₁, D₂]; split_ifs <;> rfl
    rw [← hDeq]
    exact K3p_minorFree_bfsStrip_colorable hconn hp hfree v₀
      (thickStart j (Rof j)) (thickWidth (Rof j)) (Rof j) hRof_pos
  choose cStrip hcStrip using hcol_ex
  let mapCol (j : ℕ) (b : Fin 2) : Fin 3 :=
    if j % 3 = 0 then (if b.1 = 0 then 0 else 1)
    else if j % 3 = 1 then (if b.1 = 0 then 1 else 2)
    else (if b.1 = 0 then 2 else 0)
  have hmapCol_inj : ∀ j : ℕ, Function.Injective (mapCol j) := by
    intro j ⟨a, ha⟩ ⟨b, hb⟩ hab
    interval_cases a <;> interval_cases b
    · rfl
    · by_cases h0 : j % 3 = 0 <;> by_cases h1 : j % 3 = 1 <;>
        simp [mapCol, h0, h1] at hab
    · by_cases h0 : j % 3 = 0 <;> by_cases h1 : j % 3 = 1 <;>
        simp [mapCol, h0, h1] at hab
    · rfl
  let c : V → Fin 3 := fun v => mapCol (jOf v) (cStrip (jOf v) ⟨v, hmem_thick v (Rof (jOf v))⟩)
  have hstrip_diam : ∀ (j : ℕ) (col : Fin 3) (u v : {x : V // jOf x = j ∧ c x = col}),
      ((graphPower G (Rof j)).induce {x : V | jOf x = j ∧ c x = col}).Reachable u v →
        G.dist u.1 v.1 ≤ Dof j := by
    intro j col u v hr_uv
    have hmem_j : ∀ x : {x : V // jOf x = j ∧ c x = col}, x.1 ∈ thickSet j (Rof j) := by
      intro x
      have hx := hmem_thick x.1 (Rof (jOf x.1))
      rwa [x.2.1] at hx
    let bOf (x : {x : V // jOf x = j ∧ c x = col}) : Fin 2 := cStrip j ⟨x.1, hmem_j x⟩
    have hb_map : ∀ x : {x : V // jOf x = j ∧ c x = col}, mapCol j (bOf x) = col := by
      have hmap_eq : ∀ (k₁ k₂ : ℕ) (v : V) (h1 : v ∈ thickSet k₁ (Rof k₁))
          (h2 : v ∈ thickSet k₂ (Rof k₂)), k₁ = k₂ →
          mapCol k₁ (cStrip k₁ ⟨v, h1⟩) = mapCol k₂ (cStrip k₂ ⟨v, h2⟩) := by
        rintro k _ v h1 h2 rfl; rfl
      intro x
      exact (hmap_eq j (jOf x.1) x.1 (hmem_j x) (hmem_thick x.1 (Rof (jOf x.1)))
        x.2.1.symm).trans x.2.2
    have hb_eq : ∀ x : {x : V // jOf x = j ∧ c x = col}, bOf x = bOf u := fun x =>
      hmapCol_inj j ((hb_map x).trans (hb_map u).symm)
    obtain ⟨q⟩ := hr_uv
    have hreachS : ∀ {a b : {x : V // jOf x = j ∧ c x = col}}
        (w : ((graphPower G (Rof j)).induce {x : V | jOf x = j ∧ c x = col}).Walk a b),
        ((graphPower (G.induce (thickSet j (Rof j))) (Rof j)).induce
          {x : thickSet j (Rof j) | cStrip j x = bOf u}).Reachable
          ⟨⟨a.1, hmem_j a⟩, hb_eq a⟩ ⟨⟨b.1, hmem_j b⟩, hb_eq b⟩ := by
      intro a b w
      induction w with
      | nil => exact Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hxy' : x.1 ≠ y.1 ∧ G.edist x.1 y.1 ≤ (Rof j : ℕ∞) := graphPower_adj.mp hxy
        have hdist_xy : G.dist x.1 y.1 ≤ Rof j := by
          have := hxy'.2
          rw [← (hconn x.1 y.1).coe_dist_eq_edist, Nat.cast_le] at this
          exact this
        have hed := hwalk_thick j (Rof j) x.1 y.1 x.2.1 y.2.1 hdist_xy
        have hadj : ((graphPower (G.induce (thickSet j (Rof j))) (Rof j)).induce
            {w : thickSet j (Rof j) | cStrip j w = bOf u}).Adj
            ⟨⟨x.1, hmem_j x⟩, hb_eq x⟩ ⟨⟨y.1, hmem_j y⟩, hb_eq y⟩ :=
          graphPower_adj.mpr ⟨fun h => hxy'.1 (congrArg (fun z : thickSet j (Rof j) => z.1) h), hed⟩
        exact hadj.reachable.trans ih
    exact hcStrip j (bOf u) _ _ (hreachS q)
  have hjOf_step : ∀ {x y : V}, G.edist x y ≤ (r : ℕ∞) →
      jOf x ≤ jOf y + 1 ∧ jOf y ≤ jOf x + 1 := by
    intro x y hed
    rw [← (hconn x y).coe_dist_eq_edist, Nat.cast_le] at hed
    have ht1 := hconn.dist_triangle (u := v₀) (v := x) (w := y)
    have ht2 := hconn.dist_triangle (u := v₀) (v := y) (w := x)
    rw [G.dist_comm (u := y) (v := x)] at ht2
    have h1 := Nat.div_add_mod (G.dist v₀ x) (2 * r)
    have h2 := Nat.mod_lt (G.dist v₀ x) (by omega : 0 < 2 * r)
    have h3 := Nat.div_add_mod (G.dist v₀ y) (2 * r)
    have h4 := Nat.mod_lt (G.dist v₀ y) (by omega : 0 < 2 * r)
    have hr' : 1 ≤ r := hr
    dsimp only [jOf]
    constructor
    · by_contra h
      have hle : G.dist v₀ y / (2 * r) + 2 ≤ G.dist v₀ x / (2 * r) := by omega
      have hmul := Nat.mul_le_mul_left (2 * r) hle
      rw [Nat.mul_add] at hmul
      omega
    · by_contra h
      have hle : G.dist v₀ x / (2 * r) + 2 ≤ G.dist v₀ y / (2 * r) := by omega
      have hmul := Nat.mul_le_mul_left (2 * r) hle
      rw [Nat.mul_add] at hmul
      omega
  rw [isColorableBounded_iff]
  refine ⟨c, fun col u v hreach => ?_⟩
  rw [← (hconn u.1 v.1).coe_dist_eq_edist, Nat.cast_le]
  let pairIdx (j : ℕ) : ℕ := if col = 0 then (j + 1) / 3 else j / 3
  have hno_forbid : ∀ x : V, c x = col →
      (col = 0 → jOf x % 3 ≠ 1) ∧ (col = 1 → jOf x % 3 ≠ 2) ∧ (col = 2 → jOf x % 3 ≠ 0) := by
    intro x hx
    dsimp only [c, mapCol] at hx
    refine ⟨?_, ?_, ?_⟩
    · intro h0; subst h0; intro h1
      have : (if (cStrip (jOf x) ⟨x, hmem_thick x (Rof (jOf x))⟩).1 = 0 then (1 : Fin 3) else 2) =
          0 := by simpa [h1] using hx
      split_ifs at this <;> cases this
    · intro h1; subst h1; intro h2
      have : (if (cStrip (jOf x) ⟨x, hmem_thick x (Rof (jOf x))⟩).1 = 0 then (2 : Fin 3) else 0) =
          1 := by simpa [h2] using hx
      split_ifs at this <;> cases this
    · intro h2; subst h2; intro h0
      have : (if (cStrip (jOf x) ⟨x, hmem_thick x (Rof (jOf x))⟩).1 = 0 then (0 : Fin 3) else 1) =
          2 := by simpa [h0] using hx
      split_ifs at this <;> cases this
  have hpair_eq : ∀ {x y : {z : V // c z = col}},
      ((graphPower G r).induce {z : V | c z = col}).Adj x y →
      pairIdx (jOf x.1) = pairIdx (jOf y.1) := by
    intro x y hxy
    have hxy' : x.1 ≠ y.1 ∧ G.edist x.1 y.1 ≤ (r : ℕ∞) := graphPower_adj.mp hxy
    have hstep := hjOf_step hxy'.2
    have hnx := hno_forbid x.1 x.2
    have hny := hno_forbid y.1 y.2
    fin_cases col
    · have hpx : pairIdx (jOf x.1) = (jOf x.1 + 1) / 3 := by simp [pairIdx]
      have hpy : pairIdx (jOf y.1) = (jOf y.1 + 1) / 3 := by simp [pairIdx]
      rw [hpx, hpy]
      have hx1 := hnx.1 rfl; have hy1 := hny.1 rfl; omega
    · have hpx : pairIdx (jOf x.1) = jOf x.1 / 3 := by simp [pairIdx]
      have hpy : pairIdx (jOf y.1) = jOf y.1 / 3 := by simp [pairIdx]
      rw [hpx, hpy]
      have hx2 := hnx.2.1 rfl; have hy2 := hny.2.1 rfl; omega
    · have hpx : pairIdx (jOf x.1) = jOf x.1 / 3 := by simp [pairIdx]
      have hpy : pairIdx (jOf y.1) = jOf y.1 / 3 := by simp [pairIdx]
      rw [hpx, hpy]
      have hx0 := hnx.2.2 rfl; have hy0 := hny.2.2 rfl; omega
  set P := pairIdx (jOf u.1)
  have hpv : pairIdx (jOf v.1) = P := by
    obtain ⟨q⟩ := hreach
    induction q with
    | nil => rfl
    | @cons x y z hxy _ ih => exact ih.trans (hpair_eq hxy).symm
  have hreachP : ∀ (A B : Set V)
      (hAB : ∀ z : V, c z = col → pairIdx (jOf z) = P → z ∈ A ∪ B),
      ((graphPower G r).induce (A ∪ B : Set V)).Reachable
        ⟨u.1, hAB u.1 u.2 rfl⟩ ⟨v.1, hAB v.1 v.2 hpv⟩ := by
    intro A B hAB
    obtain ⟨q⟩ := hreach
    suffices hl : ∀ {x y : {z : V // c z = col}}
        (w : ((graphPower G r).induce {z : V | c z = col}).Walk x y)
        (hxP : pairIdx (jOf x.1) = P) (hyP : pairIdx (jOf y.1) = P),
        ((graphPower G r).induce (A ∪ B : Set V)).Reachable
          ⟨x.1, hAB x.1 x.2 hxP⟩ ⟨y.1, hAB y.1 y.2 hyP⟩ from hl q rfl hpv
    intro x y w
    induction w with
    | nil => intro _ _; exact Reachable.refl _
    | @cons x₁ x₂ x₃ h12 _ ih =>
      intro hx1 hx3
      have hx2 : pairIdx (jOf x₂.1) = P := (hpair_eq h12).symm.trans hx1
      have hadj : ((graphPower G r).induce (A ∪ B : Set V)).Adj
          ⟨x₁.1, hAB x₁.1 x₁.2 hx1⟩ ⟨x₂.1, hAB x₂.1 x₂.2 hx2⟩ := h12
      exact hadj.reachable.trans (ih hx2 hx3)
  have hstrip_r : ∀ (j : ℕ), r ≤ Rof j →
      ∀ (x y : {z : V // jOf z = j ∧ c z = col}),
        ((graphPower G r).induce {z : V | jOf z = j ∧ c z = col}).Reachable x y →
          G.dist x.1 y.1 ≤ Dof j := by
    intro j hrR x y hxy
    apply hstrip_diam j col x y
    let hom : (graphPower G r).induce {z : V | jOf z = j ∧ c z = col} →g
        (graphPower G (Rof j)).induce {z : V | jOf z = j ∧ c z = col} :=
      ⟨id, fun h => graphPower_adj.mpr ⟨(graphPower_adj.mp h).1,
        (graphPower_adj.mp h).2.trans (Nat.cast_le.mpr hrR)⟩⟩
    exact hxy.map hom
  have hK3p : K3pControlFn p r = D₂ + 2 * r + 2 * (D₀ + D₁) := rfl
  fin_cases col
  · by_cases hP0 : P = 0
    · let A : Set V := {z : V | jOf z = 0 ∧ c z = 0}
      have hsub : ∀ z : V, c z = 0 → pairIdx (jOf z) = P → z ∈ A ∪ ∅ := by
        intro z hz hPz
        have hnz := (hno_forbid z hz).1 rfl
        left; refine ⟨?_, hz⟩
        have hPz' : (jOf z + 1) / 3 = P := by simpa [pairIdx] using hPz
        omega
      have hrA := hreachP A ∅ hsub
      have hle0 : r ≤ Rof 0 := by simp [Rof, R₀]
      let hom0 : (graphPower G r).induce (A ∪ ∅ : Set V) →g
          (graphPower G r).induce {z : V | jOf z = 0 ∧ c z = 0} :=
        ⟨fun x => ⟨x.1, x.2.resolve_right id⟩, fun h => h⟩
      have hd := hstrip_r 0 hle0
        ⟨u.1, (hsub u.1 u.2 rfl).resolve_right id⟩
        ⟨v.1, (hsub v.1 v.2 hpv).resolve_right id⟩
        (hrA.map hom0)
      have hD0_eq : Dof 0 = D₀ := by simp [Dof]
      dsimp only at hd; rw [hD0_eq] at hd
      rw [hK3p]; omega
    · let jBig := 3 * P - 1
      let jSmall := 3 * P
      have hBig_mod : jBig % 3 = 2 := by omega
      have hSmall_mod : jSmall % 3 = 0 := by omega
      let A : Set V := {z : V | jOf z = jBig ∧ c z = 0}
      let B : Set V := {z : V | jOf z = jSmall ∧ c z = 0}
      have hsub : ∀ z : V, c z = 0 → pairIdx (jOf z) = P → z ∈ A ∪ B := by
        intro z hz hPz
        have hnz := (hno_forbid z hz).1 rfl
        have hPz' : (jOf z + 1) / 3 = P := by simpa [pairIdx] using hPz
        by_cases hjb : jOf z = jBig
        · exact Or.inl ⟨hjb, hz⟩
        · exact Or.inr ⟨by omega, hz⟩
      have hd := two_set_walk_diam hconn A B r R₂ D₀ D₂ (by omega)
        (fun x y hxy => by
          have hle : r ≤ Rof jSmall := by simp [Rof, hSmall_mod, R₀]
          have hD_eq : Dof jSmall = D₀ := by simp [Dof, hSmall_mod]
          have := hstrip_r jSmall hle x y hxy
          rwa [hD_eq] at this)
        (fun x y hxy => by
          have hR2_eq : Rof jBig = R₂ := by simp [Rof, hBig_mod]
          have hD2_eq : Dof jBig = D₂ := by simp [Dof, hBig_mod]
          have := hstrip_diam jBig 0 x y (hR2_eq ▸ hxy)
          rwa [hD2_eq] at this)
        _ _ (hreachP A B hsub)
      dsimp only at hd; rw [hK3p]; omega
  · let jBig := 3 * P + 1
    let jSmall := 3 * P
    have hBig_mod : jBig % 3 = 1 := by omega
    have hSmall_mod : jSmall % 3 = 0 := by omega
    let A : Set V := {z : V | jOf z = jBig ∧ c z = 1}
    let B : Set V := {z : V | jOf z = jSmall ∧ c z = 1}
    have hsub : ∀ z : V, c z = 1 → pairIdx (jOf z) = P → z ∈ A ∪ B := by
      intro z hz hPz
      have hnz := (hno_forbid z hz).2.1 rfl
      have hPz' : jOf z / 3 = P := by simpa [pairIdx] using hPz
      by_cases hjb : jOf z = jBig
      · exact Or.inl ⟨hjb, hz⟩
      · exact Or.inr ⟨by omega, hz⟩
    have hd := two_set_walk_diam hconn A B r R₁ D₀ D₁ (by omega)
      (fun x y hxy => by
        have hle : r ≤ Rof jSmall := by simp [Rof, hSmall_mod, R₀]
        have hD_eq : Dof jSmall = D₀ := by simp [Dof, hSmall_mod]
        have := hstrip_r jSmall hle x y hxy
        rwa [hD_eq] at this)
      (fun x y hxy => by
        have hR1_eq : Rof jBig = R₁ := by simp [Rof, hBig_mod]
        have hD1_eq : Dof jBig = D₁ := by simp [Dof, hBig_mod]
        have := hstrip_diam jBig 1 x y (hR1_eq ▸ hxy)
        rwa [hD1_eq] at this)
      _ _ (hreachP A B hsub)
    dsimp only at hd; rw [hK3p]; omega
  · let jBig := 3 * P + 2
    let jSmall := 3 * P + 1
    have hBig_mod : jBig % 3 = 2 := by omega
    have hSmall_mod : jSmall % 3 = 1 := by omega
    let A : Set V := {z : V | jOf z = jBig ∧ c z = 2}
    let B : Set V := {z : V | jOf z = jSmall ∧ c z = 2}
    have hsub : ∀ z : V, c z = 2 → pairIdx (jOf z) = P → z ∈ A ∪ B := by
      intro z hz hPz
      have hnz := (hno_forbid z hz).2.2 rfl
      have hPz' : jOf z / 3 = P := by simpa [pairIdx] using hPz
      by_cases hjb : jOf z = jBig
      · exact Or.inl ⟨hjb, hz⟩
      · exact Or.inr ⟨by omega, hz⟩
    have hd := two_set_walk_diam hconn A B r R₂ D₁ D₂ (by omega)
      (fun x y hxy => by
        have hle : r ≤ Rof jSmall := by
          have : Rof jSmall = R₁ := by simp [Rof, hSmall_mod]
          omega
        have hD_eq : Dof jSmall = D₁ := by simp [Dof, hSmall_mod]
        have := hstrip_r jSmall hle x y hxy
        rwa [hD_eq] at this)
      (fun x y hxy => by
        have hR2_eq : Rof jBig = R₂ := by simp [Rof, hBig_mod]
        have hD2_eq : Dof jBig = D₂ := by simp [Dof, hBig_mod]
        have := hstrip_diam jBig 2 x y (hR2_eq ▸ hxy)
        rwa [hD2_eq] at this)
      _ _ (hreachP A B hsub)
    dsimp only at hd; rw [hK3p]; omega

/-- Every finite `K_{3, p}`-minor-free graph (`p ≥ 1`) has `G^r` `3`-colorable
`K3pControlFn p r`-bounded in `G` (`[BBEGx24, Theorem 1.9]`). -/
theorem K3p_minorFree_colorable {V : Type*} [Finite V] {G : SimpleGraph V}
    {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hfree : ¬ IsMinorOf (completeBipartite 3 p) G) :
    IsColorableBounded (graphPower G r) G 3 (K3pControlFn p r) := by
  refine isColorableBounded_of_components fun C => ?_
  exact connected_K3p_minorFree_colorable C.connected_toSimpleGraph hp hr
    fun hminor => hfree (isMinorOf_of_connectedComponent C hminor)

/-- Explicit `2`-dimensional control function for `eulerGenusClass g` (`main.tex:363`). -/
def eulerGenusControlFn (g r : ℕ) : ℕ := K3pControlFn (2 * g + 3) r

/-- `eulerGenusControlFn g` is a `2`-dimensional control function for `eulerGenusClass g`
(`main.tex:363`). -/
theorem isControlFunction_eulerGenusClass (g : ℕ) :
    IsControlFunction (eulerGenusClass g) 2 (eulerGenusControlFn g) :=
  isControlFunction_iff.mpr fun G hG r hr =>
    K3p_minorFree_colorable (by omega) hr
      (not_isMinorOf_completeBipartite3_of_hasEulerGenusLe
        ((eulerGenusClass_contains_iff G g).mp (((eulerGenusClass g).contains_fin_iff G).mpr hG)))

/-- The class of Euler genus-`g` graphs has asymptotic dimension at most `2` (`main.tex:363`). -/
theorem hasAsdimLe_eulerGenusClass (g : ℕ) : HasAsdimLe (eulerGenusClass g) 2 :=
  (prop_asdim_def (eulerGenusClass g) 2).mpr ⟨eulerGenusControlFn g,
    isControlFunction_eulerGenusClass g⟩

end

end Papers.arxiv_2507_04960
