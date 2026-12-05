/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work):
  Title: Dichotomy results for classes of countable graphs
  Author(s): Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko,
    Dino Rossegger
  Source: https://arxiv.org/abs/2512.09832 (arXiv:2512.09832v2)
  Copyright (c) 2026 Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko,
    Dino Rossegger (retained under CC BY 4.0)
  Source License: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
  Legal Code: https://creativecommons.org/licenses/by/4.0/legalcode
  Warranty Disclaimer: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
  Modifications: Adapted into a Lean 4 formalization; no endorsement by the authors is implied.
-/


public import Papers.arxiv_2512_09832.CographModules
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Group.End

/-!
# Courcelle-Delhommé Decomposition Trees and Automorphisms of Cographs

This module constructs the Courcelle–Delhommé decomposition tree (`decompTree`) of any
(finite or infinite) cograph from its robust modules and establishes the isomorphism
between `G` and `graphOfCotree (decompTree G)` as well as the automorphism obstruction
used in Theorem 4.11 (`not_autGroup_iso_zmod3_of_isCograph`).
-/

public section

open FirstOrder FirstOrder.Language SimpleGraph Set

namespace Papers.arxiv_2512_09832

/-! ### 4. Courcelle–Delhommé Decomposition Tree (`decompTree`) -/

section DecompTree

variable {V : Type*}

/-- The robust modules of a graph `G`: singletons `{u}` and least strong modules `S(u, v)` for
distinct vertices `u ≠ v`. -/
@[expose] def RobustModule (G : SimpleGraph V) : Type _ :=
  {S : Set V // (∃ u : V, S = {u}) ∨ (∃ u v : V, u ≠ v ∧ S = leastStrongModule G u v)}

theorem RobustModule.isStrong {G : SimpleGraph V} (A : RobustModule G) :
    IsStrongModule G A.val := by
  rcases A.property with ⟨u, h⟩ | ⟨u, v, _, h⟩
  · rw [h]; exact isStrongModule_singleton G u
  · rw [h]; exact isStrongModule_leastStrongModule G u v

theorem RobustModule.nonempty {G : SimpleGraph V} (A : RobustModule G) : A.val.Nonempty := by
  rcases A.property with ⟨u, h⟩ | ⟨u, v, _, h⟩
  · exact ⟨u, by simp [h]⟩
  · exact ⟨u, by rw [h]; exact fun _ hS => hS.2.1⟩

/-- If `¬ G.Adj u v`, then `u` and `v` lie in different connected components of `G` induced on
`leastStrongModule G u v`. -/
theorem not_reachable_in_leastStrongModule {G : SimpleGraph V}
    (hG : IsEmpty (pathGraph 4 ↪g G)) {u v : V} (huv : u ≠ v) (huv_na : ¬ G.Adj u v) :
    ¬ (G.induce (leastStrongModule G u v)).Reachable
        ⟨u, fun _ hS => hS.2.1⟩ ⟨v, fun _ hS => hS.2.2⟩ := by
  rintro ⟨p⟩
  -- Minimize walk length to obtain a path of length `≤ 2`.
  have hex : ∃ n, ∃ q : (G.induce (leastStrongModule G u v)).Walk
      ⟨u, fun _ hS => hS.2.1⟩ ⟨v, fun _ hS => hS.2.2⟩, q.length = n := ⟨p.length, p, rfl⟩
  classical
  let n := Nat.find hex
  obtain ⟨q, hqn⟩ := Nat.find_spec hex
  have hmin : ∀ q' : (G.induce (leastStrongModule G u v)).Walk
      ⟨u, fun _ hS => hS.2.1⟩ ⟨v, fun _ hS => hS.2.2⟩, n ≤ q'.length := fun q' =>
    Nat.find_min' hex ⟨q', rfl⟩
  have hno_edge : ∀ w ∈ leastStrongModule G u v, ¬ (G.Adj u w ∧ G.Adj w v) := by
    intro w hw ⟨huw, hwv⟩
    rw [leastStrongModule_eq_strongCand hG huv] at hw
    rcases hw with hwM | ⟨hwu, hvnot⟩
    · exact not_adj_both_of_mem_leastModule hG huv_na hwM ⟨huw.symm, hwv⟩
    · have hv_wit : Witnesses G u w v :=
        ⟨huv.symm, hwv.ne', iff_of_false (fun h => huv_na h.symm) (not_not.mpr hwv.symm)⟩
      exact hvnot (twoStep_subset_leastModule G u w (.inr (.inr (.inl hv_wit))))
  -- Case split on the first 3 edges of `q`.
  cases q with
  | nil => exact huv rfl
  | cons h1 q1 =>
    rename_i x1
    cases q1 with
    | nil => exact huv_na h1
    | cons h2 q2 =>
      rename_i x2
      cases q2 with
      | nil => exact hno_edge x1.val x1.property ⟨h1, h2⟩
      | cons h3 q3 =>
        rename_i x3
        -- `u - x1 - x2 - x3` is an induced `P₄` by minimality of `q`!
        have hux2 : ¬ G.Adj u x2.val := fun hadj => by
          have hadj' : (G.induce (leastStrongModule G u v)).Adj ⟨u, fun _ hS => hS.2.1⟩ x2 := hadj
          let hshorter := SimpleGraph.Walk.cons hadj' (SimpleGraph.Walk.cons h3 q3)
          have := hmin hshorter
          dsimp only [n, hshorter] at this
          rw [← hqn] at this
          simp only [SimpleGraph.Walk.length_cons] at this
          omega
        have hux3 : ¬ G.Adj u x3.val := fun hadj => by
          have hadj' : (G.induce (leastStrongModule G u v)).Adj ⟨u, fun _ hS => hS.2.1⟩ x3 := hadj
          let hshorter := SimpleGraph.Walk.cons hadj' q3
          have := hmin hshorter
          dsimp only [n, hshorter] at this
          rw [← hqn] at this
          simp only [SimpleGraph.Walk.length_cons] at this
          omega
        have hx1x3 : ¬ G.Adj x1.val x3.val := fun hadj => by
          have hadj' : (G.induce (leastStrongModule G u v)).Adj x1 x3 := hadj
          let hshorter := SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons hadj' q3)
          have := hmin hshorter
          dsimp only [n, hshorter] at this
          rw [← hqn] at this
          simp only [SimpleGraph.Walk.length_cons] at this
          omega
        have h1' : G.Adj u x1.val := h1
        have h2' : G.Adj x1.val x2.val := h2
        have h3' : G.Adj x2.val x3.val := h3
        exact hG.false (pathGraph4_emb_of_four' h1' h2' h3' hux2 hux3 hx1x3).some

/-- Label well-definedness: if `S(u, v) = S(u', v')` (with `u ≠ v`, `u' ≠ v'`), then
`G.Adj u v ↔ G.Adj u' v'`. -/
theorem adj_iff_of_leastStrongModule_eq {G : SimpleGraph V}
    (hG : IsEmpty (pathGraph 4 ↪g G)) {u v u' v' : V} (huv : u ≠ v) (hu'v' : u' ≠ v')
    (hEq : leastStrongModule G u v = leastStrongModule G u' v') :
    G.Adj u v ↔ G.Adj u' v' := by
  have hdir : ∀ {H : SimpleGraph V}, IsEmpty (pathGraph 4 ↪g H) →
      ∀ {a b c d : V}, a ≠ b → c ≠ d →
      leastStrongModule H a b = leastStrongModule H c d → ¬ H.Adj a b → ¬ H.Adj c d := by
    intro H hH a b c d hab hcd hS hna hcd_a
    have hdisj := not_reachable_in_leastStrongModule hH hab hna
    have hdisjC := not_reachable_in_leastStrongModule (compl_isEmpty_pathGraph4 hH) hcd
      (by simp [compl_adj, hcd_a])
    have hEqS : leastStrongModule H a b = leastStrongModule Hᶜ c d :=
      hS.trans (leastStrongModule_compl (G := H) (u := c) (v := d)).symm
    have htr : ∀ {S T : Set V} (hST : S = T) {x y : V} (hxS : x ∈ S) (hyS : y ∈ S),
        (Hᶜ.induce S).Reachable ⟨x, hxS⟩ ⟨y, hyS⟩ →
        (Hᶜ.induce T).Reachable ⟨x, hST ▸ hxS⟩ ⟨y, hST ▸ hyS⟩ := by
      rintro S _ rfl _ _ _ _ h; exact h
    -- Since `H[S]` is disconnected, `(H[S])ᶜ` is connected (diameter ≤ 2)!
    have haS : a ∈ leastStrongModule H a b := fun _ h => h.2.1
    have hbS : b ∈ leastStrongModule H a b := fun _ h => h.2.2
    have hcS : c ∈ leastStrongModule H a b := hS ▸ (fun _ h => h.2.1)
    have hdS : d ∈ leastStrongModule H a b := hS ▸ (fun _ h => h.2.2)
    have hconn : ∀ x y : leastStrongModule H a b,
        ¬ (H.induce (leastStrongModule H a b)).Reachable x y →
        (Hᶜ.induce (leastStrongModule H a b)).Adj x y := fun x y hnr => by
      have hne : x.val ≠ y.val := fun h => hnr (Subtype.ext h ▸ SimpleGraph.Reachable.refl x)
      refine ⟨hne, fun hadj => hnr (SimpleGraph.Adj.reachable hadj)⟩
    have hreach : (Hᶜ.induce (leastStrongModule H a b)).Reachable ⟨c, hcS⟩ ⟨d, hdS⟩ := by
      by_cases hca : (H.induce (leastStrongModule H a b)).Reachable ⟨c, hcS⟩ ⟨a, haS⟩
      · by_cases hda : (H.induce (leastStrongModule H a b)).Reachable ⟨d, hdS⟩ ⟨a, haS⟩
        · have hcb : ¬ (H.induce (leastStrongModule H a b)).Reachable ⟨c, hcS⟩ ⟨b, hbS⟩ :=
            fun h => hdisj (hca.symm.trans h)
          have hdb : ¬ (H.induce (leastStrongModule H a b)).Reachable ⟨d, hdS⟩ ⟨b, hbS⟩ :=
            fun h => hdisj (hda.symm.trans h)
          exact (hconn _ _ hcb).reachable.trans (hconn _ _ hdb).reachable.symm
        · exact (hconn ⟨c, hcS⟩ ⟨d, hdS⟩ (fun h => hda (h.symm.trans hca))).reachable
      · by_cases hda : (H.induce (leastStrongModule H a b)).Reachable ⟨d, hdS⟩ ⟨a, haS⟩
        · exact (hconn ⟨c, hcS⟩ ⟨d, hdS⟩ (fun h => hca (h.trans hda))).reachable
        · exact (hconn _ _ hca).reachable.trans (hconn _ _ hda).reachable.symm
    exact hdisjC (htr hEqS hcS hdS hreach)
  constructor
  · intro h; by_contra hna; exact hdir hG hu'v' huv hEq.symm hna h
  · intro h; by_contra hna; exact hdir hG huv hu'v' hEq hna h

/-- The decomposition tree (cotree) of an arbitrary cograph `G` on `RobustModule G`. -/
noncomputable def decompTree (G : SimpleGraph V) (hG : IsEmpty (pathGraph 4 ↪g G)) :
    Cotree (RobustModule G) := by
  classical
  let leR : RobustModule G → RobustModule G → Prop := fun A B => B.val ⊆ A.val
  let infR : RobustModule G → RobustModule G → RobustModule G := fun A B =>
    if h1 : B.val ⊆ A.val then A
    else if h2 : A.val ⊆ B.val then B
    else
      let a := A.nonempty.some
      let b := B.nonempty.some
      have hab : a ≠ b := by
        intro hEq
        have hnoOv := A.isStrong.2 B.val B.isStrong.1
        exact hnoOv ⟨⟨a, A.nonempty.some_mem, hEq ▸ B.nonempty.some_mem⟩, h2, h1⟩
      ⟨leastStrongModule G a b, .inr ⟨a, b, hab, rfl⟩⟩
  have hinf_sub_left : ∀ A B : RobustModule G, A.val ⊆ (infR A B).val := by
    intro A B
    by_cases h1 : B.val ⊆ A.val
    · simp only [infR, h1, ↓reduceDIte]; exact Subset.rfl
    · by_cases h2 : A.val ⊆ B.val
      · simp only [infR, h1, h2, ↓reduceDIte]
      · simp only [infR, h1, h2, ↓reduceDIte]
        have ha : A.nonempty.some ∈ A.val := A.nonempty.some_mem
        have hb : B.nonempty.some ∈ B.val := B.nonempty.some_mem
        have hdisj : Disjoint A.val B.val := Set.disjoint_left.mpr fun x hxA hxB =>
          A.isStrong.2 B.val B.isStrong.1 ⟨⟨x, hxA, hxB⟩, h2, h1⟩
        have hbA : B.nonempty.some ∉ A.val := fun h => Set.disjoint_left.mp hdisj h hb
        by_contra hnot
        exact A.isStrong.2 (leastStrongModule G A.nonempty.some B.nonempty.some)
          (isStrongModule_leastStrongModule G _ _).1
          ⟨⟨A.nonempty.some, ha, fun _ hS => hS.2.1⟩, hnot,
            fun hsub => hbA (hsub (fun _ hS => hS.2.2))⟩
  have hinf_sub_right : ∀ A B : RobustModule G, B.val ⊆ (infR A B).val := by
    intro A B
    by_cases h1 : B.val ⊆ A.val
    · simp only [infR, h1, ↓reduceDIte]
    · by_cases h2 : A.val ⊆ B.val
      · simp only [infR, h1, h2, ↓reduceDIte]; exact Subset.rfl
      · simp only [infR, h1, h2, ↓reduceDIte]
        have ha : A.nonempty.some ∈ A.val := A.nonempty.some_mem
        have hb : B.nonempty.some ∈ B.val := B.nonempty.some_mem
        have hdisj : Disjoint A.val B.val := Set.disjoint_left.mpr fun x hxA hxB =>
          A.isStrong.2 B.val B.isStrong.1 ⟨⟨x, hxA, hxB⟩, h2, h1⟩
        have haB : A.nonempty.some ∉ B.val := fun h => Set.disjoint_left.mp hdisj ha h
        by_contra hnot
        exact B.isStrong.2 (leastStrongModule G A.nonempty.some B.nonempty.some)
          (isStrongModule_leastStrongModule G _ _).1
          ⟨⟨B.nonempty.some, hb, fun _ hS => hS.2.2⟩, hnot,
            fun hsub => haB (hsub (fun _ hS => hS.2.1))⟩
  have hinf_least : ∀ A B C : RobustModule G, A.val ⊆ C.val → B.val ⊆ C.val →
      (infR A B).val ⊆ C.val := by
    intro A B C hAC hBC
    by_cases h1 : B.val ⊆ A.val
    · simp only [infR, h1, ↓reduceDIte]; exact hAC
    · by_cases h2 : A.val ⊆ B.val
      · simp only [infR, h1, h2, ↓reduceDIte]; exact hBC
      · simp only [infR, h1, h2, ↓reduceDIte]
        exact sInter_subset_of_mem ⟨C.isStrong, hAC A.nonempty.some_mem, hBC B.nonempty.some_mem⟩
  let ord : SemilatticeInf (RobustModule G) :=
    { le := leR
      lt := fun A B => B.val ⊂ A.val
      le_refl := fun _ => Subset.rfl
      le_trans := fun _ _ _ h1 h2 => h2.trans h1
      lt_iff_le_not_ge := fun _ _ => ssubset_iff_subset_ne.trans
        ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 (subset_antisymm h1 h3)⟩,
         fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 h3.symm.subset⟩⟩
      le_antisymm := fun _ _ h1 h2 => Subtype.ext (subset_antisymm h2 h1)
      inf := infR
      inf_le_left := hinf_sub_left
      inf_le_right := hinf_sub_right
      le_inf := fun C A B hCA hCB => hinf_least A B C hCA hCB }
  let lab : RobustModule G → Fin 3 := fun A =>
    if h : ∃ u : V, A.val = {u} then 2
    else if ∃ u v : V, u ≠ v ∧ A.val = leastStrongModule G u v ∧ G.Adj u v then 1
    else 0
  have hlab2 : ∀ A : RobustModule G, lab A = 2 ↔ ∃ u : V, A.val = {u} := by
    intro A
    dsimp only [lab]
    split_ifs with h1 h2
    · exact iff_of_true rfl h1
    · exact iff_of_false (by decide) h1
    · exact iff_of_false (by decide) h1
  have hlab_uv : ∀ {u v : V} (huv : u ≠ v) (A : RobustModule G),
      A.val = leastStrongModule G u v →
      lab A = if G.Adj u v then 1 else 0 := by
    intro u v huv A hA
    have hnotSing : ¬ ∃ w : V, A.val = {w} := by
      rintro ⟨w, hw⟩
      have hu : u ∈ ({w} : Set V) := hw ▸ hA.symm ▸ (fun _ hS => hS.2.1)
      have hv : v ∈ ({w} : Set V) := hw ▸ hA.symm ▸ (fun _ hS => hS.2.2)
      exact huv ((mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp hv).symm)
    by_cases hadj : G.Adj u v
    · have hex : ∃ u' v' : V, u' ≠ v' ∧ A.val = leastStrongModule G u' v' ∧ G.Adj u' v' :=
        ⟨u, v, huv, hA, hadj⟩
      simp only [lab, hnotSing, hex, hadj, ↓reduceDIte, ↓reduceIte]
    · have hnex : ¬ ∃ u' v' : V, u' ≠ v' ∧ A.val = leastStrongModule G u' v' ∧ G.Adj u' v' := by
        rintro ⟨u', v', hu'v', hA', hadj'⟩
        exact hadj ((adj_iff_of_leastStrongModule_eq hG huv hu'v' (hA.symm.trans hA')).mpr hadj')
      simp only [lab, hnotSing, hnex, hadj, ↓reduceDIte, ↓reduceIte]
  have hdensity : ∀ {H : SimpleGraph V}, IsEmpty (pathGraph 4 ↪g H) →
      ∀ {A B : Set V} {u v x y : V},
      A = leastStrongModule H u v → B = leastStrongModule H x y →
      u ≠ v → x ≠ y → ¬ H.Adj u v → ¬ H.Adj x y → B ⊂ A →
      ∃ C : Set V, ∃ a b : V, a ≠ b ∧ C = leastStrongModule H a b ∧ H.Adj a b ∧ B ⊂ C ∧ C ⊂ A := by
    intro H hH A B u v x y hA hB huv hxy huv_na hxy_na hBA
    have hAstr : IsStrongModule H A := hA ▸ isStrongModule_leastStrongModule H u v
    have hBstr : IsStrongModule H B := hB ▸ isStrongModule_leastStrongModule H x y
    have hexEdge : ∃ z ∈ A \ B, ∃ b ∈ B, H.Adj z b := by
      by_contra hno
      push Not at hno
      obtain ⟨z, hzA, hzB⟩ := exists_of_ssubset hBA
      let B1 : Set V := {w | ∃ hw : w ∈ B,
        (H.induce B).Reachable ⟨x, hB ▸ (fun _ h => h.2.1)⟩ ⟨w, hw⟩}
      let Cz : Set V := {w | ∃ hw : w ∈ A,
        (H.induce A).Reachable ⟨z, hzA⟩ ⟨w, hw⟩}
      have hCz_disj : ∀ w ∈ Cz, w ∉ B := by
        rintro w ⟨hwA, ⟨p⟩⟩ hwB
        -- A walk in `H[A]` from `z ∈ A \ B` to `w ∈ B` must cross an edge between `A \ B` and `B`.
        have hcross : ∀ {s t : A} (q : (H.induce A).Walk s t),
            s.val ∉ B → t.val ∈ B → ∃ z' ∈ A \ B, ∃ b' ∈ B, H.Adj z' b' := by
          intro s t q
          induction q with
          | nil => intro hs ht; exact absurd ht hs
          | @cons a' b' c' hadj q' ih =>
            intro ha' hc'
            by_cases hb' : b'.val ∈ B
            · exact ⟨a'.val, ⟨a'.property, ha'⟩, b'.val, hb', hadj⟩
            · exact ih hb' hc'
        obtain ⟨z', hz', b', hb', hadj⟩ := hcross p hzB hwB
        exact hno z' hz' b' hb' hadj
      let N : Set V := B1 ∪ Cz
      have hNmod : IsModule H N := by
        intro p hp q hq r hr
        by_cases hrA : r ∈ A
        · have hnoN : ∀ s ∈ N, ¬ H.Adj r s := by
            intro s hs hrs
            rcases hs with ⟨hsB, hr_x⟩ | ⟨hsA, hr_z⟩
            · by_cases hrB : r ∈ B
              · exact hr (.inl ⟨hrB,
                  hr_x.trans (SimpleGraph.Adj.reachable (G := H.induce B) hrs.symm)⟩)
              · exact hno r ⟨hrA, hrB⟩ s hsB hrs
            · exact hr (.inr ⟨hrA,
                hr_z.trans (SimpleGraph.Adj.reachable (G := H.induce A) hrs.symm)⟩)
          exact iff_of_false (hnoN p hp) (hnoN q hq)
        · have hpA : p ∈ A := by
            rcases hp with ⟨h, _⟩ | ⟨h, _⟩
            · exact hBA.1 h
            · exact h
          have hqA : q ∈ A := by
            rcases hq with ⟨h, _⟩ | ⟨h, _⟩
            · exact hBA.1 h
            · exact h
          exact hAstr.1 p hpA q hqA r hrA
      have hxN : x ∈ N := .inl ⟨hB ▸ (fun _ h => h.2.1), SimpleGraph.Reachable.refl _⟩
      have hxB : x ∈ B := hB ▸ (fun _ h => h.2.1)
      have hyB : y ∈ B := hB ▸ (fun _ h => h.2.2)
      have hyN : y ∉ N := by
        rintro (⟨_, hreach⟩ | hCz)
        · have := not_reachable_in_leastStrongModule hH hxy hxy_na
          subst hB
          exact this hreach
        · exact hCz_disj y hCz hyB
      have hzN : z ∈ N := .inr ⟨hzA, SimpleGraph.Reachable.refl _⟩
      exact hBstr.2 N hNmod ⟨⟨x, hxB, hxN⟩, fun hsub => hyN (hsub hyB), fun hsub => hzB (hsub hzN)⟩
    obtain ⟨z, ⟨hzA, hzB⟩, b, hbB, hzb⟩ := hexEdge
    let C := leastStrongModule H z b
    have hCsubA : C ⊆ A := sInter_subset_of_mem ⟨hAstr, hzA, hBA.1 hbB⟩
    have hBsubC : B ⊆ C := by
      by_contra hnot
      exact hBstr.2 C (isStrongModule_leastStrongModule H z b).1
        ⟨⟨b, hbB, fun _ hS => hS.2.2⟩, hnot, fun hsub => hzB (hsub (fun _ hS => hS.2.1))⟩
    have hBneC : B ≠ C := fun h => hzB (h ▸ (fun _ hS => hS.2.1))
    have hCneA : C ≠ A := fun hEq =>
      huv_na ((adj_iff_of_leastStrongModule_eq hH huv hzb.ne (hA.symm.trans hEq.symm)).mpr hzb)
    exact ⟨C, z, b, hzb.ne, rfl, hzb, ⟨hBsubC, fun h => hBneC (subset_antisymm hBsubC h)⟩,
      ⟨hCsubA, fun h => hCneA (subset_antisymm hCsubA h)⟩⟩
  exact
    { order := ord
      label := lab
      tree_order := fun X Y Z hYX hZX => by
        by_contra hnot
        push Not at hnot
        exact Y.isStrong.2 Z.val Z.isStrong.1
          ⟨⟨X.nonempty.some, hYX X.nonempty.some_mem, hZX X.nonempty.some_mem⟩, hnot.2, hnot.1⟩
      leaf_iff := fun X => by
        rw [hlab2 X]
        constructor
        · rintro ⟨u, hu⟩ Y hXY
          change Y.val ⊆ X.val at hXY
          apply Subtype.ext
          apply subset_antisymm hXY _
          obtain ⟨y, hy⟩ := Y.nonempty
          have hyu : y = u := by simpa [hu] using hXY hy
          intro x hx
          have hxu : x = u := by simpa [hu] using hx
          rwa [hxu, ← hyu]
        · intro hmax
          obtain ⟨u, hu⟩ := X.nonempty
          have hle : ord.le X ⟨{u}, .inl ⟨u, rfl⟩⟩ := singleton_subset_iff.mpr hu
          have hEq := hmax ⟨{u}, .inl ⟨u, rfl⟩⟩ hle
          exact ⟨u, congrArg Subtype.val hEq.symm⟩
      ramified := fun X hX => by
        have hnotSing : ¬ ∃ u : V, X.val = {u} := fun h => hX ((hlab2 X).mpr h)
        rcases X.property with hSing | ⟨u, v, huv, hXeq⟩
        · exact absurd hSing hnotSing
        · let U : RobustModule G := ⟨{u}, .inl ⟨u, rfl⟩⟩
          let W : RobustModule G := ⟨{v}, .inl ⟨v, rfl⟩⟩
          refine ⟨U, W, (hlab2 U).mpr ⟨u, rfl⟩, (hlab2 W).mpr ⟨v, rfl⟩, ?_⟩
          apply Subtype.ext
          apply subset_antisymm
          · exact hinf_least U W X (singleton_subset_iff.mpr (hXeq ▸ fun _ hS => hS.2.1))
              (singleton_subset_iff.mpr (hXeq ▸ fun _ hS => hS.2.2))
          · rw [hXeq]
            exact sInter_subset_of_mem ⟨(infR U W).isStrong,
              hinf_sub_left U W (mem_singleton u), hinf_sub_right U W (mem_singleton v)⟩
      dense := fun X Y hXY hX2 hY2 hlabEq => by
        have hXns : ¬ ∃ u : V, X.val = {u} := fun h => hX2 ((hlab2 X).mpr h)
        have hYns : ¬ ∃ u : V, Y.val = {u} := fun h => hY2 ((hlab2 Y).mpr h)
        rcases X.property with h | ⟨u, v, huv, hXeq⟩
        · exact absurd h hXns
        rcases Y.property with h | ⟨x, y, hxy, hYeq⟩
        · exact absurd h hYns
        have hlabX := hlab_uv huv X hXeq
        have hlabY := hlab_uv hxy Y hYeq
        by_cases huv_a : G.Adj u v
        · have hxy_a : G.Adj x y := by
            by_contra hna
            simp only [huv_a, ↓reduceIte] at hlabX
            simp only [hna, ↓reduceIte] at hlabY
            have : (1 : Fin 3) = 0 := hlabX.symm.trans (hlabEq.trans hlabY)
            exact absurd this (by decide)
          obtain ⟨C, a, b, hab, hCeq, habC, hBC, hCA⟩ := hdensity (compl_isEmpty_pathGraph4 hG)
            (hXeq.trans leastStrongModule_compl.symm) (hYeq.trans leastStrongModule_compl.symm)
            huv hxy (by simp [compl_adj, huv_a]) (by simp [compl_adj, hxy_a]) hXY
          rw [leastStrongModule_compl] at hCeq
          let Z : RobustModule G := ⟨C, .inr ⟨a, b, hab, hCeq⟩⟩
          have hab_na : ¬ G.Adj a b := by simpa [compl_adj, hab] using habC
          have hZlab : lab Z = 0 := by simp [hlab_uv hab Z hCeq, hab_na]
          refine ⟨Z, hCA, hBC, by rw [hZlab]; decide, ?_⟩
          simp only [huv_a, ↓reduceIte] at hlabX
          rw [hZlab, hlabX]; decide
        · have hxy_na : ¬ G.Adj x y := by
            intro ha
            simp only [huv_a, ↓reduceIte] at hlabX
            simp only [ha, ↓reduceIte] at hlabY
            have : (0 : Fin 3) = 1 := hlabX.symm.trans (hlabEq.trans hlabY)
            exact absurd this (by decide)
          obtain ⟨C, a, b, hab, hCeq, hab_a, hBC, hCA⟩ :=
            hdensity hG hXeq hYeq huv hxy huv_a hxy_na hXY
          let Z : RobustModule G := ⟨C, .inr ⟨a, b, hab, hCeq⟩⟩
          have hZlab : lab Z = 1 := by simp [hlab_uv hab Z hCeq, hab_a]
          refine ⟨Z, hCA, hBC, by rw [hZlab]; decide, ?_⟩
          simp only [huv_a, ↓reduceIte] at hlabX
          rw [hZlab, hlabX]; decide }

@[simp]
theorem decompTree_order_le (G : SimpleGraph V) (hG : IsEmpty (pathGraph 4 ↪g G))
    (A B : RobustModule G) :
    (decompTree G hG).order.le A B ↔ B.val ⊆ A.val := Iff.rfl

@[simp]
theorem decompTree_label_singleton (G : SimpleGraph V) (hG : IsEmpty (pathGraph 4 ↪g G)) (u : V) :
    (decompTree G hG).label ⟨{u}, .inl ⟨u, rfl⟩⟩ = 2 := by
  dsimp only [decompTree]
  simp

theorem decompTree_label_pair_eq_one (G : SimpleGraph V) (hG : IsEmpty (pathGraph 4 ↪g G))
    {u v : V} (huv : u ≠ v) (hadj : G.Adj u v) :
    (decompTree G hG).label ⟨leastStrongModule G u v, .inr ⟨u, v, huv, rfl⟩⟩ = 1 := by
  dsimp only [decompTree]
  have hns : ¬ ∃ w : V, leastStrongModule G u v = {w} := by
    rintro ⟨w, hw⟩
    have hu : u ∈ ({w} : Set V) := hw ▸ fun _ hS => hS.2.1
    have hv : v ∈ ({w} : Set V) := hw ▸ fun _ hS => hS.2.2
    exact huv ((mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp hv).symm)
  have hex : ∃ u' v', u' ≠ v' ∧ leastStrongModule G u v = leastStrongModule G u' v' ∧
      G.Adj u' v' := ⟨u, v, huv, rfl, hadj⟩
  simp [hns, hex]

theorem decompTree_label_pair_eq_zero (G : SimpleGraph V) (hG : IsEmpty (pathGraph 4 ↪g G))
    {u v : V} (huv : u ≠ v) (hna : ¬ G.Adj u v) :
    (decompTree G hG).label ⟨leastStrongModule G u v, .inr ⟨u, v, huv, rfl⟩⟩ = 0 := by
  dsimp only [decompTree]
  have hns : ¬ ∃ w : V, leastStrongModule G u v = {w} := by
    rintro ⟨w, hw⟩
    have hu : u ∈ ({w} : Set V) := hw ▸ fun _ hS => hS.2.1
    have hv : v ∈ ({w} : Set V) := hw ▸ fun _ hS => hS.2.2
    exact huv ((mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp hv).symm)
  have hnex : ¬ ∃ u' v', u' ≠ v' ∧ leastStrongModule G u v = leastStrongModule G u' v' ∧
      G.Adj u' v' := by
    rintro ⟨u', v', hu'v', hEq, ha'⟩
    exact hna ((adj_iff_of_leastStrongModule_eq hG huv hu'v' hEq).mpr ha')
  simp [hns, hnex]

/-- The leaf-meet graph of `decompTree G hG` is canonically isomorphic to `G`. -/
noncomputable def graphOfCotree_decompTree_iso (G : SimpleGraph V)
    (hG : IsEmpty (pathGraph 4 ↪g G)) :
    graphOfCotree (decompTree G hG) ≃g G := by
  classical
  have hleaf : ∀ X : RobustModule G, (decompTree G hG).label X = 2 ↔ ∃ u : V, X.val = {u} := by
    intro X
    rw [(decompTree G hG).leaf_iff X]
    constructor
    · intro hmax
      obtain ⟨u, hu⟩ := X.nonempty
      have hEq := hmax ⟨{u}, .inl ⟨u, rfl⟩⟩ (singleton_subset_iff.mpr hu)
      exact ⟨u, congrArg Subtype.val hEq.symm⟩
    · rintro ⟨u, hu⟩ Y hXY
      change Y.val ⊆ X.val at hXY
      apply Subtype.ext
      apply subset_antisymm hXY _
      obtain ⟨y, hy⟩ := Y.nonempty
      have hyu : y = u := by simpa [hu] using hXY hy
      intro x hx
      have hxu : x = u := by simpa [hu] using hx
      rwa [hxu, ← hyu]
  let toV : {X : RobustModule G // (decompTree G hG).label X = 2} → V :=
    fun X => ((hleaf X.val).mp X.property).choose
  have htoV : ∀ X, X.val.val = {toV X} := fun X => ((hleaf X.val).mp X.property).choose_spec
  let fromV : V → {X : RobustModule G // (decompTree G hG).label X = 2} :=
    fun u => ⟨⟨{u}, .inl ⟨u, rfl⟩⟩, (hleaf _).mpr ⟨u, rfl⟩⟩
  refine
    { toFun := toV
      invFun := fromV
      left_inv := fun X => by
        apply Subtype.ext; apply Subtype.ext
        exact (htoV X).symm
      right_inv := fun u => by
        have h : ({u} : Set V) = {toV (fromV u)} := htoV (fromV u)
        exact (mem_singleton_iff.mp (h ▸ mem_singleton u)).symm
      map_rel_iff' := fun {X Y} => by
        change G.Adj (toV X) (toV Y) ↔
          X ≠ Y ∧ (decompTree G hG).label ((decompTree G hG).order.inf X.val Y.val) = 1
        by_cases hXY : X = Y
        · subst hXY; simp
        · have hne : toV X ≠ toV Y := fun h => hXY (Subtype.ext (Subtype.ext (by
            rw [htoV X, htoV Y, h])))
          simp only [hXY, ne_eq, not_false_eq_true, true_and]
          let M := (decompTree G hG).order.inf X.val Y.val
          have hMeq : M.val = leastStrongModule G (toV X) (toV Y) := by
            let _ : SemilatticeInf (RobustModule G) := (decompTree G hG).order
            let S : RobustModule G :=
              ⟨leastStrongModule G (toV X) (toV Y), .inr ⟨toV X, toV Y, hne, rfl⟩⟩
            apply subset_antisymm
            · have hsub : M.val ⊆ S.val :=
                (decompTree G hG).order.le_inf S X.val Y.val
                  (show X.val.val ⊆ S.val by
                    rw [htoV X]; exact singleton_subset_iff.mpr fun _ hS => hS.2.1)
                  (show Y.val.val ⊆ S.val by
                    rw [htoV Y]; exact singleton_subset_iff.mpr fun _ hS => hS.2.2)
              exact hsub
            · exact sInter_subset_of_mem ⟨M.isStrong,
                (decompTree G hG).order.inf_le_left X.val Y.val
                  (by rw [htoV X]; exact mem_singleton _),
                (decompTree G hG).order.inf_le_right X.val Y.val
                  (by rw [htoV Y]; exact mem_singleton _)⟩
          have hlabM : (decompTree G hG).label M = if G.Adj (toV X) (toV Y) then 1 else 0 := by
            dsimp only [decompTree]
            have hns : ¬ ∃ w : V, M.val = {w} := by
              rintro ⟨w, hw⟩
              have h1 : toV X ∈ ({w} : Set V) := hw ▸ hMeq.symm ▸ (fun _ hS => hS.2.1)
              have h2 : toV Y ∈ ({w} : Set V) := hw ▸ hMeq.symm ▸ (fun _ hS => hS.2.2)
              exact hne ((mem_singleton_iff.mp h1).trans (mem_singleton_iff.mp h2).symm)
            by_cases ha : G.Adj (toV X) (toV Y)
            · have hex : ∃ u' v' : V,
                  u' ≠ v' ∧ M.val = leastStrongModule G u' v' ∧ G.Adj u' v' :=
                ⟨toV X, toV Y, hne, hMeq, ha⟩
              simp only [hns, hex, ha, ↓reduceDIte, ↓reduceIte]
            · have hnex : ¬ ∃ u' v' : V,
                  u' ≠ v' ∧ M.val = leastStrongModule G u' v' ∧ G.Adj u' v' := by
                rintro ⟨u', v', hu'v', hM', ha'⟩
                have hiff := adj_iff_of_leastStrongModule_eq hG hne hu'v' (hMeq.symm.trans hM')
                exact ha (hiff.mpr ha')
              simp only [hns, hnex, ha, ↓reduceDIte, ↓reduceIte]
          change G.Adj (toV X) (toV Y) ↔ (decompTree G hG).label M = 1
          rw [hlabM]
          split_ifs with ha <;> simp [ha] }

/-- **Lemma 4.8 (`claim:M`, tree-meet identity `(*)`)**: In any cotree `T` with leaf-meet graph
`G = graphOfCotree T`, for distinct leaves `u, v`,
`w ∈ leastModule G u v ↔ w ⊓ u > u ⊓ v ∨ w ⊓ v > u ⊓ v`. -/
theorem mem_leastModule_graphOfCotree_iff {α : Type*} (T : Cotree α)
    {u v : {x : α // T.label x = 2}} (huv : u ≠ v) (w : {x : α // T.label x = 2}) :
    w ∈ leastModule (graphOfCotree T) u v ↔
      T.order.lt (T.order.inf u.val v.val) (T.order.inf w.val u.val) ∨
      T.order.lt (T.order.inf u.val v.val) (T.order.inf w.val v.val) := by
  let _ : SemilatticeInf α := T.order
  let R : Set {x : α // T.label x = 2} :=
    {x | u.val ⊓ v.val < x.val ⊓ u.val ∨ u.val ⊓ v.val < x.val ⊓ v.val}
  have huR : u ∈ R := .inl (by
    rw [inf_idem]
    refine lt_of_le_of_ne inf_le_left fun hEq => huv (Subtype.ext ?_)
    have hle : u.val ≤ v.val := hEq ▸ inf_le_right
    exact ((T.leaf_iff u.val).mp u.property v.val hle).symm)
  have hvR : v ∈ R := .inr (by
    rw [inf_idem]
    refine lt_of_le_of_ne inf_le_right fun hEq => huv (Subtype.ext ?_)
    have hle : v.val ≤ u.val := hEq ▸ inf_le_left
    exact (T.leaf_iff v.val).mp v.property u.val hle)
  have hRmod : IsModule (graphOfCotree T) R := by
    intro x hx y hy z hz
    have hxz : z ≠ x := fun h => hz (h ▸ hx)
    have hyz : z ≠ y := fun h => hz (h ▸ hy)
    have hmeet : ∀ a ∈ R, z.val ⊓ a.val = z.val ⊓ u.val := by
      intro a ha
      have hzu : ¬ (u.val ⊓ v.val < z.val ⊓ u.val) := fun h => hz (.inl h)
      have hzv : ¬ (u.val ⊓ v.val < z.val ⊓ v.val) := fun h => hz (.inr h)
      have hle_uv : ∀ c : α, ¬ (u.val ⊓ v.val < z.val ⊓ c) → u.val ⊓ v.val < c ⊓ u.val →
          z.val ⊓ c = z.val ⊓ u.val := by
        intro c hzc hcu
        have hcomp := T.tree_order c (z.val ⊓ c) (c ⊓ u.val) inf_le_right inf_le_left
        rcases hcomp with h1 | h1
        · apply le_antisymm
          · exact le_inf inf_le_left (h1.trans inf_le_right)
          · have hcomp2 := T.tree_order u.val (z.val ⊓ u.val) (c ⊓ u.val) inf_le_right inf_le_right
            rcases hcomp2 with h2 | h2
            · exact le_inf inf_le_left (h2.trans inf_le_left)
            · exact absurd (lt_of_lt_of_le hcu h2) hzu
        · have hle : u.val ⊓ v.val ≤ z.val ⊓ c := hcu.le.trans h1
          exact absurd (lt_of_lt_of_le hcu h1) hzc
      have hzuv : z.val ⊓ u.val = z.val ⊓ v.val := by
        have h1 : z.val ⊓ u.val ≤ u.val ⊓ v.val := by
          rcases T.tree_order u.val (z.val ⊓ u.val) (u.val ⊓ v.val) inf_le_right inf_le_left
            with h | h
          · exact h
          · exact (le_antisymm h (by
              by_contra hne
              exact hzu (lt_of_le_of_ne h fun hEq => hne hEq.symm.le))).symm.le
        have h2 : z.val ⊓ v.val ≤ u.val ⊓ v.val := by
          rcases T.tree_order v.val (z.val ⊓ v.val) (u.val ⊓ v.val) inf_le_right inf_le_right
            with h | h
          · exact h
          · exact (le_antisymm h (by
              by_contra hne
              exact hzv (lt_of_le_of_ne h fun hEq => hne hEq.symm.le))).symm.le
        exact le_antisymm
          (le_inf inf_le_left (h1.trans inf_le_right))
          (le_inf inf_le_left (h2.trans inf_le_left))
      rcases ha with hau | hav
      · exact hle_uv a.val (fun h => hzu (T.lt_inf_trans h hau)) hau
      · rw [hzuv]
        have hcomp := T.tree_order a.val (z.val ⊓ a.val) (a.val ⊓ v.val) inf_le_right inf_le_left
        rcases hcomp with h1 | h1
        · apply le_antisymm
          · exact le_inf inf_le_left (h1.trans inf_le_right)
          · rcases T.tree_order v.val (z.val ⊓ v.val) (a.val ⊓ v.val) inf_le_right inf_le_right
              with h2 | h2
            · exact le_inf inf_le_left (h2.trans inf_le_left)
            · exact absurd (lt_of_lt_of_le hav h2) hzv
        · exact absurd (lt_of_lt_of_le hav h1)
            (fun h => hzv (T.lt_inf_trans h hav))
    simp only [graphOfCotree_adj, hxz, hyz, ne_eq, not_false_eq_true, true_and]
    change T.label (z.val ⊓ x.val) = 1 ↔ T.label (z.val ⊓ y.val) = 1
    rw [hmeet x hx, hmeet y hy]
  constructor
  · exact fun hw => leastModule_subset hRmod huR hvR hw
  · intro hwR
    by_cases hwu : w = u
    · subst hwu; exact mem_leastModule_left _ _ _
    by_cases hwv : w = v
    · subst hwv; exact mem_leastModule_right _ _ _
    have hside : ∀ a b : {x : α // T.label x = 2}, a ≠ b → w ≠ a → w ≠ b →
        a.val ⊓ b.val < w.val ⊓ a.val → w ∈ leastModule (graphOfCotree T) a b := by
      intro a b hab hwa hwb hwa_gt
      have hwb_eq : w.val ⊓ b.val = a.val ⊓ b.val := T.inf_eq_of_lt_inf hwa_gt
      by_cases hlab : T.label (w.val ⊓ a.val) = T.label (w.val ⊓ b.val)
      · have hwa2 : T.label (w.val ⊓ a.val) ≠ 2 := fun h2 => hwa (Subtype.ext (by
          have h1 := (T.leaf_iff (w.val ⊓ a.val)).mp h2 w.val inf_le_left
          have h2' := (T.leaf_iff (w.val ⊓ a.val)).mp h2 a.val inf_le_right
          exact h1.trans h2'.symm))
        have hab2 : T.label (a.val ⊓ b.val) ≠ 2 := fun h2 => hab (Subtype.ext (by
          have h1 := (T.leaf_iff (a.val ⊓ b.val)).mp h2 a.val inf_le_left
          have h2' := (T.leaf_iff (a.val ⊓ b.val)).mp h2 b.val inf_le_right
          exact h1.trans h2'.symm))
        obtain ⟨σ, hσ1, hσ2, hσ2ne, hσlab⟩ :=
          T.dense (a.val ⊓ b.val) (w.val ⊓ a.val) hwa_gt hab2 hwa2 (hwb_eq ▸ hlab).symm
        obtain ⟨t1, t2, ht1, ht2, htinf⟩ := T.ramified σ hσ2ne
        have hpick : ∃ t : α, T.label t = 2 ∧ t ⊓ (w.val ⊓ a.val) = σ := by
          by_cases h1 : σ < t1 ⊓ (w.val ⊓ a.val)
          · refine ⟨t2, ht2, ?_⟩
            apply le_antisymm _ (le_inf (htinf ▸ inf_le_right) hσ2.le)
            by_contra hnot
            have h2 : σ < t2 ⊓ (w.val ⊓ a.val) :=
              lt_of_le_of_ne (le_inf (htinf ▸ inf_le_right) hσ2.le) (fun h => hnot h.symm.le)
            have h2' : σ < (w.val ⊓ a.val) ⊓ t2 := by rwa [inf_comm]
            have h12 := T.lt_inf_trans h1 h2'
            rw [htinf] at h12
            exact lt_irrefl σ h12
          · exact ⟨t1, ht1, T.inf_eq_of_not_lt (htinf ▸ inf_le_left) hσ2.le h1⟩
        obtain ⟨t, ht2, htmeet⟩ := hpick
        let t' : {x : α // T.label x = 2} := ⟨t, ht2⟩
        have htw : t ⊓ w.val = σ := by
          apply le_antisymm _ (le_inf (htmeet ▸ inf_le_left) (hσ2.le.trans inf_le_left))
          rcases T.tree_order w.val (t ⊓ w.val) (w.val ⊓ a.val) inf_le_right inf_le_left with h | h
          · exact htmeet ▸ le_inf inf_le_left h
          · exact absurd (lt_of_lt_of_le hσ2 (htmeet ▸ le_inf (h.trans inf_le_left) le_rfl))
              (lt_irrefl _)
        have hta : t ⊓ a.val = σ := by
          apply le_antisymm _ (le_inf (htmeet ▸ inf_le_left) (hσ2.le.trans inf_le_right))
          rcases T.tree_order a.val (t ⊓ a.val) (w.val ⊓ a.val) inf_le_right inf_le_right with h | h
          · exact htmeet ▸ le_inf inf_le_left h
          · exact absurd (lt_of_lt_of_le hσ2 (htmeet ▸ le_inf (h.trans inf_le_left) le_rfl))
              (lt_irrefl _)
        have htb : t ⊓ b.val = a.val ⊓ b.val := by
          have : a.val ⊓ b.val < t ⊓ a.val := hta ▸ hσ1
          exact T.inf_eq_of_lt_inf this
        have hta_ne : t' ≠ a := fun h => by
          have hEq : t = a.val := congrArg Subtype.val h
          exact hσ2ne (by rw [← hta, hEq, inf_idem]; exact a.property)
        have htb_ne : t' ≠ b := fun h => by
          have hEq : t = b.val := congrArg Subtype.val h
          exact hab2 (by rw [← htb, hEq, inf_idem]; exact b.property)
        have hwt_ne : w ≠ t' := fun h => by
          have hEq : w.val = t := congrArg Subtype.val h
          exact hσ2ne (by rw [← htw, hEq, inf_idem]; exact t'.property)
        have h10 : ∀ l₁ l₂ : Fin 3, l₁ ≠ 2 → l₂ ≠ 2 → l₁ ≠ l₂ → (l₁ = 1 ↔ ¬ l₂ = 1) := by
          intro l₁ l₂ hl₁ hl₂ hne; fin_cases l₁ <;> fin_cases l₂ <;> simp_all
        have hwit1 : Witnesses (graphOfCotree T) a b t' :=
          ⟨hta_ne, htb_ne, by
            simp only [graphOfCotree_adj, hta_ne, htb_ne, ne_eq, not_false_eq_true, true_and]
            change T.label (t ⊓ a.val) = 1 ↔ ¬ T.label (t ⊓ b.val) = 1
            rw [hta, htb]
            exact h10 _ _ hσ2ne hab2 hσlab⟩
        have hwit2 : Witnesses (graphOfCotree T) a t' w :=
          ⟨hwa, hwt_ne, by
            simp only [graphOfCotree_adj, hwa, hwt_ne, ne_eq, not_false_eq_true, true_and]
            change T.label (w.val ⊓ a.val) = 1 ↔ ¬ T.label (w.val ⊓ t) = 1
            rw [inf_comm w.val t, htw]
            exact h10 _ _ hwa2 hσ2ne (by rw [hlab, hwb_eq]; exact hσlab.symm)⟩
        exact twoStep_subset_leastModule (graphOfCotree T) a b
          (.inr (.inr (.inr ⟨t', hwit1, .inl hwit2⟩)))
      · have hwa2 : T.label (w.val ⊓ a.val) ≠ 2 := fun h2 => hwa (Subtype.ext (by
          have h1 := (T.leaf_iff (w.val ⊓ a.val)).mp h2 w.val inf_le_left
          have h2' := (T.leaf_iff (w.val ⊓ a.val)).mp h2 a.val inf_le_right
          exact h1.trans h2'.symm))
        have hwb2 : T.label (w.val ⊓ b.val) ≠ 2 := fun h2 => hwb (Subtype.ext (by
          have h1 := (T.leaf_iff (w.val ⊓ b.val)).mp h2 w.val inf_le_left
          have h2' := (T.leaf_iff (w.val ⊓ b.val)).mp h2 b.val inf_le_right
          exact h1.trans h2'.symm))
        have h10 : ∀ l₁ l₂ : Fin 3, l₁ ≠ 2 → l₂ ≠ 2 → l₁ ≠ l₂ → (l₁ = 1 ↔ ¬ l₂ = 1) := by
          intro l₁ l₂ hl₁ hl₂ hne; fin_cases l₁ <;> fin_cases l₂ <;> simp_all
        have hwit : Witnesses (graphOfCotree T) a b w :=
          ⟨hwa, hwb, by
            simp only [graphOfCotree_adj, hwa, hwb, ne_eq, not_false_eq_true, true_and]
            exact h10 _ _ hwa2 hwb2 hlab⟩
        exact twoStep_subset_leastModule (graphOfCotree T) a b (.inr (.inr (.inl hwit)))
    rcases hwR with hwu_gt | hwv_gt
    · exact hside u v huv hwu hwv hwu_gt
    · have hcomm : leastModule (graphOfCotree T) v u = leastModule (graphOfCotree T) u v := by
        ext x; simp only [mem_leastModule_iff]; tauto
      rw [← hcomm]
      exact hside v u huv.symm hwv hwu (by rwa [inf_comm v.val u.val])

/-- In any cotree `T`, the strong module `S(u, v)` in `graphOfCotree T` is precisely the upper
cone `{w | u ⊓ v ≤ w}` of leaves above `u ⊓ v`. -/
theorem mem_leastStrongModule_graphOfCotree_iff {α : Type*} (T : Cotree α)
    {u v : {x : α // T.label x = 2}} (huv : u ≠ v) (w : {x : α // T.label x = 2}) :
    w ∈ leastStrongModule (graphOfCotree T) u v ↔ T.order.le (T.order.inf u.val v.val) w.val := by
  let _ : SemilatticeInf α := T.order
  rw [leastStrongModule_eq_strongCand (isCograph_graphOfCotree T) huv]
  simp only [mem_strongCand_iff, mem_leastModule_graphOfCotree_iff T huv]
  constructor
  · rintro ((h1 | h2) | ⟨hwu, hvnot⟩)
    · exact h1.le.trans inf_le_left
    · exact h2.le.trans inf_le_left
    · rw [mem_leastModule_graphOfCotree_iff T hwu.symm] at hvnot
      push Not at hvnot
      change u.val ⊓ v.val ≤ w.val
      rcases T.tree_order u.val (u.val ⊓ v.val) (u.val ⊓ w.val) inf_le_left inf_le_left with h | h
      · exact h.trans inf_le_right
      · by_cases heq : u.val ⊓ w.val = u.val ⊓ v.val
        · exact heq ▸ inf_le_right
        · have hlt : u.val ⊓ w.val < u.val ⊓ v.val := lt_of_le_of_ne h heq
          have hnot1 : ¬ u.val ⊓ w.val < v.val ⊓ u.val := hvnot.1
          rw [inf_comm v.val u.val] at hnot1
          exact absurd hlt hnot1
  · intro hle
    by_cases h1 : u.val ⊓ v.val < w.val ⊓ u.val
    · exact .inl (.inl h1)
    by_cases h2 : u.val ⊓ v.val < w.val ⊓ v.val
    · exact .inl (.inr h2)
    have hwu : w ≠ u := fun h => h1 (by
      rw [congrArg Subtype.val h, inf_idem]
      refine lt_of_le_of_ne inf_le_left fun hEq => huv (Subtype.ext ?_)
      exact ((T.leaf_iff u.val).mp u.property v.val (hEq ▸ inf_le_right)).symm)
    refine .inr ⟨hwu, ?_⟩
    rw [mem_leastModule_graphOfCotree_iff T hwu.symm]
    change ¬ (u.val ⊓ w.val < v.val ⊓ u.val ∨ u.val ⊓ w.val < v.val ⊓ w.val)
    have hwu_eq : u.val ⊓ w.val = u.val ⊓ v.val := by
      rw [inf_comm]; exact T.inf_eq_of_not_lt hle inf_le_left h1
    have hwv_eq : w.val ⊓ v.val = u.val ⊓ v.val := T.inf_eq_of_not_lt hle inf_le_right h2
    rw [hwu_eq, inf_comm v.val u.val, inf_comm v.val w.val, hwv_eq]
    exact not_or.mpr ⟨lt_irrefl _, lt_irrefl _⟩

/-- Every cotree `T` is canonically isomorphic to `decompTree (graphOfCotree T)`. -/
noncomputable def decompTree_graphOfCotree_iso {α : Type*} (T : Cotree α) :
    CotreeIso T (decompTree (graphOfCotree T) (isCograph_graphOfCotree T)) := by
  classical
  let _ : SemilatticeInf α := T.order
  let G := graphOfCotree T
  let hG := isCograph_graphOfCotree T
  let cone : α → Set {x : α // T.label x = 2} := fun t => {w | t ≤ w.val}
  have hcone_rob : ∀ t : α,
      (∃ u, cone t = {u}) ∨ (∃ u v, u ≠ v ∧ cone t = leastStrongModule G u v) := by
    intro t
    by_cases ht : T.label t = 2
    · refine .inl ⟨⟨t, ht⟩, ?_⟩
      ext w
      simp only [cone, mem_ofPred_eq, mem_singleton_iff, Subtype.ext_iff]
      exact ⟨fun h => (T.leaf_iff t).mp ht w.val h, fun h => h ▸ le_rfl⟩
    · obtain ⟨u, v, hu, hv, huv_inf⟩ := T.ramified t ht
      have huv_inf' : u ⊓ v = t := huv_inf
      have huv : (⟨u, hu⟩ : {x : α // T.label x = 2}) ≠ ⟨v, hv⟩ := fun h => by
        have hEq : u = v := congrArg Subtype.val h
        exact ht (by rw [← huv_inf', hEq, inf_idem]; exact hv)
      refine .inr ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, ?_⟩
      ext w
      rw [mem_leastStrongModule_graphOfCotree_iff T huv]
      change t ≤ w.val ↔ u ⊓ v ≤ w.val
      rw [huv_inf']
  let toR : α → RobustModule G := fun t => ⟨cone t, hcone_rob t⟩
  have hle_iff : ∀ t₁ t₂ : α, cone t₂ ⊆ cone t₁ ↔ t₁ ≤ t₂ := by
    intro t₁ t₂
    constructor
    · intro hsub
      by_cases ht2 : T.label t₂ = 2
      · exact hsub (a := ⟨t₂, ht2⟩) le_rfl
      · obtain ⟨u, v, hu, hv, huv_inf⟩ := T.ramified t₂ ht2
        have h1 : t₁ ≤ u := hsub (a := ⟨u, hu⟩) (huv_inf ▸ inf_le_left)
        have h2 : t₁ ≤ v := hsub (a := ⟨v, hv⟩) (huv_inf ▸ inf_le_right)
        exact huv_inf ▸ le_inf h1 h2
    · intro hle w hw; exact hle.trans hw
  have hinj : Function.Injective toR := fun t₁ t₂ hEq => by
    have hc : cone t₁ = cone t₂ := congrArg Subtype.val hEq
    exact le_antisymm ((hle_iff t₁ t₂).mp (hc ▸ Subset.rfl)) ((hle_iff t₂ t₁).mp (hc ▸ Subset.rfl))
  have hsurj : Function.Surjective toR := fun A => by
    rcases A.property with ⟨u, hA⟩ | ⟨u, v, huv, hA⟩
    · refine ⟨u.val, Subtype.ext ?_⟩
      rw [hA]; ext w
      change u.val ≤ w.val ↔ w = u
      rw [Subtype.ext_iff]
      exact ⟨fun h => (T.leaf_iff u.val).mp u.property w.val h, fun h => h ▸ le_rfl⟩
    · refine ⟨u.val ⊓ v.val, Subtype.ext ?_⟩
      rw [hA]; ext w
      exact (mem_leastStrongModule_graphOfCotree_iff T huv w).symm
  let eqv : α ≃ RobustModule G := Equiv.ofBijective toR ⟨hinj, hsurj⟩
  refine
    { toEquiv := eqv
      map_le_iff' := fun {x y} => hle_iff x y
      map_label' := fun t => by
        change (decompTree G hG).label (toR t) = T.label t
        by_cases ht : T.label t = 2
        · have hmax : ∀ Y : RobustModule G, (decompTree G hG).order.le (toR t) Y → Y = toR t := by
            intro Y hY
            obtain ⟨t', rfl⟩ := hsurj Y
            have hle : t ≤ t' := (hle_iff t t').mp hY
            rw [(T.leaf_iff t).mp ht t' hle]
          rw [((decompTree G hG).leaf_iff (toR t)).mpr hmax, ht]
        · obtain ⟨u, v, hu, hv, huv_inf⟩ := T.ramified t ht
          have huv_inf' : u ⊓ v = t := huv_inf
          let u' : {x : α // T.label x = 2} := ⟨u, hu⟩
          let v' : {x : α // T.label x = 2} := ⟨v, hv⟩
          have huv : u' ≠ v' := fun h => by
            have hEq : u = v := congrArg Subtype.val h
            exact ht (by rw [← huv_inf', hEq, inf_idem]; exact hv)
          have hMeq : (toR t).val = leastStrongModule G u' v' := by
            ext w; rw [mem_leastStrongModule_graphOfCotree_iff T huv]
            change t ≤ w.val ↔ u ⊓ v ≤ w.val; rw [huv_inf']
          have hns : ¬ ∃ w, (toR t).val = {w} := by
            rintro ⟨w, hw⟩
            have h1 : u' ∈ ({w} : Set _) := hw ▸ hMeq.symm ▸ (fun _ hS => hS.2.1)
            have h2 : v' ∈ ({w} : Set _) := hw ▸ hMeq.symm ▸ (fun _ hS => hS.2.2)
            exact huv ((mem_singleton_iff.mp h1).trans (mem_singleton_iff.mp h2).symm)
          have hlab_eq : (decompTree G hG).label (toR t) = if G.Adj u' v' then 1 else 0 := by
            dsimp only [decompTree]
            by_cases ha : G.Adj u' v'
            · have hex : ∃ a b, a ≠ b ∧ (toR t).val = leastStrongModule G a b ∧ G.Adj a b :=
                ⟨u', v', huv, hMeq, ha⟩
              simp only [hns, hex, ha, ↓reduceDIte, ↓reduceIte]
            · have hnex :
                  ¬ ∃ a b, a ≠ b ∧ (toR t).val = leastStrongModule G a b ∧ G.Adj a b := by
                rintro ⟨a, b, hab, hM', ha'⟩
                exact ha ((adj_iff_of_leastStrongModule_eq hG huv hab
                  (hMeq.symm.trans hM')).mpr ha')
              simp only [hns, hnex, ha, ↓reduceDIte, ↓reduceIte]
          rw [hlab_eq]
          have hadj : G.Adj u' v' ↔ T.label t = 1 := by
            simp only [G, graphOfCotree_adj, huv, ne_eq, not_false_eq_true, true_and, u', v',
              huv_inf]
          rcases Fin.eq_zero_or_eq_succ (T.label t) with h0 | ⟨k, hk⟩
          · have hna : ¬ G.Adj u' v' := by rw [hadj, h0]; decide
            simp only [hna, ↓reduceIte, h0]
          · fin_cases k
            · have ha : G.Adj u' v' := hadj.mpr hk
              simp only [ha, ↓reduceIte, hk]; rfl
            · exact absurd hk ht }

/-- Explicit carrier of `decompTree_graphOfCotree_iso T t`: the cone `{w | t ≤ w.val}`. -/
theorem decompTree_graphOfCotree_iso_val {α : Type*} (T : Cotree α) (t : α) :
    ((decompTree_graphOfCotree_iso T).toEquiv t).val = {w | T.order.le t w.val} := by rfl

end DecompTree

/-! ### 5. Automorphism Obstruction for Cographs (Key Lemma for Theorem 4.11) -/

section Automorphisms

variable {V : Type*}

/-- Every automorphism of a cograph `G` induces an automorphism of `decompTree G hG` acting on
robust modules by image. -/
private theorem image_leastStrongModule {G : SimpleGraph V} (f : G ≃g G) (u v : V) :
    f '' leastStrongModule G u v = leastStrongModule G (f u) (f v) := by
  have hmod : ∀ M : Set V, IsModule G (f '' M) ↔ IsModule G M := by
    intro M
    constructor
    · intro h x hx y hy z hz
      have := h (f x) ⟨x, hx, rfl⟩ (f y) ⟨y, hy, rfl⟩ (f z)
        (fun ⟨w, hw, hEq⟩ => hz (f.injective hEq ▸ hw))
      simpa [f.map_rel_iff] using this
    · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
      have hfz : f.symm z ∉ M := fun hmem => hz ⟨f.symm z, hmem, f.apply_symm_apply z⟩
      have := h x hx y hy (f.symm z) hfz
      have h1 : G.Adj z (f x) ↔ G.Adj (f.symm z) x := by
        simpa using f.map_rel_iff (a := f.symm z) (b := x)
      have h2 : G.Adj z (f y) ↔ G.Adj (f.symm z) y := by
        simpa using f.map_rel_iff (a := f.symm z) (b := y)
      exact h1.trans (this.trans h2.symm)
  have hstr : ∀ S : Set V, IsStrongModule G (f '' S) ↔ IsStrongModule G S := by
    intro S
    refine ⟨fun ⟨hm, ho⟩ => ⟨(hmod S).mp hm, fun M hM ⟨⟨x, hxS, hxM⟩, h1, h2⟩ => ?_⟩,
            fun ⟨hm, ho⟩ => ⟨(hmod S).mpr hm, fun M hM ⟨⟨y, hyS, hyM⟩, h1, h2⟩ => ?_⟩⟩
    · exact ho (f '' M) ((hmod M).mpr hM)
        ⟨⟨f x, ⟨x, hxS, rfl⟩, ⟨x, hxM, rfl⟩⟩,
         fun h => h1 fun a ha => by
           obtain ⟨b, hbM, hEq⟩ := h ⟨a, ha, rfl⟩; exact f.injective hEq ▸ hbM,
         fun h => h2 fun a ha => by
           obtain ⟨b, hbS, hEq⟩ := h ⟨a, ha, rfl⟩; exact f.injective hEq ▸ hbS⟩
    · have hM' : IsModule G (f.symm '' M) := by
        have hEq : f '' (f.symm '' M) = M := by
          ext z; simp only [mem_image]
          refine ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ => ?_,
            fun hz => ⟨f.symm z, ⟨z, hz, rfl⟩, f.apply_symm_apply z⟩⟩
          rw [f.apply_symm_apply] at h; rwa [← h]
        exact (hmod _).mp (hEq.symm ▸ hM)
      obtain ⟨x, hxS, rfl⟩ := hyS
      exact ho (f.symm '' M) hM'
        ⟨⟨x, hxS, ⟨f x, hyM, f.symm_apply_apply x⟩⟩,
         fun h => h1 fun z ⟨a, haS, hza⟩ => by
           obtain ⟨w, hwM, hEq⟩ := h haS
           rw [← hza, ← hEq, f.apply_symm_apply]; exact hwM,
         fun h => h2 fun z hzM => by
           have := h ⟨z, hzM, rfl⟩
           exact ⟨f.symm z, this, f.apply_symm_apply z⟩⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ S ⟨hS, hfu, hfv⟩
    have hPre : IsStrongModule G (f.symm '' S) := by
      have hEq : f '' (f.symm '' S) = S := by
        ext z; simp only [mem_image]
        refine ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ => ?_,
          fun hz => ⟨f.symm z, ⟨z, hz, rfl⟩, f.apply_symm_apply z⟩⟩
        rw [f.apply_symm_apply] at h; rwa [← h]
      exact (hstr _).mp (hEq.symm ▸ hS)
    have hmem := hx (f.symm '' S)
      ⟨hPre, ⟨f u, hfu, f.symm_apply_apply u⟩, ⟨f v, hfv, f.symm_apply_apply v⟩⟩
    obtain ⟨w, hwS, hEq⟩ := hmem
    rw [← hEq, f.apply_symm_apply]
    exact hwS
  · intro hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    intro S ⟨hS, huS, hvS⟩
    have hmem := hy (f '' S) ⟨(hstr S).mpr hS, ⟨u, huS, rfl⟩, ⟨v, hvS, rfl⟩⟩
    obtain ⟨w, hwS, hEq⟩ := hmem
    rwa [← hEq, f.symm_apply_apply]

/-- Key structural lemma for **Theorem 4.11**: if a cograph `G` has an order-3 automorphism `f`
(i.e. `f ^ 3 = 1` and `f ≠ 1`), then `G` also has an order-2 automorphism `g`
(`g ^ 2 = 1`, `g ≠ 1`). -/
theorem exists_order_two_aut_of_order_three_cograph {G : SimpleGraph V}
    (hG : IsEmpty (pathGraph 4 ↪g G)) (f : G ≃g G) (hf3 : f ^ 3 = 1) (hf1 : f ≠ 1) :
    ∃ g : G ≃g G, g ^ 2 = 1 ∧ g ≠ 1 := by
  classical
  -- Transport `f` to `graphOfCotree (decompTree G hG)` and use the cotree `T = decompTree G hG`.
  let T := decompTree G hG
  let _ : SemilatticeInf (RobustModule G) := T.order
  have hf3_app : ∀ x : V, f (f (f x)) = x := fun x => by
    have h := congrArg (fun e : G ≃g G => e x) hf3
    have h1 : (f ^ 3) x = f (f (f x)) := by
      rw [pow_succ, pow_succ, pow_one]; rfl
    have h2 : (1 : G ≃g G) x = x := rfl
    exact h1.symm.trans (h.trans h2)
  have hf_inv : ∀ x : V, f.symm x = f (f x) := fun x =>
    f.injective (by rw [f.apply_symm_apply, hf3_app])
  -- Pick `a` with `f a ≠ a`.
  have hex_a : ∃ a : V, f a ≠ a := by
    by_contra h
    push Not at h
    exact hf1 (RelIso.ext fun x => h x)
  obtain ⟨a, ha⟩ := hex_a
  let b := f a
  let c := f b
  have hfc : f c = a := hf3_app a
  have hab : a ≠ b := ha.symm
  have hbc : b ≠ c := fun h => hab (f.injective h)
  have hca : c ≠ a := fun h => hbc (f.injective (show f b = f c from h.trans hfc.symm))
  -- Induced action `F` of `f` on `RobustModule G`.
  let F : RobustModule G → RobustModule G := fun X =>
    ⟨f '' X.val, by
      rcases X.property with ⟨u, h⟩ | ⟨u, v, huv, h⟩
      · exact .inl ⟨f u, by rw [h, image_singleton]⟩
      · exact .inr ⟨f u, f v, fun hEq => huv (f.injective hEq), by
          rw [h, image_leastStrongModule]⟩⟩
  have hF_le : ∀ X Y : RobustModule G, T.order.le (F X) (F Y) ↔ T.order.le X Y := fun X Y => by
    change f '' Y.val ⊆ f '' X.val ↔ Y.val ⊆ X.val
    exact image_subset_image_iff f.injective
  have hF_inf : ∀ X Y : RobustModule G, F (X ⊓ Y) = F X ⊓ F Y := fun X Y => by
    apply le_antisymm
    · exact le_inf ((hF_le _ _).mpr inf_le_left) ((hF_le _ _).mpr inf_le_right)
    · have hF3 : ∀ Z : RobustModule G, F (F (F Z)) = Z := fun Z => Subtype.ext (by
        ext z; simp only [F, mem_image]; constructor
        · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩; rwa [hf3_app]
        · intro hz; exact ⟨f (f z), ⟨f z, ⟨z, hz, rfl⟩, rfl⟩, hf3_app z⟩)
      have h1 : F (F (F X ⊓ F Y)) ≤ X := by
        rw [← hF_le (F (F (F X ⊓ F Y))) X, hF3]; exact inf_le_left
      have h2 : F (F (F X ⊓ F Y)) ≤ Y := by
        rw [← hF_le (F (F (F X ⊓ F Y))) Y, hF3]; exact inf_le_right
      have h3 := (hF_le (F (F (F X ⊓ F Y))) (X ⊓ Y)).mpr (le_inf h1 h2)
      rwa [hF3] at h3
  let leaf : V → RobustModule G := fun u => ⟨{u}, .inl ⟨u, rfl⟩⟩
  have hF_leaf : ∀ u : V, F (leaf u) = leaf (f u) := fun u => Subtype.ext (image_singleton)
  let m : RobustModule G := (leaf a ⊓ leaf b) ⊓ leaf c
  have hFm : F m = m := by
    simp only [m, hF_inf, hF_leaf, b, c, hfc]
    ac_rfl
  -- Show `leaf a ⊓ leaf b = leaf b ⊓ leaf c = leaf c ⊓ leaf a = m`.
  have hab_m : leaf a ⊓ leaf b = m := by
    rcases T.tree_order (leaf a) (leaf a ⊓ leaf b) (leaf a ⊓ leaf c) inf_le_left inf_le_left
      with h | h
    · exact le_antisymm (le_inf le_rfl (h.trans inf_le_right)) inf_le_left
    · have h1 : leaf a ⊓ leaf c = m :=
        le_antisymm (le_inf (le_inf inf_le_left (h.trans inf_le_right)) inf_le_right)
          (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      have h2 : F (leaf a ⊓ leaf c) = leaf b ⊓ leaf a := by
        rw [hF_inf, hF_leaf, hF_leaf, hfc]
      rw [h1, hFm, inf_comm] at h2
      exact h2.symm
  have hbc_m : leaf b ⊓ leaf c = m := by
    have := congrArg F hab_m
    rw [hF_inf, hF_leaf, hF_leaf, hFm] at this
    exact this
  have hca_m : leaf c ⊓ leaf a = m := by
    have := congrArg F hbc_m
    rw [hF_inf, hF_leaf, hF_leaf, hfc, hFm] at this
    exact this
  -- Define the three disjoint branches `A, B, C` above `m`.
  let inA : V → Prop := fun u => m < leaf u ⊓ leaf a
  let inB : V → Prop := fun u => m < leaf u ⊓ leaf b
  let inC : V → Prop := fun u => m < leaf u ⊓ leaf c
  have hF_lt : ∀ X Y : RobustModule G, F X < F Y ↔ X < Y := fun X Y => by
    simp only [lt_iff_le_not_ge, hF_le]
  have hAB_map : ∀ u, inA u ↔ inB (f u) := fun u => by
    simp only [inA, inB, ← hF_lt m (leaf u ⊓ leaf a), hFm, hF_inf, hF_leaf, b]
  have hBC_map : ∀ u, inB u ↔ inC (f u) := fun u => by
    simp only [inB, inC, ← hF_lt m (leaf u ⊓ leaf b), hFm, hF_inf, hF_leaf, c]
  have hCA_map : ∀ u, inC u ↔ inA (f u) := fun u => by
    simp only [inC, inA, ← hF_lt m (leaf u ⊓ leaf c), hFm, hF_inf, hF_leaf, hfc]
  have hAB_disj : ∀ u, ¬ (inA u ∧ inB u) := fun u ⟨h1, h2⟩ => by
    have hlt : m < leaf a ⊓ leaf b :=
      T.lt_inf_trans (by change m < leaf a ⊓ leaf u; rwa [inf_comm]) h2
    rw [hab_m] at hlt
    exact lt_irrefl m hlt
  have hAC_disj : ∀ u, ¬ (inA u ∧ inC u) := fun u ⟨h1, h2⟩ => by
    have hlt : m < leaf a ⊓ leaf c :=
      T.lt_inf_trans (by change m < leaf a ⊓ leaf u; rwa [inf_comm]) h2
    rw [inf_comm, hca_m] at hlt
    exact lt_irrefl m hlt
  have hBC_disj : ∀ u, ¬ (inB u ∧ inC u) := fun u ⟨h1, h2⟩ => by
    have hlt : m < leaf b ⊓ leaf c :=
      T.lt_inf_trans (by change m < leaf b ⊓ leaf u; rwa [inf_comm]) h2
    rw [hbc_m] at hlt
    exact lt_irrefl m hlt
  have ha_inA : inA a := by
    change m < leaf a ⊓ leaf a
    rw [inf_idem]
    refine lt_of_le_of_ne (inf_le_left.trans inf_le_left) fun hEq => hab ?_
    have hle : leaf a ≤ leaf b := hEq ▸ (inf_le_left.trans inf_le_right)
    exact (mem_singleton_iff.mp (hle (mem_singleton b))).symm
  -- Define the involution `g` swapping `A` and `B` via `f` / `f⁻¹` and fixing `C ∪ D`.
  let gFun : V → V := fun u => if inA u then f u else if inB u then f.symm u else u
  have hg_inv : ∀ u : V, gFun (gFun u) = u := fun u => by
    dsimp only [gFun]
    by_cases huA : inA u
    · have hfuB : inB (f u) := (hAB_map u).mp huA
      have hfuA : ¬ inA (f u) := fun h => hAB_disj (f u) ⟨h, hfuB⟩
      simp [huA, hfuA, hfuB]
    · by_cases huB : inB u
      · have hfuA : inA (f.symm u) := by
          rw [hAB_map, f.apply_symm_apply]; exact huB
        simp [huA, huB, hfuA]
      · simp [huA, huB]
  -- Check that `gFun` preserves adjacency using the cotree `T`!
  let iso := graphOfCotree_decompTree_iso G hG
  have hAdj_iff : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ T.label (leaf u ⊓ leaf v) = 1 := fun u v => by
    have h := iso.symm.map_rel_iff (a := u) (b := v)
    change (graphOfCotree T).Adj (iso.symm u) (iso.symm v) ↔ G.Adj u v at h
    rw [← h]
    have hne : iso.symm u ≠ iso.symm v ↔ u ≠ v := not_congr iso.symm.injective.eq_iff
    change (iso.symm u ≠ iso.symm v ∧ T.label (leaf u ⊓ leaf v) = 1) ↔
      (u ≠ v ∧ T.label (leaf u ⊓ leaf v) = 1)
    rw [hne]
  -- Helper: if `u ∈ A` and `v ∈ B`, then `leaf u ⊓ leaf v = m`.
  have hmeet_AB : ∀ u v, inA u → inB v → leaf u ⊓ leaf v = m := fun u v hu hv => by
    apply T.inf_eq_of_not_lt (hu.le.trans inf_le_left) (hv.le.trans inf_le_left)
    intro hlt
    exact hAB_disj u ⟨hu, T.lt_inf_trans hlt hv⟩
  have hmeet_other : ∀ u v, (inA u ∨ inB u) → ¬ inA v → ¬ inB v →
      leaf (gFun u) ⊓ leaf v = leaf u ⊓ leaf v := by
    intro u v hu hvA hvB
    have hmu : m ≤ leaf u := by
      rcases hu with h | h <;> exact h.le.trans inf_le_left
    have hgu_m : m ≤ leaf (gFun u) := by
      rcases hu with huA | huB
      · have hfuB : inB (f u) := (hAB_map u).mp huA
        have : gFun u = f u := by simp [gFun, huA]
        rw [this]; exact hfuB.le.trans inf_le_left
      · have huA : ¬ inA u := fun h => hAB_disj u ⟨h, huB⟩
        have hfuA : inA (f.symm u) := by rw [hAB_map, f.apply_symm_apply]; exact huB
        have : gFun u = f.symm u := by simp [gFun, huA, huB]
        rw [this]; exact hfuA.le.trans inf_le_left
    have hnot_gt : ∀ x : V, (inA x ∨ inB x) → ¬ (m < leaf x ⊓ leaf v) := fun x hx hlt => by
      have hlt' : m < leaf v ⊓ leaf x := by rwa [inf_comm]
      rcases hx with hxA | hxB
      · exact hvA (T.lt_inf_trans hlt' hxA)
      · exact hvB (T.lt_inf_trans hlt' hxB)
    have hgu_in : inA (gFun u) ∨ inB (gFun u) := by
      rcases hu with huA | huB
      · right; simp only [gFun, huA, ↓reduceIte]; exact (hAB_map u).mp huA
      · left; have huA : ¬ inA u := fun h => hAB_disj u ⟨h, huB⟩
        simp only [gFun, huA, huB, ↓reduceIte]; rw [hAB_map, f.apply_symm_apply]; exact huB
    by_cases hmv : m ≤ leaf v
    · have h1 : leaf (gFun u) ⊓ leaf v = m :=
        T.inf_eq_of_not_lt hgu_m hmv (hnot_gt (gFun u) hgu_in)
      have h2 : leaf u ⊓ leaf v = m := T.inf_eq_of_not_lt hmu hmv (hnot_gt u hu)
      exact h1.trans h2.symm
    · have hbelow : ∀ x : V, m ≤ leaf x → leaf x ⊓ leaf v = m ⊓ leaf v := fun x hx => by
        apply le_antisymm _ (le_inf (inf_le_left.trans hx) inf_le_right)
        rcases T.tree_order (leaf x) (leaf x ⊓ leaf v) m inf_le_left hx with h | h
        · exact le_inf h inf_le_right
        · exact absurd (h.trans inf_le_right) hmv
      rw [hbelow (gFun u) hgu_m, hbelow u hmu]
  have hmap_rel : ∀ u v : V, G.Adj (gFun u) (gFun v) ↔ G.Adj u v := by
    intro u v
    by_cases huA : inA u
    · by_cases hvA : inA v
      · simp only [gFun, huA, hvA, ↓reduceIte, f.map_rel_iff]
      · by_cases hvB : inB v
        · have hfuB : inB (f u) := (hAB_map u).mp huA
          have hfvA : inA (f.symm v) := by rw [hAB_map, f.apply_symm_apply]; exact hvB
          simp only [gFun, huA, hvA, hvB, ↓reduceIte]
          rw [hAdj_iff, hAdj_iff]
          have hne1 : f u ≠ f.symm v := fun h => hAB_disj (f u) ⟨h ▸ hfvA, hfuB⟩
          have hne2 : u ≠ v := fun h => hAB_disj u ⟨huA, h ▸ hvB⟩
          rw [inf_comm (leaf (f u)), hmeet_AB (f.symm v) (f u) hfvA hfuB,
              hmeet_AB u v huA hvB]
          simp [hne1, hne2]
        · have hgu_eq : gFun v = v := by simp [gFun, hvA, hvB]
          rw [hgu_eq, hAdj_iff, hAdj_iff, hmeet_other u v (.inl huA) hvA hvB]
          have hne1 : gFun u ≠ v := fun h => by
            have : inB v := h ▸ (by simp only [gFun, huA, ↓reduceIte]; exact (hAB_map u).mp huA)
            exact hvB this
          have hne2 : u ≠ v := fun h => hvA (h ▸ huA)
          simp [hne1, hne2]
    · by_cases huB : inB u
      · by_cases hvA : inA v
        · have hfuA : inA (f.symm u) := by rw [hAB_map, f.apply_symm_apply]; exact huB
          have hfvB : inB (f v) := (hAB_map v).mp hvA
          simp only [gFun, huA, huB, hvA, ↓reduceIte]
          rw [hAdj_iff, hAdj_iff]
          have hne1 : f.symm u ≠ f v := fun h => hAB_disj (f v) ⟨h ▸ hfuA, hfvB⟩
          have hne2 : u ≠ v := fun h => hAB_disj v ⟨hvA, h ▸ huB⟩
          rw [hmeet_AB (f.symm u) (f v) hfuA hfvB, inf_comm (leaf u), hmeet_AB v u hvA huB]
          simp [hne1, hne2]
        · by_cases hvB : inB v
          · simp only [gFun, huA, huB, hvA, hvB, ↓reduceIte, f.symm.map_rel_iff]
          · have hgv_eq : gFun v = v := by simp [gFun, hvA, hvB]
            rw [hgv_eq, hAdj_iff, hAdj_iff, hmeet_other u v (.inr huB) hvA hvB]
            have hne1 : gFun u ≠ v := fun h => by
              have : inA v := h ▸ (by
                simp only [gFun, huA, huB, ↓reduceIte]
                rw [hAB_map, f.apply_symm_apply]; exact huB)
              exact hvA this
            have hne2 : u ≠ v := fun h => hvB (h ▸ huB)
            simp [hne1, hne2]
      · by_cases hv : inA v ∨ inB v
        · have hgu_eq : gFun u = u := by simp [gFun, huA, huB]
          rw [hgu_eq, hAdj_iff, hAdj_iff, inf_comm (leaf u), inf_comm (leaf u),
              hmeet_other v u hv huA huB]
          have hne1 : u ≠ gFun v := fun h => by
            rcases hv with hvA | hvB
            · exact huB (h ▸ by simp only [gFun, hvA, ↓reduceIte]; exact (hAB_map v).mp hvA)
            · have hvA : ¬ inA v := fun h' => hAB_disj v ⟨h', hvB⟩
              exact huA (h ▸ by
                simp only [gFun, hvA, hvB, ↓reduceIte]
                rw [hAB_map, f.apply_symm_apply]; exact hvB)
          have hne2 : u ≠ v := fun h => by
            rcases hv with hvA | hvB
            · exact huA (h ▸ hvA)
            · exact huB (h ▸ hvB)
          simp [hne1, hne2]
        · push Not at hv
          simp [gFun, huA, huB, hv.1, hv.2]
  let g : G ≃g G :=
    { toFun := gFun
      invFun := gFun
      left_inv := hg_inv
      right_inv := hg_inv
      map_rel_iff' := fun {u v} => hmap_rel u v }
  refine ⟨g, ?_, ?_⟩
  · ext x
    rw [sq]
    exact hg_inv x
  · intro hg1
    have h := congrArg (fun e : G ≃g G => e a) hg1
    change gFun a = a at h
    simp only [gFun, ha_inA, ↓reduceIte] at h
    exact ha h

/-- No cograph has automorphism group isomorphic to `ℤ/3ℤ` (used in **Theorem 4.11**). -/
theorem not_autGroup_iso_zmod3_of_isCograph {G : SimpleGraph V}
    (hG : IsEmpty (pathGraph 4 ↪g G)) :
    IsEmpty ((G ≃g G) ≃* Multiplicative (ZMod 3)) := by
  refine ⟨fun e => ?_⟩
  let gen : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  let f : G ≃g G := e.symm gen
  have hf3 : f ^ 3 = 1 := by
    apply e.injective
    rw [map_pow, map_one, e.apply_symm_apply]
    change Multiplicative.ofAdd ((3 : ℕ) • (1 : ZMod 3)) = Multiplicative.ofAdd 0
    decide
  have hf1 : f ≠ 1 := by
    intro h
    have := congrArg e h
    rw [e.apply_symm_apply, map_one] at this
    exact absurd this (by decide)
  obtain ⟨g, hg2, hg1⟩ := exists_order_two_aut_of_order_three_cograph hG f hf3 hf1
  have hge3 : (e g) ^ 3 = 1 := by
    change Multiplicative.ofAdd ((3 : ℕ) • Multiplicative.toAdd (e g)) = Multiplicative.ofAdd 0
    have hz : ∀ x : ZMod 3, (3 : ℕ) • x = 0 := by decide
    rw [hz]
  have hge2 : (e g) ^ 2 = 1 := by rw [← map_pow, hg2, map_one]
  have hge1 : e g = 1 := by
    have : e g = (e g) ^ 3 * ((e g) ^ 2)⁻¹ := by group
    rw [this, hge3, hge2, inv_one, mul_one]
  exact hg1 (e.injective (hge1.trans (map_one e).symm))

end Automorphisms

end Papers.arxiv_2512_09832
