module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08020.EndblockStructure
public import Papers.arxiv_2505_08020.RegularTheorem

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Endblock Reconfiguration Claims (`clm2B` and `clm3B`)

Formalizes Claims `clm2B` and `clm3B` from Section 4.2 of `arXiv:2505.08020` under standard Lean
axioms only, with the explicit `10 * |V|^2` recolouring sequence length bound.

## Main declarations

- `IsSubdivCliqueAt`, `isSubdivCliqueAt_def`, `isSubdivCliqueAt_iff`, `endblock_clm2B`:
  Claim `clm2B` — an endblock whose non-cut-vertices have common degree `d ≥ 3` that is neither a
  clique nor a clique with one edge subdivided at `v` contains two non-adjacent non-cut-vertices
  at distance `2` whose removal leaves the endblock connected.
- `endblock_clm3B`: Claim `clm3B` — if an endblock is neither a clique nor a cycle, any two
  unfrozen `+1`-list colourings of `G` are connected by a recolouring sequence of length at most
  `10 * |V|^2`.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`,
Section `\label{sec4.2}`, lines 1260-1322):
- Claim `\label{clm2B}` (lines 1260-1294): `IsSubdivCliqueAt`, `endblock_clm2B`.
- Claim `\label{clm3B}` (lines 1296-1322): `endblock_clm3B`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section Claim2B

variable {V : Type*}

/-- The block `B` of `G` is obtained from a clique by subdividing a single edge `xy` to create
vertex `v`: `x, y ∈ B \ {v}` are the unique two non-adjacent neighbours of `v` in `B`, and every
other vertex in `B \ {v, x, y}` is adjacent to both `x` and `y`. -/
def IsSubdivCliqueAt (G : SimpleGraph V) (B : Set V) (v : V) : Prop :=
  ∃ x y : V, x ∈ B ∧ y ∈ B ∧ x ≠ v ∧ y ≠ v ∧ x ≠ y ∧ ¬ G.Adj x y ∧
    G.Adj v x ∧ G.Adj v y ∧
    (∀ z ∈ B, G.Adj v z → z = x ∨ z = y) ∧
    (∀ z ∈ B, z ≠ x → z ≠ y → (G.Adj z x ↔ G.Adj z y)) ∧
    (∀ z ∈ B, z ≠ v → z ≠ x → z ≠ y → G.Adj z x)

/-- Definitional expansion of `IsSubdivCliqueAt`. -/
lemma isSubdivCliqueAt_def (G : SimpleGraph V) (B : Set V) (v : V) :
    IsSubdivCliqueAt G B v =
      (∃ x y : V, x ∈ B ∧ y ∈ B ∧ x ≠ v ∧ y ≠ v ∧ x ≠ y ∧ ¬ G.Adj x y ∧
        G.Adj v x ∧ G.Adj v y ∧
        (∀ z ∈ B, G.Adj v z → z = x ∨ z = y) ∧
        (∀ z ∈ B, z ≠ x → z ≠ y → (G.Adj z x ↔ G.Adj z y)) ∧
        (∀ z ∈ B, z ≠ v → z ≠ x → z ≠ y → G.Adj z x)) := by rfl

/-- Characterization of `IsSubdivCliqueAt`. -/
@[simp, grind =]
theorem isSubdivCliqueAt_iff {G : SimpleGraph V} {B : Set V} {v : V} :
    IsSubdivCliqueAt G B v ↔
      ∃ x y : V, x ∈ B ∧ y ∈ B ∧ x ≠ v ∧ y ≠ v ∧ x ≠ y ∧ ¬ G.Adj x y ∧
        G.Adj v x ∧ G.Adj v y ∧
        (∀ z ∈ B, G.Adj v z → z = x ∨ z = y) ∧
        (∀ z ∈ B, z ≠ x → z ≠ y → (G.Adj z x ↔ G.Adj z y)) ∧
        (∀ z ∈ B, z ≠ v → z ≠ x → z ≠ y → G.Adj z x) := by rfl

/-- Claim `clm2B`: if `B` is a block on at least `3` vertices whose vertices other than `v` all
have degree `d ≥ 3` in `G[B]`, and `G[B]` is neither a clique nor a clique with one edge subdivided
at `v`, then there exist non-adjacent `x, y ∈ B \ {v}` with a common neighbour in `B` such that
`G[B] - {x, y}` is connected. -/
theorem endblock_clm2B {G : SimpleGraph V}
    {B : Set V} [Fintype B] [DecidableRel (G.induce B).Adj]
    (hB : G.IsBlock B) (hcard : 3 ≤ Fintype.card B) {v : V} (hvB : v ∈ B)
    {d : ℕ} (hd : 3 ≤ d) (hdeg : ∀ x : B, x.1 ≠ v → (G.induce B).degree x = d)
    (hnot_clique : ∃ u₁ ∈ B, ∃ u₂ ∈ B, u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂)
    (hnot_subdiv : ¬ IsSubdivCliqueAt G B v) :
    ∃ (x y : B), x.1 ≠ v ∧ y.1 ≠ v ∧ x ≠ y ∧ ¬ (G.induce B).Adj x y ∧
      (∃ z : B, (G.induce B).Adj x z ∧ (G.induce B).Adj z y) ∧
      ((G.induce B).induce ({x, y}ᶜ : Set B)).Connected := by
  classical
  let H : SimpleGraph B := G.induce B
  let v₀ : B := ⟨v, hvB⟩
  have hHconn : H.Connected := hB.connected
  have hHnc : ∀ u : B, ¬ H.IsCutVertex u := hB.not_isCutVertex
  have hdeg' : ∀ x : B, x ≠ v₀ → H.degree x = d := fun x hx ↦
    hdeg x fun h ↦ hx (Subtype.ext h)
  by_cases hdist3 : ∃ z : B, 3 ≤ H.dist v₀ z
  · obtain ⟨z, hz⟩ := hdist3
    obtain ⟨x, y, hxv, hyv, hxy, hnadj, hcomm, hconn⟩ :=
      endblock_clm2B_case_dist3 hHconn hHnc hd hdeg' hz
    exact ⟨x, y, fun h ↦ hxv (Subtype.ext h), fun h ↦ hyv (Subtype.ext h),
      hxy, hnadj, hcomm, hconn⟩
  push Not at hdist3
  let V₁ : Set B := {z : B | H.Adj v₀ z}
  let V₂ : Set B := {z : B | z ≠ v₀ ∧ ¬ H.Adj v₀ z}
  have hV₁_ne : ∀ u ∈ V₁, u ≠ v₀ := fun u hu h ↦ by subst h; exact H.loopless.irrefl v₀ hu
  have hV₂_nbr : ∀ z ∈ V₂, ∃ u ∈ V₁, H.Adj u z := by
    intro z ⟨hzv, hzn⟩
    obtain ⟨p, hp⟩ := hHconn.exists_walk_length_eq_dist v₀ z
    have hlen : p.length ≤ 2 := by rw [hp]; have := hdist3 z; omega
    cases p with
    | nil => exact absurd rfl hzv.symm
    | @cons _ u _ hvu rest =>
      cases rest with
      | nil => exact absurd hvu hzn
      | @cons _ _ _ huw rest2 =>
        cases rest2 with
        | nil => exact ⟨u, hvu, huw⟩
        | cons _ _ => simp at hlen
  by_cases hV₂_empty : V₂ = ∅
  · obtain ⟨u₁, hu₁, u₂, hu₂, hne, hnadj⟩ := hnot_clique
    let x : B := ⟨u₁, hu₁⟩; let y : B := ⟨u₂, hu₂⟩
    have hxv : x ≠ v₀ := fun h ↦
      (hV₂_empty ▸ Set.notMem_empty y) ⟨fun h' ↦ hne (congrArg Subtype.val (h.trans h'.symm)),
        by rwa [← h]⟩
    have hyv : y ≠ v₀ := fun h ↦
      (hV₂_empty ▸ Set.notMem_empty x) ⟨fun h' ↦ hne (congrArg Subtype.val (h'.trans h.symm)),
        fun hadj ↦ hnadj (by rw [← h] at hadj; exact hadj.symm)⟩
    have hvx : H.Adj v₀ x := by by_contra h; exact (hV₂_empty ▸ Set.notMem_empty x) ⟨hxv, h⟩
    have hvy : H.Adj v₀ y := by by_contra h; exact (hV₂_empty ▸ Set.notMem_empty y) ⟨hyv, h⟩
    have hvU : v₀ ∈ ({x, y}ᶜ : Set B) := fun h ↦
      h.elim (fun h' ↦ hxv h'.symm) (fun h' ↦ hyv h'.symm)
    have : Nonempty ({x, y}ᶜ : Set B) := ⟨⟨v₀, hvU⟩⟩
    have hreach : ∀ u : ({x, y}ᶜ : Set B),
        (H.induce ({x, y}ᶜ : Set B)).Reachable u ⟨v₀, hvU⟩ := by
      intro u; by_cases huv : u.1 = v₀
      · exact (Subtype.ext huv : u = ⟨v₀, hvU⟩) ▸ Reachable.refl _
      · exact Adj.reachable (show H.Adj v₀ u.1 by
          by_contra h; exact (hV₂_empty ▸ Set.notMem_empty u.1) ⟨huv, h⟩).symm
    exact ⟨x, y, fun h ↦ hxv (Subtype.ext h), fun h ↦ hyv (Subtype.ext h),
      fun h ↦ hne (congrArg Subtype.val h), hnadj, ⟨v₀, hvx.symm, hvy⟩,
      Connected.mk fun a b ↦ (hreach a).trans (hreach b).symm⟩
  have hV₂_ne : V₂.Nonempty := Set.nonempty_iff_ne_empty.mpr hV₂_empty
  have hconn_of_V₂ : ∀ x ∈ V₂, ∀ y ∈ V₂, (H.induce ({x, y}ᶜ : Set B)).Connected := by
    intro x hx y hy
    have hvU : v₀ ∈ ({x, y}ᶜ : Set B) := fun h ↦
      h.elim (fun h' ↦ hx.1 h'.symm) (fun h' ↦ hy.1 h'.symm)
    have : Nonempty ({x, y}ᶜ : Set B) := ⟨⟨v₀, hvU⟩⟩
    have hreach : ∀ u : ({x, y}ᶜ : Set B),
        (H.induce ({x, y}ᶜ : Set B)).Reachable u ⟨v₀, hvU⟩ := by
      intro u; by_cases huv : u.1 = v₀
      · exact (Subtype.ext huv : u = ⟨v₀, hvU⟩) ▸ Reachable.refl _
      · by_cases hu1 : H.Adj v₀ u.1
        · exact Adj.reachable hu1.symm
        · obtain ⟨w, hw1, hwu⟩ := hV₂_nbr u.1 ⟨huv, hu1⟩
          have hwU : w ∈ ({x, y}ᶜ : Set B) := by
            rintro (rfl | rfl) <;> [exact hx.2 hw1; exact hy.2 hw1]
          exact (Adj.reachable (show (H.induce _).Adj u ⟨w, hwU⟩ from hwu.symm)).trans
            (Adj.reachable hw1.symm)
    exact Connected.mk fun a b ↦ (hreach a).trans (hreach b).symm
  let H₂ : SimpleGraph V₂ := H.induce V₂
  have hconn_of_V₁V₂ : ∀ (x : B) (_ : x ∈ V₁) (y : B) (hy : y ∈ V₂),
      (∀ (w : V₂) (hwy : w.1 ≠ y),
        ∃ w' : ({⟨y, hy⟩}ᶜ : Set V₂),
          (H₂.induce ({⟨y, hy⟩}ᶜ : Set V₂)).Reachable
            ⟨w, fun h ↦ hwy (congrArg Subtype.val h)⟩ w' ∧
          ∃ u ∈ V₁, u ≠ x ∧ H.Adj u w'.1.1) →
      (H.induce ({x, y}ᶜ : Set B)).Connected := by
    intro x hx y hy hreach_w
    have hvU : v₀ ∈ ({x, y}ᶜ : Set B) := fun h ↦
      h.elim (fun h' ↦ hV₁_ne x hx h'.symm) (fun h' ↦ hy.1 h'.symm)
    have : Nonempty ({x, y}ᶜ : Set B) := ⟨⟨v₀, hvU⟩⟩
    have hreach : ∀ t : ({x, y}ᶜ : Set B),
        (H.induce ({x, y}ᶜ : Set B)).Reachable t ⟨v₀, hvU⟩ := by
      intro t; by_cases htv : t.1 = v₀
      · exact (Subtype.ext htv : t = ⟨v₀, hvU⟩) ▸ Reachable.refl _
      · by_cases ht1 : H.Adj v₀ t.1
        · exact Adj.reachable ht1.symm
        · obtain ⟨w', ⟨p⟩, u, hu1, hux, huw'⟩ :=
            hreach_w ⟨t.1, htv, ht1⟩ (fun h ↦ t.2 (Or.inr h))
          have huU : u ∈ ({x, y}ᶜ : Set B) := fun h ↦ h.elim hux (fun h' ↦ hy.2 (h' ▸ hu1))
          have hw'U : w'.1.1 ∈ ({x, y}ᶜ : Set B) := fun h ↦
            h.elim (fun h' ↦ w'.1.2.2 (h' ▸ hx)) (fun h' ↦ w'.2 (Subtype.ext h'))
          let fEmb : H₂.induce ({⟨y, hy⟩}ᶜ : Set V₂) →g H.induce ({x, y}ᶜ : Set B) :=
            { toFun := fun s ↦ ⟨s.1.1, fun h ↦
                h.elim (fun h' ↦ s.1.2.2 (h' ▸ hx)) (fun h' ↦ s.2 (Subtype.ext h'))⟩
              map_rel' := fun hadj ↦ hadj }
          exact (show (H.induce _).Reachable t ⟨w'.1.1, hw'U⟩ from ⟨p.map fEmb⟩).trans
            ((Adj.reachable (show (H.induce _).Adj ⟨w'.1.1, hw'U⟩ ⟨u, huU⟩ from huw'.symm)).trans
              (Adj.reachable hu1.symm))
    exact Connected.mk fun a b ↦ (hreach a).trans (hreach b).symm
  have hcomp_two_nbrs : ∀ C : H₂.ConnectedComponent,
      ∃ u₁ u₂ : B, u₁ ≠ u₂ ∧ u₁ ∈ V₁ ∧ u₂ ∈ V₁ ∧
        (∃ z₁ : V₂, H₂.connectedComponentMk z₁ = C ∧ H.Adj u₁ z₁.1) ∧
        (∃ z₂ : V₂, H₂.connectedComponentMk z₂ = C ∧ H.Adj u₂ z₂.1) := by
    intro C; obtain ⟨z₀, hz₀⟩ := C.exists_rep
    obtain ⟨u₁, hu₁V, hu₁z⟩ := hV₂_nbr z₀.1 z₀.2
    obtain ⟨p, hp⟩ := (hHconn z₀.1 v₀).exists_walk_notMem_support_of_not_isCutVertex (hHnc u₁)
      (fun h ↦ z₀.2.2 (h ▸ hu₁V)) (hV₁_ne u₁ hu₁V).symm
    let Q : B → Prop := fun w ↦ ∃ z : V₂, z.1 = w ∧ H₂.connectedComponentMk z = C
    obtain ⟨a, b, _, hb, hab, ⟨z₂, rfl, hz₂C⟩, hQb⟩ :=
      exists_adj_crossing Q p ⟨z₀, rfl, hz₀⟩ (fun ⟨z, hz, _⟩ ↦ z.2.1 hz)
    have hbV₁ : b ∈ V₁ := by
      by_contra hbn
      have hbV₂ : b ∈ V₂ := ⟨fun h ↦ z₂.2.2 (h ▸ hab.symm), hbn⟩
      exact hQb ⟨⟨b, hbV₂⟩, rfl,
        (ConnectedComponent.eq.mpr
          (Adj.reachable (show H₂.Adj z₂ ⟨b, hbV₂⟩ from hab))).symm.trans hz₂C⟩
    exact ⟨u₁, b, fun h ↦ hp (h.symm ▸ hb), hu₁V, hbV₁, ⟨z₀, hz₀, hu₁z⟩, ⟨z₂, hz₂C, hab.symm⟩⟩
  have hcomp_nbr_ne : ∀ (C : H₂.ConnectedComponent) (bad : B),
      ∃ u ∈ V₁, u ≠ bad ∧ ∃ w : V₂, H₂.connectedComponentMk w = C ∧ H.Adj u w.1 := by
    intro C bad
    obtain ⟨u₁, u₂, hu12, hu1V, hu2V, ⟨w₁, hw1C, hu1w⟩, ⟨w₂, hw2C, hu2w⟩⟩ := hcomp_two_nbrs C
    by_cases h1 : u₁ = bad
    · exact ⟨u₂, hu2V, fun h ↦ hu12 (h1.trans h.symm), w₂, hw2C, hu2w⟩
    · exact ⟨u₁, hu1V, h1, w₁, hw1C, hu1w⟩
  -- (2b.1) Some vertex in V₁ has neighbours in two different components of H₂
  by_cases h2b1 : ∃ w ∈ V₁, ∃ z₁ z₂ : V₂,
      H₂.connectedComponentMk z₁ ≠ H₂.connectedComponentMk z₂ ∧ H.Adj w z₁.1 ∧ H.Adj w z₂.1
  · obtain ⟨w, _, z₁, z₂, hneC, hw1, hw2⟩ := h2b1
    exact ⟨z₁.1, z₂.1, fun h ↦ z₁.2.1 (Subtype.ext h), fun h ↦ z₂.2.1 (Subtype.ext h),
      fun h ↦ hneC (by rw [Subtype.ext h]),
      fun h ↦ hneC (ConnectedComponent.eq.mpr (Adj.reachable (show H₂.Adj z₁ z₂ from h))),
      ⟨w, hw1.symm, hw2⟩, hconn_of_V₂ z₁.1 z₁.2 z₂.1 z₂.2⟩
  push Not at h2b1
  -- (2b.2) Some component of H₂ is not a clique
  by_cases h2b2 : ∃ z₁ z₂ : V₂,
      H₂.connectedComponentMk z₁ = H₂.connectedComponentMk z₂ ∧ z₁ ≠ z₂ ∧ ¬ H.Adj z₁.1 z₂.1
  · obtain ⟨z₁, z₂, hsameC, hne, hnadj⟩ := h2b2
    obtain ⟨p, hp⟩ := (ConnectedComponent.eq.mp hsameC).exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ a₁ _ ha₀₁ rest =>
      cases rest with
      | nil => exact absurd ha₀₁ hnadj
      | @cons _ a₂ _ ha₁₂ rest2 =>
        have hne02 : z₁ ≠ a₂ := fun h ↦ by
          subst h; have := H₂.dist_le rest2; simp only [Walk.length_cons] at hp; omega
        have hnadj02 : ¬ H₂.Adj z₁ a₂ := fun h ↦ by
          have hle := H₂.dist_le (Walk.cons h rest2); simp only [Walk.length_cons] at hp hle; omega
        exact ⟨z₁.1, a₂.1, fun h ↦ z₁.2.1 (Subtype.ext h), fun h ↦ a₂.2.1 (Subtype.ext h),
          fun h ↦ hne02 (Subtype.ext h), hnadj02, ⟨a₁.1, ha₀₁, ha₁₂⟩,
          hconn_of_V₂ z₁.1 z₁.2 a₂.1 a₂.2⟩
  push Not at h2b2
  -- (2b.3) Some x ∈ V₁ is adjacent to part of a component C of H₂ but not all of C
  by_cases h2b3 : ∃ x ∈ V₁, ∃ z y : V₂,
      H₂.connectedComponentMk z = H₂.connectedComponentMk y ∧ H.Adj x z.1 ∧ ¬ H.Adj x y.1
  · obtain ⟨x, hxV₁, z, y, hzyC, hxz, hxy_n⟩ := h2b3
    let C := H₂.connectedComponentMk y
    have hzy_ne : z ≠ y := fun h ↦ hxy_n (h ▸ hxz)
    have hother_comp : ∀ (bad : B) (y₀ : V₂) (_ : H₂.connectedComponentMk y₀ = C)
        (t : V₂) (_ : H₂.connectedComponentMk t ≠ C) (hty : t.1 ≠ y₀.1),
        ∃ w' : ({y₀}ᶜ : Set V₂),
          (H₂.induce ({y₀}ᶜ : Set V₂)).Reachable
            ⟨t, fun h ↦ hty (congrArg Subtype.val h)⟩ w' ∧
          ∃ u ∈ V₁, u ≠ bad ∧ H.Adj u w'.1.1 := by
      intro bad y₀ hy₀C t htC hty
      obtain ⟨u', hu'V, hu'b, w', hw'C, hu'w'⟩ := hcomp_nbr_ne (H₂.connectedComponentMk t) bad
      have hw'y : w' ≠ y₀ := fun h ↦ htC (hw'C.symm.trans (h ▸ hy₀C))
      refine ⟨⟨w', hw'y⟩, ?_, u', hu'V, hu'b, hu'w'⟩
      by_cases htw' : t = w'
      · have heq : (⟨t, fun h ↦ hty (congrArg Subtype.val h)⟩ : ({y₀}ᶜ : Set V₂)) = ⟨w', hw'y⟩ :=
          Subtype.ext htw'
        rw [heq]
      · exact Adj.reachable (h2b2 t w' hw'C.symm htw')
    by_cases hbridge : ∃ u ∈ V₁, u ≠ x ∧ ∃ w : V₂,
        H₂.connectedComponentMk w = C ∧ w ≠ y ∧ H.Adj u w.1
    · obtain ⟨u, huV₁, hux, w, hwC, hwy, huw⟩ := hbridge
      refine ⟨x, y.1, fun h ↦ hV₁_ne x hxV₁ (Subtype.ext h),
        fun h ↦ y.2.1 (Subtype.ext h), fun h ↦ y.2.2 (h ▸ hxV₁), hxy_n,
        ⟨z.1, hxz, h2b2 z y hzyC hzy_ne⟩, hconn_of_V₁V₂ x hxV₁ y.1 y.2 fun t hty ↦ ?_⟩
      by_cases htC : H₂.connectedComponentMk t = C
      · refine ⟨⟨w, hwy⟩, ?_, u, huV₁, hux, huw⟩
        by_cases htw : t = w
        · have heq : (⟨t, fun h ↦ hty (congrArg Subtype.val h)⟩ : ({y}ᶜ : Set V₂)) = ⟨w, hwy⟩ :=
            Subtype.ext htw
          rw [heq]
        · exact Adj.reachable (h2b2 t w (htC.trans hwC.symm) htw)
      · exact hother_comp x y rfl t htC hty
    · push Not at hbridge
      let Cfin : Finset V₂ := Finset.univ.filter (fun w : V₂ ↦ H₂.connectedComponentMk w = C)
      have hz_sub : H.neighborFinset z.1 ⊆ insert x ((Cfin.erase z).image Subtype.val) := by
        intro t ht; rw [H.mem_neighborFinset] at ht
        by_cases htx : t = x
        · exact htx ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
          have htV₂ : t ∈ V₂ := ⟨fun h ↦ z.2.2 (h ▸ ht.symm),
            fun hvt ↦ hbridge t hvt htx z hzyC hzy_ne ht.symm⟩
          have htC : H₂.connectedComponentMk ⟨t, htV₂⟩ = C :=
            (ConnectedComponent.eq.mpr
              (Adj.reachable (show H₂.Adj z ⟨t, htV₂⟩ from ht))).symm.trans hzyC
          exact ⟨⟨t, htV₂⟩, Finset.mem_erase.mpr ⟨fun h ↦ ht.ne (congrArg Subtype.val h).symm,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, htC⟩⟩, rfl⟩
      have hz_in_C : z ∈ Cfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzyC⟩
      have hy_in_C : y ∈ Cfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hC_ge3 : 3 ≤ Cfin.card := by
        have h1 := Finset.card_le_card hz_sub
        have h2 : (insert x ((Cfin.erase z).image Subtype.val)).card ≤ Cfin.card :=
          (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right Finset.card_image_le 1).trans
            (by rw [Finset.card_erase_of_mem hz_in_C,
              Nat.sub_add_cancel (Finset.card_pos.mpr ⟨z, hz_in_C⟩)]))
        rw [H.card_neighborFinset_eq_degree, hdeg' z.1 z.2.1] at h1; omega
      obtain ⟨z₁, hz₁, z₂, hz₂, hz₁₂⟩ := Finset.one_lt_card.mp
        (by rw [Finset.card_erase_of_mem hy_in_C]; omega : 1 < (Cfin.erase y).card)
      rw [Finset.mem_erase, Finset.mem_filter] at hz₁ hz₂
      have hxz₂ : H.Adj x z₂.1 := by
        obtain ⟨u, huV₁, huz₂⟩ := hV₂_nbr z₂.1 z₂.2
        by_contra hnx; exact hbridge u huV₁ (fun h ↦ hnx (h ▸ huz₂)) z₂ hz₂.2.2 hz₂.1 huz₂
      obtain ⟨x', hx'V₁, hx'x, w', hw'C, hx'w'⟩ := hcomp_nbr_ne C x
      have hw'y : w' = y := by by_contra hne; exact hbridge x' hx'V₁ hx'x w' hw'C hne hx'w'
      refine ⟨x', z₁.1, fun h ↦ hV₁_ne x' hx'V₁ (Subtype.ext h),
        fun h ↦ z₁.2.1 (Subtype.ext h), fun h ↦ z₁.2.2 (h ▸ hx'V₁),
        hbridge x' hx'V₁ hx'x z₁ hz₁.2.2 hz₁.1,
        ⟨y.1, hw'y ▸ hx'w', h2b2 y z₁ hz₁.2.2.symm hz₁.1.symm⟩,
        hconn_of_V₁V₂ x' hx'V₁ z₁.1 z₁.2 fun t htz₁ ↦ ?_⟩
      by_cases htC : H₂.connectedComponentMk t = C
      · refine ⟨⟨z₂, hz₁₂.symm⟩, ?_, x, hxV₁, hx'x.symm, hxz₂⟩
        by_cases htz₂ : t = z₂
        · have heq : (⟨t, fun h ↦ htz₁ (congrArg Subtype.val h)⟩ : ({z₁}ᶜ : Set V₂)) =
              ⟨z₂, hz₁₂.symm⟩ := Subtype.ext htz₂
          rw [heq]
        · exact Adj.reachable (h2b2 t z₂ (htC.trans hz₂.2.2.symm) htz₂)
      · exact hother_comp x' z₁ hz₁.2.2 t htC htz₁
  push Not at h2b3
  -- (2b.4) Some vertex of V₁ has no neighbour in V₂
  by_cases h2b4 : ∃ u ∈ V₁, ∀ z : V₂, ¬ H.Adj u z.1
  · obtain ⟨u₀, hu₀V₁, hu₀_no⟩ := h2b4
    obtain ⟨z₀, hz₀⟩ := hV₂_ne
    obtain ⟨u₁, hu₁V₁, hu₁z₀⟩ := hV₂_nbr z₀ hz₀
    have hHv_conn :=
      connected_induce_compl_singleton_of_not_isCutVertex hHconn (hHnc v₀) (by omega)
    let U₀ : ({v₀}ᶜ : Set B) → Prop := fun u ↦ u.1 ∈ V₁ ∧ ∀ z : V₂, ¬ H.Adj u.1 z.1
    obtain ⟨p⟩ := hHv_conn ⟨u₀, hV₁_ne u₀ hu₀V₁⟩ ⟨u₁, hV₁_ne u₁ hu₁V₁⟩
    obtain ⟨x, x', _, _, hxx', ⟨hxV₁, hx_no⟩, hx'n⟩ :=
      exists_adj_crossing U₀ p ⟨hu₀V₁, hu₀_no⟩ (fun h ↦ h.2 ⟨z₀, hz₀⟩ hu₁z₀)
    have hx'V₁ : x'.1 ∈ V₁ := by by_contra hnot; exact hx_no ⟨x'.1, x'.2, hnot⟩ hxx'
    obtain ⟨y, hx'y⟩ : ∃ y : V₂, H.Adj x'.1 y.1 := by
      by_contra hno; push Not at hno; exact hx'n ⟨hx'V₁, hno⟩
    refine ⟨x.1, y.1, fun h ↦ x.2 (Subtype.ext h), fun h ↦ y.2.1 (Subtype.ext h),
      fun h ↦ y.2.2 (h ▸ hxV₁), hx_no y, ⟨x'.1, hxx', hx'y⟩,
      hconn_of_V₁V₂ x.1 hxV₁ y.1 y.2 fun w hwy ↦ ?_⟩
    obtain ⟨u, huV₁, huw⟩ := hV₂_nbr w.1 w.2
    exact ⟨⟨w, fun h ↦ hwy (congrArg Subtype.val h)⟩, Reachable.refl _,
      u, huV₁, fun h ↦ hx_no w (h ▸ huw), huw⟩
  push Not at h2b4
  -- (2b.5) H₂ has at least two connected components
  by_cases h2b5 : ∃ C₁ C₂ : H₂.ConnectedComponent, C₁ ≠ C₂
  · obtain ⟨C₁, C₂, hC12⟩ := h2b5
    obtain ⟨u₁, _, _, hu₁V₁, _, ⟨z₁, hz₁C, hu₁z₁⟩, _⟩ := hcomp_two_nbrs C₁
    obtain ⟨u₂, _, _, hu₂V₁, _, ⟨z₂, hz₂C, hu₂z₂⟩, _⟩ := hcomp_two_nbrs C₂
    have hHv_conn :=
      connected_induce_compl_singleton_of_not_isCutVertex hHconn (hHnc v₀) (by omega)
    let A : ({v₀}ᶜ : Set B) → Prop := fun u ↦
      (u.1 ∈ V₁ ∧ ∃ z : V₂, H₂.connectedComponentMk z = C₁ ∧ H.Adj u.1 z.1) ∨
      (∃ z : V₂, z.1 = u.1 ∧ H₂.connectedComponentMk z = C₁)
    have hAu₂ : ¬ A ⟨u₂, hV₁_ne u₂ hu₂V₁⟩ := by
      rintro (⟨_, z', hz'C, hu₂z'⟩ | ⟨z', hz'eq, _⟩)
      · exact h2b1 u₂ hu₂V₁ z' z₂ (fun h ↦ hC12 (hz'C.symm.trans (h.trans hz₂C))) hu₂z' hu₂z₂
      · exact z'.2.2 (hz'eq ▸ hu₂V₁)
    obtain ⟨p⟩ := hHv_conn ⟨u₁, hV₁_ne u₁ hu₁V₁⟩ ⟨u₂, hV₁_ne u₂ hu₂V₁⟩
    obtain ⟨x, x', _, _, hxx', hAx, hAx'⟩ :=
      exists_adj_crossing A p (Or.inl ⟨hu₁V₁, z₁, hz₁C, hu₁z₁⟩) hAu₂
    have hxV₁ : x.1 ∈ V₁ ∧ ∃ z : V₂, H₂.connectedComponentMk z = C₁ ∧ H.Adj x.1 z.1 := by
      rcases hAx with h | ⟨z, hzx, hzC⟩
      · exact h
      · exfalso; by_cases hx'V₁ : x'.1 ∈ V₁
        · exact hAx' (Or.inl ⟨hx'V₁, z, hzC, hzx ▸ hxx'.symm⟩)
        · exact hAx' (Or.inr ⟨⟨x'.1, x'.2, hx'V₁⟩, rfl,
            (ConnectedComponent.eq.mpr (Adj.reachable (show H₂.Adj z ⟨x'.1, x'.2, hx'V₁⟩ from by
              change H.Adj z.1 x'.1; rw [hzx]; exact hxx'))).symm.trans hzC⟩)
    have hx'V₁ : x'.1 ∈ V₁ := by
      by_contra hnot
      obtain ⟨z, hzC, hxz⟩ := hxV₁.2
      exact hAx' (Or.inr ⟨⟨x'.1, x'.2, hnot⟩, rfl, by
        by_contra hne
        exact h2b1 x.1 hxV₁.1 ⟨x'.1, x'.2, hnot⟩ z (hzC.symm ▸ hne) hxx' hxz⟩)
    obtain ⟨y, hx'y⟩ := h2b4 x'.1 hx'V₁
    have hy_nC₁ : H₂.connectedComponentMk y ≠ C₁ := fun h ↦ hAx' (Or.inl ⟨hx'V₁, y, h, hx'y⟩)
    obtain ⟨zx, hzxC, hxzx⟩ := hxV₁.2
    obtain ⟨a', ha'V, ha'x, b', hb'C, ha'b'⟩ := hcomp_nbr_ne C₁ x.1
    refine ⟨x.1, y.1, fun h ↦ x.2 (Subtype.ext h), fun h ↦ y.2.1 (Subtype.ext h),
      fun h ↦ y.2.2 (h ▸ hxV₁.1),
      fun hadj ↦ h2b1 x.1 hxV₁.1 zx y (hzxC.symm ▸ hy_nC₁.symm) hxzx hadj,
      ⟨x'.1, hxx', hx'y⟩, hconn_of_V₁V₂ x.1 hxV₁.1 y.1 y.2 fun w hwy ↦ ?_⟩
    refine ⟨⟨w, fun h ↦ hwy (congrArg Subtype.val h)⟩, Reachable.refl _, ?_⟩
    by_cases hwC₁ : H₂.connectedComponentMk w = C₁
    · exact ⟨a', ha'V, ha'x, h2b3 a' ha'V b' w (hb'C.trans hwC₁.symm) ha'b'⟩
    · obtain ⟨u, huV₁, huw⟩ := hV₂_nbr w.1 w.2
      exact ⟨u, huV₁, fun h ↦
        h2b1 x.1 hxV₁.1 zx w (hzxC.symm ▸ Ne.symm hwC₁) hxzx (h ▸ huw), huw⟩
  -- (2b.6) H₂ is a single clique and every vertex of V₁ is adjacent to all of V₂
  push Not at h2b5
  have hall_V₂ : ∀ z₁ z₂ : V₂, z₁ ≠ z₂ → H.Adj z₁.1 z₂.1 := fun z₁ z₂ hne ↦
    h2b2 z₁ z₂ (h2b5 _ _) hne
  have hall_V₁V₂ : ∀ u ∈ V₁, ∀ z : V₂, H.Adj u z.1 := fun u hu z ↦ by
    obtain ⟨z₀, huz₀⟩ := h2b4 u hu; exact h2b3 u hu z₀ z (h2b5 _ _) huz₀
  let S₁ : Finset B := Finset.univ.filter (· ∈ V₁)
  let S₂ : Finset B := Finset.univ.filter (· ∈ V₂)
  have hS₁S₂_disj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  obtain ⟨z₀, hz₀⟩ := hV₂_ne
  have hd_eq : d = S₁.card + S₂.card - 1 := by
    have hz₀_nbr : H.neighborFinset z₀ = S₁ ∪ S₂.erase z₀ := by
      ext u; simp only [H.mem_neighborFinset, Finset.mem_union, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂]
      constructor
      · intro hzu; by_cases hu1 : u ∈ V₁
        · exact Or.inl hu1
        · exact Or.inr ⟨hzu.ne.symm, fun h ↦ hz₀.2 (h ▸ hzu.symm), hu1⟩
      · rintro (hu1 | ⟨huz, hu2⟩)
        · exact (hall_V₁V₂ u hu1 ⟨z₀, hz₀⟩).symm
        · exact hall_V₂ ⟨z₀, hz₀⟩ ⟨u, hu2⟩ (fun h ↦ huz (congrArg Subtype.val h).symm)
    have hz₀_in : z₀ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀⟩
    have h := congrArg Finset.card hz₀_nbr
    rw [H.card_neighborFinset_eq_degree, hdeg' z₀ hz₀.1,
      Finset.card_union_of_disjoint (hS₁S₂_disj.mono_right (Finset.erase_subset _ _)),
      Finset.card_erase_of_mem hz₀_in] at h
    have hpos : 1 ≤ S₂.card := Finset.card_pos.mpr ⟨z₀, hz₀_in⟩; omega
  have hu_nbr_card : ∀ u ∈ S₁, (S₁.filter (H.Adj u)).card + 2 = S₁.card := by
    intro u hu
    have huV₁ : u ∈ V₁ := (Finset.mem_filter.mp hu).2
    have hnbr : H.neighborFinset u = insert v₀ (S₂ ∪ S₁.filter (H.Adj u)) := by
      ext w; simp only [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂]
      constructor
      · intro huw; by_cases hwv : w = v₀
        · exact Or.inl hwv
        · by_cases hw1 : w ∈ V₁
          · exact Or.inr (Or.inr ⟨hw1, huw⟩)
          · exact Or.inr (Or.inl ⟨hwv, hw1⟩)
      · rintro (rfl | hw2 | ⟨_, huw⟩)
        · exact huV₁.symm
        · exact hall_V₁V₂ u huV₁ ⟨w, hw2⟩
        · exact huw
    have hv_nmem : v₀ ∉ S₂ ∪ S₁.filter (H.Adj u) := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂, not_or]
      exact ⟨fun h ↦ h.1 rfl, fun h ↦ H.loopless.irrefl v₀ h.1⟩
    have hcard_u := congrArg Finset.card hnbr
    rw [H.card_neighborFinset_eq_degree, hdeg' u (hV₁_ne u huV₁),
      Finset.card_insert_of_notMem hv_nmem,
      Finset.card_union_of_disjoint
        (hS₁S₂_disj.symm.mono_right (Finset.filter_subset _ _))] at hcard_u
    have hS₁_pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨u, hu⟩
    have hS₂_pos : 1 ≤ S₂.card :=
      Finset.card_pos.mpr ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀⟩⟩
    omega
  have hS₁_ge2 : 2 ≤ S₁.card := by
    obtain ⟨u, huV₁, _⟩ := hV₂_nbr z₀ hz₀
    have := hu_nbr_card u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huV₁⟩); omega
  by_cases hS₁_ge3 : 3 ≤ S₁.card
  · obtain ⟨x, hxS₁⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
    have hxV₁ : x ∈ V₁ := (Finset.mem_filter.mp hxS₁).2
    have hlt : (S₁.filter (H.Adj x)).card < (S₁.erase x).card := by
      have := hu_nbr_card x hxS₁; rw [Finset.card_erase_of_mem hxS₁]; omega
    obtain ⟨y, hy_er, hy_nadj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hyS₁ : y ∈ S₁ := Finset.mem_of_mem_erase hy_er
    have hyx : y ≠ x := Finset.ne_of_mem_erase hy_er
    have hyV₁ : y ∈ V₁ := (Finset.mem_filter.mp hyS₁).2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hxS₁]; omega :
      0 < ((S₁.erase x).erase y).card)
    rw [Finset.mem_erase, Finset.mem_erase] at hw
    have hwV₁ : w ∈ V₁ := (Finset.mem_filter.mp hw.2.2).2
    have hxv : x ≠ v₀ := hV₁_ne x hxV₁
    have hyv : y ≠ v₀ := hV₁_ne y hyV₁
    have hvU : v₀ ∈ ({x, y}ᶜ : Set B) := fun h ↦
      h.elim (fun h' ↦ hxv h'.symm) (fun h' ↦ hyv h'.symm)
    have hwU : w ∈ ({x, y}ᶜ : Set B) := fun h ↦ h.elim hw.2.1 hw.1
    have : Nonempty ({x, y}ᶜ : Set B) := ⟨⟨v₀, hvU⟩⟩
    have hreach : ∀ t : ({x, y}ᶜ : Set B),
        (H.induce ({x, y}ᶜ : Set B)).Reachable t ⟨v₀, hvU⟩ := by
      intro t; by_cases htv : t.1 = v₀
      · exact (Subtype.ext htv : t = ⟨v₀, hvU⟩) ▸ Reachable.refl _
      · by_cases ht1 : H.Adj v₀ t.1
        · exact Adj.reachable ht1.symm
        · exact (Adj.reachable (show (H.induce _).Adj t ⟨w, hwU⟩ from
            (hall_V₁V₂ w hwV₁ ⟨t.1, htv, ht1⟩).symm)).trans (Adj.reachable hwV₁.symm)
    exact ⟨x, y, fun h ↦ hxv (Subtype.ext h), fun h ↦ hyv (Subtype.ext h), hyx.symm,
      fun h ↦ hy_nadj (Finset.mem_filter.mpr ⟨hyS₁, h⟩), ⟨v₀, hxV₁.symm, hyV₁⟩,
      Connected.mk fun a b ↦ (hreach a).trans (hreach b).symm⟩
  · exfalso
    obtain ⟨x, y, hxy, hS₁_pair⟩ := Finset.card_eq_two.mp (by omega : S₁.card = 2)
    have hxS₁ : x ∈ S₁ := by rw [hS₁_pair]; simp
    have hyS₁ : y ∈ S₁ := by rw [hS₁_pair]; simp
    have hxV₁ : x ∈ V₁ := (Finset.mem_filter.mp hxS₁).2
    have hyV₁ : y ∈ V₁ := (Finset.mem_filter.mp hyS₁).2
    have hxy_n : ¬ H.Adj x y := fun hadj ↦ by
      have h0 := hu_nbr_card x hxS₁
      have hpos : 0 < (S₁.filter (H.Adj x)).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS₁, hadj⟩⟩
      omega
    have hV₂_of : ∀ (z : V) (hzB : z ∈ B), z ≠ v → z ≠ x.1 → z ≠ y.1 → (⟨z, hzB⟩ : B) ∈ V₂ :=
      fun z hzB hzv hzx hzy ↦ ⟨fun h ↦ hzv (congrArg Subtype.val h), fun hvz ↦ by
        have hzS₁ : (⟨z, hzB⟩ : B) ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz⟩
        rw [hS₁_pair, Finset.mem_insert, Finset.mem_singleton] at hzS₁
        exact hzS₁.elim (fun h ↦ hzx (congrArg Subtype.val h))
          (fun h ↦ hzy (congrArg Subtype.val h))⟩
    apply hnot_subdiv; rw [isSubdivCliqueAt_iff]
    refine ⟨x.1, y.1, x.2, y.2, fun h ↦ hV₁_ne x hxV₁ (Subtype.ext h),
      fun h ↦ hV₁_ne y hyV₁ (Subtype.ext h),
      fun h ↦ hxy (Subtype.ext h), hxy_n, hxV₁, hyV₁, ?_, ?_, ?_⟩
    · intro z hzB hvz
      have hzS₁ : (⟨z, hzB⟩ : B) ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz⟩
      rw [hS₁_pair, Finset.mem_insert, Finset.mem_singleton] at hzS₁
      exact hzS₁.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · intro z hzB hzx hzy
      by_cases hzv : z = v
      · subst hzv; exact ⟨fun _ ↦ hyV₁, fun _ ↦ hxV₁⟩
      · have hzV₂ := hV₂_of z hzB hzv hzx hzy
        exact ⟨fun _ ↦ (hall_V₁V₂ y hyV₁ ⟨⟨z, hzB⟩, hzV₂⟩).symm,
          fun _ ↦ (hall_V₁V₂ x hxV₁ ⟨⟨z, hzB⟩, hzV₂⟩).symm⟩
    · intro z hzB hzv hzx hzy
      exact (hall_V₁V₂ x hxV₁ ⟨⟨z, hzB⟩, hV₂_of z hzB hzv hzx hzy⟩).symm

end Claim2B

section Claim3B

variable {V α : Type*}

private lemma to_same_xy_helper [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {B : Set V} [Fintype B]
    (hB : G.IsBlock B) (hcardB : 4 ≤ Fintype.card B)
    {v w u_out : V} (hvB : v ∈ B) (hwB : w ∈ B) (hvw : G.Adj v w)
    (hu_out_nB : u_out ∉ B) (hvu_out : G.Adj v u_out)
    (huniq : ∀ u ∈ B, G.IsCutVertex u → u = v) (hL_eq : ∀ u ∈ B, u ≠ v → L u = L w)
    {x y z : B} (hxv : x.1 ≠ v) (hyv : y.1 ≠ v) (hxy : x ≠ y)
    (hxy_nadj : ¬ (G.induce B).Adj x y)
    (hzx : (G.induce B).Adj z x) (hzy : (G.induce B).Adj z y)
    {c₀ : α} (hc₀ : c₀ ∈ L w)
    {a : G.Coloring α} (ha : a.RespectsList L) (hua : IsColoringUnfrozen G L a) :
    ∃ (c₁ : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c₁ seq ∧ c₁ x.1 = c₀ ∧ c₁ y.1 = c₀ ∧
      seq.length - 1 ≤ 3 * Fintype.card B ^ 2 + 2 * Fintype.card B + 30 + Fintype.card V := by
  classical
  let H : SimpleGraph B := G.induce B
  let v₀ : B := ⟨v, hvB⟩; let w₀ : B := ⟨w, hwB⟩
  have hHconn : H.Connected := hB.connected
  have hHnc : ∀ t : B, ¬ H.IsCutVertex t := hB.not_isCutVertex
  have hL_restr_ne : ∀ (d : G.Coloring α) (t : B), t.1 ≠ v → listRestrict G L d B t = L w := by
    intro d t htv; ext col
    rw [mem_listRestrict_iff, hL_eq t.1 t.2 htv]
    exact ⟨And.left, fun h ↦ ⟨h, fun s hts hsB ↦ (hsB (forall_adj_mem_isBlock_of_not_isCutVertex
      hB t.2 (fun hc ↦ htv (huniq t.1 t.2 hc)) hts)).elim⟩⟩
  have hrecolor_H : ∀ (d : G.Coloring α), d.RespectsList L →
      ((∃ t : B, IsPlusListAt H (listRestrict G L d B) 2 t) ∨
        (listRestrict G L d B v₀ ≠ L w ∧
          IsColoringUnfrozen H (listRestrict G L d B) (d.induce B))) →
      ∃ (c₁ : G.Coloring α) (seq : List (G.Coloring α)),
        IsListRecoloringSeqFrom L d c₁ seq ∧ c₁ x.1 = c₀ ∧ c₁ y.1 = c₀ ∧
        seq.length - 1 ≤ 3 * Fintype.card B ^ 2 + 2 * Fintype.card B + 30 := by
    intro d hd hcond
    let Ld := listRestrict G L d B
    have hLd_plus : IsPlusList H Ld 1 := fun t ↦ isPlusListAt_listRestrict d B (hplus t.1)
    have hdB : (d.induce B).RespectsList Ld := induce_respectsList_listRestrict hd B
    let c_part : (H.induce (({x, y} : Finset B) : Set B)).Coloring α :=
      Coloring.mk (fun _ ↦ c₀) fun {s₁ s₂} hs ↦ by
        change H.Adj s₁.1 s₂.1 at hs
        rcases Finset.mem_insert.mp s₁.2 with h1 | h1 <;>
          rcases Finset.mem_insert.mp s₂.2 with h2 | h2
        · exact (H.loopless.irrefl _ (by rw [h1, h2] at hs; exact hs)).elim
        · exact (hxy_nadj (by rw [h1, Finset.mem_singleton.mp h2] at hs; exact hs)).elim
        · exact (hxy_nadj (by rw [Finset.mem_singleton.mp h1, h2] at hs; exact hs.symm)).elim
        · exact (H.loopless.irrefl _ (by
            rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hs; exact hs)).elim
    have hc_part_L : c_part.RespectsList (fun t ↦ Ld t.1) := fun s ↦ by
      change c₀ ∈ listRestrict G L d B s.1
      rcases Finset.mem_insert.mp s.2 with h | h
      · rw [h, hL_restr_ne d x hxv]; exact hc₀
      · rw [Finset.mem_singleton.mp h, hL_restr_ne d y hyv]; exact hc₀
    obtain ⟨cH, hcHL, hcH_ext⟩ :=
      exists_respectsList_extending_all hLd_plus {x, y} c_part hc_part_L
    have hcHx : cH x = c₀ := hcH_ext ⟨x, by simp⟩
    have hcHy : cH y = c₀ := hcH_ext ⟨y, by simp⟩
    have hcH_unf : IsColoringUnfrozen H Ld cH :=
      ⟨z, isVertexUnfrozen_of_common_color (hLd_plus z) hxy hzx hzy (hcHx.trans hcHy.symm)⟩
    have hex_seqH : ∃ seqH : List (H.Coloring α),
        IsListRecoloringSeqFrom Ld (d.induce B) cH seqH ∧
        seqH.length - 1 ≤ 3 * Fintype.card B ^ 2 + 2 * Fintype.card B + 30 := by
      rcases hcond with h2 | ⟨hne_v, hunf_d⟩
      · obtain ⟨seqH, hseqH, hlH⟩ := keyLemma_exists_seq hHconn hLd_plus h2 hdB hcHL
        refine ⟨seqH, hseqH, hlH.trans ?_⟩
        set m := Fintype.card B
        have : 3 * m ^ 2 + 5 * m ≤ 2 * (3 * m ^ 2 + 2 * m + 30) := by nlinarith
        omega
      · have hne_vw : Ld v₀ ≠ Ld w₀ := by
          rw [show Ld w₀ = L w from hL_restr_ne d w₀ hvw.ne.symm]; exact hne_v
        have hnot_sub : ¬ Ld v₀ ⊆ Ld w₀ ∨ ¬ Ld w₀ ⊆ Ld v₀ := by
          by_contra h; push Not at h; exact hne_vw (Finset.Subset.antisymm h.1 h.2)
        rcases hnot_sub with h1 | h2
        · exact twoConnected_nonId_exists_seq hHconn hLd_plus (show H.Adj v₀ w₀ from hvw) h1
            (connected_induce_compl_singleton_of_not_isCutVertex hHconn (hHnc v₀) (by omega))
            hdB hcHL hunf_d hcH_unf
        · exact twoConnected_nonId_exists_seq hHconn hLd_plus (show H.Adj w₀ v₀ from hvw.symm) h2
            (connected_induce_compl_singleton_of_not_isCutVertex hHconn (hHnc w₀) (by omega))
            hdB hcHL hunf_d hcH_unf
    obtain ⟨seqH, hseqH, hlH⟩ := hex_seqH
    obtain ⟨hcH', seqG, hseqG, hlenG, _⟩ := lift_listRecoloringSeq_of_induce hd hseqH
    exact ⟨overrideColoring d B cH hcH', seqG, hseqG,
      by rw [overrideColoring_apply_mem d cH hcH' x.2]; exact hcHx,
      by rw [overrideColoring_apply_mem d cH hcH' y.2]; exact hcHy, by rw [hlenG]; exact hlH⟩
  obtain ⟨a₁, seq₀, hseq₀, hu_unf, hl₀⟩ :=
    exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua u_out
  have ha₁L : a₁.RespectsList L := hseq₀.2 a₁ (List.mem_of_getLast? hseq₀.1.2.2)
  let L₁ := listRestrict G L a₁ B
  by_cases hcond1 : (∃ t : B, IsPlusListAt H L₁ 2 t) ∨
      (L₁ v₀ ≠ L w ∧ IsColoringUnfrozen H L₁ (a₁.induce B))
  · obtain ⟨c₁, seq₁, hseq₁, hc₁x, hc₁y, hl₁⟩ := hrecolor_H a₁ ha₁L hcond1
    refine ⟨c₁, seq₀ ++ seq₁.tail, hseq₀.append hseq₁, hc₁x, hc₁y, ?_⟩
    rw [append_length_sub_one hseq₀.1.ne_nil hseq₁.1.ne_nil]; omega
  · push Not at hcond1; obtain ⟨hno2₁, hbad₁⟩ := hcond1
    have hL₁v_card : (L₁ v₀).card = H.degree v₀ + 1 := by
      have h1 : H.degree v₀ + 1 ≤ (L₁ v₀).card := isPlusListAt_listRestrict a₁ B (hplus v)
      have h2 : ¬ (H.degree v₀ + 2 ≤ (L₁ v₀).card) := hno2₁ v₀; omega
    let sIn := (G.neighborFinset v).filter (· ∈ B)
    let sOut := (G.neighborFinset v).filter (· ∉ B)
    have hpart : sIn.card + sOut.card = G.degree v := by
      have hdisj : Disjoint sIn sOut := Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : sIn ∪ sOut = G.neighborFinset v := by
        ext t; simp only [sIn, sOut, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
          if ht : t ∈ B then Or.inl ⟨h, ht⟩ else Or.inr ⟨h, ht⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree]
    have hin_eq : H.degree v₀ = sIn.card := by
      rw [← H.card_neighborFinset_eq_degree]
      let emb : B ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      rw [← Finset.card_map emb]; congr 1; ext t
      simp only [sIn, Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_neighborFinset,
        Finset.mem_filter, Subtype.exists]
      exact ⟨fun ⟨_, hsB, hvs, hst⟩ ↦ hst ▸ ⟨hvs, hsB⟩, fun ⟨hvt, htB⟩ ↦ ⟨t, htB, hvt, rfl⟩⟩
    have hL₁_eq_sdiff : L₁ v₀ = L v \ sOut.image a₁ := by
      ext col; simp [L₁, v₀, sOut, mem_listRestrict_iff, Finset.mem_sdiff, Finset.mem_image,
        Finset.mem_filter, mem_neighborFinset]
    have hcard_inter : (L v ∩ sOut.image a₁).card = (sOut.image a₁).card := by
      have h1 := Finset.card_sdiff_add_card_inter (L v) (sOut.image a₁)
      have h2 : (L v ∩ sOut.image a₁).card ≤ (sOut.image a₁).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h3 : (sOut.image a₁).card ≤ sOut.card := Finset.card_image_le
      have h4 : G.degree v + 1 ≤ (L v).card := hplus v
      rw [← hL₁_eq_sdiff, hL₁v_card, hin_eq] at h1; omega
    have himg_card : (sOut.image a₁).card = sOut.card := by
      have h1 := Finset.card_sdiff_add_card_inter (L v) (sOut.image a₁)
      have h3 : (sOut.image a₁).card ≤ sOut.card := Finset.card_image_le
      have h4 : G.degree v + 1 ≤ (L v).card := hplus v
      rw [← hL₁_eq_sdiff, hL₁v_card, hin_eq, hcard_inter] at h1; omega
    have himg_sub : sOut.image a₁ ⊆ L v := by
      have hinter_eq : L v ∩ sOut.image a₁ = sOut.image a₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard_inter])
      rw [← hinter_eq]; exact Finset.inter_subset_left
    have hinj_out : Set.InjOn a₁ (sOut : Set V) := Finset.card_image_iff.mp himg_card
    have hu_out_mem : u_out ∈ sOut :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u_out).mpr hvu_out, hu_out_nB⟩
    have ha₁u_in_Lv : a₁ u_out ∈ L v := himg_sub (Finset.mem_image_of_mem a₁ hu_out_mem)
    obtain ⟨col', hcol'L, hcol'ne, hcol'nbr⟩ := hu_unf
    let a₂ := a₁.recolorVertex u_out col' hcol'nbr
    have hstep12 : IsListRecoloringSeqFrom L a₁ a₂ [a₁, a₂] :=
      IsListRecoloringSeqFrom.of_recolorVertex ha₁L u_out col' hcol'nbr hcol'L
    have ha₂L : a₂.RespectsList L := hstep12.2 a₂ (by simp)
    have ha₂_eq : ∀ t : V, t ≠ u_out → a₂ t = a₁ t := fun t ht ↦
      a₁.recolorVertex_of_ne u_out col' hcol'nbr ht
    let L₂ := listRestrict G L a₂ B
    have ha₁u_in_L₂ : a₁ u_out ∈ L₂ v₀ := by
      rw [mem_listRestrict_iff]
      refine ⟨ha₁u_in_Lv, fun t hvt htB ↦ ?_⟩
      by_cases htu : t = u_out
      · subst htu; simpa [a₂] using hcol'ne
      · rw [ha₂_eq t htu]
        exact fun h ↦ htu (hinj_out
          (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v t).mpr hvt, htB⟩) hu_out_mem h)
    have ha₁u_not_L₁ : a₁ u_out ∉ L₁ v₀ := fun h ↦
      (mem_listRestrict_iff.mp h).2 u_out hvu_out hu_out_nB rfl
    have ha₂v_eq : a₂ v = a₁ v := ha₂_eq v (fun h ↦ hu_out_nB (h ▸ hvB))
    have ha₁u_ne_a₂v : a₁ u_out ≠ a₂ v := by rw [ha₂v_eq]; exact a₁.valid hvu_out.symm
    have hcond2 : (∃ t : B, IsPlusListAt H L₂ 2 t) ∨
        (L₂ v₀ ≠ L w ∧ IsColoringUnfrozen H L₂ (a₂.induce B)) := by
      by_cases h2₂ : ∃ t : B, IsPlusListAt H L₂ 2 t
      · exact Or.inl h2₂
      · right; push Not at h2₂
        have hL₂v_card : (L₂ v₀).card = H.degree v₀ + 1 := by
          have h1 : H.degree v₀ + 1 ≤ (L₂ v₀).card := isPlusListAt_listRestrict a₂ B (hplus v)
          have h2 : ¬ (H.degree v₀ + 2 ≤ (L₂ v₀).card) := h2₂ v₀; omega
        by_cases hL₁_eq : L₁ v₀ = L w
        · refine ⟨fun h ↦ ha₁u_not_L₁ (by rw [hL₁_eq, ← h]; exact ha₁u_in_L₂),
            ⟨v₀, a₁ u_out, ha₁u_in_L₂, ha₁u_ne_a₂v, fun t hvt ↦ ?_⟩⟩
          have ht_in : a₂ t.1 ∈ L w := by
            rw [← hL_eq t.1 t.2 (fun h ↦ hvt.ne.symm (Subtype.ext h))]; exact ha₂L t.1
          exact fun h ↦ ha₁u_not_L₁ (hL₁_eq.symm ▸ (h ▸ ht_in))
        · have hv₀_fr : ¬ IsVertexUnfrozen H L₁ (a₁.induce B) v₀ :=
            fun h ↦ hbad₁ hL₁_eq ⟨v₀, h⟩
          have ha₁v_in_L₁ : a₁ v ∈ L₁ v₀ := induce_respectsList_listRestrict ha₁L B v₀
          have hsub_nbr : (L₁ v₀).erase (a₁ v) ⊆ (H.neighborFinset v₀).image (a₁.induce B) := by
            intro col hcol; rw [Finset.mem_erase] at hcol
            by_contra hnot
            exact hv₀_fr ⟨col, hcol.2, hcol.1, fun t hvt hct ↦
              hnot (Finset.mem_image.mpr ⟨t, (H.mem_neighborFinset v₀ t).mpr hvt, hct⟩)⟩
          have heq_nbr : (L₁ v₀).erase (a₁ v) = (H.neighborFinset v₀).image (a₁.induce B) :=
            Finset.eq_of_subset_of_card_le hsub_nbr (by
              rw [Finset.card_erase_of_mem ha₁v_in_L₁, hL₁v_card]
              exact Finset.card_image_le.trans (by rw [H.card_neighborFinset_eq_degree]; omega))
          have hL₂_ne : L₂ v₀ ≠ L w := fun hEq ↦ hL₁_eq (Finset.eq_of_subset_of_card_le
            (fun col hcol ↦ by
              by_cases hcv : col = a₁ v
              · rw [hcv, ← ha₂v_eq, ← hEq]; exact induce_respectsList_listRestrict ha₂L B v₀
              · obtain ⟨t, ht, rfl⟩ :=
                  Finset.mem_image.mp (heq_nbr ▸ Finset.mem_erase.mpr ⟨hcv, hcol⟩)
                have htv : t.1 ≠ v := fun h ↦
                  ((H.mem_neighborFinset v₀ t).mp ht).ne.symm (Subtype.ext h)
                rw [← hL_eq t.1 t.2 htv]; exact ha₁L t.1)
            (by rw [← hEq, hL₂v_card, hL₁v_card]))
          refine ⟨hL₂_ne, ⟨v₀, a₁ u_out, ha₁u_in_L₂, ha₁u_ne_a₂v, fun t hvt ↦ ?_⟩⟩
          change a₂ t.1 ≠ a₁ u_out
          rw [ha₂_eq t.1 (fun h ↦ hu_out_nB (h ▸ t.2))]
          have hmem : a₁ t.1 ∈ (L₁ v₀).erase (a₁ v) :=
            heq_nbr ▸ Finset.mem_image.mpr ⟨t, (H.mem_neighborFinset v₀ t).mpr hvt, rfl⟩
          exact fun h ↦ ha₁u_not_L₁ (Finset.mem_of_mem_erase (h ▸ hmem))
    obtain ⟨c₁, seq₂, hseq₂, hc₁x, hc₁y, hl₂⟩ := hrecolor_H a₂ ha₂L hcond2
    refine ⟨c₁, (seq₀ ++ [a₁, a₂].tail) ++ seq₂.tail, (hseq₀.append hstep12).append hseq₂,
      hc₁x, hc₁y, ?_⟩
    rw [append_length_sub_one (hseq₀.append hstep12).1.ne_nil hseq₂.1.ne_nil,
      append_length_sub_one hseq₀.1.ne_nil hstep12.1.ne_nil]
    have hposV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    simp only [List.length_cons, List.length_nil]; omega

/-- Claim `clm3B`: if an endblock `B` with unique cut-vertex `v` is neither a clique nor a cycle,
then any two unfrozen proper `+1`-list colourings `a, b` of `G` are connected by an
`L`-recolouring sequence of length at most `10 * |V|^2`. -/
theorem endblock_clm3B [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α}
    (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {B : Set V} (hB : G.IsBlock B) {v : V} (hvB : v ∈ B) (hv_cut : G.IsCutVertex v)
    (huniq : ∀ u ∈ B, G.IsCutVertex u → u = v)
    (hnot_clique : ∃ u₁ ∈ B, ∃ u₂ ∈ B, u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂)
    (hnot_cycle : ¬ ∃ m : ℕ, 3 ≤ m ∧ Nonempty (G.induce B ≃g cycleGraph m))
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 10 * Fintype.card V ^ 2 := by
  classical
  let H : SimpleGraph B := G.induce B
  obtain ⟨w, hwB, hvw⟩ : ∃ w ∈ B, G.Adj v w := by
    obtain ⟨u₁, hu₁, u₂, hu₂, hne, _⟩ := hnot_clique
    by_cases h1 : v = u₁
    · exact hB.exists_adj_of_mem_of_ne hvB hu₂ (h1 ▸ hne)
    · exact hB.exists_adj_of_mem_of_ne hvB hu₁ h1
  obtain ⟨u_out, hu_out_nB, hvu_out⟩ : ∃ u_out ∉ B, G.Adj v u_out := by
    obtain ⟨B₁, B₂, hB₁, hB₂, hB12, hv1, hv2⟩ := hv_cut.exists_isBlock_ne
    obtain ⟨C, hC, hCB, hvC⟩ : ∃ C : Set V, G.IsBlock C ∧ C ≠ B ∧ v ∈ C := by
      by_cases h1 : B₁ = B
      · exact ⟨B₂, hB₂, fun h ↦ hB12 (h1.trans h.symm), hv2⟩
      · exact ⟨B₁, hB₁, h1, hv1⟩
    obtain ⟨u_out, huC, hvu⟩ := hC.exists_adj_of_ne hB hCB hvC hvB
    exact ⟨u_out, fun huB ↦ hCB (hC.eq_of_adj_mem hB hvu hvC huC hvB huB), hvu⟩
  have hcardB4 : 4 ≤ Fintype.card B := card_ge_four_of_isBlock_not_clique hB hnot_clique
  have hcardB_lt : Fintype.card B < Fintype.card V := by
    have hsub : (Finset.univ.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun h ↦ by
        obtain ⟨s, _, hs⟩ := Finset.mem_map.mp (h ▸ Finset.mem_univ u_out)
        exact hu_out_nB (hs ▸ s.2)
    simpa [Finset.card_map] using Finset.card_lt_card hsub
  have hcardV5 : 5 ≤ Fintype.card V := by omega
  rcases endblock_clm1B hconn hplus hB hvB huniq hwB hvw ha hb hua hub with
    ⟨seq, hseq, hlen⟩ | ⟨_, hL_eq, _, hdeg_eq⟩
  · refine ⟨seq, hseq, hlen.trans ?_⟩; set n := Fintype.card V; nlinarith
  · set d := G.degree w
    have hdegH : ∀ x : B, x.1 ≠ v → H.degree x = d := fun x hx ↦
      (degree_induce_endblock_eq hB huniq x.2 hx).trans (hdeg_eq x.1 x.2 hx)
    have hd2 : 2 ≤ d := by
      have h2 := two_le_degree_of_isBlock_card_ge_three hB (by omega) ⟨w, hwB⟩
      have hw_deg : H.degree ⟨w, hwB⟩ = d := hdegH ⟨w, hwB⟩ hvw.ne.symm
      exact hw_deg ▸ h2
    have hd3 : 3 ≤ d := by
      by_contra hlt
      exact hnot_cycle (endblock_deg_two_iso_cycle hB (by omega) hvB
        (fun x hx ↦ (hdegH x hx).trans (by omega)))
    by_cases hsubdiv : IsSubdivCliqueAt G B v
    · rw [isSubdivCliqueAt_iff] at hsubdiv
      obtain ⟨x, y, hxB, hyB, hxv, hyv, hxy, hxy_nadj, _, hvy, _, hN_B, _⟩ := hsubdiv
      have hx_nc : ¬ G.IsCutVertex x := fun h ↦ hxv (huniq x hxB h)
      have hy_nc : ¬ G.IsCutVertex y := fun h ↦ hyv (huniq y hyB h)
      have hN_eq : ∀ t : V, G.Adj t x ↔ G.Adj t y := fun t ↦
        ⟨fun htx ↦ (hN_B t (forall_adj_mem_isBlock_of_not_isCutVertex hB hxB hx_nc htx.symm)
            htx.ne (fun h ↦ hxy_nadj (h ▸ htx.symm))).mp htx,
         fun hty ↦ (hN_B t (forall_adj_mem_isBlock_of_not_isCutVertex hB hyB hy_nc hty.symm)
            (fun h ↦ hxy_nadj (h ▸ hty)) hty.ne).mpr hty⟩
      have hLxy : L x = L y := (hL_eq x hxB hxv).trans (hL_eq y hyB hyv).symm
      obtain ⟨a₁, s_a, hs_a, ha₁y, ha₁_oth, hl_a⟩ := recolor_step_to_target ha y (a x)
        (hLxy ▸ ha x) (fun t hyt ↦ a.valid ((hN_eq t).mpr hyt.symm))
      obtain ⟨b₁, s_b, hs_b, hb₁y, hb₁_oth, hl_b⟩ := recolor_step_to_target hb y (b x)
        (hLxy ▸ hb x) (fun t hyt ↦ b.valid ((hN_eq t).mpr hyt.symm))
      have ha₁L : a₁.RespectsList L := hs_a.2 a₁ (List.mem_of_getLast? hs_a.1.2.2)
      have hb₁L : b₁.RespectsList L := hs_b.2 b₁ (List.mem_of_getLast? hs_b.1.2.2)
      let W : Set V := ({y}ᶜ : Set V)
      let G' : SimpleGraph W := G.induce W
      have hG'_conn := connected_induce_compl_singleton_of_not_isCutVertex hconn hy_nc (by omega)
      have hG'_plus : IsPlusList G' (fun t ↦ L t.1) 1 := fun t ↦ by
        rw [isPlusListAt_iff]
        have hdeg_le : G'.degree t ≤ G.degree t.1 := by
          rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
          let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          rw [← Finset.card_map emb]
          refine Finset.card_le_card fun s hs ↦ ?_
          obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp hs
          exact (G.mem_neighborFinset t.1 s'.1).mpr ((G'.mem_neighborFinset t s').mp hs')
        have h1 : G.degree t.1 + 1 ≤ (L t.1).card := hplus t.1; omega
      have hv_plus2 : IsPlusListAt G' (fun t ↦ L t.1) 2 ⟨v, hyv.symm⟩ := by
        rw [isPlusListAt_iff]
        have hdeg_lt : G'.degree ⟨v, hyv.symm⟩ + 1 ≤ G.degree v := by
          rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
          let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          rw [← Finset.card_map emb]
          have hsub : (G'.neighborFinset ⟨v, hyv.symm⟩).map emb ⊆ (G.neighborFinset v).erase y := by
            intro s hs; obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp hs
            exact Finset.mem_erase.mpr ⟨s'.2, (G.mem_neighborFinset v s'.1).mpr
              ((G'.mem_neighborFinset ⟨v, hyv.symm⟩ s').mp hs')⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v y).mpr hvy)] at hle
          have hpos : 1 ≤ (G.neighborFinset v).card :=
            Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset v y).mpr hvy⟩
          omega
        have h1 : G.degree v + 1 ≤ (L v).card := hplus v; dsimp only; omega
      obtain ⟨seq', hseq', hl'⟩ := keyLemma_exists_seq hG'_conn hG'_plus ⟨⟨v, hyv.symm⟩, hv_plus2⟩
        (a := a₁.induce W) (b := b₁.induce W) (fun t ↦ ha₁L t.1) (fun t ↦ hb₁L t.1)
      obtain ⟨seq_m, hseq_m, hl_m⟩ := lift_seq_twin_vertex hxy hxy_nadj hN_eq hLxy
        (ha₁y.trans (ha₁_oth x hxy).symm) (hb₁y.trans (hb₁_oth x hxy).symm) seq' hseq'
      refine ⟨(s_a ++ seq_m.tail) ++ s_b.reverse.tail,
        (hs_a.append hseq_m).append hs_b.reverse, ?_⟩
      rw [append_length_sub_one (hs_a.append hseq_m).1.ne_nil hs_b.reverse.1.ne_nil,
        append_length_sub_one hs_a.1.ne_nil hseq_m.1.ne_nil, List.length_reverse]
      have hcardW : Fintype.card W = Fintype.card V - 1 := by
        rw [show Fintype.card W = Fintype.card {u : V // ¬ u = y} from rfl,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      rw [hcardW] at hl'; set n := Fintype.card V
      have h2m := Nat.mul_div_le (3 * (n - 1) ^ 2 + 5 * (n - 1)) 2
      have hle_n : 3 * (n - 1) ^ 2 + 5 * (n - 1) + 2 ≤ 10 * n ^ 2 := by
        have : n - 1 ≤ n := Nat.sub_le n 1; nlinarith
      omega
    · obtain ⟨x, y, hxv, hyv, hxy, hxy_nadj, ⟨z, hxz, hzy⟩, hHxy_conn⟩ :=
        endblock_clm2B hB (by omega) hvB hd3 hdegH hnot_clique hsubdiv
      have hGxy_conn : (G.induce ({x.1, y.1}ᶜ : Set V)).Connected := by
        have hvU : v ∈ ({x.1, y.1}ᶜ : Set V) := fun h ↦
          h.elim (fun h' ↦ hxv h'.symm) (fun h' ↦ hyv h'.symm)
        have : Nonempty ({x.1, y.1}ᶜ : Set V) := ⟨⟨v, hvU⟩⟩
        have hout_conn := connected_induce_compl_endblock_noncut hconn hB hvB huniq
        let f₁ : H.induce ({x, y}ᶜ : Set B) →g G.induce ({x.1, y.1}ᶜ : Set V) :=
          { toFun := fun s ↦ ⟨s.1.1, fun h ↦
              h.elim (fun h' ↦ s.2 (Or.inl (Subtype.ext h')))
                (fun h' ↦ s.2 (Or.inr (Subtype.ext h')))⟩
            map_rel' := fun hadj ↦ hadj }
        let f₂ : G.induce ((B \ {v})ᶜ : Set V) →g G.induce ({x.1, y.1}ᶜ : Set V) :=
          { toFun := fun s ↦ ⟨s.1, fun h ↦
              h.elim (fun h' ↦ s.2 ⟨h' ▸ x.2, h' ▸ hxv⟩)
                (fun h' ↦ s.2 ⟨h' ▸ y.2, h' ▸ hyv⟩)⟩
            map_rel' := fun hadj ↦ hadj }
        have hreach : ∀ t : ({x.1, y.1}ᶜ : Set V),
            (G.induce ({x.1, y.1}ᶜ : Set V)).Reachable t ⟨v, hvU⟩ := fun t ↦ by
          by_cases htB : t.1 ∈ B
          · obtain ⟨p⟩ := hHxy_conn
              ⟨⟨t.1, htB⟩, fun h ↦ h.elim (fun h' ↦ t.2 (Or.inl (congrArg Subtype.val h')))
                (fun h' ↦ t.2 (Or.inr (congrArg Subtype.val h')))⟩
              ⟨⟨v, hvB⟩, fun h ↦ h.elim (fun h' ↦ hxv (congrArg Subtype.val h').symm)
                (fun h' ↦ hyv (congrArg Subtype.val h').symm)⟩
            exact ⟨p.map f₁⟩
          · obtain ⟨p⟩ := hout_conn ⟨t.1, fun h ↦ htB h.1⟩ ⟨v, fun h ↦ h.2 rfl⟩
            exact ⟨p.map f₂⟩
        exact Connected.mk fun s t ↦ (hreach s).trans (hreach t).symm
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by
        have : G.degree w + 1 ≤ (L w).card := hplus w; omega : 0 < (L w).card)
      obtain ⟨c₁, s₁, hs₁, hc₁x, hc₁y, hl₁⟩ := to_same_xy_helper hconn hplus hB hcardB4 hvB hwB hvw
        hu_out_nB hvu_out huniq hL_eq hxv hyv hxy hxy_nadj hxz.symm hzy hc₀ ha hua
      obtain ⟨c₂, s₂, hs₂, hc₂x, hc₂y, hl₂⟩ := to_same_xy_helper hconn hplus hB hcardB4 hvB hwB hvw
        hu_out_nB hvu_out huniq hL_eq hxv hyv hxy hxy_nadj hxz.symm hzy hc₀ hb hub
      have hc₁L : c₁.RespectsList L := hs₁.2 c₁ (List.mem_of_getLast? hs₁.1.2.2)
      have hc₂L : c₂.RespectsList L := hs₂.2 c₂ (List.mem_of_getLast? hs₂.1.2.2)
      have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      obtain ⟨s_m, hs_m, _, hl_m⟩ := twomatch_exists_seq hplus hc₁L hc₂L
        ⟨⟨hxy_val, hxz.symm, hzy, hc₁x.trans hc₁y.symm⟩, hGxy_conn⟩
        ⟨⟨hxy_val, hxz.symm, hzy, hc₂x.trans hc₂y.symm⟩, hGxy_conn⟩ (hc₁x.trans hc₂x.symm)
      refine ⟨(s₁ ++ s_m.tail) ++ s₂.reverse.tail,
        (hs₁.append hs_m).append hs₂.reverse, ?_⟩
      rw [append_length_sub_one (hs₁.append hs_m).1.ne_nil hs₂.reverse.1.ne_nil,
        append_length_sub_one hs₁.1.ne_nil hs_m.1.ne_nil, List.length_reverse]
      set m := Fintype.card B; set n := Fintype.card V
      have hmn : m ≤ n - 1 := by omega
      have hm_le : 3 * m ^ 2 + 2 * m + 30 + n ≤ 3 * (n - 1) ^ 2 + 2 * (n - 1) + 30 + n := by
        nlinarith
      have hq : 4 * (3 * (n - 1) ^ 2 + 2 * (n - 1) + 30 + n) +
          (3 * (n - 2) ^ 2 + 5 * (n - 2)) ≤ 20 * n ^ 2 := by
        have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
        have hn2 : (n - 2) + 2 = n := Nat.sub_add_cancel (by omega)
        nlinarith
      omega

end Claim3B

end Papers.arxiv_2505_08020
