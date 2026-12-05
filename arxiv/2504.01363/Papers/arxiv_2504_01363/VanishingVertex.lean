module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Embedding Higman-Thompson
   groups of unfolding trees into the Leavitt path algebras", arXiv:2504.01363,
   https://arxiv.org/abs/2504.01363. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01363.IsomorphismInvariance

/-!
# Vanishing vertex move `G_v`, Lemma 11 (`ch4-lem11`), and Theorem 2

This module formalizes the vanishing vertex graph move `G_v`, Lemma 11 (`ch4-lem11`), and
Theorem 2 of Roman Gorazd, *Embedding Higman-Thompson groups of unfolding trees into the Leavitt
path algebras* (`arXiv:2504.01363`, lines 669–749):

1. `VanishedVertex`, `VanishedArrow`, `vanishVertexQuiver`: the vanished-vertex quiver `G_v`
   obtained from `(G, r)` by removing a non-root loop-free vertex `v ≠ r` (`IsEmpty (v ⟶ v)`)
   and replacing two-step paths `a ⟶ v ⟶ b` (`a, b ≠ v`) with edges `(e₁, e₂) : a ⟶ b`.
2. `vanishVertexStarAlgEquiv`: **Lemma 11 (`ch4-lem11`)**, `L_R(G, r) ≃⋆ₐ[R] L_R(G_v, r)` over
   any commutative ring `R` when `v ≠ r` has no self-loops and is not a sink (`o⁻¹(v) ≠ ∅`).
3. `vanishVertexHTMulEquiv`: **Theorem 2**, `HT(T(G, r)) ≃* HT(T(G_v, r))` on sinkless
   rooted graphs.

## Main declarations

* `VanishedVertex`, `VanishedArrow`, `vanishVertexQuiver`: Vanished-vertex quiver `G_v`.
* `expandVanishedPath`, `expandVanishedPath_injective`, `exists_expandVanishedPath_eq`:
  Bijective correspondence between paths in `G_v` and paths in `G` with endpoints `≠ v`.
* `vanishVertexStarAlgEquiv`: Lemma 11 (`ch4-lem11`, `L_R(G, r) ≃⋆ₐ[R] L_R(G_v, r)`).
* `vanishVertexHTMulEquiv`: Theorem 2 (`HT(T(G, r)) ≃* HT(T(G_v, r))`).

## Source correspondence

* Section 4 (`arXiv:2504.01363`, lines 669–749): Definition 3 (`G_v`), Lemma 11 (`ch4-lem11`),
  and Theorem 2.

## Formalization notes

* See `Papers/arxiv-2504.01363/README.md` (`## Formalization Notes`) and `Errata.lean` for why
  Lemma 11 (`ch4-lem11`) and Theorem 2 require `o⁻¹(v) ≠ ∅` (`v` not a sink).
-/

public section

namespace Papers.arxiv_2504_01363

universe u v w

open Quiver.RowFiniteLeavittPathAlgebra

section VanishVertex

private theorem rowFiniteCK1_self {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V]
    {a b : V} (e : a ⟶ b) :
    ghost (k := R) e * arrow e = vertex b :=
  Quiver.RowFiniteLeavittPathAlgebra.ghost_mul_arrow_self e

private theorem rowFiniteCK1_of_ne {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V]
    {a : V} {x y : Σ b : V, a ⟶ b} (h : x ≠ y) :
    ghost (k := R) x.2 * arrow y.2 = 0 :=
  Quiver.RowFiniteLeavittPathAlgebra.ghost_mul_arrow_of_ne h

private theorem rowFiniteCK2 {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V]
    [∀ x : V, Finite (Σ u : V, x ⟶ u)]
    (u : V) (hu : Nonempty (Σ w : V, u ⟶ w))
    [Fintype (Σ w : V, u ⟶ w)] :
    (∑ x : Σ w : V, u ⟶ w, arrow (k := R) x.2 * ghost x.2) = vertex u := by
  classical
  have hreg : Quiver.IsRegularVertex u := ⟨hu, inferInstance⟩
  have hck2 := Quiver.RowFiniteLeavittPathAlgebra.sum_arrow_mul_ghost (k := R) hreg
  have huniv : (@Set.finite_univ (Quiver.Star u)
      (Quiver.isRegularVertex_iff_nonempty_star.mp hreg).2).toFinset = Finset.univ := by
    ext x; simp
  rw [huniv] at hck2
  convert hck2

/-- Vertex set `V \ {v}` of the vanished-vertex graph `G_v` (Gorazd, Definition 3). -/
abbrev VanishedVertex (V : Type u) (v : V) : Type u :=
  { u : V // u ≠ v }

/-- Arrows of the vanished-vertex graph `G_v` (Gorazd, Definition 3):
direct arrows `e : a ⟶ b` with `a, b ≠ v`, together with two-step paths `(e₁, e₂)` where
`e₁ : a ⟶ v` and `e₂ : v ⟶ b` (`a, b ≠ v`). -/
inductive VanishedArrow {V : Type u} [Quiver.{v} V] (v : V) :
    VanishedVertex V v → VanishedVertex V v → Type max u v where
  | direct {a b : VanishedVertex V v} (e : a.1 ⟶ b.1) : VanishedArrow v a b
  | via {a b : VanishedVertex V v} (e₁ : a.1 ⟶ v) (e₂ : v ⟶ b.1) : VanishedArrow v a b

/-- Quiver structure on `VanishedVertex V v` for the vanished-vertex graph `G_v`. -/
@[expose, instance_reducible]
def vanishVertexQuiver {V : Type u} [Quiver.{v} V] (v : V) :
    Quiver.{max u v} (VanishedVertex V v) where
  Hom a b := VanishedArrow v a b

private def vanishStarEmb {V : Type u} [Quiver.{v} V] (v : V) (a : VanishedVertex V v) :
    (Σ b : VanishedVertex V v, VanishedArrow v a b) →
      (Σ u : V, a.1 ⟶ u) ⊕ ((Σ u : V, a.1 ⟶ u) × (Σ w : V, v ⟶ w))
  | ⟨b, VanishedArrow.direct e⟩ => Sum.inl ⟨b.1, e⟩
  | ⟨b, VanishedArrow.via e₁ e₂⟩ => Sum.inr (⟨v, e₁⟩, ⟨b.1, e₂⟩)

/-- Row-finiteness of `vanishVertexQuiver v` inherited from row-finiteness of `G`. -/
theorem finite_vanishVertexStar {V : Type u} [Quiver.{v} V]
    [∀ x : V, Finite (Σ u : V, x ⟶ u)] (v : V) (a : VanishedVertex V v) :
    Finite (Σ b : VanishedVertex V v,
      @Quiver.Hom (VanishedVertex V v) (vanishVertexQuiver v) a b) := by
  change Finite (Σ b : VanishedVertex V v, VanishedArrow v a b)
  refine Finite.of_injective (vanishStarEmb v a) ?_
  intro f₁ f₂ h
  rcases f₁ with ⟨⟨b₁, hb₁⟩, arr₁⟩
  rcases f₂ with ⟨⟨b₂, hb₂⟩, arr₂⟩
  cases arr₁ with
  | direct e₁ =>
    cases arr₂ with
    | direct e₂ =>
      simp only [vanishStarEmb, Sum.inl.injEq] at h
      injection h with hb he
      subst hb
      cases he
      rfl
    | via e₂₁ e₂₂ =>
      simp [vanishStarEmb] at h
  | via e₁₁ e₁₂ =>
    cases arr₂ with
    | direct e₂ =>
      simp [vanishStarEmb] at h
    | via e₂₁ e₂₂ =>
      simp only [vanishStarEmb, Sum.inr.injEq, Prod.mk.injEq] at h
      rcases h with ⟨h1, h2⟩
      injection h1 with _ he₁
      injection h2 with hb he₂
      subst hb
      cases he₁
      cases he₂
      rfl

/-- Sinklessness of `vanishVertexQuiver v` inherited from sinklessness of `G` when `v` has no
self-loops (`IsEmpty (v ⟶ v)`). -/
theorem nonempty_vanishVertexStar {V : Type u} [Quiver.{v} V]
    [∀ x : V, Nonempty (Σ u : V, x ⟶ u)] {v : V} (hno_loop : IsEmpty (v ⟶ v))
    (a : VanishedVertex V v) :
    Nonempty (Σ b : VanishedVertex V v,
      @Quiver.Hom (VanishedVertex V v) (vanishVertexQuiver v) a b) := by
  obtain ⟨⟨u, e₁⟩⟩ := ‹∀ x : V, Nonempty (Σ u : V, x ⟶ u)› a.1
  by_cases huv : u = v
  · subst u
    obtain ⟨⟨w, e₂⟩⟩ := ‹∀ x : V, Nonempty (Σ u : V, x ⟶ u)› v
    have hwv : w ≠ v := fun h => hno_loop.elim (h ▸ e₂)
    exact ⟨⟨⟨w, hwv⟩, VanishedArrow.via e₁ e₂⟩⟩
  · exact ⟨⟨⟨u, huv⟩, VanishedArrow.direct e₁⟩⟩

private noncomputable def vanishVertexEp (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] (v : V)
    ⦃a b : VanishedVertex V v⦄ (f : VanishedArrow v a b) :
    Quiver.RowFiniteLeavittPathAlgebra R V :=
  match f with
  | VanishedArrow.direct e => arrow e
  | VanishedArrow.via e₁ e₂ => arrow e₁ * arrow e₂

private noncomputable def vanishVertexGp (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] (v : V)
    ⦃a b : VanishedVertex V v⦄ (f : VanishedArrow v a b) :
    Quiver.RowFiniteLeavittPathAlgebra R V :=
  match f with
  | VanishedArrow.direct e => ghost e
  | VanishedArrow.via e₁ e₂ => ghost e₂ * ghost e₁

private def castArrowTarget {V : Type u} [Quiver.{v} V] {a u v : V}
    (h : u = v) (e : a ⟶ u) : a ⟶ v :=
  h ▸ e

private theorem arrow_mul_ghost_castArrowTarget {R : Type w} [CommRing R] {V : Type u}
    [Quiver.{v} V] {a u v : V} (h : u = v) (e : a ⟶ u) :
    arrow (k := R) (castArrowTarget h e) * ghost (castArrowTarget h e) =
      arrow e * ghost e := by
  subst h
  rfl

private theorem vanishVertexEmbedAlgHom_ck2 (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)]
    {v : V} (hno_loop : IsEmpty (v ⟶ v))
    (hv_nonempty : Nonempty (Σ u : V, v ⟶ u))
    (a : VanishedVertex V v)
    (ha : @Quiver.IsRegularVertex (VanishedVertex V v) (vanishVertexQuiver v) a) :
    (∑ z ∈ (@Set.finite_univ (@Quiver.Star (VanishedVertex V v) (vanishVertexQuiver v) a)
      ((@Quiver.isRegularVertex_iff_nonempty_star (VanishedVertex V v)
        (vanishVertexQuiver v) a).1 ha).2).toFinset,
      vanishVertexEp R v z.2 * vanishVertexGp R v z.2) = vertex a.1 := by
  classical
  let _ : Fintype (Σ u : V, a.1 ⟶ u) := Fintype.ofFinite _
  let _ : Fintype (Σ w : V, v ⟶ w) := Fintype.ofFinite _
  let _ : Fintype (Σ b : VanishedVertex V v,
      @Quiver.Hom (VanishedVertex V v) (vanishVertexQuiver v) a b) :=
    @Fintype.ofFinite _ (finite_vanishVertexStar v a)
  have huniv_van : (@Set.finite_univ
      (@Quiver.Star (VanishedVertex V v) (vanishVertexQuiver v) a)
      ((@Quiver.isRegularVertex_iff_nonempty_star (VanishedVertex V v)
        (vanishVertexQuiver v) a).1 ha).2).toFinset = Finset.univ := by
    ext z; simp
  rw [huniv_van]
  let S_dir : Finset (Σ u : V, a.1 ⟶ u) := Finset.univ.filter (fun e => e.1 ≠ v)
  let S_v : Finset (Σ u : V, a.1 ⟶ u) := Finset.univ.filter (fun e => e.1 = v)
  let f_dir : { e // e ∈ S_dir } →
      Σ b : VanishedVertex V v, @Quiver.Hom (VanishedVertex V v) (vanishVertexQuiver v) a b :=
    fun e => ⟨⟨e.1.1, (Finset.mem_filter.1 e.2).2⟩, VanishedArrow.direct e.1.2⟩
  let f_via : { e // e ∈ S_v } × (Σ w : V, v ⟶ w) →
      Σ b : VanishedVertex V v, @Quiver.Hom (VanishedVertex V v) (vanishVertexQuiver v) a b :=
    fun p => ⟨⟨p.2.1, fun h => hno_loop.elim (castArrowTarget h p.2.2)⟩,
      VanishedArrow.via (castArrowTarget (Finset.mem_filter.1 p.1.2).2 p.1.1.2) p.2.2⟩
  have hsplit_van : (Finset.univ : Finset (Σ b : VanishedVertex V v,
        @Quiver.Hom (VanishedVertex V v) (vanishVertexQuiver v) a b)) =
      Finset.univ.image f_dir ∪ Finset.univ.image f_via := by
    ext ⟨⟨b, hb⟩, arr⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    cases arr with
    | direct e => exact Or.inl ⟨⟨⟨b, e⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩, rfl⟩
    | via e₁ e₂ =>
      exact Or.inr ⟨(⟨⟨v, e₁⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩, ⟨b, e₂⟩), rfl⟩
  have hdisj_van : Disjoint (Finset.univ.image f_dir) (Finset.univ.image f_via) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_image] at hz1 hz2
    obtain ⟨x, _, rfl⟩ := hz1
    obtain ⟨y, _, h⟩ := hz2
    have h' := congrArg (vanishStarEmb v a) h
    simp [vanishStarEmb, f_dir, f_via] at h'
  have hf_dir_inj : Function.Injective f_dir := by
    intro e₁ e₂ h
    have h' := Sum.inl.inj (congrArg (vanishStarEmb v a) h)
    exact Subtype.ext h'
  have hf_via_inj : Function.Injective f_via := by
    rintro ⟨⟨⟨u₁, e₁₁⟩, h₁⟩, ⟨w₁, e₁₂⟩⟩ ⟨⟨⟨u₂, e₂₁⟩, h₂⟩, ⟨w₂, e₂₂⟩⟩ h
    have hu₁ : u₁ = v := (Finset.mem_filter.1 h₁).2
    have hu₂ : u₂ = v := (Finset.mem_filter.1 h₂).2
    subst u₁
    subst u₂
    have h' := Sum.inr.inj (congrArg (vanishStarEmb v a) h)
    simp only [castArrowTarget, Prod.mk.injEq] at h'
    rcases h' with ⟨h1, h2⟩
    injection h1 with _ he₁
    injection h2 with hw he₂
    subst w₁
    subst he₁
    obtain rfl := eq_of_heq he₂
    rfl
  rw [hsplit_van, Finset.sum_union hdisj_van, Finset.sum_image hf_dir_inj.injOn,
    Finset.sum_image hf_via_inj.injOn, Fintype.sum_prod_type]
  have hsum_dir : (∑ e : { e // e ∈ S_dir },
      vanishVertexEp R v (f_dir e).2 * vanishVertexGp R v (f_dir e).2) =
      ∑ e ∈ S_dir, arrow (k := R) e.2 * ghost e.2 := by
    rw [← Finset.sum_coe_sort S_dir (fun e => arrow (k := R) e.2 * ghost e.2)]
    rfl
  have hsum_via : (∑ e₁ : { e // e ∈ S_v }, ∑ y : Σ w : V, v ⟶ w,
      vanishVertexEp R v (f_via (e₁, y)).2 * vanishVertexGp R v (f_via (e₁, y)).2) =
      ∑ e ∈ S_v, arrow (k := R) e.2 * ghost e.2 := by
    have hinner : ∀ e₁ : { e // e ∈ S_v },
        (∑ y : Σ w : V, v ⟶ w,
          vanishVertexEp R v (f_via (e₁, y)).2 * vanishVertexGp R v (f_via (e₁, y)).2) =
        arrow (k := R) e₁.1.2 * ghost e₁.1.2 := by
      intro e₁
      have he₁v : e₁.1.1 = v := (Finset.mem_filter.1 e₁.2).2
      let e₁' : a.1 ⟶ v := castArrowTarget he₁v e₁.1.2
      calc
        ∑ y : Σ w : V, v ⟶ w,
            (arrow (k := R) e₁' * arrow y.2) * (ghost y.2 * ghost e₁')
          = ∑ y : Σ w : V, v ⟶ w,
              arrow (k := R) e₁' * (arrow y.2 * ghost y.2) * ghost e₁' := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp only [mul_assoc]
        _ = arrow (k := R) e₁' * (∑ y : Σ w : V, v ⟶ w, arrow y.2 * ghost y.2) * ghost e₁' := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = arrow (k := R) e₁' * vertex v * ghost e₁' := by rw [rowFiniteCK2 v hv_nonempty]
        _ = arrow (k := R) e₁' * ghost e₁' := by rw [arrow_mul_vertex]
        _ = arrow (k := R) e₁.1.2 * ghost e₁.1.2 :=
            arrow_mul_ghost_castArrowTarget he₁v e₁.1.2
    simp_rw [hinner]
    rw [Finset.sum_coe_sort S_v (fun e => arrow (k := R) e.2 * ghost e.2)]
  rw [hsum_dir, hsum_via]
  have hsplit : (Finset.univ : Finset (Σ u : V, a.1 ⟶ u)) = S_dir ∪ S_v := by
    ext e
    simp only [S_dir, S_v, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact ne_or_eq e.1 v
  have hdisj : Disjoint S_dir S_v := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_filter.1 he1).2 (Finset.mem_filter.1 he2).2
  rw [← Finset.sum_union hdisj, ← hsplit]
  have ha_nonempty : Nonempty (Σ u : V, a.1 ⟶ u) := by
    obtain ⟨⟨b, arr⟩⟩ := ((@Quiver.isRegularVertex_iff_nonempty_star (VanishedVertex V v)
      (vanishVertexQuiver v) a).1 ha).1
    cases arr with
    | direct e => exact ⟨⟨b.1, e⟩⟩
    | via e₁ _ => exact ⟨⟨v, e₁⟩⟩
  exact rowFiniteCK2 a.1 ha_nonempty

/-- Canonical embedding `L_R(G_v) →ₙₐ[R] L_R(G)` sending a vertex `a ≠ v` to `a`, a direct edge
`e` to `e`, and a two-step edge `(e₁, e₂)` to `e₁ e₂`. -/
noncomputable def vanishVertexEmbedAlgHom (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] [∀ x : V, Finite (Σ u : V, x ⟶ u)]
    {v : V} (hno_loop : IsEmpty (v ⟶ v))
    (hv_nonempty : Nonempty (Σ u : V, v ⟶ u)) :
    @Quiver.RowFiniteLeavittPathAlgebra R _ (VanishedVertex V v) (vanishVertexQuiver v) →ₙₐ[R]
      Quiver.RowFiniteLeavittPathAlgebra R V := by
  classical
  exact @Quiver.RowFiniteLeavittPathAlgebra.lift R _ (VanishedVertex V v) (vanishVertexQuiver v)
    (Quiver.RowFiniteLeavittPathAlgebra R V) _ _ _ _
    (vp := fun a => vertex a.1)
    (ep := vanishVertexEp R v)
    (gp := vanishVertexGp R v)
    (h_idem := fun _ => vertex_mul_self _)
    (h_orth := fun _ _ h => vertex_mul_vertex_of_ne (fun hab => h (Subtype.ext hab)))
    (h_ve := fun {a b} f => by
      cases f with
      | direct e => exact vertex_mul_arrow e
      | via e₁ e₂ => rw [vanishVertexEp, ← mul_assoc, vertex_mul_arrow])
    (h_ev := fun {a b} f => by
      cases f with
      | direct e => exact arrow_mul_vertex e
      | via e₁ e₂ => rw [vanishVertexEp, mul_assoc, arrow_mul_vertex])
    (h_vg := fun {a b} f => by
      cases f with
      | direct e => exact vertex_mul_ghost e
      | via e₁ e₂ => rw [vanishVertexGp, ← mul_assoc, vertex_mul_ghost])
    (h_gv := fun {a b} f => by
      cases f with
      | direct e => exact ghost_mul_vertex e
      | via e₁ e₂ => rw [vanishVertexGp, mul_assoc, ghost_mul_vertex])
    (h_ck1_diag := fun {a b} f => by
      cases f with
      | direct e => exact rowFiniteCK1_self e
      | via e₁ e₂ =>
        rw [vanishVertexEp, vanishVertexGp]
        calc
          (ghost (k := R) e₂ * ghost e₁) * (arrow e₁ * arrow e₂)
            = ghost e₂ * (ghost e₁ * arrow e₁) * arrow e₂ := by simp only [mul_assoc]
          _ = ghost e₂ * vertex v * arrow e₂ := by rw [rowFiniteCK1_self]
          _ = ghost e₂ * arrow e₂ := by rw [ghost_mul_vertex]
          _ = vertex b.1 := rowFiniteCK1_self e₂)
    (h_ck1_off := fun a x y hxy => by
      rcases x with ⟨bx, arrx⟩
      rcases y with ⟨by_, arry⟩
      cases arrx with
      | direct ex =>
        cases arry with
        | direct ey =>
          refine rowFiniteCK1_of_ne (a := a.1) (x := ⟨bx.1, ex⟩) (y := ⟨by_.1, ey⟩) ?_
          intro h
          apply hxy
          injection h with hb he
          have hbx : bx = by_ := Subtype.ext hb
          subst hbx
          cases he
          rfl
        | via ey₁ ey₂ =>
          rw [vanishVertexEp, vanishVertexGp]
          have hne : (⟨bx.1, ex⟩ : Σ u : V, a.1 ⟶ u) ≠ ⟨v, ey₁⟩ := by
            intro h
            injection h with hb _
            exact bx.2 hb
          calc
            ghost (k := R) ex * (arrow ey₁ * arrow ey₂)
              = (ghost ex * arrow ey₁) * arrow ey₂ := (mul_assoc _ _ _).symm
            _ = 0 := by rw [rowFiniteCK1_of_ne hne, zero_mul]
      | via ex₁ ex₂ =>
        cases arry with
        | direct ey =>
          rw [vanishVertexEp, vanishVertexGp]
          have hne : (⟨v, ex₁⟩ : Σ u : V, a.1 ⟶ u) ≠ ⟨by_.1, ey⟩ := by
            intro h
            injection h with hb _
            exact by_.2 hb.symm
          calc
            (ghost (k := R) ex₂ * ghost ex₁) * arrow ey
              = ghost ex₂ * (ghost ex₁ * arrow ey) := mul_assoc _ _ _
            _ = 0 := by rw [rowFiniteCK1_of_ne hne, mul_zero]
        | via ey₁ ey₂ =>
          rw [vanishVertexEp, vanishVertexGp]
          by_cases h1 : (⟨v, ex₁⟩ : Σ u : V, a.1 ⟶ u) = ⟨v, ey₁⟩
          · injection h1 with _ he₁
            cases he₁
            have h2 : (⟨bx.1, ex₂⟩ : Σ u : V, v ⟶ u) ≠ ⟨by_.1, ey₂⟩ := by
              intro h
              apply hxy
              injection h with hb he₂
              have hbx : bx = by_ := Subtype.ext hb
              subst hbx
              cases he₂
              rfl
            calc
              (ghost (k := R) ex₂ * ghost ex₁) * (arrow ex₁ * arrow ey₂)
                = ghost ex₂ * (ghost ex₁ * arrow ex₁) * arrow ey₂ := by simp only [mul_assoc]
              _ = ghost ex₂ * vertex v * arrow ey₂ := by rw [rowFiniteCK1_self]
              _ = ghost ex₂ * arrow ey₂ := by rw [ghost_mul_vertex]
              _ = 0 := rowFiniteCK1_of_ne h2
          · calc
              (ghost (k := R) ex₂ * ghost ex₁) * (arrow ey₁ * arrow ey₂)
                = ghost ex₂ * (ghost ex₁ * arrow ey₁) * arrow ey₂ := by simp only [mul_assoc]
              _ = 0 := by rw [rowFiniteCK1_of_ne h1, mul_zero, zero_mul])
    (h_ck2 := vanishVertexEmbedAlgHom_ck2 R hno_loop hv_nonempty)

private theorem vanishVertexEmbedAlgHom_vertex (R : Type w) [CommRing R] {V : Type u}
    [Quiver.{v} V] [∀ x : V, Finite (Σ u : V, x ⟶ u)] {v : V} (hno_loop : IsEmpty (v ⟶ v))
    (hv_nonempty : Nonempty (Σ u : V, v ⟶ u)) (a : VanishedVertex V v) :
    vanishVertexEmbedAlgHom R hno_loop hv_nonempty
      (@vertex R _ (VanishedVertex V v) (vanishVertexQuiver v) a) = vertex a.1 := by
  dsimp only [vanishVertexEmbedAlgHom]
  apply @Quiver.RowFiniteLeavittPathAlgebra.lift_vertex R _ (VanishedVertex V v)
    (vanishVertexQuiver v)

private theorem vanishVertexEmbedAlgHom_arrow (R : Type w) [CommRing R] {V : Type u}
    [Quiver.{v} V] [∀ x : V, Finite (Σ u : V, x ⟶ u)] {v : V} (hno_loop : IsEmpty (v ⟶ v))
    (hv_nonempty : Nonempty (Σ u : V, v ⟶ u)) {a b : VanishedVertex V v}
    (f : @Quiver.Hom (VanishedVertex V v) (vanishVertexQuiver v) a b) :
    vanishVertexEmbedAlgHom R hno_loop hv_nonempty
      (@arrow R _ (VanishedVertex V v) (vanishVertexQuiver v) a b f) = vanishVertexEp R v f := by
  dsimp only [vanishVertexEmbedAlgHom]
  apply @Quiver.RowFiniteLeavittPathAlgebra.lift_arrow R _ (VanishedVertex V v)
    (vanishVertexQuiver v)

private theorem vanishVertexEmbedAlgHom_ghost (R : Type w) [CommRing R] {V : Type u}
    [Quiver.{v} V] [∀ x : V, Finite (Σ u : V, x ⟶ u)] {v : V} (hno_loop : IsEmpty (v ⟶ v))
    (hv_nonempty : Nonempty (Σ u : V, v ⟶ u)) {a b : VanishedVertex V v}
    (f : @Quiver.Hom (VanishedVertex V v) (vanishVertexQuiver v) a b) :
    vanishVertexEmbedAlgHom R hno_loop hv_nonempty
      (@ghost R _ (VanishedVertex V v) (vanishVertexQuiver v) a b f) = vanishVertexGp R v f := by
  dsimp only [vanishVertexEmbedAlgHom]
  apply @Quiver.RowFiniteLeavittPathAlgebra.lift_ghost R _ (VanishedVertex V v)
    (vanishVertexQuiver v)

/-- Expand a path in `G_v` into the corresponding path in `G` (Gorazd, proof of Lemma 11). -/
@[expose]
def expandVanishedPath {V : Type u} [Quiver.{v} V] {v : V}
    {a b : VanishedVertex V v} (p : @Quiver.Path _ (vanishVertexQuiver v) a b) :
    Quiver.Path a.1 b.1 :=
  @Quiver.Path.rec (VanishedVertex V v) (vanishVertexQuiver v) a
    (fun b _ => Quiver.Path a.1 b.1)
    Quiver.Path.nil
    (fun {_ _} _ f ih => match f with
      | VanishedArrow.direct e => ih.cons e
      | VanishedArrow.via e₁ e₂ => (ih.cons e₁).cons e₂)
    b p

@[simp]
theorem expandVanishedPath_nil {V : Type u} [Quiver.{v} V] {v : V} (a : VanishedVertex V v) :
    expandVanishedPath (v := v)
      (@Quiver.Path.nil _ (vanishVertexQuiver v) a) = Quiver.Path.nil :=
  rfl

@[simp]
theorem expandVanishedPath_cons_direct {V : Type u} [Quiver.{v} V] {v : V}
    {a b c : VanishedVertex V v}
    (p : @Quiver.Path _ (vanishVertexQuiver v) a b) (e : b.1 ⟶ c.1) :
    expandVanishedPath (v := v)
      (@Quiver.Path.cons _ (vanishVertexQuiver v) _ _ _ p (VanishedArrow.direct e)) =
      (expandVanishedPath p).cons e :=
  rfl

@[simp]
theorem expandVanishedPath_cons_via {V : Type u} [Quiver.{v} V] {v : V}
    {a b c : VanishedVertex V v} (p : @Quiver.Path _ (vanishVertexQuiver v) a b)
    (e₁ : b.1 ⟶ v) (e₂ : v ⟶ c.1) :
    expandVanishedPath (v := v)
      (@Quiver.Path.cons _ (vanishVertexQuiver v) _ _ _ p (VanishedArrow.via e₁ e₂)) =
      ((expandVanishedPath p).cons e₁).cons e₂ :=
  rfl

theorem expandVanishedPath_comp {V : Type u} [Quiver.{v} V] {v : V}
    {a b c : VanishedVertex V v} (p : @Quiver.Path _ (vanishVertexQuiver v) a b)
    (q : @Quiver.Path _ (vanishVertexQuiver v) b c) :
    expandVanishedPath (v := v) (@Quiver.Path.comp _ (vanishVertexQuiver v) _ _ _ p q) =
      (expandVanishedPath p).comp (expandVanishedPath q) := by
  induction q with
  | nil => rfl
  | cons q' f ih =>
    cases f with
    | direct e =>
      rw [@Quiver.Path.comp_cons _ (vanishVertexQuiver v), expandVanishedPath_cons_direct, ih,
        expandVanishedPath_cons_direct, Quiver.Path.comp_cons]
    | via e₁ e₂ =>
      rw [@Quiver.Path.comp_cons _ (vanishVertexQuiver v), expandVanishedPath_cons_via, ih,
        expandVanishedPath_cons_via, Quiver.Path.comp_cons, Quiver.Path.comp_cons]

theorem expandVanishedPath_length_ge {V : Type u} [Quiver.{v} V] {v : V}
    {a b : VanishedVertex V v} (p : @Quiver.Path _ (vanishVertexQuiver v) a b) :
    @Quiver.Path.length _ (vanishVertexQuiver v) a b p ≤
      (expandVanishedPath (v := v) p).length := by
  induction p with
  | nil => simp
  | cons q f ih =>
    cases f with
    | direct _ =>
      rw [@Quiver.Path.length_cons _ (vanishVertexQuiver v), expandVanishedPath_cons_direct,
        Quiver.Path.length_cons]
      omega
    | via _ _ =>
      rw [@Quiver.Path.length_cons _ (vanishVertexQuiver v), expandVanishedPath_cons_via,
        Quiver.Path.length_cons, Quiver.Path.length_cons]
      omega

private theorem path_cons_inj {V : Type u} [Quiver.{v} V] {x y₁ y₂ z : V}
    {p₁ : Quiver.Path x y₁} {e₁ : y₁ ⟶ z}
    {p₂ : Quiver.Path x y₂} {e₂ : y₂ ⟶ z}
    (h : p₁.cons e₁ = p₂.cons e₂) :
    y₁ = y₂ := by
  cases h
  rfl

private theorem path_cons_inj_eq {V : Type u} [Quiver.{v} V] {x y z : V}
    {p₁ p₂ : Quiver.Path x y} {e₁ e₂ : y ⟶ z}
    (h : p₁.cons e₁ = p₂.cons e₂) :
    p₁ = p₂ ∧ e₁ = e₂ := by
  cases h
  exact ⟨rfl, rfl⟩

/-- Path expansion `p ↦ p_v⁻¹` is injective when `v` has no self-loops (`IsEmpty (v ⟶ v)`). -/
theorem expandVanishedPath_injective {V : Type u} [Quiver.{v} V] {v : V}
    (_hno_loop : IsEmpty (v ⟶ v)) {a b : VanishedVertex V v} :
    Function.Injective (expandVanishedPath (v := v) (a := a) (b := b)) := by
  intro p₁
  induction p₁ with
  | nil =>
    intro p₂ h
    cases p₂ with
    | nil => rfl
    | cons q₂ f₂ =>
      have hlen := congrArg Quiver.Path.length h
      have hge := expandVanishedPath_length_ge
        (@Quiver.Path.cons _ (vanishVertexQuiver v) _ _ _ q₂ f₂)
      rw [expandVanishedPath_nil, Quiver.Path.length_nil] at hlen
      rw [@Quiver.Path.length_cons _ (vanishVertexQuiver v)] at hge
      omega
  | @cons b₁ c p₁ f₁ ih =>
    intro p₂ h
    cases p₂ with
    | nil =>
      have hlen := congrArg Quiver.Path.length h
      have hge := expandVanishedPath_length_ge
        (@Quiver.Path.cons _ (vanishVertexQuiver v) _ _ _ p₁ f₁)
      rw [expandVanishedPath_nil, Quiver.Path.length_nil] at hlen
      rw [@Quiver.Path.length_cons _ (vanishVertexQuiver v)] at hge
      omega
    | @cons b₂ _ p₂ f₂ =>
      cases f₁ with
      | direct e₁ =>
        cases f₂ with
        | direct e₂ =>
          simp only [expandVanishedPath_cons_direct] at h
          have hb : b₁ = b₂ := Subtype.ext (path_cons_inj h)
          subst hb
          obtain ⟨hp, he⟩ := path_cons_inj_eq h
          subst he
          rw [ih hp]
        | via e₂₁ e₂₂ =>
          simp only [expandVanishedPath_cons_direct, expandVanishedPath_cons_via] at h
          exact False.elim (b₁.2 (path_cons_inj h))
      | via e₁₁ e₁₂ =>
        cases f₂ with
        | direct e₂ =>
          simp only [expandVanishedPath_cons_via, expandVanishedPath_cons_direct] at h
          exact False.elim (b₂.2 (path_cons_inj h).symm)
        | via e₂₁ e₂₂ =>
          simp only [expandVanishedPath_cons_via] at h
          obtain ⟨h', he₂⟩ := path_cons_inj_eq h
          subst he₂
          have hb : b₁ = b₂ := Subtype.ext (path_cons_inj h')
          subst hb
          obtain ⟨hp, he₁⟩ := path_cons_inj_eq h'
          subst he₁
          rw [ih hp]

/-- Every path in `G` between vertices `x, y ≠ v` arises by expanding a unique path in `G_v`. -/
theorem exists_expandVanishedPath_eq {V : Type u} [Quiver.{v} V] {v : V}
    (hno_loop : IsEmpty (v ⟶ v)) {x y : V} (hx : x ≠ v) (hy : y ≠ v)
    (p : Quiver.Path x y) :
    ∃ q : @Quiver.Path _ (vanishVertexQuiver v) ⟨x, hx⟩ ⟨y, hy⟩,
      expandVanishedPath q = p := by
  obtain ⟨n, hn⟩ : ∃ n, p.length = n := ⟨p.length, rfl⟩
  induction n using Nat.strong_induction_on generalizing x y p with
  | ind n ih =>
    cases p with
    | nil =>
      exact ⟨@Quiver.Path.nil _ (vanishVertexQuiver v) ⟨x, hx⟩, by rw [expandVanishedPath_nil]⟩
    | @cons u _ p' e =>
      by_cases huv : u = v
      · subst u
        cases p' with
        | nil => exact False.elim (hx rfl)
        | @cons w _ p'' e₁ =>
          have hwv : w ≠ v := fun h => hno_loop.elim (h ▸ e₁)
          have hlen : p''.length < n := by
            simp only [Quiver.Path.length_cons] at hn
            omega
          obtain ⟨q'', hq''⟩ := ih p''.length hlen hx hwv p'' rfl
          exact ⟨@Quiver.Path.cons _ (vanishVertexQuiver v) _ _ _ q''
            (VanishedArrow.via e₁ e), by simp [hq'']⟩
      · have hlen : p'.length < n := by
          simp only [Quiver.Path.length_cons] at hn
          omega
        obtain ⟨q', hq'⟩ := ih p'.length hlen hx huv p' rfl
        exact ⟨@Quiver.Path.cons _ (vanishVertexQuiver v) _ _ _ q'
          (VanishedArrow.direct e), by simp [hq']⟩

theorem vanishVertexEmbedAlgHom_realPath (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] [∀ x : V, Finite (Σ u : V, x ⟶ u)]
    {v : V} (hno_loop : IsEmpty (v ⟶ v)) (hv_nonempty : Nonempty (Σ u : V, v ⟶ u))
    {a b : VanishedVertex V v} (p : @Quiver.Path _ (vanishVertexQuiver v) a b) :
    vanishVertexEmbedAlgHom R hno_loop hv_nonempty
        (@realPath R _ (VanishedVertex V v) (vanishVertexQuiver v) a b p) =
      realPath (expandVanishedPath p) := by
  induction p with
  | nil =>
    rw [@realPath_nil R _ (VanishedVertex V v) (vanishVertexQuiver v) a,
      vanishVertexEmbedAlgHom_vertex, expandVanishedPath_nil, realPath_nil]
  | cons p' f ih =>
    rw [@realPath_cons R _ (VanishedVertex V v) (vanishVertexQuiver v) _ _ _ p' f,
      map_mul, ih, vanishVertexEmbedAlgHom_arrow]
    cases f with
    | direct e =>
      rw [vanishVertexEp, expandVanishedPath_cons_direct, realPath_cons]
    | via e₁ e₂ =>
      rw [vanishVertexEp, expandVanishedPath_cons_via, realPath_cons, realPath_cons, mul_assoc]

theorem vanishVertexEmbedAlgHom_ghostPath (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] [∀ x : V, Finite (Σ u : V, x ⟶ u)]
    {v : V} (hno_loop : IsEmpty (v ⟶ v)) (hv_nonempty : Nonempty (Σ u : V, v ⟶ u))
    {a b : VanishedVertex V v} (p : @Quiver.Path _ (vanishVertexQuiver v) a b) :
    vanishVertexEmbedAlgHom R hno_loop hv_nonempty
        (@ghostPath R _ (VanishedVertex V v) (vanishVertexQuiver v) a b p) =
      ghostPath (expandVanishedPath p) := by
  induction p with
  | nil =>
    rw [@ghostPath_nil R _ (VanishedVertex V v) (vanishVertexQuiver v) a,
      vanishVertexEmbedAlgHom_vertex, expandVanishedPath_nil, ghostPath_nil]
  | cons p' f ih =>
    rw [@ghostPath_cons R _ (VanishedVertex V v) (vanishVertexQuiver v) _ _ _ p' f,
      map_mul, ih, vanishVertexEmbedAlgHom_ghost]
    cases f with
    | direct e =>
      rw [vanishVertexGp, expandVanishedPath_cons_direct, ghostPath_cons]
    | via e₁ e₂ =>
      rw [vanishVertexGp, expandVanishedPath_cons_via, ghostPath_cons, ghostPath_cons, mul_assoc]

private theorem vanishVertexEmbedAlgHom_invol (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] [∀ x : V, Finite (Σ u : V, x ⟶ u)]
    {v : V} (hno_loop : IsEmpty (v ⟶ v)) (hv_nonempty : Nonempty (Σ u : V, v ⟶ u))
    (x : @Quiver.RowFiniteLeavittPathAlgebra R _ (VanishedVertex V v) (vanishVertexQuiver v)) :
    vanishVertexEmbedAlgHom R hno_loop hv_nonempty
        (@invol R _ (VanishedVertex V v) (vanishVertexQuiver v) x) =
      invol R V (vanishVertexEmbedAlgHom R hno_loop hv_nonempty x) := by
  let ι := vanishVertexEmbedAlgHom R hno_loop hv_nonempty
  let lhsHom :
      @Quiver.RowFiniteLeavittPathAlgebra R _ (VanishedVertex V v) (vanishVertexQuiver v) →ₙₐ[R]
        (Quiver.RowFiniteLeavittPathAlgebra R V)ᵐᵒᵖ :=
    { toFun := fun z =>
        MulOpposite.op (ι (@invol R _ (VanishedVertex V v) (vanishVertexQuiver v) z))
      map_smul' := fun c z => by
        rw [map_smul, map_smul, MulOpposite.op_smul]; rfl
      map_zero' := by simp
      map_add' := fun z₁ z₂ => by
        rw [map_add, map_add, MulOpposite.op_add]
      map_mul' := fun z₁ z₂ => by
        rw [@invol_mul R _ (VanishedVertex V v) (vanishVertexQuiver v), map_mul,
          MulOpposite.op_mul] }
  let rhsHom :
      @Quiver.RowFiniteLeavittPathAlgebra R _ (VanishedVertex V v) (vanishVertexQuiver v) →ₙₐ[R]
        (Quiver.RowFiniteLeavittPathAlgebra R V)ᵐᵒᵖ :=
    { toFun := fun z => MulOpposite.op (invol R V (ι z))
      map_smul' := fun c z => by
        rw [map_smul, map_smul, MulOpposite.op_smul]; rfl
      map_zero' := by simp
      map_add' := fun z₁ z₂ => by
        rw [map_add, map_add, MulOpposite.op_add]
      map_mul' := fun z₁ z₂ => by
        rw [map_mul, invol_mul, MulOpposite.op_mul] }
  have heq : lhsHom = rhsHom := by
    apply @hom_ext R _ (VanishedVertex V v) (vanishVertexQuiver v) _ _ _
    · intro a
      apply MulOpposite.unop_injective
      change ι (@invol R _ (VanishedVertex V v) (vanishVertexQuiver v)
          (@vertex R _ (VanishedVertex V v) (vanishVertexQuiver v) a)) =
        invol R V (ι (@vertex R _ (VanishedVertex V v) (vanishVertexQuiver v) a))
      rw [@invol_vertex R _ (VanishedVertex V v) (vanishVertexQuiver v),
        vanishVertexEmbedAlgHom_vertex, invol_vertex]
    · intro a b f
      apply MulOpposite.unop_injective
      change ι (@invol R _ (VanishedVertex V v) (vanishVertexQuiver v)
          (@arrow R _ (VanishedVertex V v) (vanishVertexQuiver v) a b f)) =
        invol R V (ι (@arrow R _ (VanishedVertex V v) (vanishVertexQuiver v) a b f))
      rw [@invol_arrow R _ (VanishedVertex V v) (vanishVertexQuiver v),
        vanishVertexEmbedAlgHom_ghost, vanishVertexEmbedAlgHom_arrow]
      cases f with
      | direct e => exact (invol_arrow R V e).symm
      | via e₁ e₂ =>
        dsimp only [vanishVertexGp, vanishVertexEp]
        rw [invol_mul, invol_arrow, invol_arrow]
    · intro a b f
      apply MulOpposite.unop_injective
      change ι (@invol R _ (VanishedVertex V v) (vanishVertexQuiver v)
          (@ghost R _ (VanishedVertex V v) (vanishVertexQuiver v) a b f)) =
        invol R V (ι (@ghost R _ (VanishedVertex V v) (vanishVertexQuiver v) a b f))
      rw [@invol_ghost R _ (VanishedVertex V v) (vanishVertexQuiver v),
        vanishVertexEmbedAlgHom_arrow, vanishVertexEmbedAlgHom_ghost]
      cases f with
      | direct e => exact (invol_ghost R V e).symm
      | via e₁ e₂ =>
        dsimp only [vanishVertexEp, vanishVertexGp]
        rw [invol_mul, invol_ghost, invol_ghost]
  exact congrArg MulOpposite.unop (DFunLike.congr_fun heq x)

private noncomputable def vanishVertexPsi (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] [∀ x : V, Finite (Σ u : V, x ⟶ u)] (r : V)
    {v : V} (hrv : r ≠ v) (hno_loop : IsEmpty (v ⟶ v))
    (hv_nonempty : Nonempty (Σ u : V, v ⟶ u)) :
    @RootedLeavittPathAlgebra R _ (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩ →⋆ₐ[R]
      RootedLeavittPathAlgebra R V r :=
  let ι := vanishVertexEmbedAlgHom R hno_loop hv_nonempty
  have hmem : ∀ {x : @Quiver.RowFiniteLeavittPathAlgebra R _
      (VanishedVertex V v) (vanishVertexQuiver v)},
      x ∈ @rootedLeavittSubalgebra R _ (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩ →
      ι x ∈ rootedLeavittSubalgebra R V r := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [← vanishVertexEmbedAlgHom_vertex R hno_loop hv_nonempty ⟨r, hrv⟩, ← map_mul, hx.1]
    · rw [← vanishVertexEmbedAlgHom_vertex R hno_loop hv_nonempty ⟨r, hrv⟩, ← map_mul, hx.2]
  { toFun := fun x => ⟨ι x.1, hmem x.2⟩
    map_one' := Subtype.ext (by
      have h1 := @RootedLeavittPathAlgebra.val_one R _ (VanishedVertex V v)
        (vanishVertexQuiver v) ⟨r, hrv⟩
      change ι (1 : @RootedLeavittPathAlgebra R _ (VanishedVertex V v)
        (vanishVertexQuiver v) ⟨r, hrv⟩).1 = (1 : RootedLeavittPathAlgebra R V r).1
      rw [h1, vanishVertexEmbedAlgHom_vertex, RootedLeavittPathAlgebra.val_one])
    map_mul' := fun x₁ x₂ => Subtype.ext (map_mul ι x₁.1 x₂.1)
    map_zero' := Subtype.ext (map_zero ι)
    map_add' := fun x₁ x₂ => Subtype.ext (map_add ι x₁.1 x₂.1)
    commutes' := fun c => Subtype.ext (by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      have hL : (c • (1 : @RootedLeavittPathAlgebra R _ (VanishedVertex V v)
          (vanishVertexQuiver v) ⟨r, hrv⟩)).1 =
          c • @vertex R _ (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩ := by
        rw [@RootedLeavittPathAlgebra.val_smul R _ (VanishedVertex V v)
            (vanishVertexQuiver v) ⟨r, hrv⟩,
          @RootedLeavittPathAlgebra.val_one R _ (VanishedVertex V v)
            (vanishVertexQuiver v) ⟨r, hrv⟩]
      have hR : (c • (1 : RootedLeavittPathAlgebra R V r)).1 = c • vertex r := by
        rw [RootedLeavittPathAlgebra.val_smul, RootedLeavittPathAlgebra.val_one]
      change ι (c • (1 : @RootedLeavittPathAlgebra R _ (VanishedVertex V v)
        (vanishVertexQuiver v) ⟨r, hrv⟩)).1 = (c • (1 : RootedLeavittPathAlgebra R V r)).1
      rw [hL, hR, map_smul, vanishVertexEmbedAlgHom_vertex])
    map_star' := fun x => Subtype.ext (by
      have h1 : (@Star.star (@RootedLeavittPathAlgebra R _ (VanishedVertex V v)
            (vanishVertexQuiver v) ⟨r, hrv⟩) _ x).1 =
          @invol R _ (VanishedVertex V v) (vanishVertexQuiver v) x.1 :=
        @RootedLeavittPathAlgebra.val_star R _ (VanishedVertex V v)
          (vanishVertexQuiver v) ⟨r, hrv⟩ x
      have h2 : (@Star.star (RootedLeavittPathAlgebra R V r) _
            ⟨ι x.1, hmem x.2⟩).1 = invol R V (ι x.1) :=
        RootedLeavittPathAlgebra.val_star (⟨ι x.1, hmem x.2⟩ : RootedLeavittPathAlgebra R V r)
      exact (congrArg ι h1).trans
        ((vanishVertexEmbedAlgHom_invol R hno_loop hv_nonempty x.1).trans h2.symm)) }

private theorem vanishVertexPsi_pair (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] [∀ x : V, Finite (Σ u : V, x ⟶ u)] (r : V)
    {v : V} (hrv : r ≠ v) (hno_loop : IsEmpty (v ⟶ v))
    (hv_nonempty : Nonempty (Σ u : V, v ⟶ u))
    (m : @RootedPath (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩)
    (n : @Quiver.Path (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩
      (@RootedPath.terminus _ (vanishVertexQuiver v) _ m)) :
    vanishVertexPsi R r hrv hno_loop hv_nonempty
        (@rootedPathPair R _ (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩ m n) =
      rootedPathPair ⟨(@RootedPath.terminus _ (vanishVertexQuiver v) _ m).1,
        expandVanishedPath (@RootedPath.path _ (vanishVertexQuiver v) _ m)⟩
        (expandVanishedPath n) := by
  rcases m with ⟨w, p⟩
  let q : @Quiver.Path _ (vanishVertexQuiver v) ⟨r, hrv⟩ w := n
  apply Subtype.ext
  change vanishVertexEmbedAlgHom R hno_loop hv_nonempty
      ((@realPath R _ (VanishedVertex V v) (vanishVertexQuiver v) _ _ p) *
       (@ghostPath R _ (VanishedVertex V v) (vanishVertexQuiver v) _ _ q)) =
    realPath (expandVanishedPath p) * ghostPath (expandVanishedPath q)
  rw [map_mul, vanishVertexEmbedAlgHom_realPath, vanishVertexEmbedAlgHom_ghostPath]

private theorem vanishVertexPsi_injective (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] [∀ x : V, Finite (Σ u : V, x ⟶ u)] (r : V)
    {v : V} (hrv : r ≠ v) (hno_loop : IsEmpty (v ⟶ v))
    (hv_nonempty : Nonempty (Σ u : V, v ⟶ u)) :
    Function.Injective (vanishVertexPsi R r hrv hno_loop hv_nonempty) := by
  classical
  let ψ := vanishVertexPsi R r hrv hno_loop hv_nonempty
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n₀, k, m, n, rfl⟩ := @exists_finset_rootedPathPair_eq R _ (VanishedVertex V v)
    (vanishVertexQuiver v) ⟨r, hrv⟩ x
  obtain ⟨B, href⟩ := @MaximalBasis.exists_refining (VanishedVertex V v) (vanishVertexQuiver v)
    ⟨r, hrv⟩ (finite_vanishVertexStar v) (Finset.univ.image m)
  let pathsB : Finset (@RootedPath (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩) :=
    @MaximalBasis.paths (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩ B
  have href' : ∀ i ∈ (Finset.univ : Finset (Fin n₀)), ∃ b ∈ pathsB,
      @IsPrefix (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩ (m i) b :=
    fun i _ => href (m i) (Finset.mem_image_of_mem m (Finset.mem_univ i))
  have hspan := @mem_span_rootedPathPair_left_of_refines R _ (VanishedVertex V v)
    (vanishVertexQuiver v) (finite_vanishVertexStar v) ⟨r, hrv⟩ (Fin n₀) Finset.univ k m n B href'
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hspan
  obtain ⟨c, hc⟩ := hspan
  rw [← hc] at hx ⊢
  rw [Finsupp.sum, map_sum] at hx
  have hterm : ∀ z ∈ c.support,
      ψ (c z • @rootedPathPair R _ (VanishedVertex V v) (vanishVertexQuiver v)
        ⟨r, hrv⟩ z.1.1 z.2) =
      c z • rootedPathPair (R := R)
        ⟨(@RootedPath.terminus _ (vanishVertexQuiver v) _ z.1.1).1,
          expandVanishedPath (@RootedPath.path _ (vanishVertexQuiver v) _ z.1.1)⟩
        (expandVanishedPath z.2) := by
    intro z _
    rw [map_smul, vanishVertexPsi_pair]
  rw [Finset.sum_congr rfl hterm] at hx
  let B' : Finset (RootedPath V r) :=
    pathsB.image (fun b => ⟨b.1.1, expandVanishedPath b.2⟩)
  have hind_B : IsIndependent (B' : Set (RootedPath V r)) := by
    rw [isIndependent_iff]
    intro d₁ d₂ hd₁ hd₂ hpre
    rw [Finset.mem_coe, Finset.mem_image] at hd₁ hd₂
    obtain ⟨b₁, hb₁, rfl⟩ := hd₁
    obtain ⟨b₂, hb₂, rfl⟩ := hd₂
    rw [isPrefix_iff] at hpre
    obtain ⟨t, ht⟩ := hpre
    let t₀ : Quiver.Path b₁.1.1 b₂.1.1 := t
    change (⟨b₂.1.1, expandVanishedPath b₂.2⟩ : RootedPath V r) =
      ⟨b₂.1.1, (expandVanishedPath b₁.2).comp t₀⟩ at ht
    injection ht with _ hpath
    obtain ⟨t', ht'⟩ := exists_expandVanishedPath_eq hno_loop b₁.1.2 b₂.1.2 t₀
    rw [← ht', ← expandVanishedPath_comp] at hpath
    have hcomp := expandVanishedPath_injective hno_loop hpath
    have hpre_b : @IsPrefix (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩ b₁ b₂ :=
      (@IsPrefix.mk_iff (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩
        b₁.1 b₂.1 b₁.2 b₂.2).2 ⟨t', hcomp⟩
    have hb_eq : b₁ = b₂ :=
      (@isIndependent_iff (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩ _).1
        (@MaximalBasis.independent (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩ B)
        hb₁ hb₂ hpre_b
    rw [hb_eq]
  let emb' : (Σ b : pathsB,
      @Quiver.Path _ (vanishVertexQuiver v) ⟨r, hrv⟩
        (@RootedPath.terminus _ (vanishVertexQuiver v) _ b.1)) →
      Σ b : B', Quiver.Path r b.1.terminus :=
    fun z₀ => ⟨⟨⟨z₀.1.1.1.1, expandVanishedPath z₀.1.1.2⟩,
      Finset.mem_image_of_mem _ z₀.1.2⟩, expandVanishedPath z₀.2⟩
  have hemb'_inj : Function.Injective emb' := by
    rintro ⟨⟨⟨t₁, q₁⟩, hb₁⟩, p₁⟩ ⟨⟨⟨t₂, q₂⟩, hb₂⟩, p₂⟩ h
    dsimp only [emb'] at h
    injection h with hd hp'
    have hdt : (⟨t₁.1, expandVanishedPath q₁⟩ : RootedPath V r) =
        ⟨t₂.1, expandVanishedPath q₂⟩ := congrArg Subtype.val hd
    have ht12 : t₁.1 = t₂.1 := congrArg RootedPath.terminus hdt
    have ht : t₁ = t₂ := Subtype.ext ht12
    subst ht
    have hq : expandVanishedPath q₁ = expandVanishedPath q₂ := by
      injection hdt
    obtain rfl := expandVanishedPath_injective hno_loop hq
    obtain rfl := expandVanishedPath_injective hno_loop (eq_of_heq hp')
    rfl
  have hlin := Fintype.linearIndependent_iff.1
    ((linearIndependent_rootedPathPair_left_of_isIndependent R B' hind_B).comp
      (fun z : c.support => emb' z.1)
      (fun z₁ z₂ h => Subtype.ext (hemb'_inj h)))
  have hsum_c : (∑ z : c.support,
      c z.1 • rootedPathPair (R := R) (emb' z.1).1.1 (emb' z.1).2) = 0 := by
    rw [Finset.sum_coe_sort c.support
      (fun z => c z • rootedPathPair (R := R) (emb' z).1.1 (emb' z).2)]
    exact hx
  have hcoeff := hlin (fun z => c z.1) hsum_c
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun z hz => by rw [hcoeff ⟨z, hz⟩, zero_smul]

private theorem rootedPathPair_eq_of_paths {R : Type w} [CommRing R] {V : Type u}
    [Quiver.{v} V] {r w : V} {p₁ p₂ : Quiver.Path r w} {q₁ q₂ : Quiver.Path r w}
    (hp : p₁ = p₂) (hq : q₁ = q₂) :
    rootedPathPair (R := R) ⟨w, p₁⟩ q₁ = rootedPathPair ⟨w, p₂⟩ q₂ := by
  subst hp
  subst hq
  rfl

private theorem val_rootedPathPair_cons {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V]
    {r v w : V} (p q : Quiver.Path r v) (e : v ⟶ w) :
    (rootedPathPair (R := R) ⟨w, p.cons e⟩ (q.cons e)).1 =
      realPath (k := R) p * (arrow e * ghost e) * ghostPath q := by
  have h1 : (rootedPathPair (R := R) ⟨w, p.cons e⟩ (q.cons e)).1 =
      realPath (k := R) (p.cons e) * ghostPath (q.cons e) :=
    val_rootedPathPair ⟨w, p.cons e⟩ (q.cons e)
  rw [h1]
  change realPath (k := R) (p.cons e) * ghostPath (q.cons e) =
    realPath (k := R) p * (arrow e * ghost e) * ghostPath q
  rw [realPath_cons, ghostPath_cons]
  simp only [mul_assoc]

private theorem sum_rootedPathPair_cons {R : Type w} [CommRing R]
    {V : Type u} [Quiver.{v} V] [∀ x : V, Finite (Σ u : V, x ⟶ u)]
    {r v : V} (hv_nonempty : Nonempty (Σ u : V, v ⟶ u))
    (p q : Quiver.Path r v) [Fintype (Σ w : V, v ⟶ w)] :
    (∑ e : Σ w : V, v ⟶ w,
      (rootedPathPair (R := R) ⟨e.1, p.cons e.2⟩ (q.cons e.2)).1) =
    (rootedPathPair (R := R) ⟨v, p⟩ q).1 := by
  have hck2 := rowFiniteCK2 (R := R) v hv_nonempty
  calc
    ∑ e : Σ w : V, v ⟶ w,
        (rootedPathPair (R := R) ⟨e.1, p.cons e.2⟩ (q.cons e.2)).1
      = ∑ e : Σ w : V, v ⟶ w,
          realPath (k := R) p * (arrow e.2 * ghost e.2) * ghostPath q :=
        Finset.sum_congr rfl fun e _ => val_rootedPathPair_cons p q e.2
    _ = realPath (k := R) p *
          (∑ e : Σ w : V, v ⟶ w, arrow e.2 * ghost e.2) * ghostPath q := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = realPath (k := R) p * vertex v * ghostPath q := by rw [hck2]
    _ = realPath (k := R) p * ghostPath q := by rw [realPath_mul_vertex]
    _ = (rootedPathPair (R := R) ⟨v, p⟩ q).1 := (val_rootedPathPair ⟨v, p⟩ q).symm

private theorem vanishVertexPsi_surjective (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] [∀ x : V, Finite (Σ u : V, x ⟶ u)] (r : V)
    {v : V} (hrv : r ≠ v) (hno_loop : IsEmpty (v ⟶ v))
    (hv_nonempty : Nonempty (Σ u : V, v ⟶ u)) :
    Function.Surjective (vanishVertexPsi R r hrv hno_loop hv_nonempty) := by
  classical
  let ψ := vanishVertexPsi R r hrv hno_loop hv_nonempty
  rintro ⟨y, hy⟩
  have hy' : y ∈ Submodule.span R
      (Set.range fun x : Σ p : RootedPath V r, Quiver.Path r p.terminus =>
        (rootedPathPair (R := R) x.1 x.2 : Quiver.RowFiniteLeavittPathAlgebra R V)) := by
    rw [rootedLeavittSubalgebra_eq_span]
    exact hy
  suffices h : ∃ x : @RootedLeavittPathAlgebra R _ (VanishedVertex V v)
      (vanishVertexQuiver v) ⟨r, hrv⟩, (ψ x).1 = y by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, Subtype.ext hx⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy'
  · rintro _ ⟨⟨⟨u, p⟩, q⟩, rfl⟩
    let q' : Quiver.Path r u := q
    change ∃ x : @RootedLeavittPathAlgebra R _ (VanishedVertex V v)
        (vanishVertexQuiver v) ⟨r, hrv⟩,
      (ψ x).1 = (rootedPathPair (R := R) ⟨u, p⟩ q').1
    by_cases huv : u = v
    · subst u
      let _ : Fintype (Σ w : V, v ⟶ w) := Fintype.ofFinite _
      have hex_edge : ∀ e : Σ w : V, v ⟶ w,
          ∃ x : @RootedLeavittPathAlgebra R _ (VanishedVertex V v)
            (vanishVertexQuiver v) ⟨r, hrv⟩,
            ψ x = rootedPathPair (R := R) ⟨e.1, p.cons e.2⟩ (q'.cons e.2) := by
        intro e
        have hev : e.1 ≠ v := fun h => hno_loop.elim (castArrowTarget h e.2)
        obtain ⟨p', hp'⟩ := exists_expandVanishedPath_eq hno_loop hrv hev (p.cons e.2)
        obtain ⟨q'', hq''⟩ := exists_expandVanishedPath_eq hno_loop hrv hev (q'.cons e.2)
        refine ⟨@rootedPathPair R _ (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩
          ⟨⟨e.1, hev⟩, p'⟩ q'', ?_⟩
        exact (vanishVertexPsi_pair R r hrv hno_loop hv_nonempty ⟨⟨e.1, hev⟩, p'⟩ q'').trans
          (rootedPathPair_eq_of_paths hp' hq'')
      choose xs hxs using hex_edge
      refine ⟨∑ e : Σ w : V, v ⟶ w, xs e, ?_⟩
      rw [map_sum, RootedLeavittPathAlgebra.val_sum]
      simp_rw [hxs]
      exact sum_rootedPathPair_cons hv_nonempty p q'
    · obtain ⟨p', hp'⟩ := exists_expandVanishedPath_eq hno_loop hrv huv p
      obtain ⟨q'', hq''⟩ := exists_expandVanishedPath_eq hno_loop hrv huv q'
      refine ⟨@rootedPathPair R _ (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩
        ⟨⟨u, huv⟩, p'⟩ q'', ?_⟩
      exact congrArg Subtype.val
        ((vanishVertexPsi_pair R r hrv hno_loop hv_nonempty ⟨⟨u, huv⟩, p'⟩ q'').trans
          (rootedPathPair_eq_of_paths hp' hq''))
  · exact ⟨0, by rw [map_zero, RootedLeavittPathAlgebra.val_zero]⟩
  · rintro z₁ z₂ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    exact ⟨x₁ + x₂, by rw [map_add, RootedLeavittPathAlgebra.val_add, hx₁, hx₂]⟩
  · rintro c z₁ _ ⟨x₁, hx₁⟩
    exact ⟨c • x₁, by rw [map_smul, RootedLeavittPathAlgebra.val_smul, hx₁]⟩

/-- **Lemma 11 (`ch4-lem11`)**: For any commutative ring `R`, any rooted graph `(G, r)`, and any
loop-free non-sink vertex `v ≠ r`, vanishing `v` induces a unital `*`-algebra isomorphism
`L_R(G, r) ≃⋆ₐ[R] L_R(G_v, r)`. -/
noncomputable def vanishVertexStarAlgEquiv (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] [∀ x : V, Finite (Σ u : V, x ⟶ u)] (r : V)
    {v : V} (hrv : r ≠ v) (hno_loop : IsEmpty (v ⟶ v))
    (hv_nonempty : Nonempty (Σ u : V, v ⟶ u)) :
    RootedLeavittPathAlgebra R V r ≃⋆ₐ[R]
      @RootedLeavittPathAlgebra R _ (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩ :=
  let ψ := vanishVertexPsi R r hrv hno_loop hv_nonempty
  let e := Equiv.ofBijective ψ
    ⟨vanishVertexPsi_injective R r hrv hno_loop hv_nonempty,
      vanishVertexPsi_surjective R r hrv hno_loop hv_nonempty⟩
  ({ toFun := e
     invFun := e.symm
     left_inv := e.left_inv
     right_inv := e.right_inv
     map_mul' := ψ.map_mul
     map_add' := ψ.map_add
     map_smul' := map_smul ψ
     map_star' := map_star ψ } :
    @RootedLeavittPathAlgebra R _ (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩ ≃⋆ₐ[R]
      RootedLeavittPathAlgebra R V r).symm

/-- **Theorem 2** (`arXiv:2504.01363`, line 742): For any sinkless rooted graph `(G, r)` and any
loop-free vertex `v ≠ r`, vanishing `v` preserves the Higman-Thompson group up to isomorphism:
`HT(T(G, r)) ≃* HT(T(G_v, r))`. -/
noncomputable def vanishVertexHTMulEquiv
    {V : Type u} [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)]
    [instNe : ∀ x : V, Nonempty (Σ u : V, x ⟶ u)] (r : V)
    {v : V} (hrv : r ≠ v) (hno_loop : IsEmpty (v ⟶ v)) :
    HigmanThompsonGroup V r ≃*
      @HigmanThompsonGroup (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩
        (finite_vanishVertexStar v) :=
  @htMulEquivOfStarAlgEquiv V instQ r (VanishedVertex V v) (vanishVertexQuiver v) ⟨r, hrv⟩
    instFin instNe (finite_vanishVertexStar v) (nonempty_vanishVertexStar hno_loop)
    (vanishVertexStarAlgEquiv ℤ r hrv hno_loop (instNe v))

end VanishVertex

end Papers.arxiv_2504_01363
