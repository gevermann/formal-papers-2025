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
# Out-splitting move `G(w ↪ v)` and Corollary 1

This module formalizes the out-splitting graph move `G(w ↪ v)` (Abrams–Ánh–Louly–Pardo 2008,
Definition 2.1 and Theorem 2.3) and Corollary 1 of Roman Gorazd, *Embedding Higman-Thompson groups
of unfolding trees into the Leavitt path algebras* (`arXiv:2504.01363`, lines 636–667):

1. `OutSplitArrow`, `outSplitQuiver`: the out-splitting quiver `G(w ↪ v)` obtained by removing
   `θ(o⁻¹(w))` from `o⁻¹(v)` and adding a bridge edge `bridge : v ⟶ w`.
2. `outSplitRowFiniteAlgEquiv`, `outSplitRowFiniteAlgEquiv_invol`, `outSplitStarAlgEquiv`:
   direct proof via the universal property of row-finite Leavitt path algebras
   (`Quiver.RowFiniteLeavittPathAlgebra.lift`) that `L_R(G) ≃ₙₐ[R] L_R(G(w ↪ v))` preserving
   the canonical involution, and `L_R(G, r) ≃⋆ₐ[R] L_R(G(w ↪ v), r)` over any commutative ring `R`
   whenever `v ≠ w`, `o⁻¹(w) ≠ ∅`, and `θ : o⁻¹(w) → o⁻¹(v)` is a target-preserving injection.
3. `outSplitHTMulEquiv`: **Corollary 1**, `HT(T(G, r)) ≃* HT(T(G(w ↪ v), r))` on sinkless
   rooted graphs.

## Main declarations

* `OutSplitArrow`, `outSplitQuiver`: Out-splitting quiver `G(w ↪ v)`.
* `outSplitRowFiniteAlgEquiv`, `outSplitRowFiniteAlgEquiv_invol`, `outSplitStarAlgEquiv`:
  Leavitt path algebra isomorphisms `L_R(G) ≃ₙₐ[R] L_R(G(w ↪ v))` (involution-preserving) and
  `L_R(G, r) ≃⋆ₐ[R] L_R(G(w ↪ v), r)`.
* `outSplitHTMulEquiv`: Corollary 1 (`HT(T(G, r)) ≃* HT(T(G(w ↪ v), r))`).

## Source correspondence

* Section 4 (`arXiv:2504.01363`, lines 636–667): Definition 2.1 (`G(w ↪ v)`) and Corollary 1.

## Formalization notes

* See `Papers/arxiv-2504.01363/README.md` (`## Formalization Notes`) for why Corollary 1 requires
  `v ≠ w` and `o⁻¹(w) ≠ ∅` (illustrated in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2504_01363

universe u v w

open Quiver.RowFiniteLeavittPathAlgebra

section OutSplit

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

/-- Arrows of the out-splitting graph `G(w ↪ v)` (Abrams–Ánh–Louly–Pardo 2008, Definition 2.1;
Gorazd, Definition 2): arrows of `G` outside the image of `θ : o⁻¹(w) → o⁻¹(v)`, together with a
single bridge arrow `bridge : v ⟶ w`. -/
inductive OutSplitArrow {V : Type u} [Quiver.{v} V] (v w : V)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u)) : V → V → Type max u v where
  | old {a b : V} (e : a ⟶ b)
      (hnot : ∀ e₀ : Σ u : V, w ⟶ u,
        (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) ≠ ⟨a, ⟨b, e⟩⟩) :
      OutSplitArrow v w θ a b
  | bridge : OutSplitArrow v w θ v w

/-- Quiver structure on `V` for the out-splitting graph `G(w ↪ v)`. -/
@[expose, instance_reducible]
def outSplitQuiver {V : Type u} [Quiver.{v} V] (v w : V)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u)) : Quiver.{max u v} V where
  Hom a b := OutSplitArrow v w θ a b

private def outSplitStarEmb {V : Type u} [Quiver.{v} V] (v w : V)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u)) :
    ∀ {x : V}, (Σ u : V, OutSplitArrow v w θ x u) → (Σ u : V, x ⟶ u) ⊕ Unit
  | _, ⟨u, OutSplitArrow.old e _⟩ => Sum.inl ⟨u, e⟩
  | _, ⟨_, OutSplitArrow.bridge⟩ => Sum.inr ()

/-- Row-finiteness of `outSplitQuiver v w θ` inherited from row-finiteness of `G`. -/
theorem finite_outSplitStar {V : Type u} [Quiver.{v} V]
    [∀ x : V, Finite (Σ u : V, x ⟶ u)] (v w : V)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u)) (x : V) :
    Finite (Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) x u) := by
  change Finite (Σ u : V, OutSplitArrow v w θ x u)
  refine Finite.of_injective (outSplitStarEmb v w θ) ?_
  rintro ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ h
  cases a₁ with
  | old e₁ hnot₁ =>
    cases a₂ with
    | old e₂ hnot₂ =>
      simp only [outSplitStarEmb, Sum.inl.injEq] at h
      injection h with hu he
      subst hu
      cases he
      rfl
    | bridge =>
      simp [outSplitStarEmb] at h
  | bridge =>
    cases a₂ with
    | old e₂ hnot₂ =>
      simp [outSplitStarEmb] at h
    | bridge =>
      rfl

private theorem outSplit_not_mem_range_of_source_ne {V : Type u} [Quiver.{v} V] {v a b : V}
    (hav : a ≠ v) (w : V) (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u)) (e : a ⟶ b) :
    ∀ e₀ : Σ u : V, w ⟶ u, (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) ≠ ⟨a, ⟨b, e⟩⟩ := by
  intro e₀ h
  exact hav (congrArg Sigma.fst h).symm

/-- Sinklessness of `outSplitQuiver v w θ` inherited from sinklessness of `G` when `v ≠ w`. -/
theorem nonempty_outSplitStar {V : Type u} [Quiver.{v} V]
    [∀ x : V, Nonempty (Σ u : V, x ⟶ u)] {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u)) (x : V) :
    Nonempty (Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) x u) := by
  by_cases hxv : x = v
  · subst hxv
    exact ⟨⟨w, OutSplitArrow.bridge⟩⟩
  · obtain ⟨⟨u, e⟩⟩ := ‹∀ x : V, Nonempty (Σ u : V, x ⟶ u)› x
    exact ⟨⟨u, OutSplitArrow.old e (outSplit_not_mem_range_of_source_ne hxv w θ e)⟩⟩

private theorem arrow_outSplitOld_eq_of_target (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] {v w : V}
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    {a b b' : V} (hb : b = b') (e : a ⟶ b)
    (hnot : ∀ e₀ : Σ u : V, w ⟶ u, (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) ≠ ⟨a, ⟨b, e⟩⟩)
    (hnot' : ∀ e₀ : Σ u : V, w ⟶ u, (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) ≠ ⟨a, ⟨b', hb ▸ e⟩⟩) :
    @arrow R _ V (outSplitQuiver v w θ) a b (OutSplitArrow.old e hnot) =
      @arrow R _ V (outSplitQuiver v w θ) a b' (OutSplitArrow.old (hb ▸ e) hnot') := by
  subst hb
  rfl

private theorem ghost_outSplitOld_eq_of_target (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] {v w : V}
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    {a b b' : V} (hb : b = b') (e : a ⟶ b)
    (hnot : ∀ e₀ : Σ u : V, w ⟶ u, (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) ≠ ⟨a, ⟨b, e⟩⟩)
    (hnot' : ∀ e₀ : Σ u : V, w ⟶ u, (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) ≠ ⟨a, ⟨b', hb ▸ e⟩⟩) :
    @ghost R _ V (outSplitQuiver v w θ) a b (OutSplitArrow.old e hnot) =
      @ghost R _ V (outSplitQuiver v w θ) a b' (OutSplitArrow.old (hb ▸ e) hnot') := by
  subst hb
  rfl

private noncomputable def outSplitEdgeCast {V : Type u} [Quiver.{v} V] {v w a b : V}
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    {e : a ⟶ b}
    (h : ∃ e₀ : Σ u : V, w ⟶ u, (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) = ⟨a, ⟨b, e⟩⟩) :
    w ⟶ b :=
  have hb : (Classical.choose h).1 = b :=
    (hθ_target (Classical.choose h)).symm.trans
      (congrArg (fun z : Σ x y : V, x ⟶ y => z.2.1) (Classical.choose_spec h))
  hb ▸ (Classical.choose h).2

private noncomputable def outSplitEp (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    ⦃a b : V⦄ (e : a ⟶ b) :
    @Quiver.RowFiniteLeavittPathAlgebra R _ V (outSplitQuiver v w θ) := by
  classical
  exact if h : ∃ e₀ : Σ u : V, @Quiver.Hom V instQ w u,
      (⟨v, θ e₀⟩ : Σ x y : V, @Quiver.Hom V instQ x y) = ⟨a, ⟨b, e⟩⟩ then
    @arrow R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge *
      @arrow R _ V (outSplitQuiver v w θ) w b (OutSplitArrow.old
        (outSplitEdgeCast θ hθ_target h)
        (outSplit_not_mem_range_of_source_ne hvw.symm w θ _))
  else
    @arrow R _ V (outSplitQuiver v w θ) a b (OutSplitArrow.old e (fun e₀ h₀ => h ⟨e₀, h₀⟩))

private noncomputable def outSplitGp (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    ⦃a b : V⦄ (e : a ⟶ b) :
    @Quiver.RowFiniteLeavittPathAlgebra R _ V (outSplitQuiver v w θ) := by
  classical
  exact if h : ∃ e₀ : Σ u : V, @Quiver.Hom V instQ w u,
      (⟨v, θ e₀⟩ : Σ x y : V, @Quiver.Hom V instQ x y) = ⟨a, ⟨b, e⟩⟩ then
    @ghost R _ V (outSplitQuiver v w θ) w b (OutSplitArrow.old
        (outSplitEdgeCast θ hθ_target h)
        (outSplit_not_mem_range_of_source_ne hvw.symm w θ _)) *
      @ghost R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge
  else
    @ghost R _ V (outSplitQuiver v w θ) a b (OutSplitArrow.old e (fun e₀ h₀ => h ⟨e₀, h₀⟩))

private theorem outSplitEp_of_mem (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    (e₀ : Σ u : V, w ⟶ u) :
    outSplitEp R hvw θ hθ_target (θ e₀).2 =
      @arrow R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge *
        @arrow R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
          (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)) := by
  classical
  unfold outSplitEp
  have hex : ∃ e₁ : Σ u : V, @Quiver.Hom V instQ w u,
      (⟨v, θ e₁⟩ : Σ x y : V, @Quiver.Hom V instQ x y) = ⟨v, θ e₀⟩ := ⟨e₀, rfl⟩
  rw [dite_eq_left hex]
  dsimp only [outSplitEdgeCast]
  have hch : Classical.choose hex = e₀ :=
    hθ_inj (eq_of_heq (Sigma.mk.inj (Classical.choose_spec hex)).2)
  have aux : ∀ (c : Σ u : V, w ⟶ u), c = e₀ →
      ∀ {hc : c.1 = (θ e₀).1},
      @arrow R _ V (outSplitQuiver v w θ) w (θ e₀).1
        (OutSplitArrow.old (hc ▸ c.2)
          (outSplit_not_mem_range_of_source_ne hvw.symm w θ _)) =
      @arrow R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
        (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)) := by
    intro c hceq hc
    subst c
    exact (arrow_outSplitOld_eq_of_target R θ hc e₀.2 _ _).symm
  rw [aux _ hch]

private theorem outSplitGp_of_mem (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    (e₀ : Σ u : V, w ⟶ u) :
    outSplitGp R hvw θ hθ_target (θ e₀).2 =
      @ghost R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
          (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)) *
        @ghost R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge := by
  classical
  unfold outSplitGp
  have hex : ∃ e₁ : Σ u : V, @Quiver.Hom V instQ w u,
      (⟨v, θ e₁⟩ : Σ x y : V, @Quiver.Hom V instQ x y) = ⟨v, θ e₀⟩ := ⟨e₀, rfl⟩
  rw [dite_eq_left hex]
  dsimp only [outSplitEdgeCast]
  have hch : Classical.choose hex = e₀ :=
    hθ_inj (eq_of_heq (Sigma.mk.inj (Classical.choose_spec hex)).2)
  have aux : ∀ (c : Σ u : V, w ⟶ u), c = e₀ →
      ∀ {hc : c.1 = (θ e₀).1},
      @ghost R _ V (outSplitQuiver v w θ) w (θ e₀).1
        (OutSplitArrow.old (hc ▸ c.2)
          (outSplit_not_mem_range_of_source_ne hvw.symm w θ _)) =
      @ghost R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
        (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)) := by
    intro c hceq hc
    subst c
    exact (ghost_outSplitOld_eq_of_target R θ hc e₀.2 _ _).symm
  rw [aux _ hch]

private theorem outSplitEp_of_eq (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    {b : V} {e : v ⟶ b} {e₀ : Σ u : V, w ⟶ u} (he₀ : θ e₀ = ⟨b, e⟩) :
    outSplitEp R hvw θ hθ_target e =
      @arrow R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge *
        @arrow R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
          (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)) := by
  rcases e₀ with ⟨b₀, e₀⟩
  have hb : b₀ = b := (hθ_target ⟨b₀, e₀⟩).symm.trans (congrArg Sigma.fst he₀)
  subst b₀
  have hcast : outSplitEp R hvw θ hθ_target e =
      outSplitEp R hvw θ hθ_target (θ ⟨b, e₀⟩).2 := by
    have aux : ∀ p : Σ u : V, v ⟶ u, p = ⟨b, e⟩ →
        outSplitEp R hvw θ hθ_target e = outSplitEp R hvw θ hθ_target p.2 := by
      rintro ⟨u, f⟩ h; injection h with hu hf; subst hu; cases eq_of_heq hf; rfl
    exact aux (θ ⟨b, e₀⟩) he₀
  rw [hcast]
  exact outSplitEp_of_mem R hvw θ hθ_inj hθ_target ⟨b, e₀⟩

private theorem outSplitGp_of_eq (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    {b : V} {e : v ⟶ b} {e₀ : Σ u : V, w ⟶ u} (he₀ : θ e₀ = ⟨b, e⟩) :
    outSplitGp R hvw θ hθ_target e =
      @ghost R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
          (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)) *
        @ghost R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge := by
  rcases e₀ with ⟨b₀, e₀⟩
  have hb : b₀ = b := (hθ_target ⟨b₀, e₀⟩).symm.trans (congrArg Sigma.fst he₀)
  subst b₀
  have hcast : outSplitGp R hvw θ hθ_target e =
      outSplitGp R hvw θ hθ_target (θ ⟨b, e₀⟩).2 := by
    have aux : ∀ p : Σ u : V, v ⟶ u, p = ⟨b, e⟩ →
        outSplitGp R hvw θ hθ_target e = outSplitGp R hvw θ hθ_target p.2 := by
      rintro ⟨u, f⟩ h; injection h with hu hf; subst hu; cases eq_of_heq hf; rfl
    exact aux (θ ⟨b, e₀⟩) he₀
  rw [hcast]
  exact outSplitGp_of_mem R hvw θ hθ_inj hθ_target ⟨b, e₀⟩

private theorem outSplitEp_of_not_mem (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    {a b : V} (e : a ⟶ b)
    (hnot : ∀ e₀ : Σ u : V, w ⟶ u, (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) ≠ ⟨a, ⟨b, e⟩⟩) :
    outSplitEp R hvw θ hθ_target e =
      @arrow R _ V (outSplitQuiver v w θ) a b (OutSplitArrow.old e hnot) := by
  classical
  unfold outSplitEp
  rw [dite_eq_right (not_exists.2 hnot)]

private theorem outSplitGp_of_not_mem (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    {a b : V} (e : a ⟶ b)
    (hnot : ∀ e₀ : Σ u : V, w ⟶ u, (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) ≠ ⟨a, ⟨b, e⟩⟩) :
    outSplitGp R hvw θ hθ_target e =
      @ghost R _ V (outSplitQuiver v w θ) a b (OutSplitArrow.old e hnot) := by
  classical
  unfold outSplitGp
  rw [dite_eq_right (not_exists.2 hnot)]

private theorem outSplitAlgHom_ck2 (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)]
    {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    (hw_nonempty : Nonempty (Σ u : V, w ⟶ u))
    (x : V) (hx : Quiver.IsRegularVertex x) :
    (∑ z ∈ (@Set.finite_univ (@Quiver.Star V instQ x)
      ((@Quiver.isRegularVertex_iff_nonempty_star V instQ x).1 hx).2).toFinset,
      outSplitEp R hvw θ hθ_target z.2 * outSplitGp R hvw θ hθ_target z.2) =
      @vertex R _ V (outSplitQuiver v w θ) x := by
  classical
  let _ : Fintype (@Quiver.Star V instQ x) := Fintype.ofFinite _
  let _ : Fintype (@Quiver.Star V (outSplitQuiver v w θ) x) :=
    @Fintype.ofFinite _ (finite_outSplitStar v w θ x)
  let _ : Fintype (Σ u : V, w ⟶ u) := Fintype.ofFinite _
  let _ : Fintype (@Quiver.Star V (outSplitQuiver v w θ) w) :=
    @Fintype.ofFinite _ (finite_outSplitStar v w θ w)
  have huniv_orig : (@Set.finite_univ (@Quiver.Star V instQ x)
      ((@Quiver.isRegularVertex_iff_nonempty_star V instQ x).1 hx).2).toFinset =
      Finset.univ := by
    ext z; simp
  rw [huniv_orig]
  by_cases hxv : x = v
  · subst x
    have hsplit : (Finset.univ : Finset (Σ u : V, @Quiver.Hom V instQ v u)) =
        Finset.univ.image θ ∪
          Finset.univ.filter
            (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e) := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and,
        Finset.mem_filter, true_iff]
      exact em _
    have hdisj : Disjoint (Finset.univ.image θ)
        (Finset.univ.filter
          (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [Finset.mem_image] at he1
      rw [Finset.mem_filter] at he2
      obtain ⟨e₀, _, rfl⟩ := he1
      exact he2.2 ⟨e₀, rfl⟩
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hθ_inj h)]
    have hsum1 : (∑ e₀ : Σ u : V, @Quiver.Hom V instQ w u,
        outSplitEp R hvw θ hθ_target (θ e₀).2 *
          outSplitGp R hvw θ hθ_target (θ e₀).2) =
        @arrow R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge *
          @ghost R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge := by
      have hterm1 : ∀ e₀ : Σ u : V, @Quiver.Hom V instQ w u,
          outSplitEp R hvw θ hθ_target (θ e₀).2 *
            outSplitGp R hvw θ hθ_target (θ e₀).2 =
          @arrow R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge *
            (@arrow R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
              (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)) *
             @ghost R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
              (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2))) *
            @ghost R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge := by
        intro e₀
        rw [outSplitEp_of_mem R hvw θ hθ_inj hθ_target e₀,
          outSplitGp_of_mem R hvw θ hθ_inj hθ_target e₀]
        simp only [mul_assoc]
      simp_rw [hterm1]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hck2w : (∑ e₀ : Σ u : V, @Quiver.Hom V instQ w u,
          @arrow R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
            (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)) *
          @ghost R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
            (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2))) =
          @vertex R _ V (outSplitQuiver v w θ) w := by
        have hbij : (Finset.univ : Finset (Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) w u)) =
            Finset.univ.image (fun e₀ : Σ u : V, @Quiver.Hom V instQ w u =>
              ⟨e₀.1, OutSplitArrow.old e₀.2
                (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)⟩) := by
          ext f
          simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
          rcases f with ⟨u, arr⟩
          cases arr with
          | old e _ => exact ⟨⟨u, e⟩, rfl⟩
          | bridge => exact False.elim (hvw.symm rfl)
        have hinj' : Set.InjOn (fun e₀ : Σ u : V, @Quiver.Hom V instQ w u =>
            (⟨e₀.1, OutSplitArrow.old e₀.2
              (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)⟩ :
                Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) w u))
            ((Finset.univ : Finset (Σ u : V, @Quiver.Hom V instQ w u)) : Set _) := by
          intro a₁ _ a₂ _ h
          rcases a₁ with ⟨u₁, e₁⟩
          rcases a₂ with ⟨u₂, e₂⟩
          injection h with h1 h2
          subst h1
          cases h2
          rfl
        have hck2_out := @rowFiniteCK2 R _ V (outSplitQuiver v w θ) (finite_outSplitStar v w θ) w
          (let ⟨⟨u, e⟩⟩ := hw_nonempty
           ⟨⟨u, OutSplitArrow.old e (outSplit_not_mem_range_of_source_ne hvw.symm w θ e)⟩⟩)
          (@Fintype.ofFinite _ (finite_outSplitStar v w θ w))
        rw [← hck2_out, hbij, Finset.sum_image hinj']
      rw [hck2w, @arrow_mul_vertex R _ V (outSplitQuiver v w θ)]
    rw [hsum1]
    have hck2_v := @rowFiniteCK2 R _ V (outSplitQuiver v w θ) (finite_outSplitStar v w θ) v
      ⟨⟨w, OutSplitArrow.bridge⟩⟩ (@Fintype.ofFinite _ (finite_outSplitStar v w θ v))
    rw [← hck2_v]
    have hsplit_v :
        (Finset.univ : Finset (Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) v u)) =
        insert ⟨w, OutSplitArrow.bridge⟩
          ((Finset.univ.filter
            (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e)).attach.image
            (fun e => ⟨e.1.1, OutSplitArrow.old e.1.2 (fun e₀ h =>
              (Finset.mem_filter.1 e.2).2 ⟨e₀, eq_of_heq (Sigma.mk.inj h).2⟩)⟩)) := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_filter, true_iff]
      rcases f with ⟨u, arr⟩
      cases arr with
      | bridge => exact Or.inl rfl
      | old e hnot =>
        refine Or.inr ⟨⟨u, e⟩, fun ⟨e₀, he₀⟩ => hnot e₀ (by rw [he₀]), rfl⟩
    have hnotmem_ins :
        (⟨w, OutSplitArrow.bridge⟩ : Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) v u) ∉
        (Finset.univ.filter
          (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e)).attach.image
          (fun e => ⟨e.1.1, OutSplitArrow.old e.1.2 (fun e₀ h =>
            (Finset.mem_filter.1 e.2).2 ⟨e₀, eq_of_heq (Sigma.mk.inj h).2⟩)⟩) := by
      simp
    rw [hsplit_v, Finset.sum_insert hnotmem_ins]
    congr 1
    have hinj_old : Function.Injective (fun e : { y // y ∈ Finset.univ.filter
        (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e) } =>
        (⟨e.1.1, OutSplitArrow.old e.1.2 (fun e₀ h =>
          (Finset.mem_filter.1 e.2).2 ⟨e₀, eq_of_heq (Sigma.mk.inj h).2⟩)⟩ :
            Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) v u)) := by
      intro a₁ a₂ h
      apply Subtype.ext
      rcases a₁ with ⟨⟨u₁, e₁⟩, h₁⟩
      rcases a₂ with ⟨⟨u₂, e₂⟩, h₂⟩
      injection h with h1 h2
      subst h1
      cases h2
      rfl
    rw [Finset.sum_image hinj_old.injOn,
      ← Finset.sum_attach (Finset.univ.filter
        (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e))
        (fun e => outSplitEp R hvw θ hθ_target e.2 * outSplitGp R hvw θ hθ_target e.2)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hnot : ∀ e₀ : Σ u : V, @Quiver.Hom V instQ w u,
        (⟨v, θ e₀⟩ : Σ x y : V, @Quiver.Hom V instQ x y) ≠ ⟨v, e.1⟩ := fun e₀ h =>
      (Finset.mem_filter.1 e.2).2 ⟨e₀, eq_of_heq (Sigma.mk.inj h).2⟩
    rw [outSplitEp_of_not_mem R hvw θ hθ_target e.1.2 hnot,
      outSplitGp_of_not_mem R hvw θ hθ_target e.1.2 hnot]
  · have hx_nonempty : Nonempty (Σ u : V, @Quiver.Hom V instQ x u) :=
      (Quiver.isRegularVertex_iff_nonempty_star.mp hx).1
    have hx_out_nonempty : Nonempty (Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) x u) :=
      let ⟨⟨u, e⟩⟩ := hx_nonempty
      ⟨⟨u, OutSplitArrow.old e (outSplit_not_mem_range_of_source_ne hxv w θ e)⟩⟩
    have hbij_x :
        (Finset.univ : Finset (Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) x u)) =
        Finset.univ.image (fun e : Σ u : V, @Quiver.Hom V instQ x u =>
          (⟨e.1, OutSplitArrow.old e.2
            (outSplit_not_mem_range_of_source_ne hxv w θ e.2)⟩ :
            Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) x u)) := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
      rcases f with ⟨u, arr⟩
      cases arr with
      | old e _ => exact ⟨⟨u, e⟩, rfl⟩
      | bridge => exact False.elim (hxv rfl)
    have hinj_x : Set.InjOn (fun e : Σ u : V, @Quiver.Hom V instQ x u =>
        (⟨e.1, OutSplitArrow.old e.2 (outSplit_not_mem_range_of_source_ne hxv w θ e.2)⟩ :
          Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) x u))
        ((Finset.univ : Finset (Σ u : V, @Quiver.Hom V instQ x u)) : Set _) := by
      intro a₁ _ a₂ _ h
      rcases a₁ with ⟨u₁, e₁⟩
      rcases a₂ with ⟨u₂, e₂⟩
      injection h with h1 h2
      subst h1
      cases h2
      rfl
    have hck2_x := @rowFiniteCK2 R _ V (outSplitQuiver v w θ) (finite_outSplitStar v w θ) x
      hx_out_nonempty (@Fintype.ofFinite _ (finite_outSplitStar v w θ x))
    rw [← hck2_x, hbij_x, Finset.sum_image hinj_x]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hnot : ∀ e₀ : Σ u : V, @Quiver.Hom V instQ w u,
        (⟨v, θ e₀⟩ : Σ x y : V, @Quiver.Hom V instQ x y) ≠ ⟨x, e⟩ :=
      outSplit_not_mem_range_of_source_ne hxv w θ e.2
    rw [outSplitEp_of_not_mem R hvw θ hθ_target e.2 hnot,
      outSplitGp_of_not_mem R hvw θ hθ_target e.2 hnot]

/-- Forward non-unital `R`-algebra homomorphism `L_R(G) →ₙₐ[R] L_R(G(w ↪ v))`
(Abrams–Ánh–Louly–Pardo 2008, Theorem 2.3). -/
noncomputable def outSplitRowFiniteAlgHom (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)]
    {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    (hw_nonempty : Nonempty (Σ u : V, w ⟶ u)) :
    Quiver.RowFiniteLeavittPathAlgebra R V →ₙₐ[R]
      @Quiver.RowFiniteLeavittPathAlgebra R _ V (outSplitQuiver v w θ) := by
  classical
  exact @Quiver.RowFiniteLeavittPathAlgebra.lift R _ V instQ
    (@Quiver.RowFiniteLeavittPathAlgebra R _ V (outSplitQuiver v w θ)) _ _ _ _
    (vp := fun u => @vertex R _ V (outSplitQuiver v w θ) u)
    (ep := outSplitEp R hvw θ hθ_target)
    (gp := outSplitGp R hvw θ hθ_target)
    (h_idem := fun _ => @vertex_mul_self R _ V (outSplitQuiver v w θ) _)
    (h_orth := fun _ _ h => @vertex_mul_vertex_of_ne R _ V (outSplitQuiver v w θ) _ _ h)
    (h_ve := fun {a b} e => by
      by_cases h : ∃ e₀ : Σ u : V, w ⟶ u,
          (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) = ⟨a, ⟨b, e⟩⟩
      · obtain ⟨e₀, he₀⟩ := h
        have hav : v = a := congrArg Sigma.fst he₀
        subst a
        have he₀' : θ e₀ = ⟨b, e⟩ := eq_of_heq (Sigma.mk.inj he₀).2
        rw [outSplitEp_of_eq R hvw θ hθ_inj hθ_target he₀',
          ← mul_assoc, @vertex_mul_arrow R _ V (outSplitQuiver v w θ)]
      · rw [outSplitEp_of_not_mem R hvw θ hθ_target e (not_exists.1 h)]
        exact @vertex_mul_arrow R _ V (outSplitQuiver v w θ) _ _ _)
    (h_ev := fun {a b} e => by
      by_cases h : ∃ e₀ : Σ u : V, w ⟶ u,
          (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) = ⟨a, ⟨b, e⟩⟩
      · obtain ⟨e₀, he₀⟩ := h
        have hav : v = a := congrArg Sigma.fst he₀
        subst a
        have he₀' : θ e₀ = ⟨b, e⟩ := eq_of_heq (Sigma.mk.inj he₀).2
        have hb : e₀.1 = b := (hθ_target e₀).symm.trans (congrArg Sigma.fst he₀')
        rw [outSplitEp_of_eq R hvw θ hθ_inj hθ_target he₀',
          mul_assoc, ← hb, @arrow_mul_vertex R _ V (outSplitQuiver v w θ)]
      · rw [outSplitEp_of_not_mem R hvw θ hθ_target e (not_exists.1 h)]
        exact @arrow_mul_vertex R _ V (outSplitQuiver v w θ) _ _ _)
    (h_vg := fun {a b} e => by
      by_cases h : ∃ e₀ : Σ u : V, w ⟶ u,
          (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) = ⟨a, ⟨b, e⟩⟩
      · obtain ⟨e₀, he₀⟩ := h
        have hav : v = a := congrArg Sigma.fst he₀
        subst a
        have he₀' : θ e₀ = ⟨b, e⟩ := eq_of_heq (Sigma.mk.inj he₀).2
        have hb : e₀.1 = b := (hθ_target e₀).symm.trans (congrArg Sigma.fst he₀')
        rw [outSplitGp_of_eq R hvw θ hθ_inj hθ_target he₀',
          ← mul_assoc, ← hb, @vertex_mul_ghost R _ V (outSplitQuiver v w θ)]
      · rw [outSplitGp_of_not_mem R hvw θ hθ_target e (not_exists.1 h)]
        exact @vertex_mul_ghost R _ V (outSplitQuiver v w θ) _ _ _)
    (h_gv := fun {a b} e => by
      by_cases h : ∃ e₀ : Σ u : V, w ⟶ u,
          (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) = ⟨a, ⟨b, e⟩⟩
      · obtain ⟨e₀, he₀⟩ := h
        have hav : v = a := congrArg Sigma.fst he₀
        subst a
        have he₀' : θ e₀ = ⟨b, e⟩ := eq_of_heq (Sigma.mk.inj he₀).2
        rw [outSplitGp_of_eq R hvw θ hθ_inj hθ_target he₀',
          mul_assoc, @ghost_mul_vertex R _ V (outSplitQuiver v w θ)]
      · rw [outSplitGp_of_not_mem R hvw θ hθ_target e (not_exists.1 h)]
        exact @ghost_mul_vertex R _ V (outSplitQuiver v w θ) _ _ _)
    (h_ck1_diag := fun {a b} e => by
      by_cases h : ∃ e₀ : Σ u : V, w ⟶ u,
          (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) = ⟨a, ⟨b, e⟩⟩
      · obtain ⟨e₀, he₀⟩ := h
        have hav : v = a := congrArg Sigma.fst he₀
        subst a
        have he₀' : θ e₀ = ⟨b, e⟩ := eq_of_heq (Sigma.mk.inj he₀).2
        have hb : e₀.1 = b := (hθ_target e₀).symm.trans (congrArg Sigma.fst he₀')
        rw [outSplitGp_of_eq R hvw θ hθ_inj hθ_target he₀',
          outSplitEp_of_eq R hvw θ hθ_inj hθ_target he₀']
        let arr₀ : OutSplitArrow v w θ w e₀.1 :=
          OutSplitArrow.old e₀.2 (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)
        calc
          (@ghost R _ V (outSplitQuiver v w θ) w e₀.1 arr₀ *
              @ghost R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge) *
              (@arrow R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge *
                @arrow R _ V (outSplitQuiver v w θ) w e₀.1 arr₀)
            = @ghost R _ V (outSplitQuiver v w θ) w e₀.1 arr₀ *
                (@ghost R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge *
                  @arrow R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge) *
                @arrow R _ V (outSplitQuiver v w θ) w e₀.1 arr₀ := by simp only [mul_assoc]
          _ = @ghost R _ V (outSplitQuiver v w θ) w e₀.1 arr₀ *
                @vertex R _ V (outSplitQuiver v w θ) w *
                @arrow R _ V (outSplitQuiver v w θ) w e₀.1 arr₀ := by
              rw [@rowFiniteCK1_self R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge]
          _ = @ghost R _ V (outSplitQuiver v w θ) w e₀.1 arr₀ *
                @arrow R _ V (outSplitQuiver v w θ) w e₀.1 arr₀ := by
              rw [@ghost_mul_vertex R _ V (outSplitQuiver v w θ)]
          _ = @vertex R _ V (outSplitQuiver v w θ) b := by
              rw [← hb]; exact @rowFiniteCK1_self R _ V (outSplitQuiver v w θ) w e₀.1 arr₀
      · have hnot := not_exists.1 h
        rw [outSplitGp_of_not_mem R hvw θ hθ_target e hnot,
          outSplitEp_of_not_mem R hvw θ hθ_target e hnot]
        exact @rowFiniteCK1_self R _ V (outSplitQuiver v w θ) a b _)
    (h_ck1_off := fun a x y hxy => by
      rcases x with ⟨bx, ex⟩
      rcases y with ⟨by_, ey⟩
      by_cases hx : ∃ e₀ : Σ u : V, w ⟶ u,
          (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) = ⟨a, ⟨bx, ex⟩⟩
      · obtain ⟨e₀x, hex⟩ := hx
        have hav : v = a := congrArg Sigma.fst hex
        subst a
        have hex' : θ e₀x = ⟨bx, ex⟩ := eq_of_heq (Sigma.mk.inj hex).2
        by_cases hy : ∃ e₀ : Σ u : V, w ⟶ u,
            (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) = ⟨v, ⟨by_, ey⟩⟩
        · obtain ⟨e₀y, hey⟩ := hy
          have hey' : θ e₀y = ⟨by_, ey⟩ := eq_of_heq (Sigma.mk.inj hey).2
          have hne_e₀ : e₀x ≠ e₀y := fun h => hxy (hex'.symm.trans ((congrArg θ h).trans hey'))
          rw [outSplitGp_of_eq R hvw θ hθ_inj hθ_target hex',
            outSplitEp_of_eq R hvw θ hθ_inj hθ_target hey']
          let fx : @Quiver.Hom V (outSplitQuiver v w θ) w e₀x.1 :=
            OutSplitArrow.old e₀x.2 (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀x.2)
          let fy : @Quiver.Hom V (outSplitQuiver v w θ) w e₀y.1 :=
            OutSplitArrow.old e₀y.2 (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀y.2)
          have hne_old : (⟨e₀x.1, fx⟩ : Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) w u) ≠
              ⟨e₀y.1, fy⟩ := by
            intro h
            apply hne_e₀
            rcases e₀x with ⟨ux, e₀x'⟩
            rcases e₀y with ⟨uy, e₀y'⟩
            have hfx : (⟨ux, OutSplitArrow.old e₀x'
                (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀x')⟩ :
                Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) w u) =
                ⟨uy, OutSplitArrow.old e₀y'
                  (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀y')⟩ := h
            injection hfx with h1 h2
            subst h1
            have h2' := eq_of_heq h2
            cases h2'
            rfl
          calc
            (@ghost R _ V (outSplitQuiver v w θ) w e₀x.1 fx *
                @ghost R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge) *
                (@arrow R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge *
                  @arrow R _ V (outSplitQuiver v w θ) w e₀y.1 fy)
              = @ghost R _ V (outSplitQuiver v w θ) w e₀x.1 fx *
                  (@ghost R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge *
                    @arrow R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge) *
                  @arrow R _ V (outSplitQuiver v w θ) w e₀y.1 fy := by simp only [mul_assoc]
            _ = @ghost R _ V (outSplitQuiver v w θ) w e₀x.1 fx *
                  @arrow R _ V (outSplitQuiver v w θ) w e₀y.1 fy := by
                rw [@rowFiniteCK1_self R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge,
                  @ghost_mul_vertex R _ V (outSplitQuiver v w θ)]
            _ = 0 := @rowFiniteCK1_of_ne R _ V (outSplitQuiver v w θ) w _ _ hne_old
        · have hnoty := not_exists.1 hy
          rw [outSplitGp_of_eq R hvw θ hθ_inj hθ_target hex',
            outSplitEp_of_not_mem R hvw θ hθ_target ey hnoty]
          have hne_br :
              (⟨w, OutSplitArrow.bridge⟩ : Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) v u) ≠
              ⟨by_, OutSplitArrow.old ey hnoty⟩ := by
            intro h; cases h
          rw [mul_assoc, @rowFiniteCK1_of_ne R _ V (outSplitQuiver v w θ) v _ _ hne_br, mul_zero]
      · have hnotx := not_exists.1 hx
        by_cases hy : ∃ e₀ : Σ u : V, w ⟶ u,
            (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) = ⟨a, ⟨by_, ey⟩⟩
        · obtain ⟨e₀y, hey⟩ := hy
          have hav : v = a := congrArg Sigma.fst hey
          subst a
          have hey' : θ e₀y = ⟨by_, ey⟩ := eq_of_heq (Sigma.mk.inj hey).2
          rw [outSplitGp_of_not_mem R hvw θ hθ_target ex hnotx,
            outSplitEp_of_eq R hvw θ hθ_inj hθ_target hey']
          have hne_br :
              (⟨bx, OutSplitArrow.old ex hnotx⟩ :
                Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) v u) ≠
              ⟨w, OutSplitArrow.bridge⟩ := by
            intro h; cases h
          rw [← mul_assoc, @rowFiniteCK1_of_ne R _ V (outSplitQuiver v w θ) v _ _ hne_br, zero_mul]
        · have hnoty := not_exists.1 hy
          rw [outSplitGp_of_not_mem R hvw θ hθ_target ex hnotx,
            outSplitEp_of_not_mem R hvw θ hθ_target ey hnoty]
          refine @rowFiniteCK1_of_ne R _ V (outSplitQuiver v w θ) a
            ⟨bx, OutSplitArrow.old ex hnotx⟩ ⟨by_, OutSplitArrow.old ey hnoty⟩ ?_
          intro h
          apply hxy
          injection h with h1 h2
          subst h1
          cases h2
          rfl)
    (h_ck2 := outSplitAlgHom_ck2 R hvw θ hθ_inj hθ_target hw_nonempty)

private theorem outSplitRowFiniteAlgHom_vertex (R : Type w) [CommRing R] {V : Type u}
    [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)] {v w : V}
    (hvw : v ≠ w) (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u)) (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1) (hw : Nonempty (Σ u : V, w ⟶ u))
    (u : V) :
    outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw (vertex u) =
      @vertex R _ V (outSplitQuiver v w θ) u := by
  dsimp only [outSplitRowFiniteAlgHom]; apply Quiver.RowFiniteLeavittPathAlgebra.lift_vertex

private theorem outSplitRowFiniteAlgHom_arrow (R : Type w) [CommRing R] {V : Type u}
    [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)] {v w : V}
    (hvw : v ≠ w) (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u)) (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1) (hw : Nonempty (Σ u : V, w ⟶ u))
    {a b : V} (e : a ⟶ b) :
    outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw (arrow e) =
      outSplitEp R hvw θ hθ_target e := by
  dsimp only [outSplitRowFiniteAlgHom]; apply Quiver.RowFiniteLeavittPathAlgebra.lift_arrow

private theorem outSplitRowFiniteAlgHom_ghost (R : Type w) [CommRing R] {V : Type u}
    [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)] {v w : V}
    (hvw : v ≠ w) (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u)) (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1) (hw : Nonempty (Σ u : V, w ⟶ u))
    {a b : V} (e : a ⟶ b) :
    outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw (ghost e) =
      outSplitGp R hvw θ hθ_target e := by
  dsimp only [outSplitRowFiniteAlgHom]; apply Quiver.RowFiniteLeavittPathAlgebra.lift_ghost

private noncomputable def outSplitInvEp (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] {v w : V} (hfin_w : Finite (Σ u : V, w ⟶ u))
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    ⦃a b : V⦄ (f : OutSplitArrow v w θ a b) :
    Quiver.RowFiniteLeavittPathAlgebra R V :=
  match f with
  | OutSplitArrow.old e _ => arrow e
  | OutSplitArrow.bridge =>
    ∑ e₀ ∈ (@Set.finite_univ (Σ u : V, w ⟶ u) hfin_w).toFinset,
      arrow (θ e₀).2 * ghost e₀.2

private noncomputable def outSplitInvGp (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] {v w : V} (hfin_w : Finite (Σ u : V, w ⟶ u))
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    ⦃a b : V⦄ (f : OutSplitArrow v w θ a b) :
    Quiver.RowFiniteLeavittPathAlgebra R V :=
  match f with
  | OutSplitArrow.old e _ => ghost e
  | OutSplitArrow.bridge =>
    ∑ e₀ ∈ (@Set.finite_univ (Σ u : V, w ⟶ u) hfin_w).toFinset,
      arrow e₀.2 * ghost (θ e₀).2

private theorem outSplitInvAlgHom_ck2 (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)]
    {v w : V} (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    (hw_nonempty : Nonempty (Σ u : V, w ⟶ u))
    (x : V) (hx : @Quiver.IsRegularVertex V (outSplitQuiver v w θ) x) :
    (∑ z ∈ (@Set.finite_univ (@Quiver.Star V (outSplitQuiver v w θ) x)
      ((@Quiver.isRegularVertex_iff_nonempty_star V (outSplitQuiver v w θ) x).1 hx).2).toFinset,
      outSplitInvEp R (instFin w) θ z.2 * outSplitInvGp R (instFin w) θ z.2) = vertex x := by
  classical
  let _ : Fintype (@Quiver.Star V (outSplitQuiver v w θ) x) :=
    @Fintype.ofFinite _ (finite_outSplitStar v w θ x)
  let _ : Fintype (Σ u : V, x ⟶ u) := Fintype.ofFinite _
  let _ : Fintype (Σ u : V, w ⟶ u) := Fintype.ofFinite _
  have huniv_out :
      (@Set.finite_univ (@Quiver.Star V (outSplitQuiver v w θ) x)
        ((@Quiver.isRegularVertex_iff_nonempty_star V (outSplitQuiver v w θ) x).1 hx).2).toFinset =
      Finset.univ := by
    ext z; simp
  have huniv_w :
      (@Set.finite_univ (Σ u : V, @Quiver.Hom V instQ w u) (instFin w)).toFinset =
      Finset.univ := by
    ext z; simp
  rw [huniv_out]
  by_cases hxv : x = v
  · subst x
    have hsplit : (Finset.univ : Finset (Σ u : V, @Quiver.Hom V instQ v u)) =
        Finset.univ.image θ ∪
          Finset.univ.filter
            (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e) := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and,
        Finset.mem_filter, true_iff]
      exact em _
    have hdisj : Disjoint (Finset.univ.image θ)
        (Finset.univ.filter
          (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [Finset.mem_image] at he1
      rw [Finset.mem_filter] at he2
      obtain ⟨e₀, _, rfl⟩ := he1
      exact he2.2 ⟨e₀, rfl⟩
    have hsplit_v :
        (Finset.univ : Finset (Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) v u)) =
        insert ⟨w, OutSplitArrow.bridge⟩
          ((Finset.univ.filter
            (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e)).attach.image
            (fun e => ⟨e.1.1, OutSplitArrow.old e.1.2 (fun e₀ h => by
              have hnot := (Finset.mem_filter.1 e.2).2
              exact hnot ⟨e₀, eq_of_heq (Sigma.mk.inj h).2⟩)⟩)) := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_filter, true_iff]
      rcases f with ⟨u, arr⟩
      cases arr with
      | bridge => exact Or.inl rfl
      | old e hnot =>
        refine Or.inr ⟨⟨u, e⟩, fun ⟨e₀, he₀⟩ => hnot e₀ (by rw [he₀]), rfl⟩
    have hnotmem_ins :
        (⟨w, OutSplitArrow.bridge⟩ : Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) v u) ∉
        (Finset.univ.filter
          (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e)).attach.image
          (fun e => ⟨e.1.1, OutSplitArrow.old e.1.2 (fun e₀ h =>
            (Finset.mem_filter.1 e.2).2 ⟨e₀, eq_of_heq (Sigma.mk.inj h).2⟩)⟩) := by
      simp
    rw [hsplit_v, Finset.sum_insert hnotmem_ins]
    have hinj_old : Function.Injective (fun e : { y // y ∈ Finset.univ.filter
        (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e) } =>
        (⟨e.1.1, OutSplitArrow.old e.1.2 (fun e₀ h =>
          (Finset.mem_filter.1 e.2).2 ⟨e₀, eq_of_heq (Sigma.mk.inj h).2⟩)⟩ :
            Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) v u)) := by
      intro a₁ a₂ h
      apply Subtype.ext
      rcases a₁ with ⟨⟨u₁, e₁⟩, h₁⟩
      rcases a₂ with ⟨⟨u₂, e₂⟩, h₂⟩
      injection h with h1 h2
      subst h1
      cases h2
      rfl
    rw [Finset.sum_image hinj_old.injOn]
    have hbridge :
        outSplitInvEp R (instFin w) θ OutSplitArrow.bridge *
          outSplitInvGp R (instFin w) θ OutSplitArrow.bridge =
        ∑ e ∈ Finset.univ.image θ, arrow (k := R) e.2 * ghost e.2 := by
      simp only [outSplitInvEp, outSplitInvGp, huniv_w]
      rw [Finset.sum_mul]
      have hrow : ∀ e₀ : Σ u : V, @Quiver.Hom V instQ w u,
          (arrow (k := R) (θ e₀).2 * ghost e₀.2) *
            (∑ e₁ : Σ u : V, @Quiver.Hom V instQ w u, arrow e₁.2 * ghost (θ e₁).2) =
          arrow (θ e₀).2 * ghost (θ e₀).2 := by
        intro e₀
        rw [Finset.mul_sum, Finset.sum_eq_single e₀]
        · calc
            (arrow (k := R) (θ e₀).2 * ghost e₀.2) * (arrow e₀.2 * ghost (θ e₀).2)
              = arrow (θ e₀).2 * (ghost e₀.2 * arrow e₀.2) * ghost (θ e₀).2 := by
                simp only [mul_assoc]
            _ = arrow (θ e₀).2 * vertex e₀.1 * ghost (θ e₀).2 := by rw [rowFiniteCK1_self]
            _ = arrow (θ e₀).2 * ghost (θ e₀).2 := by
                rw [← hθ_target e₀, arrow_mul_vertex]
        · intro e₁ _ hne
          calc
            (arrow (k := R) (θ e₀).2 * ghost e₀.2) * (arrow e₁.2 * ghost (θ e₁).2)
              = arrow (θ e₀).2 * (ghost e₀.2 * arrow e₁.2) * ghost (θ e₁).2 := by
                simp only [mul_assoc]
            _ = 0 := by rw [rowFiniteCK1_of_ne hne.symm, mul_zero, zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ e₀))
      simp_rw [hrow]
      symm
      exact Finset.sum_image (fun a _ b _ h => hθ_inj h)
    have hfold :
        (∑ e ∈ (Finset.univ.filter
            (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e)).attach,
          outSplitInvEp R (instFin w) θ (OutSplitArrow.old e.1.2 (fun e₀ h =>
            (Finset.mem_filter.1 e.2).2 ⟨e₀, eq_of_heq (Sigma.mk.inj h).2⟩)) *
          outSplitInvGp R (instFin w) θ (OutSplitArrow.old e.1.2 (fun e₀ h =>
            (Finset.mem_filter.1 e.2).2 ⟨e₀, eq_of_heq (Sigma.mk.inj h).2⟩))) =
        ∑ e ∈ Finset.univ.filter
            (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e),
          arrow (k := R) e.2 * ghost e.2 := by
      rw [← Finset.sum_attach (Finset.univ.filter
        (fun e : Σ u : V, @Quiver.Hom V instQ v u => ¬ ∃ e₀, θ e₀ = e))
        (fun e => arrow (k := R) e.2 * ghost e.2)]
      refine Finset.sum_congr rfl fun e _ => rfl
    rw [hbridge, hfold, ← Finset.sum_union hdisj, ← hsplit]
    exact rowFiniteCK2 v (let ⟨e₀⟩ := hw_nonempty; ⟨θ e₀⟩)
  · have hbij_x :
        (Finset.univ : Finset (Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) x u)) =
        Finset.univ.image (fun e : Σ u : V, @Quiver.Hom V instQ x u =>
          ⟨e.1, OutSplitArrow.old e.2 (outSplit_not_mem_range_of_source_ne hxv w θ e.2)⟩) := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
      rcases f with ⟨u, arr⟩
      cases arr with
      | old e _ => exact ⟨⟨u, e⟩, rfl⟩
      | bridge => exact False.elim (hxv rfl)
    have hinj_x : Set.InjOn (fun e : Σ u : V, @Quiver.Hom V instQ x u =>
        (⟨e.1, OutSplitArrow.old e.2 (outSplit_not_mem_range_of_source_ne hxv w θ e.2)⟩ :
          Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) x u))
        ((Finset.univ : Finset (Σ u : V, @Quiver.Hom V instQ x u)) : Set _) := by
      intro a₁ _ a₂ _ h
      rcases a₁ with ⟨u₁, e₁⟩
      rcases a₂ with ⟨u₂, e₂⟩
      injection h with h1 h2
      subst h1
      cases h2
      rfl
    rw [hbij_x, Finset.sum_image hinj_x]
    have hx_nonempty : Nonempty (Σ u : V, @Quiver.Hom V instQ x u) := by
      obtain ⟨⟨u, arr⟩⟩ :=
        ((@Quiver.isRegularVertex_iff_nonempty_star V (outSplitQuiver v w θ) x).1 hx).1
      cases arr with
      | old e _ => exact ⟨⟨u, e⟩⟩
      | bridge => exact False.elim (hxv rfl)
    exact rowFiniteCK2 x hx_nonempty

/-- Inverse non-unital `R`-algebra homomorphism `L_R(G(w ↪ v)) →ₙₐ[R] L_R(G)` when
`θ : o⁻¹(w) → o⁻¹(v)` is a target-preserving injection. -/
noncomputable def outSplitRowFiniteInvAlgHom (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)]
    {v w : V}
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    (hw_nonempty : Nonempty (Σ u : V, w ⟶ u)) :
    @Quiver.RowFiniteLeavittPathAlgebra R _ V (outSplitQuiver v w θ) →ₙₐ[R]
      Quiver.RowFiniteLeavittPathAlgebra R V := by
  classical
  exact @Quiver.RowFiniteLeavittPathAlgebra.lift R _ V (outSplitQuiver v w θ)
    (Quiver.RowFiniteLeavittPathAlgebra R V) _ _ _ _
    (vp := fun u => vertex u)
    (ep := outSplitInvEp R (instFin w) θ)
    (gp := outSplitInvGp R (instFin w) θ)
    (h_idem := fun _ => vertex_mul_self _)
    (h_orth := fun _ _ h => vertex_mul_vertex_of_ne h)
    (h_ve := fun {a b} f => by
      cases f with
      | old e _ => exact vertex_mul_arrow e
      | bridge =>
        simp only [outSplitInvEp]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₀ _ => ?_
        rw [← mul_assoc, vertex_mul_arrow])
    (h_ev := fun {a b} f => by
      cases f with
      | old e _ => exact arrow_mul_vertex e
      | bridge =>
        simp only [outSplitInvEp]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e₀ _ => ?_
        rw [mul_assoc, ghost_mul_vertex])
    (h_vg := fun {a b} f => by
      cases f with
      | old e _ => exact vertex_mul_ghost e
      | bridge =>
        simp only [outSplitInvGp]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₀ _ => ?_
        rw [← mul_assoc, vertex_mul_arrow])
    (h_gv := fun {a b} f => by
      cases f with
      | old e _ => exact ghost_mul_vertex e
      | bridge =>
        simp only [outSplitInvGp]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e₀ _ => ?_
        rw [mul_assoc, ghost_mul_vertex])
    (h_ck1_diag := fun {a b} f => by
      cases f with
      | old e _ => exact rowFiniteCK1_self e
      | bridge =>
        let _ : Fintype (Σ u : V, @Quiver.Hom V instQ w u) := Fintype.ofFinite _
        have huniv_w :
            (@Set.finite_univ (Σ u : V, @Quiver.Hom V instQ w u) (instFin w)).toFinset =
              Finset.univ := by
          ext z; simp
        simp only [outSplitInvEp, outSplitInvGp]
        have hsum_eq :
            (∑ e₀ ∈ (@Set.finite_univ (Σ u : V, @Quiver.Hom V instQ w u) (instFin w)).toFinset,
                arrow (k := R) e₀.2 * ghost (θ e₀).2) *
              (∑ e₁ ∈ (@Set.finite_univ (Σ u : V, @Quiver.Hom V instQ w u) (instFin w)).toFinset,
                arrow (θ e₁).2 * ghost e₁.2) = vertex w := by
          rw [huniv_w, Finset.sum_mul]
          have hrow : ∀ e₀ : Σ u : V, @Quiver.Hom V instQ w u,
              (arrow (k := R) e₀.2 * ghost (θ e₀).2) *
                (∑ e₁ : Σ u : V, @Quiver.Hom V instQ w u, arrow (θ e₁).2 * ghost e₁.2) =
              arrow e₀.2 * ghost e₀.2 := by
            intro e₀
            rw [Finset.mul_sum, Finset.sum_eq_single e₀]
            · calc
                (arrow (k := R) e₀.2 * ghost (θ e₀).2) * (arrow (θ e₀).2 * ghost e₀.2)
                  = arrow e₀.2 * (ghost (θ e₀).2 * arrow (θ e₀).2) * ghost e₀.2 := by
                    simp only [mul_assoc]
                _ = arrow e₀.2 * vertex (θ e₀).1 * ghost e₀.2 := by rw [rowFiniteCK1_self]
                _ = arrow e₀.2 * ghost e₀.2 := by rw [hθ_target e₀, arrow_mul_vertex]
            · intro e₁ _ hne
              have hθ_ne : θ e₀ ≠ θ e₁ := fun h => hne (hθ_inj h).symm
              calc
                (arrow (k := R) e₀.2 * ghost (θ e₀).2) * (arrow (θ e₁).2 * ghost e₁.2)
                  = arrow e₀.2 * (ghost (θ e₀).2 * arrow (θ e₁).2) * ghost e₁.2 := by
                    simp only [mul_assoc]
                _ = 0 := by rw [rowFiniteCK1_of_ne hθ_ne, mul_zero, zero_mul]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ e₀))
          simp_rw [hrow]
          exact rowFiniteCK2 w hw_nonempty
        exact hsum_eq)
    (h_ck1_off := fun a x y hxy => by
      rcases x with ⟨bx, arrx⟩
      rcases y with ⟨by_, arry⟩
      cases arrx with
      | bridge =>
        cases arry with
        | bridge => exact False.elim (hxy rfl)
        | old ey hnoty =>
          simp only [outSplitInvGp, outSplitInvEp]
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun e₀ _ => ?_
          have hne : θ e₀ ≠ ⟨by_, ey⟩ := fun h => hnoty e₀ (by rw [h])
          rw [mul_assoc, rowFiniteCK1_of_ne hne, mul_zero]
      | old ex hnotx =>
        cases arry with
        | bridge =>
          simp only [outSplitInvGp, outSplitInvEp]
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun e₀ _ => ?_
          have hne : (⟨bx, ex⟩ : Σ u : V, v ⟶ u) ≠ θ e₀ :=
            fun h => hnotx e₀ (by rw [h])
          rw [← mul_assoc, rowFiniteCK1_of_ne hne, zero_mul]
        | old ey hnoty =>
          refine rowFiniteCK1_of_ne (a := a) (x := ⟨bx, ex⟩) (y := ⟨by_, ey⟩) ?_
          intro h
          apply hxy
          injection h with h1 h2
          subst h1
          cases h2
          rfl)
    (h_ck2 := outSplitInvAlgHom_ck2 R θ hθ_inj hθ_target hw_nonempty)

private theorem outSplitRowFiniteInvAlgHom_vertex (R : Type w) [CommRing R] {V : Type u}
    [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)] {v w : V}
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u)) (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1) (hw : Nonempty (Σ u : V, w ⟶ u))
    (u : V) :
    outSplitRowFiniteInvAlgHom R θ hθ_inj hθ_target hw
      (@vertex R _ V (outSplitQuiver v w θ) u) = vertex u := by
  dsimp only [outSplitRowFiniteInvAlgHom]
  apply @Quiver.RowFiniteLeavittPathAlgebra.lift_vertex R _ V (outSplitQuiver v w θ)

private theorem outSplitRowFiniteInvAlgHom_arrow (R : Type w) [CommRing R] {V : Type u}
    [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)] {v w : V}
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u)) (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1) (hw : Nonempty (Σ u : V, w ⟶ u))
    {a b : V} (f : @Quiver.Hom V (outSplitQuiver v w θ) a b) :
    outSplitRowFiniteInvAlgHom R θ hθ_inj hθ_target hw
      (@arrow R _ V (outSplitQuiver v w θ) a b f) = outSplitInvEp R (instFin w) θ f := by
  dsimp only [outSplitRowFiniteInvAlgHom]
  apply @Quiver.RowFiniteLeavittPathAlgebra.lift_arrow R _ V (outSplitQuiver v w θ)

private theorem outSplitRowFiniteInvAlgHom_ghost (R : Type w) [CommRing R] {V : Type u}
    [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)] {v w : V}
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u)) (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1) (hw : Nonempty (Σ u : V, w ⟶ u))
    {a b : V} (f : @Quiver.Hom V (outSplitQuiver v w θ) a b) :
    outSplitRowFiniteInvAlgHom R θ hθ_inj hθ_target hw
      (@ghost R _ V (outSplitQuiver v w θ) a b f) = outSplitInvGp R (instFin w) θ f := by
  dsimp only [outSplitRowFiniteInvAlgHom]
  apply @Quiver.RowFiniteLeavittPathAlgebra.lift_ghost R _ V (outSplitQuiver v w θ)

private theorem arrow_sigma_congr {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V]
    {a : V} {x y : Σ u : V, a ⟶ u} (h : x = y) : arrow (k := R) x.2 = arrow (k := R) y.2 := by
  cases h; rfl

private theorem ghost_sigma_congr {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V]
    {a : V} {x y : Σ u : V, a ⟶ u} (h : x = y) : ghost (k := R) x.2 = ghost (k := R) y.2 := by
  cases h; rfl

/-- Full non-unital `R`-algebra isomorphism `L_R(G) ≃ₙₐ[R] L_R(G(w ↪ v))`
(Abrams–Ánh–Louly–Pardo 2008, Theorem 2.3) over any commutative ring `R`. -/
noncomputable def outSplitRowFiniteAlgEquiv (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)]
    {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    (hw_nonempty : Nonempty (Σ u : V, w ⟶ u)) :
    Quiver.RowFiniteLeavittPathAlgebra R V ≃ₙₐ[R]
      @Quiver.RowFiniteLeavittPathAlgebra R _ V (outSplitQuiver v w θ) := by
  classical
  let φ := outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw_nonempty
  let ψ := outSplitRowFiniteInvAlgHom R θ hθ_inj hθ_target hw_nonempty
  have huniv_w :
      (@Set.finite_univ (Σ u : V, @Quiver.Hom V instQ w u) (instFin w)).toFinset =
        @Finset.univ (Σ u : V, @Quiver.Hom V instQ w u) (Fintype.ofFinite _) := by
    ext z; simp
  have hψφ : ψ.comp φ = NonUnitalAlgHom.id R _ := by
    apply hom_ext
    · intro u
      simp only [NonUnitalAlgHom.comp_apply, NonUnitalAlgHom.coe_id, id_eq]
      change ψ (φ (vertex u)) = vertex u
      rw [outSplitRowFiniteAlgHom_vertex, outSplitRowFiniteInvAlgHom_vertex]
    · intro a b e
      simp only [NonUnitalAlgHom.comp_apply, NonUnitalAlgHom.coe_id, id_eq]
      change ψ (φ (arrow e)) = arrow e
      rw [outSplitRowFiniteAlgHom_arrow]
      by_cases h : ∃ e₀ : Σ u : V, w ⟶ u,
          (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) = ⟨a, ⟨b, e⟩⟩
      · obtain ⟨e₀, he₀⟩ := h
        have hav : v = a := congrArg Sigma.fst he₀
        subst a
        have he₀' : θ e₀ = ⟨b, e⟩ := eq_of_heq (Sigma.mk.inj he₀).2
        rw [outSplitEp_of_eq R hvw θ hθ_inj hθ_target he₀', map_mul,
          outSplitRowFiniteInvAlgHom_arrow, outSplitRowFiniteInvAlgHom_arrow]
        dsimp only [outSplitInvEp]
        rcases e₀ with ⟨b₀, arr₀⟩
        have hb : b₀ = b := (hθ_target ⟨b₀, arr₀⟩).symm.trans (congrArg Sigma.fst he₀')
        subst b₀
        let _ : Fintype (Σ u : V, w ⟶ u) := Fintype.ofFinite _
        rw [huniv_w, Finset.sum_mul, Finset.sum_eq_single (⟨b, arr₀⟩ : Σ u : V, w ⟶ u)]
        · calc
            (arrow (k := R) (θ ⟨b, arr₀⟩).2 * ghost arr₀) * arrow arr₀
              = arrow (θ ⟨b, arr₀⟩).2 * (ghost arr₀ * arrow arr₀) := by simp only [mul_assoc]
            _ = arrow (θ ⟨b, arr₀⟩).2 * vertex b := by rw [rowFiniteCK1_self]
            _ = arrow e := by rw [arrow_sigma_congr he₀', arrow_mul_vertex]
        · intro e₁ _ hne
          calc
            (arrow (k := R) (θ e₁).2 * ghost e₁.2) * arrow arr₀
              = arrow (θ e₁).2 * (ghost e₁.2 * arrow arr₀) := by simp only [mul_assoc]
            _ = 0 := by rw [rowFiniteCK1_of_ne (x := e₁) (y := ⟨b, arr₀⟩) hne, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · rw [outSplitEp_of_not_mem R hvw θ hθ_target e (not_exists.1 h),
          outSplitRowFiniteInvAlgHom_arrow]
        rfl
    · intro a b e
      simp only [NonUnitalAlgHom.comp_apply, NonUnitalAlgHom.coe_id, id_eq]
      change ψ (φ (ghost e)) = ghost e
      rw [outSplitRowFiniteAlgHom_ghost]
      by_cases h : ∃ e₀ : Σ u : V, w ⟶ u,
          (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) = ⟨a, ⟨b, e⟩⟩
      · obtain ⟨e₀, he₀⟩ := h
        have hav : v = a := congrArg Sigma.fst he₀
        subst a
        have he₀' : θ e₀ = ⟨b, e⟩ := eq_of_heq (Sigma.mk.inj he₀).2
        rw [outSplitGp_of_eq R hvw θ hθ_inj hθ_target he₀', map_mul,
          outSplitRowFiniteInvAlgHom_ghost, outSplitRowFiniteInvAlgHom_ghost]
        dsimp only [outSplitInvGp]
        rcases e₀ with ⟨b₀, arr₀⟩
        have hb : b₀ = b := (hθ_target ⟨b₀, arr₀⟩).symm.trans (congrArg Sigma.fst he₀')
        subst b₀
        let _ : Fintype (Σ u : V, w ⟶ u) := Fintype.ofFinite _
        rw [huniv_w, Finset.mul_sum, Finset.sum_eq_single (⟨b, arr₀⟩ : Σ u : V, w ⟶ u)]
        · calc
            ghost (k := R) arr₀ * (arrow arr₀ * ghost (θ ⟨b, arr₀⟩).2)
              = (ghost arr₀ * arrow arr₀) * ghost (θ ⟨b, arr₀⟩).2 := by simp only [mul_assoc]
            _ = vertex b * ghost (θ ⟨b, arr₀⟩).2 := by rw [rowFiniteCK1_self]
            _ = ghost e := by rw [ghost_sigma_congr he₀', vertex_mul_ghost]
        · intro e₁ _ hne
          calc
            ghost (k := R) arr₀ * (arrow e₁.2 * ghost (θ e₁).2)
              = (ghost arr₀ * arrow e₁.2) * ghost (θ e₁).2 := by simp only [mul_assoc]
            _ = 0 := by rw [rowFiniteCK1_of_ne hne.symm, zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · rw [outSplitGp_of_not_mem R hvw θ hθ_target e (not_exists.1 h),
          outSplitRowFiniteInvAlgHom_ghost]
        rfl
  have hck2w :
      ∑ e₀ ∈ (@Set.finite_univ (Σ u : V, @Quiver.Hom V instQ w u) (instFin w)).toFinset,
        @arrow R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
          (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)) *
        @ghost R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
          (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)) =
        @vertex R _ V (outSplitQuiver v w θ) w := by
    let _ : Fintype (Σ u : V, @Quiver.Hom V instQ w u) := Fintype.ofFinite _
    let _ : Fintype (Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) w u) :=
      @Fintype.ofFinite _ (finite_outSplitStar v w θ w)
    have hbij :
        (Finset.univ : Finset (Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) w u)) =
        Finset.univ.image (fun e₀ : Σ u : V, @Quiver.Hom V instQ w u =>
          ⟨e₀.1, OutSplitArrow.old e₀.2
            (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)⟩) := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
      rcases g with ⟨u, arr⟩
      cases arr with
      | old e _ => exact ⟨⟨u, e⟩, rfl⟩
      | bridge => exact False.elim (hvw.symm rfl)
    have hinj' : Function.Injective (fun e₀ : Σ u : V, @Quiver.Hom V instQ w u =>
        (⟨e₀.1, OutSplitArrow.old e₀.2
          (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)⟩ :
            Σ u : V, @Quiver.Hom V (outSplitQuiver v w θ) w u)) := by
      intro a₁ a₂ h
      rcases a₁ with ⟨u₁, e₁⟩
      rcases a₂ with ⟨u₂, e₂⟩
      injection h with h1 h2
      subst h1
      cases h2
      rfl
    have hck2_out := @rowFiniteCK2 R _ V (outSplitQuiver v w θ) (finite_outSplitStar v w θ) w
      (let ⟨⟨u, e⟩⟩ := hw_nonempty
       ⟨⟨u, OutSplitArrow.old e (outSplit_not_mem_range_of_source_ne hvw.symm w θ e)⟩⟩)
      (@Fintype.ofFinite _ (finite_outSplitStar v w θ w))
    rw [huniv_w, ← hck2_out, hbij, Finset.sum_image hinj'.injOn]
  have hφψ : φ.comp ψ = NonUnitalAlgHom.id R _ := by
    apply @hom_ext R _ V (outSplitQuiver v w θ) _ _ _
    · intro u
      simp only [NonUnitalAlgHom.comp_apply, NonUnitalAlgHom.coe_id, id_eq]
      change φ (ψ (@vertex R _ V (outSplitQuiver v w θ) u)) =
        @vertex R _ V (outSplitQuiver v w θ) u
      rw [outSplitRowFiniteInvAlgHom_vertex, outSplitRowFiniteAlgHom_vertex]
    · intro a b f
      simp only [NonUnitalAlgHom.comp_apply, NonUnitalAlgHom.coe_id, id_eq]
      change φ (ψ (@arrow R _ V (outSplitQuiver v w θ) a b f)) = _
      rw [outSplitRowFiniteInvAlgHom_arrow]
      cases f with
      | old e hnot =>
        simp only [outSplitInvEp]
        rw [outSplitRowFiniteAlgHom_arrow]
        exact outSplitEp_of_not_mem R hvw θ hθ_target e hnot
      | bridge =>
        simp only [outSplitInvEp, map_sum, map_mul]
        have hterm : ∀ e₀ : Σ u : V, @Quiver.Hom V instQ w u,
            φ (arrow (θ e₀).2) * φ (ghost e₀.2) =
            @arrow R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge *
              (@arrow R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
                (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)) *
               @ghost R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
                (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2))) := by
          intro e₀
          change outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw_nonempty (arrow (θ e₀).2) *
            outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw_nonempty (ghost e₀.2) = _
          rw [outSplitRowFiniteAlgHom_arrow, outSplitRowFiniteAlgHom_ghost,
            outSplitEp_of_mem R hvw θ hθ_inj hθ_target e₀,
            outSplitGp_of_not_mem R hvw θ hθ_target e₀.2
              (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2),
            mul_assoc]
        simp_rw [hterm]
        rw [← Finset.mul_sum, hck2w, @arrow_mul_vertex R _ V (outSplitQuiver v w θ)]
    · intro a b f
      simp only [NonUnitalAlgHom.comp_apply, NonUnitalAlgHom.coe_id, id_eq]
      change φ (ψ (@ghost R _ V (outSplitQuiver v w θ) a b f)) = _
      rw [outSplitRowFiniteInvAlgHom_ghost]
      cases f with
      | old e hnot =>
        simp only [outSplitInvGp]
        rw [outSplitRowFiniteAlgHom_ghost]
        exact outSplitGp_of_not_mem R hvw θ hθ_target e hnot
      | bridge =>
        simp only [outSplitInvGp, map_sum, map_mul]
        have hterm : ∀ e₀ : Σ u : V, @Quiver.Hom V instQ w u,
            φ (arrow e₀.2) * φ (ghost (θ e₀).2) =
            (@arrow R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
              (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2)) *
             @ghost R _ V (outSplitQuiver v w θ) w e₀.1 (OutSplitArrow.old e₀.2
              (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2))) *
              @ghost R _ V (outSplitQuiver v w θ) v w OutSplitArrow.bridge := by
          intro e₀
          change outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw_nonempty (arrow e₀.2) *
            outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw_nonempty (ghost (θ e₀).2) = _
          rw [outSplitRowFiniteAlgHom_arrow, outSplitRowFiniteAlgHom_ghost,
            outSplitGp_of_mem R hvw θ hθ_inj hθ_target e₀,
            outSplitEp_of_not_mem R hvw θ hθ_target e₀.2
              (outSplit_not_mem_range_of_source_ne hvw.symm w θ e₀.2),
            ← mul_assoc]
        simp_rw [hterm]
        rw [← Finset.sum_mul, hck2w, @vertex_mul_ghost R _ V (outSplitQuiver v w θ)]
  exact
    { toFun := φ
      invFun := ψ
      left_inv := fun x => DFunLike.congr_fun hψφ x
      right_inv := fun y => DFunLike.congr_fun hφψ y
      map_mul' := map_mul φ
      map_add' := map_add φ
      map_smul' := map_smul φ }

/-- The out-splitting isomorphism `outSplitRowFiniteAlgEquiv` commutes with the canonical
involution `invol` on `RowFiniteLeavittPathAlgebra`. -/
theorem outSplitRowFiniteAlgEquiv_invol (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)]
    {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    (hw_nonempty : Nonempty (Σ u : V, w ⟶ u))
    (x : Quiver.RowFiniteLeavittPathAlgebra R V) :
    outSplitRowFiniteAlgEquiv R hvw θ hθ_inj hθ_target hw_nonempty (invol R V x) =
      @invol R _ V (outSplitQuiver v w θ)
        (outSplitRowFiniteAlgEquiv R hvw θ hθ_inj hθ_target hw_nonempty x) := by
  classical
  let φ := outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw_nonempty
  change φ (invol R V x) = @invol R _ V (outSplitQuiver v w θ) (φ x)
  let lhsHom : Quiver.RowFiniteLeavittPathAlgebra R V →ₙₐ[R]
      (@Quiver.RowFiniteLeavittPathAlgebra R _ V (outSplitQuiver v w θ))ᵐᵒᵖ :=
    { toFun := fun z => MulOpposite.op (φ (invol R V z))
      map_smul' := fun c z => by
        rw [map_smul, map_smul, MulOpposite.op_smul]; rfl
      map_zero' := by simp
      map_add' := fun z₁ z₂ => by
        rw [map_add, map_add, MulOpposite.op_add]
      map_mul' := fun z₁ z₂ => by
        rw [invol_mul, map_mul, MulOpposite.op_mul] }
  let rhsHom : Quiver.RowFiniteLeavittPathAlgebra R V →ₙₐ[R]
      (@Quiver.RowFiniteLeavittPathAlgebra R _ V (outSplitQuiver v w θ))ᵐᵒᵖ :=
    { toFun := fun z => MulOpposite.op (@invol R _ V (outSplitQuiver v w θ) (φ z))
      map_smul' := fun c z => by
        rw [map_smul, map_smul, MulOpposite.op_smul]; rfl
      map_zero' := by simp
      map_add' := fun z₁ z₂ => by
        rw [map_add, map_add, MulOpposite.op_add]
      map_mul' := fun z₁ z₂ => by
        rw [map_mul, @invol_mul R _ V (outSplitQuiver v w θ), MulOpposite.op_mul] }
  have heq : lhsHom = rhsHom := by
    apply hom_ext
    · intro u
      apply MulOpposite.unop_injective
      change φ (invol R V (vertex u)) = @invol R _ V (outSplitQuiver v w θ) (φ (vertex u))
      rw [invol_vertex]
      change outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw_nonempty (vertex u) = _
      rw [outSplitRowFiniteAlgHom_vertex, @invol_vertex R _ V (outSplitQuiver v w θ)]
    · intro a b e
      apply MulOpposite.unop_injective
      change φ (invol R V (arrow e)) = @invol R _ V (outSplitQuiver v w θ) (φ (arrow e))
      rw [invol_arrow]
      change outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw_nonempty (ghost e) =
        @invol R _ V (outSplitQuiver v w θ)
          (outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw_nonempty (arrow e))
      rw [outSplitRowFiniteAlgHom_ghost, outSplitRowFiniteAlgHom_arrow]
      by_cases h : ∃ e₀ : Σ u : V, w ⟶ u,
          (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) = ⟨a, ⟨b, e⟩⟩
      · obtain ⟨e₀, he₀⟩ := h
        have hav : v = a := congrArg Sigma.fst he₀
        subst a
        have he₀' : θ e₀ = ⟨b, e⟩ := eq_of_heq (Sigma.mk.inj he₀).2
        rw [outSplitGp_of_eq R hvw θ hθ_inj hθ_target he₀',
          outSplitEp_of_eq R hvw θ hθ_inj hθ_target he₀',
          @invol_mul R _ V (outSplitQuiver v w θ),
          @invol_arrow R _ V (outSplitQuiver v w θ),
          @invol_arrow R _ V (outSplitQuiver v w θ)]
      · have hnot := not_exists.1 h
        rw [outSplitGp_of_not_mem R hvw θ hθ_target e hnot,
          outSplitEp_of_not_mem R hvw θ hθ_target e hnot,
          @invol_arrow R _ V (outSplitQuiver v w θ)]
    · intro a b e
      apply MulOpposite.unop_injective
      change φ (invol R V (ghost e)) = @invol R _ V (outSplitQuiver v w θ) (φ (ghost e))
      rw [invol_ghost]
      change outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw_nonempty (arrow e) =
        @invol R _ V (outSplitQuiver v w θ)
          (outSplitRowFiniteAlgHom R hvw θ hθ_inj hθ_target hw_nonempty (ghost e))
      rw [outSplitRowFiniteAlgHom_arrow, outSplitRowFiniteAlgHom_ghost]
      by_cases h : ∃ e₀ : Σ u : V, w ⟶ u,
          (⟨v, θ e₀⟩ : Σ x y : V, x ⟶ y) = ⟨a, ⟨b, e⟩⟩
      · obtain ⟨e₀, he₀⟩ := h
        have hav : v = a := congrArg Sigma.fst he₀
        subst a
        have he₀' : θ e₀ = ⟨b, e⟩ := eq_of_heq (Sigma.mk.inj he₀).2
        rw [outSplitEp_of_eq R hvw θ hθ_inj hθ_target he₀',
          outSplitGp_of_eq R hvw θ hθ_inj hθ_target he₀',
          @invol_mul R _ V (outSplitQuiver v w θ),
          @invol_ghost R _ V (outSplitQuiver v w θ),
          @invol_ghost R _ V (outSplitQuiver v w θ)]
      · have hnot := not_exists.1 h
        rw [outSplitEp_of_not_mem R hvw θ hθ_target e hnot,
          outSplitGp_of_not_mem R hvw θ hθ_target e hnot,
          @invol_ghost R _ V (outSplitQuiver v w θ)]
  exact congrArg MulOpposite.unop (DFunLike.congr_fun heq x)

private theorem vertex_realPath_ghostPath_vertex_mem (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] {a b c r : V}
    (p : Quiver.Path a c) (q : Quiver.Path b c) (ha : a = r) (hb : b = r) :
    vertex (k := R) r * (realPath p * ghostPath q) * vertex r ∈
      rootedLeavittSubalgebra R V r := by
  cases ha
  cases hb
  rw [← mul_assoc, vertex_mul_realPath, mul_assoc, ghostPath_mul_vertex]
  exact RootedLeavittPathAlgebra.realPath_mul_ghostPath_mem_rootedLeavittSubalgebra p q

private theorem corner_mem_rootedLeavittSubalgebra (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] (r : V) (z : Quiver.RowFiniteLeavittPathAlgebra R V) :
    vertex (k := R) r * z * vertex r ∈ rootedLeavittSubalgebra R V r := by
  have hspan : z ∈ Submodule.span R (realGhostMonomialSet (k := R) (V := V)) := by
    rw [span_realGhostMonomialSet_eq_top]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
  · rintro _ ⟨a, b, c, p, q, rfl⟩
    by_cases har : a = r
    · by_cases hbr : b = r
      · exact vertex_realPath_ghostPath_vertex_mem R p q har hbr
      · rw [mul_assoc, mul_assoc, ghostPath_mul_vertex_of_ne hbr, mul_zero, mul_zero]
        exact zero_mem _
    · rw [← mul_assoc, vertex_mul_realPath_of_ne har, zero_mul, zero_mul]
      exact zero_mem _
  · rw [mul_zero, zero_mul]; exact zero_mem _
  · intro z₁ z₂ _ _ hz₁ hz₂
    rw [mul_add, add_mul]; exact add_mem hz₁ hz₂
  · intro c z₁ _ hz₁
    rw [mul_smul_comm, smul_mul_assoc]; exact SMulMemClass.smul_mem c hz₁

/-- Restricting `outSplitRowFiniteAlgEquiv` to the corner `r · r` yields a unital
`*`-algebra isomorphism `L_R(G, r) ≃⋆ₐ[R] L_R(G(w ↪ v), r)`. -/
noncomputable def outSplitStarAlgEquiv (R : Type w) [CommRing R]
    {V : Type u} [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)] (r : V)
    {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1)
    (hw_nonempty : Nonempty (Σ u : V, w ⟶ u)) :
    RootedLeavittPathAlgebra R V r ≃⋆ₐ[R]
      @RootedLeavittPathAlgebra R _ V (outSplitQuiver v w θ) r := by
  let Φ := outSplitRowFiniteAlgEquiv R hvw θ hθ_inj hθ_target hw_nonempty
  have hΦ_invol := outSplitRowFiniteAlgEquiv_invol R hvw θ hθ_inj hθ_target hw_nonempty
  have hΦ_vertex : Φ (vertex r) = @vertex R _ V (outSplitQuiver v w θ) r :=
    outSplitRowFiniteAlgHom_vertex R hvw θ hθ_inj hθ_target hw_nonempty r
  have hΦ_symm_vertex : Φ.symm (@vertex R _ V (outSplitQuiver v w θ) r) = vertex r :=
    outSplitRowFiniteInvAlgHom_vertex R θ hθ_inj hθ_target hw_nonempty r
  have hmem_fwd : ∀ {x : Quiver.RowFiniteLeavittPathAlgebra R V},
      x ∈ rootedLeavittSubalgebra R V r →
      Φ x ∈ @rootedLeavittSubalgebra R _ V (outSplitQuiver v w θ) r := by
    intro x hx
    have hΦ_eq : Φ x = @vertex R _ V (outSplitQuiver v w θ) r * Φ x *
        @vertex R _ V (outSplitQuiver v w θ) r := by
      conv_lhs => rw [← hx.2, ← hx.1]
      rw [map_mul, map_mul, hΦ_vertex]
    rw [hΦ_eq]
    exact @corner_mem_rootedLeavittSubalgebra R _ V (outSplitQuiver v w θ) r (Φ x)
  have hmem_inv : ∀ {y : @Quiver.RowFiniteLeavittPathAlgebra R _ V (outSplitQuiver v w θ)},
      y ∈ @rootedLeavittSubalgebra R _ V (outSplitQuiver v w θ) r →
      Φ.symm y ∈ rootedLeavittSubalgebra R V r := by
    intro y hy
    have hinv_eq : Φ.symm y = vertex r * Φ.symm y * vertex r := by
      conv_lhs => rw [← hy.2, ← hy.1]
      rw [map_mul, map_mul, hΦ_symm_vertex]
    rw [hinv_eq]
    exact @corner_mem_rootedLeavittSubalgebra R _ V instQ r (Φ.symm y)
  exact
    { toFun := fun x => ⟨Φ x.1, hmem_fwd x.2⟩
      invFun := fun y => ⟨Φ.symm y.1, hmem_inv y.2⟩
      left_inv := fun x => Subtype.ext (Φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (Φ.apply_symm_apply y.1)
      map_mul' := fun x₁ x₂ => Subtype.ext (map_mul Φ x₁.1 x₂.1)
      map_add' := fun x₁ x₂ => Subtype.ext (map_add Φ x₁.1 x₂.1)
      map_smul' := fun c x => Subtype.ext (map_smul Φ c x.1)
      map_star' := fun x => Subtype.ext (by
        have h1 : (star x : RootedLeavittPathAlgebra R V r).1 = invol R V x.1 :=
          RootedLeavittPathAlgebra.val_star x
        have h2 : (@Star.star (@RootedLeavittPathAlgebra R _ V (outSplitQuiver v w θ) r) _
            ⟨Φ x.1, hmem_fwd x.2⟩).1 = @invol R _ V (outSplitQuiver v w θ) (Φ x.1) :=
          @RootedLeavittPathAlgebra.val_star R _ V (outSplitQuiver v w θ) r ⟨Φ x.1, hmem_fwd x.2⟩
        exact (congrArg Φ h1).trans ((hΦ_invol x.1).trans h2.symm)) }

/-- **Corollary 1** (`arXiv:2504.01363`, line 649): For any sinkless rooted graph `(G, r)` and
vertices `v ≠ w` with a target-preserving injection `θ : o⁻¹(w) → o⁻¹(v)`,
`HT(T(G, r)) ≃* HT(T(G(w ↪ v), r))`. -/
noncomputable def outSplitHTMulEquiv
    {V : Type u} [instQ : Quiver.{v} V] [instFin : ∀ x : V, Finite (Σ u : V, x ⟶ u)]
    [instNe : ∀ x : V, Nonempty (Σ u : V, x ⟶ u)] (r : V)
    {v w : V} (hvw : v ≠ w)
    (θ : (Σ u : V, w ⟶ u) → (Σ u : V, v ⟶ u))
    (hθ_inj : Function.Injective θ)
    (hθ_target : ∀ e : Σ u : V, w ⟶ u, (θ e).1 = e.1) :
    HigmanThompsonGroup V r ≃*
      @HigmanThompsonGroup V (outSplitQuiver v w θ) r (finite_outSplitStar v w θ) :=
  @htMulEquivOfStarAlgEquiv V instQ r V (outSplitQuiver v w θ) r instFin instNe
    (finite_outSplitStar v w θ) (nonempty_outSplitStar hvw θ)
    (outSplitStarAlgEquiv ℤ r hvw θ hθ_inj hθ_target (instNe w))

end OutSplit

end Papers.arxiv_2504_01363
