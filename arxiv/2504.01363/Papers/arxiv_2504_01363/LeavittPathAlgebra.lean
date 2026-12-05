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

public import PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Papers.arxiv_2504_01363.UnfoldingTree

/-!
# Rooted Leavitt path algebras and basis expansions

This module formalizes Section 3 of Roman Gorazd, *Embedding Higman-Thompson groups of unfolding
trees into the Leavitt path algebras* (`arXiv:2504.01363`):

1. **Lemma 1.5 (`ch4-lem1.5`)**: Linear independence of `{v | v ∈ VG} ⊔ {p | p ∈ W⁺(G)} ⊔
   {p* | p ∈ W⁺(G)}` in the row-finite Leavitt path algebra `L_R(G)` over any commutative ring `R`,
   proved via the canonical `ℤ`-grading and real/ghost prefix trichotomy.
2. **Rooted Leavitt path algebra `L_R(G, r)`**: The unital `*`-subalgebra `{x ∈ L_R(G) | v_r x =
   x = x v_r}` spanned by `{p q* | p, q ∈ W(G, r), T(p) = T(q)}` with identity `1 = v_r`.
3. **Lemma 1 (`ch4-lem1`)**: Partition of unity `∑ b ∈ B, b b* = 1` for every finite maximal
   basis `B` of `T(G, r)`.
4. **Lemma 2 (`ch4-lem2`)**: Linear independence of `{b p* | b ∈ B, p ∈ W(G, r), T(b) = T(p)}` and
   `{p b* | b ∈ B, p ∈ W(G, r), T(b) = T(p)}`.
5. **Lemma 2.1 (`ch4-lem2.1`)**: Spanning along refined finite maximal bases.
6. **Lemma 2.5 (`ch4-lem2.5`)**: Vanishing and equality of prefix coefficient sums `∑_{m, n ≼ p}
   k_{m,n}` at prefix-maximal paths `p`.

## Main declarations

* `linearIndependent_pathBasisVal`: Lemma 1.5 (`ch4-lem1.5`).
* `rootedLeavittSubalgebra`, `RootedLeavittPathAlgebra`, `rootedPathPair`, `rootedProj`,
  `rootedMonomial`: the rooted Leavitt path algebra `L_R(G, r)`.
* `sum_rootedProj_eq_one`: Lemma 1 (`ch4-lem1`).
* `linearIndependent_rootedPathPair_left`, `linearIndependent_rootedPathPair_right`: Lemma 2
  (`ch4-lem2`).
* `mem_span_rootedPathPair_left_of_refines`, `mem_span_rootedPathPair_right_of_refines`: Lemma 2.1
  (`ch4-lem2.1`).
* `sum_prefix_coeff_eq_zero`, `sum_prefix_coeff_eq`: Lemma 2.5 (`ch4-lem2.5`).

## Source correspondence

* Section 3 (`arXiv:2504.01363`, lines 216–329): Lemmas 1.5, 1, 2, 2.1, and 2.5.

## Formalization notes

* See `Papers/arxiv-2504.01363/README.md` (`## Formalization Notes`) for the sharp diagonal
  formulation of Lemma 2.5 (`ch4-lem2.5`) and counterexample in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2504_01363

universe u v w

/-! ### 1. Faithfulness on vertex generators over arbitrary commutative rings -/

section VertexFaithfulness

private noncomputable def starCard {V : Type u} [Quiver.{v} V] {x : V}
    (hx : Quiver.IsRegularVertex x) : ℕ :=
  have _ : Finite (Quiver.Star x) := (Quiver.isRegularVertex_iff_nonempty_star.mp hx).2
  @Fintype.card (Quiver.Star x) (Fintype.ofFinite (Quiver.Star x))

private theorem starCard_pos {V : Type u} [Quiver.{v} V] {x : V}
    (hx : Quiver.IsRegularVertex x) : 0 < starCard hx := by
  have _ : Finite (Quiver.Star x) := (Quiver.isRegularVertex_iff_nonempty_star.mp hx).2
  exact @Fintype.card_pos (Quiver.Star x) (Fintype.ofFinite (Quiver.Star x))
    (Quiver.isRegularVertex_iff_nonempty_star.mp hx).1

private noncomputable def starFinEquiv {V : Type u} [Quiver.{v} V] {x : V}
    (hx : Quiver.IsRegularVertex x) : Quiver.Star x ≃ Fin (starCard hx) :=
  have _ : Finite (Quiver.Star x) := (Quiver.isRegularVertex_iff_nonempty_star.mp hx).2
  let _ := Fintype.ofFinite (Quiver.Star x)
  Fintype.equivFin (Quiver.Star x)

private abbrev FreeRepBasis (V : Type u) [Quiver.{v} V] :=
  V × List (Σ a b : V, a ⟶ b) × ℕ

private noncomputable def freeRepP (R : Type w) [CommRing R] {V : Type u} [Quiver.{v} V] (x : V) :
    Module.End R (FreeRepBasis V →₀ R) :=
  Finsupp.linearCombination R fun b => by
    classical exact if b.1 = x then Finsupp.single b 1 else 0

private noncomputable def freeRepS (R : Type w) [CommRing R] {V : Type u} [Quiver.{v} V]
    ⦃a b : V⦄ (e : a ⟶ b) : Module.End R (FreeRepBasis V →₀ R) :=
  Finsupp.linearCombination R fun x => by
    classical
    exact if ha : Quiver.IsRegularVertex a then
      if x.1 = b then
        Finsupp.single (a, x.2.1, starCard ha * x.2.2 + (starFinEquiv ha ⟨b, e⟩).1) 1 else 0
    else if x.1 = b then Finsupp.single (a, ⟨a, b, e⟩ :: x.2.1, x.2.2) 1 else 0

private noncomputable def freeRepT (R : Type w) [CommRing R] {V : Type u} [Quiver.{v} V]
    ⦃a b : V⦄ (e : a ⟶ b) : Module.End R (FreeRepBasis V →₀ R) :=
  Finsupp.linearCombination R fun x => by
    classical
    exact if ha : Quiver.IsRegularVertex a then
      if x.1 = a ∧ x.2.2 % starCard ha = (starFinEquiv ha ⟨b, e⟩).1 then
        Finsupp.single (b, x.2.1, x.2.2 / starCard ha) 1 else 0
    else match x.2.1 with
      | [] => 0
      | η :: w' => if x.1 = a ∧ η = ⟨a, b, e⟩ then Finsupp.single (b, w', x.2.2) 1 else 0

private theorem end_finsupp_ext {R : Type w} [CommRing R] {B : Type*}
    {f g : Module.End R (B →₀ R)}
    (h : ∀ b : B, f (Finsupp.single b 1) = g (Finsupp.single b 1)) : f = g :=
  Finsupp.lhom_ext' fun b => LinearMap.ext_ring (by simpa using h b)

private noncomputable def freeRepHom (R : Type w) [CommRing R] (V : Type u) [Quiver.{v} V] :
    Quiver.RowFiniteLeavittPathAlgebra R V →ₙₐ[R] Module.End R (FreeRepBasis V →₀ R) := by
  classical
  have hP : ∀ (u : V) (x : FreeRepBasis V),
      freeRepP R u (Finsupp.single x 1) = if x.1 = u then Finsupp.single x 1 else 0 := fun u x => by
    simp only [freeRepP, Finsupp.linearCombination_single, one_smul]
  have hS_reg : ∀ {a b : V} (ha : Quiver.IsRegularVertex a) (e : a ⟶ b) (x : FreeRepBasis V),
      freeRepS R e (Finsupp.single x 1) = if x.1 = b then
        Finsupp.single (a, x.2.1, starCard ha * x.2.2 + (starFinEquiv ha ⟨b, e⟩).1) 1 else 0 :=
    fun ha e x => by
      simp only [freeRepS, Finsupp.linearCombination_single, one_smul, dite_eq_left ha]
  have hS_sing : ∀ {a b : V} (ha : ¬ Quiver.IsRegularVertex a) (e : a ⟶ b) (x : FreeRepBasis V),
      freeRepS R e (Finsupp.single x 1) =
        if x.1 = b then Finsupp.single (a, ⟨a, b, e⟩ :: x.2.1, x.2.2) 1 else 0 :=
    fun ha e x => by
      simp only [freeRepS, Finsupp.linearCombination_single, one_smul, dite_eq_right ha]
  have hT_reg : ∀ {a b : V} (ha : Quiver.IsRegularVertex a) (e : a ⟶ b) (x : FreeRepBasis V),
      freeRepT R e (Finsupp.single x 1) =
        if x.1 = a ∧ x.2.2 % starCard ha = (starFinEquiv ha ⟨b, e⟩).1 then
          Finsupp.single (b, x.2.1, x.2.2 / starCard ha) 1 else 0 :=
    fun ha e x => by
      simp only [freeRepT, Finsupp.linearCombination_single, one_smul, dite_eq_left ha]
  have hT_sing : ∀ {a b : V} (ha : ¬ Quiver.IsRegularVertex a) (e : a ⟶ b) (x : FreeRepBasis V),
      freeRepT R e (Finsupp.single x 1) = match x.2.1 with
        | [] => 0
        | η :: w' => if x.1 = a ∧ η = ⟨a, b, e⟩ then Finsupp.single (b, w', x.2.2) 1 else 0 :=
    fun ha e x => by
      simp only [freeRepT, Finsupp.linearCombination_single, one_smul, dite_eq_right ha]
  refine Quiver.RowFiniteLeavittPathAlgebra.lift
    (vp := freeRepP R) (ep := freeRepS R) (gp := freeRepT R) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u; refine end_finsupp_ext fun x => ?_
    change freeRepP R u (freeRepP R u (Finsupp.single x 1)) = _
    rw [hP]; split_ifs with hx <;> simp [hP, hx]
  · intro u v hne; refine end_finsupp_ext fun x => ?_
    change freeRepP R u (freeRepP R v (Finsupp.single x 1)) = 0
    rw [hP]; split_ifs with hx
    · rw [hP, ite_eq_right (hx ▸ hne.symm)]
    · exact map_zero _
  · intro a b e; refine end_finsupp_ext fun x => ?_
    change freeRepP R a (freeRepS R e (Finsupp.single x 1)) = _
    by_cases ha : Quiver.IsRegularVertex a
    · rw [hS_reg ha]; split_ifs <;> simp [hP]
    · rw [hS_sing ha]; split_ifs <;> simp [hP]
  · intro a b e; refine end_finsupp_ext fun x => ?_
    change freeRepS R e (freeRepP R b (Finsupp.single x 1)) = _
    rw [hP]; by_cases ha : Quiver.IsRegularVertex a
    · split_ifs with hx
      · rfl
      · rw [map_zero, hS_reg ha, ite_eq_right hx]
    · split_ifs with hx
      · rfl
      · rw [map_zero, hS_sing ha, ite_eq_right hx]
  · intro a b e; refine end_finsupp_ext fun x => ?_
    change freeRepP R b (freeRepT R e (Finsupp.single x 1)) = _
    by_cases ha : Quiver.IsRegularVertex a
    · rw [hT_reg ha]; split_ifs <;> simp [hP]
    · rw [hT_sing ha]
      rcases x with ⟨v, _ | ⟨η, w'⟩, r⟩
      · exact map_zero _
      · dsimp only; split_ifs <;> simp [hP]
  · intro a b e; refine end_finsupp_ext fun x => ?_
    change freeRepT R e (freeRepP R a (Finsupp.single x 1)) = _
    rw [hP]; by_cases ha : Quiver.IsRegularVertex a
    · split_ifs with hx
      · rfl
      · rw [map_zero, hT_reg ha, ite_eq_right (fun h => hx h.1)]
    · split_ifs with hx
      · rfl
      · rw [map_zero, hT_sing ha]
        rcases x with ⟨v, _ | ⟨η, w'⟩, r⟩
        · rfl
        · exact (ite_eq_right fun h => hx h.1).symm
  · intro a b e; refine end_finsupp_ext fun x => ?_
    change freeRepT R e (freeRepS R e (Finsupp.single x 1)) = _
    rw [hP]; by_cases ha : Quiver.IsRegularVertex a
    · rw [hS_reg ha]; split_ifs with hx
      · rw [hT_reg ha]
        have hj := (starFinEquiv ha ⟨b, e⟩).2
        have hmod : (starCard ha * x.2.2 + (starFinEquiv ha ⟨b, e⟩).1) % starCard ha =
            (starFinEquiv ha ⟨b, e⟩).1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hdiv : (starCard ha * x.2.2 + (starFinEquiv ha ⟨b, e⟩).1) / starCard ha = x.2.2 := by
          rw [Nat.mul_add_div (starCard_pos ha), Nat.div_eq_of_lt hj, add_zero]
        rw [ite_eq_left ⟨rfl, hmod⟩, hdiv]; rcases x with ⟨v, l, n⟩; subst hx; rfl
      · exact map_zero _
    · rw [hS_sing ha]; split_ifs with hx
      · rw [hT_sing ha]; dsimp only; rw [ite_eq_left ⟨rfl, rfl⟩]
        rcases x with ⟨v, l, n⟩; subst hx; rfl
      · exact map_zero _
  · intro a s₁ s₂ hne; refine end_finsupp_ext fun x => ?_
    change freeRepT R s₁.2 (freeRepS R s₂.2 (Finsupp.single x 1)) = 0
    by_cases ha : Quiver.IsRegularVertex a
    · rw [hS_reg ha]; split_ifs with hx
      · rw [hT_reg ha]
        have hj := (starFinEquiv ha s₂).2
        have hmod : (starCard ha * x.2.2 + (starFinEquiv ha s₂).1) % starCard ha =
            (starFinEquiv ha s₂).1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        refine ite_eq_right fun ⟨_, heq⟩ => ?_
        rw [hmod] at heq
        exact hne ((starFinEquiv ha).injective (Fin.ext heq.symm))
      · exact map_zero _
    · rw [hS_sing ha]; split_ifs with hx
      · rw [hT_sing ha]; dsimp only
        refine ite_eq_right fun ⟨_, heq⟩ => ?_
        have h1 : s₂.1 = s₁.1 := congrArg (fun t : Σ a b : V, a ⟶ b => t.2.1) heq
        have h2 : s₂.2 ≍ s₁.2 := by
          cases s₁; cases s₂; dsimp only at h1; subst h1
          exact (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
        exact hne (Sigma.ext h1.symm h2.symm)
      · exact map_zero _
  · intro u hu; refine end_finsupp_ext fun x => ?_
    rw [LinearMap.sum_apply, hP]
    split_ifs with hx
    · let y₀ : Quiver.Star u := (starFinEquiv hu).symm
        ⟨x.2.2 % starCard hu, Nat.mod_lt _ (starCard_pos hu)⟩
      rw [Finset.sum_eq_single y₀]
      · change freeRepS R y₀.2 (freeRepT R y₀.2 (Finsupp.single x 1)) = _
        have hy₀ : (starFinEquiv hu y₀).1 = x.2.2 % starCard hu := by
          simp only [y₀, Equiv.apply_symm_apply]
        rw [hT_reg hu, ite_eq_left ⟨hx, hy₀.symm⟩, hS_reg hu, ite_eq_left rfl, hy₀,
          Nat.div_add_mod]
        rcases x with ⟨v, l, n⟩; subst hx; rfl
      · intro y _ hy
        change freeRepS R y.2 (freeRepT R y.2 (Finsupp.single x 1)) = 0
        rw [hT_reg hu, ite_eq_right]
        · exact map_zero _
        · rintro ⟨-, hmod⟩
          exact hy ((starFinEquiv hu).injective (Fin.ext
            (by simpa only [y₀, Equiv.apply_symm_apply] using hmod.symm)))
      · intro hy₀; exact absurd (by simp) hy₀
    · refine Finset.sum_eq_zero fun y _ => ?_
      change freeRepS R y.2 (freeRepT R y.2 (Finsupp.single x 1)) = 0
      rw [hT_reg hu, ite_eq_right (fun h => hx h.1), map_zero]

/-- Over any commutative ring `R`, scalar multiples of a vertex generator `c • vertex u` vanish
if and only if `c = 0`. -/
@[scoped simp]
theorem smul_vertex_eq_zero_iff (R : Type w) [CommRing R] {V : Type u} [Quiver.{v} V]
    (u : V) (c : R) :
    c • Quiver.RowFiniteLeavittPathAlgebra.vertex (k := R) u = 0 ↔ c = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have hρ : freeRepHom R V (c • Quiver.RowFiniteLeavittPathAlgebra.vertex u) = 0 := by
    rw [h, map_zero]
  rw [map_smul, freeRepHom, Quiver.RowFiniteLeavittPathAlgebra.lift_vertex] at hρ
  have heval := LinearMap.congr_fun hρ (Finsupp.single (u, [], 0) (1 : R))
  simp only [LinearMap.smul_apply, freeRepP, Finsupp.linearCombination_single, one_smul,
    ↓reduceIte, LinearMap.zero_apply] at heval
  have hc := DFunLike.congr_fun heval (u, [], 0)
  simpa using hc

end VertexFaithfulness

/-! ### 2. Lemma 1.5 (`ch4-lem1.5`): Linear independence of paths and starred paths -/

section PathLinearIndependence

open Quiver.RowFiniteLeavittPathAlgebra

/-- Every ghost path `ghostPath p` lies in degree `-|p|` of `unweightedGrading R V`. -/
theorem ghostPath_mem_unweightedGrading {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V]
    {a b : V} (p : Quiver.Path a b) :
    ghostPath (k := R) p ∈ unweightedGrading R V (-(p.length : ℤ)) := by
  induction p with
  | nil => simpa using vertex_mem_unweightedGrading (k := R) a
  | cons p e ih =>
    rw [Quiver.Path.length_cons, Nat.cast_add, Nat.cast_one, neg_add, add_comm, ghostPath_cons]
    exact SetLike.GradedMul.mul_mem (ghost_mem_unweightedGrading (k := R) e) ih

/-- Non-empty directed paths `W⁺(G)` in a quiver `V`. -/
abbrev PosQuiverPath (V : Type u) [Quiver.{v} V] : Type max u v :=
  Σ (u w : V) (p : Quiver.Path u w), PLift (0 < p.length)

/-- Disjoint index type for `{v | v ∈ VG} ⊔ {p | p ∈ W⁺(G)} ⊔ {p* | p ∈ W⁺(G)}`. -/
abbrev PathBasisElement (V : Type u) [Quiver.{v} V] : Type max u v :=
  V ⊕ PosQuiverPath V ⊕ PosQuiverPath V

/-- Canonical evaluation of `PathBasisElement V` in `RowFiniteLeavittPathAlgebra R V`. -/
noncomputable def pathBasisVal (R : Type w) [CommRing R] {V : Type u} [Quiver.{v} V] :
    PathBasisElement V → Quiver.RowFiniteLeavittPathAlgebra R V
  | .inl v => vertex v
  | .inr (.inl ⟨_, _, p, _⟩) => realPath p
  | .inr (.inr ⟨_, _, p, _⟩) => ghostPath p

theorem pathBasisVal_def (R : Type w) [CommRing R] {V : Type u} [Quiver.{v} V]
    (x : PathBasisElement V) :
    pathBasisVal R x = match x with
      | .inl v => vertex v
      | .inr (.inl ⟨_, _, p, _⟩) => realPath p
      | .inr (.inr ⟨_, _, p, _⟩) => ghostPath p := by
  rfl

@[simp]
theorem pathBasisVal_inl (R : Type w) [CommRing R] {V : Type u} [Quiver.{v} V] (v : V) :
    pathBasisVal R (.inl v) = vertex v := by
  rfl

@[simp]
theorem pathBasisVal_inr_inl (R : Type w) [CommRing R] {V : Type u} [Quiver.{v} V] {u w : V}
    (p : Quiver.Path u w) (hp : PLift (0 < p.length)) :
    pathBasisVal R (.inr (.inl ⟨u, w, p, hp⟩)) = realPath p := by
  rfl

@[simp]
theorem pathBasisVal_inr_inr (R : Type w) [CommRing R] {V : Type u} [Quiver.{v} V] {u w : V}
    (p : Quiver.Path u w) (hp : PLift (0 < p.length)) :
    pathBasisVal R (.inr (.inr ⟨u, w, p, hp⟩)) = ghostPath p := by
  rfl

/-- `ℤ`-grading degree of a `PathBasisElement V`. -/
def pathBasisDeg {V : Type u} [Quiver.{v} V] : PathBasisElement V → ℤ
  | .inl _ => 0
  | .inr (.inl ⟨_, _, p, _⟩) => (p.length : ℤ)
  | .inr (.inr ⟨_, _, p, _⟩) => -(p.length : ℤ)

@[simp]
theorem pathBasisDeg_inl {V : Type u} [Quiver.{v} V] (v : V) :
    pathBasisDeg (.inl v) = 0 := by rfl

@[simp]
theorem pathBasisDeg_inr_inl {V : Type u} [Quiver.{v} V] {u w : V}
    (p : Quiver.Path u w) (hp : PLift (0 < p.length)) :
    pathBasisDeg (.inr (.inl ⟨u, w, p, hp⟩)) = (p.length : ℤ) := by rfl

@[simp]
theorem pathBasisDeg_inr_inr {V : Type u} [Quiver.{v} V] {u w : V}
    (p : Quiver.Path u w) (hp : PLift (0 < p.length)) :
    pathBasisDeg (.inr (.inr ⟨u, w, p, hp⟩)) = -(p.length : ℤ) := by rfl

theorem pathBasisVal_mem_unweightedGrading (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] (x : PathBasisElement V) :
    pathBasisVal R x ∈ unweightedGrading R V (pathBasisDeg x) := by
  rcases x with v | ⟨u, w, p, _⟩ | ⟨u, w, p, _⟩
  · exact vertex_mem_unweightedGrading v
  · exact realPath_mem_unweightedGrading p
  · exact ghostPath_mem_unweightedGrading p

private theorem directSum_decompose_unweightedGrading_sum (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] {ι : Type*} (s : Finset ι)
    (f : ι → Quiver.RowFiniteLeavittPathAlgebra R V) (d : ℤ) :
    (DirectSum.decompose (unweightedGrading R V) (∑ i ∈ s, f i) d :
      Quiver.RowFiniteLeavittPathAlgebra R V) =
    ∑ i ∈ s, (DirectSum.decompose (unweightedGrading R V) (f i) d :
      Quiver.RowFiniteLeavittPathAlgebra R V) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, DirectSum.decompose_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.decompose_add,
      DirectSum.add_apply, Submodule.coe_add, ih]

private theorem ghostPath_mul_realPath_eq_zero_of_length_eq_of_ne {R : Type w} [CommRing R]
    {V : Type u} [Quiver.{v} V] {u₁ w₁ u₂ w₂ : V}
    (q : Quiver.Path u₁ w₁) (p : Quiver.Path u₂ w₂) (hlen : q.length = p.length)
    (hne : (⟨u₁, w₁, q⟩ : Σ a b : V, Quiver.Path a b) ≠ ⟨u₂, w₂, p⟩) :
    ghostPath (k := R) q * realPath p = 0 := by
  by_cases hnt : Nontrivial R
  · have := hnt
    by_cases hu : u₁ = u₂
    · subst hu
      rcases ghostPath_mul_realPath_trichotomy (k := R) q p with ⟨r, hr⟩ | ⟨r, hr⟩ | h0
      · have hr0 : r.length = 0 := by rw [hr, Quiver.Path.length_comp] at hlen; omega
        have hw : w₁ = w₂ := Quiver.Path.eq_of_length_zero r hr0
        subst hw
        obtain rfl := Quiver.Path.eq_nil_of_length_zero r hr0
        rw [hr, Quiver.Path.comp_nil] at hne
        exact absurd rfl hne
      · have hr0 : r.length = 0 := by rw [hr, Quiver.Path.length_comp] at hlen; omega
        have hw : w₂ = w₁ := Quiver.Path.eq_of_length_zero r hr0
        subst hw
        obtain rfl := Quiver.Path.eq_nil_of_length_zero r hr0
        rw [hr, Quiver.Path.comp_nil] at hne
        exact absurd rfl hne
      · exact h0
    · exact ghostPath_mul_realPath_of_source_ne hu q p
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h10 : (1 : R) = 0 := Subsingleton.elim 1 0
    rw [← one_smul R (ghostPath (k := R) q * realPath p), h10, zero_smul]

/-- **Lemma 1.5 (`ch4-lem1.5`)**: Over any commutative ring `R`, the family
`{v | v ∈ VG} ⊔ {p | p ∈ W⁺(G)} ⊔ {p* | p ∈ W⁺(G)}` is `R`-linearly independent in
`RowFiniteLeavittPathAlgebra R V`. -/
theorem linearIndependent_pathBasisVal (R : Type w) [CommRing R]
    (V : Type u) [Quiver.{v} V] :
    LinearIndependent R (pathBasisVal R (V := V)) := by
  classical
  refine linearIndependent_iff.2 fun l hl => ?_
  rw [Finsupp.linearCombination_apply] at hl
  have hdeg : ∀ d : ℤ,
      (∑ x ∈ l.support, if pathBasisDeg x = d then l x • pathBasisVal R x else 0) = 0 := by
    intro d
    have h0 := congrArg (fun a => (DirectSum.decompose (unweightedGrading R V) a d :
      Quiver.RowFiniteLeavittPathAlgebra R V)) hl
    rw [Finsupp.sum, directSum_decompose_unweightedGrading_sum, DirectSum.decompose_zero,
      DirectSum.zero_apply, ZeroMemClass.coe_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
    by_cases hxd : pathBasisDeg x = d
    · subst hxd
      rw [DirectSum.decompose_of_mem_same _ (pathBasisVal_mem_unweightedGrading R x),
        ite_eq_left rfl]
    · rw [ite_eq_right hxd,
        DirectSum.decompose_of_mem_ne _ (pathBasisVal_mem_unweightedGrading R x) hxd,
        smul_zero]
      exact h0
  ext x
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  rcases x with v | ⟨u, w, q, ⟨hq⟩⟩ | ⟨u, w, q, ⟨hq⟩⟩
  · have h0 := hdeg 0
    have hv := congrArg (fun a => vertex (k := R) v * a) h0
    simp only [mul_zero, Finset.mul_sum] at hv
    have hsingle : (∑ y ∈ l.support, vertex (k := R) v *
        (if pathBasisDeg y = 0 then l y • pathBasisVal R y else 0)) =
        l (.inl v) • vertex v := by
      have hterm : ∀ y : PathBasisElement V, vertex (k := R) v *
          (if pathBasisDeg y = 0 then l y • pathBasisVal R y else 0) =
          if y = .inl v then l (.inl v) • vertex v else 0 := by
        intro y
        rcases y with v' | ⟨_, _, p, ⟨hp⟩⟩ | ⟨_, _, p, ⟨hp⟩⟩
        · by_cases hv' : v' = v
          · subst hv'; simp [mul_smul_comm, vertex_mul_self]
          · simp [mul_smul_comm, vertex_mul_vertex_of_ne (Ne.symm hv'), hv']
        · rw [ite_eq_right (by simp; omega), mul_zero, ite_eq_right (by simp)]
        · rw [ite_eq_right (by simp; omega), mul_zero, ite_eq_right (by simp)]
      simp_rw [hterm]
      by_cases hvmem : (.inl v : PathBasisElement V) ∈ l.support
      · rw [Finset.sum_ite_eq', ite_eq_left hvmem]
      · rw [Finset.sum_ite_eq', ite_eq_right hvmem, Finsupp.notMem_support_iff.1 hvmem, zero_smul]
    rw [hsingle, smul_vertex_eq_zero_iff] at hv
    exact hv
  · let x₀ : PathBasisElement V := .inr (.inl ⟨u, w, q, ⟨hq⟩⟩)
    have hd := hdeg (q.length : ℤ)
    have hqmul := congrArg (fun a => ghostPath (k := R) q * a) hd
    simp only [mul_zero, Finset.mul_sum] at hqmul
    have hsingle : (∑ y ∈ l.support, ghostPath (k := R) q *
        (if pathBasisDeg y = (q.length : ℤ) then l y • pathBasisVal R y else 0)) =
        l x₀ • vertex w := by
      have hterm : ∀ y : PathBasisElement V, ghostPath (k := R) q *
          (if pathBasisDeg y = (q.length : ℤ) then l y • pathBasisVal R y else 0) =
          if y = x₀ then l x₀ • vertex w else 0 := by
        intro y
        rcases y with v' | ⟨u', w', p, ⟨hp⟩⟩ | ⟨u', w', p, ⟨hp⟩⟩
        · rw [ite_eq_right (by simp; omega), mul_zero, ite_eq_right (by simp [x₀])]
        · by_cases hlen : p.length = q.length
          · have hdeg_eq : pathBasisDeg (.inr (.inl ⟨u', w', p, ⟨hp⟩⟩)) = (q.length : ℤ) := by
              simp [hlen]
            rw [ite_eq_left hdeg_eq, mul_smul_comm]
            change l (Sum.inr (Sum.inl ⟨u', ⟨w', ⟨p, { down := hp }⟩⟩⟩)) •
                (ghostPath q * realPath p) =
              if Sum.inr (Sum.inl ⟨u', ⟨w', ⟨p, { down := hp }⟩⟩⟩) = x₀ then
                l x₀ • vertex w else 0
            by_cases heq : (⟨u, w, q⟩ : Σ a b : V, Quiver.Path a b) = ⟨u', w', p⟩
            · cases heq
              rw [ghostPath_mul_realPath_self, ite_eq_left rfl]
            · have hy_ne : (Sum.inr (.inl ⟨u', w', p, ⟨hp⟩⟩) : PathBasisElement V) ≠ x₀ := by
                intro h; apply heq; injection h with h1; injection h1 with h2; cases h2; rfl
              rw [ghostPath_mul_realPath_eq_zero_of_length_eq_of_ne q p hlen.symm heq,
                smul_zero, ite_eq_right hy_ne]
          · have hdeg_ne : pathBasisDeg (.inr (.inl ⟨u', w', p, ⟨hp⟩⟩)) ≠ (q.length : ℤ) := by
              simp [hlen]
            have hy_ne : (Sum.inr (.inl ⟨u', w', p, ⟨hp⟩⟩) : PathBasisElement V) ≠ x₀ := by
              intro h; apply hlen; injection h with h1; injection h1 with h2; cases h2; rfl
            rw [ite_eq_right hdeg_ne, mul_zero, ite_eq_right hy_ne]
        · rw [ite_eq_right (by simp; omega), mul_zero, ite_eq_right (by simp [x₀])]
      simp_rw [hterm]
      by_cases hx₀ : x₀ ∈ l.support
      · rw [Finset.sum_ite_eq', ite_eq_left hx₀]
      · rw [Finset.sum_ite_eq', ite_eq_right hx₀, Finsupp.notMem_support_iff.1 hx₀, zero_smul]
    rw [hsingle, smul_vertex_eq_zero_iff] at hqmul
    exact hqmul
  · let x₀ : PathBasisElement V := .inr (.inr ⟨u, w, q, ⟨hq⟩⟩)
    have hd := hdeg (-(q.length : ℤ))
    have hqmul := congrArg (fun a => a * realPath (k := R) q) hd
    simp only [zero_mul, Finset.sum_mul] at hqmul
    have hsingle : (∑ y ∈ l.support,
        (if pathBasisDeg y = -(q.length : ℤ) then l y • pathBasisVal R y else 0) *
          realPath (k := R) q) =
        l x₀ • vertex w := by
      have hterm : ∀ y : PathBasisElement V,
          (if pathBasisDeg y = -(q.length : ℤ) then l y • pathBasisVal R y else 0) *
            realPath (k := R) q =
          if y = x₀ then l x₀ • vertex w else 0 := by
        intro y
        rcases y with v' | ⟨u', w', p, ⟨hp⟩⟩ | ⟨u', w', p, ⟨hp⟩⟩
        · rw [ite_eq_right (by simp; omega), zero_mul, ite_eq_right (by simp [x₀])]
        · rw [ite_eq_right (by simp; omega), zero_mul, ite_eq_right (by simp [x₀])]
        · by_cases hlen : p.length = q.length
          · have hdeg_eq : pathBasisDeg (.inr (.inr ⟨u', w', p, ⟨hp⟩⟩)) = -(q.length : ℤ) := by
              simp [hlen]
            rw [ite_eq_left hdeg_eq, smul_mul_assoc]
            change l (Sum.inr (Sum.inr ⟨u', w', p, ⟨hp⟩⟩)) • (ghostPath p * realPath q) =
              if Sum.inr (Sum.inr ⟨u', w', p, ⟨hp⟩⟩) = x₀ then l x₀ • vertex w else 0
            by_cases heq : (⟨u', w', p⟩ : Σ a b : V, Quiver.Path a b) = ⟨u, w, q⟩
            · cases heq
              rw [ghostPath_mul_realPath_self, ite_eq_left rfl]
            · have hy_ne : (Sum.inr (.inr ⟨u', w', p, ⟨hp⟩⟩) : PathBasisElement V) ≠ x₀ := by
                intro h; apply heq; injection h with h1; injection h1 with h2; cases h2; rfl
              rw [ghostPath_mul_realPath_eq_zero_of_length_eq_of_ne p q hlen heq,
                smul_zero, ite_eq_right hy_ne]
          · have hdeg_ne : pathBasisDeg (.inr (.inr ⟨u', w', p, ⟨hp⟩⟩)) ≠ -(q.length : ℤ) := by
              simp [hlen]
            have hy_ne : (Sum.inr (.inr ⟨u', w', p, ⟨hp⟩⟩) : PathBasisElement V) ≠ x₀ := by
              intro h; apply hlen; injection h with h1; injection h1 with h2; cases h2; rfl
            rw [ite_eq_right hdeg_ne, zero_mul, ite_eq_right hy_ne]
      simp_rw [hterm]
      by_cases hx₀ : x₀ ∈ l.support
      · rw [Finset.sum_ite_eq', ite_eq_left hx₀]
      · rw [Finset.sum_ite_eq', ite_eq_right hx₀, Finsupp.notMem_support_iff.1 hx₀, zero_smul]
    rw [hsingle, smul_vertex_eq_zero_iff] at hqmul
    exact hqmul

end PathLinearIndependence

/-! ### 3. Rooted Leavitt path algebra `L_R(G, r)` and Lemmas 1, 2, 2.1, and 2.5 -/

section RootedAlgebra

open Quiver.RowFiniteLeavittPathAlgebra

/-- The rooted Leavitt path subalgebra `L_R(G, r) = {x ∈ L_R(G) | v_r x = x = x v_r}`. -/
@[expose]
noncomputable def rootedLeavittSubalgebra (R : Type w) [CommRing R]
    (V : Type u) [Quiver.{v} V] (r : V) :
    NonUnitalSubalgebra R (Quiver.RowFiniteLeavittPathAlgebra R V) where
  carrier := { x | vertex r * x = x ∧ x * vertex r = x }
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  add_mem' ha hb := ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
  mul_mem' ha hb := ⟨by rw [← mul_assoc, ha.1], by rw [mul_assoc, hb.2]⟩
  smul_mem' c _ ha := ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2]⟩

/-- The rooted Leavitt path algebra `L_R(G, r)` as a unital associative `*`-algebra with identity
`1 = v_r`. -/
@[expose]
noncomputable def RootedLeavittPathAlgebra (R : Type w) [CommRing R]
    (V : Type u) [Quiver.{v} V] (r : V) : Type max u v w :=
  rootedLeavittSubalgebra R V r

namespace RootedLeavittPathAlgebra

variable {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}

instance instCoeOut :
    CoeOut (RootedLeavittPathAlgebra R V r) (Quiver.RowFiniteLeavittPathAlgebra R V) :=
  ⟨Subtype.val⟩

noncomputable instance instRing : Ring (RootedLeavittPathAlgebra R V r) :=
  { (inferInstance : NonUnitalRing (rootedLeavittSubalgebra R V r)) with
    one := ⟨vertex r, vertex_mul_self r, vertex_mul_self r⟩
    one_mul := fun x => Subtype.ext x.2.1
    mul_one := fun x => Subtype.ext x.2.2
    natCast := fun n => ⟨(n : R) • vertex r,
      by rw [mul_smul_comm, vertex_mul_self], by rw [smul_mul_assoc, vertex_mul_self]⟩
    natCast_zero := Subtype.ext (by simp; rfl)
    natCast_succ := fun n => Subtype.ext (by
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; rfl)
    intCast := fun n => ⟨(n : R) • vertex r,
      by rw [mul_smul_comm, vertex_mul_self], by rw [smul_mul_assoc, vertex_mul_self]⟩
    intCast_ofNat := fun n => Subtype.ext (by simp; rfl)
    intCast_negSucc := fun n => Subtype.ext (by
      change (Int.negSucc n : R) • vertex (k := R) r =
        -(((n + 1 : ℕ) : R) • vertex (k := R) r)
      rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_smul, add_smul, one_smul]) }

@[simp]
theorem val_one : ((1 : RootedLeavittPathAlgebra R V r) : Quiver.RowFiniteLeavittPathAlgebra R V) =
    vertex r := rfl

noncomputable instance instAlgebra : Algebra R (RootedLeavittPathAlgebra R V r) where
  smul c x := ⟨c • x.1, (rootedLeavittSubalgebra R V r).smul_mem c x.2⟩
  algebraMap :=
    { toFun := fun c => ⟨c • vertex r,
        by rw [mul_smul_comm, vertex_mul_self], by rw [smul_mul_assoc, vertex_mul_self]⟩
      map_one' := Subtype.ext (one_smul R _)
      map_mul' := fun a b => Subtype.ext (by
        change (a * b) • vertex (k := R) r = (a • vertex r) * (b • vertex r)
        rw [smul_mul_smul_comm, vertex_mul_self])
      map_zero' := Subtype.ext (zero_smul R _)
      map_add' := fun a b => Subtype.ext (add_smul a b _) }
  commutes' := fun c x => Subtype.ext (by
    change (c • vertex (k := R) r) * x.1 = x.1 * (c • vertex r)
    rw [smul_mul_assoc, mul_smul_comm, x.2.1, x.2.2])
  smul_def' := fun c x => Subtype.ext (by
    change c • x.1 = (c • vertex (k := R) r) * x.1
    rw [smul_mul_assoc, x.2.1])

noncomputable instance instStarRing : StarRing (RootedLeavittPathAlgebra R V r) where
  star x := ⟨invol R V x.1,
    by
      have h := congrArg (invol R V) x.2.2
      rwa [invol_mul, invol_vertex] at h,
    by
      have h := congrArg (invol R V) x.2.1
      rwa [invol_mul, invol_vertex] at h⟩
  star_involutive x := Subtype.ext (invol_invol R V x.1)
  star_mul x y := Subtype.ext (invol_mul R V x.1 y.1)
  star_add x y := Subtype.ext (map_add (invol R V) x.1 y.1)

@[simp]
theorem val_star (x : RootedLeavittPathAlgebra R V r) :
    ((star x : RootedLeavittPathAlgebra R V r) : Quiver.RowFiniteLeavittPathAlgebra R V) =
      invol R V x.1 := rfl

@[simp]
theorem val_add (x y : RootedLeavittPathAlgebra R V r) :
    ((x + y : RootedLeavittPathAlgebra R V r) : Quiver.RowFiniteLeavittPathAlgebra R V) =
      x.1 + y.1 := rfl

@[simp]
theorem val_sub (x y : RootedLeavittPathAlgebra R V r) :
    ((x - y : RootedLeavittPathAlgebra R V r) : Quiver.RowFiniteLeavittPathAlgebra R V) =
      x.1 - y.1 := rfl

@[simp]
theorem val_neg (x : RootedLeavittPathAlgebra R V r) :
    ((-x : RootedLeavittPathAlgebra R V r) : Quiver.RowFiniteLeavittPathAlgebra R V) = -x.1 := rfl

@[simp]
theorem val_mul (x y : RootedLeavittPathAlgebra R V r) :
    ((x * y : RootedLeavittPathAlgebra R V r) : Quiver.RowFiniteLeavittPathAlgebra R V) =
      x.1 * y.1 := rfl

@[simp]
theorem val_smul (c : R) (x : RootedLeavittPathAlgebra R V r) :
    ((c • x : RootedLeavittPathAlgebra R V r) : Quiver.RowFiniteLeavittPathAlgebra R V) =
      c • x.1 := rfl

@[simp]
theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → RootedLeavittPathAlgebra R V r) :
    ((∑ i ∈ s, f i : RootedLeavittPathAlgebra R V r) : Quiver.RowFiniteLeavittPathAlgebra R V) =
      ∑ i ∈ s, (f i).1 :=
  map_sum (rootedLeavittSubalgebra R V r).toSubmodule.subtype f s

@[simp]
theorem val_zero :
    ((0 : RootedLeavittPathAlgebra R V r) : Quiver.RowFiniteLeavittPathAlgebra R V) = 0 :=
  rfl

theorem vertex_mem_rootedLeavittSubalgebra :
    vertex (k := R) r ∈ rootedLeavittSubalgebra R V r :=
  ⟨vertex_mul_self r, vertex_mul_self r⟩

theorem realPath_mul_ghostPath_mem_rootedLeavittSubalgebra {w : V}
    (p q : Quiver.Path r w) :
    realPath (k := R) p * ghostPath q ∈ rootedLeavittSubalgebra R V r :=
  ⟨by rw [← mul_assoc, vertex_mul_realPath], by rw [mul_assoc, ghostPath_mul_vertex]⟩

end RootedLeavittPathAlgebra

theorem mem_rootedLeavittSubalgebra_iff {R : Type w} [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V} (x : Quiver.RowFiniteLeavittPathAlgebra R V) :
    x ∈ rootedLeavittSubalgebra R V r ↔ vertex r * x = x ∧ x * vertex r = x :=
  Iff.rfl

theorem vertex_mul_realPath_of_ne {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V]
    {r a w : V} (har : a ≠ r) (p : Quiver.Path a w) :
    vertex (k := R) r * realPath p = 0 := by
  rw [← vertex_mul_realPath p, ← mul_assoc, vertex_mul_vertex_of_ne har.symm, zero_mul]

theorem ghostPath_mul_vertex_of_ne {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V]
    {r b w : V} (hbr : b ≠ r) (q : Quiver.Path b w) :
    ghostPath (k := R) q * vertex r = 0 := by
  rw [← ghostPath_mul_vertex q, mul_assoc, vertex_mul_vertex_of_ne hbr, mul_zero]

/-- The rooted real-ghost monomial `p q*` in `RootedLeavittPathAlgebra R V r` associated to a
rooted path `p : RootedPath V r` and a co-terminal path `q : Quiver.Path r p.terminus`. -/
@[expose]
noncomputable def rootedPathPair {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    (p : RootedPath V r) (q : Quiver.Path r p.terminus) :
    RootedLeavittPathAlgebra R V r :=
  ⟨realPath p.2 * ghostPath q,
    by rw [← mul_assoc, vertex_mul_realPath],
    by rw [mul_assoc, ghostPath_mul_vertex]⟩

/-- The projection `p p*` in `RootedLeavittPathAlgebra R V r` associated to a rooted path `p`. -/
@[expose]
noncomputable def rootedProj {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    (p : RootedPath V r) : RootedLeavittPathAlgebra R V r :=
  rootedPathPair p p.2

/-- Transport the path component of `n` along `h : m.terminus = n.terminus`. -/
@[expose]
def rootedPathOfTerminus {V : Type u} [Quiver.{v} V] {r : V}
    {m n : RootedPath V r} (h : m.terminus = n.terminus) : Quiver.Path r m.terminus :=
  h ▸ n.2

theorem rootedPathOfTerminus_def {V : Type u} [Quiver.{v} V] {r : V}
    {m n : RootedPath V r} (h : m.terminus = n.terminus) :
    rootedPathOfTerminus h = h ▸ n.2 := by
  rfl

@[simp]
theorem rootedPathOfTerminus_rfl {V : Type u} [Quiver.{v} V] {r : V}
    (p : RootedPath V r) :
    rootedPathOfTerminus (rfl : p.terminus = p.terminus) = p.2 := by
  rfl

theorem rootedPathOfTerminus_mk {V : Type u} [Quiver.{v} V] {r : V}
    {w : V} (p q : Quiver.Path r w)
    (h : RootedPath.terminus (V := V) (r := r) ⟨w, p⟩ =
      RootedPath.terminus (V := V) (r := r) ⟨w, q⟩) :
    rootedPathOfTerminus (V := V) (r := r) (m := ⟨w, p⟩) (n := ⟨w, q⟩) h = q := by
  obtain rfl : h = rfl := Subsingleton.elim _ _
  rfl

/-- The rooted monomial `m n*` for arbitrary `m n : RootedPath V r` (`0` if `T(m) ≠ T(n)`). -/
noncomputable def rootedMonomial {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    (m n : RootedPath V r) : RootedLeavittPathAlgebra R V r :=
  @dite _ (m.terminus = n.terminus) (Classical.propDecidable _)
    (fun h => rootedPathPair m (rootedPathOfTerminus h)) (fun _ => 0)

theorem rootedMonomial_def {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    (m n : RootedPath V r) [Decidable (m.terminus = n.terminus)] :
    rootedMonomial (R := R) m n =
      if h : m.terminus = n.terminus then rootedPathPair m (rootedPathOfTerminus h) else 0 := by
  by_cases h : m.terminus = n.terminus
  · simp [rootedMonomial, h]
  · simp [rootedMonomial, h]

theorem rootedMonomial_of_eq {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    {m n : RootedPath V r} (h : m.terminus = n.terminus) :
    rootedMonomial (R := R) m n = rootedPathPair m (rootedPathOfTerminus h) := by
  classical
  rw [rootedMonomial_def, dite_eq_left h]

theorem rootedMonomial_of_ne {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    {m n : RootedPath V r} (h : m.terminus ≠ n.terminus) :
    rootedMonomial (R := R) m n = 0 := by
  classical
  rw [rootedMonomial_def, dite_eq_right h]

@[simp]
theorem rootedMonomial_self {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    (p : RootedPath V r) :
    rootedMonomial (R := R) p p = rootedProj p :=
  rootedMonomial_of_eq rfl

@[simp]
theorem val_rootedPathPair {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    (p : RootedPath V r) (q : Quiver.Path r p.terminus) :
    ((rootedPathPair (R := R) p q : RootedLeavittPathAlgebra R V r) :
      Quiver.RowFiniteLeavittPathAlgebra R V) =
      realPath p.2 * ghostPath q := by
  rfl

theorem val_rootedMonomial {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    (m n : RootedPath V r) [Decidable (m.terminus = n.terminus)] :
    ((rootedMonomial (R := R) m n : RootedLeavittPathAlgebra R V r) :
      Quiver.RowFiniteLeavittPathAlgebra R V) =
      if h : m.terminus = n.terminus then
        realPath m.2 * ghostPath (rootedPathOfTerminus h)
      else 0 := by
  by_cases h : m.terminus = n.terminus
  · rw [rootedMonomial_of_eq h, dite_eq_left h, val_rootedPathPair]
  · rw [rootedMonomial_of_ne h, dite_eq_right h, RootedLeavittPathAlgebra.val_zero]

theorem val_rootedMonomial_of_eq {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    {m n : RootedPath V r} (h : m.terminus = n.terminus) :
    ((rootedMonomial (R := R) m n : RootedLeavittPathAlgebra R V r) :
      Quiver.RowFiniteLeavittPathAlgebra R V) =
      realPath m.2 * ghostPath (rootedPathOfTerminus h) := by
  rw [rootedMonomial_of_eq h, val_rootedPathPair]

theorem val_rootedMonomial_of_ne {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    {m n : RootedPath V r} (h : m.terminus ≠ n.terminus) :
    ((rootedMonomial (R := R) m n : RootedLeavittPathAlgebra R V r) :
      Quiver.RowFiniteLeavittPathAlgebra R V) = 0 := by
  rw [rootedMonomial_of_ne h, RootedLeavittPathAlgebra.val_zero]

@[simp]
theorem val_rootedProj {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    (p : RootedPath V r) :
    ((rootedProj (R := R) p : RootedLeavittPathAlgebra R V r) :
      Quiver.RowFiniteLeavittPathAlgebra R V) =
      realPath p.2 * ghostPath p.2 := by
  rfl

@[simp]
theorem rootedProj_nil (R : Type w) [CommRing R] (V : Type u) [Quiver.{v} V] (r : V) :
    rootedProj (R := R) (RootedPath.nil r) = 1 :=
  Subtype.ext (vertex_mul_self r)

@[simp]
theorem star_rootedPathPair {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    (p : RootedPath V r) (q : Quiver.Path r p.terminus) :
    star (rootedPathPair (R := R) p q) = rootedPathPair ⟨p.terminus, q⟩ p.2 := by
  apply Subtype.ext
  simp only [RootedLeavittPathAlgebra.val_star, val_rootedPathPair, invol_mul, invol_ghostPath,
    invol_realPath]
  rfl

@[simp]
theorem star_rootedMonomial {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    (m n : RootedPath V r) :
    star (rootedMonomial (R := R) m n) = rootedMonomial n m := by
  by_cases h : m.terminus = n.terminus
  · rw [rootedMonomial_of_eq h, rootedMonomial_of_eq h.symm, star_rootedPathPair]
    rcases m with ⟨wm, pm⟩
    rcases n with ⟨wn, pn⟩
    rw [RootedPath.terminus_mk, RootedPath.terminus_mk] at h
    subst h
    rfl
  · rw [rootedMonomial_of_ne h, rootedMonomial_of_ne (Ne.symm h), star_zero]

@[simp]
theorem star_rootedProj {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V] {r : V}
    (p : RootedPath V r) :
    star (rootedProj (R := R) p) = rootedProj p :=
  star_rootedPathPair p p.2

/-- Characterization of `L_R(G, r)` as the `R`-linear span of `{p q* | p, q ∈ W(G, r),
T(p) = T(q)}` (`arXiv:2504.01363`, lines 235–238). -/
theorem rootedLeavittSubalgebra_eq_span (R : Type w) [CommRing R]
    (V : Type u) [Quiver.{v} V] (r : V) :
    Submodule.span R (Set.range fun x : Σ p : RootedPath V r, Quiver.Path r p.terminus =>
      (rootedPathPair (R := R) x.1 x.2 : Quiver.RowFiniteLeavittPathAlgebra R V)) =
      (rootedLeavittSubalgebra R V r).toSubmodule := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨p, q⟩, rfl⟩
    exact (rootedPathPair (R := R) p q).2
  · intro x hx
    have hspan : x ∈ Submodule.span R (realGhostMonomialSet R V) := by
      rw [span_realGhostMonomialSet_eq_top]
      trivial
    have hmul : vertex (k := R) r * x * vertex r = x := by rw [hx.1, hx.2]
    rw [← hmul]
    refine Submodule.span_induction
      (p := fun y _ => vertex (k := R) r * y * vertex r ∈ Submodule.span R _)
      (fun y hy => ?_)
      (by simp)
      (fun a b _ _ iha ihb => by
        rw [mul_add, add_mul]
        exact Submodule.add_mem _ iha ihb)
      (fun c a _ iha => by
        rw [mul_smul_comm, smul_mul_assoc]
        exact Submodule.smul_mem _ c iha)
      hspan
    rcases hy with ⟨u, v, w, p, q, rfl⟩
    by_cases hur : u = r
    · subst u
      by_cases hvr : v = r
      · subst v
        rw [← mul_assoc, vertex_mul_realPath, mul_assoc, ghostPath_mul_vertex]
        exact Submodule.subset_span ⟨⟨⟨w, p⟩, q⟩, rfl⟩
      · have h0 : ghostPath (k := R) q * vertex r = 0 := by
          rw [← ghostPath_mul_vertex q, mul_assoc, vertex_mul_vertex_of_ne hvr, mul_zero]
        rw [mul_assoc (vertex r) (realPath p * ghostPath q) (vertex r),
          mul_assoc (realPath p) (ghostPath q) (vertex r), h0, mul_zero, mul_zero]
        exact Submodule.zero_mem _
    · have h0 : vertex (k := R) r * realPath p = 0 := by
        rw [← vertex_mul_realPath p, ← mul_assoc, vertex_mul_vertex_of_ne (Ne.symm hur), zero_mul]
      rw [← mul_assoc (vertex r) (realPath p) _, h0, zero_mul, zero_mul]
      exact Submodule.zero_mem _

/-- Every element of `RootedLeavittPathAlgebra R V r` is a finite `R`-linear combination of
rooted monomials `rootedPathPair (m i) (n i)`. -/
theorem exists_finset_rootedPathPair_eq {R : Type w} [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V} (x : RootedLeavittPathAlgebra R V r) :
    ∃ (n : ℕ) (k : Fin n → R) (m : Fin n → RootedPath V r)
      (q : ∀ i : Fin n, Quiver.Path r (m i).terminus),
      x = ∑ i : Fin n, k i • rootedPathPair (R := R) (m i) (q i) := by
  classical
  have hx : x.1 ∈ Submodule.span R
      (Set.range fun y : Σ p : RootedPath V r, Quiver.Path r p.terminus =>
        (rootedPathPair (R := R) y.1 y.2 : Quiver.RowFiniteLeavittPathAlgebra R V)) := by
    rw [rootedLeavittSubalgebra_eq_span]
    exact x.2
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
  obtain ⟨c, hc⟩ := hx
  let e : Fin c.support.card ≃ c.support := (Finset.equivFin c.support).symm
  refine ⟨c.support.card, fun i => c (e i).1, fun i => (e i).1.1, fun i => (e i).1.2, ?_⟩
  apply Subtype.ext
  rw [RootedLeavittPathAlgebra.val_sum, ← hc, Finsupp.sum]
  simp only [RootedLeavittPathAlgebra.val_smul]
  rw [← Finset.sum_coe_sort c.support]
  exact (Equiv.sum_comp e (fun y : c.support => c y.1 •
    (rootedPathPair (R := R) y.1.1 y.1.2 : Quiver.RowFiniteLeavittPathAlgebra R V))).symm

@[simp]
theorem rootedPathPair_mul_rootedPathPair_of_eq {R : Type w} [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V}
    (p b : RootedPath V r) (hp : p.terminus = b.terminus)
    (q : Quiver.Path r b.terminus) :
    rootedPathPair (R := R) p (hp ▸ b.2) * rootedPathPair b q =
      rootedPathPair p (hp ▸ q) := by
  have aux : ∀ (w : V) (pp pb q' : Quiver.Path r w),
      realPath (k := R) pp * ghostPath pb * (realPath pb * ghostPath q') =
        realPath pp * ghostPath q' := fun _ pp pb q' => by
    rw [mul_assoc, ← mul_assoc (ghostPath pb), ghostPath_mul_realPath_self, vertex_mul_ghostPath]
  apply Subtype.ext
  simp only [RootedLeavittPathAlgebra.val_mul, val_rootedPathPair]
  rcases p with ⟨wp, pp⟩
  rcases b with ⟨wb, pb⟩
  have hp' : wp = wb := hp
  subst hp'
  obtain rfl : hp = rfl := Subsingleton.elim _ _
  exact aux wp pp pb q

theorem rootedPathPair_mul_rootedPathPair_of_ne {R : Type w} [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V}
    (B : MaximalBasis V r) {b₁ b₂ : RootedPath V r}
    (hb₁ : b₁ ∈ B.paths) (hb₂ : b₂ ∈ B.paths) (hne : b₁ ≠ b₂)
    (p₁ : RootedPath V r) (hp₁ : p₁.terminus = b₁.terminus)
    (q₂ : Quiver.Path r b₂.terminus) :
    rootedPathPair (R := R) p₁ (hp₁ ▸ b₁.2) * rootedPathPair b₂ q₂ = 0 := by
  have aux : ∀ (w₁ w₂ : V) (pp₁ pb₁ : Quiver.Path r w₁) (pb₂ q₂' : Quiver.Path r w₂),
      (⟨w₁, pb₁⟩ : RootedPath V r) ∈ B.paths → (⟨w₂, pb₂⟩ : RootedPath V r) ∈ B.paths →
      (⟨w₁, pb₁⟩ : RootedPath V r) ≠ ⟨w₂, pb₂⟩ →
      realPath (k := R) pp₁ * ghostPath pb₁ * (realPath pb₂ * ghostPath q₂') = 0 := by
    intro w₁ w₂ pp₁ pb₁ pb₂ q₂' h1 h2 hne'
    rw [mul_assoc, ← mul_assoc (ghostPath pb₁)]
    rcases ghostPath_mul_realPath_trichotomy (k := R) pb₁ pb₂ with ⟨t, ht⟩ | ⟨t, ht⟩ | h0
    · exact False.elim (hne' (B.independent.eq_of_le h1 h2 ((IsPrefix.mk_iff pb₁ pb₂).2 ⟨t, ht⟩)))
    · exact False.elim
        (hne' (B.independent.eq_of_le h2 h1 ((IsPrefix.mk_iff pb₂ pb₁).2 ⟨t, ht⟩)).symm)
    · rw [h0, zero_mul, mul_zero]
  apply Subtype.ext
  simp only [RootedLeavittPathAlgebra.val_mul, val_rootedPathPair,
    RootedLeavittPathAlgebra.val_zero]
  rcases p₁ with ⟨wp₁, pp₁⟩
  rcases b₁ with ⟨w₁, pb₁⟩
  rcases b₂ with ⟨w₂, pb₂⟩
  have hp₁' : wp₁ = w₁ := hp₁
  subst hp₁'
  obtain rfl : hp₁ = rfl := Subsingleton.elim _ _
  exact aux wp₁ w₂ pp₁ pb₁ pb₂ q₂ hb₁ hb₂ hne

@[simp]
theorem rootedProj_mul_rootedProj_self {R : Type w} [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V} (p : RootedPath V r) :
    rootedProj (R := R) p * rootedProj p = rootedProj p :=
  rootedPathPair_mul_rootedPathPair_of_eq p p rfl p.2

theorem rootedProj_mul_rootedProj_of_ne {R : Type w} [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V}
    (B : MaximalBasis V r) {b₁ b₂ : RootedPath V r}
    (hb₁ : b₁ ∈ B.paths) (hb₂ : b₂ ∈ B.paths) (hne : b₁ ≠ b₂) :
    rootedProj (R := R) b₁ * rootedProj b₂ = 0 :=
  rootedPathPair_mul_rootedPathPair_of_ne B hb₁ hb₂ hne b₁ rfl b₂.2

/-- **Lemma 1 (`ch4-lem1`)**: For any finite maximal basis `B` of `T(G, r)`,
`∑ b ∈ B.paths, b b* = 1` in `L_R(G, r)` for every commutative ring `R`. -/
theorem sum_rootedProj_eq_one (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    {r : V} (B : MaximalBasis V r) :
    ∑ b ∈ B.paths, rootedProj (R := R) b = 1 := by
  classical
  refine MaximalBasis.induction (P := fun B => ∑ b ∈ B.paths, rootedProj (R := R) b = 1)
    ?_ ?_ B
  · rw [MaximalBasis.paths_root, Finset.sum_singleton, rootedProj_nil]
  · intro B₀ b hbB hne ih
    rw [← ih]
    let _ : ∀ v : V, Fintype (Σ w : V, v ⟶ w) := fun v => Fintype.ofFinite _
    rw [MaximalBasis.paths_simpleExpand]
    have hdisj : Disjoint (B₀.paths.erase b)
        (Finset.univ.image (fun e : Σ w : V, b.terminus ⟶ w => b.appendEdge e.2)) := by
      rw [Finset.disjoint_left]
      intro x hx hximg
      rw [Finset.mem_erase] at hx
      obtain ⟨⟨w', e'⟩, _, rfl⟩ := Finset.mem_image.1 hximg
      exact hx.1 (B₀.independent.eq_of_le hbB hx.2 (IsPrefix.appendEdge_right b e')).symm
    have herase := Finset.add_sum_erase B₀.paths (fun x => rootedProj (R := R) x) hbB
    rw [Finset.sum_union hdisj, add_comm, ← herase]
    congr 1
    have hinj : Set.InjOn (fun e : Σ w : V, b.terminus ⟶ w => b.appendEdge e.2)
        (Finset.univ : Finset (Σ w : V, b.terminus ⟶ w)) := by
      intro ⟨w₁, e₁⟩ _ ⟨w₂, e₂⟩ _ heq
      obtain ⟨_, hw, he⟩ := RootedPath.appendEdge_inj heq
      subst hw
      cases eq_of_heq he
      rfl
    rw [Finset.sum_image hinj]
    apply Subtype.ext
    rw [RootedLeavittPathAlgebra.val_sum, val_rootedProj]
    have hreg : Quiver.IsRegularVertex b.terminus := ⟨hne, Fintype.finite inferInstance⟩
    have hck2 := Quiver.RowFiniteLeavittPathAlgebra.sum_arrow_mul_ghost (k := R) hreg
    have huniv : (@Set.finite_univ (Quiver.Star b.terminus)
        (Quiver.isRegularVertex_iff_nonempty_star.mp hreg).2).toFinset = Finset.univ := by
      ext x; simp
    rw [huniv] at hck2
    have hterm : ∀ (b' : RootedPath V r) {w : V} (e : b'.terminus ⟶ w),
        (rootedProj (R := R) (b'.appendEdge e)).1 =
          realPath (k := R) b'.2 * arrow e * (ghost e * ghostPath b'.2) := by
      intro b' w e
      have hr : realPath (k := R) (b'.appendEdge e).2 = realPath b'.2 * arrow e := by
        have hcons : ∀ {a x y z : V} (hx : x = y) (p : Quiver.Path a x) (f : y ⟶ z),
            realPath (k := R) (p.cons (hx ▸ f)) = realPath p * arrow f := by
          rintro _ _ _ _ rfl p f; exact realPath_cons p f
        exact hcons (rfl : b'.1 = b'.terminus) b'.2 e
      have hg : ghostPath (k := R) (b'.appendEdge e).2 = ghost e * ghostPath b'.2 := by
        have hcons : ∀ {a x y z : V} (hx : x = y) (p : Quiver.Path a x) (f : y ⟶ z),
            ghostPath (k := R) (p.cons (hx ▸ f)) = ghost f * ghostPath p := by
          rintro _ _ _ _ rfl p f; exact ghostPath_cons p f
        exact hcons (rfl : b'.1 = b'.terminus) b'.2 e
      rw [val_rootedProj, hr, hg]
    calc
      ∑ x : Σ w : V, b.terminus ⟶ w, (rootedProj (R := R) (b.appendEdge x.2)).1
        = ∑ x : Σ w : V, b.terminus ⟶ w,
            realPath (k := R) b.2 * (arrow x.2 * ghost x.2) * ghostPath b.2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hterm b x.2]
          simp only [mul_assoc]
      _ = realPath (k := R) b.2 *
            (∑ x : Σ w : V, b.terminus ⟶ w, arrow x.2 * ghost x.2) * ghostPath b.2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = realPath (k := R) b.2 * vertex b.terminus * ghostPath b.2 := by rw [hck2]
      _ = realPath (k := R) b.2 * ghostPath b.2 := by
          rw [RootedPath.terminus_def, realPath_mul_vertex]

private theorem path_eq_of_length_zero {V : Type u} [Quiver.{v} V] {a b : V}
    {p₁ p₂ : Quiver.Path a b} (h₁ : p₁.length = 0) (h₂ : p₂.length = 0) : p₁ = p₂ := by
  obtain rfl := Quiver.Path.eq_of_length_zero p₁ h₁
  exact (Quiver.Path.eq_nil_of_length_zero p₁ h₁).trans
    (Quiver.Path.eq_nil_of_length_zero p₂ h₂).symm

/-- **Lemma 2 (`ch4-lem2`, general independent-set form)**: For any finite prefix-independent set
`S` of rooted paths in `T(G, r)`, the family `{b p* | b ∈ S, p ∈ W(G, r), T(b) = T(p)}` is
`R`-linearly independent in `L_R(G, r)`. -/
theorem linearIndependent_rootedPathPair_left_of_isIndependent (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V}
    (S : Finset (RootedPath V r)) (hind : IsIndependent (S : Set (RootedPath V r))) :
    LinearIndependent R
      (fun x : Σ b : S, Quiver.Path r b.1.terminus =>
        rootedPathPair (R := R) x.1.1 x.2) := by
  classical
  refine linearIndependent_iff.2 fun l hl => ?_
  rw [Finsupp.linearCombination_apply] at hl
  ext ⟨⟨b₀, hb₀B⟩, p₀⟩
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  have hval := congrArg
    (fun a : RootedLeavittPathAlgebra R V r => ghostPath (k := R) b₀.2 * a.1) hl
  rw [RootedLeavittPathAlgebra.val_zero, mul_zero, Finsupp.sum,
    RootedLeavittPathAlgebra.val_sum, Finset.mul_sum] at hval
  simp only [RootedLeavittPathAlgebra.val_smul, val_rootedPathPair] at hval
  have hcollapse : (∑ x ∈ l.support,
      ghostPath (k := R) b₀.2 * (l x • (realPath x.1.1.2 * ghostPath x.2))) =
      ∑ x ∈ l.support.filter (fun x => x.1.1 = b₀), l x • ghostPath (k := R) x.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_smul_comm, ← mul_assoc]
    by_cases hbx : x.1.1 = b₀
    · rw [ite_eq_left hbx]
      rcases x with ⟨⟨b, hbB⟩, px⟩
      dsimp only at hbx px
      subst hbx
      change l ⟨⟨b, hbB⟩, px⟩ • (ghostPath b.2 * realPath b.2 * ghostPath px) =
        l ⟨⟨b, hbB⟩, px⟩ • ghostPath px
      rw [ghostPath_mul_realPath_self]
      change l ⟨⟨b, hbB⟩, px⟩ • (vertex (⟨b, hbB⟩ : S).1.terminus * ghostPath px) =
        l ⟨⟨b, hbB⟩, px⟩ • ghostPath px
      rw [vertex_mul_ghostPath]
    · rw [ite_eq_right hbx]
      have h0 : ghostPath (k := R) b₀.2 * realPath x.1.1.2 = 0 := by
        rcases b₀ with ⟨wb₀, pb₀⟩
        rcases x with ⟨⟨⟨wb, pb⟩, hbB⟩, px⟩
        dsimp only at hbx
        rcases ghostPath_mul_realPath_trichotomy (k := R) pb₀ pb with ⟨t, ht⟩ | ⟨t, ht⟩ | h0
        · exfalso
          exact hbx (hind.eq_of_le hb₀B hbB ((IsPrefix.mk_iff pb₀ pb).2 ⟨t, ht⟩)).symm
        · exfalso
          exact hbx (hind.eq_of_le hbB hb₀B ((IsPrefix.mk_iff pb pb₀).2 ⟨t, ht⟩))
        · exact h0
      rw [h0, zero_mul, smul_zero]
  rw [hcollapse] at hval
  let toBasis : (Σ b : S, Quiver.Path r b.1.terminus) → PathBasisElement V :=
    fun x => if hp : 0 < x.2.length then .inr (.inr ⟨r, x.1.1.terminus, x.2, ⟨hp⟩⟩) else .inl r
  have hinj : Set.InjOn toBasis
      (l.support.filter (fun x => x.1.1 = b₀) :
        Set (Σ b : S, Quiver.Path r b.1.terminus)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
    have hb_eq : x₁.1 = x₂.1 := Subtype.ext (hx₁.2.trans hx₂.2.symm)
    rcases x₁ with ⟨b₁, p₁⟩
    rcases x₂ with ⟨b₂, p₂⟩
    dsimp only at hb_eq
    subst hb_eq
    congr 1
    dsimp only [toBasis] at heq
    by_cases hp₁ : 0 < p₁.length <;> by_cases hp₂ : 0 < p₂.length <;>
      simp only [hp₁, hp₂, ↓reduceDIte] at heq
    · injection heq with h1
      injection h1 with h2
      injection h2 with _ h3
      injection h3 with _ h4
      exact congrArg
        (fun z : Σ p : Quiver.Path r b₁.1.terminus, PLift (0 < p.length) => z.1) h4
    · cases heq
    · cases heq
    · exact path_eq_of_length_zero (Nat.eq_zero_of_not_pos hp₁) (Nat.eq_zero_of_not_pos hp₂)
  have hval' : (∑ x ∈ l.support.filter (fun x => x.1.1 = b₀),
      l x • pathBasisVal R (toBasis x)) = 0 := by
    rw [← hval]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [toBasis]
    rcases x with ⟨⟨⟨wx, px⟩, hxB⟩, qx⟩
    split_ifs with hp
    · rfl
    · have hq0 : qx.length = 0 := Nat.eq_zero_of_not_pos hp
      have hw : r = wx := Quiver.Path.eq_of_length_zero qx hq0
      subst hw
      obtain rfl := Quiver.Path.eq_nil_of_length_zero qx hq0
      rfl
  have hinj' : Function.Injective
      (fun x : (l.support.filter (fun x => x.1.1 = b₀)) => toBasis x.1) :=
    fun a b hab => Subtype.ext (hinj a.2 b.2 hab)
  have hlin := Fintype.linearIndependent_iff.1
    ((linearIndependent_pathBasisVal R V).comp
      (fun x : (l.support.filter (fun x => x.1.1 = b₀)) => toBasis x.1) hinj')
  have hsum_sub : (∑ x : (l.support.filter (fun x => x.1.1 = b₀)),
      l x.1 • pathBasisVal R (toBasis x.1)) = 0 := by
    rw [← hval']
    exact Finset.sum_coe_sort (l.support.filter (fun x => x.1.1 = b₀))
      (fun x => l x • pathBasisVal R (toBasis x))
  by_cases hmem : (⟨⟨b₀, hb₀B⟩, p₀⟩ : Σ b : S, Quiver.Path r b.1.terminus) ∈
      l.support.filter (fun x => x.1.1 = b₀)
  · exact hlin (fun x => l x.1) hsum_sub ⟨⟨⟨b₀, hb₀B⟩, p₀⟩, hmem⟩
  · rw [Finset.mem_filter, not_and] at hmem
    exact Finsupp.notMem_support_iff.1 (fun hs => hmem hs rfl)

/-- **Lemma 2 (`ch4-lem2`, first claim)**: For any finite maximal basis `B` of `T(G, r)`, the set
`{b p* | b ∈ B, p ∈ W(G, r), T(b) = T(p)}` is `R`-linearly independent in `L_R(G, r)`. -/
theorem linearIndependent_rootedPathPair_left (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V} (B : MaximalBasis V r) :
    LinearIndependent R
      (fun x : Σ b : B.paths, Quiver.Path r b.1.terminus =>
        rootedPathPair (R := R) x.1.1 x.2) :=
  linearIndependent_rootedPathPair_left_of_isIndependent R B.paths B.independent

/-- **Lemma 2 (`ch4-lem2`, second claim)**: For any finite maximal basis `B` of `T(G, r)`, the set
`{p b* | b ∈ B, p ∈ W(G, r), T(b) = T(p)}` is `R`-linearly independent in `L_R(G, r)`. -/
theorem linearIndependent_rootedPathPair_right (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V} (B : MaximalBasis V r) :
    LinearIndependent R
      (fun x : Σ b : B.paths, Quiver.Path r b.1.terminus =>
        star (rootedPathPair (R := R) x.1.1 x.2)) := by
  refine linearIndependent_iff.2 fun l hl => ?_
  have hl' : Finsupp.linearCombination R
      (fun x : Σ b : B.paths, Quiver.Path r b.1.terminus =>
        rootedPathPair (R := R) x.1.1 x.2) l = 0 := by
    apply Subtype.ext
    have h0 := congrArg
      (fun a : RootedLeavittPathAlgebra R V r => invol R V a.1) hl
    rw [RootedLeavittPathAlgebra.val_zero, map_zero] at h0
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h0 ⊢
    rw [RootedLeavittPathAlgebra.val_sum, RootedLeavittPathAlgebra.val_zero, ← h0]
    simp only [RootedLeavittPathAlgebra.val_sum, RootedLeavittPathAlgebra.val_smul,
      RootedLeavittPathAlgebra.val_star, map_sum, map_smul, invol_invol]
  exact linearIndependent_iff.1 (linearIndependent_rootedPathPair_left R B) l hl'

/-- Product decomposition of `rootedPathPair (m.append t) (n.comp t)`. -/
theorem val_rootedPathPair_append {R : Type w} [CommRing R] {V : Type u} [Quiver.{v} V]
    {r : V} (m : RootedPath V r) (n : Quiver.Path r m.terminus) {w : V}
    (t : Quiver.Path m.terminus w) :
    (rootedPathPair (R := R) (m.append t) (n.comp t)).1 =
      realPath (k := R) m.2 * (realPath t * ghostPath t) * ghostPath n := by
  have hcomp : ∀ {a b b' c : V} (hb : b = b') (p : Quiver.Path a b) (q : Quiver.Path b' c),
      realPath (k := R) (p.comp (hb ▸ q)) = realPath p * realPath q := by
    rintro _ _ _ _ rfl p q; exact realPath_comp p q
  have hg : ghostPath (k := R) (n.comp t) = ghostPath t * ghostPath n := ghostPath_comp n t
  have hr : realPath (k := R) (m.append t).2 = realPath m.2 * realPath t :=
    hcomp (rfl : m.1 = m.terminus) m.2 t
  rw [val_rootedPathPair]
  change realPath (k := R) (m.append t).2 * ghostPath (n.comp t) = _
  rw [hr, hg]
  simp only [mul_assoc]

/-- **Lemma 2.1 (`ch4-lem2.1`, first claim)**: If `x = ∑ i ∈ s, k i • m_i n_i*` and a finite
maximal basis `B` refines every `m_i`, then `x` lies in the `R`-span of
`{b p* | b ∈ B, p ∈ W(G, r), T(b) = T(p)}`. -/
theorem mem_span_rootedPathPair_left_of_refines (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] [∀ v : V, Finite (Σ w : V, v ⟶ w)] {r : V}
    {ι : Type*} (s : Finset ι) (k : ι → R)
    (m : ι → RootedPath V r) (n : ∀ i, Quiver.Path r (m i).terminus)
    (B : MaximalBasis V r) (href : ∀ i ∈ s, ∃ b ∈ B.paths, m i ≼ₚ b) :
    (∑ i ∈ s, k i • rootedPathPair (R := R) (m i) (n i)) ∈
      Submodule.span R (Set.range fun x : Σ b : B.paths, Quiver.Path r b.1.terminus =>
        rootedPathPair (R := R) x.1.1 x.2) := by
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  let Bm : MaximalBasis V (m i).terminus := B.suffixBasis (m i) (href i hi)
  have h1 : ∑ t ∈ Bm.paths, rootedProj (R := R) t = 1 := sum_rootedProj_eq_one R Bm
  have hdecomp : rootedPathPair (R := R) (m i) (n i) =
      ∑ t ∈ Bm.paths, rootedPathPair (R := R) ((m i).append t.2) ((n i).comp t.2) := by
    apply Subtype.ext
    have h1' := congrArg
      (fun a : RootedLeavittPathAlgebra R V (m i).terminus =>
        realPath (k := R) (m i).2 * a.1 * ghostPath (n i)) h1
    simp only [RootedLeavittPathAlgebra.val_one,
      RootedLeavittPathAlgebra.val_sum, val_rootedProj, Finset.mul_sum, Finset.sum_mul] at h1'
    have hmi : realPath (k := R) (m i).2 * vertex (m i).terminus =
        realPath (k := R) (m i).2 := by
      have hrv : ∀ {a x y : V} (hx : x = y) (p : Quiver.Path a x),
          realPath (k := R) p * vertex y = realPath p := by
        rintro _ _ _ rfl p; exact realPath_mul_vertex p
      exact hrv (rfl : (m i).1 = (m i).terminus) (m i).2
    rw [val_rootedPathPair, ← hmi, ← h1', RootedLeavittPathAlgebra.val_sum]
    exact Finset.sum_congr rfl fun t _ => (val_rootedPathPair_append (m i) (n i) t.2).symm
  rw [hdecomp]
  refine Submodule.sum_mem _ fun t ht => Submodule.subset_span ?_
  have hbmem : (m i).append t.2 ∈ B.paths := (B.mem_suffixBasis_iff (m i) (href i hi) t).1 ht
  exact ⟨⟨⟨(m i).append t.2, hbmem⟩, (n i).comp t.2⟩, rfl⟩

/-- **Lemma 2.1 (`ch4-lem2.1`, second claim)**: If `x = ∑ i ∈ s, k i • m_i n_i*` and a finite
maximal basis `B` refines every `n_i`, then `x` lies in the `R`-span of
`{p b* | b ∈ B, p ∈ W(G, r), T(b) = T(p)}`. -/
theorem mem_span_rootedPathPair_right_of_refines (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] [∀ v : V, Finite (Σ w : V, v ⟶ w)] {r : V}
    {ι : Type*} (s : Finset ι) (k : ι → R)
    (m : ι → RootedPath V r) (n : ∀ i, Quiver.Path r (m i).terminus)
    (B : MaximalBasis V r)
    (href : ∀ i ∈ s, ∃ b ∈ B.paths, (⟨(m i).terminus, n i⟩ : RootedPath V r) ≼ₚ b) :
    (∑ i ∈ s, k i • rootedPathPair (R := R) (m i) (n i)) ∈
      Submodule.span R (Set.range fun x : Σ b : B.paths, Quiver.Path r b.1.terminus =>
        star (rootedPathPair (R := R) x.1.1 x.2)) := by
  have hleft := mem_span_rootedPathPair_left_of_refines R s k
    (fun i => (⟨(m i).terminus, n i⟩ : RootedPath V r)) (fun i => (m i).2) B href
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hleft ⊢
  obtain ⟨c, hc⟩ := hleft
  refine ⟨c, ?_⟩
  apply Subtype.ext
  have h1 : ∀ i, invol R V (rootedPathPair (R := R) ⟨(m i).terminus, n i⟩ (m i).2).1 =
      (rootedPathPair (R := R) (m i) (n i)).1 := fun i => by
    change invol R V (realPath (k := R) (n i) * ghostPath (m i).2) =
      realPath (k := R) (m i).2 * ghostPath (n i)
    rw [invol_mul, invol_ghostPath, invol_realPath]
  have hstar := congrArg
    (fun a : RootedLeavittPathAlgebra R V r => invol R V a.1) hc
  rw [Finsupp.sum, RootedLeavittPathAlgebra.val_sum, map_sum,
    RootedLeavittPathAlgebra.val_sum, map_sum] at hstar
  simp only [RootedLeavittPathAlgebra.val_smul, map_smul, h1] at hstar
  rw [Finsupp.sum, RootedLeavittPathAlgebra.val_sum, RootedLeavittPathAlgebra.val_sum]
  simp only [RootedLeavittPathAlgebra.val_smul, RootedLeavittPathAlgebra.val_star]
  exact hstar

/-- **Lemma 2.5 (`ch4-lem2.5`, vanishing claim, sharp diagonal form)**: If
`∑ m ∈ M, ∑ n ∈ N, k m n • rootedMonomial m n = 0` and `p : RootedPath V r` is prefix-maximal in
`M ∪ N` (`∀ m ∈ M ∪ N, ¬ (p ≼ₚ m ∧ p ≠ m)`), then the diagonal sum
`∑ m ∈ (M ∩ N).filter (· ≼ₚ p), k m m` vanishes. (See `Papers/arxiv-2504.01363/README.md`
`## Formalization Notes` for why off-diagonal terms `m ≠ n` with `m, n ≼ₚ p` drop out of the
degree-0 projection.) -/
theorem sum_prefix_coeff_eq_zero (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V} [DecidableEq (RootedPath V r)]
    (M N : Finset (RootedPath V r)) (k : RootedPath V r → RootedPath V r → R)
    (hsum : ∑ m ∈ M, ∑ n ∈ N, k m n • rootedMonomial (R := R) m n = 0)
    (p : RootedPath V r) [DecidablePred (· ≼ₚ p)]
    (hmax : ∀ m ∈ M ∪ N, ¬ (p ≼ₚ m ∧ p ≠ m)) :
    ∑ m ∈ (M ∩ N).filter (· ≼ₚ p), k m m = 0 := by
  classical
  by_cases hnt : Nontrivial R
  · have := hnt
    have hval := congrArg
      (fun a : RootedLeavittPathAlgebra R V r =>
        ghostPath (k := R) p.2 * a.1 * realPath p.2) hsum
    simp only [RootedLeavittPathAlgebra.val_zero, mul_zero, zero_mul,
      RootedLeavittPathAlgebra.val_sum, RootedLeavittPathAlgebra.val_smul,
      Finset.mul_sum, Finset.sum_mul] at hval
    have hnot_pre : ∀ {m : RootedPath V r}, m ∈ M ∪ N → ¬ (m ≼ₚ p) →
        ghostPath (k := R) p.2 * realPath m.2 = 0 := by
      intro m hm hnot
      rcases ghostPath_mul_realPath_trichotomy (k := R) p.2 m.2 with ⟨t, ht⟩ | ⟨t, ht⟩ | h0
      · exfalso
        have hpm : p ≼ₚ m := (IsPrefix.mk_iff p.2 m.2).2 ⟨t, ht⟩
        have hne : p ≠ m := fun h => hnot (h ▸ IsPrefix.refl p)
        exact hmax m hm ⟨hpm, hne⟩
      · exfalso
        exact hnot ((IsPrefix.mk_iff m.2 p.2).2 ⟨t, ht⟩)
      · exact h0
    have hterm : ∀ m ∈ M, ∀ n ∈ N,
        ghostPath (k := R) p.2 * (k m n • (rootedMonomial (R := R) m n).1) * realPath p.2 =
          if m ≼ₚ p ∧ n ≼ₚ p then
            k m n • (ghostPath (k := R) p.2 * (rootedMonomial (R := R) m n).1 * realPath p.2)
          else 0 := by
      intro m hm n hn
      by_cases hmp : m ≼ₚ p
      · by_cases hnp : n ≼ₚ p
        · rw [ite_eq_left ⟨hmp, hnp⟩, mul_smul_comm, smul_mul_assoc]
        · rw [ite_eq_right (fun h => hnp h.2)]
          by_cases hterm_eq : m.terminus = n.terminus
          · rw [val_rootedMonomial_of_eq hterm_eq]
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
            have h0 : ghostPath (k := R) (rootedPathOfTerminus hterm_eq) * realPath p.2 = 0 := by
              have h0' := congrArg (invol R V) (hnot_pre (Finset.mem_union_right M hn) hnp)
              rw [invol_mul, invol_realPath, invol_ghostPath, map_zero] at h0'
              rcases m with ⟨wm, pm⟩
              rcases n with ⟨wn, pn⟩
              have hterm_eq' : wm = wn := hterm_eq
              subst hterm_eq'
              exact h0'
            simp only [h0, mul_zero, smul_zero]
          · rw [val_rootedMonomial_of_ne hterm_eq, smul_zero, mul_zero, zero_mul]
      · rw [ite_eq_right (fun h => hmp h.1)]
        by_cases hterm_eq : m.terminus = n.terminus
        · rw [val_rootedMonomial_of_eq hterm_eq]
          simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc]
          rw [hnot_pre (Finset.mem_union_left N hm) hmp, zero_mul, zero_mul, smul_zero]
        · rw [val_rootedMonomial_of_ne hterm_eq, smul_zero, mul_zero, zero_mul]
    have hprefix_term : ∀ m : RootedPath V r, m ≼ₚ p → ∀ n : RootedPath V r, n ≼ₚ p →
        (DirectSum.decompose (unweightedGrading R V)
          (ghostPath (k := R) p.2 * (rootedMonomial (R := R) m n).1 * realPath p.2) 0 :
          Quiver.RowFiniteLeavittPathAlgebra R V) =
        if m = n then vertex p.terminus else 0 := by
      intro m hmp n hnp
      rcases p with ⟨wp, pp⟩
      rcases m with ⟨wm, pm⟩
      rcases n with ⟨wn, pn⟩
      obtain ⟨rm, hp1⟩ := (IsPrefix.mk_iff pm pp).1 hmp
      obtain ⟨rn, hp2⟩ := (IsPrefix.mk_iff pn pp).1 hnp
      subst hp1
      by_cases hwm : wm = wn
      · subst hwm
        have htrm : RootedPath.terminus (V := V) (r := r) ⟨wm, pm⟩ =
            RootedPath.terminus (V := V) (r := r) ⟨wm, pn⟩ := rfl
        rw [val_rootedMonomial_of_eq htrm]
        have hcalc : ghostPath (k := R) (pm.comp rm) * (realPath pm * ghostPath pn) *
            realPath (pm.comp rm) = ghostPath rm * realPath rn := by
          calc
            ghostPath (k := R) (pm.comp rm) * (realPath pm * ghostPath pn) * realPath (pm.comp rm)
              = (ghostPath (k := R) (pm.comp rm) * realPath pm) *
                  (ghostPath pn * realPath (pm.comp rm)) := by simp only [mul_assoc]
            _ = ghostPath rm * realPath rn := by
                  rw [ghostPath_comp_mul_realPath, hp2, ghostPath_mul_realPath_comp]
        have harg : ghostPath (k := R) (⟨wp, pm.comp rm⟩ : RootedPath V r).2 *
            (realPath (⟨wm, pm⟩ : RootedPath V r).2 * ghostPath (rootedPathOfTerminus htrm)) *
            realPath (⟨wp, pm.comp rm⟩ : RootedPath V r).2 = ghostPath rm * realPath rn := hcalc
        rw [harg]
        rcases ghostPath_mul_realPath_trichotomy (k := R) rm rn with ⟨t, ht⟩ | ⟨t, ht⟩ | h0
        · by_cases ht0 : t.length = 0
          · obtain rfl := Quiver.Path.eq_nil_of_length_zero t ht0
            rw [Quiver.Path.comp_nil] at ht
            subst ht
            obtain rfl := Quiver.Path.comp_inj_left.1 hp2
            rw [ghostPath_mul_realPath_self, ite_eq_left rfl,
              DirectSum.decompose_of_mem_same _ (vertex_mem_unweightedGrading _)]
            rfl
          · have htpos : 0 < t.length := Nat.pos_of_ne_zero ht0
            have hne : (⟨wm, pm⟩ : RootedPath V r) ≠ ⟨wm, pn⟩ := by
              intro h; injection h with _ hq; subst hq
              have hlen := congrArg Quiver.Path.length hp2
              rw [ht] at hlen; simp only [Quiver.Path.length_comp] at hlen; omega
            rw [ht, ghostPath_mul_realPath_comp, ite_eq_right hne, DirectSum.decompose_of_mem_ne _
              (realPath_mem_unweightedGrading t) (by omega)]
        · by_cases ht0 : t.length = 0
          · obtain rfl := Quiver.Path.eq_nil_of_length_zero t ht0
            rw [Quiver.Path.comp_nil] at ht
            subst ht
            obtain rfl := Quiver.Path.comp_inj_left.1 hp2
            rw [ghostPath_mul_realPath_self, ite_eq_left rfl,
              DirectSum.decompose_of_mem_same _ (vertex_mem_unweightedGrading _)]
            rfl
          · have htpos : 0 < t.length := Nat.pos_of_ne_zero ht0
            have hne : (⟨wm, pm⟩ : RootedPath V r) ≠ ⟨wm, pn⟩ := by
              intro h; injection h with _ hq; subst hq
              have hlen := congrArg Quiver.Path.length hp2
              rw [ht] at hlen; simp only [Quiver.Path.length_comp] at hlen; omega
            rw [ht, ghostPath_comp_mul_realPath, ite_eq_right hne, DirectSum.decompose_of_mem_ne _
              (ghostPath_mem_unweightedGrading t) (by omega)]
        · rw [h0, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero,
            ite_eq_right]
          intro h; injection h with _ hq; subst hq
          have hrm_eq : rm = rn := Quiver.Path.comp_inj_right.1 hp2
          subst hrm_eq
          rw [ghostPath_mul_realPath_self] at h0
          exact vertex_ne_zero (k := R) wp h0
      · have hne : (⟨wm, pm⟩ : RootedPath V r) ≠ ⟨wn, pn⟩ := fun h =>
          hwm (congrArg (RootedPath.terminus (V := V) (r := r)) h)
        have hterm_ne : RootedPath.terminus (V := V) (r := r) ⟨wm, pm⟩ ≠
            RootedPath.terminus (V := V) (r := r) ⟨wn, pn⟩ := by
          rw [RootedPath.terminus_mk, RootedPath.terminus_mk]
          exact hwm
        rw [val_rootedMonomial_of_ne hterm_ne, ite_eq_right hne, mul_zero, zero_mul,
          DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
    have hdeg0 := congrArg (fun a => (DirectSum.decompose (unweightedGrading R V) a 0 :
      Quiver.RowFiniteLeavittPathAlgebra R V)) hval
    have hM := directSum_decompose_unweightedGrading_sum R M (fun x => ∑ i ∈ N,
      ghostPath (k := R) p.2 * (k x i • (rootedMonomial (R := R) x i).1) * realPath p.2) 0
    rw [hM, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero] at hdeg0
    have hsum_deg0 :
        (∑ m ∈ (M ∩ N).filter (· ≼ₚ p), k m m) • vertex (k := R) p.terminus = 0 := by
      have hfilter : (∑ m ∈ (M ∩ N).filter (· ≼ₚ p), k m m • vertex (k := R) p.terminus) =
          ∑ m ∈ M, if m ∈ N then
            (if m ≼ₚ p then k m m • vertex (k := R) p.terminus else 0) else 0 := by
        rw [Finset.sum_filter,
          ← Finset.sum_subset (Finset.inter_subset_left (s₁ := M) (s₂ := N))]
        · refine Finset.sum_congr rfl fun m hm => ?_
          rw [ite_eq_left (Finset.mem_inter.1 hm).2]
        · intro m hmM hmMN
          exact ite_eq_right (fun h => hmMN (Finset.mem_inter.2 ⟨hmM, h⟩))
      rw [Finset.sum_smul, ← hdeg0, hfilter]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [directSum_decompose_unweightedGrading_sum]
      by_cases hmp : m ≼ₚ p
      · by_cases hmN : m ∈ N
        · rw [ite_eq_left hmN, ite_eq_left hmp, Finset.sum_eq_single m]
          · rw [hterm m hm m hmN, ite_eq_left ⟨hmp, hmp⟩, DirectSum.decompose_smul,
              DirectSum.smul_apply, Submodule.coe_smul, hprefix_term m hmp m hmp, ite_eq_left rfl]
          · intro n hn hne
            rw [hterm m hm n hn]
            by_cases hnp : n ≼ₚ p
            · rw [ite_eq_left ⟨hmp, hnp⟩, DirectSum.decompose_smul, DirectSum.smul_apply,
                Submodule.coe_smul, hprefix_term m hmp n hnp, ite_eq_right hne.symm, smul_zero]
            · rw [ite_eq_right (fun h => hnp h.2), DirectSum.decompose_zero,
                DirectSum.zero_apply, ZeroMemClass.coe_zero]
          · intro hnot; exact False.elim (hnot hmN)
        · rw [ite_eq_right hmN]
          symm
          refine Finset.sum_eq_zero fun n hn => ?_
          rw [hterm m hm n hn]
          by_cases hnp : n ≼ₚ p
          · have hmn : m ≠ n := fun h => hmN (h ▸ hn)
            rw [ite_eq_left ⟨hmp, hnp⟩, DirectSum.decompose_smul, DirectSum.smul_apply,
              Submodule.coe_smul, hprefix_term m hmp n hnp, ite_eq_right hmn, smul_zero]
          · rw [ite_eq_right (fun h => hnp h.2), DirectSum.decompose_zero,
              DirectSum.zero_apply, ZeroMemClass.coe_zero]
      · rw [show (if m ∈ N then (if m ≼ₚ p then k m m • vertex (k := R) p.terminus else 0)
            else 0) = 0 by by_cases hmN : m ∈ N <;> simp [hmp, hmN]]
        symm
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [hterm m hm n hn, ite_eq_right (fun h => hmp h.1), DirectSum.decompose_zero,
          DirectSum.zero_apply, ZeroMemClass.coe_zero]
    rwa [smul_vertex_eq_zero_iff] at hsum_deg0
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h10 : (1 : R) = 0 := Subsingleton.elim 1 0
    have hz : ∀ x : R, x = 0 := fun x => by rw [← one_mul x, h10, zero_mul]
    exact hz _

/-- **Lemma 2.5 (`ch4-lem2.5`, independent-basis corollary)**: When `M = N` is independent
(for instance a finite maximal basis), the full double sum over prefixes of `p` reduces to the
diagonal sum and therefore vanishes. -/
theorem sum_prefix_coeff_eq_zero_of_independent (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V}
    (B : Finset (RootedPath V r)) (hind : IsIndependent (B : Set (RootedPath V r)))
    (k : RootedPath V r → RootedPath V r → R)
    (hsum : ∑ m ∈ B, ∑ n ∈ B, k m n • rootedMonomial (R := R) m n = 0)
    (p : RootedPath V r) [DecidablePred (· ≼ₚ p)]
    (hmax : ∀ m ∈ B, ¬ (p ≼ₚ m ∧ p ≠ m)) :
    ∑ m ∈ B.filter (· ≼ₚ p), ∑ n ∈ B.filter (· ≼ₚ p), k m n = 0 := by
  classical
  have hdiag := sum_prefix_coeff_eq_zero R B B k hsum p
    (by simpa [Finset.union_self] using hmax)
  rw [Finset.inter_self, Finset.filter_congr_decidable] at hdiag
  rw [← hdiag]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_eq_single m]
  · intro n hn hne
    rw [Finset.mem_filter] at hm hn
    exact False.elim (hne ((IsPrefix.totality hm.2 hn.2).elim
      (fun h => (hind.eq_of_le hm.1 hn.1 h).symm) (fun h => hind.eq_of_le hn.1 hm.1 h)))
  · intro hnot; exact False.elim (hnot hm)

/-- **Lemma 2.5 (`ch4-lem2.5`, equality claim, sharp diagonal form)**: If
`∑ m ∈ M, ∑ n ∈ N, l m n • rootedMonomial m n = ∑ m ∈ M, ∑ n ∈ N, j m n • rootedMonomial m n`
and `p` is prefix-maximal in `M ∪ N`, then
`∑ m ∈ (M ∩ N).filter (· ≼ₚ p), l m m = ∑ m ∈ (M ∩ N).filter (· ≼ₚ p), j m m`. -/
theorem sum_prefix_coeff_eq (R : Type w) [CommRing R]
    {V : Type u} [Quiver.{v} V] {r : V} [DecidableEq (RootedPath V r)]
    (M N : Finset (RootedPath V r)) (l j : RootedPath V r → RootedPath V r → R)
    (heq : ∑ m ∈ M, ∑ n ∈ N, l m n • rootedMonomial (R := R) m n =
      ∑ m ∈ M, ∑ n ∈ N, j m n • rootedMonomial (R := R) m n)
    (p : RootedPath V r) [DecidablePred (· ≼ₚ p)]
    (hmax : ∀ m ∈ M ∪ N, ¬ (p ≼ₚ m ∧ p ≠ m)) :
    ∑ m ∈ (M ∩ N).filter (· ≼ₚ p), l m m =
      ∑ m ∈ (M ∩ N).filter (· ≼ₚ p), j m m := by
  have hdiff : ∑ m ∈ M, ∑ n ∈ N, (l m n - j m n) • rootedMonomial (R := R) m n = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
  have h0 := sum_prefix_coeff_eq_zero R M N (fun m n => l m n - j m n) hdiff p hmax
  simp only [Finset.sum_sub_distrib, sub_eq_zero] at h0
  exact h0

end RootedAlgebra

end Papers.arxiv_2504_01363
