module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Green, Yadunand Sreelesh, Saanvi
   Arora, "Enumeration formulas for (3, 6)-fullerenes", arXiv:2501.09170 (v3),
   https://arxiv.org/abs/2501.09170, DOI: https://doi.org/10.61091/ars167-01. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09170.SphericalEquivariance

/-!
# Automorphism Lifting on the Hexagonal Grid and Trihex Quotient Graphs

This module defines spherical trihex embeddings and orientation-preserving and orientation-reversing
automorphisms of the quotient trihex graph `trihexGraph sig`, and proves unique lifting of graph
automorphisms to hexagonal-grid isometries (Sections 3 and 6 of `arXiv:2501.09170v3`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_09170

open scoped Papers.arxiv_2501_09170


/-! ### Spherical Trihex Embeddings and Symmetry Predicates -/

/-- A spherical embedding of the trihex with signature `sig` on `UnitSphere2`, comprising a
homeomorphism `OrbifoldQuotient sig ≃ₜ UnitSphere2` together with an injective placement of
`TrihexVertex sig` compatible with the orbifold projection. -/
structure SphericalTrihexEmbedding (sig : Signature) where
  /-- Underlying topological homeomorphism from the orbifold quotient to the unit sphere. -/
  ψ : OrbifoldQuotient sig ≃ₜ UnitSphere2
  /-- Injective placement of trihex vertices on `UnitSphere2`. -/
  emb : TrihexVertex sig → UnitSphere2
  /-- The spherical vertex placement `emb` is injective. -/
  emb_injective : Function.Injective emb
  /-- Compatibility of `emb` with `ψ`, the orbifold projection `quotientMap sig`, and
  `hexVertexPoint`. -/
  emb_eq : ∀ v : HexGridVertex,
    emb (trihexVertexMk sig v) = ψ (quotientMap sig (hexVertexPoint v))

/-- Two hexagonal-grid vertices represent the same vertex in `TrihexVertex sig` iff their
embedded plane points have the same image under `quotientMap sig`. -/
lemma trihexVertexMk_eq_iff_quotientMap_eq (sig : Signature) (v₁ v₂ : HexGridVertex) :
    trihexVertexMk sig v₁ = trihexVertexMk sig v₂ ↔
      quotientMap sig (hexVertexPoint v₁) = quotientMap sig (hexVertexPoint v₂) := by
  constructor
  · intro h; rcases Quotient.exact h with ⟨g, hg⟩; apply Quotient.sound; refine ⟨g, ?_⟩
    change g.1 (hexVertexPoint v₂) = hexVertexPoint v₁; change g • v₂ = v₁ at hg
    rw [← hg, smul_hexGridVertex_def, hexVertexPoint_actHexGridVertex]
  · intro h; rcases Quotient.exact h with ⟨g, hg⟩
    apply Quotient.sound; refine ⟨g, hexVertexPoint_injective ?_⟩
    change g.1 (hexVertexPoint v₂) = hexVertexPoint v₁ at hg
    change hexVertexPoint (actHexGridVertex g v₂) = hexVertexPoint v₁
    rw [hexVertexPoint_actHexGridVertex]; exact hg

/-- Construct a `SphericalTrihexEmbedding sig` from any homeomorphism
`ψ : OrbifoldQuotient sig ≃ₜ UnitSphere2`. -/
@[expose] noncomputable def sphericalTrihexEmbeddingOfHomeo (sig : Signature)
    (ψ : OrbifoldQuotient sig ≃ₜ UnitSphere2) : SphericalTrihexEmbedding sig where
  ψ := ψ
  emb := Quotient.lift (fun v => ψ (quotientMap sig (hexVertexPoint v))) fun v₁ v₂ hrel => by
    rw [(trihexVertexMk_eq_iff_quotientMap_eq sig v₁ v₂).mp (Quotient.sound hrel)]
  emb_injective := fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun v₁ v₂ h =>
    (trihexVertexMk_eq_iff_quotientMap_eq sig v₁ v₂).mpr (ψ.injective h)
  emb_eq _ := rfl

/-- First cyclic neighbor of a hexagonal-grid vertex (vertical edge). -/
@[expose] def hexNbr0 (v : HexGridVertex) : HexGridVertex := (v.1, !v.2)

/-- Second cyclic neighbor of a hexagonal-grid vertex (counterclockwise by `120°`). -/
@[expose] def hexNbr1 (v : HexGridVertex) : HexGridVertex :=
  if v.2 then ((v.1.1 - 1, v.1.2 + 1), false) else ((v.1.1 + 1, v.1.2 - 1), true)

/-- Third cyclic neighbor of a hexagonal-grid vertex (counterclockwise by `240°`). -/
@[expose] def hexNbr2 (v : HexGridVertex) : HexGridVertex :=
  if v.2 then ((v.1.1 - 1, v.1.2), false) else ((v.1.1 + 1, v.1.2), true)

/-- Indexed cyclic neighbor (`0`, `1`, or `2` in counterclockwise order) in `hexGridGraph`. -/
@[expose] def hexNbr (i : Fin 3) (v : HexGridVertex) : HexGridVertex :=
  if i = 0 then hexNbr0 v else if i = 1 then hexNbr1 v else hexNbr2 v

@[simp] lemma hexNbr0_apply (v : HexGridVertex) : hexNbr0 v = (v.1, !v.2) := rfl
@[simp] lemma hexNbr1_apply (v : HexGridVertex) :
    hexNbr1 v =
      if v.2 then ((v.1.1 - 1, v.1.2 + 1), false) else ((v.1.1 + 1, v.1.2 - 1), true) := rfl
@[simp] lemma hexNbr2_apply (v : HexGridVertex) :
    hexNbr2 v = if v.2 then ((v.1.1 - 1, v.1.2), false) else ((v.1.1 + 1, v.1.2), true) := rfl
@[simp] lemma hexNbr_zero (v : HexGridVertex) : hexNbr 0 v = hexNbr0 v := rfl
@[simp] lemma hexNbr_one (v : HexGridVertex) : hexNbr 1 v = hexNbr1 v := rfl
@[simp] lemma hexNbr_two (v : HexGridVertex) : hexNbr 2 v = hexNbr2 v := rfl
lemma hexNbr0_false (c : HexCoord) : hexNbr0 (c, false) = (c, true) := rfl
lemma hexNbr0_true (c : HexCoord) : hexNbr0 (c, true) = (c, false) := rfl
lemma hexNbr1_false (c : HexCoord) : hexNbr1 (c, false) = ((c.1 + 1, c.2 - 1), true) := rfl
lemma hexNbr1_true (c : HexCoord) : hexNbr1 (c, true) = ((c.1 - 1, c.2 + 1), false) := rfl
lemma hexNbr2_false (c : HexCoord) : hexNbr2 (c, false) = ((c.1 + 1, c.2), true) := rfl
lemma hexNbr2_true (c : HexCoord) : hexNbr2 (c, true) = ((c.1 - 1, c.2), false) := rfl
lemma hexNbr_mk_zero (h : (0 : ℕ) < 3) (v : HexGridVertex) : hexNbr ⟨0, h⟩ v = hexNbr0 v := rfl
lemma hexNbr_mk_one (h : (1 : ℕ) < 3) (v : HexGridVertex) : hexNbr ⟨1, h⟩ v = hexNbr1 v := rfl
lemma hexNbr_mk_two (h : (2 : ℕ) < 3) (v : HexGridVertex) : hexNbr ⟨2, h⟩ v = hexNbr2 v := rfl

private lemma orbifoldGroup_comm_nbr (sig : Signature) (i : Fin 3) (g : orbifoldGroup sig)
    (v : HexGridVertex) : g • hexNbr i v = hexNbr i (g • v) := by
  apply hexVertexPoint_injective
  rw [smul_hexGridVertex_def, hexVertexPoint_actHexGridVertex, smul_hexGridVertex_def]
  rcases (mem_orbifoldGroup_iff sig g.1).mp g.2 with ⟨w, _, hg | hg⟩
  · have hgv : actHexGridVertex g v = ((v.1.1 + 2 * w.1, v.1.2 + 2 * w.2), v.2) :=
      hexVertexPoint_injective (by
        rw [hexVertexPoint_actHexGridVertex, hg, hexTranslate_hexVertexPoint])
    rw [hgv, hg, hexTranslate_hexVertexPoint]
    change hexVertexPoint
      (((hexNbr i v).1.1 + 2 * w.1, (hexNbr i v).1.2 + 2 * w.2), (hexNbr i v).2) = _
    apply congrArg hexVertexPoint
    fin_cases i <;> rcases v with ⟨⟨u, k⟩, b⟩ <;> cases b <;>
      (ext <;> simp <;> omega)
  · have hht_eq : g.1 = hexHalfTurn w := by
      rw [hg]; ext x r; fin_cases r <;> simp [hexTranslate_apply, hexHalfTurn_apply] <;> ring
    have hgv : actHexGridVertex g v =
        ((2 * w.1 - v.1.1, 2 * w.2 - v.1.2 - 1), !v.2) :=
      hexVertexPoint_injective (by
        rw [hexVertexPoint_actHexGridVertex, hht_eq, hexHalfTurn_hexVertexPoint])
    rw [hgv, hht_eq, hexHalfTurn_hexVertexPoint]
    change hexVertexPoint
      ((2 * w.1 - (hexNbr i v).1.1, 2 * w.2 - (hexNbr i v).1.2 - 1), !(hexNbr i v).2) = _
    apply congrArg hexVertexPoint
    fin_cases i <;> rcases v with ⟨⟨u, k⟩, b⟩ <;> cases b <;>
      (ext <;> simp <;> omega)

/-- Indexed cyclic neighbor (`0`, `1`, or `2` in counterclockwise order) on `TrihexVertex sig`. -/
@[expose] noncomputable def trihexNbr (sig : Signature) (i : Fin 3) :
    TrihexVertex sig → TrihexVertex sig :=
  Quotient.lift (fun v => trihexVertexMk sig (hexNbr i v)) fun v₁ v₂ ⟨g, hg⟩ =>
    Quotient.sound ⟨g, by
      change g • hexNbr i v₂ = hexNbr i v₁
      rw [orbifoldGroup_comm_nbr]
      exact congrArg (hexNbr i) hg⟩

@[simp] lemma trihexNbr_mk (sig : Signature) (i : Fin 3) (v : HexGridVertex) :
    trihexNbr sig i (trihexVertexMk sig v) = trihexVertexMk sig (hexNbr i v) := rfl

/-- First cyclic neighbor map on `TrihexVertex sig`. -/
@[expose] noncomputable def trihexNbr0 (sig : Signature) : TrihexVertex sig → TrihexVertex sig :=
  trihexNbr sig 0

/-- Second cyclic neighbor map on `TrihexVertex sig`. -/
@[expose] noncomputable def trihexNbr1 (sig : Signature) : TrihexVertex sig → TrihexVertex sig :=
  trihexNbr sig 1

/-- Third cyclic neighbor map on `TrihexVertex sig`. -/
@[expose] noncomputable def trihexNbr2 (sig : Signature) : TrihexVertex sig → TrihexVertex sig :=
  trihexNbr sig 2

@[simp] lemma trihexNbr0_mk (sig : Signature) (v : HexGridVertex) :
    trihexNbr0 sig (trihexVertexMk sig v) = trihexVertexMk sig (hexNbr0 v) :=
  trihexNbr_mk sig 0 v

@[simp] lemma trihexNbr1_mk (sig : Signature) (v : HexGridVertex) :
    trihexNbr1 sig (trihexVertexMk sig v) = trihexVertexMk sig (hexNbr1 v) :=
  trihexNbr_mk sig 1 v

@[simp] lemma trihexNbr2_mk (sig : Signature) (v : HexGridVertex) :
    trihexNbr2 sig (trihexVertexMk sig v) = trihexVertexMk sig (hexNbr2 v) :=
  trihexNbr_mk sig 2 v

/-- Proposition asserting that two ordered triples differ by a cyclic permutation. -/
@[expose] def IsCyclicShift3 {α : Type*} (x y : α × α × α) : Prop :=
  x = y ∨ x = (y.2.1, y.2.2, y.1) ∨ x = (y.2.2, y.1, y.2.1)

/-- Graph automorphism of `trihexGraph sig` preserving the cyclic orientation of incident
edges at every vertex. -/
@[expose] def IsOrientationPreservingTrihexAuto (sig : Signature)
    (α : trihexGraph sig ≃g trihexGraph sig) : Prop :=
  ∀ x : TrihexVertex sig,
    IsCyclicShift3 (α (trihexNbr0 sig x), α (trihexNbr1 sig x), α (trihexNbr2 sig x))
      (trihexNbr0 sig (α x), trihexNbr1 sig (α x), trihexNbr2 sig (α x))

/-- Graph automorphism of `trihexGraph sig` reversing the cyclic orientation of incident
edges at every vertex. -/
@[expose] def IsOrientationReversingTrihexAuto (sig : Signature)
    (α : trihexGraph sig ≃g trihexGraph sig) : Prop :=
  ∀ x : TrihexVertex sig,
    IsCyclicShift3 (α (trihexNbr0 sig x), α (trihexNbr2 sig x), α (trihexNbr1 sig x))
      (trihexNbr0 sig (α x), trihexNbr1 sig (α x), trihexNbr2 sig (α x))

private lemma trihexVertexMk_halfTurn_eq_iff (sig : Signature) (w : HexCoord) (v : HexGridVertex) :
    trihexVertexMk sig ((2 * w.1 - v.1.1, 2 * w.2 - v.1.2 - 1), !v.2) =
      trihexVertexMk sig v ↔ w ∈ specialLattice sig := by
  constructor
  · intro h; rcases Quotient.exact h with ⟨g, hg⟩
    have hpt : hexVertexPoint ((2 * w.1 - v.1.1, 2 * w.2 - v.1.2 - 1), !v.2) =
        g.1 (hexVertexPoint v) := by
      change g • v = _ at hg
      rw [← hg, smul_hexGridVertex_def, hexVertexPoint_actHexGridVertex]
    rcases (mem_orbifoldGroup_iff sig g.1).mp g.2 with ⟨w', hw', hg1 | hg2⟩
    · rw [hg1, hexTranslate_hexVertexPoint] at hpt
      have heq := hexVertexPoint_injective hpt; rcases v with ⟨⟨u, k⟩, b⟩; cases b <;> simp at heq
    · rw [hg2] at hpt
      have hht : ((hexHalfTurn (0, 0)).trans (hexTranslate (2 * w'.1, 2 * w'.2)))
          (hexVertexPoint v) = hexHalfTurn w' (hexVertexPoint v) := by
        ext i; fin_cases i <;> simp [hexTranslate_apply, hexHalfTurn_apply] <;> ring
      rw [hht, hexHalfTurn_hexVertexPoint] at hpt; have heq := hexVertexPoint_injective hpt
      have hwc : w' = w := Prod.ext
        (by have h1 := congrArg (fun z : HexGridVertex => z.1.1) heq; dsimp at h1; omega)
        (by have h2 := congrArg (fun z : HexGridVertex => z.1.2) heq; dsimp at h2; omega)
      rwa [← hwc]
  · intro hw; refine Quotient.sound ⟨⟨(hexHalfTurn (0, 0)).trans (hexTranslate (2 * w.1, 2 * w.2)),
      (mem_orbifoldGroup_iff sig _).mpr ⟨w, hw, Or.inr rfl⟩⟩, hexVertexPoint_injective ?_⟩
    dsimp; rw [hexVertexPoint_actHexGridVertex]
    rcases v with ⟨⟨u, k⟩, b⟩; cases b <;> ext i <;> fin_cases i <;>
      simp [hexTranslate_apply, hexHalfTurn_apply] <;> ring

private lemma specialLattice_iff_trihexCycle (sig : Signature) (c : HexCoord) :
    c ∈ specialLattice sig ↔
      trihexNbr1 sig (trihexNbr2 sig (trihexNbr0 sig (trihexVertexMk sig (c, false)))) =
        trihexVertexMk sig (c, false) := by
  have hstep : hexNbr1 (hexNbr2 (hexNbr0 (c, false))) =
      ((2 * c.1 - (c, false).1.1, 2 * c.2 - (c, false).1.2 - 1), !(c, false).2) := by
    ext <;> simp [hexNbr0, hexNbr1, hexNbr2] <;> omega
  rw [trihexNbr0_mk, trihexNbr2_mk, trihexNbr1_mk, hstep, trihexVertexMk_halfTurn_eq_iff]

private lemma hexGrid_unique_continuation {α : Type*}
    (n0 n1 n2 : α → α) (f₁ f₂ : HexGridVertex → α) (h0 : f₁ ((0, 0), false) = f₂ ((0, 0), false))
    (hs0 : ∀ v, f₁ (hexNbr0 v) = n0 (f₁ v) ∧ f₂ (hexNbr0 v) = n0 (f₂ v))
    (hs1 : ∀ v, f₁ (hexNbr1 v) = n1 (f₁ v) ∧ f₂ (hexNbr1 v) = n1 (f₂ v))
    (hs2 : ∀ v, f₁ (hexNbr2 v) = n2 (f₁ v) ∧ f₂ (hexNbr2 v) = n2 (f₂ v)) :
    ∀ v : HexGridVertex, f₁ v = f₂ v := by
  have q0 : ∀ v, f₁ v = f₂ v → f₁ (hexNbr0 v) = f₂ (hexNbr0 v) := fun v h => by
    rw [(hs0 v).1, (hs0 v).2, h]
  have q1 : ∀ v, f₁ v = f₂ v → f₁ (hexNbr1 v) = f₂ (hexNbr1 v) := fun v h => by
    rw [(hs1 v).1, (hs1 v).2, h]
  have q2 : ∀ v, f₁ v = f₂ v → f₁ (hexNbr2 v) = f₂ (hexNbr2 v) := fun v h => by
    rw [(hs2 v).1, (hs2 v).2, h]
  have hu : ∀ u : ℤ, f₁ ((u, 0), false) = f₂ ((u, 0), false) := fun u => by
    cases u with
    | ofNat m =>
      induction m with
      | zero => simpa using h0
      | succ m ih =>
        rw [show (Int.ofNat (m + 1), (0 : ℤ)) =
          (hexNbr0 (hexNbr2 ((Int.ofNat m, 0), false))).1 by simp [hexNbr0, hexNbr2]]
        exact q0 _ (q2 _ ih)
    | negSucc m =>
      induction m with
      | zero =>
        rw [show (Int.negSucc 0, (0 : ℤ)) = (hexNbr2 (hexNbr0 ((0, 0), false))).1 by
          simp [hexNbr0, hexNbr2]]; exact q2 _ (q0 _ h0)
      | succ m ih =>
        rw [show (Int.negSucc (m + 1), (0 : ℤ)) =
          (hexNbr2 (hexNbr0 ((Int.negSucc m, 0), false))).1 by simp [hexNbr0, hexNbr2]]
        exact q2 _ (q0 _ ih)
  have huk : ∀ u k : ℤ, f₁ ((u, k), false) = f₂ ((u, k), false) := fun u k => by
    cases k with
    | ofNat m =>
      revert u; induction m with
      | zero => intro u; simpa using hu u
      | succ m ih =>
        intro u
        rw [show (u, Int.ofNat (m + 1)) =
          (hexNbr1 (hexNbr0 ((u + 1, Int.ofNat m), false))).1 by simp [hexNbr0, hexNbr1]]
        exact q1 _ (q0 _ (ih (u + 1)))
    | negSucc m =>
      revert u; induction m with
      | zero =>
        intro u; rw [show (u, Int.negSucc 0) = (hexNbr0 (hexNbr1 ((u - 1, 0), false))).1 by
          simp [hexNbr0, hexNbr1]]; exact q0 _ (q1 _ (hu (u - 1)))
      | succ m ih =>
        intro u; rw [show (u, Int.negSucc (m + 1)) =
          (hexNbr0 (hexNbr1 ((u - 1, Int.negSucc m), false))).1 by simp [hexNbr0, hexNbr1]]
        exact q0 _ (q1 _ (ih (u - 1)))
  rintro ⟨⟨u, k⟩, b⟩; cases b with | false => exact huk u k | true => exact q0 _ (huk u k)

private lemma hexGrid_all_of_step (P : HexGridVertex → Prop) (h0 : P ((0, 0), false))
    (hs0 : ∀ v, P v → P (hexNbr0 v)) (hs1 : ∀ v, P v → P (hexNbr1 v))
    (hs2 : ∀ v, P v → P (hexNbr2 v)) : ∀ v : HexGridVertex, P v := by
  have hu : ∀ u : ℤ, P ((u, 0), false) := fun u => by
    cases u with
    | ofNat m =>
      induction m with
      | zero => exact h0
      | succ m ih =>
        rw [show (Int.ofNat (m + 1), (0 : ℤ)) =
          (hexNbr0 (hexNbr2 ((Int.ofNat m, 0), false))).1 by simp [hexNbr0, hexNbr2]]
        exact hs0 _ (hs2 _ ih)
    | negSucc m =>
      induction m with
      | zero =>
        rw [show (Int.negSucc 0, (0 : ℤ)) = (hexNbr2 (hexNbr0 ((0, 0), false))).1 by
          simp [hexNbr0, hexNbr2]]; exact hs2 _ (hs0 _ h0)
      | succ m ih =>
        rw [show (Int.negSucc (m + 1), (0 : ℤ)) =
          (hexNbr2 (hexNbr0 ((Int.negSucc m, 0), false))).1 by simp [hexNbr0, hexNbr2]]
        exact hs2 _ (hs0 _ ih)
  have huk : ∀ u k : ℤ, P ((u, k), false) := fun u k => by
    cases k with
    | ofNat m =>
      revert u; induction m with
      | zero => intro u; exact hu u
      | succ m ih =>
        intro u
        rw [show (u, Int.ofNat (m + 1)) =
          (hexNbr1 (hexNbr0 ((u + 1, Int.ofNat m), false))).1 by simp [hexNbr0, hexNbr1]]
        exact hs1 _ (hs0 _ (ih (u + 1)))
    | negSucc m =>
      revert u; induction m with
      | zero =>
        intro u; rw [show (u, Int.negSucc 0) = (hexNbr0 (hexNbr1 ((u - 1, 0), false))).1 by
          simp [hexNbr0, hexNbr1]]; exact hs0 _ (hs1 _ (hu (u - 1)))
      | succ m ih =>
        intro u; rw [show (u, Int.negSucc (m + 1)) =
          (hexNbr0 (hexNbr1 ((u - 1, Int.negSucc m), false))).1 by simp [hexNbr0, hexNbr1]]
        exact hs0 _ (hs1 _ (ih (u - 1)))
  rintro ⟨⟨u, k⟩, b⟩; cases b with | false => exact huk u k | true => exact hs0 _ (huk u k)

@[simp] lemma hexRot60GraphIso_apply (v : HexGridVertex) :
    hexRot60GraphIso v = if v.2 then ((v.1.1 + v.1.2, -v.1.1), false)
      else ((v.1.1 + v.1.2 + 1, -v.1.1 - 1), true) := rfl

@[simp] lemma hexRot60GraphIso_symm_apply (v : HexGridVertex) :
    hexRot60GraphIso.symm v = if v.2 then ((-v.1.2 - 1, v.1.1 + v.1.2), false)
      else ((-v.1.2, v.1.1 + v.1.2), true) := rfl

@[simp] lemma hexRot120GraphIso_apply (v : HexGridVertex) :
    hexRot120GraphIso v = hexRot60GraphIso (hexRot60GraphIso v) := rfl

@[simp] lemma hexRot120GraphIso_symm_apply (v : HexGridVertex) :
    hexRot120GraphIso.symm v = hexRot60GraphIso.symm (hexRot60GraphIso.symm v) := rfl

@[simp] lemma hexReflectVerticalGraphIso_apply (v : HexGridVertex) :
    hexReflectVerticalGraphIso v = ((-v.1.1, v.1.1 + v.1.2), !v.2) := rfl

@[simp] lemma hexTranslateGraphIso_apply (w : HexCoord) (v : HexGridVertex) :
    hexTranslateGraphIso w v = ((v.1.1 + w.1, v.1.2 + w.2), v.2) := rfl

/-- `60°` clockwise rotation `hexRot60GraphIso` cyclically shifts the three neighbor maps of
`hexGridGraph` (`0 ↦ 1 ↦ 2 ↦ 0`). -/
lemma hexRot60GraphIso_nbr (v : HexGridVertex) :
    hexRot60GraphIso (hexNbr0 v) = hexNbr1 (hexRot60GraphIso v) ∧
    hexRot60GraphIso (hexNbr1 v) = hexNbr2 (hexRot60GraphIso v) ∧
    hexRot60GraphIso (hexNbr2 v) = hexNbr0 (hexRot60GraphIso v) := by
  rcases v with ⟨⟨u, k⟩, b⟩; cases b <;> refine ⟨?_, ?_, ?_⟩ <;>
    (ext <;> simp <;> omega)

/-- `120°` clockwise rotation `hexRot120GraphIso` cyclically shifts the three neighbor maps of
`hexGridGraph` (`0 ↦ 2 ↦ 1 ↦ 0`). -/
lemma hexRot120GraphIso_nbr (v : HexGridVertex) :
    hexRot120GraphIso (hexNbr0 v) = hexNbr2 (hexRot120GraphIso v) ∧
    hexRot120GraphIso (hexNbr1 v) = hexNbr0 (hexRot120GraphIso v) ∧
    hexRot120GraphIso (hexNbr2 v) = hexNbr1 (hexRot120GraphIso v) := by
  have h1 := hexRot60GraphIso_nbr v; have h2 := hexRot60GraphIso_nbr (hexRot60GraphIso v)
  exact ⟨by rw [hexRot120GraphIso_apply, h1.1, h2.2.1]; rfl,
    by rw [hexRot120GraphIso_apply, h1.2.1, h2.2.2]; rfl,
    by rw [hexRot120GraphIso_apply, h1.2.2, h2.1]; rfl⟩

/-- `120°` counterclockwise rotation `hexRot120GraphIso.symm` cyclically shifts the three neighbor
maps of `hexGridGraph` (`0 ↦ 1 ↦ 2 ↦ 0`). -/
lemma hexRot120GraphIso_symm_nbr (v : HexGridVertex) :
    hexRot120GraphIso.symm (hexNbr0 v) = hexNbr1 (hexRot120GraphIso.symm v) ∧
    hexRot120GraphIso.symm (hexNbr1 v) = hexNbr2 (hexRot120GraphIso.symm v) ∧
    hexRot120GraphIso.symm (hexNbr2 v) = hexNbr0 (hexRot120GraphIso.symm v) := by
  have h := hexRot120GraphIso_nbr (hexRot120GraphIso.symm v)
  refine ⟨hexRot120GraphIso.injective ?_, hexRot120GraphIso.injective ?_,
    hexRot120GraphIso.injective ?_⟩ <;> simp only [h, RelIso.apply_symm_apply]

private lemma hexReflectVerticalGraphIso_nbr (v : HexGridVertex) :
    hexReflectVerticalGraphIso (hexNbr0 v) = hexNbr0 (hexReflectVerticalGraphIso v) ∧
    hexReflectVerticalGraphIso (hexNbr1 v) = hexNbr2 (hexReflectVerticalGraphIso v) ∧
    hexReflectVerticalGraphIso (hexNbr2 v) = hexNbr1 (hexReflectVerticalGraphIso v) := by
  rcases v with ⟨⟨u, k⟩, b⟩; cases b <;> refine ⟨?_, ?_, ?_⟩ <;>
    (rw [hexReflectVerticalGraphIso_apply, hexReflectVerticalGraphIso_apply]
     ext <;> simp only [hexNbr0_apply, hexNbr1_apply, hexNbr2_apply,
       Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;> omega)

/-- Lattice translation `hexTranslateGraphIso w` commutes with each cyclic neighbor map of
`hexGridGraph`. -/
lemma hexTranslateGraphIso_nbr (w : HexCoord) (v : HexGridVertex) :
    hexTranslateGraphIso w (hexNbr0 v) = hexNbr0 (hexTranslateGraphIso w v) ∧
    hexTranslateGraphIso w (hexNbr1 v) = hexNbr1 (hexTranslateGraphIso w v) ∧
    hexTranslateGraphIso w (hexNbr2 v) = hexNbr2 (hexTranslateGraphIso w v) := by
  rcases v with ⟨⟨u, k⟩, b⟩; cases b <;> refine ⟨?_, ?_, ?_⟩ <;>
    (rw [hexTranslateGraphIso_apply, hexTranslateGraphIso_apply]
     ext <;> simp only [hexNbr0_apply, hexNbr1_apply, hexNbr2_apply,
       Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;> omega)

private lemma trihexNbr_involutive (sig : Signature) (i : Fin 3) (x : TrihexVertex sig) :
    trihexNbr sig i (trihexNbr sig i x) = x := by
  refine Quotient.inductionOn x fun v => ?_
  change trihexNbr sig i (trihexNbr sig i (trihexVertexMk sig v)) = trihexVertexMk sig v
  rw [trihexNbr_mk, trihexNbr_mk]; apply congrArg (trihexVertexMk sig)
  fin_cases i <;> rcases v with ⟨⟨u, k⟩, b⟩ <;> cases b <;>
    (ext <;> simp only [hexNbr_mk_zero, hexNbr_mk_one, hexNbr_mk_two,
      hexNbr0_false, hexNbr0_true, hexNbr1_false, hexNbr1_true,
      hexNbr2_false, hexNbr2_true] <;> omega)

private lemma trihexNbr_inj (sig : Signature) (x : TrihexVertex sig) {i₁ i₂ : Fin 3}
    (h : trihexNbr sig i₁ x = trihexNbr sig i₂ x) : i₁ = i₂ := by
  revert h; refine Quotient.inductionOn x fun v h => ?_
  change trihexNbr sig i₁ (trihexVertexMk sig v) = trihexNbr sig i₂ (trihexVertexMk sig v) at h
  rw [trihexNbr_mk, trihexNbr_mk] at h; rcases Quotient.exact h with ⟨g, hg⟩
  clear h
  have hpt : hexVertexPoint (hexNbr i₁ v) = g.1 (hexVertexPoint (hexNbr i₂ v)) := by
    change g • hexNbr i₂ v = hexNbr i₁ v at hg
    rw [← hg, smul_hexGridVertex_def, hexVertexPoint_actHexGridVertex]
  rcases (mem_orbifoldGroup_iff sig g.1).mp g.2 with ⟨w, _, hg1 | hg2⟩
  · rw [hg1, hexTranslate_hexVertexPoint] at hpt
    have heq := hexVertexPoint_injective hpt
    have hc1 := congrArg (fun z : HexGridVertex => z.1.1) heq
    have hc2 := congrArg (fun z : HexGridVertex => z.1.2) heq
    simp only at hc1 hc2
    fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | {
      exfalso; rcases v with ⟨⟨u, k⟩, b⟩; cases b <;>
        dsimp [hexNbr, hexNbr0, hexNbr1, hexNbr2] at hc1 hc2 <;> omega }
  · exfalso; rw [hg2] at hpt
    have hht : ((hexHalfTurn (0, 0)).trans (hexTranslate (2 * w.1, 2 * w.2)))
        (hexVertexPoint (hexNbr i₂ v)) = hexHalfTurn w (hexVertexPoint (hexNbr i₂ v)) := by
      ext r; fin_cases r <;> simp [hexTranslate_apply, hexHalfTurn_apply] <;> ring
    rw [hht, hexHalfTurn_hexVertexPoint] at hpt
    have heq := hexVertexPoint_injective hpt
    have hb := congrArg Prod.snd heq
    fin_cases i₁ <;> fin_cases i₂ <;> rcases v with ⟨⟨u, k⟩, b⟩ <;> cases b <;>
      dsimp [hexNbr, hexNbr0, hexNbr1, hexNbr2] at hb <;> cases hb

private def StepP (sig : Signature) (α : trihexGraph sig ≃g trihexGraph sig)
    (j : Fin 3) (x : TrihexVertex sig) : Prop :=
  ∀ i : Fin 3, α (trihexNbr sig i x) = trihexNbr sig (i - j) (α x)

private def StepQ (sig : Signature) (α : trihexGraph sig ≃g trihexGraph sig)
    (j : Fin 3) (x : TrihexVertex sig) : Prop :=
  ∀ i : Fin 3, α (trihexNbr sig i x) = trihexNbr sig (-i - j) (α x)

private lemma exists_step_of_shift3 {α : Type*} {a b c d e f : α}
    (h : IsCyclicShift3 (a, b, c) (d, e, f)) :
    (a = d ∧ b = e ∧ c = f) ∨ (a = e ∧ b = f ∧ c = d) ∨ (a = f ∧ b = d ∧ c = e) := by
  rcases h with h | h | h
  · exact Or.inl ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h,
      congrArg (Prod.snd ∘ Prod.snd) h⟩
  · exact Or.inr (Or.inl ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h,
      congrArg (Prod.snd ∘ Prod.snd) h⟩)
  · exact Or.inr (Or.inr ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h,
      congrArg (Prod.snd ∘ Prod.snd) h⟩)

private lemma exists_stepP (sig : Signature) (α : trihexGraph sig ≃g trihexGraph sig)
    (hα : IsOrientationPreservingTrihexAuto sig α) (x : TrihexVertex sig) :
    ∃ j : Fin 3, StepP sig α j x := by
  rcases exists_step_of_shift3 (hα x) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact ⟨0, fun i => by fin_cases i <;> assumption⟩
  · exact ⟨2, fun i => by fin_cases i <;> assumption⟩
  · exact ⟨1, fun i => by fin_cases i <;> assumption⟩

private lemma exists_stepQ (sig : Signature) (α : trihexGraph sig ≃g trihexGraph sig)
    (hα : IsOrientationReversingTrihexAuto sig α) (x : TrihexVertex sig) :
    ∃ j : Fin 3, StepQ sig α j x := by
  rcases exists_step_of_shift3 (hα x) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact ⟨0, fun i => by fin_cases i <;> assumption⟩
  · exact ⟨2, fun i => by fin_cases i <;> assumption⟩
  · exact ⟨1, fun i => by fin_cases i <;> assumption⟩

private lemma stepP_propagate (sig : Signature) (α : trihexGraph sig ≃g trihexGraph sig)
    (hα : IsOrientationPreservingTrihexAuto sig α) (j k : Fin 3) (x : TrihexVertex sig)
    (hx : StepP sig α j x) : StepP sig α j (trihexNbr sig k x) := by
  obtain ⟨j', hj'⟩ := exists_stepP sig α hα (trihexNbr sig k x)
  have hk := hj' k; rw [trihexNbr_involutive, hx k] at hk
  have hk2 := congrArg (trihexNbr sig (k - j')) hk; rw [trihexNbr_involutive] at hk2
  rwa [← (sub_right_inj.mp (trihexNbr_inj sig (α x) hk2) : j' = j)]

private lemma stepQ_propagate (sig : Signature) (α : trihexGraph sig ≃g trihexGraph sig)
    (hα : IsOrientationReversingTrihexAuto sig α) (j k : Fin 3) (x : TrihexVertex sig)
    (hx : StepQ sig α j x) : StepQ sig α j (trihexNbr sig k x) := by
  obtain ⟨j', hj'⟩ := exists_stepQ sig α hα (trihexNbr sig k x)
  have hk := hj' k; rw [trihexNbr_involutive, hx k] at hk
  have hk2 := congrArg (trihexNbr sig (-k - j')) hk; rw [trihexNbr_involutive] at hk2
  rwa [← (sub_right_inj.mp (trihexNbr_inj sig (α x) hk2) : j' = j)]

/-- Action of the `120°` counterclockwise rotation `hexRot120.symm` on hexagon center
coordinates. -/
lemma hexRot120_symm_hexCenter (c : HexCoord) :
    hexRot120.symm (hexCenter c) = hexCenter (-c.1 - c.2, c.1) := by
  apply hexRot120.injective; rw [hexRot120.apply_symm_apply, hexRot120_hexCenter]
  congr 1; ext <;> simp

/-- A plane isometry `t` satisfies `PreservesSpecial sig t` when its induced center-coordinate
map `f` (with right inverse `g`) preserves membership in `specialLattice sig`. -/
lemma isometry_image_eq_of_center_map (sig : Signature) (t : Plane ≃ᵢ Plane)
    (f g : HexCoord → HexCoord) (ht : ∀ c : HexCoord, t (hexCenter c) = hexCenter (f c))
    (hfg : ∀ c : HexCoord, f (g c) = c)
    (hiff : ∀ c : HexCoord, c ∈ specialLattice sig ↔ f c ∈ specialLattice sig) :
    PreservesSpecial sig t := by
  ext x; simp only [Set.mem_image, SetLike.mem_coe]
  exact ⟨by rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨f c, (hiff c).mp hc, (ht c).symm⟩,
    by rintro ⟨c', hc', rfl⟩
       exact ⟨hexCenter (g c'), ⟨g c', (hiff (g c')).mpr ((hfg c').symm ▸ hc'), rfl⟩,
         by rw [ht, hfg]⟩⟩

private lemma trihexVertexMk_neg_sub_one (sig : Signature) (w : HexCoord) :
    trihexVertexMk sig ((-w.1, -w.2 - 1), true) = trihexVertexMk sig (w, false) := by
  refine Quotient.sound ⟨⟨hexHalfTurn (0, 0),
    (mem_orbifoldGroup_iff sig _).mpr ⟨(0, 0), zero_mem _, Or.inr (by ext x i; fin_cases i <;>
      simp [IsometryEquiv.trans_apply, hexHalfTurn_apply, hexTranslate_apply])⟩⟩,
    hexVertexPoint_injective ?_⟩
  dsimp only
  rw [smul_hexGridVertex_def, hexVertexPoint_actHexGridVertex, hexHalfTurn_hexVertexPoint]
  ext; simp

private lemma exists_alpha_zero_lift (sig : Signature) (α : trihexGraph sig ≃g trihexGraph sig) :
    ∃ w : HexCoord, α (trihexVertexMk sig ((0, 0), false)) = trihexVertexMk sig (w, false) := by
  refine Quotient.inductionOn (α (trihexVertexMk sig ((0, 0), false))) fun ⟨c, b⟩ => ?_; cases b
  · exact ⟨c, rfl⟩
  · refine ⟨(-c.1, -c.2 - 1), ?_⟩
    have hc : (c, true) = ((-(-c.1), -(-c.2 - 1) - 1), true) := by ext <;> simp
    change trihexVertexMk sig (c, true) = trihexVertexMk sig ((-c.1, -c.2 - 1), false)
    rw [hc]; exact trihexVertexMk_neg_sub_one sig (-c.1, -c.2 - 1)

private lemma cycle_eq_of_stepP (sig : Signature) (α : trihexGraph sig ≃g trihexGraph sig)
    (j : Fin 3) (hg : ∀ v : HexGridVertex, StepP sig α j (trihexVertexMk sig v))
    (φ : hexGridGraph ≃g hexGridGraph)
    (hlift : ∀ v : HexGridVertex, α (trihexVertexMk sig v) = trihexVertexMk sig (φ v))
    (c c' : HexCoord) (hφ : φ (c, false) = (c', false)) : c ∈ specialLattice sig ↔
      (match j with | 0 => c' | 1 => (c'.1, c'.2 + 1) | 2 => (c'.1 + 1, c'.2)) ∈
        specialLattice sig := by
  rw [specialLattice_iff_trihexCycle]
  have hc :
      α (trihexNbr sig 1 (trihexNbr sig 2 (trihexNbr sig 0 (trihexVertexMk sig (c, false))))) =
      trihexNbr sig (1 - j) (trihexNbr sig (2 - j)
        (trihexNbr sig (0 - j) (trihexVertexMk sig (c', false)))) := by
    have h120 :
        trihexNbr sig 1 (trihexNbr sig 2 (trihexNbr sig 0 (trihexVertexMk sig (c, false)))) =
          trihexVertexMk sig (hexNbr 1 (hexNbr 2 (hexNbr 0 (c, false)))) := by
      rw [trihexNbr_mk, trihexNbr_mk, trihexNbr_mk]
    rw [h120, ← trihexNbr_mk, hg _ 1, ← trihexNbr_mk, hg _ 2, ← trihexNbr_mk, hg _ 0,
      hlift, hφ, trihexNbr_mk, trihexNbr_mk, trihexNbr_mk]
  change trihexNbr sig 1 (trihexNbr sig 2 (trihexNbr sig 0 (trihexVertexMk sig (c, false)))) =
      trihexVertexMk sig (c, false) ↔ _
  rw [← α.injective.eq_iff, hc, hlift, hφ]; fin_cases j
  · rw [trihexNbr_mk, trihexNbr_mk, trihexNbr_mk]
    change trihexVertexMk sig (hexNbr 1 (hexNbr 2 (hexNbr 0 (c', false)))) = _ ↔ _
    have hstep : hexNbr 1 (hexNbr 2 (hexNbr 0 (c', false))) =
        ((2 * c'.1 - (c', false).1.1, 2 * c'.2 - (c', false).1.2 - 1), !(c', false).2) := by
      ext <;> simp <;> omega
    rw [hstep]; exact trihexVertexMk_halfTurn_eq_iff sig c' (c', false)
  · rw [trihexNbr_mk, trihexNbr_mk, trihexNbr_mk]
    change trihexVertexMk sig (hexNbr 0 (hexNbr 1 (hexNbr 2 (c', false)))) = _ ↔ _
    have hstep : hexNbr 0 (hexNbr 1 (hexNbr 2 (c', false))) =
        ((2 * c'.1 - (c', false).1.1, 2 * (c'.2 + 1) - (c', false).1.2 - 1),
          !(c', false).2) := by
      ext <;> simp <;> omega
    rw [hstep]; exact trihexVertexMk_halfTurn_eq_iff sig (c'.1, c'.2 + 1) (c', false)
  · rw [trihexNbr_mk, trihexNbr_mk, trihexNbr_mk]
    change trihexVertexMk sig (hexNbr 2 (hexNbr 0 (hexNbr 1 (c', false)))) = _ ↔ _
    have hstep : hexNbr 2 (hexNbr 0 (hexNbr 1 (c', false))) =
        ((2 * (c'.1 + 1) - (c', false).1.1, 2 * c'.2 - (c', false).1.2 - 1),
          !(c', false).2) := by
      ext <;> simp <;> omega
    rw [hstep]; exact trihexVertexMk_halfTurn_eq_iff sig (c'.1 + 1, c'.2) (c', false)

private lemma cycle_eq_of_stepQ (sig : Signature) (α : trihexGraph sig ≃g trihexGraph sig)
    (j : Fin 3) (hg : ∀ v : HexGridVertex, StepQ sig α j (trihexVertexMk sig v))
    (φ : hexGridGraph ≃g hexGridGraph)
    (hlift : ∀ v : HexGridVertex, α (trihexVertexMk sig v) = trihexVertexMk sig (φ v))
    (c c' : HexCoord) (hφ : φ (c, false) = (c', true)) : c ∈ specialLattice sig ↔
      (match j with | 0 => c' | 1 => (c'.1 - 1, c'.2 + 1) | 2 => (c'.1, c'.2 + 1)) ∈
        specialLattice sig := by
  rw [specialLattice_iff_trihexCycle]
  have hc :
      α (trihexNbr sig 1 (trihexNbr sig 2 (trihexNbr sig 0 (trihexVertexMk sig (c, false))))) =
      trihexNbr sig (-1 - j) (trihexNbr sig (-2 - j)
        (trihexNbr sig (-0 - j) (trihexVertexMk sig (c', true)))) := by
    have h120 :
        trihexNbr sig 1 (trihexNbr sig 2 (trihexNbr sig 0 (trihexVertexMk sig (c, false)))) =
          trihexVertexMk sig (hexNbr 1 (hexNbr 2 (hexNbr 0 (c, false)))) := by
      rw [trihexNbr_mk, trihexNbr_mk, trihexNbr_mk]
    rw [h120, ← trihexNbr_mk, hg _ 1, ← trihexNbr_mk, hg _ 2, ← trihexNbr_mk, hg _ 0,
      hlift, hφ, trihexNbr_mk, trihexNbr_mk, trihexNbr_mk]
  change trihexNbr sig 1 (trihexNbr sig 2 (trihexNbr sig 0 (trihexVertexMk sig (c, false)))) =
      trihexVertexMk sig (c, false) ↔ _
  rw [← α.injective.eq_iff, hc, hlift, hφ]; fin_cases j
  · rw [trihexNbr_mk, trihexNbr_mk, trihexNbr_mk]
    change trihexVertexMk sig (hexNbr 2 (hexNbr 1 (hexNbr 0 (c', true)))) = _ ↔ _
    have hstep : hexNbr 2 (hexNbr 1 (hexNbr 0 (c', true))) =
        ((2 * c'.1 - (c', true).1.1, 2 * c'.2 - (c', true).1.2 - 1), !(c', true).2) := by
      ext <;> simp <;> omega
    rw [hstep]; exact trihexVertexMk_halfTurn_eq_iff sig c' (c', true)
  · rw [trihexNbr_mk, trihexNbr_mk, trihexNbr_mk]
    change trihexVertexMk sig (hexNbr 1 (hexNbr 0 (hexNbr 2 (c', true)))) = _ ↔ _
    have hstep : hexNbr 1 (hexNbr 0 (hexNbr 2 (c', true))) =
        ((2 * (c'.1 - 1) - (c', true).1.1, 2 * (c'.2 + 1) - (c', true).1.2 - 1),
          !(c', true).2) := by
      ext <;> simp <;> omega
    rw [hstep]; exact trihexVertexMk_halfTurn_eq_iff sig (c'.1 - 1, c'.2 + 1) (c', true)
  · rw [trihexNbr_mk, trihexNbr_mk, trihexNbr_mk]
    change trihexVertexMk sig (hexNbr 0 (hexNbr 2 (hexNbr 1 (c', true)))) = _ ↔ _
    have hstep : hexNbr 0 (hexNbr 2 (hexNbr 1 (c', true))) =
        ((2 * c'.1 - (c', true).1.1, 2 * (c'.2 + 1) - (c', true).1.2 - 1), !(c', true).2) := by
      ext <;> simp <;> omega
    rw [hstep]; exact trihexVertexMk_halfTurn_eq_iff sig (c'.1, c'.2 + 1) (c', true)

private lemma hexGrid_lift_of_perm (sig : Signature) (α : trihexGraph sig ≃g trihexGraph sig)
    (φ : hexGridGraph ≃g hexGridGraph) (i₀ i₁ i₂ : Fin 3)
    (hw : α (trihexVertexMk sig ((0, 0), false)) = trihexVertexMk sig (φ ((0, 0), false)))
    (hα : ∀ v, α (trihexNbr sig 0 (trihexVertexMk sig v)) =
        trihexNbr sig i₀ (α (trihexVertexMk sig v)) ∧
      α (trihexNbr sig 1 (trihexVertexMk sig v)) = trihexNbr sig i₁ (α (trihexVertexMk sig v)) ∧
      α (trihexNbr sig 2 (trihexVertexMk sig v)) = trihexNbr sig i₂ (α (trihexVertexMk sig v)))
    (hφ : ∀ v, φ (hexNbr 0 v) = hexNbr i₀ (φ v) ∧ φ (hexNbr 1 v) = hexNbr i₁ (φ v) ∧
      φ (hexNbr 2 v) = hexNbr i₂ (φ v)) :
    ∀ v : HexGridVertex, α (trihexVertexMk sig v) = trihexVertexMk sig (φ v) :=
  hexGrid_unique_continuation (trihexNbr sig i₀) (trihexNbr sig i₁) (trihexNbr sig i₂) _ _ hw
    (fun v => ⟨by rw [← hexNbr_zero, ← trihexNbr_mk]; exact (hα v).1,
      by rw [← hexNbr_zero, (hφ v).1, trihexNbr_mk]⟩)
    (fun v => ⟨by rw [← hexNbr_one, ← trihexNbr_mk]; exact (hα v).2.1,
      by rw [← hexNbr_one, (hφ v).2.1, trihexNbr_mk]⟩)
    (fun v => ⟨by rw [← hexNbr_two, ← trihexNbr_mk]; exact (hα v).2.2,
      by rw [← hexNbr_two, (hφ v).2.2, trihexNbr_mk]⟩)

/-- Every automorphism of `trihexGraph sig` preserving each cyclic neighbor index lifts to a
grid translation `hexTranslateGraphIso w` whose plane translation `hexTranslate w` satisfies
`PreservesSpecial sig`. -/
lemma lift_stepP_zero_auto (sig : Signature) (α : trihexGraph sig ≃g trihexGraph sig)
    (h0 : ∀ x : TrihexVertex sig, ∀ i : Fin 3, α (trihexNbr sig i x) = trihexNbr sig i (α x)) :
    ∃ w : HexCoord,
      (∀ v : HexGridVertex,
        α (trihexVertexMk sig v) = trihexVertexMk sig (hexTranslateGraphIso w v)) ∧
      PreservesSpecial sig (hexTranslate w) := by
  obtain ⟨w, hw⟩ := exists_alpha_zero_lift sig α
  have hstep : ∀ x : TrihexVertex sig, StepP sig α 0 x := fun x i => by
    rw [sub_zero]; exact h0 x i
  have hw0 : hexTranslateGraphIso w ((0, 0), false) = (w, false) := by
    rw [hexTranslateGraphIso_apply]; ext <;> dsimp <;> omega
  have hlift := hexGrid_lift_of_perm sig α (hexTranslateGraphIso w) 0 1 2
    (by rw [hw0]; exact hw)
    (fun v => ⟨hstep _ 0, hstep _ 1, hstep _ 2⟩) (fun v => hexTranslateGraphIso_nbr w v)
  refine ⟨w, hlift, isometry_image_eq_of_center_map sig _
    (fun c => (c.1 + w.1, c.2 + w.2)) (fun c => (c.1 - w.1, c.2 - w.2))
    (hexTranslate_hexCenter w) (fun c => Prod.ext (by simp) (by simp)) (fun c => ?_)⟩
  exact cycle_eq_of_stepP sig α 0 (fun v => hstep _) _ hlift c (c.1 + w.1, c.2 + w.2)
    (by rw [hexTranslateGraphIso_apply])

/-- Every orientation-preserving automorphism of `trihexGraph sig` lifts to a grid automorphism
(a translation or `±120°` rotation composed with a translation) whose corresponding plane
isometry satisfies `PreservesSpecial sig`. -/
lemma lift_orientation_preserving_auto (sig : Signature)
    (α : trihexGraph sig ≃g trihexGraph sig) (hα : IsOrientationPreservingTrihexAuto sig α) :
    ∃ (j : Fin 3) (w : HexCoord), let φ : hexGridGraph ≃g hexGridGraph := match j with
        | 0 => hexTranslateGraphIso w
        | 1 => hexRot120GraphIso.trans (hexTranslateGraphIso (w.1, w.2 + 1))
        | 2 => hexRot120GraphIso.symm.trans (hexTranslateGraphIso (w.1 + 1, w.2))
      (∀ v : HexGridVertex, α (trihexVertexMk sig v) = trihexVertexMk sig (φ v)) ∧
      (let t : Plane ≃ᵢ Plane := match j with
        | 0 => hexTranslate w | 1 => hexRot120.trans (hexTranslate (w.1, w.2 + 1))
        | 2 => hexRot120.symm.trans (hexTranslate (w.1 + 1, w.2))
      PreservesSpecial sig t) := by
  obtain ⟨w, hw⟩ := exists_alpha_zero_lift sig α
  obtain ⟨j, hj0⟩ := exists_stepP sig α hα (trihexVertexMk sig ((0, 0), false))
  have hg : ∀ v : HexGridVertex, StepP sig α j (trihexVertexMk sig v) :=
    hexGrid_all_of_step _ hj0
      (fun v hv => by
        have h := stepP_propagate sig α hα j 0 (trihexVertexMk sig v) hv
        rwa [trihexNbr_mk, hexNbr_zero] at h)
      (fun v hv => by
        have h := stepP_propagate sig α hα j 1 (trihexVertexMk sig v) hv
        rwa [trihexNbr_mk, hexNbr_one] at h)
      (fun v hv => by
        have h := stepP_propagate sig α hα j 2 (trihexVertexMk sig v) hv
        rwa [trihexNbr_mk, hexNbr_two] at h)
  fin_cases j
  · have hw0 : hexTranslateGraphIso w ((0, 0), false) = (w, false) := by
      rw [hexTranslateGraphIso_apply]; ext <;> dsimp <;> omega
    have hlift := hexGrid_lift_of_perm sig α (hexTranslateGraphIso w) 0 1 2
      (by rw [hw0]; exact hw)
      (fun v => ⟨hg v 0, hg v 1, hg v 2⟩) (fun v => hexTranslateGraphIso_nbr w v)
    refine ⟨0, w, hlift, isometry_image_eq_of_center_map sig _
      (fun c => (c.1 + w.1, c.2 + w.2)) (fun c => (c.1 - w.1, c.2 - w.2))
      (hexTranslate_hexCenter w) (fun c => Prod.ext (by simp) (by simp)) (fun c => ?_)⟩
    exact cycle_eq_of_stepP sig α 0 hg _ hlift c (c.1 + w.1, c.2 + w.2)
      (by rw [hexTranslateGraphIso_apply])
  · let φ := hexRot120GraphIso.trans (hexTranslateGraphIso (w.1, w.2 + 1))
    have hw0 : φ ((0, 0), false) = (w, false) := by
      dsimp only [φ]
      rw [RelIso.trans_apply, hexRot120GraphIso_apply, hexRot60GraphIso_apply,
        hexRot60GraphIso_apply, hexTranslateGraphIso_apply]
      ext <;> dsimp <;> omega
    have hlift := hexGrid_lift_of_perm sig α φ 2 0 1
      (by rw [hw0]; exact hw)
      (fun v => ⟨hg v 0, hg v 1, hg v 2⟩)
      (fun v => ⟨by
          simp only [φ, RelIso.trans_apply, hexNbr_zero]
          rw [(hexRot120GraphIso_nbr v).1, (hexTranslateGraphIso_nbr _ _).2.2]; rfl,
        by
          simp only [φ, RelIso.trans_apply, hexNbr_one]
          rw [(hexRot120GraphIso_nbr v).2.1, (hexTranslateGraphIso_nbr _ _).1]; rfl,
        by
          simp only [φ, RelIso.trans_apply, hexNbr_two]
          rw [(hexRot120GraphIso_nbr v).2.2, (hexTranslateGraphIso_nbr _ _).2.1]; rfl⟩)
    refine ⟨1, w, hlift, isometry_image_eq_of_center_map sig _
      (fun c => (c.2 + w.1, -c.1 - c.2 + w.2 + 1))
      (fun c => (-c.1 - c.2 + w.1 + w.2 + 1, c.1 - w.1))
      (fun c => by
        rw [IsometryEquiv.trans_apply, hexRot120_hexCenter, hexTranslate_hexCenter]
        congr 1; ext <;> dsimp; omega)
      (fun c => by ext <;> simp; omega) (fun c => ?_)⟩
    convert cycle_eq_of_stepP sig α 1 hg φ hlift c (c.2 + w.1, -c.1 - c.2 + w.2) (by
      dsimp only [φ]
      rw [RelIso.trans_apply, hexRot120GraphIso_apply, hexRot60GraphIso_apply,
        hexRot60GraphIso_apply, hexTranslateGraphIso_apply]
      ext <;> dsimp <;> omega) using 2
  · let φ := hexRot120GraphIso.symm.trans (hexTranslateGraphIso (w.1 + 1, w.2))
    have hw0 : φ ((0, 0), false) = (w, false) := by
      dsimp only [φ]
      rw [RelIso.trans_apply, hexRot120GraphIso_symm_apply, hexRot60GraphIso_symm_apply,
        hexRot60GraphIso_symm_apply, hexTranslateGraphIso_apply]
      ext <;> dsimp <;> omega
    have hlift := hexGrid_lift_of_perm sig α φ 1 2 0
      (by rw [hw0]; exact hw)
      (fun v => ⟨hg v 0, hg v 1, hg v 2⟩)
      (fun v => ⟨by
          change (hexTranslateGraphIso _) (hexRot120GraphIso.symm (hexNbr0 v)) = hexNbr1 _
          rw [(hexRot120GraphIso_symm_nbr v).1, (hexTranslateGraphIso_nbr _ _).2.1]; rfl,
        by
          change (hexTranslateGraphIso _) (hexRot120GraphIso.symm (hexNbr1 v)) = hexNbr2 _
          rw [(hexRot120GraphIso_symm_nbr v).2.1, (hexTranslateGraphIso_nbr _ _).2.2]; rfl,
        by
          change (hexTranslateGraphIso _) (hexRot120GraphIso.symm (hexNbr2 v)) = hexNbr0 _
          rw [(hexRot120GraphIso_symm_nbr v).2.2, (hexTranslateGraphIso_nbr _ _).1]; rfl⟩)
    refine ⟨2, w, hlift, isometry_image_eq_of_center_map sig _
      (fun c => (-c.1 - c.2 + w.1 + 1, c.1 + w.2))
      (fun c => (c.2 - w.2, -c.1 - c.2 + w.1 + w.2 + 1))
      (fun c => by
        rw [IsometryEquiv.trans_apply, hexRot120_symm_hexCenter, hexTranslate_hexCenter]
        congr 1; ext <;> dsimp; omega)
      (fun c => by ext <;> simp; omega) (fun c => ?_)⟩
    convert cycle_eq_of_stepP sig α 2 hg φ hlift c (-c.1 - c.2 + w.1, c.1 + w.2) (by
      dsimp only [φ]
      rw [RelIso.trans_apply, hexRot120GraphIso_symm_apply, hexRot60GraphIso_symm_apply,
        hexRot60GraphIso_symm_apply, hexTranslateGraphIso_apply]
      ext <;> dsimp <;> omega) using 2

/-- Every orientation-reversing automorphism of `trihexGraph sig` lifts to a grid automorphism
(vertical reflection followed by `0°` or `±120°` rotation and a translation) whose corresponding
plane isometry satisfies `PreservesSpecial sig`. -/
lemma lift_orientation_reversing_auto (sig : Signature)
    (α : trihexGraph sig ≃g trihexGraph sig) (hα : IsOrientationReversingTrihexAuto sig α) :
    ∃ (j : Fin 3) (w : HexCoord), let φ : hexGridGraph ≃g hexGridGraph := match j with
        | 0 => hexReflectVerticalGraphIso.trans (hexTranslateGraphIso (-w.1, -w.2 - 1))
        | 1 => (hexReflectVerticalGraphIso.trans hexRot120GraphIso).trans
            (hexTranslateGraphIso (-w.1 - 1, -w.2))
        | 2 => (hexReflectVerticalGraphIso.trans hexRot120GraphIso.symm).trans
            (hexTranslateGraphIso (-w.1, -w.2))
      (∀ v : HexGridVertex, α (trihexVertexMk sig v) = trihexVertexMk sig (φ v)) ∧
      (let t : Plane ≃ᵢ Plane := match j with
        | 0 => hexReflectVertical.trans (hexTranslate (-w.1, -w.2 - 1))
        | 1 => (hexReflectVertical.trans hexRot120).trans (hexTranslate (-w.1 - 1, -w.2))
        | 2 => (hexReflectVertical.trans hexRot120.symm).trans (hexTranslate (-w.1, -w.2))
      PreservesSpecial sig t) := by
  obtain ⟨w, hw⟩ := exists_alpha_zero_lift sig α
  obtain ⟨j, hj0⟩ := exists_stepQ sig α hα (trihexVertexMk sig ((0, 0), false))
  have hg : ∀ v : HexGridVertex, StepQ sig α j (trihexVertexMk sig v) :=
    hexGrid_all_of_step _ hj0
      (fun v hv => by
        have h := stepQ_propagate sig α hα j 0 (trihexVertexMk sig v) hv
        rwa [trihexNbr_mk, hexNbr_zero] at h)
      (fun v hv => by
        have h := stepQ_propagate sig α hα j 1 (trihexVertexMk sig v) hv
        rwa [trihexNbr_mk, hexNbr_one] at h)
      (fun v hv => by
        have h := stepQ_propagate sig α hα j 2 (trihexVertexMk sig v) hv
        rwa [trihexNbr_mk, hexNbr_two] at h)
  fin_cases j
  · let φ := hexReflectVerticalGraphIso.trans (hexTranslateGraphIso (-w.1, -w.2 - 1))
    have hφ0 : φ ((0, 0), false) = ((-w.1, -w.2 - 1), true) := by
      dsimp only [φ]
      rw [RelIso.trans_apply, hexReflectVerticalGraphIso_apply, hexTranslateGraphIso_apply]
      ext <;> dsimp <;> first | rfl | omega
    have hlift := hexGrid_lift_of_perm sig α φ 0 2 1
      (by rw [hw, hφ0]; exact (trihexVertexMk_neg_sub_one sig w).symm)
      (fun v => ⟨hg v 0, hg v 1, hg v 2⟩)
      (fun v => ⟨by
          simp only [φ, RelIso.trans_apply, hexNbr_zero]
          rw [(hexReflectVerticalGraphIso_nbr v).1, (hexTranslateGraphIso_nbr _ _).1],
        by
          simp only [φ, RelIso.trans_apply, hexNbr_one]
          rw [(hexReflectVerticalGraphIso_nbr v).2.1, (hexTranslateGraphIso_nbr _ _).2.2]; rfl,
        by
          simp only [φ, RelIso.trans_apply, hexNbr_two]
          rw [(hexReflectVerticalGraphIso_nbr v).2.2, (hexTranslateGraphIso_nbr _ _).2.1]; rfl⟩)
    refine ⟨0, w, hlift, isometry_image_eq_of_center_map sig _
      (fun c => (-c.1 - w.1, c.1 + c.2 - w.2 - 1))
      (fun c => (-c.1 - w.1, c.1 + c.2 + w.1 + w.2 + 1))
      (fun c => by
        rw [IsometryEquiv.trans_apply, hexReflectVertical_hexCenter, hexTranslate_hexCenter]
        congr 1; ext <;> simp <;> omega)
      (fun c => by ext <;> simp; omega) (fun c => ?_)⟩
    exact cycle_eq_of_stepQ sig α 0 hg φ hlift c (-c.1 - w.1, c.1 + c.2 - w.2 - 1) (by
      dsimp only [φ]
      rw [RelIso.trans_apply, hexReflectVerticalGraphIso_apply, hexTranslateGraphIso_apply]
      ext <;> dsimp <;> first | rfl | omega)
  · let φ := (hexReflectVerticalGraphIso.trans hexRot120GraphIso).trans
        (hexTranslateGraphIso (-w.1 - 1, -w.2))
    have hφ0 : φ ((0, 0), false) = ((-w.1, -w.2 - 1), true) := by
      dsimp only [φ]
      rw [RelIso.trans_apply, RelIso.trans_apply, hexReflectVerticalGraphIso_apply,
        hexRot120GraphIso_apply, hexRot60GraphIso_apply, hexRot60GraphIso_apply,
        hexTranslateGraphIso_apply]
      ext <;> simp; omega
    have hlift := hexGrid_lift_of_perm sig α φ 2 1 0
      (by rw [hw, hφ0]; exact (trihexVertexMk_neg_sub_one sig w).symm)
      (fun v => ⟨hg v 0, hg v 1, hg v 2⟩)
      (fun v => ⟨by
          simp only [φ, RelIso.trans_apply, hexNbr_zero]
          rw [(hexReflectVerticalGraphIso_nbr v).1, (hexRot120GraphIso_nbr _).1,
            (hexTranslateGraphIso_nbr _ _).2.2]; rfl,
        by
          simp only [φ, RelIso.trans_apply, hexNbr_one]
          rw [(hexReflectVerticalGraphIso_nbr v).2.1, (hexRot120GraphIso_nbr _).2.2,
            (hexTranslateGraphIso_nbr _ _).2.1],
        by
          simp only [φ, RelIso.trans_apply, hexNbr_two]
          rw [(hexReflectVerticalGraphIso_nbr v).2.2, (hexRot120GraphIso_nbr _).2.1,
            (hexTranslateGraphIso_nbr _ _).1]; rfl⟩)
    refine ⟨1, w, hlift, isometry_image_eq_of_center_map sig _
      (fun c => (c.1 + c.2 - w.1 - 1, -c.2 - w.2))
      (fun c => (c.1 + c.2 + w.1 + w.2 + 1, -c.2 - w.2))
      (fun c => by
        rw [IsometryEquiv.trans_apply, IsometryEquiv.trans_apply,
          hexReflectVertical_hexCenter, hexRot120_hexCenter, hexTranslate_hexCenter]
        congr 1; ext <;> simp <;> omega)
      (fun c => by ext <;> simp; omega) (fun c => ?_)⟩
    convert cycle_eq_of_stepQ sig α 1 hg φ hlift c (c.1 + c.2 - w.1, -c.2 - w.2 - 1) (by
      dsimp only [φ]
      rw [RelIso.trans_apply, RelIso.trans_apply, hexReflectVerticalGraphIso_apply,
        hexRot120GraphIso_apply, hexRot60GraphIso_apply, hexRot60GraphIso_apply,
        hexTranslateGraphIso_apply]
      ext <;> simp <;> omega) using 2
    dsimp only; ext <;> dsimp; omega
  · let φ := (hexReflectVerticalGraphIso.trans hexRot120GraphIso.symm).trans
        (hexTranslateGraphIso (-w.1, -w.2))
    have hφ0 : φ ((0, 0), false) = ((-w.1, -w.2 - 1), true) := by
      dsimp only [φ]
      rw [RelIso.trans_apply, RelIso.trans_apply, hexReflectVerticalGraphIso_apply,
        hexRot120GraphIso_symm_apply, hexRot60GraphIso_symm_apply, hexRot60GraphIso_symm_apply,
        hexTranslateGraphIso_apply]
      ext <;> simp; omega
    have hlift := hexGrid_lift_of_perm sig α φ 1 0 2
      (by rw [hw, hφ0]; exact (trihexVertexMk_neg_sub_one sig w).symm)
      (fun v => ⟨hg v 0, hg v 1, hg v 2⟩)
      (fun v => ⟨by
          change (hexTranslateGraphIso _)
              (hexRot120GraphIso.symm (hexReflectVerticalGraphIso (hexNbr0 v))) =
            hexNbr1 _
          rw [(hexReflectVerticalGraphIso_nbr v).1, (hexRot120GraphIso_symm_nbr _).1,
            (hexTranslateGraphIso_nbr _ _).2.1]; rfl,
        by
          change (hexTranslateGraphIso _)
              (hexRot120GraphIso.symm (hexReflectVerticalGraphIso (hexNbr1 v))) =
            hexNbr0 _
          rw [(hexReflectVerticalGraphIso_nbr v).2.1, (hexRot120GraphIso_symm_nbr _).2.2,
            (hexTranslateGraphIso_nbr _ _).1]; rfl,
        by
          change (hexTranslateGraphIso _)
              (hexRot120GraphIso.symm (hexReflectVerticalGraphIso (hexNbr2 v))) =
            hexNbr2 _
          rw [(hexReflectVerticalGraphIso_nbr v).2.2, (hexRot120GraphIso_symm_nbr _).2.1,
            (hexTranslateGraphIso_nbr _ _).2.2]; rfl⟩)
    refine ⟨2, w, hlift, isometry_image_eq_of_center_map sig _
      (fun c => (-c.2 - w.1, -c.1 - w.2)) (fun c => (-c.2 - w.2, -c.1 - w.1))
      (fun c => by
        rw [IsometryEquiv.trans_apply, IsometryEquiv.trans_apply,
          hexReflectVertical_hexCenter, hexRot120_symm_hexCenter, hexTranslate_hexCenter]
        congr 1; ext <;> simp <;> omega)
      (fun c => by ext <;> simp) (fun c => ?_)⟩
    convert cycle_eq_of_stepQ sig α 2 hg φ hlift c (-c.2 - w.1, -c.1 - w.2 - 1) (by
      dsimp only [φ]
      rw [RelIso.trans_apply, RelIso.trans_apply, hexReflectVerticalGraphIso_apply,
        hexRot120GraphIso_symm_apply, hexRot60GraphIso_symm_apply, hexRot60GraphIso_symm_apply,
        hexTranslateGraphIso_apply]
      ext <;> simp <;> omega) using 2
    dsimp only; ext <;> dsimp; omega

/-- Any Euclidean isometry `t` of `Plane` preserving the hexagonal vertex set
(`PreservesVertices t`) induces a graph automorphism `φ` of `hexGridGraph` intertwining `t` with
`hexVertexPoint`. -/
lemma gridIso_of_isometry (t : Plane ≃ᵢ Plane) (hvert : PreservesVertices t) :
    ∃ φ : hexGridGraph ≃g hexGridGraph, ∀ v : HexGridVertex,
      t (hexVertexPoint v) = hexVertexPoint (φ v) := by
  have hex : ∀ f : Plane ≃ᵢ Plane, PreservesVertices f → ∀ v,
      ∃ v', f (hexVertexPoint v) = hexVertexPoint v' := fun f hf v => by
    have hmem : f (hexVertexPoint v) ∈ hexVertexPoint '' Set.univ :=
      hf ▸ ⟨hexVertexPoint v, ⟨v, Set.mem_univ _, rfl⟩, rfl⟩
    rcases hmem with ⟨v', _, hv'⟩; exact ⟨v', hv'.symm⟩
  have hfwd := hex t hvert; have hback := hex t.symm (isometry_symm_image_eq t _ _ hvert)
  let e : HexGridVertex ≃ HexGridVertex :=
    { toFun := fun v => (hfwd v).choose, invFun := fun v => (hback v).choose
      left_inv := fun v => hexVertexPoint_injective
        (by rw [← (hback _).choose_spec, ← (hfwd v).choose_spec, t.symm_apply_apply])
      right_inv := fun v => hexVertexPoint_injective
        (by rw [← (hfwd _).choose_spec, ← (hback v).choose_spec, t.apply_symm_apply]) }
  exact ⟨hexGridGraphIsoOfEquiv t e fun v => (hfwd v).choose_spec, fun v => (hfwd v).choose_spec⟩

/-- Action of `inducedTrihexGraphIso` on coset representatives `trihexVertexMk sig u` via an
explicit witnessing grid automorphism `φ`. -/
lemma inducedTrihexGraphIso_mk (sig : Signature) (t : Plane ≃ᵢ Plane)
    (φ : hexGridGraph ≃g hexGridGraph) (hφ : ∀ v, t (hexVertexPoint v) = hexVertexPoint (φ v))
    (hspec : PreservesSpecial sig t) (u : HexGridVertex) :
    inducedTrihexGraphIso sig t ⟨φ, hφ⟩ hspec (trihexVertexMk sig u) =
      trihexVertexMk sig (φ u) := by
  have hch : Classical.choose (⟨φ, hφ⟩ : ∃ ψ : hexGridGraph ≃g hexGridGraph,
      ∀ v, t (hexVertexPoint v) = hexVertexPoint (ψ v)) = φ :=
    RelIso.ext fun v => hexVertexPoint_injective
      ((Classical.choose_spec (⟨φ, hφ⟩ : ∃ ψ : hexGridGraph ≃g hexGridGraph,
        ∀ v, t (hexVertexPoint v) = hexVertexPoint (ψ v)) v).symm.trans (hφ v))
  exact congrArg (trihexVertexMk sig) (congrFun (congrArg DFunLike.coe hch) u)

/-- Lattice translation `hexTranslate w` by any `w ∈ specialLattice sig` satisfies
`PreservesSpecial sig`. -/
lemma hexTranslate_specialLattice_image_eq (sig : Signature) {w : HexCoord}
    (hw : w ∈ specialLattice sig) : PreservesSpecial sig (hexTranslate w) :=
  isometry_image_eq_of_center_map sig (hexTranslate w) (fun c => (c.1 + w.1, c.2 + w.2))
    (fun c => (c.1 - w.1, c.2 - w.2)) (hexTranslate_hexCenter w) (fun c => by ext <;> simp)
    (fun c => ⟨fun h => add_mem h hw, fun h => by
      have := sub_mem h hw; convert this using 1; ext <;> simp⟩)

/-- Equality of embedded special hexagon center sets forces equality of signatures. -/
lemma specialLattice_eq_of_image_eq {sig₁ sig₂ : Signature}
    (h : hexCenter '' (specialLattice sig₁ : Set HexCoord) =
      hexCenter '' (specialLattice sig₂ : Set HexCoord)) : sig₁ = sig₂ := by
  apply specialLattice_injective; ext c
  exact ⟨fun hc => by
      have hm : hexCenter c ∈ hexCenter '' (specialLattice sig₂ : Set HexCoord) := h ▸ ⟨c, hc, rfl⟩
      rcases hm with ⟨c', hc', heq⟩; rwa [← hexCenter_injective heq],
    fun hc => by
      have hm : hexCenter c ∈ hexCenter '' (specialLattice sig₁ : Set HexCoord) :=
        h.symm ▸ ⟨c, hc, rfl⟩
      rcases hm with ⟨c', hc', heq⟩; rwa [← hexCenter_injective heq]⟩


end Papers.arxiv_2501_09170

end
