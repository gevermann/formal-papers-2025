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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Combinatorics.RibbonGraph.FlagMap.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flag-Map Duality, Edge Deletion, Edge Contraction, and Euler Defect Monotonicity

This module develops combinatorial surgery on possibly non-orientable finite flag maps
(`CombinatorialMap.FlagMap` from `PaperLib.Combinatorics.RibbonGraph.FlagMap.Basic`) to support
Euler-genus graph embeddings, minor closure, face triangulation, and Claim 1
(`claim:genus_additivity`) of Bonamy, Gavoille, Picavet, and Wesolek (`arXiv:2507.04960`):

- Flag-adjacency graph (`flagGraph`), connectedness (`flagIsConnected`), component count
  (`flagComponentCount`), Euler characteristic (`flagEulerChar`), and Euler defect
  `flagEulerDefect M = 2 * c(M) - χ(M)`.
- Underlying simple graph (`flagUnderlyingGraph M : SimpleGraph M.Vertex`) and dual flag map
  (`flagDual M`, swapping `τ₀ ↔ τ₂`).
- Connected-component restriction (`flagRestrictComponent`) and additivity of `V, E, F, χ` across
  components.
- Exact `4`-flag edge deletion (`flagDeleteEdge M e`), vertex/face/component count laws, Euler
  defect monotonicity (`flagDeleteEdge_eulerDefect_le`), and the non-negativity of Euler defect
  (`flagEulerChar_le_two_mul_componentCount`).
- Dual edge contraction (`flagContractEdge M e`) preserving non-increasing Euler defect.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_04960

open SimpleGraph CombinatorialMap

universe u

/-! ### 1. Connectivity, Euler Characteristic, Underlying Graph, and Duality -/

section Basics

/-- The flag-adjacency simple graph on `M.Fl`: two flags are adjacent iff related by one of the
three fixed-point-free involutions `τ₀, τ₁, τ₂`. -/
def flagGraph (M : FlagMap.{u}) : SimpleGraph M.Fl where
  Adj x y := y = M.τ₀ x ∨ y = M.τ₁ x ∨ y = M.τ₂ x
  symm := ⟨by
    intro x y h
    rcases h with rfl | rfl | rfl
    · exact Or.inl (M.τ₀_apply_apply x).symm
    · exact Or.inr (Or.inl (M.τ₁_apply_apply x).symm)
    · exact Or.inr (Or.inr (M.τ₂_apply_apply x).symm)⟩
  loopless := ⟨by
    intro x h
    rcases h with h0 | h1 | h2
    · exact M.τ₀_ne x h0.symm
    · exact M.τ₁_ne x h1.symm
    · exact M.τ₂_ne x h2.symm⟩

/-- Adjacency characterization in `flagGraph M`. -/
theorem flagGraph_adj (M : FlagMap.{u}) {x y : M.Fl} :
    (flagGraph M).Adj x y ↔ y = M.τ₀ x ∨ y = M.τ₁ x ∨ y = M.τ₂ x := by
  rfl

/-- Number of connected components of a flag map `M`. -/
noncomputable def flagComponentCount (M : FlagMap.{u}) : ℕ :=
  Nat.card (flagGraph M).ConnectedComponent

/-- Definitional characterization of `flagComponentCount`. -/
theorem flagComponentCount_eq (M : FlagMap.{u}) :
    flagComponentCount M = Nat.card (flagGraph M).ConnectedComponent := by
  rfl

/-- A flag map is connected if it has at least one flag and its flag graph is connected. -/
def flagIsConnected (M : FlagMap.{u}) : Prop :=
  Nonempty M.Fl ∧ (flagGraph M).Connected

/-- Characterization of `flagIsConnected`. -/
theorem flagIsConnected_iff (M : FlagMap.{u}) :
    flagIsConnected M ↔ Nonempty M.Fl ∧ (flagGraph M).Connected := by
  rfl

/-- A connected flag map has exactly `1` connected component. -/
theorem flagComponentCount_eq_one_of_isConnected {M : FlagMap.{u}} (hM : flagIsConnected M) :
    flagComponentCount M = 1 := by
  have : Nonempty M.Fl := hM.1
  have : Subsingleton (flagGraph M).ConnectedComponent := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := a.exists_rep
    obtain ⟨y, rfl⟩ := b.exists_rep
    exact ConnectedComponent.eq.mpr (hM.2 x y)
  have : Unique (flagGraph M).ConnectedComponent :=
    uniqueOfSubsingleton ((flagGraph M).connectedComponentMk (Classical.arbitrary M.Fl))
  exact Nat.card_unique

/-- Euler characteristic `χ(M) = V - E + F` of a flag map `M`. -/
def flagEulerChar (M : FlagMap.{u}) : ℤ :=
  (M.vertexCount : ℤ) - (M.edgeCount : ℤ) + (M.faceCount : ℤ)

/-- Definitional formula for `flagEulerChar`. -/
theorem flagEulerChar_eq (M : FlagMap.{u}) :
    flagEulerChar M = (M.vertexCount : ℤ) - (M.edgeCount : ℤ) + (M.faceCount : ℤ) := by
  rfl

/-- Euler genus defect `2 * c(M) - χ(M)` of a flag map `M` (equals the Euler genus `2 - χ(M)`
when `M` is connected). -/
noncomputable def flagEulerDefect (M : FlagMap.{u}) : ℤ :=
  2 * (flagComponentCount M : ℤ) - flagEulerChar M

/-- Definitional formula for `flagEulerDefect`. -/
theorem flagEulerDefect_eq (M : FlagMap.{u}) :
    flagEulerDefect M = 2 * (flagComponentCount M : ℤ) - flagEulerChar M := by
  rfl

/-- Stepping along `M.vertPerm` stays in the same connected component of `flagGraph M`. -/
theorem flagGraph_reachable_vertPerm (M : FlagMap.{u}) (x : M.Fl) :
    (flagGraph M).Reachable x (M.vertPerm x) := by
  have h1 : (flagGraph M).Adj x (M.τ₂ x) := Or.inr (Or.inr rfl)
  have h2 : (flagGraph M).Adj (M.τ₂ x) (M.τ₁ (M.τ₂ x)) := Or.inr (Or.inl rfl)
  exact (Adj.reachable h1).trans (Adj.reachable h2)

/-- Stepping along `M.facePerm` stays in the same connected component of `flagGraph M`. -/
theorem flagGraph_reachable_facePerm (M : FlagMap.{u}) (x : M.Fl) :
    (flagGraph M).Reachable x (M.facePerm x) := by
  have h1 : (flagGraph M).Adj x (M.τ₀ x) := Or.inl rfl
  have h2 : (flagGraph M).Adj (M.τ₀ x) (M.τ₁ (M.τ₀ x)) := Or.inr (Or.inl rfl)
  exact (Adj.reachable h1).trans (Adj.reachable h2)

/-- Any two flags in the same `M.vertPerm`-cycle are reachable in `flagGraph M`. -/
theorem flagGraph_reachable_of_sameCycle_vertPerm (M : FlagMap.{u}) {x y : M.Fl}
    (h : M.vertPerm.SameCycle x y) : (flagGraph M).Reachable x y := by
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact ih.trans (flagGraph_reachable_vertPerm M _)
  | pred k ih =>
    have hstep : (flagGraph M).Reachable (M.vertPerm⁻¹ ((M.vertPerm ^ (-k : ℤ)) x))
        ((M.vertPerm ^ (-k : ℤ)) x) := by
      simpa using flagGraph_reachable_vertPerm M (M.vertPerm⁻¹ ((M.vertPerm ^ (-k : ℤ)) x))
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    exact ih.trans hstep.symm

/-- Any two flags at the same vertex are reachable in `flagGraph M`. -/
theorem flagGraph_reachable_of_vertexOf_eq (M : FlagMap.{u}) {x y : M.Fl}
    (h : M.vertexOf x = M.vertexOf y) : (flagGraph M).Reachable x y := by
  rcases M.vertexOf_eq_vertexOf_iff.mp h with hsc | hsc
  · exact flagGraph_reachable_of_sameCycle_vertPerm M hsc
  · exact (Adj.reachable (Or.inr (Or.inr rfl))).trans
      (flagGraph_reachable_of_sameCycle_vertPerm M hsc)

/-- Any two flags in the same `M.facePerm`-cycle are reachable in `flagGraph M`. -/
theorem flagGraph_reachable_of_sameCycle_facePerm (M : FlagMap.{u}) {x y : M.Fl}
    (h : M.facePerm.SameCycle x y) : (flagGraph M).Reachable x y := by
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact ih.trans (flagGraph_reachable_facePerm M _)
  | pred k ih =>
    have hstep : (flagGraph M).Reachable (M.facePerm⁻¹ ((M.facePerm ^ (-k : ℤ)) x))
        ((M.facePerm ^ (-k : ℤ)) x) := by
      simpa using flagGraph_reachable_facePerm M (M.facePerm⁻¹ ((M.facePerm ^ (-k : ℤ)) x))
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    exact ih.trans hstep.symm

/-- Any two flags on the same face are reachable in `flagGraph M`. -/
theorem flagGraph_reachable_of_faceOf_eq (M : FlagMap.{u}) {x y : M.Fl}
    (h : M.faceOf x = M.faceOf y) : (flagGraph M).Reachable x y := by
  rcases M.faceOf_eq_faceOf_iff.mp h with hsc | hsc
  · exact flagGraph_reachable_of_sameCycle_facePerm M hsc
  · exact (Adj.reachable (Or.inl rfl)).trans
      (flagGraph_reachable_of_sameCycle_facePerm M hsc)

/-- The underlying simple graph on `M.Vertex`: two distinct vertices are adjacent iff joined by
some flag `x` via `M.τ₀`. -/
def flagUnderlyingGraph (M : FlagMap.{u}) : SimpleGraph M.Vertex where
  Adj u v := u ≠ v ∧ ∃ x : M.Fl, M.vertexOf x = u ∧ M.vertexOf (M.τ₀ x) = v
  symm := ⟨by
    rintro u v ⟨hne, x, rfl, rfl⟩
    exact ⟨hne.symm, M.τ₀ x, rfl, by rw [M.τ₀_apply_apply]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization in `flagUnderlyingGraph M`. -/
theorem flagUnderlyingGraph_adj (M : FlagMap.{u}) {u v : M.Vertex} :
    (flagUnderlyingGraph M).Adj u v ↔
      u ≠ v ∧ ∃ x : M.Fl, M.vertexOf x = u ∧ M.vertexOf (M.τ₀ x) = v := by
  rfl

/-- Two flags are reachable in `flagGraph M` iff their vertices are reachable in
`flagUnderlyingGraph M`. -/
theorem flagGraph_reachable_iff_underlying (M : FlagMap.{u}) (x y : M.Fl) :
    (flagGraph M).Reachable x y ↔
      (flagUnderlyingGraph M).Reachable (M.vertexOf x) (M.vertexOf y) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
      have hstep : (flagUnderlyingGraph M).Reachable (M.vertexOf a) (M.vertexOf b) := by
        rcases hab with rfl | rfl | rfl
        · by_cases heq : M.vertexOf a = M.vertexOf (M.τ₀ a)
          · rw [heq]
          · exact Adj.reachable ⟨heq, a, rfl, rfl⟩
        · rw [M.vertexOf_τ₁]
        · rw [M.vertexOf_τ₂]
      exact hstep.trans ih
  · intro h
    obtain ⟨p⟩ := h
    suffices hwalk : ∀ {u v : M.Vertex} (q : (flagUnderlyingGraph M).Walk u v) (a b : M.Fl),
        M.vertexOf a = u → M.vertexOf b = v → (flagGraph M).Reachable a b from
      hwalk p x y rfl rfl
    intro u v q
    induction q with
    | nil =>
      intro a b ha hb
      exact flagGraph_reachable_of_vertexOf_eq M (ha.trans hb.symm)
    | @cons u₁ u₂ u₃ h12 q' ih =>
      intro a b ha hb
      obtain ⟨_, z, hz1, hz2⟩ := h12
      have h1 : (flagGraph M).Reachable a z :=
        flagGraph_reachable_of_vertexOf_eq M (ha.trans hz1.symm)
      have h2 : (flagGraph M).Reachable z (M.τ₀ z) := Adj.reachable (Or.inl rfl)
      have h3 : (flagGraph M).Reachable (M.τ₀ z) b := ih (M.τ₀ z) b hz2 hb
      exact (h1.trans h2).trans h3

/-- `flagIsConnected M` iff `M.Fl` is nonempty and `flagUnderlyingGraph M` is connected. -/
theorem flagIsConnected_iff_underlying (M : FlagMap.{u}) :
    flagIsConnected M ↔ Nonempty M.Fl ∧ (flagUnderlyingGraph M).Connected := by
  constructor
  · rintro ⟨hne, hconn⟩
    have : Nonempty M.Vertex := hne.map M.vertexOf
    refine ⟨hne, ⟨fun u v => ?_⟩⟩
    obtain ⟨x, rfl⟩ := M.vertexOf_surjective u
    obtain ⟨y, rfl⟩ := M.vertexOf_surjective v
    exact (flagGraph_reachable_iff_underlying M x y).mp (hconn x y)
  · rintro ⟨hne, hconn⟩
    exact ⟨hne, ⟨fun x y => (flagGraph_reachable_iff_underlying M x y).mpr (hconn _ _)⟩⟩

/-- Surface dual of a flag map `M`, obtained by swapping `τ₀` and `τ₂`. -/
@[expose] def flagDual (M : FlagMap.{u}) : FlagMap.{u} where
  Fl := M.Fl
  fintypeFl := M.fintypeFl
  decidableEqFl := M.decidableEqFl
  τ₀ := M.τ₂
  τ₁ := M.τ₁
  τ₂ := M.τ₀
  isPerfectMatching_τ₀ := M.isPerfectMatching_τ₂
  isPerfectMatching_τ₁ := M.isPerfectMatching_τ₁
  isPerfectMatching_τ₂ := M.isPerfectMatching_τ₀
  τ₀_mul_τ₂ := M.τ₀_mul_τ₂.symm
  τ₀_ne_τ₂ := fun x => (M.τ₀_ne_τ₂ x).symm
  vert_no_refl := M.face_no_refl
  face_no_refl := M.vert_no_refl

/-- Canonical bijection `(flagDual M).Vertex ≃ M.Face`. -/
def flagDualVertexEquiv (M : FlagMap.{u}) : (flagDual M).Vertex ≃ M.Face where
  toFun := Quotient.lift M.faceOf fun _ _ h =>
    M.faceOf_eq_faceOf_iff.mpr ((flagDual M).vertexOf_eq_vertexOf_iff.mp (Quotient.sound h))
  invFun := Quotient.lift (flagDual M).vertexOf fun _ _ h =>
    (flagDual M).vertexOf_eq_vertexOf_iff.mpr (M.faceOf_eq_faceOf_iff.mp (Quotient.sound h))
  left_inv v := by obtain ⟨x, rfl⟩ := (flagDual M).vertexOf_surjective v; rfl
  right_inv f := by obtain ⟨x, rfl⟩ := M.faceOf_surjective f; rfl

/-- `flagDualVertexEquiv` sends `(flagDual M).vertexOf x` to `M.faceOf x`. -/
theorem flagDualVertexEquiv_vertexOf (M : FlagMap.{u}) (x : M.Fl) :
    flagDualVertexEquiv M ((flagDual M).vertexOf x) = M.faceOf x := by
  rfl

/-- Canonical bijection `(flagDual M).Face ≃ M.Vertex`. -/
def flagDualFaceEquiv (M : FlagMap.{u}) : (flagDual M).Face ≃ M.Vertex where
  toFun := Quotient.lift M.vertexOf fun _ _ h =>
    M.vertexOf_eq_vertexOf_iff.mpr ((flagDual M).faceOf_eq_faceOf_iff.mp (Quotient.sound h))
  invFun := Quotient.lift (flagDual M).faceOf fun _ _ h =>
    (flagDual M).faceOf_eq_faceOf_iff.mpr (M.vertexOf_eq_vertexOf_iff.mp (Quotient.sound h))
  left_inv f := by obtain ⟨x, rfl⟩ := (flagDual M).faceOf_surjective f; rfl
  right_inv v := by obtain ⟨x, rfl⟩ := M.vertexOf_surjective v; rfl

/-- `flagDualFaceEquiv` sends `(flagDual M).faceOf x` to `M.vertexOf x`. -/
theorem flagDualFaceEquiv_faceOf (M : FlagMap.{u}) (x : M.Fl) :
    flagDualFaceEquiv M ((flagDual M).faceOf x) = M.vertexOf x := by
  rfl

/-- Canonical bijection `(flagDual M).Edge ≃ M.Edge`. -/
def flagDualEdgeEquiv (M : FlagMap.{u}) : (flagDual M).Edge ≃ M.Edge where
  toFun := Quotient.lift M.edgeOf fun x y h =>
    M.edgeOf_eq_edgeOf_iff.mpr (by
      rcases (flagDual M).edgeOf_eq_edgeOf_iff.mp (Quotient.sound h) with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (M.τ₀_τ₂_apply x).symm)))
  invFun := Quotient.lift (flagDual M).edgeOf fun x y h =>
    (flagDual M).edgeOf_eq_edgeOf_iff.mpr (by
      rcases M.edgeOf_eq_edgeOf_iff.mp (Quotient.sound h) with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (M.τ₀_τ₂_apply x))))
  left_inv e := by obtain ⟨x, rfl⟩ := (flagDual M).edgeOf_surjective e; rfl
  right_inv e := by obtain ⟨x, rfl⟩ := M.edgeOf_surjective e; rfl

/-- `flagDualEdgeEquiv` sends `(flagDual M).edgeOf x` to `M.edgeOf x`. -/
theorem flagDualEdgeEquiv_edgeOf (M : FlagMap.{u}) (x : M.Fl) :
    flagDualEdgeEquiv M ((flagDual M).edgeOf x) = M.edgeOf x := by
  rfl

/-- Duality preserves `flagGraph`. -/
theorem flagDual_flagGraph (M : FlagMap.{u}) : flagGraph (flagDual M) = flagGraph M := by
  ext x y
  have h1 := flagGraph_adj (flagDual M) (x := x) (y := y)
  have h2 := flagGraph_adj M (x := x) (y := y)
  rw [h1, h2]
  change (y = M.τ₂ x ∨ y = M.τ₁ x ∨ y = M.τ₀ x) ↔ (y = M.τ₀ x ∨ y = M.τ₁ x ∨ y = M.τ₂ x)
  tauto

/-- Duality preserves component count. -/
theorem flagDual_componentCount (M : FlagMap.{u}) :
    flagComponentCount (flagDual M) = flagComponentCount M := by
  unfold flagComponentCount
  rw [flagDual_flagGraph]
  rfl

/-- Duality preserves connectedness. -/
theorem flagDual_isConnected_iff (M : FlagMap.{u}) :
    flagIsConnected (flagDual M) ↔ flagIsConnected M := by
  simp only [flagIsConnected_iff, flagDual_flagGraph]
  rfl

/-- Duality preserves Euler characteristic. -/
theorem flagDual_eulerChar (M : FlagMap.{u}) :
    flagEulerChar (flagDual M) = flagEulerChar M := by
  simp only [flagEulerChar_eq, FlagMap.vertexCount_def, FlagMap.edgeCount_def,
    FlagMap.faceCount_def]
  rw [Fintype.card_congr (flagDualVertexEquiv M), Fintype.card_congr (flagDualEdgeEquiv M),
    Fintype.card_congr (flagDualFaceEquiv M)]
  ring

/-- Duality preserves Euler defect. -/
theorem flagDual_eulerDefect (M : FlagMap.{u}) :
    flagEulerDefect (flagDual M) = flagEulerDefect M := by
  rw [flagEulerDefect_eq, flagEulerDefect_eq, flagDual_componentCount, flagDual_eulerChar]

end Basics

/-! ### 2. Connected-Component Restriction and Additivity -/

section Components

/-- Restrict a flag map `M` to a single connected component `c` of `flagGraph M`. -/
@[expose] noncomputable def flagRestrictComponent (M : FlagMap.{u})
    (c : (flagGraph M).ConnectedComponent) : FlagMap.{u} :=
  let _ := Classical.decPred (fun x : M.Fl => (flagGraph M).connectedComponentMk x = c)
  let S := {x : M.Fl // (flagGraph M).connectedComponentMk x = c}
  have hτ₀ : ∀ x : M.Fl, (flagGraph M).connectedComponentMk (M.τ₀ x) =
      (flagGraph M).connectedComponentMk x := fun x =>
    ConnectedComponent.eq.mpr (Adj.reachable ((flagGraph_adj M).mpr (Or.inl rfl))).symm
  have hτ₁ : ∀ x : M.Fl, (flagGraph M).connectedComponentMk (M.τ₁ x) =
      (flagGraph M).connectedComponentMk x := fun x =>
    ConnectedComponent.eq.mpr (Adj.reachable ((flagGraph_adj M).mpr (Or.inr (Or.inl rfl)))).symm
  have hτ₂ : ∀ x : M.Fl, (flagGraph M).connectedComponentMk (M.τ₂ x) =
      (flagGraph M).connectedComponentMk x := fun x =>
    ConnectedComponent.eq.mpr (Adj.reachable ((flagGraph_adj M).mpr (Or.inr (Or.inr rfl)))).symm
  let τ₀' : Equiv.Perm S :=
    ⟨fun x => ⟨M.τ₀ x.1, (hτ₀ x.1).trans x.2⟩, fun x => ⟨M.τ₀ x.1, (hτ₀ x.1).trans x.2⟩,
      fun x => Subtype.ext (M.τ₀_apply_apply x.1), fun x => Subtype.ext (M.τ₀_apply_apply x.1)⟩
  let τ₁' : Equiv.Perm S :=
    ⟨fun x => ⟨M.τ₁ x.1, (hτ₁ x.1).trans x.2⟩, fun x => ⟨M.τ₁ x.1, (hτ₁ x.1).trans x.2⟩,
      fun x => Subtype.ext (M.τ₁_apply_apply x.1), fun x => Subtype.ext (M.τ₁_apply_apply x.1)⟩
  let τ₂' : Equiv.Perm S :=
    ⟨fun x => ⟨M.τ₂ x.1, (hτ₂ x.1).trans x.2⟩, fun x => ⟨M.τ₂ x.1, (hτ₂ x.1).trans x.2⟩,
      fun x => Subtype.ext (M.τ₂_apply_apply x.1), fun x => Subtype.ext (M.τ₂_apply_apply x.1)⟩
  have hp0 : TauCeti.IsPerfectMatching τ₀' :=
    TauCeti.isPerfectMatching_iff.mpr ⟨τ₀'.left_inv,
      fun x h => M.τ₀_ne x.1 (congrArg Subtype.val h)⟩
  have hp1 : TauCeti.IsPerfectMatching τ₁' :=
    TauCeti.isPerfectMatching_iff.mpr ⟨τ₁'.left_inv,
      fun x h => M.τ₁_ne x.1 (congrArg Subtype.val h)⟩
  have hp2 : TauCeti.IsPerfectMatching τ₂' :=
    TauCeti.isPerfectMatching_iff.mpr ⟨τ₂'.left_inv,
      fun x h => M.τ₂_ne x.1 (congrArg Subtype.val h)⟩
  { Fl := S, fintypeFl := inferInstance, decidableEqFl := inferInstance
    τ₀ := τ₀', τ₁ := τ₁', τ₂ := τ₂'
    isPerfectMatching_τ₀ := hp0, isPerfectMatching_τ₁ := hp1, isPerfectMatching_τ₂ := hp2
    τ₀_mul_τ₂ := Equiv.ext fun x => Subtype.ext (M.τ₀_τ₂_apply x.1)
    τ₀_ne_τ₂ := fun x h => M.τ₀_ne_τ₂ x.1 (congrArg Subtype.val h)
    vert_no_refl := fun x n h =>
      (hp1.not_sameCycle_self_apply hp2 x (Equiv.Perm.SameCycle.symm ⟨(n : ℤ),
        by simpa using h⟩)).elim
    face_no_refl := fun x n h =>
      (hp1.not_sameCycle_self_apply hp0 x (Equiv.Perm.SameCycle.symm ⟨(n : ℤ),
        by simpa using h⟩)).elim }

/-- Every component restriction `flagRestrictComponent M c` is connected. -/
theorem flagRestrictComponent_isConnected (M : FlagMap.{u})
    (c : (flagGraph M).ConnectedComponent) :
    flagIsConnected (flagRestrictComponent M c) := by
  obtain ⟨x₀, hx₀⟩ := c.exists_rep
  have : Nonempty (flagRestrictComponent M c).Fl := ⟨⟨x₀, hx₀⟩⟩
  refine ⟨this, ⟨fun a b => ?_⟩⟩
  have hreach : (flagGraph M).Reachable a.1 b.1 := ConnectedComponent.exact (a.2.trans b.2.symm)
  obtain ⟨p⟩ := hreach
  suffices hlift : ∀ {u v : M.Fl} (q : (flagGraph M).Walk u v)
      (hu : (flagGraph M).connectedComponentMk u = c)
      (hv : (flagGraph M).connectedComponentMk v = c),
      (flagGraph (flagRestrictComponent M c)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ from
    hlift p a.2 b.2
  intro u v q
  induction q with
  | nil => intro hu hv; exact Reachable.refl _
  | @cons w₁ w₂ w₃ h12 q' ih =>
    intro hw₁ hw₃
    have hw₂ : (flagGraph M).connectedComponentMk w₂ = c :=
      (ConnectedComponent.eq.mpr (Adj.reachable h12).symm).trans hw₁
    have hstep : (flagGraph (flagRestrictComponent M c)).Adj ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ := by
      rcases h12 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    exact (Adj.reachable hstep).trans (ih hw₂ hw₃)

end Components

/-! ### 3. Four-Flag Edge Deletion and Euler Defect Monotonicity -/

section EdgeDeletion

/-- Three-step `τ₁`-splice across a deleted `4`-flag edge `e` (exact first-return involution on
`Fl \ e` induced by skipping `e` along `vertPerm = τ₁ * τ₂`). -/
@[expose] def deleteTau1Fun (M : FlagMap.{u}) (e : M.Edge) (y : M.Fl) : M.Fl :=
  let w₁ := M.τ₁ y
  if M.edgeOf w₁ ≠ e then w₁
  else let w₂ := M.τ₁ (M.τ₂ w₁); if M.edgeOf w₂ ≠ e then w₂ else M.τ₁ (M.τ₂ w₂)

/-- When `τ₁ y ∉ e`, `deleteTau1Fun` agrees with `M.τ₁ y`. -/
theorem deleteTau1Fun_of_ne (M : FlagMap.{u}) (e : M.Edge) {y : M.Fl}
    (h1 : M.edgeOf (M.τ₁ y) ≠ e) : deleteTau1Fun M e y = M.τ₁ y :=
  ite_eq_left_iff.mpr fun h => absurd h1 h

/-- When `τ₁ y ∈ e` and `τ₁ (τ₂ (τ₁ y)) ∉ e`, `deleteTau1Fun` takes one skip across `e`. -/
theorem deleteTau1Fun_of_eq_of_ne (M : FlagMap.{u}) (e : M.Edge) {y : M.Fl}
    (h1 : M.edgeOf (M.τ₁ y) = e) (h2 : M.edgeOf (M.τ₁ (M.τ₂ (M.τ₁ y))) ≠ e) :
    deleteTau1Fun M e y = M.τ₁ (M.τ₂ (M.τ₁ y)) := by
  rw [deleteTau1Fun, ite_eq_right_iff.mpr fun h => absurd h1 h,
    ite_eq_left_iff.mpr fun h => absurd h2 h]

/-- `deleteTau1Fun` maps flags outside `e` to flags outside `e`. -/
theorem deleteTau1Fun_edgeOf_ne (M : FlagMap.{u}) (e : M.Edge) {y : M.Fl}
    (hy : M.edgeOf y ≠ e) : M.edgeOf (deleteTau1Fun M e y) ≠ e := by
  unfold deleteTau1Fun
  set w₁ := M.τ₁ y
  by_cases h1 : M.edgeOf w₁ ≠ e
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    push Not at h1
    set w₂ := M.τ₁ (M.τ₂ w₁)
    by_cases h2 : M.edgeOf w₂ ≠ e
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      push Not at h2
      -- `w₁, τ₂ w₁, w₂, τ₂ w₂` are all 4 distinct flags of `e`!
      have hw₂_ne_w₁ : w₂ ≠ w₁ := fun h => by
        have : M.τ₂ w₁ = y := by
          have := congrArg M.τ₁ h
          simpa [w₂, w₁, M.τ₁_apply_apply] using this
        exact hy (by rw [← this, M.edgeOf_τ₂, h1])
      have hw₂_ne_τ₂w₁ : w₂ ≠ M.τ₂ w₁ := M.τ₁_ne (M.τ₂ w₁)
      have he_eq : M.edgeOf w₂ = M.edgeOf w₁ := h2.trans h1.symm
      have h4 : w₂ = M.τ₀ w₁ ∨ w₂ = M.τ₀ (M.τ₂ w₁) := by
        rcases M.edgeOf_eq_edgeOf_iff.mp he_eq.symm with h | h | h | h
        · exact absurd h hw₂_ne_w₁
        · exact Or.inl h
        · exact absurd h hw₂_ne_τ₂w₁
        · exact Or.inr h
      intro h3
      have h3' : M.edgeOf (M.τ₁ (M.τ₂ w₂)) = M.edgeOf w₁ := h3.trans h1.symm
      rcases M.edgeOf_eq_edgeOf_iff.mp h3'.symm with h | h | h | h
      · -- `τ₁ (τ₂ w₂) = w₁ ⇒ τ₂ w₂ = τ₁ w₁ = y`, contradicting `hy`
        have : M.τ₂ w₂ = y := by
          have := congrArg M.τ₁ h
          simpa [w₁, M.τ₁_apply_apply] using this
        exact hy (by rw [← this, M.edgeOf_τ₂, h2])
      · -- `τ₁ (τ₂ w₂) = τ₀ w₁`
        rcases h4 with hw2 | hw2
        · -- `w₂ = τ₀ w₁`, so `τ₂ w₂ = τ₀ (τ₂ w₁)` and `τ₁ (τ₂ w₂) = w₂ ⇒ τ₂ w₂ = τ₂ w₁`, false
          have : M.τ₂ w₂ = M.τ₂ w₁ := by
            have := congrArg M.τ₁ (h.trans hw2.symm)
            simpa [w₂, M.τ₁_apply_apply] using this
          exact hw₂_ne_w₁ (M.τ₂.injective this)
        · -- `w₂ = τ₀ (τ₂ w₁)`, so `τ₂ w₂ = τ₀ w₁`, contradicting `τ₁_ne`
          have : M.τ₂ w₂ = M.τ₀ w₁ := by rw [hw2, ← M.τ₀_τ₂_apply, M.τ₂_apply_apply]
          exact M.τ₁_ne (M.τ₂ w₂) (h.trans this.symm)
      · -- `τ₁ (τ₂ w₂) = τ₂ w₁ ⇒ τ₂ w₂ = w₂`, contradicting `τ₂_ne`
        have : M.τ₂ w₂ = w₂ := by
          have := congrArg M.τ₁ h
          simp [w₂, M.τ₁_apply_apply] at this
        exact M.τ₂_ne w₂ this
      · -- `τ₁ (τ₂ w₂) = τ₀ (τ₂ w₁)`
        rcases h4 with hw2 | hw2
        · have : M.τ₂ w₂ = M.τ₀ (M.τ₂ w₁) := by rw [hw2, ← M.τ₀_τ₂_apply]
          exact M.τ₁_ne (M.τ₂ w₂) (h.trans this.symm)
        · have : M.τ₂ w₂ = M.τ₂ w₁ := by
            have := congrArg M.τ₁ (h.trans hw2.symm)
            simpa [w₂, M.τ₁_apply_apply] using this
          exact hw₂_ne_w₁ (M.τ₂.injective this)

/-- `deleteTau1Fun` is an involution on flags outside `e`. -/
theorem deleteTau1Fun_involutive (M : FlagMap.{u}) (e : M.Edge) {y : M.Fl}
    (hy : M.edgeOf y ≠ e) : deleteTau1Fun M e (deleteTau1Fun M e y) = y := by
  unfold deleteTau1Fun; dsimp only
  by_cases h1 : M.edgeOf (M.τ₁ y) ≠ e
  · simp [h1, hy]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]; push Not at h1
    by_cases h2 : M.edgeOf (M.τ₁ (M.τ₂ (M.τ₁ y))) ≠ e
    · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)]
      rw [M.τ₁_apply_apply, M.edgeOf_τ₂, h1, ite_eq_right_iff.mpr (fun h => absurd rfl h),
        M.τ₂_apply_apply, M.τ₁_apply_apply, ite_eq_left_iff.mpr (fun h => absurd hy h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h2)]; push Not at h2
      rw [M.τ₁_apply_apply, M.edgeOf_τ₂, h2, ite_eq_right_iff.mpr (fun h => absurd rfl h),
        M.τ₂_apply_apply, M.τ₁_apply_apply, M.edgeOf_τ₂, h1,
        ite_eq_right_iff.mpr (fun h => absurd rfl h), M.τ₂_apply_apply, M.τ₁_apply_apply]

/-- `deleteTau1Fun` is fixed-point-free. -/
theorem deleteTau1Fun_ne (M : FlagMap.{u}) (e : M.Edge) (y : M.Fl) :
    deleteTau1Fun M e y ≠ y := by
  unfold deleteTau1Fun; dsimp only
  by_cases h1 : M.edgeOf (M.τ₁ y) ≠ e
  · simp [h1, M.τ₁_ne y]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
    by_cases h2 : M.edgeOf (M.τ₁ (M.τ₂ (M.τ₁ y))) ≠ e
    · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)]
      intro h; have := congrArg M.τ₁ h; rw [M.τ₁_apply_apply] at this; exact M.τ₂_ne (M.τ₁ y) this
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h2)]
      intro h; have h' := congrArg M.τ₁ h; rw [M.τ₁_apply_apply] at h'
      have h'' := congrArg M.τ₂ h'; rw [M.τ₂_apply_apply] at h''
      exact M.τ₁_ne (M.τ₂ (M.τ₁ y)) h''

/-- Delete a `4`-flag edge `e` from a flag map `M`, splicing `τ₁` across the deleted edge. -/
@[expose] def flagDeleteEdge (M : FlagMap.{u}) (e : M.Edge) : FlagMap.{u} :=
  let S := {y : M.Fl // M.edgeOf y ≠ e}
  let τ₀' : Equiv.Perm S :=
    ⟨fun y => ⟨M.τ₀ y.1, by rw [M.edgeOf_τ₀]; exact y.2⟩,
      fun y => ⟨M.τ₀ y.1, by rw [M.edgeOf_τ₀]; exact y.2⟩,
      fun y => Subtype.ext (M.τ₀_apply_apply y.1), fun y => Subtype.ext (M.τ₀_apply_apply y.1)⟩
  let τ₁' : Equiv.Perm S :=
    ⟨fun y => ⟨deleteTau1Fun M e y.1, deleteTau1Fun_edgeOf_ne M e y.2⟩,
      fun y => ⟨deleteTau1Fun M e y.1, deleteTau1Fun_edgeOf_ne M e y.2⟩,
      fun y => Subtype.ext (deleteTau1Fun_involutive M e y.2),
      fun y => Subtype.ext (deleteTau1Fun_involutive M e y.2)⟩
  let τ₂' : Equiv.Perm S :=
    ⟨fun y => ⟨M.τ₂ y.1, by rw [M.edgeOf_τ₂]; exact y.2⟩,
      fun y => ⟨M.τ₂ y.1, by rw [M.edgeOf_τ₂]; exact y.2⟩,
      fun y => Subtype.ext (M.τ₂_apply_apply y.1), fun y => Subtype.ext (M.τ₂_apply_apply y.1)⟩
  have hp0 : TauCeti.IsPerfectMatching τ₀' :=
    TauCeti.isPerfectMatching_iff.mpr ⟨τ₀'.left_inv,
      fun y h => M.τ₀_ne y.1 (congrArg Subtype.val h)⟩
  have hp1 : TauCeti.IsPerfectMatching τ₁' :=
    TauCeti.isPerfectMatching_iff.mpr
      ⟨τ₁'.left_inv, fun y h => deleteTau1Fun_ne M e y.1 (congrArg Subtype.val h)⟩
  have hp2 : TauCeti.IsPerfectMatching τ₂' :=
    TauCeti.isPerfectMatching_iff.mpr ⟨τ₂'.left_inv,
      fun y h => M.τ₂_ne y.1 (congrArg Subtype.val h)⟩
  { Fl := S, fintypeFl := inferInstance, decidableEqFl := inferInstance
    τ₀ := τ₀', τ₁ := τ₁', τ₂ := τ₂'
    isPerfectMatching_τ₀ := hp0, isPerfectMatching_τ₁ := hp1, isPerfectMatching_τ₂ := hp2
    τ₀_mul_τ₂ := Equiv.ext fun y => Subtype.ext (M.τ₀_τ₂_apply y.1)
    τ₀_ne_τ₂ := fun y h => M.τ₀_ne_τ₂ y.1 (congrArg Subtype.val h)
    vert_no_refl := fun y n h =>
      (hp1.not_sameCycle_self_apply hp2 y (Equiv.Perm.SameCycle.symm ⟨(n : ℤ),
        by simpa using h⟩)).elim
    face_no_refl := fun y n h =>
      (hp1.not_sameCycle_self_apply hp0 y (Equiv.Perm.SameCycle.symm ⟨(n : ℤ),
        by simpa using h⟩)).elim }

/-- On a finite type, `SameCycle` is witnessed by a non-negative natural power. -/
private theorem perm_sameCycle_iff_exists_nat {α : Type*} [Finite α]
    {f : Equiv.Perm α} {x y : α} :
    f.SameCycle x y ↔ ∃ n : ℕ, (f ^ n) x = y := by
  constructor
  · rintro ⟨k, rfl⟩
    have hpos : 0 < orderOf f := (isOfFinOrder_of_finite f).orderOf_pos
    let r : ℕ := (k % (orderOf f : ℤ)).toNat
    refine ⟨r, ?_⟩
    have hr : (r : ℤ) = k % (orderOf f : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast hpos.ne'))
    rw [← zpow_natCast, hr, zpow_mod_orderOf]
  · rintro ⟨n, rfl⟩
    exact ⟨(n : ℤ), by simp⟩

/-- Deleting an edge decreases `edgeCount` by `1`. -/
theorem flagDeleteEdge_edgeCount (M : FlagMap.{u}) (e : M.Edge) :
    (flagDeleteEdge M e).edgeCount + 1 = M.edgeCount := by
  have h1 := M.four_mul_edgeCount
  have h2 := (flagDeleteEdge M e).four_mul_edgeCount
  have hfl : Fintype.card (flagDeleteEdge M e).Fl + 4 = Fintype.card M.Fl := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset M.Fl))
      (p := fun y : M.Fl => M.edgeOf y = e)
    rw [Finset.card_univ, M.card_edge_fiber e] at hpart
    have hsub : Fintype.card (flagDeleteEdge M e).Fl =
        (Finset.univ.filter fun y : M.Fl => ¬ M.edgeOf y = e).card := by
      change Fintype.card {y : M.Fl // ¬ M.edgeOf y = e} = _
      rw [Fintype.card_subtype]
    omega
  omega

/-- Each step of `(flagDeleteEdge M e).vertPerm` is a `1`-, `2`-, or `3`-step power of
`M.vertPerm`. -/
private theorem deleteEdge_vertPerm_sameCycle_mp (M : FlagMap.{u}) (e : M.Edge)
    (y : (flagDeleteEdge M e).Fl) :
    M.vertPerm.SameCycle y.1 ((flagDeleteEdge M e).vertPerm y).1 := by
  set w₁ := M.τ₁ (M.τ₂ y.1)
  have h1 : w₁ = M.vertPerm y.1 := rfl
  change M.vertPerm.SameCycle y.1 (if M.edgeOf w₁ ≠ e then w₁ else
    if M.edgeOf (M.τ₁ (M.τ₂ w₁)) ≠ e then M.τ₁ (M.τ₂ w₁) else M.τ₁ (M.τ₂ (M.τ₁ (M.τ₂ w₁))))
  by_cases hc1 : M.edgeOf w₁ ≠ e
  · rw [ite_eq_left_iff.mpr (fun h => absurd hc1 h), h1]
    exact ⟨1, by simp⟩
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hc1)]
    set w₂ := M.τ₁ (M.τ₂ w₁)
    have h2 : w₂ = (M.vertPerm ^ (2 : ℤ)) y.1 := by
      rw [zpow_two, Equiv.Perm.mul_apply]; rfl
    by_cases hc2 : M.edgeOf w₂ ≠ e
    · rw [ite_eq_left_iff.mpr (fun h => absurd hc2 h), h2]
      exact ⟨2, rfl⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hc2)]
      have h3 : M.τ₁ (M.τ₂ w₂) = (M.vertPerm ^ (3 : ℤ)) y.1 := by
        rw [show (3 : ℤ) = 1 + 2 by decide, zpow_add, zpow_one, Equiv.Perm.mul_apply, ← h2]
        rfl
      exact ⟨3, h3.symm⟩

/-- On surviving flags `Fl \ e`, `vertPerm` cycles agree with `M.vertPerm` cycles. -/
private theorem deleteEdge_vertPerm_sameCycle_iff (M : FlagMap.{u}) (e : M.Edge)
    (y₁ y₂ : (flagDeleteEdge M e).Fl) :
    (flagDeleteEdge M e).vertPerm.SameCycle y₁ y₂ ↔ M.vertPerm.SameCycle y₁.1 y₂.1 := by
  constructor
  · rintro ⟨k, hk⟩
    induction k using Int.induction_on generalizing y₂ with
    | zero =>
      simp only [zpow_zero, Equiv.Perm.one_apply] at hk
      subst hk; exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply] at hk
      have hprev := ih ((flagDeleteEdge M e).vertPerm ^ (k : ℤ) <| y₁) rfl
      rw [← hk]
      exact hprev.trans (deleteEdge_vertPerm_sameCycle_mp M e _)
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply] at hk
      have hprev := ih ((flagDeleteEdge M e).vertPerm ^ (-k : ℤ) <| y₁) rfl
      have hstep : M.vertPerm.SameCycle y₂.1 ((flagDeleteEdge M e).vertPerm y₂).1 :=
        deleteEdge_vertPerm_sameCycle_mp M e y₂
      have hback : (flagDeleteEdge M e).vertPerm y₂ =
          ((flagDeleteEdge M e).vertPerm ^ (-k : ℤ)) y₁ := by
        simp [← hk]
      rw [hback] at hstep
      exact hprev.trans hstep.symm
  · intro h
    obtain ⟨n, hn⟩ := perm_sameCycle_iff_exists_nat.mp h
    clear h
    induction n using Nat.strong_induction_on generalizing y₁ with
    | ind n ih =>
      cases n with
      | zero =>
        simp only [pow_zero, Equiv.Perm.one_apply] at hn
        have : y₁ = y₂ := Subtype.ext hn
        subst this
        exact Equiv.Perm.SameCycle.refl _ _
      | succ m =>
        -- Check whether the next 1, 2, or 3 steps of `M.vertPerm` leave `e`.
        have hstep1 : (M.vertPerm ^ (m + 1)) y₁.1 = (M.vertPerm ^ m) (M.vertPerm y₁.1) := by
          rw [pow_succ, Equiv.Perm.mul_apply]
        by_cases c1 : M.edgeOf (M.vertPerm y₁.1) ≠ e
        · have hv : ((flagDeleteEdge M e).vertPerm y₁).1 = M.vertPerm y₁.1 := by
            change deleteTau1Fun M e (M.τ₂ y₁.1) = M.τ₁ (M.τ₂ y₁.1)
            unfold deleteTau1Fun
            exact ite_eq_left_iff.mpr (fun h => absurd c1 h)
          have hnext : (M.vertPerm ^ m) ((flagDeleteEdge M e).vertPerm y₁).1 = y₂.1 := by
            rw [hv, ← hstep1, hn]
          have h1 : (flagDeleteEdge M e).vertPerm.SameCycle y₁
              ((flagDeleteEdge M e).vertPerm y₁) := ⟨1, by simp⟩
          exact h1.trans (ih m (by omega) ((flagDeleteEdge M e).vertPerm y₁) hnext)
        · push Not at c1
          cases m with
          | zero =>
            rw [hstep1, pow_zero, Equiv.Perm.one_apply] at hn
            exact absurd (hn ▸ c1) y₂.2
          | succ m' =>
            have hstep2 : (M.vertPerm ^ (m' + 1 + 1)) y₁.1 =
                (M.vertPerm ^ m') (M.vertPerm (M.vertPerm y₁.1)) := by
              rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            by_cases c2 : M.edgeOf (M.vertPerm (M.vertPerm y₁.1)) ≠ e
            · have hv : ((flagDeleteEdge M e).vertPerm y₁).1 = M.vertPerm (M.vertPerm y₁.1) := by
                change deleteTau1Fun M e (M.τ₂ y₁.1) = _
                unfold deleteTau1Fun
                have hc1' : ¬ M.edgeOf (M.τ₁ (M.τ₂ y₁.1)) ≠ e := not_not.mpr c1
                simp only [hc1', ↓reduceIte]
                exact ite_eq_left_iff.mpr (fun h => absurd c2 h)
              have hnext : (M.vertPerm ^ m') ((flagDeleteEdge M e).vertPerm y₁).1 = y₂.1 := by
                rw [hv, ← hstep2, hn]
              have h1 : (flagDeleteEdge M e).vertPerm.SameCycle y₁
                  ((flagDeleteEdge M e).vertPerm y₁) := ⟨1, by simp⟩
              exact h1.trans (ih m' (by omega) ((flagDeleteEdge M e).vertPerm y₁) hnext)
            · push Not at c2
              cases m' with
              | zero =>
                rw [hstep2, pow_zero, Equiv.Perm.one_apply] at hn
                exact absurd (hn ▸ c2) y₂.2
              | succ m'' =>
                have hstep3 : (M.vertPerm ^ (m'' + 1 + 1 + 1)) y₁.1 =
                    (M.vertPerm ^ m'') (M.vertPerm (M.vertPerm (M.vertPerm y₁.1))) := by
                  rw [pow_succ, pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                    Equiv.Perm.mul_apply]
                have hv : ((flagDeleteEdge M e).vertPerm y₁).1 =
                    M.vertPerm (M.vertPerm (M.vertPerm y₁.1)) := by
                  change deleteTau1Fun M e (M.τ₂ y₁.1) = _
                  unfold deleteTau1Fun
                  have hc1' : ¬ M.edgeOf (M.τ₁ (M.τ₂ y₁.1)) ≠ e := not_not.mpr c1
                  have hc2' : ¬ M.edgeOf (M.τ₁ (M.τ₂ (M.τ₁ (M.τ₂ y₁.1)))) ≠ e := not_not.mpr c2
                  simp only [hc1', hc2', ↓reduceIte]
                  rfl
                have hnext : (M.vertPerm ^ m'') ((flagDeleteEdge M e).vertPerm y₁).1 = y₂.1 := by
                  rw [hv, ← hstep3, hn]
                have h1 : (flagDeleteEdge M e).vertPerm.SameCycle y₁
                    ((flagDeleteEdge M e).vertPerm y₁) := ⟨1, by simp⟩
                exact h1.trans (ih m'' (by omega) ((flagDeleteEdge M e).vertPerm y₁) hnext)

/-- Canonical injective vertex inclusion `(flagDeleteEdge M e).Vertex → M.Vertex`. -/
def flagDeleteEdgeVertexMap (M : FlagMap.{u}) (e : M.Edge) :
    (flagDeleteEdge M e).Vertex → M.Vertex :=
  Quotient.lift (fun y : (flagDeleteEdge M e).Fl => M.vertexOf y.1) fun y₁ y₂ h => by
    rw [M.vertexOf_eq_vertexOf_iff]
    rcases (flagDeleteEdge M e).vertexOf_eq_vertexOf_iff.mp (Quotient.sound h) with h | h
    · exact Or.inl ((deleteEdge_vertPerm_sameCycle_iff M e y₁ y₂).mp h)
    · exact Or.inr ((deleteEdge_vertPerm_sameCycle_iff M e ((flagDeleteEdge M e).τ₂ y₁) y₂).mp h)

/-- `flagDeleteEdgeVertexMap` maps `vertexOf y` to `M.vertexOf y.1`. -/
theorem flagDeleteEdgeVertexMap_vertexOf (M : FlagMap.{u}) (e : M.Edge)
    (y : (flagDeleteEdge M e).Fl) :
    flagDeleteEdgeVertexMap M e ((flagDeleteEdge M e).vertexOf y) = M.vertexOf y.1 := by
  rfl

/-- `flagDeleteEdgeVertexMap` is injective. -/
theorem flagDeleteEdgeVertexMap_injective (M : FlagMap.{u}) (e : M.Edge) :
    Function.Injective (flagDeleteEdgeVertexMap M e) := by
  intro v₁ v₂ hv
  obtain ⟨y₁, rfl⟩ := (flagDeleteEdge M e).vertexOf_surjective v₁
  obtain ⟨y₂, rfl⟩ := (flagDeleteEdge M e).vertexOf_surjective v₂
  rw [(flagDeleteEdge M e).vertexOf_eq_vertexOf_iff]
  rcases M.vertexOf_eq_vertexOf_iff.mp hv with h | h
  · exact Or.inl ((deleteEdge_vertPerm_sameCycle_iff M e y₁ y₂).mpr h)
  · exact Or.inr ((deleteEdge_vertPerm_sameCycle_iff M e ((flagDeleteEdge M e).τ₂ y₁) y₂).mpr h)

/-- Every vertex of `M` that is incident to some flag outside `e` lies in the image of
`flagDeleteEdgeVertexMap`. -/
theorem mem_range_flagDeleteEdgeVertexMap_iff (M : FlagMap.{u}) (e : M.Edge) (v : M.Vertex) :
    v ∈ Set.range (flagDeleteEdgeVertexMap M e) ↔
      ∃ y : M.Fl, M.edgeOf y ≠ e ∧ M.vertexOf y = v := by
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨y, rfl⟩ := (flagDeleteEdge M e).vertexOf_surjective w
    exact ⟨y.1, y.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(flagDeleteEdge M e).vertexOf ⟨y, hy⟩, rfl⟩

/-- Every surviving edge in `flagDeleteEdge M e` preserves adjacency in `flagUnderlyingGraph`. -/
theorem flagDeleteEdge_underlying_adj (M : FlagMap.{u}) (e : M.Edge)
    {u v : (flagDeleteEdge M e).Vertex}
    (h : (flagUnderlyingGraph (flagDeleteEdge M e)).Adj u v) :
    (flagUnderlyingGraph M).Adj (flagDeleteEdgeVertexMap M e u) (flagDeleteEdgeVertexMap M e v)
      := by
  obtain ⟨hne, y, rfl, rfl⟩ := h
  refine ⟨fun heq => hne (flagDeleteEdgeVertexMap_injective M e heq), y.1, rfl, rfl⟩

/-- Component inclusion map on connected components from `flagDeleteEdge M e` to `M`. -/
private def deleteCompMap (M : FlagMap.{u}) (e : M.Edge) :
    (flagGraph (flagDeleteEdge M e)).ConnectedComponent → (flagGraph M).ConnectedComponent :=
  Quot.lift (fun y : (flagDeleteEdge M e).Fl => (flagGraph M).connectedComponentMk y.1)
    fun y₁ y₂ h => by
      have hreach : (flagGraph M).Reachable y₁.1 y₂.1 := by
        obtain ⟨p⟩ := h
        induction p with
        | nil => exact Reachable.refl _
        | @cons a b c hab _ ih =>
          have hstep : (flagGraph M).Reachable a.1 b.1 := by
            rcases hab with rfl | rfl | rfl
            · exact Adj.reachable (Or.inl rfl)
            · have hv : M.vertexOf a.1 = M.vertexOf ((flagDeleteEdge M e).τ₁ a).1 := by
                have := flagDeleteEdgeVertexMap_vertexOf M e ((flagDeleteEdge M e).τ₁ a)
                rw [(flagDeleteEdge M e).vertexOf_τ₁, flagDeleteEdgeVertexMap_vertexOf] at this
                exact this
              exact flagGraph_reachable_of_vertexOf_eq M hv
            · exact Adj.reachable (Or.inr (Or.inr rfl))
          exact hstep.trans ih
      exact ConnectedComponent.eq.mpr hreach

private theorem deleteCompMap_mk (M : FlagMap.{u}) (e : M.Edge) (y : (flagDeleteEdge M e).Fl) :
    deleteCompMap M e ((flagGraph (flagDeleteEdge M e)).connectedComponentMk y) =
      (flagGraph M).connectedComponentMk y.1 := rfl

/-- **Euler defect monotonicity under edge deletion**: deleting any `4`-flag edge `e` never
increases `2 * c(M) - χ(M)`. -/
theorem flagDeleteEdge_eulerDefect_le (M : FlagMap.{u}) (e : M.Edge) :
    flagEulerDefect (flagDeleteEdge M e) ≤ flagEulerDefect M := by
  classical
  set M' := flagDeleteEdge M e
  obtain ⟨x, rfl⟩ := M.edgeOf_surjective e
  -- Step 1: Identify the `≤ 2` old faces `U_old = {M.faceOf x, M.faceOf (M.τ₂ x)}` touched by `e`.
  set f₁ : M.Face := M.faceOf x
  set f₂ : M.Face := M.faceOf (M.τ₂ x)
  let Uold : Finset M.Face := {f₁, f₂}
  have hUold_card : Uold.card ≤ 2 := Finset.card_le_two
  -- Any flag `y` with `M.faceOf y ∉ Uold` has `M.edgeOf y ≠ M.edgeOf x`, AND its `τ₁`-partner also
  -- avoids `M.edgeOf x`!
  have hnot_old_edge : ∀ y : M.Fl, M.faceOf y ∉ Uold → M.edgeOf y ≠ M.edgeOf x := by
    intro y hy he
    rcases M.edgeOf_eq_edgeOf_iff.mp he.symm with rfl | rfl | rfl | rfl
    · exact hy (by simp [Uold, f₁])
    · exact hy (by simp [Uold, f₁])
    · exact hy (by simp [Uold, f₂])
    · exact hy (by simp [Uold, f₂])
  have hnot_old_τ₁ : ∀ y : M.Fl, M.faceOf y ∉ Uold → M.edgeOf (M.τ₁ y) ≠ M.edgeOf x := fun y hy =>
    hnot_old_edge (M.τ₁ y) (by simpa [M.faceOf_τ₁] using hy)
  have hnot_old_facePerm : ∀ (y : M'.Fl), M.faceOf y.1 ∉ Uold →
      (M'.facePerm y).1 = M.facePerm y.1 := by
    intro y hy
    change deleteTau1Fun M (M.edgeOf x) (M.τ₀ y.1) = M.τ₁ (M.τ₀ y.1)
    unfold deleteTau1Fun
    have h0 : M.faceOf (M.τ₀ y.1) ∉ Uold := by simpa [M.faceOf_τ₀] using hy
    exact ite_eq_left_iff.mpr (fun h => absurd (hnot_old_τ₁ (M.τ₀ y.1) h0) h)
  -- Consequently, for any `y : M'.Fl` with `M.faceOf y.1 ∉ Uold`, its `M'`-face equals its
  -- `M`-face!
  have hnot_old_sameCycle : ∀ (y₁ y₂ : M'.Fl), M.faceOf y₁.1 ∉ Uold →
      (M'.facePerm.SameCycle y₁ y₂ ↔ M.facePerm.SameCycle y₁.1 y₂.1) := by
    intro y₁ y₂ hy₁
    have hpow : ∀ n : ℕ, ((M'.facePerm ^ n) y₁).1 = (M.facePerm ^ n) y₁.1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        have hcur : M.faceOf ((M'.facePerm ^ n) y₁).1 ∉ Uold := by
          rw [ih]
          have : M.faceOf ((M.facePerm ^ n) y₁.1) = M.faceOf y₁.1 :=
            M.faceOf_eq_faceOf_iff.mpr (Or.inl ⟨-(n : ℤ), by simp⟩)
          rwa [this]
        rw [hnot_old_facePerm _ hcur, ih]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := perm_sameCycle_iff_exists_nat.mp h
      exact ⟨(n : ℤ), by rw [zpow_natCast, ← hpow n, hn]⟩
    · intro h
      obtain ⟨n, hn⟩ := perm_sameCycle_iff_exists_nat.mp h
      exact ⟨(n : ℤ), Subtype.ext (by rw [zpow_natCast, hpow n, hn])⟩
  have hnot_old_face_iff : ∀ (y₁ y₂ : M'.Fl), M.faceOf y₁.1 ∉ Uold →
      (M'.faceOf y₁ = M'.faceOf y₂ ↔ M.faceOf y₁.1 = M.faceOf y₂.1) := by
    intro y₁ y₂ hy₁
    rw [M'.faceOf_eq_faceOf_iff, M.faceOf_eq_faceOf_iff,
      hnot_old_sameCycle y₁ y₂ hy₁,
      hnot_old_sameCycle (M'.τ₀ y₁) y₂ (by
        change M.faceOf (M.τ₀ y₁.1) ∉ Uold
        simpa [M.faceOf_τ₀] using hy₁)]
    rfl
  -- Define `Unew` = faces of `M'` containing at least one flag from `Uold`.
  let Unew : Finset M'.Face :=
    Finset.univ.filter (fun f' : M'.Face => ∃ y : M'.Fl, M'.faceOf y = f' ∧ M.faceOf y.1 ∈ Uold)
  -- Bijection between `{f : M.Face // f ∉ Uold}` and `{f' : M'.Face // f' ∉ Unew}`.
  have hface_diff : (M'.faceCount : ℤ) - (M.faceCount : ℤ) =
      (Unew.card : ℤ) - (Uold.card : ℤ) := by
    have hbij : (Finset.univ.filter fun f : M.Face => f ∉ Uold).card =
        (Finset.univ.filter fun f' : M'.Face => f' ∉ Unew).card := by
      refine Finset.card_bij
        (fun f hf =>
          have hy := M.faceOf_surjective f
          let y := Classical.choose hy
          have hy_eq : M.faceOf y = f := Classical.choose_spec hy
          M'.faceOf ⟨y, hnot_old_edge y (by rw [hy_eq]; exact (Finset.mem_filter.mp hf).2)⟩)
        ?_ ?_ ?_
      · intro f hf
        have hnot : f ∉ Uold := (Finset.mem_filter.mp hf).2
        set y := Classical.choose (M.faceOf_surjective f)
        have hy_eq : M.faceOf y = f := Classical.choose_spec (M.faceOf_surjective f)
        have hy_not : M.faceOf y ∉ Uold := by rwa [hy_eq]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hmem
        obtain ⟨z, hz_eq, hz_old⟩ := (Finset.mem_filter.mp hmem).2
        have hEq : M.faceOf y = M.faceOf z.1 :=
          (hnot_old_face_iff ⟨y, hnot_old_edge y hy_not⟩ z hy_not).mp hz_eq.symm
        exact hy_not (hEq.symm ▸ hz_old)
      · intro f₁ hf₁ f₂ hf₂ heq
        have hnot₁ : f₁ ∉ Uold := (Finset.mem_filter.mp hf₁).2
        set y₁ := Classical.choose (M.faceOf_surjective f₁)
        have hy₁ : M.faceOf y₁ = f₁ := Classical.choose_spec (M.faceOf_surjective f₁)
        have hy₁_not : M.faceOf y₁ ∉ Uold := by rwa [hy₁]
        set y₂ := Classical.choose (M.faceOf_surjective f₂)
        have hy₂ : M.faceOf y₂ = f₂ := Classical.choose_spec (M.faceOf_surjective f₂)
        have hEq := (hnot_old_face_iff ⟨y₁, _⟩ ⟨y₂, _⟩ hy₁_not).mp heq
        exact hy₁.symm.trans (hEq.trans hy₂)
      · intro f' hf'
        have hnot' : f' ∉ Unew := (Finset.mem_filter.mp hf').2
        obtain ⟨y, rfl⟩ := M'.faceOf_surjective f'
        have hy_not : M.faceOf y.1 ∉ Uold := fun h =>
          hnot' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, rfl, h⟩⟩)
        refine ⟨M.faceOf y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_not⟩, ?_⟩
        set z := Classical.choose (M.faceOf_surjective (M.faceOf y.1))
        have hz : M.faceOf z = M.faceOf y.1 :=
          Classical.choose_spec (M.faceOf_surjective (M.faceOf y.1))
        have hz_not : M.faceOf z ∉ Uold := by rwa [hz]
        exact (hnot_old_face_iff ⟨z, _⟩ y hz_not).mpr hz
    have hM_part : M.faceCount =
        (Finset.univ.filter fun f : M.Face => f ∉ Uold).card + Uold.card := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset M.Face))
        (p := fun f => f ∈ Uold)
      have hfilt : Finset.univ.filter (fun f : M.Face => f ∈ Uold) = Uold := by
        ext f; simp
      rw [hfilt, Finset.card_univ, ← M.faceCount_def] at h
      omega
    have hM'_part : M'.faceCount =
        (Finset.univ.filter fun f' : M'.Face => f' ∉ Unew).card + Unew.card := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset M'.Face))
        (p := fun f' => f' ∈ Unew)
      have hfilt : Finset.univ.filter (fun f' : M'.Face => f' ∈ Unew) = Unew := by
        ext f'; simp
      rw [hfilt, Finset.card_univ, ← M'.faceCount_def] at h
      omega
    omega
  -- Step 2: Count surviving vertices (`V - V' ∈ {0, 1, 2}`).
  set v₁ : M.Vertex := M.vertexOf x
  set v₂ : M.Vertex := M.vertexOf (M.τ₀ x)
  have hv_miss : ∀ v : M.Vertex, v ∉ Set.range (flagDeleteEdgeVertexMap M (M.edgeOf x)) →
      v = v₁ ∨ v = v₂ := by
    intro v hv
    obtain ⟨z, rfl⟩ := M.vertexOf_surjective v
    by_cases hz : M.edgeOf z = M.edgeOf x
    · rcases M.edgeOf_eq_edgeOf_iff.mp hz.symm with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl (M.vertexOf_τ₂ x)
      · exact Or.inr (by rw [M.τ₀_τ₂_apply, M.vertexOf_τ₂])
    · exact absurd ((mem_range_flagDeleteEdgeVertexMap_iff M (M.edgeOf x) _).mpr ⟨z, hz, rfl⟩) hv
  let Vdead : Finset M.Vertex :=
    Finset.univ.filter (fun v : M.Vertex => v ∉ Set.range (flagDeleteEdgeVertexMap M (M.edgeOf x)))
  have hV_diff : M'.vertexCount + Vdead.card = M.vertexCount := by
    have himg : (Finset.univ.image (flagDeleteEdgeVertexMap M (M.edgeOf x))).card =
        M'.vertexCount := by
      rw [Finset.card_image_of_injective _ (flagDeleteEdgeVertexMap_injective M (M.edgeOf x)),
        Finset.card_univ, ← M'.vertexCount_def]
    have hcomp : Finset.univ.image (flagDeleteEdgeVertexMap M (M.edgeOf x)) =
        Finset.univ.filter
          (fun v : M.Vertex => v ∈ Set.range (flagDeleteEdgeVertexMap M (M.edgeOf x))) := by
      ext v; simp
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset M.Vertex))
      (p := fun v => v ∈ Set.range (flagDeleteEdgeVertexMap M (M.edgeOf x)))
    rw [← hcomp, himg, Finset.card_univ, ← M.vertexCount_def] at hpart
    exact hpart
  have hVdead_sub : Vdead ⊆ {v₁, v₂} := by
    intro v hv
    rcases hv_miss v (Finset.mem_filter.mp hv).2 with rfl | rfl <;> simp
  -- Step 3: Count connected components (`c' - c ∈ {-1, 0, 1}`).
  -- Every component `c ≠ cx` of `M` is completely untouched (`deleteCompMap` is a bijection off
  -- `cx`),
  -- and the preimage of `cx := mk x` has cardinality `0`, `1`, or `2` (every flag of `cx \ e` is
  -- connected in `M'` to some flag adjacent via `τ₁` to `e`!).
  set cx : (flagGraph M).ConnectedComponent := (flagGraph M).connectedComponentMk x
  have : Fintype (flagGraph M).ConnectedComponent := Fintype.ofFinite _
  have : Fintype (flagGraph M').ConnectedComponent := Fintype.ofFinite _
  have hc_bij_off : ∀ c : (flagGraph M).ConnectedComponent, c ≠ cx →
      (Finset.univ.filter fun c' : (flagGraph M').ConnectedComponent =>
        deleteCompMap M (M.edgeOf x) c' = c).card = 1 := by
    intro c hc
    obtain ⟨z, rfl⟩ := c.exists_rep
    have hz_ne : M.edgeOf z ≠ M.edgeOf x := by
      intro he
      apply hc
      rcases M.edgeOf_eq_edgeOf_iff.mp he.symm with rfl | rfl | rfl | rfl
      · rfl
      · exact ConnectedComponent.eq.mpr (Adj.reachable (Or.inl rfl)).symm
      · exact ConnectedComponent.eq.mpr (Adj.reachable (Or.inr (Or.inr rfl))).symm
      · exact ConnectedComponent.eq.mpr
          ((Adj.reachable (Or.inr (Or.inr rfl))).trans (Adj.reachable (Or.inl rfl))).symm
    refine Finset.card_eq_one.mpr ⟨(flagGraph M').connectedComponentMk ⟨z, hz_ne⟩, ?_⟩
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hmap
      obtain ⟨w, rfl⟩ := c'.exists_rep
      have hreachM : (flagGraph M).Reachable w.1 z :=
        ConnectedComponent.exact (show (flagGraph M).connectedComponentMk w.1 =
          (flagGraph M).connectedComponentMk z from hmap)
      obtain ⟨p⟩ := hreachM
      have hp_avoid : ∀ u ∈ p.support, M.edgeOf u ≠ M.edgeOf x := by
        intro u hu he
        apply hc
        have hru : (flagGraph M).Reachable u z := ⟨p.dropUntil u hu⟩
        have hrx : (flagGraph M).Reachable x u := by
          rcases M.edgeOf_eq_edgeOf_iff.mp he.symm with rfl | rfl | rfl | rfl
          · exact Reachable.refl _
          · exact Adj.reachable (Or.inl rfl)
          · exact Adj.reachable (Or.inr (Or.inr rfl))
          · exact (Adj.reachable (Or.inr (Or.inr rfl))).trans (Adj.reachable (Or.inl rfl))
        exact (ConnectedComponent.eq.mpr (hrx.trans hru)).symm
      suffices hlift : ∀ {a b : M.Fl} (q : (flagGraph M).Walk a b),
          (∀ u ∈ q.support, M.edgeOf u ≠ M.edgeOf x) →
          ∀ (ha : M.edgeOf a ≠ M.edgeOf x) (hb : M.edgeOf b ≠ M.edgeOf x),
            (flagGraph M').Reachable ⟨a, ha⟩ ⟨b, hb⟩ from
        ConnectedComponent.eq.mpr (hlift p hp_avoid w.2 hz_ne)
      intro a b q
      induction q with
      | nil => intro _ ha hb; exact Reachable.refl _
      | @cons u₁ u₂ u₃ h12 q' ih =>
        intro hav hu₁ hu₃
        have hu₂ : M.edgeOf u₂ ≠ M.edgeOf x :=
          hav u₂ (by simp [Walk.support_cons])
        have hstep : (flagGraph M').Adj ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := by
          rcases h12 with rfl | rfl | rfl
          · exact Or.inl rfl
          · right; left
            apply Subtype.ext
            change M.τ₁ u₁ = deleteTau1Fun M (M.edgeOf x) u₁
            unfold deleteTau1Fun
            exact (ite_eq_left_iff.mpr (fun h => absurd hu₂ h)).symm
          · exact Or.inr (Or.inr rfl)
        exact (Adj.reachable hstep).trans
          (ih (fun u hu => hav u (by simp [Walk.support_cons, hu])) hu₂ hu₃)
    · rintro rfl
      exact deleteCompMap_mk M (M.edgeOf x) ⟨z, hz_ne⟩
  let CxFib : Finset (flagGraph M').ConnectedComponent :=
    Finset.univ.filter fun c' => deleteCompMap M (M.edgeOf x) c' = cx
  have hCx_reach : ∀ w : M'.Fl, (flagGraph M).connectedComponentMk w.1 = cx →
      ∃ z : M'.Fl, (M.vertexOf z.1 = v₁ ∨ M.vertexOf z.1 = v₂) ∧ (flagGraph M').Reachable w z := by
    intro w hw
    obtain ⟨p⟩ := ConnectedComponent.exact hw
    suffices hwalk : ∀ {a b : M.Fl} (q : (flagGraph M).Walk a b)
        (ha : M.edgeOf a ≠ M.edgeOf x), M.edgeOf b = M.edgeOf x →
        ∃ z : M'.Fl, (M.vertexOf z.1 = v₁ ∨ M.vertexOf z.1 = v₂) ∧
          (flagGraph M').Reachable ⟨a, ha⟩ z from
      hwalk p w.2 rfl
    intro a b q
    induction q with
    | nil => intro ha hb; exact absurd hb ha
    | @cons u₁ u₂ u₃ h12 q' ih =>
      intro hu₁ hu₃
      by_cases hu₂ : M.edgeOf u₂ = M.edgeOf x
      · -- `u₁ ∉ e`, `u₂ ∈ e`, and `(flagGraph M).Adj u₁ u₂`: must be `u₂ = M.τ₁ u₁`!
        have hτ₁ : u₂ = M.τ₁ u₁ := by
          rcases h12 with rfl | rfl | rfl
          · exact absurd (by rwa [M.edgeOf_τ₀] at hu₂) hu₁
          · rfl
          · exact absurd (by rwa [M.edgeOf_τ₂] at hu₂) hu₁
        refine ⟨⟨u₁, hu₁⟩, ?_, Reachable.refl _⟩
        have hv : M.vertexOf u₁ = M.vertexOf u₂ := by rw [hτ₁, M.vertexOf_τ₁]
        rw [hv]
        rcases M.edgeOf_eq_edgeOf_iff.mp hu₂.symm with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl (M.vertexOf_τ₂ x)
        · exact Or.inr (by rw [M.τ₀_τ₂_apply, M.vertexOf_τ₂])
      · have hstep : (flagGraph M').Adj ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := by
          rcases h12 with rfl | rfl | rfl
          · exact Or.inl rfl
          · right; left
            apply Subtype.ext
            change M.τ₁ u₁ = deleteTau1Fun M (M.edgeOf x) u₁
            unfold deleteTau1Fun
            exact (ite_eq_left_iff.mpr (fun h => absurd hu₂ h)).symm
          · exact Or.inr (Or.inr rfl)
        obtain ⟨z, hzv, hrz⟩ := ih hu₂ hu₃
        exact ⟨z, hzv, (Adj.reachable hstep).trans hrz⟩
  -- Moreover, ANY two flags `z₁, z₂ : M'.Fl` with `M.vertexOf z₁.1 = M.vertexOf z₂.1` have
  -- `M'.vertexOf z₁ = M'.vertexOf z₂` (by injectivity of `flagDeleteEdgeVertexMap`), hence are
  -- reachable in `flagGraph M'`!
  have hsame_v_reach : ∀ z₁ z₂ : M'.Fl, M.vertexOf z₁.1 = M.vertexOf z₂.1 →
      (flagGraph M').Reachable z₁ z₂ := fun z₁ z₂ hv =>
    flagGraph_reachable_of_vertexOf_eq M' (flagDeleteEdgeVertexMap_injective M (M.edgeOf x) hv)
  -- Component count relation: `c' + 1 = c + CxFib.card`.
  have hcomp_diff : (flagComponentCount M' : ℤ) - (flagComponentCount M : ℤ) =
      (CxFib.card : ℤ) - 1 := by
    have hM' : flagComponentCount M' =
        ∑ c : (flagGraph M).ConnectedComponent,
          (Finset.univ.filter fun c' => deleteCompMap M (M.edgeOf x) c' = c).card := by
      rw [flagComponentCount, Nat.card_eq_fintype_card, ← Finset.card_univ]
      have hbi : (Finset.univ : Finset (flagGraph M').ConnectedComponent) =
          Finset.univ.biUnion
            (fun c => Finset.univ.filter fun c' => deleteCompMap M (M.edgeOf x) c' = c) := by
        ext c'; simp
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (flagGraph M).ConnectedComponent)
          (fun c => Finset.univ.filter fun c' => deleteCompMap M (M.edgeOf x) c' = c) := by
        intro a _ b _ hab
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c' ha hb
        exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      conv_lhs => rw [hbi]
      exact Finset.card_biUnion hdisj
    rw [hM']
    have hsplit := Finset.add_sum_erase (s :=
      (Finset.univ : Finset (flagGraph M).ConnectedComponent))
      (f := fun c => (Finset.univ.filter fun c' => deleteCompMap M (M.edgeOf x) c' = c).card)
      (a := cx) (Finset.mem_univ cx)
    have herase : ∑ c ∈ Finset.univ.erase cx,
        (Finset.univ.filter fun c' => deleteCompMap M (M.edgeOf x) c' = c).card =
        flagComponentCount M - 1 := by
      have hcongr : ∑ c ∈ Finset.univ.erase cx,
          (Finset.univ.filter fun c' => deleteCompMap M (M.edgeOf x) c' = c).card =
          ∑ _c ∈ Finset.univ.erase cx, 1 :=
        Finset.sum_congr rfl fun c hc => hc_bij_off c (Finset.ne_of_mem_erase hc)
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ cx), Finset.card_univ,
        flagComponentCount, Nat.card_eq_fintype_card]
    have hcpos : 1 ≤ flagComponentCount M := by
      rw [flagComponentCount, Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ⟨cx⟩
    change CxFib.card + _ = _ at hsplit
    omega
  -- Helper: if `v ∈ {v₁, v₂}` survives (`v ∉ Vdead`), then there is a flag `y : M'.Fl` with
  -- `M.vertexOf y.1 = v` and `M.faceOf y.1 ∈ Uold`.
  have hsurv_in_Uold : ∀ v : M.Vertex, (v = v₁ ∨ v = v₂) → v ∉ Vdead →
      ∃ y : M'.Fl, M.vertexOf y.1 = v ∧ M.faceOf y.1 ∈ Uold := by
    intro v hv hnot
    have hmem : v ∈ Set.range (flagDeleteEdgeVertexMap M (M.edgeOf x)) := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    obtain ⟨y₀, hy₀_ne, hy₀_v⟩ := (mem_range_flagDeleteEdgeVertexMap_iff M (M.edgeOf x) v).mp hmem
    have hex_e : ∃ z : M.Fl, M.edgeOf z = M.edgeOf x ∧ M.vertexOf z = v := by
      rcases hv with rfl | rfl
      · exact ⟨x, rfl, rfl⟩
      · exact ⟨M.τ₀ x, M.edgeOf_τ₀ x, rfl⟩
    obtain ⟨z, hz_e, hz_v⟩ := hex_e
    have hsame : M.vertPerm.SameCycle y₀ z ∨ M.vertPerm.SameCycle (M.τ₂ y₀) z :=
      M.vertexOf_eq_vertexOf_iff.mp (hy₀_v.trans hz_v.symm)
    have hfind : ∀ (a : M.Fl), M.edgeOf a ≠ M.edgeOf x → M.vertexOf a = v →
        M.vertPerm.SameCycle a z → ∃ y : M'.Fl, M.vertexOf y.1 = v ∧ M.faceOf y.1 ∈ Uold := by
      intro a ha_ne ha_v hsc
      obtain ⟨n, hn⟩ := perm_sameCycle_iff_exists_nat.mp hsc
      induction n generalizing a with
      | zero =>
        simp only [pow_zero, Equiv.Perm.one_apply] at hn
        exact absurd (hn ▸ hz_e) ha_ne
      | succ n ih =>
        have hstep : (M.vertPerm ^ (n + 1)) a = (M.vertPerm ^ n) (M.vertPerm a) := by
          rw [pow_succ, Equiv.Perm.mul_apply]
        by_cases hnext : M.edgeOf (M.vertPerm a) = M.edgeOf x
        · refine ⟨⟨M.τ₂ a, by rw [M.edgeOf_τ₂]; exact ha_ne⟩, by rw [M.vertexOf_τ₂, ha_v], ?_⟩
          have hf_eq : M.faceOf (M.τ₂ a) = M.faceOf (M.vertPerm a) := by
            rw [← M.faceOf_τ₁ (M.τ₂ a)]; rfl
          rw [hf_eq]
          rcases M.edgeOf_eq_edgeOf_iff.mp hnext.symm with h | h | h | h <;>
            simp [h, Uold, f₁, f₂]
        · exact ih (M.vertPerm a) hnext (by rw [M.vertexOf_vertPerm, ha_v])
            ⟨(n : ℤ), by simpa [← hstep] using hn⟩ (by rwa [← hstep])
    rcases hsame with h1 | h2
    · exact hfind y₀ hy₀_ne hy₀_v h1
    · exact hfind (M.τ₂ y₀) (by rw [M.edgeOf_τ₂]; exact hy₀_ne) (by rw [M.vertexOf_τ₂, hy₀_v]) h2
  have hdelta : flagEulerDefect M' - flagEulerDefect M =
      2 * (CxFib.card : ℤ) + (Vdead.card : ℤ) + (Uold.card : ℤ) - (Unew.card : ℤ) - 3 := by
    have he : M'.edgeCount + 1 = M.edgeCount := flagDeleteEdge_edgeCount M (M.edgeOf x)
    rw [flagEulerDefect_eq, flagEulerDefect_eq, flagEulerChar_eq, flagEulerChar_eq]
    omega
  suffices hkey : 2 * CxFib.card + Vdead.card + Uold.card ≤ Unew.card + 3 by
    linarith [hdelta, show (2 * CxFib.card + Vdead.card + Uold.card : ℤ) ≤ Unew.card + 3 by
      exact_mod_cast hkey]
  -- Helper for dead-endpoint `f₁ = f₂`: if `v₁` is dead and `v₁ ≠ v₂`, then `f₁ = f₂`.
  have hdead_v1_f12 : v₁ ∈ Vdead → v₁ ≠ v₂ → f₁ = f₂ := by
    intro h1d hv12
    have hτ₁x_e : M.edgeOf (M.τ₁ x) = M.edgeOf x := by
      by_contra hne
      exact (Finset.mem_filter.mp h1d).2
        ((mem_range_flagDeleteEdgeVertexMap_iff M (M.edgeOf x) v₁).mpr
          ⟨M.τ₁ x, hne, M.vertexOf_τ₁ x⟩)
    have hτ₁x_eq : M.τ₁ x = M.τ₂ x := by
      rcases M.edgeOf_eq_edgeOf_iff.mp hτ₁x_e.symm with h | h | h | h
      · exact absurd h (M.τ₁_ne x)
      · exact absurd (show v₁ = v₂ by
          change M.vertexOf x = M.vertexOf (M.τ₀ x); rw [← M.vertexOf_τ₁ x, h]) hv12
      · exact h
      · exact absurd (show v₁ = v₂ by
          change M.vertexOf x = M.vertexOf (M.τ₀ x)
          rw [← M.vertexOf_τ₁ x, h, M.τ₀_τ₂_apply, M.vertexOf_τ₂]) hv12
    change M.faceOf x = M.faceOf (M.τ₂ x)
    rw [← hτ₁x_eq, M.faceOf_τ₁]
  by_cases h1dead : v₁ ∈ Vdead <;> by_cases h2dead : v₂ ∈ Vdead
  · -- Both `v₁, v₂` are dead: `CxFib.card = 0`, `Vdead.card ≤ 2`.
    have hCx0 : CxFib.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro c' hc'
      obtain ⟨w, rfl⟩ := c'.exists_rep
      obtain ⟨z, hz, _⟩ :=
        hCx_reach w (show (flagGraph M).connectedComponentMk w.1 = cx from
          (Finset.mem_filter.mp hc').2)
      have hmem : M.vertexOf z.1 ∈ Set.range (flagDeleteEdgeVertexMap M (M.edgeOf x)) :=
        ⟨M'.vertexOf z, rfl⟩
      rcases hz with h | h
      · exact (Finset.mem_filter.mp h1dead).2 (h ▸ hmem)
      · exact (Finset.mem_filter.mp h2dead).2 (h ▸ hmem)
    by_cases hv12 : v₁ = v₂
    · have hVd1 : Vdead.card ≤ 1 := by
        have : Vdead ⊆ {v₁} := by intro v hv; simpa [hv12] using hVdead_sub hv
        exact le_trans (Finset.card_le_card this) (by simp)
      omega
    · have hU1 : Uold.card = 1 := by simp [Uold, hdead_v1_f12 h1dead hv12]
      have hVd2 : Vdead.card ≤ 2 := le_trans (Finset.card_le_card hVdead_sub) Finset.card_le_two
      omega
  · -- `v₁` dead, `v₂` alive (`v₁ ≠ v₂`, pendant edge at `v₁`).
    have hv12 : v₁ ≠ v₂ := fun h => h2dead (h ▸ h1dead)
    have hVd1 : Vdead.card ≤ 1 := le_trans (Finset.card_le_card (show Vdead ⊆ {v₁} from fun v hv =>
      (Finset.mem_insert.mp (hVdead_sub hv)).elim (fun h => h ▸ by simp)
        (fun h => absurd (Finset.mem_singleton.mp h ▸ hv) h2dead))) (by simp)
    have hU1 : Uold.card = 1 := by simp [Uold, hdead_v1_f12 h1dead hv12]
    obtain ⟨y₂, hy₂v, hy₂f⟩ := hsurv_in_Uold v₂ (Or.inr rfl) h2dead
    have hUnew1 : 1 ≤ Unew.card :=
      Finset.card_pos.mpr ⟨M'.faceOf y₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y₂, rfl, hy₂f⟩⟩⟩
    have hCx1 : CxFib.card ≤ 1 := le_trans (Finset.card_le_card (show
        CxFib ⊆ {(flagGraph M').connectedComponentMk y₂} from fun c' hc' => by
      obtain ⟨w, rfl⟩ := c'.exists_rep
      obtain ⟨z, hz, hrw⟩ := hCx_reach w
        (show (flagGraph M).connectedComponentMk w.1 = cx from (Finset.mem_filter.mp hc').2)
      have hzv2 : M.vertexOf z.1 = v₂ := hz.elim
        (fun h => absurd ⟨M'.vertexOf z, h⟩ (Finset.mem_filter.mp h1dead).2) id
      exact Finset.mem_singleton.mpr
        (ConnectedComponent.eq.mpr (hrw.trans (hsame_v_reach z y₂ (hzv2.trans hy₂v.symm))))))
      (by simp)
    omega
  · -- `v₁` alive, `v₂` dead (`v₁ ≠ v₂`, pendant edge at `v₂`).
    have hv12 : v₁ ≠ v₂ := fun h => h1dead (h ▸ h2dead)
    have hVd1 : Vdead.card ≤ 1 := le_trans (Finset.card_le_card (show Vdead ⊆ {v₂} from fun v hv =>
      (Finset.mem_insert.mp (hVdead_sub hv)).elim (fun h => absurd (h ▸ hv) h1dead) id)) (by simp)
    have hτ₁x_e : M.edgeOf (M.τ₁ (M.τ₀ x)) = M.edgeOf x := by
      by_contra hne
      exact (Finset.mem_filter.mp h2dead).2
        ((mem_range_flagDeleteEdgeVertexMap_iff M (M.edgeOf x) v₂).mpr
          ⟨M.τ₁ (M.τ₀ x), hne, M.vertexOf_τ₁ (M.τ₀ x)⟩)
    have hτ₁x_eq : M.τ₁ (M.τ₀ x) = M.τ₀ (M.τ₂ x) := by
      rcases M.edgeOf_eq_edgeOf_iff.mp hτ₁x_e.symm with h | h | h | h
      · exact absurd (show v₂ = v₁ by
          change M.vertexOf (M.τ₀ x) = M.vertexOf x; rw [← M.vertexOf_τ₁ (M.τ₀ x), h]) hv12.symm
      · exact absurd h (M.τ₁_ne (M.τ₀ x))
      · exact absurd (show v₂ = v₁ by
          change M.vertexOf (M.τ₀ x) = M.vertexOf x
          rw [← M.vertexOf_τ₁ (M.τ₀ x), h, M.vertexOf_τ₂]) hv12.symm
      · exact h
    have hf12 : f₁ = f₂ := by
      have h1 : M.faceOf (M.τ₀ x) = M.faceOf (M.τ₁ (M.τ₀ x)) := (M.faceOf_τ₁ (M.τ₀ x)).symm
      rw [hτ₁x_eq, M.faceOf_τ₀, M.faceOf_τ₀] at h1; exact h1
    have hU1 : Uold.card = 1 := by simp [Uold, hf12]
    obtain ⟨y₁, hy₁v, hy₁f⟩ := hsurv_in_Uold v₁ (Or.inl rfl) h1dead
    have hUnew1 : 1 ≤ Unew.card :=
      Finset.card_pos.mpr ⟨M'.faceOf y₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y₁, rfl, hy₁f⟩⟩⟩
    have hCx1 : CxFib.card ≤ 1 := le_trans (Finset.card_le_card (show
        CxFib ⊆ {(flagGraph M').connectedComponentMk y₁} from fun c' hc' => by
      obtain ⟨w, rfl⟩ := c'.exists_rep
      obtain ⟨z, hz, hrw⟩ := hCx_reach w
        (show (flagGraph M).connectedComponentMk w.1 = cx from (Finset.mem_filter.mp hc').2)
      have hzv1 : M.vertexOf z.1 = v₁ := hz.elim id
        (fun h => absurd ⟨M'.vertexOf z, h⟩ (Finset.mem_filter.mp h2dead).2)
      exact Finset.mem_singleton.mpr
        (ConnectedComponent.eq.mpr (hrw.trans (hsame_v_reach z y₁ (hzv1.trans hy₁v.symm))))))
      (by simp)
    omega
  · -- Both `v₁` and `v₂` alive: `Vdead.card = 0`, `CxFib.card ≤ 2`, `Unew.card ≥ 1`.
    have hVd0 : Vdead.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rcases Finset.mem_insert.mp (hVdead_sub hv) with rfl | hv2
      · exact h1dead hv
      · exact h2dead (Finset.mem_singleton.mp hv2 ▸ hv)
    obtain ⟨y₁, hy₁v, hy₁f⟩ := hsurv_in_Uold v₁ (Or.inl rfl) h1dead
    obtain ⟨y₂, hy₂v, hy₂f⟩ := hsurv_in_Uold v₂ (Or.inr rfl) h2dead
    have hUnew1 : 1 ≤ Unew.card :=
      Finset.card_pos.mpr ⟨M'.faceOf y₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y₁, rfl, hy₁f⟩⟩⟩
    have hCx_sub : CxFib ⊆ {(flagGraph M').connectedComponentMk y₁,
        (flagGraph M').connectedComponentMk y₂} := by
      intro c' hc'
      obtain ⟨w, rfl⟩ := c'.exists_rep
      obtain ⟨z, hz, hrw⟩ := hCx_reach w
        (show (flagGraph M).connectedComponentMk w.1 = cx from (Finset.mem_filter.mp hc').2)
      rcases hz with h | h
      · have hEq : (flagGraph M').connectedComponentMk w =
            (flagGraph M').connectedComponentMk y₁ :=
          ConnectedComponent.eq.mpr (hrw.trans (hsame_v_reach z y₁ (h.trans hy₁v.symm)))
        exact Finset.mem_insert.mpr (Or.inl hEq)
      · have hEq : (flagGraph M').connectedComponentMk w =
            (flagGraph M').connectedComponentMk y₂ :=
          ConnectedComponent.eq.mpr (hrw.trans (hsame_v_reach z y₂ (h.trans hy₂v.symm)))
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hEq)
    have hCx2 : CxFib.card ≤ 2 := le_trans (Finset.card_le_card hCx_sub) Finset.card_le_two
    by_cases hCx_le1 : CxFib.card ≤ 1
    · -- Non-bridge: `2 * 1 + 0 + 2 ≤ 1 + 3`!
      omega
    · -- Bridge (`CxFib.card = 2`): `y₁` and `y₂` are in DIFFERENT components of `M'`!
      have hnot_reach : ¬ (flagGraph M').Reachable y₁ y₂ := by
        intro hreach
        have heq : (flagGraph M').connectedComponentMk y₁ =
          (flagGraph M').connectedComponentMk y₂ :=
          ConnectedComponent.eq.mpr hreach
        have h1 : CxFib.card ≤ 1 := by
          rw [heq] at hCx_sub
          have hsub' : CxFib ⊆ {(flagGraph M').connectedComponentMk y₂} := by
            intro c' hc'; simpa using hCx_sub hc'
          exact le_trans (Finset.card_le_card hsub') (by simp)
        omega
      -- Since `y₁, y₂` are in different components of `M'`, `M'.faceOf y₁ ≠ M'.faceOf y₂` ⇒
      -- `Unew.card ≥ 2`!
      have hfy_ne : M'.faceOf y₁ ≠ M'.faceOf y₂ := fun h =>
        hnot_reach (flagGraph_reachable_of_faceOf_eq M' h)
      have hUnew2 : 2 ≤ Unew.card := by
        have hsub : ({M'.faceOf y₁, M'.faceOf y₂} : Finset M'.Face) ⊆ Unew := by
          intro f' hf'
          rcases Finset.mem_insert.mp hf' with rfl | hf2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y₁, rfl, hy₁f⟩⟩
          · rw [Finset.mem_singleton.mp hf2]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y₂, rfl, hy₂f⟩⟩
        have h2 : ({M'.faceOf y₁, M'.faceOf y₂} : Finset M'.Face).card = 2 :=
          Finset.card_pair hfy_ne
        exact h2 ▸ Finset.card_le_card hsub
      -- And `f₁ = f₂` (`Uold.card = 1`), because if `f₁ ≠ f₂` then walking around `f₁` via
      -- `M.facePerm` from `M.τ₁ x` to `M.τ₁ (M.τ₀ x)` stays completely outside `M.edgeOf x`,
      -- connecting `v₁` to `v₂` in `M'` (hence connecting `y₁` to `y₂`), contradiction!
      have hf12 : f₁ = f₂ := by
        by_contra hf_ne
        -- Every flag `w` on `f₁` with `w ∉ {x, M.τ₀ x}` has `M.edgeOf w ≠ M.edgeOf x`!
        have hf1_avoid : ∀ w : M.Fl, M.faceOf w = f₁ → w ≠ x → w ≠ M.τ₀ x →
            M.edgeOf w ≠ M.edgeOf x := by
          intro w hw hwx hw0 he
          rcases M.edgeOf_eq_edgeOf_iff.mp he.symm with rfl | rfl | rfl | rfl
          · exact hwx rfl
          · exact hw0 rfl
          · exact hf_ne hw.symm
          · exact hf_ne (by rw [← hw, M.faceOf_τ₀])
        -- In `M.facePerm`, `M.facePerm x = M.τ₁ (M.τ₀ x)` and `M.facePerm⁻¹ x = M.τ₀ (M.τ₁ x)`.
        -- Note `M.τ₁ x ∉ {x, M.τ₀ x}`? Wait: `M.τ₁ x ≠ x` always; what if `M.τ₁ x = M.τ₀ x`?
        -- Then `v₁ = M.vertexOf x = M.vertexOf (M.τ₁ x) = M.vertexOf (M.τ₀ x) = v₂`, contradicting
        -- `hnot_reach` (via `hsame_v_reach`)!
        have hv12 : v₁ ≠ v₂ :=
          fun h => hnot_reach (hsame_v_reach y₁ y₂ (hy₁v.trans (h.trans hy₂v.symm)))
        have hτ₁x_ne : M.edgeOf (M.τ₁ x) ≠ M.edgeOf x :=
          hf1_avoid (M.τ₁ x) (M.faceOf_τ₁ x) (M.τ₁_ne x) (fun h => hv12 (show v₁ = v₂ by
            change M.vertexOf x = M.vertexOf (M.τ₀ x); rw [← M.vertexOf_τ₁ x, h]))
        have hτ₁0x_ne : M.edgeOf (M.τ₁ (M.τ₀ x)) ≠ M.edgeOf x :=
          hf1_avoid (M.τ₁ (M.τ₀ x)) (by rw [M.faceOf_τ₁, M.faceOf_τ₀])
            (fun h => hv12.symm (show v₂ = v₁ by
              change M.vertexOf (M.τ₀ x) = M.vertexOf x; rw [← M.vertexOf_τ₁ (M.τ₀ x), h]))
            (M.τ₁_ne (M.τ₀ x))
        set d := Function.minimalPeriod M.facePerm x
        have hd_pos : 0 < d := by
          change 0 < Function.minimalPeriod M.facePerm x
          rw [← M.faceDegree_faceOf_eq_minimalPeriod]
          exact M.faceDegree_pos _
        have hd_ge2 : 2 ≤ d := by
          by_contra hlt
          have hd1 : d = 1 := by omega
          have hfix : M.facePerm x = x := by
            have hper : (M.facePerm^[d]) x = x := Function.iterate_minimalPeriod
            rw [hd1] at hper
            exact hper
          have : M.τ₁ (M.τ₀ x) = x := hfix
          exact hv12.symm (show v₂ = v₁ by
            change M.vertexOf (M.τ₀ x) = M.vertexOf x; rw [← M.vertexOf_τ₁ (M.τ₀ x), this])
        have hpow_ne : ∀ k : ℕ, 1 ≤ k → k < d →
            M.edgeOf ((M.facePerm ^ k) x) ≠ M.edgeOf x := by
          intro k hk1 hkd
          have hface : M.faceOf ((M.facePerm ^ k) x) = f₁ :=
            M.faceOf_eq_faceOf_iff.mpr (Or.inl ⟨-(k : ℤ), by simp⟩)
          have hne_x : (M.facePerm ^ k) x ≠ x := fun h => by
            have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := M.facePerm) (x := x)
              hkd hd_pos (by simpa [Equiv.Perm.coe_pow] using h)
            omega
          have hne_0x : (M.facePerm ^ k) x ≠ M.τ₀ x := fun h =>
            M.not_sameCycle_facePerm_τ₀ x ⟨(k : ℤ), by simpa using h⟩
          exact hf1_avoid _ hface hne_x hne_0x
        have hchain : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d),
            (flagGraph M').Reachable
              ⟨(M.facePerm ^ 1) x, hpow_ne 1 le_rfl (by omega)⟩
              ⟨(M.facePerm ^ k) x, hpow_ne k hk1 hkd⟩ := by
          intro k hk1 hkd
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk0 : k = 0
            · subst hk0; exact Reachable.refl _
            · have hprev := ih (by omega) (by omega)
              set z : M'.Fl := ⟨(M.facePerm ^ k) x, hpow_ne k (by omega) (by omega)⟩
              have hτ₀_adj : (flagGraph M').Adj z (M'.τ₀ z) := Or.inl rfl
              have hnext_ne : M.edgeOf (M.τ₁ (M.τ₀ z.1)) ≠ M.edgeOf x := by
                have hEq : M.τ₁ (M.τ₀ z.1) = (M.facePerm ^ (k + 1)) x := by
                  rw [pow_succ', Equiv.Perm.mul_apply]; rfl
                rw [hEq]
                exact hpow_ne (k + 1) hk1 hkd
              have hτ₁_adj : (flagGraph M').Adj (M'.τ₀ z)
                  ⟨(M.facePerm ^ (k + 1)) x, hpow_ne (k + 1) hk1 hkd⟩ := by
                right; left
                apply Subtype.ext
                change (M.facePerm ^ (k + 1)) x = deleteTau1Fun M (M.edgeOf x) (M.τ₀ z.1)
                unfold deleteTau1Fun
                rw [ite_eq_left_iff.mpr (fun h => absurd hnext_ne h)]
                rw [pow_succ', Equiv.Perm.mul_apply]; rfl
              exact hprev.trans ((Adj.reachable hτ₀_adj).trans (Adj.reachable hτ₁_adj))
        have hpath := hchain (d - 1) (by omega) (by omega)
        have hend_eq : (M.facePerm ^ (d - 1)) x = M.τ₀ (M.τ₁ x) := by
          have hper : (M.facePerm ^ d) x = x := by
            rw [Equiv.Perm.coe_pow]
            exact Function.iterate_minimalPeriod
          have hstep : M.facePerm ((M.facePerm ^ (d - 1)) x) = x := by
            have hd' : d - 1 + 1 = d := by omega
            rw [← Equiv.Perm.mul_apply, ← pow_succ', hd', hper]
          have h1 := congrArg M.τ₁ hstep
          change M.τ₁ (M.τ₁ (M.τ₀ ((M.facePerm ^ (d - 1)) x))) = M.τ₁ x at h1
          rw [M.τ₁_apply_apply] at h1
          have h2 := congrArg M.τ₀ h1
          rwa [M.τ₀_apply_apply] at h2
        have hr_start : (flagGraph M').Reachable y₂
            ⟨(M.facePerm ^ 1) x, hpow_ne 1 le_rfl (by omega)⟩ :=
          hsame_v_reach y₂ _ (hy₂v.trans (by
            change v₂ = M.vertexOf (M.τ₁ (M.τ₀ x))
            exact (M.vertexOf_τ₁ (M.τ₀ x)).symm))
        have hr_end : (flagGraph M').Reachable
            ⟨(M.facePerm ^ (d - 1)) x, hpow_ne (d - 1) (by omega) (by omega)⟩ y₁ := by
          have hstep0 : (flagGraph M').Adj
              ⟨(M.facePerm ^ (d - 1)) x, hpow_ne (d - 1) (by omega) (by omega)⟩
              ⟨M.τ₁ x, hτ₁x_ne⟩ := by
            left
            apply Subtype.ext
            change M.τ₁ x = M.τ₀ ((M.facePerm ^ (d - 1)) x)
            rw [hend_eq, M.τ₀_apply_apply]
          exact (Adj.reachable hstep0).trans
            (hsame_v_reach ⟨M.τ₁ x, hτ₁x_ne⟩ y₁ ((M.vertexOf_τ₁ x).trans hy₁v.symm))
        exact hnot_reach ((hr_start.trans hpath).trans hr_end).symm
      have hU1 : Uold.card = 1 := by simp [Uold, hf12]
      omega

/-- **Fundamental Euler bound for all flag maps**: `χ(M) ≤ 2 * c(M)` (i.e., `flagEulerDefect M ≥ 0`)
for every finite flag map `M`, orientable or non-orientable. -/
theorem flagEulerChar_le_two_mul_componentCount (M : FlagMap.{u}) :
    flagEulerChar M ≤ 2 * (flagComponentCount M : ℤ) := by
  suffices h : ∀ n : ℕ, ∀ N : FlagMap.{u}, N.edgeCount = n → 0 ≤ flagEulerDefect N by
    have := h M.edgeCount M rfl
    rw [flagEulerDefect_eq] at this
    omega
  intro n
  induction n with
  | zero =>
    intro N hN
    have : IsEmpty N.Fl := Fintype.card_eq_zero_iff.mp (by have := N.four_mul_edgeCount; omega)
    have hV0 : N.vertexCount = 0 := FlagMap.vertexCount_def N ▸ Fintype.card_eq_zero_iff.mpr
      ⟨fun v => isEmptyElim (N.vertexOf_surjective v).choose⟩
    have hF0 : N.faceCount = 0 := FlagMap.faceCount_def N ▸ Fintype.card_eq_zero_iff.mpr
      ⟨fun f => isEmptyElim (N.faceOf_surjective f).choose⟩
    have hC0 : flagComponentCount N = 0 := by
      have : IsEmpty (flagGraph N).ConnectedComponent := ⟨fun c => isEmptyElim c.exists_rep.choose⟩
      have := Fintype.ofFinite (flagGraph N).ConnectedComponent
      exact Nat.card_eq_fintype_card.trans Fintype.card_eq_zero
    rw [flagEulerDefect_eq, flagEulerChar_eq, hV0, hN, hF0, hC0]; norm_num
  | succ n ih =>
    intro N hN
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by rw [← N.edgeCount_def]; omega : 0 < _)
    exact (ih (flagDeleteEdge N e) (by have := flagDeleteEdge_edgeCount N e; omega)).trans
      (flagDeleteEdge_eulerDefect_le N e)

/-- Connected specialization: every connected flag map satisfies `flagEulerChar M ≤ 2`. -/
theorem flagEulerChar_le_two_of_isConnected {M : FlagMap.{u}} (hM : flagIsConnected M) :
    flagEulerChar M ≤ 2 := by
  simpa [flagComponentCount_eq_one_of_isConnected hM] using
    flagEulerChar_le_two_mul_componentCount M

/-- Surface edge contraction on a flag map: dualize, delete the dual edge, dualize back. -/
@[expose] def flagContractEdge (M : FlagMap.{u}) (e : M.Edge) : FlagMap.{u} :=
  flagDual (flagDeleteEdge (flagDual M) ((flagDualEdgeEquiv M).symm e))

/-- Edge contraction decreases `edgeCount` by `1`. -/
theorem flagContractEdge_edgeCount (M : FlagMap.{u}) (e : M.Edge) :
    (flagContractEdge M e).edgeCount + 1 = M.edgeCount := by
  rw [flagContractEdge, FlagMap.edgeCount_def, Fintype.card_congr (flagDualEdgeEquiv _),
    ← FlagMap.edgeCount_def, flagDeleteEdge_edgeCount, FlagMap.edgeCount_def,
    Fintype.card_congr (flagDualEdgeEquiv M), ← FlagMap.edgeCount_def]

/-- Edge contraction never increases the Euler defect `2 * c(M) - χ(M)`. -/
theorem flagContractEdge_eulerDefect_le (M : FlagMap.{u}) (e : M.Edge) :
    flagEulerDefect (flagContractEdge M e) ≤ flagEulerDefect M := by
  rw [flagContractEdge, flagDual_eulerDefect, ← flagDual_eulerDefect M]
  exact flagDeleteEdge_eulerDefect_le (flagDual M) _

end EdgeDeletion

end Papers.arxiv_2507_04960
