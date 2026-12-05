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

public import Papers.arxiv_2507_04960.Defs
public import Papers.arxiv_2507_04960.FlagMapOps

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euler Genus, Planar Graphs, Component Additivity, and Claim 1

This module defines Euler genus (`HasEulerGenusLe G g`), the graph classes `eulerGenusClass g` and
`planarClass`, component additivity of flag-map Euler defect, minimal simple embeddings, and
**Claim 1 (`claim_genus_additivity`, `main.tex:369-379`)** of Bonamy, Gavoille, Picavet, and
Wesolek (`arXiv:2507.04960`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_04960

open SimpleGraph CombinatorialMap

universe u

/-! ### 1. Component Additivity of Flag-Map Euler Defect -/

section ComponentAdditivity

/-- Restrict a flag map `M` to a `(τ₀, τ₁, τ₂)`-closed predicate `P` on flags. -/
@[expose] def flagRestrictPred (M : FlagMap.{u}) (P : M.Fl → Prop) [DecidablePred P]
    (h0 : ∀ x, P x → P (M.τ₀ x)) (h1 : ∀ x, P x → P (M.τ₁ x))
    (h2 : ∀ x, P x → P (M.τ₂ x)) : FlagMap.{u} :=
  let S := {x : M.Fl // P x}
  let τ₀' : Equiv.Perm S :=
    ⟨fun x => ⟨M.τ₀ x.1, h0 x.1 x.2⟩, fun x => ⟨M.τ₀ x.1, h0 x.1 x.2⟩,
      fun x => Subtype.ext (M.τ₀_apply_apply x.1), fun x => Subtype.ext (M.τ₀_apply_apply x.1)⟩
  let τ₁' : Equiv.Perm S :=
    ⟨fun x => ⟨M.τ₁ x.1, h1 x.1 x.2⟩, fun x => ⟨M.τ₁ x.1, h1 x.1 x.2⟩,
      fun x => Subtype.ext (M.τ₁_apply_apply x.1), fun x => Subtype.ext (M.τ₁_apply_apply x.1)⟩
  let τ₂' : Equiv.Perm S :=
    ⟨fun x => ⟨M.τ₂ x.1, h2 x.1 x.2⟩, fun x => ⟨M.τ₂ x.1, h2 x.1 x.2⟩,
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

/-- Restrict a flag map `M` to a set `S` of connected components of `flagGraph M`. -/
@[expose] noncomputable def flagRestrictComponents (M : FlagMap.{u})
    (S : Finset (flagGraph M).ConnectedComponent) : FlagMap.{u} :=
  @flagRestrictPred M (fun x => (flagGraph M).connectedComponentMk x ∈ S) (Classical.decPred _)
    (fun x hx => by
      rwa [ConnectedComponent.eq.mpr (Adj.reachable ((flagGraph_adj M).mpr (Or.inl rfl))).symm])
    (fun x hx => by
      rwa [ConnectedComponent.eq.mpr
        (Adj.reachable ((flagGraph_adj M).mpr (Or.inr (Or.inl rfl)))).symm])
    (fun x hx => by
      rwa [ConnectedComponent.eq.mpr
        (Adj.reachable ((flagGraph_adj M).mpr (Or.inr (Or.inr rfl)))).symm])

/-- Euler defect of any flag map is non-negative. -/
theorem flagEulerDefect_nonneg (M : FlagMap.{u}) : 0 ≤ flagEulerDefect M := by
  have h := flagEulerChar_le_two_mul_componentCount M
  rw [flagEulerDefect_eq]
  omega

/-- Auxiliary: on `flagRestrictPred`, `vertPerm^k` agrees with `M.vertPerm^k`. -/
private theorem flagRestrictPred_vertPerm_zpow (M : FlagMap.{u}) (P : M.Fl → Prop)
    [DecidablePred P] (h0 : ∀ x, P x → P (M.τ₀ x)) (h1 : ∀ x, P x → P (M.τ₁ x))
    (h2 : ∀ x, P x → P (M.τ₂ x)) (x : (flagRestrictPred M P h0 h1 h2).Fl) (k : ℤ) :
    (((flagRestrictPred M P h0 h1 h2).vertPerm ^ k) x).1 = (M.vertPerm ^ k) x.1 := by
  let N := flagRestrictPred M P h0 h1 h2
  have hstep : ∀ y : N.Fl, (N.vertPerm y).1 = M.vertPerm y.1 := fun _ => rfl
  have hinv : ∀ y : N.Fl, (N.vertPerm⁻¹ y).1 = M.vertPerm⁻¹ y.1 := fun y => by
    apply M.vertPerm.injective
    have hL : M.vertPerm (N.vertPerm⁻¹ y).1 = y.1 := by
      rw [← hstep]; exact congrArg Subtype.val (N.vertPerm.apply_symm_apply y)
    have hR : M.vertPerm (M.vertPerm⁻¹ y.1) = y.1 := M.vertPerm.apply_symm_apply y.1
    exact hL.trans hR.symm
  change ((N.vertPerm ^ k) x).1 = (M.vertPerm ^ k) x.1
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply,
      zpow_add, zpow_one, Equiv.Perm.mul_apply, hstep, ih]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by omega, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]

/-- Auxiliary: on `flagRestrictPred`, `facePerm^k` agrees with `M.facePerm^k`. -/
private theorem flagRestrictPred_facePerm_zpow (M : FlagMap.{u}) (P : M.Fl → Prop)
    [DecidablePred P] (h0 : ∀ x, P x → P (M.τ₀ x)) (h1 : ∀ x, P x → P (M.τ₁ x))
    (h2 : ∀ x, P x → P (M.τ₂ x)) (x : (flagRestrictPred M P h0 h1 h2).Fl) (k : ℤ) :
    (((flagRestrictPred M P h0 h1 h2).facePerm ^ k) x).1 = (M.facePerm ^ k) x.1 := by
  let N := flagRestrictPred M P h0 h1 h2
  have hstep : ∀ y : N.Fl, (N.facePerm y).1 = M.facePerm y.1 := fun _ => rfl
  have hinv : ∀ y : N.Fl, (N.facePerm⁻¹ y).1 = M.facePerm⁻¹ y.1 := fun y => by
    apply M.facePerm.injective
    have hL : M.facePerm (N.facePerm⁻¹ y).1 = y.1 := by
      rw [← hstep]; exact congrArg Subtype.val (N.facePerm.apply_symm_apply y)
    have hR : M.facePerm (M.facePerm⁻¹ y.1) = y.1 := M.facePerm.apply_symm_apply y.1
    exact hL.trans hR.symm
  change ((N.facePerm ^ k) x).1 = (M.facePerm ^ k) x.1
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply,
      zpow_add, zpow_one, Equiv.Perm.mul_apply, hstep, ih]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by omega, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]

/-- Vertex bijection between `flagRestrictPred` and
`{v : M.Vertex // ∃ x, P x ∧ M.vertexOf x = v}`. -/
noncomputable def flagRestrictPredVertexEquiv (M : FlagMap.{u}) (P : M.Fl → Prop) [DecidablePred P]
    (h0 : ∀ x, P x → P (M.τ₀ x)) (h1 : ∀ x, P x → P (M.τ₁ x)) (h2 : ∀ x, P x → P (M.τ₂ x)) :
    (flagRestrictPred M P h0 h1 h2).Vertex ≃ {v : M.Vertex // ∃ x : M.Fl, P x ∧ M.vertexOf x = v} :=
  let N := flagRestrictPred M P h0 h1 h2
  have hiff : ∀ x y : N.Fl, N.vertexOf x = N.vertexOf y ↔ M.vertexOf x.1 = M.vertexOf y.1 := by
    intro x y
    rw [N.vertexOf_eq_vertexOf_iff, M.vertexOf_eq_vertexOf_iff]
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · exact Or.inl ⟨k, by rw [← flagRestrictPred_vertPerm_zpow M P h0 h1 h2 x k, hk]⟩
      · exact Or.inr ⟨k, by
          have := flagRestrictPred_vertPerm_zpow M P h0 h1 h2 (N.τ₂ x) k
          rw [hk] at this; exact this.symm⟩
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · exact Or.inl ⟨k, Subtype.ext (by rw [flagRestrictPred_vertPerm_zpow, hk])⟩
      · exact Or.inr ⟨k, Subtype.ext (by
          rw [flagRestrictPred_vertPerm_zpow]; exact hk)⟩
  { toFun := Quotient.lift (fun x : N.Fl => ⟨M.vertexOf x.1, ⟨x.1, x.2, rfl⟩⟩) fun x y h =>
      Subtype.ext ((hiff x y).mp (Quotient.sound h))
    invFun := fun v => N.vertexOf ⟨Classical.choose v.2, (Classical.choose_spec v.2).1⟩
    left_inv := fun u => by
      obtain ⟨x, rfl⟩ := N.vertexOf_surjective u
      dsimp only
      exact (hiff _ x).mpr (Classical.choose_spec (⟨x.1, x.2, rfl⟩ :
        ∃ y : M.Fl, P y ∧ M.vertexOf y = M.vertexOf x.1)).2
    right_inv := fun v => Subtype.ext (Classical.choose_spec v.2).2 }

/-- Underlying `M`-vertex of `flagRestrictPredVertexEquiv` on a flag vertex. -/
theorem flagRestrictPredVertexEquiv_vertexOf (M : FlagMap.{u}) (P : M.Fl → Prop) [DecidablePred P]
    (h0 : ∀ x, P x → P (M.τ₀ x)) (h1 : ∀ x, P x → P (M.τ₁ x)) (h2 : ∀ x, P x → P (M.τ₂ x))
    (x : (flagRestrictPred M P h0 h1 h2).Fl) :
    (flagRestrictPredVertexEquiv M P h0 h1 h2 ((flagRestrictPred M P h0 h1 h2).vertexOf x)).1 =
      M.vertexOf x.1 := by
  rfl

/-- Face bijection between `flagRestrictPred` and `{f : M.Face // ∃ x, P x ∧ M.faceOf x = f}`. -/
private noncomputable def flagRestrictPredFaceEquiv (M : FlagMap.{u}) (P : M.Fl →
    Prop) [DecidablePred P]
    (h0 : ∀ x, P x → P (M.τ₀ x)) (h1 : ∀ x, P x → P (M.τ₁ x)) (h2 : ∀ x, P x → P (M.τ₂ x)) :
    (flagRestrictPred M P h0 h1 h2).Face ≃ {f : M.Face // ∃ x : M.Fl, P x ∧ M.faceOf x = f} :=
  let N := flagRestrictPred M P h0 h1 h2
  have hiff : ∀ x y : N.Fl, N.faceOf x = N.faceOf y ↔ M.faceOf x.1 = M.faceOf y.1 := by
    intro x y
    rw [N.faceOf_eq_faceOf_iff, M.faceOf_eq_faceOf_iff]
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · exact Or.inl ⟨k, by rw [← flagRestrictPred_facePerm_zpow M P h0 h1 h2 x k, hk]⟩
      · exact Or.inr ⟨k, by
          have := flagRestrictPred_facePerm_zpow M P h0 h1 h2 (N.τ₀ x) k
          rw [hk] at this; exact this.symm⟩
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · exact Or.inl ⟨k, Subtype.ext (by rw [flagRestrictPred_facePerm_zpow, hk])⟩
      · exact Or.inr ⟨k, Subtype.ext (by
          rw [flagRestrictPred_facePerm_zpow]; exact hk)⟩
  { toFun := Quotient.lift (fun x : N.Fl => ⟨M.faceOf x.1, ⟨x.1, x.2, rfl⟩⟩) fun x y h =>
      Subtype.ext ((hiff x y).mp (Quotient.sound h))
    invFun := fun f => N.faceOf ⟨Classical.choose f.2, (Classical.choose_spec f.2).1⟩
    left_inv := fun u => by
      obtain ⟨x, rfl⟩ := N.faceOf_surjective u
      dsimp only
      exact (hiff _ x).mpr (Classical.choose_spec (⟨x.1, x.2, rfl⟩ :
        ∃ y : M.Fl, P y ∧ M.faceOf y = M.faceOf x.1)).2
    right_inv := fun f => Subtype.ext (Classical.choose_spec f.2).2 }

/-- Vertex bijection for `flagRestrictComponents M S`. -/
noncomputable def flagRestrictComponentsVertexEquiv (M : FlagMap.{u})
    (S : Finset (flagGraph M).ConnectedComponent) :
    (flagRestrictComponents M S).Vertex ≃
      {v : M.Vertex // ∃ x : M.Fl, (flagGraph M).connectedComponentMk x ∈ S ∧ M.vertexOf x = v} :=
  @flagRestrictPredVertexEquiv M (fun x => (flagGraph M).connectedComponentMk x ∈ S)
    (Classical.decPred _) _ _ _

/-- Underlying `M`-vertex of `flagRestrictComponentsVertexEquiv` on a flag vertex. -/
theorem flagRestrictComponentsVertexEquiv_vertexOf (M : FlagMap.{u})
    (S : Finset (flagGraph M).ConnectedComponent) (x : (flagRestrictComponents M S).Fl) :
    (flagRestrictComponentsVertexEquiv M S ((flagRestrictComponents M S).vertexOf x)).1 =
      M.vertexOf x.1 := by
  rfl

/-- Face bijection for `flagRestrictComponents M S`. -/
private noncomputable def flagRestrictComponentsFaceEquiv (M : FlagMap.{u})
    (S : Finset (flagGraph M).ConnectedComponent) :
    (flagRestrictComponents M S).Face ≃
      {f : M.Face // ∃ x : M.Fl, (flagGraph M).connectedComponentMk x ∈ S ∧ M.faceOf x = f} :=
  @flagRestrictPredFaceEquiv M (fun x => (flagGraph M).connectedComponentMk x ∈ S)
    (Classical.decPred _) _ _ _

/-- Component bijection for `flagRestrictComponents M S`: its components biject with `S`. -/
theorem flagRestrictComponents_componentCount (M : FlagMap.{u})
    (S : Finset (flagGraph M).ConnectedComponent) :
    flagComponentCount (flagRestrictComponents M S) = S.card := by
  classical
  let N := flagRestrictComponents M S
  have hlift : ∀ {a b : M.Fl} (q : (flagGraph M).Walk a b)
      (ha : (flagGraph M).connectedComponentMk a ∈ S)
      (hb : (flagGraph M).connectedComponentMk b ∈ S),
      (flagGraph N).Reachable (⟨a, ha⟩ : N.Fl) (⟨b, hb⟩ : N.Fl) := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact Reachable.refl _
    | @cons x y z hxy q' ih =>
      intro hx hz
      have hy : (flagGraph M).connectedComponentMk y ∈ S := by
        rwa [ConnectedComponent.eq.mpr (Adj.reachable hxy).symm]
      have hstep : (flagGraph N).Adj (⟨x, hx⟩ : N.Fl) (⟨y, hy⟩ : N.Fl) :=
        (flagGraph_adj N).mpr (by
          rcases (flagGraph_adj M).mp hxy with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl))
      exact (Adj.reachable hstep).trans (ih hy hz)
  have hpush : ∀ {a b : N.Fl}, (flagGraph N).Reachable a b → (flagGraph M).Reachable a.1 b.1 := by
    intro a b hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      have hstep : (flagGraph M).Adj x.1 y.1 := by
        rw [flagGraph_adj]
        rcases (flagGraph_adj N).mp hxy with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      exact (Adj.reachable hstep).trans ih
  let e : (flagGraph N).ConnectedComponent ≃ S :=
    { toFun := Quot.lift (fun x : N.Fl => ⟨(flagGraph M).connectedComponentMk x.1, x.2⟩)
        fun x y h => Subtype.ext (ConnectedComponent.eq.mpr (hpush h))
      invFun := fun c =>
        let x := Classical.choose c.1.exists_rep
        have hx : (flagGraph M).connectedComponentMk x = c.1 := Classical.choose_spec c.1.exists_rep
        (flagGraph N).connectedComponentMk (⟨x, show (flagGraph M).connectedComponentMk x ∈ S by
          rw [hx]; exact c.2⟩ : N.Fl)
      left_inv := fun comp => by
        obtain ⟨x, rfl⟩ := comp.exists_rep
        set y := Classical.choose ((flagGraph M).connectedComponentMk x.1).exists_rep
        have hy : (flagGraph M).connectedComponentMk y = (flagGraph M).connectedComponentMk x.1 :=
          Classical.choose_spec ((flagGraph M).connectedComponentMk x.1).exists_rep
        obtain ⟨p⟩ := ConnectedComponent.exact hy
        exact ConnectedComponent.eq.mpr (hlift p (show (flagGraph M).connectedComponentMk y ∈ S by
          rw [hy]; exact x.2) x.2)
      right_inv := fun c => Subtype.ext (Classical.choose_spec c.1.exists_rep) }
  rw [flagComponentCount_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Exact additivity of Euler defect over any subset `S` of connected components. -/
theorem flagRestrictComponents_eulerDefect_eq_sum (M : FlagMap.{u})
    (S : Finset (flagGraph M).ConnectedComponent) :
    flagEulerDefect (flagRestrictComponents M S) =
      ∑ c ∈ S, flagEulerDefect (flagRestrictComponents M {c}) := by
  classical
  let N := flagRestrictComponents M S
  -- Vertex count is additive across components in `S`.
  have hV : N.vertexCount = ∑ c ∈ S, (flagRestrictComponents M {c}).vertexCount := by
    have hcard : ∀ T : Finset (flagGraph M).ConnectedComponent,
        (flagRestrictComponents M T).vertexCount =
          (Finset.univ.filter fun v : M.Vertex =>
            ∃ x : M.Fl, (flagGraph M).connectedComponentMk x ∈ T ∧ M.vertexOf x = v).card := by
      intro T
      rw [FlagMap.vertexCount_def, Fintype.card_congr (flagRestrictComponentsVertexEquiv M T),
        Fintype.card_subtype]
    rw [hcard S]
    have hbi : (Finset.univ.filter fun v : M.Vertex =>
        ∃ x : M.Fl, (flagGraph M).connectedComponentMk x ∈ S ∧ M.vertexOf x = v) =
        S.biUnion (fun c => Finset.univ.filter fun v : M.Vertex =>
          ∃ x : M.Fl, (flagGraph M).connectedComponentMk x ∈ ({c} : Finset _) ∧
            M.vertexOf x = v) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_singleton]
      exact ⟨fun ⟨x, hxS, hxv⟩ => ⟨_, hxS, x, rfl, hxv⟩, fun ⟨_, hcS, x, hxc, hxv⟩ => ⟨x, hxc ▸ hcS,
        hxv⟩⟩
    have hdisj : Set.PairwiseDisjoint (S : Set (flagGraph M).ConnectedComponent)
        (fun c => Finset.univ.filter fun v : M.Vertex =>
          ∃ x : M.Fl, (flagGraph M).connectedComponentMk x ∈ ({c} : Finset _) ∧
            M.vertexOf x = v) := by
      intro c₁ _ c₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨x₁, h1, hv1'⟩ := (Finset.mem_filter.mp hv1).2
      obtain ⟨x₂, h2, hv2'⟩ := (Finset.mem_filter.mp hv2).2
      have hreach := flagGraph_reachable_of_vertexOf_eq M (hv1'.trans hv2'.symm)
      rw [Finset.mem_singleton] at h1 h2
      exact hne (h1.symm.trans ((ConnectedComponent.eq.mpr hreach).trans h2))
    rw [hbi, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun c _ => (hcard {c}).symm
  -- Face count is additive across components in `S`.
  have hF : N.faceCount = ∑ c ∈ S, (flagRestrictComponents M {c}).faceCount := by
    have hcard : ∀ T : Finset (flagGraph M).ConnectedComponent,
        (flagRestrictComponents M T).faceCount =
          (Finset.univ.filter fun f : M.Face =>
            ∃ x : M.Fl, (flagGraph M).connectedComponentMk x ∈ T ∧ M.faceOf x = f).card := by
      intro T
      rw [FlagMap.faceCount_def, Fintype.card_congr (flagRestrictComponentsFaceEquiv M T),
        Fintype.card_subtype]
    rw [hcard S]
    have hbi : (Finset.univ.filter fun f : M.Face =>
        ∃ x : M.Fl, (flagGraph M).connectedComponentMk x ∈ S ∧ M.faceOf x = f) =
        S.biUnion (fun c => Finset.univ.filter fun f : M.Face =>
          ∃ x : M.Fl, (flagGraph M).connectedComponentMk x ∈ ({c} : Finset _) ∧
            M.faceOf x = f) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_singleton]
      exact ⟨fun ⟨x, hxS, hxf⟩ => ⟨_, hxS, x, rfl, hxf⟩, fun ⟨_, hcS, x, hxc, hxf⟩ => ⟨x, hxc ▸ hcS,
        hxf⟩⟩
    have hdisj : Set.PairwiseDisjoint (S : Set (flagGraph M).ConnectedComponent)
        (fun c => Finset.univ.filter fun f : M.Face =>
          ∃ x : M.Fl, (flagGraph M).connectedComponentMk x ∈ ({c} : Finset _) ∧
            M.faceOf x = f) := by
      intro c₁ _ c₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      obtain ⟨x₁, h1, hf1'⟩ := (Finset.mem_filter.mp hf1).2
      obtain ⟨x₂, h2, hf2'⟩ := (Finset.mem_filter.mp hf2).2
      have hreach := flagGraph_reachable_of_faceOf_eq M (hf1'.trans hf2'.symm)
      rw [Finset.mem_singleton] at h1 h2
      exact hne (h1.symm.trans ((ConnectedComponent.eq.mpr hreach).trans h2))
    rw [hbi, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun c _ => (hcard {c}).symm
  -- Edge count is additive across components in `S` (since `4 * E = |Fl|`).
  have hE : N.edgeCount = ∑ c ∈ S, (flagRestrictComponents M {c}).edgeCount := by
    have hfl : Fintype.card N.Fl = ∑ c ∈ S, Fintype.card (flagRestrictComponents M {c}).Fl := by
      have hcard : ∀ T : Finset (flagGraph M).ConnectedComponent,
          Fintype.card (flagRestrictComponents M T).Fl =
            (Finset.univ.filter fun x : M.Fl => (flagGraph M).connectedComponentMk x ∈ T).card := by
        intro T
        have heq : Fintype.card (flagRestrictComponents M T).Fl =
            Fintype.card {x : M.Fl // (flagGraph M).connectedComponentMk x ∈ T} :=
          Fintype.card_congr (Equiv.refl _)
        rw [heq, Fintype.card_subtype]
      rw [hcard S]
      have hbi : (Finset.univ.filter fun x : M.Fl => (flagGraph M).connectedComponentMk x ∈ S) =
          S.biUnion (fun c => Finset.univ.filter fun x : M.Fl =>
            (flagGraph M).connectedComponentMk x ∈ ({c} : Finset _)) := by
        ext x; simp
      have hdisj : Set.PairwiseDisjoint (S : Set (flagGraph M).ConnectedComponent)
          (fun c => Finset.univ.filter fun x : M.Fl =>
            (flagGraph M).connectedComponentMk x ∈ ({c} : Finset _)) := by
        intro c₁ _ c₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x h1 h2
        rw [Finset.mem_filter, Finset.mem_singleton] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      rw [hbi, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun c _ => (hcard {c}).symm
    have h4 : 4 * N.edgeCount = 4 * ∑ c ∈ S, (flagRestrictComponents M {c}).edgeCount := by
      rw [N.four_mul_edgeCount, hfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => (flagRestrictComponents M {c}).four_mul_edgeCount.symm
    omega
  -- Combine `V`, `E`, `F`, and component counts!
  simp only [flagEulerDefect_eq, flagEulerChar_eq, flagRestrictComponents_componentCount]
  change 2 * (S.card : ℤ) - ((N.vertexCount : ℤ) - N.edgeCount + N.faceCount) = _
  rw [hV, hE, hF]
  push_cast
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_const, nsmul_eq_mul]
  ring

/-- On `S = Finset.univ`, `flagRestrictComponents M Finset.univ` has Euler defect equal to `M`. -/
theorem flagRestrictComponents_univ_eulerDefect (M : FlagMap.{u})
    [Fintype (flagGraph M).ConnectedComponent] :
    flagEulerDefect (flagRestrictComponents M Finset.univ) = flagEulerDefect M := by
  classical
  let N := flagRestrictComponents M Finset.univ
  have hV : N.vertexCount = M.vertexCount := by
    rw [FlagMap.vertexCount_def, FlagMap.vertexCount_def,
      Fintype.card_congr (flagRestrictComponentsVertexEquiv M Finset.univ), Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun v : M.Vertex =>
        ∃ x : M.Fl, (flagGraph M).connectedComponentMk x ∈ Finset.univ ∧ M.vertexOf x = v) =
        Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨x, rfl⟩ := M.vertexOf_surjective v
      exact ⟨x, rfl⟩
    rw [hfilt, Finset.card_univ]
  have hF : N.faceCount = M.faceCount := by
    rw [FlagMap.faceCount_def, FlagMap.faceCount_def,
      Fintype.card_congr (flagRestrictComponentsFaceEquiv M Finset.univ), Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun f : M.Face =>
        ∃ x : M.Fl, (flagGraph M).connectedComponentMk x ∈ Finset.univ ∧ M.faceOf x = f) =
        Finset.univ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨x, rfl⟩ := M.faceOf_surjective f
      exact ⟨x, rfl⟩
    rw [hfilt, Finset.card_univ]
  have hE : N.edgeCount = M.edgeCount := by
    have h1 := M.four_mul_edgeCount
    have h2 := N.four_mul_edgeCount
    have hfl : Fintype.card N.Fl = Fintype.card M.Fl := by
      have heq : Fintype.card N.Fl =
          Fintype.card {x : M.Fl // (flagGraph M).connectedComponentMk x ∈ Finset.univ} :=
        Fintype.card_congr (Equiv.refl _)
      rw [heq, Fintype.card_subtype]; simp
    omega
  have hC : flagComponentCount N = flagComponentCount M := by
    rw [flagRestrictComponents_componentCount, Finset.card_univ, flagComponentCount_eq,
      Nat.card_eq_fintype_card]
  rw [flagEulerDefect_eq, flagEulerDefect_eq, flagEulerChar_eq, flagEulerChar_eq, hV, hE, hF, hC]

/-- **Superadditivity of Euler defect over pairwise disjoint families of components**:
if `S : ι → Finset (flagGraph M).ConnectedComponent` are pairwise disjoint, then
`∑ i, flagEulerDefect (flagRestrictComponents M (S i)) ≤ flagEulerDefect M`. -/
theorem flagEulerDefect_sum_disjoint_components_le {ι : Type*} [Fintype ι] (M : FlagMap.{u})
    (S : ι → Finset (flagGraph M).ConnectedComponent)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (S i) (S j)) :
    ∑ i : ι, flagEulerDefect (flagRestrictComponents M (S i)) ≤ flagEulerDefect M := by
  classical
  have : Fintype (flagGraph M).ConnectedComponent := Fintype.ofFinite _
  rw [← flagRestrictComponents_univ_eulerDefect M,
    flagRestrictComponents_eulerDefect_eq_sum M Finset.univ]
  have hbi : ∑ i : ι, flagEulerDefect (flagRestrictComponents M (S i)) =
      ∑ c ∈ Finset.univ.biUnion S, flagEulerDefect (flagRestrictComponents M {c}) := by
    rw [Finset.sum_biUnion (fun i _ j _ hij => hdisj i j hij)]
    exact Finset.sum_congr rfl fun i _ => flagRestrictComponents_eulerDefect_eq_sum M (S i)
  rw [hbi]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun c _ _ => flagEulerDefect_nonneg _)

end ComponentAdditivity

/-! ### 2. Euler Genus Definition, Graph Classes, and Minimal Simple Embeddings -/

section EulerGenusDefs

/-- A finite simple graph `G` has Euler genus at most `g` if its non-isolated subgraph embeds
into the underlying graph of a finite combinatorial flag map `M` with Euler defect
`2c(M) - χ(M) ≤ g` (equivalently, the sum of Euler genera over all connected components of `G`
is at most `g`). -/
def HasEulerGenusLe {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∃ (M : FlagMap.{0}) (ι : {v : V // ∃ w : V, G.Adj v w} ↪ M.Vertex),
    flagEulerDefect M ≤ (g : ℤ) ∧
    ∀ (u v : V) (hu : ∃ w, G.Adj u w) (hv : ∃ w, G.Adj v w),
      G.Adj u v → (flagUnderlyingGraph M).Adj (ι ⟨u, hu⟩) (ι ⟨v, hv⟩)

/-- Definitional characterization of `HasEulerGenusLe`. -/
theorem hasEulerGenusLe_iff {V : Type*} {G : SimpleGraph V} {g : ℕ} :
    HasEulerGenusLe G g ↔
      ∃ (M : FlagMap.{0}) (ι : {v : V // ∃ w : V, G.Adj v w} ↪ M.Vertex),
        flagEulerDefect M ≤ (g : ℤ) ∧
        ∀ (u v : V) (hu : ∃ w, G.Adj u w) (hv : ∃ w, G.Adj v w),
          G.Adj u v → (flagUnderlyingGraph M).Adj (ι ⟨u, hu⟩) (ι ⟨v, hv⟩) := by
  rfl

/-- Empty flag map on `PEmpty`, having `0` vertices, `0` edges, `0` faces, and Euler defect `0`. -/
private def emptyFlagMap : FlagMap.{0} where
  Fl := PEmpty
  fintypeFl := inferInstance
  decidableEqFl := inferInstance
  τ₀ := Equiv.refl PEmpty
  τ₁ := Equiv.refl PEmpty
  τ₂ := Equiv.refl PEmpty
  isPerfectMatching_τ₀ :=
    TauCeti.isPerfectMatching_iff.mpr ⟨fun x => PEmpty.elim x, fun x => PEmpty.elim x⟩
  isPerfectMatching_τ₁ :=
    TauCeti.isPerfectMatching_iff.mpr ⟨fun x => PEmpty.elim x, fun x => PEmpty.elim x⟩
  isPerfectMatching_τ₂ :=
    TauCeti.isPerfectMatching_iff.mpr ⟨fun x => PEmpty.elim x, fun x => PEmpty.elim x⟩
  τ₀_mul_τ₂ := rfl
  τ₀_ne_τ₂ := fun x => PEmpty.elim x
  vert_no_refl := fun x => PEmpty.elim x
  face_no_refl := fun x => PEmpty.elim x

private theorem emptyFlagMap_eulerDefect : flagEulerDefect emptyFlagMap = 0 := by
  have hV : emptyFlagMap.vertexCount = 0 := by
    rw [FlagMap.vertexCount_def, Fintype.card_eq_zero_iff]
    exact ⟨fun v => let ⟨x, _⟩ := emptyFlagMap.vertexOf_surjective v; PEmpty.elim x⟩
  have hE : emptyFlagMap.edgeCount = 0 := by
    have := emptyFlagMap.four_mul_edgeCount
    have : Fintype.card emptyFlagMap.Fl = 0 := Fintype.card_pempty
    omega
  have hF : emptyFlagMap.faceCount = 0 := by
    rw [FlagMap.faceCount_def, Fintype.card_eq_zero_iff]
    exact ⟨fun f => let ⟨x, _⟩ := emptyFlagMap.faceOf_surjective f; PEmpty.elim x⟩
  have hC : flagComponentCount emptyFlagMap = 0 := by
    rw [flagComponentCount_eq]
    have : IsEmpty (flagGraph emptyFlagMap).ConnectedComponent :=
      ⟨fun c => let ⟨x, _⟩ := c.exists_rep; PEmpty.elim x⟩
    have : Fintype (flagGraph emptyFlagMap).ConnectedComponent := Fintype.ofFinite _
    exact Nat.card_eq_fintype_card.trans Fintype.card_eq_zero
  rw [flagEulerDefect_eq, flagEulerChar_eq, hV, hE, hF, hC]
  norm_num

/-- Every edgeless graph (in particular every graph on `≤ 1` vertex) has Euler genus `0`. -/
theorem hasEulerGenusLe_of_edgeless {V : Type*} {G : SimpleGraph V}
    (h : ∀ u v : V, ¬ G.Adj u v) (g : ℕ) : HasEulerGenusLe G g := by
  refine ⟨emptyFlagMap, ⟨fun x => absurd x.2.choose_spec (h x.1 x.2.choose),
    fun x => absurd x.2.choose_spec (h x.1 x.2.choose)⟩, ?_, fun u v _ _ huv => absurd huv (h u v)⟩
  rw [emptyFlagMap_eulerDefect]; exact Nat.cast_nonneg g

/-- Monotonicity of `HasEulerGenusLe` in the genus bound `g`. -/
theorem HasEulerGenusLe.mono_genus {V : Type*} {G : SimpleGraph V} {g₁ g₂ : ℕ}
    (h : HasEulerGenusLe G g₁) (hgg : g₁ ≤ g₂) : HasEulerGenusLe G g₂ := by
  obtain ⟨M, ι, hdef, hadj⟩ := h
  exact ⟨M, ι, le_trans hdef (Nat.cast_le.mpr hgg), hadj⟩

/-- Subgraph closure of `HasEulerGenusLe`. -/
theorem HasEulerGenusLe.mono_graph {V : Type*} {H G : SimpleGraph V} {g : ℕ}
    (hG : HasEulerGenusLe G g) (hHG : H ≤ G) : HasEulerGenusLe H g := by
  obtain ⟨M, ι, hdef, hadj⟩ := hG
  let emb : {v : V // ∃ w, H.Adj v w} ↪ {v : V // ∃ w, G.Adj v w} :=
    ⟨fun x => ⟨x.1, let ⟨w, hw⟩ := x.2; ⟨w, hHG hw⟩⟩,
      fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  exact ⟨M, emb.trans ι, hdef, fun u v hu hv huv =>
    hadj u v (let ⟨w, hw⟩ := hu; ⟨w, hHG hw⟩) (let ⟨w, hw⟩ := hv; ⟨w, hHG hw⟩) (hHG huv)⟩

/-- Induced-subgraph closure of `HasEulerGenusLe`. -/
theorem HasEulerGenusLe.induce {V : Type*} {G : SimpleGraph V} {g : ℕ}
    (hG : HasEulerGenusLe G g) (s : Set V) : HasEulerGenusLe (G.induce s) g := by
  obtain ⟨M, ι, hdef, hadj⟩ := hG
  let emb : {x : s // ∃ y : s, (G.induce s).Adj x y} ↪ {v : V // ∃ w, G.Adj v w} :=
    ⟨fun x => ⟨x.1.1, let ⟨y, hy⟩ := x.2; ⟨y.1, hy⟩⟩,
      fun _ _ h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))⟩
  exact ⟨M, emb.trans ι, hdef, fun u v hu hv huv =>
    hadj u.1 v.1 (let ⟨y, hy⟩ := hu; ⟨y.1, hy⟩) (let ⟨y, hy⟩ := hv; ⟨y.1, hy⟩) huv⟩

/-- Isomorphism invariance of `HasEulerGenusLe`. -/
theorem HasEulerGenusLe.of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {g : ℕ} (e : G ≃g H) (hG : HasEulerGenusLe G g) : HasEulerGenusLe H g := by
  obtain ⟨M, ι, hdef, hadj⟩ := hG
  let emb : {w : W // ∃ z, H.Adj w z} ↪ {v : V // ∃ z, G.Adj v z} :=
    ⟨fun w => ⟨e.symm w.1, let ⟨z, hz⟩ := w.2; ⟨e.symm z, e.symm.map_rel_iff.mpr hz⟩⟩,
      fun _ _ h => Subtype.ext (e.symm.injective (by simpa using congrArg Subtype.val h))⟩
  exact ⟨M, emb.trans ι, hdef, fun u v hu hv huv =>
    hadj (e.symm u) (e.symm v) _ _ (e.symm.map_rel_iff.mpr huv)⟩

/-- Isomorphism equivalence for `HasEulerGenusLe`. -/
theorem hasEulerGenusLe_iso_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {g : ℕ} (e : G ≃g H) : HasEulerGenusLe G g ↔ HasEulerGenusLe H g :=
  ⟨HasEulerGenusLe.of_iso e, HasEulerGenusLe.of_iso e.symm⟩

/-- The graph class of finite simple graphs of Euler genus at most `g`. -/
def eulerGenusClass (g : ℕ) : GraphClass where
  carrier := {p | HasEulerGenusLe p.2 g}
  iso_closed := fun e => hasEulerGenusLe_iso_iff e

/-- The graph class of finite planar simple graphs (Euler genus `0`). -/
def planarClass : GraphClass := eulerGenusClass 0

/-- Membership in `eulerGenusClass g` is equivalent to `HasEulerGenusLe G g`. -/
theorem eulerGenusClass_contains_iff {V : Type*} [Finite V] (G : SimpleGraph V) (g : ℕ) :
    (eulerGenusClass g).Contains G ↔ HasEulerGenusLe G g := by
  rw [(eulerGenusClass g).contains_iff]
  constructor
  · rintro ⟨n, e, hmem⟩
    have hmem' : HasEulerGenusLe (G.comap e.symm) g := (eulerGenusClass g).mem_iff.mp hmem
    let iso : G.comap e.symm ≃g G := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
    exact hmem'.of_iso iso
  · intro hG
    have := Fintype.ofFinite V
    let e := Fintype.equivFin V
    let iso : G ≃g G.comap e.symm :=
      { toEquiv := e
        map_rel_iff' := by intro a b; change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b; simp }
    exact ⟨Fintype.card V, e, (eulerGenusClass g).mem_iff.mpr (hG.of_iso iso)⟩

/-- Membership in `planarClass` is equivalent to `HasEulerGenusLe G 0`. -/
theorem planarClass_contains_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    planarClass.Contains G ↔ HasEulerGenusLe G 0 :=
  eulerGenusClass_contains_iff G 0

/-- `eulerGenusClass g` is hereditary for every `g : ℕ`. -/
theorem isHereditary_eulerGenusClass (g : ℕ) : IsHereditary (eulerGenusClass g) := by
  rw [isHereditary_iff]
  intro n G s hmem
  rw [eulerGenusClass_contains_iff]
  exact HasEulerGenusLe.induce ((eulerGenusClass g).mem_iff.mp hmem) (s : Set (Fin n))

/-- `planarClass` is hereditary. -/
theorem isHereditary_planarClass : IsHereditary planarClass :=
  isHereditary_eulerGenusClass 0

/-- **Minimal loopless, parallel-free flag-map embedding**:
any finite simple graph `G` with `HasEulerGenusLe G g` admits a loopless, parallel-free flag map
`M : FlagMap.{0}` with `flagEulerDefect M ≤ g`, a vertex bijection
`ι : {v : V // ∃ w, G.Adj v w} ≃ M.Vertex` identifying `G`'s edges 1-to-1 with `M.Edge`, and
`M.edgeCount = G.edgeFinset.card`. -/
theorem exists_simple_flagMap_of_hasEulerGenusLe {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : ℕ} (hG : HasEulerGenusLe G g) :
    ∃ (M : FlagMap.{0}) (ι : {v : V // ∃ w, G.Adj v w} ≃ M.Vertex),
      flagEulerDefect M ≤ (g : ℤ) ∧
      (∀ x : M.Fl, M.vertexOf x ≠ M.vertexOf (M.τ₀ x)) ∧
      (∀ x y : M.Fl, ({M.vertexOf x, M.vertexOf (M.τ₀ x)} : Set M.Vertex) =
          {M.vertexOf y, M.vertexOf (M.τ₀ y)} → M.edgeOf x = M.edgeOf y) ∧
      (∀ (u v : V) (hu : ∃ w, G.Adj u w) (hv : ∃ w, G.Adj v w),
        G.Adj u v ↔ (flagUnderlyingGraph M).Adj (ι ⟨u, hu⟩) (ι ⟨v, hv⟩)) ∧
      M.edgeCount = G.edgeFinset.card := by
  classical
  -- Induct on `M.edgeCount` over all embeddings `(M, ι)` of `G` with `flagEulerDefect M ≤ g`.
  suffices hmin : ∀ m : ℕ, ∀ (M : FlagMap.{0}) (ι : {v : V // ∃ w, G.Adj v w} ↪ M.Vertex),
      M.edgeCount = m →
      flagEulerDefect M ≤ (g : ℤ) →
      (∀ (u v : V) (hu : ∃ w, G.Adj u w) (hv : ∃ w, G.Adj v w),
        G.Adj u v → (flagUnderlyingGraph M).Adj (ι ⟨u, hu⟩) (ι ⟨v, hv⟩)) →
      ∃ (N : FlagMap.{0}) (ι' : {v : V // ∃ w, G.Adj v w} ≃ N.Vertex),
        flagEulerDefect N ≤ (g : ℤ) ∧
        (∀ x : N.Fl, N.vertexOf x ≠ N.vertexOf (N.τ₀ x)) ∧
        (∀ x y : N.Fl, ({N.vertexOf x, N.vertexOf (N.τ₀ x)} : Set N.Vertex) =
            {N.vertexOf y, N.vertexOf (N.τ₀ y)} → N.edgeOf x = N.edgeOf y) ∧
        (∀ (u v : V) (hu : ∃ w, G.Adj u w) (hv : ∃ w, G.Adj v w),
          G.Adj u v ↔ (flagUnderlyingGraph N).Adj (ι' ⟨u, hu⟩) (ι' ⟨v, hv⟩)) ∧
        N.edgeCount = G.edgeFinset.card by
    obtain ⟨M, ι, hdef, hadj⟩ := hG
    exact hmin M.edgeCount M ι rfl hdef hadj
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro M ι hm hdef hadj
    -- Helper: deleting an edge `e` that is NOT the unique witness for any `G`-edge preserves the
    -- embedding of `G` while strictly decreasing `edgeCount`!
    have hstep : ∀ e : M.Edge,
        (∀ (u v : V) (hu : ∃ w, G.Adj u w) (hv : ∃ w, G.Adj v w), G.Adj u v →
          ∃ x : M.Fl, M.edgeOf x ≠ e ∧ M.vertexOf x = ι ⟨u, hu⟩ ∧
            M.vertexOf (M.τ₀ x) = ι ⟨v, hv⟩) →
        ∃ (N : FlagMap.{0}) (ι' : {v : V // ∃ w, G.Adj v w} ≃ N.Vertex),
          flagEulerDefect N ≤ (g : ℤ) ∧
          (∀ x : N.Fl, N.vertexOf x ≠ N.vertexOf (N.τ₀ x)) ∧
          (∀ x y : N.Fl, ({N.vertexOf x, N.vertexOf (N.τ₀ x)} : Set N.Vertex) =
              {N.vertexOf y, N.vertexOf (N.τ₀ y)} → N.edgeOf x = N.edgeOf y) ∧
          (∀ (u v : V) (hu : ∃ w, G.Adj u w) (hv : ∃ w, G.Adj v w),
            G.Adj u v ↔ (flagUnderlyingGraph N).Adj (ι' ⟨u, hu⟩) (ι' ⟨v, hv⟩)) ∧
          N.edgeCount = G.edgeFinset.card := by
      intro e hkeep
      let M' := flagDeleteEdge M e
      have hsurv : ∀ u : {v : V // ∃ w, G.Adj v w},
          ι u ∈ Set.range (flagDeleteEdgeVertexMap M e) := by
        intro u
        obtain ⟨w, huw⟩ := u.2
        obtain ⟨x, hxne, hxu, _⟩ := hkeep u.1 w u.2 ⟨u.1, huw.symm⟩ huw
        exact (mem_range_flagDeleteEdgeVertexMap_iff M e (ι u)).mpr ⟨x, hxne, hxu⟩
      let ι' : {v : V // ∃ w, G.Adj v w} ↪ M'.Vertex :=
        ⟨fun u => Classical.choose (hsurv u), fun u₁ u₂ heq => by
          apply ι.injective
          have h1 := Classical.choose_spec (hsurv u₁)
          have h2 := Classical.choose_spec (hsurv u₂)
          dsimp only at heq
          rw [← h1, ← h2, heq]⟩
      have hι'_val : ∀ u, flagDeleteEdgeVertexMap M e (ι' u) = ι u := fun u =>
        Classical.choose_spec (hsurv u)
      have hm' : M'.edgeCount < m := by
        have hpos : 0 < M.edgeCount := by
          rw [FlagMap.edgeCount_def]; exact Fintype.card_pos_iff.mpr ⟨e⟩
        have hdel := flagDeleteEdge_edgeCount M e
        change (flagDeleteEdge M e).edgeCount < m
        omega
      refine ih M'.edgeCount hm' M' ι' rfl (le_trans (flagDeleteEdge_eulerDefect_le M e) hdef) ?_
      intro u v hu hv huv
      obtain ⟨x, hxne, hxu, hxv⟩ := hkeep u v hu hv huv
      rw [flagUnderlyingGraph_adj]
      refine ⟨fun heq => huv.ne (congrArg Subtype.val (ι'.injective heq)), (⟨x, hxne⟩ : M'.Fl),
        ?_, ?_⟩
      · exact flagDeleteEdgeVertexMap_injective M e
          ((flagDeleteEdgeVertexMap_vertexOf M e ⟨x, hxne⟩).trans (hxu.trans (hι'_val _).symm))
      · exact flagDeleteEdgeVertexMap_injective M e
          ((flagDeleteEdgeVertexMap_vertexOf M e ((flagDeleteEdge M e).τ₀ ⟨x, hxne⟩)).trans
            (hxv.trans (hι'_val _).symm))
    -- Check if there is any redundant edge `e`:
    -- (1) loop, (2) non-G-edge (endpoint outside `range ι` or not adjacent in `G`), or (3)
    -- parallel!
    by_cases hloop : ∃ x : M.Fl, M.vertexOf x = M.vertexOf (M.τ₀ x)
    · obtain ⟨x, hxloop⟩ := hloop
      refine hstep (M.edgeOf x) (fun u v hu hv huv => ?_)
      obtain ⟨hne, y, hyu, hyv⟩ := (flagUnderlyingGraph_adj M).mp (hadj u v hu hv huv)
      refine ⟨y, ?_, hyu, hyv⟩
      intro he
      rcases M.edgeOf_eq_edgeOf_iff.mp he.symm with rfl | rfl | rfl | rfl
      · exact hne (hyu.symm.trans (hxloop.trans hyv))
      · exact hne (hyu.symm.trans (hxloop.symm.trans (by rwa [M.τ₀_apply_apply] at hyv)))
      · have h1 : M.vertexOf (M.τ₂ x) = M.vertexOf (M.τ₀ (M.τ₂ x)) := by
          rw [M.vertexOf_τ₂, M.τ₀_τ₂_apply, M.vertexOf_τ₂]; exact hxloop
        exact hne (hyu.symm.trans (h1.trans hyv))
      · have h1 : M.vertexOf (M.τ₀ (M.τ₂ x)) = M.vertexOf (M.τ₂ x) := by
          rw [M.τ₀_τ₂_apply, M.vertexOf_τ₂, M.vertexOf_τ₂]; exact hxloop.symm
        exact hne (hyu.symm.trans (h1.trans (by rwa [M.τ₀_apply_apply] at hyv)))
    · push Not at hloop
      by_cases hpar : ∃ x y : M.Fl, M.edgeOf x ≠ M.edgeOf y ∧
          ({M.vertexOf x, M.vertexOf (M.τ₀ x)} : Set M.Vertex) =
            {M.vertexOf y, M.vertexOf (M.τ₀ y)}
      · obtain ⟨x, y, hxy_ne, hpair⟩ := hpar
        refine hstep (M.edgeOf x) (fun u v hu hv huv => ?_)
        obtain ⟨_, z, hzu, hzv⟩ := (flagUnderlyingGraph_adj M).mp (hadj u v hu hv huv)
        by_cases hzx : M.edgeOf z = M.edgeOf x
        · -- Replace `z` (on edge `x`) with `y` or `M.τ₀ y` (on edge `y ≠ x`)!
          have hzpair : ({M.vertexOf z, M.vertexOf (M.τ₀ z)} : Set M.Vertex) =
              {M.vertexOf y, M.vertexOf (M.τ₀ y)} := by
            rw [← hpair]
            rcases M.edgeOf_eq_edgeOf_iff.mp hzx.symm with rfl | rfl | rfl | rfl
            · rfl
            · rw [M.τ₀_apply_apply, Set.pair_comm]
            · rw [M.vertexOf_τ₂, M.τ₀_τ₂_apply, M.vertexOf_τ₂]
            · rw [M.τ₀_apply_apply, M.τ₀_τ₂_apply, M.vertexOf_τ₂, M.vertexOf_τ₂, Set.pair_comm]
          have hmem_u : ι ⟨u, hu⟩ ∈ ({M.vertexOf y, M.vertexOf (M.τ₀ y)} : Set M.Vertex) := by
            rw [← hzpair, ← hzu]; exact Set.mem_insert _ _
          have hmem_v : ι ⟨v, hv⟩ ∈ ({M.vertexOf y, M.vertexOf (M.τ₀ y)} : Set M.Vertex) := by
            rw [← hzpair, ← hzv]; exact Set.mem_insert_of_mem _ rfl
          have huv_ne : ι ⟨u, hu⟩ ≠ ι ⟨v, hv⟩ := fun h =>
            huv.ne (congrArg Subtype.val (ι.injective h))
          rcases hmem_u with hu1 | hu2
          · rcases hmem_v with hv1 | hv2
            · exact absurd (hu1.trans hv1.symm) huv_ne
            · exact ⟨y, hxy_ne.symm, hu1.symm, hv2.symm⟩
          · rcases hmem_v with hv1 | hv2
            · exact ⟨M.τ₀ y, by rw [M.edgeOf_τ₀]; exact hxy_ne.symm, hu2.symm,
                by rw [M.τ₀_apply_apply]; exact hv1.symm⟩
            · exact absurd (hu2.trans hv2.symm) huv_ne
        · exact ⟨z, hzx, hzu, hzv⟩
      · push Not at hpar
        by_cases hnonG : ∃ x : M.Fl, ¬ ∃ (u v : V) (hu : ∃ w, G.Adj u w) (hv : ∃ w, G.Adj v w),
            G.Adj u v ∧ M.vertexOf x = ι ⟨u, hu⟩ ∧ M.vertexOf (M.τ₀ x) = ι ⟨v, hv⟩
        · obtain ⟨x, hxnot⟩ := hnonG
          refine hstep (M.edgeOf x) (fun u v hu hv huv => ?_)
          obtain ⟨_, z, hzu, hzv⟩ := (flagUnderlyingGraph_adj M).mp (hadj u v hu hv huv)
          refine ⟨z, ?_, hzu, hzv⟩
          intro hzx
          apply hxnot
          rcases M.edgeOf_eq_edgeOf_iff.mp hzx.symm with rfl | rfl | rfl | rfl
          · exact ⟨u, v, hu, hv, huv, hzu, hzv⟩
          · exact ⟨v, u, hv, hu, huv.symm, by rwa [M.τ₀_apply_apply] at hzv, hzu⟩
          · exact ⟨u, v, hu, hv, huv, (M.vertexOf_τ₂ x).symm.trans hzu,
              (by rw [M.τ₀_τ₂_apply, M.vertexOf_τ₂] at hzv; exact hzv)⟩
          · exact ⟨v, u, hv, hu, huv.symm,
              (by rw [M.τ₀_apply_apply, M.vertexOf_τ₂] at hzv; exact hzv),
              (by rw [M.τ₀_τ₂_apply, M.vertexOf_τ₂] at hzu; exact hzu)⟩
        · push Not at hnonG
          -- `M` has no loops, no parallel edges, and every edge is a `G`-edge!
          -- Hence `ι` is surjective (every vertex of `M` has some flag, which is on a `G`-edge)!
          have hsurj : Function.Surjective ι := by
            intro vM
            obtain ⟨x, rfl⟩ := M.vertexOf_surjective vM
            obtain ⟨u, _, hu, _, _, hxu, _⟩ := hnonG x
            exact ⟨⟨u, hu⟩, hxu.symm⟩
          let ιEquiv : {v : V // ∃ w, G.Adj v w} ≃ M.Vertex :=
            Equiv.ofBijective ι ⟨ι.injective, hsurj⟩
          have hιEquiv_apply : ∀ w, ιEquiv w = ι w := fun _ => rfl
          have hadj_iff : ∀ (u v : V) (hu : ∃ w, G.Adj u w) (hv : ∃ w, G.Adj v w),
              G.Adj u v ↔ (flagUnderlyingGraph M).Adj (ιEquiv ⟨u, hu⟩) (ιEquiv ⟨v, hv⟩) := by
            intro u v hu hv
            constructor
            · exact hadj u v hu hv
            · intro hMadj
              obtain ⟨_, x, hxu, hxv⟩ := (flagUnderlyingGraph_adj M).mp hMadj
              obtain ⟨u', v', hu', hv', huv', hx1, hx2⟩ := hnonG x
              have h1 : u' = u := congrArg Subtype.val (ι.injective (hx1.symm.trans hxu))
              have h2 : v' = v := congrArg Subtype.val (ι.injective (hx2.symm.trans hxv))
              subst h1; subst h2; exact huv'
          -- Bijection `M.Edge ≃ G.edgeFinset`!
          have hedge_card : M.edgeCount = G.edgeFinset.card := by
            rw [FlagMap.edgeCount_def, ← Finset.card_univ]
            refine Finset.card_bij
              (fun e _ =>
                let x := Classical.choose (M.edgeOf_surjective e)
                s((ιEquiv.symm (M.vertexOf x)).1, (ιEquiv.symm (M.vertexOf (M.τ₀ x))).1))
              ?_ ?_ ?_
            · intro e _
              set x := Classical.choose (M.edgeOf_surjective e)
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
              obtain ⟨u, v, hu, hv, huv, h1, h2⟩ := hnonG x
              have hi1 : ιEquiv.symm (M.vertexOf x) = ⟨u, hu⟩ :=
                ιEquiv.injective (by rw [Equiv.apply_symm_apply, h1, hιEquiv_apply])
              have hi2 : ιEquiv.symm (M.vertexOf (M.τ₀ x)) = ⟨v, hv⟩ :=
                ιEquiv.injective (by rw [Equiv.apply_symm_apply, h2, hιEquiv_apply])
              rw [hi1, hi2]; exact huv
            · intro e₁ _ e₂ _ heq
              set x₁ := Classical.choose (M.edgeOf_surjective e₁)
              have hx₁ : M.edgeOf x₁ = e₁ := Classical.choose_spec (M.edgeOf_surjective e₁)
              set x₂ := Classical.choose (M.edgeOf_surjective e₂)
              have hx₂ : M.edgeOf x₂ = e₂ := Classical.choose_spec (M.edgeOf_surjective e₂)
              rw [← hx₁, ← hx₂]
              by_contra hne
              apply hpar x₁ x₂ hne
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hv1 : M.vertexOf x₁ = M.vertexOf x₂ :=
                  ιEquiv.symm.injective (Subtype.ext h1)
                have hv2 : M.vertexOf (M.τ₀ x₁) = M.vertexOf (M.τ₀ x₂) :=
                  ιEquiv.symm.injective (Subtype.ext h2)
                rw [hv1, hv2]
              · have hv1 : M.vertexOf x₁ = M.vertexOf (M.τ₀ x₂) :=
                  ιEquiv.symm.injective (Subtype.ext h1)
                have hv2 : M.vertexOf (M.τ₀ x₁) = M.vertexOf x₂ :=
                  ιEquiv.symm.injective (Subtype.ext h2)
                rw [hv1, hv2, Set.pair_comm]
            · intro eG heG
              rw [SimpleGraph.mem_edgeFinset] at heG
              induction eG using Sym2.ind with
              | _ u v =>
                have huv : G.Adj u v := heG
                obtain ⟨_, x, hxu, hxv⟩ :=
                  (flagUnderlyingGraph_adj M).mp (hadj u v ⟨v, huv⟩ ⟨u, huv.symm⟩ huv)
                refine ⟨M.edgeOf x, Finset.mem_univ _, ?_⟩
                dsimp only
                let y := Classical.choose (M.edgeOf_surjective (M.edgeOf x))
                have hy : M.edgeOf y = M.edgeOf x :=
                  Classical.choose_spec (M.edgeOf_surjective (M.edgeOf x))
                change s((ιEquiv.symm (M.vertexOf y)).1, (ιEquiv.symm (M.vertexOf (M.τ₀ y))).1) =
                  s(u, v)
                have hpair : ({M.vertexOf y, M.vertexOf (M.τ₀ y)} : Set M.Vertex) =
                    {ι ⟨u, ⟨v, huv⟩⟩, ι ⟨v, ⟨u, huv.symm⟩⟩} := by
                  rw [← hxu, ← hxv]
                  rcases M.edgeOf_eq_edgeOf_iff.mp hy.symm with h | h | h | h
                  · rw [h]
                  · rw [h, M.τ₀_apply_apply, Set.pair_comm]
                  · rw [h, M.vertexOf_τ₂, M.τ₀_τ₂_apply, M.vertexOf_τ₂]
                  · rw [h, M.τ₀_apply_apply, M.τ₀_τ₂_apply, M.vertexOf_τ₂, M.vertexOf_τ₂,
                      Set.pair_comm]
                have hmem1 : M.vertexOf y ∈ ({ι ⟨u, ⟨v, huv⟩⟩, ι ⟨v, ⟨u, huv.symm⟩⟩} : Set _) :=
                  hpair ▸ Set.mem_insert _ _
                have hmem2 : M.vertexOf (M.τ₀ y) ∈
                    ({ι ⟨u, ⟨v, huv⟩⟩, ι ⟨v, ⟨u, huv.symm⟩⟩} : Set _) :=
                  hpair ▸ Set.mem_insert_of_mem _ rfl
                rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
                · exact absurd (h1.trans h2.symm) (hloop y)
                · have hu' : (ιEquiv.symm (M.vertexOf y)).1 = u := by
                    have : ιEquiv.symm (M.vertexOf y) = ⟨u, ⟨v, huv⟩⟩ :=
                      ιEquiv.injective (by rw [Equiv.apply_symm_apply, h1, hιEquiv_apply])
                    exact congrArg Subtype.val this
                  have hv' : (ιEquiv.symm (M.vertexOf (M.τ₀ y))).1 = v := by
                    have : ιEquiv.symm (M.vertexOf (M.τ₀ y)) = ⟨v, ⟨u, huv.symm⟩⟩ :=
                      ιEquiv.injective (by rw [Equiv.apply_symm_apply, h2, hιEquiv_apply])
                    exact congrArg Subtype.val this
                  rw [hu', hv']
                · have hv' : (ιEquiv.symm (M.vertexOf y)).1 = v := by
                    have : ιEquiv.symm (M.vertexOf y) = ⟨v, ⟨u, huv.symm⟩⟩ :=
                      ιEquiv.injective (by rw [Equiv.apply_symm_apply, h1, hιEquiv_apply])
                    exact congrArg Subtype.val this
                  have hu' : (ιEquiv.symm (M.vertexOf (M.τ₀ y))).1 = u := by
                    have : ιEquiv.symm (M.vertexOf (M.τ₀ y)) = ⟨u, ⟨v, huv⟩⟩ :=
                      ιEquiv.injective (by rw [Equiv.apply_symm_apply, h2, hιEquiv_apply])
                    exact congrArg Subtype.val this
                  rw [hv', hu', Sym2.eq_swap]
                · exact absurd (h1.trans h2.symm) (hloop y)
          exact ⟨M, ιEquiv, hdef, hloop, fun x y hp => by_contra fun hne => hpar x y hne hp,
            hadj_iff, hedge_card⟩

/-- Connected specialization: any connected graph `G` with `2 ≤ Fintype.card V` and
`HasEulerGenusLe G g` admits a connected loopless parallel-free flag map `M : FlagMap.{0}` with
`G ≃g flagUnderlyingGraph M` and `2 - flagEulerChar M ≤ g`. -/
theorem exists_connected_flagMap_of_hasEulerGenusLe {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : ℕ}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (hG : HasEulerGenusLe G g) :
    ∃ (M : FlagMap.{0}) (_ : G ≃g flagUnderlyingGraph M),
      flagIsConnected M ∧ 2 - flagEulerChar M ≤ (g : ℤ) ∧
      (∀ x : M.Fl, M.vertexOf x ≠ M.vertexOf (M.τ₀ x)) ∧
      M.edgeCount = G.edgeFinset.card := by
  classical
  obtain ⟨M, ι, hdef, hloop, _, hadj, hedge⟩ := exists_simple_flagMap_of_hasEulerGenusLe hG
  have hnoniso : ∀ v : V, ∃ w : V, G.Adj v w := by
    intro v
    have hne : ∃ u : V, u ≠ v := by
      by_contra h
      push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
      omega
    obtain ⟨u, huv⟩ := hne
    obtain ⟨p⟩ := hconn v u
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj' _ => exact ⟨_, hadj'⟩
  let φ : G ≃g flagUnderlyingGraph M :=
    { toEquiv :=
        { toFun := fun v => ι ⟨v, hnoniso v⟩
          invFun := fun vM => (ι.symm vM).1
          left_inv := fun v => by simp
          right_inv := fun vM => by simp }
      map_rel_iff' := fun {u v} => (hadj u v (hnoniso u) (hnoniso v)).symm }
  have hMconn : flagIsConnected M := by
    rw [flagIsConnected_iff_underlying]
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hneV
    obtain ⟨x₀, _⟩ := M.vertexOf_surjective (φ v₀)
    have : Nonempty M.Vertex := ⟨φ v₀⟩
    refine ⟨⟨x₀⟩, ⟨fun a b => ?_⟩⟩
    obtain ⟨p⟩ := hconn (φ.symm a) (φ.symm b)
    have hlift : (flagUnderlyingGraph M).Reachable (φ (φ.symm a)) (φ (φ.symm b)) :=
      ⟨p.map φ.toHom⟩
    simpa using hlift
  have h2chi : 2 - flagEulerChar M ≤ (g : ℤ) := by
    rw [flagEulerDefect_eq, flagComponentCount_eq_one_of_isConnected hMconn] at hdef
    omega
  exact ⟨M, φ, hMconn, h2chi, hloop, hedge⟩

end EulerGenusDefs


/-! ### 5. Claim 1 (`claim:genus_additivity`, `main.tex:369-379`) -/

section ClaimGenusAdditivity

/-- **Euler genus additivity on pairwise vertex-disjoint subgraphs**:
if `HasEulerGenusLe G g` and `S : Fin (g + 1) → Set V` are pairwise disjoint, then at least one
induced subgraph `G.induce (S i)` is planar (`HasEulerGenusLe (G.induce (S i)) 0`). -/
theorem exists_planar_of_disjoint_subgraphs {V : Type*} [Finite V]
    {G : SimpleGraph V} {g : ℕ}
    (hG : HasEulerGenusLe G g) (S : Fin (g + 1) → Finset V)
    (hdisj : ∀ i j : Fin (g + 1), i ≠ j → Disjoint (S i) (S j)) :
    ∃ i : Fin (g + 1), HasEulerGenusLe (G.induce (S i : Set V)) 0 := by
  classical
  have := Fintype.ofFinite V
  -- Restrict `G` to the edge-disjoint union `H` keeping only edges with both endpoints in the same
  -- `S i`.
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ∃ i : Fin (g + 1), u ∈ S i ∧ v ∈ S i
      symm := ⟨fun _ _ ⟨h, i, hu, hv⟩ => ⟨h.symm, i, hv, hu⟩⟩
      loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hH : HasEulerGenusLe H g := hG.mono_graph (fun _ _ h => h.1)
  obtain ⟨M, ι, hdef, _, _, hadj, _⟩ := exists_simple_flagMap_of_hasEulerGenusLe hH
  have : Fintype (flagGraph M).ConnectedComponent := Fintype.ofFinite _
  -- Each connected component `c` of `flagGraph M` has all its vertices inside a SINGLE `S i`!
  have hcomp_single : ∀ c : (flagGraph M).ConnectedComponent,
      ∃ i : Fin (g + 1), ∀ x : M.Fl, (flagGraph M).connectedComponentMk x = c →
        (ι.symm (M.vertexOf x)).1 ∈ S i := by
    intro c
    obtain ⟨x₀, hx₀⟩ := c.exists_rep
    obtain ⟨w₀, hw₀⟩ := (ι.symm (M.vertexOf x₀)).2
    obtain ⟨i₀, hi₀, _⟩ := hw₀.2
    refine ⟨i₀, fun x hx => ?_⟩
    obtain ⟨p⟩ := ConnectedComponent.exact (hx₀.trans hx.symm)
    suffices hwalk : ∀ {a b : M.Fl} (q : (flagGraph M).Walk a b),
        (ι.symm (M.vertexOf a)).1 ∈ S i₀ → (ι.symm (M.vertexOf b)).1 ∈ S i₀ from hwalk p hi₀
    intro a b q
    induction q with
    | nil => exact id
    | @cons u₁ u₂ u₃ h12 _ ih =>
      intro hu₁
      refine ih ?_
      rcases (flagGraph_adj M).mp h12 with rfl | rfl | rfl
      · -- Edge `u₁ — τ₀ u₁`: either same vertex (impossible since loopless) or `H`-adjacent!
        by_cases hveq : M.vertexOf u₁ = M.vertexOf (M.τ₀ u₁)
        · rwa [← hveq]
        · have hHadj : H.Adj (ι.symm (M.vertexOf u₁)).1 (ι.symm (M.vertexOf (M.τ₀ u₁))).1 :=
            (hadj _ _ (ι.symm _).2 (ι.symm _).2).mpr
              ((flagUnderlyingGraph_adj M).mpr ⟨by simpa using hveq, u₁, by simp, by simp⟩)
          obtain ⟨j, hj1, hj2⟩ := hHadj.2
          have hji : j = i₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj j i₀ hne) hj1 hu₁
          exact hji ▸ hj2
      · rwa [M.vertexOf_τ₁]
      · rwa [M.vertexOf_τ₂]
  -- Partition components by which `S i` contains them!
  let compOf (i : Fin (g + 1)) : Finset (flagGraph M).ConnectedComponent :=
    Finset.univ.filter fun c => ∀ x : M.Fl, (flagGraph M).connectedComponentMk x = c →
      (ι.symm (M.vertexOf x)).1 ∈ S i
  have hcomp_disj : ∀ i j : Fin (g + 1), i ≠ j → Disjoint (compOf i) (compOf j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro c hci hcj
    obtain ⟨x, hx⟩ := c.exists_rep
    exact Finset.disjoint_left.mp (hdisj i j hij)
      ((Finset.mem_filter.mp hci).2 x hx) ((Finset.mem_filter.mp hcj).2 x hx)
  -- For each `i`, `flagRestrictComponents M (compOf i)` embeds `G.induce (S i)`!
  have hembed : ∀ i : Fin (g + 1),
      HasEulerGenusLe (G.induce (S i : Set V))
        (flagEulerDefect (flagRestrictComponents M (compOf i))).toNat := by
    intro i
    let Mi := flagRestrictComponents M (compOf i)
    let eV := flagRestrictComponentsVertexEquiv M (compOf i)
    have hmem_Mi : ∀ u : {x : (S i : Set V) // ∃ y : (S i : Set V),
      (G.induce (S i : Set V)).Adj x y},
        ∃ x : M.Fl, (flagGraph M).connectedComponentMk x ∈ compOf i ∧
          M.vertexOf x = ι ⟨u.1.1, let ⟨y, hy⟩ := u.2; ⟨y.1, hy, i, u.1.2, y.2⟩⟩ := by
      intro u
      obtain ⟨x, hx⟩ := M.vertexOf_surjective (ι ⟨u.1.1, let ⟨y, hy⟩ :=
        u.2; ⟨y.1, hy, i, u.1.2, y.2⟩⟩)
      refine ⟨x, ?_, hx⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨j, hj⟩ := hcomp_single ((flagGraph M).connectedComponentMk x)
      have hjx : (ι.symm (M.vertexOf x)).1 ∈ S j := hj x rfl
      have hxu : (ι.symm (M.vertexOf x)).1 = u.1.1 := by rw [hx]; simp
      have hji : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj j i hne) (hxu ▸ hjx) u.1.2
      exact hji ▸ hj
    let ιi : {x : (S i : Set V) // ∃ y : (S i : Set V), (G.induce (S i : Set V)).Adj x y} ↪
        Mi.Vertex :=
      ⟨fun u => eV.symm ⟨ι ⟨u.1.1, let ⟨y, hy⟩ := u.2; ⟨y.1, hy, i, u.1.2, y.2⟩⟩, hmem_Mi u⟩,
        fun u₁ u₂ heq => by
          have := congrArg (fun v => (eV v).1) heq
          simp only [Equiv.apply_symm_apply] at this
          exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val (ι.injective this)))⟩
    refine ⟨Mi, ιi, ?_, fun u v hu hv huv => ?_⟩
    · have hnn : 0 ≤ flagEulerDefect (flagRestrictComponents M (compOf i)) :=
        flagEulerDefect_nonneg _
      change flagEulerDefect (flagRestrictComponents M (compOf i)) ≤ _
      omega
    · have hHuv : H.Adj u.1 v.1 := ⟨huv, i, u.2, v.2⟩
      obtain ⟨hne, x, hxu, hxv⟩ :=
        (flagUnderlyingGraph_adj M).mp ((hadj u.1 v.1 ⟨v.1, hHuv⟩ ⟨u.1, hHuv.symm⟩).mp hHuv)
      have hxc : (flagGraph M).connectedComponentMk x ∈ compOf i := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨j, hj⟩ := hcomp_single ((flagGraph M).connectedComponentMk x)
        have hjx : (ι.symm (M.vertexOf x)).1 ∈ S j := hj x rfl
        have hji : j = i := by
          by_contra hne'
          exact Finset.disjoint_left.mp (hdisj j i hne')
            (by rw [hxu] at hjx; simpa using hjx) u.2
        exact hji ▸ hj
      rw [flagUnderlyingGraph_adj]
      refine ⟨fun h => huv.ne (Subtype.ext (by
          simpa using congrArg Subtype.val (congrArg Subtype.val (ιi.injective h)))),
        (⟨x, hxc⟩ : Mi.Fl), ?_, ?_⟩
      · exact eV.injective (Subtype.ext
          ((flagRestrictComponentsVertexEquiv_vertexOf M (compOf i) ⟨x, hxc⟩).trans
            (hxu.trans (by simp [eV, ιi]))))
      · exact eV.injective (Subtype.ext
          ((flagRestrictComponentsVertexEquiv_vertexOf M (compOf i)
            ((flagRestrictComponents M (compOf i)).τ₀ ⟨x, hxc⟩)).trans
            (hxv.trans (by simp [eV, ιi]))))
  -- Now by superadditivity, if every `G.induce (S i)` were non-planar, each `flagEulerDefect Mi ≥
  -- 1`,
  -- giving `g + 1 ≤ ∑ flagEulerDefect Mi ≤ flagEulerDefect M ≤ g`, contradiction!
  by_contra hall
  push Not at hall
  have hge1 : ∀ i : Fin (g + 1), 1 ≤ flagEulerDefect (flagRestrictComponents M (compOf i)) := by
    intro i
    by_contra hlt
    have h0 : (flagEulerDefect (flagRestrictComponents M (compOf i))).toNat = 0 := by
      have := flagEulerDefect_nonneg (flagRestrictComponents M (compOf i)); omega
    exact hall i (h0 ▸ hembed i)
  have hsum := flagEulerDefect_sum_disjoint_components_le M compOf hcomp_disj
  have hge : ((g + 1 : ℕ) : ℤ) ≤ ∑ i : Fin (g + 1),
      flagEulerDefect (flagRestrictComponents M (compOf i)) := by
    calc
      ((g + 1 : ℕ) : ℤ) = ∑ _i : Fin (g + 1), (1 : ℤ) := by simp
      _ ≤ ∑ i : Fin (g + 1), flagEulerDefect (flagRestrictComponents M (compOf i)) :=
        Finset.sum_le_sum fun i _ => hge1 i
  omega

/-- Discrete intermediate value theorem along a walk in `G`: if `s` and `t` are connected by a walk
`p` in `G` and `d ≤ G.edist s t` (with `G.edist s t ≠ ⊤`), then there is a vertex `u ∈ p.support`
with `G.edist s u = d`. -/
private theorem exists_mem_walk_edist_eq {V : Type*} {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (d : ℕ) (hd : (d : ℕ∞) ≤ G.edist s t) :
    ∃ u ∈ p.support, G.edist s u = (d : ℕ∞) := by
  suffices h : ∀ {a b : V} (q : G.Walk a b),
      G.edist s a ≤ (d : ℕ∞) → (d : ℕ∞) ≤ G.edist s b → ∃ u ∈ q.support, G.edist s u = (d : ℕ∞) from
    h p (by simp) hd
  intro a b q
  induction q with
  | nil =>
    intro h1 h2
    exact ⟨_, Walk.start_mem_support _, le_antisymm h1 h2⟩
  | @cons x y z hxy q' ih =>
    intro hx hz
    by_cases hxy_eq : G.edist s x = (d : ℕ∞)
    · exact ⟨x, Walk.start_mem_support _, hxy_eq⟩
    · have hy_le : G.edist s y ≤ (d : ℕ∞) := by
        have hx_lt : G.edist s x < (d : ℕ∞) := lt_of_le_of_ne hx hxy_eq
        have hx_fin : G.edist s x ≠ ⊤ := ne_top_of_lt hx_lt
        have htri : G.edist s y ≤ G.edist s x + 1 := by
          calc
            G.edist s y ≤ G.edist s x + G.edist x y := G.edist_triangle
            _ = G.edist s x + 1 := by rw [edist_eq_one_iff_adj.mpr hxy]
        have hx_nat : G.edist s x = ((G.edist s x).toNat : ℕ∞) := (ENat.natCast_toNat hx_fin).symm
        rw [hx_nat] at hx_lt htri
        have hlt_n : (G.edist s x).toNat < d := Nat.cast_lt.mp hx_lt
        calc
          G.edist s y ≤ ((G.edist s x).toNat : ℕ∞) + 1 := htri
          _ = (((G.edist s x).toNat + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
          _ ≤ (d : ℕ∞) := Nat.cast_le.mpr (by omega)
      obtain ⟨u, hu, hdu⟩ := ih hy_le hz
      exact ⟨u, by simp [Walk.support_cons, hu], hdu⟩

/-- **Claim 1 (`claim:genus_additivity`, `main.tex:369-379`)**:
for any `g ≥ 1`, any finite graph `G` with `HasEulerGenusLe G g`, and any `T : ℕ`, let
`X = errorSet planarClass T G`. Then every connected component `H` of `G[N^2[X]]` has weak diameter
in `G` strictly less than `g * (2 * T + 5)` (equivalently, `≤ g * (2 * T + 5) - 1`). -/
theorem claim_genus_additivity {V : Type*} [Finite V]
    {G : SimpleGraph V} {g T : ℕ}
    (hg : 1 ≤ g) (hG : HasEulerGenusLe G g) :
    let X := errorSet planarClass T G
    ∀ c : (G.induce (closedBallSet G 2 X)).ConnectedComponent,
      HasWeakDiamLe G
        {v : V | ∃ hv : v ∈ closedBallSet G 2 X,
          (G.induce (closedBallSet G 2 X)).connectedComponentMk ⟨v, hv⟩ = c}
        (g * (2 * T + 5) - 1) := by
  classical
  have := Fintype.ofFinite V
  intro X c
  rw [hasWeakDiamLe_iff]
  intro s ⟨hsN, hsC⟩ t ⟨htN, htC⟩
  -- Suppose for contradiction that `G.edist s t ≥ g * (2T + 5)`.
  by_contra hlt
  push Not at hlt
  have hge : ((g * (2 * T + 5) : ℕ) : ℕ∞) ≤ G.edist s t := by
    have hpos : 1 ≤ g * (2 * T + 5) := by nlinarith
    have hsucc : g * (2 * T + 5) - 1 + 1 = g * (2 * T + 5) := by omega
    rw [← hsucc, Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt hlt
  -- Connect `s` to `t` by a walk in `G[N^2[X]]`, then map to a walk `p` in `G` whose support lies
  -- inside `N^2[X]`.
  obtain ⟨p_ind⟩ := ConnectedComponent.exact (hsC.trans htC.symm)
  let p := p_ind.map (SimpleGraph.Embedding.induce (closedBallSet G 2 X)).toHom
  have hp_mem : ∀ u ∈ p.support, u ∈ closedBallSet G 2 X := by
    intro u hu
    have hsupp : p.support =
      p_ind.support.map (SimpleGraph.Embedding.induce (closedBallSet G 2 X)).toHom :=
      Walk.support_map _ p_ind
    rw [hsupp, List.mem_map] at hu
    obtain ⟨w, _, rfl⟩ := hu
    exact w.2
  -- For each `i : Fin (g + 1)`, pick `u_i ∈ p.support` with `G.edist s u_i = i * (2T + 5)`!
  have hex_u : ∀ i : Fin (g + 1), ∃ u ∈ p.support, G.edist s u =
    ((i.1 * (2 * T + 5) : ℕ) : ℕ∞) := by
    intro i
    have hle : ((i.1 * (2 * T + 5) : ℕ) : ℕ∞) ≤ G.edist s t :=
      le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega))) hge
    exact exists_mem_walk_edist_eq p (i.1 * (2 * T + 5)) hle
  let u : Fin (g + 1) → V := fun i => Classical.choose (hex_u i)
  have hu_supp : ∀ i, u i ∈ p.support := fun i => (Classical.choose_spec (hex_u i)).1
  have hu_dist : ∀ i, G.edist s (u i) = ((i.1 * (2 * T + 5) : ℕ) : ℕ∞) :=
    fun i => (Classical.choose_spec (hex_u i)).2
  -- For each `i`, pick `x_i ∈ X` at distance `≤ 2` from `u i`!
  have hex_x : ∀ i : Fin (g + 1), ∃ x ∈ X, G.edist x (u i) ≤ 2 := fun i =>
    mem_closedBallSet_iff.mp (hp_mem (u i) (hu_supp i))
  let x : Fin (g + 1) → V := fun i => Classical.choose (hex_x i)
  have hx_X : ∀ i, x i ∈ X := fun i => (Classical.choose_spec (hex_x i)).1
  have hx_dist : ∀ i, G.edist (x i) (u i) ≤ 2 := fun i => (Classical.choose_spec (hex_x i)).2
  -- Show the `g + 1` closed balls `closedBall G T (x i)` are pairwise disjoint!
  let ballFin (i : Fin (g + 1)) : Finset V := Finset.univ.filter fun z => z ∈ closedBall G T (x i)
  have hballFin_coe : ∀ i, (ballFin i : Set V) = closedBall G T (x i) := fun i => by
    ext z; simp [ballFin]
  have hdisj : ∀ i j : Fin (g + 1), i ≠ j → Disjoint (ballFin i) (ballFin j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro z hzi hzj
    have hzi' : z ∈ closedBall G T (x i) := (Finset.mem_filter.mp hzi).2
    have hzj' : z ∈ closedBall G T (x j) := (Finset.mem_filter.mp hzj).2
    have hd_ij : G.edist (x i) (x j) ≤ ((2 * T : ℕ) : ℕ∞) := by
      calc
        G.edist (x i) (x j) ≤ G.edist (x i) z + G.edist z (x j) := G.edist_triangle
        _ ≤ (T : ℕ∞) + (T : ℕ∞) :=
          add_le_add (mem_closedBall_iff.mp hzi') (G.edist_comm ▸ mem_closedBall_iff.mp hzj')
        _ = ((2 * T : ℕ) : ℕ∞) := by rw [← Nat.cast_add]; congr 1; omega
    have hu_ij : G.edist (u i) (u j) ≤ ((2 * T + 4 : ℕ) : ℕ∞) := by
      calc
        G.edist (u i) (u j) ≤ G.edist (u i) (x i) + G.edist (x i) (u j) := G.edist_triangle
        _ ≤ G.edist (u i) (x i) + (G.edist (x i) (x j) + G.edist (x j) (u j)) :=
          add_le_add le_rfl G.edist_triangle
        _ ≤ 2 + (((2 * T : ℕ) : ℕ∞) + 2) :=
          add_le_add (G.edist_comm ▸ hx_dist i) (add_le_add hd_ij (hx_dist j))
        _ = ((2 * T + 4 : ℕ) : ℕ∞) := by push_cast; ring
    -- Contradict `|d(s, u_i) - d(s, u_j)| ≥ 2T + 5`!
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt_ij | hlt_ji
    · have htri : G.edist s (u j) ≤ G.edist s (u i) + G.edist (u i) (u j) := G.edist_triangle
      rw [hu_dist j, hu_dist i] at htri
      have hle : ((j.1 * (2 * T + 5) : ℕ) : ℕ∞) ≤
          ((i.1 * (2 * T + 5) + (2 * T + 4) : ℕ) : ℕ∞) := by
        calc
          ((j.1 * (2 * T + 5) : ℕ) : ℕ∞) ≤
              ((i.1 * (2 * T + 5) : ℕ) : ℕ∞) + G.edist (u i) (u j) := htri
          _ ≤ ((i.1 * (2 * T + 5) : ℕ) : ℕ∞) + ((2 * T + 4 : ℕ) : ℕ∞) :=
            add_le_add le_rfl hu_ij
          _ = ((i.1 * (2 * T + 5) + (2 * T + 4) : ℕ) : ℕ∞) := by push_cast; ring
      have hle_n : j.1 * (2 * T + 5) ≤ i.1 * (2 * T + 5) + (2 * T + 4) := Nat.cast_le.mp hle
      have : (i.1 + 1) * (2 * T + 5) ≤ j.1 * (2 * T + 5) := Nat.mul_le_mul_right _ hlt_ij
      linarith
    · have htri : G.edist s (u i) ≤ G.edist s (u j) + G.edist (u j) (u i) := G.edist_triangle
      rw [hu_dist i, hu_dist j, G.edist_comm] at htri
      have hle : ((i.1 * (2 * T + 5) : ℕ) : ℕ∞) ≤
          ((j.1 * (2 * T + 5) + (2 * T + 4) : ℕ) : ℕ∞) := by
        calc
          ((i.1 * (2 * T + 5) : ℕ) : ℕ∞) ≤
              ((j.1 * (2 * T + 5) : ℕ) : ℕ∞) + G.edist (u i) (u j) := htri
          _ ≤ ((j.1 * (2 * T + 5) : ℕ) : ℕ∞) + ((2 * T + 4 : ℕ) : ℕ∞) :=
            add_le_add le_rfl hu_ij
          _ = ((j.1 * (2 * T + 5) + (2 * T + 4) : ℕ) : ℕ∞) := by push_cast; ring
      have hle_n : i.1 * (2 * T + 5) ≤ j.1 * (2 * T + 5) + (2 * T + 4) := Nat.cast_le.mp hle
      have : (j.1 + 1) * (2 * T + 5) ≤ i.1 * (2 * T + 5) := Nat.mul_le_mul_right _ hlt_ji
      linarith
  -- Apply Euler genus additivity (`exists_planar_of_disjoint_subgraphs`)!
  obtain ⟨i, hi_planar⟩ := exists_planar_of_disjoint_subgraphs hG ballFin hdisj
  have hnot_planar : ¬ planarClass.Contains (G.induce (closedBall G T (x i))) :=
    (mem_errorSet_iff _ _ _ _).mp (hx_X i)
  have hi_planar' : HasEulerGenusLe (G.induce (closedBall G T (x i))) 0 := by
    let iso : G.induce (ballFin i : Set V) ≃g G.induce (closedBall G T (x i)) :=
      { toEquiv := Equiv.subtypeEquivRight (fun z => by simp [ballFin])
        map_rel_iff' := Iff.rfl }
    exact hi_planar.of_iso iso
  exact hnot_planar ((planarClass_contains_iff _).mpr hi_planar')

end ClaimGenusAdditivity


end Papers.arxiv_2507_04960
