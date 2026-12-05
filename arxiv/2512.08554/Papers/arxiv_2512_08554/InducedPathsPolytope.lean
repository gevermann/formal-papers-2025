module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.ChordalPaths
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Papers.arxiv_2512_08554.InducedTrees
import Papers.arxiv_2512_08554.PolyhedralTools
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Induced Path Polytope Characterization and Dimension (Section 2.2)

This module proves Corollary 2.12, Theorem 2.13, Corollary 2.14, the exact affine dimension of
`inducedPathPolytope G` and `pathPolytopeSystem G`, and the unicyclic non-bipartite incidence
rank lemma used in Theorem 2.15 (in `InducedPathsFacets.lean`).

## Main results

* `hasIDP_inducedPathPolytope`, `hasIDP_pathCone`, `hasIDP_inducedPathCone`:
  **Corollary 2.12** (`cor:inducedpathidp`).
* `isChordal_iff_isBinaryPolytope_pathPolytopeSystem`:
  **Theorem 2.13** (`the:inducedpathchordalinteger`).
* `inducedPathPolytope_eq_pathPolytopeSystem_iff`:
  **Corollary 2.14** (`main.tex:810-812`).
* `affineDim_inducedPathPolytope`, `affineDim_pathPolytopeSystem`:
  exact affine dimension `|V| + |E| - 1` for every nonempty finite graph `G`.
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph
open scoped Matrix

/-! ### Corollary 2.12, Theorem 2.13, and Corollary 2.14 -/

private noncomputable def eulerLin {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ExtVec G →ₗ[ℝ] ℝ where
  toFun := eulerFunctional G
  map_add' := eulerFunctional_add G
  map_smul' c z := by simpa using eulerFunctional_smul G c z

/-- **Corollary 2.12 (polytope)** (`cor:inducedpathidp`, `main.tex:787-789`):
The induced path polytope of every finite chordal graph has the integer decomposition property. -/
theorem hasIDP_inducedPathPolytope {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) : HasIDP (inducedPathPolytope G) := by
  have : Fintype V := Fintype.ofFinite V
  rw [inducedPathPolytope_eq, inducedPathVectors_eq]
  refine hasIDP_convexHull_of_hilbertBasis (hilbertBasis_pathCone hG) (eulerLin G) ?_
  intro z hz
  obtain ⟨W, hW, rfl⟩ := mem_inducedPathIntVectors_iff.mp hz
  have hEq : intToReal (extIncidenceInt G W) = extIncidence G W := by
    classical
    funext idx
    cases idx with
    | inl x => simp [intToReal_apply, extIncidenceInt_inl, extIncidence_inl]
    | inr e => simp [intToReal_apply, extIncidenceInt_inr, extIncidence_inr]
  change eulerFunctional G (intToReal (extIncidenceInt G W)) = 1
  rw [hEq]
  exact eulerFunctional_extIncidence_of_isInducedTree hW.isInducedTree

/-- **Corollary 2.12 (cone)** (`cor:inducedpathidp`, `main.tex:787-789`):
The polyhedral cone `𝒞_P(G)` has the integer decomposition property. -/
theorem hasIDP_pathCone {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasIDP (pathCone G) := by
  refine hasIDP_cone ?_ ?_
  · rw [mem_pathCone_iff]
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun w K _ _ ↦ ?_⟩
    have h0 : ∀ u : V, edgeVal (0 : ExtVec G) w u = 0 := fun u ↦ by
      by_cases hadj : G.Adj w u
      · exact edgeVal_of_adj (0 : ExtVec G) hadj
      · exact edgeVal_of_not_adj (0 : ExtVec G) hadj
    simp [pathInequalityLHS_eq, h0]
  · intro a ha x hx
    obtain ⟨hv, he, hc⟩ := mem_pathCone_iff.mp hx
    rw [mem_pathCone_iff]
    refine ⟨fun v ↦ mul_nonneg ha (hv v), fun e ↦ mul_nonneg ha (he e), fun w K hKsub hKcl ↦ ?_⟩
    have h := hc w K hKsub hKcl
    rw [pathInequalityLHS_eq] at h ⊢
    simp only [edgeVal_smul, ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    nlinarith

/-- **Corollary 2.12 (induced path cone)** (`cor:inducedpathidp`, `main.tex:787-789`):
The induced path cone of every finite chordal graph has the integer decomposition property. -/
theorem hasIDP_inducedPathCone {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) : HasIDP (inducedPathCone G) := by
  have : Fintype V := Fintype.ofFinite V
  have hcone : inducedPathCone G = pathCone G := by
    rw [inducedPathCone_eq, inducedPathVectors_eq]
    exact (isHilbertBasisOf_iff.mp (hilbertBasis_pathCone hG)).2.1
  rw [hcone]
  exact hasIDP_pathCone G

/-- When `G` is chordal, `𝒫(G)` equals the induced path polytope `conv {ξ^W : W induced path}`. -/
theorem pathPolytopeSystem_eq_inducedPathPolytope {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsChordal) : pathPolytopeSystem G = inducedPathPolytope G := by
  have hcone : pathCone G = conicHull (inducedPathVectors G) := by
    rw [inducedPathVectors_eq]
    exact (isHilbertBasisOf_iff.mp (hilbertBasis_pathCone hG)).2.1.symm
  rw [inducedPathPolytope_eq]
  ext z
  rw [mem_pathPolytopeSystem_iff, hcone]
  have hslice := conicHull_inter_hyperplane_eq_convexHull (inducedPathVectors G) (eulerLin G) (by
    intro v hv
    obtain ⟨W, hW, rfl⟩ := mem_inducedPathVectors_iff.mp hv
    exact eulerFunctional_extIncidence_of_isInducedTree hW.isInducedTree)
  exact Set.ext_iff.mp hslice z

/-- **Theorem 2.13** (`the:inducedpathchordalinteger`, `main.tex:797-799`):
A finite graph `G` is chordal if and only if `𝒫(G)` is a binary polytope. -/
theorem isChordal_iff_isBinaryPolytope_pathPolytopeSystem {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.IsChordal ↔ IsBinaryPolytope (pathPolytopeSystem G) := by
  classical
  constructor
  · intro hG
    rw [pathPolytopeSystem_eq_inducedPathPolytope hG, inducedPathPolytope_eq]
    refine isBinaryPolytope_convexHull_of_binary ?_
    intro v hv
    obtain ⟨W, _, rfl⟩ := mem_inducedPathVectors_iff.mp hv
    exact isBinaryVec_iff.mpr (extIncidence_binary G W)
  · intro hbin
    by_contra hnc
    obtain ⟨_, _, hr_ne, _, hray⟩ := exists_ray_mem_pathPolytopeSystem_of_not_isChordal hnc
    exact not_isBinaryPolytope_of_ray hr_ne hray hbin

/-- **Corollary 2.14** (`main.tex:810-812`):
The induced path polytope of a finite graph `G` equals `𝒫(G)` if and only if `G` is chordal. -/
theorem inducedPathPolytope_eq_pathPolytopeSystem_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    inducedPathPolytope G = pathPolytopeSystem G ↔ G.IsChordal := by
  classical
  constructor
  · intro heq
    rw [isChordal_iff_isBinaryPolytope_pathPolytopeSystem G, ← heq, inducedPathPolytope_eq]
    refine isBinaryPolytope_convexHull_of_binary ?_
    intro v hv
    obtain ⟨W, _, rfl⟩ := mem_inducedPathVectors_iff.mp hv
    exact isBinaryVec_iff.mpr (extIncidence_binary G W)
  · intro hG
    exact (pathPolytopeSystem_eq_inducedPathPolytope hG).symm

/-! ### Inclusion, Convexity, Validity, and Exact Dimension -/

/-- `pathPolytopeSystem G` is convex for every finite graph `G`. -/
private theorem convex_pathPolytopeSystem {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Convex ℝ (pathPolytopeSystem G) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxC, hxe⟩ := mem_pathPolytopeSystem_iff.mp hx
  obtain ⟨hyC, hye⟩ := mem_pathPolytopeSystem_iff.mp hy
  obtain ⟨hxv, hxed, hxcl⟩ := mem_pathCone_iff.mp hxC
  obtain ⟨hyv, hyed, hycl⟩ := mem_pathCone_iff.mp hyC
  rw [mem_pathPolytopeSystem_iff]
  refine ⟨mem_pathCone_iff.mpr ⟨fun v ↦ add_nonneg (mul_nonneg ha (hxv v)) (mul_nonneg hb (hyv v)),
    fun e ↦ add_nonneg (mul_nonneg ha (hxed e)) (mul_nonneg hb (hyed e)),
    fun w K hKsub hKcl ↦ ?_⟩, ?_⟩
  · have h1 := hxcl w K hKsub hKcl
    have h2 := hycl w K hKsub hKcl
    rw [pathInequalityLHS_eq] at h1 h2 ⊢
    simp only [edgeVal_add, edgeVal_smul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  · rw [eulerFunctional_add, eulerFunctional_smul, eulerFunctional_smul, hxe, hye]
    linarith

/-- For every finite graph `G`, `inducedPathPolytope G ⊆ pathPolytopeSystem G`. -/
theorem inducedPathPolytope_subset_pathPolytopeSystem {V : Type*} [Fintype V]
    (G : SimpleGraph V) : inducedPathPolytope G ⊆ pathPolytopeSystem G := by
  rw [inducedPathPolytope_eq]
  refine convexHull_min ?_ (convex_pathPolytopeSystem G)
  intro z hz
  obtain ⟨W, hW, rfl⟩ := mem_inducedPathVectors_iff.mp hz
  exact mem_pathPolytopeSystem_iff.mpr
    ⟨extIncidence_mem_pathCone hW, eulerFunctional_extIncidence_of_isInducedTree hW.isInducedTree⟩

/-- For every finite graph `G` and clique `K ⊆ N(w)`, inequality (6) is valid for `𝒫(G)`. -/
theorem pathInequality_valid_pathPolytopeSystem {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : V) (K : Finset V) (hKsub : (K : Set V) ⊆ G.neighborSet w)
    (hKcl : G.IsClique (K : Set V)) :
    IsValidInequality (pathPolytopeSystem G) (pathInequalityVec G w K) 0 := by
  refine isValidInequality_iff.mpr ⟨pathInequalityVec_ne_zero G w K, fun z hz ↦ ?_⟩
  rw [pathInequalityVec_dotProduct G w K hKsub z]
  have h := (mem_pathCone_iff.mp (mem_pathPolytopeSystem_iff.mp hz).1).2.2 w K hKsub hKcl
  linarith

/-- For every finite graph `G` and clique `K ⊆ N(w)`, inequality (6) is valid for the
induced path polytope. -/
theorem pathInequality_valid_inducedPathPolytope {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : V) (K : Finset V) (hKsub : (K : Set V) ⊆ G.neighborSet w)
    (hKcl : G.IsClique (K : Set V)) :
    IsValidInequality (inducedPathPolytope G) (pathInequalityVec G w K) 0 := by
  obtain ⟨hne, hle⟩ := isValidInequality_iff.mp
    (pathInequality_valid_pathPolytopeSystem G w K hKsub hKcl)
  exact isValidInequality_iff.mpr
    ⟨hne, fun z hz ↦ hle z (inducedPathPolytope_subset_pathPolytopeSystem G hz)⟩

theorem pairFinset_of_edge {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    ∃ u v : V, G.Adj u v ∧ e.1 = s(u, v) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, v, he, rfl⟩

/-- `ξ^{{a, b}}` for an edge `e = s(a, b)` takes value `1` on `e` and `0` on other edges. -/
theorem extIncidence_pair_inr_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) (e : G.edgeSet) :
    extIncidence G ({a, b} : Finset V) (.inr e) = if e.1 = s(a, b) then 1 else 0 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hEq : s(x, y) = s(a, b)
    · rw [ite_eq_left hEq]
      refine extIncidence_inr_of_mem G fun z hz ↦ ?_
      change z ∈ s(x, y) at hz
      rw [hEq, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> simp
    · rw [ite_eq_right hEq]
      refine extIncidence_inr_of_notMem G fun h ↦ hEq ?_
      have hx : x = a ∨ x = b := by simpa using h x (Sym2.mem_mk_left x y)
      have hy : y = a ∨ y = b := by simpa using h y (Sym2.mem_mk_right x y)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd he (G.loopless.irrefl _)
      · rfl
      · exact Sym2.eq_swap
      · exact absurd he (G.loopless.irrefl _)

theorem extIncidence_singleton_inr_eq_zero {V : Type*} {G : SimpleGraph V}
    (v : V) (e : G.edgeSet) : extIncidence G {v} (.inr e) = 0 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    exact extIncidence_inr_of_notMem G fun h ↦
      G.ne_of_adj he ((Finset.mem_singleton.mp (h x (Sym2.mem_mk_left x y))).trans
        (Finset.mem_singleton.mp (h y (Sym2.mem_mk_right x y))).symm)

theorem eulerFunctional_single_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v₀ : V) (c : ℝ) :
    eulerFunctional G (Pi.single (.inl v₀) c) = c := by
  classical
  rw [eulerFunctional_eq]
  have hv : ∑ v : V, (Pi.single (.inl v₀) c : ExtVec G) (.inl v) = c := by
    rw [Finset.sum_eq_single v₀] <;> simp (config := { contextual := true })
  have he : ∑ e : G.edgeSet, (Pi.single (.inl v₀) c : ExtVec G) (.inr e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by simp
  rw [hv, he, sub_zero]

theorem eulerFunctional_single_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e₀ : G.edgeSet) (c : ℝ) :
    eulerFunctional G (Pi.single (.inr e₀) c) = -c := by
  classical
  rw [eulerFunctional_eq]
  have hv : ∑ v : V, (Pi.single (.inr e₀) c : ExtVec G) (.inl v) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by simp
  have he : ∑ e : G.edgeSet, (Pi.single (.inr e₀) c : ExtVec G) (.inr e) = c := by
    rw [Finset.sum_eq_single e₀] <;> simp (config := { contextual := true })
  rw [hv, he, zero_sub]

theorem pathInequalityVec_dot_single_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : V) (K : Finset V)
    (hKsub : (K : Set V) ⊆ G.neighborSet w) (v : V) :
    pathInequalityVec G w K ⬝ᵥ Pi.single (.inl v) 1 = if v = w then -2 else 0 := by
  classical
  rw [pathInequalityVec_dotProduct G w K hKsub, pathInequalityLHS_eq]
  have he0 : ∀ u : V, edgeVal (Pi.single (.inl v) (1 : ℝ) : ExtVec G) w u = 0 := by
    intro u
    by_cases hadj : G.Adj w u
    · rw [edgeVal_of_adj _ hadj]; simp
    · exact edgeVal_of_not_adj _ hadj
  simp only [he0, Finset.sum_const_zero, mul_zero, add_zero]
  by_cases hvw : v = w
  · subst hvw; simp
  · simp [hvw]

theorem pathInequalityVec_dot_single_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : V) (K : Finset V)
    (hKsub : (K : Set V) ⊆ G.neighborSet w) {u : V} (hwu : G.Adj w u) :
    pathInequalityVec G w K ⬝ᵥ Pi.single (.inr ⟨s(w, u), G.mem_edgeSet.mpr hwu⟩) 1 =
      (if u ∈ commonNeighborsFinset G (insert w (K : Set V)) then (1 : ℝ) else 0) +
      2 * (if u ∈ K then 1 else 0) := by
  classical
  let e₀ : G.edgeSet := ⟨s(w, u), G.mem_edgeSet.mpr hwu⟩
  rw [pathInequalityVec_dotProduct G w K hKsub, pathInequalityLHS_eq]
  have hw0 : (Pi.single (.inr e₀) (1 : ℝ) : ExtVec G) (.inl w) = 0 := by simp
  have hedge : ∀ x : V, edgeVal (Pi.single (.inr e₀) (1 : ℝ) : ExtVec G) w x =
      if x = u then 1 else 0 := by
    intro x
    by_cases hxu : x = u
    · subst hxu; rw [edgeVal_of_adj _ hwu]; simp [e₀]
    · by_cases hwx : G.Adj w x
      · rw [edgeVal_of_adj _ hwx]
        have hne : (⟨s(w, x), G.mem_edgeSet.mpr hwx⟩ : G.edgeSet) ≠ e₀ := fun h ↦ by
          have hs : s(w, x) = s(w, u) := congrArg Subtype.val h
          rcases Sym2.eq_iff.mp hs with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact hxu h'
          · exact hwx.ne h'.symm
        have hne' : (Sum.inr ⟨s(w, x), G.mem_edgeSet.mpr hwx⟩ : ExtIdx G) ≠ .inr e₀ :=
          fun h ↦ hne (Sum.inr.inj h)
        rw [Pi.single_eq_of_ne hne', ite_eq_right hxu]
      · rw [edgeVal_of_not_adj _ hwx, ite_eq_right hxu]
  rw [Finset.sum_congr rfl fun x _ ↦ hedge x, Finset.sum_congr rfl fun x _ ↦ hedge x,
    Finset.sum_ite_eq', Finset.sum_ite_eq', hw0, mul_zero, sub_zero]

private theorem hasAffIndepCard_inducedPathPolytope_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    HasAffIndepCard (inducedPathPolytope G) (Fintype.card V + Fintype.card G.edgeSet) := by
  classical
  let ep (e : G.edgeSet) : V × V :=
    ((pairFinset_of_edge e).choose, (pairFinset_of_edge e).choose_spec.choose)
  have hep_adj : ∀ e : G.edgeSet, G.Adj (ep e).1 (ep e).2 :=
    fun e ↦ (pairFinset_of_edge e).choose_spec.choose_spec.1
  have hep_eq : ∀ e : G.edgeSet, e.1 = s((ep e).1, (ep e).2) :=
    fun e ↦ (pairFinset_of_edge e).choose_spec.choose_spec.2
  let vec : ExtIdx G → ExtVec G := fun idx ↦ match idx with
    | .inl v => extIncidence G {v}
    | .inr e => extIncidence G ({(ep e).1, (ep e).2} : Finset V)
  have hmem : ∀ idx, vec idx ∈ inducedPathPolytope G := by
    intro idx
    rw [inducedPathPolytope_eq]
    refine subset_convexHull ℝ _ (mem_inducedPathVectors_iff.mpr ?_)
    cases idx with
    | inl v => exact ⟨{v}, isInducedPath_singleton G v, rfl⟩
    | inr e => exact ⟨{(ep e).1, (ep e).2}, isInducedPath_pair (hep_adj e), rfl⟩
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hce : ∀ e : G.edgeSet, c (.inr e) = 0 := by
      intro e
      have h := congrFun hc (.inr e)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [Fintype.sum_sum_type] at h
      have hv0 : ∑ v : V, c (.inl v) * vec (.inl v) (.inr e) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp [vec, extIncidence_singleton_inr_eq_zero]
      have he1 : ∑ e' : G.edgeSet, c (.inr e') * vec (.inr e') (.inr e) = c (.inr e) := by
        rw [Finset.sum_eq_single e]
        · simp [vec, extIncidence_pair_inr_eq (hep_adj e), hep_eq e]
        · intro e' _ hne
          have hne' : e.1 ≠ s((ep e').1, (ep e').2) := by
            rw [← hep_eq e']; exact fun h' ↦ hne (Subtype.ext h'.symm)
          simp [vec, extIncidence_pair_inr_eq (hep_adj e'), hne']
        · intro hnot; exact absurd (Finset.mem_univ e) hnot
      rw [hv0, zero_add, he1] at h
      exact h
    intro idx
    cases idx with
    | inr e => exact hce e
    | inl v =>
      have h := congrFun hc (.inl v)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [Fintype.sum_sum_type] at h
      have he0 : ∑ e : G.edgeSet, c (.inr e) * vec (.inr e) (.inl v) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by simp [hce e]
      have hv1 : ∑ v' : V, c (.inl v') * vec (.inl v') (.inl v) = c (.inl v) := by
        rw [Finset.sum_eq_single v]
        · simp [vec, extIncidence_inl]
        · intro v' _ hne; simp [vec, extIncidence_inl, Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ v) hnot
      rw [he0, add_zero, hv1] at h
      exact h
  have hcard : Fintype.card (ExtIdx G) = Fintype.card V + Fintype.card G.edgeSet :=
    Fintype.card_sum
  let eqv := (Fintype.equivFin (ExtIdx G)).trans (finCongr hcard)
  exact hasAffIndepCard_iff.mpr ⟨vec ∘ eqv.symm, fun i ↦ hmem _,
    affineIndependent_of_linearIndependent (hli.comp eqv.symm eqv.symm.injective)⟩

private theorem affineDim_le_of_euler_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {S : Set (ExtVec G)}
    (hS : ∀ z ∈ S, eulerFunctional G z = 1) :
    affineDim S ≤ (Fintype.card V + Fintype.card G.edgeSet : ℤ) - 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let Φ : ExtVec G →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun z _ ↦ eulerFunctional G z
      map_add' := fun x y ↦ by funext _; exact eulerFunctional_add G x y
      map_smul' := fun c x ↦ by funext _; exact eulerFunctional_smul G c x }
  have hsurj : Function.Surjective Φ := by
    intro y
    refine ⟨Pi.single (.inl v₀) (y 0), funext fun i ↦ ?_⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact eulerFunctional_single_inl G v₀ (y 0)
  have hle : ∀ k, HasAffIndepCard S k → k ≤ Fintype.card V + Fintype.card G.edgeSet := by
    intro k hk
    have h1 := hasAffIndepCard_le_of_surjective_eq Φ hsurj (fun _ ↦ 1)
      (fun z hz ↦ funext fun _ ↦ hS z hz) hk
    have hcard : Fintype.card (ExtIdx G) = Fintype.card V + Fintype.card G.edgeSet :=
      Fintype.card_sum
    omega
  have := affineDim_le_of_forall hle
  push_cast at this ⊢
  exact this

/-- Every nonempty finite graph `G` has `affineDim (inducedPathPolytope G) = |V| + |E| - 1`. -/
theorem affineDim_inducedPathPolytope {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    affineDim (inducedPathPolytope G) = (Fintype.card V + Fintype.card G.edgeSet : ℤ) - 1 := by
  apply le_antisymm
  · exact affineDim_le_of_euler_one G fun z hz ↦
      (mem_pathPolytopeSystem_iff.mp (inducedPathPolytope_subset_pathPolytopeSystem G hz)).2
  · have := le_affineDim_of_hasAffIndepCard (hasAffIndepCard_inducedPathPolytope_card G)
    push_cast at this ⊢
    exact this

/-- Every nonempty finite graph `G` has `affineDim (pathPolytopeSystem G) = |V| + |E| - 1`. -/
theorem affineDim_pathPolytopeSystem {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    affineDim (pathPolytopeSystem G) = (Fintype.card V + Fintype.card G.edgeSet : ℤ) - 1 := by
  apply le_antisymm
  · exact affineDim_le_of_euler_one G fun z hz ↦ (mem_pathPolytopeSystem_iff.mp hz).2
  · have hcard : HasAffIndepCard (pathPolytopeSystem G)
        (Fintype.card V + Fintype.card G.edgeSet) := by
      obtain ⟨f, hf, hind⟩ := hasAffIndepCard_iff.mp (hasAffIndepCard_inducedPathPolytope_card G)
      exact hasAffIndepCard_iff.mpr
        ⟨f, fun i ↦ inducedPathPolytope_subset_pathPolytopeSystem G (hf i), hind⟩
    have := le_affineDim_of_hasAffIndepCard hcard
    push_cast at this ⊢
    exact this

/-! ### Unicyclic Non-Bipartite Incidence Independence and 3-Vertex Induced Path Helper -/

theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Every connected finite non-bipartite graph `H` on `U` has a set `E ⊆ E(H)` of `|U|` edges
whose edge-vertex incidence vectors are linearly independent over `ℝ` (Grossman–Kulkarni–
Schochetman Theorem 2.1 for spanning unicyclic non-bipartite subgraphs). -/
theorem exists_fullRank_edgeFinset_of_connected_not_isBipartite {U : Type*} [Fintype U]
    [DecidableEq U] {H : SimpleGraph U} (hconn : H.Connected) (hnb : ¬ H.IsBipartite) :
    ∃ E : Finset (Sym2 U), (∀ e ∈ E, e ∈ H.edgeSet) ∧ E.card = Fintype.card U ∧
      ∀ α : Sym2 U → ℝ, (∀ u : U, ∑ e ∈ E, (if u ∈ e then α e else 0) = 0) →
        ∀ e ∈ E, α e = 0 := by
  classical
  obtain ⟨T, hTH, hT⟩ := hconn.exists_isTree_le
  let col : T.Coloring (Fin 2) := hT.coloringTwo
  have hex_mono : ∃ a b : U, H.Adj a b ∧ col a = col b := by
    by_contra hno
    push Not at hno
    exact hnb ⟨SimpleGraph.Coloring.mk (fun u ↦ col u) fun {a b} hab ↦ hno a b hab⟩
  obtain ⟨a₀, b₀, ha₀b₀, hcol_eq⟩ := hex_mono
  have hnotT : ¬ T.Adj a₀ b₀ := fun h ↦ col.valid h hcol_eq
  have he₀_notMem : s(a₀, b₀) ∉ T.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]; exact hnotT
  let E : Finset (Sym2 U) := insert s(a₀, b₀) T.edgeFinset
  have hE_sub : ∀ e ∈ E, e ∈ H.edgeSet := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | heT
    · exact ha₀b₀
    · exact SimpleGraph.edgeSet_mono hTH (SimpleGraph.mem_edgeFinset.mp heT)
  have hE_card : E.card = Fintype.card U := by
    rw [Finset.card_insert_of_notMem he₀_notMem, hT.card_edgeFinset]
  refine ⟨E, hE_sub, hE_card, fun α hα ↦ ?_⟩
  let sgn : U → ℝ := fun u ↦ if col u = 0 then 1 else -1
  have hsum_edge : ∀ e ∈ E,
      ∑ u : U, sgn u * (if u ∈ e then α e else 0) =
        if e = s(a₀, b₀) then (sgn a₀ + sgn b₀) * α s(a₀, b₀) else 0 := by
    intro e he
    have heH : e ∈ H.edgeSet := hE_sub e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy_ne : x ≠ y := H.ne_of_adj heH
      have hpair : ∑ u : U, sgn u * (if u ∈ s(x, y) then α s(x, y) else 0) =
          (sgn x + sgn y) * α s(x, y) := by
        have h1 : ∀ u : U, sgn u * (if u ∈ s(x, y) then α s(x, y) else 0) =
            if u ∈ ({x, y} : Finset U) then sgn u * α s(x, y) else 0 := by
          intro u
          have hm : u ∈ s(x, y) ↔ u ∈ ({x, y} : Finset U) := by simp [Sym2.mem_iff]
          by_cases hu : u ∈ ({x, y} : Finset U)
          · simp [hm.mpr hu, hu]
          · simp [mt hm.mp hu, hu]
        simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hxy_ne]
        ring
      rw [hpair]
      by_cases heq : s(x, y) = s(a₀, b₀)
      · rw [ite_eq_left heq, heq]
        have : sgn x + sgn y = sgn a₀ + sgn b₀ := by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · ring
        rw [this]
      · rw [ite_eq_right heq]
        have heT : T.Adj x y :=
          SimpleGraph.mem_edgeFinset.mp ((Finset.mem_insert.mp he).resolve_left heq)
        have hcol_ne : col x ≠ col y := col.valid heT
        have hzero : sgn x + sgn y = 0 := by
          rcases fin2_eq_zero_or_one (col x) with hx0 | hx1 <;>
          rcases fin2_eq_zero_or_one (col y) with hy0 | hy1
          · exact absurd (hx0.trans hy0.symm) hcol_ne
          · simp [sgn, hx0, hy1]
          · simp [sgn, hx1, hy0]
          · exact absurd (hx1.trans hy1.symm) hcol_ne
        rw [hzero, zero_mul]
  have hα₀ : α s(a₀, b₀) = 0 := by
    have h0 : ∑ u : U, sgn u * ∑ e ∈ E, (if u ∈ e then α e else 0) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by rw [hα u, mul_zero]
    have hswap : ∑ u : U, sgn u * ∑ e ∈ E, (if u ∈ e then α e else 0) =
        ∑ e ∈ E, ∑ u : U, sgn u * (if u ∈ e then α e else 0) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap] at h0
    have h1 : ∑ e ∈ E, ∑ u : U, sgn u * (if u ∈ e then α e else 0) =
        (sgn a₀ + sgn b₀) * α s(a₀, b₀) := by
      rw [Finset.sum_congr rfl hsum_edge, Finset.sum_ite_eq']
      simp [E]
    rw [h1] at h0
    have hsgn_ne : sgn a₀ + sgn b₀ ≠ 0 := by
      rcases fin2_eq_zero_or_one (col a₀) with hc0 | hc1
      · have hb0 : col b₀ = 0 := hcol_eq.symm.trans hc0
        simp [sgn, hc0, hb0]
      · have hb1 : col b₀ = 1 := hcol_eq.symm.trans hc1
        simp [sgn, hc1, hb1]
    exact (mul_eq_zero.mp h0).resolve_left hsgn_ne
  have hαT : ∀ u : U, ∑ e ∈ T.edgeFinset, (if u ∈ e then α e else 0) = 0 := by
    intro u
    have h := hα u
    rw [Finset.sum_insert he₀_notMem, hα₀, ite_self, zero_add] at h
    exact h
  have hT_zero : ∀ e ∈ T.edgeFinset, α e = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨e₁, he₁T, hα₁⟩ := hne
    let F : SimpleGraph U :=
      { Adj := fun x y ↦ T.Adj x y ∧ α s(x, y) ≠ 0
        symm := ⟨fun _ _ ⟨h, hα'⟩ ↦ ⟨h.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun x ⟨h, _⟩ ↦ T.loopless.irrefl x h⟩ }
    have hFT : F ≤ T := fun _ _ h ↦ h.1
    have hF_acyc : F.IsAcyclic := fun _ c hc ↦
      hT.isAcyclic (c.map (SimpleGraph.Hom.ofLE hFT)) (hc.map Function.injective_id)
    have hex_edge : ∃ x y : U, F.Adj x y := by
      induction e₁ using Sym2.ind with
      | _ x y => exact ⟨x, y, SimpleGraph.mem_edgeFinset.mp he₁T, hα₁⟩
    obtain ⟨x₀, y₀, hxy₀⟩ := hex_edge
    let C : F.ConnectedComponent := F.connectedComponentMk x₀
    have hxC : x₀ ∈ C := rfl
    have hyC : y₀ ∈ C := C.mem_supp_of_adj_mem_supp hxC hxy₀
    have hnt : Nontrivial C := ⟨⟨⟨x₀, hxC⟩, ⟨y₀, hyC⟩, fun h ↦
      F.ne_of_adj hxy₀ (congrArg Subtype.val h)⟩⟩
    have hC_acyc : C.toSimpleGraph.IsAcyclic := fun _ c hc ↦
      hF_acyc (c.map C.toSimpleGraph_hom) (hc.map Subtype.val_injective)
    have hC_tree : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, hC_acyc⟩
    obtain ⟨v, hv_deg⟩ := hC_tree.exists_vert_degree_one_of_nontrivial
    obtain ⟨w, hvw_C, hw_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv_deg
    have hvw_F : F.Adj v.1 w.1 := hvw_C
    have hvw_T : s(v.1, w.1) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvw_F.1
    have hsum_v : ∑ e ∈ T.edgeFinset, (if v.1 ∈ e then α e else 0) = α s(v.1, w.1) := by
      rw [Finset.sum_eq_single s(v.1, w.1)]
      · simp
      · intro e heT he_ne
        by_cases hve : v.1 ∈ e
        · rw [ite_eq_left hve]
          by_contra hαe
          induction e using Sym2.ind with
          | _ a b =>
            have habT : T.Adj a b := SimpleGraph.mem_edgeFinset.mp heT
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · have hbC : b ∈ C := C.mem_supp_of_adj_mem_supp v.2 ⟨habT, hαe⟩
              have hbw : b = w.1 := congrArg Subtype.val (hw_uniq ⟨b, hbC⟩ ⟨habT, hαe⟩)
              exact he_ne (by rw [hbw])
            · have haC : a ∈ C := C.mem_supp_of_adj_mem_supp v.2 ⟨habT.symm, by rwa [Sym2.eq_swap]⟩
              have haw : a = w.1 :=
                congrArg Subtype.val (hw_uniq ⟨a, haC⟩ ⟨habT.symm, by rwa [Sym2.eq_swap]⟩)
              exact he_ne (by rw [Sym2.eq_swap, haw])
        · simp [hve]
      · intro hnot; exact absurd hvw_T hnot
    exact hvw_F.2 (hsum_v.symm.trans (hαT v.1))
  intro e he
  rcases Finset.mem_insert.mp he with rfl | heT
  · exact hα₀
  · exact hT_zero e heT

/-- A 3-vertex set `{u, w, v}` with `w ~ u`, `w ~ v`, `u ≠ v`, and `¬ u ~ v` is an induced path. -/
theorem isInducedPath_triple_middle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w u v : V} (hwu : G.Adj w u) (hwv : G.Adj w v) (huv_ne : u ≠ v) (hnot : ¬ G.Adj u v) :
    IsInducedPath G ({u, w, v} : Finset V) := by
  have h1 : IsInducedPath G ({w, u} : Finset V) := isInducedPath_pair hwu
  have h2 : IsInducedPath G ({w, v} : Finset V) := isInducedPath_pair hwv
  have hext : ∀ {a : V}, G.Adj w a → IsPathExtremity G ({w, a} : Finset V) w := by
    intro a _
    rw [isPathExtremity_iff]
    refine ⟨Finset.mem_insert_self w _, fun x hx y hy hwx hwy ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl
    · exact absurd hwx (G.loopless.irrefl _)
    · rcases hy with rfl | rfl
      · exact absurd hwy (G.loopless.irrefl _)
      · rfl
  have hU : ({u, w, v} : Finset V) = ({w, u} : Finset V) ∪ {w, v} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
  rw [hU]
  refine (isInducedPath_union_of_common_extremity h1 h2 (hext hwu) (hext hwv) ?_).1
  intro x hx hxw y hy hyw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hxu : x = u := hx.resolve_left hxw
  have hyv : y = v := hy.resolve_left hyw
  subst hxu; subst hyv
  exact ⟨huv_ne, hnot⟩

end Papers.arxiv_2512_08554
