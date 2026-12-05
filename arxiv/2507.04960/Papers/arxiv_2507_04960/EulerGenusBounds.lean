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

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2507_04960.EulerGenus

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Euler Edge Bounds, Planar 5-Degeneracy, 6-Colorability, and `K_{3,3}` Non-Planarity

This module establishes the classical Euler edge bounds for graphs of Euler genus at most `g`
(`hasEulerGenusLe_edge_bound`, `hasEulerGenusLe_triangleFree_edge_bound`), planar 5-degeneracy
(`planar_exists_degree_le_five`, `planar_five_degenerate_orientation`), planar 6-colorability
(`planar_colorable_six`), `K_{3,3}` non-planarity (`not_planar_K33`), the planar 3-vertex
common-neighbor bound (`planar_common_neighbors_three_le_two`), and concrete flag-map witnesses
for `K_4` on `S²` and `K_{3,3}` on `ℝP²`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_04960

open SimpleGraph CombinatorialMap

universe u

private theorem perm_sameCycle_iff_nat {α : Type*} [Finite α] {f : Equiv.Perm α} {x y : α} :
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

/-! ### 4. Euler Edge Bounds, 5-Degeneracy, 6-Colorability, and `K_{3,3}` Non-Planarity -/

section EulerBounds

/-- Sum of face degrees equals `2 * edgeCount`. -/
theorem flagMap_sum_faceDegree (M : FlagMap.{u}) :
    ∑ f : M.Face, M.faceDegree f = 2 * M.edgeCount := by
  have h1 : ∑ f : M.Face, (Finset.univ.filter fun x : M.Fl => M.faceOf x = f).card =
      Fintype.card M.Fl := by
    rw [← Finset.card_univ]
    have hbi : (Finset.univ : Finset M.Fl) = Finset.univ.biUnion
        (fun f : M.Face => Finset.univ.filter fun x : M.Fl => M.faceOf x = f) := by
      ext x; simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset M.Face)
        (fun f => Finset.univ.filter fun x : M.Fl => M.faceOf x = f) := by
      intro f₁ _ f₂ _ hne
      simp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_rhs => rw [hbi, Finset.card_biUnion hdisj]
  have h2 : ∑ f : M.Face, (Finset.univ.filter fun x : M.Fl => M.faceOf x = f).card =
      2 * ∑ f : M.Face, M.faceDegree f := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => M.card_face_fiber f
  have h3 := M.four_mul_edgeCount
  omega

/-- On a connected, loopless, parallel-free flag map `M` with `M.edgeCount ≥ 2`, every face has
degree at least `3` (and at least `4` if `flagUnderlyingGraph M` is triangle-free). -/
private theorem simple_connected_faceDegree_bounds (M : FlagMap.{u})
    (hconn : flagIsConnected M) (hE2 : 2 ≤ M.edgeCount)
    (hloop : ∀ x : M.Fl, M.vertexOf x ≠ M.vertexOf (M.τ₀ x))
    (hpar : ∀ x y : M.Fl, ({M.vertexOf x, M.vertexOf (M.τ₀ x)} : Set M.Vertex) =
      {M.vertexOf y, M.vertexOf (M.τ₀ y)} → M.edgeOf x = M.edgeOf y) :
    (∀ f : M.Face, 3 ≤ M.faceDegree f) ∧
    ((flagUnderlyingGraph M).CliqueFree 3 → ∀ f : M.Face, 4 ≤ M.faceDegree f) := by
  have hge3 : ∀ f : M.Face, 3 ≤ M.faceDegree f := by
    intro f
    obtain ⟨x, rfl⟩ := M.faceOf_surjective f
    have hdeg : M.faceDegree (M.faceOf x) = Function.minimalPeriod M.facePerm x :=
      M.faceDegree_faceOf_eq_minimalPeriod x
    have hpos : 0 < M.faceDegree (M.faceOf x) := M.faceDegree_pos _
    by_contra hlt
    have h12 : M.faceDegree (M.faceOf x) = 1 ∨ M.faceDegree (M.faceOf x) = 2 := by omega
    rcases h12 with h1 | h2
    · -- `faceDegree = 1` ⇒ `M.facePerm x = x` ⇒ `M.τ₁ (M.τ₀ x) = x` ⇒ loop!
      have hfix : M.facePerm x = x := by
        have hper : (M.facePerm^[Function.minimalPeriod M.facePerm x]) x = x :=
          Function.iterate_minimalPeriod
        rw [← hdeg, h1] at hper; exact hper
      exact hloop x (by rw [← M.vertexOf_τ₁ (M.τ₀ x)]; exact congrArg M.vertexOf hfix |>.symm)
    · -- `faceDegree = 2` ⇒ `y = M.facePerm x` has same endpoints as `x` ⇒ `edgeOf y = edgeOf x` ⇒
      -- isolated `K₂` component ⇒ `edgeCount = 1`, contradicting `2 ≤ M.edgeCount`!
      set y := M.facePerm x
      have hy2 : M.facePerm y = x := by
        have hper : (M.facePerm^[Function.minimalPeriod M.facePerm x]) x = x :=
          Function.iterate_minimalPeriod
        rw [← hdeg, h2] at hper; exact hper
      have hv1 : M.vertexOf y = M.vertexOf (M.τ₀ x) := M.vertexOf_τ₁ (M.τ₀ x)
      have hv2 : M.vertexOf (M.τ₀ y) = M.vertexOf x := by
        rw [← M.vertexOf_τ₁ (M.τ₀ y)]; exact congrArg M.vertexOf hy2
      have hed : M.edgeOf x = M.edgeOf y := hpar x y (by rw [hv1, hv2, Set.pair_comm])
      have hy_ne_x : y ≠ x := fun h =>
        hloop x (by rw [← M.vertexOf_τ₁ (M.τ₀ x)]; exact (congrArg M.vertexOf h).symm)
      have hy_ne_0x : y ≠ M.τ₀ x := fun h => M.not_sameCycle_facePerm_τ₀ x ⟨1, by simpa [y] using h⟩
      have hy_ne_2x : y ≠ M.τ₂ x := fun h =>
        hloop x ((M.vertexOf_τ₂ x).symm.trans (h ▸ hv1))
      have hy_eq : y = M.τ₀ (M.τ₂ x) := by
        rcases M.edgeOf_eq_edgeOf_iff.mp hed with h | h | h | h
        · exact absurd h hy_ne_x
        · exact absurd h hy_ne_0x
        · exact absurd h hy_ne_2x
        · exact h
      -- Hence `M.τ₁ (M.τ₀ x) = M.τ₂ (M.τ₀ x)` and `M.τ₁ x = M.τ₂ x`!
      have hτ₁0 : M.τ₁ (M.τ₀ x) = M.τ₀ (M.τ₂ x) := hy_eq
      have hτ₁x : M.τ₁ x = M.τ₂ x := by
        have h := congrArg M.τ₁ hy2
        rw [hy_eq] at h
        change M.τ₁ (M.τ₁ (M.τ₀ (M.τ₀ (M.τ₂ x)))) = M.τ₁ x at h
        rw [M.τ₁_apply_apply, M.τ₀_apply_apply] at h; exact h.symm
      -- Clean forward induction on `Walk x z`:
      have hall' : ∀ z : M.Fl, M.edgeOf z = M.edgeOf x := by
        intro z
        suffices hfwd : ∀ {u v : M.Fl} (q : (flagGraph M).Walk u v),
            M.edgeOf u = M.edgeOf x → M.edgeOf v = M.edgeOf x from
          hfwd (((flagIsConnected_iff M).mp hconn).2 x z).some rfl
        intro u v q
        induction q with
        | nil => exact id
        | @cons u₁ u₂ u₃ h12 _ ih =>
          intro hu₁
          refine ih ?_
          rcases (flagGraph_adj M).mp h12 with rfl | rfl | rfl
          · rwa [M.edgeOf_τ₀]
          · rcases M.edgeOf_eq_edgeOf_iff.mp hu₁.symm with rfl | rfl | rfl | rfl
            · rw [hτ₁x, M.edgeOf_τ₂]
            · rw [hτ₁0, M.edgeOf_τ₀, M.edgeOf_τ₂]
            · rw [← hτ₁x, M.τ₁_apply_apply]
            · rw [← hτ₁0, M.τ₁_apply_apply, M.edgeOf_τ₀]
          · rwa [M.edgeOf_τ₂]
      have hcard : Fintype.card M.Fl = 4 := by
        have hfib := M.card_edge_fiber (M.edgeOf x)
        rw [show (Finset.univ.filter fun z : M.Fl => M.edgeOf z = M.edgeOf x) = Finset.univ by
          ext z; simp [hall' z], Finset.card_univ] at hfib
        exact hfib
      have := M.four_mul_edgeCount
      omega
  refine ⟨hge3, fun htf f => ?_⟩
  have h3 := hge3 f
  by_contra hlt
  have hf3 : M.faceDegree f = 3 := by omega
  obtain ⟨x, rfl⟩ := M.faceOf_surjective f
  set x₁ := M.facePerm x
  set x₂ := M.facePerm x₁
  have hx3 : M.facePerm x₂ = x := by
    have hper : (M.facePerm^[Function.minimalPeriod M.facePerm x]) x = x :=
      Function.iterate_minimalPeriod
    rw [← M.faceDegree_faceOf_eq_minimalPeriod x, hf3] at hper
    exact hper
  set v₀ := M.vertexOf x
  set v₁ := M.vertexOf x₁
  set v₂ := M.vertexOf x₂
  have hv01 : M.vertexOf (M.τ₀ x) = v₁ := (M.vertexOf_τ₁ (M.τ₀ x)).symm
  have hv12 : M.vertexOf (M.τ₀ x₁) = v₂ := (M.vertexOf_τ₁ (M.τ₀ x₁)).symm
  have hv20 : M.vertexOf (M.τ₀ x₂) = v₀ := by
    rw [← M.vertexOf_τ₁ (M.τ₀ x₂)]; exact congrArg M.vertexOf hx3
  have ha01 : (flagUnderlyingGraph M).Adj v₀ v₁ :=
    (flagUnderlyingGraph_adj M).mpr ⟨hv01 ▸ hloop x, x, rfl, hv01⟩
  have ha12 : (flagUnderlyingGraph M).Adj v₁ v₂ :=
    (flagUnderlyingGraph_adj M).mpr ⟨hv12 ▸ hloop x₁, x₁, rfl, hv12⟩
  have ha20 : (flagUnderlyingGraph M).Adj v₂ v₀ :=
    (flagUnderlyingGraph_adj M).mpr ⟨hv20 ▸ hloop x₂, x₂, rfl, hv20⟩
  have hclq : (flagUnderlyingGraph M).IsNClique 3 {v₀, v₁, v₂} := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact ha01
      · exact ha20.symm
      · exact ha01.symm
      · exact absurd rfl hne
      · exact ha12
      · exact ha20
      · exact ha12.symm
      · exact absurd rfl hne
    · rw [Finset.card_insert_of_notMem (by simp [ha01.ne, ha20.ne.symm]),
        Finset.card_insert_of_notMem (by simp [ha12.ne]), Finset.card_singleton]
  exact htf {v₀, v₁, v₂} hclq

private theorem flagRestrictComponents_sum_edgeCount (M : FlagMap.{u})
    [Fintype (flagGraph M).ConnectedComponent] :
    ∑ c : (flagGraph M).ConnectedComponent, (flagRestrictComponents M {c}).edgeCount =
      M.edgeCount := by
  classical
  have h4 : 4 * ∑ c : (flagGraph M).ConnectedComponent,
      (flagRestrictComponents M {c}).edgeCount = 4 * M.edgeCount := by
    rw [Finset.mul_sum, M.four_mul_edgeCount]
    have hbi : (Finset.univ : Finset M.Fl) = Finset.univ.biUnion
        (fun c => Finset.univ.filter fun x : M.Fl => (flagGraph M).connectedComponentMk x = c) := by
      ext x; simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (flagGraph M).ConnectedComponent)
        (fun c => Finset.univ.filter fun x : M.Fl => (flagGraph M).connectedComponentMk x = c) := by
      intro c₁ _ c₂ _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_univ, hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [(flagRestrictComponents M {c}).four_mul_edgeCount]
    have heq : Fintype.card (flagRestrictComponents M {c}).Fl =
        Fintype.card {x : M.Fl // (flagGraph M).connectedComponentMk x ∈ ({c} : Finset _)} :=
      Fintype.card_congr (Equiv.refl _)
    rw [heq, Fintype.card_subtype]
    congr 1; ext x; simp
  omega

private theorem flagRestrictComponents_sum_vertexCount (M : FlagMap.{u})
    [Fintype (flagGraph M).ConnectedComponent] :
    ∑ c : (flagGraph M).ConnectedComponent, (flagRestrictComponents M {c}).vertexCount =
      M.vertexCount := by
  classical
  have hcard : ∀ c : (flagGraph M).ConnectedComponent,
      (flagRestrictComponents M {c}).vertexCount =
        (Finset.univ.filter fun v : M.Vertex =>
          ∃ x : M.Fl, (flagGraph M).connectedComponentMk x = c ∧ M.vertexOf x = v).card := by
    intro c
    rw [FlagMap.vertexCount_def, Fintype.card_congr (flagRestrictComponentsVertexEquiv M {c}),
      Fintype.card_subtype]
    congr 1; ext v; simp
  have hbi : (Finset.univ : Finset M.Vertex) = Finset.univ.biUnion
      (fun c => Finset.univ.filter fun v : M.Vertex =>
        ∃ x : M.Fl, (flagGraph M).connectedComponentMk x = c ∧ M.vertexOf x = v) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    obtain ⟨x, rfl⟩ := M.vertexOf_surjective v; exact ⟨_, x, rfl, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (flagGraph M).ConnectedComponent)
      (fun c => Finset.univ.filter fun v : M.Vertex =>
        ∃ x : M.Fl, (flagGraph M).connectedComponentMk x = c ∧ M.vertexOf x = v) := by
    intro c₁ _ c₂ _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨x₁, hc1, hv1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨x₂, hc2, hv2⟩ := (Finset.mem_filter.mp h2).2
    exact hne (hc1.symm.trans ((ConnectedComponent.eq.mpr
      (flagGraph_reachable_of_vertexOf_eq M (hv1.trans hv2.symm))).trans hc2))
  rw [FlagMap.vertexCount_def, ← Finset.card_univ, hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun c _ => hcard c

private theorem flagRestrictComponents_singleton_isConnected (M : FlagMap.{u})
    (c : (flagGraph M).ConnectedComponent) :
    flagIsConnected (flagRestrictComponents M {c}) := by
  let Mc := flagRestrictComponents M {c}
  rw [flagIsConnected_iff]
  obtain ⟨x₀, hx₀⟩ := c.exists_rep
  have hne : Nonempty Mc.Fl := ⟨⟨x₀, Finset.mem_singleton.mpr hx₀⟩⟩
  have hcc : flagComponentCount Mc = 1 := by
    rw [flagRestrictComponents_componentCount, Finset.card_singleton]
  refine ⟨hne, ⟨fun a b => ?_⟩⟩
  have : Fintype (flagGraph Mc).ConnectedComponent := Fintype.ofFinite _
  have hcard1 : Fintype.card (flagGraph Mc).ConnectedComponent = 1 := by
    rwa [flagComponentCount_eq, Nat.card_eq_fintype_card] at hcc
  exact ConnectedComponent.exact
    ((Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)).elim _ _)

/-- **Euler edge bound for graphs of Euler genus `≤ g`**: for any graph `G` on `|V| ≥ 3` vertices
with `HasEulerGenusLe G g`, `G.edgeFinset.card + 6 ≤ 3 * Fintype.card V + 3 * g`. -/
theorem hasEulerGenusLe_edge_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : ℕ}
    (hV3 : 3 ≤ Fintype.card V) (hG : HasEulerGenusLe G g) :
    G.edgeFinset.card + 6 ≤ 3 * Fintype.card V + 3 * g := by
  classical
  obtain ⟨M, ι, hdef, hloop, hpar, _, hedge⟩ := exists_simple_flagMap_of_hasEulerGenusLe hG
  have : Fintype (flagGraph M).ConnectedComponent := Fintype.ofFinite _
  have hV_M : M.vertexCount ≤ Fintype.card V := by
    rw [FlagMap.vertexCount_def, ← Fintype.card_congr ι]
    exact Fintype.card_subtype_le _
  have hsum_def : ∑ c : (flagGraph M).ConnectedComponent,
      flagEulerDefect (flagRestrictComponents M {c}) = flagEulerDefect M := by
    rw [← flagRestrictComponents_eulerDefect_eq_sum M Finset.univ,
      flagRestrictComponents_univ_eulerDefect]
  have hsum_E := flagRestrictComponents_sum_edgeCount M
  have hsum_V := flagRestrictComponents_sum_vertexCount M
  by_cases hbig : ∃ c : (flagGraph M).ConnectedComponent,
      2 ≤ (flagRestrictComponents M {c}).edgeCount
  · have hcomp_bound : ∀ c : (flagGraph M).ConnectedComponent,
        let Mc := flagRestrictComponents M {c}
        (2 ≤ Mc.edgeCount →
          (Mc.edgeCount : ℤ) + 6 ≤ 3 * (Mc.vertexCount : ℤ) + 3 * flagEulerDefect Mc) ∧
        (Mc.edgeCount : ℤ) ≤ 3 * (Mc.vertexCount : ℤ) + 3 * flagEulerDefect Mc := by
      intro c
      let Mc := flagRestrictComponents M {c}
      have hd0 : 0 ≤ flagEulerDefect Mc := flagEulerDefect_nonneg Mc
      have hconn_c : flagIsConnected Mc := flagRestrictComponents_singleton_isConnected M c
      have hloop_c : ∀ x : Mc.Fl, Mc.vertexOf x ≠ Mc.vertexOf (Mc.τ₀ x) := fun x h => by
        have hEq := congrArg (fun v => (flagRestrictComponentsVertexEquiv M {c} v).1) h
        have hτ : (Mc.τ₀ x).1 = M.τ₀ x.1 := rfl
        rw [flagRestrictComponentsVertexEquiv_vertexOf,
          flagRestrictComponentsVertexEquiv_vertexOf, hτ] at hEq
        exact hloop x.1 hEq
      have hpar_c : ∀ x y : Mc.Fl, ({Mc.vertexOf x, Mc.vertexOf (Mc.τ₀ x)} : Set Mc.Vertex) =
          {Mc.vertexOf y, Mc.vertexOf (Mc.τ₀ y)} → Mc.edgeOf x = Mc.edgeOf y := by
        intro x y hp
        have hpairM : ({M.vertexOf x.1, M.vertexOf (M.τ₀ x.1)} : Set M.Vertex) =
            {M.vertexOf y.1, M.vertexOf (M.τ₀ y.1)} := by
          have h := congrArg (Set.image (fun v => (flagRestrictComponentsVertexEquiv M {c} v).1)) hp
          rw [Set.image_pair, Set.image_pair,
            flagRestrictComponentsVertexEquiv_vertexOf,
            flagRestrictComponentsVertexEquiv_vertexOf,
            flagRestrictComponentsVertexEquiv_vertexOf,
            flagRestrictComponentsVertexEquiv_vertexOf] at h
          exact h
        have heM := hpar x.1 y.1 hpairM
        rw [Mc.edgeOf_eq_edgeOf_iff]
        rcases M.edgeOf_eq_edgeOf_iff.mp heM with h | h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
      have hge2 : 2 ≤ Mc.edgeCount →
          (Mc.edgeCount : ℤ) + 6 ≤ 3 * (Mc.vertexCount : ℤ) + 3 * flagEulerDefect Mc := by
        intro hE2
        have hF3 : 3 * Mc.faceCount ≤ 2 * Mc.edgeCount := by
          calc
            3 * Mc.faceCount = ∑ _f : Mc.Face, 3 := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Mc.faceCount_def]
            _ ≤ ∑ f : Mc.Face, Mc.faceDegree f :=
              Finset.sum_le_sum fun f _ =>
                (simple_connected_faceDegree_bounds Mc hconn_c hE2 hloop_c hpar_c).1 f
            _ = 2 * Mc.edgeCount := flagMap_sum_faceDegree Mc
        have hdef_c : flagEulerDefect Mc =
          2 - ((Mc.vertexCount : ℤ) - Mc.edgeCount + Mc.faceCount) := by
          rw [flagEulerDefect_eq, flagEulerChar_eq,
            flagComponentCount_eq_one_of_isConnected hconn_c]
          norm_num
        omega
      refine ⟨hge2, ?_⟩
      change (Mc.edgeCount : ℤ) ≤ 3 * (Mc.vertexCount : ℤ) + 3 * flagEulerDefect Mc
      by_cases hE2 : 2 ≤ Mc.edgeCount
      · have := hge2 hE2; omega
      · obtain ⟨x₀, hx₀⟩ := c.exists_rep
        have hVpos : 1 ≤ Mc.vertexCount := by
          rw [FlagMap.vertexCount_def]
          exact Fintype.card_pos_iff.mpr ⟨Mc.vertexOf ⟨x₀, Finset.mem_singleton.mpr hx₀⟩⟩
        omega
    obtain ⟨c₀, hc₀⟩ := hbig
    have hsplit_E := Finset.add_sum_erase
      (s := (Finset.univ : Finset (flagGraph M).ConnectedComponent))
      (f := fun c => ((flagRestrictComponents M {c}).edgeCount : ℤ)) (a := c₀) (Finset.mem_univ c₀)
    have hsplit_rhs := Finset.add_sum_erase
      (s := (Finset.univ : Finset (flagGraph M).ConnectedComponent))
      (f := fun c => 3 * ((flagRestrictComponents M {c}).vertexCount : ℤ) +
        3 * flagEulerDefect (flagRestrictComponents M {c})) (a := c₀) (Finset.mem_univ c₀)
    have hrest : ∑ c ∈ Finset.univ.erase c₀, ((flagRestrictComponents M {c}).edgeCount : ℤ) ≤
        ∑ c ∈ Finset.univ.erase c₀, (3 * ((flagRestrictComponents M {c}).vertexCount : ℤ) +
          3 * flagEulerDefect (flagRestrictComponents M {c})) :=
      Finset.sum_le_sum fun c _ => (hcomp_bound c).2
    have h0 := (hcomp_bound c₀).1 hc₀
    have htot : (M.edgeCount : ℤ) + 6 ≤ 3 * (M.vertexCount : ℤ) + 3 * flagEulerDefect M := by
      have hE' : ∑ c : (flagGraph M).ConnectedComponent,
          ((flagRestrictComponents M {c}).edgeCount : ℤ) = (M.edgeCount : ℤ) := by
        exact_mod_cast hsum_E
      have hR' : ∑ c : (flagGraph M).ConnectedComponent,
          (3 * ((flagRestrictComponents M {c}).vertexCount : ℤ) +
            3 * flagEulerDefect (flagRestrictComponents M {c})) =
          3 * (M.vertexCount : ℤ) + 3 * flagEulerDefect M := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_def]
        have hV' : ∑ c : (flagGraph M).ConnectedComponent,
            ((flagRestrictComponents M {c}).vertexCount : ℤ) = (M.vertexCount : ℤ) := by
          exact_mod_cast hsum_V
        rw [hV']
      linarith
    omega
  · push Not at hbig
    have h2E_le_V : 2 * M.edgeCount ≤ M.vertexCount := by
      rw [← hsum_E, ← hsum_V, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      have hE1 : (flagRestrictComponents M {c}).edgeCount ≤ 1 := by have := hbig c; omega
      obtain ⟨x₀, hx₀⟩ := c.exists_rep
      let Mc := flagRestrictComponents M {c}
      let a : Mc.Fl := ⟨x₀, Finset.mem_singleton.mpr hx₀⟩
      have hne : Mc.vertexOf a ≠ Mc.vertexOf (Mc.τ₀ a) := fun h => by
        have hEq := congrArg (fun v => (flagRestrictComponentsVertexEquiv M {c} v).1) h
        have hτ : (Mc.τ₀ a).1 = M.τ₀ x₀ := rfl
        rw [flagRestrictComponentsVertexEquiv_vertexOf,
          flagRestrictComponentsVertexEquiv_vertexOf, hτ] at hEq
        exact hloop x₀ hEq
      have hV2 : 2 ≤ Mc.vertexCount := by
        rw [FlagMap.vertexCount_def]
        have := Finset.card_le_card
          (Finset.subset_univ ({Mc.vertexOf a, Mc.vertexOf (Mc.τ₀ a)} : Finset Mc.Vertex))
        rw [Finset.card_pair hne, Finset.card_univ] at this
        exact this
      change 2 * Mc.edgeCount ≤ Mc.vertexCount
      have hE1' : Mc.edgeCount ≤ 1 := hE1
      omega
    omega

/-- Unconditional Euler edge bound `G.edgeFinset.card ≤ 3 * Fintype.card V + 3 * g`. -/
theorem hasEulerGenusLe_edge_bound_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : ℕ} (hG : HasEulerGenusLe G g) :
    G.edgeFinset.card ≤ 3 * Fintype.card V + 3 * g := by
  classical
  by_cases hV3 : 3 ≤ Fintype.card V
  · have := hasEulerGenusLe_edge_bound hV3 hG; omega
  · have hle : G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
      have h2 := G.sum_degrees_eq_twice_card_edges
      have hdeg : ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V :=
        Finset.sum_le_sum fun v _ => le_of_lt (G.degree_lt_card_verts v)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hdeg
      omega
    have hV2 : Fintype.card V ≤ 2 := by omega
    nlinarith

/-- **Triangle-free Euler edge bound**: for any triangle-free graph `G` on `|V| ≥ 3` vertices
with `HasEulerGenusLe G g`, `G.edgeFinset.card + 4 ≤ 2 * Fintype.card V + 2 * g`. -/
theorem hasEulerGenusLe_triangleFree_edge_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : ℕ}
    (hV3 : 3 ≤ Fintype.card V) (htf : G.CliqueFree 3) (hG : HasEulerGenusLe G g) :
    G.edgeFinset.card + 4 ≤ 2 * Fintype.card V + 2 * g := by
  classical
  obtain ⟨M, ι, hdef, hloop, hpar, hadj, hedge⟩ := exists_simple_flagMap_of_hasEulerGenusLe hG
  have : Fintype (flagGraph M).ConnectedComponent := Fintype.ofFinite _
  have hV_M : M.vertexCount ≤ Fintype.card V := by
    rw [FlagMap.vertexCount_def, ← Fintype.card_congr ι]
    exact Fintype.card_subtype_le _
  have hMtf : (flagUnderlyingGraph M).CliqueFree 3 := by
    intro s hs
    have himg : G.IsNClique 3 (s.image (fun v => (ι.symm v).1)) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hne
        obtain ⟨va, hva, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨vb, hvb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        have hne_v : va ≠ vb := fun h => hne (by rw [h])
        have hMadj : (flagUnderlyingGraph M).Adj va vb := hs.1 hva hvb hne_v
        exact (hadj (ι.symm va).1 (ι.symm vb).1 (ι.symm va).2 (ι.symm vb).2).mpr
          (by simpa using hMadj)
      · rw [Finset.card_image_of_injective _ (fun a b h => ι.symm.injective (Subtype.ext h)), hs.2]
    exact htf _ himg
  have hsum_def : ∑ c : (flagGraph M).ConnectedComponent,
      flagEulerDefect (flagRestrictComponents M {c}) = flagEulerDefect M := by
    rw [← flagRestrictComponents_eulerDefect_eq_sum M Finset.univ,
      flagRestrictComponents_univ_eulerDefect]
  have hsum_E := flagRestrictComponents_sum_edgeCount M
  have hsum_V := flagRestrictComponents_sum_vertexCount M
  by_cases hbig : ∃ c : (flagGraph M).ConnectedComponent,
      2 ≤ (flagRestrictComponents M {c}).edgeCount
  · have hcomp_bound : ∀ c : (flagGraph M).ConnectedComponent,
        let Mc := flagRestrictComponents M {c}
        (2 ≤ Mc.edgeCount →
          (Mc.edgeCount : ℤ) + 4 ≤ 2 * (Mc.vertexCount : ℤ) + 2 * flagEulerDefect Mc) ∧
        (Mc.edgeCount : ℤ) ≤ 2 * (Mc.vertexCount : ℤ) + 2 * flagEulerDefect Mc := by
      intro c
      let Mc := flagRestrictComponents M {c}
      have hd0 : 0 ≤ flagEulerDefect Mc := flagEulerDefect_nonneg Mc
      have hconn_c : flagIsConnected Mc := flagRestrictComponents_singleton_isConnected M c
      have hloop_c : ∀ x : Mc.Fl, Mc.vertexOf x ≠ Mc.vertexOf (Mc.τ₀ x) := fun x h => by
        have hEq := congrArg (fun v => (flagRestrictComponentsVertexEquiv M {c} v).1) h
        have hτ : (Mc.τ₀ x).1 = M.τ₀ x.1 := rfl
        rw [flagRestrictComponentsVertexEquiv_vertexOf,
          flagRestrictComponentsVertexEquiv_vertexOf, hτ] at hEq
        exact hloop x.1 hEq
      have hpar_c : ∀ x y : Mc.Fl, ({Mc.vertexOf x, Mc.vertexOf (Mc.τ₀ x)} : Set Mc.Vertex) =
          {Mc.vertexOf y, Mc.vertexOf (Mc.τ₀ y)} → Mc.edgeOf x = Mc.edgeOf y := by
        intro x y hp
        have hpairM : ({M.vertexOf x.1, M.vertexOf (M.τ₀ x.1)} : Set M.Vertex) =
            {M.vertexOf y.1, M.vertexOf (M.τ₀ y.1)} := by
          have h := congrArg (Set.image (fun v => (flagRestrictComponentsVertexEquiv M {c} v).1)) hp
          rw [Set.image_pair, Set.image_pair,
            flagRestrictComponentsVertexEquiv_vertexOf,
            flagRestrictComponentsVertexEquiv_vertexOf,
            flagRestrictComponentsVertexEquiv_vertexOf,
            flagRestrictComponentsVertexEquiv_vertexOf] at h
          exact h
        rw [Mc.edgeOf_eq_edgeOf_iff]
        rcases M.edgeOf_eq_edgeOf_iff.mp (hpar x.1 y.1 hpairM) with h | h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
      have hMctf : (flagUnderlyingGraph Mc).CliqueFree 3 := by
        intro s hs
        let eV := flagRestrictComponentsVertexEquiv M {c}
        have himg : (flagUnderlyingGraph M).IsNClique 3 (s.image (fun v => (eV v).1)) := by
          refine ⟨?_, ?_⟩
          · intro a ha b hb hne
            obtain ⟨va, hva, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
            obtain ⟨vb, hvb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
            obtain ⟨_, x, hxa, hxb⟩ :=
              (flagUnderlyingGraph_adj Mc).mp (hs.1 hva hvb (fun h => hne (by rw [h])))
            rw [flagUnderlyingGraph_adj]
            refine ⟨hne, x.1, ?_, ?_⟩
            · rw [← hxa]; exact (flagRestrictComponentsVertexEquiv_vertexOf M {c} x).symm
            · have hτ : (Mc.τ₀ x).1 = M.τ₀ x.1 := rfl
              rw [← hxb, ← hτ]; exact (flagRestrictComponentsVertexEquiv_vertexOf M {c} _).symm
          · rw [Finset.card_image_of_injective _ (fun a b h => eV.injective (Subtype.ext h)), hs.2]
        exact hMtf _ himg
      have hge2 : 2 ≤ Mc.edgeCount →
          (Mc.edgeCount : ℤ) + 4 ≤ 2 * (Mc.vertexCount : ℤ) + 2 * flagEulerDefect Mc := by
        intro hE2
        have hF4 : 4 * Mc.faceCount ≤ 2 * Mc.edgeCount := by
          calc
            4 * Mc.faceCount = ∑ _f : Mc.Face, 4 := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Mc.faceCount_def]
            _ ≤ ∑ f : Mc.Face, Mc.faceDegree f :=
              Finset.sum_le_sum fun f _ =>
                (simple_connected_faceDegree_bounds Mc hconn_c hE2 hloop_c hpar_c).2 hMctf f
            _ = 2 * Mc.edgeCount := flagMap_sum_faceDegree Mc
        have hdef_c : flagEulerDefect Mc =
          2 - ((Mc.vertexCount : ℤ) - Mc.edgeCount + Mc.faceCount) := by
          rw [flagEulerDefect_eq, flagEulerChar_eq,
            flagComponentCount_eq_one_of_isConnected hconn_c]
          norm_num
        omega
      refine ⟨hge2, ?_⟩
      change (Mc.edgeCount : ℤ) ≤ 2 * (Mc.vertexCount : ℤ) + 2 * flagEulerDefect Mc
      by_cases hE2 : 2 ≤ Mc.edgeCount
      · have := hge2 hE2; omega
      · obtain ⟨x₀, hx₀⟩ := c.exists_rep
        have hVpos : 1 ≤ Mc.vertexCount := by
          rw [FlagMap.vertexCount_def]
          exact Fintype.card_pos_iff.mpr ⟨Mc.vertexOf ⟨x₀, Finset.mem_singleton.mpr hx₀⟩⟩
        omega
    obtain ⟨c₀, hc₀⟩ := hbig
    have hsplit_E := Finset.add_sum_erase
      (s := (Finset.univ : Finset (flagGraph M).ConnectedComponent))
      (f := fun c => ((flagRestrictComponents M {c}).edgeCount : ℤ)) (a := c₀) (Finset.mem_univ c₀)
    have hsplit_rhs := Finset.add_sum_erase
      (s := (Finset.univ : Finset (flagGraph M).ConnectedComponent))
      (f := fun c => 2 * ((flagRestrictComponents M {c}).vertexCount : ℤ) +
        2 * flagEulerDefect (flagRestrictComponents M {c})) (a := c₀) (Finset.mem_univ c₀)
    have hrest : ∑ c ∈ Finset.univ.erase c₀, ((flagRestrictComponents M {c}).edgeCount : ℤ) ≤
        ∑ c ∈ Finset.univ.erase c₀, (2 * ((flagRestrictComponents M {c}).vertexCount : ℤ) +
          2 * flagEulerDefect (flagRestrictComponents M {c})) :=
      Finset.sum_le_sum fun c _ => (hcomp_bound c).2
    have h0 := (hcomp_bound c₀).1 hc₀
    have htot : (M.edgeCount : ℤ) + 4 ≤ 2 * (M.vertexCount : ℤ) + 2 * flagEulerDefect M := by
      have hE' : ∑ c : (flagGraph M).ConnectedComponent,
          ((flagRestrictComponents M {c}).edgeCount : ℤ) = (M.edgeCount : ℤ) := by
            exact_mod_cast hsum_E
      have hR' : ∑ c : (flagGraph M).ConnectedComponent,
          (2 * ((flagRestrictComponents M {c}).vertexCount : ℤ) +
            2 * flagEulerDefect (flagRestrictComponents M {c})) =
          2 * (M.vertexCount : ℤ) + 2 * flagEulerDefect M := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_def]
        have hV' : ∑ c : (flagGraph M).ConnectedComponent,
            ((flagRestrictComponents M {c}).vertexCount : ℤ) = (M.vertexCount : ℤ) := by
          exact_mod_cast hsum_V
        rw [hV']
      linarith
    omega
  · push Not at hbig
    have h2E_le_V : 2 * M.edgeCount ≤ M.vertexCount := by
      rw [← hsum_E, ← hsum_V, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      have hE1 : (flagRestrictComponents M {c}).edgeCount ≤ 1 := by have := hbig c; omega
      obtain ⟨x₀, hx₀⟩ := c.exists_rep
      let Mc := flagRestrictComponents M {c}
      let a : Mc.Fl := ⟨x₀, Finset.mem_singleton.mpr hx₀⟩
      have hne : Mc.vertexOf a ≠ Mc.vertexOf (Mc.τ₀ a) := fun h => by
        have hEq := congrArg (fun v => (flagRestrictComponentsVertexEquiv M {c} v).1) h
        have hτ : (Mc.τ₀ a).1 = M.τ₀ x₀ := rfl
        rw [flagRestrictComponentsVertexEquiv_vertexOf,
          flagRestrictComponentsVertexEquiv_vertexOf, hτ] at hEq
        exact hloop x₀ hEq
      have hV2 : 2 ≤ Mc.vertexCount := by
        rw [FlagMap.vertexCount_def]
        have := Finset.card_le_card (Finset.subset_univ ({Mc.vertexOf a,
          Mc.vertexOf (Mc.τ₀ a)} : Finset Mc.Vertex))
        rw [Finset.card_pair hne, Finset.card_univ] at this
        exact this
      change 2 * Mc.edgeCount ≤ Mc.vertexCount
      have hE1' : Mc.edgeCount ≤ 1 := hE1
      omega
    omega

/-- Unconditional triangle-free Euler edge bound:
`G.edgeFinset.card ≤ 2 * Fintype.card V + 2 * g`. -/
theorem hasEulerGenusLe_triangleFree_edge_bound_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : ℕ}
    (htf : G.CliqueFree 3) (hG : HasEulerGenusLe G g) :
    G.edgeFinset.card ≤ 2 * Fintype.card V + 2 * g := by
  classical
  by_cases hV3 : 3 ≤ Fintype.card V
  · have := hasEulerGenusLe_triangleFree_edge_bound hV3 htf hG; omega
  · have h2 := G.sum_degrees_eq_twice_card_edges
    have hdeg : ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V :=
      Finset.sum_le_sum fun v _ => le_of_lt (G.degree_lt_card_verts v)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hdeg
    have hV2 : Fintype.card V ≤ 2 := by omega
    nlinarith

/-- Every nonempty planar graph has a vertex of degree at most `5`. -/
theorem planar_exists_degree_le_five {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasEulerGenusLe G 0) :
    ∃ v : V, G.degree v ≤ 5 := by
  classical
  by_cases hV3 : 3 ≤ Fintype.card V
  · by_contra hall
    push Not at hall
    have hsum_ge : 6 * Fintype.card V ≤ ∑ v : V, G.degree v := by
      calc
        6 * Fintype.card V = ∑ _v : V, 6 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ => hall v
    have h2E := G.sum_degrees_eq_twice_card_edges
    have hbound := hasEulerGenusLe_edge_bound hV3 hG
    omega
  · obtain ⟨v⟩ := ‹Nonempty V›
    have := G.degree_lt_card_verts v
    exact ⟨v, by omega⟩

/-- **Planar 5-degeneracy orientation**: every planar graph admits a vertex ordering
`ord : V ≃ Fin (Fintype.card V)` in which every vertex has at most `5` later neighbors. -/
theorem planar_five_degenerate_orientation {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasEulerGenusLe G 0) :
    ∃ ord : V ≃ Fin (Fintype.card V),
      ∀ v : V, ((G.neighborFinset v).filter fun w => ord v < ord w).card ≤ 5 := by
  classical
  suffices h : ∀ n : ℕ, ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
      [DecidableRel H.Adj], Fintype.card U = n → HasEulerGenusLe H 0 →
      ∃ ord : U ≃ Fin n, ∀ v : U, ((H.neighborFinset v).filter fun w => ord v < ord w).card ≤ 5 by
    let e := Fintype.equivFin V
    let Gfin : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let iso : G ≃g Gfin :=
      { toEquiv := e
        map_rel_iff' := by intro a b; change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b; simp }
    obtain ⟨ord', hord'⟩ := h (Fintype.card V) Gfin (Fintype.card_fin _) (hG.of_iso iso)
    refine ⟨e.trans ord', fun v => ?_⟩
    have himg : ((G.neighborFinset v).filter fun w => (e.trans ord') v < (e.trans ord') w).image e =
        (Gfin.neighborFinset (e v)).filter fun w => ord' (e v) < ord' w := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨u, ⟨hvu, hlt⟩, rfl⟩
        exact ⟨by simpa [Gfin] using hvu, hlt⟩
      · rintro ⟨hvw, hlt⟩
        exact ⟨e.symm w, ⟨by simpa [Gfin] using hvw, by simpa using hlt⟩, e.apply_symm_apply w⟩
    rw [← Finset.card_image_of_injective _ e.injective, himg]
    exact hord' (e v)
  intro n
  induction n with
  | zero =>
    intro U _ _ H _ hcard _
    have : IsEmpty U := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty U (Fin 0), fun v => isEmptyElim v⟩
  | succ n ih =>
    intro U _ _ H _ hcard hH
    have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := planar_exists_degree_le_five hH
    let U' := {u : U // u ≠ v₀}
    have hcard' : Fintype.card U' = n := by
      have h1 := Fintype.card_subtype_compl (fun u : U => u = v₀)
      have h2 : Fintype.card {u : U // u = v₀} = 1 := Fintype.card_subtype_eq v₀
      change Fintype.card {u : U // ¬ u = v₀} = n
      omega
    obtain ⟨ord', hord'⟩ := ih (H.induce {u : U | u ≠ v₀}) hcard' (hH.induce {u : U | u ≠ v₀})
    let ord : U ≃ Fin (n + 1) :=
      { toFun := fun u => if hu : u = v₀ then 0 else (ord' ⟨u, hu⟩).succ
        invFun := fun i => Fin.cases v₀ (fun j => (ord'.symm j).1) i
        left_inv := fun u => by
          by_cases hu : u = v₀
          · simp [hu]
          · simp [hu]
        right_inv := fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simp
          · simp only [Fin.cases_succ]
            by_cases h : (ord'.symm j).1 = v₀
            · exact absurd h (ord'.symm j).2
            · simp [h] }
    refine ⟨ord, fun v => ?_⟩
    by_cases hv : v = v₀
    · subst hv
      calc
        ((H.neighborFinset v).filter fun w => ord v < ord w).card
            ≤ (H.neighborFinset v).card := Finset.card_filter_le _ _
        _ = H.degree v := H.card_neighborFinset_eq_degree v
        _ ≤ 5 := hv₀
    · have himg : ((H.neighborFinset v).filter fun w => ord v < ord w) =
          (((H.induce {u : U | u ≠ v₀}).neighborFinset ⟨v, hv⟩).filter
            fun w => ord' ⟨v, hv⟩ < ord' w).image Subtype.val := by
        ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
          SimpleGraph.induce_adj]
        constructor
        · rintro ⟨hvw, hlt⟩
          have hw : w ≠ v₀ := by
            intro h; subst h
            have h0 : ord w = 0 := by simp [ord]
            rw [h0] at hlt; exact absurd hlt (Fin.not_lt_zero _)
          refine ⟨⟨w, hw⟩, ⟨hvw, ?_⟩, rfl⟩
          simpa [ord, hv, hw] using hlt
        · rintro ⟨⟨w, hw⟩, ⟨hvw, hlt⟩, rfl⟩
          have hw' : w ≠ v₀ := hw
          refine ⟨hvw, ?_⟩
          simp only [ord, Equiv.coe_fn_mk, hv, hw', ↓reduceDIte, Fin.succ_lt_succ_iff]
          exact hlt
      rw [himg, Finset.card_image_of_injective _ Subtype.val_injective]
      exact hord' ⟨v, hv⟩

/-- **Planar 6-colorability**: every finite planar graph is `6`-colorable. -/
theorem planar_colorable_six {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : HasEulerGenusLe G 0) :
    G.Colorable 6 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨ord, hord⟩ := planar_five_degenerate_orientation hG
  -- Greedily color vertices from `n - 1` down to `0` along `ord`!
  suffices h : ∀ k : ℕ, k ≤ Fintype.card V →
      ∃ col : {v : V // Fintype.card V - k ≤ (ord v).1} → Fin 6,
        ∀ u v, G.Adj u.1 v.1 → col u ≠ col v by
    obtain ⟨col, hcol⟩ := h (Fintype.card V) le_rfl
    refine ⟨SimpleGraph.Coloring.mk (fun v => col ⟨v, by omega⟩) (fun {u v} huv => hcol _ _ huv)⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun x => absurd x.2 (by have := (ord x.1).2; omega),
      fun u => absurd u.2 (by have := (ord u.1).2; omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨col, hcol⟩ := ih (by omega)
    let idx : Fin (Fintype.card V) := ⟨Fintype.card V - (k + 1), by omega⟩
    let v₀ : V := ord.symm idx
    have hv₀_ord : (ord v₀).1 = Fintype.card V - (k + 1) := by simp [v₀, idx]
    -- Used colors among neighbors of `v₀` with `ord v₀ < ord w` (at most `5` of them!).
    let laterNbrs : Finset V := (G.neighborFinset v₀).filter fun w => ord v₀ < ord w
    have hlater_card : laterNbrs.card ≤ 5 := hord v₀
    let usedColors : Finset (Fin 6) :=
      laterNbrs.attach.image fun w => col ⟨w.1, by
        have hlt : ord v₀ < ord w.1 := (Finset.mem_filter.mp w.2).2
        have : (ord v₀).1 < (ord w.1).1 := hlt
        omega⟩
    have hused_lt : usedColors.card < (Finset.univ : Finset (Fin 6)).card := by
      calc
        usedColors.card ≤ laterNbrs.attach.card := Finset.card_image_le
        _ = laterNbrs.card := Finset.card_attach
        _ ≤ 5 := hlater_card
        _ < 6 := by decide
        _ = (Finset.univ : Finset (Fin 6)).card := (Fintype.card_fin 6).symm
    obtain ⟨c₀, _, hc₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    refine ⟨fun x => if hx : x.1 = v₀ then c₀ else col ⟨x.1, by
      have hne : (ord x.1).1 ≠ Fintype.card V - (k + 1) := fun h =>
        hx (ord.injective (Fin.ext (h.trans hv₀_ord.symm)))
      have := x.2; omega⟩, ?_⟩
    intro u v huv
    dsimp only
    split_ifs with hu hv hv
    · exact absurd (hu.trans hv.symm) huv.ne
    · intro heq
      apply hc₀_not
      have hlt : ord v₀ < ord v.1 := by
        change (ord v₀).1 < (ord v.1).1
        have hne : (ord v.1).1 ≠ Fintype.card V - (k + 1) := fun h =>
          hv (ord.injective (Fin.ext (h.trans hv₀_ord.symm)))
        have := v.2; omega
      have hv_mem : v.1 ∈ laterNbrs := Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset v₀ v.1).mpr (hu ▸ huv), hlt⟩
      exact Finset.mem_image.mpr ⟨⟨v.1, hv_mem⟩, Finset.mem_attach _ _, heq.symm⟩
    · intro heq
      apply hc₀_not
      have hlt : ord v₀ < ord u.1 := by
        change (ord v₀).1 < (ord u.1).1
        have hne : (ord u.1).1 ≠ Fintype.card V - (k + 1) := fun h =>
          hu (ord.injective (Fin.ext (h.trans hv₀_ord.symm)))
        have := u.2; omega
      have hu_mem : u.1 ∈ laterNbrs := Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset v₀ u.1).mpr (hv ▸ huv.symm), hlt⟩
      exact Finset.mem_image.mpr ⟨⟨u.1, hu_mem⟩, Finset.mem_attach _ _, heq⟩
    · exact hcol _ _ huv

/-- The complete bipartite graph `K_{3,3}` on `Fin 6` (parts `{0, 1, 2}` and `{3, 4, 5}`). -/
@[expose] def completeBipartite33 : SimpleGraph (Fin 6) where
  Adj u v := (u.1 < 3 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 < 3)
  symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Decidability of adjacency in `completeBipartite33`. -/
instance : DecidableRel completeBipartite33.Adj := fun u v =>
  decidable_of_iff ((u.1 < 3 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 < 3)) Iff.rfl

/-- `K_{3,3}` is triangle-free. -/
theorem completeBipartite33_cliqueFree_three : completeBipartite33.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  have h1 : completeBipartite33.Adj a b := hs.1 (by simp) (by simp) hab
  have h2 : completeBipartite33.Adj a c := hs.1 (by simp) (by simp) hac
  have h3 : completeBipartite33.Adj b c := hs.1 (by simp) (by simp) hbc
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨_, hc⟩ | ⟨_, hc⟩ <;>
    rcases h3 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- `K_{3,3}` has `9` edges. -/
theorem completeBipartite33_edgeFinset_card : completeBipartite33.edgeFinset.card = 9 := by
  decide

/-- **`K_{3,3}` is not planar** (`9 + 4 = 13 > 12 = 2 * 6`). -/
theorem not_planar_K33 : ¬ HasEulerGenusLe completeBipartite33 0 := by
  intro h
  have hbound := hasEulerGenusLe_triangleFree_edge_bound (by decide)
    completeBipartite33_cliqueFree_three h
  rw [completeBipartite33_edgeFinset_card, Fintype.card_fin] at hbound
  omega

/-- **Planar common-neighbor bound**: in any planar graph `G`, three pairwise distinct vertices
have at most `2` common neighbors (otherwise they form a `K_{3,3}` subgraph). -/
theorem planar_common_neighbors_three_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasEulerGenusLe G 0)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c).card ≤ 2 := by
  by_contra hlt
  have h3 : 3 ≤ (G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hTcard
  have hmem : ∀ u ∈ ({x, y, z} : Finset V), G.Adj a u ∧ G.Adj b u ∧ G.Adj c u := fun u hu => by
    have hm := hTsub hu
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  have hdisj : ∀ u ∈ ({a, b, c} : Finset V), ∀ w ∈ ({x, y, z} : Finset V), u ≠ w :=
    fun u hu w hw heq => by
    subst heq
    have ⟨ha, hb, hc⟩ := hmem u hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact G.irrefl ha
    · exact G.irrefl hb
    · exact G.irrefl hc
  let f : Fin 6 → V
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => x
    | 4 => y
    | 5 => z
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hL : ∀ k : Fin 6, k.1 < 3 → f k ∈ ({a, b, c} : Finset V) := by
      intro k hk; fin_cases k <;> simp [f] at hk ⊢
    have hR : ∀ k : Fin 6, ¬ k.1 < 3 → f k ∈ ({x, y, z} : Finset V) := by
      intro k hk; fin_cases k <;> simp [f] at hk ⊢
    by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
    · fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
        first | rfl | exact absurd hi (by decide) | exact absurd hj (by decide)
              | exact absurd hij hab | exact absurd hij hac | exact absurd hij hbc
              | exact absurd hij.symm hab | exact absurd hij.symm hac | exact absurd hij.symm hbc
    · exact absurd hij (hdisj _ (hL i hi) _ (hR j hj))
    · exact absurd hij.symm (hdisj _ (hL j hj) _ (hR i hi))
    · fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
        first | rfl | exact absurd hi (by decide) | exact absurd hj (by decide)
              | exact absurd hij hxy | exact absurd hij hxz | exact absurd hij hyz
              | exact absurd hij.symm hxy | exact absurd hij.symm hxz | exact absurd hij.symm hyz
  -- Embed `completeBipartite33` as a subgraph of `G.comap f`!
  have hK33_le : completeBipartite33 ≤ G.comap f := by
    intro i j hij
    have hx := hmem x (by simp)
    have hy := hmem y (by simp)
    have hz := hmem z (by simp)
    fin_cases i <;> fin_cases j <;> simp only [SimpleGraph.comap_adj, f]
    all_goals
      first
      | exact absurd hij (by decide)
      | exact hx.1 | exact hx.2.1 | exact hx.2.2
      | exact hy.1 | exact hy.2.1 | exact hy.2.2
      | exact hz.1 | exact hz.2.1 | exact hz.2.2
      | exact hx.1.symm | exact hx.2.1.symm | exact hx.2.2.symm
      | exact hy.1.symm | exact hy.2.1.symm | exact hy.2.2.symm
      | exact hz.1.symm | exact hz.2.1.symm | exact hz.2.2.symm
  let iso : G.induce (Set.range f) ≃g G.comap f :=
    { toEquiv := (Equiv.ofInjective f hf_inj).symm
      map_rel_iff' := by
        intro u v
        have hu : f ((Equiv.ofInjective f hf_inj).symm u) = u.1 :=
          congrArg Subtype.val ((Equiv.ofInjective f hf_inj).apply_symm_apply u)
        have hv : f ((Equiv.ofInjective f hf_inj).symm v) = v.1 :=
          congrArg Subtype.val ((Equiv.ofInjective f hf_inj).apply_symm_apply v)
        change G.Adj (f _) (f _) ↔ G.Adj u.1 v.1
        rw [hu, hv] }
  exact not_planar_K33 (((hG.induce (Set.range f)).of_iso iso).mono_graph hK33_le)

end EulerBounds


/-! ### 6. Concrete Flag-Map Witnesses (`K_4` Planar, `K_{3,3}` Euler Genus `1` on `ℝP²`) -/

section ConcreteWitnesses

/-- Helper constructing a `FlagMap.{0}` on `Fin m × Bool × Bool` from any fixed-point-free
involution `τ₁Fun` on `Fin m × Bool × Bool`, where `τ₀` flips `endpt` and `τ₂` flips `side`. -/
private def mkEdgeFlagMap {m : ℕ} (τ₁Fun : Fin m × Bool × Bool → Fin m × Bool × Bool)
    (hinv : Function.Involutive τ₁Fun) (hne : ∀ x, τ₁Fun x ≠ x) : FlagMap.{0} :=
  let τ₀' : Equiv.Perm (Fin m × Bool × Bool) :=
    ⟨fun p => (p.1, p.2.1, !p.2.2), fun p => (p.1, p.2.1, !p.2.2),
      fun ⟨_, _, b⟩ => by cases b <;> rfl, fun ⟨_, _, b⟩ => by cases b <;> rfl⟩
  let τ₁' : Equiv.Perm (Fin m × Bool × Bool) := ⟨τ₁Fun, τ₁Fun, hinv, hinv⟩
  let τ₂' : Equiv.Perm (Fin m × Bool × Bool) :=
    ⟨fun p => (p.1, !p.2.1, p.2.2), fun p => (p.1, !p.2.1, p.2.2),
      fun ⟨_, b, _⟩ => by cases b <;> rfl, fun ⟨_, b, _⟩ => by cases b <;> rfl⟩
  have hp0 : TauCeti.IsPerfectMatching τ₀' :=
    TauCeti.isPerfectMatching_iff.mpr ⟨τ₀'.left_inv, fun ⟨_, _, b⟩ => by cases b <;> simp [τ₀']⟩
  have hp1 : TauCeti.IsPerfectMatching τ₁' :=
    TauCeti.isPerfectMatching_iff.mpr ⟨τ₁'.left_inv, hne⟩
  have hp2 : TauCeti.IsPerfectMatching τ₂' :=
    TauCeti.isPerfectMatching_iff.mpr ⟨τ₂'.left_inv, fun ⟨_, b, _⟩ => by cases b <;> simp [τ₂']⟩
  { Fl := Fin m × Bool × Bool
    fintypeFl := inferInstance
    decidableEqFl := inferInstance
    τ₀ := τ₀', τ₁ := τ₁', τ₂ := τ₂'
    isPerfectMatching_τ₀ := hp0, isPerfectMatching_τ₁ := hp1, isPerfectMatching_τ₂ := hp2
    τ₀_mul_τ₂ := Equiv.ext fun ⟨_, _, _⟩ => rfl
    τ₀_ne_τ₂ := fun ⟨_, s, e⟩ => by cases s <;> cases e <;> simp [τ₀', τ₂']
    vert_no_refl := fun x n h =>
      (hp1.not_sameCycle_self_apply hp2 x (Equiv.Perm.SameCycle.symm ⟨(n : ℤ),
        by simpa using h⟩)).elim
    face_no_refl := fun x n h =>
      (hp1.not_sameCycle_self_apply hp0 x (Equiv.Perm.SameCycle.symm ⟨(n : ℤ),
        by simpa using h⟩)).elim }

/-- Tetrahedron `τ₁` pairing on `Fin 6 × Bool × Bool` (`K_4` on `S²`: `V = 4, E = 6, F = 4`). -/
private def k4Tau1 : Fin 6 × Bool × Bool → Fin 6 × Bool × Bool
  | (0, false, false) => (2, false, false) | (2, false, false) => (0, false, false)
  | (0, false, true)  => (1, false, false) | (1, false, false) => (0, false, true)
  | (1, false, true)  => (2, false, true)  | (2, false, true)  => (1, false, true)
  | (2, true,  false) => (4, false, false) | (4, false, false) => (2, true,  false)
  | (2, true,  true)  => (3, false, false) | (3, false, false) => (2, true,  true)
  | (3, false, true)  => (4, false, true)  | (4, false, true)  => (3, false, true)
  | (4, true,  false) => (0, true,  false) | (0, true,  false) => (4, true,  false)
  | (4, true,  true)  => (5, false, true)  | (5, false, true)  => (4, true,  true)
  | (5, false, false) => (0, true,  true)  | (0, true,  true)  => (5, false, false)
  | (1, true,  false) => (5, true,  false) | (5, true,  false) => (1, true,  false)
  | (5, true,  true)  => (3, true,  true)  | (3, true,  true)  => (5, true,  true)
  | (3, true,  false) => (1, true,  true)  | (1, true,  true)  => (3, true,  false)

private def k4FlagMap : FlagMap.{0} :=
  mkEdgeFlagMap k4Tau1 (by intro x; revert x; decide) (by decide)

/-- Witness: `K_4` is planar (`HasEulerGenusLe (⊤ : SimpleGraph (Fin 4)) 0`). -/
theorem hasEulerGenusLe_K4_zero : HasEulerGenusLe (⊤ : SimpleGraph (Fin 4)) 0 := by
  -- Vertex representatives for `{0, 1, 2, 3}` in `k4FlagMap`:
  let rep : Fin 4 → k4FlagMap.Fl
    | 0 => (0, false, false)
    | 1 => (0, false, true)
    | 2 => (1, false, true)
    | 3 => (3, false, true)
  have hrep_inj : Function.Injective (fun i : Fin 4 => k4FlagMap.vertexOf (rep i)) := by
    intro i j hij
    have h := k4FlagMap.vertexOf_eq_vertexOf_iff.mp hij
    -- Direct finite check on `k4FlagMap.vertPerm` orbits!
    have hV : ∀ a b : Fin 4, a ≠ b →
        ¬ (∃ n : Fin 6, (k4FlagMap.vertPerm ^ n.1) (rep a) = rep b) ∧
        ¬ (∃ n : Fin 6, (k4FlagMap.vertPerm ^ n.1) (k4FlagMap.τ₂ (rep a)) = rep b) := by
      decide
    by_contra hne
    have hord : ∀ x : k4FlagMap.Fl, (k4FlagMap.vertPerm ^ 6) x = x := by decide
    have hmod : ∀ x y : k4FlagMap.Fl, k4FlagMap.vertPerm.SameCycle x y →
        ∃ n : Fin 6, (k4FlagMap.vertPerm ^ n.1) x = y := by
      intro x y hsc
      obtain ⟨n, hn⟩ := perm_sameCycle_iff_nat.mp hsc
      refine ⟨⟨n % 6, Nat.mod_lt n (by decide)⟩, ?_⟩
      have hdiv : ∀ q r : ℕ, (k4FlagMap.vertPerm ^ (6 * q + r)) x = (k4FlagMap.vertPerm ^ r) x := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show 6 * (q + 1) + r = (6 * q + r) + 6 by omega, pow_add, Equiv.Perm.mul_apply,
            hord, ih]
      rw [← hdiv (n / 6) (n % 6), Nat.div_add_mod, hn]
    rcases h with h1 | h2
    · exact (hV i j hne).1 (hmod _ _ h1)
    · exact (hV i j hne).2 (hmod _ _ h2)
  -- Check `V = 4, E = 6, F = 4, c = 1 ⇒ flagEulerDefect k4FlagMap = 0`!
  have hV4 : k4FlagMap.vertexCount = 4 := by
    have hsurj : Function.Surjective (fun i : Fin 4 => k4FlagMap.vertexOf (rep i)) := by
      intro v; obtain ⟨x, rfl⟩ := k4FlagMap.vertexOf_surjective v
      have hall : ∀ y : k4FlagMap.Fl, ∃ i : Fin 4, ∃ n : Fin 6,
          (k4FlagMap.vertPerm ^ n.1) (rep i) = y ∨
          (k4FlagMap.vertPerm ^ n.1) (k4FlagMap.τ₂ (rep i)) = y := by decide
      obtain ⟨i, n, h1 | h2⟩ := hall x
      · exact ⟨i, k4FlagMap.vertexOf_eq_vertexOf_iff.mpr (Or.inl ⟨n.1, by simpa using h1⟩)⟩
      · exact ⟨i, k4FlagMap.vertexOf_eq_vertexOf_iff.mpr (Or.inr ⟨n.1, by simpa using h2⟩)⟩
    rw [FlagMap.vertexCount_def,
      ← Fintype.card_congr (Equiv.ofBijective _ ⟨hrep_inj, hsurj⟩), Fintype.card_fin]
  have hE6 : k4FlagMap.edgeCount = 6 := by
    have := k4FlagMap.four_mul_edgeCount
    have h24 : Fintype.card k4FlagMap.Fl = 24 := by decide
    omega
  have hF4 : k4FlagMap.faceCount = 4 := by
    -- All 4 faces have degree 3 (`∑ faceDegree = 12`, each face has `minimalPeriod = 3`)!
    have hdeg3 : ∀ f : k4FlagMap.Face, k4FlagMap.faceDegree f = 3 := by
      intro f; obtain ⟨x, rfl⟩ := k4FlagMap.faceOf_surjective f
      rw [k4FlagMap.faceDegree_faceOf_eq_minimalPeriod]
      have h3 : ∀ y : k4FlagMap.Fl,
          (k4FlagMap.facePerm ^ 3) y = y ∧ k4FlagMap.facePerm y ≠ y ∧
          (k4FlagMap.facePerm ^ 2) y ≠ y := by decide
      obtain ⟨h3y, h1y, h2y⟩ := h3 x
      have hle : Function.minimalPeriod k4FlagMap.facePerm x ≤ 3 :=
        Function.IsPeriodicPt.minimalPeriod_le (by decide)
          (by simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using h3y)
      have hpos : 0 < Function.minimalPeriod k4FlagMap.facePerm x := by
        rw [← k4FlagMap.faceDegree_faceOf_eq_minimalPeriod]; exact k4FlagMap.faceDegree_pos _
      by_contra hne
      have h12 : Function.minimalPeriod k4FlagMap.facePerm x = 1 ∨
          Function.minimalPeriod k4FlagMap.facePerm x = 2 := by omega
      have hper : (k4FlagMap.facePerm^[Function.minimalPeriod k4FlagMap.facePerm x]) x = x :=
        Function.iterate_minimalPeriod
      rcases h12 with h1 | h2
      · rw [h1] at hper; exact h1y hper
      · rw [h2] at hper; exact h2y (by simpa [Equiv.Perm.coe_pow] using hper)
    have hsum := flagMap_sum_faceDegree k4FlagMap
    simp only [hdeg3, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← k4FlagMap.faceCount_def] at hsum
    omega
  have hC1 : flagComponentCount k4FlagMap = 1 := by
    have hconn : flagIsConnected k4FlagMap := by
      rw [flagIsConnected_iff_underlying]
      refine ⟨⟨(0, false, false)⟩, ?_⟩
      have : Nonempty k4FlagMap.Vertex := ⟨k4FlagMap.vertexOf (0, false, false)⟩
      have hsurj : Function.Surjective (fun i : Fin 4 => k4FlagMap.vertexOf (rep i)) := by
        intro v; obtain ⟨x, rfl⟩ := k4FlagMap.vertexOf_surjective v
        have hall : ∀ y : k4FlagMap.Fl, ∃ i : Fin 4, ∃ n : Fin 6,
            (k4FlagMap.vertPerm ^ n.1) (rep i) = y ∨
            (k4FlagMap.vertPerm ^ n.1) (k4FlagMap.τ₂ (rep i)) = y := by decide
        obtain ⟨i, n, h1 | h2⟩ := hall x
        · exact ⟨i, k4FlagMap.vertexOf_eq_vertexOf_iff.mpr (Or.inl ⟨n.1, by simpa using h1⟩)⟩
        · exact ⟨i, k4FlagMap.vertexOf_eq_vertexOf_iff.mpr (Or.inr ⟨n.1, by simpa using h2⟩)⟩
      have hedge_rep : ∀ i j : Fin 4, i ≠ j →
          (flagUnderlyingGraph k4FlagMap).Adj (k4FlagMap.vertexOf (rep i))
            (k4FlagMap.vertexOf (rep j)) := by
        intro i j hij
        rw [flagUnderlyingGraph_adj]
        refine ⟨fun h => hij (hrep_inj h), ?_⟩
        have hall : ∀ a b : Fin 4, a ≠ b → ∃ x : k4FlagMap.Fl, ∃ n₁ n₂ : Fin 6,
            ((k4FlagMap.vertPerm ^ n₁.1) (rep a) = x ∨
              (k4FlagMap.vertPerm ^ n₁.1) (k4FlagMap.τ₂ (rep a)) = x) ∧
            ((k4FlagMap.vertPerm ^ n₂.1) (rep b) = k4FlagMap.τ₀ x ∨
              (k4FlagMap.vertPerm ^ n₂.1) (k4FlagMap.τ₂ (rep b)) = k4FlagMap.τ₀ x) := by decide
        obtain ⟨x, n₁, n₂, h1, h2⟩ := hall i j hij
        refine ⟨x, ?_, ?_⟩
        · exact (k4FlagMap.vertexOf_eq_vertexOf_iff.mpr (h1.imp
            (fun h => ⟨n₁.1, by simpa using h⟩) (fun h => ⟨n₁.1, by simpa using h⟩))).symm
        · exact (k4FlagMap.vertexOf_eq_vertexOf_iff.mpr (h2.imp
            (fun h => ⟨n₂.1, by simpa using h⟩) (fun h => ⟨n₂.1, by simpa using h⟩))).symm
      refine ⟨fun u v => ?_⟩
      obtain ⟨i, rfl⟩ := hsurj u
      obtain ⟨j, rfl⟩ := hsurj v
      by_cases hij : i = j
      · subst hij; exact Reachable.refl _
      · exact Adj.reachable (hedge_rep i j hij)
    exact flagComponentCount_eq_one_of_isConnected hconn
  rw [hasEulerGenusLe_iff]
  refine ⟨k4FlagMap, ⟨fun x => k4FlagMap.vertexOf (rep x.1),
    fun a b h => Subtype.ext (hrep_inj h)⟩, ?_, fun u v _ _ huv => ?_⟩
  · rw [flagEulerDefect_eq, flagEulerChar_eq, hV4, hE6, hF4, hC1]; norm_num
  · rw [flagUnderlyingGraph_adj]
    refine ⟨fun h => huv (hrep_inj h), ?_⟩
    have hall : ∀ a b : Fin 4, a ≠ b → ∃ x : k4FlagMap.Fl, ∃ n₁ n₂ : Fin 6,
        ((k4FlagMap.vertPerm ^ n₁.1) (rep a) = x ∨
          (k4FlagMap.vertPerm ^ n₁.1) (k4FlagMap.τ₂ (rep a)) = x) ∧
        ((k4FlagMap.vertPerm ^ n₂.1) (rep b) = k4FlagMap.τ₀ x ∨
          (k4FlagMap.vertPerm ^ n₂.1) (k4FlagMap.τ₂ (rep b)) = k4FlagMap.τ₀ x) := by decide
    obtain ⟨x, n₁, n₂, h1, h2⟩ := hall u v huv
    exact ⟨x,
      (k4FlagMap.vertexOf_eq_vertexOf_iff.mpr (h1.imp
        (fun h => ⟨n₁.1, by simpa using h⟩) (fun h => ⟨n₁.1, by simpa using h⟩))).symm,
      (k4FlagMap.vertexOf_eq_vertexOf_iff.mpr (h2.imp
        (fun h => ⟨n₂.1, by simpa using h⟩) (fun h => ⟨n₂.1, by simpa using h⟩))).symm⟩

/-- Projective-plane `τ₁` pairing on `Fin 9 × Bool × Bool` (`K_{3,3}` on `ℝP²`: `V=6, E=9, F=4`). -/
private def k33Tau1 : Fin 9 × Bool × Bool → Fin 9 × Bool × Bool
  | (0, false, false) => (5, false, false) | (5, false, false) => (0, false, false)
  | (0, false, true)  => (1, false, true)  | (1, false, true)  => (0, false, true)
  | (1, false, false) => (2, false, false) | (2, false, false) => (1, false, false)
  | (2, false, true)  => (3, false, true)  | (3, false, true)  => (2, false, true)
  | (3, false, false) => (4, false, false) | (4, false, false) => (3, false, false)
  | (4, false, true)  => (5, false, true)  | (5, false, true)  => (4, false, true)
  | (0, true,  false) => (6, false, false) | (6, false, false) => (0, true,  false)
  | (0, true,  true)  => (8, false, true)  | (8, false, true)  => (0, true,  true)
  | (8, false, false) => (3, true,  false) | (3, true,  false) => (8, false, false)
  | (3, true,  true)  => (6, false, true)  | (6, false, true)  => (3, true,  true)
  | (2, true,  false) => (7, false, false) | (7, false, false) => (2, true,  false)
  | (2, true,  true)  => (6, true,  true)  | (6, true,  true)  => (2, true,  true)
  | (6, true,  false) => (5, true,  false) | (5, true,  false) => (6, true,  false)
  | (5, true,  true)  => (7, false, true)  | (7, false, true)  => (5, true,  true)
  | (4, true,  false) => (8, true,  false) | (8, true,  false) => (4, true,  false)
  | (4, true,  true)  => (7, true,  true)  | (7, true,  true)  => (4, true,  true)
  | (7, true,  false) => (1, true,  false) | (1, true,  false) => (7, true,  false)
  | (1, true,  true)  => (8, true,  true)  | (8, true,  true)  => (1, true,  true)

private def k33FlagMap : FlagMap.{0} :=
  mkEdgeFlagMap k33Tau1 (by intro x; revert x; decide) (by decide)

/-- Witness: `K_{3,3}` has Euler genus at most `1` (embedded on `ℝP²` with `V=6, E=9, F=4, χ=1`). -/
theorem hasEulerGenusLe_K33_one : HasEulerGenusLe completeBipartite33 1 := by
  let rep : Fin 6 → k33FlagMap.Fl
    | 0 => (0, false, false)
    | 1 => (1, false, false)
    | 2 => (3, false, false)
    | 3 => (0, false, true)
    | 4 => (2, false, true)
    | 5 => (4, false, true)
  have hordV : ∀ x : k33FlagMap.Fl, (k33FlagMap.vertPerm ^ 6) x = x := by decide
  have hmodV : ∀ x y : k33FlagMap.Fl, k33FlagMap.vertPerm.SameCycle x y →
      ∃ n : Fin 6, (k33FlagMap.vertPerm ^ n.1) x = y := by
    intro x y hsc
    obtain ⟨n, hn⟩ := perm_sameCycle_iff_nat.mp hsc
    refine ⟨⟨n % 6, Nat.mod_lt n (by decide)⟩, ?_⟩
    have hdiv : ∀ q r : ℕ, (k33FlagMap.vertPerm ^ (6 * q + r)) x = (k33FlagMap.vertPerm ^ r) x := by
      intro q r; induction q with
      | zero => simp
      | succ q ih =>
        rw [show 6 * (q + 1) + r = (6 * q + r) + 6 by omega, pow_add, Equiv.Perm.mul_apply,
          hordV, ih]
    rw [← hdiv (n / 6) (n % 6), Nat.div_add_mod, hn]
  have hrep_inj : Function.Injective (fun i : Fin 6 => k33FlagMap.vertexOf (rep i)) := by
    intro i j hij
    have hV : ∀ a b : Fin 6, a ≠ b →
        ¬ (∃ n : Fin 6, (k33FlagMap.vertPerm ^ n.1) (rep a) = rep b) ∧
        ¬ (∃ n : Fin 6, (k33FlagMap.vertPerm ^ n.1) (k33FlagMap.τ₂ (rep a)) = rep b) := by decide
    by_contra hne
    rcases k33FlagMap.vertexOf_eq_vertexOf_iff.mp hij with h1 | h2
    · exact (hV i j hne).1 (hmodV _ _ h1)
    · exact (hV i j hne).2 (hmodV _ _ h2)
  have hrep_surj : Function.Surjective (fun i : Fin 6 => k33FlagMap.vertexOf (rep i)) := by
    intro v; obtain ⟨x, rfl⟩ := k33FlagMap.vertexOf_surjective v
    have hall : ∀ y : k33FlagMap.Fl, ∃ i : Fin 6, ∃ n : Fin 6,
        (k33FlagMap.vertPerm ^ n.1) (rep i) = y ∨
        (k33FlagMap.vertPerm ^ n.1) (k33FlagMap.τ₂ (rep i)) = y := by decide
    obtain ⟨i, n, h1 | h2⟩ := hall x
    · exact ⟨i, k33FlagMap.vertexOf_eq_vertexOf_iff.mpr (Or.inl ⟨n.1, by simpa using h1⟩)⟩
    · exact ⟨i, k33FlagMap.vertexOf_eq_vertexOf_iff.mpr (Or.inr ⟨n.1, by simpa using h2⟩)⟩
  have hV6 : k33FlagMap.vertexCount = 6 := by
    rw [FlagMap.vertexCount_def,
      ← Fintype.card_congr (Equiv.ofBijective _ ⟨hrep_inj, hrep_surj⟩), Fintype.card_fin]
  have hE9 : k33FlagMap.edgeCount = 9 := by
    have := k33FlagMap.four_mul_edgeCount
    have h36 : Fintype.card k33FlagMap.Fl = 36 := by decide
    omega
  -- Verify `faceCount = 4` via 4 face representatives!
  let frep : Fin 4 → k33FlagMap.Fl
    | 0 => (0, false, false)
    | 1 => (0, true, false)
    | 2 => (2, true, false)
    | 3 => (4, true, false)
  have hordF : ∀ x : k33FlagMap.Fl, (k33FlagMap.facePerm ^ 12) x = x := by decide
  have hmodF : ∀ x y : k33FlagMap.Fl, k33FlagMap.facePerm.SameCycle x y →
      ∃ n : Fin 12, (k33FlagMap.facePerm ^ n.1) x = y := by
    intro x y hsc
    obtain ⟨n, hn⟩ := perm_sameCycle_iff_nat.mp hsc
    refine ⟨⟨n % 12, Nat.mod_lt n (by decide)⟩, ?_⟩
    have hdiv : ∀ q r : ℕ, (k33FlagMap.facePerm ^ (12 * q + r)) x =
      (k33FlagMap.facePerm ^ r) x := by
      intro q r; induction q with
      | zero => simp
      | succ q ih =>
        rw [show 12 * (q + 1) + r = (12 * q + r) + 12 by omega, pow_add, Equiv.Perm.mul_apply,
          hordF, ih]
    rw [← hdiv (n / 12) (n % 12), Nat.div_add_mod, hn]
  have hfrep_inj : Function.Injective (fun i : Fin 4 => k33FlagMap.faceOf (frep i)) := by
    intro i j hij
    have hF : ∀ a b : Fin 4, a ≠ b →
        ¬ (∃ n : Fin 12, (k33FlagMap.facePerm ^ n.1) (frep a) = frep b) ∧
        ¬ (∃ n : Fin 12, (k33FlagMap.facePerm ^ n.1) (k33FlagMap.τ₀ (frep a)) = frep b) := by decide
    by_contra hne
    rcases k33FlagMap.faceOf_eq_faceOf_iff.mp hij with h1 | h2
    · exact (hF i j hne).1 (hmodF _ _ h1)
    · exact (hF i j hne).2 (hmodF _ _ h2)
  have hfrep_surj : Function.Surjective (fun i : Fin 4 => k33FlagMap.faceOf (frep i)) := by
    intro f; obtain ⟨x, rfl⟩ := k33FlagMap.faceOf_surjective f
    have hall : ∀ y : k33FlagMap.Fl, ∃ i : Fin 4, ∃ n : Fin 12,
        (k33FlagMap.facePerm ^ n.1) (frep i) = y ∨
        (k33FlagMap.facePerm ^ n.1) (k33FlagMap.τ₀ (frep i)) = y := by decide
    obtain ⟨i, n, h1 | h2⟩ := hall x
    · exact ⟨i, k33FlagMap.faceOf_eq_faceOf_iff.mpr (Or.inl ⟨n.1, by simpa using h1⟩)⟩
    · exact ⟨i, k33FlagMap.faceOf_eq_faceOf_iff.mpr (Or.inr ⟨n.1, by simpa using h2⟩)⟩
  have hF4 : k33FlagMap.faceCount = 4 := by
    rw [FlagMap.faceCount_def,
      ← Fintype.card_congr (Equiv.ofBijective _ ⟨hfrep_inj, hfrep_surj⟩), Fintype.card_fin]
  have hadj_rep : ∀ a b : Fin 6, completeBipartite33.Adj a b →
      (flagUnderlyingGraph k33FlagMap).Adj (k33FlagMap.vertexOf (rep a))
        (k33FlagMap.vertexOf (rep b)) := by
    intro a b hab
    rw [flagUnderlyingGraph_adj]
    refine ⟨fun h => hab.ne (hrep_inj h), ?_⟩
    have hall : ∀ i j : Fin 6, completeBipartite33.Adj i j → ∃ x : k33FlagMap.Fl, ∃ n₁ n₂ : Fin 6,
        ((k33FlagMap.vertPerm ^ n₁.1) (rep i) = x ∨
          (k33FlagMap.vertPerm ^ n₁.1) (k33FlagMap.τ₂ (rep i)) = x) ∧
        ((k33FlagMap.vertPerm ^ n₂.1) (rep j) = k33FlagMap.τ₀ x ∨
          (k33FlagMap.vertPerm ^ n₂.1) (k33FlagMap.τ₂ (rep j)) = k33FlagMap.τ₀ x) := by decide
    obtain ⟨x, n₁, n₂, h1, h2⟩ := hall a b hab
    exact ⟨x,
      (k33FlagMap.vertexOf_eq_vertexOf_iff.mpr (h1.imp
        (fun h => ⟨n₁.1, by simpa using h⟩) (fun h => ⟨n₁.1, by simpa using h⟩))).symm,
      (k33FlagMap.vertexOf_eq_vertexOf_iff.mpr (h2.imp
        (fun h => ⟨n₂.1, by simpa using h⟩) (fun h => ⟨n₂.1, by simpa using h⟩))).symm⟩
  have hC1 : flagComponentCount k33FlagMap = 1 := by
    have hconn : flagIsConnected k33FlagMap := by
      rw [flagIsConnected_iff_underlying]
      refine ⟨⟨(0, false, false)⟩, ?_⟩
      have : Nonempty k33FlagMap.Vertex := ⟨k33FlagMap.vertexOf (0, false, false)⟩
      refine ⟨fun u v => ?_⟩
      obtain ⟨i, rfl⟩ := hrep_surj u
      obtain ⟨j, rfl⟩ := hrep_surj v
      by_cases hij : completeBipartite33.Adj i j
      · exact Adj.reachable (hadj_rep i j hij)
      · -- Same part: connect via vertex `3` (if both `< 3`) or `0` (if both `≥ 3`)!
        have hmid : ∃ k : Fin 6, completeBipartite33.Adj i k ∧ completeBipartite33.Adj k j := by
          revert i j hij; decide
        obtain ⟨k, hik, hkj⟩ := hmid
        exact (Adj.reachable (hadj_rep i k hik)).trans (Adj.reachable (hadj_rep k j hkj))
    exact flagComponentCount_eq_one_of_isConnected hconn
  rw [hasEulerGenusLe_iff]
  refine ⟨k33FlagMap, ⟨fun x => k33FlagMap.vertexOf (rep x.1),
    fun a b h => Subtype.ext (hrep_inj h)⟩, ?_, fun u v _ _ huv => hadj_rep u v huv⟩
  rw [flagEulerDefect_eq, flagEulerChar_eq, hV6, hE9, hF4, hC1]; norm_num

end ConcreteWitnesses

end Papers.arxiv_2507_04960
