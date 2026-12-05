module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen,
   "Traffic-Oblivious Multi-Commodity Flow Network Design", arXiv:2504.16744,
   https://arxiv.org/abs/2504.16744, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2025.32. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16744.Defs
public import Papers.arxiv_2504_16744.Structural
public import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.Excess

/-!
# Related Work Results (Section 2 of arXiv:2504.16744)

Formalizes the mathematical observations of Section 2 (`sec:relwork`, `main.tex:402-554`):

- **Observation 1 (`th:mcf_cps_relationship`, `main.tex:445-494`)**: `exists_mcps_not_routable` —
  for arbitrarily small `α ∈ (0, 1)` and arbitrarily large `β ∈ (0, 1)`, there exists a simple
  capacitated DAG `G = (V, E)` and a traffic matrix `T` routable in `E` such that `α • T` is not
  routable in any optimal MCPS-solution of `(G, cap, β)`.
- **Observation 2 (`th:med_in_mcfs`, `main.tex:504-515`)**: `med_subset_of_isMMCFSFeasible` —
  in a finite simple DAG, the unique MED must be contained in every feasible MMCFS solution
  regardless of edge capacities and `α > 0`.
- **Figure 2 counterexample (`fig:mcfs_may_not_contain_med`, `main.tex:516-553`)**:
  `exists_cyclic_mmcfs_not_containing_med` — on general (cyclic) digraphs, an optimal MMCFS
  solution need not contain the unique MED.
-/

public section

namespace Papers.arxiv_2504_16744

open scoped BigOperators
open TauCeti
open CapacitatedDigraph (TrafficMatrix singleEdgeFlow)

/-! ### Observation 2 (`th:med_in_mcfs`): Unique MED is contained in every MMCFS solution on DAGs -/

/-- **Observation 2 (`th:med_in_mcfs`, `main.tex:504-515`)**: In a finite simple DAG `G`, the
unique MED `M` of `G` is contained in every feasible MMCFS solution `A`, regardless of edge
capacities and `α > 0`. -/
theorem med_subset_of_isMMCFSFeasible {K V : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype V] [DecidableEq V]
    (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    (hsimp : G.IsSimple) (hdag : G.IsDAG) {α : K} (hα : 0 < α)
    {M A : Finset G.Edge} (hM : G.IsMED M)
    (hA : G.IsMMCFSFeasible hα.le (A : Set G.Edge)) :
    M ⊆ A := by
  have hMeq : M = G.medFinset := (G.isMED_iff_eq_medFinset hsimp hdag M).1 hM
  obtain ⟨f, hf_nn, hf_cons, _, hf_supp⟩ :=
    (G.isMMCFSFeasible_iff_isEdgeRoutableIn hα.le (A : Set G.Edge)).1 hA
  have hApres : G.PreservesReachability (A : Set G.Edge) := by
    rw [CapacitatedDigraph.preservesReachability_iff_edges]
    intro e
    exact G.reachableIn_of_flowConserves_pos (mul_pos hα (G.ecap_pos e))
      (hf_nn e) (hf_cons e) (fun a ha ↦ hf_supp a ha e)
  intro e heM
  rw [hMeq] at heM
  exact G.medEdgeSet_subset_of_preservesReachability hApres (G.mem_medFinset.1 heM)

/-! ### Observation 1 (`th:mcf_cps_relationship`): MCPS optimal solutions can fail MMCFS -/

/-- Vertex type `X ∪ Y ∪ {z₁, z₂}` of the Figure 1 digraph (`main.tex:457-459`). -/
inductive MCPSVertex (k : ℕ) : Type
  /-- Left layer vertex `x_i ∈ X`. -/
  | x (i : Fin k)
  /-- Right layer vertex `y_j ∈ Y`. -/
  | y (j : Fin k)
  /-- Bottleneck source vertex `z₁`. -/
  | z1
  /-- Bottleneck target vertex `z₂`. -/
  | z2
  deriving DecidableEq

/-- Equivalence between `MCPSVertex k` and `(Fin k ⊕ Fin k) ⊕ Bool`, yielding `Fintype`. -/
@[expose] def mcpsVertexEquiv (k : ℕ) : MCPSVertex k ≃ (Fin k ⊕ Fin k) ⊕ Bool where
  toFun
    | .x i => Sum.inl (Sum.inl i)
    | .y j => Sum.inl (Sum.inr j)
    | .z1 => Sum.inr false
    | .z2 => Sum.inr true
  invFun
    | Sum.inl (Sum.inl i) => .x i
    | Sum.inl (Sum.inr j) => .y j
    | Sum.inr false => .z1
    | Sum.inr true => .z2
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with (i | j) | b
    · rfl
    · rfl
    · cases b <;> rfl

private local instance instFintypeMCPSVertex (k : ℕ) : Fintype (MCPSVertex k) :=
  Fintype.ofEquiv _ (mcpsVertexEquiv k).symm

/-- Adjacency predicate for the Figure 1 digraph (`main.tex:460-461`). -/
private def mcpsAdj (k : ℕ) : MCPSVertex k → MCPSVertex k → Prop
  | .x _, .y _ => True
  | .x _, .z1 => True
  | .z1, .z2 => True
  | .z2, .y _ => True
  | _, _ => False

private local instance instDecidableMcpsAdj (k : ℕ) (u v : MCPSVertex k) :
    Decidable (mcpsAdj k u v) := by
  cases u <;> cases v <;> dsimp [mcpsAdj] <;> infer_instance

/-- Topological layer function `x ↦ 0, z₁ ↦ 1, z₂ ↦ 2, y ↦ 3` proving acyclicity. -/
private def mcpsLayer {k : ℕ} : MCPSVertex k → ℕ
  | .x _ => 0
  | .z1 => 1
  | .z2 => 2
  | .y _ => 3

private theorem mcpsLayer_lt_of_adj {k : ℕ} {u v : MCPSVertex k} (h : mcpsAdj k u v) :
    mcpsLayer u < mcpsLayer v := by
  cases u <;> cases v <;> simp [mcpsAdj, mcpsLayer] at h ⊢

/-- Cut-capacity upper bound for single-commodity flows: if `s ∈ S`, `t ∉ S`, and every edge
crossing from `S` to `Sᶜ` has capacity summed to at most `B`, then any `s`-`t` flow has value
at most `B`. -/
private theorem single_flow_le_cut {K V : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype V] [DecidableEq V]
    (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {s t : V} {d : K} {f : G.Edge → K}
    (hf_nn : ∀ e, 0 ≤ f e) (hf_cons : G.FlowConserves s t d f) (hf_cap : ∀ e, f e ≤ G.ecap e)
    (S : Finset V) (hs : s ∈ S) (ht : t ∉ S) :
    d ≤ arrowSum G.cap S Sᶜ := by
  have hsum_excess : ∑ v ∈ S, excessAt (G.toAssignment f) v = -d := by
    have hterm : ∀ v ∈ S, excessAt (G.toAssignment f) v = if v = s then -d else 0 := by
      intro v hv
      rw [hf_cons v]
      have hvt : v ≠ t := fun h ↦ ht (h ▸ hv)
      simp only [hvt, ↓reduceIte, zero_sub]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S s]
    simp [hs]
  have hcut := sum_excessAt_eq_arrowSum_sub (G.toAssignment f) S
  have hin : 0 ≤ arrowSum (G.toAssignment f) Sᶜ S :=
    arrowSum_nonneg (fun _ _ e ↦ hf_nn ⟨_, _, e⟩) Sᶜ S
  have hout : arrowSum (G.toAssignment f) S Sᶜ ≤ arrowSum G.cap S Sᶜ :=
    arrowSum_mono (fun _ _ e ↦ hf_cap ⟨_, _, e⟩) S Sᶜ
  linarith

/-- **Observation 1 (`th:mcf_cps_relationship`, `main.tex:445-494`)**: Given any `α ∈ (0, 1)` and
`β ∈ (0, 1)` in a floor-ordered field `K` (such as `ℚ` or `ℝ`), there exists a finite simple
capacitated DAG `G = (V, E)`, a traffic matrix `T` routable in `E`, and an edge set `E' ⊆ E`
such that `E'` is the unique optimal MCPS-solution of `(G, cap, β)` while `α • T` is not routable
in `E'`. -/
theorem exists_mcps_not_routable {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
    {α β : K} (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : CapacitatedDigraph.{_, 0, 0} K V) (_ : ∀ u v, Fintype (G.Hom u v))
      (T : TrafficMatrix K V) (E' : Finset G.Edge),
      G.IsSimple ∧ G.IsDAG ∧
      G.IsRoutableIn Set.univ T ∧
      (∀ O : Finset G.Edge, G.IsMCPSOptimal β O ↔ O = E') ∧
      ¬ G.IsRoutableIn (E' : Set G.Edge) (T.scale hα0.le) := by
  classical
  let C : ℕ := Nat.ceil (2 * β / (1 - β))
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have hC_ge : 2 * β / (1 - β) ≤ (C : K) := Nat.le_ceil _
  have hC_pos : (0 : K) < (C : K) := lt_of_lt_of_le (div_pos (by linarith) h1β) hC_ge
  have hβC : β * ((C : K) + 1) ≤ (C : K) := by
    have hmul : 2 * β ≤ (C : K) * (1 - β) := (div_le_iff₀ h1β).1 hC_ge
    linarith
  let k : ℕ := Nat.ceil ((C : K) / α) + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hk_gt : (C : K) / α < (k : K) := by
    have h1 : (C : K) / α ≤ (Nat.ceil ((C : K) / α) : K) := Nat.le_ceil _
    have h2 : (Nat.ceil ((C : K) / α) : K) < (k : K) := by
      dsimp [k]; push_cast; linarith
    exact lt_of_le_of_lt h1 h2
  have hk_sq_gt : (C : K) < α * ((k : K) * (k : K)) := by
    have hk1 : (1 : K) ≤ (k : K) := by exact_mod_cast hk_pos
    have h1 : (C : K) < α * (k : K) := by
      have := (div_lt_iff₀ hα0).1 hk_gt
      linarith
    calc (C : K) < α * (k : K) := h1
      _ = α * (k : K) * 1 := (mul_one _).symm
      _ ≤ α * (k : K) * (k : K) := mul_le_mul_of_nonneg_left hk1 (by positivity)
      _ = α * ((k : K) * (k : K)) := mul_assoc _ _ _
  -- Build the Figure 1 capacitated digraph on `MCPSVertex k`.
  let Hom : MCPSVertex k → MCPSVertex k → Type := fun u v ↦ PLift (mcpsAdj k u v)
  have instFinHom : ∀ u v, Fintype (Hom u v) := fun u v ↦ by
    dsimp [Hom]
    by_cases h : mcpsAdj k u v
    · exact Fintype.ofEquiv Unit ⟨fun _ ↦ ⟨h⟩, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ rfl⟩
    · exact ⟨∅, fun a ↦ absurd a.down h⟩
  let capFn : TauCeti.Assignment Hom K := fun {u v} _ ↦
    match u, v with
    | .x _, .y _ => 1
    | _, _ => (C : K)
  let G : CapacitatedDigraph K (MCPSVertex k) :=
    { Hom := Hom
      loopless := fun v ↦ ⟨fun e ↦ by
        have := mcpsLayer_lt_of_adj e.down
        omega⟩
      cap := capFn
      cap_pos := fun {u v} _ ↦ by
        cases u <;> cases v <;> dsimp [capFn] <;> first | exact zero_lt_one | exact hC_pos }
  have hsimp : G.IsSimple := fun u v ↦ ⟨fun a b ↦ by cases a; cases b; rfl⟩
  have hdag : G.IsDAG := by
    intro v hv
    have hlt : ∀ a b, G.StrictReachableIn Set.univ a b → mcpsLayer a < mcpsLayer b := by
      intro a b hab
      induction hab with
      | single hstep => rcases hstep with ⟨e, -⟩; exact mcpsLayer_lt_of_adj e.down
      | tail _ hstep ih =>
        rcases hstep with ⟨e, -⟩
        exact lt_trans ih (mcpsLayer_lt_of_adj e.down)
    exact lt_irrefl _ (hlt v v hv)
  -- Traffic matrix `T`: demand 1 on `X × Y`, 0 elsewhere.
  let T : TrafficMatrix K (MCPSVertex k) :=
    { demand := fun u v ↦ match u, v with | .x _, .y _ => 1 | _, _ => 0
      nonneg := fun u v ↦ by cases u <;> cases v <;> norm_num
      diag_zero := fun v ↦ by cases v <;> rfl }
  -- Target optimal MCPS edge set `E'`: all edges NOT in `X × Y`.
  let isE' : G.Edge → Bool := fun e ↦
    match e.1, e.2.1 with
    | .x _, .y _ => false
    | _, _ => true
  let E' : Finset G.Edge := Finset.univ.filter (fun e ↦ isE' e = true)
  -- Step 1: `T` is routable in `Set.univ` by sending 1 directly along each `x_i → y_j`.
  have hT_rout : G.IsRoutableIn Set.univ T := by
    let f : MCPSVertex k → MCPSVertex k → G.Edge → K := fun s t e ↦
      match s, t with
      | .x i, .y j => singleEdgeFlow (G := G) ⟨.x i, .y j, ⟨trivial⟩⟩ 1 e
      | _, _ => 0
    refine ⟨f, fun s t e ↦ ?_, fun s t ↦ ?_, fun e ↦ ?_, fun _ h ↦ absurd (Set.mem_univ _) h⟩
    · cases s <;> cases t <;> dsimp [f, singleEdgeFlow]
      · exact le_rfl
      · split_ifs <;> norm_num
      all_goals exact le_rfl
    · cases s <;> cases t
      · exact G.flowConserves_zero _ _
      · exact G.flowConserves_singleEdgeFlow ⟨.x _, .y _, ⟨trivial⟩⟩ 1
      all_goals exact G.flowConserves_zero _ _
    · rcases e with ⟨u, v, a⟩
      by_cases huv : ∃ i j, u = .x i ∧ v = .y j
      · rcases huv with ⟨i, j, rfl, rfl⟩
        have hsum : ∑ s : MCPSVertex k, ∑ t : MCPSVertex k, f s t ⟨.x i, .y j, a⟩ = 1 := by
          have heq : ∀ s t : MCPSVertex k,
              f s t ⟨.x i, .y j, a⟩ = if s = .x i ∧ t = .y j then 1 else 0 := by
            intro s t
            cases s <;> cases t <;> dsimp [f, singleEdgeFlow]
            · simp
            · split_ifs with h1 h2 h2
              · rfl
              · exact absurd ⟨by cases h1; rfl, by cases h1; rfl⟩ h2
              · rcases h2 with ⟨hsi, htj⟩
                cases hsi; cases htj; cases a
                exact absurd rfl h1
              · rfl
            all_goals simp
          simp_rw [heq]
          have hinner : ∀ s : MCPSVertex k,
              (∑ t : MCPSVertex k, if s = .x i ∧ t = .y j then (1 : K) else 0) =
                if s = .x i then 1 else 0 := by
            intro s
            by_cases hs : s = .x i
            · simp [hs]
            · simp [hs]
          simp_rw [hinner]
          simp
        rw [hsum]; exact le_rfl
      · have hzero : ∀ s t : MCPSVertex k, f s t ⟨u, v, a⟩ = 0 := by
          intro s t
          cases s with
          | x i =>
            cases t with
            | y j =>
              dsimp [f, singleEdgeFlow]
              have hne : (⟨u, v, a⟩ : G.Edge) ≠ ⟨.x i, .y j, ⟨trivial⟩⟩ := fun h ↦
                huv ⟨i, j, congrArg (fun x : G.Edge ↦ x.1) h,
                  congrArg (fun x : G.Edge ↦ x.2.1) h⟩
              simp [hne]
            | _ => rfl
          | _ => rfl
        simp_rw [hzero]
        simp only [Finset.sum_const_zero]
        exact (G.cap_pos a).le
  -- Step 2: Every feasible MCPS solution `A` must contain `E'`.
  have hE'_sub : ∀ A : Finset G.Edge, G.IsMCPSFeasible β (A : Set G.Edge) → E' ⊆ A := by
    intro A hA e heE'
    have hC_rout : G.CanRouteSingle Set.univ e.1 e.2.1 (G.ecap e) :=
      ⟨singleEdgeFlow e (G.ecap e),
        fun a ↦ by
          dsimp [singleEdgeFlow]
          split_ifs
          · exact (G.ecap_pos e).le
          · exact le_rfl,
        G.flowConserves_singleEdgeFlow e (G.ecap e),
        fun a ↦ by
          dsimp [singleEdgeFlow]; split_ifs with h
          · subst h; exact le_rfl
          · exact (G.ecap_pos a).le,
        fun _ h ↦ absurd (Set.mem_univ _) h⟩
    obtain ⟨f, hf_nn, hf_cons, _, hf_supp⟩ := hA e.1 e.2.1 (G.ecap e) (G.ecap_pos e).le hC_rout
    have hreach : G.ReachableIn (A : Set G.Edge) e.1 e.2.1 :=
      G.reachableIn_of_flowConserves_pos (mul_pos hβ0 (G.ecap_pos e)) hf_nn hf_cons hf_supp
    obtain ⟨p, hp⟩ := G.reachableIn_iff_exists_arrowWalk.1 hreach
    -- For `e ∈ E'`, `mcpsLayer e.2.1 = mcpsLayer e.1 + 1`, so any walk from `e.1` to `e.2.1`
    -- has length 1 and must consist solely of `e`.
    have hlayer_diff : mcpsLayer e.2.1 = mcpsLayer e.1 + 1 := by
      rcases e with ⟨u, v, a⟩
      have ha := a.down
      have his := (Finset.mem_filter.1 heE').2
      cases u <;> cases v <;> simp [mcpsAdj, isE', mcpsLayer] at ha his ⊢
    have hlen_le : ∀ {a b : MCPSVertex k} (w : ArrowWalk G.Hom a b),
        mcpsLayer a + w.length ≤ mcpsLayer b := by
      intro a b w
      induction w with
      | nil => simp
      | cons q e' ih =>
        rename_i x y
        let q' : ArrowWalk G.Hom a x := q
        have ih' : mcpsLayer a + q'.length ≤ mcpsLayer x := ih
        have h1 : mcpsLayer x < mcpsLayer y := mcpsLayer_lt_of_adj e'.down
        have hlen : (ArrowWalk.cons q' e').length = q'.length + 1 := by
          rw [← ArrowWalk.length_arrows, ArrowWalk.arrows_cons, List.length_append,
            List.length_singleton, ArrowWalk.length_arrows]
        change mcpsLayer a + (ArrowWalk.cons q' e').length ≤ mcpsLayer y
        omega
    rcases e with ⟨u, v, a⟩
    have huv : u ≠ v := G.src_ne_tgt ⟨u, v, a⟩
    cases p with
    | nil => exact absurd rfl huv
    | cons q e' =>
      cases q with
      | nil =>
        have heq : (⟨u, v, e'⟩ : G.Edge) = ⟨u, v, a⟩ :=
          congrArg (fun x ↦ (⟨u, v, x⟩ : G.Edge)) ((hsimp u v).elim e' a)
        have hmem := hp ⟨u, v, e'⟩ (by simp [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil])
        exact heq ▸ hmem
      | cons q' e'' =>
        have h1 := hlen_le (ArrowWalk.cons (ArrowWalk.cons q' e'') e')
        have h2 : (ArrowWalk.cons (ArrowWalk.cons q' e'') e').length ≥ 2 := by
          rw [← ArrowWalk.length_arrows]
          simp only [ArrowWalk.arrows_cons, List.length_append, List.length_singleton]
          omega
        omega
  -- Helper: routing `d ∈ [0, C]` along a single edge `e ∈ E'`.
  have hroute_edge : ∀ (e : G.Edge), e ∈ E' → G.ecap e = (C : K) →
      ∀ d : K, 0 ≤ d → d ≤ (C : K) → G.CanRouteSingle (E' : Set G.Edge) e.1 e.2.1 d := by
    intro e heE' hcap d hd0 hdC
    refine ⟨singleEdgeFlow e d,
      fun a ↦ by
        dsimp [singleEdgeFlow]
        split_ifs
        · exact hd0
        · exact le_rfl,
      G.flowConserves_singleEdgeFlow e d,
      fun a ↦ by
        dsimp [singleEdgeFlow]; split_ifs with h
        · subst h; rw [hcap]; exact hdC
        · exact (G.ecap_pos a).le,
      fun a ha ↦ by
        have hne : a ≠ e := fun h ↦ ha (h ▸ heE')
        simp [singleEdgeFlow, hne]⟩
  -- Helper: routing `d ∈ [0, C]` along a simple path `p` in `E'` whose edges have cap `C`.
  have hroute_walk : ∀ {s t : MCPSVertex k} (p : ArrowWalk G.Hom s t),
      p.IsPath → (∀ a ∈ p.arrows, a ∈ E' ∧ G.ecap a = (C : K)) →
      ∀ d : K, 0 ≤ d → d ≤ (C : K) → G.CanRouteSingle (E' : Set G.Edge) s t d := by
    intro s t p hp_path hp_E' d hd0 hdC
    refine ⟨G.ofAssignment (walkAssignment p d),
      fun a ↦ walkAssignment_nonneg p hd0 a.1 a.2.1 a.2.2,
      G.flowConserves_walkAssignment p d,
      fun a ↦ by
        by_cases ha : a ∈ p.arrows
        · rw [CapacitatedDigraph.ofAssignment_apply,
            walkAssignment_eq_of_mem hp_path.nodup_arrows d ha, (hp_E' a ha).2]
          exact hdC
        · rw [CapacitatedDigraph.ofAssignment_apply, walkAssignment_eq_zero_of_notMem p d ha]
          exact (G.ecap_pos a).le,
      fun a ha ↦ by
        have hnot : a ∉ p.arrows := fun hm ↦ ha (hp_E' a hm).1
        rw [CapacitatedDigraph.ofAssignment_apply, walkAssignment_eq_zero_of_notMem p d hnot]⟩
  have hsum_empty : ∀ {u w : MCPSVertex k} (g : G.Hom u w → K),
      ¬ mcpsAdj k u w → ∑ e : G.Hom u w, g e = 0 := fun _ h ↦
    Finset.sum_eq_zero fun e _ ↦ absurd e.down h
  -- Step 3: `E'` is MCPS-feasible.
  have hE'_feas : G.IsMCPSFeasible β (E' : Set G.Edge) := by
    intro s t d hd0 ⟨f, hf_nn, hf_cons, hf_cap, _⟩
    by_cases hd : d = 0
    · subst hd
      refine ⟨0, fun _ ↦ le_rfl, by rw [mul_zero]; exact G.flowConserves_zero s t,
        fun e ↦ (G.ecap_pos e).le, fun _ _ ↦ rfl⟩
    have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
    by_cases hst : s = t
    · subst hst
      refine ⟨0, fun _ ↦ le_rfl, fun v ↦ ?_, fun e ↦ (G.ecap_pos e).le, fun _ _ ↦ rfl⟩
      have hzero : G.toAssignment (0 : G.Edge → K) = 0 := rfl
      rw [hzero, excessAt_zero, sub_self]
    have hreach : G.ReachableIn Set.univ s t :=
      G.reachableIn_of_flowConserves_pos hd_pos hf_nn hf_cons (fun _ h ↦ absurd (Set.mem_univ _) h)
    have hlayer_lt : mcpsLayer s < mcpsLayer t := by
      have hstrict : G.StrictReachableIn Set.univ s t :=
        (Relation.reflTransGen_iff_eq_or_transGen.1 hreach).resolve_left (Ne.symm hst)
      clear hf_cons hst hreach
      induction hstrict with
      | single hstep => rcases hstep with ⟨e, -⟩; exact mcpsLayer_lt_of_adj e.down
      | tail _ hstep ih => rcases hstep with ⟨e, -⟩; exact lt_trans ih (mcpsLayer_lt_of_adj e.down)
    -- Case split on `(s, t)` with `mcpsLayer s < mcpsLayer t`.
    cases s <;> cases t
    all_goals try (exfalso; dsimp only [mcpsLayer] at hlayer_lt; omega)
    · -- `(x i, y j)`: cut `S = {x i, z1, z2} ∪ {y j' | j' ≠ j}` has capacity `C + 1`.
      rename_i i j
      let S : Finset (MCPSVertex k) := Finset.univ.filter (fun v ↦
        v = .x i ∨ v = .z1 ∨ v = .z2 ∨ ∃ j', v = .y j' ∧ j' ≠ j)
      have hs : MCPSVertex.x i ∈ S := by simp [S]
      have ht : MCPSVertex.y j ∉ S := by simp [S]
      have hcut : arrowSum G.cap S Sᶜ = (C : K) + 1 := by
        rw [arrowSum_def]
        have hS : ∀ u ∈ S, ∑ w ∈ Sᶜ, ∑ e : G.Hom u w, G.cap e =
            if u = .x i then 1 else if u = .z2 then (C : K) else 0 := by
          intro u hu
          have hmem : u = .x i ∨ u = .z1 ∨ u = .z2 ∨ ∃ j', u = .y j' ∧ j' ≠ j :=
            (Finset.mem_filter.1 hu).2
          rcases hmem with rfl | rfl | rfl | ⟨j', rfl, _⟩
          · have hSc : ∀ w ∈ Sᶜ, ∑ e : G.Hom (.x i) w, G.cap e = if w = .y j then 1 else 0 := by
              intro w hw
              have hwnot : w ∉ S := Finset.mem_compl.1 hw
              cases w with
              | x i' => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
              | y j' =>
                by_cases hjj : j' = j
                · subst hjj
                  have hcard : Fintype.card (G.Hom (.x i) (.y j')) = 1 :=
                    Fintype.card_eq_one_iff.2 ⟨⟨trivial⟩, fun a ↦ by cases a; rfl⟩
                  simp [G, capFn, hcard]
                · exact absurd (by simp [S, hjj]) hwnot
              | z1 => exact absurd (by simp [S]) hwnot
              | z2 => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
            rw [Finset.sum_congr rfl hSc, Finset.sum_ite_eq' Sᶜ (.y j)]
            simp [ht]
          · refine Finset.sum_eq_zero fun w hw ↦ ?_
            have hwnot : w ∉ S := Finset.mem_compl.1 hw
            cases w with
            | z2 => exact absurd (by simp [S]) hwnot
            | x _ => exact hsum_empty _ (by simp [mcpsAdj])
            | y _ => exact hsum_empty _ (by simp [mcpsAdj])
            | z1 => exact hsum_empty _ (by simp [mcpsAdj])
          · have hSc : ∀ w ∈ Sᶜ, ∑ e : G.Hom .z2 w, G.cap e = if w = .y j then (C : K) else 0 := by
              intro w hw
              have hwnot : w ∉ S := Finset.mem_compl.1 hw
              cases w with
              | y j' =>
                by_cases hjj : j' = j
                · subst hjj
                  have hcard : Fintype.card (G.Hom .z2 (.y j')) = 1 :=
                    Fintype.card_eq_one_iff.2 ⟨⟨trivial⟩, fun a ↦ by cases a; rfl⟩
                  simp [G, capFn, hcard]
                · exact absurd (by simp [S, hjj]) hwnot
              | x _ => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
              | z1 => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
              | z2 => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
            rw [Finset.sum_congr rfl hSc, Finset.sum_ite_eq' Sᶜ (.y j)]
            simp [ht]
          · refine Finset.sum_eq_zero fun w _ ↦ ?_
            cases w <;> exact hsum_empty _ (by simp [mcpsAdj])
        rw [Finset.sum_congr rfl hS]
        have hz2 : MCPSVertex.z2 ∈ S := by simp [S]
        rw [Finset.sum_ite, Finset.sum_ite]
        have h1 : S.filter (fun u ↦ u = .x i) = {.x i} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hs, h⟩⟩
        have h2 : (S.filter (fun u ↦ u ≠ .x i)).filter (fun u ↦ u = .z2) = {.z2} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hz2, by simp [h]⟩, h⟩⟩
        rw [h1, h2]
        simp [add_comm]
      have hd_le : d ≤ (C : K) + 1 := hcut ▸ single_flow_le_cut G hf_nn hf_cons hf_cap S hs ht
      have hβd_le : β * d ≤ (C : K) :=
        (mul_le_mul_of_nonneg_left hd_le hβ0.le).trans hβC
      let e₁ : G.Hom (.x i) .z1 := ⟨trivial⟩
      let e₂ : G.Hom .z1 .z2 := ⟨trivial⟩
      let e₃ : G.Hom .z2 (.y j) := ⟨trivial⟩
      let p : ArrowWalk G.Hom (.x i) (.y j) := (((ArrowWalk.nil (.x i)).cons e₁).cons e₂).cons e₃
      refine hroute_walk p (G.isPath_of_isDAG hdag p) (fun a ha ↦ ?_) (β * d)
        (mul_nonneg hβ0.le hd0) hβd_le
      simp only [p, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_append,
        List.mem_singleton] at ha
      rcases ha with ((rfl | rfl) | rfl) <;>
        exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · -- `(x i, z1)`: cut `S = {x i} ∪ {y j | j}` has capacity `C`.
      rename_i i
      let S : Finset (MCPSVertex k) := Finset.univ.filter (fun v ↦ v = .x i ∨ ∃ j, v = .y j)
      have hs : MCPSVertex.x i ∈ S := by simp [S]
      have ht : MCPSVertex.z1 ∉ S := by simp [S]
      have hcut : arrowSum G.cap S Sᶜ = (C : K) := by
        rw [arrowSum_def]
        have hS : ∀ u ∈ S, ∑ w ∈ Sᶜ, ∑ e : G.Hom u w, G.cap e =
            if u = .x i then (C : K) else 0 := by
          intro u hu
          rcases (Finset.mem_filter.1 hu).2 with rfl | ⟨j, rfl⟩
          · have hSc : ∀ w ∈ Sᶜ, ∑ e : G.Hom (.x i) w, G.cap e =
                if w = .z1 then (C : K) else 0 := by
              intro w hw
              have hwnot : w ∉ S := Finset.mem_compl.1 hw
              cases w with
              | z1 =>
                have hcard : Fintype.card (G.Hom (.x i) .z1) = 1 :=
                  Fintype.card_eq_one_iff.2 ⟨⟨trivial⟩, fun a ↦ by cases a; rfl⟩
                simp [G, capFn, hcard]
              | y j => exact absurd (by simp [S]) hwnot
              | x _ => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
              | z2 => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
            rw [Finset.sum_congr rfl hSc, Finset.sum_ite_eq' Sᶜ .z1]
            simp [ht]
          · refine Finset.sum_eq_zero fun w _ ↦ ?_
            cases w <;> exact hsum_empty _ (by simp [mcpsAdj])
        rw [Finset.sum_congr rfl hS, Finset.sum_ite_eq' S (.x i)]
        simp [hs]
      have hd_le : d ≤ (C : K) := hcut ▸ single_flow_le_cut G hf_nn hf_cons hf_cap S hs ht
      have hβd_le : β * d ≤ (C : K) :=
        calc β * d ≤ 1 * d := mul_le_mul_of_nonneg_right hβ1.le hd0
          _ = d := one_mul d
          _ ≤ (C : K) := hd_le
      exact hroute_edge ⟨.x i, .z1, ⟨trivial⟩⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        rfl (β * d) (mul_nonneg hβ0.le hd0) hβd_le
    · -- `(x i, z2)`: cut `S = {x i, z1} ∪ {y j | j}` has capacity `C`.
      rename_i i
      let S : Finset (MCPSVertex k) :=
        Finset.univ.filter (fun v ↦ v = .x i ∨ v = .z1 ∨ ∃ j, v = .y j)
      have hs : MCPSVertex.x i ∈ S := by simp [S]
      have ht : MCPSVertex.z2 ∉ S := by simp [S]
      have hcut : arrowSum G.cap S Sᶜ = (C : K) := by
        rw [arrowSum_def]
        have hS : ∀ u ∈ S, ∑ w ∈ Sᶜ, ∑ e : G.Hom u w, G.cap e =
            if u = .z1 then (C : K) else 0 := by
          intro u hu
          rcases (Finset.mem_filter.1 hu).2 with rfl | rfl | ⟨j, rfl⟩
          · refine Finset.sum_eq_zero fun w hw ↦ ?_
            have hwnot : w ∉ S := Finset.mem_compl.1 hw
            cases w with
            | z1 => exact absurd (by simp [S]) hwnot
            | y j => exact absurd (by simp [S]) hwnot
            | x _ => exact hsum_empty _ (by simp [mcpsAdj])
            | z2 => exact hsum_empty _ (by simp [mcpsAdj])
          · have hSc : ∀ w ∈ Sᶜ, ∑ e : G.Hom .z1 w, G.cap e =
                if w = .z2 then (C : K) else 0 := by
              intro w hw
              cases w with
              | z2 =>
                have hcard : Fintype.card (G.Hom .z1 .z2) = 1 :=
                  Fintype.card_eq_one_iff.2 ⟨⟨trivial⟩, fun a ↦ by cases a; rfl⟩
                simp [G, capFn, hcard]
              | x _ => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
              | y _ => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
              | z1 => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
            rw [Finset.sum_congr rfl hSc, Finset.sum_ite_eq' Sᶜ .z2]
            simp [ht]
          · refine Finset.sum_eq_zero fun w _ ↦ ?_
            cases w <;> exact hsum_empty _ (by simp [mcpsAdj])
        rw [Finset.sum_congr rfl hS, Finset.sum_ite_eq' S .z1]
        have hz1 : MCPSVertex.z1 ∈ S := by simp [S]
        simp [hz1]
      have hd_le : d ≤ (C : K) := hcut ▸ single_flow_le_cut G hf_nn hf_cons hf_cap S hs ht
      have hβd_le : β * d ≤ (C : K) :=
        calc β * d ≤ 1 * d := mul_le_mul_of_nonneg_right hβ1.le hd0
          _ = d := one_mul d
          _ ≤ (C : K) := hd_le
      let e₁ : G.Hom (.x i) .z1 := ⟨trivial⟩
      let e₂ : G.Hom .z1 .z2 := ⟨trivial⟩
      let p : ArrowWalk G.Hom (.x i) .z2 := ((ArrowWalk.nil (.x i)).cons e₁).cons e₂
      refine hroute_walk p (G.isPath_of_isDAG hdag p) (fun a ha ↦ ?_) (β * d)
        (mul_nonneg hβ0.le hd0) hβd_le
      simp only [p, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_append,
        List.mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · -- `(z1, y j)`: cut `S = {z1}` has capacity `C`.
      rename_i j
      let S : Finset (MCPSVertex k) := {.z1}
      have hs : MCPSVertex.z1 ∈ S := Finset.mem_singleton_self _
      have ht : MCPSVertex.y j ∉ S := by simp [S]
      have hcut : arrowSum G.cap S Sᶜ = (C : K) := by
        rw [arrowSum_def, Finset.sum_singleton]
        have hSc : ∀ w ∈ Sᶜ, ∑ e : G.Hom .z1 w, G.cap e = if w = .z2 then (C : K) else 0 := by
          intro w _
          cases w with
          | z2 =>
            have hcard : Fintype.card (G.Hom .z1 .z2) = 1 :=
              Fintype.card_eq_one_iff.2 ⟨⟨trivial⟩, fun a ↦ by cases a; rfl⟩
            simp [G, capFn, hcard]
          | x _ => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
          | y _ => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
          | z1 => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
        rw [Finset.sum_congr rfl hSc, Finset.sum_ite_eq' Sᶜ .z2]
        have hz2 : MCPSVertex.z2 ∈ Sᶜ := by simp [S]
        simp [hz2]
      have hd_le : d ≤ (C : K) := hcut ▸ single_flow_le_cut G hf_nn hf_cons hf_cap S hs ht
      have hβd_le : β * d ≤ (C : K) :=
        calc β * d ≤ 1 * d := mul_le_mul_of_nonneg_right hβ1.le hd0
          _ = d := one_mul d
          _ ≤ (C : K) := hd_le
      let e₁ : G.Hom .z1 .z2 := ⟨trivial⟩
      let e₂ : G.Hom .z2 (.y j) := ⟨trivial⟩
      let p : ArrowWalk G.Hom .z1 (.y j) := ((ArrowWalk.nil .z1).cons e₁).cons e₂
      refine hroute_walk p (G.isPath_of_isDAG hdag p) (fun a ha ↦ ?_) (β * d)
        (mul_nonneg hβ0.le hd0) hβd_le
      simp only [p, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_append,
        List.mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · -- `(z1, z2)`: cut `S = {z1}` has capacity `C`.
      let S : Finset (MCPSVertex k) := {.z1}
      have hs : MCPSVertex.z1 ∈ S := Finset.mem_singleton_self _
      have ht : MCPSVertex.z2 ∉ S := by simp [S]
      have hcut : arrowSum G.cap S Sᶜ = (C : K) := by
        rw [arrowSum_def, Finset.sum_singleton]
        have hSc : ∀ w ∈ Sᶜ, ∑ e : G.Hom .z1 w, G.cap e = if w = .z2 then (C : K) else 0 := by
          intro w _
          cases w with
          | z2 =>
            have hcard : Fintype.card (G.Hom .z1 .z2) = 1 :=
              Fintype.card_eq_one_iff.2 ⟨⟨trivial⟩, fun a ↦ by cases a; rfl⟩
            simp [G, capFn, hcard]
          | x _ => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
          | y _ => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
          | z1 => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
        rw [Finset.sum_congr rfl hSc, Finset.sum_ite_eq' Sᶜ .z2]
        simp [ht]
      have hd_le : d ≤ (C : K) := hcut ▸ single_flow_le_cut G hf_nn hf_cons hf_cap S hs ht
      have hβd_le : β * d ≤ (C : K) :=
        calc β * d ≤ 1 * d := mul_le_mul_of_nonneg_right hβ1.le hd0
          _ = d := one_mul d
          _ ≤ (C : K) := hd_le
      exact hroute_edge ⟨.z1, .z2, ⟨trivial⟩⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        rfl (β * d) (mul_nonneg hβ0.le hd0) hβd_le
    · -- `(z2, y j)`: cut `S = {z2} ∪ {y j' | j' ≠ j}` has capacity `C`.
      rename_i j
      let S : Finset (MCPSVertex k) :=
        Finset.univ.filter (fun v ↦ v = .z2 ∨ ∃ j', v = .y j' ∧ j' ≠ j)
      have hs : MCPSVertex.z2 ∈ S := by simp [S]
      have ht : MCPSVertex.y j ∉ S := by simp [S]
      have hcut : arrowSum G.cap S Sᶜ = (C : K) := by
        rw [arrowSum_def]
        have hS : ∀ u ∈ S, ∑ w ∈ Sᶜ, ∑ e : G.Hom u w, G.cap e =
            if u = .z2 then (C : K) else 0 := by
          intro u hu
          rcases (Finset.mem_filter.1 hu).2 with rfl | ⟨j', rfl, _⟩
          · have hSc : ∀ w ∈ Sᶜ, ∑ e : G.Hom .z2 w, G.cap e =
                if w = .y j then (C : K) else 0 := by
              intro w hw
              have hwnot : w ∉ S := Finset.mem_compl.1 hw
              cases w with
              | y j' =>
                by_cases hjj : j' = j
                · subst hjj
                  have hcard : Fintype.card (G.Hom .z2 (.y j')) = 1 :=
                    Fintype.card_eq_one_iff.2 ⟨⟨trivial⟩, fun a ↦ by cases a; rfl⟩
                  simp [G, capFn, hcard]
                · exact absurd (by simp [S, hjj]) hwnot
              | x _ => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
              | z1 => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
              | z2 => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
            rw [Finset.sum_congr rfl hSc, Finset.sum_ite_eq' Sᶜ (.y j)]
            simp [ht]
          · refine Finset.sum_eq_zero fun w _ ↦ ?_
            cases w <;> exact hsum_empty _ (by simp [mcpsAdj])
        rw [Finset.sum_congr rfl hS, Finset.sum_ite_eq' S .z2]
        simp [hs]
      have hd_le : d ≤ (C : K) := hcut ▸ single_flow_le_cut G hf_nn hf_cons hf_cap S hs ht
      have hβd_le : β * d ≤ (C : K) :=
        calc β * d ≤ 1 * d := mul_le_mul_of_nonneg_right hβ1.le hd0
          _ = d := one_mul d
          _ ≤ (C : K) := hd_le
      exact hroute_edge ⟨.z2, .y j, ⟨trivial⟩⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        rfl (β * d) (mul_nonneg hβ0.le hd0) hβd_le
  -- Step 4: `E'` is the unique optimal MCPS solution.
  have hE'_unique : ∀ O : Finset G.Edge, G.IsMCPSOptimal β O ↔ O = E' := by
    intro O
    constructor
    · rintro ⟨hO_feas, hO_min⟩
      exact (Finset.eq_of_subset_of_card_le (hE'_sub O hO_feas) (hO_min E' hE'_feas)).symm
    · rintro rfl
      exact ⟨hE'_feas, fun A hA ↦ Finset.card_le_card (hE'_sub A hA)⟩
  -- Step 5: `α • T` is not routable in `E'` (bottleneck edge `z1 → z2` has capacity `C < α k²`).
  have hnot_rout : ¬ G.IsRoutableIn (E' : Set G.Edge) (T.scale hα0.le) := by
    rintro ⟨f, hf_nn, hf_cons, hf_cap, hf_supp⟩
    let S : Finset (MCPSVertex k) := Finset.univ.filter (fun v ↦ v = .z1 ∨ ∃ i, v = .x i)
    let ez : G.Edge := ⟨.z1, .z2, ⟨trivial⟩⟩
    have hflow_ge : ∀ i j : Fin k, α ≤ f (.x i) (.y j) ez := by
      intro i j
      have hs : MCPSVertex.x i ∈ S := by simp [S]
      have ht : MCPSVertex.y j ∉ S := by simp [S]
      have hsum_excess : ∑ v ∈ S, excessAt (G.toAssignment (f (.x i) (.y j))) v = -α := by
        have hterm : ∀ v ∈ S, excessAt (G.toAssignment (f (.x i) (.y j))) v =
            if v = .x i then -α else 0 := by
          intro v hv
          rw [hf_cons (.x i) (.y j) v]
          have hvt : v ≠ .y j := fun h ↦ ht (h ▸ hv)
          simp only [TrafficMatrix.scale_demand, T, mul_one, hvt, ↓reduceIte, zero_sub]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S (.x i)]
        simp [hs]
      have hcut := sum_excessAt_eq_arrowSum_sub (G.toAssignment (f (.x i) (.y j))) S
      have hin : 0 ≤ arrowSum (G.toAssignment (f (.x i) (.y j))) Sᶜ S :=
        arrowSum_nonneg (fun _ _ e ↦ hf_nn _ _ ⟨_, _, e⟩) Sᶜ S
      have hout : arrowSum (G.toAssignment (f (.x i) (.y j))) S Sᶜ = f (.x i) (.y j) ez := by
        rw [arrowSum_def]
        have hS : ∀ u ∈ S, ∑ w ∈ Sᶜ, ∑ e : G.Hom u w, G.toAssignment (f (.x i) (.y j)) e =
            if u = .z1 then f (.x i) (.y j) ez else 0 := by
          intro u hu
          rcases (Finset.mem_filter.1 hu).2 with rfl | ⟨i', rfl⟩
          · have hSc : ∀ w ∈ Sᶜ, ∑ e : G.Hom .z1 w, G.toAssignment (f (.x i) (.y j)) e =
                if w = .z2 then f (.x i) (.y j) ez else 0 := by
              intro w _
              cases w with
              | z2 =>
                have hcard : (Finset.univ : Finset (G.Hom .z1 .z2)) = {⟨trivial⟩} := by
                  ext a; cases a; simp
                rw [hcard, Finset.sum_singleton]; rfl
              | x _ => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
              | y _ => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
              | z1 => simp only [reduceCtorEq, ↓reduceIte]; exact hsum_empty _ (by simp [mcpsAdj])
            rw [Finset.sum_congr rfl hSc, Finset.sum_ite_eq' Sᶜ .z2]
            have hz2 : MCPSVertex.z2 ∈ Sᶜ := by simp [S]
            simp [hz2]
          · refine Finset.sum_eq_zero fun w hw ↦ Finset.sum_eq_zero fun e _ ↦ ?_
            have hwnot : w ∉ S := Finset.mem_compl.1 hw
            cases w with
            | y j' =>
              have hnotE' : (⟨.x i', .y j', e⟩ : G.Edge) ∉ (E' : Set G.Edge) := by
                simp [E', isE']
              exact hf_supp ⟨.x i', .y j', e⟩ hnotE' (.x i) (.y j)
            | z1 => exact absurd (by simp [S]) hwnot
            | x _ => exact absurd e.down (by simp [mcpsAdj])
            | z2 => exact absurd e.down (by simp [mcpsAdj])
        rw [Finset.sum_congr rfl hS, Finset.sum_ite_eq' S .z1]
        have hz1 : MCPSVertex.z1 ∈ S := by simp [S]
        simp [hz1]
      linarith
    have hsum_ge : α * ((k : K) * (k : K)) ≤ ∑ s : MCPSVertex k, ∑ t : MCPSVertex k, f s t ez := by
      have h1 : α * ((k : K) * (k : K)) = ∑ _i : Fin k, ∑ _j : Fin k, α := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [h1]
      calc ∑ _i : Fin k, ∑ _j : Fin k, α
          ≤ ∑ i : Fin k, ∑ j : Fin k, f (.x i) (.y j) ez :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hflow_ge i j
        _ ≤ ∑ s : MCPSVertex k, ∑ t : MCPSVertex k, f s t ez := by
            have hinjX : Function.Injective (MCPSVertex.x : Fin k → MCPSVertex k) :=
              fun _ _ h ↦ MCPSVertex.x.inj h
            have hinjY : Function.Injective (MCPSVertex.y : Fin k → MCPSVertex k) :=
              fun _ _ h ↦ MCPSVertex.y.inj h
            calc ∑ i : Fin k, ∑ j : Fin k, f (.x i) (.y j) ez
                = ∑ s ∈ Finset.univ.image MCPSVertex.x, ∑ j : Fin k, f s (.y j) ez := by
                  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinjX h)]
              _ ≤ ∑ s : MCPSVertex k, ∑ j : Fin k, f s (.y j) ez :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _ _)
              _ = ∑ s : MCPSVertex k, ∑ t ∈ Finset.univ.image MCPSVertex.y, f s t ez := by
                  refine Finset.sum_congr rfl fun s _ ↦ ?_
                  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinjY h)]
              _ ≤ ∑ s : MCPSVertex k, ∑ t : MCPSVertex k, f s t ez :=
                  Finset.sum_le_sum fun s _ ↦
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun _ _ _ ↦ hf_nn _ _ _)
    have hcap_ez : ∑ s : MCPSVertex k, ∑ t : MCPSVertex k, f s t ez ≤ (C : K) := hf_cap ez
    linarith
  exact ⟨MCPSVertex k, inferInstance, inferInstance, G, instFinHom, T, E',
    hsimp, hdag, hT_rout, hE'_unique, hnot_rout⟩

/-! ### Figure 2 Counterexample (`fig:mcfs_may_not_contain_med`): Cyclic digraphs -/

/-- Adjacency predicate for the 5-vertex Figure 2 digraph (`main.tex:524-553`):
vertices `0=a, 1=b, 2=c, 3=d, 4=e`; black 5-cycle `0→1→4→3→2→0` plus orange edges `0→3, 3→1`. -/
private def fig2Adj : Fin 5 → Fin 5 → Bool
  | 0, 1 => true
  | 1, 4 => true
  | 4, 3 => true
  | 3, 2 => true
  | 2, 0 => true
  | 0, 3 => true
  | 3, 1 => true
  | _, _ => false

/-- **Figure 2 counterexample (`fig:mcfs_may_not_contain_med`, `main.tex:516-553`)**:
In general (cyclic) digraphs, an optimal MMCFS solution need not contain the unique MED.
Here `G` has 5 vertices, 7 unit-capacity edges, `α = 1/2`, unique MED `M` of size 5 (the
directed 5-cycle), and an optimal MMCFS solution `O` of size 6 not containing `M`. -/
theorem exists_cyclic_mmcfs_not_containing_med {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (G : CapacitatedDigraph.{_, 0, 0} K (Fin 5)) (_ : ∀ u v, Fintype (G.Hom u v))
      (M O : Finset G.Edge),
      G.IsSimple ∧
      (∀ e : G.Edge, G.ecap e = 1) ∧
      (∀ M' : Finset G.Edge, G.IsMED M' ↔ M' = M) ∧
      G.IsMMCFSOptimal (α := (1 : K) / 2) (by norm_num) O ∧
      ¬ (M ⊆ O) := by
  classical
  let Hom : Fin 5 → Fin 5 → Type := fun u v ↦ PLift (fig2Adj u v = true)
  have instFinHom : ∀ u v, Fintype (Hom u v) := fun u v ↦ by
    dsimp [Hom]
    by_cases h : fig2Adj u v = true
    · exact Fintype.ofEquiv Unit ⟨fun _ ↦ ⟨h⟩, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ rfl⟩
    · exact ⟨∅, fun a ↦ absurd a.down h⟩
  let G : CapacitatedDigraph K (Fin 5) :=
    { Hom := Hom
      loopless := fun v ↦ ⟨fun e ↦ by fin_cases v <;> exact absurd e.down (by decide)⟩
      cap := fun _ _ _ ↦ 1
      cap_pos := fun _ ↦ zero_lt_one }
  have hsimp : G.IsSimple := fun u v ↦ ⟨fun a b ↦ by cases a; cases b; rfl⟩
  let e01 : G.Edge := ⟨0, 1, ⟨by decide⟩⟩
  let e14 : G.Edge := ⟨1, 4, ⟨by decide⟩⟩
  let e43 : G.Edge := ⟨4, 3, ⟨by decide⟩⟩
  let e32 : G.Edge := ⟨3, 2, ⟨by decide⟩⟩
  let e20 : G.Edge := ⟨2, 0, ⟨by decide⟩⟩
  let e03 : G.Edge := ⟨0, 3, ⟨by decide⟩⟩
  let e31 : G.Edge := ⟨3, 1, ⟨by decide⟩⟩
  let M : Finset G.Edge := {e01, e14, e43, e32, e20}
  let O : Finset G.Edge := {e14, e43, e32, e20, e03, e31}
  have hall_edges : ∀ e : G.Edge,
      e = e01 ∨ e = e14 ∨ e = e43 ∨ e = e32 ∨ e = e20 ∨ e = e03 ∨ e = e31 := by
    rintro ⟨u, v, ⟨h⟩⟩
    fin_cases u <;> fin_cases v <;> simp [fig2Adj] at h <;>
      first | left; rfl | right; left; rfl | right; right; left; rfl |
        right; right; right; left; rfl | right; right; right; right; left; rfl |
        right; right; right; right; right; left; rfl |
        right; right; right; right; right; right; rfl
  have hne_edge : ∀ {a b : G.Edge}, a.1 ≠ b.1 ∨ a.2.1 ≠ b.2.1 → a ≠ b := by
    rintro a b (h | h) rfl <;> exact h rfl
  have hex_first : ∀ {u v : Fin 5} (p : ArrowWalk G.Hom u v), u ≠ v →
      ∃ a ∈ p.arrows, a.1 = u := by
    intro u v p
    induction p with
    | nil => intro h; exact absurd rfl h
    | cons q e' ih =>
      rename_i y z
      intro hne
      by_cases hxy : u = y
      · subst hxy
        exact ⟨⟨u, z, e'⟩,
          by rw [ArrowWalk.arrows_cons, List.mem_append]; exact Or.inr (by simp), rfl⟩
      · obtain ⟨a, ha, ha1⟩ := ih hxy
        exact ⟨a, by rw [ArrowWalk.arrows_cons, List.mem_append]; exact Or.inl ha, ha1⟩
  have hex_last : ∀ {u v : Fin 5} (p : ArrowWalk G.Hom u v), u ≠ v →
      ∃ a ∈ p.arrows, a.2.1 = v := by
    intro u v p hne
    cases p with
    | nil => exact absurd rfl hne
    | cons q e' =>
      rename_i y
      exact ⟨⟨y, v, e'⟩,
        by rw [ArrowWalk.arrows_cons, List.mem_append]; exact Or.inr (by simp), rfl⟩
  -- Helper: in any reachability-preserving `A`, edges `e14, e43, e32, e20` are forced.
  have hforced : ∀ A : Finset G.Edge, G.PreservesReachability (A : Set G.Edge) →
      e14 ∈ A ∧ e43 ∈ A ∧ e32 ∈ A ∧ e20 ∈ A := by
    intro A hA
    -- Every `v ≠ u` is reachable in `G` (since `M` is a Hamiltonian cycle).
    have hM_reach : ∀ u v : Fin 5, G.ReachableIn (M : Set G.Edge) u v := by
      have h01 : G.ReachableIn (M : Set G.Edge) 0 1 :=
        CapacitatedDigraph.reachableIn_of_edge (e := e01) (by simp [M])
      have h14 : G.ReachableIn (M : Set G.Edge) 1 4 :=
        CapacitatedDigraph.reachableIn_of_edge (e := e14) (by simp [M])
      have h43 : G.ReachableIn (M : Set G.Edge) 4 3 :=
        CapacitatedDigraph.reachableIn_of_edge (e := e43) (by simp [M])
      have h32 : G.ReachableIn (M : Set G.Edge) 3 2 :=
        CapacitatedDigraph.reachableIn_of_edge (e := e32) (by simp [M])
      have h20 : G.ReachableIn (M : Set G.Edge) 2 0 :=
        CapacitatedDigraph.reachableIn_of_edge (e := e20) (by simp [M])
      intro u v
      fin_cases u <;> fin_cases v <;>
        first
        | exact Relation.ReflTransGen.refl
        | exact h01 | exact h14 | exact h43 | exact h32 | exact h20
        | exact h01.trans h14 | exact (h01.trans h14).trans h43
        | exact ((h01.trans h14).trans h43).trans h32
        | exact h14.trans h43 | exact (h14.trans h43).trans h32
        | exact ((h14.trans h43).trans h32).trans h20
        | exact h43.trans h32 | exact (h43.trans h32).trans h20
        | exact ((h43.trans h32).trans h20).trans h01
        | exact h32.trans h20 | exact (h32.trans h20).trans h01
        | exact ((h32.trans h20).trans h01).trans h14
        | exact h20.trans h01 | exact (h20.trans h01).trans h14
        | exact ((h20.trans h01).trans h14).trans h43
    -- A forced edge `e = (u, v)` is the unique outgoing edge of `u` (or unique incoming of `v`).
    have hA_reach : ∀ u v : Fin 5, G.ReachableIn (A : Set G.Edge) u v := fun u v ↦
      (hA u v).1 (CapacitatedDigraph.reachableIn_mono (Set.subset_univ _) (hM_reach u v))
    have hmust_out : ∀ (e : G.Edge), (∀ a : G.Edge, a.1 = e.1 → a = e) → e ∈ A := by
      intro e huniq
      obtain ⟨p, hp⟩ := G.reachableIn_iff_exists_arrowWalk.1 (hA_reach e.1 e.2.1)
      obtain ⟨a, ha, ha1⟩ := hex_first p (G.src_ne_tgt e)
      rw [← huniq a ha1]
      exact hp a ha
    refine ⟨hmust_out e14 ?_, hmust_out e43 ?_, ?_, hmust_out e20 ?_⟩
    · intro a ha; rcases hall_edges a with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [e14, e01, e43, e32, e20, e03, e31] at ha ⊢
    · intro a ha; rcases hall_edges a with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [e14, e01, e43, e32, e20, e03, e31] at ha ⊢
    · -- `e32` is the unique incoming edge of `2`.
      obtain ⟨p, hp⟩ := G.reachableIn_iff_exists_arrowWalk.1 (hA_reach 3 2)
      obtain ⟨a, ha, ha2⟩ := hex_last p (by decide)
      have heq : a = e32 := by
        rcases hall_edges a with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [e14, e01, e43, e32, e20, e03, e31] at ha2 ⊢
      rw [← heq]
      exact hp a ha
    · intro a ha; rcases hall_edges a with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [e14, e01, e43, e32, e20, e03, e31] at ha ⊢
  -- Any reachability-preserving `A` contains either `M` (if `e01 ∈ A`) or `O` (if `e01 ∉ A`).
  have hA_dichotomy : ∀ A : Finset G.Edge, G.PreservesReachability (A : Set G.Edge) →
      M ⊆ A ∨ O ⊆ A := by
    intro A hA
    obtain ⟨h14, h43, h32, h20⟩ := hforced A hA
    by_cases h01 : e01 ∈ A
    · left
      intro x hx
      simp only [M, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    · right
      -- Without `e01`, `e03` is the unique outgoing edge of `0` in `A`, and `e31` is the unique
      -- incoming edge of `1` in `A`.
      have h03 : e03 ∈ A := by
        obtain ⟨p, hp⟩ := G.reachableIn_iff_exists_arrowWalk.1
          ((hA 0 3).1 (CapacitatedDigraph.reachableIn_of_edge (e := e03) (Set.mem_univ e03)))
        obtain ⟨a, ha, ha1⟩ := hex_first p (by decide)
        have haA : a ∈ A := hp a ha
        rcases hall_edges a with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd haA h01
        · exact absurd ha1 (by simp [e14])
        · exact absurd ha1 (by simp [e43])
        · exact absurd ha1 (by simp [e32])
        · exact absurd ha1 (by simp [e20])
        · exact haA
        · exact absurd ha1 (by simp [e31])
      have h31 : e31 ∈ A := by
        obtain ⟨p, hp⟩ := G.reachableIn_iff_exists_arrowWalk.1
          ((hA 3 1).1 (CapacitatedDigraph.reachableIn_of_edge (e := e31) (Set.mem_univ e31)))
        obtain ⟨a, ha, ha2⟩ := hex_last p (by decide)
        have haA : a ∈ A := hp a ha
        rcases hall_edges a with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd haA h01
        · exact absurd ha2 (by simp [e14])
        · exact absurd ha2 (by simp [e43])
        · exact absurd ha2 (by simp [e32])
        · exact absurd ha2 (by simp [e20])
        · exact absurd ha2 (by simp [e03])
        · exact haA
      intro x hx
      simp only [O, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hM_card : M.card = 5 := by
    have hnd : [e01, e14, e43, e32, e20].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hne_edge (Or.inl (by simp [e01, e14])), hne_edge (Or.inl (by simp [e01, e43])),
        hne_edge (Or.inl (by simp [e01, e32])), hne_edge (Or.inl (by simp [e01, e20]))⟩,
        ⟨hne_edge (Or.inl (by simp [e14, e43])), hne_edge (Or.inl (by simp [e14, e32])),
        hne_edge (Or.inl (by simp [e14, e20]))⟩,
        ⟨hne_edge (Or.inl (by simp [e43, e32])), hne_edge (Or.inl (by simp [e43, e20]))⟩,
        hne_edge (Or.inl (by dsimp [e32, e20]; decide))⟩
    simpa [M] using List.toFinset_card_of_nodup hnd
  have hO_card : O.card = 6 := by
    have hnd : [e14, e43, e32, e20, e03, e31].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hne_edge (Or.inl (by simp [e14, e43])), hne_edge (Or.inl (by simp [e14, e32])),
        hne_edge (Or.inl (by simp [e14, e20])), hne_edge (Or.inl (by simp [e14, e03])),
        hne_edge (Or.inl (by simp [e14, e31]))⟩,
        ⟨hne_edge (Or.inl (by simp [e43, e32])), hne_edge (Or.inl (by simp [e43, e20])),
        hne_edge (Or.inl (by simp [e43, e03])), hne_edge (Or.inl (by simp [e43, e31]))⟩,
        ⟨hne_edge (Or.inl (by dsimp [e32, e20]; decide)),
        hne_edge (Or.inl (by simp [e32, e03])),
        hne_edge (Or.inr (by simp [e32, e31]))⟩,
        ⟨hne_edge (Or.inl (by simp [e20, e03])), hne_edge (Or.inl (by simp [e20, e31]))⟩,
        hne_edge (Or.inl (by dsimp [e03, e31]; decide))⟩
    simpa [O] using List.toFinset_card_of_nodup hnd
  -- `M` preserves reachability (every edge `(u, v)` has a path in `M`).
  have hM_pres : G.PreservesReachability (M : Set G.Edge) := by
    rw [CapacitatedDigraph.preservesReachability_iff_edges]
    intro e
    have h01 : G.ReachableIn (M : Set G.Edge) 0 1 :=
      CapacitatedDigraph.reachableIn_of_edge (e := e01) (by simp [M])
    have h14 : G.ReachableIn (M : Set G.Edge) 1 4 :=
      CapacitatedDigraph.reachableIn_of_edge (e := e14) (by simp [M])
    have h43 : G.ReachableIn (M : Set G.Edge) 4 3 :=
      CapacitatedDigraph.reachableIn_of_edge (e := e43) (by simp [M])
    have h32 : G.ReachableIn (M : Set G.Edge) 3 2 :=
      CapacitatedDigraph.reachableIn_of_edge (e := e32) (by simp [M])
    have h20 : G.ReachableIn (M : Set G.Edge) 2 0 :=
      CapacitatedDigraph.reachableIn_of_edge (e := e20) (by simp [M])
    rcases hall_edges e with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h01
    · exact h14
    · exact h43
    · exact h32
    · exact h20
    · exact (h01.trans h14).trans h43
    · exact (h32.trans h20).trans h01
  -- Therefore `M` is the unique MED.
  have hM_unique : ∀ M' : Finset G.Edge, G.IsMED M' ↔ M' = M := by
    intro M'
    constructor
    · rintro ⟨hM'_pres, hM'_min⟩
      rcases hA_dichotomy M' hM'_pres with hsub | hsub
      · exact (Finset.eq_of_subset_of_card_le hsub (hM'_min M hM_pres)).symm
      · have h1 := Finset.card_le_card hsub
        have h2 := hM'_min M hM_pres
        omega
    · rintro rfl
      refine ⟨hM_pres, fun B hB ↦ ?_⟩
      rcases hA_dichotomy B hB with hsub | hsub
      · exact Finset.card_le_card hsub
      · have := Finset.card_le_card hsub; omega
  -- `O` is MMCFS-feasible for `α = 1/2`: route `e01` on `e03 → e31`, and all `e ∈ O` on `e`.
  have hO_feas : G.IsMMCFSFeasible (α := (1 : K) / 2) (by norm_num) (O : Set G.Edge) := by
    rw [G.isMMCFSFeasible_iff_isEdgeRoutableIn (by norm_num) (O : Set G.Edge)]
    let f : G.Edge → G.Edge → K := fun c e ↦
      if c = e01 then
        CapacitatedDigraph.singleEdgeFlow e03 (1 / 2) e +
          CapacitatedDigraph.singleEdgeFlow e31 (1 / 2) e
      else CapacitatedDigraph.singleEdgeFlow c (1 / 2) e
    refine ⟨f, fun c e ↦ ?_, fun c ↦ ?_, fun e ↦ ?_, fun e he c ↦ ?_⟩
    · dsimp only [f]
      split_ifs
      · exact add_nonneg (CapacitatedDigraph.singleEdgeFlow_nonneg (by norm_num) e)
          (CapacitatedDigraph.singleEdgeFlow_nonneg (by norm_num) e)
      · exact CapacitatedDigraph.singleEdgeFlow_nonneg (by norm_num) e
    · change G.FlowConserves c.1 c.2.1 ((1 : K) / 2 * G.ecap c) (f c)
      have hc : (1 : K) / 2 * G.ecap c = 1 / 2 := by
        rcases c with ⟨u, v, a⟩; simp [G]
      rw [hc]
      by_cases h01 : c = e01
      · subst h01
        intro v
        have hf : f e01 = CapacitatedDigraph.singleEdgeFlow e03 (1 / 2) +
            CapacitatedDigraph.singleEdgeFlow e31 (1 / 2) := by
          ext a; simp [f]
        rw [hf]
        have hadd : G.toAssignment (CapacitatedDigraph.singleEdgeFlow e03 (1 / 2) +
            CapacitatedDigraph.singleEdgeFlow e31 (1 / 2)) =
            G.toAssignment (CapacitatedDigraph.singleEdgeFlow e03 (1 / 2)) +
              G.toAssignment (CapacitatedDigraph.singleEdgeFlow e31 (1 / 2)) := rfl
        rw [hadd, excessAt_add, G.flowConserves_singleEdgeFlow e03 (1 / 2) v,
          G.flowConserves_singleEdgeFlow e31 (1 / 2) v]
        fin_cases v <;> norm_num [e01, e03, e31]
      · have hf : f c = CapacitatedDigraph.singleEdgeFlow c (1 / 2) := by ext a; simp [f, h01]
        rw [hf]; exact G.flowConserves_singleEdgeFlow c (1 / 2)
    · have hcap1 : G.ecap e = 1 := rfl
      rw [hcap1, ← Finset.add_sum_erase _ _ (Finset.mem_univ e01)]
      have hfirst : f e01 e ≤ (1 : K) / 2 := by
        have hne : e03 ≠ e31 := hne_edge (Or.inl (by dsimp [e03, e31]; decide))
        dsimp only [f]
        simp only [↓reduceIte]
        by_cases h1 : e = e03
        · subst h1; simp only [CapacitatedDigraph.singleEdgeFlow_self,
            CapacitatedDigraph.singleEdgeFlow_of_ne _ hne, add_zero, le_rfl]
        · by_cases h2 : e = e31
          · subst h2; simp only [CapacitatedDigraph.singleEdgeFlow_of_ne _ h1,
              CapacitatedDigraph.singleEdgeFlow_self, zero_add, le_rfl]
          · simp only [CapacitatedDigraph.singleEdgeFlow_of_ne _ h1,
              CapacitatedDigraph.singleEdgeFlow_of_ne _ h2, add_zero]
            norm_num
      have hrest : ∑ c ∈ Finset.univ.erase e01, f c e ≤ (1 : K) / 2 := by
        have hcongr : ∑ c ∈ Finset.univ.erase e01, f c e =
            ∑ c ∈ Finset.univ.erase e01, if c = e then (1 : K) / 2 else 0 := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hne : c ≠ e01 := (Finset.mem_erase.1 hc).1
          simp [f, hne, CapacitatedDigraph.singleEdgeFlow_eq_ite, eq_comm]
        rw [hcongr, Finset.sum_ite_eq']
        split_ifs <;> norm_num
      linarith
    · have hne_O : e ∉ O := he
      have hEq : e = e01 := by
        rcases hall_edges e with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        all_goals exact absurd (by simp [O]) hne_O
      subst hEq
      dsimp only [f]
      by_cases h1 : c = e01
      · have hne1 : e01 ≠ e03 := hne_edge (Or.inr (by dsimp [e01, e03]; decide))
        have hne2 : e01 ≠ e31 := hne_edge (Or.inl (by dsimp [e01, e31]; decide))
        simp [h1, hne1, hne2]
      · simp [h1, Ne.symm h1]
  -- `M` is NOT MMCFS-feasible for `α = 1/2` (edge `e01` must carry flow `≥ 3/2 > 1`).
  have hM_not_feas : ¬ G.IsMMCFSFeasible (α := (1 : K) / 2) (by norm_num) (M : Set G.Edge) := by
    rw [G.isMMCFSFeasible_iff_isEdgeRoutableIn (by norm_num) (M : Set G.Edge)]
    rintro ⟨f, hf_nn, hf_cons, hf_cap, hf_supp⟩
    -- Helper: in `M`, `e01` is the ONLY edge leaving `S` for `S = {0}` and `S = {0, 2, 3}`.
    have hcut_val : ∀ (S : Finset (Fin 5)) (c : G.Edge),
        c.1 ∈ S → c.2.1 ∉ S →
        (∀ a ∈ M, a.1 ∈ S → a.2.1 ∉ S → a = e01) →
        (1 : K) / 2 ≤ f c e01 := by
      intro S c hs ht huniq
      have hsum_excess : ∑ v ∈ S, excessAt (G.toAssignment (f c)) v = -((1 : K) / 2) := by
        have hterm : ∀ v ∈ S, excessAt (G.toAssignment (f c)) v =
            if v = c.1 then -((1 : K) / 2) else 0 := by
          intro v hv
          rw [hf_cons c v]
          have hvt : v ≠ c.2.1 := fun h ↦ ht (h ▸ hv)
          have hcap1 : G.ecap c = 1 := rfl
          dsimp only
          rw [hcap1, mul_one]
          simp only [hvt, ↓reduceIte, zero_sub]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S c.1]
        simp [hs]
      have hcut := sum_excessAt_eq_arrowSum_sub (G.toAssignment (f c)) S
      have hin : 0 ≤ arrowSum (G.toAssignment (f c)) Sᶜ S :=
        arrowSum_nonneg (fun _ _ e ↦ hf_nn c ⟨_, _, e⟩) Sᶜ S
      have hout : arrowSum (G.toAssignment (f c)) S Sᶜ ≤ f c e01 := by
        rw [arrowSum_def]
        have hzero : ∀ u ∈ S, ∀ w ∈ Sᶜ, ∀ a : G.Hom u w,
            (⟨u, w, a⟩ : G.Edge) ≠ e01 → G.toAssignment (f c) a = 0 := by
          intro u hu w hw a hne
          change f c ⟨u, w, a⟩ = 0
          by_cases hM : (⟨u, w, a⟩ : G.Edge) ∈ M
          · exact absurd (huniq ⟨u, w, a⟩ hM hu (Finset.mem_compl.1 hw)) hne
          · exact hf_supp ⟨u, w, a⟩ hM c
        calc ∑ u ∈ S, ∑ w ∈ Sᶜ, ∑ a : G.Hom u w, G.toAssignment (f c) a
            ≤ ∑ u ∈ S, if u = 0 then f c e01 else 0 := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              by_cases hu0 : u = 0
              · subst hu0
                simp only [↓reduceIte]
                calc ∑ w ∈ Sᶜ, ∑ a : G.Hom 0 w, G.toAssignment (f c) a
                    ≤ ∑ w ∈ Sᶜ, if w = 1 then f c e01 else 0 := by
                      refine Finset.sum_le_sum fun w hw ↦ ?_
                      by_cases hw1 : w = 1
                      · subst hw1
                        simp only [↓reduceIte]
                        rw [Finset.sum_eq_single e01.2.2]
                        · rfl
                        · intro a _ ha
                          exact absurd ((hsimp 0 1).elim a e01.2.2) ha
                        · intro h; exact absurd (Finset.mem_univ _) h
                      · simp only [hw1, ↓reduceIte]
                        refine le_of_eq (Finset.sum_eq_zero fun a _ ↦ hzero 0 hu w hw a ?_)
                        intro h; exact hw1 (congrArg (fun x : G.Edge ↦ x.2.1) h)
                  _ ≤ f c e01 := by
                      rw [Finset.sum_ite_eq']
                      split_ifs <;> [exact le_rfl; exact hf_nn c e01]
              · simp only [hu0, ↓reduceIte]
                refine le_of_eq (Finset.sum_eq_zero fun w hw ↦
                  Finset.sum_eq_zero fun a _ ↦ hzero u hu w hw a ?_)
                intro h; exact hu0 (congrArg (fun x : G.Edge ↦ x.1) h)
          _ ≤ f c e01 := by
              rw [Finset.sum_ite_eq']
              split_ifs <;> [exact le_rfl; exact hf_nn c e01]
      linarith
    have hf01 : (1 : K) / 2 ≤ f e01 e01 := hcut_val {0} e01 (by simp [e01]) (by simp [e01])
      (fun a ha h1 h2 ↦ by
        simp only [M, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [e01, e14, e43, e32, e20] at h1 h2 ⊢)
    have hf03 : (1 : K) / 2 ≤ f e03 e01 := hcut_val {0} e03 (by simp [e03]) (by simp [e03])
      (fun a ha h1 h2 ↦ by
        simp only [M, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [e01, e14, e43, e32, e20] at h1 h2 ⊢)
    have hf31 : (1 : K) / 2 ≤ f e31 e01 := hcut_val {0, 2, 3} e31 (by simp [e31]) (by simp [e31])
      (fun a ha h1 h2 ↦ by
        simp only [M, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [e01, e14, e43, e32, e20] at h1 h2 ⊢)
    have hsum_ge : f e01 e01 + f e03 e01 + f e31 e01 ≤ ∑ c : G.Edge, f c e01 := by
      have hsub : ({e01, e03, e31} : Finset G.Edge) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ ↦ hf_nn c e01)
      have hsum3 : ∑ c ∈ ({e01, e03, e31} : Finset G.Edge), f c e01 =
          f e01 e01 + f e03 e01 + f e31 e01 := by
        have hne1 : e01 ≠ e03 := hne_edge (Or.inr (by dsimp [e01, e03]; decide))
        have hne2 : e01 ≠ e31 := hne_edge (Or.inl (by dsimp [e01, e31]; decide))
        have hne3 : e03 ≠ e31 := hne_edge (Or.inl (by dsimp [e03, e31]; decide))
        rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3, add_assoc]
      linarith
    have hcap1 : ∑ c : G.Edge, f c e01 ≤ 1 := hf_cap e01
    linarith
  -- Hence `O` is optimal MMCFS (any feasible `A` has `|A| ≥ 6 = |O|`), and `¬ M ⊆ O`.
  have hO_opt : G.IsMMCFSOptimal (α := (1 : K) / 2) (by norm_num) O := by
    refine ⟨hO_feas, fun A hA ↦ ?_⟩
    obtain ⟨f, hf_nn, hf_cons, _, hf_supp⟩ :=
      (G.isMMCFSFeasible_iff_isEdgeRoutableIn (by norm_num) (A : Set G.Edge)).1 hA
    have hApres : G.PreservesReachability (A : Set G.Edge) := by
      rw [CapacitatedDigraph.preservesReachability_iff_edges]
      intro e
      exact G.reachableIn_of_flowConserves_pos (mul_pos (by norm_num) (G.ecap_pos e))
        (hf_nn e) (hf_cons e) (fun a ha ↦ hf_supp a ha e)
    rcases hA_dichotomy A hApres with hsub | hsub
    · by_cases hEq : A = M
      · subst hEq; exact absurd hA hM_not_feas
      · have hlt : M.card < A.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, Ne.symm hEq⟩)
        omega
    · exact Finset.card_le_card hsub
  have hnot_sub : ¬ M ⊆ O := fun hsub ↦ by
    have hmem : e01 ∈ O := hsub (by simp [M])
    simp only [O, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h
    · exact hne_edge (Or.inl (by simp [e01, e14])) h
    · exact hne_edge (Or.inl (by simp [e01, e43])) h
    · exact hne_edge (Or.inl (by simp [e01, e32])) h
    · exact hne_edge (Or.inl (by simp [e01, e20])) h
    · exact hne_edge (Or.inr (by simp [e01, e03])) h
    · exact hne_edge (Or.inl (by simp [e01, e31])) h
  exact ⟨G, instFinHom, M, O, hsimp, fun _ ↦ rfl, hM_unique, hO_opt, hnot_sub⟩

end Papers.arxiv_2504_16744
