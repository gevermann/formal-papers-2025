module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Capacitated Partition Vertex Cover and Partition Edge Cover", arXiv:2512.17844,
   https://arxiv.org/abs/2512.17844. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Vertex
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2512_17844.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.Foundations.LinearAlgebra.Matrix.VertexExtremePoints
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Extreme Points for Linear Programs and Integral Flow Rounding (`lem:flow`)

This module supplies the two core algorithmic-optimization primitives shared by Sections 2 and 3
of Dabas–Khuller–Rivkin (`arXiv:2512.17844`):

## Main results

- `exists_min_vertex_of_lineFree` and `exists_max_vertex_of_lineFree`: every feasible, line-free
  real linear program `{x | A *ᵥ x ≤ b}` whose linear objective is bounded below (resp. above)
  attains its optimum at a basic feasible vertex `Matrix.IsVertex A b x*` (equivalently, an
  extreme point of the polyhedron via `Matrix.isVertex_iff_mem_extremePoints_real`).
- `card_le_card_of_tightRows_orthogonal`: linear-algebraic rank bound for vertices — if a subset
  `S` of tight rows spans all tight rows (equivalently, orthogonality to `S` implies orthogonality
  to all tight rows), then `Fintype.card ι ≤ S.card`.
- `flowNetwork`, `edmondsKarpFlowRound`, `lem_flow_integral_rounding`, `lem_flow_lpm`:
  formalization of **Lemma `lem:flow`** (`main.tex:257-272`) via the Edmonds–Karp shortest
  augmenting path algorithm (`Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense`) and real-flow cut
  weak duality. Note that the outlier-to-sink arc `(O_g, t)` has capacity `|E_g| - ρ_g`
  (correcting the typo `ρ_g` in the proof text at `main.tex:268`).
-/

public section

namespace Papers.arxiv_2512_17844

open Finset Matrix Cslib.Algorithms.Lean.MaxFlow

/-! ### Part 1: Optimal Extreme Points of Line-Free Polyhedra -/

section ExtremePointLP

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- If `x` is a vertex of `{y | A *ᵥ y ≤ b}` and orthogonality to a subset `S` of rows forces
orthogonality to all tight rows of `x`, then `Fintype.card ι ≤ S.card`. -/
theorem card_le_card_of_tightRows_orthogonal {A : Matrix κ ι ℝ} {b : κ → ℝ} {x : ι → ℝ}
    (hx : Matrix.IsVertex A b x) (S : Finset κ)
    (hspan : ∀ v : ι → ℝ, (∀ k ∈ S, (A *ᵥ v) k = 0) →
      ∀ k ∈ Matrix.tightRows A b x, (A *ᵥ v) k = 0) :
    Fintype.card ι ≤ S.card := by
  let L : (ι → ℝ) →ₗ[ℝ] (S → ℝ) :=
    (LinearMap.funLeft ℝ ℝ ((↑) : S → κ)).comp (Matrix.mulVecLin A)
  have hinj : Function.Injective L := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_)
    refine (Matrix.isVertex_iff.1 hx).2 v (hspan v fun k hk ↦ ?_)
    exact congrFun hv ⟨k, hk⟩
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hfin

private theorem exists_optimal_vertex_aux (A : Matrix κ ι ℝ) (b : κ → ℝ) (c : ι → ℝ)
    (hLine : ∀ v : ι → ℝ, A *ᵥ v = 0 → v = 0) :
    ∀ (m : ℕ) (x : ι → ℝ),
      A *ᵥ x ≤ b →
      (∀ y, A *ᵥ y ≤ b → c ⬝ᵥ x ≤ c ⬝ᵥ y) →
      Fintype.card κ - (Matrix.tightRows A b x).card ≤ m →
      ∃ xOpt, Matrix.IsVertex A b xOpt ∧ ∀ y, A *ᵥ y ≤ b → c ⬝ᵥ xOpt ≤ c ⬝ᵥ y := by
  classical
  intro m
  induction m with
  | zero =>
    intro x hx hopt hm
    refine ⟨x, (Matrix.isVertex_iff.2 ⟨hx, fun v hv ↦ ?_⟩), hopt⟩
    have hall : Matrix.tightRows A b x = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        have hle := Finset.card_le_univ (Matrix.tightRows A b x)
        omega)
    exact hLine v (funext fun k ↦ hv k (hall.symm ▸ Finset.mem_univ k))
  | succ m ih =>
    intro x hx hopt hm
    by_cases hvtx : Matrix.IsVertex A b x
    · exact ⟨x, hvtx, hopt⟩
    · rw [Matrix.isVertex_iff] at hvtx
      push Not at hvtx
      obtain ⟨v, hv_tight, hv_ne⟩ := hvtx hx
      -- Moving slightly along `±v` stays feasible, so `c ⬝ᵥ v = 0`.
      let slack : Finset κ := Finset.univ \ Matrix.tightRows A b x
      let ε : ℝ :=
        if hne : slack.Nonempty then
          slack.inf' hne fun k ↦ (b k - (A *ᵥ x) k) / (|(A *ᵥ v) k| + 1)
        else 1
      have hε : 0 < ε := by
        dsimp only [ε]
        split_ifs with hne
        · exact (Finset.lt_inf'_iff hne).2 fun k hk ↦ div_pos
            (sub_pos.2 (lt_of_le_of_ne (hx k) fun h ↦
              (Finset.mem_sdiff.1 hk).2 (Matrix.mem_tightRows.2 h)))
            (by positivity)
        · exact one_pos
      have hbound (k : κ) : ε * |(A *ᵥ v) k| ≤ b k - (A *ᵥ x) k := by
        by_cases htk : k ∈ Matrix.tightRows A b x
        · simp [hv_tight k htk, Matrix.mem_tightRows.1 htk]
        · have hk : k ∈ slack := Finset.mem_sdiff.2 ⟨Finset.mem_univ k, htk⟩
          have hε_le : ε ≤ (b k - (A *ᵥ x) k) / (|(A *ᵥ v) k| + 1) :=
            (dite_eq_left (⟨k, hk⟩ : slack.Nonempty)).trans_le (Finset.inf'_le _ hk)
          linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < |(A *ᵥ v) k| + 1)).1 hε_le]
      have hx_plus : A *ᵥ (x + ε • v) ≤ b := fun k ↦ by
        rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hbound k, mul_le_mul_of_nonneg_left (le_abs_self ((A *ᵥ v) k)) hε.le]
      have hx_minus : A *ᵥ (x - ε • v) ≤ b := fun k ↦ by
        rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hbound k, mul_le_mul_of_nonneg_left (neg_le_abs ((A *ᵥ v) k)) hε.le]
      have hcv : c ⬝ᵥ v = 0 := by
        have h1 := hopt _ hx_plus
        have h2 := hopt _ hx_minus
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2
        have hpos1 : 0 ≤ ε * (c ⬝ᵥ v) := by linarith
        have hneg1 : ε * (c ⬝ᵥ v) ≤ 0 := by linarith
        have h0 : ε * (c ⬝ᵥ v) = 0 := le_antisymm hneg1 hpos1
        exact (mul_eq_zero.1 h0).resolve_left hε.ne'
      -- Since `A *ᵥ v ≠ 0`, choose `w ∈ {v, -v}` having some positive coordinate `(A *ᵥ w) k₀ > 0`.
      have hAv_ne : A *ᵥ v ≠ 0 := fun h ↦ hv_ne (hLine v h)
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hAv_ne
      obtain ⟨w, hw_tight, hcw, hw_pos⟩ :
          ∃ w : ι → ℝ, (∀ k ∈ Matrix.tightRows A b x, (A *ᵥ w) k = 0) ∧
            c ⬝ᵥ w = 0 ∧ ∃ k₀, 0 < (A *ᵥ w) k₀ := by
        rcases lt_or_gt_of_ne hk₀ with hlt | hgt
        · refine ⟨-v, fun k hk ↦ by simp [mulVec_neg, hv_tight k hk],
            by simp [dotProduct_neg, hcv], k₀, ?_⟩
          simpa [mulVec_neg] using hlt
        · exact ⟨v, hv_tight, hcv, k₀, hgt⟩
      obtain ⟨kpos, hkpos⟩ := hw_pos
      let posSet : Finset κ := Finset.univ.filter fun k ↦ 0 < (A *ᵥ w) k
      have hposNe : posSet.Nonempty := ⟨kpos, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkpos⟩⟩
      obtain ⟨k₁, hk₁_mem, hk₁_min⟩ :=
        Finset.exists_min_image posSet (fun k ↦ (b k - (A *ᵥ x) k) / (A *ᵥ w) k) hposNe
      have hk₁_pos : 0 < (A *ᵥ w) k₁ := (Finset.mem_filter.1 hk₁_mem).2
      let t : ℝ := (b k₁ - (A *ᵥ x) k₁) / (A *ᵥ w) k₁
      have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.2 (hx k₁)) hk₁_pos.le
      let x' : ι → ℝ := x + t • w
      have hx' : A *ᵥ x' ≤ b := fun k ↦ by
        simp only [x', mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases le_or_gt ((A *ᵥ w) k) 0 with hk | hk
        · have := mul_nonpos_of_nonneg_of_nonpos ht_nonneg hk
          linarith [hx k]
        · have hkmem : k ∈ posSet := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
          have hle := hk₁_min k hkmem
          linarith [(le_div_iff₀ hk).1 hle]
      have hopt' : ∀ y, A *ᵥ y ≤ b → c ⬝ᵥ x' ≤ c ⬝ᵥ y := by
        intro y hy
        have heq : c ⬝ᵥ x' = c ⬝ᵥ x := by
          simp [x', dotProduct_add, dotProduct_smul, hcw]
        rw [heq]
        exact hopt y hy
      have hk₁_tight : (A *ᵥ x') k₁ = b k₁ := by
        simp [x', t, mulVec_add, mulVec_smul, div_mul_cancel₀ _ hk₁_pos.ne']
      have hk₁_not : k₁ ∉ Matrix.tightRows A b x := fun h ↦ by
        have := hw_tight k₁ h
        linarith
      have hsub : insert k₁ (Matrix.tightRows A b x) ⊆ Matrix.tightRows A b x' := by
        intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact Matrix.mem_tightRows.2 hk₁_tight
        · exact Matrix.mem_tightRows.2 (by
            simp [x', mulVec_add, mulVec_smul, hw_tight k hk, Matrix.mem_tightRows.1 hk])
      have hcard_lt : (Matrix.tightRows A b x).card < (Matrix.tightRows A b x').card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hk₁_not] at h1
        omega
      exact ih x' hx' hopt' (by omega)

/-- Every feasible, line-free real linear program `min {c ⬝ᵥ x | A *ᵥ x ≤ b}` whose objective is
bounded below attains its minimum at a basic feasible vertex `Matrix.IsVertex A b x*`
(equivalently, an extreme point of `{x | A *ᵥ x ≤ b}`). -/
theorem exists_min_vertex_of_lineFree (A : Matrix κ ι ℝ) (b : κ → ℝ) (c : ι → ℝ)
    (hP : ∃ x, A *ᵥ x ≤ b)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | A *ᵥ x ≤ b}))
    (hLine : ∀ v : ι → ℝ, A *ᵥ v = 0 → v = 0) :
    ∃ xOpt, Matrix.IsVertex A b xOpt ∧
      xOpt ∈ ({x | A *ᵥ x ≤ b}).extremePoints ℝ ∧
      ∀ y, A *ᵥ y ≤ b → c ⬝ᵥ xOpt ≤ c ⬝ᵥ y := by
  have hbdd_neg : BddAbove (((-c) ⬝ᵥ ·) '' {x | A *ᵥ x ≤ b}) := by
    obtain ⟨L, hL⟩ := hbdd
    refine ⟨-L, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hLx : L ≤ c ⬝ᵥ x := hL ⟨x, hx, rfl⟩
    dsimp only
    rw [neg_dotProduct]
    linarith
  obtain ⟨x₀, hx₀, hmax⟩ := Matrix.exists_isGreatest_of_bddAbove A b (-c) hP hbdd_neg
  have hmin : ∀ y, A *ᵥ y ≤ b → c ⬝ᵥ x₀ ≤ c ⬝ᵥ y := by
    intro y hy
    have hle := hmax.2 ⟨y, hy, rfl⟩
    dsimp only at hle
    rw [neg_dotProduct, neg_dotProduct] at hle
    linarith
  obtain ⟨xOpt, hvtx, hopt⟩ := exists_optimal_vertex_aux A b c hLine
    (Fintype.card κ) x₀ hx₀ hmin (Nat.sub_le _ _)
  exact ⟨xOpt, hvtx, (Matrix.isVertex_iff_mem_extremePoints_real A b xOpt).1 hvtx, hopt⟩

/-- Maximization counterpart of `exists_min_vertex_of_lineFree`. -/
theorem exists_max_vertex_of_lineFree (A : Matrix κ ι ℝ) (b : κ → ℝ) (c : ι → ℝ)
    (hP : ∃ x, A *ᵥ x ≤ b)
    (hbdd : BddAbove ((c ⬝ᵥ ·) '' {x | A *ᵥ x ≤ b}))
    (hLine : ∀ v : ι → ℝ, A *ᵥ v = 0 → v = 0) :
    ∃ xOpt, Matrix.IsVertex A b xOpt ∧
      xOpt ∈ ({x | A *ᵥ x ≤ b}).extremePoints ℝ ∧
      ∀ y, A *ᵥ y ≤ b → c ⬝ᵥ y ≤ c ⬝ᵥ xOpt := by
  have hbdd_neg : BddBelow (((-c) ⬝ᵥ ·) '' {x | A *ᵥ x ≤ b}) := by
    obtain ⟨U, hU⟩ := hbdd
    refine ⟨-U, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hUx : c ⬝ᵥ x ≤ U := hU ⟨x, hx, rfl⟩
    dsimp only
    rw [neg_dotProduct]
    linarith
  obtain ⟨xOpt, hvtx, hext, hmin⟩ := exists_min_vertex_of_lineFree A b (-c) hP hbdd_neg hLine
  refine ⟨xOpt, hvtx, hext, fun y hy ↦ ?_⟩
  have hle := hmin y hy
  rw [neg_dotProduct, neg_dotProduct] at hle
  linarith

end ExtremePointLP

/-! ### Part 2: Integral Assignment Rounding via Edmonds–Karp Max-Flow (`lem:flow`) -/

section FlowRounding

variable {V : Type*} {ω : ℕ}

/-- Vertex type of the auxiliary flow network `F` (`main.tex:262`): source `s`, hyperedges `E`,
vertices `V`, group outlier nodes `O_1, ..., O_ω`, and sink `t`. -/
abbrev FlowNode (V E : Type*) (ω : ℕ) :=
  Unit ⊕ E ⊕ V ⊕ Fin ω ⊕ Unit

/-- Source node `s` of the auxiliary flow network. -/
@[expose] def flowSrc {V E : Type*} {ω : ℕ} : FlowNode V E ω := Sum.inl ()

/-- Hyperedge node `e` of the auxiliary flow network. -/
@[expose] def flowEdge {V E : Type*} {ω : ℕ} (e : E) : FlowNode V E ω := Sum.inr (Sum.inl e)

/-- Vertex node `v` of the auxiliary flow network. -/
@[expose] def flowVert {V E : Type*} {ω : ℕ} (v : V) : FlowNode V E ω :=
  Sum.inr (Sum.inr (Sum.inl v))

/-- Outlier node `O_g` of the auxiliary flow network. -/
@[expose] def flowOut {V E : Type*} {ω : ℕ} (g : Fin ω) : FlowNode V E ω :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl g)))

/-- Sink node `t` of the auxiliary flow network. -/
@[expose] def flowSink {V E : Type*} {ω : ℕ} : FlowNode V E ω :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))

/-- The integral flow network `F` of Lemma `lem:flow` (`main.tex:262-269`) for an integral vertex
copy vector `x : V → ℕ`. Arc `(O_g, t)` has capacity `|E_g| - ρ_g` (correcting the typo `ρ_g`
in `main.tex:268`). -/
noncomputable def flowNetwork [Fintype V] (I : CPVCInstance V ω) (x : V → ℕ) :
    Network (FlowNode V {e : Set V // e ∈ I.edgeFinset} ω) where
  cap u v := by
    classical
    exact match u, v with
    | Sum.inl (), Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inl e), Sum.inr (Sum.inr (Sum.inl w)) => if w ∈ e.1 then 1 else 0
    | Sum.inr (Sum.inl e), Sum.inr (Sum.inr (Sum.inr (Sum.inl g))) =>
        if I.group e.1 = g then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl w)), Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => I.cap w * x w
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl g))), Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) =>
        (I.groupEdges g).card - I.req g
    | _, _ => 0
  s := flowSrc
  t := flowSink

theorem flowNetwork_s_ne_t [Fintype V] (I : CPVCInstance V ω) (x : V → ℕ) :
    (flowNetwork I x).s ≠ (flowNetwork I x).t := by
  simp [flowNetwork, flowSrc, flowSink]

/-- Outgoing capacity from the source `{s}` in `flowNetwork I x` equals `|E(H)|`. -/
theorem flowNetwork_cutCapacity_src [Fintype V] (I : CPVCInstance V ω) (x : V → ℕ)
    [DecidableEq (FlowNode V {e : Set V // e ∈ I.edgeFinset} ω)] :
    (flowNetwork I x).cutCapacity {flowSrc} = I.edgeFinset.card := by
  simp only [Network.cutCapacity, Finset.sum_singleton]
  have hsum :
      ∑ v ∈ Finset.univ \ ({flowSrc} : Finset (FlowNode V {e // e ∈ I.edgeFinset} ω)),
        (flowNetwork I x).cap flowSrc v =
      ∑ v : FlowNode V {e // e ∈ I.edgeFinset} ω, (flowNetwork I x).cap flowSrc v := by
    have hadd := Finset.sum_sdiff
      (s₁ := ({flowSrc} : Finset (FlowNode V {e // e ∈ I.edgeFinset} ω)))
      (s₂ := Finset.univ) (f := fun v ↦ (flowNetwork I x).cap flowSrc v) (Finset.subset_univ _)
    simp only [Finset.sum_singleton, flowNetwork, flowSrc, add_zero] at hadd
    exact hadd
  rw [hsum]
  simp [Fintype.sum_sum_type, flowNetwork, flowSrc]

/-- Weak duality for fractional LP solutions: if `(x, y)` is feasible for the C-PVC LP relaxation
with integral `x : V → ℕ`, then every `s`–`t` cut in `flowNetwork I x` has capacity at least
`|E(H)|`. -/
private theorem card_le_cutCapacity_of_isFracFeasible [Fintype V] (I : CPVCInstance V ω)
    {x : V → ℕ} {y : Set V → V → ℝ}
    (hfeas : I.IsFracFeasible (fun v ↦ (x v : ℝ)) y)
    [DecidableEq (FlowNode V {e : Set V // e ∈ I.edgeFinset} ω)]
    (S : Finset (FlowNode V {e : Set V // e ∈ I.edgeFinset} ω))
    (hs : flowSrc ∈ S) (ht : flowSink ∉ S) :
    I.edgeFinset.card ≤ (flowNetwork I x).cutCapacity S := by
  let E := {e : Set V // e ∈ I.edgeFinset}
  let W : FlowNode V E ω → FlowNode V E ω → ℝ :=
    fun u v ↦ ((flowNetwork I x).cap u v : ℝ)
  rcases hfeas with ⟨_, hy_nn, hy_zero, hy_edge, hy_grp, hy_cap, _⟩
  let f : FlowNode V E ω × FlowNode V E ω → ℝ := fun p ↦
    match p.1, p.2 with
    | Sum.inl (), Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inl e), Sum.inr (Sum.inr (Sum.inl w)) => y e.1 w
    | Sum.inr (Sum.inl e), Sum.inr (Sum.inr (Sum.inr (Sum.inl g))) =>
        if I.group e.1 = g then 1 - ∑ w : V, y e.1 w else 0
    | Sum.inr (Sum.inr (Sum.inl w)), Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) =>
        ∑ e : E, y e.1 w
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl g))), Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) =>
        ∑ e ∈ I.groupEdges g, (1 - ∑ w : V, y e w)
    | _, _ => 0
  have hreq_le (g : Fin ω) : I.req g ≤ (I.groupEdges g).card := by
    have h1 : (I.req g : ℝ) ≤ ∑ e ∈ I.groupEdges g, ∑ v : V, y e v := hy_grp g
    have h2 : ∑ e ∈ I.groupEdges g, ∑ v : V, y e v ≤ ∑ _e ∈ I.groupEdges g, (1 : ℝ) :=
      Finset.sum_le_sum fun e he ↦ hy_edge e ((I.mem_groupEdges.1 he).1)
    have h3 : (I.req g : ℝ) ≤ ((I.groupEdges g).card : ℝ) := by
      simpa using h1.trans h2
    exact_mod_cast h3
  have hf_nn : ∀ u v, 0 ≤ f (u, v) := by
    intro u v
    rcases u with ⟨⟩ | e | w | g | ⟨⟩ <;> rcases v with ⟨⟩ | e' | w' | g' | ⟨⟩ <;>
      dsimp only [f]
    all_goals try exact le_rfl
    all_goals try exact zero_le_one
    · exact hy_nn e.1 w'
    · split_ifs
      · linarith [hy_edge e.1 ((I.mem_edgeFinset).1 e.2)]
      · exact le_rfl
    · exact Finset.sum_nonneg fun e _ ↦ hy_nn e.1 w
    · exact Finset.sum_nonneg fun e he ↦ by
        linarith [hy_edge e ((I.mem_groupEdges.1 he).1)]
  have hf_cap : ∀ u v, f (u, v) ≤ W u v := by
    intro u v
    rcases u with ⟨⟩ | e | w | g | ⟨⟩ <;> rcases v with ⟨⟩ | e' | w' | g' | ⟨⟩ <;>
      dsimp only [f, W, flowNetwork]
    all_goals norm_num
    · by_cases hw : w' ∈ e.1
      · simp only [hw, ↓reduceIte]
        calc y e.1 w' ≤ ∑ z : V, y e.1 z :=
              Finset.single_le_sum (fun z _ ↦ hy_nn e.1 z) (Finset.mem_univ w')
          _ ≤ 1 := hy_edge e.1 ((I.mem_edgeFinset).1 e.2)
      · simp only [hw, ↓reduceIte]
        exact (hy_zero e.1 w' (Or.inr hw)).le
    · by_cases hg : I.group e.1 = g'
      · simp only [hg, ↓reduceIte]
        have hsum_nn : 0 ≤ ∑ w : V, y e.1 w := Finset.sum_nonneg fun w _ ↦ hy_nn e.1 w
        linarith
      · simp [hg]
    · have hsum_eq : ∑ e : E, y e.1 w = ∑ e ∈ I.edgeFinset, y e w :=
        Finset.sum_coe_sort I.edgeFinset (fun e ↦ y e w)
      rw [hsum_eq]
      exact hy_cap w
    · rw [Nat.cast_sub (hreq_le g)]
      linarith [hy_grp g]
  have hf_cons : ∀ v, v ≠ flowSrc → v ≠ flowSink → ∑ u, f (u, v) = ∑ w, f (v, w) := by
    intro v hvs hvt
    rcases v with ⟨⟩ | e | w | g | ⟨⟩
    · exact absurd rfl hvs
    · simp only [Fintype.sum_sum_type, f, Finset.univ_unique, Finset.sum_singleton,
        Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single (I.group e.1)]
      · simp
      · intro g' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [Fintype.sum_sum_type, f]
    · simp only [Fintype.sum_sum_type, f, Finset.univ_unique, Finset.sum_singleton,
        Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_coe_sort I.edgeFinset (fun e ↦ if I.group e = g then 1 - ∑ w, y e w else 0)]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp [CPVCInstance.mem_groupEdges, I.mem_edgeFinset]
    · exact absurd rfl hvt
  have hf_val : ∑ w, f (flowSrc, w) - ∑ u, f (u, flowSrc) = (I.edgeFinset.card : ℝ) := by
    simp [Fintype.sum_sum_type, f, flowSrc, E]
  have hnet (v : FlowNode V E ω) (hvs : v ≠ flowSrc) (hvt : v ≠ flowSink) :
      ∑ w, f (v, w) - ∑ u, f (u, v) = 0 := by
    rw [hf_cons v hvs hvt, sub_self]
  have hsplit (v : FlowNode V E ω) :
      ∑ w, f (v, w) - ∑ u, f (u, v) =
        (∑ w ∈ univ \ S, f (v, w) - ∑ u ∈ univ \ S, f (u, v)) +
        (∑ w ∈ S, f (v, w) - ∑ u ∈ S, f (u, v)) := by
    rw [← sum_sdiff (subset_univ S) (f := fun w ↦ f (v, w)),
      ← sum_sdiff (subset_univ S) (f := fun u ↦ f (u, v))]
    ring
  have hcut_eq : (I.edgeFinset.card : ℝ) =
      ∑ u ∈ S, ∑ v ∈ univ \ S, f (u, v) - ∑ u ∈ S, ∑ v ∈ univ \ S, f (v, u) := by
    rw [← hf_val,
      ← sum_eq_single_of_mem flowSrc hs (fun v hv hvs ↦ hnet v hvs fun h ↦ ht (h ▸ hv)),
      sum_congr rfl fun v _ ↦ hsplit v, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      sum_comm (s := S) (t := S) (f := fun u v ↦ f (v, u)), sub_self, add_zero]
  have hreal : (I.edgeFinset.card : ℝ) ≤ ((flowNetwork I x).cutCapacity S : ℝ) := by
    rw [hcut_eq, Network.cutCapacity]
    push_cast
    linarith [sum_le_sum (s := S) fun u _ ↦ sum_le_sum (s := univ \ S) fun v _ ↦ hf_cap u v,
      sum_nonneg (s := S) fun u _ ↦ sum_nonneg (s := univ \ S) fun v _ ↦ hf_nn v u]
  exact_mod_cast hreal

/-- Given an integral flow `f` of value `|E(H)|` in `flowNetwork I x`, extract a feasible
combinatorial C-PVC solution `sol` with `sol.x = x`. -/
private noncomputable def extractSolFromFlow [Fintype V] (I : CPVCInstance V ω) (x : V → ℕ)
    (f : (flowNetwork I x).Flow) : CPVCSolution V where
  x := x
  covered := {e : Set V | ∃ he : e ∈ I.edgeFinset, ∃ v : V, f (flowEdge ⟨e, he⟩) (flowVert v) = 1}
  assign := by
    classical
    exact fun e ↦
      if h : ∃ he : e ∈ I.edgeFinset, ∃ v : V, f (flowEdge ⟨e, he⟩) (flowVert v) = 1 then
        some h.choose_spec.choose
      else
        none

/-- Auxiliary lemma: if `N.cap u v = 0`, then `f u v = 0`. -/
private theorem flow_eq_zero_of_cap_eq_zero {W : Type*} [Fintype W] {N : Network W}
    (f : N.Flow) {u v : W} (h : N.cap u v = 0) : f u v = 0 := by
  have hle := f.le_cap u v
  omega

/-- Correctness of extracting a combinatorial C-PVC solution from a saturating integral flow of
value `|E(H)|` in `flowNetwork I x`. -/
private theorem isSoftFeasibleSol_extractSolFromFlow [Fintype V] (I : CPVCInstance V ω)
    {x : V → ℕ} (f : (flowNetwork I x).Flow)
    (hreq : ∀ g : Fin ω, I.req g ≤ (I.groupEdges g).card)
    (hval : f.value = (I.edgeFinset.card : ℤ)) :
    I.IsSoftFeasibleSol (extractSolFromFlow I x f) := by
  classical
  let E := {e : Set V // e ∈ I.edgeFinset}
  -- First, every arc into `flowSrc` has capacity 0, hence carries 0 flow.
  have hzero_in (u : FlowNode V E ω) : f u flowSrc = 0 :=
    flow_eq_zero_of_cap_eq_zero f (by rcases u with ⟨⟩ | e | w | g | ⟨⟩ <;> rfl)
  -- Every arc out of `flowSrc` other than `(s, edge e)` has capacity 0.
  have hval_sum : (∑ e : E, f flowSrc (flowEdge e) : ℕ) = I.edgeFinset.card := by
    have hv := hval
    rw [Network.Flow.value, Network.Flow.netOut] at hv
    have hin : ∑ u : FlowNode V E ω, (f u flowSrc : ℤ) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by simp [hzero_in u]
    have hout : ∑ v : FlowNode V E ω, (f flowSrc v : ℤ) =
        ∑ e : E, (f flowSrc (flowEdge e) : ℤ) := by
      have h0 : ∀ v : FlowNode V E ω, (∀ e : E, v ≠ flowEdge e) → f flowSrc v = 0 := by
        intro v hv
        refine flow_eq_zero_of_cap_eq_zero f ?_
        rcases v with ⟨⟩ | e | w | g | ⟨⟩
        · rfl
        · exact absurd rfl (hv e)
        · rfl
        · rfl
        · rfl
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      rw [h0 (Sum.inl ()) (by simp [flowEdge])]
      have hV : ∑ w : V, (f flowSrc (flowVert w) : ℤ) = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by simp [h0 (flowVert w) (by simp [flowVert, flowEdge])]
      have hO : ∑ g : Fin ω, (f flowSrc (flowOut g) : ℤ) = 0 :=
        Finset.sum_eq_zero fun g _ ↦ by simp [h0 (flowOut g) (by simp [flowOut, flowEdge])]
      have hT : f flowSrc flowSink = 0 := h0 flowSink (by simp [flowSink, flowEdge])
      change (0 : ℤ) + ((∑ e : E, (f flowSrc (flowEdge e) : ℤ)) +
        ((∑ w : V, (f flowSrc (flowVert w) : ℤ)) +
          ((∑ g : Fin ω, (f flowSrc (flowOut g) : ℤ)) + (f flowSrc flowSink : ℤ)))) = _
      rw [hV, hO, hT]
      omega
    change (∑ v, (f flowSrc v : ℤ)) - (∑ u, (f u flowSrc : ℤ)) = (I.edgeFinset.card : ℤ) at hv
    rw [hin, hout, sub_zero, ← Nat.cast_sum] at hv
    exact_mod_cast hv
  -- Therefore every `(s, edge e)` carries flow `= 1`.
  have hsrc_edge (e : E) : f flowSrc (flowEdge e) = 1 := by
    have hle : ∀ e' : E, f flowSrc (flowEdge e') ≤ 1 := fun e' ↦ by
      simpa [flowNetwork, flowSrc, flowEdge] using f.le_cap flowSrc (flowEdge e')
    have hcard : ∑ _e' : E, 1 = I.edgeFinset.card := by simp [E]
    by_contra hne
    have hlt : f flowSrc (flowEdge e) < 1 := lt_of_le_of_ne (hle e) hne
    have hsum_lt : ∑ e' : E, f flowSrc (flowEdge e') < ∑ _e' : E, 1 :=
      Finset.sum_lt_sum (fun e' _ ↦ hle e') ⟨e, Finset.mem_univ e, hlt⟩
    omega
  -- Helper: zero capacities on non-existent arcs
  have hzero_edge_in (e : E) (u : FlowNode V E ω) (hu : u ≠ flowSrc) : f u (flowEdge e) = 0 :=
    flow_eq_zero_of_cap_eq_zero f (by
      rcases u with ⟨⟩ | e' | w | g | ⟨⟩
      · exact absurd rfl hu
      all_goals rfl)
  have hzero_edge_out_other (e : E) :
      f (flowEdge e) flowSrc = 0 ∧
      (∀ e' : E, f (flowEdge e) (flowEdge e') = 0) ∧
      f (flowEdge e) flowSink = 0 :=
    ⟨hzero_in _, fun _ ↦ flow_eq_zero_of_cap_eq_zero f rfl, flow_eq_zero_of_cap_eq_zero f rfl⟩
  -- Conservation at each edge node `e`: `∑ w, f (edge e, vert w) + f (edge e, out (group e)) = 1`.
  have hedge_cons (e : E) :
      (∑ w : V, f (flowEdge e) (flowVert w)) + f (flowEdge e) (flowOut (I.group e.1)) = 1 := by
    have hc := f.conserve (flowEdge e) (by simp [flowNetwork, flowSrc, flowEdge])
      (by simp [flowNetwork, flowSink, flowEdge])
    have hin : ∑ u : FlowNode V E ω, f u (flowEdge e) = 1 := by
      rw [Finset.sum_eq_single flowSrc (fun u _ hu ↦ hzero_edge_in e u hu)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact hsrc_edge e
    have hout : ∑ v : FlowNode V E ω, f (flowEdge e) v =
        (∑ w : V, f (flowEdge e) (flowVert w)) + f (flowEdge e) (flowOut (I.group e.1)) := by
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      change f (flowEdge e) flowSrc +
        ((∑ e' : E, f (flowEdge e) (flowEdge e')) +
          ((∑ w : V, f (flowEdge e) (flowVert w)) +
            ((∑ g : Fin ω, f (flowEdge e) (flowOut g)) + f (flowEdge e) flowSink))) = _
      have h1 := hzero_edge_out_other e
      have h2 : ∑ e' : E, f (flowEdge e) (flowEdge e') = 0 :=
        Finset.sum_eq_zero fun e' _ ↦ h1.2.1 e'
      have h3 : ∑ g : Fin ω, f (flowEdge e) (flowOut g) =
          f (flowEdge e) (flowOut (I.group e.1)) := by
        refine Finset.sum_eq_single (I.group e.1) (fun g _ hne ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ _) h)
        exact flow_eq_zero_of_cap_eq_zero f (by simp [flowNetwork, flowEdge, flowOut, Ne.symm hne])
      rw [h1.1, h2, h3, h1.2.2]
      omega
    rw [hin, hout] at hc
    exact hc.symm
  -- Uniqueness of assigned vertex for each covered edge `e`.
  have hedge_unique (e : E) (w₁ w₂ : V)
      (h1 : f (flowEdge e) (flowVert w₁) = 1) (h2 : f (flowEdge e) (flowVert w₂) = 1) :
      w₁ = w₂ := by
    by_contra hne
    have hsum : f (flowEdge e) (flowVert w₁) + f (flowEdge e) (flowVert w₂) ≤
        ∑ w : V, f (flowEdge e) (flowVert w) := by
      calc f (flowEdge e) (flowVert w₁) + f (flowEdge e) (flowVert w₂)
          = ∑ w ∈ ({w₁, w₂} : Finset V), f (flowEdge e) (flowVert w) := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑ w : V, f (flowEdge e) (flowVert w) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hc := hedge_cons e
    omega
  -- Verify all four conditions of `IsSoftFeasibleSol`.
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `covered ⊆ E(H)`
    rintro e ⟨he, _⟩
    exact (I.mem_edgeFinset).1 he
  · -- (2) Valid assignment: `∃ v ∈ e, assign e = some v`
    rintro e he_cov
    dsimp only [extractSolFromFlow] at he_cov ⊢
    have he_cov' : ∃ (he : e ∈ I.edgeFinset), ∃ v : V,
        f (flowEdge ⟨e, he⟩) (flowVert v) = 1 := he_cov
    refine ⟨he_cov'.choose_spec.choose, ?_, by rw [dite_eq_left he_cov']⟩
    have hf1 : f (flowEdge ⟨e, he_cov'.choose⟩) (flowVert he_cov'.choose_spec.choose) = 1 :=
      he_cov'.choose_spec.choose_spec
    have hcap := f.le_cap (flowEdge ⟨e, he_cov'.choose⟩) (flowVert he_cov'.choose_spec.choose)
    change f (flowEdge ⟨e, he_cov'.choose⟩) (flowVert he_cov'.choose_spec.choose) ≤
      (if he_cov'.choose_spec.choose ∈ e then 1 else 0) at hcap
    by_contra hnot
    rw [ite_eq_right hnot] at hcap
    omega
  · -- (3) Capacity constraint for every vertex `v`
    intro v
    have hvert_cons : ∑ e : E, f (flowEdge e) (flowVert v) = f (flowVert v) flowSink := by
      have hc := f.conserve (flowVert v) (by simp [flowNetwork, flowSrc, flowVert])
        (by simp [flowNetwork, flowSink, flowVert])
      have hin : ∑ u : FlowNode V E ω, f u (flowVert v) = ∑ e : E, f (flowEdge e) (flowVert v) := by
        simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        change f flowSrc (flowVert v) +
          ((∑ e : E, f (flowEdge e) (flowVert v)) +
            ((∑ w : V, f (flowVert w) (flowVert v)) +
              ((∑ g : Fin ω, f (flowOut g) (flowVert v)) + f flowSink (flowVert v)))) = _
        have h0s : f flowSrc (flowVert v) = 0 := flow_eq_zero_of_cap_eq_zero f rfl
        have h0v : ∀ w : V, f (flowVert w) (flowVert v) = 0 :=
          fun _ ↦ flow_eq_zero_of_cap_eq_zero f rfl
        have h0o : ∀ g : Fin ω, f (flowOut g) (flowVert v) = 0 :=
          fun _ ↦ flow_eq_zero_of_cap_eq_zero f rfl
        have h0t : f flowSink (flowVert v) = 0 := flow_eq_zero_of_cap_eq_zero f rfl
        simp [h0s, h0v, h0o, h0t]
      have hout : ∑ u : FlowNode V E ω, f (flowVert v) u = f (flowVert v) flowSink := by
        simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        change f (flowVert v) flowSrc +
          ((∑ e : E, f (flowVert v) (flowEdge e)) +
            ((∑ w : V, f (flowVert v) (flowVert w)) +
              ((∑ g : Fin ω, f (flowVert v) (flowOut g)) + f (flowVert v) flowSink))) = _
        have h0s := hzero_in (flowVert v)
        have h0e : ∀ e : E, f (flowVert v) (flowEdge e) = 0 := fun e ↦
          hzero_edge_in e (flowVert v) (by simp [flowVert, flowSrc])
        have h0v : ∀ w : V, f (flowVert v) (flowVert w) = 0 :=
          fun _ ↦ flow_eq_zero_of_cap_eq_zero f rfl
        have h0o : ∀ g : Fin ω, f (flowVert v) (flowOut g) = 0 :=
          fun _ ↦ flow_eq_zero_of_cap_eq_zero f rfl
        simp [h0s, h0e, h0v, h0o]
      rw [hin, hout] at hc
      exact hc
    have hset : {e ∈ (extractSolFromFlow I x f).covered |
        (extractSolFromFlow I x f).assign e = some v} =
        ((Finset.univ.filter fun e : E ↦ f (flowEdge e) (flowVert v) = 1).image Subtype.val :
          Set (Set V)) := by
      ext e
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨he_cov, hass⟩
        dsimp only [extractSolFromFlow] at he_cov hass
        have he_cov' : ∃ (he : e ∈ I.edgeFinset), ∃ w : V,
            f (flowEdge ⟨e, he⟩) (flowVert w) = 1 := he_cov
        rw [dite_eq_left he_cov'] at hass
        injection hass with hveq
        refine ⟨⟨e, he_cov'.choose⟩, ?_, rfl⟩
        rw [← hveq]
        exact he_cov'.choose_spec.choose_spec
      · rintro ⟨⟨e', he'⟩, hf1, rfl⟩
        have he_cov : ∃ he : e' ∈ I.edgeFinset, ∃ w : V, f (flowEdge ⟨e', he⟩) (flowVert w) = 1 :=
          ⟨he', v, hf1⟩
        refine ⟨he_cov, ?_⟩
        dsimp only [extractSolFromFlow]
        rw [dite_eq_left he_cov]
        exact congrArg some (hedge_unique ⟨e', he'⟩ _ v he_cov.choose_spec.choose_spec hf1)
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective]
    have hle_sum : (Finset.univ.filter fun e : E ↦ f (flowEdge e) (flowVert v) = 1).card ≤
        ∑ e : E, f (flowEdge e) (flowVert v) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_le_sum fun e _ ↦ by
        split_ifs with h
        · omega
        · exact Nat.zero_le _
    have hcap := f.le_cap (flowVert v) flowSink
    dsimp only [flowNetwork, flowVert, flowSink] at hcap
    dsimp only [extractSolFromFlow]
    rw [mul_comm]
    exact (hle_sum.trans_eq hvert_cons).trans hcap
  · -- (4) Partition constraint for every group `g`
    intro g
    have hout_cons : ∑ e : E, f (flowEdge e) (flowOut g) = f (flowOut g) flowSink := by
      have hc := f.conserve (flowOut g) (by simp [flowNetwork, flowSrc, flowOut])
        (by simp [flowNetwork, flowSink, flowOut])
      have hin : ∑ u : FlowNode V E ω, f u (flowOut g) = ∑ e : E, f (flowEdge e) (flowOut g) := by
        simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        change f flowSrc (flowOut g) +
          ((∑ e : E, f (flowEdge e) (flowOut g)) +
            ((∑ w : V, f (flowVert w) (flowOut g)) +
              ((∑ g' : Fin ω, f (flowOut g') (flowOut g)) + f flowSink (flowOut g)))) = _
        have h0s : f flowSrc (flowOut g) = 0 := flow_eq_zero_of_cap_eq_zero f rfl
        have h0v : ∀ w : V, f (flowVert w) (flowOut g) = 0 :=
          fun _ ↦ flow_eq_zero_of_cap_eq_zero f rfl
        have h0o : ∀ g' : Fin ω, f (flowOut g') (flowOut g) = 0 :=
          fun _ ↦ flow_eq_zero_of_cap_eq_zero f rfl
        have h0t : f flowSink (flowOut g) = 0 := flow_eq_zero_of_cap_eq_zero f rfl
        simp [h0s, h0v, h0o, h0t]
      have hout : ∑ u : FlowNode V E ω, f (flowOut g) u = f (flowOut g) flowSink := by
        simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        change f (flowOut g) flowSrc +
          ((∑ e : E, f (flowOut g) (flowEdge e)) +
            ((∑ w : V, f (flowOut g) (flowVert w)) +
              ((∑ g' : Fin ω, f (flowOut g) (flowOut g')) + f (flowOut g) flowSink))) = _
        have h0s := hzero_in (flowOut g)
        have h0e : ∀ e : E, f (flowOut g) (flowEdge e) = 0 := fun e ↦
          hzero_edge_in e (flowOut g) (by simp [flowOut, flowSrc])
        have h0v : ∀ w : V, f (flowOut g) (flowVert w) = 0 :=
          fun _ ↦ flow_eq_zero_of_cap_eq_zero f rfl
        have h0o : ∀ g' : Fin ω, f (flowOut g) (flowOut g') = 0 :=
          fun _ ↦ flow_eq_zero_of_cap_eq_zero f rfl
        simp [h0s, h0e, h0v, h0o]
      rw [hin, hout] at hc
      exact hc
    let Eg : Finset E := Finset.univ.filter fun e : E ↦ I.group e.1 = g
    let EgCov : Finset E := Eg.filter fun e : E ↦ ∃ w : V, f (flowEdge e) (flowVert w) = 1
    let EgOut : Finset E := Eg.filter fun e : E ↦ f (flowEdge e) (flowOut g) = 1
    have hEg_card : Eg.card = (I.groupEdges g).card := by
      have himg : Eg.image Subtype.val = I.groupEdges g := by
        ext e
        simp only [Eg, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          CPVCInstance.mem_groupEdges]
        exact ⟨fun ⟨⟨e', he'⟩, hg, heq⟩ ↦ by cases heq; exact ⟨(I.mem_edgeFinset).1 he', hg⟩,
          fun ⟨he, hg⟩ ↦ ⟨⟨e, (I.mem_edgeFinset).2 he⟩, hg, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hEg_sub : Eg ⊆ EgCov ∪ EgOut := by
      intro e he
      have hge : I.group e.1 = g := (Finset.mem_filter.1 he).2
      have hc := hedge_cons e
      rw [hge] at hc
      by_cases h0 : f (flowEdge e) (flowOut g) = 0
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, ?_⟩)
        have hsum1 : ∑ w : V, f (flowEdge e) (flowVert w) = 1 := by omega
        obtain ⟨w, _, hw_pos⟩ : ∃ w ∈ Finset.univ, 0 < f (flowEdge e) (flowVert w) := by
          by_contra hall
          push Not at hall
          have hz : ∑ w : V, f (flowEdge e) (flowVert w) = 0 :=
            Finset.sum_eq_zero fun w hw ↦ Nat.eq_zero_of_le_zero (hall w hw)
          omega
        have hw_le : f (flowEdge e) (flowVert w) ≤ 1 := by
          have hcap1 : (flowNetwork I x).cap (flowEdge e) (flowVert w) ≤ 1 := by
            change (if w ∈ e.1 then 1 else 0) ≤ 1
            split_ifs <;> omega
          exact (f.le_cap (flowEdge e) (flowVert w)).trans hcap1
        exact ⟨w, by omega⟩
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, ?_⟩)
        have hle : f (flowEdge e) (flowOut g) ≤ 1 := by
          have := f.le_cap (flowEdge e) (flowOut g)
          simp [flowNetwork, flowEdge, flowOut, hge] at this
          omega
        omega
    have hEgOut_le : EgOut.card ≤ (I.groupEdges g).card - I.req g := by
      have hle1 : EgOut.card ≤ ∑ e : E, f (flowEdge e) (flowOut g) := by
        rw [Finset.card_eq_sum_ones]
        calc ∑ _e ∈ EgOut, 1
            = ∑ e ∈ EgOut, f (flowEdge e) (flowOut g) :=
              Finset.sum_congr rfl fun e he ↦ (Finset.mem_filter.1 he).2.symm
          _ ≤ ∑ e : E, f (flowEdge e) (flowOut g) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hcap := f.le_cap (flowOut g) flowSink
      dsimp only [flowNetwork, flowOut, flowSink] at hcap
      exact (hle1.trans_eq hout_cons).trans hcap
    have hcov_set : {e ∈ (extractSolFromFlow I x f).covered | I.group e = g} =
        (EgCov.image Subtype.val : Set (Set V)) := by
      ext e
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, EgCov, Eg,
        Finset.mem_filter, Finset.mem_univ, true_and, extractSolFromFlow]
      constructor
      · rintro ⟨⟨he, w, hf1⟩, hg⟩
        exact ⟨⟨e, he⟩, ⟨hg, w, hf1⟩, rfl⟩
      · rintro ⟨⟨e', he'⟩, ⟨hg, w, hf1⟩, rfl⟩
        exact ⟨⟨he', w, hf1⟩, hg⟩
    rw [hcov_set, Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective]
    have hunion := (Finset.card_le_card hEg_sub).trans (Finset.card_union_le EgCov EgOut)
    have hreqg := hreq g
    omega

/-- Execute Edmonds–Karp on `flowNetwork I x` and return both the extracted combinatorial solution
(when a saturating flow of value `|E(H)|` exists and `∀ g, ρ_g ≤ |E_g|`) and the number of
shortest-path augmentations performed. -/
noncomputable def edmondsKarpFlowRound [Fintype V] (I : CPVCInstance V ω) (x : V → ℕ) :
    Option (CPVCSolution V) × ℕ := by
  classical
  let E := {e : Set V // e ∈ I.edgeFinset}
  let N := flowNetwork I x
  let eFin := Fintype.equivFin (FlowNode V E ω)
  let out := edmondsKarpDense (N.reindex eFin)
  exact if _ : (∀ g : Fin ω, I.req g ≤ (I.groupEdges g).card) ∧
      out.flow.value = (I.edgeFinset.card : ℤ) then
    (some (extractSolFromFlow I x (out.flow.ofReindex eFin)), out.augmentations)
  else
    (none, out.augmentations)

/-- Polynomial augmentation-count bound for `edmondsKarpFlowRound`: at most `N_nodes * N_arcs`
shortest-path augmentations, where `N_nodes = |V| + |E| + ω + 2`. -/
theorem edmondsKarpFlowRound_augmentations_le [Fintype V] (I : CPVCInstance V ω) (x : V → ℕ) :
    let E := {e : Set V // e ∈ I.edgeFinset}
    let N := (flowNetwork I x).reindex (Fintype.equivFin (FlowNode V E ω))
    (edmondsKarpFlowRound I x).2 ≤ Fintype.card (FlowNode V E ω) * N.posArcs.card := by
  classical
  dsimp only [edmondsKarpFlowRound]
  have hst : ((flowNetwork I x).reindex
      (Fintype.equivFin (FlowNode V {e : Set V // e ∈ I.edgeFinset} ω))).s ≠
      ((flowNetwork I x).reindex
        (Fintype.equivFin (FlowNode V {e : Set V // e ∈ I.edgeFinset} ω))).t := by
    intro h
    exact flowNetwork_s_ne_t I x ((Fintype.equivFin _).injective h)
  have hcorr := edmondsKarpDense_correct hst
  split_ifs <;> exact hcorr.2.2.2.2.2

/-- Soundness of `edmondsKarpFlowRound`: whenever it returns `some sol`, `sol` is a feasible
soft-capacitated C-PVC solution with `sol.x = x`. -/
theorem isSoftFeasibleSol_of_edmondsKarpFlowRound_eq_some [Fintype V] (I : CPVCInstance V ω)
    {x : V → ℕ} {sol : CPVCSolution V}
    (h : (edmondsKarpFlowRound I x).1 = some sol) :
    I.IsSoftFeasibleSol sol ∧ sol.x = x := by
  classical
  dsimp only [edmondsKarpFlowRound] at h
  split_ifs at h with hcond
  injection h with hsol
  subst hsol
  refine ⟨isSoftFeasibleSol_extractSolFromFlow I _ hcond.1 ?_, rfl⟩
  rw [Network.Flow.value_ofReindex]
  exact hcond.2

/-- **Lemma `lem:flow` (combinatorial + polynomial-time Edmonds–Karp version, `main.tex:257-272`)**:
If `⟨x, y⟩` is a feasible fractional solution to the C-PVC LP relaxation with integral `x : V → ℕ`,
then `edmondsKarpFlowRound I x` succeeds in polynomial time (`≤ |V_F| * |posArcs_F|` augmentations)
and returns a feasible integral combinatorial solution `sol` with `sol.x = x` together with an
integral assignment `ŷ : Set V → V → ℝ` (`ŷ e v ∈ {0, 1}`). -/
theorem lem_flow_integral_rounding [Fintype V] (I : CPVCInstance V ω)
    {x : V → ℕ} {y : Set V → V → ℝ}
    (hfeas : I.IsFracFeasible (fun v ↦ (x v : ℝ)) y) :
    ∃ sol : CPVCSolution V,
      (edmondsKarpFlowRound I x).1 = some sol ∧
      I.IsSoftFeasibleSol sol ∧
      sol.x = x ∧
      ∃ yhat : Set V → V → ℝ,
        (∀ e v, yhat e v = 0 ∨ yhat e v = 1) ∧
        I.IsFracFeasible (fun v ↦ (x v : ℝ)) yhat := by
  classical
  let E := {e : Set V // e ∈ I.edgeFinset}
  let N := flowNetwork I x
  let eFin := Fintype.equivFin (FlowNode V E ω)
  have hreq : ∀ g : Fin ω, I.req g ≤ (I.groupEdges g).card := by
    intro g
    have h1 := hfeas.group_cov g
    have h2 : ∑ e ∈ I.groupEdges g, ∑ v : V, y e v ≤ ∑ _e ∈ I.groupEdges g, (1 : ℝ) :=
      Finset.sum_le_sum fun e he ↦ hfeas.edge_sum_le e ((I.mem_groupEdges.1 he).1)
    have h3 : (I.req g : ℝ) ≤ ((I.groupEdges g).card : ℝ) := by simpa using h1.trans h2
    exact_mod_cast h3
  have hst : (N.reindex eFin).s ≠ (N.reindex eFin).t := fun h ↦
    flowNetwork_s_ne_t I x (eFin.injective h)
  have hcorr := edmondsKarpDense_correct (N := N.reindex eFin) hst
  set out := edmondsKarpDense (N.reindex eFin) with hout_def
  have hcut_ge : I.edgeFinset.card ≤ (N.reindex eFin).cutCapacity out.cut := by
    let S := Network.cutOfReindex eFin out.cut
    have hScut : N.IsCut S := Network.isCut_cutOfReindex eFin hcorr.2.1.1
    have hnat : I.edgeFinset.card ≤ N.cutCapacity S :=
      card_le_cutCapacity_of_isFracFeasible I hfeas S hScut.1 hScut.2
    rwa [Network.cutCapacity_cutOfReindex] at hnat
  have hval_le : out.flow.value ≤ (I.edgeFinset.card : ℤ) := by
    have h1 := (out.flow.ofReindex eFin).value_le_source_outCap
    rw [Network.Flow.value_ofReindex] at h1
    change out.flow.value ≤ ((flowNetwork I x).cutCapacity {flowSrc} : ℤ) at h1
    rwa [flowNetwork_cutCapacity_src] at h1
  have hval_ge : (I.edgeFinset.card : ℤ) ≤ out.flow.value := by
    rw [hcorr.2.2.1]
    exact_mod_cast hcut_ge
  have hval_eq : out.flow.value = (I.edgeFinset.card : ℤ) := le_antisymm hval_le hval_ge
  have hsome : (edmondsKarpFlowRound I x).1.isSome := by
    dsimp only [edmondsKarpFlowRound]
    rw [dite_eq_left ⟨hreq, hval_eq⟩]
    rfl
  obtain ⟨sol, hsol_eq⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hsol_feas, hsol_x⟩ := isSoftFeasibleSol_of_edmondsKarpFlowRound_eq_some I hsol_eq
  have hemb := I.isFracFeasible_of_softSol hsol_feas
  refine ⟨sol, hsol_eq, hsol_feas, hsol_x,
    CPVCInstance.assignIndicator sol,
    CPVCInstance.assignIndicator_zero_or_one sol, ?_⟩
  simpa [hsol_x] using hemb.1

/-- **Lemma `lem:flow` for `LP-M` (`main.tex:257-259`)**: preserving the `LP-M` constraints
(`x_v ≥ 1` on `V_ω`, `x_v = 0` on `V_∞`). -/
theorem lem_flow_lpm [Fintype V] (I : CPVCInstance V ω) (Vω : Finset V)
    {x : V → ℕ} {y : Set V → V → ℝ}
    (hfeas : I.IsLPMFeasible Vω (fun v ↦ (x v : ℝ)) y) :
    ∃ yhat : Set V → V → ℝ,
      (∀ e v, yhat e v = 0 ∨ yhat e v = 1) ∧
      I.IsLPMFeasible Vω (fun v ↦ (x v : ℝ)) yhat := by
  obtain ⟨_, _, _, _, yhat, hint, hfrac⟩ := lem_flow_integral_rounding I hfeas.frac
  exact ⟨yhat, hint, ⟨hfrac, hfeas.one_le_guessed, hfeas.zero_forbidden⟩⟩

/-- Exact decidable feasibility characterization via Edmonds–Karp: an integral copy vector `x`
extends to a feasible soft-capacitated C-PVC solution iff `edmondsKarpFlowRound I x` succeeds. -/
theorem edmondsKarpFlowRound_isSome_iff [Fintype V] (I : CPVCInstance V ω) (x : V → ℕ) :
    (edmondsKarpFlowRound I x).1.isSome ↔ ∃ sol, I.IsSoftFeasibleSol sol ∧ sol.x = x := by
  constructor
  · intro h
    obtain ⟨sol, hsol⟩ := Option.isSome_iff_exists.1 h
    exact ⟨sol, isSoftFeasibleSol_of_edmondsKarpFlowRound_eq_some I hsol⟩
  · rintro ⟨sol, hsol, rfl⟩
    obtain ⟨sol', hsome, _⟩ := lem_flow_integral_rounding I (I.isFracFeasible_of_softSol hsol).1
    simp [hsome]

end FlowRounding

end Papers.arxiv_2512_17844
