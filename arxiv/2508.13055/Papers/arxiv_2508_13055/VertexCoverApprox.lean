module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Weighted Partition Vertex and Edge Cover", arXiv:2508.13055,
   https://arxiv.org/abs/2508.13055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13055.Defs
public import Mathlib.Analysis.Convex.Extreme
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: 2-Factor Approximation for WP-PVC (`thm:VC1`)

This module formalizes Section 2 (`main.tex:198-359`) and Theorem 2 (`thm:VC1`,
`main.tex:151-154`) of Rajni Dabas, Samir Khuller, and Emilie Rivkin, *Weighted Partition Vertex
and Edge Cover* (`arXiv:2508.13055`).

## Main definitions

* `Papers.arxiv_2508_13055.modifiedWeight`, `Papers.arxiv_2508_13055.IsModifiedLPFeasible`,
  `Papers.arxiv_2508_13055.optModifiedLP`: the guess-modified LP (`main.tex:215-237`), using
  non-strict weight comparison `w(v) ≤ w(v'_1)` for tie-breaking (matching Section 2.1
  `main.tex:347`).
* `Papers.arxiv_2508_13055.phiAssign`, `Papers.arxiv_2508_13055.yTilde`,
  `Papers.arxiv_2508_13055.xTilde`: the concentration map `φ : E → V` and scaled solution
  `(x̃, ỹ)` of Lemma `lem:phi` (`main.tex:242-274`).
* `Papers.arxiv_2508_13055.assignedEdges`, `Papers.arxiv_2508_13055.assignedProfit`,
  `Papers.arxiv_2508_13055.IsSparseLPFeasible`, `Papers.arxiv_2508_13055.sparseLPObj`:
  the sparse LP (`main.tex:276-286`).
* `Papers.arxiv_2508_13055.fractionalVerts`, `Papers.arxiv_2508_13055.roundedCover`:
  fractional support `V_F` and rounded integral cover `S = V_ω ∪ {v | ẑ_v > 0}`.

## Main results

* `Papers.arxiv_2508_13055.strict_modifiedWeight_infeasible_equal_weights`: Case-1 witness
  showing that the literal strict inequality `w(v) < w(v'_1)` in `main.tex:223` yields an
  infeasible modified instance on equal-weight graphs; repaired by `w(v) ≤ w(v'_1)`.
* `Papers.arxiv_2508_13055.optModifiedLP_add_guess_le_opt`: lower bound
  `OPT_LP + w(V_ω) ≤ OPT` (`main.tex:236`).
* `Papers.arxiv_2508_13055.lemma_phi`: Lemma `lem:phi` (`main.tex:242-250`).
* `Papers.arxiv_2508_13055.lemma_sparse_opt`: Lemma `lem:sparse-opt` (`main.tex:293-295`).
* `Papers.arxiv_2508_13055.card_fractional_le_of_extremePoint` and
  `Papers.arxiv_2508_13055.exists_optimal_sparseLP_card_fractional_le`: the sparse LP
  fractionality bound (`|V_F| ≤ ω`, `main.tex:311-313`).
* `Papers.arxiv_2508_13055.theorem_VC1`: Theorem 2 (`thm:VC1`, `main.tex:151-154`), proving
  that every feasible WP-PVC instance admits a feasible 2-approximate cover via guessing `V_ω`,
  concentrating coverage, and rounding a low-fractionality sparse-LP optimum.
* `Papers.arxiv_2508_13055.theorem_VC1_guess_count`: combinatorial bound showing at most
  `∑_{k ≤ ω} C(n, k) ≤ (n + 1)^ω` guesses (`C(n, ω) ≤ n^ω` LP pairs).
* `Papers.arxiv_2508_13055.wppvc_two_approx_nonvacuity`: non-degenerate non-vacuity witness.
-/

public section

namespace Papers.arxiv_2508_13055

/-! ### 1. Guessing the Heaviest `ω` Vertices and the Modified LP (`main.tex:210-237`) -/

section GuessAndModifiedLP

variable {V : Type*} {ω : ℕ}

/-- Every finite set `S` of cardinality at least `k` contains a `k`-element subset `V_k ⊆ S`
whose elements are at least as heavy as every element in `S \ V_k`. -/
theorem exists_heaviest_subset [DecidableEq V] (w : V → ℝ) (S : Finset V) {k : ℕ}
    (hk : k ≤ S.card) :
    ∃ Vk ⊆ S, Vk.card = k ∧ ∀ u ∈ S \ Vk, ∀ v ∈ Vk, w u ≤ w v := by
  induction k generalizing S with
  | zero =>
    exact ⟨∅, Finset.empty_subset S, rfl, fun _ _ _ hv ↦ (Finset.notMem_empty _ hv).elim⟩
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨vmax, hvmaxS, hvmax⟩ := S.exists_max_image w hne
    have hcard : k ≤ (S.erase vmax).card := by
      rw [Finset.card_erase_of_mem hvmaxS]
      omega
    obtain ⟨V', hV'sub, hV'card, hV'heavy⟩ := ih (S.erase vmax) hcard
    have hvnot : vmax ∉ V' := fun h ↦ (Finset.mem_erase.1 (hV'sub h)).1 rfl
    refine ⟨insert vmax V', Finset.insert_subset hvmaxS (hV'sub.trans (Finset.erase_subset _ _)),
      by rw [Finset.card_insert_of_notMem hvnot, hV'card], ?_⟩
    intro u hu v hv
    have huS : u ∈ S := (Finset.mem_sdiff.1 hu).1
    have huNot : u ∉ insert vmax V' := (Finset.mem_sdiff.1 hu).2
    have hune : u ≠ vmax := fun h ↦ huNot (h ▸ Finset.mem_insert_self vmax V')
    have huNotV' : u ∉ V' := fun h ↦ huNot (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.1 hv with rfl | hv'
    · exact hvmax u huS
    · exact hV'heavy u (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hune, huS⟩, huNotV'⟩) v hv'

/-- Minimum vertex weight inside a nonempty guessed subset `V_ω`, corresponding to `w(v'_1)`. -/
def guessMinWeight (inst : WPPVCInstance V ω) (V_ω : Finset V) (hVne : V_ω.Nonempty) : ℝ :=
  V_ω.inf' hVne inst.w

theorem guessMinWeight_le (inst : WPPVCInstance V ω) {V_ω : Finset V} (hVne : V_ω.Nonempty)
    {v : V} (hv : v ∈ V_ω) : guessMinWeight inst V_ω hVne ≤ inst.w v :=
  Finset.inf'_le inst.w hv

theorem le_guessMinWeight (inst : WPPVCInstance V ω) {V_ω : Finset V} (hVne : V_ω.Nonempty)
    {c : ℝ} (hc : ∀ v ∈ V_ω, c ≤ inst.w v) : c ≤ guessMinWeight inst V_ω hVne :=
  (Finset.le_inf'_iff hVne inst.w).2 hc

theorem guessMinWeight_nonneg (inst : WPPVCInstance V ω) {V_ω : Finset V} (hVne : V_ω.Nonempty) :
    0 ≤ guessMinWeight inst V_ω hVne :=
  le_guessMinWeight inst hVne fun v _ ↦ inst.w_nonneg v

theorem card_mul_guessMinWeight_le (inst : WPPVCInstance V ω) {V_ω : Finset V}
    (hVne : V_ω.Nonempty) :
    (V_ω.card : ℝ) * guessMinWeight inst V_ω hVne ≤ inst.vertexWeight V_ω := by
  rw [WPPVCInstance.vertexWeight_eq_sum]
  calc
    (V_ω.card : ℝ) * guessMinWeight inst V_ω hVne =
        ∑ _v ∈ V_ω, guessMinWeight inst V_ω hVne := by simp
    _ ≤ ∑ v ∈ V_ω, inst.w v := Finset.sum_le_sum fun v hv ↦ guessMinWeight_le inst hVne hv

/-- The modified weight function `w'(v)` (`main.tex:220-225`, repaired for ties): `0` on `V_ω` and
`w(v)` outside `V_ω` (while vertices strictly heavier than `w(v'_1)` outside `V_ω` are excluded via
`y_v = 0`). -/
noncomputable def modifiedWeight (inst : WPPVCInstance V ω) (V_ω : Finset V) (v : V) : ℝ := by
  classical
  exact if v ∈ V_ω then 0 else inst.w v

theorem modifiedWeight_nonneg (inst : WPPVCInstance V ω) (V_ω : Finset V) (v : V) :
    0 ≤ modifiedWeight inst V_ω v := by
  classical
  unfold modifiedWeight
  split_ifs
  · exact le_rfl
  · exact inst.w_nonneg v

theorem modifiedWeight_of_mem (inst : WPPVCInstance V ω) {V_ω : Finset V} {v : V}
    (hv : v ∈ V_ω) : modifiedWeight inst V_ω v = 0 := by
  classical
  simp [modifiedWeight, hv]

theorem modifiedWeight_of_notMem (inst : WPPVCInstance V ω) {V_ω : Finset V} {v : V}
    (hv : v ∉ V_ω) : modifiedWeight inst V_ω v = inst.w v := by
  classical
  simp [modifiedWeight, hv]

variable [Fintype V]

/-- Predicate characterizing vertices excluded from the modified LP (`w'(v) = ∞`): vertices outside
`V_ω` whose weight strictly exceeds `w(v'_1)` (non-strict tie-breaking repair of `main.tex:223`). -/
def isExcludedVert (inst : WPPVCInstance V ω) (V_ω : Finset V) (hVne : V_ω.Nonempty)
    (v : V) : Prop :=
  v ∉ V_ω ∧ guessMinWeight inst V_ω hVne < inst.w v

/-- Feasibility of `(x, y)` in the guess-modified LP (`main.tex:215-229`). -/
def IsModifiedLPFeasible (inst : WPPVCInstance V ω) (V_ω : Finset V) (hVne : V_ω.Nonempty)
    (x : Sym2 V → ℝ) (y : V → ℝ) : Prop :=
  inst.IsLPFeasible x y ∧ ∀ v : V, isExcludedVert inst V_ω hVne v → y v = 0

/-- Cost of a fractional solution under the modified weight function `w'`. -/
noncomputable def modifiedLPCost (inst : WPPVCInstance V ω) (V_ω : Finset V) (y : V → ℝ) : ℝ :=
  ∑ v : V, modifiedWeight inst V_ω v * y v

theorem modifiedLPCost_eq_sum (inst : WPPVCInstance V ω) (V_ω : Finset V) (y : V → ℝ) :
    modifiedLPCost inst V_ω y = ∑ v : V, modifiedWeight inst V_ω v * y v := by rfl

theorem modifiedLPCost_nonneg (inst : WPPVCInstance V ω) (V_ω : Finset V) {y : V → ℝ}
    (hy : ∀ v, 0 ≤ y v) : 0 ≤ modifiedLPCost inst V_ω y :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (modifiedWeight_nonneg inst V_ω v) (hy v)

/-- Optimal value `OPT_LP` of the guess-modified LP (`main.tex:229`). -/
noncomputable def optModifiedLP (inst : WPPVCInstance V ω) (V_ω : Finset V)
    (hVne : V_ω.Nonempty) : ℝ :=
  sInf {c : ℝ | ∃ x y, IsModifiedLPFeasible inst V_ω hVne x y ∧ modifiedLPCost inst V_ω y = c}

theorem optModifiedLP_le_cost (inst : WPPVCInstance V ω) {V_ω : Finset V} (hVne : V_ω.Nonempty)
    {x : Sym2 V → ℝ} {y : V → ℝ} (hxy : IsModifiedLPFeasible inst V_ω hVne x y) :
    optModifiedLP inst V_ω hVne ≤ modifiedLPCost inst V_ω y := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨x', y', hxy', rfl⟩
    exact modifiedLPCost_nonneg inst V_ω hxy'.1.y_nonneg
  · exact ⟨x, y, hxy, rfl⟩

/-- Lower bound `OPT_LP + ∑_{v ∈ V_ω} w(v) ≤ OPT` for the correct guess `V_ω ⊆ S*`
(`main.tex:236`). -/
theorem optModifiedLP_add_guess_le_opt [DecidableEq V] (inst : WPPVCInstance V ω)
    {S : Finset V} (hS : inst.IsFeasibleCover S) {V_ω : Finset V} (hVsub : V_ω ⊆ S)
    (hVne : V_ω.Nonempty) (hheavy : ∀ u ∈ S \ V_ω, ∀ v ∈ V_ω, inst.w u ≤ inst.w v) :
    IsModifiedLPFeasible inst V_ω hVne
        (WPPVCInstance.coverEdgeInd S) (WPPVCInstance.coverVertexInd S) ∧
      optModifiedLP inst V_ω hVne + inst.vertexWeight V_ω ≤ inst.vertexWeight S := by
  classical
  have hmod : IsModifiedLPFeasible inst V_ω hVne
      (WPPVCInstance.coverEdgeInd S) (WPPVCInstance.coverVertexInd S) := by
    refine ⟨inst.isLPFeasible_indicator hS, ?_⟩
    intro v ⟨hvNot, hvgt⟩
    by_cases hvS : v ∈ S
    · have hle : inst.w v ≤ guessMinWeight inst V_ω hVne :=
        le_guessMinWeight inst hVne fun u hu ↦ hheavy v (Finset.mem_sdiff.2 ⟨hvS, hvNot⟩) u hu
      linarith
    · simp [WPPVCInstance.coverVertexInd_eq_ite, hvS]
  have hcost : modifiedLPCost inst V_ω (WPPVCInstance.coverVertexInd S) + inst.vertexWeight V_ω =
      inst.vertexWeight S := by
    rw [modifiedLPCost_eq_sum, WPPVCInstance.vertexWeight_eq_sum, WPPVCInstance.vertexWeight_eq_sum]
    have h1 : ∑ v : V, modifiedWeight inst V_ω v * WPPVCInstance.coverVertexInd S v =
        ∑ v ∈ S \ V_ω, inst.w v := by
      have hterm : ∀ v : V, modifiedWeight inst V_ω v * WPPVCInstance.coverVertexInd S v =
          if v ∈ S \ V_ω then inst.w v else 0 := fun v ↦ by
        simp only [modifiedWeight, WPPVCInstance.coverVertexInd_eq_ite, Finset.mem_sdiff]
        by_cases hvS : v ∈ S <;> by_cases hvV : v ∈ V_ω <;> simp [hvS, hvV]
      simp_rw [hterm]
      simp only [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Finset.sum_sdiff hVsub]
  have hopt := optModifiedLP_le_cost inst hVne hmod
  exact ⟨hmod, by linarith⟩

/-- Attainment of the modified LP optimum `optModifiedLP`, proved via
`Matrix.exists_isGreatest_of_bddAbove` from `CslibFrontier`. -/
theorem exists_optimal_modifiedLP (inst : WPPVCInstance V ω) {V_ω : Finset V}
    (hVne : V_ω.Nonempty) (hfeas : ∃ x y, IsModifiedLPFeasible inst V_ω hVne x y) :
    ∃ x y, IsModifiedLPFeasible inst V_ω hVne x y ∧
      modifiedLPCost inst V_ω y = optModifiedLP inst V_ω hVne := by
  classical
  let E := {e : Sym2 V // e ∈ inst.G.edgeFinset}
  let ι := (Fin ω ⊕ (V × V)) ⊕ ((V ⊕ V) ⊕ (E ⊕ E))
  let A : Matrix ι (V ⊕ E) ℝ := Matrix.of fun row col ↦
    match row with
    | Sum.inl (Sum.inl g) =>
      match col with
      | Sum.inl _ => 0
      | Sum.inr e => if inst.group e.1 = g then -inst.p e.1 else 0
    | Sum.inl (Sum.inr (u, v)) =>
      if inst.G.Adj u v then
        match col with
        | Sum.inl z => (if z = u then -1 else 0) + (if z = v then -1 else 0)
        | Sum.inr e => if e.1 = s(u, v) then 1 else 0
      else 0
    | Sum.inr (Sum.inl (Sum.inl v)) =>
      match col with
      | Sum.inl z => if z = v then -1 else 0
      | Sum.inr _ => 0
    | Sum.inr (Sum.inl (Sum.inr v)) =>
      match col with
      | Sum.inl z => if z = v then 1 else 0
      | Sum.inr _ => 0
    | Sum.inr (Sum.inr (Sum.inl e)) =>
      match col with
      | Sum.inl _ => 0
      | Sum.inr e' => if e' = e then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr e)) =>
      match col with
      | Sum.inl _ => 0
      | Sum.inr e' => if e' = e then 1 else 0
  let b : ι → ℝ := fun row ↦
    match row with
    | Sum.inl (Sum.inl g) => -inst.ρ g
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr (Sum.inl (Sum.inl _)) => 0
    | Sum.inr (Sum.inl (Sum.inr v)) => if isExcludedVert inst V_ω hVne v then 0 else 1
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr _)) => 1
  let c : V ⊕ E → ℝ := fun col ↦
    match col with
    | Sum.inl v => -modifiedWeight inst V_ω v
    | Sum.inr _ => 0
  have hencode : ∀ (x : Sym2 V → ℝ) (y : V → ℝ), IsModifiedLPFeasible inst V_ω hVne x y →
      Matrix.mulVec A (Sum.elim y (fun e : E ↦ x e.1)) ≤ b := by
    intro x y ⟨hxy, hexcl⟩ row
    rcases row with (g | ⟨u, v⟩) | ((v | v) | (e | e))
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr]
      have hsum : ∑ e : E, (if inst.group e.1 = g then -inst.p e.1 else 0) * x e.1 =
          -(∑ e ∈ inst.groupEdges g, inst.p e * x e) := by
        have hfg : inst.groupEdges g = inst.G.edgeFinset.filter (fun e ↦ inst.group e = g) := by
          ext e; rw [inst.mem_groupEdges]; simp [SimpleGraph.mem_edgeFinset]
        rw [hfg, ← Finset.sum_neg_distrib, Finset.sum_filter,
          ← Finset.sum_coe_sort inst.G.edgeFinset]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> ring
      rw [hsum]
      linarith [hxy.group_cov g]
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr]
      by_cases hadj : inst.G.Adj u v
      · simp only [hadj, ↓reduceIte]
        have hV : ∑ z : V, ((if z = u then (-1 : ℝ) else 0) + (if z = v then -1 else 0)) * y z =
            -y u - y v := by
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          ring
        have hmem : s(u, v) ∈ inst.G.edgeFinset := SimpleGraph.mem_edgeFinset.2 hadj
        have hE : ∑ e : E, (if e.1 = s(u, v) then (1 : ℝ) else 0) * x e.1 = x s(u, v) := by
          have heq : ∀ e : E, (e.1 = s(u, v)) ↔ e = ⟨s(u, v), hmem⟩ :=
            fun e ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
          simp only [heq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
        rw [hV, hE]
        linarith [hxy.edge_le u v hadj]
      · simp [hadj]
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, add_zero, Sum.elim_inl, ite_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [hxy.y_nonneg v]
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, add_zero, Sum.elim_inl, ite_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs with hv
      · exact le_of_eq (hexcl v hv)
      · exact hxy.y_le_one v
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr, ite_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [hxy.x_nonneg e.1 (SimpleGraph.mem_edgeFinset.1 e.2)]
    · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr, ite_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hxy.x_le_one e.1 (SimpleGraph.mem_edgeFinset.1 e.2)
  have hdecode : ∀ z : V ⊕ E → ℝ, Matrix.mulVec A z ≤ b →
      IsModifiedLPFeasible inst V_ω hVne
        (fun e ↦ if h : e ∈ inst.G.edgeFinset then z (Sum.inr ⟨e, h⟩) else 0)
        (fun v ↦ z (Sum.inl v)) := by
    intro z hz
    have hy_nonneg : ∀ v : V, 0 ≤ z (Sum.inl v) := fun v ↦ by
      have hrow := hz (Sum.inr (Sum.inl (Sum.inl v)))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, add_zero, ite_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hrow
      linarith
    have hy_ub : ∀ v : V, z (Sum.inl v) ≤ if isExcludedVert inst V_ω hVne v then 0 else 1 :=
      fun v ↦ by
        have hrow := hz (Sum.inr (Sum.inl (Sum.inr v)))
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          zero_mul, Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at hrow
        exact hrow
    refine ⟨⟨?_, ?_, ?_, ?_, hy_nonneg, ?_⟩, ?_⟩
    · intro g
      have hrow := hz (Sum.inl (Sum.inl g))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add] at hrow
      have hfg : inst.groupEdges g = inst.G.edgeFinset.filter (fun e ↦ inst.group e = g) := by
        ext e; rw [inst.mem_groupEdges]; simp [SimpleGraph.mem_edgeFinset]
      have hsum : ∑ e : E, (if inst.group e.1 = g then -inst.p e.1 else 0) * z (Sum.inr e) =
          -(∑ e ∈ inst.groupEdges g,
            inst.p e * if h : e ∈ inst.G.edgeFinset then z (Sum.inr ⟨e, h⟩) else 0) := by
        rw [hfg, ← Finset.sum_neg_distrib, Finset.sum_filter,
          ← Finset.sum_coe_sort inst.G.edgeFinset]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [e.2, ↓reduceDIte]
        split_ifs <;> ring
      rw [hsum] at hrow
      linarith
    · intro u v hadj
      have hrow := hz (Sum.inl (Sum.inr (u, v)))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        hadj, ↓reduceIte] at hrow
      have hV : ∑ w : V, ((if w = u then (-1 : ℝ) else 0) + (if w = v then -1 else 0)) *
          z (Sum.inl w) = -z (Sum.inl u) - z (Sum.inl v) := by
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
      have hmem : s(u, v) ∈ inst.G.edgeFinset := SimpleGraph.mem_edgeFinset.2 hadj
      have hE : ∑ e : E, (if e.1 = s(u, v) then (1 : ℝ) else 0) * z (Sum.inr e) =
          z (Sum.inr ⟨s(u, v), hmem⟩) := by
        have heq : ∀ e : E, (e.1 = s(u, v)) ↔ e = ⟨s(u, v), hmem⟩ :=
          fun e ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
        simp only [heq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [hV, hE] at hrow
      simp only [hmem, ↓reduceDIte]
      linarith
    · intro e he
      have heF : e ∈ inst.G.edgeFinset := SimpleGraph.mem_edgeFinset.2 he
      have hrow := hz (Sum.inr (Sum.inr (Sum.inl ⟨e, heF⟩)))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add, ite_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hrow
      simp only [heF, ↓reduceDIte]
      linarith
    · intro e he
      have heF : e ∈ inst.G.edgeFinset := SimpleGraph.mem_edgeFinset.2 he
      have hrow := hz (Sum.inr (Sum.inr (Sum.inr ⟨e, heF⟩)))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hrow
      simp only [heF, ↓reduceDIte]
      exact hrow
    · intro v
      have h := hy_ub v
      split_ifs at h
      · linarith
      · exact h
    · intro v hv
      have h := hy_ub v
      simp only [hv, ↓reduceIte] at h
      linarith [hy_nonneg v]
  have hobj : ∀ z : V ⊕ E → ℝ, dotProduct c z = -modifiedLPCost inst V_ω (fun v ↦ z (Sum.inl v)) :=
    fun z ↦ by
      simp only [c, dotProduct, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero,
        modifiedLPCost, neg_mul, Finset.sum_neg_distrib]
  have hP : ∃ z : V ⊕ E → ℝ, Matrix.mulVec A z ≤ b := by
    obtain ⟨x, y, hxy⟩ := hfeas
    exact ⟨Sum.elim y (fun e : E ↦ x e.1), hencode x y hxy⟩
  have hbdd : BddAbove ((dotProduct c ·) '' {z | Matrix.mulVec A z ≤ b}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [hobj z]
    have hdec := hdecode z hz
    linarith [modifiedLPCost_nonneg inst V_ω hdec.1.y_nonneg]
  obtain ⟨z, hz, hgreatest⟩ := Matrix.exists_isGreatest_of_bddAbove A b c hP hbdd
  let xOpt : Sym2 V → ℝ := fun e ↦ if h : e ∈ inst.G.edgeFinset then z (Sum.inr ⟨e, h⟩) else 0
  let yOpt : V → ℝ := fun v ↦ z (Sum.inl v)
  have hOpt : IsModifiedLPFeasible inst V_ω hVne xOpt yOpt := hdecode z hz
  refine ⟨xOpt, yOpt, hOpt, ?_⟩
  apply le_antisymm
  · apply le_csInf
    · exact ⟨modifiedLPCost inst V_ω yOpt, xOpt, yOpt, hOpt, rfl⟩
    · rintro val ⟨x', y', hxy', rfl⟩
      have hmem : dotProduct c (Sum.elim y' (fun e : E ↦ x' e.1)) ∈
          (dotProduct c ·) '' {w | Matrix.mulVec A w ≤ b} :=
        ⟨Sum.elim y' (fun e : E ↦ x' e.1), hencode x' y' hxy', rfl⟩
      have hle := hgreatest.2 hmem
      rw [hobj, hobj] at hle
      simpa only [Sum.elim_inl, neg_le_neg_iff] using hle
  · exact optModifiedLP_le_cost inst hVne hOpt

end GuessAndModifiedLP

/-! ### 2. Case-1 Counterexample to Strict Inequality `w(v) < w(v'_1)` (`main.tex:223`) -/

/-- A 4-vertex graph consisting of two disjoint edges `{0, 1}` and `{2, 3}`. -/
def twoDisjointEdgesGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    tauto⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1] at h2⟩

/-- Equal-weight WP-PVC instance on two disjoint edges with `w ≡ 1`, `p ≡ 1`, `ω = 1`, `ρ_0 = 2`. -/
def equalWeightWitnessInstance : WPPVCInstance (Fin 4) 1 where
  G := twoDisjointEdgesGraph
  w := fun _ ↦ 1
  w_nonneg := fun _ ↦ zero_le_one
  p := fun _ ↦ 1
  p_nonneg := fun _ ↦ zero_le_one
  group := fun _ ↦ 0
  ρ := fun _ ↦ 2
  ρ_nonneg := fun _ ↦ by norm_num

/-- **Case-1 counterexample for the strict inequality `w(v) < w(v'_1)` (`main.tex:223`)**:
on `equalWeightWitnessInstance` (two disjoint edges, unit weights `w ≡ 1`, `ω = 1`, `ρ_0 = 2`),
every optimal integral cover has size `2 ≥ ω` (e.g. `{0, 2}`), yet for **every** 1-element guess
`V_ω = {v_0}`, the literal strict finite-weight domain `{v | v ∈ V_ω ∨ w(v) < w(v'_1)}` equals
`{v_0}` and supports **no** feasible cover (and no feasible LP solution). Replacing `<` with `≤`
(as in Section 2.1 `main.tex:347`) repairs this without affecting the 2-approximation analysis. -/
theorem strict_modifiedWeight_infeasible_equal_weights :
    equalWeightWitnessInstance.IsFeasibleCover {0, 2} ∧
    (∀ S : Finset (Fin 4), equalWeightWitnessInstance.IsFeasibleCover S → 2 ≤ S.card) ∧
    ∀ (V_ω : Finset (Fin 4)) (hVne : V_ω.Nonempty), V_ω.card = 1 →
      ¬ ∃ S : Finset (Fin 4),
        (∀ v ∈ S, v ∈ V_ω ∨ equalWeightWitnessInstance.w v <
          guessMinWeight equalWeightWitnessInstance V_ω hVne) ∧
        equalWeightWitnessInstance.IsFeasibleCover S := by
  have hedges : equalWeightWitnessInstance.groupEdges 0 = {s(0, 1), s(2, 3)} := by
    ext e
    rw [WPPVCInstance.mem_groupEdges]
    simp only [equalWeightWitnessInstance, and_true, Finset.mem_insert, Finset.mem_singleton]
    induction e using Sym2.inductionOn with
    | hf u v =>
      simp only [SimpleGraph.mem_edgeSet, twoDisjointEdgesGraph, Sym2.eq_iff]
      tauto
  have hne_edges : (s((0 : Fin 4), 1) : Sym2 (Fin 4)) ≠ s(2, 3) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp at h0
  have hfeas02 : equalWeightWitnessInstance.IsFeasibleCover {0, 2} := by
    rw [WPPVCInstance.isFeasibleCover_iff]
    intro g
    obtain rfl : g = 0 := Subsingleton.elim g 0
    have hall : ∀ e ∈ equalWeightWitnessInstance.groupEdges 0,
        WPPVCInstance.edgeCoveredBy ({0, 2} : Finset (Fin 4)) e := by
      intro e he
      rw [hedges] at he
      rcases Finset.mem_insert.1 he with rfl | he'
      · exact (WPPVCInstance.edgeCoveredBy_iff _ _).2 ⟨0, by simp, Sym2.mem_mk_left 0 1⟩
      · rw [Finset.mem_singleton.1 he']
        exact (WPPVCInstance.edgeCoveredBy_iff _ _).2 ⟨2, by simp, Sym2.mem_mk_left 2 3⟩
    rw [WPPVCInstance.coveredProfit_eq_totalGroupProfit_of_forall_covered _ hall,
      WPPVCInstance.totalGroupProfit_eq_sum, hedges, Finset.sum_pair hne_edges]
    simp only [equalWeightWitnessInstance]
    norm_num
  have hcard2 : ∀ S : Finset (Fin 4),
      equalWeightWitnessInstance.IsFeasibleCover S → 2 ≤ S.card := by
    intro S hS
    have hcov : (2 : ℝ) ≤ equalWeightWitnessInstance.coveredProfit S 0 :=
      (WPPVCInstance.isFeasibleCover_iff _ _).1 hS 0
    have hcov01 : WPPVCInstance.edgeCoveredBy S s(0, 1) := by
      by_contra hnot
      have hle : equalWeightWitnessInstance.coveredProfit S 0 ≤ 1 := by
        classical
        rw [WPPVCInstance.coveredProfit_eq_sum, hedges]
        have hsub : ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))).filter
            (WPPVCInstance.edgeCoveredBy S) ⊆ {s(2, 3)} := by
          intro e he
          rcases Finset.mem_insert.1 (Finset.mem_filter.1 he).1 with rfl | h23
          · exact (hnot (Finset.mem_filter.1 he).2).elim
          · exact h23
        calc
          ∑ e ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))).filter
              (WPPVCInstance.edgeCoveredBy S), equalWeightWitnessInstance.p e
            ≤ ∑ e ∈ ({s(2, 3)} : Finset (Sym2 (Fin 4))), equalWeightWitnessInstance.p e :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ zero_le_one
          _ = 1 := by simp [equalWeightWitnessInstance]
      linarith
    have hcov23 : WPPVCInstance.edgeCoveredBy S s(2, 3) := by
      by_contra hnot
      have hle : equalWeightWitnessInstance.coveredProfit S 0 ≤ 1 := by
        classical
        rw [WPPVCInstance.coveredProfit_eq_sum, hedges]
        have hsub : ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))).filter
            (WPPVCInstance.edgeCoveredBy S) ⊆ {s(0, 1)} := by
          intro e he
          rcases Finset.mem_insert.1 (Finset.mem_filter.1 he).1 with h01 | h23
          · exact Finset.mem_singleton.2 h01
          · rw [Finset.mem_singleton.1 h23] at he
            exact (hnot (Finset.mem_filter.1 he).2).elim
        calc
          ∑ e ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))).filter
              (WPPVCInstance.edgeCoveredBy S), equalWeightWitnessInstance.p e
            ≤ ∑ e ∈ ({s(0, 1)} : Finset (Sym2 (Fin 4))), equalWeightWitnessInstance.p e :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ zero_le_one
          _ = 1 := by simp [equalWeightWitnessInstance]
      linarith
    obtain ⟨u, huS, hu01⟩ := (WPPVCInstance.edgeCoveredBy_iff _ _).1 hcov01
    obtain ⟨v, hvS, hv23⟩ := (WPPVCInstance.edgeCoveredBy_iff _ _).1 hcov23
    have huv : u ≠ v := by
      intro heq
      subst heq
      rcases Sym2.mem_iff.1 hu01 with rfl | rfl <;>
        rcases Sym2.mem_iff.1 hv23 with h | h <;> simp at h
    calc
      2 = ({u, v} : Finset (Fin 4)).card := (Finset.card_pair huv).symm
      _ ≤ S.card :=
        Finset.card_le_card (Finset.insert_subset huS (Finset.singleton_subset_iff.2 hvS))
  refine ⟨hfeas02, hcard2, ?_⟩
  rintro V_ω hVne hVcard ⟨S, hSsub, hSfeas⟩
  have hmin : guessMinWeight equalWeightWitnessInstance V_ω hVne = 1 := by
    apply le_antisymm
    · have ⟨v, hv⟩ := hVne
      exact guessMinWeight_le equalWeightWitnessInstance hVne hv
    · exact le_guessMinWeight equalWeightWitnessInstance hVne fun _ _ ↦ le_rfl
  have hSV : S ⊆ V_ω := by
    intro v hvS
    rcases hSsub v hvS with hv | hlt
    · exact hv
    · rw [hmin] at hlt
      exact (lt_irrefl (1 : ℝ) hlt).elim
  have hle1 : S.card ≤ 1 := (Finset.card_le_card hSV).trans hVcard.le
  have hge2 : 2 ≤ S.card := hcard2 S hSfeas
  omega

/-! ### 3. Lemma `lem:phi`: Concentrating Edge Coverage (`main.tex:242-274`) -/

section LemmaPhi

variable {V : Type*} {ω : ℕ}

private theorem exists_argmax_mem (y' : V → ℝ) (e : Sym2 V) :
    ∃ v ∈ e, ∀ u ∈ e, y' u ≤ y' v := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    by_cases h : y' a ≤ y' b
    · refine ⟨b, Sym2.mem_mk_right a b, fun u hu ↦ ?_⟩
      rcases Sym2.mem_iff.1 hu with rfl | rfl
      · exact h
      · exact le_rfl
    · refine ⟨a, Sym2.mem_mk_left a b, fun u hu ↦ ?_⟩
      rcases Sym2.mem_iff.1 hu with rfl | rfl
      · exact le_rfl
      · exact le_of_not_ge h

/-- Concentration assignment `φ : Sym2 V → V` sending each edge `e = {u, v}` to an endpoint
maximizing `y'` (`main.tex:253`). -/
noncomputable def phiAssign (y' : V → ℝ) (e : Sym2 V) : V :=
  (exists_argmax_mem y' e).choose

/-- `φ(e)` is an endpoint of `e`. -/
theorem phiAssign_mem (y' : V → ℝ) (e : Sym2 V) : phiAssign y' e ∈ e :=
  (exists_argmax_mem y' e).choose_spec.1

/-- `y'` attains its maximum over endpoints of `e` at `φ(e)`. -/
theorem le_phiAssign (y' : V → ℝ) {e : Sym2 V} {u : V} (hu : u ∈ e) :
    y' u ≤ y' (phiAssign y' e) :=
  (exists_argmax_mem y' e).choose_spec.2 u hu

/-- Scaled vertex variables `ỹ_v = min(1, 2 y'_v)` (`main.tex:253`). -/
def yTilde (y' : V → ℝ) (v : V) : ℝ :=
  min 1 (2 * y' v)

/-- Concentrated edge variables `x̃_e = ỹ_{φ(e)}` (`main.tex:253`). -/
noncomputable def xTilde (y' : V → ℝ) (e : Sym2 V) : ℝ :=
  yTilde y' (phiAssign y' e)

/-- **Lemma `lem:phi` (`main.tex:242-250`)**: given any feasible LP solution `(x', y')`, the
concentrated solution `(x̃, ỹ)` satisfies:
1. `∑ v, w'(v) ỹ_v ≤ 2 ∑ v, w'(v) y'_v` for every nonnegative weight function `w'`;
2. `φ(e) ∈ e` and `x̃_e = ỹ_{φ(e)}` for every edge `e`;
3. `(x̃, ỹ)` is feasible for the WP-PVC LP and preserves zero entries (`y'_v = 0 → ỹ_v = 0`). -/
theorem lemma_phi [Fintype V] (inst : WPPVCInstance V ω) {x' : Sym2 V → ℝ} {y' : V → ℝ}
    (hxy : inst.IsLPFeasible x' y') :
    inst.IsLPFeasible (xTilde y') (yTilde y') ∧
      (∀ w' : V → ℝ, (∀ v, 0 ≤ w' v) →
        ∑ v : V, w' v * yTilde y' v ≤ 2 * ∑ v : V, w' v * y' v) ∧
      (∀ e : Sym2 V, phiAssign y' e ∈ e ∧ xTilde y' e = yTilde y' (phiAssign y' e)) ∧
      (∀ v : V, y' v = 0 → yTilde y' v = 0) := by
  have hy_nn : ∀ v, 0 ≤ yTilde y' v := fun v ↦
    le_min zero_le_one (by linarith [hxy.y_nonneg v])
  have hy_le1 : ∀ v, yTilde y' v ≤ 1 := fun v ↦ min_le_left _ _
  have hfeas : inst.IsLPFeasible (xTilde y') (yTilde y') := by
    refine ⟨?_, ?_, ?_, ?_, hy_nn, hy_le1⟩
    · intro g
      calc
        inst.ρ g ≤ ∑ e ∈ inst.groupEdges g, inst.p e * x' e := hxy.group_cov g
        _ ≤ ∑ e ∈ inst.groupEdges g, inst.p e * xTilde y' e := by
          apply Finset.sum_le_sum
          intro e he
          have heG : e ∈ inst.G.edgeSet := (inst.mem_groupEdges.1 he).1
          have hxle : x' e ≤ xTilde y' e := by
            unfold xTilde yTilde
            apply le_min (hxy.x_le_one e heG)
            induction e using Sym2.inductionOn with
            | hf u v =>
              have hadj : inst.G.Adj u v := inst.G.mem_edgeSet.1 heG
              have hu := le_phiAssign y' (Sym2.mem_mk_left u v)
              have hv := le_phiAssign y' (Sym2.mem_mk_right u v)
              linarith [hxy.edge_le u v hadj]
          exact mul_le_mul_of_nonneg_left hxle (inst.p_nonneg e)
    · intro u v _
      have hmem := phiAssign_mem y' s(u, v)
      unfold xTilde
      rcases Sym2.mem_iff.1 hmem with h | h
      · rw [h]; linarith [hy_nn v]
      · rw [h]; linarith [hy_nn u]
    · intro e _; exact hy_nn (phiAssign y' e)
    · intro e _; exact hy_le1 (phiAssign y' e)
  have hcost : ∀ w' : V → ℝ, (∀ v, 0 ≤ w' v) →
      ∑ v : V, w' v * yTilde y' v ≤ 2 * ∑ v : V, w' v * y' v := fun w' hw' ↦ by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    have hle : yTilde y' v ≤ 2 * y' v := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hle (hw' v)
    linarith
  have hzero : ∀ v : V, y' v = 0 → yTilde y' v = 0 := fun v hv ↦ by
    simp [yTilde, hv]
  exact ⟨hfeas, hcost, fun e ↦ ⟨phiAssign_mem y' e, rfl⟩, hzero⟩

end LemmaPhi

/-! ### 4. Sparse LP, Lemma `lem:sparse-opt`, and Fractionality Bound (`main.tex:276-315`) -/

section SparseLP

variable {V : Type*} {ω : ℕ} [Fintype V]

/-- Edges in group `g` assigned to vertex `v` by `φ`, corresponding to `C_{g, v}`
(`main.tex:277`). -/
noncomputable def assignedEdges (inst : WPPVCInstance V ω) (φ : Sym2 V → V) (g : Fin ω)
    (v : V) : Finset (Sym2 V) := by
  classical
  exact (inst.groupEdges g).filter (fun e ↦ φ e = v)

/-- Total profit `p(C_{g, v}) = ∑_{e ∈ C_{g, v}} p(e)` (`main.tex:279`). -/
noncomputable def assignedProfit (inst : WPPVCInstance V ω) (φ : Sym2 V → V) (g : Fin ω)
    (v : V) : ℝ :=
  ∑ e ∈ assignedEdges inst φ g v, inst.p e

theorem assignedProfit_nonneg (inst : WPPVCInstance V ω) (φ : Sym2 V → V) (g : Fin ω) (v : V) :
    0 ≤ assignedProfit inst φ g v :=
  Finset.sum_nonneg fun e _ ↦ inst.p_nonneg e

/-- Partition identity: summing `p(C_{g, v}) * y_v` over all vertices `v` equals summing
`p(e) * y_{φ(e)}` over all edges `e ∈ C_g` (`main.tex:300-302`). -/
theorem sum_assignedProfit_mul (inst : WPPVCInstance V ω) (φ : Sym2 V → V) (g : Fin ω)
    (y : V → ℝ) :
    ∑ v : V, assignedProfit inst φ g v * y v =
      ∑ e ∈ inst.groupEdges g, inst.p e * y (φ e) := by
  classical
  have hterm : ∀ v : V, assignedProfit inst φ g v * y v =
      ∑ e ∈ (inst.groupEdges g).filter (fun e ↦ φ e = v), inst.p e * y (φ e) := fun v ↦ by
    unfold assignedProfit assignedEdges
    rw [Finset.sum_mul]
    have hfilt : (inst.groupEdges g).filter (fun e ↦ φ e = v) =
        @Finset.filter _ (fun e ↦ φ e = v) (fun _ ↦ Classical.propDecidable _)
          (inst.groupEdges g) := by
      ext e; simp
    rw [← hfilt]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [(Finset.mem_filter.1 he).2]
  simp_rw [hterm]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Feasibility of `z : V → ℝ` in the sparse LP (`main.tex:280-286`) for `ω > 0`, weight function
`w'`, excluded-vertex predicate `excluded`, assignment `φ`, and cost budget `B`. -/
structure IsSparseLPFeasible (inst : WPPVCInstance V ω) (hω : 0 < ω) (w' : V → ℝ)
    (excluded : V → Prop) (φ : Sym2 V → V) (budget : ℝ) (z : V → ℝ) : Prop where
  /-- Group profit constraints for `g ∈ {2, …, ω}` (`g ≠ 0` in 0-indexed `Fin ω`). -/
  group_cov : ∀ g : Fin ω, g ≠ ⟨0, hω⟩ → inst.ρ g ≤ ∑ v : V, assignedProfit inst φ g v * z v
  /-- Cost budget constraint `∑_v w'(v) z_v ≤ budget`. -/
  cost_le : ∑ v : V, w' v * z v ≤ budget
  /-- Nonnegativity `0 ≤ z_v`. -/
  z_nonneg : ∀ v : V, 0 ≤ z v
  /-- Upper bound `z_v ≤ 1`. -/
  z_le_one : ∀ v : V, z v ≤ 1
  /-- Excluded vertices (`w'(v) = ∞`) are fixed to `0`. -/
  z_excluded : ∀ v : V, excluded v → z v = 0

/-- Objective function `∑_v p(C_{1, v}) z_v` of the sparse LP (`main.tex:281`). -/
noncomputable def sparseLPObj (inst : WPPVCInstance V ω) (hω : 0 < ω) (φ : Sym2 V → V)
    (z : V → ℝ) : ℝ :=
  ∑ v : V, assignedProfit inst φ ⟨0, hω⟩ v * z v

/-- **Lemma `lem:sparse-opt` (`main.tex:293-306`)**: `z = ỹ` is feasible for the sparse LP and
achieves objective value at least `ρ_1`. -/
theorem lemma_sparse_opt (inst : WPPVCInstance V ω) (hω : 0 < ω) (w' : V → ℝ)
    (excluded : V → Prop) {x' : Sym2 V → ℝ} {y' : V → ℝ}
    (hxy : inst.IsLPFeasible x' y') (hexcl : ∀ v, excluded v → y' v = 0) :
    IsSparseLPFeasible inst hω w' excluded (phiAssign y') (∑ v : V, w' v * yTilde y' v)
        (yTilde y') ∧
      inst.ρ ⟨0, hω⟩ ≤ sparseLPObj inst hω (phiAssign y') (yTilde y') := by
  obtain ⟨hfeas, _, _, hzero⟩ := lemma_phi inst hxy
  have hcov : ∀ g : Fin ω,
      inst.ρ g ≤ ∑ v : V, assignedProfit inst (phiAssign y') g v * yTilde y' v :=
    fun g ↦ by
      rw [sum_assignedProfit_mul]
      exact hfeas.group_cov g
  refine ⟨⟨fun g _ ↦ hcov g, le_rfl, hfeas.y_nonneg, hfeas.y_le_one,
    fun v hv ↦ hzero v (hexcl v hv)⟩, hcov ⟨0, hω⟩⟩

/-- The set `V_F = {v ∈ V | 0 < z_v < 1}` of fractional variables of `z` (`main.tex:319`). -/
noncomputable def fractionalVerts (z : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ 0 < z v ∧ z v < 1)

theorem mem_fractionalVerts {z : V → ℝ} {v : V} :
    v ∈ fractionalVerts z ↔ 0 < z v ∧ z v < 1 := by
  classical
  simp [fractionalVerts]

/-- Linear-algebraic kernel lemma: any `m` homogeneous linear equations on `|F| > m` real
variables admit a nonzero solution supported on `F`. -/
private theorem exists_nonzero_kernel_of_card_gt {F : Finset V} {m : ℕ}
    (hgt : m < F.card) (rows : Fin m → V → ℝ) :
    ∃ d : V → ℝ, (∃ v ∈ F, d v ≠ 0) ∧ (∀ v, v ∉ F → d v = 0) ∧
      ∀ i : Fin m, ∑ v : V, rows i v * d v = 0 := by
  classical
  let T : (F → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun f i ↦ ∑ v : F, rows i v.1 * f v
      map_add' := fun f g ↦ funext fun i ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring }
  have hnotinj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] at hle
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
  push Not at hnotinj
  obtain ⟨f, hker, hfne⟩ := hnotinj
  have hf_exists : ∃ v : F, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hfne (funext h)
  obtain ⟨v0, hv0⟩ := hf_exists
  let d : V → ℝ := fun v ↦ if hv : v ∈ F then f ⟨v, hv⟩ else 0
  refine ⟨d, ⟨v0.1, v0.2, by simpa [d, v0.2] using hv0⟩, fun v hv ↦ by simp [d, hv], fun i ↦ ?_⟩
  have hTi : T f i = 0 := congrFun hker i
  have hsum : ∑ v : V, rows i v * d v = ∑ v : F, rows i v.1 * f v := by
    have hsub : ∑ v : V, rows i v * d v = ∑ v ∈ F, rows i v * d v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ F)
      intro v _ hvNot
      simp [d, hvNot]
    rw [hsub, ← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [d, v.2]
  rw [hsum]
  exact hTi

/-- The `ω` constraint rows of the sparse LP: row `0` is the budget row `w'`, and each row `g ≠ 0`
is the group-`g` profit row `p(C_{g, ·})`. -/
private noncomputable def sparseLPRows (inst : WPPVCInstance V ω) (hω : 0 < ω) (w' : V → ℝ)
    (φ : Sym2 V → V) : Fin ω → V → ℝ :=
  fun g v ↦ if g = ⟨0, hω⟩ then w' v else assignedProfit inst φ g v

/-- **Sparse LP Fractionality Lemma (`main.tex:311-313`, extreme-point form)**: every extreme point
`ẑ` of the sparse LP feasible polytope has at most `ω` fractional variables (`|V_F| ≤ ω`). -/
theorem card_fractional_le_of_extremePoint (inst : WPPVCInstance V ω) (hω : 0 < ω) (w' : V → ℝ)
    (excluded : V → Prop) (φ : Sym2 V → V) (budget : ℝ) {z : V → ℝ}
    (hz : z ∈ Set.extremePoints ℝ {u | IsSparseLPFeasible inst hω w' excluded φ budget u}) :
    (fractionalVerts z).card ≤ ω := by
  classical
  by_contra hlt
  push Not at hlt
  have hfeas : IsSparseLPFeasible inst hω w' excluded φ budget z := hz.1
  let F := fractionalVerts z
  obtain ⟨d, ⟨v0, hv0F, hv0ne⟩, hdsupp, hdorth⟩ :=
    exists_nonzero_kernel_of_card_gt hlt (sparseLPRows inst hω w' φ)
  let S := F.filter (fun v ↦ d v ≠ 0)
  have hSne : S.Nonempty := ⟨v0, Finset.mem_filter.2 ⟨hv0F, hv0ne⟩⟩
  let margin : V → ℝ := fun v ↦ min (z v) (1 - z v) / |d v|
  let δ : ℝ := S.inf' hSne margin
  have hδpos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro v hvS
    have hvF : v ∈ F := (Finset.mem_filter.1 hvS).1
    have hdv : d v ≠ 0 := (Finset.mem_filter.1 hvS).2
    obtain ⟨hz0, hz1⟩ := mem_fractionalVerts.1 hvF
    have hnum : 0 < min (z v) (1 - z v) := lt_min hz0 (by linarith)
    exact div_pos hnum (abs_pos.2 hdv)
  have hbound : ∀ v : V, |δ * d v| ≤ min (z v) (1 - z v) := by
    intro v
    by_cases hvS : v ∈ S
    · have hle : δ ≤ margin v := Finset.inf'_le margin hvS
      have hdv : 0 < |d v| := abs_pos.2 (Finset.mem_filter.1 hvS).2
      rw [abs_mul, abs_of_pos hδpos]
      exact (le_div_iff₀ hdv).1 hle
    · have hdv : d v = 0 := by
        by_contra hne
        have hvF : v ∈ F := by
          by_contra hvnot
          exact hne (hdsupp v hvnot)
        exact hvS (Finset.mem_filter.2 ⟨hvF, hne⟩)
      rw [hdv, mul_zero, abs_zero]
      exact le_min (hfeas.z_nonneg v) (by linarith [hfeas.z_le_one v])
  let zPlus : V → ℝ := fun v ↦ z v + δ * d v
  let zMinus : V → ℝ := fun v ↦ z v - δ * d v
  have hshift_feas : ∀ (s : ℝ), (s = δ ∨ s = -δ) →
      IsSparseLPFeasible inst hω w' excluded φ budget (fun v ↦ z v + s * d v) := by
    intro s hs
    have hrow_zero : ∀ g : Fin ω, ∑ v : V, sparseLPRows inst hω w' φ g v * d v = 0 := hdorth
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      have h0 := hrow_zero g
      simp only [sparseLPRows, hg, ↓reduceIte] at h0
      have heq : ∑ v : V, assignedProfit inst φ g v * (z v + s * d v) =
          (∑ v : V, assignedProfit inst φ g v * z v) +
            s * ∑ v : V, assignedProfit inst φ g v * d v := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [heq, h0, mul_zero, add_zero]
      exact hfeas.group_cov g hg
    · have h0 := hrow_zero ⟨0, hω⟩
      simp only [sparseLPRows, ↓reduceIte] at h0
      have heq : ∑ v : V, w' v * (z v + s * d v) =
          (∑ v : V, w' v * z v) + s * ∑ v : V, w' v * d v := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [heq, h0, mul_zero, add_zero]
      exact hfeas.cost_le
    · intro v
      have hb := (hbound v).trans (min_le_left _ _)
      have habs : |s * d v| = |δ * d v| := by
        rcases hs with rfl | rfl
        · rfl
        · rw [neg_mul, abs_neg]
      rw [← habs] at hb
      linarith [(abs_le.1 hb).1]
    · intro v
      have hb := (hbound v).trans (min_le_right _ _)
      have habs : |s * d v| = |δ * d v| := by
        rcases hs with rfl | rfl
        · rfl
        · rw [neg_mul, abs_neg]
      rw [← habs] at hb
      linarith [(abs_le.1 hb).2]
    · intro v hv
      have hzv : z v = 0 := hfeas.z_excluded v hv
      have hvNotF : v ∉ F := by
        rw [mem_fractionalVerts]; rintro ⟨h0, _⟩; linarith
      rw [hzv, hdsupp v hvNotF, mul_zero, add_zero]
  have hzPlus : zPlus ∈ {u | IsSparseLPFeasible inst hω w' excluded φ budget u} :=
    hshift_feas δ (Or.inl rfl)
  have hzMinus : zMinus ∈ {u | IsSparseLPFeasible inst hω w' excluded φ budget u} := by
    have h := hshift_feas (-δ) (Or.inr rfl)
    have heq : (fun v ↦ z v + (-δ) * d v) = zMinus := funext fun v ↦ by dsimp [zMinus]; ring
    rwa [heq] at h
  have hseg : z ∈ openSegment ℝ zPlus zMinus := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zPlus, zMinus]
    ring
  have heq : zPlus = z := (mem_extremePoints.1 hz).2 zPlus hzPlus zMinus hzMinus hseg |>.1
  have hv0eq : zPlus v0 = z v0 := congrFun heq v0
  dsimp only [zPlus] at hv0eq
  have hmul0 : δ * d v0 = 0 := by linarith
  rcases mul_eq_zero.1 hmul0 with hδ0 | hd0
  · linarith
  · exact hv0ne hd0

/-- Existence of an optimal sparse-LP solution with at most `ω` fractional variables
(`main.tex:311-313`): combines LP attainment via `Matrix.exists_isGreatest_of_bddAbove`
(`CslibFrontier`) with iterative nullspace reduction to `|V_F| ≤ ω`. -/
theorem exists_optimal_sparseLP_card_fractional_le (inst : WPPVCInstance V ω) (hω : 0 < ω)
    (w' : V → ℝ) (excluded : V → Prop) (φ : Sym2 V → V) (budget : ℝ)
    (hfeas : ∃ z, IsSparseLPFeasible inst hω w' excluded φ budget z) :
    ∃ z, IsSparseLPFeasible inst hω w' excluded φ budget z ∧
      (∀ z', IsSparseLPFeasible inst hω w' excluded φ budget z' →
        sparseLPObj inst hω φ z' ≤ sparseLPObj inst hω φ z) ∧
      (fractionalVerts z).card ≤ ω := by
  classical
  -- Step 1: Obtain an arbitrary optimal sparse LP solution `z₀` via `CslibFrontier` LP duality.
  let ι := Fin ω ⊕ (V ⊕ V)
  let A : Matrix ι V ℝ := Matrix.of fun row v ↦
    match row with
    | Sum.inl g => if g = ⟨0, hω⟩ then w' v else -assignedProfit inst φ g v
    | Sum.inr (Sum.inl u) => if v = u then -1 else 0
    | Sum.inr (Sum.inr u) => if v = u then 1 else 0
  let b : ι → ℝ := fun row ↦
    match row with
    | Sum.inl g => if g = ⟨0, hω⟩ then budget else -inst.ρ g
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr u) => if excluded u then 0 else 1
  let c : V → ℝ := fun v ↦ assignedProfit inst φ ⟨0, hω⟩ v
  have hfeas_iff : ∀ z : V → ℝ, Matrix.mulVec A z ≤ b ↔
      IsSparseLPFeasible inst hω w' excluded φ budget z := by
    intro z
    constructor
    · intro hz
      have hz_nn : ∀ v, 0 ≤ z v := fun v ↦ by
        have h := hz (Sum.inr (Sum.inl v))
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
        linarith
      have hz_ub : ∀ v, z v ≤ if excluded v then 0 else 1 := fun v ↦ by
        have h := hz (Sum.inr (Sum.inr v))
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
        exact h
      refine ⟨?_, ?_, hz_nn, ?_, ?_⟩
      · intro g hg
        have h := hz (Sum.inl g)
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, hg, ↓reduceIte,
          neg_mul, Finset.sum_neg_distrib] at h
        linarith
      · have h := hz (Sum.inl ⟨0, hω⟩)
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, ↓reduceIte] at h
        exact h
      · intro v
        have h := hz_ub v
        split_ifs at h
        · linarith
        · exact h
      · intro v hv
        have h := hz_ub v
        simp only [hv, ↓reduceIte] at h
        linarith [hz_nn v]
    · intro hsp row
      rcases row with g | (u | u)
      · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply]
        by_cases hg : g = ⟨0, hω⟩
        · simp only [hg, ↓reduceIte]
          exact hsp.cost_le
        · simp only [hg, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
          linarith [hsp.group_cov g hg]
      · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith [hsp.z_nonneg u]
      · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        split_ifs with hu
        · exact le_of_eq (hsp.z_excluded u hu)
        · exact hsp.z_le_one u
  have hP : ∃ z : V → ℝ, Matrix.mulVec A z ≤ b := by
    obtain ⟨z, hz⟩ := hfeas
    exact ⟨z, (hfeas_iff z).2 hz⟩
  have hbdd : BddAbove ((dotProduct c ·) '' {z | Matrix.mulVec A z ≤ b}) := by
    refine ⟨∑ v : V, c v, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only [dotProduct]
    apply Finset.sum_le_sum
    intro v _
    have hsp := (hfeas_iff z).1 hz
    have hc : 0 ≤ c v := assignedProfit_nonneg inst φ ⟨0, hω⟩ v
    have hz1 : z v ≤ 1 := hsp.z_le_one v
    nlinarith
  obtain ⟨z0, hz0A, hz0max⟩ := Matrix.exists_isGreatest_of_bddAbove A b c hP hbdd
  have hz0_feas : IsSparseLPFeasible inst hω w' excluded φ budget z0 := (hfeas_iff z0).1 hz0A
  have hz0_opt : ∀ z', IsSparseLPFeasible inst hω w' excluded φ budget z' →
      sparseLPObj inst hω φ z' ≤ sparseLPObj inst hω φ z0 := fun z' hz' ↦
    hz0max.2 ⟨z', (hfeas_iff z').2 hz', rfl⟩
  -- Step 2: Strong induction on `|fractionalVerts z|` to reduce fractional variables to `≤ ω`.
  have hreduce : ∀ k : ℕ, ∀ z : V → ℝ, (fractionalVerts z).card = k →
      IsSparseLPFeasible inst hω w' excluded φ budget z →
      (∀ z', IsSparseLPFeasible inst hω w' excluded φ budget z' →
        sparseLPObj inst hω φ z' ≤ sparseLPObj inst hω φ z) →
      ∃ z', IsSparseLPFeasible inst hω w' excluded φ budget z' ∧
        (∀ z'', IsSparseLPFeasible inst hω w' excluded φ budget z'' →
          sparseLPObj inst hω φ z'' ≤ sparseLPObj inst hω φ z') ∧
        (fractionalVerts z').card ≤ ω := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro z hcard hzfeas hzopt
      by_cases hle : k ≤ ω
      · exact ⟨z, hzfeas, hzopt, hcard.le.trans hle⟩
      · have hgt : ω < (fractionalVerts z).card := by omega
        obtain ⟨d0, ⟨v0, hv0F, hv0ne⟩, hd0supp, hd0orth⟩ :=
          exists_nonzero_kernel_of_card_gt hgt (sparseLPRows inst hω w' φ)
        -- Orient `d` so that `∑ v, c v * d v ≥ 0`.
        let d : V → ℝ := if 0 ≤ ∑ v : V, c v * d0 v then d0 else fun v ↦ -d0 v
        have hd_obj : 0 ≤ ∑ v : V, c v * d v := by
          dsimp only [d]
          split_ifs with h
          · exact h
          · simp only [mul_neg, Finset.sum_neg_distrib]
            linarith
        have hd_supp : ∀ v, v ∉ fractionalVerts z → d v = 0 := fun v hv ↦ by
          dsimp only [d]; split_ifs <;> simp [hd0supp v hv]
        have hd_orth : ∀ g : Fin ω, ∑ v : V, sparseLPRows inst hω w' φ g v * d v = 0 := fun g ↦ by
          dsimp only [d]
          split_ifs
          · exact hd0orth g
          · simp only [mul_neg, Finset.sum_neg_distrib, hd0orth g, neg_zero]
        have hv0d : d v0 ≠ 0 := by
          dsimp only [d]
          split_ifs
          · exact hv0ne
          · exact neg_ne_zero.2 hv0ne
        -- Compute the largest step `t > 0` keeping `z + t • d ∈ [0, 1]^V`.
        let S := (fractionalVerts z).filter (fun v ↦ d v ≠ 0)
        have hSne : S.Nonempty := ⟨v0, Finset.mem_filter.2 ⟨hv0F, hv0d⟩⟩
        let step : V → ℝ := fun v ↦ if 0 < d v then (1 - z v) / d v else (-z v) / d v
        obtain ⟨vstar, hvstarS, hvstarMin⟩ := S.exists_min_image step hSne
        let t : ℝ := step vstar
        have hstep_pos : ∀ v ∈ S, 0 < step v := fun v hvS ↦ by
          obtain ⟨hz0, hz1⟩ := mem_fractionalVerts.1 (Finset.mem_filter.1 hvS).1
          have hdv : d v ≠ 0 := (Finset.mem_filter.1 hvS).2
          dsimp only [step]
          split_ifs with hpos
          · exact div_pos (by linarith) hpos
          · have hneg : d v < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hdv
            exact div_pos_of_neg_of_neg (by linarith) hneg
        have htpos : 0 < t := hstep_pos vstar hvstarS
        let z' : V → ℝ := fun v ↦ z v + t * d v
        have hz'feas : IsSparseLPFeasible inst hω w' excluded φ budget z' := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro g hg
            have h0 := hd_orth g
            simp only [sparseLPRows, hg, ↓reduceIte] at h0
            have heq : ∑ v : V, assignedProfit inst φ g v * z' v =
                (∑ v : V, assignedProfit inst φ g v * z v) +
                  t * ∑ v : V, assignedProfit inst φ g v * d v := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ ↦ by dsimp [z']; ring
            rw [heq, h0, mul_zero, add_zero]
            exact hzfeas.group_cov g hg
          · have h0 := hd_orth ⟨0, hω⟩
            simp only [sparseLPRows, ↓reduceIte] at h0
            have heq : ∑ v : V, w' v * z' v =
                (∑ v : V, w' v * z v) + t * ∑ v : V, w' v * d v := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ ↦ by dsimp [z']; ring
            rw [heq, h0, mul_zero, add_zero]
            exact hzfeas.cost_le
          · intro v
            dsimp only [z']
            by_cases hvS : v ∈ S
            · have hle_step : t ≤ step v := hvstarMin v hvS
              have hdv : d v ≠ 0 := (Finset.mem_filter.1 hvS).2
              dsimp only [step] at hle_step
              split_ifs at hle_step with hpos
              · have := hzfeas.z_nonneg v; nlinarith
              · have hneg : d v < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hdv
                have hmul : -z v ≤ t * d v := by
                  have h1 := (le_div_iff_of_neg hneg).1 hle_step
                  linarith
                linarith
            · have hdv : d v = 0 := by
                by_contra hne
                have hvF : v ∈ fractionalVerts z := by
                  by_contra hnot; exact hne (hd_supp v hnot)
                exact hvS (Finset.mem_filter.2 ⟨hvF, hne⟩)
              rw [hdv, mul_zero, add_zero]
              exact hzfeas.z_nonneg v
          · intro v
            dsimp only [z']
            by_cases hvS : v ∈ S
            · have hle_step : t ≤ step v := hvstarMin v hvS
              have hdv : d v ≠ 0 := (Finset.mem_filter.1 hvS).2
              dsimp only [step] at hle_step
              split_ifs at hle_step with hpos
              · have hmul : t * d v ≤ 1 - z v := (le_div_iff₀ hpos).1 hle_step
                linarith
              · have hneg : d v < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hdv
                have := hzfeas.z_le_one v
                nlinarith
            · have hdv : d v = 0 := by
                by_contra hne
                have hvF : v ∈ fractionalVerts z := by
                  by_contra hnot; exact hne (hd_supp v hnot)
                exact hvS (Finset.mem_filter.2 ⟨hvF, hne⟩)
              rw [hdv, mul_zero, add_zero]
              exact hzfeas.z_le_one v
          · intro v hv
            have hzv : z v = 0 := hzfeas.z_excluded v hv
            have hvNotF : v ∉ fractionalVerts z := by
              rw [mem_fractionalVerts]; rintro ⟨h0, _⟩; linarith
            simp [z', hzv, hd_supp v hvNotF]
        have hz'opt : ∀ z'', IsSparseLPFeasible inst hω w' excluded φ budget z'' →
            sparseLPObj inst hω φ z'' ≤ sparseLPObj inst hω φ z' := by
          intro z'' hz''
          have hge : sparseLPObj inst hω φ z ≤ sparseLPObj inst hω φ z' := by
            unfold sparseLPObj
            have heq : ∑ v : V, assignedProfit inst φ ⟨0, hω⟩ v * z' v =
                (∑ v : V, assignedProfit inst φ ⟨0, hω⟩ v * z v) +
                  t * ∑ v : V, c v * d v := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ ↦ by dsimp [z', c]; ring
            rw [heq]
            nlinarith
          exact (hzopt z'' hz'').trans hge
        have hsub : fractionalVerts z' ⊂ fractionalVerts z := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro v hv'
            by_contra hvnot
            have hdv : d v = 0 := hd_supp v hvnot
            have hzv : z' v = z v := by simp [z', hdv]
            rw [mem_fractionalVerts, hzv] at hv'
            exact hvnot (mem_fractionalVerts.2 hv')
          · intro heq
            have hvstarF : vstar ∈ fractionalVerts z := (Finset.mem_filter.1 hvstarS).1
            have hvstarF' : vstar ∈ fractionalVerts z' := heq ▸ hvstarF
            obtain ⟨h0', h1'⟩ := mem_fractionalVerts.1 hvstarF'
            have hdvstar : d vstar ≠ 0 := (Finset.mem_filter.1 hvstarS).2
            dsimp only [z', t, step] at h0' h1'
            split_ifs at h0' h1' with hpos
            · have hcalc : z vstar + (1 - z vstar) / d vstar * d vstar = 1 := by
                rw [div_mul_cancel₀ _ hdvstar]; ring
              linarith
            · have hcalc : z vstar + -z vstar / d vstar * d vstar = 0 := by
                rw [div_mul_cancel₀ _ hdvstar]; ring
              linarith
        have hlt_card : (fractionalVerts z').card < k := by
          rw [← hcard]
          exact Finset.card_lt_card hsub
        exact ih (fractionalVerts z').card hlt_card z' rfl hz'feas hz'opt
  exact hreduce (fractionalVerts z0).card z0 rfl hz0_feas hz0_opt

end SparseLP

/-! ### 5. Rounding and Theorem 2 (`thm:VC1`, `main.tex:151-154`, `317-341`) -/

section TheoremVC1

variable {V : Type*} {ω : ℕ} [Fintype V]

/-- The integral vertex cover obtained by rounding a sparse-LP solution `ẑ` (`main.tex:318-323`):
include all guessed vertices `V_ω`, all integral-1 vertices `V_1 = {v | ẑ_v = 1}`, and all
fractional vertices `V_F = {v | 0 < ẑ_v < 1}`, i.e. `V_ω ∪ {v | 0 < ẑ_v}`. -/
noncomputable def roundedCover (V_ω : Finset V) (z : V → ℝ) : Finset V := by
  classical
  exact V_ω ∪ Finset.univ.filter (fun v ↦ 0 < z v)

/-- Feasibility of the rounded cover `S = V_ω ∪ {v | ẑ_v > 0}` (`main.tex:322-323`). -/
theorem roundedCover_isFeasible (inst : WPPVCInstance V ω) (hω : 0 < ω) (V_ω : Finset V)
    (w' : V → ℝ) (excluded : V → Prop) (φ : Sym2 V → V) (budget : ℝ) {z : V → ℝ}
    (hφ : ∀ e : Sym2 V, φ e ∈ e)
    (hz : IsSparseLPFeasible inst hω w' excluded φ budget z)
    (hobj : inst.ρ ⟨0, hω⟩ ≤ sparseLPObj inst hω φ z) :
    inst.IsFeasibleCover (roundedCover V_ω z) := by
  classical
  rw [WPPVCInstance.isFeasibleCover_iff]
  intro g
  have hcov_g : inst.ρ g ≤ ∑ v : V, assignedProfit inst φ g v * z v := by
    by_cases hg : g = ⟨0, hω⟩
    · subst hg; exact hobj
    · exact hz.group_cov g hg
  calc
    inst.ρ g ≤ ∑ v : V, assignedProfit inst φ g v * z v := hcov_g
    _ = ∑ e ∈ inst.groupEdges g, inst.p e * z (φ e) := sum_assignedProfit_mul inst φ g z
    _ ≤ inst.coveredProfit (roundedCover V_ω z) g := by
      rw [WPPVCInstance.coveredProfit_eq_sum]
      have hsplit : ∑ e ∈ inst.groupEdges g, inst.p e * z (φ e) =
          (∑ e ∈ (inst.groupEdges g).filter
              (WPPVCInstance.edgeCoveredBy (roundedCover V_ω z)), inst.p e * z (φ e)) +
          (∑ e ∈ (inst.groupEdges g).filter
              (fun e ↦ ¬ WPPVCInstance.edgeCoveredBy (roundedCover V_ω z) e), inst.p e * z (φ e)) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      have huncov_zero :
          ∑ e ∈ (inst.groupEdges g).filter
              (fun e ↦ ¬ WPPVCInstance.edgeCoveredBy (roundedCover V_ω z) e),
            inst.p e * z (φ e) = 0 := by
        apply Finset.sum_eq_zero
        intro e he
        have hnotcov := (Finset.mem_filter.1 he).2
        have hz0 : z (φ e) = 0 := by
          have hnn := hz.z_nonneg (φ e)
          by_contra hne
          have hpos : 0 < z (φ e) := lt_of_le_of_ne hnn (Ne.symm hne)
          have hmemS : φ e ∈ roundedCover V_ω z := by
            unfold roundedCover
            exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩)
          exact hnotcov ((WPPVCInstance.edgeCoveredBy_iff _ _).2 ⟨φ e, hmemS, hφ e⟩)
        rw [hz0, mul_zero]
      rw [huncov_zero, add_zero]
      apply Finset.sum_le_sum
      intro e _
      have hz1 : z (φ e) ≤ 1 := hz.z_le_one (φ e)
      have hp : 0 ≤ inst.p e := inst.p_nonneg e
      nlinarith

/-- Cost bound for the rounded cover (`main.tex:325-336`):
`w(V_ω ∪ {v | ẑ_v > 0}) ≤ 2 · (modifiedLPCost(y') + w(V_ω))`. -/
theorem roundedCover_weight_le (inst : WPPVCInstance V ω) (hω : 0 < ω)
    {V_ω : Finset V} (hVne : V_ω.Nonempty) (hVcard : V_ω.card = ω)
    {x' : Sym2 V → ℝ} {y' : V → ℝ} (hmod : IsModifiedLPFeasible inst V_ω hVne x' y')
    {z : V → ℝ}
    (hz : IsSparseLPFeasible inst hω (modifiedWeight inst V_ω)
      (isExcludedVert inst V_ω hVne) (phiAssign y')
      (∑ v : V, modifiedWeight inst V_ω v * yTilde y' v) z)
    (hfrac : (fractionalVerts z).card ≤ ω) :
    inst.vertexWeight (roundedCover V_ω z) ≤
      2 * (modifiedLPCost inst V_ω y' + inst.vertexWeight V_ω) := by
  classical
  let V1 : Finset V := Finset.univ.filter (fun v ↦ z v = 1)
  let VF : Finset V := fractionalVerts z
  have hsub : roundedCover V_ω z ⊆ V_ω ∪ (V1 \ V_ω) ∪ (VF \ V_ω) := by
    intro v hv
    unfold roundedCover at hv
    rcases Finset.mem_union.1 hv with hvV | hvpos
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvV)
    · by_cases hvV : v ∈ V_ω
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvV)
      · have hpos : 0 < z v := (Finset.mem_filter.1 hvpos).2
        have hle1 : z v ≤ 1 := hz.z_le_one v
        rcases eq_or_lt_of_le hle1 with heq1 | hlt1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ v, heq1⟩, hvV⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.2 ⟨mem_fractionalVerts.2 ⟨hpos, hlt1⟩, hvV⟩)
  have hmono := inst.vertexWeight_mono hsub
  have hunion1 := inst.vertexWeight_union_le (V_ω ∪ (V1 \ V_ω)) (VF \ V_ω)
  have hunion2 := inst.vertexWeight_union_le V_ω (V1 \ V_ω)
  -- Bound 1: `w(V1 \ V_ω) ≤ ∑_v w'(v) z_v ≤ ∑_v w'(v) ỹ_v ≤ 2 * modifiedLPCost y'`.
  have hV1 : inst.vertexWeight (V1 \ V_ω) ≤ 2 * modifiedLPCost inst V_ω y' := by
    have h1 : inst.vertexWeight (V1 \ V_ω) = ∑ v ∈ V1 \ V_ω, modifiedWeight inst V_ω v * z v := by
      rw [WPPVCInstance.vertexWeight_eq_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv1 : z v = 1 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hv).1).2
      have hvNot : v ∉ V_ω := (Finset.mem_sdiff.1 hv).2
      rw [modifiedWeight_of_notMem inst hvNot, hv1, mul_one]
    have h2 : ∑ v ∈ V1 \ V_ω, modifiedWeight inst V_ω v * z v ≤
        ∑ v : V, modifiedWeight inst V_ω v * z v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦
        mul_nonneg (modifiedWeight_nonneg inst V_ω v) (hz.z_nonneg v)
    have h3 : ∑ v : V, modifiedWeight inst V_ω v * z v ≤
        ∑ v : V, modifiedWeight inst V_ω v * yTilde y' v := hz.cost_le
    have h4 :=
      (lemma_phi inst hmod.1).2.1 (modifiedWeight inst V_ω) (modifiedWeight_nonneg inst V_ω)
    rw [modifiedLPCost_eq_sum]
    linarith
  -- Bound 2: `w(VF \ V_ω) ≤ |VF \ V_ω| * guessMinWeight ≤ ω * guessMinWeight ≤ w(V_ω)`.
  have hVF : inst.vertexWeight (VF \ V_ω) ≤ inst.vertexWeight V_ω := by
    rw [WPPVCInstance.vertexWeight_eq_sum]
    have hpoint : ∑ v ∈ VF \ V_ω, inst.w v ≤ ∑ _v ∈ VF \ V_ω, guessMinWeight inst V_ω hVne := by
      apply Finset.sum_le_sum
      intro v hv
      have hvF : v ∈ VF := (Finset.mem_sdiff.1 hv).1
      have hvNot : v ∉ V_ω := (Finset.mem_sdiff.1 hv).2
      have hpos : 0 < z v := (mem_fractionalVerts.1 hvF).1
      by_contra hgt
      push Not at hgt
      have hz0 : z v = 0 := hz.z_excluded v ⟨hvNot, hgt⟩
      linarith
    have hcard_le : ((VF \ V_ω).card : ℝ) ≤ (V_ω.card : ℝ) := by
      have : (VF \ V_ω).card ≤ V_ω.card :=
        (Finset.card_le_card Finset.sdiff_subset).trans (hfrac.trans hVcard.symm.le)
      exact_mod_cast this
    have hmin_nn := guessMinWeight_nonneg inst hVne
    have hsum_const : ∑ _v ∈ VF \ V_ω, guessMinWeight inst V_ω hVne =
        ((VF \ V_ω).card : ℝ) * guessMinWeight inst V_ω hVne := by simp
    have hmul : ((VF \ V_ω).card : ℝ) * guessMinWeight inst V_ω hVne ≤
        (V_ω.card : ℝ) * guessMinWeight inst V_ω hVne :=
      mul_le_mul_of_nonneg_right hcard_le hmin_nn
    have hVmin := card_mul_guessMinWeight_le inst hVne
    exact hpoint.trans (by rw [hsum_const]; exact hmul.trans hVmin)
  linarith

/-- **Theorem 2 (`thm:VC1`, `main.tex:151-154`, proof `main.tex:317-341`)**:
every feasible WP-PVC instance admits a `2`-approximate cover `S` constructed explicitly by the
Section 2 algorithm: either `|S| < ω` (or `ω = 0` with `S = ∅`), or `0 < ω` and
`S = roundedCover V_ω z` for a size-`ω` guess `V_ω`, an optimal modified-LP solution `(x', y')`,
and an optimal sparse-LP solution `z` with `|V_F| ≤ ω`, satisfying both the LP-relative bound
`w(S) ≤ 2 · (optModifiedLP + w(V_ω))` and `w(S) ≤ 2 · w(T)` for every feasible cover `T`. -/
theorem theorem_VC1 (inst : WPPVCInstance V ω)
    (hfeas : ∃ S : Finset V, inst.IsFeasibleCover S) :
    ∃ S : Finset V,
      inst.IsFeasibleCover S ∧
      (∀ T : Finset V, inst.IsFeasibleCover T → inst.vertexWeight S ≤ 2 * inst.vertexWeight T) ∧
      ((S.card < ω ∨ (ω = 0 ∧ S = ∅)) ∨
        ∃ (hω : 0 < ω) (V_ω : Finset V) (hVne : V_ω.Nonempty)
          (x' : Sym2 V → ℝ) (y' : V → ℝ) (z : V → ℝ),
          V_ω.card = ω ∧
          IsModifiedLPFeasible inst V_ω hVne x' y' ∧
          modifiedLPCost inst V_ω y' = optModifiedLP inst V_ω hVne ∧
          IsSparseLPFeasible inst hω (modifiedWeight inst V_ω) (isExcludedVert inst V_ω hVne)
            (phiAssign y') (∑ v : V, modifiedWeight inst V_ω v * yTilde y' v) z ∧
          (∀ z', IsSparseLPFeasible inst hω (modifiedWeight inst V_ω)
            (isExcludedVert inst V_ω hVne) (phiAssign y')
            (∑ v : V, modifiedWeight inst V_ω v * yTilde y' v) z' →
            sparseLPObj inst hω (phiAssign y') z' ≤ sparseLPObj inst hω (phiAssign y') z) ∧
          (fractionalVerts z).card ≤ ω ∧
          S = roundedCover V_ω z ∧
          inst.vertexWeight S ≤ 2 * (optModifiedLP inst V_ω hVne + inst.vertexWeight V_ω)) := by
  classical
  obtain ⟨Sopt, hSopt⟩ := inst.exists_optimal_cover hfeas
  obtain ⟨hSopt_feas, hSopt_min⟩ := (WPPVCInstance.isOptimalCover_iff _ _).1 hSopt
  by_cases hsmall : Sopt.card < ω
  · refine ⟨Sopt, hSopt_feas, fun T hT ↦ ?_, Or.inl (Or.inl hsmall)⟩
    have hle := hSopt_min T hT
    have hnn := inst.vertexWeight_nonneg T
    linarith
  · by_cases hω0 : ω = 0
    · subst hω0
      refine ⟨∅, ?_, fun T _ ↦ ?_, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
      · rw [WPPVCInstance.isFeasibleCover_iff]
        intro g; exact Fin.elim0 g
      · rw [WPPVCInstance.vertexWeight_empty]
        linarith [inst.vertexWeight_nonneg T]
    · have hωpos : 0 < ω := Nat.pos_of_ne_zero hω0
      have hcard_ge : ω ≤ Sopt.card := le_of_not_gt hsmall
      obtain ⟨V_ω, hVsub, hVcard, hVheavy⟩ := exists_heaviest_subset inst.w Sopt hcard_ge
      have hVne : V_ω.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨hmod_ind, hopt_lb⟩ :=
        optModifiedLP_add_guess_le_opt inst hSopt_feas hVsub hVne hVheavy
      obtain ⟨x', y', hmod_opt, hcost_eq⟩ :=
        exists_optimal_modifiedLP inst hVne ⟨_, _, hmod_ind⟩
      obtain ⟨hsparse_y, hsparse_obj⟩ :=
        lemma_sparse_opt inst hωpos (modifiedWeight inst V_ω)
          (isExcludedVert inst V_ω hVne) hmod_opt.1 hmod_opt.2
      obtain ⟨zhat, hzhat_feas, hzhat_opt, hzhat_frac⟩ :=
        exists_optimal_sparseLP_card_fractional_le inst hωpos (modifiedWeight inst V_ω)
          (isExcludedVert inst V_ω hVne) (phiAssign y')
          (∑ v : V, modifiedWeight inst V_ω v * yTilde y' v) ⟨yTilde y', hsparse_y⟩
      have hobj_ge : inst.ρ ⟨0, hωpos⟩ ≤ sparseLPObj inst hωpos (phiAssign y') zhat :=
        hsparse_obj.trans (hzhat_opt (yTilde y') hsparse_y)
      let S := roundedCover V_ω zhat
      have hS_feas : inst.IsFeasibleCover S :=
        roundedCover_isFeasible inst hωpos V_ω (modifiedWeight inst V_ω)
          (isExcludedVert inst V_ω hVne) (phiAssign y')
          (∑ v : V, modifiedWeight inst V_ω v * yTilde y' v) (phiAssign_mem y') hzhat_feas hobj_ge
      have hS_lp : inst.vertexWeight S ≤
          2 * (optModifiedLP inst V_ω hVne + inst.vertexWeight V_ω) := by
        have h1 := roundedCover_weight_le inst hωpos hVne hVcard hmod_opt hzhat_feas hzhat_frac
        rwa [hcost_eq] at h1
      refine ⟨S, hS_feas, fun T hT ↦ ?_,
        Or.inr ⟨hωpos, V_ω, hVne, x', y', zhat, hVcard, hmod_opt, hcost_eq, hzhat_feas, hzhat_opt,
          hzhat_frac, rfl, hS_lp⟩⟩
      linarith [hSopt_min T hT]

/-- Combinatorial guess-count bound for Theorem 2 (`main.tex:153, 211, 347`):
there are `C(n, ω) ≤ n^ω` guesses of size `ω` (each requiring 2 polynomial-size LPs) and
`∑_{k ≤ ω} C(n, k) ≤ (n + 1)^ω` total subsets of size at most `ω`. -/
theorem theorem_VC1_guess_count (n ω : ℕ) :
    Nat.choose n ω ≤ n ^ ω ∧
      ∑ k ∈ Finset.range (ω + 1), Nat.choose n k ≤ (n + 1) ^ ω :=
  ⟨Nat.choose_le_pow n ω, Cslib.sum_range_choose_le_add_one_pow n ω⟩

/-- Section 2.1 weight-ordering partition identity (`main.tex:349`): sorting vertices `v_1, …, v_n`
by weight and grouping `ω`-guesses by their minimum-index element `v'_1 = v_k` partitions the
`C(n, ω)` guesses into `∑_{k=0}^{n-1} C(n - 1 - k, ω - 1) = C(n, ω)` choices. -/
theorem sum_choose_weight_order (n ω : ℕ) (hω : 1 ≤ ω) :
    ∑ k ∈ Finset.range n, Nat.choose (n - 1 - k) (ω - 1) = Nat.choose n ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ω ≠ 0)
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hsub, Finset.sum_range_reflect (fun j ↦ Nat.choose j m) n]
  clear hsub hω
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-! ### 6. Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

/-- Non-degenerate 2-group WP-PVC instance on a 4-vertex path `0 - 1 - 2 - 3` with distinct
positive vertex weights (`2, 5, 3, 4`), distinct positive edge profits, and 2 nonempty edge
groups, witnessing non-vacuity of Theorem 2 (`thm:VC1`). -/
def wppvcWitnessInstance : WPPVCInstance (Fin 4) 2 where
  G :=
    { Adj := fun u v ↦ (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ by omega⟩ }
  w := ![2, 5, 3, 4]
  w_nonneg := fun v ↦ by fin_cases v <;> norm_num
  p := fun e ↦ e.lift ⟨fun u v ↦ (u.val + v.val + 1 : ℝ), fun _ _ ↦ by dsimp only; ring⟩
  p_nonneg := fun e ↦ by
    induction e using Sym2.inductionOn with
    | hf u v => simp only [Sym2.lift_mk]; positivity
  group := fun e ↦ e.lift ⟨fun u v ↦ if u.val + v.val ≤ 2 then 0 else 1,
    fun u v ↦ by dsimp only; rw [Nat.add_comm]⟩
  ρ := ![2, 5]
  ρ_nonneg := fun g ↦ by fin_cases g <;> norm_num

/-- Non-vacuity witness for Theorem 2 (`thm:VC1`): `wppvcWitnessInstance` has 2 nonempty edge
groups, strictly positive weights/profits/thresholds, and admits a feasible cover `{0, 2}` of
weight `5`, yielding a 2-approximate cover via `theorem_VC1`. -/
theorem wppvc_two_approx_nonvacuity :
    (∀ v, 0 < wppvcWitnessInstance.w v) ∧
    (∀ g, 0 < wppvcWitnessInstance.ρ g) ∧
    wppvcWitnessInstance.IsFeasibleCover {0, 2} ∧
    ∃ S : Finset (Fin 4), wppvcWitnessInstance.IsFeasibleCover S ∧
      wppvcWitnessInstance.vertexWeight S ≤ 2 * wppvcWitnessInstance.vertexWeight {0, 2} := by
  have hfeas : wppvcWitnessInstance.IsFeasibleCover {0, 2} := by
    rw [WPPVCInstance.isFeasibleCover_iff]
    intro g
    fin_cases g
    · change wppvcWitnessInstance.ρ 0 ≤ wppvcWitnessInstance.coveredProfit {0, 2} 0
      have h01 : s((0 : Fin 4), 1) ∈ wppvcWitnessInstance.groupEdges 0 := by
        rw [WPPVCInstance.mem_groupEdges]
        exact ⟨wppvcWitnessInstance.G.mem_edgeSet.2 (Or.inl rfl), by simp [wppvcWitnessInstance]⟩
      have hcov : WPPVCInstance.edgeCoveredBy ({0, 2} : Finset (Fin 4)) s(0, 1) :=
        (WPPVCInstance.edgeCoveredBy_iff _ _).2 ⟨0, by simp, Sym2.mem_mk_left 0 1⟩
      classical
      rw [WPPVCInstance.coveredProfit_eq_sum]
      have hmem : s((0 : Fin 4), 1) ∈ (wppvcWitnessInstance.groupEdges 0).filter
          (WPPVCInstance.edgeCoveredBy ({0, 2} : Finset (Fin 4))) :=
        Finset.mem_filter.2 ⟨h01, hcov⟩
      have hle := Finset.single_le_sum (fun e _ ↦ wppvcWitnessInstance.p_nonneg e) hmem
      have hp : wppvcWitnessInstance.p s(0, 1) = 2 := by
        simp only [wppvcWitnessInstance, Sym2.lift_mk, Fin.val_zero, Fin.val_one]
        norm_num
      have hρ : wppvcWitnessInstance.ρ 0 = 2 := by simp [wppvcWitnessInstance]
      linarith
    · change wppvcWitnessInstance.ρ 1 ≤ wppvcWitnessInstance.coveredProfit {0, 2} 1
      have h23 : s((2 : Fin 4), 3) ∈ wppvcWitnessInstance.groupEdges 1 := by
        rw [WPPVCInstance.mem_groupEdges]
        exact ⟨wppvcWitnessInstance.G.mem_edgeSet.2 (Or.inl rfl), by simp [wppvcWitnessInstance]⟩
      have hcov : WPPVCInstance.edgeCoveredBy ({0, 2} : Finset (Fin 4)) s(2, 3) :=
        (WPPVCInstance.edgeCoveredBy_iff _ _).2 ⟨2, by simp, Sym2.mem_mk_left 2 3⟩
      classical
      rw [WPPVCInstance.coveredProfit_eq_sum]
      have hmem : s((2 : Fin 4), 3) ∈ (wppvcWitnessInstance.groupEdges 1).filter
          (WPPVCInstance.edgeCoveredBy ({0, 2} : Finset (Fin 4))) :=
        Finset.mem_filter.2 ⟨h23, hcov⟩
      have hle := Finset.single_le_sum (fun e _ ↦ wppvcWitnessInstance.p_nonneg e) hmem
      have hp : wppvcWitnessInstance.p s(2, 3) = 6 := by
        simp only [wppvcWitnessInstance, Sym2.lift_mk]
        norm_num
      have hρ : wppvcWitnessInstance.ρ 1 = 5 := by simp [wppvcWitnessInstance]
      linarith
  obtain ⟨S, hSfeas, hSbound, _⟩ := theorem_VC1 wppvcWitnessInstance ⟨{0, 2}, hfeas⟩
  refine ⟨fun v ↦ by fin_cases v <;> norm_num [wppvcWitnessInstance],
    fun g ↦ by fin_cases g <;> norm_num [wppvcWitnessInstance],
    hfeas, S, hSfeas, hSbound {0, 2} hfeas⟩

end TheoremVC1

end Papers.arxiv_2508_13055
