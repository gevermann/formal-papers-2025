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
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.Decomposition
import TauCeti.Combinatorics.Network.Excess
import TauCeti.Combinatorics.Network.Flow

/-!
# LP Relaxation Tools and Remark 1 (Section 5 of arXiv:2504.16744)

Formalizes Remark 1 (`main.tex:1007-1022`) and reusable LP analysis infrastructure for Section 5
(`LPApprox`, `LPApproxCounterexamples`) and Section 6 (`Tightness`):

- **Remark 1 (`main.tex:1007-1022`)**: `uniform_lp_feasible` and `uniform_lp_optimal`.
- **LP duality lower bound**: `weighted_flow_ge_of_path_weight_ge` and
  `dual_lower_bound_of_lpFeasible`.
- **Single-path extreme-point criterion**: `eq_walkAssignment_of_support_isPath` and
  `mem_extremePoints_of_single_path_routing`.
- **Alternative-path cost bound & projected perturbation criterion**:
  `alt_path_cost_le_of_lpOptimal` and `not_mem_extremePoints_projected_of_nonzero_perturbation`.
-/

public section

namespace Papers.arxiv_2504_16744

open scoped BigOperators
open TauCeti

namespace CapacitatedDigraph

variable {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype V] [DecidableEq V]

/-! ### Remark 1 (`main.tex:1007-1022`): The uniform solution `x_e = α` -/

/-- **Remark 1 (feasibility, `main.tex:1007-1010`)**: For every `α ∈ [0, 1]`, the uniform solution
`x_e = α` routing each commodity directly over itself is LP-feasible with objective `α * |E|`. -/
theorem uniform_lp_feasible (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {α : K} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ f : G.Edge → G.Edge → K,
      G.LPFeasible α (fun _ ↦ α, f) ∧
      G.lpObj (fun _ ↦ α) = α * (Fintype.card G.Edge : K) := by
  classical
  refine ⟨fun c ↦ singleEdgeFlow c (α * G.ecap c),
    ⟨fun _ ↦ hα0, fun _ ↦ hα1,
     fun c e ↦ singleEdgeFlow_nonneg (mul_nonneg hα0 (G.ecap_pos c).le) e,
     fun c ↦ G.flowConserves_singleEdgeFlow c (α * G.ecap c),
     fun e ↦ by rw [sum_singleEdgeFlow]⟩,
    by rw [lpObj_const, mul_comm]⟩

/-- **Remark 1 (optimality under uniform capacities, `main.tex:1011-1019`)**: When all edges have
the same capacity `c > 0`, the uniform LP solution `x_e = α` is optimal, and every feasible MMCFS
solution `A` satisfies `|A| ≤ (1 / α) * |O|`. -/
theorem uniform_lp_optimal (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {α c : K} (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 < c)
    (hunif : ∀ e : G.Edge, G.ecap e = c) :
    (∃ f, G.IsLPOptimal α (fun _ ↦ α, f)) ∧
      ∀ (O A : Finset G.Edge), G.IsMMCFSFeasible hα0.le (O : Set G.Edge) →
        (A.card : K) ≤ (1 / α) * (O.card : K) := by
  classical
  obtain ⟨f, hfeas, hobj⟩ := G.uniform_lp_feasible hα0.le hα1
  have hopt : G.IsLPOptimal α (fun _ ↦ α, f) := by
    refine ⟨hfeas, fun ⟨x', f'⟩ ⟨_, _, hf'0, hf'c, hf'cap⟩ ↦ ?_⟩
    rw [hobj]
    have hsum_le : α * c * (Fintype.card G.Edge : K) ≤ c * G.lpObj x' := by
      calc α * c * (Fintype.card G.Edge : K)
          = ∑ _e : G.Edge, α * c := by simp [mul_comm]
        _ ≤ ∑ e : G.Edge, ∑ a : G.Edge, f' e a := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            have hcons := hf'c e
            rw [hunif e] at hcons
            exact G.demand_le_sum_flow (G.src_ne_tgt e) (hf'0 e) hcons
        _ = ∑ a : G.Edge, ∑ e : G.Edge, f' e a := Finset.sum_comm
        _ ≤ ∑ a : G.Edge, x' a * c := Finset.sum_le_sum fun a _ ↦ by
            simpa [hunif a] using hf'cap a
        _ = c * G.lpObj x' := by
            rw [lpObj_eq_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hmul : c * (α * (Fintype.card G.Edge : K)) ≤ c * G.lpObj x' := by linarith
    exact le_of_mul_le_mul_left hmul hc
  refine ⟨⟨f, hopt⟩, fun O A hO ↦ ?_⟩
  have hO_edge := (G.isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le (O : Set G.Edge)).1 hO
  obtain ⟨⟨xO, fO⟩, hO_feas, hO_obj⟩ := G.lpFeasible_of_isEdgeRoutableIn hO_edge
  have hle : α * (Fintype.card G.Edge : K) ≤ (O.card : K) := by
    rw [← hobj, ← hO_obj]
    exact hopt.2 (xO, fO) hO_feas
  have hA_le : (A.card : K) ≤ (Fintype.card G.Edge : K) := by
    exact_mod_cast Finset.card_le_univ A
  calc (A.card : K) ≤ (Fintype.card G.Edge : K) := hA_le
    _ = (1 / α) * (α * (Fintype.card G.Edge : K)) := by field_simp [hα0.ne']
    _ ≤ (1 / α) * (O.card : K) := mul_le_mul_of_nonneg_left hle (by positivity)

/-! ### Reusable LP Tools: Duality Lower Bounds and Single-Path Extreme Points -/

/-- Any non-negative flow `f` routing demand `d` from `s` to `t` (`s ≠ t`) with non-negative edge
weights `w` satisfies `d * B ≤ ∑ e, w e * f e` whenever every simple `s`-`t` path has total
`w`-weight at least `B`. -/
theorem weighted_flow_ge_of_path_weight_ge (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {s t : V} (hst : s ≠ t) {d B : K} {w f : G.Edge → K}
    (hd : 0 ≤ d) (hw : ∀ e, 0 ≤ w e) (hf_nn : ∀ e, 0 ≤ f e) (hf_cons : G.FlowConserves s t d f)
    (hpath : ∀ p : ArrowWalk G.Hom s t, p.IsPath → B ≤ (p.arrows.map w).sum) :
    d * B ≤ ∑ e : G.Edge, w e * f e := by
  classical
  let tf : TauCeti.Flow (G.toAssignment f) s t :=
    { toFun := G.toAssignment f
      mem_Icc := ⟨fun _ _ a ↦ hf_nn ⟨_, _, a⟩, fun _ _ _ ↦ le_rfl⟩
      conserve := fun v hvs hvt ↦ by rw [hf_cons v]; simp [hvs, hvt]
      excessAt_sink_nonneg := by rw [hf_cons t]; simp [hst.symm, hd] }
  have hval : tf.val = d := by
    rw [BoundedFlow.val_def]
    change excessAt (G.toAssignment f) t = d
    rw [hf_cons t]
    simp [hst.symm]
  obtain ⟨D⟩ := nonempty_pathCycleDecomposition (f := tf.toFun) (fun _ _ a ↦ hf_nn ⟨_, _, a⟩)
  have hsum_wt : (D.paths.map WeightedWalk.weight).sum = d := by
    rw [D.sum_weight_paths_eq_val, hval]
  -- Each weighted path `p ∈ D.paths` contributes `p.weight * (p.walk.arrows.map w).sum`.
  have hlist_sum : ∀ l : List (WeightedWalk G.Hom K),
      (∀ p ∈ l, p.walk.IsPath) →
      ∑ e : G.Edge, w e * (l.map WeightedWalk.assignment).sum e.2.2 =
        (l.map fun p ↦ p.weight * (p.walk.arrows.map w).sum).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have hps : ∀ q ∈ ps, q.walk.IsPath := fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
      rw [ih hps]
      congr 1
      have hp_nd : p.walk.arrows.Nodup := (hl p List.mem_cons_self).nodup_arrows
      have hterm : ∀ e : G.Edge, w e * p.assignment e.2.2 =
          if e ∈ p.walk.arrows then p.weight * w e else 0 := by
        intro e
        rw [WeightedWalk.assignment_def]
        by_cases he : e ∈ p.walk.arrows
        · simp only [he, ↓reduceIte, walkAssignment_eq_of_mem hp_nd p.weight he, mul_comm]
        · simp only [he, ↓reduceIte, walkAssignment_eq_zero_of_notMem p.walk p.weight he, mul_zero]
      rw [Finset.sum_congr rfl fun e _ ↦ hterm e, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun e : G.Edge ↦ e ∈ p.walk.arrows) =
          p.walk.arrows.toFinset := by
        ext e; simp
      rw [hfilt, ← Finset.mul_sum, List.sum_toFinset w hp_nd]
  have hpath_ge : ∀ p ∈ D.paths, p.weight * B ≤ p.weight * (p.walk.arrows.map w).sum := by
    intro p hp
    have hsrc : p.source = s := D.source_eq_of_mem_paths hp
    have htgt : p.target = t := D.target_eq_of_mem_paths hp
    let q : ArrowWalk G.Hom s t := @Quiver.Path.cast V ⟨G.Hom⟩ _ _ _ _ hsrc htgt p.walk
    have hq_arrows : q.arrows = p.walk.arrows := by
      cases p with
      | mk ps pt pw pwt =>
        dsimp only at hsrc htgt q
        subst hsrc; subst htgt; rfl
    have hq_path : q.IsPath := by
      cases p with
      | mk ps pt pw pwt =>
        dsimp only at hsrc htgt q
        subst hsrc; subst htgt
        exact D.isPath_walk _ hp
    have hB := hpath q hq_path
    rw [hq_arrows] at hB
    exact mul_le_mul_of_nonneg_left hB (D.weight_pos_of_mem_paths p hp).le
  have hlist_le : ∀ l : List (WeightedWalk G.Hom K),
      (∀ p ∈ l, p ∈ D.paths) →
      (l.map WeightedWalk.weight).sum * B ≤
        (l.map fun p ↦ p.weight * (p.walk.arrows.map w).sum).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact add_le_add (hpath_ge p (hl p List.mem_cons_self))
        (ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq))
  calc d * B = (D.paths.map WeightedWalk.weight).sum * B := by rw [hsum_wt]
    _ ≤ (D.paths.map fun p ↦ p.weight * (p.walk.arrows.map w).sum).sum :=
        hlist_le D.paths (fun _ h ↦ h)
    _ = ∑ e : G.Edge, w e * D.pathAssignment e.2.2 := by
        rw [D.pathAssignment_def]
        exact (hlist_sum D.paths D.isPath_walk).symm
    _ ≤ ∑ e : G.Edge, w e * f e :=
        Finset.sum_le_sum fun e _ ↦
          mul_le_mul_of_nonneg_left (D.pathAssignment_le e.1 e.2.1 e.2.2) (hw e)

/-- **LP Duality Lower Bound**: Given non-negative congestion multipliers `lam : G.Edge → K` and
per-commodity shortest-path lower bounds `dist : G.Edge → K` under edge weights
`w e = (G.ecap e)⁻¹ + lam e`, every LP-feasible solution `(x, f)` satisfies
`∑ c, (α * cap c) * dist c - ∑ e, lam e * cap e ≤ lpObj x`. -/
theorem dual_lower_bound_of_lpFeasible (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα0 : 0 ≤ α)
    (lam dist : G.Edge → K) (hlam : ∀ e, 0 ≤ lam e)
    (hdist : ∀ c : G.Edge, ∀ p : ArrowWalk G.Hom c.1 c.2.1, p.IsPath →
      dist c ≤ (p.arrows.map fun e ↦ (G.ecap e)⁻¹ + lam e).sum)
    {s : G.LPState} (hfeas : G.LPFeasible α s) :
    ∑ c : G.Edge, (α * G.ecap c) * dist c - ∑ e : G.Edge, lam e * G.ecap e ≤ G.lpObj s.1 := by
  rcases hfeas with ⟨_, hx1, hf0, hfcons, hfcap⟩
  let w : G.Edge → K := fun e ↦ (G.ecap e)⁻¹ + lam e
  have hw : ∀ e, 0 ≤ w e := fun e ↦ add_nonneg (inv_nonneg.2 (G.ecap_pos e).le) (hlam e)
  have h1 : ∑ c : G.Edge, (α * G.ecap c) * dist c ≤ ∑ c : G.Edge, ∑ e : G.Edge, w e * s.2 c e :=
    Finset.sum_le_sum fun c _ ↦
      G.weighted_flow_ge_of_path_weight_ge (G.src_ne_tgt c)
        (mul_nonneg hα0 (G.ecap_pos c).le) hw (hf0 c) (hfcons c) (hdist c)
  have h2 : ∑ c : G.Edge, ∑ e : G.Edge, w e * s.2 c e ≤
      G.lpObj s.1 + ∑ e : G.Edge, lam e * G.ecap e := by
    rw [Finset.sum_comm]
    calc ∑ e : G.Edge, ∑ c : G.Edge, w e * s.2 c e
        = ∑ e : G.Edge, w e * ∑ c : G.Edge, s.2 c e :=
          Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ e : G.Edge, w e * (s.1 e * G.ecap e) :=
          Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hfcap e) (hw e)
      _ = ∑ e : G.Edge, (s.1 e + lam e * (s.1 e * G.ecap e)) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          dsimp [w]
          have hne : G.ecap e ≠ 0 := (G.ecap_pos e).ne'
          field_simp [hne]
      _ ≤ ∑ e : G.Edge, (s.1 e + lam e * G.ecap e) := by
          refine Finset.sum_le_sum fun e _ ↦ add_le_add le_rfl ?_
          have hle : s.1 e * G.ecap e ≤ 1 * G.ecap e :=
            mul_le_mul_of_nonneg_right (hx1 e) (G.ecap_pos e).le
          rw [one_mul] at hle
          exact mul_le_mul_of_nonneg_left hle (hlam e)
      _ = G.lpObj s.1 + ∑ e : G.Edge, lam e * G.ecap e := by
          rw [Finset.sum_add_distrib]; rfl
  linarith

/-- Uniqueness of a flow supported on a single simple path: if `f` conserves flow `d` from `s` to
`t` and vanishes outside `p.arrows` for a simple path `p : ArrowWalk G.Hom s t`, then
`f = G.ofAssignment (walkAssignment p d)`. -/
theorem eq_walkAssignment_of_support_isPath (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {s t : V} (p : ArrowWalk G.Hom s t) (hp : p.IsPath)
    {d : K} {f : G.Edge → K} (hf_cons : G.FlowConserves s t d f)
    (hf_supp : ∀ e : G.Edge, e ∉ p.arrows → f e = 0) :
    f = G.ofAssignment (walkAssignment p d) := by
  classical
  induction p generalizing d f with
  | nil =>
    ext e
    rw [hf_supp e (by simp [ArrowWalk.arrows_nil]), ofAssignment_apply, walkAssignment_nil]
    rfl
  | cons q e₀ ih =>
    rename_i b c
    let q' : ArrowWalk G.Hom s b := q
    have hq_path : q'.IsPath := ArrowWalk.IsPath.of_cons hp
    have hc_not_q : c ∉ q'.vertices := ArrowWalk.IsPath.target_notMem_vertices_of_cons hp
    have hsc : s ≠ c := fun h ↦ hc_not_q (h ▸ by
      rw [ArrowWalk.vertices_eq_cons_map_target_arrows q']; exact List.mem_cons_self)
    -- At `c`, the ONLY arrow of `(q'.cons e₀)` incident to `c` is `e₀` (incoming).
    have hno_out_c : ∀ w (a : G.Hom c w), f ⟨c, w, a⟩ = 0 := by
      intro w a
      refine hf_supp ⟨c, w, a⟩ fun hmem ↦ ?_
      rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hq | heq
      · exact hc_not_q (q'.source_mem_vertices_of_mem_arrows hq)
      · have hbc : b = c := (congrArg (fun x : G.Edge ↦ x.1) heq).symm
        exact G.src_ne_tgt ⟨b, c, e₀⟩ hbc
    have hno_in_c : ∀ w (a : G.Hom w c), (⟨w, c, a⟩ : G.Edge) ≠ ⟨b, c, e₀⟩ → f ⟨w, c, a⟩ = 0 := by
      intro w a hne
      refine hf_supp ⟨w, c, a⟩ fun hmem ↦ ?_
      rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hq | heq
      · have hc_mem : c ∈ q'.vertices := by
          have htail : c ∈ q'.vertices.tail := by
            rw [← ArrowWalk.map_target_arrows q']
            exact List.mem_map.2 ⟨⟨w, c, a⟩, hq, rfl⟩
          exact List.mem_of_mem_tail htail
        exact hc_not_q hc_mem
      · exact hne heq
    have hfe₀ : f ⟨b, c, e₀⟩ = d := by
      have hcons_c := hf_cons c
      rw [excessAt_def] at hcons_c
      simp only [hsc.symm, ↓reduceIte, sub_zero] at hcons_c
      have hout0 : ∑ w : V, ∑ a : G.Hom c w, G.toAssignment f a = 0 :=
        Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun a _ ↦ hno_out_c w a
      have hin_eq : ∑ w : V, ∑ a : G.Hom w c, G.toAssignment f a = f ⟨b, c, e₀⟩ := by
        have hterm : ∀ w : V, ∑ a : G.Hom w c, G.toAssignment f a =
            if w = b then f ⟨b, c, e₀⟩ else 0 := by
          intro w
          by_cases hwb : w = b
          · subst hwb
            simp only [↓reduceIte]
            have hsingle : ∀ a : G.Hom w c, G.toAssignment f a =
                if a = e₀ then f ⟨w, c, e₀⟩ else 0 := by
              intro a
              by_cases ha : a = e₀
              · subst ha; simp
              · simp only [ha, ↓reduceIte, toAssignment_apply]
                exact hno_in_c w a (fun h ↦ by cases h; exact ha rfl)
            rw [Finset.sum_congr rfl fun a _ ↦ hsingle a]
            simp
          · simp only [hwb, ↓reduceIte]
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            exact hno_in_c w a (fun h ↦ hwb (congrArg (fun x : G.Edge ↦ x.1) h))
        rw [Finset.sum_congr rfl fun w _ ↦ hterm w]
        simp
      linarith
    -- Subtract `singleEdgeFlow ⟨b, c, e₀⟩ d` and apply IH on `q'`.
    let f' : G.Edge → K := fun e ↦ f e - singleEdgeFlow ⟨b, c, e₀⟩ d e
    have hf'_cons : G.FlowConserves s b d f' := by
      intro v
      have hsub : G.toAssignment f' =
          G.toAssignment f - G.toAssignment (singleEdgeFlow ⟨b, c, e₀⟩ d) := rfl
      rw [hsub, excessAt_sub, hf_cons v, G.flowConserves_singleEdgeFlow ⟨b, c, e₀⟩ d v]
      dsimp only
      split_ifs <;> ring
    have hf'_supp : ∀ e : G.Edge, e ∉ q'.arrows → f' e = 0 := by
      intro e heq
      by_cases he0 : e = ⟨b, c, e₀⟩
      · subst he0; simp [f', hfe₀]
      · have hnot : e ∉ (ArrowWalk.cons q' e₀).arrows := by
          rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
          exact not_or.2 ⟨heq, he0⟩
        simp [f', he0, hf_supp e hnot]
    have hrec := ih hq_path hf'_cons hf'_supp
    ext e
    have h1 := congrFun hrec e
    dsimp [f'] at h1
    rw [ofAssignment_apply, walkAssignment_cons]
    change f e = walkAssignment q' d e.2.2 + Assignment.single e₀ d e.2.2
    rw [← toAssignment_singleEdgeFlow ⟨b, c, e₀⟩ d]
    simp only [toAssignment_apply]
    have h2 : walkAssignment q' d e.2.2 = f e - singleEdgeFlow ⟨b, c, e₀⟩ d e := h1.symm
    linarith

/-- **Single-path extreme-point criterion**: Every LP-feasible solution `(x, f)` with tight
capacities in which every commodity routes its entire demand along a single simple path is an
extreme point of the LP polytope $P_{x, f}$. -/
theorem mem_extremePoints_of_single_path_routing (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} {s : G.LPState} (hfeas : G.LPFeasible α s)
    (htight : ∀ e, ∑ c : G.Edge, s.2 c e = s.1 e * G.ecap e)
    (hpath : ∀ c : G.Edge, ∃ p : ArrowWalk G.Hom c.1 c.2.1,
      p.IsPath ∧ s.2 c = G.ofAssignment (walkAssignment p (α * G.ecap c))) :
    s ∈ (G.lpFeasibleSet α).extremePoints K := by
  rw [mem_extremePoints]
  refine ⟨hfeas, fun s₁ hs₁ s₂ hs₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  -- First show `s₁.2 = s.2` and `s₂.2 = s.2` via support inclusion + single-path uniqueness.
  have hflow_eq : s₁.2 = s.2 ∧ s₂.2 = s.2 := by
    have hcomp : ∀ c : G.Edge, s₁.2 c = s.2 c ∧ s₂.2 c = s.2 c := by
      intro c
      obtain ⟨p, hp_path, hp_eq⟩ := hpath c
      have hsupp : ∀ e : G.Edge, e ∉ p.arrows → s₁.2 c e = 0 ∧ s₂.2 c e = 0 := by
        intro e he
        have hs0 : s.2 c e = 0 := by
          rw [hp_eq, ofAssignment_apply, walkAssignment_eq_zero_of_notMem p _ he]
        have hlin : a * s₁.2 c e + b * s₂.2 c e = 0 := by
          have := congrFun (congrFun (congrArg Prod.snd hcomb) c) e
          simpa [hs0] using this
        have h1_nn : 0 ≤ a * s₁.2 c e := mul_nonneg ha.le (hs₁.2.2.1 c e)
        have h2_nn : 0 ≤ b * s₂.2 c e := mul_nonneg hb.le (hs₂.2.2.1 c e)
        have h10 : a * s₁.2 c e = 0 := by linarith
        have h20 : b * s₂.2 c e = 0 := by linarith
        exact ⟨(mul_eq_zero.1 h10).resolve_left ha.ne',
          (mul_eq_zero.1 h20).resolve_left hb.ne'⟩
      have h1 := G.eq_walkAssignment_of_support_isPath p hp_path (hs₁.2.2.2.1 c)
        (fun e he ↦ (hsupp e he).1)
      have h2 := G.eq_walkAssignment_of_support_isPath p hp_path (hs₂.2.2.2.1 c)
        (fun e he ↦ (hsupp e he).2)
      exact ⟨h1.trans hp_eq.symm, h2.trans hp_eq.symm⟩
    exact ⟨funext fun c ↦ (hcomp c).1, funext fun c ↦ (hcomp c).2⟩
  -- Next show `s₁.1 = s.1` and `s₂.1 = s.1` using capacity tightness.
  have hx_eq : s₁.1 = s.1 ∧ s₂.1 = s.1 := by
    have hcomp : ∀ e : G.Edge, s₁.1 e = s.1 e ∧ s₂.1 e = s.1 e := by
      intro e
      have h1_ge : s.1 e ≤ s₁.1 e := by
        have hcap := hs₁.2.2.2.2 e
        rw [hflow_eq.1, htight e] at hcap
        exact le_of_mul_le_mul_right hcap (G.ecap_pos e)
      have h2_ge : s.1 e ≤ s₂.1 e := by
        have hcap := hs₂.2.2.2.2 e
        rw [hflow_eq.2, htight e] at hcap
        exact le_of_mul_le_mul_right hcap (G.ecap_pos e)
      have hlin : a * s₁.1 e + b * s₂.1 e = s.1 e := by
        have := congrFun (congrArg Prod.fst hcomb) e
        simpa using this
      have h1_le : a * s.1 e ≤ a * s₁.1 e := mul_le_mul_of_nonneg_left h1_ge ha.le
      have h2_le : b * s.1 e ≤ b * s₂.1 e := mul_le_mul_of_nonneg_left h2_ge hb.le
      have hsum : a * s.1 e + b * s.1 e = s.1 e := by rw [← add_mul, hab, one_mul]
      have ha_eq : a * s₁.1 e = a * s.1 e := by linarith
      have hb_eq : b * s₂.1 e = b * s.1 e := by linarith
      exact ⟨mul_left_cancel₀ ha.ne' ha_eq, mul_left_cancel₀ hb.ne' hb_eq⟩
    exact ⟨funext fun e ↦ (hcomp e).1, funext fun e ↦ (hcomp e).2⟩
  exact ⟨Prod.ext hx_eq.1 hflow_eq.1, Prod.ext hx_eq.2 hflow_eq.2⟩

/-! ### Cost Inequality on Alternative Paths and Projected Perturbation Criterion -/

/-- For an LP-optimal solution `(x, f)` and an unsaturated edge `e` (`x e < 1`), every simple
alternative `e.1`-`e.2.1` path `p` (`e ∉ p.arrows`, `f e a > 0` on `p`) has total routing cost
at most `(cap e)⁻¹` (`main.tex:1068-1071`). -/
theorem alt_path_cost_le_of_lpOptimal (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} {s : G.LPState} (hopt : G.IsLPOptimal α s)
    {e : G.Edge} (hx_lt : s.1 e < 1) {p : ArrowWalk G.Hom e.1 e.2.1}
    (hp : p.IsPath) (he_not : e ∉ p.arrows) (hpos : ∀ a ∈ p.arrows, 0 < s.2 e a) :
    (p.arrows.map fun a ↦ (G.ecap a)⁻¹).sum ≤ (G.ecap e)⁻¹ := by
  classical
  rcases hopt with ⟨⟨hx0, hx1, hf0, hfcons, hfcap⟩, hmin⟩
  have htight : ∀ a, ∑ c : G.Edge, s.2 c a = s.1 a * G.ecap a :=
    G.lpOptimal_cap_eq ⟨⟨hx0, hx1, hf0, hfcons, hfcap⟩, hmin⟩
  have hne : p.arrows ≠ [] := ArrowWalk.arrows_ne_nil p (G.src_ne_tgt e)
  have hbot_pos : 0 < p.bottleneck (G.toAssignment (s.2 e)) hne :=
    ArrowWalk.lt_bottleneck_iff.2 fun a ha ↦ hpos a ha
  have hslack_pos : 0 < (1 - s.1 e) * G.ecap e :=
    mul_pos (sub_pos.2 hx_lt) (G.ecap_pos e)
  let δ : K := min ((1 - s.1 e) * G.ecap e) (p.bottleneck (G.toAssignment (s.2 e)) hne)
  have hδ_pos : 0 < δ := lt_min hslack_pos hbot_pos
  have hδ_le_slack : δ ≤ (1 - s.1 e) * G.ecap e := min_le_left _ _
  have hδ_le_p : ∀ a ∈ p.arrows, δ ≤ s.2 e a := fun a ha ↦
    (min_le_right _ _).trans (ArrowWalk.bottleneck_le ha)
  -- Shift `δ` of commodity `e` from `p` onto `e`.
  let circ : G.Edge → K := fun a ↦
    singleEdgeFlow e δ a - G.ofAssignment (walkAssignment p δ) a
  have hcirc_cons : ∀ v, excessAt (G.toAssignment circ) v = 0 := by
    intro v
    have hsub : G.toAssignment circ =
        G.toAssignment (singleEdgeFlow e δ) -
          G.toAssignment (G.ofAssignment (walkAssignment p δ)) := rfl
    rw [hsub, excessAt_sub, G.flowConserves_singleEdgeFlow e δ v,
      G.flowConserves_walkAssignment p δ v, sub_self]
  let f' : G.Edge → G.Edge → K := Function.update s.2 e (fun a ↦ s.2 e a + circ a)
  let x' : G.Edge → K := fun a ↦ s.1 a + circ a / G.ecap a
  have hfeas' : G.LPFeasible α (x', f') := by
    have hp_nd : p.arrows.Nodup := hp.nodup_arrows
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun c a ↦ ?_, fun c v ↦ ?_, fun a ↦ ?_⟩
    · -- `0 ≤ x' a`
      have hsum_a : ∑ c : G.Edge, f' c a = x' a * G.ecap a := by
        rw [← Finset.add_sum_erase Finset.univ (fun c ↦ f' c a) (Finset.mem_univ e)]
        have herase : ∑ c ∈ Finset.univ.erase e, f' c a =
            ∑ c ∈ Finset.univ.erase e, s.2 c a :=
          Finset.sum_congr rfl fun c hc ↦ by simp [f', (Finset.mem_erase.1 hc).1]
        rw [herase]
        simp only [f', Function.update_self]
        have htot := htight a
        rw [← Finset.add_sum_erase Finset.univ (fun c ↦ s.2 c a) (Finset.mem_univ e)] at htot
        have hne_a : G.ecap a ≠ 0 := (G.ecap_pos a).ne'
        dsimp [x']
        field_simp [hne_a]
        linarith
      have hnn : 0 ≤ ∑ c : G.Edge, f' c a := Finset.sum_nonneg fun c _ ↦ by
        by_cases hc : c = e
        · subst c
          simp only [f', Function.update_self, circ, singleEdgeFlow_eq_ite, ofAssignment_apply]
          by_cases hae : a = e
          · subst a
            simp only [↓reduceIte, walkAssignment_eq_zero_of_notMem p δ he_not]; linarith [hf0 e e]
          · simp only [hae, ↓reduceIte, zero_sub]
            by_cases hap : a ∈ p.arrows
            · rw [walkAssignment_eq_of_mem hp_nd δ hap]; linarith [hδ_le_p a hap]
            · rw [walkAssignment_eq_zero_of_notMem p δ hap]; linarith [hf0 e a]
        · simp only [f', Function.update_of_ne hc]; exact hf0 c a
      exact nonneg_of_mul_nonneg_left (hsum_a ▸ hnn) (G.ecap_pos a)
    · -- `x' a ≤ 1`
      simp only [x', circ, singleEdgeFlow_eq_ite, ofAssignment_apply]
      by_cases hae : a = e
      · subst a
        simp only [↓reduceIte, walkAssignment_eq_zero_of_notMem p δ he_not, sub_zero]
        have hdiv : δ / G.ecap e ≤ 1 - s.1 e := (div_le_iff₀ (G.ecap_pos e)).2 hδ_le_slack
        linarith
      · simp only [hae, ↓reduceIte, zero_sub]
        have hwnn : 0 ≤ walkAssignment p δ a.2.2 :=
          walkAssignment_nonneg p hδ_pos.le a.1 a.2.1 a.2.2
        have hdiv : -walkAssignment p δ a.2.2 / G.ecap a ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hwnn) (G.ecap_pos a).le
        linarith [hx1 a]
    · -- `0 ≤ f' c a`
      by_cases hc : c = e
      · subst c
        simp only [f', Function.update_self, circ, singleEdgeFlow_eq_ite, ofAssignment_apply]
        by_cases hae : a = e
        · subst a
          simp only [↓reduceIte, walkAssignment_eq_zero_of_notMem p δ he_not, sub_zero]
          linarith [hf0 e e]
        · simp only [hae, ↓reduceIte, zero_sub]
          by_cases hap : a ∈ p.arrows
          · rw [walkAssignment_eq_of_mem hp_nd δ hap]; linarith [hδ_le_p a hap]
          · rw [walkAssignment_eq_zero_of_notMem p δ hap]; linarith [hf0 e a]
      · simp only [f', Function.update_of_ne hc]; exact hf0 c a
    · -- flow conservation
      dsimp only
      by_cases hc : c = e
      · subst c
        have hf'e : f' e = s.2 e + circ := by ext a; simp [f']
        rw [hf'e]
        have hadd : G.toAssignment (s.2 e + circ) =
            G.toAssignment (s.2 e) + G.toAssignment circ := rfl
        rw [hadd, excessAt_add, hcirc_cons v, add_zero]
        exact hfcons e v
      · simp only [f', Function.update_of_ne hc]; exact hfcons c v
    · -- capacity
      rw [← Finset.add_sum_erase Finset.univ (fun c ↦ f' c a) (Finset.mem_univ e)]
      have herase : ∑ c ∈ Finset.univ.erase e, f' c a =
          ∑ c ∈ Finset.univ.erase e, s.2 c a :=
        Finset.sum_congr rfl fun c hc ↦ by simp [f', (Finset.mem_erase.1 hc).1]
      rw [herase]
      simp only [f', Function.update_self]
      have htot := htight a
      rw [← Finset.add_sum_erase Finset.univ (fun c ↦ s.2 c a) (Finset.mem_univ e)] at htot
      have hne_a : G.ecap a ≠ 0 := (G.ecap_pos a).ne'
      dsimp [x']
      field_simp [hne_a]
      linarith
  have hobj_ge : G.lpObj s.1 ≤ G.lpObj x' := hmin (x', f') hfeas'
  have hdiff : G.lpObj x' - G.lpObj s.1 =
      δ * ((G.ecap e)⁻¹ - (p.arrows.map fun a ↦ (G.ecap a)⁻¹).sum) := by
    rw [lpObj_eq_sum, lpObj_eq_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ a : G.Edge, x' a - s.1 a = circ a / G.ecap a := fun a ↦ by dsimp [x']; ring
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
    have hsplit : ∀ a : G.Edge, circ a / G.ecap a =
        (if a = e then δ * (G.ecap e)⁻¹ else 0) -
          (if a ∈ p.arrows then δ * (G.ecap a)⁻¹ else 0) := by
      intro a
      simp only [circ, singleEdgeFlow_eq_ite, ofAssignment_apply]
      rw [sub_div]
      congr 1
      · by_cases hae : a = e
        · subst a; simp [div_eq_mul_inv]
        · simp [hae]
      · by_cases hap : a ∈ p.arrows
        · rw [walkAssignment_eq_of_mem hp.nodup_arrows δ hap]; simp [hap, div_eq_mul_inv]
        · rw [walkAssignment_eq_zero_of_notMem p δ hap]; simp [hap]
    rw [Finset.sum_congr rfl fun a _ ↦ hsplit a, Finset.sum_sub_distrib]
    have hfirst : ∑ a : G.Edge, (if a = e then δ * (G.ecap e)⁻¹ else 0) = δ * (G.ecap e)⁻¹ := by
      simp
    have hsecond : ∑ a : G.Edge, (if a ∈ p.arrows then δ * (G.ecap a)⁻¹ else 0) =
        δ * (p.arrows.map fun a ↦ (G.ecap a)⁻¹).sum := by
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun a : G.Edge ↦ a ∈ p.arrows) = p.arrows.toFinset := by
        ext a; simp
      rw [hfilt, ← Finset.mul_sum, List.sum_toFinset _ hp.nodup_arrows]
    rw [hfirst, hsecond]; ring
  have hnonneg : 0 ≤ δ * ((G.ecap e)⁻¹ - (p.arrows.map fun a ↦ (G.ecap a)⁻¹).sum) := by
    linarith
  have hsub_nn : 0 ≤ (G.ecap e)⁻¹ - (p.arrows.map fun a ↦ (G.ecap a)⁻¹).sum :=
    nonneg_of_mul_nonneg_right hnonneg hδ_pos
  linarith

/-- Core perturbation step for projected-polytope extremality: given an optimal LP solution
`(x, f)`, a subset `L ⊆ G.lowEdges α x`, alternative paths `P : L → ...` (`e ∉ P e`, `f e > 0`
on `P e`), witness commodities `cw : L → G.Edge` with `f (cw e) e > 0`, and weights `q : L → K`
annihilating every saturated edge (`∑ e ∈ L, [h ∈ P e] q e = 0`), if the induced edge-flow
perturbation `Δf_tot` is nonzero, then `x` is NOT an extreme point of $P_x$. -/
theorem not_mem_extremePoints_projected_of_nonzero_perturbation
    (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)] [DecidableEq G.Edge]
    {α : K} (hα1 : α < 1)
    {x : G.Edge → K} {f : G.Edge → G.Edge → K} (hopt : G.IsLPOptimal α (x, f))
    (L : Finset G.Edge) (hL_sub : L ⊆ G.lowEdges α x)
    (P : ∀ e : L, ArrowWalk G.Hom e.1.1 e.1.2.1)
    (hP_path : ∀ e : L, (P e).IsPath)
    (hP_not : ∀ e : L, e.1 ∉ (P e).arrows)
    (hP_pos : ∀ e : L, ∀ a ∈ (P e).arrows, 0 < f e.1 a)
    (cw : L → G.Edge) (hcw_pos : ∀ e : L, 0 < f (cw e) e.1)
    (q : L → K)
    (hq_sat : ∀ a : G.Edge, x a = 1 → ∑ e : L, (if a ∈ (P e).arrows then q e else 0) = 0)
    (hΔ_ne : ∃ a₀ : G.Edge,
      (if h : a₀ ∈ L then q ⟨a₀, h⟩ else 0) -
        ∑ e : L, (if a₀ ∈ (P e).arrows then q e else 0) ≠ 0) :
    x ∉ (G.lpProjectedSet α).extremePoints K := by
  classical
  rcases hopt with ⟨⟨hx0, hx1, hf0, hfcons, hfcap⟩, hmin⟩
  have htight : ∀ a, ∑ k : G.Edge, f k a = x a * G.ecap a :=
    G.lpOptimal_cap_eq ⟨⟨hx0, hx1, hf0, hfcons, hfcap⟩, hmin⟩
  let circ : L → G.Edge → K := fun e a ↦
    singleEdgeFlow e.1 1 a - G.ofAssignment (walkAssignment (P e) 1) a
  have hcirc_apply : ∀ (e : L) (a : G.Edge),
      circ e a = (if a = e.1 then 1 else 0) - (if a ∈ (P e).arrows then 1 else 0) := by
    intro e a
    simp only [circ, singleEdgeFlow_eq_ite, ofAssignment_apply]
    congr 1
    by_cases ha : a ∈ (P e).arrows
    · rw [walkAssignment_eq_of_mem (hP_path e).nodup_arrows 1 ha]; simp [ha]
    · rw [walkAssignment_eq_zero_of_notMem (P e) 1 ha]; simp [ha]
  have hcirc_cons : ∀ (e : L) (v : V), excessAt (G.toAssignment (circ e)) v = 0 := by
    intro e v
    have hsub : G.toAssignment (circ e) =
        G.toAssignment (singleEdgeFlow e.1 1) -
          G.toAssignment (G.ofAssignment (walkAssignment (P e) 1)) := rfl
    rw [hsub, excessAt_sub, G.flowConserves_singleEdgeFlow e.1 1 v,
      G.flowConserves_walkAssignment (P e) 1 v, sub_self]
  let Δf_tot : G.Edge → K := fun a ↦ ∑ e : L, q e * circ e a
  have hΔf_eq : ∀ a : G.Edge,
      Δf_tot a = (if h : a ∈ L then q ⟨a, h⟩ else 0) -
        ∑ e : L, if a ∈ (P e).arrows then q e else 0 := by
    intro a
    dsimp [Δf_tot]
    have hterm : ∀ e : L, q e * circ e a =
        (if a = e.1 then q e else 0) - (if a ∈ (P e).arrows then q e else 0) := by
      intro e; rw [hcirc_apply e a, mul_sub]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun e _ ↦ hterm e, Finset.sum_sub_distrib]
    congr 1
    by_cases ha : a ∈ L
    · simp only [ha, ↓reduceDIte]
      have hterm2 : ∀ e : L, (if a = e.1 then q e else 0) =
          if e = ⟨a, ha⟩ then q ⟨a, ha⟩ else 0 := by
        intro e
        by_cases he : e = ⟨a, ha⟩
        · subst he; simp
        · have hne : a ≠ e.1 := fun h ↦ he (Subtype.ext h.symm)
          simp [he, hne]
      rw [Finset.sum_congr rfl fun e _ ↦ hterm2 e]
      simp
    · simp only [ha, ↓reduceDIte]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : a ≠ e.1 := fun h ↦ ha (h ▸ e.2)
      simp [hne]
  let Δx : G.Edge → K := fun a ↦ Δf_tot a / G.ecap a
  -- `Δx a = 0` whenever `x a = 0` or `x a = 1`.
  have hΔx_zero : ∀ a : G.Edge, x a = 0 → Δx a = 0 := by
    intro a ha0
    have hnotL : a ∉ L := fun haL ↦ by
      have hpos : 0 < x a := (mem_lowEdges.1 (hL_sub haL)).1
      linarith
    have hnotP : ∀ e : L, a ∉ (P e).arrows := fun e haP ↦ by
      have hpos : 0 < f e.1 a := hP_pos e a haP
      have hle : f e.1 a ≤ ∑ k : G.Edge, f k a :=
        Finset.single_le_sum (fun k _ ↦ hf0 k a) (Finset.mem_univ e.1)
      have htot := htight a
      rw [ha0, zero_mul] at htot
      linarith
    have h0 : Δf_tot a = 0 := by
      rw [hΔf_eq a]
      simp only [hnotL, ↓reduceDIte, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun e _ ↦ by simp [hnotP e]
    simp [Δx, h0]
  have hΔx_one : ∀ a : G.Edge, x a = 1 → Δx a = 0 := by
    intro a ha1
    have hnotL : a ∉ L := fun haL ↦ by
      have hlt : x a < α := (mem_lowEdges.1 (hL_sub haL)).2
      linarith
    have h0 : Δf_tot a = 0 := by
      rw [hΔf_eq a]
      simp only [hnotL, ↓reduceDIte, zero_sub, neg_eq_zero]
      exact hq_sat a ha1
    simp [Δx, h0]
  -- Pick a uniform positive `ε` small enough for all positive flow entries and `x a ∈ (0, 1)`.
  let Qsum : K := (∑ e : L, |q e|) + 1
  have hQsum_pos : 0 < Qsum := by
    change 0 < (∑ e : L, |q e|) + 1
    have hnn : 0 ≤ ∑ e : L, |q e| := Finset.sum_nonneg fun e _ ↦ abs_nonneg (q e)
    linarith
  let boundF : G.Edge × G.Edge → K := fun p ↦
    if 0 < f p.1 p.2 then f p.1 p.2 / Qsum else 1
  let boundX : G.Edge → K := fun a ↦
    if 0 < x a ∧ x a < 1 then min (x a) (1 - x a) / (|Δx a| + 1) else 1
  have hboundF_pos : ∀ p : G.Edge × G.Edge, 0 < boundF p := fun p ↦ by
    dsimp [boundF]; split_ifs with h
    · exact div_pos h hQsum_pos
    · exact zero_lt_one
  have hboundX_pos : ∀ a : G.Edge, 0 < boundX a := fun a ↦ by
    dsimp [boundX]; split_ifs with h
    · exact div_pos (lt_min h.1 (sub_pos.2 h.2)) (by linarith [abs_nonneg (Δx a)])
    · exact zero_lt_one
  -- Minimum over all `boundF` and `boundX` (with `1` as sentinel so finset is nonempty).
  let Sε : Finset K :=
    insert 1 ((Finset.univ.image boundF) ∪ (Finset.univ.image boundX))
  have hSε_ne : Sε.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let ε : K := Sε.min' hSε_ne
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    rw [Finset.lt_min'_iff]
    intro y hy
    simp only [Sε, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hy
    rcases hy with rfl | ⟨p, rfl⟩ | ⟨a, rfl⟩
    · exact zero_lt_one
    · exact hboundF_pos p
    · exact hboundX_pos a
  have hε_le_F : ∀ k a : G.Edge, 0 < f k a → ε ≤ f k a / Qsum := by
    intro k a hpos
    have hmem : boundF (k, a) ∈ Sε :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hle := Finset.min'_le Sε _ hmem
    simpa [boundF, hpos] using hle
  have hε_le_X : ∀ a : G.Edge, 0 < x a → x a < 1 →
      ε ≤ min (x a) (1 - x a) / (|Δx a| + 1) := by
    intro a h0 h1
    have hmem : boundX a ∈ Sε :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hle := Finset.min'_le Sε _ hmem
    simpa [boundX, h0, h1] using hle
  -- Construct `f⁺` (achieving `x + ε • Δx`) and `f⁻` (achieving `x - ε • Δx`) via one helper.
  have hbuild : ∀ (sgn : K), sgn = 1 ∨ sgn = -1 →
      ∃ f' : G.Edge → G.Edge → K, G.LPFeasible α (x + (sgn * ε) • Δx, f') := by
    intro sgn hsgn
    let owner : L → G.Edge := fun e ↦ if 0 ≤ sgn * q e then e.1 else cw e
    let f' : G.Edge → G.Edge → K := fun k a ↦
      f k a + ∑ e : L, if owner e = k then (sgn * ε * q e) * circ e a else 0
    have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    refine ⟨f', fun a ↦ ?_, fun a ↦ ?_, fun k a ↦ ?_, fun k v ↦ ?_, fun a ↦ ?_⟩
    · -- `0 ≤ x a + sgn * ε * Δx a`
      change 0 ≤ x a + (sgn * ε) * Δx a
      rcases eq_or_lt_of_le (hx0 a) with ha0 | ha0
      · rw [hΔx_zero a ha0.symm, mul_zero, add_zero]; exact hx0 a
      · rcases eq_or_lt_of_le (hx1 a) with ha1 | ha1
        · rw [hΔx_one a ha1, mul_zero, add_zero]; exact hx0 a
        · have hbound := hε_le_X a ha0 ha1
          have hmul : ε * (|Δx a| + 1) ≤ min (x a) (1 - x a) :=
            (le_div_iff₀ (by linarith [abs_nonneg (Δx a)])).1 hbound
          have hstep : |(sgn * ε) * Δx a| ≤ x a := by
            rw [abs_mul, abs_mul, habs_sgn, one_mul, abs_of_pos hε_pos]
            have h1 : ε * |Δx a| ≤ ε * (|Δx a| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
            exact h1.trans (hmul.trans (min_le_left _ _))
          linarith [neg_abs_le ((sgn * ε) * Δx a)]
    · -- `x a + sgn * ε * Δx a ≤ 1`
      change x a + (sgn * ε) * Δx a ≤ 1
      rcases eq_or_lt_of_le (hx0 a) with ha0 | ha0
      · rw [hΔx_zero a ha0.symm, mul_zero, add_zero]; exact hx1 a
      · rcases eq_or_lt_of_le (hx1 a) with ha1 | ha1
        · rw [hΔx_one a ha1, mul_zero, add_zero]; exact hx1 a
        · have hbound := hε_le_X a ha0 ha1
          have hmul : ε * (|Δx a| + 1) ≤ min (x a) (1 - x a) :=
            (le_div_iff₀ (by linarith [abs_nonneg (Δx a)])).1 hbound
          have hstep : |(sgn * ε) * Δx a| ≤ 1 - x a := by
            rw [abs_mul, abs_mul, habs_sgn, one_mul, abs_of_pos hε_pos]
            have h1 : ε * |Δx a| ≤ ε * (|Δx a| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
            exact h1.trans (hmul.trans (min_le_right _ _))
          linarith [le_abs_self ((sgn * ε) * Δx a)]
    · -- `0 ≤ f' k a`: if `f k a = 0`, each summand is `≥ 0`; else bounded by `ε * Qsum`.
      dsimp only [f']
      by_cases hfpos : 0 < f k a
      · have hbound : ε * Qsum ≤ f k a := (le_div_iff₀ hQsum_pos).1 (hε_le_F k a hfpos)
        have hterm_ge : ∀ e : L,
            -(ε * |q e|) ≤ if owner e = k then (sgn * ε * q e) * circ e a else 0 := by
          intro e
          split_ifs
          · have hcirc_abs : |circ e a| ≤ 1 := by
              rw [hcirc_apply e a]
              by_cases h1 : a = e.1
              · subst h1; simp [hP_not e]
              · by_cases h2 : a ∈ (P e).arrows <;> simp [h1, h2]
            have habs : |(sgn * ε * q e) * circ e a| ≤ ε * |q e| := by
              rw [abs_mul, abs_mul, abs_mul, habs_sgn, one_mul, abs_of_pos hε_pos]
              calc ε * |q e| * |circ e a| ≤ ε * |q e| * 1 :=
                    mul_le_mul_of_nonneg_left hcirc_abs (mul_nonneg hε_pos.le (abs_nonneg _))
                _ = ε * |q e| := mul_one _
            linarith [neg_abs_le ((sgn * ε * q e) * circ e a)]
          · have : 0 ≤ ε * |q e| := mul_nonneg hε_pos.le (abs_nonneg _)
            linarith
        have hsum_ge : -(ε * ∑ e : L, |q e|) ≤
            ∑ e : L, if owner e = k then (sgn * ε * q e) * circ e a else 0 := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun e _ ↦ hterm_ge e
        have h1 : ε * ∑ e : L, |q e| ≤ ε * Qsum := by
          change ε * ∑ e : L, |q e| ≤ ε * ((∑ e : L, |q e|) + 1)
          linarith
        linarith
      · have hfzero : f k a = 0 := le_antisymm (not_lt.1 hfpos) (hf0 k a)
        rw [hfzero, zero_add]
        refine Finset.sum_nonneg fun e _ ↦ ?_
        split_ifs with hown
        · rw [hcirc_apply e a]
          by_cases hsq : 0 ≤ sgn * q e
          · have hek : e.1 = k := by simpa [owner, hsq] using hown
            have hnotP : a ∉ (P e).arrows := fun haP ↦ by
              have := hP_pos e a haP
              rw [hek, hfzero] at this
              exact lt_irrefl _ this
            simp only [hnotP, ↓reduceIte, sub_zero]
            have hmul_nn : 0 ≤ sgn * ε * q e := by
              have : sgn * ε * q e = ε * (sgn * q e) := by ring
              rw [this]; exact mul_nonneg hε_pos.le hsq
            split_ifs
            · linarith
            · simp
          · push Not at hsq
            have hcwk : cw e = k := by
              have hnot : ¬ 0 ≤ sgn * q e := not_le.2 hsq
              simpa [owner, hnot] using hown
            have hnea : a ≠ e.1 := fun hae ↦ by
              have := hcw_pos e
              rw [hcwk, ← hae, hfzero] at this
              exact lt_irrefl _ this
            simp only [hnea, ↓reduceIte, zero_sub]
            have hmul_np : sgn * ε * q e ≤ 0 := by
              have : sgn * ε * q e = ε * (sgn * q e) := by ring
              rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hε_pos.le hsq.le
            split_ifs
            · linarith
            · simp
        · exact le_rfl
    · -- Flow conservation of `f' k`: each summand is a scalar multiple of a circulation.
      have hadd : G.toAssignment (f' k) = G.toAssignment (f k) +
          G.toAssignment (fun a ↦ ∑ e : L,
            if owner e = k then (sgn * ε * q e) * circ e a else 0) := rfl
      rw [hadd, excessAt_add, G.excessAt_toAssignment_sum]
      have hzero : ∑ e : L,
          excessAt (G.toAssignment (fun a ↦
            if owner e = k then (sgn * ε * q e) * circ e a else 0)) v = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        by_cases hown : owner e = k
        · have hfn : (fun a ↦ if owner e = k then (sgn * ε * q e) * circ e a else 0) =
              (sgn * ε * q e) • circ e := by ext a; simp [hown]
          rw [hfn]
          have hmap : G.toAssignment ((sgn * ε * q e) • circ e) =
              (G.toAssignment (circ e)).map (AddMonoidHom.mulLeft (sgn * ε * q e)) := rfl
          rw [hmap, ← map_excessAt, hcirc_cons e v, map_zero]
        · have hfn : (fun a ↦ if owner e = k then (sgn * ε * q e) * circ e a else 0) = 0 := by
            ext a; simp [hown]
          have hz : G.toAssignment (0 : G.Edge → K) = 0 := rfl
          rw [hfn, hz, excessAt_zero]
      rw [hzero, add_zero]
      exact hfcons k v
    · -- Capacity constraint: summing over `k` gives `x a * cap a + sgn * ε * Δf_tot a`.
      have hsum_k : ∑ k : G.Edge, f' k a = (x a + (sgn * ε) * Δx a) * G.ecap a := by
        dsimp only [f']
        rw [Finset.sum_add_distrib, htight a, Finset.sum_comm]
        have hinner : ∀ e : L,
            (∑ k : G.Edge, if owner e = k then (sgn * ε * q e) * circ e a else 0) =
              (sgn * ε) * (q e * circ e a) := by
          intro e
          have h1 : ∀ k : G.Edge,
              (if owner e = k then (sgn * ε * q e) * circ e a else 0) =
                if k = owner e then (sgn * ε * q e) * circ e a else 0 := fun k ↦ by
            by_cases h : k = owner e
            · subst h; simp
            · have h' : owner e ≠ k := Ne.symm h; simp [h, h']
          rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_ite_eq' Finset.univ (owner e)]
          simp [mul_assoc]
        rw [Finset.sum_congr rfl fun e _ ↦ hinner e, ← Finset.mul_sum]
        have hne_a : G.ecap a ≠ 0 := (G.ecap_pos a).ne'
        change x a * G.ecap a + (sgn * ε) * Δf_tot a =
          (x a + (sgn * ε) * (Δf_tot a / G.ecap a)) * G.ecap a
        field_simp [hne_a]
      exact le_of_eq hsum_k
  -- Apply `hbuild` with `sgn = 1` and `sgn = -1` to refute extremality of `x`.
  obtain ⟨f₁, hf₁⟩ := hbuild 1 (Or.inl rfl)
  obtain ⟨f₂, hf₂⟩ := hbuild (-1) (Or.inr rfl)
  intro hext
  have hx₁ : x + ε • Δx ∈ G.lpProjectedSet α := ⟨f₁, by simpa using hf₁⟩
  have hx₂ : x - ε • Δx ∈ G.lpProjectedSet α := ⟨f₂, by
    have heq : x + (-1 * ε) • Δx = x - ε • Δx := by
      ext a; simp [sub_eq_add_neg]
    rwa [heq] at hf₂⟩
  have hseg : x ∈ openSegment K (x + ε • Δx) (x - ε • Δx) := by
    refine ⟨(1 : K) / 2, (1 : K) / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext a
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hEq := ((mem_extremePoints.1 hext).2 _ hx₁ _ hx₂ hseg).1
  rcases hΔ_ne with ⟨a₀, ha₀⟩
  have h0 : ε * Δx a₀ = 0 := by
    have := congrFun hEq a₀
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hΔx0 : Δx a₀ = 0 := (mul_eq_zero.1 h0).resolve_left hε_pos.ne'
  have hΔf0 : Δf_tot a₀ = 0 := by
    dsimp [Δx] at hΔx0
    exact (div_eq_zero_iff.1 hΔx0).resolve_right (G.ecap_pos a₀).ne'
  rw [hΔf_eq a₀] at hΔf0
  exact ha₀ hΔf0

omit [Fintype V] [DecidableEq V] in
/-- Potential lower bound on walk weights: if `φ a.2.1 - φ a.1 ≤ w a` for every edge `a`, then
`φ t - φ s ≤ (p.arrows.map w).sum` for every directed walk `p` from `s` to `t`. -/
theorem potential_le_walk_weight (G : CapacitatedDigraph K V) {φ : V → K} {w : G.Edge → K}
    (hφ : ∀ a : G.Edge, φ a.2.1 - φ a.1 ≤ w a) {s t : V} (p : ArrowWalk G.Hom s t) :
    φ t - φ s ≤ (p.arrows.map w).sum := by
  induction p with
  | nil => simp [ArrowWalk.arrows_nil]
  | cons q e ih =>
    rename_i b c
    rw [ArrowWalk.arrows_cons, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    linarith [hφ ⟨b, c, e⟩]

/-- **Complementary slackness + single-path optimality and extremality**: If `(x, f)` is
LP-feasible with tight capacities, `lam ≥ 0` satisfies complementary slackness
`lam e = 0 ∨ x e = 1`, `dist` lower-bounds every simple `c.1`-`c.2.1` path under
`w e = (G.ecap e)⁻¹ + lam e`, and every commodity `c` routes on a single simple path `P c` of
exact `w`-weight `dist c`, then `(x, f)` is a basic optimal LP solution (`IsBasicLPOptimal`). -/
theorem isBasicLPOptimal_of_dual_single_path (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα0 : 0 ≤ α) {s : G.LPState}
    (hfeas : G.LPFeasible α s) (htight : ∀ e, ∑ c : G.Edge, s.2 c e = s.1 e * G.ecap e)
    (lam dist : G.Edge → K) (hlam : ∀ e, 0 ≤ lam e)
    (hcs : ∀ e, lam e = 0 ∨ s.1 e = 1)
    (hdist : ∀ c : G.Edge, ∀ p : ArrowWalk G.Hom c.1 c.2.1, p.IsPath →
      dist c ≤ (p.arrows.map fun e ↦ (G.ecap e)⁻¹ + lam e).sum)
    (hpath : ∀ c : G.Edge, ∃ p : ArrowWalk G.Hom c.1 c.2.1,
      p.IsPath ∧ s.2 c = G.ofAssignment (walkAssignment p (α * G.ecap c)) ∧
      (p.arrows.map fun e ↦ (G.ecap e)⁻¹ + lam e).sum = dist c) :
    G.IsBasicLPOptimal α s := by
  classical
  let w : G.Edge → K := fun e ↦ (G.ecap e)⁻¹ + lam e
  have hopt : G.IsLPOptimal α s := by
    refine ⟨hfeas, fun s' hs' ↦ ?_⟩
    have hdl := G.dual_lower_bound_of_lpFeasible hα0 lam dist hlam hdist hs'
    have hprimal : ∑ c : G.Edge, (α * G.ecap c) * dist c =
        G.lpObj s.1 + ∑ e : G.Edge, lam e * G.ecap e := by
      have h1 : ∀ c : G.Edge, (α * G.ecap c) * dist c = ∑ e : G.Edge, w e * s.2 c e := by
        intro c
        obtain ⟨p, hp_path, hp_eq, hp_wt⟩ := hpath c
        have hp_nd := hp_path.nodup_arrows
        have hterm : ∀ e : G.Edge, w e * s.2 c e =
            if e ∈ p.arrows then (α * G.ecap c) * w e else 0 := by
          intro e
          rw [hp_eq, ofAssignment_apply]
          by_cases he : e ∈ p.arrows
          · rw [walkAssignment_eq_of_mem hp_nd _ he]; simp [he, mul_comm]
          · rw [walkAssignment_eq_zero_of_notMem p _ he]; simp [he]
        rw [Finset.sum_congr rfl fun e _ ↦ hterm e, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun e : G.Edge ↦ e ∈ p.arrows) = p.arrows.toFinset := by
          ext e; simp
        rw [hfilt, ← Finset.mul_sum, List.sum_toFinset w hp_nd, hp_wt]
      rw [Finset.sum_congr rfl fun c _ ↦ h1 c, Finset.sum_comm]
      calc ∑ e : G.Edge, ∑ c : G.Edge, w e * s.2 c e
          = ∑ e : G.Edge, w e * ∑ c : G.Edge, s.2 c e :=
            Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ e : G.Edge, w e * (s.1 e * G.ecap e) :=
            Finset.sum_congr rfl fun e _ ↦ by rw [htight e]
        _ = ∑ e : G.Edge, (s.1 e + lam e * G.ecap e) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            have hne : G.ecap e ≠ 0 := (G.ecap_pos e).ne'
            dsimp [w]
            rcases hcs e with h0 | h1'
            · rw [h0]; field_simp [hne]; ring
            · rw [h1']; field_simp [hne]
        _ = G.lpObj s.1 + ∑ e : G.Edge, lam e * G.ecap e := by
            rw [Finset.sum_add_distrib]; rfl
    linarith
  exact ⟨hopt, G.mem_extremePoints_of_single_path_routing hfeas htight
    (fun c ↦ let ⟨p, hp, heq, _⟩ := hpath c; ⟨p, hp, heq⟩)⟩

end CapacitatedDigraph

end Papers.arxiv_2504_16744
