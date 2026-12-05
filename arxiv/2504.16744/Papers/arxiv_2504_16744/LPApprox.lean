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
public import Papers.arxiv_2504_16744.LPApproxTools
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.Excess
import TauCeti.Combinatorics.Network.Flow

/-!
# LP-Based Approximation for MMCFS (Section 5 of arXiv:2504.16744)

Formalizes the main LP-approximation results of Section 5 (`sec:mcfs_approx`, `main.tex:1042-1218`):

- **Lemma 1 (`th:lp_relaxation_bound`, `main.tex:1042-1133`)**:
  - Repair 1 (`IsProjectedBasicLPOptimal`, matching `main.tex:1055-1058`):
    `card_low_le_card_saturated_of_projected_basic`.
  - Repair 2 (`IsBasicLPOptimal` with direct flow on low edges, attained by maximizing
    `∑ e, f e e` over the optimal face): `card_low_le_card_saturated_of_direct_basic` and
    `direct_flow_eq_of_max_direct_flow`.
- **Corollary 4 (`th:saturated_edges`, `main.tex:1138-1155`)**:
  `exists_saturated_on_alt_path_of_projected_basic` and
  `exists_saturated_on_alt_path_of_direct_basic`.
- **Theorem 4 (`th:mcfs_approx`, `main.tex:1172-1218`)**:
  `lp_rounding_approx_of_card_low_le`, `lp_rounding_approx_of_projected_basic`, and
  `lp_rounding_approx_of_direct_basic`.

For counterexamples showing that unrestricted `(x, f)`-space extreme points of LP (1) can fail
Lemma 1, Corollary 4, and Theorem 4 without either projected-polytope extremality or direct flow
on low edges, see `Papers.arxiv_2504_16744.LPApproxCounterexamples`.
-/

public section

namespace Papers.arxiv_2504_16744

open scoped BigOperators
open TauCeti

namespace CapacitatedDigraph

variable {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype V] [DecidableEq V]

/-! ### Lemma 1 (`th:lp_relaxation_bound`): `|L| ≤ |H|` -/

/-- **Lemma 1 (`th:lp_relaxation_bound`, Repair 1 — projected $x$-polytope extreme point,
`main.tex:1042-1133`)**: For any optimal extreme point `x*` of the projected polytope $P_x$ (the
interpretation used in `main.tex:1055-1058`), the number of low edges `x*_e ∈ (0, α)` is at most
the number of saturated edges `x*_e = 1`. -/
theorem card_low_le_card_saturated_of_projected_basic (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα1 : α < 1)
    {x : G.Edge → K} (hbasic : G.IsProjectedBasicLPOptimal α x) :
    (G.lowEdges α x).card ≤ (G.saturatedEdges x).card := by
  classical
  obtain ⟨f, hf_feas⟩ := extremePoints_subset hbasic.1
  have hopt : G.IsLPOptimal α (x, f) := ⟨hf_feas, fun s' hs' ↦ hbasic.2 s'.1 ⟨s'.2, hs'⟩⟩
  have htight : ∀ a, ∑ c : G.Edge, f c a = x a * G.ecap a := G.lpOptimal_cap_eq hopt
  let L : Finset G.Edge := G.lowEdges α x
  let H : Finset G.Edge := G.saturatedEdges x
  by_contra hlt
  push Not at hlt
  -- For each `e ∈ L`, construct a simple alternative path `P e` and a positive commodity `cw e`.
  have hP_ex : ∀ e : L, ∃ p : ArrowWalk G.Hom e.1.1 e.1.2.1,
      p.IsPath ∧ e.1 ∉ p.arrows ∧ ∀ a ∈ p.arrows, 0 < f e.1 a := by
    intro e
    have heL := mem_lowEdges.1 e.2
    have hdir_lt : f e.1 e.1 < α * G.ecap e.1 := by
      calc f e.1 e.1 ≤ ∑ c : G.Edge, f c e.1 :=
            Finset.single_le_sum (fun c _ ↦ hf_feas.2.2.1 c e.1) (Finset.mem_univ e.1)
        _ = x e.1 * G.ecap e.1 := htight e.1
        _ < α * G.ecap e.1 := mul_lt_mul_of_pos_right heL.2 (G.ecap_pos e.1)
    exact G.exists_alt_path_of_direct_lt (hf_feas.2.2.1 e.1) (hf_feas.2.2.2.1 e.1) hdir_lt
  let P : ∀ e : L, ArrowWalk G.Hom e.1.1 e.1.2.1 := fun e ↦ (hP_ex e).choose
  have hP_path : ∀ e : L, (P e).IsPath := fun e ↦ (hP_ex e).choose_spec.1
  have hP_not : ∀ e : L, e.1 ∉ (P e).arrows := fun e ↦ (hP_ex e).choose_spec.2.1
  have hP_pos : ∀ e : L, ∀ a ∈ (P e).arrows, 0 < f e.1 a := fun e ↦ (hP_ex e).choose_spec.2.2
  have hcw_ex : ∀ e : L, ∃ c : G.Edge, 0 < f c e.1 := by
    intro e
    have hpos_sum : 0 < ∑ c : G.Edge, f c e.1 := by
      rw [htight e.1]; exact mul_pos (mem_lowEdges.1 e.2).1 (G.ecap_pos e.1)
    by_contra hno
    push Not at hno
    have h0 : ∑ c : G.Edge, f c e.1 = 0 :=
      Finset.sum_eq_zero fun c _ ↦ le_antisymm (hno c) (hf_feas.2.2.1 c e.1)
    linarith
  let cw : L → G.Edge := fun e ↦ (hcw_ex e).choose
  have hcw_pos : ∀ e : L, 0 < f (cw e) e.1 := fun e ↦ (hcw_ex e).choose_spec
  have hcost : ∀ e : L, ((P e).arrows.map fun a ↦ (G.ecap a)⁻¹).sum ≤ (G.ecap e.1)⁻¹ := fun e ↦
    G.alt_path_cost_le_of_lpOptimal hopt ((mem_lowEdges.1 e.2).2.trans hα1)
      (hP_path e) (hP_not e) (hP_pos e)
  -- Linear map `M : (L → K) →ₗ[K] (H → K)` has nontrivial kernel since `|H| < |L|`.
  let M : (L → K) →ₗ[K] (H → K) :=
    { toFun := fun q h ↦ ∑ e : L, if h.1 ∈ (P e).arrows then q e else 0
      map_add' := fun q₁ q₂ ↦ by
        ext h; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
      map_smul' := fun r q ↦ by
        ext h; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp }
  have hnot_inj : ¬ Function.Injective M := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_coe] at hle
    exact not_lt_of_ge hle hlt
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨q, hq_ker, hq_ne⟩ := hnot_inj
  have hq_sat : ∀ a : G.Edge, x a = 1 → ∑ e : L, (if a ∈ (P e).arrows then q e else 0) = 0 := by
    intro a ha1
    have haH : a ∈ H := mem_saturatedEdges.2 ha1
    have h0 := congrFun (LinearMap.mem_ker.1 hq_ker) ⟨a, haH⟩
    simpa [M] using h0
  -- Choose `e_max ∈ L` with `q e_max ≠ 0` maximizing cost `(cap e)⁻¹` (`main.tex:1110-1132`).
  let suppQ : Finset L := Finset.univ.filter (fun e : L ↦ q e ≠ 0)
  have hsuppQ_ne : suppQ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hq_ne
    ext e
    have hnot : e ∉ suppQ := hemp ▸ Finset.notMem_empty e
    simpa [suppQ] using hnot
  obtain ⟨emax, hemax_mem, hemax_max⟩ :=
    Finset.exists_max_image suppQ (fun e : L ↦ (G.ecap e.1)⁻¹) hsuppQ_ne
  have hq_emax : q emax ≠ 0 := (Finset.mem_filter.1 hemax_mem).2
  by_cases hpar : ∃ e : L, q e ≠ 0 ∧ emax.1 ∈ (P e).arrows
  · -- Parallel-edge case (`main.tex:1114-1124`): `P e` must be the single edge `[emax.1]`.
    rcases hpar with ⟨e, hqe, hemax_in⟩
    have hcost_le_emax : (G.ecap e.1)⁻¹ ≤ (G.ecap emax.1)⁻¹ :=
      hemax_max e (Finset.mem_filter.2 ⟨Finset.mem_univ e, hqe⟩)
    have hsum_ge_emax : (G.ecap emax.1)⁻¹ ≤ ((P e).arrows.map fun a ↦ (G.ecap a)⁻¹).sum :=
      List.single_le_sum (fun y hy ↦ by
        rcases List.mem_map.1 hy with ⟨a, _, rfl⟩; exact inv_nonneg.2 (G.ecap_pos a).le)
        _ (List.mem_map.2 ⟨emax.1, hemax_in, rfl⟩)
    have hsum_eq : ((P e).arrows.map fun a ↦ (G.ecap a)⁻¹).sum = (G.ecap emax.1)⁻¹ :=
      le_antisymm ((hcost e).trans hcost_le_emax) hsum_ge_emax
    -- Every arrow of `P e` equals `emax.1` (otherwise sum strictly exceeds `(cap emax)⁻¹`).
    have hPe_only : ∀ a ∈ (P e).arrows, a = emax.1 := by
      intro a ha
      by_contra hne
      have hge_pair : (G.ecap emax.1)⁻¹ + (G.ecap a)⁻¹ ≤
          ((P e).arrows.map fun b ↦ (G.ecap b)⁻¹).sum := by
        rw [← List.sum_toFinset _ (hP_path e).nodup_arrows]
        have hsub : ({emax.1, a} : Finset G.Edge) ⊆ (P e).arrows.toFinset := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact List.mem_toFinset.2 (by assumption)
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun b _ _ ↦ inv_nonneg.2 (G.ecap_pos b).le)
        rw [Finset.sum_pair (Ne.symm hne)] at h1
        exact h1
      have hpos_a : 0 < (G.ecap a)⁻¹ := inv_pos.2 (G.ecap_pos a)
      linarith
    -- `P e` contains NO saturated edge (its only edge is `emax.1 ∈ L`, with `x emax < α < 1`),
    -- so apply `not_mem_extremePoints_projected_of_nonzero_perturbation` to `{e.1}` alone!
    let L₁ : Finset G.Edge := {e.1}
    have hL₁_sub : L₁ ⊆ G.lowEdges α x := Finset.singleton_subset_iff.2 e.2
    refine G.not_mem_extremePoints_projected_of_nonzero_perturbation hα1 hopt L₁ hL₁_sub
      (fun e' ↦ by
        have hEq : e'.1 = e.1 := Finset.mem_singleton.1 e'.2
        exact @Quiver.Path.cast V ⟨G.Hom⟩ _ _ _ _
          (congrArg (fun z : G.Edge ↦ z.1) hEq.symm)
          (congrArg (fun z : G.Edge ↦ z.2.1) hEq.symm) (P e))
      (fun e' ↦ by
        rcases e' with ⟨a, ha⟩
        have hEq : a = e.1 := Finset.mem_singleton.1 ha
        subst hEq; exact hP_path e)
      (fun e' ↦ by
        rcases e' with ⟨a, ha⟩
        have hEq : a = e.1 := Finset.mem_singleton.1 ha
        subst hEq; exact hP_not e)
      (fun e' ↦ by
        rcases e' with ⟨a, ha⟩
        have hEq : a = e.1 := Finset.mem_singleton.1 ha
        subst hEq; exact hP_pos e)
      (fun _ ↦ cw e)
      (fun e' ↦ by
        rcases e' with ⟨a, ha⟩
        have hEq : a = e.1 := Finset.mem_singleton.1 ha
        subst hEq; exact hcw_pos e)
      (fun _ ↦ 1)
      (fun a ha1 ↦ by
        refine Finset.sum_eq_zero fun e' _ ↦ ?_
        rcases e' with ⟨b, hb⟩
        have hEq : b = e.1 := Finset.mem_singleton.1 hb
        subst hEq
        have hnot : a ∉ (P e).arrows := fun haP ↦ by
          have ha_eq := hPe_only a haP
          have hlt_em : x emax.1 < α := (mem_lowEdges.1 emax.2).2
          linarith [ha_eq ▸ ha1]
        simp [hnot])
      ⟨e.1, by
        have hmem : e.1 ∈ L₁ := Finset.mem_singleton_self e.1
        simp only [hmem, ↓reduceDIte]
        have h0 : ∑ e' : L₁, (if e.1 ∈ (by
            have hEq : e'.1 = e.1 := Finset.mem_singleton.1 e'.2
            exact @Quiver.Path.cast V ⟨G.Hom⟩ _ _ _ _
              (congrArg (fun z : G.Edge ↦ z.1) hEq.symm)
              (congrArg (fun z : G.Edge ↦ z.2.1) hEq.symm) (P e) :
              ArrowWalk G.Hom e'.1.1 e'.1.2.1).arrows then (1 : K) else 0) = 0 := by
          refine Finset.sum_eq_zero fun e' _ ↦ ?_
          rcases e' with ⟨b, hb⟩
          have hEq : b = e.1 := Finset.mem_singleton.1 hb
          subst hEq
          simp [hP_not e]
        rw [h0, sub_zero]
        exact one_ne_zero⟩ hbasic.1
  · -- Non-parallel case: `emax.1` appears in no `P e` with `q e ≠ 0`, so
    -- `Δf_tot emax.1 = q emax ≠ 0`.
    push Not at hpar
    have hΔ_ne : (if h : emax.1 ∈ L then q ⟨emax.1, h⟩ else 0) -
        ∑ e : L, (if emax.1 ∈ (P e).arrows then q e else 0) ≠ 0 := by
      simp only [emax.2, ↓reduceDIte]
      have h0 : ∑ e : L, (if emax.1 ∈ (P e).arrows then q e else 0) = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        by_cases hqe : q e = 0
        · simp [hqe]
        · simp [hpar e hqe]
      rw [h0, sub_zero]
      exact hq_emax
    exact G.not_mem_extremePoints_projected_of_nonzero_perturbation hα1 hopt L Finset.Subset.rfl
      P hP_path hP_not hP_pos cw hcw_pos q hq_sat ⟨emax.1, hΔ_ne⟩ hbasic.1

/-- **Lemma 1 (`th:lp_relaxation_bound`, Repair 2 — `(x, f)`-space basic optimal solution with
direct flow on low edges)**: If `(x*, f*)` is a basic optimal solution of LP (1) in `(x, f)`-space
and `f*_e(e) > 0` for every low edge `e ∈ L` (as implicitly assumed in `main.tex:1084` and always
achieved by maximizing `∑ e, f_e(e)` over the optimal face), then `|L| ≤ |H|`. -/
theorem card_low_le_card_saturated_of_direct_basic (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα1 : α < 1) {s : G.LPState}
    (hbasic : G.IsBasicLPOptimal α s)
    (hdir : ∀ e ∈ G.lowEdges α s.1, 0 < s.2 e e) :
    (G.lowEdges α s.1).card ≤ (G.saturatedEdges s.1).card := by
  classical
  rcases hbasic with ⟨hopt, hext⟩
  rcases hopt with ⟨⟨hx0, hx1, hf0, hfcons, hfcap⟩, hmin⟩
  have htight : ∀ a, ∑ c : G.Edge, s.2 c a = s.1 a * G.ecap a :=
    G.lpOptimal_cap_eq ⟨⟨hx0, hx1, hf0, hfcons, hfcap⟩, hmin⟩
  let L : Finset G.Edge := G.lowEdges α s.1
  let H : Finset G.Edge := G.saturatedEdges s.1
  by_contra hlt
  push Not at hlt
  have hP_ex : ∀ e : L, ∃ p : ArrowWalk G.Hom e.1.1 e.1.2.1,
      p.IsPath ∧ e.1 ∉ p.arrows ∧ ∀ a ∈ p.arrows, 0 < s.2 e.1 a := by
    intro e
    have heL := mem_lowEdges.1 e.2
    have hdir_lt : s.2 e.1 e.1 < α * G.ecap e.1 := by
      calc s.2 e.1 e.1 ≤ ∑ c : G.Edge, s.2 c e.1 :=
            Finset.single_le_sum (fun c _ ↦ hf0 c e.1) (Finset.mem_univ e.1)
        _ = s.1 e.1 * G.ecap e.1 := htight e.1
        _ < α * G.ecap e.1 := mul_lt_mul_of_pos_right heL.2 (G.ecap_pos e.1)
    exact G.exists_alt_path_of_direct_lt (hf0 e.1) (hfcons e.1) hdir_lt
  let P : ∀ e : L, ArrowWalk G.Hom e.1.1 e.1.2.1 := fun e ↦ (hP_ex e).choose
  have hP_path : ∀ e : L, (P e).IsPath := fun e ↦ (hP_ex e).choose_spec.1
  have hP_not : ∀ e : L, e.1 ∉ (P e).arrows := fun e ↦ (hP_ex e).choose_spec.2.1
  have hP_pos : ∀ e : L, ∀ a ∈ (P e).arrows, 0 < s.2 e.1 a := fun e ↦ (hP_ex e).choose_spec.2.2
  let M : (L → K) →ₗ[K] (H → K) :=
    { toFun := fun q h ↦ ∑ e : L, if h.1 ∈ (P e).arrows then q e else 0
      map_add' := fun q₁ q₂ ↦ by
        ext h; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
      map_smul' := fun r q ↦ by
        ext h; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp }
  have hnot_inj : ¬ Function.Injective M := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_coe] at hle
    exact not_lt_of_ge hle hlt
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨q, hq_ker, hq_ne⟩ := hnot_inj
  -- Symmetric perturbation `(Δx, Δf)` in `(x, f)`-space!
  let Δf : G.Edge → G.Edge → K := fun c a ↦
    if h : c ∈ L then
      q ⟨c, h⟩ * (singleEdgeFlow c 1 a - G.ofAssignment (walkAssignment (P ⟨c, h⟩) 1) a)
    else 0
  let Δx : G.Edge → K := fun a ↦ (∑ c : G.Edge, Δf c a) / G.ecap a
  have hΔf_apply : ∀ (c : G.Edge) (hc : c ∈ L) (a : G.Edge),
      Δf c a = (if a = c then q ⟨c, hc⟩ else 0) -
        (if a ∈ (P ⟨c, hc⟩).arrows then q ⟨c, hc⟩ else 0) := by
    intro c hc a
    simp only [Δf, hc, ↓reduceDIte, singleEdgeFlow_eq_ite, ofAssignment_apply, mul_sub]
    congr 1
    · split_ifs <;> simp
    · by_cases ha : a ∈ (P ⟨c, hc⟩).arrows
      · rw [walkAssignment_eq_of_mem (hP_path ⟨c, hc⟩).nodup_arrows 1 ha]; simp [ha]
      · rw [walkAssignment_eq_zero_of_notMem (P ⟨c, hc⟩) 1 ha]; simp [ha]
  have hΔf_cons : ∀ c v, excessAt (G.toAssignment (Δf c)) v = 0 := by
    intro c v
    by_cases hc : c ∈ L
    · have hfn : Δf c = q ⟨c, hc⟩ •
          (singleEdgeFlow c 1 - G.ofAssignment (walkAssignment (P ⟨c, hc⟩) 1)) := by
        ext a; simp [Δf, hc]
      rw [hfn]
      have hmap : G.toAssignment (q ⟨c, hc⟩ •
          (singleEdgeFlow c 1 - G.ofAssignment (walkAssignment (P ⟨c, hc⟩) 1))) =
          (G.toAssignment (singleEdgeFlow c 1) -
            G.toAssignment (G.ofAssignment (walkAssignment (P ⟨c, hc⟩) 1))).map
              (AddMonoidHom.mulLeft (q ⟨c, hc⟩)) := rfl
      rw [hmap, ← map_excessAt, excessAt_sub, G.flowConserves_singleEdgeFlow c 1 v,
        G.flowConserves_walkAssignment (P ⟨c, hc⟩) 1 v, sub_self, map_zero]
    · have hfn : Δf c = 0 := by ext a; simp [Δf, hc]
      have hz : G.toAssignment (0 : G.Edge → K) = 0 := rfl
      rw [hfn, hz, excessAt_zero]
  have hΔf_zero_of_zero : ∀ c a, s.2 c a = 0 → Δf c a = 0 := by
    intro c a h0
    by_cases hc : c ∈ L
    · rw [hΔf_apply c hc a]
      have h1 : a ≠ c := fun h ↦ by
        subst a; exact (ne_of_gt (hdir c hc)) h0
      have h2 : a ∉ (P ⟨c, hc⟩).arrows := fun h ↦
        (ne_of_gt (hP_pos ⟨c, hc⟩ a h)) h0
      simp [h1, h2]
    · simp [Δf, hc]
  have hΔx_zero : ∀ a, s.1 a = 0 → Δx a = 0 := by
    intro a ha0
    have hsum0 : ∑ c : G.Edge, Δf c a = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ hΔf_zero_of_zero c a ?_
      have hle : s.2 c a ≤ ∑ k : G.Edge, s.2 k a :=
        Finset.single_le_sum (fun k _ ↦ hf0 k a) (Finset.mem_univ c)
      have htot := htight a
      rw [ha0, zero_mul] at htot
      exact le_antisymm (by linarith) (hf0 c a)
    simp [Δx, hsum0]
  have hΔx_one : ∀ a, s.1 a = 1 → Δx a = 0 := by
    intro a ha1
    have haH : a ∈ H := mem_saturatedEdges.2 ha1
    have hnotL : a ∉ L := fun haL ↦ by linarith [(mem_lowEdges.1 haL).2]
    have hsum0 : ∑ c : G.Edge, Δf c a = 0 := by
      have h1 : ∑ c : G.Edge, Δf c a = ∑ c ∈ L, Δf c a :=
        (Finset.sum_subset (Finset.subset_univ L) fun c _ hc ↦ by simp [Δf, hc]).symm
      rw [h1, ← Finset.sum_attach L]
      change ∑ e : L, Δf e.1 a = 0
      have h2 : ∑ e : L, Δf e.1 a = -∑ e : L, if a ∈ (P e).arrows then q e else 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [hΔf_apply e.1 e.2 a]
        have hne : a ≠ e.1 := fun h ↦ hnotL (h ▸ e.2)
        simp [hne]
      rw [h2, neg_eq_zero]
      have h0 := congrFun (LinearMap.mem_ker.1 hq_ker) ⟨a, haH⟩
      simpa [M] using h0
    simp [Δx, hsum0]
  -- Pick `ε > 0` small enough for `s ± ε • (Δx, Δf)`.
  let boundF : G.Edge × G.Edge → K := fun p ↦
    if 0 < s.2 p.1 p.2 then s.2 p.1 p.2 / (|Δf p.1 p.2| + 1) else 1
  let boundX : G.Edge → K := fun a ↦
    if 0 < s.1 a ∧ s.1 a < 1 then min (s.1 a) (1 - s.1 a) / (|Δx a| + 1) else 1
  let Sε : Finset K := insert 1 ((Finset.univ.image boundF) ∪ (Finset.univ.image boundX))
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
    · dsimp [boundF]; split_ifs with h
      · exact div_pos h (by linarith [abs_nonneg (Δf p.1 p.2)])
      · exact zero_lt_one
    · dsimp [boundX]; split_ifs with h
      · exact div_pos (lt_min h.1 (sub_pos.2 h.2)) (by linarith [abs_nonneg (Δx a)])
      · exact zero_lt_one
  have hfeas_pm : ∀ (sgn : K), sgn = 1 ∨ sgn = -1 →
      G.LPFeasible α (s.1 + (sgn * ε) • Δx, s.2 + (sgn * ε) • Δf) := by
    intro sgn hsgn
    have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun c a ↦ ?_, fun c v ↦ ?_, fun a ↦ ?_⟩
    · change 0 ≤ s.1 a + (sgn * ε) * Δx a
      rcases eq_or_lt_of_le (hx0 a) with ha0 | ha0
      · rw [hΔx_zero a ha0.symm, mul_zero, add_zero]; exact hx0 a
      · rcases eq_or_lt_of_le (hx1 a) with ha1 | ha1
        · rw [hΔx_one a ha1, mul_zero, add_zero]; exact hx0 a
        · have hmem : boundX a ∈ Sε := Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
          have hle : ε ≤ min (s.1 a) (1 - s.1 a) / (|Δx a| + 1) := by
            simpa [boundX, ha0, ha1] using Finset.min'_le Sε _ hmem
          have hmul := (le_div_iff₀ (by linarith [abs_nonneg (Δx a)])).1 hle
          have hstep : |(sgn * ε) * Δx a| ≤ s.1 a := by
            rw [abs_mul, abs_mul, habs_sgn, one_mul, abs_of_pos hε_pos]
            exact (mul_le_mul_of_nonneg_left (by linarith) hε_pos.le).trans
              (hmul.trans (min_le_left _ _))
          linarith [neg_abs_le ((sgn * ε) * Δx a)]
    · change s.1 a + (sgn * ε) * Δx a ≤ 1
      rcases eq_or_lt_of_le (hx0 a) with ha0 | ha0
      · rw [hΔx_zero a ha0.symm, mul_zero, add_zero]; exact hx1 a
      · rcases eq_or_lt_of_le (hx1 a) with ha1 | ha1
        · rw [hΔx_one a ha1, mul_zero, add_zero]; exact hx1 a
        · have hmem : boundX a ∈ Sε := Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
          have hle : ε ≤ min (s.1 a) (1 - s.1 a) / (|Δx a| + 1) := by
            simpa [boundX, ha0, ha1] using Finset.min'_le Sε _ hmem
          have hmul := (le_div_iff₀ (by linarith [abs_nonneg (Δx a)])).1 hle
          have hstep : |(sgn * ε) * Δx a| ≤ 1 - s.1 a := by
            rw [abs_mul, abs_mul, habs_sgn, one_mul, abs_of_pos hε_pos]
            exact (mul_le_mul_of_nonneg_left (by linarith) hε_pos.le).trans
              (hmul.trans (min_le_right _ _))
          linarith [le_abs_self ((sgn * ε) * Δx a)]
    · change 0 ≤ s.2 c a + (sgn * ε) * Δf c a
      rcases eq_or_lt_of_le (hf0 c a) with hf0' | hfpos
      · rw [hΔf_zero_of_zero c a hf0'.symm, mul_zero, add_zero]; exact hf0 c a
      · have hmem : boundF (c, a) ∈ Sε := Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (c, a))))
        have hle : ε ≤ s.2 c a / (|Δf c a| + 1) := by
          simpa [boundF, hfpos] using Finset.min'_le Sε _ hmem
        have hmul := (le_div_iff₀ (by linarith [abs_nonneg (Δf c a)])).1 hle
        have hstep : |(sgn * ε) * Δf c a| ≤ s.2 c a := by
          rw [abs_mul, abs_mul, habs_sgn, one_mul, abs_of_pos hε_pos]
          exact (mul_le_mul_of_nonneg_left (by linarith) hε_pos.le).trans hmul
        linarith [neg_abs_le ((sgn * ε) * Δf c a)]
    · have hadd : G.toAssignment ((s.2 + (sgn * ε) • Δf) c) =
          G.toAssignment (s.2 c) +
            (G.toAssignment (Δf c)).map (AddMonoidHom.mulLeft (sgn * ε)) := rfl
      rw [hadd, excessAt_add, ← map_excessAt, hΔf_cons c v, map_zero, add_zero]
      exact hfcons c v
    · have hsum : ∑ c : G.Edge, (s.2 + (sgn * ε) • Δf) c a =
          (s.1 a + (sgn * ε) * Δx a) * G.ecap a := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, htight a]
        have hne_a : G.ecap a ≠ 0 := (G.ecap_pos a).ne'
        dsimp [Δx]; field_simp [hne_a]
      exact le_of_eq hsum
  have hs₁ : (s.1 + ε • Δx, s.2 + ε • Δf) ∈ G.lpFeasibleSet α := by
    change G.LPFeasible α (s.1 + ε • Δx, s.2 + ε • Δf)
    simpa using hfeas_pm 1 (Or.inl rfl)
  have hs₂ : (s.1 - ε • Δx, s.2 - ε • Δf) ∈ G.lpFeasibleSet α := by
    change G.LPFeasible α (s.1 - ε • Δx, s.2 - ε • Δf)
    have h := hfeas_pm (-1) (Or.inr rfl)
    have heq : (s.1 + (-1 * ε) • Δx, s.2 + (-1 * ε) • Δf) = (s.1 - ε • Δx, s.2 - ε • Δf) := by
      ext a <;> simp [sub_eq_add_neg]
    rwa [heq] at h
  have hseg : s ∈ openSegment K (s.1 + ε • Δx, s.2 + ε • Δf) (s.1 - ε • Δx, s.2 - ε • Δf) := by
    refine ⟨(1 : K) / 2, (1 : K) / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext a
    · simp only [Prod.smul_fst, Prod.fst_add, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        smul_eq_mul]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        smul_eq_mul]; ring
  have hEq := ((mem_extremePoints.1 hext).2 _ hs₁ _ hs₂ hseg).1
  -- Pick `e₀ : L` with `q e₀ ≠ 0`; then `Δf e₀.1 e₀.1 = q e₀ ≠ 0`, contradiction!
  have hex : ∃ e₀ : L, q e₀ ≠ 0 := by
    by_contra hno; push Not at hno; exact hq_ne (funext hno)
  rcases hex with ⟨e₀, hqe₀⟩
  have h0 : ε * Δf e₀.1 e₀.1 = 0 := by
    have := congrFun (congrFun (congrArg Prod.snd hEq) e₀.1) e₀.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hΔ0 : Δf e₀.1 e₀.1 = 0 := (mul_eq_zero.1 h0).resolve_left hε_pos.ne'
  rw [hΔf_apply e₀.1 e₀.2 e₀.1] at hΔ0
  simp only [↓reduceIte, hP_not e₀, sub_zero] at hΔ0
  exact hqe₀ hΔ0

/-- Any optimal LP solution `(x, f)` that maximizes total direct flow `∑ e, f e e` among optimal
solutions of LP (1) satisfies `f e e = x e * cap e > 0` for every low edge `e ∈ L` (justifying
Repair 2 via a two-stage polynomial-time LP). -/
theorem direct_flow_eq_of_max_direct_flow (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} {s : G.LPState}
    (hopt : G.IsLPOptimal α s)
    (hmax : ∀ s', G.IsLPOptimal α s' → ∑ e : G.Edge, s'.2 e e ≤ ∑ e : G.Edge, s.2 e e)
    {e : G.Edge} (he : e ∈ G.lowEdges α s.1) :
    s.2 e e = s.1 e * G.ecap e := by
  classical
  have htight := G.lpOptimal_cap_eq hopt e
  have hle : s.2 e e ≤ s.1 e * G.ecap e := by
    rw [← htight]
    exact Finset.single_le_sum (fun c _ ↦ hopt.1.2.2.1 c e) (Finset.mem_univ e)
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  -- Some other commodity `c ≠ e` has `s.2 c e > 0`, and `e` has an alternative path `p`.
  have hother_ex : ∃ c : G.Edge, c ≠ e ∧ 0 < s.2 c e := by
    have hpos : 0 < ∑ c ∈ Finset.univ.erase e, s.2 c e := by
      have h := Finset.add_sum_erase Finset.univ (fun c ↦ s.2 c e) (Finset.mem_univ e)
      linarith
    by_contra hno
    push Not at hno
    have h0 : ∑ c ∈ Finset.univ.erase e, s.2 c e = 0 :=
      Finset.sum_eq_zero fun c hc ↦
        le_antisymm (hno c (Finset.mem_erase.1 hc).1) (hopt.1.2.2.1 c e)
    linarith
  rcases hother_ex with ⟨c, hce, hfc_pos⟩
  have hdir_lt : s.2 e e < α * G.ecap e :=
    lt_trans hlt (mul_lt_mul_of_pos_right (mem_lowEdges.1 he).2 (G.ecap_pos e))
  obtain ⟨p, hp_path, he_not, hp_pos⟩ :=
    G.exists_alt_path_of_direct_lt (hopt.1.2.2.1 e) (hopt.1.2.2.2.1 e) hdir_lt
  have hne : p.arrows ≠ [] := ArrowWalk.arrows_ne_nil p (G.src_ne_tgt e)
  let δ : K := min (s.2 c e) (p.bottleneck (G.toAssignment (s.2 e)) hne)
  have hδ_pos : 0 < δ :=
    lt_min hfc_pos (ArrowWalk.lt_bottleneck_iff.2 fun a ha ↦ hp_pos a ha)
  let circ : G.Edge → K := fun a ↦
    singleEdgeFlow e δ a - G.ofAssignment (walkAssignment p δ) a
  have hcirc_cons : ∀ v, excessAt (G.toAssignment circ) v = 0 := by
    intro v
    have hsub : G.toAssignment circ =
        G.toAssignment (singleEdgeFlow e δ) -
          G.toAssignment (G.ofAssignment (walkAssignment p δ)) := rfl
    rw [hsub, excessAt_sub, G.flowConserves_singleEdgeFlow e δ v,
      G.flowConserves_walkAssignment p δ v, sub_self]
  -- Swap `δ` between `e` and `c`: total flow on EVERY edge is completely unchanged!
  let f' : G.Edge → G.Edge → K := fun k a ↦
    if k = e then s.2 e a + circ a
    else if k = c then s.2 c a - circ a
    else s.2 k a
  have hopt' : G.IsLPOptimal α (s.1, f') := by
    refine ⟨⟨hopt.1.1, hopt.1.2.1, fun k a ↦ ?_, fun k v ↦ ?_, fun a ↦ ?_⟩, hopt.2⟩
    · dsimp only [f']
      split_ifs with hke hkc
      · subst k
        simp only [circ, singleEdgeFlow_eq_ite, ofAssignment_apply]
        by_cases hae : a = e
        · subst a; simp only [↓reduceIte, walkAssignment_eq_zero_of_notMem p δ he_not, sub_zero]
          linarith [hopt.1.2.2.1 e e]
        · simp only [hae, ↓reduceIte, zero_sub]
          by_cases hap : a ∈ p.arrows
          · rw [walkAssignment_eq_of_mem hp_path.nodup_arrows δ hap]
            have hle_a : δ ≤ s.2 e a :=
              (min_le_right (s.2 c e) _).trans (ArrowWalk.bottleneck_le hap)
            linarith
          · rw [walkAssignment_eq_zero_of_notMem p δ hap]; linarith [hopt.1.2.2.1 e a]
      · subst k
        simp only [circ, singleEdgeFlow_eq_ite, ofAssignment_apply]
        by_cases hae : a = e
        · subst a; simp only [↓reduceIte, walkAssignment_eq_zero_of_notMem p δ he_not, sub_zero]
          linarith [min_le_left (s.2 c e) (p.bottleneck (G.toAssignment (s.2 e)) hne)]
        · simp only [hae, ↓reduceIte, zero_sub, sub_neg_eq_add]
          exact add_nonneg (hopt.1.2.2.1 c a) (walkAssignment_nonneg p hδ_pos.le a.1 a.2.1 a.2.2)
      · exact hopt.1.2.2.1 k a
    · dsimp only
      by_cases hke : k = e
      · subst k
        have hfn : f' e = s.2 e + circ := by ext a; simp [f']
        rw [hfn]
        have hadd : G.toAssignment (s.2 e + circ) =
            G.toAssignment (s.2 e) + G.toAssignment circ := rfl
        rw [hadd, excessAt_add, hcirc_cons v, add_zero]
        exact hopt.1.2.2.2.1 e v
      · by_cases hkc : k = c
        · subst k
          have hfn : f' c = s.2 c - circ := by ext a; simp [f', hce]
          rw [hfn]
          have hsub : G.toAssignment (s.2 c - circ) =
              G.toAssignment (s.2 c) - G.toAssignment circ := rfl
          rw [hsub, excessAt_sub, hcirc_cons v, sub_zero]
          exact hopt.1.2.2.2.1 c v
        · have hfn : f' k = s.2 k := by ext a; simp [f', hke, hkc]
          rw [hfn]; exact hopt.1.2.2.2.1 k v
    · have hsum_eq : ∑ k : G.Edge, f' k a = ∑ k : G.Edge, s.2 k a := by
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ f' k a) (Finset.mem_univ e),
          ← Finset.add_sum_erase Finset.univ (fun k ↦ s.2 k a) (Finset.mem_univ e)]
        have hc_mem : c ∈ Finset.univ.erase e := Finset.mem_erase.2 ⟨hce, Finset.mem_univ c⟩
        rw [← Finset.add_sum_erase _ (fun k ↦ f' k a) hc_mem,
          ← Finset.add_sum_erase _ (fun k ↦ s.2 k a) hc_mem]
        have hrest : ∑ k ∈ (Finset.univ.erase e).erase c, f' k a =
            ∑ k ∈ (Finset.univ.erase e).erase c, s.2 k a :=
          Finset.sum_congr rfl fun k hk ↦ by
            have h1 : k ≠ c := (Finset.mem_erase.1 hk).1
            have h2 : k ≠ e := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
            simp [f', h1, h2]
        rw [hrest]
        simp only [f', ↓reduceIte, hce]
        ring
      rw [hsum_eq]; exact hopt.1.2.2.2.2 a
  -- Meanwhile `∑ k, f' k k ≥ ∑ k, s.2 k k + δ`, contradicting `hmax`.
  have hsum_gt : ∑ k : G.Edge, s.2 k k < ∑ k : G.Edge, f' k k := by
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨e, Finset.mem_univ e, ?_⟩
    · dsimp only [f']
      split_ifs with hke hkc
      · subst k
        simp only [circ, singleEdgeFlow_self, ofAssignment_apply,
          walkAssignment_eq_zero_of_notMem p δ he_not, sub_zero]
        linarith
      · subst k
        simp only [circ, singleEdgeFlow_of_ne _ hce, ofAssignment_apply, zero_sub,
          sub_neg_eq_add]
        have hnn : 0 ≤ walkAssignment p δ c.2.2 := walkAssignment_nonneg p hδ_pos.le c.1 c.2.1 c.2.2
        linarith
      · exact le_rfl
    · simp only [f', ↓reduceIte, circ, singleEdgeFlow_self, ofAssignment_apply,
        walkAssignment_eq_zero_of_notMem p δ he_not, sub_zero]
      linarith
  exact not_lt_of_ge (hmax (s.1, f') hopt') hsum_gt

/-! ### Corollary 4 (`th:saturated_edges`): Saturated edge on every alternative path -/

/-- **Corollary 4 (`th:saturated_edges`, Repair 1 — projected basic optimal solution,
`main.tex:1138-1155`)**: For every edge `e ∈ L` (`x*_e ∈ (0, α)`) and every simple alternative
`e.1`-`e.2.1` path `p` (`e ∉ p.arrows`, `f*_e(a) > 0` on `p`), `p` contains a saturated edge
`e''` with `x*_{e''} = 1`. -/
theorem exists_saturated_on_alt_path_of_projected_basic (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα1 : α < 1) {x : G.Edge → K}
    (hbasic : G.IsProjectedBasicLPOptimal α x)
    {f : G.Edge → G.Edge → K} (hf : G.LPFeasible α (x, f))
    {e : G.Edge} (he : e ∈ G.lowEdges α x) {p : ArrowWalk G.Hom e.1 e.2.1}
    (hp : p.IsPath) (he_not : e ∉ p.arrows) (hpos : ∀ a ∈ p.arrows, 0 < f e a) :
    ∃ a ∈ p.arrows, x a = 1 := by
  classical
  by_contra hno
  push Not at hno
  have hopt : G.IsLPOptimal α (x, f) := ⟨hf, fun s' hs' ↦ hbasic.2 s'.1 ⟨s'.2, hs'⟩⟩
  have htight := G.lpOptimal_cap_eq hopt
  have hcw_ex : ∃ c : G.Edge, 0 < f c e := by
    have hpos_sum : 0 < ∑ c : G.Edge, f c e := by
      rw [htight e]; exact mul_pos (mem_lowEdges.1 he).1 (G.ecap_pos e)
    by_contra hnone
    push Not at hnone
    have h0 : ∑ c : G.Edge, f c e = 0 :=
      Finset.sum_eq_zero fun c _ ↦ le_antisymm (hnone c) (hf.2.2.1 c e)
    linarith
  rcases hcw_ex with ⟨cw₀, hcw₀⟩
  let L₁ : Finset G.Edge := {e}
  have hL₁_sub : L₁ ⊆ G.lowEdges α x := Finset.singleton_subset_iff.2 he
  refine G.not_mem_extremePoints_projected_of_nonzero_perturbation hα1 hopt L₁ hL₁_sub
    (fun e' ↦ by
      have hEq : e'.1 = e := Finset.mem_singleton.1 e'.2
      exact @Quiver.Path.cast V ⟨G.Hom⟩ _ _ _ _
        (congrArg (fun z : G.Edge ↦ z.1) hEq.symm)
        (congrArg (fun z : G.Edge ↦ z.2.1) hEq.symm) p)
    (fun e' ↦ by rcases e' with ⟨b, hb⟩; have hEq := Finset.mem_singleton.1 hb; subst b; exact hp)
    (fun e' ↦ by
      rcases e' with ⟨b, hb⟩; have hEq := Finset.mem_singleton.1 hb; subst b; exact he_not)
    (fun e' ↦ by rcases e' with ⟨b, hb⟩; have hEq := Finset.mem_singleton.1 hb; subst b; exact hpos)
    (fun _ ↦ cw₀)
    (fun e' ↦ by
      rcases e' with ⟨b, hb⟩; have hEq := Finset.mem_singleton.1 hb; subst b; exact hcw₀)
    (fun _ ↦ 1)
    (fun a ha1 ↦ by
      refine Finset.sum_eq_zero fun e' _ ↦ ?_
      rcases e' with ⟨b, hb⟩
      have hEq := Finset.mem_singleton.1 hb; subst b
      have hnot : a ∉ p.arrows := fun haP ↦ hno a haP ha1
      simp [hnot])
    ⟨e, by
      have hmem : e ∈ L₁ := Finset.mem_singleton_self e
      simp only [hmem, ↓reduceDIte]
      have h0 : ∑ e' : L₁, (if e ∈ (by
          have hEq : e'.1 = e := Finset.mem_singleton.1 e'.2
          exact @Quiver.Path.cast V ⟨G.Hom⟩ _ _ _ _
            (congrArg (fun z : G.Edge ↦ z.1) hEq.symm)
            (congrArg (fun z : G.Edge ↦ z.2.1) hEq.symm) p :
            ArrowWalk G.Hom e'.1.1 e'.1.2.1).arrows then (1 : K) else 0) = 0 := by
        refine Finset.sum_eq_zero fun e' _ ↦ ?_
        rcases e' with ⟨b, hb⟩
        have hEq := Finset.mem_singleton.1 hb; subst b
        simp [he_not]
      rw [h0, sub_zero]; exact one_ne_zero⟩ hbasic.1

/-- **Corollary 4 (`th:saturated_edges`, Repair 2 — `(x, f)`-space basic optimal solution with
direct flow `f*_e(e) > 0`)**: every alternative path `p` for `e ∈ L` with `f*_e(e) > 0` contains a
saturated edge `a` with `x*_a = 1`. -/
theorem exists_saturated_on_alt_path_of_direct_basic (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα1 : α < 1) {s : G.LPState}
    (hbasic : G.IsBasicLPOptimal α s) {e : G.Edge} (he : e ∈ G.lowEdges α s.1)
    (hdir : 0 < s.2 e e) {p : ArrowWalk G.Hom e.1 e.2.1}
    (hp : p.IsPath) (he_not : e ∉ p.arrows) (hpos : ∀ a ∈ p.arrows, 0 < s.2 e a) :
    ∃ a ∈ p.arrows, s.1 a = 1 := by
  classical
  by_contra hno
  push Not at hno
  rcases hbasic with ⟨hopt, hext⟩
  have htight := G.lpOptimal_cap_eq hopt
  let circ : G.Edge → K := fun a ↦
    singleEdgeFlow e 1 a - G.ofAssignment (walkAssignment p 1) a
  have hcirc_cons : ∀ v, excessAt (G.toAssignment circ) v = 0 := by
    intro v
    have hsub : G.toAssignment circ =
        G.toAssignment (singleEdgeFlow e 1) -
          G.toAssignment (G.ofAssignment (walkAssignment p 1)) := rfl
    rw [hsub, excessAt_sub, G.flowConserves_singleEdgeFlow e 1 v,
      G.flowConserves_walkAssignment p 1 v, sub_self]
  let Δf : G.Edge → G.Edge → K := fun c a ↦ if c = e then circ a else 0
  let Δx : G.Edge → K := fun a ↦ circ a / G.ecap a
  have hΔx_zero : ∀ a, s.1 a = 0 → Δx a = 0 := by
    intro a ha0
    have hne : a ≠ e := fun h ↦ by subst a; linarith [(mem_lowEdges.1 he).1]
    have hnot : a ∉ p.arrows := fun haP ↦ by
      have hle : s.2 e a ≤ ∑ k : G.Edge, s.2 k a :=
        Finset.single_le_sum (fun k _ ↦ hopt.1.2.2.1 k a) (Finset.mem_univ e)
      linarith [hpos a haP, htight a, show s.1 a * G.ecap a = 0 by rw [ha0, zero_mul]]
    simp only [Δx, circ, singleEdgeFlow_of_ne _ hne, ofAssignment_apply]
    rw [walkAssignment_eq_zero_of_notMem p 1 hnot]
    simp
  have hΔx_one : ∀ a, s.1 a = 1 → Δx a = 0 := by
    intro a ha1
    have hne : a ≠ e := fun h ↦ by subst a; linarith [(mem_lowEdges.1 he).2]
    have hnot : a ∉ p.arrows := fun haP ↦ hno a haP ha1
    simp only [Δx, circ, singleEdgeFlow_of_ne _ hne, ofAssignment_apply]
    rw [walkAssignment_eq_zero_of_notMem p 1 hnot]
    simp
  let boundF : G.Edge → K := fun a ↦
    if a = e then s.2 e e / 2
    else if a ∈ p.arrows then s.2 e a / 2
    else 1
  let boundX : G.Edge → K := fun a ↦
    if 0 < s.1 a ∧ s.1 a < 1 then min (s.1 a) (1 - s.1 a) / (|Δx a| + 1) else 1
  let Sε : Finset K := insert 1 ((Finset.univ.image boundF) ∪ (Finset.univ.image boundX))
  have hSε_ne : Sε.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let ε : K := Sε.min' hSε_ne
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    rw [Finset.lt_min'_iff]
    intro y hy
    simp only [Sε, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hy
    rcases hy with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact zero_lt_one
    · dsimp [boundF]; split_ifs with h1 h2
      · linarith
      · linarith [hpos a h2]
      · exact zero_lt_one
    · dsimp [boundX]; split_ifs with h
      · exact div_pos (lt_min h.1 (sub_pos.2 h.2)) (by linarith [abs_nonneg (Δx a)])
      · exact zero_lt_one
  have hfeas_pm : ∀ (sgn : K), sgn = 1 ∨ sgn = -1 →
      G.LPFeasible α (s.1 + (sgn * ε) • Δx, s.2 + (sgn * ε) • Δf) := by
    intro sgn hsgn
    have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun c a ↦ ?_, fun c v ↦ ?_, fun a ↦ ?_⟩
    · change 0 ≤ s.1 a + (sgn * ε) * Δx a
      rcases eq_or_lt_of_le (hopt.1.1 a) with ha0 | ha0
      · rw [hΔx_zero a ha0.symm, mul_zero, add_zero]; exact hopt.1.1 a
      · rcases eq_or_lt_of_le (hopt.1.2.1 a) with ha1 | ha1
        · rw [hΔx_one a ha1, mul_zero, add_zero]; exact hopt.1.1 a
        · have hmem : boundX a ∈ Sε := Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
          have hle : ε ≤ min (s.1 a) (1 - s.1 a) / (|Δx a| + 1) := by
            simpa [boundX, ha0, ha1] using Finset.min'_le Sε _ hmem
          have hmul := (le_div_iff₀ (by linarith [abs_nonneg (Δx a)])).1 hle
          have hstep : |(sgn * ε) * Δx a| ≤ s.1 a := by
            rw [abs_mul, abs_mul, habs_sgn, one_mul, abs_of_pos hε_pos]
            exact (mul_le_mul_of_nonneg_left (by linarith) hε_pos.le).trans
              (hmul.trans (min_le_left _ _))
          linarith [neg_abs_le ((sgn * ε) * Δx a)]
    · change s.1 a + (sgn * ε) * Δx a ≤ 1
      rcases eq_or_lt_of_le (hopt.1.1 a) with ha0 | ha0
      · rw [hΔx_zero a ha0.symm, mul_zero, add_zero]; exact hopt.1.2.1 a
      · rcases eq_or_lt_of_le (hopt.1.2.1 a) with ha1 | ha1
        · rw [hΔx_one a ha1, mul_zero, add_zero]; exact hopt.1.2.1 a
        · have hmem : boundX a ∈ Sε := Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
          have hle : ε ≤ min (s.1 a) (1 - s.1 a) / (|Δx a| + 1) := by
            simpa [boundX, ha0, ha1] using Finset.min'_le Sε _ hmem
          have hmul := (le_div_iff₀ (by linarith [abs_nonneg (Δx a)])).1 hle
          have hstep : |(sgn * ε) * Δx a| ≤ 1 - s.1 a := by
            rw [abs_mul, abs_mul, habs_sgn, one_mul, abs_of_pos hε_pos]
            exact (mul_le_mul_of_nonneg_left (by linarith) hε_pos.le).trans
              (hmul.trans (min_le_right _ _))
          linarith [le_abs_self ((sgn * ε) * Δx a)]
    · change 0 ≤ s.2 c a + (sgn * ε) * Δf c a
      by_cases hce : c = e
      · subst c
        simp only [Δf, ↓reduceIte, circ, singleEdgeFlow_eq_ite, ofAssignment_apply]
        have hmem : boundF a ∈ Sε := Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
        have hle := Finset.min'_le Sε _ hmem
        by_cases hae : a = e
        · subst a
          rw [walkAssignment_eq_zero_of_notMem p 1 he_not]
          simp only [↓reduceIte, sub_zero, mul_one]
          have hle' : ε ≤ s.2 e e / 2 := by simpa [boundF] using hle
          rcases hsgn with rfl | rfl <;> linarith
        · by_cases hap : a ∈ p.arrows
          · rw [walkAssignment_eq_of_mem hp.nodup_arrows 1 hap]
            simp only [hae, ↓reduceIte, zero_sub]
            have hle' : ε ≤ s.2 e a / 2 := by simpa [boundF, hae, hap] using hle
            rcases hsgn with rfl | rfl <;> linarith
          · rw [walkAssignment_eq_zero_of_notMem p 1 hap]
            simp only [hae, ↓reduceIte, sub_self, mul_zero, add_zero]
            exact hopt.1.2.2.1 e a
      · simp [Δf, hce, hopt.1.2.2.1 c a]
    · dsimp only
      by_cases hce : c = e
      · subst c
        have hadd : G.toAssignment ((s.2 + (sgn * ε) • Δf) e) =
            G.toAssignment (s.2 e) +
              (G.toAssignment circ).map (AddMonoidHom.mulLeft (sgn * ε)) := by
          ext u w a; simp [Δf]
        rw [hadd, excessAt_add, ← map_excessAt, hcirc_cons v, map_zero, add_zero]
        exact hopt.1.2.2.2.1 e v
      · have hfn : (s.2 + (sgn * ε) • Δf) c = s.2 c := by ext a; simp [Δf, hce]
        rw [hfn]; exact hopt.1.2.2.2.1 c v
    · have hsum : ∑ c : G.Edge, (s.2 + (sgn * ε) • Δf) c a =
          (s.1 a + (sgn * ε) * Δx a) * G.ecap a := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, htight a]
        have h1 : ∑ c : G.Edge, Δf c a = circ a := by simp [Δf]
        rw [h1]
        have hne_a : G.ecap a ≠ 0 := (G.ecap_pos a).ne'
        dsimp [Δx]; field_simp [hne_a]
      exact le_of_eq hsum
  have hs₁ : (s.1 + ε • Δx, s.2 + ε • Δf) ∈ G.lpFeasibleSet α := by
    change G.LPFeasible α (s.1 + ε • Δx, s.2 + ε • Δf)
    simpa using hfeas_pm 1 (Or.inl rfl)
  have hs₂ : (s.1 - ε • Δx, s.2 - ε • Δf) ∈ G.lpFeasibleSet α := by
    change G.LPFeasible α (s.1 - ε • Δx, s.2 - ε • Δf)
    have h := hfeas_pm (-1) (Or.inr rfl)
    have heq : (s.1 + (-1 * ε) • Δx, s.2 + (-1 * ε) • Δf) = (s.1 - ε • Δx, s.2 - ε • Δf) := by
      ext a <;> simp [sub_eq_add_neg]
    rwa [heq] at h
  have hseg : s ∈ openSegment K (s.1 + ε • Δx, s.2 + ε • Δf) (s.1 - ε • Δx, s.2 - ε • Δf) := by
    refine ⟨(1 : K) / 2, (1 : K) / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext a
    · simp only [Prod.smul_fst, Prod.fst_add, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        smul_eq_mul]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        smul_eq_mul]; ring
  have hEq := ((mem_extremePoints.1 hext).2 _ hs₁ _ hs₂ hseg).1
  have h0 : ε * circ e = 0 := by
    have := congrFun (congrFun (congrArg Prod.snd hEq) e) e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Δf, ↓reduceIte] at this
    linarith
  have hcirc_e : circ e = 1 := by
    simp only [circ, singleEdgeFlow_self, ofAssignment_apply]
    rw [walkAssignment_eq_zero_of_notMem p 1 he_not, sub_zero]
  rw [hcirc_e, mul_one] at h0
  exact hε_pos.ne' h0

/-! ### Theorem 4 (`th:mcfs_approx`): `max(1/α, 2)`-Approximation Guarantee -/

/-- **Theorem 4 (core counting bound, `main.tex:1172-1218`)**: For any optimal LP solution `(x, f)`
with `|lowEdges α x| ≤ |saturatedEdges x|`, the rounded edge set `A = roundedEdges x` is a
feasible MMCFS solution and satisfies `|A| ≤ max (1 / α) 2 * |O|` for every feasible MMCFS
solution `O` (i.e., `≤ 2 * |O|` for `α ≥ 1/2` and `≤ (1 / α) * |O|` for `α < 1/2`). -/
theorem lp_rounding_approx_of_card_low_le (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα0 : 0 < α) (hα1 : α < 1)
    {s : G.LPState} (hopt : G.IsLPOptimal α s)
    (hlow_le : (G.lowEdges α s.1).card ≤ (G.saturatedEdges s.1).card) :
    G.IsMMCFSFeasible hα0.le (G.roundedEdges s.1 : Set G.Edge) ∧
      ∀ O : Finset G.Edge, G.IsMMCFSFeasible hα0.le (O : Set G.Edge) →
        ((G.roundedEdges s.1).card : K) ≤ max (1 / α) 2 * (O.card : K) := by
  classical
  have hA_feas : G.IsMMCFSFeasible hα0.le (G.roundedEdges s.1 : Set G.Edge) :=
    (G.isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le _).2 (G.isEdgeRoutableIn_roundedEdges hopt.1)
  refine ⟨hA_feas, fun O hO ↦ ?_⟩
  let A : Finset G.Edge := G.roundedEdges s.1
  let H : Finset G.Edge := G.saturatedEdges s.1
  let L : Finset G.Edge := G.lowEdges α s.1
  let M : Finset G.Edge := G.midEdges α s.1
  -- Partition `A = H ∪ M ∪ L` pairwise disjointly!
  have hHM : Disjoint H M := Finset.disjoint_left.2 fun e hH hM ↦
    ne_of_lt (mem_midEdges.1 hM).2 (mem_saturatedEdges.1 hH)
  have hHL : Disjoint H L := Finset.disjoint_left.2 fun e hH hL ↦
    ne_of_lt ((mem_lowEdges.1 hL).2.trans hα1) (mem_saturatedEdges.1 hH)
  have hML : Disjoint M L := Finset.disjoint_left.2 fun e hM hL ↦
    not_lt_of_ge (mem_midEdges.1 hM).1 (mem_lowEdges.1 hL).2
  have hpart : A = (H ∪ M) ∪ L := by
    ext e
    simp only [A, H, M, L, mem_roundedEdges, mem_saturatedEdges, mem_midEdges, mem_lowEdges,
      Finset.mem_union]
    constructor
    · intro hpos
      by_cases h1 : s.1 e = 1
      · exact Or.inl (Or.inl h1)
      · have hlt1 : s.1 e < 1 := lt_of_le_of_ne (hopt.1.2.1 e) h1
        by_cases hαe : α ≤ s.1 e
        · exact Or.inl (Or.inr ⟨hαe, hlt1⟩)
        · exact Or.inr ⟨hpos, not_le.1 hαe⟩
    · rintro ((h1 | ⟨hαe, _⟩) | ⟨hpos, _⟩)
      · linarith
      · exact lt_of_lt_of_le hα0 hαe
      · exact hpos
  have hcardA : (A.card : K) = (H.card : K) + (M.card : K) + (L.card : K) := by
    have hdisj1 : Disjoint (H ∪ M) L := Finset.disjoint_union_left.2 ⟨hHL, hML⟩
    have hnat : A.card = H.card + M.card + L.card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hHM]
    exact_mod_cast hnat
  have hL_le_H : (L.card : K) ≤ (H.card : K) := by exact_mod_cast hlow_le
  -- Lower bound `lpObj s.1 ≥ |H| + α * |M|`.
  have hobj_ge : (H.card : K) + α * (M.card : K) ≤ G.lpObj s.1 := by
    have h1 : (H.card : K) = ∑ e ∈ H, s.1 e := by
      trans ∑ _e ∈ H, (1 : K)
      · simp
      · exact Finset.sum_congr rfl fun e he ↦ (mem_saturatedEdges.1 he).symm
    have h2 : α * (M.card : K) ≤ ∑ e ∈ M, s.1 e := by
      calc α * (M.card : K) = ∑ _e ∈ M, α := by simp [mul_comm]
        _ ≤ ∑ e ∈ M, s.1 e := Finset.sum_le_sum fun e he ↦ (mem_midEdges.1 he).1
    calc (H.card : K) + α * (M.card : K)
        ≤ ∑ e ∈ H, s.1 e + ∑ e ∈ M, s.1 e := add_le_add (le_of_eq h1) h2
      _ = ∑ e ∈ H ∪ M, s.1 e := (Finset.sum_union hHM).symm
      _ ≤ ∑ e : G.Edge, s.1 e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun e _ _ ↦ hopt.1.1 e)
  -- Compare `lpObj s.1 ≤ |O|`.
  have hobj_le_O : G.lpObj s.1 ≤ (O.card : K) :=
    G.lpObj_le_card_of_isEdgeRoutableIn
      (fun x' ⟨f', hf'⟩ ↦ hopt.2 (x', f') hf')
      ((G.isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le (O : Set G.Edge)).1 hO)
  -- Algebra: `|A| ≤ 2 * |H| + |M| ≤ max (1/α) 2 * (|H| + α * |M|) ≤ max (1/α) 2 * |O|`.
  have h2_le : (2 : K) ≤ max (1 / α) 2 := le_max_right _ _
  have hinv_le : 1 / α ≤ max (1 / α) 2 := le_max_left _ _
  have hα_mul : (1 : K) ≤ max (1 / α) 2 * α := by
    have h1 := mul_le_mul_of_nonneg_right hinv_le hα0.le
    rw [one_div_mul_cancel hα0.ne'] at h1
    exact h1
  have hH_nn : (0 : K) ≤ (H.card : K) := Nat.cast_nonneg _
  have hM_nn : (0 : K) ≤ (M.card : K) := Nat.cast_nonneg _
  have hmax_nn : (0 : K) ≤ max (1 / α) 2 := le_trans (by norm_num) h2_le
  calc (A.card : K) = (H.card : K) + (M.card : K) + (L.card : K) := hcardA
    _ ≤ 2 * (H.card : K) + 1 * (M.card : K) := by linarith
    _ ≤ max (1 / α) 2 * (H.card : K) + (max (1 / α) 2 * α) * (M.card : K) :=
        add_le_add (mul_le_mul_of_nonneg_right h2_le hH_nn)
          (mul_le_mul_of_nonneg_right hα_mul hM_nn)
    _ = max (1 / α) 2 * ((H.card : K) + α * (M.card : K)) := by ring
    _ ≤ max (1 / α) 2 * G.lpObj s.1 := mul_le_mul_of_nonneg_left hobj_ge hmax_nn
    _ ≤ max (1 / α) 2 * (O.card : K) := mul_le_mul_of_nonneg_left hobj_le_O hmax_nn

/-- **Theorem 4 (`th:mcfs_approx`, Repair 1 — projected basic optimal solution,
`main.tex:1172-1218`)**: For any optimal extreme point `x*` of the projected polytope $P_x$,
`A = {e | x*_e > 0}` is a feasible `max(1/α, 2)`-approximation for MMCFS (a `2`-approximation when
`α ≥ 1/2` and a `(1/α)`-approximation when `α < 1/2`). -/
theorem lp_rounding_approx_of_projected_basic (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα0 : 0 < α) (hα1 : α < 1)
    {x : G.Edge → K} (hbasic : G.IsProjectedBasicLPOptimal α x) :
    G.IsMMCFSFeasible hα0.le (G.roundedEdges x : Set G.Edge) ∧
      ∀ O : Finset G.Edge, G.IsMMCFSFeasible hα0.le (O : Set G.Edge) →
        ((G.roundedEdges x).card : K) ≤ max (1 / α) 2 * (O.card : K) := by
  obtain ⟨f, hf⟩ := extremePoints_subset hbasic.1
  have hopt : G.IsLPOptimal α (x, f) := ⟨hf, fun s' hs' ↦ hbasic.2 s'.1 ⟨s'.2, hs'⟩⟩
  exact G.lp_rounding_approx_of_card_low_le hα0 hα1 hopt
    (G.card_low_le_card_saturated_of_projected_basic hα1 hbasic)

/-- **Theorem 4 (`th:mcfs_approx`, Repair 2 — `(x, f)`-space basic optimal solution with direct
flow on low edges)**: For any basic optimal solution `(x*, f*)` of LP (1) with `f*_e(e) > 0` on
all low edges `e ∈ L`, `A = {e | x*_e > 0}` is a feasible `max(1/α, 2)`-approximation for MMCFS.
-/
theorem lp_rounding_approx_of_direct_basic (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα0 : 0 < α) (hα1 : α < 1)
    {s : G.LPState} (hbasic : G.IsBasicLPOptimal α s)
    (hdir : ∀ e ∈ G.lowEdges α s.1, 0 < s.2 e e) :
    G.IsMMCFSFeasible hα0.le (G.roundedEdges s.1 : Set G.Edge) ∧
      ∀ O : Finset G.Edge, G.IsMMCFSFeasible hα0.le (O : Set G.Edge) →
        ((G.roundedEdges s.1).card : K) ≤ max (1 / α) 2 * (O.card : K) :=
  G.lp_rounding_approx_of_card_low_le hα0 hα1 hbasic.1
    (G.card_low_le_card_saturated_of_direct_basic hα1 hbasic hdir)

end CapacitatedDigraph

end Papers.arxiv_2504_16744
