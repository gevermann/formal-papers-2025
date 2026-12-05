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
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Bi-Criteria Rounding Bounds and Refutation of Theorem 3 (`thm:VC2`)

This module formalizes Section 3 (`main.tex:360-396`) and analyzes Theorem 3 (`thm:VC2`,
`main.tex:158-165`) of Rajni Dabas, Samir Khuller, and Emilie Rivkin, *Weighted Partition Vertex
and Edge Cover* (`arXiv:2508.13055`).

## Mathematical findings

Theorem 3 (`thm:VC2`, `main.tex:158-165`) claims that for any fixed `ε > 0`, there is a
polynomial-time algorithm returning `S ⊆ V` with `w(S) ≤ (1 / ε) · OPT_LP` and
`coveredProfit(S, g) ≥ (1 - 2ε) · ρ_g` for every group `g`, where `OPT_LP` is the optimal value
of the natural LP relaxation (`main.tex:202-208`).

For every `0 < ε < 1/2`, this claim is **false** even non-algorithmically (no subset `S ⊆ V`
exists at all satisfying both bounds simultaneously) on the unweighted star graph `K_{1, d}`
(with `w ≡ 1`, `p ≡ 1`, `ω = 1`, `ρ_1 = 1 > 0`) for any `d > 1 / ε`, where `OPT_LP = 1 / d`:
any nonempty subset `S` has weight `≥ 1 > (1 / ε) · (1 / d)`, while `S = ∅` covers profit
`0 < 1 - 2ε`. The same refutation extends to every `ω ≥ 1` via `ω` disjoint copies of `K_{1, d}`.
Moreover, even on zero-integrality-gap instances (`k` disjoint edges with `OPT_LP = OPT_IP = 1`),
the threshold-rounding algorithm of Section 3 produces `S = ∅` whenever `k > 1 / (2ε)`.

In the proof text (`main.tex:387`), the inequality
`∑_{e ∈ C_g^out} p(e) ≤ ∑_{e ∈ C_g^out} p(e) · (x*_e / (2ε)) ≤ 2ε ρ_g` is reversed because
`x*_e < 2ε` makes `x*_e / (2ε) < 1`. The valid coverage bound yielded by threshold rounding is
`coveredProfit(V_r, g) ≥ ρ_g - 2ε · totalGroupProfit(g)`, which recovers `(1 - 2ε) ρ_g` in the
full-coverage special case `ρ_g = totalGroupProfit(g)`.

## Main definitions

* `Papers.arxiv_2508_13055.thresholdRound`: Section 3 threshold rounding `V_r = {v | y_v ≥ ε}`.
* `Papers.arxiv_2508_13055.starGraph`, `Papers.arxiv_2508_13055.starInstance`: connected
  unweighted star `K_{1, d}` refutation family (`ω = 1`).
* `Papers.arxiv_2508_13055.multiStarGraph`, `Papers.arxiv_2508_13055.multiStarInstance`:
  `ω`-group disjoint-star refutation family (`ω ≥ 1`).
* `Papers.arxiv_2508_13055.matchingInstance`: `k`-edge matching instance with
  `OPT_LP = OPT_IP = 1` refuting Section 3's threshold rounding directly.

## Main results

* `Papers.arxiv_2508_13055.thresholdRound_weight_le`: valid cost bound (`main.tex:375`).
* `Papers.arxiv_2508_13055.thresholdRound_coveredProfit_ge`: valid repaired coverage bound.
* `Papers.arxiv_2508_13055.theorem_VC2_refutation_connected`: disproof of `thm:VC2` on a
  connected unit-weight, unit-profit graph for every `ε ∈ (0, 1/2)`.
* `Papers.arxiv_2508_13055.theorem_VC2_refutation`: disproof of `thm:VC2` for every `ω ≥ 1`
  and every `ε ∈ (0, 1/2)`.
* `Papers.arxiv_2508_13055.theorem_VC2_threshold_rounding_refutation`: disproof of Section 3's
  threshold rounding on zero-integrality-gap instances (`OPT_LP = OPT_IP = 1`).
* `Papers.arxiv_2508_13055.theorem_VC2_standing_nonvacuity`: standing-hypothesis non-vacuity
  witness for the refutation family.
-/

public section

namespace Papers.arxiv_2508_13055

/-! ### 1. Section 3 Threshold Rounding and Valid Bounds -/

section ThresholdRounding

variable {V : Type*} {ω : ℕ} [Fintype V]

/-- Section 3 threshold rounding (`main.tex:368-370`): select `S = V_r = {v ∈ V | y_v ≥ ε}`. -/
noncomputable def thresholdRound (y : V → ℝ) (ε : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ ε ≤ y v)

/-- Membership characterization for `thresholdRound`. -/
theorem mem_thresholdRound {y : V → ℝ} {ε : ℝ} {v : V} :
    v ∈ thresholdRound y ε ↔ ε ≤ y v := by
  classical
  simp [thresholdRound]

/-- Valid vertex-weight bound for Section 3 threshold rounding (`main.tex:375`):
`∑_{v ∈ V_r} w(v) ≤ (1 / ε) · ∑_{v ∈ V} w(v) y_v`. -/
theorem thresholdRound_weight_le (inst : WPPVCInstance V ω) {y : V → ℝ}
    (hy : ∀ v, 0 ≤ y v) {ε : ℝ} (hε : 0 < ε) :
    inst.vertexWeight (thresholdRound y ε) ≤ (1 / ε) * inst.lpCost y := by
  rw [WPPVCInstance.vertexWeight_eq_sum, WPPVCInstance.lpCost_eq_sum, Finset.mul_sum]
  have hle : ∑ v ∈ thresholdRound y ε, inst.w v ≤
      ∑ v ∈ thresholdRound y ε, (1 / ε) * (inst.w v * y v) := by
    apply Finset.sum_le_sum
    intro v hv
    rw [mem_thresholdRound] at hv
    have h1 : 1 ≤ (1 / ε) * y v := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hε]
      linarith
    have hw := inst.w_nonneg v
    nlinarith
  have hsub : ∑ v ∈ thresholdRound y ε, (1 / ε) * (inst.w v * y v) ≤
      ∑ v : V, (1 / ε) * (inst.w v * y v) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro v _ _
    exact mul_nonneg (one_div_nonneg.2 hε.le) (mul_nonneg (inst.w_nonneg v) (hy v))
  exact hle.trans hsub

/-- Valid repaired coverage guarantee for Section 3 threshold rounding:
for every group `g`, `coveredProfit(V_r, g) ≥ ρ_g - 2ε · totalGroupProfit(g)`. -/
theorem thresholdRound_coveredProfit_ge (inst : WPPVCInstance V ω)
    {x : Sym2 V → ℝ} {y : V → ℝ} (hxy : inst.IsLPFeasible x y) {ε : ℝ} (hε : 0 < ε) (g : Fin ω) :
    inst.ρ g - 2 * ε * inst.totalGroupProfit g ≤ inst.coveredProfit (thresholdRound y ε) g := by
  classical
  let S := thresholdRound y ε
  let Ccov := (inst.groupEdges g).filter (WPPVCInstance.edgeCoveredBy S)
  let Cout := (inst.groupEdges g).filter (fun e ↦ ¬ WPPVCInstance.edgeCoveredBy S e)
  have hpart : ∑ e ∈ inst.groupEdges g, inst.p e * x e =
      (∑ e ∈ Ccov, inst.p e * x e) + ∑ e ∈ Cout, inst.p e * x e :=
    (Finset.sum_filter_add_sum_filter_not (inst.groupEdges g)
      (WPPVCInstance.edgeCoveredBy S) (fun e ↦ inst.p e * x e)).symm
  have hcov : ∑ e ∈ Ccov, inst.p e * x e ≤ inst.coveredProfit S g := by
    rw [WPPVCInstance.coveredProfit_eq_sum]
    apply Finset.sum_le_sum
    intro e he
    have heE : e ∈ inst.G.edgeSet := (inst.mem_groupEdges.1 (Finset.mem_filter.1 he).1).1
    have hx1 : x e ≤ 1 := hxy.x_le_one e heE
    have hp : 0 ≤ inst.p e := inst.p_nonneg e
    nlinarith
  have hout : ∑ e ∈ Cout, inst.p e * x e ≤ 2 * ε * ∑ e ∈ Cout, inst.p e := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    have he1 := Finset.mem_filter.1 he
    have heG : e ∈ inst.G.edgeSet := (inst.mem_groupEdges.1 he1.1).1
    have hnotcov : ¬ WPPVCInstance.edgeCoveredBy S e := he1.2
    induction e using Sym2.inductionOn with
    | hf u v =>
      have hadj : inst.G.Adj u v := inst.G.mem_edgeSet.1 heG
      rw [WPPVCInstance.edgeCoveredBy_sym2_iff] at hnotcov
      push Not at hnotcov
      have hu : y u < ε := lt_of_not_ge (fun h ↦ hnotcov.1 (mem_thresholdRound.2 h))
      have hv : y v < ε := lt_of_not_ge (fun h ↦ hnotcov.2 (mem_thresholdRound.2 h))
      have hx : x s(u, v) ≤ 2 * ε := by
        have := hxy.edge_le u v hadj
        linarith
      have hp : 0 ≤ inst.p s(u, v) := inst.p_nonneg s(u, v)
      nlinarith
  have hout_tot : ∑ e ∈ Cout, inst.p e ≤ inst.totalGroupProfit g := by
    rw [WPPVCInstance.totalGroupProfit_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ ↦
      inst.p_nonneg e
  have hρ := hxy.group_cov g
  have h2ε : 0 ≤ 2 * ε := by linarith
  have hout_bound : 2 * ε * ∑ e ∈ Cout, inst.p e ≤ 2 * ε * inst.totalGroupProfit g :=
    mul_le_mul_of_nonneg_left hout_tot h2ε
  linarith

/-- In the full-coverage special case `ρ_g = totalGroupProfit g`, Section 3 threshold rounding
achieves `(1 - 2ε) · ρ_g` coverage. -/
theorem thresholdRound_full_cover_approx (inst : WPPVCInstance V ω)
    {x : Sym2 V → ℝ} {y : V → ℝ} (hxy : inst.IsLPFeasible x y) {ε : ℝ} (hε : 0 < ε)
    (g : Fin ω) (hfull : inst.ρ g = inst.totalGroupProfit g) :
    (1 - 2 * ε) * inst.ρ g ≤ inst.coveredProfit (thresholdRound y ε) g := by
  have h := thresholdRound_coveredProfit_ge inst hxy hε g
  rw [← hfull] at h
  linarith

end ThresholdRounding

/-! ### 2. Connected Star Refutation Family (`ω = 1`) -/

/-- The star graph `K_{1, d}` on `Fin (d + 1)` with center `0` and `d` leaves `1, …, d`. -/
def starGraph (d : ℕ) : SimpleGraph (Fin (d + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- The star graph `K_{1, d}` is connected for every `d : ℕ`. -/
theorem starGraph_connected (d : ℕ) : (starGraph d).Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin (d + 1), (starGraph d).Reachable 0 w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hw⟩)
  exact (h0 u).symm.trans (h0 v)

/-- Unweighted, unit-profit WP-PVC instance on the connected star `K_{1, d}` with `ω = 1` and
threshold `ρ_0 = 1`. -/
def starInstance (d : ℕ) : WPPVCInstance (Fin (d + 1)) 1 where
  G := starGraph d
  w := fun _ ↦ 1
  w_nonneg := fun _ ↦ zero_le_one
  p := fun _ ↦ 1
  p_nonneg := fun _ ↦ zero_le_one
  group := fun _ ↦ 0
  ρ := fun _ ↦ 1
  ρ_nonneg := fun _ ↦ zero_le_one

private theorem starInstance_groupEdges_eq (d : ℕ) :
    (starInstance d).groupEdges 0 =
      (Finset.univ.erase (0 : Fin (d + 1))).image (fun i ↦ s((0 : Fin (d + 1)), i)) := by
  ext e
  rw [WPPVCInstance.mem_groupEdges]
  simp only [starInstance, and_true, Finset.mem_image, Finset.mem_erase, Finset.mem_univ]
  induction e using Sym2.inductionOn with
  | hf u v =>
    simp only [SimpleGraph.mem_edgeSet, starGraph]
    constructor
    · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
      · exact ⟨v, hv, rfl⟩
      · exact ⟨u, hu, Sym2.eq_swap⟩
    · rintro ⟨i, hi, heq⟩
      rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, hi⟩
      · exact Or.inr ⟨rfl, hi⟩

private theorem starGraph_edge_inj (d : ℕ) :
    Set.InjOn (fun i : Fin (d + 1) ↦ s((0 : Fin (d + 1)), i))
      ((Finset.univ.erase (0 : Fin (d + 1))) : Set (Fin (d + 1))) := by
  intro i hi j hj heq
  simp only [Finset.mem_coe, Finset.mem_erase] at hi hj
  rcases Sym2.eq_iff.1 heq with ⟨_, hij⟩ | ⟨h0j, _⟩
  · exact hij
  · exact (hj.1 h0j.symm).elim

private theorem card_erase_zero_fin (d : ℕ) :
    (Finset.univ.erase (0 : Fin (d + 1))).card = d := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  omega

/-- Picking the center vertex `{0}` is a feasible cover of `starInstance d` for every `d ≥ 1`. -/
theorem starInstance_isFeasibleCover_center {d : ℕ} (hd : 1 ≤ d) :
    (starInstance d).IsFeasibleCover {0} := by
  rw [WPPVCInstance.isFeasibleCover_iff]
  intro g
  obtain rfl : g = 0 := Subsingleton.elim g 0
  have hall : ∀ e ∈ (starInstance d).groupEdges 0, WPPVCInstance.edgeCoveredBy {0} e := by
    intro e he
    rw [starInstance_groupEdges_eq] at he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    exact (WPPVCInstance.edgeCoveredBy_sym2_iff _ _ _).2 (Or.inl (Finset.mem_singleton_self 0))
  rw [WPPVCInstance.coveredProfit_eq_totalGroupProfit_of_forall_covered _ hall,
    WPPVCInstance.totalGroupProfit_eq_sum, starInstance_groupEdges_eq]
  simp only [starInstance, Finset.sum_const, Finset.card_image_of_injOn (starGraph_edge_inj d),
    card_erase_zero_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast hd

/-- Exact natural LP optimum of `starInstance d`: `OPT_LP = 1 / d` for every `d ≥ 1`. -/
theorem starInstance_optLP_eq {d : ℕ} (hd : 1 ≤ d) :
    (starInstance d).optLP = 1 / (d : ℝ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hle : (starInstance d).optLP ≤ 1 / (d : ℝ) := by
    let x : Sym2 (Fin (d + 1)) → ℝ := fun _ ↦ 1 / (d : ℝ)
    let y : Fin (d + 1) → ℝ := fun v ↦ if v = 0 then 1 / (d : ℝ) else 0
    have hxy : (starInstance d).IsLPFeasible x y := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro g
        obtain rfl : g = 0 := Subsingleton.elim g 0
        rw [starInstance_groupEdges_eq]
        simp only [starInstance, one_mul, x, Finset.sum_const,
          Finset.card_image_of_injOn (starGraph_edge_inj d), card_erase_zero_fin, nsmul_eq_mul]
        field_simp
        rfl
      · intro u v hadj
        rcases hadj with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
        · simp [x, y, hv]
        · simp [x, y, hu]
      · intro _ _; positivity
      · intro _ _
        rw [div_le_one hdpos]
        exact_mod_cast hd
      · intro v
        dsimp only [y]
        split_ifs <;> positivity
      · intro v
        dsimp only [y]
        split_ifs
        · rw [div_le_one hdpos]
          exact_mod_cast hd
        · exact zero_le_one
    have hcost : (starInstance d).lpCost y = 1 / (d : ℝ) := by
      rw [WPPVCInstance.lpCost_eq_sum]
      simp [starInstance, y]
    rw [← hcost]
    exact (starInstance d).optLP_le_lpCost hxy
  have hge : 1 / (d : ℝ) ≤ (starInstance d).optLP := by
    apply (starInstance d).le_optLP
    · exact ⟨_, _, (starInstance d).isLPFeasible_indicator (starInstance_isFeasibleCover_center hd)⟩
    · intro x y hxy
      have hcov := hxy.group_cov 0
      rw [starInstance_groupEdges_eq] at hcov
      simp only [starInstance, one_mul] at hcov
      rw [Finset.sum_image (fun i hi j hj h ↦ starGraph_edge_inj d hi hj h)] at hcov
      have hsum_le : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), x s(0, i) ≤
          ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (y 0 + y i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
        exact hxy.edge_le 0 i (Or.inl ⟨rfl, hi0⟩)
      have hsplit : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (y 0 + y i) =
          (d : ℝ) * y 0 + ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), y i := by
        rw [Finset.sum_add_distrib, Finset.sum_const, card_erase_zero_fin, nsmul_eq_mul]
      have hleaves_le : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), y i ≤
          (d : ℝ) * ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), y i := by
        have hnonneg : 0 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), y i :=
          Finset.sum_nonneg fun i _ ↦ hxy.y_nonneg i
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      have hcost_eq : (starInstance d).lpCost y =
          y 0 + ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), y i := by
        rw [WPPVCInstance.lpCost_eq_sum]
        simp only [starInstance, one_mul]
        rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ 0)]
      have hd_mul : 1 ≤ (d : ℝ) * (starInstance d).lpCost y := by
        rw [hcost_eq, mul_add]
        linarith
      rw [div_le_iff₀ hdpos]
      linarith
  exact le_antisymm hle hge

/-- **Refutation of Theorem 3 (`thm:VC2`, `main.tex:158-165`) on a connected unweighted graph**:
for every `ε ∈ (0, 1 / 2)`, there exists a connected unit-weight, unit-profit WP-PVC instance
`starInstance d` with `ω = 1`, `ρ_0 = 1 > 0`, and a feasible integral cover, such that **no**
subset `S ⊆ V` (algorithmic or not) satisfies both `w(S) ≤ (1 / ε) · OPT_LP` and
`coveredProfit(S, 0) ≥ (1 - 2ε) · ρ_0`. -/
theorem theorem_VC2_refutation_connected {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (d : ℕ) (_ : 2 ≤ d),
      (starInstance d).G.Connected ∧
      (∀ v, 0 < (starInstance d).w v) ∧
      (∀ e, 0 < (starInstance d).p e) ∧
      (∀ g, 0 < (starInstance d).ρ g) ∧
      (∃ S, (starInstance d).IsFeasibleCover S) ∧
      (starInstance d).optLP = 1 / (d : ℝ) ∧
      ¬ ∃ S : Finset (Fin (d + 1)),
        (starInstance d).vertexWeight S ≤ (1 / ε) * (starInstance d).optLP ∧
        ∀ g, (1 - 2 * ε) * (starInstance d).ρ g ≤ (starInstance d).coveredProfit S g := by
  let d : ℕ := Nat.floor (1 / ε) + 1
  have h2lt : (2 : ℝ) < 1 / ε := by
    rw [lt_div_iff₀ hε0]
    linarith
  have hd_gt : 1 / ε < (d : ℝ) := by
    have := Nat.lt_floor_add_one (1 / ε)
    simpa [d] using this
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) < (d : ℝ) := h2lt.trans hd_gt
    exact_mod_cast this.le
  have hd : 1 ≤ d := by omega
  refine ⟨d, hd2, starGraph_connected d, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ ↦ zero_lt_one, ⟨{0}, starInstance_isFeasibleCover_center hd⟩,
    starInstance_optLP_eq hd, ?_⟩
  rintro ⟨S, hcost, hcov⟩
  rw [starInstance_optLP_eq hd] at hcost
  by_cases hS : S = ∅
  · subst hS
    have hc := hcov 0
    simp only [WPPVCInstance.coveredProfit_empty, starInstance, mul_one] at hc
    linarith
  · have hScard : (1 : ℝ) ≤ (S.card : ℝ) := by
      have : 1 ≤ S.card := Finset.one_le_card.2 (Finset.nonempty_iff_ne_empty.2 hS)
      exact_mod_cast this
    have hweight : (starInstance d).vertexWeight S = (S.card : ℝ) := by
      rw [WPPVCInstance.vertexWeight_eq_sum]
      simp [starInstance]
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hlt : (1 / ε) * (1 / (d : ℝ)) < 1 := by
      rw [mul_one_div, div_lt_one hdpos]
      exact hd_gt
    linarith

/-! ### 3. Multi-Group Star Refutation Family (`ω ≥ 1`) -/

/-- Disjoint union of `ω` copies of the star graph `K_{1, d}` on `Fin ω × Fin (d + 1)`. -/
def multiStarGraph (ω d : ℕ) : SimpleGraph (Fin ω × Fin (d + 1)) where
  Adj u v := u.1 = v.1 ∧ (starGraph d).Adj u.2 v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ (starGraph d).loopless.irrefl x.2 h.2⟩

/-- Unweighted, unit-profit WP-PVC instance with `ω` disjoint star groups `K_{1, d}`, each with
threshold `ρ_g = 1`. -/
def multiStarInstance (ω d : ℕ) : WPPVCInstance (Fin ω × Fin (d + 1)) ω where
  G := multiStarGraph ω d
  w := fun _ ↦ 1
  w_nonneg := fun _ ↦ zero_le_one
  p := fun _ ↦ 1
  p_nonneg := fun _ ↦ zero_le_one
  group := fun e ↦ e.lift ⟨fun u v ↦ min u.1 v.1, fun _ _ ↦ min_comm _ _⟩
  ρ := fun _ ↦ 1
  ρ_nonneg := fun _ ↦ zero_le_one

private theorem multiStarInstance_groupEdges_eq (ω d : ℕ) (g : Fin ω) :
    (multiStarInstance ω d).groupEdges g =
      (Finset.univ.erase (0 : Fin (d + 1))).image
        (fun i ↦ s((g, (0 : Fin (d + 1))), (g, i))) := by
  ext e
  rw [WPPVCInstance.mem_groupEdges]
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  induction e using Sym2.inductionOn with
  | hf x y =>
    rcases x with ⟨g1, u⟩
    rcases y with ⟨g2, v⟩
    simp only [SimpleGraph.mem_edgeSet, multiStarInstance, multiStarGraph, starGraph, Sym2.lift_mk]
    constructor
    · rintro ⟨⟨hg, (⟨rfl, hv⟩ | ⟨rfl, hu⟩)⟩, hmin⟩
      · subst hg
        simp only [min_self] at hmin
        subst hmin
        exact ⟨v, hv, rfl⟩
      · subst hg
        simp only [min_self] at hmin
        subst hmin
        exact ⟨u, hu, Sym2.eq_swap⟩
    · rintro ⟨i, hi, heq⟩
      rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; cases h2
        exact ⟨⟨rfl, Or.inl ⟨rfl, hi⟩⟩, min_self g⟩
      · cases h1; cases h2
        exact ⟨⟨rfl, Or.inr ⟨rfl, hi⟩⟩, min_self g⟩

private theorem multiStar_edge_inj (ω d : ℕ) (g : Fin ω) :
    Set.InjOn (fun i : Fin (d + 1) ↦ s((g, (0 : Fin (d + 1))), (g, i)))
      ((Finset.univ.erase (0 : Fin (d + 1))) : Set (Fin (d + 1))) := by
  intro i hi j hj heq
  simp only [Finset.mem_coe, Finset.mem_erase] at hi hj
  rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact congrArg Prod.snd h2
  · exact (hj.1 (congrArg Prod.snd h1).symm).elim

/-- Picking all `ω` star centers is a feasible cover of `multiStarInstance ω d` for `d ≥ 1`. -/
theorem multiStarInstance_isFeasibleCover_centers {ω d : ℕ} (hd : 1 ≤ d) :
    (multiStarInstance ω d).IsFeasibleCover
      (Finset.univ.image (fun g : Fin ω ↦ (g, (0 : Fin (d + 1))))) := by
  rw [WPPVCInstance.isFeasibleCover_iff]
  intro g
  have hall : ∀ e ∈ (multiStarInstance ω d).groupEdges g,
      WPPVCInstance.edgeCoveredBy
        (Finset.univ.image (fun g' : Fin ω ↦ (g', (0 : Fin (d + 1))))) e := by
    intro e he
    rw [multiStarInstance_groupEdges_eq] at he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    exact (WPPVCInstance.edgeCoveredBy_sym2_iff _ _ _).2
      (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ g)))
  rw [WPPVCInstance.coveredProfit_eq_totalGroupProfit_of_forall_covered _ hall,
    WPPVCInstance.totalGroupProfit_eq_sum, multiStarInstance_groupEdges_eq]
  simp only [multiStarInstance, Finset.sum_const,
    Finset.card_image_of_injOn (multiStar_edge_inj ω d g), card_erase_zero_fin,
    nsmul_eq_mul, mul_one]
  exact_mod_cast hd

/-- Exact natural LP optimum of `multiStarInstance ω d`: `OPT_LP = ω / d` for `d ≥ 1`. -/
theorem multiStarInstance_optLP_eq {ω d : ℕ} (hd : 1 ≤ d) :
    (multiStarInstance ω d).optLP = (ω : ℝ) / (d : ℝ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hle : (multiStarInstance ω d).optLP ≤ (ω : ℝ) / (d : ℝ) := by
    let x : Sym2 (Fin ω × Fin (d + 1)) → ℝ := fun _ ↦ 1 / (d : ℝ)
    let y : Fin ω × Fin (d + 1) → ℝ := fun v ↦ if v.2 = 0 then 1 / (d : ℝ) else 0
    have hxy : (multiStarInstance ω d).IsLPFeasible x y := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro g
        rw [multiStarInstance_groupEdges_eq]
        simp only [multiStarInstance, one_mul, x, Finset.sum_const,
          Finset.card_image_of_injOn (multiStar_edge_inj ω d g), card_erase_zero_fin,
          nsmul_eq_mul]
        field_simp
        rfl
      · intro u v ⟨_, hadj⟩
        rcases hadj with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · simp [x, y, hu, hv]
        · simp [x, y, hu, hv]
      · intro _ _; positivity
      · intro _ _
        rw [div_le_one hdpos]
        exact_mod_cast hd
      · intro v
        dsimp only [y]
        split_ifs <;> positivity
      · intro v
        dsimp only [y]
        split_ifs
        · rw [div_le_one hdpos]
          exact_mod_cast hd
        · exact zero_le_one
    have hcost : (multiStarInstance ω d).lpCost y = (ω : ℝ) / (d : ℝ) := by
      rw [WPPVCInstance.lpCost_eq_sum]
      simp only [multiStarInstance, one_mul, Fintype.sum_prod_type]
      have hinner : ∀ g : Fin ω, ∑ i : Fin (d + 1), y (g, i) = 1 / (d : ℝ) := fun g ↦ by
        simp [y]
      simp_rw [hinner]
      simp [div_eq_mul_inv]
    rw [← hcost]
    exact (multiStarInstance ω d).optLP_le_lpCost hxy
  have hge : (ω : ℝ) / (d : ℝ) ≤ (multiStarInstance ω d).optLP := by
    apply (multiStarInstance ω d).le_optLP
    · exact ⟨_, _,
        (multiStarInstance ω d).isLPFeasible_indicator
          (multiStarInstance_isFeasibleCover_centers hd)⟩
    · intro x y hxy
      have hper : ∀ g : Fin ω, 1 / (d : ℝ) ≤ ∑ i : Fin (d + 1), y (g, i) := fun g ↦ by
        have hcov := hxy.group_cov g
        rw [multiStarInstance_groupEdges_eq] at hcov
        simp only [multiStarInstance, one_mul] at hcov
        rw [Finset.sum_image (fun i hi j hj h ↦ multiStar_edge_inj ω d g hi hj h)] at hcov
        have hsum_le : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), x s((g, 0), (g, i)) ≤
            ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (y (g, 0) + y (g, i)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
          exact hxy.edge_le (g, 0) (g, i) ⟨rfl, Or.inl ⟨rfl, hi0⟩⟩
        have hsplit : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (y (g, 0) + y (g, i)) =
            (d : ℝ) * y (g, 0) + ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), y (g, i) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, card_erase_zero_fin, nsmul_eq_mul]
        have hleaves : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), y (g, i) ≤
            (d : ℝ) * ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), y (g, i) := by
          have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), y (g, i) :=
            Finset.sum_nonneg fun i _ ↦ hxy.y_nonneg (g, i)
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
        have htot : ∑ i : Fin (d + 1), y (g, i) =
            y (g, 0) + ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), y (g, i) :=
          (Finset.add_sum_erase Finset.univ (fun i ↦ y (g, i)) (Finset.mem_univ 0)).symm
        rw [div_le_iff₀ hdpos, htot, add_mul]
        linarith
      have hsum : ∑ _g : Fin ω, (1 / (d : ℝ)) ≤
          ∑ g : Fin ω, ∑ i : Fin (d + 1), y (g, i) :=
        Finset.sum_le_sum fun g _ ↦ hper g
      have hlhs : ∑ _g : Fin ω, (1 / (d : ℝ)) = (ω : ℝ) / (d : ℝ) := by
        simp [div_eq_mul_inv]
      have hrhs : (multiStarInstance ω d).lpCost y =
          ∑ g : Fin ω, ∑ i : Fin (d + 1), y (g, i) := by
        rw [WPPVCInstance.lpCost_eq_sum]
        simp [multiStarInstance, Fintype.sum_prod_type]
      linarith
  exact le_antisymm hle hge

/-- **General refutation of Theorem 3 (`thm:VC2`, `main.tex:158-165`) for every `ω ≥ 1` and
`ε ∈ (0, 1 / 2)`**: there exists an unweighted, unit-profit WP-PVC instance with `ω` nonempty
edge groups, strictly positive thresholds `ρ_g = 1`, and an integral feasible cover, such that
**no** subset `S ⊆ V` satisfies both `w(S) ≤ (1 / ε) · OPT_LP` and
`∀ g, coveredProfit(S, g) ≥ (1 - 2ε) · ρ_g`. -/
theorem theorem_VC2_refutation {ω : ℕ} (hω : 1 ≤ ω) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (d : ℕ) (_ : 2 ≤ d),
      (∀ v, 0 < (multiStarInstance ω d).w v) ∧
      (∀ e, 0 < (multiStarInstance ω d).p e) ∧
      (∀ g, 0 < (multiStarInstance ω d).ρ g) ∧
      (∀ g, ((multiStarInstance ω d).groupEdges g).Nonempty) ∧
      (∃ S, (multiStarInstance ω d).IsFeasibleCover S) ∧
      (multiStarInstance ω d).optLP = (ω : ℝ) / (d : ℝ) ∧
      ¬ ∃ S : Finset (Fin ω × Fin (d + 1)),
        (multiStarInstance ω d).vertexWeight S ≤ (1 / ε) * (multiStarInstance ω d).optLP ∧
        ∀ g, (1 - 2 * ε) * (multiStarInstance ω d).ρ g ≤
          (multiStarInstance ω d).coveredProfit S g := by
  let d : ℕ := Nat.floor (1 / ε) + 1
  have h2lt : (2 : ℝ) < 1 / ε := by
    rw [lt_div_iff₀ hε0]
    linarith
  have hd_gt : 1 / ε < (d : ℝ) := by
    have := Nat.lt_floor_add_one (1 / ε)
    simpa [d] using this
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) < (d : ℝ) := h2lt.trans hd_gt
    exact_mod_cast this.le
  have hd : 1 ≤ d := by omega
  have hne : ∀ g : Fin ω, ((multiStarInstance ω d).groupEdges g).Nonempty := fun g ↦ by
    rw [multiStarInstance_groupEdges_eq]
    have h1 : (⟨1, by omega⟩ : Fin (d + 1)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    exact ⟨s((g, 0), (g, ⟨1, by omega⟩)),
      Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩)⟩
  refine ⟨d, hd2, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, hne,
    ⟨_, multiStarInstance_isFeasibleCover_centers hd⟩, multiStarInstance_optLP_eq hd, ?_⟩
  rintro ⟨S, hcost, hcov⟩
  rw [multiStarInstance_optLP_eq hd] at hcost
  have hproj : ∀ g : Fin ω, ∃ v ∈ S, v.1 = g := by
    intro g
    have hg : (1 - 2 * ε) * 1 ≤ (multiStarInstance ω d).coveredProfit S g := hcov g
    have hpos : (0 : ℝ) < (multiStarInstance ω d).coveredProfit S g := by linarith
    by_contra hnone
    push Not at hnone
    have hzero : (multiStarInstance ω d).coveredProfit S g = 0 := by
      apply WPPVCInstance.coveredProfit_eq_zero_of_forall_not_covered
      intro e he
      rw [multiStarInstance_groupEdges_eq] at he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
      rw [WPPVCInstance.edgeCoveredBy_sym2_iff]
      rintro (h0 | hi)
      · exact hnone (g, 0) h0 rfl
      · exact hnone (g, i) hi rfl
    linarith
  have hcard : ω ≤ S.card := by
    have hsurj : Finset.univ ⊆ S.image Prod.fst := by
      intro g _
      obtain ⟨v, hvS, rfl⟩ := hproj g
      exact Finset.mem_image_of_mem Prod.fst hvS
    calc
      ω = (Finset.univ : Finset (Fin ω)).card := (Finset.card_fin ω).symm
      _ ≤ (S.image Prod.fst).card := Finset.card_le_card hsurj
      _ ≤ S.card := Finset.card_image_le
  have hweight : (multiStarInstance ω d).vertexWeight S = (S.card : ℝ) := by
    rw [WPPVCInstance.vertexWeight_eq_sum]
    simp [multiStarInstance]
  have hωpos : (0 : ℝ) < (ω : ℝ) := by exact_mod_cast hω
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlt : (1 / ε) * ((ω : ℝ) / (d : ℝ)) < (ω : ℝ) := by
    have h1 : (1 / ε) * (1 / (d : ℝ)) < 1 := by
      rw [mul_one_div, div_lt_one hdpos]
      exact hd_gt
    have h2 : (1 / ε) * ((ω : ℝ) / (d : ℝ)) = (ω : ℝ) * ((1 / ε) * (1 / (d : ℝ))) := by ring
    rw [h2]
    nlinarith
  have hcardR : (ω : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
  linarith

/-! ### 4. Direct Refutation of Section 3's Threshold Rounding on Zero-Integrality-Gap Instances -/

/-- A matching of `k` disjoint edges on `Fin k × Bool`. -/
def matchingGraph (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Unweighted, unit-profit WP-PVC instance on `k` disjoint edges with `ω = 1` and `ρ_0 = 1`.
Here `OPT_LP = OPT_IP = 1` (zero integrality gap), yet the uniform optimal LP solution
`y*_v = 1 / (2k)` rounds to `∅` under Section 3's threshold rounding whenever `k > 1 / (2ε)`. -/
def matchingInstance (k : ℕ) : WPPVCInstance (Fin k × Bool) 1 where
  G := matchingGraph k
  w := fun _ ↦ 1
  w_nonneg := fun _ ↦ zero_le_one
  p := fun _ ↦ 1
  p_nonneg := fun _ ↦ zero_le_one
  group := fun _ ↦ 0
  ρ := fun _ ↦ 1
  ρ_nonneg := fun _ ↦ zero_le_one

private theorem matchingInstance_groupEdges_eq (k : ℕ) :
    (matchingInstance k).groupEdges 0 =
      Finset.univ.image (fun i : Fin k ↦ s((i, false), (i, true))) := by
  ext e
  rw [WPPVCInstance.mem_groupEdges]
  simp only [matchingInstance, and_true, Finset.mem_image, Finset.mem_univ, true_and]
  induction e using Sym2.inductionOn with
  | hf x y =>
    rcases x with ⟨i, b1⟩
    rcases y with ⟨j, b2⟩
    simp only [SimpleGraph.mem_edgeSet, matchingGraph]
    constructor
    · rintro ⟨rfl, hne⟩
      cases b1 <;> cases b2
      · exact (hne rfl).elim
      · exact ⟨i, rfl⟩
      · exact ⟨i, Sym2.eq_swap⟩
      · exact (hne rfl).elim
    · rintro ⟨m, hm⟩
      rcases Sym2.eq_iff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; cases h2; exact ⟨rfl, by decide⟩
      · cases h1; cases h2; exact ⟨rfl, by decide⟩

private theorem matchingGraph_edge_inj (k : ℕ) :
    Function.Injective (fun i : Fin k ↦ s((i, false), (i, true))) := by
  intro i j heq
  rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact congrArg Prod.fst h1
  · exact congrArg Prod.fst h1

/-- **Direct refutation of Section 3's threshold-rounding algorithm on zero-integrality-gap
instances**: for every `ε ∈ (0, 1 / 2)`, there exists `k ≥ 1` and an optimal LP solution
`(x*, y*)` of `matchingInstance k` achieving `OPT_LP = OPT_IP = 1`, for which Section 3's
threshold rounding returns `thresholdRound y* ε = ∅`, covering profit `0 < (1 - 2ε) · ρ_0`. -/
theorem theorem_VC2_threshold_rounding_refutation {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (x : Sym2 (Fin k × Bool) → ℝ) (y : Fin k × Bool → ℝ),
      (matchingInstance k).IsLPFeasible x y ∧
      (matchingInstance k).lpCost y = 1 ∧
      (matchingInstance k).optLP = 1 ∧
      thresholdRound y ε = ∅ ∧
      (matchingInstance k).coveredProfit (thresholdRound y ε) 0 <
        (1 - 2 * ε) * (matchingInstance k).ρ 0 := by
  let k : ℕ := Nat.floor (1 / (2 * ε)) + 1
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_gt : 1 / (2 * ε) < (k : ℝ) := by
    have := Nat.lt_floor_add_one (1 / (2 * ε))
    simpa [k] using this
  let x : Sym2 (Fin k × Bool) → ℝ := fun _ ↦ 1 / (k : ℝ)
  let y : Fin k × Bool → ℝ := fun _ ↦ 1 / (2 * (k : ℝ))
  have hxy : (matchingInstance k).IsLPFeasible x y := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g
      obtain rfl : g = 0 := Subsingleton.elim g 0
      rw [matchingInstance_groupEdges_eq]
      simp only [matchingInstance, one_mul, x, Finset.sum_const,
        Finset.card_image_of_injective _ (matchingGraph_edge_inj k), Finset.card_fin, nsmul_eq_mul]
      field_simp
      rfl
    · intro u v _
      dsimp only [x, y]
      field_simp
      linarith
    · intro _ _; positivity
    · intro _ _
      rw [div_le_one hkpos]
      exact_mod_cast hk
    · intro _; positivity
    · intro _
      rw [div_le_one (by positivity)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
  have hcost : (matchingInstance k).lpCost y = 1 := by
    rw [WPPVCInstance.lpCost_eq_sum]
    simp only [matchingInstance, one_mul, y, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    field_simp
  have hopt : (matchingInstance k).optLP = 1 := by
    apply le_antisymm
    · rw [← hcost]
      exact (matchingInstance k).optLP_le_lpCost hxy
    · apply (matchingInstance k).le_optLP ⟨x, y, hxy⟩
      intro x' y' hxy'
      have hcov := hxy'.group_cov 0
      rw [matchingInstance_groupEdges_eq] at hcov
      simp only [matchingInstance, one_mul] at hcov
      rw [Finset.sum_image (fun i _ j _ h ↦ matchingGraph_edge_inj k h)] at hcov
      have hle : ∑ i : Fin k, x' s((i, false), (i, true)) ≤
          ∑ i : Fin k, (y' (i, false) + y' (i, true)) :=
        Finset.sum_le_sum fun i _ ↦ hxy'.edge_le (i, false) (i, true) ⟨rfl, Bool.false_ne_true⟩
      have hsum_eq : (matchingInstance k).lpCost y' =
          ∑ i : Fin k, (y' (i, false) + y' (i, true)) := by
        rw [WPPVCInstance.lpCost_eq_sum]
        simp only [matchingInstance, one_mul, Fintype.sum_prod_type, Fintype.sum_bool]
        refine Finset.sum_congr rfl fun i _ ↦ add_comm _ _
      linarith
  have hlt : 1 / (2 * (k : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h2 : 1 < (k : ℝ) * (2 * ε) := (div_lt_iff₀ (by positivity)).1 hk_gt
    linarith
  have hempty : thresholdRound y ε = ∅ := by
    ext v
    simp only [mem_thresholdRound, Finset.notMem_empty, iff_false, not_le, y]
    exact hlt
  refine ⟨k, hk, x, y, hxy, hcost, hopt, hempty, ?_⟩
  rw [hempty, WPPVCInstance.coveredProfit_empty]
  simp only [matchingInstance, mul_one]
  linarith

/-! ### 5. Standing-Hypothesis Non-Vacuity Witness -/

/-- Non-degenerate standing-hypothesis non-vacuity witness for `starInstance 5` and `ε = 1 / 4`:
connected graph, strictly positive weights, profits, and thresholds, integral feasibility, and
explicit failure of Theorem 3 (`thm:VC2`). -/
theorem theorem_VC2_standing_nonvacuity :
    (starInstance 5).G.Connected ∧
    (∀ v, 0 < (starInstance 5).w v) ∧
    (∀ e, 0 < (starInstance 5).p e) ∧
    (∀ g, 0 < (starInstance 5).ρ g) ∧
    (starInstance 5).IsFeasibleCover {0} ∧
    (starInstance 5).optLP = 1 / 5 ∧
    ¬ ∃ S : Finset (Fin 6),
      (starInstance 5).vertexWeight S ≤ (1 / (1 / 4 : ℝ)) * (starInstance 5).optLP ∧
      ∀ g, (1 - 2 * (1 / 4 : ℝ)) * (starInstance 5).ρ g ≤ (starInstance 5).coveredProfit S g := by
  have hd : 1 ≤ 5 := by omega
  refine ⟨starGraph_connected 5, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ ↦ zero_lt_one, starInstance_isFeasibleCover_center hd, by
      simpa using starInstance_optLP_eq hd, ?_⟩
  rintro ⟨S, hcost, hcov⟩
  have hopt : (starInstance 5).optLP = 1 / 5 := by simpa using starInstance_optLP_eq hd
  rw [hopt] at hcost
  by_cases hS : S = ∅
  · subst hS
    have hc := hcov 0
    simp only [WPPVCInstance.coveredProfit_empty, starInstance, mul_one] at hc
    norm_num at hc
  · have hScard : (1 : ℝ) ≤ (S.card : ℝ) := by
      have : 1 ≤ S.card := Finset.one_le_card.2 (Finset.nonempty_iff_ne_empty.2 hS)
      exact_mod_cast this
    have hweight : (starInstance 5).vertexWeight S = (S.card : ℝ) := by
      rw [WPPVCInstance.vertexWeight_eq_sum]
      simp [starInstance]
    linarith

end Papers.arxiv_2508_13055
