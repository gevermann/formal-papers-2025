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

public import Papers.arxiv_2512_17844.IterativeRounding

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hard-Capacitated Unweighted Partition Vertex Cover (`sec:hc-pvc`, `thm:CVC2`)

This module formalizes Section 3 of Dabas–Khuller–Rivkin (`arXiv:2512.17844`, `main.tex:388-596`),
giving an `(f + ε)`-approximation for unweighted hard-capacitated Partition Vertex Cover in
`n^{O(ω / ε)}` time via dynamic LP iterative rounding (Algorithm 1) combined with small-subset
enumeration verified by Edmonds–Karp max-flow (`lem:flow`).

## Main results

- `lem_intx`, `lem_fes`, `lem_cost1`, `lem_count`: 1-to-1 formalizations of Lemmas `lem:intx`,
  `lem:fes`, `lem:cost1`, and `lem:count` (`main.tex:476-571`).
- `hardCPVC_ir_additive_omega`: Algorithm 1 produces a feasible hard-capacitated solution of cost
  at most `f · OPT + ω` in at most `|V| + |E|` LP-IR iterations (`main.tex:580-586`).
- `card_subsets_le_pow`: enumeration bound `|{S ⊆ V : |S| ≤ K}| ≤ (|V| + 1)^K`.
- `thm_CVC2`: **Theorem `thm:CVC2`** (`main.tex:197-200`, `589-596`), unconditional
  `(f + ε)`-approximation for all `ε > 0` and `1 ≤ I.rank`.
-/

public section

namespace Papers.arxiv_2512_17844

open Finset Matrix

section HardCPVC

variable {V : Type*} [Fintype V] [DecidableEq V] {ω : ℕ}

omit [DecidableEq V] in
/-- Combinatorial enumeration bound: the number of subsets of `V` of size at most `K` is at most
`(|V| + 1)^K` (supporting `n^{O(ω / ε)}` in Theorem `thm:CVC2` and `n^{O(ω)}` in Theorem
`thm:CVC1`). -/
theorem card_subsets_le_pow (K : ℕ) :
    (Finset.univ.filter fun S : Finset V ↦ S.card ≤ K).card ≤ (Fintype.card V + 1) ^ K := by
  classical
  let toSet (f : Fin K → Option V) : Finset V :=
    Finset.univ.biUnion fun i : Fin K ↦ (f i).toFinset
  have hsub : (Finset.univ.filter fun S : Finset V ↦ S.card ≤ K) ⊆ Finset.univ.image toSet := by
    intro S hS
    have hcard : S.card ≤ K := (Finset.mem_filter.1 hS).2
    let eS := S.equivFin
    let f : Fin K → Option V := fun i ↦
      if h : i.1 < S.card then some (eS.symm ⟨i.1, h⟩).1 else none
    refine Finset.mem_image.2 ⟨f, Finset.mem_univ _, ?_⟩
    ext v
    simp only [toSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset, f]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hlt
      · injection hi with hv; subst hv; exact (eS.symm ⟨i.1, hlt⟩).2
      · cases hi
    · intro hv
      let idx := eS ⟨v, hv⟩
      refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hcard⟩, ?_⟩
      simp only [idx.2, ↓reduceDIte, Option.mem_def, Option.some.injEq]
      exact congrArg Subtype.val (eS.symm_apply_apply ⟨v, hv⟩)
  calc (Finset.univ.filter fun S : Finset V ↦ S.card ≤ K).card
      ≤ (Finset.univ.image toSet).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin K → Option V)).card := Finset.card_image_le
    _ = (Fintype.card V + 1) ^ K := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

/-- **Lemma `lem:intx` (`main.tex:476-488`)**: if a vertex `u ∈ V \ D` satisfies `x*_u ≥ 1/f` at
some iteration `(S, z)` of Algorithm 1, then in the resulting terminating state `(S_end, z_end)`
either `u` remains in `U_>` (with `x*_u ≥ 1/f`) or enters `D` with `x̄_u ≥ 1`; in all cases the
final integral multiplicity satisfies `irFinalX S_end x*_end u ≥ 1`. -/
theorem lem_intx (I : CPVCInstance V ω) (hRank : 1 ≤ I.rank) (S : IRState I) (z : IRVar I S → ℝ)
    (hV : S.Valid I true)
    (hvtx : Matrix.IsVertex (irMatrix I S true true) (irRhs I S true true) z)
    (hopt : ∀ x y, S.IsLPIRFeasible I true x y → S.fracObj (decodeX S z) ≤ S.fracObj x) :
    ∃ (S_end : IRState I) (z_end : IRVar I S_end → ℝ),
      S_end.Valid I true ∧
      S_end.IsTerminating I (decodeX S_end z_end) (decodeY S_end z_end) ∧
      ∀ u ∈ S.undecided, (I.rank : ℝ)⁻¹ ≤ decodeX S z u →
        (u ∉ S_end.D → (I.rank : ℝ)⁻¹ ≤ decodeX S_end z_end u) ∧
        1 ≤ irFinalX S_end (decodeX S_end z_end) u := by
  classical
  have hf_pos : (0 : ℝ) < (I.rank : ℝ) := by exact_mod_cast (by omega : 0 < I.rank)
  have hinv_pos : (0 : ℝ) < (I.rank : ℝ)⁻¹ := inv_pos.2 hf_pos
  obtain ⟨S_end, z_end, _, _, hVend, _, hFend, _, hterm_end, _, _, _, hintx⟩ :=
    ir_run_from_state I true hRank (Fintype.card V + I.edgeFinset.card) S z hV hvtx hopt
      (Nat.sub_le _ _)
  refine ⟨S_end, z_end, hVend, hterm_end, fun u hu hge ↦ ?_⟩
  rcases hintx u hu hge with huU | ⟨huD, h1le⟩
  · have hnotD : u ∉ S_end.D := (Finset.mem_sdiff.1 (hVend.Uset_sub huU)).2
    have hge_end : (I.rank : ℝ)⁻¹ ≤ decodeX S_end z_end u := hFend.x_lb_U rfl u huU
    refine ⟨fun _ ↦ hge_end, ?_⟩
    rw [irFinalX_of_notMem_D _ _ hnotD]
    exact Nat.ceil_pos.2 (hinv_pos.trans_le hge_end)
  · exact ⟨fun hnotD ↦ absurd huD hnotD, by rw [irFinalX_of_mem_D _ _ huD]; exact h1le⟩

/-- **Lemma `lem:fes` (`main.tex:491-512`)**: for any valid state `S` and feasible `LP-IR(S)`
solution `(x, y)` in hard-capacitated C-PVC, the rounded integral vector `irFinalX S x` extends
via Edmonds–Karp (`edmondsKarpFlowRound`) to a feasible hard-capacitated C-PVC solution. -/
theorem lem_fes (I : CPVCInstance V ω) (hRank : 1 ≤ I.rank) (S : IRState I)
    (hV : S.Valid I true) {x : V → ℝ} {y : Set V → V → ℝ}
    (hF : S.IsLPIRFeasible I true x y) :
    ∃ sol : CPVCSolution V,
      (edmondsKarpFlowRound I (irFinalX S x)).1 = some sol ∧
      I.IsHardFeasibleSol sol ∧
      sol.x = irFinalX S x := by
  obtain ⟨_, _, sol, hsome, _, hhard, hsolx⟩ := lem_fes_general S true hRank hV hF
  exact ⟨sol, hsome, hhard rfl, hsolx⟩

/-- **Lemma `lem:cost1` (`main.tex:515-521`)**: in every non-terminating iteration of Algorithm 1,
the updated LP optimum does not increase, and the cumulative fixed cost plus `f` times the final
LP optimum never exceeds `f` times the initial LP optimum. -/
theorem lem_cost1 (I : CPVCInstance V ω) (hRank : 1 ≤ I.rank) (S : IRState I) (z : IRVar I S → ℝ)
    (hV : S.Valid I true)
    (hvtx : Matrix.IsVertex (irMatrix I S true true) (irRhs I S true true) z)
    (hnot : ¬ S.IsTerminating I (decodeX S z) (decodeY S z)) :
    let S' := irStepState I S (decodeX S z) (decodeY S z)
    ∃ z' : IRVar I S' → ℝ,
      Matrix.IsVertex (irMatrix I S' true true) (irRhs I S' true true) z' ∧
      S'.fracObj (decodeX S' z') ≤ S.fracObj (decodeX S z) ∧
      S'.fixedCost + (I.rank : ℝ) * S'.fracObj (decodeX S' z') ≤
        S.fixedCost + (I.rank : ℝ) * S.fracObj (decodeX S z) := by
  classical
  have hf_pos : (0 : ℝ) < (I.rank : ℝ) := by exact_mod_cast (by omega : 0 < I.rank)
  have hFz := (irMatrix_mulVec_le_iff S true true hV.Uset_sub z).1 (Matrix.isVertex_iff.1 hvtx).1
  obtain ⟨hV', hF', hcost_eq, _, hDsub, hxBar_eq, _⟩ := irStep_spec S true hRank hV hFz hnot
  set S' := irStepState I S (decodeX S z) (decodeY S z)
  obtain ⟨z', hvtx', _, hopt'⟩ := exists_opt_vertex_LPIR S' true hV' ⟨_, _, hF'⟩
  have hopt_le : S'.fracObj (decodeX S' z') ≤ S'.fracObj (decodeX S z) := hopt' _ _ hF'
  have hfix_ge : S.fixedCost ≤ S'.fixedCost := by
    have hsum_sub : S.fixedCost = ∑ v ∈ S.D, I.weight v * (S'.xBar v : ℝ) :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hxBar_eq v hv]
    rw [hsum_sub]
    exact Finset.sum_le_sum_of_subset_of_nonneg hDsub fun v _ _ ↦
      mul_nonneg (I.weight_nonneg v) (Nat.cast_nonneg _)
  have hfrac_le : S'.fracObj (decodeX S z) ≤ S.fracObj (decodeX S z) := by nlinarith
  have hcost_le : S'.fixedCost + (I.rank : ℝ) * S'.fracObj (decodeX S' z') ≤
      S.fixedCost + (I.rank : ℝ) * S.fracObj (decodeX S z) := by
    have hmul := mul_le_mul_of_nonneg_left hopt_le hf_pos.le
    linarith
  exact ⟨z', hvtx', hopt_le.trans hfrac_le, hcost_le⟩

/-- **Lemma `lem:count` (`main.tex:524-571`)**: at any terminating basic feasible vertex `(x*, y*)`
of hard-capacitated `LP-IR(S)`, `|W| ≤ |U_1| + ω` where `U_1 = {u ∈ U_> | x*_u = 1}`. -/
theorem lem_count (I : CPVCInstance V ω) (hRank : 1 ≤ I.rank) (S : IRState I)
    (hV : S.Valid I true) {z : IRVar I S → ℝ}
    (hvtx : Matrix.IsVertex (irMatrix I S true true) (irRhs I S true true) z)
    (hterm : S.IsTerminating I (decodeX S z) (decodeY S z)) :
    S.Wset.card ≤ (S.Uset.filter fun u ↦ decodeX S z u = 1).card + ω := by
  simpa using lem_count_general S true hRank hV hvtx hterm

omit [DecidableEq V] in
/-- **Additive-`ω` Iterative Rounding Bound (`main.tex:580-586`)**: for any feasible unweighted
hard-capacitated C-PVC instance with `1 ≤ I.rank`, Algorithm 1 executes at most `|V| + |E|`
iterations and returns a feasible hard-capacitated solution `sol` of cost at most
`f · I.hardOpt + ω`. -/
theorem hardCPVC_ir_additive_omega (I : CPVCInstance V ω) (hRank : 1 ≤ I.rank)
    (hUnw : I.IsUnweighted) (hFeas : I.IsHardFeasible) :
    ∃ (iters : ℕ) (sol : CPVCSolution V),
      iters ≤ Fintype.card V + I.edgeFinset.card ∧
      I.IsHardFeasibleSol sol ∧
      I.cost sol.x ≤ (I.rank : ℝ) * I.hardOpt + (ω : ℝ) := by
  classical
  have hf_pos : (0 : ℝ) < (I.rank : ℝ) := by exact_mod_cast (by omega : 0 < I.rank)
  have hinv_pos : (0 : ℝ) < (I.rank : ℝ)⁻¹ := inv_pos.2 hf_pos
  have hinv_le_one : (I.rank : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hRank)
  obtain ⟨solOpt, hsolOpt_feas, hsolOpt_cost⟩ := I.exists_hardOpt_attained hFeas
  have hOpt_LP := (I.isHardLPFeasible_of_hardSol hsolOpt_feas).1
  have hInitFeas : ∃ x y, I.IsFracFeasible x y ∧ (∀ v ∈ (∅ : Finset V), x v = 0) ∧
      (true = true → ∀ v, x v ≤ 1) :=
    ⟨_, _, hOpt_LP.frac, fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ ↦ hOpt_LP.x_le_one⟩
  obtain ⟨xInit, _, S_end, z_end, iters, sol, _, _, _, hOpt_init, hiters, hVend, _, hFend, _,
      hterm_end, hcost_end, hcount, _, _, _, _, hhard, hsolx⟩ :=
    ir_driver I ∅ true hRank hInitFeas
  set x := decodeX S_end z_end
  have hInit_le_opt : I.fracCost xInit ≤ I.hardOpt := by
    rw [← hsolOpt_cost, I.cost_eq_fracCost]
    exact hOpt_init _ _ hOpt_LP.frac
      (fun _ h ↦ absurd h (Finset.notMem_empty _)) (fun _ ↦ hOpt_LP.x_le_one)
  -- Express `I.cost sol.x` as `S_end.fixedCost + |U_>| + |W|`.
  have hcost_eq : I.cost sol.x =
      S_end.fixedCost + (S_end.Uset.card : ℝ) + (S_end.Wset.card : ℝ) := by
    rw [CPVCInstance.cost_eq_sum, hsolx]
    have hunion1 : S_end.D ∪ S_end.undecided = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hdisj1 : Disjoint S_end.D S_end.undecided := Finset.disjoint_sdiff
    rw [← hunion1, Finset.sum_union hdisj1,
      ← IRState.undecided_eq_union hVend.Uset_sub, Finset.sum_union S_end.disjoint_Uset_Wset]
    have hD_sum : ∑ v ∈ S_end.D, I.weight v * (irFinalX S_end x v : ℝ) = S_end.fixedCost := by
      rw [IRState.fixedCost_eq_sum]
      exact Finset.sum_congr rfl fun v hv ↦ by rw [irFinalX_of_mem_D _ _ hv]
    have hU_sum : ∑ u ∈ S_end.Uset, I.weight u * (irFinalX S_end x u : ℝ) =
        (S_end.Uset.card : ℝ) := by
      have h1 : ∀ u ∈ S_end.Uset, I.weight u * (irFinalX S_end x u : ℝ) = 1 := by
        intro u hu
        have hnotD : u ∉ S_end.D := (Finset.mem_sdiff.1 (hVend.Uset_sub hu)).2
        have hpos : 0 < x u := hinv_pos.trans_le (hFend.x_lb_U rfl u hu)
        have hle1 : x u ≤ 1 := hFend.x_ub_hard rfl u (hVend.Uset_sub hu)
        have hceil1 : Nat.ceil (x u) = 1 :=
          le_antisymm (Nat.ceil_le.2 (by simpa using hle1)) (Nat.ceil_pos.2 hpos)
        rw [hUnw u, irFinalX_of_notMem_D _ _ hnotD, hceil1]; norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hW_sum : ∑ w ∈ S_end.Wset, I.weight w * (irFinalX S_end x w : ℝ) =
        (S_end.Wset.card : ℝ) := by
      have h1 : ∀ w ∈ S_end.Wset, I.weight w * (irFinalX S_end x w : ℝ) = 1 := by
        intro w hw
        have hw_und : w ∈ S_end.undecided := (Finset.mem_sdiff.1 hw).1
        have hnotD : w ∉ S_end.D := (Finset.mem_sdiff.1 hw_und).2
        have hpos : 0 < x w := lt_of_le_of_ne (hFend.x_nonneg w hw_und)
          (Ne.symm (hterm_end.no_zero w hw_und))
        have hle1 : x w ≤ 1 := (hFend.x_ub_W rfl w hw).trans hinv_le_one
        have hceil1 : Nat.ceil (x w) = 1 :=
          le_antisymm (Nat.ceil_le.2 (by simpa using hle1)) (Nat.ceil_pos.2 hpos)
        rw [hUnw w, irFinalX_of_notMem_D _ _ hnotD, hceil1]; norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hD_sum, hU_sum, hW_sum, add_assoc]
  -- Bound `|U_>| + |U_1| ≤ f · S_end.fracObj x` (handles both `f = 1` and `f ≥ 2`!).
  let U1 := S_end.Uset.filter fun u ↦ x u = 1
  have hU_bound : (S_end.Uset.card : ℝ) + (U1.card : ℝ) ≤ (I.rank : ℝ) * S_end.fracObj x := by
    have hfrac_ge : ∑ u ∈ S_end.Uset, x u ≤ S_end.fracObj x := by
      have hUeq : ∑ u ∈ S_end.Uset, x u = ∑ u ∈ S_end.Uset, I.weight u * x u :=
        Finset.sum_congr rfl fun u _ ↦ by simp [hUnw u]
      rw [hUeq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hVend.Uset_sub fun v hv _ ↦
        mul_nonneg (I.weight_nonneg v) (hFend.x_nonneg v hv)
    have hsum_U : (S_end.Uset.card : ℝ) + (U1.card : ℝ) ≤ (I.rank : ℝ) * ∑ u ∈ S_end.Uset, x u := by
      by_cases hf1 : I.rank = 1
      · -- For `f = 1`, `S_end.Uset` is empty (since `1 = 1/f < x u ≤ 1` is impossible!).
        have hUemp : S_end.Uset = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          have hgt : (I.rank : ℝ)⁻¹ < x u := lt_of_le_of_ne (hFend.x_lb_U rfl u hu)
            (Ne.symm (hterm_end.no_boundary u (hVend.Uset_sub hu)))
          have hle1 : x u ≤ 1 := hFend.x_ub_hard rfl u (hVend.Uset_sub hu)
          rw [hf1] at hgt
          norm_num at hgt
          linarith
        have hU1emp : U1 = ∅ := by simp [U1, hUemp]
        simp [hUemp, hU1emp]
      · have hf2 : (2 : ℝ) ≤ (I.rank : ℝ) := by exact_mod_cast (by omega : 2 ≤ I.rank)
        have hpart : S_end.Uset = U1 ∪ (S_end.Uset \ U1) :=
          (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
        have hcard_eq : (S_end.Uset.card : ℝ) + (U1.card : ℝ) =
            ∑ u ∈ S_end.Uset, if u ∈ U1 then (2 : ℝ) else 1 := by
          rw [hpart, Finset.card_union_of_disjoint Finset.disjoint_sdiff,
            Finset.sum_union Finset.disjoint_sdiff]
          have h1 : ∑ u ∈ U1, (if u ∈ U1 then (2 : ℝ) else 1) = 2 * (U1.card : ℝ) := by
            have hcongr : ∑ u ∈ U1, (if u ∈ U1 then (2 : ℝ) else 1) = ∑ _u ∈ U1, (2 : ℝ) :=
              Finset.sum_congr rfl fun u hu ↦ ite_eq_left hu
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]; ring
          have h2 : ∑ u ∈ S_end.Uset \ U1, (if u ∈ U1 then (2 : ℝ) else 1) =
              ((S_end.Uset \ U1).card : ℝ) := by
            have hcongr : ∑ u ∈ S_end.Uset \ U1, (if u ∈ U1 then (2 : ℝ) else 1) =
                ∑ _u ∈ S_end.Uset \ U1, (1 : ℝ) :=
              Finset.sum_congr rfl fun u hu ↦ ite_eq_right (Finset.mem_sdiff.1 hu).2
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [h1, h2]; push_cast; ring
        rw [hcard_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu ↦ ?_
        split_ifs with hu1
        · rw [(Finset.mem_filter.1 hu1).2, mul_one]; exact hf2
        · have hlb := hFend.x_lb_U rfl u hu
          have hmul := mul_le_mul_of_nonneg_left hlb hf_pos.le
          rwa [mul_inv_cancel₀ hf_pos.ne'] at hmul
    exact hsum_U.trans (mul_le_mul_of_nonneg_left hfrac_ge hf_pos.le)
  have hcount_R : (S_end.Wset.card : ℝ) ≤ (U1.card : ℝ) + (ω : ℝ) := by
    have hc : S_end.Wset.card ≤ U1.card + ω := by simpa [U1] using hcount
    exact_mod_cast hc
  refine ⟨iters, sol, hiters, hhard rfl, ?_⟩
  have hmul_init : (I.rank : ℝ) * I.fracCost xInit ≤ (I.rank : ℝ) * I.hardOpt :=
    mul_le_mul_of_nonneg_left hInit_le_opt hf_pos.le
  linarith

omit [DecidableEq V] in
/-- **Theorem `thm:CVC2` (`main.tex:197-200`, `589-596`)**: For any `ε > 0` and any feasible
unweighted hard-capacitated Partition Vertex Cover instance `I` with `1 ≤ I.rank`, combining
enumeration of all vertex subsets of size at most `K = ⌊ω / ε⌋` (at most `(|V| + 1)^K` subsets,
each verified in polynomial time via `edmondsKarpFlowRound`) with Algorithm 1 (at most `|V| + |E|`
LP-IR iterations) produces a feasible hard-capacitated solution `sol` satisfying
`I.cost sol.x ≤ (f + ε) · OPT`. -/
theorem thm_CVC2 (I : CPVCInstance V ω) {ε : ℝ} (hε : 0 < ε) (hRank : 1 ≤ I.rank)
    (hUnw : I.IsUnweighted) (hFeas : I.IsHardFeasible) :
    let K := Nat.floor ((ω : ℝ) / ε)
    (Finset.univ.filter fun S : Finset V ↦ S.card ≤ K).card ≤ (Fintype.card V + 1) ^ K ∧
    ∃ (iters : ℕ) (sol : CPVCSolution V),
      iters ≤ Fintype.card V + I.edgeFinset.card ∧
      I.IsHardFeasibleSol sol ∧
      I.cost sol.x ≤ ((I.rank : ℝ) + ε) * I.hardOpt := by
  classical
  intro K
  refine ⟨card_subsets_le_pow K, ?_⟩
  let smallFeas : Finset (Finset V) :=
    (Finset.univ.filter fun S : Finset V ↦ S.card ≤ K).filter fun S ↦
      (edmondsKarpFlowRound I (fun v ↦ if v ∈ S then 1 else 0)).1.isSome
  by_cases hne : smallFeas.Nonempty
  · -- Small-subset enumeration succeeds: pick a minimum-cardinality feasible subset `S*`.
    obtain ⟨Sstar, hSstar_mem, hSstar_min⟩ := Finset.exists_min_image smallFeas Finset.card hne
    have hsome : (edmondsKarpFlowRound I (fun v ↦ if v ∈ Sstar then 1 else 0)).1.isSome :=
      (Finset.mem_filter.1 hSstar_mem).2
    obtain ⟨sol, hsol_eq⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨hsoft, hsolx⟩ := isSoftFeasibleSol_of_edmondsKarpFlowRound_eq_some I hsol_eq
    have hhard : I.IsHardFeasibleSol sol :=
      ⟨hsoft, fun v ↦ by rw [hsolx]; dsimp only; split_ifs <;> omega⟩
    have hcost_sol : I.cost sol.x = (Sstar.card : ℝ) := by
      rw [I.cost_eq_sum_of_unweighted hUnw, hsolx]
      simp
    -- Show `Sstar` is EXACTLY optimal (`I.cost sol.x = I.hardOpt`)!
    obtain ⟨solOpt, hsolOpt_feas, hsolOpt_cost⟩ := I.exists_hardOpt_attained hFeas
    let Sopt : Finset V := Finset.univ.filter fun v ↦ solOpt.x v = 1
    have hopt_x : solOpt.x = fun v ↦ if v ∈ Sopt then 1 else 0 := by
      ext v
      have hle := hsolOpt_feas.le_one v
      by_cases h1 : solOpt.x v = 1
      · simp [Sopt, h1]
      · have h0 : solOpt.x v = 0 := by omega
        simp [Sopt, h0]
    have hopt_cost_eq : I.hardOpt = (Sopt.card : ℝ) := by
      rw [← hsolOpt_cost, I.cost_eq_sum_of_unweighted hUnw, hopt_x]
      simp
    have hcost_le_opt : I.cost sol.x ≤ I.hardOpt := by
      by_cases hSopt_le : Sopt.card ≤ K
      · have hSopt_mem : Sopt ∈ smallFeas := by
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hSopt_le⟩, ?_⟩
          exact (edmondsKarpFlowRound_isSome_iff I _).2 ⟨solOpt, hsolOpt_feas.soft, hopt_x⟩
        have hle_card : Sstar.card ≤ Sopt.card := hSstar_min Sopt hSopt_mem
        rw [hcost_sol, hopt_cost_eq]
        exact_mod_cast hle_card
      · have hSstar_le : Sstar.card ≤ K :=
          (Finset.mem_filter.1 (Finset.mem_filter.1 hSstar_mem).1).2
        rw [hcost_sol, hopt_cost_eq]
        exact_mod_cast (show Sstar.card ≤ Sopt.card by omega)
    have hopt_nn : 0 ≤ I.hardOpt := hsolOpt_cost ▸ I.cost_nonneg solOpt.x
    have hf1 : (1 : ℝ) ≤ (I.rank : ℝ) + ε := by
      have : (1 : ℝ) ≤ (I.rank : ℝ) := by exact_mod_cast hRank
      linarith
    refine ⟨0, sol, Nat.zero_le _, hhard, ?_⟩
    calc I.cost sol.x ≤ I.hardOpt := hcost_le_opt
      _ = 1 * I.hardOpt := (one_mul _).symm
      _ ≤ ((I.rank : ℝ) + ε) * I.hardOpt := mul_le_mul_of_nonneg_right hf1 hopt_nn
  · -- No subset of size `≤ K` is feasible: hence `OPT ≥ K + 1 > ω / ε`, so `ω < ε · OPT`!
    obtain ⟨iters, sol, hiters, hhard, hcost_add⟩ :=
      hardCPVC_ir_additive_omega I hRank hUnw hFeas
    obtain ⟨solOpt, hsolOpt_feas, hsolOpt_cost⟩ := I.exists_hardOpt_attained hFeas
    let Sopt : Finset V := Finset.univ.filter fun v ↦ solOpt.x v = 1
    have hopt_x : solOpt.x = fun v ↦ if v ∈ Sopt then 1 else 0 := by
      ext v
      have hle := hsolOpt_feas.le_one v
      by_cases h1 : solOpt.x v = 1
      · simp [Sopt, h1]
      · have h0 : solOpt.x v = 0 := by omega
        simp [Sopt, h0]
    have hopt_cost_eq : I.hardOpt = (Sopt.card : ℝ) := by
      rw [← hsolOpt_cost, I.cost_eq_sum_of_unweighted hUnw, hopt_x]
      simp
    have hK_lt : K < Sopt.card := by
      by_contra hle
      push Not at hle
      apply hne
      refine ⟨Sopt, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩, ?_⟩⟩
      exact (edmondsKarpFlowRound_isSome_iff I _).2 ⟨solOpt, hsolOpt_feas.soft, hopt_x⟩
    have hω_lt : (ω : ℝ) < ε * I.hardOpt := by
      have hfloor_lt : (ω : ℝ) / ε < (K : ℝ) + 1 := Nat.lt_floor_add_one ((ω : ℝ) / ε)
      have hcard_ge : (K : ℝ) + 1 ≤ (Sopt.card : ℝ) := by exact_mod_cast hK_lt
      have hdiv_lt : (ω : ℝ) / ε < I.hardOpt := by rw [hopt_cost_eq]; linarith
      exact (div_lt_iff₀ hε).1 hdiv_lt |> fun h ↦ by linarith
    refine ⟨iters, sol, hiters, hhard, ?_⟩
    linarith

end HardCPVC

end Papers.arxiv_2512_17844
