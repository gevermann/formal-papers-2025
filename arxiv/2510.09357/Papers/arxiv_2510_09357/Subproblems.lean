module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Bettina Klinz, Sonja
   Wogrin, "What Are We Clustering For? Establishing Performance Guarantees for Time Series
   Aggregation in Generation Expansion Planning", arXiv:2510.09357,
   https://arxiv.org/abs/2510.09357v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import Papers.arxiv_2510_09357.LowerBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Binary Convex Subproblems and Two-Sided Objective Sandwiches

Formalizes the real vector-space structure on full-scale decision trajectories `FullDecision G N T`,
the convexity of the fixed-binary full-scale subproblems and unit-interval LP/QP relaxations,
feasibility recovery and upper-bound soundness of the fixed-binary subproblems, and the single-step
two-sided MILP and MIQP objective sandwiches under standard Lean axioms:

1. **Vector-space structure & convexity**: `Module ℝ (FullDecision G N T)`,
   `convex_fullFixedBinaryFeasibleSet`, `convex_fullLPRelaxFeasibleSet`, `fullMILPObj_add_smul`,
   `convexOn_fullMILPObj`, `convexOn_fullMILPObj_fixedBinary`, `convexOn_fullMILPObj_lpRelax`,
   `convexOn_fullMIQPObj`, `convexOn_fullMIQPObj_fixedBinary`, and `convexOn_fullMIQPObj_lpRelax`.
2. **Upper bounds & single-step sandwiches**: `fixedBinary_mem_fullFeasibleSet`,
   `fullMILPObj_min_le_fixedBinary`, `sInf_fullMILPObj_le_sInf_fixedBinary`,
   `fullMIQPObj_min_le_fixedBinary`, `sInf_fullMIQPObj_le_sInf_fixedBinary`,
   `milp_sandwich_of_agg_and_fixedBinary`,
   `miqp_sandwich_of_agg_and_fixedBinary_of_isStateIndependentMatrix`, and
   `miqp_avgState_sandwich_of_agg_and_fixedBinary`.

## Main declarations

- **Linear & convex structure**: `instAddCommGroupFullDecision`, `instModuleRealFullDecision`,
  `convex_fullFixedBinaryFeasibleSet`, `convex_fullLPRelaxFeasibleSet`, `fullMILPObj_add_smul`,
  `convexOn_fullMILPObj`, `convexOn_fullMILPObj_fixedBinary`, `convexOn_fullMILPObj_lpRelax`,
  `convexOn_fullMIQPObj`, `convexOn_fullMIQPObj_fixedBinary`, `convexOn_fullMIQPObj_lpRelax`.
- **Upper bounds & sandwiches**: `fixedBinary_mem_fullFeasibleSet`,
  `fullMILPObj_min_le_fixedBinary`, `sInf_fullMILPObj_le_sInf_fixedBinary`,
  `fullMIQPObj_min_le_fixedBinary`, `sInf_fullMIQPObj_le_sInf_fixedBinary`,
  `milp_sandwich_of_agg_and_fixedBinary`,
  `miqp_sandwich_of_agg_and_fixedBinary_of_isStateIndependentMatrix`,
  `miqp_avgState_sandwich_of_agg_and_fixedBinary`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.09357v1`),
Section 2.5: `\label{subsec:performance_guaranteed_TSA}`, and
`\label{LP_MIQP_full_scale_investment_model}`.

## Formalization Notes

None in the fixed-binary upper-bound derivation; the MIQP two-sided sandwiches pair the upper bound
with both repaired aggregated MIQP lower bounds (`IsStateIndependentMatrix` and
`AggAvgStateDecision`; see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2510_09357

/-! ### Real vector-space structure on full-scale GEP decision trajectories -/

section FullDecisionModule

variable {G N T : ℕ}

/-- Zero trajectory in `FullDecision G N T`. -/
instance instZeroFullDecision : Zero (FullDecision G N T) :=
  ⟨{ xP := 0, xS := 0, b := 0, p := 0, s := 0, pC := 0, pD := 0, dNs := 0 }⟩

/-- Componentwise addition on `FullDecision G N T`. -/
instance instAddFullDecision : Add (FullDecision G N T) :=
  ⟨fun u v ↦
    { xP := u.xP + v.xP, xS := u.xS + v.xS, b := u.b + v.b, p := u.p + v.p,
      s := u.s + v.s, pC := u.pC + v.pC, pD := u.pD + v.pD, dNs := u.dNs + v.dNs }⟩

/-- Componentwise negation on `FullDecision G N T`. -/
instance instNegFullDecision : Neg (FullDecision G N T) :=
  ⟨fun u ↦
    { xP := -u.xP, xS := -u.xS, b := -u.b, p := -u.p,
      s := -u.s, pC := -u.pC, pD := -u.pD, dNs := -u.dNs }⟩

/-- Componentwise subtraction on `FullDecision G N T`. -/
instance instSubFullDecision : Sub (FullDecision G N T) :=
  ⟨fun u v ↦
    { xP := u.xP - v.xP, xS := u.xS - v.xS, b := u.b - v.b, p := u.p - v.p,
      s := u.s - v.s, pC := u.pC - v.pC, pD := u.pD - v.pD, dNs := u.dNs - v.dNs }⟩

/-- Componentwise real scalar multiplication on `FullDecision G N T`. -/
instance instSMulRealFullDecision : SMul ℝ (FullDecision G N T) :=
  ⟨fun c u ↦
    { xP := c • u.xP, xS := c • u.xS, b := c • u.b, p := c • u.p,
      s := c • u.s, pC := c • u.pC, pD := c • u.pD, dNs := c • u.dNs }⟩

/-- Additive commutative group structure on `FullDecision G N T`. -/
instance instAddCommGroupFullDecision : AddCommGroup (FullDecision G N T) where
  add_assoc u v w := by ext <;> exact add_assoc _ _ _
  zero_add u := by ext <;> exact zero_add _
  add_zero u := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext <;> exact neg_add_cancel _
  add_comm u v := by ext <;> exact add_comm _ _
  sub_eq_add_neg u v := by ext <;> exact sub_eq_add_neg _ _

/-- Real vector-space (`Module ℝ`) structure on `FullDecision G N T`. -/
instance instModuleRealFullDecision : Module ℝ (FullDecision G N T) where
  one_smul u := by ext <;> exact one_mul _
  mul_smul c d u := by ext <;> exact mul_assoc _ _ _
  smul_zero c := by ext <;> exact mul_zero _
  smul_add c u v := by ext <;> exact mul_add _ _ _
  add_smul c d u := by ext <;> exact add_mul _ _ _
  zero_smul u := by ext <;> exact zero_mul _

/-- Additivity of the stacked capacity vector `.x`. -/
@[simp] theorem FullDecision.add_x (u v : FullDecision G N T) : (u + v).x = u.x + v.x := by
  ext i
  refine Fin.addCases (fun g ↦ ?_) (fun n ↦ ?_) i
  · rw [Pi.add_apply, FullDecision.x_castAdd, FullDecision.x_castAdd, FullDecision.x_castAdd]; rfl
  · rw [Pi.add_apply, FullDecision.x_natAdd, FullDecision.x_natAdd, FullDecision.x_natAdd]; rfl

/-- Scalar homogeneity of the stacked capacity vector `.x`. -/
@[simp] theorem FullDecision.smul_x (c : ℝ) (u : FullDecision G N T) :
    (c • u).x = c • u.x := by
  ext i
  refine Fin.addCases (fun g ↦ ?_) (fun n ↦ ?_) i
  · rw [Pi.smul_apply, FullDecision.x_castAdd, FullDecision.x_castAdd]; rfl
  · rw [Pi.smul_apply, FullDecision.x_natAdd, FullDecision.x_natAdd]; rfl

/-- Additivity of the stacked storage power vector `.pS`. -/
@[simp] theorem FullDecision.add_pS (u v : FullDecision G N T) (t : Fin T) :
    (u + v).pS t = u.pS t + v.pS t := by
  ext i
  refine Fin.addCases (fun n ↦ ?_) (fun n ↦ ?_) i
  · rw [Pi.add_apply, FullDecision.pS_castAdd, FullDecision.pS_castAdd, FullDecision.pS_castAdd]
    rfl
  · rw [Pi.add_apply, FullDecision.pS_natAdd, FullDecision.pS_natAdd, FullDecision.pS_natAdd]
    rfl

/-- Scalar homogeneity of the stacked storage power vector `.pS`. -/
@[simp] theorem FullDecision.smul_pS (c : ℝ) (u : FullDecision G N T) (t : Fin T) :
    (c • u).pS t = c • u.pS t := by
  ext i
  refine Fin.addCases (fun n ↦ ?_) (fun n ↦ ?_) i
  · rw [Pi.smul_apply, FullDecision.pS_castAdd, FullDecision.pS_castAdd]; rfl
  · rw [Pi.smul_apply, FullDecision.pS_natAdd, FullDecision.pS_natAdd]; rfl

/-- Additivity of the stacked operational vector `.zOp`. -/
@[simp] theorem FullDecision.add_zOp (u v : FullDecision G N T) (t : Fin T) :
    (u + v).zOp t = u.zOp t + v.zOp t := by
  rw [FullDecision.zOp_def, FullDecision.zOp_def, FullDecision.zOp_def]
  exact opVec_add _ _ _ _ _ _ _ _ _ _

/-- Scalar homogeneity of the stacked operational vector `.zOp`. -/
@[simp] theorem FullDecision.smul_zOp (c : ℝ) (u : FullDecision G N T) (t : Fin T) :
    (c • u).zOp t = c • u.zOp t := by
  rw [FullDecision.zOp_def, FullDecision.zOp_def]
  exact opVec_smul c _ _ _ _ _

end FullDecisionModule

/-! ### Convexity of fixed-binary subproblems, LP/QP relaxations, and objective sandwiches -/

section ConvexityAndUpperBounds

variable {G N T K R : ℕ}

private lemma convex_comb_nonneg {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hv : 0 ≤ v) : 0 ≤ a * u + b * v :=
  add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)

private lemma convex_comb_le {a b u₁ v₁ u₂ v₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂) : a * u₁ + b * u₂ ≤ a * v₁ + b * v₂ :=
  add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

private lemma convex_comb_const {a b c : ℝ} (hab : a + b = 1) : a * c + b * c = c := by
  calc a * c + b * c = (a + b) * c := by ring
  _ = 1 * c := by rw [hab]
  _ = c := one_mul c

private lemma isFullContinuousFeasible_convex_comb {P : GEPProgram G N T}
    {u v : FullDecision G N T} (hu1 : IsFullContinuousFeasible P u)
    (hv1 : IsFullContinuousFeasible P v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsFullContinuousFeasible P (a • u + b • v) where
  xP_nonneg g := convex_comb_nonneg ha hb (hu1.xP_nonneg g) (hv1.xP_nonneg g)
  xS_nonneg n := convex_comb_nonneg ha hb (hu1.xS_nonneg n) (hv1.xS_nonneg n)
  b_nonneg i := convex_comb_nonneg ha hb (hu1.b_nonneg i) (hv1.b_nonneg i)
  pC_nonneg t n := convex_comb_nonneg ha hb (hu1.pC_nonneg t n) (hv1.pC_nonneg t n)
  pD_nonneg t n := convex_comb_nonneg ha hb (hu1.pD_nonneg t n) (hv1.pD_nonneg t n)
  dNs_nonneg t := convex_comb_nonneg ha hb (hu1.dNs_nonneg t) (hv1.dNs_nonneg t)
  power_balance t := by
    change (∑ g : Fin G, (a * u.p t g + b * v.p t g)) * P.delta +
        (∑ n : Fin N, ((a * u.pD t n + b * v.pD t n) -
          (a * u.pC t n + b * v.pC t n))) * P.delta + (a * u.dNs t + b * v.dNs t) = P.demand t
    have hLHS :
        (∑ g : Fin G, (a * u.p t g + b * v.p t g)) * P.delta +
          (∑ n : Fin N, ((a * u.pD t n + b * v.pD t n) -
            (a * u.pC t n + b * v.pC t n))) * P.delta + (a * u.dNs t + b * v.dNs t) =
        a * ((∑ g : Fin G, u.p t g) * P.delta +
            (∑ n : Fin N, (u.pD t n - u.pC t n)) * P.delta + u.dNs t) +
          b * ((∑ g : Fin G, v.p t g) * P.delta +
            (∑ n : Fin N, (v.pD t n - v.pC t n)) * P.delta + v.dNs t) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hLHS, hu1.power_balance t, hv1.power_balance t]
    exact convex_comb_const hab
  storage_state t := by
    ext n
    have h1 := congrFun (hu1.storage_state t) n
    have h2 := congrFun (hv1.storage_state t) n
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at h1 h2
    change a * u.s t.succ n + b * v.s t.succ n =
      (a * u.s t.castSucc n + b * v.s t.castSucc n) +
        P.delta * (P.etaC n * (a * u.pC t n + b * v.pC t n) -
          P.etaD n * (a * u.pD t n + b * v.pD t n))
    rw [h1, h2]; ring
  storage_init := by
    ext n
    have h1 := congrFun hu1.storage_init n
    have h2 := congrFun hv1.storage_init n
    change a * u.s 0 n + b * v.s 0 n = P.sInit n
    rw [h1, h2]; exact convex_comb_const hab
  storage_power_limits t := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [FullDecision.add_pS, FullDecision.smul_pS, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [← convex_comb_const hab (c := P.pSLower i)]
      exact convex_comb_le ha hb ((hu1.storage_power_limits t).1 i)
        ((hv1.storage_power_limits t).1 i)
    · simp only [FullDecision.add_pS, FullDecision.smul_pS, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [← convex_comb_const hab (c := P.pSUpper i)]
      exact convex_comb_le ha hb ((hu1.storage_power_limits t).2 i)
        ((hv1.storage_power_limits t).2 i)
  storage_limits t := by
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · exact convex_comb_nonneg ha hb ((hu1.storage_limits t).1 n) ((hv1.storage_limits t).1 n)
    · have h1 : u.s t n ≤ P.delta * u.xS n := (hu1.storage_limits t).2 n
      have h2 : v.s t n ≤ P.delta * v.xS n := (hv1.storage_limits t).2 n
      change a * u.s t n + b * v.s t n ≤ P.delta * (a * u.xS n + b * v.xS n)
      calc a * u.s t n + b * v.s t n ≤ a * (P.delta * u.xS n) + b * (P.delta * v.xS n) :=
        convex_comb_le ha hb h1 h2
      _ = P.delta * (a * u.xS n + b * v.xS n) := by ring
  gen_limits t := by
    refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
    · exact convex_comb_nonneg ha hb ((hu1.gen_limits t).1 g) ((hv1.gen_limits t).1 g)
    · have h1 : u.p t g ≤ P.capFactor t g * u.xP g := (hu1.gen_limits t).2 g
      have h2 : v.p t g ≤ P.capFactor t g * v.xP g := (hv1.gen_limits t).2 g
      change a * u.p t g + b * v.p t g ≤ P.capFactor t g * (a * u.xP g + b * v.xP g)
      calc a * u.p t g + b * v.p t g ≤
          a * (P.capFactor t g * u.xP g) + b * (P.capFactor t g * v.xP g) :=
        convex_comb_le ha hb h1 h2
      _ = P.capFactor t g * (a * u.xP g + b * v.xP g) := by ring
  inv_limits := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [FullDecision.add_x, FullDecision.smul_x, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have h1 : u.b i * P.xLower i ≤ u.x i := hu1.inv_limits.1 i
      have h2 : v.b i * P.xLower i ≤ v.x i := hv1.inv_limits.1 i
      change (a * u.b i + b * v.b i) * P.xLower i ≤ a * u.x i + b * v.x i
      calc (a * u.b i + b * v.b i) * P.xLower i =
          a * (u.b i * P.xLower i) + b * (v.b i * P.xLower i) := by ring
      _ ≤ a * u.x i + b * v.x i := convex_comb_le ha hb h1 h2
    · simp only [FullDecision.add_x, FullDecision.smul_x, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have h1 : u.x i ≤ u.b i * P.xUpper i := hu1.inv_limits.2 i
      have h2 : v.x i ≤ v.b i * P.xUpper i := hv1.inv_limits.2 i
      change a * u.x i + b * v.x i ≤ (a * u.b i + b * v.b i) * P.xUpper i
      calc a * u.x i + b * v.x i ≤
          a * (u.b i * P.xUpper i) + b * (v.b i * P.xUpper i) := convex_comb_le ha hb h1 h2
      _ = (a * u.b i + b * v.b i) * P.xUpper i := by ring

/-- Convexity of the fixed-binary full-scale feasible set `fullFixedBinaryFeasibleSet P bStar`. -/
theorem convex_fullFixedBinaryFeasibleSet (P : GEPProgram G N T) (bStar : Fin (G + N) → ℝ) :
    Convex ℝ (fullFixedBinaryFeasibleSet P bStar) := by
  intro u hu v hv a b ha hb hab
  rw [mem_fullFixedBinaryFeasibleSet_iff, isFullFixedBinaryFeasible_iff] at hu hv ⊢
  refine ⟨isFullContinuousFeasible_convex_comb hu.1 hv.1 ha hb hab, ?_⟩
  ext i
  change a * u.b i + b * v.b i = bStar i
  rw [congrFun hu.2 i, congrFun hv.2 i]
  exact convex_comb_const hab

/-- Convexity of the unit-interval relaxation feasible set `fullLPRelaxFeasibleSet P`. -/
theorem convex_fullLPRelaxFeasibleSet (P : GEPProgram G N T) :
    Convex ℝ (fullLPRelaxFeasibleSet P) := by
  intro u hu v hv a b ha hb hab
  rw [mem_fullLPRelaxFeasibleSet_iff, isFullLPRelaxFeasible_iff] at hu hv ⊢
  refine ⟨isFullContinuousFeasible_convex_comb hu.1 hv.1 ha hb hab, ?_⟩
  rw [Optimization.isUnitIntervalVec_iff] at hu hv ⊢
  intro i
  change 0 ≤ a * u.b i + b * v.b i ∧ a * u.b i + b * v.b i ≤ 1
  exact ⟨convex_comb_nonneg ha hb (hu.2 i).1 (hv.2 i).1,
    (convex_comb_le ha hb (hu.2 i).2 (hv.2 i).2).trans_eq (convex_comb_const hab)⟩

/-- Linearity of `fullMILPObj P` on linear combinations in `FullDecision G N T`. -/
theorem fullMILPObj_add_smul (P : GEPProgram G N T) (a b : ℝ) (u v : FullDecision G N T) :
    fullMILPObj P (a • u + b • v) = a * fullMILPObj P u + b * fullMILPObj P v := by
  rw [fullMILPObj_apply, fullMILPObj_apply, fullMILPObj_apply]
  simp only [FullDecision.add_x, FullDecision.smul_x, dotProduct, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have h1 : (∑ i : Fin (G + N), P.cInv i * (a * u.x i + b * v.x i)) =
      a * (∑ i : Fin (G + N), P.cInv i * u.x i) +
        b * (∑ i : Fin (G + N), P.cInv i * v.x i) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ t : Fin T,
      ((∑ g : Fin G, P.cP g * (a * u.p t g + b * v.p t g)) * P.delta +
        P.cNs * (a * u.dNs t + b * v.dNs t))) =
      a * (∑ t : Fin T, ((∑ g : Fin G, P.cP g * u.p t g) * P.delta + P.cNs * u.dNs t)) +
        b * (∑ t : Fin T, ((∑ g : Fin G, P.cP g * v.p t g) * P.delta + P.cNs * v.dNs t)) := by
    have hTerm : ∀ t : Fin T,
        (∑ g : Fin G, P.cP g * (a * u.p t g + b * v.p t g)) * P.delta +
          P.cNs * (a * u.dNs t + b * v.dNs t) =
        a * ((∑ g : Fin G, P.cP g * u.p t g) * P.delta + P.cNs * u.dNs t) +
          b * ((∑ g : Fin G, P.cP g * v.p t g) * P.delta + P.cNs * v.dNs t) := by
      intro t
      have hg : (∑ g : Fin G, P.cP g * (a * u.p t g + b * v.p t g)) =
          a * (∑ g : Fin G, P.cP g * u.p t g) + b * (∑ g : Fin G, P.cP g * v.p t g) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun g _ ↦ by ring
      rw [hg]; ring
    change (∑ t : Fin T, _) = _
    rw [Finset.sum_congr rfl fun t _ ↦ hTerm t, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.mul_sum]
  change (∑ i : Fin (G + N), P.cInv i * (a * u.x i + b * v.x i)) +
      (∑ t : Fin T, ((∑ g : Fin G, P.cP g * (a * u.p t g + b * v.p t g)) * P.delta +
        P.cNs * (a * u.dNs t + b * v.dNs t))) = _
  rw [h1, h2]; ring

/-- Convexity of `fullMILPObj P` on any convex set `S : Set (FullDecision G N T)`. -/
theorem convexOn_fullMILPObj (P : GEPProgram G N T) {S : Set (FullDecision G N T)}
    (hS : Convex ℝ S) : ConvexOn ℝ S (fullMILPObj P) := by
  refine ⟨hS, fun u _ v _ a b _ _ _ ↦ ?_⟩
  rw [fullMILPObj_add_smul, smul_eq_mul, smul_eq_mul]

/-- Convexity of the fixed-binary full-scale MILP subproblem objective on its feasible set. -/
theorem convexOn_fullMILPObj_fixedBinary (P : GEPProgram G N T) (bStar : Fin (G + N) → ℝ) :
    ConvexOn ℝ (fullFixedBinaryFeasibleSet P bStar) (fullMILPObj P) :=
  convexOn_fullMILPObj P (convex_fullFixedBinaryFeasibleSet P bStar)

/-- Convexity of `fullMILPObj P` on the unit-interval LP relaxation feasible set. -/
theorem convexOn_fullMILPObj_lpRelax (P : GEPProgram G N T) :
    ConvexOn ℝ (fullLPRelaxFeasibleSet P) (fullMILPObj P) :=
  convexOn_fullMILPObj P (convex_fullLPRelaxFeasibleSet P)

/-- Convexity of `fullMIQPObj P A zRef` on any convex set `S : Set (FullDecision G N T)`. -/
theorem convexOn_fullMIQPObj (P : GEPProgram G N T) (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) {S : Set (FullDecision G N T)} (hS : Convex ℝ S) :
    ConvexOn ℝ S (fullMIQPObj P A zRef) := by
  refine ⟨hS, fun u _ v _ a b ha hb hab ↦ ?_⟩
  rw [fullMIQPObj_apply, fullMIQPObj_apply, fullMIQPObj_apply, fullMILPObj_add_smul]
  have hQuad : ∑ t : Fin T,
      ‖(WithLp.toLp 2 (A.mulVec ((a • u + b • v).zOp t) - zRef t) :
        EuclideanSpace ℝ (Fin R))‖ ^ 2 ≤
      a * (∑ t : Fin T, ‖(WithLp.toLp 2 (A.mulVec (u.zOp t) - zRef t) :
          EuclideanSpace ℝ (Fin R))‖ ^ 2) +
        b * (∑ t : Fin T, ‖(WithLp.toLp 2 (A.mulVec (v.zOp t) - zRef t) :
          EuclideanSpace ℝ (Fin R))‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    simp only [norm_toLp_two_sq, FullDecision.add_zOp, FullDecision.smul_zOp, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hDiff : a * A.mulVec (u.zOp t) r + b * A.mulVec (v.zOp t) r - zRef t r =
        a * (A.mulVec (u.zOp t) r - zRef t r) + b * (A.mulVec (v.zOp t) r - zRef t r) := by
      have h1 : zRef t r = (a + b) * zRef t r := by rw [hab, one_mul]
      conv_lhs => rw [h1]
      ring
    rw [hDiff]
    have hGap : a * (A.mulVec (u.zOp t) r - zRef t r) ^ 2 +
        b * (A.mulVec (v.zOp t) r - zRef t r) ^ 2 -
        (a * (A.mulVec (u.zOp t) r - zRef t r) +
          b * (A.mulVec (v.zOp t) r - zRef t r)) ^ 2 =
        a * b * (A.mulVec (u.zOp t) r - zRef t r - (A.mulVec (v.zOp t) r - zRef t r)) ^ 2 +
          (1 - (a + b)) * (a * (A.mulVec (u.zOp t) r - zRef t r) ^ 2 +
            b * (A.mulVec (v.zOp t) r - zRef t r) ^ 2) := by ring
    rw [hab, sub_self, zero_mul, add_zero] at hGap
    have hNonneg : 0 ≤ a * b *
        (A.mulVec (u.zOp t) r - zRef t r - (A.mulVec (v.zOp t) r - zRef t r)) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  simp only [smul_eq_mul]
  linarith

/-- Convexity of the fixed-binary full-scale MIQP subproblem objective on its feasible set. -/
theorem convexOn_fullMIQPObj_fixedBinary (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (bStar : Fin (G + N) → ℝ) :
    ConvexOn ℝ (fullFixedBinaryFeasibleSet P bStar) (fullMIQPObj P A zRef) :=
  convexOn_fullMIQPObj P A zRef (convex_fullFixedBinaryFeasibleSet P bStar)

/-- Convexity of `fullMIQPObj P A zRef` on the unit-interval QP relaxation feasible set. -/
theorem convexOn_fullMIQPObj_lpRelax (P : GEPProgram G N T)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ) :
    ConvexOn ℝ (fullLPRelaxFeasibleSet P) (fullMIQPObj P A zRef) :=
  convexOn_fullMIQPObj P A zRef (convex_fullLPRelaxFeasibleSet P)

/-- Feasibility recovery: any solution to the fixed-binary full-scale subproblem with binary
investment vector from an aggregated feasible decision `zHat` is feasible for the full-scale
models. -/
theorem fixedBinary_mem_fullFeasibleSet {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} {zHat : AggDecision G N K}
    (hzHat : zHat ∈ aggFeasibleSet P clusters)
    {zSub : FullDecision G N T} (hzSub : zSub ∈ fullFixedBinaryFeasibleSet P zHat.b) :
    zSub ∈ fullFeasibleSet P :=
  (mem_fullFeasibleSet_iff).mpr
    (((mem_fullFixedBinaryFeasibleSet_iff).mp hzSub).isFullFeasible
      ((mem_aggFeasibleSet_iff).mp hzHat).2)

/-- Upper-bound soundness for the fixed-binary MILP subproblem. -/
theorem fullMILPObj_min_le_fixedBinary {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} {zHat : AggDecision G N K}
    (hzHat : zHat ∈ aggFeasibleSet P clusters)
    {zStar : FullDecision G N T}
    (hMinFull : IsMinOn (fullMILPObj P) (fullFeasibleSet P) zStar)
    {zSub : FullDecision G N T} (hzSub : zSub ∈ fullFixedBinaryFeasibleSet P zHat.b) :
    fullMILPObj P zStar ≤ fullMILPObj P zSub :=
  hMinFull (fixedBinary_mem_fullFeasibleSet hzHat hzSub)

/-- Point-free `sInf` upper-bound soundness for the fixed-binary MILP subproblem. -/
theorem sInf_fullMILPObj_le_sInf_fixedBinary {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} {zHat : AggDecision G N K}
    (hzHat : zHat ∈ aggFeasibleSet P clusters)
    (hNe : (fullFixedBinaryFeasibleSet P zHat.b).Nonempty)
    (hBdd : BddBelow (fullMILPObj P '' fullFeasibleSet P)) :
    sInf (fullMILPObj P '' fullFeasibleSet P) ≤
      sInf (fullMILPObj P '' fullFixedBinaryFeasibleSet P zHat.b) :=
  Optimization.csInf_le_csInf_of_relaxation
    (fullFixedBinaryFeasibleSet_subset_fullFeasibleSet P ((mem_aggFeasibleSet_iff).mp hzHat).2)
    hNe hBdd

/-- Upper-bound soundness for the fixed-binary MIQP subproblem. -/
theorem fullMIQPObj_min_le_fixedBinary {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} {zHat : AggDecision G N K}
    (hzHat : zHat ∈ aggFeasibleSet P clusters)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} {zRef : Fin T → Fin R → ℝ}
    {zBarStar : FullDecision G N T}
    (hMinFull : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zBarStar)
    {zSub : FullDecision G N T} (hzSub : zSub ∈ fullFixedBinaryFeasibleSet P zHat.b) :
    fullMIQPObj P A zRef zBarStar ≤ fullMIQPObj P A zRef zSub :=
  hMinFull (fixedBinary_mem_fullFeasibleSet hzHat hzSub)

/-- Point-free `sInf` upper-bound soundness for the fixed-binary MIQP subproblem. -/
theorem sInf_fullMIQPObj_le_sInf_fixedBinary {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} {zHat : AggDecision G N K}
    (hzHat : zHat ∈ aggFeasibleSet P clusters)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (hNe : (fullFixedBinaryFeasibleSet P zHat.b).Nonempty)
    (hBdd : BddBelow (fullMIQPObj P A zRef '' fullFeasibleSet P)) :
    sInf (fullMIQPObj P A zRef '' fullFeasibleSet P) ≤
      sInf (fullMIQPObj P A zRef '' fullFixedBinaryFeasibleSet P zHat.b) :=
  Optimization.csInf_le_csInf_of_relaxation
    (fullFixedBinaryFeasibleSet_subset_fullFeasibleSet P ((mem_aggFeasibleSet_iff).mp hzHat).2)
    hNe hBdd

/-- Two-sided MILP bound sandwich at a single time-series aggregation step. -/
theorem milp_sandwich_of_agg_and_fixedBinary {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {zStar : FullDecision G N T} (hzStar : zStar ∈ fullFeasibleSet P)
    (hMinFull : IsMinOn (fullMILPObj P) (fullFeasibleSet P) zStar)
    {zHatStar : AggDecision G N K} (hzHatStar : zHatStar ∈ aggFeasibleSet P clusters)
    (hMinAgg : IsMinOn (aggMILPObj P clusters) (aggFeasibleSet P clusters) zHatStar)
    {zSub : FullDecision G N T} (hzSub : zSub ∈ fullFixedBinaryFeasibleSet P zHatStar.b) :
    aggMILPObj P clusters zHatStar ≤ fullMILPObj P zStar ∧
      fullMILPObj P zStar ≤ fullMILPObj P zSub :=
  ⟨(aggMILPObj_min_le_fullMILPObj hC hzStar hMinFull hzHatStar hMinAgg).2.2,
    fullMILPObj_min_le_fixedBinary hzHatStar hMinFull hzSub⟩

/-- Two-sided MIQP bound sandwich at a single time-series aggregation step under
`IsStateIndependentMatrix A`. -/
theorem miqp_sandwich_of_agg_and_fixedBinary_of_isStateIndependentMatrix {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} (hA : IsStateIndependentMatrix A)
    {zRef : Fin T → Fin R → ℝ}
    {zBarStar : FullDecision G N T} (hzBarStar : zBarStar ∈ fullFeasibleSet P)
    (hMinFull : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zBarStar)
    {zHatBarStar : AggDecision G N K} (hzHatBarStar : zHatBarStar ∈ aggFeasibleSet P clusters)
    (hMinAgg : IsMinOn (aggMIQPObj P clusters A zRef) (aggFeasibleSet P clusters) zHatBarStar)
    {zSub : FullDecision G N T} (hzSub : zSub ∈ fullFixedBinaryFeasibleSet P zHatBarStar.b) :
    aggMIQPObj P clusters A zRef zHatBarStar ≤ fullMIQPObj P A zRef zBarStar ∧
      fullMIQPObj P A zRef zBarStar ≤ fullMIQPObj P A zRef zSub :=
  ⟨(aggMIQPObj_min_le_fullMIQPObj_of_isStateIndependentMatrix hC hA hzBarStar hMinFull
      hzHatBarStar hMinAgg).2.2,
    fullMIQPObj_min_le_fixedBinary hzHatBarStar hMinFull hzSub⟩

/-- Two-sided MIQP bound sandwich for the cluster-average-state aggregated model and arbitrary
penalty matrix `A`. -/
theorem miqp_avgState_sandwich_of_agg_and_fixedBinary {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} {zRef : Fin T → Fin R → ℝ}
    {zBarStar : FullDecision G N T} (hzBarStar : zBarStar ∈ fullFeasibleSet P)
    (hMinFull : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zBarStar)
    {wStar : AggAvgStateDecision G N K} (hwStar : wStar ∈ aggAvgStateFeasibleSet P clusters)
    (hMinAgg : IsMinOn (aggAvgStateMIQPObj P clusters A zRef)
      (aggAvgStateFeasibleSet P clusters) wStar)
    {zSub : FullDecision G N T} (hzSub : zSub ∈ fullFixedBinaryFeasibleSet P wStar.base.b) :
    aggAvgStateMIQPObj P clusters A zRef wStar ≤ fullMIQPObj P A zRef zBarStar ∧
      fullMIQPObj P A zRef zBarStar ≤ fullMIQPObj P A zRef zSub :=
  ⟨(aggAvgStateMIQPObj_min_le_fullMIQPObj hC hzBarStar hMinFull hwStar hMinAgg).2.2,
    fullMIQPObj_min_le_fixedBinary ((mem_aggAvgStateFeasibleSet_iff).mp hwStar).1 hMinFull hzSub⟩

end ConvexityAndUpperBounds

end Papers.arxiv_2510_09357
