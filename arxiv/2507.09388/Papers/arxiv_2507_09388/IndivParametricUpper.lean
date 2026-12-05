module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09388.IndivStep3
public import Papers.arxiv_2507_09388.Privacy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Analysis.Convex.Strong
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Individual-DP Parametric $\ell_\infty$ Upper Bound

Formalizes the individual-DP perturbed MLE coordinatewise $\ell_\infty$ convergence guarantee,
exact top-$k$ recovery, and full-ranking union bound under the repaired regularization parameter
$\gamma = c_0 \sqrt{(2 m L / n) \log n}$ for *Optimal Differentially Private Ranking from
Pairwise Comparisons* (`arXiv:2507.09388`). The literal-$\gamma$ Paley--Zygmund counterexample
lives in `Papers.arxiv_2507_09388.IndivPaleyZygmund`.

## Main declarations

- `Papers.arxiv_2507_09388.indiv_fixedPoint_linf`: high-probability $\ell_\infty$ fixed-point
  bound in the large-sample regime $n^4 < S$.
- `Papers.arxiv_2507_09388.prop_idp_linf_accuracy`,
  `Papers.arxiv_2507_09388.prop_idp_linf_accuracy_of_ge_one`: $\ell_\infty$ accuracy bounds
  parameterized by the Laplace noise scale $\lambda$.
- `Papers.arxiv_2507_09388.thm_idp_linf`, `Papers.arxiv_2507_09388.thm_idp_linf_explicit`:
  repaired Theorem 3.1 ($\ell_\infty$ convergence and $(\varepsilon, 0)$-individual DP at
  $\gamma = c_0 \sqrt{(2 m L / n) \log n}$).
- `Papers.arxiv_2507_09388.indiv_parametric_exact_recovery`,
  `Papers.arxiv_2507_09388.indiv_parametric_full_ranking`: exact top-$k$ and full-ranking
  corollaries.

## Source correspondence

From `arXiv:2507.09388`:
- `3_Individual_Privacy.tex`: Theorem `\label{thm:idp-linf}`.
- `7_Proofs_Individual_Privacy.tex`: proof of Theorem `\label{thm:idp-linf}`.

## Formalization Notes

At the literal regularization parameter $\gamma = 8 L \kappa_2 / \varepsilon$ stated in
`3_Individual_Privacy.tex` (with $\lambda = 8 L \kappa_1 / \varepsilon$), the $\ell_\infty$
estimation error fails to vanish as $m \to \infty$, exceeding $\kappa_1 / (4 \kappa_2 \sqrt{n})$
with probability at least $1 / 64$ (proved in `IndivPaleyZygmund.lean`,
`not_thm_idp_linf_literal_gamma`). Replacing $\gamma$ by $c_0 \sqrt{(2 m L / n) \log n}$
restores both $(\varepsilon, 0)$-individual DP and the claimed convergence rate in `thm_idp_linf`
and `thm_idp_linf_explicit`, along with the downstream recovery guarantees
`indiv_parametric_exact_recovery` and `indiv_parametric_full_ranking`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_09388

private lemma le_of_sq_le_sq_nn {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

private lemma abs_apply_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := le_of_sq_le_sq_nn (by
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (norm_nonneg x)

private lemma norm_ofLp_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.ofLp x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ by
    rw [Real.norm_eq_abs]; exact abs_apply_le_norm x i

private lemma continuous_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuous_perpNoise {n : ℕ} : Continuous (@perpNoise n) := by
  rw [show (@perpNoise n) = fun w ↦
      w - ((∑ i : Fin n, w i) / (n : ℝ)) • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) from
    funext perpNoise_def]
  exact continuous_id.sub (((continuous_sum Finset.univ fun i _ ↦
    (EuclideanSpace.proj i).continuous).div_const (n : ℝ)).smul continuous_const)

private lemma log_gt_one_of_three_le {n : ℕ} (hn3 : 3 ≤ n) : 1 < Real.log n := by
  have hexp : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le
    (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)) (by exact_mod_cast hn3)
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp

private lemma sixteen_mul_log_le_of_160_le {n : ℕ} (hn160 : 160 ≤ n) :
    16 * Real.log n ≤ n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn20 : (0 : ℝ) < (n : ℝ) / 20 := by positivity
  have hexp3 : (20 : ℝ) < Real.exp 3 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; nlinarith [sq_nonneg (Real.exp 1)]
  have hlog20 : Real.log 20 < 3 := by
    simpa only [Real.log_exp] using Real.log_lt_log (by norm_num) hexp3
  have hlog_n : Real.log n = Real.log 20 + Real.log ((n : ℝ) / 20) := by
    rw [← Real.log_mul (by norm_num) hn20.ne']; congr 1; ring
  have hsub := Real.log_le_sub_one_of_pos hn20
  have hn160r : (160 : ℝ) ≤ n := by exact_mod_cast hn160
  linarith

private lemma indivRate₂_nonneg {n m L : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ indivRate₂ n m L lam := by
  have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [indivRate₂_def]; positivity

/-- **Large-sample fixed-point $\ell_\infty$ bound**: when $n^4 < S$ and $n$ exceeds the explicit
threshold, the perturbed MLE $\widetilde{\theta}_{\perp}$ satisfies the $\ell_\infty$ bound
`consts.C₄ * indivRate₂ n m L lam` (simultaneously with `IndivBaseEvents`) with failure probability
at most `15 * n ^ (-9 : ℤ) + 3 * n ^ (-8 : ℤ)` (and hence `≤ 18 * n ^ (-5 : ℤ)`). -/
theorem indiv_fixedPoint_linf {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn160 : 160 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hN1 : (64 * (6 * κ₁ + 18 * (κ₁ + κ₁ ^ 2) + c₀) * κ₂ : ℝ) ≤ n)
    (hN2 : (1152 * κ₁ * κ₂ * (L : ℝ) : ℝ) ≤ n) (hlam : 0 < lam)
    (hlam_up : lam ≤ 8 * (L : ℝ) * κ₁ * Real.sqrt (Real.log n))
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n)
    (hS_big : (n : ℝ) ^ 4 < 2 * (m * L : ℝ) / n)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n) :
    let γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
    ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
        (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
      { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
        ¬ (IndivBaseEvents F κ₁ lam θs q.1 q.2 ∧
          ‖WithLp.ofLp
            (objPerturbMinimizer (indivNegLogLik F q.1) γ (perpNoise q.2) - θs)‖ ≤
            consts.C₄ * indivRate₂ n m L lam) } ≤
      15 * (n : ℝ) ^ (-9 : ℤ) + 3 * (n : ℝ) ^ (-8 : ℤ) := by
  let ρ := parametricProbMatrix F θs; have hρ := isPairwiseProbMatrix_parametric hF θs
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) (by omega) hρ
  have _ := isProbabilityMeasure_laplaceEuclideanMeasure hlam (0 : EuclideanSpace ℝ (Fin n))
  let μD := indivDataMeasure m L ρ
  let μw := laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam; let P := μD.prod μw
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hS_pos : 0 < S := div_pos (mul_pos two_pos (by exact_mod_cast Nat.mul_pos hm hL)) hn_pos
  have hγ_pos : 0 < γ := mul_pos hc₀ (Real.sqrt_pos.mpr (mul_pos hS_pos hlog_pos))
  have hn_log : 16 * Real.log n ≤ n := sixteen_mul_log_le_of_160_le hn160
  have hmL120 : 120 * (n : ℝ) * Real.log n ≤ (m * L : ℝ) := by
    have hS1 : consts.c₁_thresh * Real.log n ≤ S := ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left 1 lam) consts.c₁_pos.le) hlog_pos.le).trans_eq'
      (by ring)).trans hS
    have := (le_div_iff₀ hn_pos).mp ((mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans consts.c₁_ge) hlog_pos.le).trans hS1)
    linarith
  have hmL100 : 100 * (n : ℝ) * Real.log n ≤ (m * L : ℝ) := by nlinarith [mul_pos hlog_pos hn_pos]
  let vFun (item : Fin n) (q : IndivOutView n m L item × EuclideanSpace ℝ (Fin n)) :=
    objPerturbMinimizer (indivLOONegLogLik F (indivOutReconstruct (by omega) item q.1) item θs)
      γ (perpNoise q.2)
  have hv_meas (item : Fin n) : Measurable (vFun item) := by
    have hcont (y : IndivOutView n m L item) : Continuous fun w : EuclideanSpace ℝ (Fin n) ↦
        vFun item (y, w) := by
      change Continuous (objPerturbMinimizer
        (indivLOONegLogLik F (indivOutReconstruct (by omega) item y) item θs) γ ∘ perpNoise)
      exact (continuous_objPerturbMinimizer (convexOn_indivLOONegLogLik hF _ item θs)
        ((contDiff_indivLOONegLogLik hF _ item θs).differentiable (by norm_num)) hγ_pos).comp
        continuous_perpNoise
    intro s hs
    rw [show (vFun item) ⁻¹' s = ⋃ y : IndivOutView n m L item,
        ({y} : Set _) ×ˢ { w | vFun item (y, w) ∈ s } by ext ⟨y, w⟩; simp]
    exact MeasurableSet.iUnion fun y ↦ (measurableSet_indivOutView_singleton item y).prod
      (hs.preimage (hcont y).measurable)
  let E_reg : Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n)) :=
    { q | ¬ IndivPairRegEvent n m L F θs q.1 }
  let E_spec : Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n)) :=
    { q | ¬ (IndivDegreeEvent q.1 ∧ IndivHessianEvent q.1) }
  let E_grad : Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n)) :=
    { q | ¬ IndivGradEvent F κ₁ θs q.1 }
  let E_lap : Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n)) :=
    { q | ¬ LaplaceEvent lam q.2 }
  let E_item (item : Fin n) : Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n)) :=
    { q | IndivPairRegEvent n m L F θs q.1 ∧
      (9 * κ₁ + 6 * κ₁ ^ 2 * ‖WithLp.ofLp (vFun item (indivOutView item q.1, q.2) - θs)‖) *
        Real.sqrt (S * Real.log n) <
        |gradient (indivNegLogLik F q.1) (vFun item (indivOutView item q.1, q.2)) item -
          gradient (indivLOONegLogLik F q.1 item θs)
            (vFun item (indivOutView item q.1, q.2)) item| }
  have hsub : { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
      ¬ (IndivBaseEvents F κ₁ lam θs q.1 q.2 ∧
        ‖WithLp.ofLp (objPerturbMinimizer (indivNegLogLik F q.1) γ (perpNoise q.2) - θs)‖ ≤
          consts.C₄ * indivRate₂ n m L lam) } ⊆
      E_reg ∪ (E_spec ∪ (E_grad ∪ (E_lap ∪ ⋃ item : Fin n, E_item item))) := by
    intro ⟨D, w⟩ hbad; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
      E_reg, E_spec, E_grad, E_lap, E_item]
    by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3, h4, h5⟩
    have hbase : IndivBaseEvents F κ₁ lam θs D w :=
      (indivBaseEvents_iff).mpr ⟨h1, h2.1, h2.2, h3, h4⟩
    have hθp_bd := fixedPoint_norm_indivNegLogLik_le hF hc₀ hn160 hm hL hN1 hN2 hS_big hlam_up
      hθs h2.2 h3 h4
    have hθp_s1 := fixedPoint_step1 hF hc₀ consts (by omega) hm hL hlam hS hθs h2.1 h2.2 h3 h4
      hθp_bd
    have hv_bd (item : Fin n) := fixedPoint_norm_indivLOONegLogLik_le hF hc₀ hn160 hm hL hN1 hN2
      hS_big hlam_up hθs h1 h3 h4 item
    have hv_eq (item : Fin n) : vFun item (indivOutView item D, w) =
        objPerturbMinimizer (indivLOONegLogLik F D item θs) γ (perpNoise w) := by
      simp only [vFun, indivLOONegLogLik_indivOutReconstruct (by omega : 2 ≤ n) F item θs D]
    have hv_s4 (item : Fin n) := fixedPoint_step4 hF hc₀ consts (by omega) hm hL hlam hS hθs
      h1 h2.1 h2.2 item hθp_bd (hv_bd item) (by simpa only [hv_eq item] using h5 item h1)
    have hv_s3 (item : Fin n) := fixedPoint_step3 hF hc₀ consts (by omega) hm hL hlam hS hθs h4
      item (hv_bd item) hθp_s1 (hv_s4 item)
    have hr₂ := indivRate₂_nonneg (n := n) (m := m) (L := L) (by omega) hlam.le
    have hnorm : ‖WithLp.ofLp
        (objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w) - θs)‖ ≤
        consts.C₄ * indivRate₂ n m L lam := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg consts.C₄_pos.le hr₂)).mpr fun item ↦ ?_
      rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, consts.C₄_eq]
      have hdiff : |objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w) item -
          objPerturbMinimizer (indivLOONegLogLik F D item θs) γ (perpNoise w) item| ≤
          consts.C₃ * indivRate₂ n m L lam := by
        rw [abs_sub_comm]; exact (abs_apply_le_norm _ item).trans (hv_s4 item)
      have htri : |objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w) item - θs item| ≤
          |objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w) item -
            objPerturbMinimizer (indivLOONegLogLik F D item θs) γ (perpNoise w) item| +
          |objPerturbMinimizer (indivLOONegLogLik F D item θs) γ (perpNoise w) item - θs item| := by
        simpa only [sub_add_sub_cancel] using abs_sub_le _ _ _
      linarith only [htri, hdiff, hv_s3 item]
    exact hbad ⟨hbase, hnorm⟩
  have hpow10_9 : (n : ℝ) ^ (-10 : ℤ) ≤ (n : ℝ) ^ (-9 : ℤ) := by
    have hpow : (n : ℝ) ^ (9 : ℤ) ≤ (n : ℝ) ^ (10 : ℤ) := by
      norm_cast; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    simpa only [zpow_neg] using inv_anti₀ (by positivity) hpow
  have hfst (A : Set (IndivDataset n m L)) : P.real (Prod.fst ⁻¹' A) = μD.real A :=
    (measurePreserving_fst (μ := μD) (ν := μw)).measureReal_preimage
      (measurableSet_indivDataset A).nullMeasurableSet
  have hP_reg : P.real E_reg ≤ 8 * (n : ℝ) ^ (-9 : ℤ) :=
    (hfst { D | ¬ IndivPairRegEvent n m L F θs D }).symm ▸
      ((indivPairRegEvent_concentration hF (by omega) hm hL hmL100 θs).trans
        (mul_le_mul_of_nonneg_left hpow10_9 (by norm_num)))
  have hP_spec : P.real E_spec ≤ 3 * (n : ℝ) ^ (-9 : ℤ) :=
    (hfst { D | ¬ (IndivDegreeEvent D ∧ IndivHessianEvent D) }).symm ▸
      (indivSpectrum_concentration (by omega) hm hL hmL120 hρ)
  have hP_grad : P.real E_grad ≤ 2 * (n : ℝ) ^ (-9 : ℤ) :=
    (hfst { D | ¬ IndivGradEvent F κ₁ θs D }).symm ▸
      ((indivGrad_concentration hF (by omega) hm hL hmL100 θs).trans
        (mul_le_mul_of_nonneg_left hpow10_9 (by norm_num)))
  have hP_lap : P.real E_lap ≤ 3 * (n : ℝ) ^ (-8 : ℤ) := by
    rw [show E_lap = Prod.snd ⁻¹' { w | ¬ LaplaceEvent lam w } from rfl,
      (measurePreserving_snd (μ := μD) (ν := μw)).measureReal_preimage
        (measurableSet_not_laplaceEvent lam).nullMeasurableSet]
    exact laplace_tail_bound (by omega) hn_log hlam
  have hP_items : P.real (⋃ item : Fin n, E_item item) ≤ 2 * (n : ℝ) ^ (-9 : ℤ) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun item _ ↦ indivLOO_coord_gradDiff_concentration_data hF (by omega)
      hm hL hmL100 θs item (vFun item) (hv_meas item)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
      ← zpow_one_add₀ hn_pos.ne', show (1 : ℤ) + (-11 : ℤ) = (-10 : ℤ) by norm_num]
    exact mul_le_mul_of_nonneg_left hpow10_9 (by norm_num)
  have hU := (measureReal_mono hsub).trans <| (measureReal_union_le _ _).trans <|
    add_le_add hP_reg <| (measureReal_union_le _ _).trans <| add_le_add hP_spec <|
    (measureReal_union_le _ _).trans <| add_le_add hP_grad <|
    (measureReal_union_le _ _).trans <| add_le_add hP_lap hP_items
  linarith only [hU]

/-! ### Part 2: Repaired Theorem 3.1 and top-$k$ / full-ranking corollaries -/

private lemma sqrt_le_self_of_one_le {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n ≤ n :=
  Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, by
    rw [sq]; exact le_mul_of_one_le_left (Nat.cast_nonneg n) (by exact_mod_cast hn)⟩

private lemma norm_paramBall_le_sqrt {n : ℕ} {θs : EuclideanSpace ℝ (Fin n)}
    (hθs : θs ∈ ParamBall n) : ‖θs‖ ≤ Real.sqrt n := by
  refine le_of_sq_le_sq_nn ?_ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ (sq_abs _).symm.le.trans
    ((pow_le_pow_left₀ (abs_nonneg _) ((mem_paramBall_iff.mp hθs).1 i) 2).trans_eq
      (one_pow 2))).trans_eq (by simp)

private lemma norm_le_sqrt_mul_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ Real.sqrt n * ‖WithLp.ofLp x‖ := le_of_sq_le_sq_nn (by
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  refine (Finset.sum_le_sum (g := fun _ ↦ ‖WithLp.ofLp x‖ ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x) i) 2) (by positivity)

private lemma indivRate₂_ge_inv_sq_of_S_le {n m L : ℕ} (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    {lam : ℝ} (hlam : 0 ≤ lam) (hS_le : 2 * (m * L : ℝ) / n ≤ (n : ℝ) ^ 4) :
    ((n : ℝ) ^ 2)⁻¹ ≤ indivRate₂ n m L lam := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hL_pos : (0 : ℝ) < L := by positivity
  have hlog_gt1 : 1 < Real.log n := log_gt_one_of_three_le hn3
  set S : ℝ := 2 * (m * L : ℝ) / n
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have h1 : ((n : ℝ) ^ 2)⁻¹ ≤ Real.sqrt (Real.log n / S) := by
    refine le_of_sq_le_sq_nn ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity), inv_pow,
      show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring, le_div_iff₀ hS_pos]
    have hS_n4 : ((n : ℝ) ^ 4)⁻¹ * S ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hS_le
    exact hS_n4.trans hlog_gt1.le
  rw [indivRate₂_def]
  exact h1.trans (le_add_of_nonneg_right (by positivity))

private lemma exp_neg_four_mul_le_inv_five_pow_six {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(4 * (n : ℝ))) ≤ (5 * (n : ℝ) ^ 6)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpow := Real.pow_div_factorial_le_exp (4 * (n : ℝ)) (by positivity) 6
  have hle : 5 * (n : ℝ) ^ 6 ≤ Real.exp (4 * (n : ℝ)) := by
    have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hfac, mul_pow] at hpow
    have h1 : 5 * (n : ℝ) ^ 6 ≤ (4 : ℝ) ^ 6 * (n : ℝ) ^ 6 / 720 := by
      rw [le_div_iff₀ (by norm_num)]
      have hn6 : 0 ≤ (n : ℝ) ^ 6 := by positivity
      linarith
    exact h1.trans hpow
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) hle

private lemma norm_indivGDIter_sub_perpMLE_le {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hceil : Nat.ceil (6 * κ₁ / c₀ + 9 * Real.sqrt 2 / c₀ + 1) + 1 ≤ n)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n) {lam : ℝ} (hlam : 0 < lam)
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n)
    (hS_le : 2 * (m * L : ℝ) / n ≤ (n : ℝ) ^ 4)
    {D : IndivDataset n m L} {w : EuclideanSpace ℝ (Fin n)}
    (hbase : IndivBaseEvents F κ₁ lam θs D w) :
    let S := 2 * (m * L : ℝ) / n
    let γ := c₀ * Real.sqrt (S * Real.log n)
    ‖WithLp.ofLp
        (indivPerturbedMLE F γ D (perpNoise w) -
          indivGDIter F D γ (indivEta n m L γ consts.Mcoef) (perpNoise w) θs
            (Nat.ceil (4 * (1 + consts.Mcoef / c₀) * (n : ℝ) ^ 4)))‖ ≤
      indivRate₂ n m L lam := by
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_gt1 : 1 < Real.log n := log_gt_one_of_three_le hn3
  have hlog_pos : 0 < Real.log n := by linarith only [hlog_gt1]
  have hS_pos : 0 < S := div_pos (mul_pos two_pos (by exact_mod_cast Nat.mul_pos hm hL)) hn_pos
  have hc₁_240 : (240 : ℝ) ≤ consts.c₁_thresh := (le_max_right _ _).trans consts.c₁_ge
  have hS1 : consts.c₁_thresh * Real.log n ≤ S :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right consts.c₁_pos.le (le_max_left 1 lam))
      hlog_pos.le).trans hS
  have hS_ge_240 : 240 ≤ S := by
    have h240 : (240 : ℝ) * 1 ≤ consts.c₁_thresh * Real.log n :=
      mul_le_mul hc₁_240 hlog_gt1.le zero_le_one (by positivity)
    linarith only [h240, hS1]
  have hsqrt_ge1 : 1 ≤ Real.sqrt (S * Real.log n) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le
      (by linarith only [hS_ge_240]) hlog_gt1.le)
  have hγ_ge_c₀ : c₀ ≤ γ := le_mul_of_one_le_right hc₀.le hsqrt_ge1
  have hγ_pos : 0 < γ := hc₀.trans_le hγ_ge_c₀
  set M : ℝ := consts.Mcoef * S
  have hM_pos : 0 < M := mul_pos (consts.Mcoef_pos hF) hS_pos
  set T : ℕ := Nat.ceil (4 * (1 + consts.Mcoef / c₀) * (n : ℝ) ^ 4)
  have hbase' := indivBaseEvents_iff.mp hbase
  have hdiff_c2 := contDiff_indivNegLogLik hF D
  have hconv := convexOn_indivNegLogLik hF D
  have hupper : ∀ v u : EuclideanSpace ℝ (Fin n), inner ℝ u (Matrix.toEuclideanLin
      (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
        (indivNegLogLik F D) v) u) ≤ M * ‖u‖ ^ 2 := fun v u ↦ by
    refine (indivNegLogLik_hessian_upper_of_indivDegreeEvent hF hbase'.2.1 (by omega) v u).trans ?_
    have hκ₂ : 3 * κ₂ ≤ consts.Mcoef := by
      rw [consts.Mcoef_eq]; linarith [sq_nonneg κ₁, hF.κ₂_pos]
    rw [show 3 * κ₂ * (2 * (m : ℝ) * (L : ℝ) / (n : ℝ)) * ‖u‖ ^ 2 =
        (3 * κ₂) * S * ‖u‖ ^ 2 by dsimp [S]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ₂ hS_pos.le) (sq_nonneg _)
  have hgd := norm_perturbedGDIter_sub_minimizer_le hdiff_c2 hconv hγ_pos hM_pos.le hupper
    (perpNoise w) θs T
  have hη_eq : (γ + M)⁻¹ = indivEta n m L γ consts.Mcoef := by rw [indivEta_def]
  rw [hη_eq, ← indivGDIter_def, ← indivPerturbedMLE_def] at hgd
  have hn1_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hn_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hn1_sq hn_pos.le
      _ = (n : ℝ) ^ 3 := by ring
  have hn2_n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
      _ = (n : ℝ) ^ 3 := by ring
  have hrt_log : 1 ≤ Real.sqrt (Real.log n) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt hlog_gt1.le
  have hS_div_le : S / Real.sqrt (S * Real.log n) ≤ Real.sqrt S := by
    rw [Real.sqrt_mul hS_pos.le,
      div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hS_pos) (Real.sqrt_pos.mpr hlog_pos))]
    calc S = Real.sqrt S * Real.sqrt S := (Real.mul_self_sqrt hS_pos.le).symm
      _ ≤ Real.sqrt S * (Real.sqrt S * Real.sqrt (Real.log n)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.sqrt_nonneg _) hrt_log)
            (Real.sqrt_nonneg _)
  have hrtS_n2 : Real.sqrt S ≤ (n : ℝ) ^ 2 := by
    refine le_of_sq_le_sq_nn ?_ (by positivity)
    rw [Real.sq_sqrt hS_pos.le, show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring]
    exact hS_le
  have hγM_le : γ + M ≤ ((1 + consts.Mcoef / c₀) * (n : ℝ) ^ 3) * γ := by
    have h1 : γ ≤ (n : ℝ) ^ 3 * γ :=
      le_mul_of_one_le_left hγ_pos.le (one_le_pow₀ hn1)
    have hrt0 : Real.sqrt (S * Real.log n) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hS_pos hlog_pos)).ne'
    have hMc_nn : 0 ≤ consts.Mcoef / c₀ := div_nonneg (consts.Mcoef_pos hF).le hc₀.le
    have h2 : M ≤ (consts.Mcoef / c₀ * (n : ℝ) ^ 3) * γ := by
      calc M = (consts.Mcoef / c₀) * (S / Real.sqrt (S * Real.log n)) * γ := by
            dsimp only [M, γ]; field_simp [hc₀.ne', hrt0]
        _ ≤ (consts.Mcoef / c₀) * Real.sqrt S * γ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_div_le hMc_nn) hγ_pos.le
        _ ≤ (consts.Mcoef / c₀) * (n : ℝ) ^ 2 * γ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrtS_n2 hMc_nn) hγ_pos.le
        _ ≤ (consts.Mcoef / c₀) * (n : ℝ) ^ 3 * γ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn2_n3 hMc_nn) hγ_pos.le
        _ = (consts.Mcoef / c₀ * (n : ℝ) ^ 3) * γ := by ring
    linarith only [h1, h2, show (n : ℝ) ^ 3 * γ + (consts.Mcoef / c₀ * (n : ℝ) ^ 3) * γ =
      ((1 + consts.Mcoef / c₀) * (n : ℝ) ^ 3) * γ by ring]
  have hexp_arg : -(T : ℝ) * γ / (γ + M) ≤ -(4 * (n : ℝ)) := by
    rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    calc 4 * (n : ℝ) * (γ + M)
        ≤ 4 * (n : ℝ) * (((1 + consts.Mcoef / c₀) * (n : ℝ) ^ 3) * γ) :=
          mul_le_mul_of_nonneg_left hγM_le (by positivity)
      _ = (4 * (1 + consts.Mcoef / c₀) * (n : ℝ) ^ 4) * γ := by ring
      _ ≤ (T : ℝ) * γ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hγ_pos.le
  have hinit : ‖θs - indivPerturbedMLE F γ D (perpNoise w)‖ ≤ 2 * (n : ℝ) ^ 4 := by
    have h0 := norm_sub_objPerturbMinimizer_le hdiff_c2 hconv hγ_pos (perpNoise w) θs
    rw [← indivPerturbedMLE_def] at h0
    have hgrad_bd : γ⁻¹ * ‖gradient (indivNegLogLik F D) θs‖ ≤ (6 * κ₁ / c₀) * (n : ℝ) := by
      have hg := indivGradEvent_iff.mp hbase'.2.2.2.1
      have h33 : Real.sqrt 33 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hrt0 : Real.sqrt (S * Real.log n) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos hS_pos hlog_pos)).ne'
      rw [show 2 * (m : ℝ) * (L : ℝ) * Real.log n = (n : ℝ) * (S * Real.log n) by
          dsimp [S]; field_simp [hn_pos.ne'], Real.sqrt_mul hn_pos.le] at hg
      have hκ₁_nn : 0 ≤ κ₁ := hF.κ₁_pos.le
      calc γ⁻¹ * ‖gradient (indivNegLogLik F D) θs‖
          ≤ γ⁻¹ * (Real.sqrt 33 * κ₁ * (Real.sqrt n * Real.sqrt (S * Real.log n))) :=
            mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hγ_pos.le)
        _ = (Real.sqrt 33 * κ₁ / c₀) * Real.sqrt n := by
            dsimp only [γ]; field_simp [hc₀.ne', hrt0]
        _ ≤ (6 * κ₁ / c₀) * (n : ℝ) :=
            mul_le_mul (by gcongr) (sqrt_le_self_of_one_le (by omega))
              (Real.sqrt_nonneg _) (by positivity [hF.κ₁_pos])
    have hw_bd : γ⁻¹ * ‖perpNoise w‖ ≤ (9 * Real.sqrt 2 / c₀) * (n : ℝ) ^ 3 := by
      have hpi : ‖w.ofLp‖ ≤ 9 * lam * Real.log n :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
          (Real.norm_eq_abs _).symm ▸ (laplaceEvent_iff.mp hbase'.2.2.2.2).2 i
      have hpn : ‖perpNoise w‖ ≤ 9 * Real.sqrt n * lam * Real.log n :=
        (norm_perpNoise_le w).trans ((norm_le_sqrt_mul_ofLp w).trans
          ((mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg _)).trans_eq (by ring)))
      have hc₁_ge1 : 1 ≤ consts.c₁_thresh := by linarith [hc₁_240]
      have hlam_c₁ : lam ≤ consts.c₁_thresh * max 1 lam :=
        (le_max_right 1 lam).trans (le_mul_of_one_le_left (by positivity) hc₁_ge1)
      have hlam_log : lam * Real.log n ≤ S :=
        (mul_le_mul_of_nonneg_right hlam_c₁ hlog_pos.le).trans hS
      have hS_rt_le : Real.sqrt S ≤ Real.sqrt 2 * (n : ℝ) ^ 2 :=
        hrtS_n2.trans (le_mul_of_one_le_left (by positivity)
          (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)))
      have h9s : 9 * Real.sqrt n * lam * Real.log n ≤ 9 * Real.sqrt n * S := by
        calc 9 * Real.sqrt n * lam * Real.log n
            = (9 * Real.sqrt n) * (lam * Real.log n) := by ring
          _ ≤ (9 * Real.sqrt n) * S := mul_le_mul_of_nonneg_left hlam_log (by positivity)
      calc γ⁻¹ * ‖perpNoise w‖
          ≤ γ⁻¹ * (9 * Real.sqrt n * lam * Real.log n) :=
            mul_le_mul_of_nonneg_left hpn (inv_nonneg.mpr hγ_pos.le)
        _ ≤ γ⁻¹ * (9 * Real.sqrt n * S) :=
            mul_le_mul_of_nonneg_left h9s (inv_nonneg.mpr hγ_pos.le)
        _ = (9 / c₀) * (Real.sqrt n * (S / Real.sqrt (S * Real.log n))) := by
            dsimp only [γ]; ring
        _ ≤ (9 / c₀) * (Real.sqrt n * Real.sqrt S) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hS_div_le (Real.sqrt_nonneg _)) (by positivity)
        _ ≤ (9 / c₀) * ((n : ℝ) * (Real.sqrt 2 * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (sqrt_le_self_of_one_le (by omega)) hS_rt_le (Real.sqrt_nonneg _)
                hn_pos.le) (by positivity)
        _ = (9 * Real.sqrt 2 / c₀) * (n : ℝ) ^ 3 := by ring
    have hθ_bd : ‖θs‖ ≤ (n : ℝ) :=
      (norm_paramBall_le_sqrt hθs).trans (sqrt_le_self_of_one_le (by omega))
    have hκ_ceil : 6 * κ₁ / c₀ + 9 * Real.sqrt 2 / c₀ + 1 ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil (6 * κ₁ / c₀ + 9 * Real.sqrt 2 / c₀ + 1) ≤ n))
    have hn1_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    have hn_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hn1_sq hn_pos.le
        _ = (n : ℝ) ^ 3 := by ring
    have hrhs : γ⁻¹ * (‖gradient (indivNegLogLik F D) θs‖ + γ * ‖θs‖ + ‖perpNoise w‖) =
        γ⁻¹ * ‖gradient (indivNegLogLik F D) θs‖ + ‖θs‖ + γ⁻¹ * ‖perpNoise w‖ := by
      field_simp [hγ_pos.ne']
    have hk₁_nn : 0 ≤ 6 * κ₁ / c₀ := by positivity [hF.κ₁_pos]
    calc ‖θs - indivPerturbedMLE F γ D (perpNoise w)‖
        ≤ γ⁻¹ * (‖gradient (indivNegLogLik F D) θs‖ + γ * ‖θs‖ + ‖perpNoise w‖) := h0
      _ = γ⁻¹ * ‖gradient (indivNegLogLik F D) θs‖ + ‖θs‖ + γ⁻¹ * ‖perpNoise w‖ := hrhs
      _ ≤ (6 * κ₁ / c₀) * (n : ℝ) + (n : ℝ) + (9 * Real.sqrt 2 / c₀) * (n : ℝ) ^ 3 :=
          add_le_add (add_le_add hgrad_bd hθ_bd) hw_bd
      _ ≤ (6 * κ₁ / c₀) * (n : ℝ) ^ 3 + (n : ℝ) ^ 3 + (9 * Real.sqrt 2 / c₀) * (n : ℝ) ^ 3 := by
          gcongr
      _ = (6 * κ₁ / c₀ + 9 * Real.sqrt 2 / c₀ + 1) * (n : ℝ) ^ 3 := by ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hκ_ceil (by positivity)
      _ ≤ 2 * (n : ℝ) ^ 4 := by
          calc (n : ℝ) * (n : ℝ) ^ 3 = 1 * (n : ℝ) ^ 4 := by ring
            _ ≤ 2 * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  calc ‖WithLp.ofLp (indivPerturbedMLE F γ D (perpNoise w) -
          indivGDIter F D γ (indivEta n m L γ consts.Mcoef) (perpNoise w) θs T)‖
      ≤ ‖indivPerturbedMLE F γ D (perpNoise w) -
          indivGDIter F D γ (indivEta n m L γ consts.Mcoef) (perpNoise w) θs T‖ :=
        norm_ofLp_le_norm _
    _ = ‖indivGDIter F D γ (indivEta n m L γ consts.Mcoef) (perpNoise w) θs T -
          indivPerturbedMLE F γ D (perpNoise w)‖ := norm_sub_rev _ _
    _ ≤ Real.exp (-(T : ℝ) * γ / (γ + M)) *
          ‖θs - indivPerturbedMLE F γ D (perpNoise w)‖ := hgd
    _ ≤ (5 * (n : ℝ) ^ 6)⁻¹ * (2 * (n : ℝ) ^ 4) :=
        mul_le_mul ((Real.exp_le_exp.mpr hexp_arg).trans
          (exp_neg_four_mul_le_inv_five_pow_six (by omega))) hinit (norm_nonneg _) (by positivity)
    _ ≤ ((n : ℝ) ^ 2)⁻¹ := by
        rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 5 * (n : ℝ) ^ 6),
          show (5 * (n : ℝ) ^ 6) * ((n : ℝ) ^ 2)⁻¹ = 5 * (n : ℝ) ^ 4 by field_simp [hn_pos.ne']]
        linarith [show (0 : ℝ) ≤ (n : ℝ) ^ 4 by positivity]
    _ ≤ indivRate₂ n m L lam := indivRate₂_ge_inv_sq_of_S_le hn3 hm hL hlam.le hS_le

private lemma norm_indivPerpShift_le {n m L : ℕ} {κ₁ c₀ : ℝ} (_hκ₁ : 0 < κ₁) (hc₀ : 0 < c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hN3 : (8 * (L : ℝ) * κ₁) ^ 2 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (hlam_up : lam ≤ 8 * (L : ℝ) * κ₁ * Real.sqrt (Real.log n))
    {w : EuclideanSpace ℝ (Fin n)} (hlap : LaplaceEvent lam w) :
    ‖WithLp.ofLp (((∑ i : Fin n, w i) /
        ((n : ℝ) * (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)))) •
        (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))))‖ ≤
      (12 / c₀) * indivRate₂ n m L lam := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hmL_pos : (0 : ℝ) < (m * L : ℝ) := by exact_mod_cast Nat.mul_pos hm hL
  have hlog_gt1 : 1 < Real.log n := log_gt_one_of_three_le hn3
  have hlog_pos : 0 < Real.log n := by linarith only [hlog_gt1]
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  have hS_pos : 0 < S := div_pos (mul_pos two_pos hmL_pos) hn_pos
  have hγ_pos : 0 < γ := mul_pos hc₀ (Real.sqrt_pos.mpr (mul_pos hS_pos hlog_pos))
  have hnorm_smul : ‖WithLp.ofLp (((∑ i : Fin n, w i) / ((n : ℝ) * γ)) •
      (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))))‖ ≤ |∑ i : Fin n, w i| / ((n : ℝ) * γ) := by
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (abs_nonneg _) (by positivity))).mpr fun i ↦ ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      show (WithLp.ofLp (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))) i = 1 from rfl,
      abs_one, mul_one, abs_div, abs_of_pos (mul_pos hn_pos hγ_pos)]
  have h8Lk : 8 * (L : ℝ) * κ₁ ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hN3
  have hlam_rt : lam ≤ Real.sqrt n * Real.sqrt (Real.log n) :=
    hlam_up.trans (mul_le_mul_of_nonneg_right h8Lk (Real.sqrt_nonneg _))
  have hrt_eq : Real.sqrt n * Real.sqrt (Real.log n) / Real.sqrt (2 * (m * L : ℝ)) =
      Real.sqrt (Real.log n / S) := by
    rw [← Real.sqrt_mul hn_pos.le, ← Real.sqrt_div (by positivity)]
    congr 1; dsimp [S]; field_simp [hn_pos.ne', hmL_pos.ne']
  have hrate_sqrt : Real.sqrt (Real.log n / S) ≤ indivRate₂ n m L lam := by
    rw [indivRate₂_def]; exact le_add_of_nonneg_right (by positivity)
  have hr₂ : 0 ≤ indivRate₂ n m L lam := indivRate₂_nonneg (by omega) hlam.le
  calc ‖WithLp.ofLp (((∑ i : Fin n, w i) / ((n : ℝ) * γ)) •
          (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))))‖
      ≤ |∑ i : Fin n, w i| / ((n : ℝ) * γ) := hnorm_smul
    _ ≤ (8 * lam * Real.sqrt ((n : ℝ) * Real.log n)) / ((n : ℝ) * γ) :=
        div_le_div_of_nonneg_right (laplaceEvent_iff.mp hlap).1 (by positivity)
    _ = (8 / c₀) * (lam / Real.sqrt (2 * (m * L : ℝ))) := by
        have h1 : Real.sqrt ((n : ℝ) * Real.log n) = Real.sqrt n * Real.sqrt (Real.log n) :=
          Real.sqrt_mul hn_pos.le _
        have hSlog_eq : S * Real.log n =
            (2 * (m * L : ℝ) * ((n : ℝ) * Real.log n)) / (n : ℝ) ^ 2 := by
          dsimp [S]; field_simp [hn_pos.ne']
        have h2 : Real.sqrt (S * Real.log n) =
            Real.sqrt (2 * (m * L : ℝ)) * (Real.sqrt n * Real.sqrt (Real.log n)) / n := by
          rw [hSlog_eq, Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le,
            Real.sqrt_mul (by positivity), h1]
        have hrtn0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hrtlog0 : Real.sqrt (Real.log n) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
        have hrtmL0 : Real.sqrt (2 * (m * L : ℝ)) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos two_pos hmL_pos)).ne'
        dsimp only [γ]; rw [h1, h2]
        field_simp [hc₀.ne', hn_pos.ne', hrtn0, hrtlog0, hrtmL0]
    _ ≤ (8 / c₀) * (Real.sqrt n * Real.sqrt (Real.log n) / Real.sqrt (2 * (m * L : ℝ))) := by
        gcongr
    _ = (8 / c₀) * Real.sqrt (Real.log n / S) := by rw [hrt_eq]
    _ ≤ (8 / c₀) * indivRate₂ n m L lam := by gcongr
    _ ≤ (12 / c₀) * indivRate₂ n m L lam := by gcongr; norm_num

/-- Accuracy bound for `indivPerturbedMLE` parameterized by Laplace scale `lam`: when
`S = 2 * m * L / n ≥ c₁ * max 1 lam * Real.log n` and `n` is above a constant depending on
`(κ₁, κ₂, c₀, L)`, `‖θ̃ - θ*‖_∞ ≤ C * (√(n log n / (m L)) + n * lam * log n / (m L))` with
failure probability at most `C_prob * n ^ (-5 : ℤ)`. -/
theorem prop_idp_linf_accuracy {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (L : ℕ) (hL : 1 ≤ L) :
    ∃ C c₁ C_prob : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < C_prob ∧
      ∀ {n m : ℕ}, 3 ≤ n → 1 ≤ m → ∀ {θs : EuclideanSpace ℝ (Fin n)}, θs ∈ ParamBall n →
        ∀ {lam : ℝ}, 0 < lam → lam ≤ 8 * (L : ℝ) * κ₁ * Real.sqrt (Real.log n) →
          c₁ * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n →
          let γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
          ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
              (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
            { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
              C * indivRate₂ n m L lam <
                ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ } ≤
            C_prob * (n : ℝ) ^ (-5 : ℤ) := by
  let consts := indivUpperConsts hF hc₀
  let c₁ : ℝ := consts.c₁_thresh
  let C : ℝ := 1 + consts.C₄ + 12 / c₀
  let N_thr : ℕ := max 160 (max
    (Nat.ceil (64 * (6 * κ₁ + 18 * (κ₁ + κ₁ ^ 2) + c₀) * κ₂))
    (max (Nat.ceil (1152 * κ₁ * κ₂ * (L : ℝ)))
      (max (Nat.ceil ((8 * (L : ℝ) * κ₁) ^ 2))
        (Nat.ceil (6 * κ₁ / c₀ + 9 * Real.sqrt 2 / c₀ + 1) + 1))))
  let C_prob : ℝ := max ((N_thr : ℝ) ^ 5) (16 * (1 + consts.Mcoef / c₀) + 20)
  have hC_pos : 0 < C := by have := consts.C₄_pos; dsimp only [C]; positivity
  have hN_160 : 160 ≤ N_thr := le_max_left _ _
  have hC_prob_pos : 0 < C_prob := by
    have h1 : (0 : ℝ) < (N_thr : ℝ) ^ 5 := by
      have : (160 : ℝ) ≤ N_thr := by exact_mod_cast hN_160
      positivity
    exact h1.trans_le (le_max_left _ _)
  refine ⟨C, c₁, C_prob, hC_pos, consts.c₁_pos, hC_prob_pos, ?_⟩
  intro n m hn3 hm θs hθs lam hlam hlam_up hS γ
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) (by omega)
    (isPairwiseProbMatrix_parametric hF θs)
  have _ := isProbabilityMeasure_laplaceEuclideanMeasure hlam (0 : EuclideanSpace ℝ (Fin n))
  have hn_pos : (0 : ℝ) < n := by positivity
  by_cases hn_lt : n < N_thr
  · have hn_le_N : (n : ℝ) ^ 5 ≤ (N_thr : ℝ) ^ 5 :=
      pow_le_pow_left₀ hn_pos.le (by exact_mod_cast hn_lt.le) 5
    have hpow1 : (1 : ℝ) ≤ (N_thr : ℝ) ^ 5 * (n : ℝ) ^ (-5 : ℤ) := by
      calc (1 : ℝ) = (n : ℝ) ^ (5 : ℤ) * (n : ℝ) ^ (-5 : ℤ) := by
            rw [← zpow_add₀ hn_pos.ne', add_neg_cancel, zpow_zero]
        _ ≤ (N_thr : ℝ) ^ 5 * (n : ℝ) ^ (-5 : ℤ) := by
            rw [show (n : ℝ) ^ (5 : ℤ) = (n : ℝ) ^ 5 by norm_cast]
            exact mul_le_mul_of_nonneg_right hn_le_N (zpow_nonneg hn_pos.le _)
    exact measureReal_le_one.trans (hpow1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (zpow_nonneg hn_pos.le _)))
  · have hn_ge : N_thr ≤ n := not_lt.mp hn_lt
    have hn160 : 160 ≤ n := hN_160.trans hn_ge
    have hn_log : 16 * Real.log n ≤ n := sixteen_mul_log_le_of_160_le hn160
    have hN1 : (64 * (6 * κ₁ + 18 * (κ₁ + κ₁ ^ 2) + c₀) * κ₂ : ℝ) ≤ n :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hn_ge)))
    have hN2 : (1152 * κ₁ * κ₂ * (L : ℝ) : ℝ) ≤ n :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hn_ge))))
    have hN3 : (8 * (L : ℝ) * κ₁) ^ 2 ≤ n :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge)))))
    have hceil : Nat.ceil (6 * κ₁ / c₀ + 9 * Real.sqrt 2 / c₀ + 1) + 1 ≤ n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge)))
    have hlog_pos : 0 < Real.log n := by linarith only [log_gt_one_of_three_le hn3]
    have hS_pos : 0 < 2 * (m * L : ℝ) / n :=
      div_pos (mul_pos two_pos (by exact_mod_cast Nat.mul_pos hm hL)) hn_pos
    have hγ_pos : 0 < γ := mul_pos hc₀ (Real.sqrt_pos.mpr (mul_pos hS_pos hlog_pos))
    by_cases hS_big : (n : ℝ) ^ 4 < 2 * (m * L : ℝ) / n
    · have hfp := indiv_fixedPoint_linf hF hc₀ consts hn160 hm hL hN1 hN2 hlam hlam_up hS hS_big
        hθs
      have hsub : { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
          C * indivRate₂ n m L lam < ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ } ⊆
          { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
            ¬ (IndivBaseEvents F κ₁ lam θs q.1 q.2 ∧
              ‖WithLp.ofLp
                (objPerturbMinimizer (indivNegLogLik F q.1) γ (perpNoise q.2) - θs)‖ ≤
                consts.C₄ * indivRate₂ n m L lam) } := by
        rintro ⟨D, w⟩ hbad ⟨hbase, hperp⟩
        have hshift := norm_indivPerpShift_le hF.κ₁_pos hc₀ hn3 hm hL hN3 hlam hlam_up
          (indivBaseEvents_iff.mp hbase).2.2.2.2
        have hsub_eq : indivPerturbedMLE F γ D w - θs =
            (objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w) - θs) -
            ((∑ i : Fin n, w i) / ((n : ℝ) * γ)) •
              WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by
          rw [indivPerturbedMLE_shift_perpNoise (by omega) hF hγ_pos D w, indivPerturbedMLE_def]
          module
        have hr₂ := indivRate₂_nonneg (n := n) (m := m) (L := L) (by omega) hlam.le
        have htri : ‖WithLp.ofLp (indivPerturbedMLE F γ D w - θs)‖ ≤ C * indivRate₂ n m L lam := by
          calc ‖WithLp.ofLp (indivPerturbedMLE F γ D w - θs)‖
              ≤ ‖WithLp.ofLp (objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w) - θs)‖ +
                  ‖WithLp.ofLp (((∑ i : Fin n, w i) / ((n : ℝ) * γ)) •
                    WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))‖ := by
                rw [hsub_eq, WithLp.ofLp_sub]; exact norm_sub_le _ _
            _ ≤ consts.C₄ * indivRate₂ n m L lam + (12 / c₀) * indivRate₂ n m L lam :=
                add_le_add hperp hshift
            _ = (consts.C₄ + 12 / c₀) * indivRate₂ n m L lam := by ring
            _ ≤ (1 + consts.C₄ + 12 / c₀) * indivRate₂ n m L lam :=
                mul_le_mul_of_nonneg_right (by linarith) hr₂
        exact not_le_of_gt hbad htri
      have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have h95 : (n : ℝ) ^ (-9 : ℤ) ≤ (n : ℝ) ^ (-5 : ℤ) :=
        zpow_le_zpow_right₀ hn1_r (by omega)
      have h85 : (n : ℝ) ^ (-8 : ℤ) ≤ (n : ℝ) ^ (-5 : ℤ) :=
        zpow_le_zpow_right₀ hn1_r (by omega)
      have hle_cp : 15 * (n : ℝ) ^ (-9 : ℤ) + 3 * (n : ℝ) ^ (-8 : ℤ) ≤
          C_prob * (n : ℝ) ^ (-5 : ℤ) := by
        have h1 : 15 * (n : ℝ) ^ (-9 : ℤ) + 3 * (n : ℝ) ^ (-8 : ℤ) ≤
            18 * (n : ℝ) ^ (-5 : ℤ) := by linarith only [h95, h85]
        have hM_nn : 0 ≤ 16 * (1 + consts.Mcoef / c₀) := by positivity [consts.Mcoef_pos hF]
        have h18 : (18 : ℝ) ≤ C_prob :=
          (by linarith : (18 : ℝ) ≤ 16 * (1 + consts.Mcoef / c₀) + 20).trans (le_max_right _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right h18 (zpow_nonneg hn_pos.le _))
      exact ((measureReal_mono hsub).trans hfp).trans hle_cp
    · have hS_le : 2 * (m * L : ℝ) / n ≤ (n : ℝ) ^ 4 := not_lt.mp hS_big
      set T : ℕ := Nat.ceil (4 * (1 + consts.Mcoef / c₀) * (n : ℝ) ^ 4)
      have hind_prob := indiv_indHyp_at_step hF hc₀ consts hn3 hm hL hn_log hlam hS hθs T
      have hsub : { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
          C * indivRate₂ n m L lam < ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ } ⊆
          { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
            ¬ (IndivBaseEvents F κ₁ lam θs q.1 q.2 ∧
              IndivIndHyp F γ consts.Mcoef lam q.1 θs (perpNoise q.2)
                consts.C₁ consts.C₂ consts.C₃ consts.C₄ T) } := by
        rintro ⟨D, w⟩ hbad ⟨hbase, hind⟩
        have hterm1 := norm_indivGDIter_sub_perpMLE_le hF hc₀ consts hn3 hm hL hceil hθs hlam hS
          hS_le hbase
        have hterm2 : ‖WithLp.ofLp (indivGDIter F D γ (indivEta n m L γ consts.Mcoef)
            (perpNoise w) θs T - θs)‖ ≤ consts.C₄ * indivRate₂ n m L lam :=
          (indivIndHyp_iff.mp hind).2.1
        have hterm3 := norm_indivPerpShift_le hF.κ₁_pos hc₀ hn3 hm hL hN3 hlam hlam_up
          (indivBaseEvents_iff.mp hbase).2.2.2.2
        have hsub_eq : indivPerturbedMLE F γ D w - θs =
            (indivPerturbedMLE F γ D (perpNoise w) -
              indivGDIter F D γ (indivEta n m L γ consts.Mcoef) (perpNoise w) θs T) +
            (indivGDIter F D γ (indivEta n m L γ consts.Mcoef) (perpNoise w) θs T - θs) -
            ((∑ i : Fin n, w i) / ((n : ℝ) * γ)) •
              WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by
          rw [indivPerturbedMLE_shift_perpNoise (by omega) hF hγ_pos D w]; module
        have htri : ‖WithLp.ofLp (indivPerturbedMLE F γ D w - θs)‖ ≤ C * indivRate₂ n m L lam := by
          calc ‖WithLp.ofLp (indivPerturbedMLE F γ D w - θs)‖
              ≤ ‖WithLp.ofLp (indivPerturbedMLE F γ D (perpNoise w) -
                    indivGDIter F D γ (indivEta n m L γ consts.Mcoef) (perpNoise w) θs T)‖ +
                  ‖WithLp.ofLp (indivGDIter F D γ (indivEta n m L γ consts.Mcoef)
                    (perpNoise w) θs T - θs)‖ +
                  ‖WithLp.ofLp (((∑ i : Fin n, w i) / ((n : ℝ) * γ)) •
                    WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))‖ := by
                rw [hsub_eq, WithLp.ofLp_sub, WithLp.ofLp_add]
                exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            _ ≤ 1 * indivRate₂ n m L lam + consts.C₄ * indivRate₂ n m L lam +
                  (12 / c₀) * indivRate₂ n m L lam := by
                rw [one_mul]; exact add_le_add (add_le_add hterm1 hterm2) hterm3
            _ = C * indivRate₂ n m L lam := by dsimp only [C]; ring
        exact not_le_of_gt hbad htri
      have hT_lt : (T : ℝ) < 4 * (1 + consts.Mcoef / c₀) * (n : ℝ) ^ 4 + 1 :=
        Nat.ceil_lt_add_one (by positivity [consts.Mcoef_pos hF])
      have hn_pow4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
      have h132T : (8 + 3 + 2 + 2 * (T : ℝ)) * (n : ℝ) ^ (-9 : ℤ) ≤
          (16 * (1 + consts.Mcoef / c₀) + 17) * (n : ℝ) ^ (-5 : ℤ) := by
        have hM0 : 0 ≤ 16 * (1 + consts.Mcoef / c₀) := by positivity [consts.Mcoef_pos hF]
        have h1 : 8 + 3 + 2 + 2 * (T : ℝ) ≤
            (16 * (1 + consts.Mcoef / c₀) + 17) * (n : ℝ) ^ 4 := by
          have hc1 : 0 ≤ 1 + consts.Mcoef / c₀ := by positivity [consts.Mcoef_pos hF]
          calc 8 + 3 + 2 + 2 * (T : ℝ)
              ≤ 13 + 2 * (4 * (1 + consts.Mcoef / c₀) * (n : ℝ) ^ 4 + 1) := by
                linarith only [hT_lt]
            _ = 8 * (1 + consts.Mcoef / c₀) * (n : ℝ) ^ 4 + 15 := by ring
            _ ≤ 16 * (1 + consts.Mcoef / c₀) * (n : ℝ) ^ 4 + 17 * (n : ℝ) ^ 4 := by
                have h2 : 8 * (1 + consts.Mcoef / c₀) * (n : ℝ) ^ 4 ≤
                    16 * (1 + consts.Mcoef / c₀) * (n : ℝ) ^ 4 := by
                  gcongr; norm_num
                linarith only [h2, hn_pow4]
            _ = (16 * (1 + consts.Mcoef / c₀) + 17) * (n : ℝ) ^ 4 := by ring
        calc (8 + 3 + 2 + 2 * (T : ℝ)) * (n : ℝ) ^ (-9 : ℤ)
            ≤ ((16 * (1 + consts.Mcoef / c₀) + 17) * (n : ℝ) ^ 4) * (n : ℝ) ^ (-9 : ℤ) :=
              mul_le_mul_of_nonneg_right h1 (zpow_nonneg hn_pos.le _)
          _ = (16 * (1 + consts.Mcoef / c₀) + 17) *
                ((n : ℝ) ^ (4 : ℤ) * (n : ℝ) ^ (-9 : ℤ)) := by
              norm_cast; ring
          _ = (16 * (1 + consts.Mcoef / c₀) + 17) * (n : ℝ) ^ (-5 : ℤ) := by
              rw [← zpow_add₀ hn_pos.ne']; norm_num
      have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have h3 : 3 * (n : ℝ) ^ (-8 : ℤ) ≤ 3 * (n : ℝ) ^ (-5 : ℤ) :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hn1_r (by omega)) (by norm_num)
      calc ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
              (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
            { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
              C * indivRate₂ n m L lam < ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ }
          ≤ ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
                (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
              { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
                ¬ (IndivBaseEvents F κ₁ lam θs q.1 q.2 ∧
                  IndivIndHyp F γ consts.Mcoef lam q.1 θs (perpNoise q.2)
                    consts.C₁ consts.C₂ consts.C₃ consts.C₄ T) } := measureReal_mono hsub
        _ ≤ (8 + 3 + 2 + 2 * (T : ℝ)) * (n : ℝ) ^ (-9 : ℤ) + 3 * (n : ℝ) ^ (-8 : ℤ) :=
            hind_prob
        _ ≤ (16 * (1 + consts.Mcoef / c₀) + 20) * (n : ℝ) ^ (-5 : ℤ) := by
            linarith only [h132T, h3]
        _ ≤ C_prob * (n : ℝ) ^ (-5 : ℤ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (zpow_nonneg hn_pos.le _)

/-- Accuracy bound for `indivPerturbedMLE` when `1 ≤ lam`. -/
theorem prop_idp_linf_accuracy_of_ge_one {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (L : ℕ) (hL : 1 ≤ L) :
    ∃ C c₁ C_prob : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < C_prob ∧
      ∀ {n m : ℕ}, 3 ≤ n → 1 ≤ m → ∀ {θs : EuclideanSpace ℝ (Fin n)}, θs ∈ ParamBall n →
        ∀ {lam : ℝ}, 1 ≤ lam → lam ≤ 8 * (L : ℝ) * κ₁ * Real.sqrt (Real.log n) →
          c₁ * lam * Real.log n ≤ 2 * (m * L : ℝ) / n →
          let γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
          ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
              (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
            { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
              C * indivRate₂ n m L lam <
                ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ } ≤
            C_prob * (n : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨C, c₁, C_prob, hC, hc₁, hCp, hacc⟩ := prop_idp_linf_accuracy hF hc₀ L hL
  refine ⟨C, c₁, C_prob, hC, hc₁, hCp, ?_⟩
  intro n m hn3 hm θs hθs lam hlam hlam_up hS
  exact hacc hn3 hm hθs (by linarith) hlam_up (by simpa only [max_eq_right hlam] using hS)

/-- **Theorem 3.1 (`thm:idp-linf`, repaired)**: under regularity conditions (A0)–(A2), setting
$\gamma = c_0 \sqrt{(2 m L / n) \log n}$ and $\lambda = 8 L \kappa_1 / \varepsilon$ with
$c_2 / \sqrt{\log n} < \varepsilon < 1$ and $m \ge c_1 n \log n / \varepsilon$, the individual-DP
perturbed MLE (`indivPerturbedMLELaw`) is $(\varepsilon, 0)$-individually differentially private and
satisfies
$$\|\widetilde{\theta} - \theta^*\|_\infty \le
  C \left(\sqrt{\frac{n \log n}{m L}} + \frac{n \log n}{m L \varepsilon}\right)$$
with probability at least $1 - C_{\mathrm{prob}} n^{-5}$. -/
theorem thm_idp_linf {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ} (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀)
    (L : ℕ) (hL : 1 ≤ L) :
    ∃ C c₁ c₂ C_prob : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < C_prob ∧
      ∀ {n m : ℕ}, 3 ≤ n → 1 ≤ m → ∀ {θs : EuclideanSpace ℝ (Fin n)}, θs ∈ ParamBall n →
        ∀ {ε : ℝ}, c₂ / Real.sqrt (Real.log n) < ε → ε < 1 →
          c₁ * (n : ℝ) * Real.log n / ε ≤ m →
          let γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
          let lam := 8 * (L : ℝ) * κ₁ / ε
          IsRelDifferentiallyPrivate IndivAdjacent
              (indivPerturbedMLELaw (n := n) (m := m) (L := L) F γ lam) ε 0 ∧
            ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
                (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
              { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
                C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
                  (n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) <
                  ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ } ≤
              C_prob * (n : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨C_acc, c₁_acc, C_prob, hC_acc, hc₁_acc, hCp, hacc⟩ :=
    prop_idp_linf_accuracy hF hc₀ L hL
  let c₂ : ℝ := 1
  let c₁ : ℝ := max (c₁_acc * max 1 (8 * (L : ℝ) * κ₁) / (2 * (L : ℝ)))
    (32 * (L : ℝ) * (κ₂ / c₀) ^ 2 + 1)
  let C : ℝ := C_acc * max 1 (8 * (L : ℝ) * κ₁)
  have hmax1 : 1 ≤ max 1 (8 * (L : ℝ) * κ₁) := le_max_left _ _
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hC_pos : 0 < C := mul_pos hC_acc (by linarith)
  refine ⟨C, c₁, c₂, C_prob, hC_pos, hc₁_pos, zero_lt_one, hCp, ?_⟩
  intro n m hn3 hm θs hθs ε hε_lo hε_hi hm_ge γ lam
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hL_pos : (0 : ℝ) < L := by positivity
  have hlog_gt1 : 1 < Real.log n := log_gt_one_of_three_le hn3
  have hlog_pos : 0 < Real.log n := by linarith only [hlog_gt1]
  have hrt_pos : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog_pos
  have hε_pos : 0 < ε := lt_trans (div_pos zero_lt_one hrt_pos) hε_lo
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity [hF.κ₁_pos]
  have hlam_up : lam ≤ 8 * (L : ℝ) * κ₁ * Real.sqrt (Real.log n) := by
    have h1 : 1 ≤ ε * Real.sqrt (Real.log n) :=
      ((div_lt_iff₀ hrt_pos).mp (by simpa [c₂] using hε_lo)).le
    rw [show lam = 8 * (L : ℝ) * κ₁ / ε from rfl, div_le_iff₀ hε_pos]
    calc 8 * (L : ℝ) * κ₁
        = 8 * (L : ℝ) * κ₁ * 1 := (mul_one _).symm
      _ ≤ 8 * (L : ℝ) * κ₁ * (ε * Real.sqrt (Real.log n)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity [hF.κ₁_pos])
      _ = 8 * (L : ℝ) * κ₁ * Real.sqrt (Real.log n) * ε := by ring
  have hγ_ge : 8 * (L : ℝ) * κ₂ / ε ≤ γ := by
    have hrt_le : Real.sqrt (Real.log n) ≤ (Real.log n) ^ 2 := by
      have h1 : Real.sqrt (Real.log n) ≤ Real.log n :=
        Real.sqrt_le_iff.mpr ⟨hlog_pos.le, by nlinarith⟩
      nlinarith
    have hε_log2 : 1 < ε * (Real.log n) ^ 2 := by
      have h1 : 1 < ε * Real.sqrt (Real.log n) :=
        (div_lt_iff₀ hrt_pos).mp (by simpa [c₂] using hε_lo)
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hrt_le hε_pos.le)
    have hinv_le : 1 / ε ^ 2 ≤ (Real.log n) ^ 2 / ε := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hε_pos) hε_pos]
      nlinarith [sq_nonneg ε, hε_pos]
    have hc₁_kap : 32 * (L : ℝ) * (κ₂ / c₀) ^ 2 ≤ c₁ :=
      (le_trans (by linarith [sq_nonneg (κ₂ / c₀), hL_pos]) (le_max_right _ _))
    have hm_kap : 32 * (L : ℝ) * (κ₂ / c₀) ^ 2 * (n : ℝ) * Real.log n / ε ≤ m :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc₁_kap hn_pos.le) hlog_pos.le) hε_pos.le).trans hm_ge
    have hsq_le : (8 * (L : ℝ) * κ₂ / (c₀ * ε)) ^ 2 ≤ (2 * (m * L : ℝ) / n) * Real.log n := by
      calc (8 * (L : ℝ) * κ₂ / (c₀ * ε)) ^ 2
          = 64 * (L : ℝ) ^ 2 * (κ₂ / c₀) ^ 2 * (1 / ε ^ 2) := by ring
        _ ≤ 64 * (L : ℝ) ^ 2 * (κ₂ / c₀) ^ 2 * ((Real.log n) ^ 2 / ε) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = (32 * (L : ℝ) * (κ₂ / c₀) ^ 2 * (n : ℝ) * Real.log n / ε) *
              (2 * (L : ℝ) * Real.log n / n) := by
            field_simp [hn_pos.ne', hε_pos.ne']; ring
        _ ≤ (m : ℝ) * (2 * (L : ℝ) * Real.log n / n) :=
            mul_le_mul_of_nonneg_right hm_kap (by positivity)
        _ = (2 * (m * L : ℝ) / n) * Real.log n := by ring
    have hrt : 8 * (L : ℝ) * κ₂ / (c₀ * ε) ≤ Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n) :=
      Real.le_sqrt_of_sq_le hsq_le
    calc 8 * (L : ℝ) * κ₂ / ε
        = c₀ * (8 * (L : ℝ) * κ₂ / (c₀ * ε)) := by field_simp [hc₀.ne', hε_pos.ne']
      _ ≤ c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n) :=
          mul_le_mul_of_nonneg_left hrt hc₀.le
  refine ⟨isRelDifferentiallyPrivate_indivPerturbedMLELaw hF hL hε_pos le_rfl hγ_ge, ?_⟩
  have hmax_le : max 1 lam ≤ max 1 (8 * (L : ℝ) * κ₁) / ε := by
    refine max_le ?_ ?_
    · rw [le_div_iff₀ hε_pos]; linarith
    · exact div_le_div_of_nonneg_right (le_max_right _ _) hε_pos.le
  have hS_acc : c₁_acc * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n := by
    calc c₁_acc * max 1 lam * Real.log n
        ≤ c₁_acc * (max 1 (8 * (L : ℝ) * κ₁) / ε) * Real.log n := by gcongr
      _ = (c₁_acc * max 1 (8 * (L : ℝ) * κ₁) / (2 * (L : ℝ))) * Real.log n / ε * (2 * (L : ℝ)) := by
          field_simp [hL_pos.ne', hε_pos.ne']
      _ ≤ c₁ * Real.log n / ε * (2 * (L : ℝ)) := by gcongr; exact le_max_left _ _
      _ = (c₁ * (n : ℝ) * Real.log n / ε) * (2 * (L : ℝ) / n) := by
          field_simp [hn_pos.ne', hε_pos.ne']
      _ ≤ (m : ℝ) * (2 * (L : ℝ) / n) := mul_le_mul_of_nonneg_right hm_ge (by positivity)
      _ = 2 * (m * L : ℝ) / n := by ring
  have hrate_le : C_acc * indivRate₂ n m L lam ≤
      C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
        (n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) := by
    rw [indivRate₂_def]
    have hsqrt_eq : Real.sqrt (Real.log n / (2 * (m * L : ℝ) / n)) ≤
        Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      rw [show Real.log n / (2 * (m * L : ℝ) / n) =
          (1 / 2) * ((n : ℝ) * Real.log n / (m * L : ℝ)) by field_simp [hn_pos.ne', hm_pos.ne',
            hL_pos.ne']]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    have h1 : Real.sqrt (Real.log n / (2 * (m * L : ℝ) / n)) ≤
        max 1 (8 * (L : ℝ) * κ₁) * Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) :=
      hsqrt_eq.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hmax1)
    have h2 : lam * Real.log n / (2 * (m * L : ℝ) / n) ≤
        max 1 (8 * (L : ℝ) * κ₁) * ((n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) := by
      have heq : lam * Real.log n / (2 * (m * L : ℝ) / n) =
          (8 * (L : ℝ) * κ₁) * ((1 / 2) * ((n : ℝ) * Real.log n / ((m * L : ℝ) * ε))) := by
        dsimp only [lam]; field_simp [hn_pos.ne', hm_pos.ne', hL_pos.ne', hε_pos.ne']
      rw [heq]
      exact mul_le_mul (le_max_right _ _)
        (mul_le_of_le_one_left (by positivity) (by norm_num)) (by positivity) (by positivity)
    calc C_acc * (Real.sqrt (Real.log n / (2 * (m * L : ℝ) / n)) +
          lam * Real.log n / (2 * (m * L : ℝ) / n))
        ≤ C_acc * (max 1 (8 * (L : ℝ) * κ₁) * Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
            max 1 (8 * (L : ℝ) * κ₁) * ((n : ℝ) * Real.log n / ((m * L : ℝ) * ε))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_acc.le
      _ = C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
            (n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) := by
          dsimp only [C]; ring
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) (by omega)
    (isPairwiseProbMatrix_parametric hF θs)
  have _ := isProbabilityMeasure_laplaceEuclideanMeasure hlam_pos
    (0 : EuclideanSpace ℝ (Fin n))
  have hsub : { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
      C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
        (n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) <
        ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ } ⊆
      { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
        C_acc * indivRate₂ n m L lam <
          ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ } :=
    fun _ hq ↦ lt_of_le_of_lt hrate_le hq
  exact (measureReal_mono hsub).trans (hacc hn3 hm hθs hlam_pos hlam_up hS_acc)

/-- Explicit `≤`-bound version of `thm_idp_linf` matching the informal theorem phrasing. -/
theorem thm_idp_linf_explicit {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (L : ℕ) (hL : 1 ≤ L) :
    ∃ C c₁ c₂ C_prob : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < C_prob ∧
      ∀ {n m : ℕ}, 3 ≤ n → 1 ≤ m → ∀ {θs : EuclideanSpace ℝ (Fin n)}, θs ∈ ParamBall n →
        ∀ {ε : ℝ}, c₂ / Real.sqrt (Real.log n) < ε → ε < 1 →
          c₁ * (n : ℝ) * Real.log n / ε ≤ m →
          let γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
          let lam := 8 * (L : ℝ) * κ₁ / ε
          IsRelDifferentiallyPrivate IndivAdjacent
              (indivPerturbedMLELaw (n := n) (m := m) (L := L) F γ lam) ε 0 ∧
            1 - C_prob * (n : ℝ) ^ (-5 : ℤ) ≤
              ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
                  (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
                { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
                  ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ ≤
                    C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
                      (n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) } := by
  obtain ⟨C, c₁, c₂, C_prob, hC, hc₁, hc₂, hCp, hthm⟩ := thm_idp_linf hF hc₀ L hL
  refine ⟨C, c₁, c₂, C_prob, hC, hc₁, hc₂, hCp, ?_⟩
  intro n m hn3 hm θs hθs ε hε_lo hε_hi hm_ge γ lam
  have hlog_pos : 0 < Real.log n := by linarith only [log_gt_one_of_three_le hn3]
  have hε_pos : 0 < ε := lt_trans (div_pos hc₂ (Real.sqrt_pos.mpr hlog_pos)) hε_lo
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity [hF.κ₁_pos]
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) (by omega)
    (isPairwiseProbMatrix_parametric hF θs)
  have _ := isProbabilityMeasure_laplaceEuclideanMeasure hlam_pos
    (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨hpriv, hfail⟩ := hthm hn3 hm hθs hε_lo hε_hi hm_ge
  refine ⟨hpriv, ?_⟩
  let R : ℝ := C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
    (n : ℝ) * Real.log n / ((m * L : ℝ) * ε))
  have hcompl : ({ q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
      ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ ≤ R })ᶜ =
      { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
        R < ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ } := by
    ext q; simp
  have hmeas : MeasurableSet { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
      ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ ≤ R } := by
    have hγ_pos : 0 < γ := by
      have hn_pos : (0 : ℝ) < n := by positivity
      have hm_pos : (0 : ℝ) < m := by positivity
      have hL_pos : (0 : ℝ) < L := by positivity
      exact mul_pos hc₀ (Real.sqrt_pos.mpr (by positivity))
    have hcont : Continuous fun q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) ↦
        ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ := by
      refine continuous_iff_continuousAt.mpr fun ⟨D, w⟩ ↦ ?_
      have hD_open : IsOpen ({D} : Set (IndivDataset n m L)) := isOpen_discrete _
      have hcont_snd : Continuous fun w' : EuclideanSpace ℝ (Fin n) ↦
          ‖WithLp.ofLp (indivPerturbedMLE F γ D w' - θs)‖ := by
        have hind_eq : (fun w' : EuclideanSpace ℝ (Fin n) ↦ indivPerturbedMLE F γ D w' - θs) =
            fun w' ↦ objPerturbMinimizer (indivNegLogLik F D) γ w' - θs :=
          funext fun w' ↦ by rw [indivPerturbedMLE_def]
        have h1 : Continuous fun w' : EuclideanSpace ℝ (Fin n) ↦
            indivPerturbedMLE F γ D w' - θs := by
          rw [hind_eq]
          exact (continuous_objPerturbMinimizer
            (convexOn_indivNegLogLik hF D)
            ((contDiff_indivNegLogLik hF D).differentiable (by norm_num)) hγ_pos).sub
            continuous_const
        have h2 : Continuous fun w' : EuclideanSpace ℝ (Fin n) ↦
            WithLp.ofLp (indivPerturbedMLE F γ D w' - θs) :=
          continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous.comp h1
        exact h2.norm
      have heq : (fun q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) ↦
          ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖) =ᶠ[nhds (D, w)]
          fun q ↦ ‖WithLp.ofLp (indivPerturbedMLE F γ D q.2 - θs)‖ :=
        Filter.eventuallyEq_of_mem (hD_open.prod isOpen_univ |>.mem_nhds ⟨rfl, trivial⟩)
          fun ⟨D', w'⟩ ⟨hD', _⟩ ↦ by subst hD'; rfl
      exact (hcont_snd.comp continuous_snd).continuousAt.congr heq.symm
    exact (isClosed_le hcont continuous_const).measurableSet
  have hcomp_eq : ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
      (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
      { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
        ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ ≤ R } =
      1 - ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
        (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
        { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
          R < ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ } := by
    let P := (indivDataMeasure m L (parametricProbMatrix F θs)).prod
      (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)
    let A : Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n)) :=
      { q | ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ ≤ R }
    change P.real A = 1 - P.real { q | R < ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ }
    rw [Measure.real_def, Measure.real_def,
      show P { q | R < ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ } = P Aᶜ from
        congr_arg P hcompl.symm,
      measure_compl hmeas (measure_ne_top P A),
      show P Set.univ = 1 from measure_univ]
    have hPA_le : P A ≤ 1 := prob_le_one
    rw [ENNReal.toReal_sub_of_le hPA_le ENNReal.one_ne_top, ENNReal.toReal_one]; ring
  change 1 - C_prob * (n : ℝ) ^ (-5 : ℤ) ≤
    ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
      (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
      { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
        ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ ≤ R }
  rw [hcomp_eq]
  exact sub_le_sub_left hfail 1

private lemma gapAt_zero_le_sub_of_mem_not_mem_indiv {n k : ℕ} {v : Fin n → ℝ}
    (hk : 0 < k) (hkn : k < n) {a b : Fin n}
    (ha : a ∈ topKSet v k) (hb : b ∉ topKSet v k) :
    gapAt v k 0 hk hkn ≤ v a - v b := by
  have ha' := orderStat_le_of_mem_topKSet v hk (by omega) ha
  have hb' := le_orderStat_of_not_mem_topKSet v hkn hb
  rw [gapAt_def,
    show (⟨k - 1 - 0, by omega⟩ : Fin n) = ⟨k - 1, by omega⟩ from Fin.ext rfl,
    show (⟨k + 0, hkn⟩ : Fin n) = ⟨k, hkn⟩ from Fin.ext rfl]
  linarith

private lemma topKSet_avgWinProb_parametric_indiv {n : ℕ} (hn : 0 < n) {F : ℝ → ℝ}
    (hF : StrictMono F) (θ : Fin n → ℝ) (k : ℕ) :
    topKSet (avgWinProb (parametricProbMatrix F θ)) k = topKSet θ k := by
  let τ : Fin n → ℝ := avgWinProb (parametricProbMatrix F θ)
  have hle : ∀ i j : Fin n, τ i ≤ τ j ↔ θ i ≤ θ j := avgWinProb_parametric_le_iff hn hF θ
  have heq : ∀ i j : Fin n, τ i = τ j ↔ θ i = θ j := fun i j ↦ by
    rw [le_antisymm_iff, le_antisymm_iff, hle i j, hle j i]
  have hsort : Tuple.sortDesc θ = Tuple.sortDesc τ := by
    rw [Tuple.eq_sortDesc_iff]
    refine ⟨fun r s hrs ↦ (hle _ _).mpr (Tuple.antitone_sortDesc θ hrs), ?_⟩
    rw [Tuple.isStable_iff_imp]
    intro i j hij hinv
    exact (Tuple.isStable_iff_imp θ (Tuple.sortDesc θ)).mp
      (Tuple.eq_sortDesc_iff.mp (rfl : Tuple.sortDesc θ = Tuple.sortDesc θ)).2
      ((heq i j).mp hij) hinv
  rw [topKSet_def, topKSet_def, hsort]

private lemma measureReal_topKSet_ne_of_linf {n m L : ℕ} (hn3 : 3 ≤ n) (_hm : 1 ≤ m)
    (_hL : 1 ≤ L) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    {θs : EuclideanSpace ℝ (Fin n)} {ε γ C C_prob : ℝ}
    (hε_pos : 0 < ε)
    (hacc : ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
        (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) (8 * (L : ℝ) * κ₁ / ε))).real
      { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
        C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
          (n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) <
          ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ } ≤
      C_prob * (n : ℝ) ^ (-5 : ℤ))
    (k : ℕ) (hk : 0 < k) (hkn : k < n)
    (hgap : 2 * C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
        (n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) <
      gapAt (WithLp.ofLp θs) k 0 hk hkn) :
    ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
        (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) (8 * (L : ℝ) * κ₁ / ε))).real
      { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
        topKSet (WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2)) k ≠
          topKSet (avgWinProb (parametricProbMatrix F θs)) k } ≤
      C_prob * (n : ℝ) ^ (-5 : ℤ) := by
  have hlam_pos : 0 < 8 * (L : ℝ) * κ₁ / ε := by positivity [hF.κ₁_pos]
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) (by omega)
    (isPairwiseProbMatrix_parametric hF θs)
  have _ := isProbabilityMeasure_laplaceEuclideanMeasure hlam_pos
    (0 : EuclideanSpace ℝ (Fin n))
  have htop_eq : topKSet (WithLp.ofLp θs) k =
      topKSet (avgWinProb (parametricProbMatrix F θs)) k :=
    (topKSet_avgWinProb_parametric_indiv (by omega) hF.strictMono (WithLp.ofLp θs) k).symm
  set R : ℝ := C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
    (n : ℝ) * Real.log n / ((m * L : ℝ) * ε))
  have hsub : { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
      topKSet (WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2)) k ≠
        topKSet (avgWinProb (parametricProbMatrix F θs)) k } ⊆
      { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
        R < ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ } := by
    intro q hbad
    rw [← htop_eq] at hbad
    by_contra hgood
    have hnorm : ‖WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)‖ ≤ R := not_lt.mp hgood
    set θhat : Fin n → ℝ := WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2)
    have hstrict : ∀ a ∈ topKSet (WithLp.ofLp θs) k, ∀ b ∉ topKSet (WithLp.ofLp θs) k,
        θhat b < θhat a := fun a ha b hb ↦ by
      have hgap_ab := gapAt_zero_le_sub_of_mem_not_mem_indiv hk hkn ha hb
      have hda : |θhat a - WithLp.ofLp θs a| ≤ R := by
        simpa [Real.norm_eq_abs, θhat] using
          (norm_le_pi_norm (WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)) a).trans hnorm
      have hdb : |θhat b - WithLp.ofLp θs b| ≤ R := by
        simpa [Real.norm_eq_abs, θhat] using
          (norm_le_pi_norm (WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2 - θs)) b).trans hnorm
      have := abs_le.mp hda
      have := abs_le.mp hdb
      linarith
    have his : IsTopKSet θhat k (topKSet (WithLp.ofLp θs) k) :=
      (isTopKSet_iff _ _ _).mpr
        ⟨card_topKSet _ (by omega), fun a ha b hb ↦ (hstrict a ha b hb).le⟩
    exact hbad (eq_of_isTopKSet_of_strict his (isTopKSet_topKSet θhat (by omega)) hstrict)
  exact (measureReal_mono hsub).trans hacc

/-- **Individual-DP Parametric Top-$k$ Exact Recovery**: under the hypotheses of `thm_idp_linf`, if
`gapAt (WithLp.ofLp θs) k 0 hk hkn` exceeds
`2 * C * (√(n log n / (m L)) + n log n / (m L ε))`, then the perturbed MLE recovers
`topKSet (avgWinProb (parametricProbMatrix F θs)) k = topKSet (WithLp.ofLp θs) k` with failure
probability at most `C_prob * n ^ (-5 : ℤ)`. -/
theorem indiv_parametric_exact_recovery {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (L : ℕ) (hL : 1 ≤ L) :
    ∃ C c₁ c₂ C_prob : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < C_prob ∧
      ∀ {n m : ℕ}, 3 ≤ n → 1 ≤ m → ∀ {θs : EuclideanSpace ℝ (Fin n)}, θs ∈ ParamBall n →
        ∀ {ε : ℝ}, c₂ / Real.sqrt (Real.log n) < ε → ε < 1 →
          c₁ * (n : ℝ) * Real.log n / ε ≤ m →
          let γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
          let lam := 8 * (L : ℝ) * κ₁ / ε
          IsRelDifferentiallyPrivate IndivAdjacent
              (indivPerturbedMLELaw (n := n) (m := m) (L := L) F γ lam) ε 0 ∧
            ∀ (k : ℕ) (hk : 0 < k) (hkn : k < n),
              2 * C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
                  (n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) <
                gapAt (WithLp.ofLp θs) k 0 hk hkn →
              topKSet (WithLp.ofLp θs) k =
                  topKSet (avgWinProb (parametricProbMatrix F θs)) k ∧
                ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
                    (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
                  { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
                    topKSet (WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2)) k ≠
                      topKSet (avgWinProb (parametricProbMatrix F θs)) k } ≤
                  C_prob * (n : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨C, c₁, c₂, C_prob, hC, hc₁, hc₂, hCp, hthm⟩ := thm_idp_linf hF hc₀ L hL
  refine ⟨C, c₁, c₂, C_prob, hC, hc₁, hc₂, hCp,
    fun {n m} hn3 hm {θs} hθs {ε} hε_lo hε_hi hm_ge ↦ ?_⟩
  have hlog_pos : 0 < Real.log n := by linarith only [log_gt_one_of_three_le hn3]
  have hε_pos : 0 < ε := lt_trans (div_pos hc₂ (Real.sqrt_pos.mpr hlog_pos)) hε_lo
  obtain ⟨hpriv, hacc⟩ := hthm hn3 hm hθs hε_lo hε_hi hm_ge
  refine ⟨hpriv, fun k hk hkn hgap ↦
    ⟨(topKSet_avgWinProb_parametric_indiv (by omega) hF.strictMono (WithLp.ofLp θs) k).symm,
      measureReal_topKSet_ne_of_linf hn3 hm hL hF hε_pos hacc k hk hkn hgap⟩⟩

private lemma mul_zpow_pred {x : ℝ} (hx : x ≠ 0) (k : ℤ) : x * x ^ (k - 1) = x ^ k := by
  calc x * x ^ (k - 1) = x ^ (1 : ℤ) * x ^ (k - 1) := by rw [zpow_one]
    _ = x ^ (1 + (k - 1)) := (zpow_add₀ hx 1 (k - 1)).symm
    _ = x ^ k := by ring_nf

/-- **Individual-DP Full-Ranking Union Bound**: if the gap condition of
`indiv_parametric_exact_recovery` holds for every cut `k ∈ {1, ..., n - 1}`, then
`indivPerturbedMLE` recovers all top-`k` sets simultaneously with failure probability at most
`C_prob * n ^ (-4 : ℤ)`. -/
theorem indiv_parametric_full_ranking {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (L : ℕ) (hL : 1 ≤ L) :
    ∃ C c₁ c₂ C_prob : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < C_prob ∧
      ∀ {n m : ℕ}, 3 ≤ n → 1 ≤ m → ∀ {θs : EuclideanSpace ℝ (Fin n)}, θs ∈ ParamBall n →
        ∀ {ε : ℝ}, c₂ / Real.sqrt (Real.log n) < ε → ε < 1 →
          c₁ * (n : ℝ) * Real.log n / ε ≤ m →
          let γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
          let lam := 8 * (L : ℝ) * κ₁ / ε
          IsRelDifferentiallyPrivate IndivAdjacent
              (indivPerturbedMLELaw (n := n) (m := m) (L := L) F γ lam) ε 0 ∧
            ((∀ (k : ℕ) (hk : 0 < k) (hkn : k < n),
              2 * C * (Real.sqrt ((n : ℝ) * Real.log n / (m * L : ℝ)) +
                  (n : ℝ) * Real.log n / ((m * L : ℝ) * ε)) <
                gapAt (WithLp.ofLp θs) k 0 hk hkn) →
              ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
                  (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
                { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
                  ∃ k, 1 ≤ k ∧ k < n ∧
                    topKSet (WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2)) k ≠
                      topKSet (avgWinProb (parametricProbMatrix F θs)) k } ≤
                C_prob * (n : ℝ) ^ (-4 : ℤ)) := by
  obtain ⟨C, c₁, c₂, C_prob, hC, hc₁, hc₂, hCp, hrec⟩ :=
    indiv_parametric_exact_recovery hF hc₀ L hL
  refine ⟨C, c₁, c₂, C_prob, hC, hc₁, hc₂, hCp,
    fun {n m} hn3 hm {θs} hθs {ε} hε_lo hε_hi hm_ge ↦ ?_⟩
  have hlog_pos : 0 < Real.log n := by linarith only [log_gt_one_of_three_le hn3]
  have hε_pos : 0 < ε := lt_trans (div_pos hc₂ (Real.sqrt_pos.mpr hlog_pos)) hε_lo
  have hlam_pos : 0 < 8 * (L : ℝ) * κ₁ / ε := by positivity [hF.κ₁_pos]
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) (by omega)
    (isPairwiseProbMatrix_parametric hF θs)
  have _ := isProbabilityMeasure_laplaceEuclideanMeasure hlam_pos
    (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨hpriv, hk_rec⟩ := hrec hn3 hm hθs hε_lo hε_hi hm_ge
  refine ⟨hpriv, fun hgap ↦ ?_⟩
  set γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
  set lam := 8 * (L : ℝ) * κ₁ / ε
  let P := (indivDataMeasure m L (parametricProbMatrix F θs)).prod
    (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)
  rw [show { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
      ∃ k, 1 ≤ k ∧ k < n ∧
        topKSet (WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2)) k ≠
          topKSet (avgWinProb (parametricProbMatrix F θs)) k } =
      ⋃ k ∈ Finset.Ico 1 n, { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
        topKSet (WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2)) k ≠
          topKSet (avgWinProb (parametricProbMatrix F θs)) k } by
    ext q; simp [Finset.mem_Ico, and_assoc]]
  calc P.real (⋃ k ∈ Finset.Ico 1 n, { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
        topKSet (WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2)) k ≠
          topKSet (avgWinProb (parametricProbMatrix F θs)) k })
      ≤ ∑ k ∈ Finset.Ico 1 n, P.real { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
          topKSet (WithLp.ofLp (indivPerturbedMLE F γ q.1 q.2)) k ≠
            topKSet (avgWinProb (parametricProbMatrix F θs)) k } :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico 1 n, C_prob * (n : ℝ) ^ (-5 : ℤ) :=
        Finset.sum_le_sum fun k hk ↦
          (hk_rec k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
            (hgap k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)).2
    _ ≤ (n : ℝ) * (C_prob * (n : ℝ) ^ (-5 : ℤ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
        have hn_pos : (0 : ℝ) < n := by positivity
        gcongr; exact_mod_cast Nat.sub_le n 1
    _ = C_prob * ((n : ℝ) * (n : ℝ) ^ ((-4 : ℤ) - 1)) := by norm_num; ring
    _ = C_prob * (n : ℝ) ^ (-4 : ℤ) := by rw [mul_zpow_pred (by positivity) (-4)]

end Papers.arxiv_2507_09388
