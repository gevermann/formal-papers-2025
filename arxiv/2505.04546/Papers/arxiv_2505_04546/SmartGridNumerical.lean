module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang Chen, Xianping Guo, Xin Guo, Junyu
   Zhang, "Algorithms for zero-sum stochastic games with the risk-sensitive average criterion",
   arXiv:2505.04546, https://arxiv.org/abs/2505.04546. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2505_04546.SmartGridExample
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Concrete Gaussian Smart Grid Instantiation

This module formalizes the concrete Gaussian numerical instantiation of Section 5
(Equation `(\ref{P-G})`, `main.tex` lines 959–971) with $N_s = 2, N_c = 3, N_p = 2, M = 2,
\theta = 0.01$, proving:

* Positivity and unit normalization of the discretized Gaussian generation distribution $Q(k)$.
* Exact stage-cost bounds $\min_{\mathbb{K}} c = -17/20$, $\max_{\mathbb{K}} c = \ln(17/2) - 1/5$,
  and stage-cost span $M_c = \ln(17/2) + 13/20 \approx 2.7901$.
* Analytic verification of the risk-sensitivity threshold $\theta = 0.01 < \frac{-\ln(1 - \eta)}{3
  M_c}$.
* Joint intended-domain non-vacuity of Algorithms 1 and 2 on `concreteSmartGridGame` at
  $\varepsilon = 0.05 = 1/20$.

## Main declarations

* `Papers.arxiv_2505_04546.gaussianGenProb`: discretized Gaussian generation distribution
  (`(\ref{P-G})`).
* `Papers.arxiv_2505_04546.smartGridProfit`,
  `Papers.arxiv_2505_04546.smartGridPurchaseCost`,
  `Papers.arxiv_2505_04546.concreteSmartGridGame`: concrete smart grid game instance
  (`(\ref{P-G})`).
* `Papers.arxiv_2505_04546.concreteSmartGrid_isIrreducible`,
  `Papers.arxiv_2505_04546.concreteSmartGrid_hasGameValue_and_saddle`: irreducibility, existence
  of game value, and existence of stationary saddle point.
* `Papers.arxiv_2505_04546.concreteSmartGrid_minCost`,
  `Papers.arxiv_2505_04546.concreteSmartGrid_maxCost`,
  `Papers.arxiv_2505_04546.concreteSmartGrid_costSpan`: exact stage-cost extrema and span $M_c$.
* `Papers.arxiv_2505_04546.concreteSmartGrid_theta_lt_saddleThreshold`: analytic verification
  that $\theta = 0.01$ lies strictly below the Algorithm 2 contraction threshold.
* `Papers.arxiv_2505_04546.concreteSmartGrid_algo1_and_algo2_valid`: joint Algorithm 1 and
  Algorithm 2 guarantees at $\varepsilon = 0.05$.

## Source correspondence

* Equation `\label{P-G}` and numerical parameter verification (Section 5, `main.tex` lines
  959–971).
-/

public section

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_04546

section ConcreteGaussianExample

/-- Discretized Gaussian effective renewable energy generation distribution:
$Q(k) = \int_k^{k+1} \frac{1}{2\sqrt{2\pi}} \exp(-(x - 1)^2 / 8)\,dx$ for $k \in \mathbb{Z}$,
realized via Mathlib's `ProbabilityTheory.gaussianPDFReal 1 4`. -/
noncomputable def gaussianGenProb (k : ℤ) : ℝ :=
  ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), ProbabilityTheory.gaussianPDFReal 1 4 x

lemma gaussianGenProb_def (k : ℤ) :
    gaussianGenProb k =
      ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), ProbabilityTheory.gaussianPDFReal 1 4 x := by
  unfold gaussianGenProb; rfl

lemma gaussianGenProb_pos (k : ℤ) : 0 < gaussianGenProb k := by
  rw [gaussianGenProb_def, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg 1 4 x)
    (ProbabilityTheory.integrable_gaussianPDFReal 1 4).integrableOn]
  have hsupp : Function.support (ProbabilityTheory.gaussianPDFReal 1 4) = Set.univ := by
    ext x
    simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
    exact (ProbabilityTheory.gaussianPDFReal_pos 1 4 x (by norm_num : (4 : ℝ≥0) ≠ 0)).ne'
  rw [hsupp, Set.univ_inter, Real.volume_Ico]
  norm_num

lemma tsum_gaussianGenProb : ∑' k : ℤ, gaussianGenProb k = 1 := by
  have hiUnion : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hdisj : Pairwise (Disjoint on fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Ico] at hx1 hx2
    have h1 : m < n + 1 := by exact_mod_cast hx1.1.trans_lt hx2.2
    have h2 : n < m + 1 := by exact_mod_cast hx2.1.trans_lt hx1.2
    omega
  have hint :
      IntegrableOn (ProbabilityTheory.gaussianPDFReal 1 4)
        (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
    rw [hiUnion]
    exact (ProbabilityTheory.integrable_gaussianPDFReal 1 4).integrableOn
  have hsum := MeasureTheory.hasSum_integral_iUnion (fun _ : ℤ ↦ measurableSet_Ico) hdisj hint
  rw [hiUnion, MeasureTheory.setIntegral_univ,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 1 (by norm_num : (4 : ℝ≥0) ≠ 0)] at hsum
  exact hsum.tsum_eq

/-- Consumption profit function $R(b^c) = \ln(b^c + 0.4) - \ln 0.4$ for $b^c \in \{0, 1, 2, 3\}$. -/
noncomputable def smartGridProfit (bc : Fin 4) : ℝ :=
  Real.log ((bc.val : ℝ) + 2 / 5) - Real.log (2 / 5)

lemma smartGridProfit_def (bc : Fin 4) :
    smartGridProfit bc = Real.log ((bc.val : ℝ) + 2 / 5) - Real.log (2 / 5) := by
  unfold smartGridProfit; rfl

/-- Energy purchase cost $C(a, b^p) = b^p(a + b^p)/10 + \mathbf{1}_{(a, \infty)}(b^p)/4$ for
$a, b^p \in \{0, 1, 2\}$. -/
noncomputable def smartGridPurchaseCost (a bp : Fin 3) : ℝ :=
  (bp.val : ℝ) * ((a.val : ℝ) + (bp.val : ℝ)) / 10 + if a.val < bp.val then 1 / 4 else 0

lemma smartGridPurchaseCost_def (a bp : Fin 3) :
    smartGridPurchaseCost a bp =
      (bp.val : ℝ) * ((a.val : ℝ) + (bp.val : ℝ)) / 10 +
        if a.val < bp.val then 1 / 4 else 0 := by
  unfold smartGridPurchaseCost; rfl

/-- Concrete smart grid stochastic game from Section 5 with
$N_s = 2, N_c = 3, N_p = 2, M = 2, \theta = 0.01$. -/
noncomputable def concreteSmartGridGame :
    RiskSensitiveGame (Fin 3) (Fin 3) (Fin 3 × Fin 4) :=
  smartGridGame 2 2 3 2 (1 / 100) (by norm_num) gaussianGenProb
    (fun k ↦ (gaussianGenProb_pos k).le) tsum_gaussianGenProb
    smartGridProfit smartGridPurchaseCost

private lemma concreteSmartGridGame_cost (i : Fin 3) (a : Fin 3) (b : Fin 3 × Fin 4) :
    concreteSmartGridGame.cost i a b = smartGridProfit b.2 - smartGridPurchaseCost a b.1 := by
  simp [concreteSmartGridGame, smartGridGame_cost]

private lemma concreteSmartGridGame_mem_admissibleTriples
    (p : Fin 3 × Fin 3 × (Fin 3 × Fin 4)) :
    p ∈ admissibleTriples concreteSmartGridGame ↔
      p.2.2.2.val ≤ min (p.1.val + p.2.2.1.val) 3 := by
  rw [mem_admissibleTriples_iff]
  simp only [concreteSmartGridGame, smartGridGame_admA, smartGridGame_admB,
    mem_smartGridAdmA_iff, mem_smartGridAdmB_iff, true_and]

private lemma concreteSmartGrid_admissibleTriples_eq :
    admissibleTriples concreteSmartGridGame =
      (Finset.univ : Finset (Fin 3 × Fin 3 × (Fin 3 × Fin 4))).filter
        (fun p ↦ p.2.2.2.val ≤ min (p.1.val + p.2.2.1.val) 3) := by
  ext p
  rw [concreteSmartGridGame_mem_admissibleTriples, Finset.mem_filter]
  simp

/-- The concrete Gaussian smart grid game satisfies Assumption 3.1 (`IsIrreducibleGame`). -/
theorem concreteSmartGrid_isIrreducible : IsIrreducibleGame concreteSmartGridGame := by
  refine smartGridGame_isIrreducible_of_strongSupport 2 2 3 2 (1 / 100) (by norm_num)
    (fun k ↦ (gaussianGenProb_pos k).le) tsum_gaussianGenProb
    smartGridProfit smartGridPurchaseCost ?_
  rw [smartGridStrongSupportAssump_def]
  intro _ k _ _
  exact gaussianGenProb_pos k

/-- The concrete Gaussian smart grid game admits a game value and a stationary saddle point. -/
theorem concreteSmartGrid_hasGameValue_and_saddle :
    HasGameValue concreteSmartGridGame ∧
      ∃ (φ_star : StationaryPolicy1 concreteSmartGridGame)
        (ψ_star : StationaryPolicy2 concreteSmartGridGame),
        IsSaddlePoint concreteSmartGridGame φ_star.toPolicy1 ψ_star.toPolicy2 := by
  refine smartGridGame_hasGameValue_and_saddle_of_strongSupport 2 2 3 2 (1 / 100) (by norm_num)
    (fun k ↦ (gaussianGenProb_pos k).le) tsum_gaussianGenProb
    smartGridProfit smartGridPurchaseCost ?_
  rw [smartGridStrongSupportAssump_def]
  intro _ k _ _
  exact gaussianGenProb_pos k

private lemma smartGridProfit_nonneg (bc : Fin 4) : 0 ≤ smartGridProfit bc := by
  rw [smartGridProfit_def]
  have hle : (2 : ℝ) / 5 ≤ (bc.val : ℝ) + 2 / 5 := by
    have : (0 : ℝ) ≤ bc.val := Nat.cast_nonneg _
    linarith
  linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2 / 5) hle]

private lemma smartGridProfit_le_three (bc : Fin 4) :
    smartGridProfit bc ≤ Real.log (17 / 2) := by
  rw [smartGridProfit_def]
  have hle : (bc.val : ℝ) + 2 / 5 ≤ 17 / 5 := by
    have : (bc.val : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp bc.isLt
    linarith
  have hdiv : Real.log (17 / 5) - Real.log (2 / 5) = Real.log (17 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  linarith [Real.log_le_log (by positivity) hle]

private lemma smartGridProfit_le_two (bc : Fin 3) :
    smartGridProfit ⟨bc.val, by omega⟩ ≤ Real.log 6 := by
  rw [smartGridProfit_def]
  have hle : (bc.val : ℝ) + 2 / 5 ≤ 12 / 5 := by
    have : (bc.val : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp bc.isLt
    linarith
  have hdiv : Real.log (12 / 5) - Real.log (2 / 5) = Real.log 6 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  linarith [Real.log_le_log (by positivity) hle]

private lemma smartGridPurchaseCost_le (a bp : Fin 3) :
    smartGridPurchaseCost a bp ≤ 17 / 20 := by
  fin_cases a <;> fin_cases bp <;> simp [smartGridPurchaseCost_def] <;> norm_num

/-- Exact minimum stage payoff $\min_{\mathbb{K}} c = -17 / 20$ of `concreteSmartGridGame`
(attained at $i = 0, a = 1, b = (2, 0)$). -/
theorem concreteSmartGrid_minCost : minCost concreteSmartGridGame = -17 / 20 := by
  rw [minCost_def]
  simp_rw [concreteSmartGrid_admissibleTriples_eq, concreteSmartGridGame_cost]
  refine le_antisymm ?_ ?_
  · let p₀ : Fin 3 × Fin 3 × (Fin 3 × Fin 4) :=
      (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩)
    have hp₀ : p₀ ∈ (Finset.univ : Finset (Fin 3 × Fin 3 × (Fin 3 × Fin 4))).filter
        (fun p ↦ p.2.2.2.val ≤ min (p.1.val + p.2.2.1.val) 3) := by decide
    have hcost : smartGridProfit p₀.2.2.2 - smartGridPurchaseCost p₀.2.1 p₀.2.2.1 = -17 / 20 := by
      simp [p₀, smartGridProfit_def, smartGridPurchaseCost_def]; norm_num
    rw [← hcost]
    exact Finset.inf'_le
      (fun p : Fin 3 × Fin 3 × (Fin 3 × Fin 4) ↦
        smartGridProfit p.2.2.2 - smartGridPurchaseCost p.2.1 p.2.2.1) hp₀
  · refine Finset.le_inf' _ _ fun p _ ↦ ?_
    linarith [smartGridProfit_nonneg p.2.2.2, smartGridPurchaseCost_le p.2.1 p.2.2.1]

/-- Exact maximum stage payoff $\max_{\mathbb{K}} c = \ln(17/2) - 1/5$ of `concreteSmartGridGame`
(attained at $i = 2, a = 1, b = (1, 3)$). -/
theorem concreteSmartGrid_maxCost :
    maxCost concreteSmartGridGame = Real.log (17 / 2) - 1 / 5 := by
  rw [maxCost_def]
  simp_rw [concreteSmartGrid_admissibleTriples_eq, concreteSmartGridGame_cost]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun p hp ↦ ?_
    have hbp_cond := (Finset.mem_filter.mp hp).2
    by_cases hbp0 : p.2.2.1 = 0
    · have hbc_le : p.2.2.2.val ≤ 2 := by
        have hi : p.1.val ≤ 2 := Nat.lt_succ_iff.mp p.1.isLt
        rw [hbp0] at hbp_cond; simp only [Fin.val_zero, add_zero] at hbp_cond; omega
      have hprof : smartGridProfit p.2.2.2 ≤ Real.log 6 := by
        simpa using smartGridProfit_le_two ⟨p.2.2.2.val, by omega⟩
      have hcost_nonneg : 0 ≤ smartGridPurchaseCost p.2.1 p.2.2.1 := by
        rw [hbp0]; simp [smartGridPurchaseCost_def]
      have hexp_lt : Real.exp (1 / 5 : ℝ) ≤ 17 / 12 := by
        have h1 : Real.exp (-(1 / 5 : ℝ)) ≥ 1 - 1 / 5 := by
          linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
        rw [show Real.exp (1 / 5 : ℝ) = (Real.exp (-(1 / 5 : ℝ)))⁻¹ by rw [Real.exp_neg, inv_inv],
          inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      have hlog_ge : (1 : ℝ) / 5 ≤ Real.log (17 / 12) := by
        rw [← Real.log_exp (1 / 5 : ℝ)]
        exact Real.log_le_log (Real.exp_pos _) hexp_lt
      have hlog_sub : Real.log (17 / 2) - Real.log 6 = Real.log (17 / 12) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      linarith
    · have hcost_ge : (1 : ℝ) / 5 ≤ smartGridPurchaseCost p.2.1 p.2.2.1 := by
        rcases p with ⟨i, a, bp, bc⟩
        fin_cases a <;> fin_cases bp
        · exact (hbp0 rfl).elim
        · simp [smartGridPurchaseCost_def] at *; norm_num
        · simp [smartGridPurchaseCost_def] at *; norm_num
        · exact (hbp0 rfl).elim
        · simp [smartGridPurchaseCost_def] at *; norm_num
        · simp [smartGridPurchaseCost_def] at *; norm_num
        · exact (hbp0 rfl).elim
        · simp [smartGridPurchaseCost_def] at *; norm_num
        · simp [smartGridPurchaseCost_def] at *; norm_num
      linarith [smartGridProfit_le_three p.2.2.2]
  · let p₁ : Fin 3 × Fin 3 × (Fin 3 × Fin 4) :=
      (⟨2, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩)
    have hp₁ : p₁ ∈ (Finset.univ : Finset (Fin 3 × Fin 3 × (Fin 3 × Fin 4))).filter
        (fun p ↦ p.2.2.2.val ≤ min (p.1.val + p.2.2.1.val) 3) := by decide
    have hcost : smartGridProfit p₁.2.2.2 - smartGridPurchaseCost p₁.2.1 p₁.2.2.1 =
        Real.log (17 / 2) - 1 / 5 := by
      simp only [p₁, smartGridProfit_def, smartGridPurchaseCost_def, Nat.lt_irrefl, ↓reduceIte]
      have hdiv : Real.log ((3 : ℝ) + 2 / 5) - Real.log (2 / 5) = Real.log (17 / 2) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      linarith
    rw [← hcost]
    exact Finset.le_sup'
      (fun p : Fin 3 × Fin 3 × (Fin 3 × Fin 4) ↦
        smartGridProfit p.2.2.2 - smartGridPurchaseCost p.2.1 p.2.2.1) hp₁

/-- Exact stage-cost span $M_c = \ln(17/2) + 13/20 \approx 2.7901$ of `concreteSmartGridGame`
(`main.tex` line 968). -/
theorem concreteSmartGrid_costSpan :
    costSpan concreteSmartGridGame = Real.log (17 / 2) + 13 / 20 := by
  rw [costSpan_def, concreteSmartGrid_maxCost, concreteSmartGrid_minCost]; ring

private lemma integral_Ioi_one_gaussianPDFReal :
    (∫ x in Set.Ioi (1 : ℝ), ProbabilityTheory.gaussianPDFReal 1 4 x) = 1 / 2 := by
  have hshift :
      (∫ x in Set.Ioi (1 : ℝ), ProbabilityTheory.gaussianPDFReal 1 4 x) =
        ∫ y in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 1 4 (y + 1) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self
        (fun x : ℝ ↦ (Set.Ioi (1 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal 1 4) x) 1]
    congr 1 with y
    by_cases hy : 0 < y
    · simp [Set.mem_Ioi, hy, show 1 < y + 1 by linarith]
    · simp [Set.mem_Ioi, hy, show ¬ (1 < y + 1) by linarith]
  have hfun :
      (fun y : ℝ ↦ ProbabilityTheory.gaussianPDFReal 1 4 (y + 1)) =
        fun y : ℝ ↦ (√(2 * Real.pi * 4))⁻¹ * Real.exp (-(1 / 8 : ℝ) * y ^ 2) := by
    funext y; rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_ofNat, add_sub_cancel_right]; congr 2; ring
  rw [hshift, hfun, MeasureTheory.integral_const_mul, integral_gaussian_Ioi (1 / 8 : ℝ),
    show √(Real.pi / (1 / 8 : ℝ)) = √(2 * Real.pi * 4) by congr 1; ring]
  have hne : √(2 * Real.pi * 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hne]

private lemma integral_Ici_two_gaussianPDFReal_ge :
    (1 : ℝ) / 4 ≤ ∫ x in Set.Ici (2 : ℝ), ProbabilityTheory.gaussianPDFReal 1 4 x := by
  let f := ProbabilityTheory.gaussianPDFReal 1 4
  have hf_int : Integrable f := ProbabilityTheory.integrable_gaussianPDFReal 1 4
  have hunion : Set.Ici (1 : ℝ) = Set.Ico (1 : ℝ) 2 ∪ Set.Ici (2 : ℝ) := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]; constructor
    · intro hx; by_cases hx2 : x < 2 <;> [exact Or.inl ⟨hx, hx2⟩; exact Or.inr (not_lt.mp hx2)]
    · rintro (⟨hx, _⟩ | hx) <;> linarith
  have hdisj : Disjoint (Set.Ico (1 : ℝ) 2) (Set.Ici (2 : ℝ)) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_Ico, Set.mem_Ici] at hx1 hx2; linarith
  have hsplit :
      (∫ x in Set.Ici (1 : ℝ), f x) =
        (∫ x in Set.Ico (1 : ℝ) 2, f x) + (∫ x in Set.Ici (2 : ℝ), f x) := by
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ici hf_int.integrableOn
      hf_int.integrableOn]
  have hle_const : ∀ x ∈ Set.Ico (1 : ℝ) 2, f x ≤ (1 : ℝ) / 4 := fun x _ ↦ by
    dsimp [f]; rw [ProbabilityTheory.gaussianPDFReal_def]; simp only [NNReal.coe_ofNat]
    have hexp : Real.exp (-(x - 1) ^ 2 / (2 * 4)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg _; linarith
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hsqrt : (4 : ℝ) ≤ √(2 * Real.pi * 4) :=
      calc (4 : ℝ) = √(4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √(2 * Real.pi * 4) :=
          Real.sqrt_le_sqrt (by linarith [show (4 : ℝ) ^ 2 = 16 by norm_num])
    have hinv : (√(2 * Real.pi * 4))⁻¹ ≤ 1 / 4 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hsqrt
    calc (√(2 * Real.pi * 4))⁻¹ * Real.exp (-(x - 1) ^ 2 / (2 * 4))
        ≤ (√(2 * Real.pi * 4))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ 1 / 4 := by linarith
  have hico_le : (∫ x in Set.Ico (1 : ℝ) 2, f x) ≤ 1 / 4 := by
    have h := MeasureTheory.setIntegral_mono_on hf_int.integrableOn
      (integrableOn_const (by simp [Real.volume_Ico])) measurableSet_Ico hle_const
    simp only [MeasureTheory.setIntegral_const, smul_eq_mul] at h; norm_num at h; exact h
  have hici1 : (∫ x in Set.Ici (1 : ℝ), f x) = 1 / 2 := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]; exact integral_Ioi_one_gaussianPDFReal
  linarith

private lemma concreteSmartGrid_transProb_two_ge (i : Fin 3) (a : Fin 3)
    {b : Fin 3 × Fin 4} (hb : b ∈ concreteSmartGridGame.admB i) :
    (1 : ℝ) / 4 ≤ concreteSmartGridGame.transProb i a b ⟨2, by omega⟩ := by
  have hite_nonneg : ∀ (P : Prop) [Decidable P] (k : ℤ),
      0 ≤ if P then gaussianGenProb k else 0 := fun P _ k ↦ by
    by_cases hP : P
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hP).elim)]; exact (gaussianGenProb_pos k).le
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hP h).elim)]
  have hite_le : ∀ (P : Prop) [Decidable P] (k : ℤ),
      (if P then gaussianGenProb k else 0) ≤ gaussianGenProb k := fun P _ k ↦ by
    by_cases hP : P
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hP).elim)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hP h).elim)]; exact (gaussianGenProb_pos k).le
  have hge_tsum :
      (∑' k : ℤ, if (2 : ℤ) ≤ k then gaussianGenProb k else 0) ≤
        concreteSmartGridGame.transProb i a b ⟨2, by omega⟩ := by
    simp only [concreteSmartGridGame, smartGridGame_transProb]
    rw [smartGridTransProb_eq_tsum_hitCond (by omega)]
    have hsumm : Summable gaussianGenProb := summable_of_tsum_eq_one tsum_gaussianGenProb
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (Summable.of_nonneg_of_le (fun k ↦ hite_nonneg _ k) (fun k ↦ hite_le _ k) hsumm)
      (Summable.of_nonneg_of_le (fun k ↦ hite_nonneg _ k) (fun k ↦ hite_le _ k) hsumm)
    have hbc_le : b.2.val ≤ min (i.val + b.1.val) 3 :=
      mem_smartGridAdmB_iff.mp (by simpa [concreteSmartGridGame] using hb)
    by_cases hk : (2 : ℤ) ≤ k
    · have hhit : smartGridHitCond 2 (smartGridNetSupply 2 2 3 i b) ⟨2, by omega⟩ k := by
        rw [smartGridHitCond_def]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, lt_self_iff_false, Nat.cast_ofNat]
        rw [smartGridNetSupply_def]; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hhit).elim)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]
      exact hite_nonneg _ k
  let f := ProbabilityTheory.gaussianPDFReal 1 4
  have hiUnion : (⋃ n : ℕ, Set.Ico ((n + 2 : ℕ) : ℝ) (((n + 2 : ℕ) : ℝ) + 1)) =
      Set.Ici (2 : ℝ) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici]
    refine ⟨fun ⟨n, hn, _⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 n
      linarith
    · have hfl : (2 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
      have hcast : ((Int.toNat (⌊x⌋ - 2) + 2 : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by
        have : ((Int.toNat (⌊x⌋ - 2) + 2 : ℕ) : ℤ) = ⌊x⌋ := by omega
        exact_mod_cast this
      exact ⟨Int.toNat (⌊x⌋ - 2), hcast ▸ Int.floor_le x, hcast ▸ Int.lt_floor_add_one x⟩
  have hdisj :
      Pairwise (Disjoint on fun n : ℕ ↦ Set.Ico ((n + 2 : ℕ) : ℝ) (((n + 2 : ℕ) : ℝ) + 1)) := by
    intro m n hmn; rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_Ico] at hx1 hx2
    have h1 : m + 2 < n + 2 + 1 := by exact_mod_cast hx1.1.trans_lt hx2.2
    have h2 : n + 2 < m + 2 + 1 := by exact_mod_cast hx2.1.trans_lt hx1.2
    omega
  have hint :
      IntegrableOn f (⋃ n : ℕ, Set.Ico ((n + 2 : ℕ) : ℝ) (((n + 2 : ℕ) : ℝ) + 1)) := by
    rw [hiUnion]; exact (ProbabilityTheory.integrable_gaussianPDFReal 1 4).integrableOn
  have hsum_nat :=
    MeasureTheory.hasSum_integral_iUnion (fun _ : ℕ ↦ measurableSet_Ico) hdisj hint
  rw [hiUnion] at hsum_nat
  have htsum_eq :
      (∑' k : ℤ, if (2 : ℤ) ≤ k then gaussianGenProb k else 0) =
        ∑' n : ℕ, gaussianGenProb (n + 2 : ℕ) := by
    let S : Set ℤ := {k : ℤ | (2 : ℤ) ≤ k}
    let e : ℕ ≃ S :=
      { toFun := fun n ↦ ⟨(n + 2 : ℕ), by dsimp [S]; omega⟩
        invFun := fun k ↦ Int.toNat (k.1 - 2)
        left_inv := fun n ↦ by simp
        right_inv := fun ⟨k, hk⟩ ↦ by dsimp [S] at hk; ext; simp; omega }
    have hind :
        (fun k : ℤ ↦ if (2 : ℤ) ≤ k then gaussianGenProb k else 0) =
          S.indicator gaussianGenProb := by
      funext k; simp [S, Set.indicator]
    rw [hind, ← tsum_subtype S gaussianGenProb, ← e.tsum_eq]; rfl
  have hnat_eq : (∑' n : ℕ, gaussianGenProb (n + 2 : ℕ)) = ∫ x in Set.Ici (2 : ℝ), f x := by
    simpa [gaussianGenProb_def, f] using hsum_nat.tsum_eq
  linarith [integral_Ici_two_gaussianPDFReal_ge]

/-- Risk-sensitivity threshold verification (`main.tex` line 968):
$\theta = 0.01 < \frac{-\ln(1 - \eta)}{3 M_c}$ for `concreteSmartGridGame`. -/
theorem concreteSmartGrid_theta_lt_saddleThreshold :
    bestAnchorReturnRate concreteSmartGridGame < 1 →
      concreteSmartGridGame.theta <
        saddleThreshold concreteSmartGridGame (bestAnchorReturnRate concreteSmartGridGame) := by
  intro heta_lt1
  let s2 : Fin 3 := ⟨2, by omega⟩
  have havoid : ∀ (k : ℕ) (i : Fin 3),
      avoidanceProb concreteSmartGridGame s2 k i ≤ ((3 : ℝ) / 4) ^ k := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
        intro i; rw [avoidanceProb_succ]
        refine Finset.sup'_le _ _ fun ab hab ↦ ?_
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        have hsum_ne :
            ∑ i₁ ∈ Finset.univ.filter (· ≠ s2),
              concreteSmartGridGame.transProb i ab.1 ab.2 i₁ ≤ (3 : ℝ) / 4 := by
          have htot := concreteSmartGridGame.transProb_sum_eq_one i ab.1 ha ab.2 hb
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s2),
            show Finset.univ.erase s2 = Finset.univ.filter (· ≠ s2) by ext r; simp] at htot
          linarith [concreteSmartGrid_transProb_two_ge i ab.1 hb]
        calc
          ∑ i₁ ∈ Finset.univ.filter (· ≠ s2),
              concreteSmartGridGame.transProb i ab.1 ab.2 i₁ *
                avoidanceProb concreteSmartGridGame s2 k i₁
            ≤ ∑ i₁ ∈ Finset.univ.filter (· ≠ s2),
                concreteSmartGridGame.transProb i ab.1 ab.2 i₁ * ((3 : ℝ) / 4) ^ k :=
              Finset.sum_le_sum fun i₁ _ ↦
                mul_le_mul_of_nonneg_left (ih i₁)
                  (concreteSmartGridGame.transProb_nonneg i ab.1 ha ab.2 hb i₁)
          _ = (∑ i₁ ∈ Finset.univ.filter (· ≠ s2),
                concreteSmartGridGame.transProb i ab.1 ab.2 i₁) * ((3 : ℝ) / 4) ^ k := by
              rw [Finset.sum_mul]
          _ ≤ ((3 : ℝ) / 4) * ((3 : ℝ) / 4) ^ k :=
              mul_le_mul_of_nonneg_right hsum_ne (by positivity)
          _ = ((3 : ℝ) / 4) ^ (k + 1) := by ring
  have h1m_le : 1 - bestAnchorReturnRate concreteSmartGridGame ≤ 1 / 2 := by
    have hanc := anchorReturnRate_le_bestAnchorReturnRate concreteSmartGridGame s2
    rw [anchorReturnRate_def] at hanc
    have hsup :
        Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 3 ↦ avoidanceProb concreteSmartGridGame s2 (Fintype.card (Fin 3)) i) ≤
            1 / 2 := by
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have h3 := havoid 3 i
      rw [show Fintype.card (Fin 3) = 3 from Fintype.card_fin 3]
      linarith [show ((3 : ℝ) / 4) ^ 3 ≤ 1 / 2 by norm_num]
    linarith
  have h1m_pos : 0 < 1 - bestAnchorReturnRate concreteSmartGridGame := sub_pos.mpr heta_lt1
  have hnum_ge : (1 : ℝ) / 2 ≤ -Real.log (1 - bestAnchorReturnRate concreteSmartGridGame) := by
    have hlog := Real.log_le_log h1m_pos h1m_le
    rw [one_div, Real.log_inv] at hlog; linarith [Real.log_two_gt_d9]
  have hspan_pos : 0 < costSpan concreteSmartGridGame := by
    rw [concreteSmartGrid_costSpan]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 17 / 2)]
  have hspan_lt : costSpan concreteSmartGridGame < 9 := by
    rw [concreteSmartGrid_costSpan]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17 / 2)]
  have hden_pos : 0 < (Fintype.card (Fin 3) : ℝ) * costSpan concreteSmartGridGame := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]; positivity
  have hden_lt : (Fintype.card (Fin 3) : ℝ) * costSpan concreteSmartGridGame < 27 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith
  have hth : concreteSmartGridGame.theta = 1 / 100 := by
    simp [concreteSmartGridGame, smartGridGame_theta]
  rw [saddleThreshold_def, lt_div_iff₀ hden_pos, hth]; nlinarith

/-- Joint intended-domain non-vacuity of Algorithms 1 and 2 on `concreteSmartGridGame` at
$\varepsilon = 0.05 = 1 / 20$ (`main.tex` lines 967–971): shifting costs by $c_0 = 17 / 20$
satisfies all hypotheses of `algo1Value_spec` and `algo2SaddlePair_isEpsSaddlePoint`, yielding
both an $\varepsilon$-approximation of the game value and an $\varepsilon$-saddle point of
`concreteSmartGridGame`. -/
theorem concreteSmartGrid_algo1_and_algo2_valid :
    let G := concreteSmartGridGame
    let G_pos := shiftedGame G (17 / 20)
    IsNonnegCost G_pos ∧
      IsIrreducibleGame G_pos ∧
      0 < costSpan G_pos ∧
      IsEpsValueApprox G (1 / 20) (algo1Value G_pos (1 / 20) - 17 / 20) ∧
      IsEpsSaddlePoint G (1 / 20)
        (algo2SaddlePair G_pos (1 / 20)).1.ofShifted.toPolicy1
        (algo2SaddlePair G_pos (1 / 20)).2.ofShifted.toPolicy2 := by
  intro G G_pos
  have hc_pos : IsNonnegCost G_pos := by
    rw [isNonnegCost_iff]
    intro i a ha b hb
    rw [shiftedGame_cost]
    have hmin := minCost_le_cost G (by simpa [G_pos] using ha) (by simpa [G_pos] using hb)
    rw [concreteSmartGrid_minCost] at hmin
    linarith
  have hirr_pos : IsIrreducibleGame G_pos :=
    (isIrreducibleGame_shiftedGame G (17 / 20)).mpr concreteSmartGrid_isIrreducible
  have hspan : 0 < costSpan G := by
    rw [concreteSmartGrid_costSpan]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 17 / 2)]
  have hspan_pos : 0 < costSpan G_pos := by rwa [costSpan_shiftedGame_eq]
  obtain ⟨hval, hsad⟩ := algo2SaddlePair_isEpsSaddlePoint_of_shifted hirr_pos hc_pos hspan
    (by norm_num : (0 : ℝ) < 1 / 20) concreteSmartGrid_theta_lt_saddleThreshold
  exact ⟨hc_pos, hirr_pos, hspan_pos, hval, hsad⟩

end ConcreteGaussianExample

end Papers.arxiv_2505_04546
