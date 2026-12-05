module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24173.Defs
public import Papers.arxiv_2509_24173.SubspaceDecomp
public import Papers.arxiv_2509_24173.InverseTrace
public import Papers.arxiv_2509_24173.SaddleClosedForm
public import Papers.arxiv_2509_24173.BlockDesignDefs
public import Papers.arxiv_2509_24173.ExtremalAndFisher
public import Papers.arxiv_2509_24173.ExtremalULDP
public import Papers.arxiv_2509_24173.SaddlePointOpt
public import Papers.arxiv_2509_24173.ExtremalScores
public import Papers.arxiv_2509_24173.UniformCRLB
public import Papers.arxiv_2509_24173.UBDDefs
public import Papers.arxiv_2509_24173.ConverseBound
public import Papers.arxiv_2509_24173.Achievability
public import Papers.arxiv_2509_24173.SchemeComparisons
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Main Results: Optimal ULDP Trade-Off, Fixed-$n$ Unbiased Optimality, and Scheme Comparisons

This module assembles the headline results of Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun Nam,
and Si-Hyeon Lee, *"Fundamental Limit of Discrete Distribution Estimation under Utility-Optimized
Local Differential Privacy"* (`arXiv:2509.24173v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_24173.worstCaseMSE_uBDEstimator_one_of_saddlePoint`,
  `Papers.arxiv_2509_24173.worstCaseMSE_uBDEstimator_of_saddlePoint`,
  `Papers.arxiv_2509_24173.asymptoticError_uBDEstimator_of_saddlePoint`,
  `Papers.arxiv_2509_24173.cor_uBDOpt`,
  `Papers.arxiv_2509_24173.thm_uldpOptPUT`:
  Corollary 12 (`cor:uBDOpt`) and Theorem 3 (`thm:ULDP_opt_PUT`, eq. `eq:ULDPOptPUT`).
- `Papers.arxiv_2509_24173.IsUnbiasedEstimatorN`,
  `Papers.arxiv_2509_24173.unbiasedCRLB`,
  `Papers.arxiv_2509_24173.fixed_n_unbiased_opt_uBD`:
  finite-sample unbiased Cramér-Rao lower bound and fixed-$n$ minimax optimality of saddle-point
  uBD schemes among all unbiased $(v, \epsilon)$-ULDP schemes (Remark 5).
- `Papers.arxiv_2509_24173.thm_closedForm_caseA`,
  `Papers.arxiv_2509_24173.thm_closedForm_caseB`,
  `Papers.arxiv_2509_24173.rmk_uldpToLDPTight`,
  `Papers.arxiv_2509_24173.cor_uRROptNaive`,
  `Papers.arxiv_2509_24173.cor_uBDk2optimal_caseA`,
  `Papers.arxiv_2509_24173.cor_uBDk2optimal_caseB`,
  `Papers.arxiv_2509_24173.cor_uSSStrictSuboptimal`,
  `Papers.arxiv_2509_24173.cor_uSSStrictSuboptimal_scheme`:
  Theorem 4 (`thm:closedFormExpPreciseForm`), `rmk:ULDPtoLDPTight`, Corollary 5 (`cor:uRROptNaive`),
  Corollary 14 (`cor:uBDk2optimal`) with communication optimality (Remark 7), and Corollary 6
  (`cor:uSSStrictSuboptimal`) under both literal and repaired Appendix F coefficients.
- `Papers.arxiv_2509_24173.nonvacuity_uBD_five_three`,
  `Papers.arxiv_2509_24173.nonvacuity_caseA_uRR`,
  `Papers.arxiv_2509_24173.nonvacuity_caseB_uSS`:
  explicit non-vacuity witnesses on intended parameter regimes.

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.24173v1`):

- Section IV, Theorem 3 (`\label{thm:ULDP_opt_PUT}`, lines 393–413) & Section VI-B, Corollary 12
  (`\label{cor:uBDOpt}`, lines 833–846): `cor_uBDOpt`, `thm_uldpOptPUT`.
- Section VI-B, Remark 5 (lines 847–850): `IsUnbiasedEstimatorN`, `unbiasedCRLB`,
  `fixed_n_unbiased_opt_uBD`.
- Section IV, Theorem 4 (`\label{thm:closedFormExpPreciseForm}`, lines 432–455), Corollaries 5–6
  (lines 459–467), Remark 3 (`\label{rmk:ULDPtoLDPTight}`, lines 474–481), and Section VI-C,
  Corollary 14 (`\label{cor:uBDk2optimal}`, lines 880–894) & Remark 7 (`\label{cor:comm_eff_uBD}`,
  lines 900–905).

## Formalization Notes

See `Papers.arxiv_2509_24173.SchemeComparisons` for the Appendix F sign discrepancy in $L_2(k)$
(`main.tex` lines 1526, 1542–1543); `cor_uSSStrictSuboptimal` and `cor_uSSStrictSuboptimal_scheme`
cover both the literal `uSSL2` and the repaired `uSSL2Repaired`.
-/

public section

open scoped BigOperators ENNReal Matrix Finset

namespace Papers.arxiv_2509_24173

/-! ### Section 1: Corollary 12 (`cor:uBDOpt`) and Theorem 3 (`thm:ULDP_opt_PUT`) -/

/-- Worst-case $1$-sample MSE of a $(w, v, \epsilon, \alpha^*, t^*)$-uBD scheme at a saddle point
$(\alpha^*, t^*)$ equals $M(\alpha^*, t^*)$ (`cor:uBDOpt`, `main.tex` lines 837–845). -/
theorem worstCaseMSE_uBDEstimator_one_of_saddlePoint {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε αStar : ℝ} {tStar : Fin v → ℝ} (hε : 0 < ε)
    (hs : IsUldpSaddlePoint w v ε αStar tStar)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v tStar E b r lam) :
    worstCaseMSE (uBDMech w v E b r ε tStar)
      (uBDEstimator w v E b r ε αStar tStar 1) = uldpObjective w v ε αStar tStar := by
  obtain ⟨hα, ht, ht_ne, _, _⟩ := isUldpSaddlePoint_iff.mp hs
  rw [worstCaseMSE_uBDEstimator_eq_sSup hv hvw hε hα ht ht_ne hFam]
  let φ : ℝ → ℝ := fun β ↦
    -((w : ℝ) / ((v : ℝ) * ((w : ℝ) - (v : ℝ)))) * (β - αStar) ^ 2 +
      (β - αStar) * uldpObjectiveDeriv w v ε αStar tStar + uldpObjective w v ε αStar tStar
  change sSup (φ '' Set.Icc (0 : ℝ) 1) = uldpObjective w v ε αStar tStar
  have hfoc := uldpObjectiveDeriv_foc_of_isUldpSaddlePoint hv hvw hε hs
  have hφ_le : ∀ β ∈ Set.Icc (0 : ℝ) 1, φ β ≤ uldpObjective w v ε αStar tStar := fun β hβ ↦ by
    have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    have hwv_pos : (0 : ℝ) < (w : ℝ) - (v : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hvw)
    have hq_nn : 0 ≤ (w : ℝ) / ((v : ℝ) * ((w : ℝ) - (v : ℝ))) * (β - αStar) ^ 2 := by
      positivity
    have hlin_le : (β - αStar) * uldpObjectiveDeriv w v ε αStar tStar ≤ 0 := by
      by_cases h0 : αStar = 0
      · subst h0
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hβ.1]) (hfoc.2.1 rfl)
      · by_cases h1 : αStar = 1
        · subst h1
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hβ.2]) (hfoc.2.2 rfl)
        · have hIoo : αStar ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hα.1 (Ne.symm h0), lt_of_le_of_ne hα.2 h1⟩
          rw [hfoc.1 hIoo, mul_zero]
    dsimp only [φ]
    linarith
  have hbdd : BddAbove (φ '' Set.Icc (0 : ℝ) 1) :=
    ⟨uldpObjective w v ε αStar tStar, by rintro _ ⟨β, hβ, rfl⟩; exact hφ_le β hβ⟩
  have hα_val : φ αStar = uldpObjective w v ε αStar tStar := by dsimp only [φ]; ring
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨φ αStar, αStar, hα, rfl⟩ ?_
    rintro _ ⟨β, hβ, rfl⟩
    exact hφ_le β hβ
  · exact hα_val ▸ le_csSup hbdd ⟨αStar, hα, rfl⟩

/-- Worst-case $n$-sample MSE of a $(w, v, \epsilon, \alpha^*, t^*)$-uBD scheme at a saddle point
$(\alpha^*, t^*)$ equals $M(\alpha^*, t^*) / n$ for every $n \ge 1$. -/
theorem worstCaseMSE_uBDEstimator_of_saddlePoint {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε αStar : ℝ} {tStar : Fin v → ℝ} (hε : 0 < ε)
    (hs : IsUldpSaddlePoint w v ε αStar tStar)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v tStar E b r lam) {n : ℕ} (hn : 1 ≤ n) :
    worstCaseMSE (uBDMech w v E b r ε tStar)
      (uBDEstimator w v E b r ε αStar tStar n) = uldpObjective w v ε αStar tStar / (n : ℝ) := by
  obtain ⟨hα, ht, ht_ne, _, _⟩ := isUldpSaddlePoint_iff.mp hs
  rw [worstCaseMSE_uBDEstimator_eq_div hv hvw hε hα ht ht_ne hFam hn,
    worstCaseMSE_uBDEstimator_one_of_saddlePoint hv hvw hε hs hFam]

/-- Asymptotic estimation error of a $(w, v, \epsilon, \alpha^*, t^*)$-uBD scheme at a saddle point
$(\alpha^*, t^*)$ equals `ENNReal.ofReal (uldpObjective w v ε αStar tStar)`. -/
theorem asymptoticError_uBDEstimator_of_saddlePoint {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε αStar : ℝ} {tStar : Fin v → ℝ} (hε : 0 < ε)
    (hs : IsUldpSaddlePoint w v ε αStar tStar)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v tStar E b r lam) :
    asymptoticError (uBDMech w v E b r ε tStar) (uBDEstimator w v E b r ε αStar tStar) =
      ENNReal.ofReal (uldpObjective w v ε αStar tStar) := by
  obtain ⟨hα, ht, ht_ne, _, _⟩ := isUldpSaddlePoint_iff.mp hs
  rw [asymptoticError_uBDEstimator_eq hv hvw hε hα ht ht_ne hFam,
    worstCaseMSE_uBDEstimator_one_of_saddlePoint hv hvw hε hs hFam]

/-- **Corollary 12 (`cor:uBDOpt`, `main.tex` lines 833–846)**: at any saddle point
$(\alpha^*, t^*)$ of $M(\alpha, t)$, every $(w, v, \epsilon, \alpha^*, t^*)$-uBD scheme is
asymptotically optimal and $M^*(w, v, \epsilon) = M(\alpha^*, t^*)$. -/
theorem cor_uBDOpt {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε αStar : ℝ} {tStar : Fin v → ℝ}
    (hε : 0 < ε) (hs : IsUldpSaddlePoint w v ε αStar tStar)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v tStar E b r lam) :
    IsAsymptoticallyOptimal w v ε (uBDMech w v E b r ε tStar)
        (uBDEstimator w v E b r ε αStar tStar) ∧
      optPUT w v ε = ENNReal.ofReal (uldpObjective w v ε αStar tStar) := by
  obtain ⟨_, ht, _, _, _⟩ := isUldpSaddlePoint_iff.mp hs
  have huldp := isULDPMechanism_uBDMech hv hvw hε ht hFam
  have hach := asymptoticError_uBDEstimator_of_saddlePoint hv hvw hε hs hFam
  have hopt_le : optPUT w v ε ≤ ENNReal.ofReal (uldpObjective w v ε αStar tStar) :=
    (optPUT_le_asymptoticError huldp _).trans_eq hach
  have hopt_eq : optPUT w v ε = ENNReal.ofReal (uldpObjective w v ε αStar tStar) :=
    le_antisymm hopt_le (uldpObjective_saddle_le_optPUT hv hvw hε hs)
  exact ⟨(isAsymptoticallyOptimal_def w v ε _ _).mpr ⟨huldp, hach.trans hopt_eq.symm⟩, hopt_eq⟩

/-- **Theorem 3 (`thm:ULDP_opt_PUT`, eq. `eq:ULDPOptPUT`, `main.tex` lines 393–413)**:
for all $1 \le v < w$ and $\epsilon > 0$,
$$M^*(w, v, \epsilon) = \sup_{\alpha \in [0, 1]} \inf_{t \in \Delta_v} M(\alpha, t) =
\inf_{t \in \Delta_v} \sup_{\alpha \in [0, 1]} M(\alpha, t),$$
and the minimax value is attained by a saddle point $(\alpha^*, t^*)$. -/
theorem thm_uldpOptPUT {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε) :
    optPUT w v ε =
        (⨆ α ∈ Set.Icc (0 : ℝ) 1, ⨅ t ∈ probSimplex v, uldpObjectiveENNReal w v ε α t) ∧
      optPUT w v ε =
        (⨅ t ∈ probSimplex v, ⨆ α ∈ Set.Icc (0 : ℝ) 1, uldpObjectiveENNReal w v ε α t) ∧
      ∃ (αStar : ℝ) (tStar : Fin v → ℝ),
        IsUldpSaddlePoint w v ε αStar tStar ∧
          optPUT w v ε = ENNReal.ofReal (uldpObjective w v ε αStar tStar) := by
  obtain ⟨αStar, tStar, hs⟩ := exists_saddlePoint_uldpObjective hv hvw hε
  have hopt := (cor_uBDOpt hv hvw hε hs (isUBDFamily_completeBlockDesign v tStar)).2
  obtain ⟨hmm1, hmm2⟩ := saddlePoint_minimax_uldpObjectiveENNReal hv hvw hε hs
  exact ⟨hopt.trans hmm1.symm, hopt.trans hmm2.symm, αStar, tStar, hs, hopt⟩

/-! ### Section 2: Fixed-$n$ Unbiased Optimality (Remark 5) -/

/-- An $n$-sample estimator $\hat{P}_n : (\mathrm{Fin}\,n \to Y) \to \mathrm{Fin}\,w \to
\mathbb{R}$ is unbiased for mechanism $Q$ if $\mathbb{E}_{Y^n \sim Q_P^n}[\hat{P}_n(Y^n)_x] = P_x$
for every $P \in \Delta_w$ and $x \in [w]$. -/
def IsUnbiasedEstimatorN {w n : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (Phat_n : (Fin n → Y) → Fin w → ℝ) : Prop :=
  ∀ P ∈ probSimplex w, ∀ x : Fin w, ∑ yn : Fin n → Y, sampleProb Q P n yn * Phat_n yn x = P x

/-- Definitional unfolding of `IsUnbiasedEstimatorN`. -/
lemma isUnbiasedEstimatorN_def {w n : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (Phat_n : (Fin n → Y) → Fin w → ℝ) :
    IsUnbiasedEstimatorN Q Phat_n =
      (∀ P ∈ probSimplex w, ∀ x : Fin w,
        ∑ yn : Fin n → Y, sampleProb Q P n yn * Phat_n yn x = P x) := by rfl

/-- Characterization of `IsUnbiasedEstimatorN`. -/
@[simp, grind =]
lemma isUnbiasedEstimatorN_iff {w n : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    {Phat_n : (Fin n → Y) → Fin w → ℝ} :
    IsUnbiasedEstimatorN Q Phat_n ↔
      ∀ P ∈ probSimplex w, ∀ x : Fin w,
        ∑ yn : Fin n → Y, sampleProb Q P n yn * Phat_n yn x = P x := by rfl

/-- Empirical-average estimators `empAvgEstimator Phat1 n` built from an unbiased $1$-sample
estimator are $n$-sample unbiased for every $n \ge 1$. -/
theorem IsUnbiasedEstimator1.isUnbiasedEstimatorN_empAvgEstimator {w n : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {Phat1 : Y → Fin w → ℝ}
    (hunb : IsUnbiasedEstimator1 Q Phat1) (hn : 1 ≤ n) :
    IsUnbiasedEstimatorN Q (empAvgEstimator Phat1 n) := by
  intro P hP x
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ yn : Fin n → Y,
      sampleProb Q P n yn * empAvgEstimator Phat1 n yn x =
        (n : ℝ)⁻¹ * ∑ j : Fin n, sampleProb Q P n yn * Phat1 (yn j) x := fun yn ↦ by
    rw [empAvgEstimator_apply, mul_left_comm, Finset.mul_sum]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hcoord : ∀ j : Fin n,
      ∑ yn : Fin n → Y, sampleProb Q P n yn * Phat1 (yn j) x = P x := fun j ↦ by
    have hprod : ∀ yn : Fin n → Y,
        sampleProb Q P n yn * Phat1 (yn j) x =
          ∏ i : Fin n, (outputMarginal Q P (yn i) * if i = j then Phat1 (yn i) x else 1) :=
      fun yn ↦ by rw [sampleProb_apply, Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
    simp_rw [hprod, ← Fintype.prod_sum
      (fun (i : Fin n) (y : Y) ↦ outputMarginal Q P y * if i = j then Phat1 y x else 1)]
    rw [Finset.prod_eq_single j
      (fun i _ hij ↦ by simp only [hij, ↓reduceIte, mul_one, sum_outputMarginal_eq_one hQ hP])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [ite_true]
    exact isUnbiasedEstimator1_iff.mp hunb P hP x
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hn0 (P x)

private lemma outputMarginal_mul_scoreDir_eq_sum {w : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w)
    (h : Fin w → ℝ) (y : Y) :
    outputMarginal Q P y * scoreDir Q P h y = ∑ x : Fin w, h x * Q x y := by
  classical
  by_cases hy : y ∈ mechSupport Q
  · rw [scoreDir_eq_sum_div,
      mul_div_cancel₀ _ (outputMarginal_pos_of_mem_mechSupport hQ hP hy).ne']
  · rw [outputMarginal_eq_zero_of_notMem_mechSupport hQ P hy, zero_mul]
    exact (Finset.sum_eq_zero fun x _ ↦ by
      rw [eq_zero_of_notMem_mechSupport hQ hy x, mul_zero]).symm

private lemma hasDerivAt_sampleProb_add_smul {w n : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w)
    (h : Fin w → ℝ) (yn : Fin n → Y) :
    HasDerivAt (fun δ : ℝ ↦ sampleProb Q (P + δ • h) n yn)
      (sampleProb Q P n yn * ∑ t : Fin n, scoreDir Q P h (yn t)) 0 := by
  have hfactor : ∀ t ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun δ : ℝ ↦ outputMarginal Q (P + δ • h) (yn t))
        (∑ x : Fin w, h x * Q x (yn t)) 0 := fun t _ ↦ by
    have heq : (fun δ : ℝ ↦ outputMarginal Q (P + δ • h) (yn t)) =
        fun δ : ℝ ↦ ∑ x : Fin w, (P x + δ * h x) * Q x (yn t) := by
      ext δ; simp [outputMarginal_apply]
    rw [heq]
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (h x)).const_add (P x)).mul_const
      (Q x (yn t))
  have hprod := HasDerivAt.fun_finsetProd hfactor
  simp only [zero_smul, add_zero] at hprod
  have heq_fn : (fun δ : ℝ ↦ sampleProb Q (P + δ • h) n yn) =
      fun δ : ℝ ↦ ∏ i : Fin n, outputMarginal Q (P + δ • h) (yn i) :=
    funext fun δ ↦ sampleProb_apply _ _ _ _
  rw [heq_fn]
  refine hprod.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_eq_mul, ← outputMarginal_mul_scoreDir_eq_sum hQ hP h (yn t),
    ← mul_assoc, mul_comm (∏ x ∈ Finset.univ.erase t, outputMarginal Q P (yn x)) _,
    Finset.mul_prod_erase Finset.univ (fun s ↦ outputMarginal Q P (yn s)) (Finset.mem_univ t),
    ← sampleProb_apply]

private lemma sum_sampleProb_mul_err_mul_dataScore {w n : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {Phat_n : (Fin n → Y) → Fin w → ℝ}
    (hunb : IsUnbiasedEstimatorN Q Phat_n) {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w)
    {h : Fin w → ℝ} (hh : h ∈ directionSubspace w) (u : Fin w → ℝ) :
    ∑ yn : Fin n → Y,
        sampleProb Q P n yn * dotProduct (Phat_n yn - P) u *
          (∑ t : Fin n, scoreDir Q P h (yn t)) =
      dotProduct u h := by
  have hd_sum :
      HasDerivAt
        (fun δ : ℝ ↦ ∑ yn : Fin n → Y, sampleProb Q (P + δ • h) n yn * dotProduct (Phat_n yn - P) u)
        (∑ yn : Fin n → Y, sampleProb Q P n yn * dotProduct (Phat_n yn - P) u *
          (∑ t : Fin n, scoreDir Q P h (yn t))) 0 := by
    refine HasDerivAt.fun_sum fun yn _ ↦ ?_
    have h1 := (hasDerivAt_sampleProb_add_smul hQ hP h yn).mul_const (dotProduct (Phat_n yn - P) u)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h1
  obtain ⟨r, hr_pos, hr⟩ := exists_pos_add_smul_mem_probSimplexInterior hP hh
  have hev :
      (fun δ : ℝ ↦ ∑ yn : Fin n → Y, sampleProb Q (P + δ • h) n yn * dotProduct (Phat_n yn - P) u)
        =ᶠ[nhds (0 : ℝ)] fun δ : ℝ ↦ δ * dotProduct u h := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos) fun δ hδ ↦ ?_
    have hPδ : P + δ • h ∈ probSimplex w :=
      probSimplexInterior_subset_probSimplex (hr δ (abs_lt.mpr hδ))
    calc ∑ yn : Fin n → Y, sampleProb Q (P + δ • h) n yn * dotProduct (Phat_n yn - P) u
        = ∑ yn : Fin n → Y, ∑ x : Fin w,
            u x * (sampleProb Q (P + δ • h) n yn * Phat_n yn x -
              sampleProb Q (P + δ • h) n yn * P x) := by
          refine Finset.sum_congr rfl fun yn _ ↦ ?_
          simp_rw [dotProduct, Pi.sub_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x : Fin w, u x * ((∑ yn : Fin n → Y, sampleProb Q (P + δ • h) n yn * Phat_n yn x) -
            (∑ yn : Fin n → Y, sampleProb Q (P + δ • h) n yn) * P x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = ∑ x : Fin w, u x * ((P + δ • h) x - 1 * P x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hunb (P + δ • h) hPδ x, sum_sampleProb_eq_one hQ hPδ n]
      _ = δ * dotProduct u h := by
          simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, add_sub_cancel_left]
          rw [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hd_lin : HasDerivAt (fun δ : ℝ ↦ δ * dotProduct u h) (dotProduct u h) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (dotProduct u h)
  exact hd_sum.unique (hd_lin.congr_of_eventuallyEq hev)

private lemma sum_sampleProb_mul_dataScore_sq {w n : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w)
    {h : Fin w → ℝ} (hh : h ∈ directionSubspace w) :
    ∑ yn : Fin n → Y, sampleProb Q P n yn * (∑ t : Fin n, scoreDir Q P h (yn t)) ^ 2 =
      (n : ℝ) * fisherInfo Q P h h := by
  have hPs : P ∈ probSimplex w := probSimplexInterior_subset_probSimplex hP
  have hexp : ∀ yn : Fin n → Y,
      sampleProb Q P n yn * (∑ t : Fin n, scoreDir Q P h (yn t)) ^ 2 =
        ∑ t₁ : Fin n, ∑ t₂ : Fin n,
          sampleProb Q P n yn * (scoreDir Q P h (yn t₁) * scoreDir Q P h (yn t₂)) := fun yn ↦ by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t₁ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hrow : ∀ t₁ : Fin n,
      (∑ yn : Fin n → Y, ∑ t₂ : Fin n,
          sampleProb Q P n yn * (scoreDir Q P h (yn t₁) * scoreDir Q P h (yn t₂))) =
        fisherInfo Q P h h := fun t₁ ↦ by
    rw [Finset.sum_comm, Finset.sum_eq_single t₁]
    · have hprod : ∀ yn : Fin n → Y,
          sampleProb Q P n yn * (scoreDir Q P h (yn t₁) * scoreDir Q P h (yn t₁)) =
            ∏ i : Fin n, (outputMarginal Q P (yn i) *
              if i = t₁ then scoreDir Q P h (yn i) * scoreDir Q P h (yn i) else 1) :=
        fun yn ↦ by rw [sampleProb_apply, Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
      simp_rw [hprod, ← Fintype.prod_sum (fun (i : Fin n) (y : Y) ↦
        outputMarginal Q P y * if i = t₁ then scoreDir Q P h y * scoreDir Q P h y else 1)]
      rw [Finset.prod_eq_single t₁
        (fun i _ hij ↦ by simp only [hij, ↓reduceIte, mul_one, sum_outputMarginal_eq_one hQ hPs])
        (fun ht ↦ absurd (Finset.mem_univ t₁) ht)]
      simp [fisherInfo_apply]
    · intro t₂ _ ht₂
      have hprod : ∀ yn : Fin n → Y,
          sampleProb Q P n yn * (scoreDir Q P h (yn t₁) * scoreDir Q P h (yn t₂)) =
            ∏ i : Fin n, (outputMarginal Q P (yn i) *
              (if i = t₁ then scoreDir Q P h (yn i) else 1) *
              (if i = t₂ then scoreDir Q P h (yn i) else 1)) := fun yn ↦ by
        rw [sampleProb_apply, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_ite_eq', Finset.prod_ite_eq']
        simp [mul_assoc]
      simp_rw [hprod, ← Fintype.prod_sum (fun (i : Fin n) (y : Y) ↦
        outputMarginal Q P y * (if i = t₁ then scoreDir Q P h y else 1) *
          (if i = t₂ then scoreDir Q P h y else 1))]
      refine Finset.prod_eq_zero (Finset.mem_univ t₁) ?_
      simp only [↓reduceIte, ht₂.symm, mul_one, sum_outputMarginal_mul_scoreDir hQ hP hh]
    · intro ht; exact absurd (Finset.mem_univ t₁) ht
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma bessel_le_sum_sq_local {w d : ℕ} {B : Fin d → Fin w → ℝ}
    (hB_orth : ∀ i j, dotProduct (B i) (B j) = if i = j then 1 else 0) (u : Fin w → ℝ) :
    ∑ k : Fin d, (dotProduct u (B k)) ^ 2 ≤ ∑ x : Fin w, (u x) ^ 2 := by
  let c : Fin d → ℝ := fun k ↦ dotProduct u (B k)
  have hnonneg : 0 ≤ ∑ x : Fin w, (u x - ∑ k : Fin d, c k * B k x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcross : ∑ x : Fin w, 2 * u x * (∑ k : Fin d, c k * B k x) = 2 * ∑ k : Fin d, c k ^ 2 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ∑ x : Fin w, 2 * u x * (c k * B k x) = 2 * c k * dotProduct u (B k) by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    change 2 * c k * c k = 2 * c k ^ 2; ring
  have hsq : ∑ x : Fin w, (∑ k : Fin d, c k * B k x) * (∑ l : Fin d, c l * B l x) =
      ∑ k : Fin d, c k ^ 2 := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [show ∀ l : Fin d, ∑ x : Fin w, c k * B k x * (c l * B l x) =
        c k * c l * dotProduct (B k) (B l) from fun l ↦ by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hB_orth]
    simp [sq]
  simp_rw [show ∀ x : Fin w, (u x - ∑ k : Fin d, c k * B k x) ^ 2 = (u x) ^ 2 -
      2 * u x * (∑ k : Fin d, c k * B k x) +
      (∑ k : Fin d, c k * B k x) * (∑ l : Fin d, c l * B l x) from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross, hsq] at hnonneg
  linarith

/-- Finite-sample Cramér-Rao lower bound for any $n$-sample unbiased estimator $\hat{P}_n$
evaluated at an interior distribution $P \in \Delta_w^\circ$ (`main.tex` lines 848–850). -/
theorem unbiasedCRLB {w n : ℕ} (hn : 1 ≤ n) {Ytilde : Type*} [Fintype Ytilde]
    {Qtilde : Fin w → Ytilde → ℝ} (hQt : IsMechanism Qtilde)
    {Phat_n : (Fin n → Ytilde) → Fin w → ℝ} (hunb : IsUnbiasedEstimatorN Qtilde Phat_n)
    {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w)
    {B : Fin (w - 1) → Fin w → ℝ} (hB_mem : ∀ i, B i ∈ directionSubspace w)
    (hB_orth : ∀ i j, dotProduct (B i) (B j) = if i = j then 1 else 0) :
    trInv ((n : ℝ) • fisherMatrix Qtilde B P) ≤ ENNReal.ofReal (mseAt Qtilde Phat_n P) := by
  have hPs : P ∈ probSimplex w := probSimplexInterior_subset_probSimplex hP
  let A : Matrix (Fin (w - 1)) (Fin (w - 1)) ℝ := (n : ℝ) • fisherMatrix Qtilde B P
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hA_herm : A.IsHermitian := by
    ext i j
    simp only [A, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, fisherMatrix_apply,
      star_trivial, fisherInfo_comm Qtilde P (B j) (B i)]
  have hA_pd : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hA_herm, fun c hc ↦ ?_⟩
    rw [star_trivial]
    let h : Fin w → ℝ := ∑ j : Fin (w - 1), c j • B j
    have hh_mem : h ∈ directionSubspace w :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hB_mem j)
    have hquad : dotProduct c (A *ᵥ c) = (n : ℝ) * fisherInfo Qtilde P h h := by
      simp only [A, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_mulVec_fisherMatrix]
      rfl
    have hnonneg : 0 ≤ dotProduct c (A *ᵥ c) := by
      rw [hquad]
      exact mul_nonneg hn_pos.le (fisherInfo_self_nonneg hQt hPs h)
    by_contra! hle
    have hfi0 : fisherInfo Qtilde P h h = 0 := by
      have h0 : dotProduct c (A *ᵥ c) = 0 := le_antisymm hle hnonneg
      rw [hquad] at h0
      exact (mul_eq_zero.mp h0).resolve_left hn_pos.ne'
    have hy0 : ∀ y : Ytilde, outputMarginal Qtilde P y * scoreDir Qtilde P h y = 0 := fun y ↦ by
      rw [fisherInfo_apply] at hfi0
      have hterm0 : outputMarginal Qtilde P y * (scoreDir Qtilde P h y * scoreDir Qtilde P h y) =
          0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦
          mul_nonneg (outputMarginal_nonneg hQt hPs y') (mul_self_nonneg _)).mp hfi0 y
          (Finset.mem_univ y)
      rcases mul_eq_zero.mp hterm0 with hm0 | hs0
      · rw [hm0, zero_mul]
      · rw [(mul_self_eq_zero.mp hs0), mul_zero]
    have hyn0 : ∀ yn : Fin n → Ytilde,
        sampleProb Qtilde P n yn * (∑ t : Fin n, scoreDir Qtilde P h (yn t)) = 0 := fun yn ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [sampleProb_apply, ← Finset.mul_prod_erase Finset.univ
          (fun s ↦ outputMarginal Qtilde P (yn s)) (Finset.mem_univ t),
        mul_comm (outputMarginal Qtilde P (yn t)), mul_assoc, hy0 (yn t), mul_zero]
    have hcov := sum_sampleProb_mul_err_mul_dataScore hQt hunb hP hh_mem h
    have hcov0 : ∑ yn : Fin n → Ytilde,
        sampleProb Qtilde P n yn * dotProduct (Phat_n yn - P) h *
          (∑ t : Fin n, scoreDir Qtilde P h (yn t)) = 0 :=
      Finset.sum_eq_zero fun yn _ ↦ by
        rw [mul_right_comm, hyn0 yn, zero_mul]
    rw [hcov0] at hcov
    have hhh : dotProduct h h = ∑ j : Fin (w - 1), (c j) ^ 2 := by
      simp only [h, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hB_orth, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j (fun _ _ hkj ↦ by simp only [hkj, ↓reduceIte])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp only [↓reduceIte, sq]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
    have hpos : 0 < dotProduct h h := by
      rw [hhh]
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (c j))
        ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
    linarith
  rw [trInv_of_posDef hA_pd]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiag_le : ∀ k : Fin (w - 1),
      (A⁻¹) k k ≤ ∑ yn : Fin n → Ytilde,
        sampleProb Qtilde P n yn * (dotProduct (Phat_n yn - P) (B k)) ^ 2 := fun k ↦ by
    let v : Fin (w - 1) → ℝ := A⁻¹ *ᵥ Pi.single k 1
    let h : Fin w → ℝ := ∑ j : Fin (w - 1), v j • B j
    have hh_mem : h ∈ directionSubspace w :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hB_mem j)
    have hvk : v k = (A⁻¹) k k := by simp [v]
    have hAv : A *ᵥ v = Pi.single k 1 := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit),
        Matrix.one_mulVec]
    have hvAv : dotProduct v (A *ᵥ v) = (A⁻¹) k k := by
      rw [hAv]; simpa [dotProduct, Pi.single_apply] using hvk
    have hES : ∑ yn : Fin n → Ytilde,
        sampleProb Qtilde P n yn * dotProduct (Phat_n yn - P) (B k) *
          (∑ t : Fin n, scoreDir Qtilde P h (yn t)) = (A⁻¹) k k := by
      rw [sum_sampleProb_mul_err_mul_dataScore hQt hunb hP hh_mem (B k)]
      simpa [h, dotProduct_sum, dotProduct_smul, smul_eq_mul, hB_orth] using hvk
    have hSS : ∑ yn : Fin n → Ytilde,
        sampleProb Qtilde P n yn * (∑ t : Fin n, scoreDir Qtilde P h (yn t)) ^ 2 = (A⁻¹) k k := by
      rw [sum_sampleProb_mul_dataScore_sq hQt hP hh_mem]
      have hfi_eq : (n : ℝ) * fisherInfo Qtilde P h h = dotProduct v (A *ᵥ v) := by
        simp only [A, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          dotProduct_mulVec_fisherMatrix]
        rfl
      rw [hfi_eq, hvAv]
    have hnonneg : 0 ≤ ∑ yn : Fin n → Ytilde,
        sampleProb Qtilde P n yn *
          (dotProduct (Phat_n yn - P) (B k) - ∑ t : Fin n, scoreDir Qtilde P h (yn t)) ^ 2 :=
      Finset.sum_nonneg fun yn _ ↦ mul_nonneg (sampleProb_nonneg hQt hPs n yn) (sq_nonneg _)
    have hexpand : ∀ yn : Fin n → Ytilde,
        sampleProb Qtilde P n yn *
            (dotProduct (Phat_n yn - P) (B k) - ∑ t : Fin n, scoreDir Qtilde P h (yn t)) ^ 2 =
          sampleProb Qtilde P n yn * (dotProduct (Phat_n yn - P) (B k)) ^ 2 -
            2 * (sampleProb Qtilde P n yn * dotProduct (Phat_n yn - P) (B k) *
              (∑ t : Fin n, scoreDir Qtilde P h (yn t))) +
            sampleProb Qtilde P n yn * (∑ t : Fin n, scoreDir Qtilde P h (yn t)) ^ 2 := fun yn ↦ by
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hES, hSS]
      at hnonneg
    linarith
  calc (A⁻¹).trace = ∑ k : Fin (w - 1), (A⁻¹) k k := rfl
    _ ≤ ∑ k : Fin (w - 1), ∑ yn : Fin n → Ytilde,
          sampleProb Qtilde P n yn * (dotProduct (Phat_n yn - P) (B k)) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hdiag_le k
    _ = ∑ yn : Fin n → Ytilde, sampleProb Qtilde P n yn *
          ∑ k : Fin (w - 1), (dotProduct (Phat_n yn - P) (B k)) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun yn _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ yn : Fin n → Ytilde, sampleProb Qtilde P n yn *
          ∑ x : Fin w, (Phat_n yn x - P x) ^ 2 :=
        Finset.sum_le_sum fun yn _ ↦ mul_le_mul_of_nonneg_left
          (bessel_le_sum_sq_local hB_orth (Phat_n yn - P)) (sampleProb_nonneg hQt hPs n yn)
    _ = mseAt Qtilde Phat_n P := (mseAt_def Qtilde Phat_n P).symm

private lemma ofReal_mul_trInv_smul_local {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} (hc : 0 < c) (M : Matrix m m ℝ) :
    ENNReal.ofReal c * trInv (c • M) = trInv M := by
  by_cases hM : M.PosDef
  · have hcM : (c • M).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
      exact ⟨by ext i j; simpa using congrArg (c * ·) (congrFun (congrFun hM.1 i) j),
        fun x hx ↦ by simpa [Matrix.smul_mulVec, dotProduct_smul] using mul_pos hc (hM.2 hx)⟩
    have hinv : (c • M)⁻¹ = c⁻¹ • M⁻¹ := Matrix.inv_eq_right_inv <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
        Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)]
    rw [trInv_of_posDef hcM, trInv_of_posDef hM, hinv, Matrix.trace_smul, smul_eq_mul,
      ← ENNReal.ofReal_mul hc.le, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  · have hcM : ¬ (c • M).PosDef := fun h ↦ hM <| by
      rw [Matrix.posDef_iff_dotProduct_mulVec] at h ⊢
      refine ⟨by ext i j; simpa [hc.ne'] using congrFun (congrFun h.1 i) j, fun x hx ↦ ?_⟩
      have := h.2 hx
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at this
      exact (mul_pos_iff_of_pos_left hc).mp this
    rw [trInv_of_not_posDef hcM, trInv_of_not_posDef hM,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']

private lemma posSemidef_smul_local {m : Type*} [Finite m] {M : Matrix m m ℝ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  cases nonempty_fintype m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  exact ⟨by ext i j; simpa using congrArg (c * ·) (congrFun (congrFun hM.1 i) j),
    fun x ↦ by simpa [Matrix.smul_mulVec, dotProduct_smul] using mul_nonneg hc (hM.2 x)⟩

private lemma ennreal_le_of_forall_pos_one_add_mul_local {a b : ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → a ≤ ENNReal.ofReal (1 + δ) * b) : a ≤ b := by
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · exact le_top
  rcases eq_or_ne b 0 with rfl | hb0
  · simpa using h 1 zero_lt_one
  refine ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ ?_
  have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hb_top
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr hc
  have h1 := h ((c : ℝ) / b.toReal) (div_pos hc_pos hb_pos)
  have heq : ENNReal.ofReal (1 + (c : ℝ) / b.toReal) * b = b + c := by
    calc ENNReal.ofReal (1 + (c : ℝ) / b.toReal) * b
        = ENNReal.ofReal (1 + (c : ℝ) / b.toReal) * ENNReal.ofReal b.toReal := by
            rw [ENNReal.ofReal_toReal hb_top]
      _ = ENNReal.ofReal ((1 + (c : ℝ) / b.toReal) * b.toReal) :=
            (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (b.toReal + (c : ℝ)) := by congr 1; field_simp [hb_pos.ne']
      _ = b + c := by
            rw [ENNReal.ofReal_add hb_pos.le hc_pos.le, ENNReal.ofReal_toReal hb_top,
              ENNReal.ofReal_coe_nnreal]
  rwa [heq] at h1

private lemma uldpObjectiveENNReal_endpoint_le_mul {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w)
    {ε α' : ℝ} (hε : 0 < ε) (hα' : α' ∈ Set.Ioo (0 : ℝ) 1) {t : Fin v → ℝ}
    (ht : t ∈ probSimplex v) :
    (uldpObjectiveENNReal w v ε 0 t ≤
        ENNReal.ofReal (1 - α')⁻¹ * uldpObjectiveENNReal w v ε α' t) ∧
      (uldpObjectiveENNReal w v ε 1 t ≤
        ENNReal.ofReal (1 + (1 - α') * (Real.exp ε - 1)) * uldpObjectiveENNReal w v ε α' t) := by
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hα'_pos : 0 < α' := hα'.1
  have h1α'_pos : 0 < 1 - α' := sub_pos.mpr hα'.2
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hwv_pos : (0 : ℝ) < (w : ℝ) - v := sub_pos.mpr (Nat.cast_lt.mpr hvw)
  have hwv1_nn : (0 : ℝ) ≤ (w : ℝ) - v - 1 := by
    have : (v : ℝ) + 1 ≤ w := by exact_mod_cast hvw
    linarith
  set c : ℝ := 1 + (1 - α') * (Real.exp ε - 1)
  have hc_pos : 0 < c := by positivity
  by_cases hsing : ∃ hv2 : 2 ≤ v, t = simplexPointMass v ⟨v - 1, by omega⟩
  · rcases hsing with ⟨hv2, rfl⟩
    rw [uldpObjectiveENNReal_pointMass_last w v ε 0 hv2,
      uldpObjectiveENNReal_pointMass_last w v ε 1 hv2,
      uldpObjectiveENNReal_pointMass_last w v ε α' hv2,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr h1α'_pos)).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
    exact ⟨le_rfl, le_rfl⟩
  · have ht_ne : ∀ h : 2 ≤ v, t ≠ simplexPointMass v ⟨v - 1, by omega⟩ :=
      fun h heq ↦ hsing ⟨h, heq⟩
    rw [uldpObjectiveENNReal_of_ne w v ε 0 t ht_ne, uldpObjectiveENNReal_of_ne w v ε 1 t ht_ne,
      uldpObjectiveENNReal_of_ne w v ε α' t ht_ne,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr h1α'_pos.le), ← ENNReal.ofReal_mul hc_pos.le]
    refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
    · have hinv_ge : 1 ≤ (1 - α')⁻¹ := (one_le_inv₀ h1α'_pos).mpr (by linarith [hα'.1])
      rw [uldpObjective_def, uldpObjective_def, mul_add, mul_add]
      have hM1 : uldpM1 v ε 0 t ≤ (1 - α')⁻¹ * uldpM1 v ε α' t := by
        rw [uldpM1_def, uldpM1_def]; split_ifs with hv1
        · simp
        · have hv2 : 2 ≤ v := by omega
          have hd_pos := (uldpDenom1_pos_iff hv2 ht hε hα'.1.le).mpr (ht_ne hv2)
          have hd_le : uldpDenom1 v ε α' t ≤ uldpDenom1 v ε 0 t := by
            rw [uldpDenom1_def, uldpDenom1_def]
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ht.nonneg i)
            have hk_le : (i.1 + 1 : ℝ) ≤ v := by exact_mod_cast i.2
            have h0_pos : 0 < 0 * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ) := by simp [hv_pos]
            have h2_pos : 0 < (i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ) := by
              nlinarith [Real.one_lt_exp_iff.mpr hε]
            refine div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr hk_le))
              (mul_pos h0_pos h2_pos) (mul_le_mul_of_nonneg_right ?_ h2_pos.le)
            have : 0 ≤ α' * (i.1 + 1 : ℝ) * (Real.exp ε - 1) :=
              mul_nonneg (mul_nonneg hα'.1.le (by positivity)) hexp_pos.le
            linarith
          have hle1 : (v - 1 : ℝ) ^ 2 / ((v : ℝ) * (Real.exp ε - 1) ^ 2 * uldpDenom1 v ε 0 t) ≤
              (v - 1 : ℝ) ^ 2 / ((v : ℝ) * (Real.exp ε - 1) ^ 2 * uldpDenom1 v ε α' t) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_left hd_le (by positivity))
          exact hle1.trans (le_mul_of_one_le_left (by positivity) hinv_ge)
      have hM2 : uldpM2 w v ε 0 t ≤ (1 - α')⁻¹ * uldpM2 w v ε α' t := by
        rw [uldpM2_def, uldpM2_def]; have hd2_pos := uldpDenom2_pos ht hε
        exact le_of_eq (by field_simp [hwv_pos.ne', hexp_pos.ne', hd2_pos.ne', h1α'_pos.ne']; ring)
      have hM3 : uldpM3 w v ε 0 t ≤ (1 - α')⁻¹ * uldpM3 w v ε α' t := by
        rw [uldpM3_def, uldpM3_def]; have hd3_pos := uldpDenom3_pos ht hε hα'.1.le
        have hd3_le : uldpDenom3 v ε α' t ≤ uldpDenom3 v ε 0 t := by
          rw [uldpDenom3_def, uldpDenom3_def]
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ht.nonneg i)
          refine div_le_div_of_nonneg_left (by positivity) (by simp [hv_pos]) ?_
          have : 0 ≤ α' * (i.1 + 1 : ℝ) * (Real.exp ε - 1) :=
            mul_nonneg (mul_nonneg hα'.1.le (by positivity)) hexp_pos.le
          linarith
        have hmul : (1 - α')⁻¹ * ((w : ℝ) * (1 - α') /
            ((v : ℝ) * ((w : ℝ) - v) * (Real.exp ε - 1) * uldpDenom3 v ε α' t)) =
            (w : ℝ) * (1 - 0) /
              ((v : ℝ) * ((w : ℝ) - v) * (Real.exp ε - 1) * uldpDenom3 v ε α' t) := by
          field_simp [hv_pos.ne', hwv_pos.ne', hexp_pos.ne', hd3_pos.ne', h1α'_pos.ne']; ring
        rw [hmul]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hd3_le (by positivity))
      linarith
    · rw [uldpObjective_def, uldpObjective_def]
      have hM2_one : uldpM2 w v ε 1 t = 0 := by rw [uldpM2_def]; simp
      have hM3_one : uldpM3 w v ε 1 t = 0 := by rw [uldpM3_def]; simp
      have hM2_nn : 0 ≤ uldpM2 w v ε α' t := by
        rw [uldpM2_def]; have := (uldpDenom2_pos ht hε).le; positivity
      have hM3_nn : 0 ≤ uldpM3 w v ε α' t := by
        rw [uldpM3_def]; have := (uldpDenom3_pos ht hε hα'.1.le).le; positivity
      have hM1 : uldpM1 v ε 1 t ≤ c * uldpM1 v ε α' t := by
        rw [uldpM1_def, uldpM1_def]; split_ifs with hv1
        · simp
        · have hv2 : 2 ≤ v := by omega
          have hdα_pos := (uldpDenom1_pos_iff hv2 ht hε hα'.1.le).mpr (ht_ne hv2)
          have hd_le : uldpDenom1 v ε α' t ≤ c * uldpDenom1 v ε 1 t := by
            rw [uldpDenom1_def, uldpDenom1_def, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← mul_left_comm]
            refine mul_le_mul_of_nonneg_left ?_ (ht.nonneg i)
            have hk_le : (i.1 + 1 : ℝ) ≤ v := by exact_mod_cast i.2
            have hA1 : 0 < 1 * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ) := by positivity
            have hAα : 0 < α' * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ) := by positivity
            have hB : 0 < (i.1 + 1 : ℝ) * Real.exp ε + (v : ℝ) - (i.1 + 1 : ℝ) := by
              nlinarith [Real.one_lt_exp_iff.mpr hε]
            have hfac : 1 * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ) ≤
                c * (α' * (i.1 + 1 : ℝ) * (Real.exp ε - 1) + (v : ℝ)) := by
              dsimp only [c]
              have h1 : 0 ≤ (1 - α') * α' * (i.1 + 1 : ℝ) * (Real.exp ε - 1) ^ 2 := by positivity
              have h2 : 0 ≤ (1 - α') * ((v : ℝ) - (i.1 + 1 : ℝ)) * (Real.exp ε - 1) := by
                have := sub_nonneg.mpr hk_le; positivity
              linarith
            rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hAα hB) (mul_pos hA1 hB)]
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ (i.1 + 1 : ℝ) * ((v : ℝ) - (i.1 + 1 : ℝ)) by
              have := sub_nonneg.mpr hk_le; positivity) hB.le]
          have hstep : (v - 1 : ℝ) ^ 2 / ((v : ℝ) * (Real.exp ε - 1) ^ 2 * uldpDenom1 v ε 1 t) ≤
              (v - 1 : ℝ) ^ 2 / ((v : ℝ) * (Real.exp ε - 1) ^ 2 * (uldpDenom1 v ε α' t / c)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_left ((div_le_iff₀ hc_pos).mpr (by linarith)) (by positivity))
          exact hstep.trans_eq (by field_simp [hv_pos.ne', hexp_pos.ne', hdα_pos.ne', hc_pos.ne'])
      rw [hM2_one, hM3_one, add_zero, add_zero]
      nlinarith

/-- **Remark 5 (`main.tex` lines 847–850)**: for every fixed sample size $n \ge 1$, a saddle-point
$(w, v, \epsilon, \alpha^*, t^*)$-uBD scheme achieves the minimum worst-case $n$-sample MSE among
all unbiased $(v, \epsilon)$-ULDP schemes $(Q_{\mathrm{alt}}, \hat{P}_n)$. -/
theorem fixed_n_unbiased_opt_uBD {w v n : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε αStar : ℝ}
    {tStar : Fin v → ℝ} (hε : 0 < ε) (hn : 1 ≤ n)
    (hs : IsUldpSaddlePoint w v ε αStar tStar)
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v tStar E b r lam)
    {Ytilde : Type*} [Fintype Ytilde] {Qtilde : Fin w → Ytilde → ℝ}
    (hQt : IsULDPMechanism w v ε Qtilde) {Phat_n : (Fin n → Ytilde) → Fin w → ℝ}
    (hunb : IsUnbiasedEstimatorN Qtilde Phat_n) :
    worstCaseMSE (uBDMech w v E b r ε tStar) (uBDEstimator w v E b r ε αStar tStar n) ≤
      worstCaseMSE Qtilde Phat_n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQt_mech : IsMechanism Qtilde := hQt.isMechanism
  obtain ⟨hαStar, _, _, _, hmin⟩ := isUldpSaddlePoint_iff.mp hs
  obtain ⟨γ, hγ, hdeg⟩ := exists_extremalULDP_degrades hv hvw hε hQt
  let Q := extremalULDPMech w v ε γ
  have hQ_mech : IsMechanism Q := (isMechanism_extremalULDPMech_iff hv hvw hε.le).mpr hγ
  have ht_ext : tOfExtremal v ε γ ∈ probSimplex v := tOfExtremal_mem_stdSimplex hv hε.le hγ
  let B := subspaceONB (directionSubspace w) (finrank_directionSubspace w)
  have hIoo : ∀ α' ∈ Set.Ioo (0 : ℝ) 1,
      uldpObjectiveENNReal w v ε α' (tOfExtremal v ε γ) ≤
        ENNReal.ofReal ((n : ℝ) * worstCaseMSE Qtilde Phat_n) := fun α' hα' ↦ by
    have hPα' : distPAlpha w v α' ∈ probSimplexInterior w :=
      distPAlpha_mem_probSimplexInterior hv hvw hα'.1 hα'.2
    have h1 := uldpObjectiveENNReal_le_trInv_fisherMatrix_of_onb hv hvw hε hα'.1.le hα'.2 hγ
      (subspaceONB_mem (directionSubspace w) (finrank_directionSubspace w))
      (dotProduct_subspaceONB (directionSubspace w) (finrank_directionSubspace w))
    have hpsd := posSemidef_smul_local
      (posSemidef_fisherMatrix_sub_of_degrades hQ_mech hPα' hdeg B) hn_pos.le
    rw [smul_sub] at hpsd
    have h2 := trInv_anti_of_sub_posSemidef hpsd
    have h3 := unbiasedCRLB hn hQt_mech hunb hPα'
      (subspaceONB_mem (directionSubspace w) (finrank_directionSubspace w))
      (dotProduct_subspaceONB (directionSubspace w) (finrank_directionSubspace w))
    have h4 : ENNReal.ofReal (mseAt Qtilde Phat_n (distPAlpha w v α')) ≤
        ENNReal.ofReal (worstCaseMSE Qtilde Phat_n) :=
      ENNReal.ofReal_le_ofReal (le_worstCaseMSE hQt_mech Phat_n
        (probSimplexInterior_subset_probSimplex hPα'))
    have h5 : trInv (fisherMatrix Q B (distPAlpha w v α')) ≤
        ENNReal.ofReal ((n : ℝ) * worstCaseMSE Qtilde Phat_n) := by
      rw [← ofReal_mul_trInv_smul_local hn_pos (fisherMatrix Q B (distPAlpha w v α')),
        ENNReal.ofReal_mul hn_pos.le]
      exact mul_le_mul_right (h2.trans (h3.trans h4)) _
    exact h1.trans h5
  have hstar_le_ext : ENNReal.ofReal (uldpObjective w v ε αStar tStar) ≤
      uldpObjectiveENNReal w v ε αStar (tOfExtremal v ε γ) := by
    by_cases hsing : ∃ h : 2 ≤ v, tOfExtremal v ε γ = simplexPointMass v ⟨v - 1, by omega⟩
    · rcases hsing with ⟨hv2, heq⟩
      rw [heq, uldpObjectiveENNReal_pointMass_last w v ε αStar hv2]
      exact le_top
    · push Not at hsing
      rw [uldpObjectiveENNReal_of_ne w v ε αStar (tOfExtremal v ε γ) hsing]
      exact ENNReal.ofReal_le_ofReal (hmin (tOfExtremal v ε γ) ht_ext hsing)
  have hext_le : uldpObjectiveENNReal w v ε αStar (tOfExtremal v ε γ) ≤
      ENNReal.ofReal ((n : ℝ) * worstCaseMSE Qtilde Phat_n) := by
    rcases hαStar.1.eq_or_lt with h0 | h0
    · rw [← h0]
      refine ennreal_le_of_forall_pos_one_add_mul_local fun δ hδ ↦ ?_
      let α' : ℝ := δ / (1 + δ)
      have hα'_mem : α' ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hδ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      have hinv : (1 - α')⁻¹ = 1 + δ := by
        dsimp only [α']; field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring
      calc uldpObjectiveENNReal w v ε 0 (tOfExtremal v ε γ)
          ≤ ENNReal.ofReal (1 - α')⁻¹ * uldpObjectiveENNReal w v ε α' (tOfExtremal v ε γ) :=
            (uldpObjectiveENNReal_endpoint_le_mul hv hvw hε hα'_mem ht_ext).1
        _ ≤ ENNReal.ofReal (1 + δ) * ENNReal.ofReal ((n : ℝ) * worstCaseMSE Qtilde Phat_n) := by
            rw [hinv]; exact mul_le_mul_right (hIoo α' hα'_mem) _
    · rcases hαStar.2.eq_or_lt with h1 | h1
      · rw [h1]
        refine ennreal_le_of_forall_pos_one_add_mul_local fun δ hδ ↦ ?_
        have hE_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
        let η : ℝ := min (1 / 2) (δ / (Real.exp ε - 1))
        have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ hE_pos)
        have hη_lt : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
        let α' : ℝ := 1 - η
        have hα'_mem : α' ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by dsimp [α']; linarith, by dsimp [α']; linarith⟩
        have hfac_le : 1 + (1 - α') * (Real.exp ε - 1) ≤ 1 + δ := by
          rw [show 1 - α' = η from by dsimp [α']; ring]
          have hmul : η * (Real.exp ε - 1) ≤ δ :=
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hE_pos.le).trans_eq
              (div_mul_cancel₀ δ hE_pos.ne')
          linarith
        calc uldpObjectiveENNReal w v ε 1 (tOfExtremal v ε γ)
            ≤ ENNReal.ofReal (1 + (1 - α') * (Real.exp ε - 1)) *
                uldpObjectiveENNReal w v ε α' (tOfExtremal v ε γ) :=
              (uldpObjectiveENNReal_endpoint_le_mul hv hvw hε hα'_mem ht_ext).2
          _ ≤ ENNReal.ofReal (1 + δ) * ENNReal.ofReal ((n : ℝ) * worstCaseMSE Qtilde Phat_n) :=
              mul_le_mul (ENNReal.ofReal_le_ofReal hfac_le) (hIoo α' hα'_mem) zero_le zero_le
      · exact hIoo αStar ⟨h0, h1⟩
  have hwcm_nn : 0 ≤ (n : ℝ) * worstCaseMSE Qtilde Phat_n := by
    have hP0 := pointMass_mem_stdSimplex (w := w) ⟨0, by omega⟩
    exact mul_nonneg hn_pos.le
      ((mseAt_nonneg hQt_mech Phat_n hP0).trans (le_worstCaseMSE hQt_mech Phat_n hP0))
  have hreal : uldpObjective w v ε αStar tStar ≤ (n : ℝ) * worstCaseMSE Qtilde Phat_n :=
    (ENNReal.ofReal_le_ofReal_iff hwcm_nn).mp (hstar_le_ext.trans hext_le)
  rw [worstCaseMSE_uBDEstimator_of_saddlePoint hv hvw hε hs hFam hn, div_le_iff₀ hn_pos,
    mul_comm]
  exact hreal

/-! ### Section 3: Theorem 4, Remark 3, and Corollaries 5, 6, 14 -/

/-- **Theorem 4, Case (a) (`thm:closedFormExpPreciseForm`, `main.tex` lines 435–445)**:
in Case (a), $(\alpha^*, \delta^{(1; v)})$ with
$\alpha^* = [v(e^\epsilon - 1 - (w - v)) / (w(e^\epsilon - 1))]_+$ is a saddle point and
$M^*(w, v, \epsilon) = M(\alpha^*, \delta^{(1; v)})$. -/
theorem thm_closedForm_caseA {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε)
    (hcase : v = 1 ∨
      (2 ≤ v ∧ Real.log ((w : ℝ) - (v : ℝ) +
        Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2)) ≤ ε) ∨
      (v = 2 ∧ ε ≤ Real.log (1 + Real.sqrt (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1))))) :
    let αStar := max 0 ((v : ℝ) * (Real.exp ε - 1 - ((w : ℝ) - (v : ℝ))) /
      ((w : ℝ) * (Real.exp ε - 1)))
    let tStar := simplexPointMass v ⟨0, hv⟩
    IsUldpSaddlePoint w v ε αStar tStar ∧
      optPUT w v ε = ENNReal.ofReal (uldpObjective w v ε αStar tStar) := by
  have hs := closedForm_saddlePoint_caseA hv hvw hε hcase
  exact ⟨hs, (cor_uBDOpt hv hvw hε hs (isUBDFamily_completeBlockDesign v _)).2⟩

/-- **Theorem 4, Case (b) (`thm:closedFormExpPreciseForm`, `main.tex` lines 447–454)**:
for $4 \le v < w$ and $0 < \epsilon \le \ln\sqrt{(v - 1)(v - 2)/2}$, $K^*(v, \epsilon) \cap
[2, v - 1]$ is nonempty and every $k^*$ in that intersection gives a saddle point
$(1, \delta^{(k^*; v)})$ with $M^*(w, v, \epsilon) = R^{\mathrm{BD}}(v, k^*, \epsilon)$. -/
theorem thm_closedForm_caseB {w v : ℕ} (hv : 4 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ Real.log (Real.sqrt (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2))) :
    (bdOptimalKSet v ε ∩ (Finset.Icc 2 (v - 1) : Set ℕ)).Nonempty ∧
      ∀ kStar ∈ bdOptimalKSet v ε, ∀ hk2 : 2 ≤ kStar, ∀ hkv : kStar ≤ v - 1,
        IsUldpSaddlePoint w v ε 1 (simplexPointMass v ⟨kStar - 1, by omega⟩) ∧
          optPUT w v ε = ENNReal.ofReal (bdError v kStar ε) := by
  have hcb := closedForm_saddlePoint_caseB hv hvw hε hε_le
  refine ⟨hcb.1, fun kStar hkStar hk2 hkv ↦ ?_⟩
  obtain ⟨hs, hobj⟩ := hcb.2 kStar hkStar hk2 hkv
  exact ⟨hs, (cor_uBDOpt (by omega) hvw hε hs (isUBDFamily_completeBlockDesign v _)).2.trans
    (congrArg ENNReal.ofReal hobj)⟩

/-- Direct equality $M^*(w, v, \epsilon) = M^*(v, v, \epsilon) = R^{\mathrm{BD}}(v, k^*, \epsilon)$
for any $k^* \in K^*(v, \epsilon) \cap [2, v - 1]$ when $3 \le v < w$. -/
theorem optPUT_eq_optPUT_self_of_mem_bdOptimalKSet {w v kStar : ℕ} (hv : 3 ≤ v) (hvw : v < w)
    {ε : ℝ} (hε : 0 < ε) (hkStar : kStar ∈ bdOptimalKSet v ε) (hk2 : 2 ≤ kStar)
    (hkv : kStar ≤ v - 1) :
    optPUT w v ε = optPUT v v ε ∧ optPUT w v ε = ENNReal.ofReal (bdError v kStar ε) := by
  have hs := isUldpSaddlePoint_one_of_mem_bdOptimalKSet hv hvw hε hkStar hk2 hkv
  have hw := (cor_uBDOpt (by omega) hvw hε hs (isUBDFamily_completeBlockDesign v _)).2
  rw [uldpObjective_one_pointMass_eq_bdError (by omega) (by omega) hkv hε] at hw
  exact ⟨hw.trans (optPUT_self_eq_bdError_of_mem (by omega) hε hkStar).symm, hw⟩

/-- **Remark 3 (`rmk:ULDPtoLDPTight`, `main.tex` lines 474–481)**:
in Case (b) ($4 \le v < w$, $0 < \epsilon \le \ln\sqrt{(v - 1)(v - 2)/2}$), the sensitive-domain
LDP converse bound is tight: $M^*(w, v, \epsilon) = M^*(v, v, \epsilon) =
R^{\mathrm{BD}}(v, k^*, \epsilon)$. -/
theorem rmk_uldpToLDPTight {w v : ℕ} (hv : 4 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ Real.log (Real.sqrt (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2))) :
    optPUT w v ε = optPUT v v ε ∧
      ∀ kStar ∈ bdOptimalKSet v ε, 2 ≤ kStar → kStar ≤ v - 1 →
        optPUT w v ε = ENNReal.ofReal (bdError v kStar ε) := by
  obtain ⟨⟨k₀, hk₀, hk₀_mem⟩, hall⟩ := thm_closedForm_caseB hv hvw hε hε_le
  rw [Finset.mem_coe, Finset.mem_Icc] at hk₀_mem
  have htight := (optPUT_eq_optPUT_self_of_mem_bdOptimalKSet (by omega) hvw hε hk₀
    hk₀_mem.1 hk₀_mem.2).1
  exact ⟨htight, fun kStar hkStar hk2 hkv ↦ (hall kStar hkStar hk2 hkv).2⟩

/-- **Corollary 14(a) (`cor:uBDk2optimal`, `main.tex` lines 884–891)**:
in Case (a), every $(w, v, \epsilon, 1)$-simple uBD scheme is asymptotically optimal. -/
theorem cor_uBDk2optimal_caseA {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε)
    (hcase : v = 1 ∨
      (2 ≤ v ∧ Real.log ((w : ℝ) - (v : ℝ) +
        Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2)) ≤ ε) ∨
      (v = 2 ∧ ε ≤ Real.log (1 + Real.sqrt (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1)))))
    {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v (simplexPointMass v ⟨0, hv⟩) E b r lam) :
    IsAsymptoticallyOptimal w v ε
      (uBDMech w v E b r ε (simplexPointMass v ⟨0, hv⟩))
      (simpleUBDEstimator w v 1 ε) := by
  obtain ⟨hs, _⟩ := thm_closedForm_caseA hv hvw hε hcase
  obtain ⟨hαStar, _, _, _, _⟩ := isUldpSaddlePoint_iff.mp hs
  have hopt_uBD := (isAsymptoticallyOptimal_def w v ε _ _).mp (cor_uBDOpt hv hvw hε hs hFam).1
  have heq := (asymptoticError_simpleUBD_eq hv hvw hε hαStar le_rfl hv
    (fun hv2 ↦ by omega) rfl hFam).2.2
  exact (isAsymptoticallyOptimal_def w v ε _ _).mpr ⟨hopt_uBD.1, heq.symm.trans hopt_uBD.2⟩

/-- **Corollary 5 (`cor:uRROptNaive`, `main.tex` lines 459–461)**:
in Case (a), `uRR` is asymptotically optimal and attains the minimal communication cost
$\log_2 w$ bits per client. -/
theorem cor_uRROptNaive {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε)
    (hcase : v = 1 ∨
      (2 ≤ v ∧ Real.log ((w : ℝ) - (v : ℝ) +
        Real.sqrt (((w : ℝ) - 1) * ((w : ℝ) - 2) / 2)) ≤ ε) ∨
      (v = 2 ∧ ε ≤ Real.log (1 + Real.sqrt (2 * ((w : ℝ) - 2) / ((w : ℝ) - 1))))) :
    IsAsymptoticallyOptimal w v ε (uRRMech w v ε) (uRREstimator w v ε) ∧
      mechCommCost (uRRMech w v ε) = Real.logb 2 (w : ℝ) := by
  have hsimp := (isAsymptoticallyOptimal_def w v ε _ _).mp
    (cor_uBDk2optimal_caseA hv hvw hε hcase
      (isUBDFamily_completeBlockDesign v (simplexPointMass v ⟨0, hv⟩)))
  refine ⟨(isAsymptoticallyOptimal_def w v ε _ _).mpr
    ⟨isULDPMechanism_uRRMech hv hvw hε, ?_⟩, mechCommCost_uRRMech hv hε⟩
  rw [asymptoticError_uRR_eq_simpleUBD_one hv hvw hε, hsimp.2]

/-- Asymptotic optimality of any $(w, v, \epsilon, k^*)$-simple uBD scheme for
$k^* \in K^*(v, \epsilon) \cap [2, v - 1]$ when $3 \le v < w$, together with $\log_2 w$
communication cost when the layer-$k^*$ block design is symmetric ($b_{k^*} = v$, Remark 7). -/
theorem isAsymptoticallyOptimal_simpleUBD_of_mem_bdOptimalKSet {w v kStar : ℕ} (hv : 3 ≤ v)
    (hvw : v < w) {ε : ℝ} (hε : 0 < ε) (hkStar : kStar ∈ bdOptimalKSet v ε) (hk2 : 2 ≤ kStar)
    (hkv : kStar ≤ v - 1) {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ}
    (hFam : IsUBDFamily v (simplexPointMass v ⟨kStar - 1, by omega⟩) E b r lam) :
    IsAsymptoticallyOptimal w v ε
        (uBDMech w v E b r ε (simplexPointMass v ⟨kStar - 1, by omega⟩))
        (simpleUBDEstimator w v kStar ε) ∧
      (b ⟨kStar - 1, by omega⟩ = v →
        mechCommCost (uBDMech w v E b r ε (simplexPointMass v ⟨kStar - 1, by omega⟩)) =
          Real.logb 2 (w : ℝ)) := by
  have hs := isUldpSaddlePoint_one_of_mem_bdOptimalKSet hv hvw hε hkStar hk2 hkv
  obtain ⟨hαStar, _, _, _, _⟩ := isUldpSaddlePoint_iff.mp hs
  have hopt := (isAsymptoticallyOptimal_def w v ε _ _).mp
    (cor_uBDOpt (by omega) hvw hε hs hFam).1
  have heq := (asymptoticError_simpleUBD_eq (by omega) hvw hε hαStar (by omega) (by omega)
    (fun _ ↦ by omega) rfl hFam).2.2
  exact ⟨(isAsymptoticallyOptimal_def w v ε _ _).mpr ⟨hopt.1, heq.symm.trans hopt.2⟩,
    fun hbv ↦ mechCommCost_uBDMech_pointMass_symm (by omega) hvw hε (by omega) (by omega)
      rfl hFam hbv⟩

/-- **Corollary 14(b) (`cor:uBDk2optimal`, `main.tex` lines 892–894) & Remark 7
(`cor:comm_eff_uBD`, line 903)**:
in Case (b), $K^*(v, \epsilon) \cap [2, v - 1]$ is nonempty, every $(w, v, \epsilon, k^*)$-simple
uBD scheme with $k^* \in K^*(v, \epsilon) \cap [2, v - 1]$ is asymptotically optimal, and any
symmetric design ($b_{k^*} = v$) attains communication cost $\log_2 w$. -/
theorem cor_uBDk2optimal_caseB {w v : ℕ} (hv : 4 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ Real.log (Real.sqrt (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2))) :
    (bdOptimalKSet v ε ∩ (Finset.Icc 2 (v - 1) : Set ℕ)).Nonempty ∧
      ∀ kStar ∈ bdOptimalKSet v ε, ∀ hk2 : 2 ≤ kStar, ∀ hkv : kStar ≤ v - 1,
        ∀ {E : Fin v → Finset (Finset (Fin v))} {b r lam : Fin v → ℕ},
          IsUBDFamily v (simplexPointMass v ⟨kStar - 1, by omega⟩) E b r lam →
          IsAsymptoticallyOptimal w v ε
              (uBDMech w v E b r ε (simplexPointMass v ⟨kStar - 1, by omega⟩))
              (simpleUBDEstimator w v kStar ε) ∧
            (b ⟨kStar - 1, by omega⟩ = v →
              mechCommCost (uBDMech w v E b r ε (simplexPointMass v ⟨kStar - 1, by omega⟩)) =
                Real.logb 2 (w : ℝ)) := by
  refine ⟨(thm_closedForm_caseB hv hvw hε hε_le).1, fun kStar hkStar hk2 hkv E b r lam hFam ↦ ?_⟩
  exact isAsymptoticallyOptimal_simpleUBD_of_mem_bdOptimalKSet (by omega) hvw hε hkStar hk2 hkv hFam

/-- **Corollary 6 (`cor:uSSStrictSuboptimal`, `main.tex` lines 462–467 & Appendix F)**:
for $4 \le v < w$ and $0 < \epsilon < \ln\sqrt{(v - 1)(v - 2)/2}$, $M^*(w, v, \epsilon)$ is
strictly smaller than the worst-case normalized uSS estimation error (both pointwise for every
$k \in [v - 1]$ and for the minimum over $k$), under both the literal Appendix F coefficient `uSSL2`
and the repaired coefficient `uSSL2Repaired`. -/
theorem cor_uSSStrictSuboptimal {w v : ℕ} (hv : 4 ≤ v) (hvw : v < w) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < Real.log (Real.sqrt (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2))) :
    (∀ k ∈ Finset.Icc 1 (v - 1),
        optPUT w v ε < ENNReal.ofReal (sSup ((fun P ↦ uSSMSEAt w v k ε P) '' probSimplex w))) ∧
      (optPUT w v ε <
        ⨅ k ∈ Finset.Icc 1 (v - 1),
          ENNReal.ofReal (sSup ((fun P ↦ uSSMSEAt w v k ε P) '' probSimplex w))) ∧
      (∀ k ∈ Finset.Icc 1 (v - 1),
        optPUT w v ε <
          ENNReal.ofReal (sSup ((fun P ↦ uSSRepairedMSEAt w v k ε P) '' probSimplex w))) ∧
      (optPUT w v ε <
        ⨅ k ∈ Finset.Icc 1 (v - 1),
          ENNReal.ofReal (sSup ((fun P ↦ uSSRepairedMSEAt w v k ε P) '' probSimplex w))) := by
  have hε_thr : ε ≤ bdThreshold v 1 := by rw [bdThreshold_one]; exact hε_lt.le
  obtain ⟨kStar, hkStar, hk2, hkv⟩ := exists_mem_bdOptimalKSet_ge_two hv hε hε_thr
  have hopt : optPUT w v ε = ENNReal.ofReal (bdError v kStar ε) :=
    (optPUT_eq_optPUT_self_of_mem_bdOptimalKSet (by omega) hvw hε hkStar hk2 hkv).2
  have hlit_pt : ∀ k ∈ Finset.Icc 1 (v - 1),
      optPUT w v ε < ENNReal.ofReal (sSup ((fun P ↦ uSSMSEAt w v k ε P) '' probSimplex w)) := by
    intro k hk
    have hk_icc := Finset.mem_Icc.mp hk
    have hlt_bd : bdError v kStar ε <
        sSup ((fun P ↦ uSSMSEAt w v k ε P) '' probSimplex w) :=
      (hkStar.2 k hk).trans_lt (bdError_lt_sSup_uSSMSEAt (by omega) hvw hk_icc.1 (by omega) hε)
    have hpos : 0 < sSup ((fun P ↦ uSSMSEAt w v k ε P) '' probSimplex w) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_icc.1
      have hvk : (0 : ℝ) < (v : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
      have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
      have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
      have hv1 : (0 : ℝ) < (v : ℝ) - 1 := by
        have : (1 : ℝ) < v := by exact_mod_cast (by omega : 1 < v)
        linarith
      have hK : 0 < (k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ) := by
        nlinarith [Real.one_lt_exp_iff.mpr hε]
      have hbd_pos : 0 < bdError v k ε := by rw [bdError_def]; positivity
      exact lt_trans hbd_pos (bdError_lt_sSup_uSSMSEAt (by omega) hvw hk_icc.1 (by omega) hε)
    rw [hopt]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt_bd
  have hrep_pt : ∀ k ∈ Finset.Icc 1 (v - 1),
      optPUT w v ε <
        ENNReal.ofReal (sSup ((fun P ↦ uSSRepairedMSEAt w v k ε P) '' probSimplex w)) := by
    intro k hk
    have hk_icc := Finset.mem_Icc.mp hk
    have hlt_bd := bdError_lt_sSup_uSSRepairedMSEAt hv hvw hε hε_lt hkStar hk_icc.1 (by omega)
    have hpos : 0 < sSup ((fun P ↦ uSSRepairedMSEAt w v k ε P) '' probSimplex w) := by
      have hbd_pos : 0 < bdError v kStar ε := by
        have hkStar_pos : (0 : ℝ) < kStar := Nat.cast_pos.mpr (by omega)
        have hvkStar : (0 : ℝ) < (v : ℝ) - kStar := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
        have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
        have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
        have hv1 : (0 : ℝ) < (v : ℝ) - 1 := by
          have : (1 : ℝ) < v := by exact_mod_cast (by omega : 1 < v)
          linarith
        have hK : 0 < (kStar : ℝ) * Real.exp ε + (v : ℝ) - (kStar : ℝ) := by
          nlinarith [Real.one_lt_exp_iff.mpr hε]
        rw [bdError_def]; positivity
      exact hbd_pos.trans hlt_bd
    rw [hopt]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt_bd
  have hne : (Finset.Icc 1 (v - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hlit_inf :
      optPUT w v ε <
        ⨅ k ∈ Finset.Icc 1 (v - 1),
          ENNReal.ofReal (sSup ((fun P ↦ uSSMSEAt w v k ε P) '' probSimplex w)) := by
    obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 (v - 1))
      (fun k ↦ ENNReal.ofReal (sSup ((fun P ↦ uSSMSEAt w v k ε P) '' probSimplex w))) hne
    exact (hlit_pt k₀ hk₀).trans_le (le_iInf₂ fun k hk ↦ hmin k hk)
  have hrep_inf :
      optPUT w v ε <
        ⨅ k ∈ Finset.Icc 1 (v - 1),
          ENNReal.ofReal (sSup ((fun P ↦ uSSRepairedMSEAt w v k ε P) '' probSimplex w)) := by
    obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 (v - 1))
      (fun k ↦ ENNReal.ofReal (sSup ((fun P ↦ uSSRepairedMSEAt w v k ε P) '' probSimplex w))) hne
    exact (hrep_pt k₀ hk₀).trans_le (le_iInf₂ fun k hk ↦ hmin k hk)
  exact ⟨hlit_pt, hlit_inf, hrep_pt, hrep_inf⟩

/-- Operational scheme form of **Corollary 6 (`cor:uSSStrictSuboptimal`)** via Remark 8
(`rmk_freq2DistEst`): any unbiased empirical-average scheme whose conditional frequency MSE matches
He et al. eq. (35) (with either `uSSL2` or `uSSL2Repaired`) has strictly larger asymptotic error
than $M^*(w, v, \epsilon)$. -/
theorem cor_uSSStrictSuboptimal_scheme {w v k : ℕ} (hv : 4 ≤ v) (hvw : v < w) {ε : ℝ}
    (hε : 0 < ε) (hε_lt : ε < Real.log (Real.sqrt (((v : ℝ) - 1) * ((v : ℝ) - 2) / 2)))
    (hk : k ∈ Finset.Icc 1 (v - 1)) {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {Phat1 : Y → Fin w → ℝ} (hunb : IsUnbiasedEstimator1 Q Phat1)
    {L₂ : ℝ} (hL₂ : L₂ = uSSL2 v k ε ∨ L₂ = uSSL2Repaired v k ε)
    (hfreq : ∀ {n : ℕ}, 1 ≤ n → ∀ xn : Fin n → Fin w,
      (n : ℝ) * freqMSEAt Q (empAvgEstimator Phat1 n) xn =
        uSSL1 v k ε + (∑ x' ∈ sensitiveSet w v, empiricalFreq xn x') * L₂ +
          (∑ x' ∈ nonSensitiveSet w v, empiricalFreq xn x') * uSSL3 v k ε) :
    optPUT w v ε < asymptoticError Q (empAvgEstimator Phat1) := by
  have hsub := cor_uSSStrictSuboptimal hv hvw hε hε_lt
  have hmse : ∀ P ∈ probSimplex w,
      mseAt Q (empAvgEstimator Phat1 1) P =
        uSSL1 v k ε + sensitiveMass w v P * L₂ + nonSensitiveMass w v P * uSSL3 v k ε +
          1 - ∑ x : Fin w, (P x) ^ 2 := fun P hP ↦ by
    simpa using rmk_freq2DistEst hQ hunb le_rfl (hfreq le_rfl) hP
  have hasymp : asymptoticError Q (empAvgEstimator Phat1) =
      ENNReal.ofReal (sSup ((fun P ↦
        uSSL1 v k ε + sensitiveMass w v P * L₂ + nonSensitiveMass w v P * uSSL3 v k ε +
          1 - ∑ x : Fin w, (P x) ^ 2) '' probSimplex w)) := by
    rw [asymptoticError_empAvgEstimator_eq hQ hunb, worstCaseMSE_def]
    refine congrArg ENNReal.ofReal (congrArg sSup ?_)
    ext r
    simp only [Set.mem_image]
    exact ⟨fun ⟨P, hP, hPr⟩ ↦ ⟨P, hP, (hmse P hP).symm.trans hPr⟩,
      fun ⟨P, hP, hPr⟩ ↦ ⟨P, hP, (hmse P hP).trans hPr⟩⟩
  rw [hasymp]
  rcases hL₂ with rfl | rfl
  · simpa only [uSSMSEAt_def] using hsub.1 k hk
  · simpa only [uSSRepairedMSEAt_def] using hsub.2.2.1 k hk

/-! ### Section 4: Intended-Domain Non-Vacuity Witnesses -/

private lemma log_two_add_sqrt_six_lt_three :
    Real.log ((5 : ℝ) - 3 + Real.sqrt (((5 : ℝ) - 1) * ((5 : ℝ) - 2) / 2)) < 3 := by
  have hsqrt : Real.sqrt (((5 : ℝ) - 1) * ((5 : ℝ) - 2) / 2) < 3 := by
    rw [show ((5 : ℝ) - 1) * ((5 : ℝ) - 2) / 2 = 6 by norm_num]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp3 : (5 : ℝ) < Real.exp 3 := by
    have hpow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
    have hpe : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have harg_pos : 0 < (5 : ℝ) - 3 + Real.sqrt (((5 : ℝ) - 1) * ((5 : ℝ) - 2) / 2) := by
    have := Real.sqrt_nonneg (((5 : ℝ) - 1) * ((5 : ℝ) - 2) / 2)
    linarith
  calc Real.log ((5 : ℝ) - 3 + Real.sqrt (((5 : ℝ) - 1) * ((5 : ℝ) - 2) / 2))
      < Real.log (Real.exp 3) := Real.log_lt_log harg_pos (by linarith)
    _ = 3 := Real.log_exp 3

/-- Non-vacuity witness matching the setting $w = 5, v = 3$ of Figure 3 (`fig:uBDvisual`) at
$\epsilon = 3$: exhibits the explicit closed-form saddle point $(\alpha^*, t^*)$, valid
$(3, 3)$-ULDP mechanism `Q`, unbiased $1$-sample estimator `Phat1`, and asymptotically optimal uBD
scheme attaining $M^*(5, 3, 3) = M(\alpha^*, t^*)$. -/
theorem nonvacuity_uBD_five_three :
    ∃ (αStar : ℝ) (tStar : Fin 3 → ℝ)
      (Q : Fin 5 → ExtremalOut 5 3 → ℝ)
      (Phat1 : ExtremalOut 5 3 → Fin 5 → ℝ)
      (Phat : (n : ℕ) → (Fin n → ExtremalOut 5 3) → Fin 5 → ℝ),
      IsUldpSaddlePoint 5 3 3 αStar tStar ∧
        IsULDPMechanism 5 3 3 Q ∧
        IsUnbiasedEstimator1 Q Phat1 ∧
        IsAsymptoticallyOptimal 5 3 3 Q Phat ∧
        optPUT 5 3 3 = ENNReal.ofReal (uldpObjective 5 3 3 αStar tStar) := by
  let αStar : ℝ := max 0 ((3 : ℝ) * (Real.exp 3 - 1 - ((5 : ℝ) - (3 : ℝ))) /
    ((5 : ℝ) * (Real.exp 3 - 1)))
  let tStar : Fin 3 → ℝ := simplexPointMass 3 ⟨0, by omega⟩
  let E := fun j : Fin 3 ↦ completeBlockDesign 3 (j.1 + 1)
  let b := fun j : Fin 3 ↦ completeBDBlocks 3 (j.1 + 1)
  let r := fun j : Fin 3 ↦ completeBDRep 3 (j.1 + 1)
  let lam := fun j : Fin 3 ↦ completeBDLambda 3 (j.1 + 1)
  have hFam : IsUBDFamily 3 tStar E b r lam := isUBDFamily_completeBlockDesign 3 tStar
  have hε : (0 : ℝ) < 3 := by norm_num
  obtain ⟨hs, _⟩ := thm_closedForm_caseA (w := 5) (v := 3) (by omega) (by omega) hε
    (Or.inr (Or.inl ⟨by omega, log_two_add_sqrt_six_lt_three.le⟩))
  obtain ⟨hα, ht, ht_ne, _, _⟩ := isUldpSaddlePoint_iff.mp hs
  have hopt := cor_uBDOpt (w := 5) (v := 3) (by omega) (by omega) hε hs hFam
  have hopt_uBD := (isAsymptoticallyOptimal_def 5 3 3 _ _).mp hopt.1
  have hunb1 := isUnbiasedEstimator1_uBDEstimator1 (w := 5) (v := 3) (by omega) (by omega) hε
    hα ht ht_ne hFam
  exact ⟨αStar, tStar, uBDMech 5 3 E b r 3 tStar, uBDEstimator1 5 3 E b r 3 αStar tStar,
    uBDEstimator 5 3 E b r 3 αStar tStar, hs, hopt_uBD.1, hunb1, hopt.1, hopt.2⟩

/-- Non-vacuity witness for Case (a)(ii) and Corollary 5 (`cor:uRROptNaive`):
$(w, v, \epsilon) = (5, 3, 3)$ satisfies $\ln(2 + \sqrt{6}) < 3$ (since $2 + \sqrt{6} < 5 < e^3$),
so `uRRMech 5 3 3` is genuinely asymptotically optimal with communication cost $\log_2 5$. -/
theorem nonvacuity_caseA_uRR :
    2 ≤ 3 ∧ 3 < 5 ∧ (0 : ℝ) < 3 ∧
      Real.log ((5 : ℝ) - 3 + Real.sqrt (((5 : ℝ) - 1) * ((5 : ℝ) - 2) / 2)) < 3 ∧
      IsAsymptoticallyOptimal 5 3 3 (uRRMech 5 3 3) (uRREstimator 5 3 3) ∧
      mechCommCost (uRRMech 5 3 3) = Real.logb 2 (5 : ℝ) := by
  have hlog_lt := log_two_add_sqrt_six_lt_three
  obtain ⟨hopt, hcost⟩ := cor_uRROptNaive (w := 5) (v := 3) (by omega) (by omega)
    (by norm_num : (0 : ℝ) < 3) (Or.inr (Or.inl ⟨by omega, hlog_lt.le⟩))
  exact ⟨by omega, by omega, by norm_num, hlog_lt, hopt, hcost⟩

/-- Non-vacuity witness for Case (b), Corollary 6 (`cor:uSSStrictSuboptimal`), and Corollary 14(b)
(`cor:uBDk2optimal`): $(w, v, \epsilon) = (6, 5, 1/2)$ satisfies $4 \le 5 < 6$ and
$0 < 1/2 < \ln\sqrt{6} = \ln\sqrt{(5 - 1)(5 - 2)/2}$ (since $e^{1/2} < 2 < \sqrt{6}$). -/
theorem nonvacuity_caseB_uSS :
    4 ≤ 5 ∧ 5 < 6 ∧ (0 : ℝ) < (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) < Real.log (Real.sqrt (((5 : ℝ) - 1) * ((5 : ℝ) - 2) / 2)) ∧
      (∃ kStar ∈ bdOptimalKSet 5 (1 / 2), ∃ hk2 : 2 ≤ kStar, ∃ hkv : kStar ≤ 4,
        IsAsymptoticallyOptimal 6 5 (1 / 2)
          (uBDMech 6 5 (fun j ↦ completeBlockDesign 5 (j.1 + 1))
            (fun j ↦ completeBDBlocks 5 (j.1 + 1)) (fun j ↦ completeBDRep 5 (j.1 + 1))
            (1 / 2) (simplexPointMass 5 ⟨kStar - 1, by omega⟩))
          (simpleUBDEstimator 6 5 kStar (1 / 2)) ∧
        optPUT 6 5 (1 / 2) = optPUT 5 5 (1 / 2) ∧
        optPUT 6 5 (1 / 2) = ENNReal.ofReal (bdError 5 kStar (1 / 2))) ∧
      (optPUT 6 5 (1 / 2) <
        ⨅ k ∈ Finset.Icc 1 4,
          ENNReal.ofReal (sSup ((fun P ↦ uSSMSEAt 6 5 k (1 / 2) P) '' probSimplex 6))) ∧
      (optPUT 6 5 (1 / 2) <
        ⨅ k ∈ Finset.Icc 1 4,
          ENNReal.ofReal (sSup ((fun P ↦ uSSRepairedMSEAt 6 5 k (1 / 2) P) '' probSimplex 6))) := by
  have hneg : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
  have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [Real.exp_neg] at hneg
    have hpos := Real.exp_pos (1 / 2 : ℝ)
    have hmul := mul_lt_mul_of_pos_right hneg hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hlt_sqrt : (2 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlog_gt : (1 / 2 : ℝ) < Real.log (Real.sqrt (((5 : ℝ) - 1) * ((5 : ℝ) - 2) / 2)) := by
    rw [show ((5 : ℝ) - 1) * ((5 : ℝ) - 2) / 2 = 6 by norm_num]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ < Real.log (Real.sqrt 6) := Real.log_lt_log (Real.exp_pos _) (hexp_lt.trans hlt_sqrt)
  have htight := rmk_uldpToLDPTight (w := 6) (v := 5) (by omega) (by omega)
    (by norm_num : (0 : ℝ) < 1 / 2) hlog_gt.le
  have hcaseB := cor_uBDk2optimal_caseB (w := 6) (v := 5) (by omega) (by omega)
    (by norm_num : (0 : ℝ) < 1 / 2) hlog_gt.le
  obtain ⟨kStar, hkStar, hk_icc⟩ := hcaseB.1
  rw [Finset.mem_coe, Finset.mem_Icc] at hk_icc
  have hopt_scheme := (hcaseB.2 kStar hkStar hk_icc.1 hk_icc.2
    (isUBDFamily_completeBlockDesign 5 _)).1
  have hbd_eq := htight.2 kStar hkStar hk_icc.1 hk_icc.2
  have huss := cor_uSSStrictSuboptimal (w := 6) (v := 5) (by omega) (by omega)
    (by norm_num : (0 : ℝ) < 1 / 2) hlog_gt
  exact ⟨by omega, by omega, by norm_num, hlog_gt,
    ⟨kStar, hkStar, hk_icc.1, hk_icc.2, hopt_scheme, htight.1, hbd_eq⟩,
    huss.2.1, huss.2.2.2⟩

end Papers.arxiv_2509_24173
