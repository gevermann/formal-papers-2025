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

public import PaperLib.InformationTheory.DifferentialPrivacy.RelPrivacy
public import Papers.arxiv_2507_09388.Likelihood
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Edge-DP and Individual-DP Privacy Guarantees and Sharpness Counterexamples

Proves $(\varepsilon, 0)$-differential privacy for the ranking mechanisms in
*Optimal Differentially Private Ranking from Pairwise Comparisons* (`arXiv:2507.09388`):
Proposition 2.1 (Algorithm 1 edge-DP perturbed MLE), Algorithm 2 (edge-DP noisy counts and top-$k$),
Proposition 3.1 (individual-DP perturbed MLE), and Algorithm 3 (repaired individual-DP noisy counts
and top-$k$ at scale $2 L / \varepsilon$, together with counterexamples at the literal scale
$L / \varepsilon$ on both noisy counts and the post-processed top-$1$ set).

## Main declarations

- `sum_abs_gradient_edgeNegLogLik_sub_le_of_edgePairAdj`,
  `sum_abs_gradient_edgeNegLogLik_sub_le`, `isRelDifferentiallyPrivate_edgePerturbedMLELaw`.
- `sum_abs_edgeWinCount_sub_le`, `isRelDifferentiallyPrivate_edgeNoisyCountLaw`,
  `isRelDifferentiallyPrivate_edgeNoisyTopKLaw`.
- `sum_abs_gradient_indivNegLogLik_sub_le`,
  `isRelDifferentiallyPrivate_indivPerturbedMLELaw_of_pos`,
  `isRelDifferentiallyPrivate_indivPerturbedMLELaw`.
- `sum_abs_indivWinCount_sub_le`, `isRelDifferentiallyPrivate_indivNoisyCountLaw_of_le`,
  `isRelDifferentiallyPrivate_indivNoisyTopKLaw_of_le`,
  `isRelDifferentiallyPrivate_indivNoisyCountLaw`, `isRelDifferentiallyPrivate_indivNoisyTopKLaw`,
  `not_isRelDifferentiallyPrivate_indivNoisyCountLaw_literal`,
  `not_isRelDifferentiallyPrivate_indivNoisyTopKLaw_literal`.

## Source correspondence

From `arXiv:2507.09388`:
- `2_Edge_Privacy.tex`, `6_Proofs_Edge_Privacy.tex`: Proposition `\ref{prop: ranking MLE privacy}`,
  Algorithm `\ref{alg:DP-nonparametric-ranking}` privacy claim.
- `3_Individual_Privacy.tex`, `7_Proofs_Individual_Privacy.tex`: Proposition
  `\ref{prop: individual ranking MLE privacy}`, Algorithm
  `\ref{alg:DP-nonparametric-ranking-indiv}` privacy claim and scale-$L/\varepsilon$
  counterexamples.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Set Finset
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_09388

/-! ### Private helpers -/

private lemma posSemidef_smul_vecMulVec {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin n → ℝ) :
    (c • Matrix.vecMulVec u u).PosSemidef := by
  simpa only [star_trivial] using (Matrix.posSemidef_vecMulVec_self_star u).smul hc

private lemma edgeAdjacent_cases {n : ℕ} {Y Y' : EdgeDataset n} (hAdj : EdgeAdjacent Y Y')
    {P : Prop} (hSingle : ∀ e₀ : Pair n, (∀ e ≠ e₀, Y e = Y' e) → P)
    (hSwap : ∀ e₁ e₂ : Pair n, e₁ ≠ e₂ → Y' e₁ = .unobserved → Y e₂ = .unobserved →
      (∀ e, e ≠ e₁ → e ≠ e₂ → Y e = Y' e) → P) : P := by
  rcases edgeAdjacent_iff.mp hAdj with hPair | hSw
  · obtain ⟨e₀, he₀⟩ := edgePairAdj_iff.mp hPair; exact hSingle e₀ he₀
  · rcases edgeSwapAdj_iff.mp hSw with ⟨e₀, _, _, he₀⟩ | ⟨e₁, e₂, hne, _, h1, h2, _, he⟩
    · exact hSingle e₀ he₀
    · exact hSwap e₁ e₂ hne h1 h2 he

private lemma abs_edgeTermScore_sub_le {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (obs₁ obs₂ : EdgeObs) (e : Pair n)
    (θ : EuclideanSpace ℝ (Fin n)) :
    |edgeTermScore F obs₁ e θ - edgeTermScore F obs₂ e θ| ≤ κ₁ := by
  set t := θ e.fst - θ e.snd; set sc := deriv F t / (F t * (1 - F t))
  have hsc_nn : 0 ≤ sc := div_nonneg (hF.deriv_nonneg t)
    (mul_nonneg (hF.range_open t).1.le (sub_nonneg.mpr (hF.range_open t).2.le))
  cases obs₁ <;> cases obs₂
  · simp [edgeTermScore_def, hF.κ₁_pos.le]
  · simpa [edgeTermScore_def] using abs_edgeTermScore_le hF .firstWins e θ
  · simpa [edgeTermScore_def] using abs_edgeTermScore_le hF .secondWins e θ
  · simpa [edgeTermScore_def] using abs_edgeTermScore_le hF .firstWins e θ
  · simp [edgeTermScore_def, hF.κ₁_pos.le]
  · rw [edgeTermScore_def, edgeTermScore_def, deriv_pairLoss hF, deriv_pairLoss hF]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [show (F t - 1) * sc - (F t - 0) * sc = -sc by ring, abs_neg, abs_of_nonneg hsc_nn]
    exact (hF.score_lt t).le
  · simpa [edgeTermScore_def] using abs_edgeTermScore_le hF .secondWins e θ
  · rw [edgeTermScore_def, edgeTermScore_def, deriv_pairLoss hF, deriv_pairLoss hF]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [show (F t - 0) * sc - (F t - 1) * sc = sc by ring, abs_of_nonneg hsc_nn]
    exact (hF.score_lt t).le
  · simp [edgeTermScore_def, hF.κ₁_pos.le]

/-! ### Section 1: Proposition 2.1 (Edge-DP of the perturbed regularized MLE) -/

/-- Under single-pair adjacency `EdgePairAdj`, the $\ell_1$-sensitivity of the edge-DP likelihood
gradient is at most $2 \kappa_1$. -/
theorem sum_abs_gradient_edgeNegLogLik_sub_le_of_edgePairAdj {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) {Y Y' : EdgeDataset n} (hAdj : EdgePairAdj Y Y')
    (θ : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, |gradient (edgeNegLogLik F Y) θ i - gradient (edgeNegLogLik F Y') θ i| ≤
      2 * κ₁ := by
  obtain ⟨e₀, he₀⟩ := edgePairAdj_iff.mp hAdj
  have hcoord : ∀ i : Fin n, gradient (edgeNegLogLik F Y) θ i - gradient (edgeNegLogLik F Y') θ i =
      (edgeTermScore F (Y e₀) e₀ θ - edgeTermScore F (Y' e₀) e₀ θ) * pairDiffVec e₀ i := fun i ↦ by
    rw [gradient_edgeNegLogLik hF Y θ, gradient_edgeNegLogLik hF Y' θ]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by rw [he₀ e hne, sub_self])
      (fun h ↦ absurd (Finset.mem_univ e₀) h)]; ring
  simp_rw [hcoord, abs_mul, ← Finset.mul_sum, sum_abs_pairDiffVec]
  linarith [abs_edgeTermScore_sub_le hF (Y e₀) (Y' e₀) e₀ θ]

/-- Under full edge adjacency `EdgeAdjacent`, the $\ell_1$-sensitivity of the edge-DP likelihood
gradient is at most $4 \kappa_1$. -/
theorem sum_abs_gradient_edgeNegLogLik_sub_le {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) {Y Y' : EdgeDataset n} (hAdj : EdgeAdjacent Y Y')
    (θ : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, |gradient (edgeNegLogLik F Y) θ i - gradient (edgeNegLogLik F Y') θ i| ≤
      4 * κ₁ := by
  refine edgeAdjacent_cases hAdj (fun e₀ he₀ ↦ ?_) (fun e₁ e₂ hne hY'1 hY2 he ↦ ?_)
  · linarith [sum_abs_gradient_edgeNegLogLik_sub_le_of_edgePairAdj hF
      (edgePairAdj_iff.mpr ⟨e₀, he₀⟩) θ, hF.κ₁_pos]
  · have hcoord : ∀ i : Fin n,
        gradient (edgeNegLogLik F Y) θ i - gradient (edgeNegLogLik F Y') θ i =
          edgeTermScore F (Y e₁) e₁ θ * pairDiffVec e₁ i -
            edgeTermScore F (Y' e₂) e₂ θ * pairDiffVec e₂ i := fun i ↦ by
      rw [gradient_edgeNegLogLik hF Y θ, gradient_edgeNegLogLik hF Y' θ]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e₂⟩),
        Finset.sum_eq_zero fun e he' ↦ by
          rw [he e (Finset.mem_erase.mp (Finset.mem_erase.mp he').2).1
            (Finset.mem_erase.mp he').1, sub_self],
        add_zero, hY'1, hY2,
        show edgeTermScore F .unobserved e₁ θ = 0 by simp [edgeTermScore_def],
        show edgeTermScore F .unobserved e₂ θ = 0 by simp [edgeTermScore_def]]
      simp only [zero_mul, sub_zero, zero_sub]; ring
    calc ∑ i : Fin n, |gradient (edgeNegLogLik F Y) θ i - gradient (edgeNegLogLik F Y') θ i|
        ≤ ∑ i : Fin n, (|edgeTermScore F (Y e₁) e₁ θ| * |pairDiffVec e₁ i| +
            |edgeTermScore F (Y' e₂) e₂ θ| * |pairDiffVec e₂ i|) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [hcoord i, ← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ = |edgeTermScore F (Y e₁) e₁ θ| * (∑ i : Fin n, |pairDiffVec e₁ i|) +
            |edgeTermScore F (Y' e₂) e₂ θ| * (∑ i : Fin n, |pairDiffVec e₂ i|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 * κ₁ := by
          rw [sum_abs_pairDiffVec, sum_abs_pairDiffVec]
          linarith [abs_edgeTermScore_le hF (Y e₁) e₁ θ, abs_edgeTermScore_le hF (Y' e₂) e₂ θ]

/-- **Proposition 2.1** (`prop: ranking MLE privacy`): under regularity conditions (A0)–(A2), if
$\lambda \ge 8 \kappa_1 / \varepsilon$ and $\gamma \ge 4 \kappa_2 / \varepsilon$ with
$\varepsilon > 0$, then the perturbed regularized MLE (`edgePerturbedMLELaw`, Algorithm 1) is
$(\varepsilon, 0)$-edge differentially private under `EdgeAdjacent`. -/
theorem isRelDifferentiallyPrivate_edgePerturbedMLELaw {n : ℕ} {F : ℝ → ℝ}
    {κ₁ κ₂ ε γ lam : ℝ} (hF : IsRegularLink F κ₁ κ₂) (hε : 0 < ε)
    (hlam : 8 * κ₁ / ε ≤ lam) (hγ : 4 * κ₂ / ε ≤ γ) :
    IsRelDifferentiallyPrivate EdgeAdjacent (edgePerturbedMLELaw (n := n) F γ lam) ε 0 := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by have := hF.κ₁_pos; positivity) hlam
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by have := hF.κ₂_pos; positivity) hγ
  have hlam' : 2 * (4 * κ₁) / ε ≤ lam := by convert hlam using 1; ring
  have hγ' : 2 * ((1 : ℕ) : ℝ) * κ₂ * 2 / ε ≤ γ := by push_cast; convert hγ using 1; ring
  rw [isRelDifferentiallyPrivate_iff]; intro Y Y' hAdj
  rw [edgePerturbedMLELaw_def, edgePerturbedMLELaw_def,
    funext (edgePerturbedMLE_def F γ Y), funext (edgePerturbedMLE_def F γ Y')]
  have hgrad := sum_abs_gradient_edgeNegLogLik_sub_le hF hAdj
  let M : Pair n → Matrix (Fin n) (Fin n) ℝ := fun e ↦
    Matrix.vecMulVec (WithLp.ofLp (pairDiffVec e)) (WithLp.ofLp (pairDiffVec e))
  have hrank1 : ∀ (S : Finset (Pair n)) (e₁ e₂ : Pair n),
      (∀ θ, TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (edgeNegLogLik F Y) θ =
        (∑ e ∈ S, edgeTermCurv F (Y e) e θ • M e) + edgeTermCurv F (Y e₁) e₁ θ • M e₁) →
      (∀ θ, TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ) (edgeNegLogLik F Y') θ =
        (∑ e ∈ S, edgeTermCurv F (Y e) e θ • M e) + edgeTermCurv F (Y' e₂) e₂ θ • M e₂) →
      IsApproxIndistinguishable ε 0
        ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam).map
          (objPerturbMinimizer (edgeNegLogLik F Y) γ))
        ((laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam).map
          (objPerturbMinimizer (edgeNegLogLik F Y') γ)) := fun S e₁ e₂ hH1 hH2 ↦
    isApproxIndistinguishable_objPerturb_of_hessianRankOne
      (convexOn_edgeNegLogLik hF Y) (contDiff_edgeNegLogLik hF Y)
      (convexOn_edgeNegLogLik hF Y') (contDiff_edgeNegLogLik hF Y')
      hγ_pos hlam_pos hε (K := 1) (Δ₁ := 4 * κ₁) (κ₂ := κ₂) (B := 2) hgrad hlam' hγ'
      (fun θ ↦ ∑ e ∈ S, edgeTermCurv F (Y e) e θ • M e)
      (fun θ ↦ Matrix.posSemidef_sum _ fun e _ ↦
        posSemidef_smul_vecMulVec (edgeTermCurv_bounds hF (Y e) e θ).1 _)
      1 1 le_rfl le_rfl
      (fun θ _ ↦ edgeTermCurv F (Y e₁) e₁ θ) (fun _ _ ↦ WithLp.ofLp (pairDiffVec e₁))
      (fun θ _ ↦ edgeTermCurv_bounds hF (Y e₁) e₁ θ) (fun _ _ ↦ (sum_sq_pairDiffVec e₁).le)
      (fun θ _ ↦ edgeTermCurv F (Y' e₂) e₂ θ) (fun _ _ ↦ WithLp.ofLp (pairDiffVec e₂))
      (fun θ _ ↦ edgeTermCurv_bounds hF (Y' e₂) e₂ θ) (fun _ _ ↦ (sum_sq_pairDiffVec e₂).le)
      (fun θ ↦ by rw [Fin.sum_univ_one]; exact hH1 θ)
      (fun θ ↦ by rw [Fin.sum_univ_one]; exact hH2 θ)
  refine edgeAdjacent_cases hAdj (fun e₀ he₀ ↦ hrank1 (Finset.univ.erase e₀) e₀ e₀
    (fun θ ↦ by rw [hessianMatrix_edgeNegLogLik hF Y θ,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), add_comm])
    (fun θ ↦ by
      rw [hessianMatrix_edgeNegLogLik hF Y' θ, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
        add_comm]
      congr 1; exact Finset.sum_congr rfl fun e he ↦ by rw [he₀ e (Finset.mem_erase.mp he).1]))
    (fun e₁ e₂ hne hY'1 hY2 he ↦ hrank1 ((Finset.univ.erase e₁).erase e₂) e₁ e₂
      (fun θ ↦ by
        rw [hessianMatrix_edgeNegLogLik hF Y θ, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e₂⟩),
          hY2, show edgeTermCurv F .unobserved e₂ θ = 0 by simp [edgeTermCurv_def]]
        simp only [zero_smul, zero_add, add_comm, M])
      (fun θ ↦ by
        rw [hessianMatrix_edgeNegLogLik hF Y' θ, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e₂⟩),
          hY'1, show edgeTermCurv F .unobserved e₁ θ = 0 by simp [edgeTermCurv_def]]
        simp only [zero_smul, zero_add, M]; rw [add_comm]; congr 1
        exact Finset.sum_congr rfl fun e he' ↦ by
          rw [he e (Finset.mem_erase.mp (Finset.mem_erase.mp he').2).1
            (Finset.mem_erase.mp he').1]))

/-! ### Section 2: Algorithm 2 Edge-DP (Nonparametric noisy win counts and top-$k$ set) -/

private lemma edgeWinIndicator_nonneg {n : ℕ} (Y : EdgeDataset n) (i : Fin n) (e : Pair n) :
    0 ≤ edgeWinIndicator Y i e := by
  rw [edgeWinIndicator_def]; split_ifs <;> norm_num

private lemma sum_edgeWinIndicator_le_one {n : ℕ} (Y : EdgeDataset n) (e : Pair n) :
    ∑ i : Fin n, edgeWinIndicator Y i e ≤ 1 := by
  cases hYe : Y e with
  | unobserved => simp [edgeWinIndicator_def, hYe]
  | firstWins =>
    simp [show ∀ i : Fin n, edgeWinIndicator Y i e = if i = e.fst then 1 else 0 from
      fun i ↦ by simp [edgeWinIndicator_def, hYe, eq_comm]]
  | secondWins =>
    simp [show ∀ i : Fin n, edgeWinIndicator Y i e = if i = e.snd then 1 else 0 from
      fun i ↦ by simp [edgeWinIndicator_def, hYe, eq_comm]]

/-- The edge-DP win-count vector `edgeWinCount` has $\ell_1$-sensitivity at most `2` under
`EdgeAdjacent`. -/
theorem sum_abs_edgeWinCount_sub_le {n : ℕ} {Y Y' : EdgeDataset n} (hAdj : EdgeAdjacent Y Y') :
    ∑ i : Fin n, |edgeWinCount Y i - edgeWinCount Y' i| ≤ 2 := by
  have htwo : ∀ e₁ e₂ : Pair n, (∀ i : Fin n, edgeWinCount Y i - edgeWinCount Y' i =
      edgeWinIndicator Y i e₁ - edgeWinIndicator Y' i e₂) →
      ∑ i : Fin n, |edgeWinCount Y i - edgeWinCount Y' i| ≤ 2 := fun e₁ e₂ hdiff ↦
    calc ∑ i : Fin n, |edgeWinCount Y i - edgeWinCount Y' i|
        ≤ ∑ i : Fin n, (edgeWinIndicator Y i e₁ + edgeWinIndicator Y' i e₂) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [hdiff i]
            exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (edgeWinIndicator_nonneg Y i e₁),
              abs_of_nonneg (edgeWinIndicator_nonneg Y' i e₂)])
      _ = (∑ i : Fin n, edgeWinIndicator Y i e₁) + (∑ i : Fin n, edgeWinIndicator Y' i e₂) :=
          Finset.sum_add_distrib
      _ ≤ 2 := by linarith [sum_edgeWinIndicator_le_one Y e₁, sum_edgeWinIndicator_le_one Y' e₂]
  refine edgeAdjacent_cases hAdj (fun e₀ he₀ ↦ htwo e₀ e₀ fun i ↦ by
    rw [edgeWinCount_def, edgeWinCount_def, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single e₀ (fun e _ hne ↦ by
        rw [edgeWinIndicator_def, edgeWinIndicator_def, he₀ e hne, sub_self])
        (fun h ↦ absurd (Finset.mem_univ e₀) h)])
    (fun e₁ e₂ hne hY'1 hY2 he ↦ htwo e₁ e₂ fun i ↦ by
      rw [edgeWinCount_def, edgeWinCount_def, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ e₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e₂⟩),
        Finset.sum_eq_zero fun e he' ↦ by
          rw [edgeWinIndicator_def, edgeWinIndicator_def,
            he e (Finset.mem_erase.mp (Finset.mem_erase.mp he').2).1
              (Finset.mem_erase.mp he').1, sub_self],
        add_zero, show edgeWinIndicator Y' i e₁ = 0 by simp [edgeWinIndicator_def, hY'1],
        show edgeWinIndicator Y i e₂ = 0 by simp [edgeWinIndicator_def, hY2]]; ring)

/-- **Algorithm 2 noisy-count privacy**: `edgeNoisyCountLaw ε` is $(\varepsilon, 0)$-edge
differentially private for every $\varepsilon > 0$. -/
theorem isRelDifferentiallyPrivate_edgeNoisyCountLaw {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsRelDifferentiallyPrivate EdgeAdjacent (edgeNoisyCountLaw (n := n) ε) ε 0 := by
  rw [show edgeNoisyCountLaw (n := n) ε = fun Y ↦ laplacePiMeasure (edgeWinCount Y) (2 / ε) from
    funext (edgeNoisyCountLaw_def ε)]
  exact isRelDifferentiallyPrivate_laplacePi (by norm_num : (0 : ℝ) < 2) hε
    fun _ _ hAdj ↦ sum_abs_edgeWinCount_sub_le hAdj

/-- **Algorithm 2 top-$k$ privacy**: `edgeNoisyTopKLaw ε k` is $(\varepsilon, 0)$-edge
differentially private for every $\varepsilon > 0$ and $k \in \mathbb{N}$. -/
theorem isRelDifferentiallyPrivate_edgeNoisyTopKLaw {n : ℕ} {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    IsRelDifferentiallyPrivate EdgeAdjacent (edgeNoisyTopKLaw (n := n) ε k) ε 0 := by
  rw [show edgeNoisyTopKLaw (n := n) ε k = fun Y ↦ (edgeNoisyCountLaw ε Y).map (fun v ↦ topKSet v k)
    from funext (edgeNoisyTopKLaw_def ε k)]
  exact (isRelDifferentiallyPrivate_edgeNoisyCountLaw hε).map (measurable_topKSet n k)

/-! ### Section 3: Proposition 3.1 (Individual-DP of the perturbed regularized MLE) -/

/-- Under individual adjacency `IndivAdjacent`, the $\ell_1$-sensitivity of the individual-DP
likelihood gradient is at most $4 L \kappa_1$. -/
theorem sum_abs_gradient_indivNegLogLik_sub_le {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) {D D' : IndivDataset n m L} (hAdj : IndivAdjacent D D')
    (θ : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, |gradient (indivNegLogLik F D) θ i - gradient (indivNegLogLik F D') θ i| ≤
      4 * (L : ℝ) * κ₁ := by
  obtain ⟨k₀, hk₀⟩ := indivAdjacent_iff.mp hAdj
  have hcoord : ∀ i : Fin n, gradient (indivNegLogLik F D) θ i - gradient (indivNegLogLik F D') θ i
      = ∑ l : Fin L, (deriv (pairLoss F (D k₀ l).2) (θ (D k₀ l).1.fst - θ (D k₀ l).1.snd) *
          pairDiffVec (D k₀ l).1 i - deriv (pairLoss F (D' k₀ l).2)
            (θ (D' k₀ l).1.fst - θ (D' k₀ l).1.snd) * pairDiffVec (D' k₀ l).1 i) := fun i ↦ by
    rw [gradient_indivNegLogLik hF D θ, gradient_indivNegLogLik hF D' θ]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [hk₀ k hne])
      (fun h ↦ absurd (Finset.mem_univ k₀) h)
  calc ∑ i : Fin n, |gradient (indivNegLogLik F D) θ i - gradient (indivNegLogLik F D') θ i|
      ≤ ∑ i : Fin n, ∑ l : Fin L,
          (|deriv (pairLoss F (D k₀ l).2) (θ (D k₀ l).1.fst - θ (D k₀ l).1.snd)| *
              |pairDiffVec (D k₀ l).1 i| +
           |deriv (pairLoss F (D' k₀ l).2) (θ (D' k₀ l).1.fst - θ (D' k₀ l).1.snd)| *
              |pairDiffVec (D' k₀ l).1 i|) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [hcoord i]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _)
    _ = ∑ l : Fin L, (|deriv (pairLoss F (D k₀ l).2) (θ (D k₀ l).1.fst - θ (D k₀ l).1.snd)| *
            (∑ i : Fin n, |pairDiffVec (D k₀ l).1 i|) +
          |deriv (pairLoss F (D' k₀ l).2) (θ (D' k₀ l).1.fst - θ (D' k₀ l).1.snd)| *
            (∑ i : Fin n, |pairDiffVec (D' k₀ l).1 i|)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ _l : Fin L, (κ₁ * 2 + κ₁ * 2) :=
        Finset.sum_le_sum fun l _ ↦ by
          rw [sum_abs_pairDiffVec, sum_abs_pairDiffVec]
          linarith [abs_deriv_pairLoss_le hF (D k₀ l).2 (θ (D k₀ l).1.fst - θ (D k₀ l).1.snd),
            abs_deriv_pairLoss_le hF (D' k₀ l).2 (θ (D' k₀ l).1.fst - θ (D' k₀ l).1.snd)]
    _ = 4 * (L : ℝ) * κ₁ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Sharp threshold version of Proposition 3.1: individual-DP of the perturbed regularized MLE
holds for all `L : ℕ` whenever `0 < γ`, `0 < lam`, `8 * L * κ₁ / ε ≤ lam`, and
`4 * L * κ₂ / ε ≤ γ`. -/
theorem isRelDifferentiallyPrivate_indivPerturbedMLELaw_of_pos {n m L : ℕ} {F : ℝ → ℝ}
    {κ₁ κ₂ ε γ lam : ℝ} (hF : IsRegularLink F κ₁ κ₂) (hε : 0 < ε)
    (hγ_pos : 0 < γ) (hlam_pos : 0 < lam)
    (hlam : 8 * (L : ℝ) * κ₁ / ε ≤ lam) (hγ : 4 * (L : ℝ) * κ₂ / ε ≤ γ) :
    IsRelDifferentiallyPrivate IndivAdjacent
      (indivPerturbedMLELaw (n := n) (m := m) (L := L) F γ lam) ε 0 := by
  have hlam' : 2 * (4 * (L : ℝ) * κ₁) / ε ≤ lam := by convert hlam using 1; ring
  have hγ' : 2 * (L : ℝ) * κ₂ * 2 / ε ≤ γ := by convert hγ using 1; ring
  rw [isRelDifferentiallyPrivate_iff]; intro D D' hAdj
  rw [indivPerturbedMLELaw_def, indivPerturbedMLELaw_def,
    funext (indivPerturbedMLE_def F γ D), funext (indivPerturbedMLE_def F γ D')]
  have hgrad := sum_abs_gradient_indivNegLogLik_sub_le hF hAdj
  obtain ⟨k₀, hk₀⟩ := indivAdjacent_iff.mp hAdj
  refine isApproxIndistinguishable_objPerturb_of_hessianRankOne
    (convexOn_indivNegLogLik hF D) (contDiff_indivNegLogLik hF D)
    (convexOn_indivNegLogLik hF D') (contDiff_indivNegLogLik hF D')
    hγ_pos hlam_pos hε (K := L) (Δ₁ := 4 * (L : ℝ) * κ₁) (κ₂ := κ₂) (B := 2) hgrad hlam' hγ'
    (fun θ ↦ ∑ k ∈ Finset.univ.erase k₀, ∑ l : Fin L,
      deriv (deriv (pairLoss F (D k l).2)) (θ (D k l).1.fst - θ (D k l).1.snd) •
        Matrix.vecMulVec (WithLp.ofLp (pairDiffVec (D k l).1))
          (WithLp.ofLp (pairDiffVec (D k l).1)))
    (fun θ ↦ Matrix.posSemidef_sum _ fun k _ ↦ Matrix.posSemidef_sum _ fun l _ ↦
      posSemidef_smul_vecMulVec (deriv2_pairLoss_bounds hF (D k l).2 _).1.le _)
    L L le_rfl le_rfl
    (fun θ l ↦ deriv (deriv (pairLoss F (D k₀ l).2)) (θ (D k₀ l).1.fst - θ (D k₀ l).1.snd))
    (fun _ l ↦ WithLp.ofLp (pairDiffVec (D k₀ l).1))
    (fun θ l ↦ ⟨(deriv2_pairLoss_bounds hF (D k₀ l).2 _).1.le,
      (deriv2_pairLoss_bounds hF (D k₀ l).2 _).2.le⟩)
    (fun _ l ↦ (sum_sq_pairDiffVec (D k₀ l).1).le)
    (fun θ l ↦ deriv (deriv (pairLoss F (D' k₀ l).2)) (θ (D' k₀ l).1.fst - θ (D' k₀ l).1.snd))
    (fun _ l ↦ WithLp.ofLp (pairDiffVec (D' k₀ l).1))
    (fun θ l ↦ ⟨(deriv2_pairLoss_bounds hF (D' k₀ l).2 _).1.le,
      (deriv2_pairLoss_bounds hF (D' k₀ l).2 _).2.le⟩)
    (fun _ l ↦ (sum_sq_pairDiffVec (D' k₀ l).1).le)
    (fun θ ↦ by rw [hessianMatrix_indivNegLogLik hF D θ,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), add_comm])
    (fun θ ↦ by
      rw [hessianMatrix_indivNegLogLik hF D' θ, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
        add_comm]
      congr 1; exact Finset.sum_congr rfl fun k hk ↦ by rw [hk₀ k (Finset.mem_erase.mp hk).1])

/-- **Proposition 3.1** (`prop: individual ranking MLE privacy`): under regularity conditions
(A0)–(A2), if $L > 0$, $\varepsilon > 0$, $\lambda \ge 8 L \kappa_1 / \varepsilon$, and
$\gamma \ge 8 L \kappa_2 / \varepsilon$, then the individual-DP perturbed regularized MLE
(`indivPerturbedMLELaw`) is $(\varepsilon, 0)$-individually differentially private. -/
theorem isRelDifferentiallyPrivate_indivPerturbedMLELaw {n m L : ℕ} {F : ℝ → ℝ}
    {κ₁ κ₂ ε γ lam : ℝ} (hF : IsRegularLink F κ₁ κ₂) (hL : 0 < L) (hε : 0 < ε)
    (hlam : 8 * (L : ℝ) * κ₁ / ε ≤ lam) (hγ : 8 * (L : ℝ) * κ₂ / ε ≤ γ) :
    IsRelDifferentiallyPrivate IndivAdjacent
      (indivPerturbedMLELaw (n := n) (m := m) (L := L) F γ lam) ε 0 := by
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  exact isRelDifferentiallyPrivate_indivPerturbedMLELaw_of_pos hF hε
    (lt_of_lt_of_le (by have := hF.κ₂_pos; positivity) hγ)
    (lt_of_lt_of_le (by have := hF.κ₁_pos; positivity) hlam) hlam
    ((div_le_div_of_nonneg_right (by have := hF.κ₂_pos; nlinarith) hε.le).trans hγ)

/-! ### Section 4: Algorithm 3 Individual-DP (Repaired) and Counterexamples at `b = L / ε` -/

private lemma drawWinIndicator_nonneg {n : ℕ} (i : Fin n) (c : Pair n × Bool) :
    0 ≤ drawWinIndicator i c := by
  rw [drawWinIndicator_def]; split_ifs <;> norm_num

private lemma sum_drawWinIndicator {n : ℕ} (c : Pair n × Bool) :
    ∑ i : Fin n, drawWinIndicator i c = 1 := by
  cases hc : c.2 with
  | true =>
    simp [show ∀ i : Fin n, drawWinIndicator i c = if i = c.1.fst then 1 else 0 from
      fun i ↦ by simp [drawWinIndicator_def, hc, eq_comm]]
  | false =>
    simp [show ∀ i : Fin n, drawWinIndicator i c = if i = c.1.snd then 1 else 0 from
      fun i ↦ by simp [drawWinIndicator_def, hc, eq_comm]]

/-- The individual-DP win-count vector `indivWinCount` has $\ell_1$-sensitivity at most `2 * L`
under `IndivAdjacent`. -/
theorem sum_abs_indivWinCount_sub_le {n m L : ℕ} {D D' : IndivDataset n m L}
    (hAdj : IndivAdjacent D D') :
    ∑ i : Fin n, |indivWinCount D i - indivWinCount D' i| ≤ 2 * (L : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := indivAdjacent_iff.mp hAdj
  have hdiff : ∀ i : Fin n, indivWinCount D i - indivWinCount D' i =
      ∑ l : Fin L, (drawWinIndicator i (D k₀ l) - drawWinIndicator i (D' k₀ l)) := fun i ↦ by
    rw [indivWinCount_def, indivWinCount_def, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single k₀ (fun k _ hne ↦ by rw [hk₀ k hne, sub_self])
        (fun h ↦ absurd (Finset.mem_univ k₀) h), Finset.sum_sub_distrib]
  calc ∑ i : Fin n, |indivWinCount D i - indivWinCount D' i|
      ≤ ∑ i : Fin n, ∑ l : Fin L, (drawWinIndicator i (D k₀ l) + drawWinIndicator i (D' k₀ l)) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [hdiff i]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦
            (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (drawWinIndicator_nonneg i _),
              abs_of_nonneg (drawWinIndicator_nonneg i _)]))
    _ = ∑ l : Fin L, ((∑ i : Fin n, drawWinIndicator i (D k₀ l)) +
          (∑ i : Fin n, drawWinIndicator i (D' k₀ l))) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib
    _ = 2 * (L : ℝ) := by
        simp only [sum_drawWinIndicator, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring

/-- **Algorithm 3 (repaired) noisy-count privacy**: any Laplace scale `b > 0` satisfying
`2 * L / ε ≤ b` makes `indivNoisyCountLaw b` $(\varepsilon, 0)$-individually differentially
private. -/
theorem isRelDifferentiallyPrivate_indivNoisyCountLaw_of_le {n m L : ℕ} {ε b : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hb_ge : 2 * (L : ℝ) / ε ≤ b) :
    IsRelDifferentiallyPrivate IndivAdjacent (indivNoisyCountLaw (n := n) (m := m) (L := L) b)
      ε 0 := by
  rw [isRelDifferentiallyPrivate_iff]; intro D D' hAdj
  rw [indivNoisyCountLaw_def, indivNoisyCountLaw_def]
  exact (isApproxIndistinguishable_laplacePiMeasure hb (indivWinCount D) (indivWinCount D')).mono
    ((div_le_iff₀ hb).mpr ((sum_abs_indivWinCount_sub_le hAdj).trans ((div_le_iff₀' hε).mp hb_ge)))
    le_rfl

/-- **Algorithm 3 (repaired) top-$k$ privacy**: any Laplace scale `b > 0` satisfying
`2 * L / ε ≤ b` makes `indivNoisyTopKLaw b k` $(\varepsilon, 0)$-individually differentially
private. -/
theorem isRelDifferentiallyPrivate_indivNoisyTopKLaw_of_le {n m L : ℕ} {ε b : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hb_ge : 2 * (L : ℝ) / ε ≤ b) (k : ℕ) :
    IsRelDifferentiallyPrivate IndivAdjacent (indivNoisyTopKLaw (n := n) (m := m) (L := L) b k)
      ε 0 := by
  rw [show indivNoisyTopKLaw (n := n) (m := m) (L := L) b k =
      fun D ↦ (indivNoisyCountLaw b D).map (fun v ↦ topKSet v k) from
    funext (indivNoisyTopKLaw_def b k)]
  exact (isRelDifferentiallyPrivate_indivNoisyCountLaw_of_le hε hb hb_ge).map
    (measurable_topKSet n k)

/-- **Algorithm 3 (repaired) at scale `2 * L / ε`**: `indivNoisyCountLaw (2 * L / ε)` is
$(\varepsilon, 0)$-individually differentially private for every $L > 0$ and $\varepsilon > 0$. -/
theorem isRelDifferentiallyPrivate_indivNoisyCountLaw {n m L : ℕ} {ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) :
    IsRelDifferentiallyPrivate IndivAdjacent
      (indivNoisyCountLaw (n := n) (m := m) (L := L) (2 * (L : ℝ) / ε)) ε 0 :=
  isRelDifferentiallyPrivate_indivNoisyCountLaw_of_le hε
    (div_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hL)) hε) le_rfl

/-- **Algorithm 3 (repaired) top-$k$ privacy at scale `2 * L / ε`**: for every $L > 0$,
$\varepsilon > 0$, and $k \in \mathbb{N}$, `indivNoisyTopKLaw (2 * L / ε) k` is
$(\varepsilon, 0)$-individually differentially private. -/
theorem isRelDifferentiallyPrivate_indivNoisyTopKLaw {n m L : ℕ} {ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (k : ℕ) :
    IsRelDifferentiallyPrivate IndivAdjacent
      (indivNoisyTopKLaw (n := n) (m := m) (L := L) (2 * (L : ℝ) / ε) k) ε 0 :=
  isRelDifferentiallyPrivate_indivNoisyTopKLaw_of_le hε
    (div_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hL)) hε) le_rfl k

/-! #### Shared adjacent counterexample datasets and Counterexample A -/

private lemma exists_indivCounterexample_datasets {n m L : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ D D' : IndivDataset n m L, IndivAdjacent D D' ∧
      indivWinCount D ⟨0, by omega⟩ = (m : ℝ) * (L : ℝ) ∧
      indivWinCount D ⟨1, by omega⟩ = 0 ∧
      indivWinCount D' ⟨0, by omega⟩ = ((m : ℝ) - 1) * (L : ℝ) ∧
      indivWinCount D' ⟨1, by omega⟩ = (L : ℝ) := by
  let e₀₁ : Pair n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  let k₀ : Fin m := ⟨0, by omega⟩
  let D : IndivDataset n m L := fun _ _ ↦ (e₀₁, true)
  let D' : IndivDataset n m L := fun k _ ↦ if k = k₀ then (e₀₁, false) else (e₀₁, true)
  refine ⟨D, D', indivAdjacent_iff.mpr ⟨k₀, fun k hne ↦ by funext l; simp [D, D', hne]⟩,
    by simp [indivWinCount_def, D, drawWinIndicator_def, e₀₁],
    by simp [indivWinCount_def, D, drawWinIndicator_def, e₀₁], ?_, ?_⟩
  · rw [indivWinCount_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
      show ∑ l : Fin L, drawWinIndicator ⟨0, by omega⟩ (D' k₀ l) = 0 by
        simp [D', drawWinIndicator_def, e₀₁], zero_add,
      Finset.sum_congr rfl fun k hk ↦ show ∑ l : Fin L,
        drawWinIndicator ⟨0, by omega⟩ (D' k l) = (L : ℝ) by
          simp [D', (Finset.mem_erase.mp hk).1, drawWinIndicator_def, e₀₁],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
  · rw [indivWinCount_def, Finset.sum_eq_single k₀
      (fun k _ hne ↦ by simp [D', hne, drawWinIndicator_def, e₀₁])
      (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    simp [D', drawWinIndicator_def, e₀₁]

/-- **Counterexample A (Algorithm 3 noisy counts at literal `b = L / ε`)**: for all $n \ge 2$,
$m \ge 1$, $L \ge 1$, and $\varepsilon > 0$, adding i.i.d. $\mathrm{Laplace}(L / \varepsilon)$
noise to `indivWinCount` violates $(\varepsilon, 0)$-individual differential privacy. -/
theorem not_isRelDifferentiallyPrivate_indivNoisyCountLaw_literal {n m L : ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hε : 0 < ε) :
    ¬ IsRelDifferentiallyPrivate IndivAdjacent
      (indivNoisyCountLaw (n := n) (m := m) (L := L) ((L : ℝ) / ε)) ε 0 := by
  intro hDP
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  obtain ⟨D, D', hAdj, hD0, hD1, hD'0, hD'1⟩ :=
    exists_indivCounterexample_datasets (L := L) hn hm
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let b : ℝ := (L : ℝ) / ε; have hb : 0 < b := div_pos hL_pos hε
  let s : Fin n → Set ℝ := fun i ↦
    if i = i₀ then Set.Ioi ((m : ℝ) * (L : ℝ)) else if i = i₁ then Set.Iic (0 : ℝ) else Set.univ
  have hEm : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi fun i ↦ by
    dsimp [s]; split_ifs
    · exact measurableSet_Ioi
    · exact measurableSet_Iic
    · exact MeasurableSet.univ
  have heval : ∀ μ : Fin n → ℝ, (laplacePiMeasure μ b).real (Set.univ.pi s) =
      (laplaceMeasure (μ i₀) b).real (Set.Ioi ((m : ℝ) * (L : ℝ))) *
      (laplaceMeasure (μ i₁) b).real (Set.Iic (0 : ℝ)) := fun μ ↦ by
    rw [measureReal_def, laplacePiMeasure_pi, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩),
      Finset.prod_eq_one fun i hi ↦ by
        have _ := isProbabilityMeasure_laplaceMeasure hb (μ i)
        simp [s, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1],
      mul_one]
    simp [s, hi₀₁.symm, Measure.real]
  have hle := (((isRelDifferentiallyPrivate_iff _ _ _ _).mp hDP hAdj).approxIndistinguishableReal
    hEm).1
  rw [indivNoisyCountLaw_def, indivNoisyCountLaw_def, add_zero, heval, heval] at hle
  change (laplaceMeasure (indivWinCount D ⟨0, _⟩) b).real _ *
      (laplaceMeasure (indivWinCount D ⟨1, _⟩) b).real _ ≤
    Real.exp ε * ((laplaceMeasure (indivWinCount D' ⟨0, _⟩) b).real _ *
      (laplaceMeasure (indivWinCount D' ⟨1, _⟩) b).real _) at hle
  rw [hD0, hD1, hD'0, hD'1, measureReal_Ioi_laplaceMeasure hb le_rfl,
    measureReal_Iic_laplaceMeasure_of_le hb le_rfl,
    measureReal_Ioi_laplaceMeasure hb (by nlinarith : ((m : ℝ) - 1) * L ≤ m * L),
    measureReal_Iic_laplaceMeasure_of_le hb hL_pos.le,
    show -((m : ℝ) * (L : ℝ) - ((m : ℝ) - 1) * (L : ℝ)) / b = -ε by
      simp only [b]; field_simp [hL_pos.ne', hε.ne']; ring,
    show (0 - (L : ℝ)) / b = -ε by simp only [b]; field_simp [hL_pos.ne', hε.ne']; ring] at hle
  simp only [sub_self, zero_div, neg_zero, Real.exp_zero] at hle
  have hprod : Real.exp ε * (Real.exp (-ε) / 2 * (Real.exp (-ε) / 2)) = Real.exp (-ε) / 4 := by
    rw [show Real.exp ε * (Real.exp (-ε) / 2 * (Real.exp (-ε) / 2)) =
        (Real.exp ε * Real.exp (-ε)) * Real.exp (-ε) / 4 by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hprod] at hle
  linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.exp (-ε)), Real.log_exp (-ε)]

/-! #### Counterexample B: post-processed top-1 set at literal scale `b = L / ε` -/

private lemma topKSet_fin2_one_eq_singleton_one_iff (v : Fin 2 → ℝ) :
    topKSet v 1 = {1} ↔ v 0 < v 1 := by
  constructor
  · intro h
    have htop := (isTopKSet_iff v 1 (topKSet v 1)).mp (isTopKSet_topKSet v (by omega : 1 ≤ 2))
    rcases lt_or_eq_of_le (htop.2 1 (by simp [h]) 0 (by simp [h])) with hlt | heq
    · exact hlt
    · have h1 : ((Tuple.sortDesc v).symm 1).1 < 1 := (mem_topKSet_iff v 1 1).mp (by simp [h])
      have h0 : ¬ ((Tuple.sortDesc v).symm 0).1 < 1 :=
        mt (mem_topKSet_iff v 1 0).mpr (by simp [h])
      have hle : (Tuple.sortDesc v)⁻¹ 1 ≤ (Tuple.sortDesc v)⁻¹ 0 := by
        change ((Tuple.sortDesc v).symm 1).1 ≤ ((Tuple.sortDesc v).symm 0).1; omega
      exact absurd ((Tuple.isStable_iff_imp v (Tuple.sortDesc v)).mp
        (Tuple.eq_sortDesc_iff.mp (rfl : Tuple.sortDesc v = Tuple.sortDesc v)).2 heq.symm hle)
        (by decide)
  · intro hlt
    exact eq_of_isTopKSet_of_strict
      ((isTopKSet_iff _ _ _).mpr ⟨by simp, fun i hi j hj ↦ by
        fin_cases i <;> fin_cases j <;> simp at hi hj
        exact hlt.le⟩)
      (isTopKSet_topKSet v (by omega : 1 ≤ 2))
      (fun i hi j hj ↦ by fin_cases i <;> fin_cases j <;> simp at hi hj; exact hlt)

private lemma measureReal_lt_laplacePiMeasure_fin2 {b : ℝ} (hb : 0 < b) (μ : Fin 2 → ℝ)
    (hμ : μ 1 ≤ μ 0) :
    (laplacePiMeasure μ b).real {v : Fin 2 → ℝ | v 0 < v 1} =
      ((2 * b + (μ 0 - μ 1)) / (4 * b)) * Real.exp (-(μ 0 - μ 1) / b) := by
  set P₀ := laplaceMeasure (μ 0) b; set P₁ := laplaceMeasure (μ 1) b
  have _ := isProbabilityMeasure_laplaceMeasure hb (μ 0)
  have _ := isProbabilityMeasure_laplaceMeasure hb (μ 1)
  have hlt_m : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  let g : ℝ → ℝ := fun x ↦ laplacePDFReal (μ 0) b x * P₁.real (Set.Ioi x)
  have hstep1 : (laplacePiMeasure μ b).real {v : Fin 2 → ℝ | v 0 < v 1} = ∫ x, g x := by
    have hvec : (fun i : Fin 2 ↦ laplaceMeasure (μ i) b) = ![P₀, P₁] := by
      ext i; fin_cases i <;> rfl
    rw [measureReal_def, laplacePiMeasure_def, hvec,
      show {v : Fin 2 → ℝ | v 0 < v 1} = MeasurableEquiv.finTwoArrow ⁻¹' {p | p.1 < p.2} from rfl,
      (MeasureTheory.measurePreserving_finTwoArrow_vec P₀ P₁).measure_preimage
        hlt_m.nullMeasurableSet, Measure.prod_apply hlt_m]
    have hm : AEMeasurable (fun x : ℝ ↦ P₁ (Set.Ioi x)) P₀ :=
      (measurable_measure_prodMk_left hlt_m).aemeasurable
    have hfin : ∀ᵐ x ∂P₀, P₁ (Set.Ioi x) < ⊤ :=
      ae_of_all P₀ fun _ ↦ (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top P₁ _)
    rw [show (fun x ↦ P₁ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 < p.2})) = fun x ↦ P₁ (Set.Ioi x) from
      rfl, ← integral_toReal hm hfin]
    change ∫ x, P₁.real (Set.Ioi x) ∂P₀ = _
    rw [integral_laplaceMeasure_eq (μ 0) b (fun x ↦ P₁.real (Set.Ioi x))]
    simp only [smul_eq_mul, g]
  have hg_int : Integrable g :=
    (integrable_laplacePDFReal (b := b) (μ 0)).mono'
      ((measurable_laplacePDFReal (μ 0) b).mul
        (measurable_measure_prodMk_left hlt_m).ennreal_toReal).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        have hnn := laplacePDFReal_nonneg (μ 0) b x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn measureReal_nonneg)]
        exact mul_le_of_le_one_right hnn
          ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))
  have hsplit : ∫ x, g x = (∫ x in Set.Iic (μ 1), g x) + (∫ x in Set.Ioc (μ 1) (μ 0), g x) +
      (∫ x in Set.Ioi (μ 0), g x) := by
    have hdisj : Disjoint (Set.Ioc (μ 1) (μ 0)) (Set.Ioi (μ 0)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    rw [← intervalIntegral.integral_Iic_add_Ioi hg_int.integrableOn hg_int.integrableOn (b := μ 1),
      (Set.Ioc_union_Ioi_eq_Ioi hμ).symm,
      setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn, add_assoc]
  have hb0 : b ≠ 0 := hb.ne'
  have hI1 : ∫ x in Set.Iic (μ 1), g x = (3 / 8 : ℝ) * Real.exp (-(μ 0 - μ 1) / b) := by
    let c₁ := (2 * b)⁻¹ * Real.exp (-(μ 0 / b))
    let c₂ := (4 * b)⁻¹ * Real.exp (-((μ 0 + μ 1) / b))
    have hfun : ∀ x ∈ Set.Iic (μ 1),
        g x = c₁ * Real.exp (b⁻¹ * x) - c₂ * Real.exp ((2 * b⁻¹) * x) := fun x hx ↦ by
      have hP₁ : P₁.real (Set.Ioi x) = 1 - Real.exp ((x - μ 1) / b) / 2 := by
        rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
          measureReal_Iic_laplaceMeasure_of_le hb hx]
      have h1 : Real.exp (- -(x - μ 0) / b) = Real.exp (-(μ 0 / b)) * Real.exp (b⁻¹ * x) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
      have h2 : Real.exp (- -(x - μ 0) / b) * Real.exp ((x - μ 1) / b) =
          Real.exp (-((μ 0 + μ 1) / b)) * Real.exp ((2 * b⁻¹) * x) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
      dsimp only [g, c₁, c₂]
      rw [laplacePDFReal_of_pos hb, hP₁, abs_of_nonpos (sub_nonpos.mpr (hx.trans hμ))]
      calc (2 * b)⁻¹ * Real.exp (- -(x - μ 0) / b) * (1 - Real.exp ((x - μ 1) / b) / 2)
          = (2 * b)⁻¹ * Real.exp (- -(x - μ 0) / b) -
              (4 * b)⁻¹ * (Real.exp (- -(x - μ 0) / b) * Real.exp ((x - μ 1) / b)) := by ring
        _ = _ := by rw [h2, h1]; ring
    rw [setIntegral_congr_fun measurableSet_Iic hfun,
      integral_sub ((integrableOn_exp_mul_Iic (inv_pos.mpr hb) (μ 1)).const_mul c₁)
        ((integrableOn_exp_mul_Iic (mul_pos zero_lt_two (inv_pos.mpr hb)) (μ 1)).const_mul c₂),
      integral_const_mul, integral_const_mul, integral_exp_mul_Iic (inv_pos.mpr hb) (μ 1),
      integral_exp_mul_Iic (mul_pos zero_lt_two (inv_pos.mpr hb)) (μ 1)]
    dsimp only [c₁, c₂]
    have ha1 : Real.exp (-(μ 0 / b)) * Real.exp (b⁻¹ * μ 1) = Real.exp (-(μ 0 - μ 1) / b) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have ha2 : Real.exp (-((μ 0 + μ 1) / b)) * Real.exp ((2 * b⁻¹) * μ 1) =
        Real.exp (-(μ 0 - μ 1) / b) := by rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [← mul_div_assoc, mul_assoc ((2 * b)⁻¹), ha1,
      ← mul_div_assoc, mul_assoc ((4 * b)⁻¹), ha2]; field_simp; ring
  have hI2 : ∫ x in Set.Ioc (μ 1) (μ 0), g x =
      ((μ 0 - μ 1) / (4 * b)) * Real.exp (-(μ 0 - μ 1) / b) := by
    have hfun : ∀ x ∈ Set.Ioc (μ 1) (μ 0), g x = (4 * b)⁻¹ * Real.exp (-(μ 0 - μ 1) / b) :=
      fun x hx ↦ by
        dsimp only [g]
        rw [laplacePDFReal_of_pos hb, measureReal_Ioi_laplaceMeasure hb hx.1.le,
          abs_of_nonpos (sub_nonpos.mpr hx.2), ← mul_div_assoc, mul_assoc ((2 * b)⁻¹),
          ← Real.exp_add, show - -(x - μ 0) / b + -(x - μ 1) / b = -(μ 0 - μ 1) / b by
            field_simp; ring]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hfun, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hμ)]; ring
  have hI3 : ∫ x in Set.Ioi (μ 0), g x = (1 / 8 : ℝ) * Real.exp (-(μ 0 - μ 1) / b) := by
    let c₃ := (4 * b)⁻¹ * Real.exp ((μ 0 + μ 1) / b)
    have hfun : ∀ x ∈ Set.Ioi (μ 0), g x = c₃ * Real.exp ((-2 * b⁻¹) * x) := fun x hx ↦ by
      dsimp only [g, c₃]
      rw [laplacePDFReal_of_pos hb, measureReal_Ioi_laplaceMeasure hb (hμ.trans hx.le),
        abs_of_nonneg (sub_nonneg.mpr hx.le), ← mul_div_assoc, mul_assoc ((2 * b)⁻¹),
        ← Real.exp_add, show -(x - μ 0) / b + -(x - μ 1) / b = (μ 0 + μ 1) / b + (-2 * b⁻¹) * x by
          field_simp; ring, Real.exp_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
      integral_exp_mul_Ioi (mul_neg_of_neg_of_pos (by norm_num) (inv_pos.mpr hb)) (μ 0)]
    dsimp only [c₃]
    have ha3 : Real.exp ((μ 0 + μ 1) / b) * Real.exp ((-2 * b⁻¹) * μ 0) =
        Real.exp (-(μ 0 - μ 1) / b) := by rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [← mul_div_assoc, mul_neg, mul_assoc ((4 * b)⁻¹), ha3]; field_simp; ring
  rw [hstep1, hsplit, hI1, hI2, hI3]; field_simp; ring

/-- **Counterexample B (Algorithm 3 post-processed top-$1$ set at literal `b = L / ε`)**: for
$n = 2$ items and every $m \ge 2$, $L \ge 1$, and $\varepsilon > 0$, even the post-processed
top-$1$ output `indivNoisyTopKLaw (L / ε) 1` violates $(\varepsilon, 0)$-individual differential
privacy. -/
theorem not_isRelDifferentiallyPrivate_indivNoisyTopKLaw_literal {m L : ℕ} {ε : ℝ}
    (hm : 2 ≤ m) (hL : 1 ≤ L) (hε : 0 < ε) :
    ¬ IsRelDifferentiallyPrivate IndivAdjacent
      (indivNoisyTopKLaw (n := 2) (m := m) (L := L) ((L : ℝ) / ε) 1) ε 0 := by
  intro hDP
  obtain ⟨D, D', hAdj, hD0, hD1, hD'0, hD'1⟩ :=
    exists_indivCounterexample_datasets (n := 2) (L := L) le_rfl (by omega : 1 ≤ m)
  change indivWinCount D 0 = _ at hD0; change indivWinCount D 1 = _ at hD1
  change indivWinCount D' 0 = _ at hD'0; change indivWinCount D' 1 = _ at hD'1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let b : ℝ := (L : ℝ) / ε; have hb : 0 < b := div_pos hL_pos hε
  let A : Set (Finset (Fin 2)) := {({1} : Finset (Fin 2))}
  have hAm : MeasurableSet A := MeasurableSet.singleton _
  have hpre : (fun v : Fin 2 → ℝ ↦ topKSet v 1) ⁻¹' A = {v : Fin 2 → ℝ | v 0 < v 1} := by
    ext v; exact topKSet_fin2_one_eq_singleton_one_iff v
  have hle := (((isRelDifferentiallyPrivate_iff _ _ _ _).mp hDP hAdj).approxIndistinguishableReal
    hAm).2
  rw [indivNoisyTopKLaw_def, indivNoisyTopKLaw_def,
    map_measureReal_apply (measurable_topKSet 2 1) hAm,
    map_measureReal_apply (measurable_topKSet 2 1) hAm,
    hpre, indivNoisyCountLaw_def, indivNoisyCountLaw_def, add_zero] at hle
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hμ : indivWinCount D 1 ≤ indivWinCount D 0 := by rw [hD0, hD1]; positivity
  have hμ' : indivWinCount D' 1 ≤ indivWinCount D' 0 := by rw [hD'0, hD'1]; nlinarith
  rw [measureReal_lt_laplacePiMeasure_fin2 hb _ hμ',
    measureReal_lt_laplacePiMeasure_fin2 hb _ hμ, hD0, hD1, hD'0, hD'1,
    show Real.exp (-(((m : ℝ) - 1) * (L : ℝ) - (L : ℝ)) / b) =
      Real.exp (2 * ε) * Real.exp (-((m : ℝ) * (L : ℝ) - 0) / b) by
        rw [← Real.exp_add]; congr 1; simp only [b]; field_simp [hL_pos.ne', hε.ne']; ring] at hle
  have hlin : (2 * b + ((m : ℝ) - 2) * (L : ℝ)) * Real.exp ε * Real.exp ε ≤
      (2 * b + (m : ℝ) * (L : ℝ)) * Real.exp ε := by
    refine le_of_mul_le_mul_right ?_ (by positivity :
      0 < Real.exp (-((m : ℝ) * (L : ℝ) - 0) / b) / (4 * b))
    have h2ε : Real.exp ε * Real.exp ε = Real.exp (2 * ε) := by rw [← Real.exp_add]; ring_nf
    calc _ = (2 * b + (((m : ℝ) - 1) * (L : ℝ) - (L : ℝ))) / (4 * b) *
          (Real.exp (2 * ε) * Real.exp (-((m : ℝ) * (L : ℝ) - 0) / b)) := by
            rw [← h2ε]; ring
      _ ≤ Real.exp ε * ((2 * b + ((m : ℝ) * (L : ℝ) - 0)) / (4 * b) *
          Real.exp (-((m : ℝ) * (L : ℝ) - 0) / b)) := hle
      _ = _ := by ring
  have hstep := le_of_mul_le_mul_right hlin (Real.exp_pos ε)
  have hstrict : (2 * b + ((m : ℝ) - 2) * (L : ℝ)) * (1 + ε) <
      (2 * b + ((m : ℝ) - 2) * (L : ℝ)) * Real.exp ε :=
    mul_lt_mul_of_pos_left (by linarith [Real.add_one_lt_exp hε.ne']) (by nlinarith)
  have hbε : 2 * b * ε = 2 * (L : ℝ) := by simp only [b]; field_simp [hε.ne']
  nlinarith [hstep, hstrict, hbε, show (0 : ℝ) ≤ ((m : ℝ) - 2) * (L : ℝ) * ε by nlinarith]

end Papers.arxiv_2507_09388
