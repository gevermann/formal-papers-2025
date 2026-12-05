module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388v1,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.InformationTheory.DifferentialPrivacy.RelPrivacy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_09388.Likelihood

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Moments.Bernstein

/-!
# Entry-Wise Score Attack and Soundness Bound (Proposition 2.3)

Formalizes the corrected entry-wise score-attack statistic `scoreAttack`, the gradient identity
(eq. (6.3)), the literal-formula sign flip (`literalScoreAttack`), Proposition 2.3
(`prop_ranking_attack_soundness`) under Section 2.1's `EdgeSwapAdj` (via the parameterized bound
`sum_integral_scoreAttack_le_of_edgeSwapAdj_param`), the `EdgeAdjacent` variant
(`sum_integral_scoreAttack_le_of_edgeAdjacent`), and the unbounded-mechanism counterexample
for *Optimal Differentially Private Ranking from Pairwise Comparisons* (`arXiv:2507.09388v1`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2507_09388

/-! ### Section 1: Score-attack statistic, gradient identity, and literal-formula sign flip -/

/-- Corrected entry-wise score-attack statistic
$\mathcal{A}^{(k)}(v, Y_e) = -(v_k - \theta_k) \cdot (\nabla \mathcal{L}_e(\theta))_k$. -/
noncomputable def scoreAttack {n : ℕ} (F : ℝ → ℝ) (θ v : EuclideanSpace ℝ (Fin n))
    (Y : EdgeDataset n) (k : Fin n) (e : Pair n) : ℝ :=
  -(v k - θ k) * edgeTermScore F (Y e) e θ * pairDiffVec e k

lemma scoreAttack_def {n : ℕ} (F : ℝ → ℝ) (θ v : EuclideanSpace ℝ (Fin n))
    (Y : EdgeDataset n) (k : Fin n) (e : Pair n) :
    scoreAttack F θ v Y k e = -(v k - θ k) * edgeTermScore F (Y e) e θ * pairDiffVec e k := by
  rfl

lemma scoreAttack_eq_zero_of_unobserved {n : ℕ} (F : ℝ → ℝ) (θ v : EuclideanSpace ℝ (Fin n))
    (Y : EdgeDataset n) (k : Fin n) {e : Pair n} (he : Y e = .unobserved) :
    scoreAttack F θ v Y k e = 0 := by simp [scoreAttack_def, edgeTermScore_def, he]

lemma scoreAttack_eq_zero_of_not_incident {n : ℕ} (F : ℝ → ℝ) (θ v : EuclideanSpace ℝ (Fin n))
    (Y : EdgeDataset n) (k : Fin n) {e : Pair n} (h1 : e.fst ≠ k) (h2 : e.snd ≠ k) :
    scoreAttack F θ v Y k e = 0 := by
  rw [scoreAttack_def, pairDiffVec_apply]
  simp only [h1.symm, h2.symm, ↓reduceIte, sub_self, mul_zero]

/-- Piecewise formula for `scoreAttack` when `e` is observed and `e.fst = k`. -/
lemma scoreAttack_of_fst_eq {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (θ v : EuclideanSpace ℝ (Fin n)) (Y : EdgeDataset n) (k : Fin n) {e : Pair n}
    (hobs : Y e ≠ .unobserved) (hk : e.fst = k) :
    scoreAttack F θ v Y k e =
      (v k - θ k) * ((if Y e = .firstWins then (1 : ℝ) else 0) - F (θ e.fst - θ e.snd)) *
        (deriv F (θ e.fst - θ e.snd) /
          (F (θ e.fst - θ e.snd) * (1 - F (θ e.fst - θ e.snd)))) := by
  rw [scoreAttack_def, pairDiffVec_apply, edgeTermScore_def]
  simp only [hk, ↓reduceIte, hk ▸ e.ne, sub_zero, mul_one]
  cases hYe : Y e with
  | unobserved => exact absurd hYe hobs
  | firstWins => rw [deriv_pairLoss hF true]; simp only [↓reduceIte]; ring
  | secondWins =>
    rw [deriv_pairLoss hF false]; simp only [Bool.false_eq_true, reduceCtorEq, ↓reduceIte]; ring

/-- Piecewise formula for `scoreAttack` when `e` is observed and `e.snd = k`. -/
lemma scoreAttack_of_snd_eq {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (θ v : EuclideanSpace ℝ (Fin n)) (Y : EdgeDataset n) (k : Fin n) {e : Pair n}
    (hobs : Y e ≠ .unobserved) (hk : e.snd = k) :
    scoreAttack F θ v Y k e =
      (v k - θ k) * ((if Y e = .secondWins then (1 : ℝ) else 0) - F (θ e.snd - θ e.fst)) *
        (deriv F (θ e.snd - θ e.fst) /
          (F (θ e.snd - θ e.fst) * (1 - F (θ e.snd - θ e.fst)))) := by
  rw [scoreAttack_def, pairDiffVec_apply, edgeTermScore_def,
    show F (θ e.snd - θ e.fst) = 1 - F (θ e.fst - θ e.snd) by
      simpa [neg_sub] using hF.symm (θ e.snd - θ e.fst),
    show deriv F (θ e.snd - θ e.fst) = deriv F (θ e.fst - θ e.snd) by
      simpa [neg_sub] using hF.deriv_neg (θ e.fst - θ e.snd)]
  simp only [hk, ↓reduceIte, hk ▸ e.ne.symm, zero_sub]
  rw [show (1 - F (θ e.fst - θ k)) * (1 - (1 - F (θ e.fst - θ k))) =
      F (θ e.fst - θ k) * (1 - F (θ e.fst - θ k)) by ring]
  cases hYe : Y e with
  | unobserved => exact absurd hYe hobs
  | firstWins => rw [deriv_pairLoss hF true]; simp only [reduceCtorEq, ↓reduceIte]; ring
  | secondWins => rw [deriv_pairLoss hF false]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- Score identity (`6_Proofs_Edge_Privacy.tex`, eq. (6.3)):
$\sum_e \mathcal{A}^{(k)}(v, Y_e) = -(v_k - \theta_k) (\nabla \mathcal{L}(\theta))_k$. -/
theorem sum_scoreAttack_eq_neg_mul_gradient {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (θ v : EuclideanSpace ℝ (Fin n)) (Y : EdgeDataset n) (k : Fin n) :
    ∑ e : Pair n, scoreAttack F θ v Y k e = -(v k - θ k) * gradient (edgeNegLogLik F Y) θ k := by
  rw [gradient_edgeNegLogLik hF Y θ, show (∑ e : Pair n, edgeTermScore F (Y e) e θ •
      pairDiffVec e) k = ∑ e : Pair n, edgeTermScore F (Y e) e θ * pairDiffVec e k by
        simp [smul_eq_mul], Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by simp only [scoreAttack_def]; ring

/-- Literal entry-wise score-attack display from `2_Edge_Privacy.tex:137-141`, which writes
`y_{ik} - F_{ik}(θ)` without reversing orientation when `j = k`. -/
noncomputable def literalScoreAttack {n : ℕ} (F : ℝ → ℝ) (θ v : EuclideanSpace ℝ (Fin n))
    (Y : EdgeDataset n) (k : Fin n) (e : Pair n) : ℝ :=
  if Y e ≠ .unobserved ∧ (e.fst = k ∨ e.snd = k) then
    (v k - θ k) * ((if Y e = .firstWins then (1 : ℝ) else 0) - F (θ e.fst - θ e.snd)) *
      (deriv F (θ e.fst - θ e.snd) / (F (θ e.fst - θ e.snd) * (1 - F (θ e.fst - θ e.snd))))
  else 0

lemma literalScoreAttack_def {n : ℕ} (F : ℝ → ℝ) (θ v : EuclideanSpace ℝ (Fin n))
    (Y : EdgeDataset n) (k : Fin n) (e : Pair n) :
    literalScoreAttack F θ v Y k e =
      if Y e ≠ .unobserved ∧ (e.fst = k ∨ e.snd = k) then
        (v k - θ k) * ((if Y e = .firstWins then (1 : ℝ) else 0) - F (θ e.fst - θ e.snd)) *
          (deriv F (θ e.fst - θ e.snd) / (F (θ e.fst - θ e.snd) * (1 - F (θ e.fst - θ e.snd))))
      else 0 := by rfl

/-- When `e.snd = k`, `literalScoreAttack` is the negation of `scoreAttack`. -/
lemma literalScoreAttack_eq_neg_scoreAttack_of_snd_eq {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (θ v : EuclideanSpace ℝ (Fin n)) (Y : EdgeDataset n) (k : Fin n)
    {e : Pair n} (hk : e.snd = k) :
    literalScoreAttack F θ v Y k e = -scoreAttack F θ v Y k e := by
  by_cases hobs : Y e = .unobserved
  · simp [literalScoreAttack_def, scoreAttack_eq_zero_of_unobserved, hobs]
  · rw [literalScoreAttack_def, scoreAttack_of_snd_eq hF θ v Y k hobs hk,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hobs, Or.inr hk⟩ h,
      show F (θ e.snd - θ e.fst) = 1 - F (θ e.fst - θ e.snd) by
        simpa [neg_sub] using hF.symm (θ e.snd - θ e.fst),
      show deriv F (θ e.snd - θ e.fst) = deriv F (θ e.fst - θ e.snd) by
        simpa [neg_sub] using hF.deriv_neg (θ e.fst - θ e.snd),
      show (1 - F (θ e.fst - θ e.snd)) * (1 - (1 - F (θ e.fst - θ e.snd))) =
        F (θ e.fst - θ e.snd) * (1 - F (θ e.fst - θ e.snd)) by ring]
    cases hYe : Y e with
    | unobserved => exact absurd hYe hobs
    | firstWins | secondWins => simp only [↓reduceIte, reduceCtorEq]; ring

/-- At `k = ⟨n - 1, _⟩`, every incident pair has `e.snd = k`, so the literal display sum negates
the corrected score-attack sum. -/
theorem sum_literalScoreAttack_last_eq_neg {n : ℕ} (hn : 2 ≤ n) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (θ v : EuclideanSpace ℝ (Fin n)) (Y : EdgeDataset n) :
    ∑ e : Pair n, literalScoreAttack F θ v Y ⟨n - 1, by omega⟩ e =
      -(∑ e : Pair n, scoreAttack F θ v Y ⟨n - 1, by omega⟩ e) := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hfst : e.fst ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have hlt : e.fst.1 < e.snd.1 := e.lt; have hv : e.fst.1 = n - 1 := congrArg Fin.val h; omega
  by_cases hsnd : e.snd = ⟨n - 1, by omega⟩
  · exact literalScoreAttack_eq_neg_scoreAttack_of_snd_eq hF θ v Y _ hsnd
  · rw [literalScoreAttack_def, scoreAttack_eq_zero_of_not_incident F θ v Y _ hfst hsnd, neg_zero]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ h'.2.elim hfst hsnd)

/-! ### Section 2: Proposition 2.3 (attack soundness) and unbounded-mechanism counterexample -/

lemma deriv_logisticLink_zero : deriv logisticLink 0 = 1 / 4 :=
  ((((hasDerivAt_const 0 (1 : ℝ)).add ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0))).inv
    (by norm_num)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp [logisticLink_def])).congr_deriv (by norm_num) |>.deriv

lemma edgeObs_univ :
    (Finset.univ : Finset EdgeObs) = {.unobserved, .firstWins, .secondWins} := by
  ext o; cases o <;> simp

lemma edgePairLaw_real_singleton {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (edgePairLaw p r).real {.unobserved} = 1 - p ∧
    (edgePairLaw p r).real {.firstWins} = p * r ∧
    (edgePairLaw p r).real {.secondWins} = p * (1 - r) :=
  ⟨by simp [edgePairLaw_def, Measure.real, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)],
   by simp [edgePairLaw_def, Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ p * r)],
   by simp [edgePairLaw_def, Measure.real, ENNReal.toReal_ofReal (by nlinarith : 0 ≤ p * (1 - r))]⟩

lemma edgeDataMeasure_real_singleton {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ) (Y : EdgeDataset n) :
    (edgeDataMeasure p ρ).real {Y} =
      ∏ e : Pair n, (edgePairLaw p (ρ e.fst e.snd)).real {Y e} := by
  have _ := fun e : Pair n ↦
    isProbabilityMeasure_edgePairLaw hp0 hp1 (hρ.nonneg e.fst e.snd) (hρ.le_one e.fst e.snd)
  rw [edgeDataMeasure_def, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]; rfl

private lemma edgeDataMeasure_swap_sum {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ) (e : Pair n)
    (g : EdgeDataset n → EdgeObs → ℝ) :
    ∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
      (edgeDataMeasure p ρ).real {Y} * (edgePairLaw p (ρ e.fst e.snd)).real {y'} *
        g (Function.update Y e y') (Y e) =
    ∑ Z : EdgeDataset n, (edgeDataMeasure p ρ).real {Z} *
      ∑ o : EdgeObs, (edgePairLaw p (ρ e.fst e.snd)).real {o} * g Z o := by
  set P := edgeDataMeasure p ρ; set μe := edgePairLaw p (ρ e.fst e.snd)
  have hswap : ∀ Y y',
      P.real {Y} * μe.real {y'} = P.real {Function.update Y e y'} * μe.real {Y e} := fun Y y' ↦ by
    rw [edgeDataMeasure_real_singleton hp0 hp1 hρ Y,
      edgeDataMeasure_real_singleton hp0 hp1 hρ (Function.update Y e y'),
      ← Finset.mul_prod_erase univ _ (Finset.mem_univ e),
      ← Finset.mul_prod_erase univ _ (Finset.mem_univ e), Function.update_self,
      show ∏ e' ∈ univ.erase e, (edgePairLaw p (ρ e'.fst e'.snd)).real
          {Function.update Y e y' e'} =
        ∏ e' ∈ univ.erase e, (edgePairLaw p (ρ e'.fst e'.snd)).real {Y e'} from
        Finset.prod_congr rfl fun e' he' ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp he').1]]
    ring
  let σ : EdgeDataset n × EdgeObs ≃ EdgeDataset n × EdgeObs :=
    ⟨fun x ↦ (Function.update x.1 e x.2, x.1 e), fun x ↦ (Function.update x.1 e x.2, x.1 e),
      fun ⟨Y, _⟩ ↦ Prod.ext (by ext e'; by_cases h : e' = e <;> simp [h]) (by simp),
      fun ⟨Z, _⟩ ↦ Prod.ext (by ext e'; by_cases h : e' = e <;> simp [h]) (by simp)⟩
  calc ∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
        P.real {Y} * μe.real {y'} * g (Function.update Y e y') (Y e)
      = ∑ x : EdgeDataset n × EdgeObs,
          P.real {(σ x).1} * μe.real {(σ x).2} * g (σ x).1 (σ x).2 := by
        rw [← Fintype.sum_prod_type']; exact Finset.sum_congr rfl fun x _ ↦
          congrArg (· * g _ _) (hswap x.1 x.2)
    _ = ∑ y : EdgeDataset n × EdgeObs, P.real {y.1} * μe.real {y.2} * g y.1 y.2 :=
        Fintype.sum_equiv σ _ (fun y ↦ P.real {y.1} * μe.real {y.2} * g y.1 y.2) fun _ ↦ rfl
    _ = ∑ Z : EdgeDataset n, P.real {Z} * ∑ o : EdgeObs, μe.real {o} * g Z o := by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun Z _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma edgePairLaw_score_mean {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ p : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (θ : EuclideanSpace ℝ (Fin n)) (e : Pair n) :
    ∑ o : EdgeObs, (edgePairLaw p (F (θ e.fst - θ e.snd))).real {o} *
      edgeTermScore F o e θ = 0 := by
  have hs := edgePairLaw_real_singleton hp0 hp1
    (hF.range_open (θ e.fst - θ e.snd)).1.le (hF.range_open (θ e.fst - θ e.snd)).2.le
  rw [edgeObs_univ]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, hs.1, hs.2.1, hs.2.2, edgeTermScore_def,
    deriv_pairLoss hF, ↓reduceIte, Bool.false_eq_true]; ring

private lemma abs_pairDiffVec_le_one {n : ℕ} (e : Pair n) (k : Fin n) : |pairDiffVec e k| ≤ 1 := by
  rw [pairDiffVec_apply]; have hne : e.fst ≠ e.snd := e.ne
  by_cases h1 : k = e.fst
  · rw [h1]; simp only [↓reduceIte, hne, sub_zero, abs_one, le_refl]
  · by_cases h2 : k = e.snd
    · rw [h2]; simp only [hne.symm, ↓reduceIte, zero_sub, abs_neg, abs_one, le_refl]
    · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero, zero_le_one]

lemma sum_incident_pairs_card {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun e : Pair n ↦ e.fst = k ∨ e.snd = k).card = n - 1 := by
  have hbij : (Finset.univ.filter fun e : Pair n ↦ e.fst = k ∨ e.snd = k).card =
      (Finset.univ.erase k).card := by
    refine Finset.card_bij (fun e _ ↦ if e.fst = k then e.snd else e.fst)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun j hj ↦ ?_)
    · rcases (Finset.mem_filter.mp he).2 with h1 | h2
      · simp only [h1, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
        exact h1 ▸ e.ne.symm
      · have h1 : e.fst ≠ k := h2 ▸ e.ne
        simp only [h1, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]; exact h1
    · rcases (Finset.mem_filter.mp he₁).2 with h1 | h1 <;>
        rcases (Finset.mem_filter.mp he₂).2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at heq
        exact Subtype.ext (Prod.ext (by rw [← Pair.fst_def, ← Pair.fst_def, h1, h2])
          (by rw [← Pair.snd_def, ← Pair.snd_def]; exact heq))
      · have h2' : e₂.fst ≠ k := h2 ▸ e₂.ne; simp only [h1, h2', ↓reduceIte] at heq
        exact absurd (lt_trans (h1 ▸ e₁.lt) (h2 ▸ heq ▸ e₂.lt)) (lt_irrefl _)
      · have h1' : e₁.fst ≠ k := h1 ▸ e₁.ne; simp only [h1', h2, ↓reduceIte] at heq
        exact absurd (lt_trans (h2 ▸ e₂.lt) (h1 ▸ heq.symm ▸ e₁.lt)) (lt_irrefl _)
      · have h1' : e₁.fst ≠ k := h1 ▸ e₁.ne; have h2' : e₂.fst ≠ k := h2 ▸ e₂.ne
        simp only [h1', h2', ↓reduceIte] at heq
        exact Subtype.ext (Prod.ext (by rw [← Pair.fst_def, ← Pair.fst_def]; exact heq)
          (by rw [← Pair.snd_def, ← Pair.snd_def, h1, h2]))
    · rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
      · exact ⟨⟨(j, k), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simp)⟩,
          by simp [Pair.fst_def, ne_of_lt hlt]⟩
      · exact ⟨⟨(k, j), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by simp)⟩,
          by simp [Pair.fst_def, Pair.snd_def]⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]

/-- Layer-cake expectation transfer under $(\varepsilon, \delta)$-indistinguishability. -/
private lemma integral_le_of_isApproxIndistinguishable {α : Type*} [MeasurableSpace α]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ T : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ) (hT : 0 ≤ T)
    (hPQ : IsApproxIndistinguishable ε δ P Q) {f : α → ℝ} (hf : Measurable f)
    (hP_bdd : ∀ᵐ v ∂P, |f v| ≤ T) (hQ_bdd : ∀ᵐ v ∂Q, |f v| ≤ T) :
    ∫ v, f v ∂P ≤ ∫ v, f v ∂Q + 2 * ε * (∫ v, |f v| ∂Q) + 2 * δ * T := by
  have hexp : Real.exp ε ≤ 1 + 2 * ε := by
    have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (sub_nonneg.mpr hε1) hε0
      (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
    nlinarith [Real.exp_one_lt_d9]
  have hInt : ∀ (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ),
      Measurable g → (∀ v, 0 ≤ g v) → (∀ᵐ v ∂μ, g v ≤ T) → Integrable g μ := fun μ _ g hg h0 h ↦
    Integrable.of_bound hg.aestronglyMeasurable T <|
      h.mono fun v hv ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (h0 v)]
  have hup : ∀ (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (g : α → ℝ),
      Measurable g → (∀ v, 0 ≤ g v) → (∀ᵐ v ∂μ, g v ≤ T) → (∀ᵐ v ∂ν, g v ≤ T) →
      (∀ s, MeasurableSet s → μ.real s ≤ Real.exp ε * ν.real s + δ) →
      ∫ v, g v ∂μ ≤ Real.exp ε * (∫ v, g v ∂ν) + δ * T := fun μ ν _ _ g hg h0 hbμ hbν hrel ↦ by
    have htail : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ],
        IntegrableOn (fun t : ℝ ↦ ρ.real {v | t ≤ g v}) (Ioc 0 T) volume := fun ρ _ ↦ by
      have _ : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top⟩
      exact Integrable.of_bound (show Antitone fun t : ℝ ↦ ρ.real {v | t ≤ g v} from fun _ _ h ↦
        measureReal_mono fun _ hv ↦ h.trans hv).measurable.aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    have hδi : IntegrableOn (fun _ : ℝ ↦ δ) (Ioc 0 T) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    rw [(hInt μ g hg h0 hbμ).integral_eq_integral_Ioc_meas_le (ae_of_all _ h0) hbμ,
      (hInt ν g hg h0 hbν).integral_eq_integral_Ioc_meas_le (ae_of_all _ h0) hbν]
    refine (setIntegral_mono_on (htail μ) (((htail ν).const_mul (Real.exp ε)).add hδi)
      measurableSet_Ioc fun t _ ↦ hrel _ (measurableSet_le measurable_const hg)).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add ((htail ν).const_mul _) hδi, integral_const_mul, setIntegral_const,
      smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT, mul_comm T δ]
  let fp : α → ℝ := fun v ↦ max (f v) 0; let fm : α → ℝ := fun v ↦ max (-f v) 0
  have hfp_m : Measurable fp := hf.max measurable_const
  have hfm_m : Measurable fm := hf.neg.max measurable_const
  have hfpP : ∀ᵐ v ∂P, fp v ≤ T := hP_bdd.mono fun _ h ↦ max_le ((le_abs_self _).trans h) hT
  have hfmP : ∀ᵐ v ∂P, fm v ≤ T := hP_bdd.mono fun _ h ↦ max_le ((neg_le_abs _).trans h) hT
  have hfpQ : ∀ᵐ v ∂Q, fp v ≤ T := hQ_bdd.mono fun _ h ↦ max_le ((le_abs_self _).trans h) hT
  have hfmQ : ∀ᵐ v ∂Q, fm v ≤ T := hQ_bdd.mono fun _ h ↦ max_le ((neg_le_abs _).trans h) hT
  have hpos := hup P Q fp hfp_m (fun _ ↦ le_max_right _ _) hfpP hfpQ
    (fun _ hs ↦ (hPQ.approxIndistinguishableReal hs).1)
  have hneg1 := mul_le_mul_of_nonneg_left (hup Q P fm hfm_m (fun _ ↦ le_max_right _ _) hfmQ hfmP
    (fun _ hs ↦ (hPQ.approxIndistinguishableReal hs).2)) (Real.exp_pos (-ε)).le
  have hc : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : 1 - 2 * ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have h4 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε0)
  have hdec : (fun v ↦ |f v|) = (fun v ↦ fp v + fm v) ∧ f = (fun v ↦ fp v - fm v) :=
    ⟨funext fun v ↦ by rcases le_total 0 (f v) with h | h <;>
        simp [fp, fm, abs_of_nonneg, abs_of_nonpos, h],
     funext fun v ↦ by rcases le_total 0 (f v) with h | h <;> simp [fp, fm, h]⟩
  rw [hdec.1, hdec.2, integral_sub (hInt P fp hfp_m (fun _ ↦ le_max_right _ _) hfpP)
      (hInt P fm hfm_m (fun _ ↦ le_max_right _ _) hfmP),
    integral_sub (hInt Q fp hfp_m (fun _ ↦ le_max_right _ _) hfpQ)
      (hInt Q fm hfm_m (fun _ ↦ le_max_right _ _) hfmQ),
    integral_add (hInt Q fp hfp_m (fun _ ↦ le_max_right _ _) hfpQ)
      (hInt Q fm hfm_m (fun _ ↦ le_max_right _ _) hfmQ)]
  nlinarith [mul_nonneg hδ0 hT, integral_nonneg (μ := Q) (f := fp) fun _ ↦ le_max_right _ _,
    integral_nonneg (μ := Q) (f := fm) fun _ ↦ le_max_right _ _,
    show Real.exp (-ε) * (Real.exp ε * (∫ v, fm v ∂P) + δ * T) =
      (∫ v, fm v ∂P) + Real.exp (-ε) * (δ * T) by linear_combination (∫ v, fm v ∂P) * hc]

private lemma sum_edgePairLaw_avg {n : ℕ} {P : Measure (EdgeDataset n)} {μe : Measure EdgeObs}
    [IsProbabilityMeasure μe] (f : EdgeDataset n → ℝ) :
    ∑ Y : EdgeDataset n, ∑ y' : EdgeObs, P.real {Y} * μe.real {y'} * f Y =
      ∑ Y : EdgeDataset n, P.real {Y} * f Y :=
  Finset.sum_congr rfl fun Y _ ↦ by
    rw [show ∑ y' : EdgeObs, P.real {Y} * μe.real {y'} * f Y =
        P.real {Y} * (∑ y' : EdgeObs, μe.real {y'}) * f Y by rw [Finset.mul_sum, Finset.sum_mul],
      sum_probReal_singleton μe, mul_one]

/-- Sharp `EdgeAdjacent` score-attack soundness bound (all `n ≥ 2`, `0 ≤ p ≤ 1`). -/
theorem sum_integral_scoreAttack_le_of_edgeAdjacent {n : ℕ} (hn : 2 ≤ n)
    {F : ℝ → ℝ} {κ₁ κ₂ p ε δ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ UncenteredParamBall n)
    {M : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n))}
    (hM_prob : ∀ Y, IsProbabilityMeasure (M Y))
    (hM_dp : IsRelDifferentiallyPrivate EdgeAdjacent M ε δ)
    (hM_bdd : ∀ Y, ∀ᵐ v ∂M Y, ∀ i, |v i| ≤ 1) (k : Fin n) :
    let P := edgeDataMeasure p (parametricProbMatrix F θ)
    ∑ e : Pair n, ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂P ≤
      2 * κ₁ * (n : ℝ) * p * ε * (∫ Y, (∫ v, |v k - θ k| ∂M Y) ∂P) +
        4 * κ₁ * ((n : ℝ) - 1) * δ := by
  intro P; have hρ := isPairwiseProbMatrix_parametric hF θ
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_edgeDataMeasure hp0 hp1 hρ
  have hpair : ∀ e : Pair n, ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂P ≤
      2 * ε * κ₁ * p * (∫ Y, (∫ v, |v k - θ k| ∂M Y) ∂P) + 4 * κ₁ * δ := fun e ↦ by
    set q := F (θ e.fst - θ e.snd); set μe := edgePairLaw p q
    have hq := hF.range_open (θ e.fst - θ e.snd)
    have _ : IsProbabilityMeasure μe := isProbabilityMeasure_edgePairLaw hp0 hp1 hq.1.le hq.2.le
    set sc : EdgeObs → ℝ := fun o ↦ -edgeTermScore F o e θ * pairDiffVec e k
    have hsc_bd : ∀ o, |sc o| ≤ κ₁ := fun o ↦ by
      rw [show |sc o| = |edgeTermScore F o e θ| * |pairDiffVec e k| by simp [sc]]
      exact (mul_le_mul (abs_edgeTermScore_le hF o e θ) (abs_pairDiffVec_le_one e k)
        (abs_nonneg _) hF.κ₁_pos.le).trans_eq (mul_one _)
    have hsc_mean : ∑ o : EdgeObs, μe.real {o} * sc o = 0 := by
      rw [show ∑ o : EdgeObs, μe.real {o} * sc o =
          (-pairDiffVec e k) * ∑ o : EdgeObs, μe.real {o} * edgeTermScore F o e θ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [sc]; ring,
        edgePairLaw_score_mean hF hp0 hp1 θ e, mul_zero]
    have hsc_abs : ∑ o : EdgeObs, μe.real {o} * |sc o| ≤ κ₁ * p := by
      have hs := edgePairLaw_real_singleton hp0 hp1 hq.1.le hq.2.le
      have h0 : sc .unobserved = 0 := by simp [sc, edgeTermScore_def]
      rw [edgeObs_univ]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
        not_false_eq_true, Finset.sum_singleton, μe, q, hs.1, hs.2.1, hs.2.2, h0, abs_zero,
        mul_zero, zero_add]
      nlinarith [hsc_bd .firstWins, hsc_bd .secondWins, mul_nonneg hp0 hq.1.le,
        mul_nonneg hp0 (sub_nonneg.mpr hq.2.le)]
    have hstep : ∀ Y y', ∫ v, scoreAttack F θ v Y k e ∂M Y ≤
        ∫ v, (v k - θ k) * sc (Y e) ∂M (Function.update Y e y') +
        2 * ε * (∫ v, |(v k - θ k) * sc (Y e)| ∂M (Function.update Y e y')) + 4 * κ₁ * δ := by
      intro Y y'; have _ := hM_prob Y; have _ := hM_prob (Function.update Y e y')
      have hadj : EdgeAdjacent Y (Function.update Y e y') := edgeAdjacent_iff.mpr <| Or.inl <|
        edgePairAdj_iff.mpr ⟨e, fun e' he' ↦ (Function.update_of_ne he' _ _).symm⟩
      have hm : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ (v k - θ k) * sc (Y e)) :=
        (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).sub continuous_const).mul
          continuous_const).measurable
      have hbdd : ∀ Y', ∀ᵐ v ∂M Y', |(v k - θ k) * sc (Y e)| ≤ 2 * κ₁ := fun Y' ↦
        (hM_bdd Y').mono fun v hv ↦ by
          rw [abs_mul]; exact mul_le_mul ((abs_sub _ _).trans (by
            linarith [hv k, mem_uncenteredParamBall_iff.mp hθ k]))
            (hsc_bd (Y e)) (abs_nonneg _) (by norm_num)
      rw [show (fun v : EuclideanSpace ℝ (Fin n) ↦ scoreAttack F θ v Y k e) =
          fun v ↦ (v k - θ k) * sc (Y e) by ext v; simp [scoreAttack_def, sc]; ring]
      linarith [integral_le_of_isApproxIndistinguishable hε0 hε1 hδ0 (by linarith [hF.κ₁_pos])
        (hM_dp hadj) hm (hbdd Y) (hbdd _)]
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
    have hsum : ∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
        P.real {Y} * μe.real {y'} * (∫ v, scoreAttack F θ v Y k e ∂M Y) ≤
        ∑ Y : EdgeDataset n, ∑ y' : EdgeObs, P.real {Y} * μe.real {y'} *
          (∫ v, (v k - θ k) * sc (Y e) ∂M (Function.update Y e y') +
           2 * ε * (∫ v, |(v k - θ k) * sc (Y e)| ∂M (Function.update Y e y')) + 4 * κ₁ * δ) :=
      Finset.sum_le_sum fun Y _ ↦ Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left
        (hstep Y y') (mul_nonneg (measureReal_nonneg (μ := P)) (measureReal_nonneg (μ := μe)))
    simp only [mul_add, Finset.sum_add_distrib] at hsum
    have hμe : edgePairLaw p (parametricProbMatrix F θ e.fst e.snd) = μe := by
      simp [μe, q, parametricProbMatrix_def]
    have ht1 : ∑ Y : EdgeDataset n, ∑ y' : EdgeObs, P.real {Y} * μe.real {y'} *
        (∫ v, (v k - θ k) * sc (Y e) ∂M (Function.update Y e y')) = 0 := by
      rw [← hμe, edgeDataMeasure_swap_sum hp0 hp1 hρ e (fun Z o ↦ ∫ v, (v k - θ k) * sc o ∂M Z)]
      exact Finset.sum_eq_zero fun Z _ ↦ by
        rw [hμe, show ∑ o : EdgeObs, μe.real {o} * (∫ v, (v k - θ k) * sc o ∂M Z) =
            (∑ o : EdgeObs, μe.real {o} * sc o) * (∫ v, (v k - θ k) ∂M Z) by
          simp_rw [integral_mul_const]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsc_mean, zero_mul, mul_zero]
    have ht2 : ∑ Y : EdgeDataset n, ∑ y' : EdgeObs, P.real {Y} * μe.real {y'} *
        (2 * ε * ∫ v, |(v k - θ k) * sc (Y e)| ∂M (Function.update Y e y')) ≤
        2 * ε * κ₁ * p * ∑ Z : EdgeDataset n, P.real {Z} * ∫ v, |v k - θ k| ∂M Z := by
      rw [show ∑ Y : EdgeDataset n, ∑ y' : EdgeObs, P.real {Y} * μe.real {y'} *
            (2 * ε * ∫ v, |(v k - θ k) * sc (Y e)| ∂M (Function.update Y e y')) =
          2 * ε * ∑ Z : EdgeDataset n, P.real {Z} *
            ∑ o : EdgeObs, μe.real {o} * (∫ v, |(v k - θ k) * sc o| ∂M Z) by
          rw [← hμe, ← edgeDataMeasure_swap_sum hp0 hp1 hρ e
            (fun Z o ↦ ∫ v, |(v k - θ k) * sc o| ∂M Z), Finset.mul_sum]
          exact Finset.sum_congr rfl fun Y _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        mul_assoc (2 * ε), mul_assoc (2 * ε)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun Z _ ↦ ?_
      rw [show ∑ o : EdgeObs, μe.real {o} * (∫ v, |(v k - θ k) * sc o| ∂M Z) =
          (∑ o : EdgeObs, μe.real {o} * |sc o|) * (∫ v, |v k - θ k| ∂M Z) by
        simp_rw [abs_mul, integral_mul_const]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        show κ₁ * p * (P.real {Z} * ∫ v, |v k - θ k| ∂M Z) =
          P.real {Z} * (κ₁ * p * ∫ v, |v k - θ k| ∂M Z) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc_abs
        (integral_nonneg fun _ ↦ abs_nonneg _)) measureReal_nonneg
    have ht3 : ∑ Y : EdgeDataset n, ∑ y' : EdgeObs, P.real {Y} * μe.real {y'} * (4 * κ₁ * δ) =
        4 * κ₁ * δ := by
      rw [sum_edgePairLaw_avg (fun _ ↦ 4 * κ₁ * δ), ← Finset.sum_mul, sum_probReal_singleton P,
        one_mul]
    rw [sum_edgePairLaw_avg] at hsum; linarith
  set S : Finset (Pair n) := Finset.univ.filter fun e : Pair n ↦ e.fst = k ∨ e.snd = k
  rw [show ∑ e : Pair n, ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂P =
      ∑ e ∈ S, ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂P by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : e.fst = k ∨ e.snd = k
    · simp only [h, ↓reduceIte]
    · push Not at h; simp only [h.1, h.2, or_self, ↓reduceIte,
        scoreAttack_eq_zero_of_not_incident F θ _ _ k h.1 h.2, integral_zero]]
  have hle := Finset.sum_le_sum fun e (_ : e ∈ S) ↦ hpair e
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    sum_incident_pairs_card k, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hle
  have hint_nn : 0 ≤ ∫ Y, (∫ v, |v k - θ k| ∂M Y) ∂P :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have := hF.κ₁_pos; nlinarith [mul_nonneg (show 0 ≤ 2 * ε * κ₁ * p by positivity) hint_nn]

/-- If `2 ≤ n` and `6 * log n / n < p ≤ 1`, then `16 ≤ n` (in fact `17 ≤ n`). -/
lemma sixteen_le_of_six_mul_log_div_lt {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp_lo : 6 * Real.log n / n < p) (hp1 : p ≤ 1) : 16 ≤ n := by
  by_contra hlt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_lt : 6 * Real.log n < n := by
    have h1 : 6 * Real.log n / n < 1 := lt_of_lt_of_le hp_lo hp1
    rwa [div_lt_one hn_pos] at h1
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  by_cases h4 : n ≤ 4
  · have h1 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h2 : (n : ℝ) ≤ 4 := by exact_mod_cast h4
    linarith
  · by_cases h8 : n ≤ 8
    · have h1 : Real.log (2 ^ (2 : ℕ) : ℝ) ≤ Real.log n :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ n))
      rw [Real.log_pow] at h1; push_cast at h1
      have h2 : (n : ℝ) ≤ 8 := by exact_mod_cast h8
      linarith
    · by_cases h12 : n ≤ 12
      · have h1 : Real.log (2 ^ (3 : ℕ) : ℝ) ≤ Real.log n :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 8 ≤ n))
        rw [Real.log_pow] at h1; push_cast at h1
        have h2 : (n : ℝ) ≤ 12 := by exact_mod_cast h12
        linarith
      · have h13 : 13 ≤ n := by omega
        have h15 : (n : ℝ) ≤ 15 := by exact_mod_cast (by omega : n ≤ 15)
        have hexp5 : Real.exp 5 < (13 : ℝ) ^ (2 : ℕ) := by
          have he1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
          have he5 : Real.exp 5 = Real.exp 1 ^ (5 : ℕ) := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [he5]
          have hpow : Real.exp 1 ^ (5 : ℕ) < (2.72 : ℝ) ^ (5 : ℕ) :=
            pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
          linarith [show (2.72 : ℝ) ^ (5 : ℕ) < (13 : ℝ) ^ (2 : ℕ) by norm_num]
        have h5lt : (5 : ℝ) < 2 * Real.log 13 := by
          have h := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < (13 : ℝ) ^ (2 : ℕ))).mpr hexp5
          rw [Real.log_pow] at h; push_cast at h; exact h
        have h1 : Real.log 13 ≤ Real.log n :=
          Real.log_le_log (by norm_num) (by exact_mod_cast h13)
        linarith

private lemma edgeDataMeasure_cond_swap_sum {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ) (e : Pair n)
    (g : EdgeDataset n → EdgeObs → ℝ) :
    let q := ρ e.fst e.snd
    let cw : EdgeObs → ℝ := fun o ↦ match o with
      | .unobserved => 0
      | .firstWins => q
      | .secondWins => 1 - q
    ∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
      (if Y e ≠ .unobserved then (edgeDataMeasure p ρ).real {Y} * cw y' *
        g (Function.update Y e y') (Y e) else 0) =
    ∑ Z : EdgeDataset n,
      (if Z e ≠ .unobserved then (edgeDataMeasure p ρ).real {Z} *
        ∑ o : EdgeObs, cw o * g Z o else 0) := by
  intro q cw
  set P := edgeDataMeasure p ρ; set μe := edgePairLaw p q
  let ind : EdgeObs → ℝ := fun o ↦ if o ≠ .unobserved then 1 else 0
  have hs := edgePairLaw_real_singleton hp0.le hp1 (hρ.nonneg e.fst e.snd) (hρ.le_one e.fst e.snd)
  have hpcw : ∀ o : EdgeObs, p * cw o = ind o * μe.real {o} := fun o ↦ by
    cases o
    · simp [cw, ind]
    · dsimp only [cw, ind, μe, q]
      rw [hs.2.1]; simp
    · dsimp only [cw, ind, μe, q]
      rw [hs.2.2]; simp
  have hswap : ∀ Y y',
      ind (Y e) * P.real {Y} * cw y' =
      ind ((Function.update Y e y') e) * P.real {Function.update Y e y'} * cw (Y e) := fun Y y' ↦ by
    by_cases hY : Y e = .unobserved
    · simp [ind, cw, hY]
    · by_cases hy' : y' = .unobserved
      · simp [ind, cw, hy']
      · simp only [ind, hY, hy', ne_eq, not_false_eq_true, ↓reduceIte, Function.update_self,
          one_mul]
        apply mul_left_cancel₀ hp0.ne'
        have h1 : p * cw y' = μe.real {y'} := by simpa [ind, hy'] using hpcw y'
        have h2 : p * cw (Y e) = μe.real {Y e} := by simpa [ind, hY] using hpcw (Y e)
        have h3 : P.real {Y} * μe.real {y'} =
            P.real {Function.update Y e y'} * μe.real {Y e} := by
          rw [edgeDataMeasure_real_singleton hp0.le hp1 hρ Y,
            edgeDataMeasure_real_singleton hp0.le hp1 hρ (Function.update Y e y'),
            ← Finset.mul_prod_erase univ _ (Finset.mem_univ e),
            ← Finset.mul_prod_erase univ _ (Finset.mem_univ e), Function.update_self,
            show ∏ e' ∈ univ.erase e, (edgePairLaw p (ρ e'.fst e'.snd)).real
                {Function.update Y e y' e'} =
              ∏ e' ∈ univ.erase e, (edgePairLaw p (ρ e'.fst e'.snd)).real {Y e'} from
              Finset.prod_congr rfl fun e' he' ↦ by
                rw [Function.update_of_ne (Finset.mem_erase.mp he').1]]
          dsimp only [μe, q]; ring
        calc p * (P.real {Y} * cw y') = P.real {Y} * (p * cw y') := by ring
          _ = P.real {Y} * μe.real {y'} := by rw [h1]
          _ = P.real {Function.update Y e y'} * μe.real {Y e} := h3
          _ = P.real {Function.update Y e y'} * (p * cw (Y e)) := by rw [h2]
          _ = p * (P.real {Function.update Y e y'} * cw (Y e)) := by ring
  let σ : EdgeDataset n × EdgeObs ≃ EdgeDataset n × EdgeObs :=
    ⟨fun x ↦ (Function.update x.1 e x.2, x.1 e), fun x ↦ (Function.update x.1 e x.2, x.1 e),
      fun ⟨Y, _⟩ ↦ Prod.ext (by ext e'; by_cases h : e' = e <;> simp [h]) (by simp),
      fun ⟨Z, _⟩ ↦ Prod.ext (by ext e'; by_cases h : e' = e <;> simp [h]) (by simp)⟩
  calc ∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
        (if Y e ≠ .unobserved then P.real {Y} * cw y' * g (Function.update Y e y') (Y e) else 0)
      = ∑ x : EdgeDataset n × EdgeObs,
          ind (x.1 e) * P.real {x.1} * cw x.2 * g (Function.update x.1 e x.2) (x.1 e) := by
        rw [← Fintype.sum_prod_type']
        exact Finset.sum_congr rfl fun x _ ↦ by dsimp [ind]; split_ifs <;> ring
    _ = ∑ x : EdgeDataset n × EdgeObs,
          ind ((σ x).1 e) * P.real {(σ x).1} * cw (σ x).2 * g (σ x).1 (σ x).2 :=
        Finset.sum_congr rfl fun x _ ↦ congrArg (· * g _ _) (hswap x.1 x.2)
    _ = ∑ y : EdgeDataset n × EdgeObs, ind (y.1 e) * P.real {y.1} * cw y.2 * g y.1 y.2 :=
        Fintype.sum_equiv σ _ (fun y ↦ ind (y.1 e) * P.real {y.1} * cw y.2 * g y.1 y.2)
          fun _ ↦ rfl
    _ = ∑ Z : EdgeDataset n,
          (if Z e ≠ .unobserved then P.real {Z} * ∑ o : EdgeObs, cw o * g Z o else 0) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun Z _ ↦ ?_
        by_cases hZ : Z e ≠ .unobserved
        · dsimp only [ind]
          rw [ite_eq_left hZ, ite_eq_left hZ, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp [hZ, ind]

private lemma edgeDataMeasure_incident_deg_tail_le {n : ℕ} (hn : 2 ≤ n)
    {p R : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 1 < R)
    {ρ : Fin n → Fin n → ℝ} (hρ : IsPairwiseProbMatrix ρ) (k : Fin n) :
    let P := edgeDataMeasure p ρ
    let S : Finset (Pair n) := Finset.univ.filter fun e : Pair n ↦ e.fst = k ∨ e.snd = k
    let deg : EdgeDataset n → ℝ := fun Z ↦ ∑ e ∈ S, if Z e ≠ .unobserved then (1 : ℝ) else 0
    P.real {Z : EdgeDataset n | R * (n : ℝ) * p < deg Z} ≤
      Real.exp (-(((R - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (R - 1) / 3)))) := by
  intro P S deg
  have hcard : (S.card : ℝ) = (n : ℝ) - 1 := by
    rw [sum_incident_pairs_card k, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn_pos : (0 : ℝ) < n := by positivity
  have _ : ∀ e : Pair n, IsProbabilityMeasure (edgePairLaw p (ρ e.fst e.snd)) := fun e ↦
    isProbabilityMeasure_edgePairLaw hp0.le hp1 (hρ.nonneg e.fst e.snd) (hρ.le_one e.fst e.snd)
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 hρ
  let φ : EdgeObs → ℝ := fun o ↦ (if o ≠ .unobserved then (1 : ℝ) else 0) - p
  let X : Pair n → EdgeDataset n → ℝ := fun e Z ↦ φ (Z e)
  have h_indep : iIndepFun X P := by
    rw [show P = Measure.pi fun e : Pair n ↦ edgePairLaw p (ρ e.fst e.snd) from
      edgeDataMeasure_def p ρ]
    exact iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX : ∀ e ∈ S, MemLp (X e) 2 P := fun _ _ ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun Z ↦ by
      rw [Real.norm_eq_abs]; dsimp only [X, φ]; split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith)
  have h_eval : ∀ (e : Pair n) (f : EdgeObs → ℝ),
      ∫ Z, f (Z e) ∂P = ∫ o, f o ∂edgePairLaw p (ρ e.fst e.snd) := fun e f ↦ by
    have hmp : MeasurePreserving (Function.eval e) P (edgePairLaw p (ρ e.fst e.snd)) := by
      rw [show P = Measure.pi fun e' : Pair n ↦ edgePairLaw p (ρ e'.fst e'.snd) from
        edgeDataMeasure_def p ρ]
      exact measurePreserving_eval (fun e' ↦ edgePairLaw p (ρ e'.fst e'.snd)) e
    rw [← hmp.map_eq, integral_map (measurable_pi_apply e).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  have hmean : ∀ e ∈ S, P[X e] = 0 := fun e _ ↦ by
    rw [h_eval e φ, integral_fintype Integrable.of_finite]
    have hs := edgePairLaw_real_singleton hp0.le hp1 (hρ.nonneg e.fst e.snd)
      (hρ.le_one e.fst e.snd)
    simp only [smul_eq_mul]; rw [edgeObs_univ]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_singleton, hs.1, hs.2.1, hs.2.2, φ, ne_eq, not_true_eq_false,
      ↓reduceIte]; ring
  have hsq : ∀ e ∈ S, ∫ Z, X e Z ^ 2 ∂P = p * (1 - p) := fun e _ ↦ by
    rw [show (fun Z ↦ X e Z ^ 2) = fun Z ↦ (φ (Z e)) ^ 2 from rfl, h_eval e (fun o ↦ φ o ^ 2),
      integral_fintype Integrable.of_finite]
    have hs := edgePairLaw_real_singleton hp0.le hp1 (hρ.nonneg e.fst e.snd)
      (hρ.le_one e.fst e.snd)
    simp only [smul_eq_mul]; rw [edgeObs_univ]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_singleton, hs.1, hs.2.1, hs.2.2, φ, ne_eq, not_true_eq_false,
      ↓reduceIte]; ring
  have hb : ∀ e ∈ S, ∀ᵐ Z ∂P, X e Z ≤ 1 := fun _ _ ↦
    ae_of_all _ fun Z ↦ by dsimp only [X, φ]; split_ifs <;> linarith
  set v : ℝ := ∑ e ∈ S, ∫ Z, X e Z ^ 2 ∂P
  have hv_eq : v = ((n : ℝ) - 1) * (p * (1 - p)) := by
    dsimp only [v]; rw [Finset.sum_congr rfl hsq, Finset.sum_const, nsmul_eq_mul, hcard]
  have hv_nn : 0 ≤ v := by
    rw [hv_eq]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact mul_nonneg hn1 (mul_nonneg hp0.le (sub_nonneg.mpr hp1))
  have hv_le : v ≤ (n : ℝ) * p := by
    rw [hv_eq]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hp1_le : p * (1 - p) ≤ p := by nlinarith
    exact mul_le_mul (by linarith) hp1_le (mul_nonneg hp0.le (sub_nonneg.mpr hp1)) hn_pos.le
  set εt : ℝ := (R - 1) * ((n : ℝ) * p)
  have hεt_pos : 0 < εt := mul_pos (sub_pos.mpr hR) (mul_pos hn_pos hp0)
  have hsub : {Z : EdgeDataset n | R * (n : ℝ) * p < deg Z} ⊆
      {Z : EdgeDataset n | εt ≤ ∑ e ∈ S, X e Z} := fun Z hZ ↦ by
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    have hsum : ∑ e ∈ S, X e Z = deg Z - ((n : ℝ) - 1) * p := by
      dsimp only [X, φ, deg]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hsum]; dsimp only [εt]; nlinarith
  calc P.real {Z : EdgeDataset n | R * (n : ℝ) * p < deg Z}
      ≤ P.real {Z : EdgeDataset n | εt ≤ ∑ e ∈ S, X e Z} := measureReal_mono hsub
    _ ≤ Real.exp (-εt ^ 2 / (2 * (v + 1 * εt / 3))) :=
        h_indep.measureReal_sum_ge_le_of_ae_le hX hmean hb hεt_pos.le
    _ ≤ Real.exp (-(((R - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (R - 1) / 3)))) := by
        apply Real.exp_le_exp.mpr
        have hden1 : 0 < 2 * (v + 1 * εt / 3) := by positivity
        have hden2 : 0 < 2 * ((n : ℝ) * p + εt / 3) := by positivity
        have hdiv : εt ^ 2 / (2 * ((n : ℝ) * p + εt / 3)) ≤ εt ^ 2 / (2 * (v + 1 * εt / 3)) :=
          div_le_div_of_nonneg_left (sq_nonneg εt) hden1 (by linarith)
        have hstep : -εt ^ 2 / (2 * (v + 1 * εt / 3)) ≤
            -εt ^ 2 / (2 * ((n : ℝ) * p + εt / 3)) := by
          rw [neg_div, neg_div]; linarith
        refine hstep.trans_eq ?_
        have hdenR : (0 : ℝ) < 1 + (R - 1) / 3 := by linarith
        dsimp only [εt]
        field_simp [hn_pos.ne', hp0.ne', hdenR.ne']

/-- Parameterized `EdgeSwapAdj` score-attack soundness bound (matching `6_Proofs_Edge_Privacy.tex`):
for any `R > 1`, `n ≥ 2`, `0 < p ≤ 1`, `0 ≤ ε ≤ 1`, `0 ≤ δ`, and bounded `EdgeSwapAdj`-DP
mechanism `M`, the total expected entry-wise score attack is controlled by the high-probability
degree bound `R * n * p` plus a Bennett/Bernstein tail term and the `δ` leakage term. -/
theorem sum_integral_scoreAttack_le_of_edgeSwapAdj_param {n : ℕ} (hn : 2 ≤ n)
    {F : ℝ → ℝ} {κ₁ κ₂ p ε δ R : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ) (hR : 1 < R)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ UncenteredParamBall n)
    {M : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n))}
    (hM_prob : ∀ Y, IsProbabilityMeasure (M Y))
    (hM_dp : IsRelDifferentiallyPrivate EdgeSwapAdj M ε δ)
    (hM_bdd : ∀ Y, ∀ᵐ v ∂M Y, ∀ i, |v i| ≤ 1) (k : Fin n) :
    let P := edgeDataMeasure p (parametricProbMatrix F θ)
    ∑ e : Pair n, ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂P ≤
      2 * R * κ₁ * (n : ℝ) * p * ε * (∫ Y, (∫ v, |v k - θ k| ∂M Y) ∂P) +
        4 * κ₁ * (n : ℝ) * ε *
          Real.exp (-(((R - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (R - 1) / 3)))) +
        4 * κ₁ * ((n : ℝ) - 1) * δ := by
  intro P
  have hρ := isPairwiseProbMatrix_parametric hF θ
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 hρ
  have hpair : ∀ e : Pair n, ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂P ≤
      2 * ε * κ₁ * (∑ Z : EdgeDataset n,
        (if Z e ≠ .unobserved then P.real {Z} * ∫ v, |v k - θ k| ∂M Z else 0)) +
      4 * κ₁ * δ := fun e ↦ by
    set q := F (θ e.fst - θ e.snd)
    have hq := hF.range_open (θ e.fst - θ e.snd)
    let cw : EdgeObs → ℝ := fun o ↦ match o with
      | .unobserved => 0
      | .firstWins => q
      | .secondWins => 1 - q
    have hcw_nn : ∀ o : EdgeObs, 0 ≤ cw o := fun o ↦ by
      cases o <;> dsimp [cw] <;> linarith [hq.1, hq.2]
    have hcw_sum : ∑ o : EdgeObs, cw o = 1 := by
      rw [edgeObs_univ]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
        not_false_eq_true, Finset.sum_singleton, cw]; ring
    set sc : EdgeObs → ℝ := fun o ↦ -edgeTermScore F o e θ * pairDiffVec e k
    have hsc_bd : ∀ o, |sc o| ≤ κ₁ := fun o ↦ by
      rw [show |sc o| = |edgeTermScore F o e θ| * |pairDiffVec e k| by simp [sc]]
      exact (mul_le_mul (abs_edgeTermScore_le hF o e θ) (abs_pairDiffVec_le_one e k)
        (abs_nonneg _) hF.κ₁_pos.le).trans_eq (mul_one _)
    have hsc_mean : ∑ o : EdgeObs, cw o * sc o = 0 := by
      apply mul_left_cancel₀ hp0.ne'
      rw [mul_zero, Finset.mul_sum]
      have hs := edgePairLaw_real_singleton hp0.le hp1 hq.1.le hq.2.le
      have h0 : sc .unobserved = 0 := by simp [sc, edgeTermScore_def]
      have h1 : ∑ o : EdgeObs, p * (cw o * sc o) =
          ∑ o : EdgeObs, (edgePairLaw p q).real {o} * sc o :=
        Finset.sum_congr rfl fun o _ ↦ by
          cases o
          · simp [cw, h0]
          · rw [hs.2.1]; dsimp [cw]; ring
          · rw [hs.2.2]; dsimp [cw]; ring
      rw [h1, show ∑ o : EdgeObs, (edgePairLaw p q).real {o} * sc o =
          (-pairDiffVec e k) * ∑ o : EdgeObs,
            (edgePairLaw p q).real {o} * edgeTermScore F o e θ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [sc]; ring,
        edgePairLaw_score_mean hF hp0.le hp1 θ e, mul_zero]
    have hsc_abs : ∑ o : EdgeObs, cw o * |sc o| ≤ κ₁ := by
      calc ∑ o : EdgeObs, cw o * |sc o|
          ≤ ∑ o : EdgeObs, cw o * κ₁ :=
            Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (hsc_bd o) (hcw_nn o)
        _ = κ₁ := by rw [← Finset.sum_mul, hcw_sum, one_mul]
    have hstep : ∀ Y y', Y e ≠ .unobserved → y' ≠ .unobserved →
        ∫ v, scoreAttack F θ v Y k e ∂M Y ≤
          ∫ v, (v k - θ k) * sc (Y e) ∂M (Function.update Y e y') +
          2 * ε * (∫ v, |(v k - θ k) * sc (Y e)| ∂M (Function.update Y e y')) +
          4 * κ₁ * δ := fun Y y' hY hy' ↦ by
      have _ := hM_prob Y; have _ := hM_prob (Function.update Y e y')
      have hadj : EdgeSwapAdj Y (Function.update Y e y') := edgeSwapAdj_iff.mpr <| Or.inl <|
        ⟨e, hY, by simpa using hy', fun e' he' ↦ (Function.update_of_ne he' _ _).symm⟩
      have hm : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ (v k - θ k) * sc (Y e)) :=
        (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).sub continuous_const).mul
          continuous_const).measurable
      have hbdd : ∀ Y', ∀ᵐ v ∂M Y', |(v k - θ k) * sc (Y e)| ≤ 2 * κ₁ := fun Y' ↦
        (hM_bdd Y').mono fun v hv ↦ by
          rw [abs_mul]; exact mul_le_mul ((abs_sub _ _).trans (by
            linarith [hv k, mem_uncenteredParamBall_iff.mp hθ k]))
            (hsc_bd (Y e)) (abs_nonneg _) (by norm_num)
      rw [show (fun v : EuclideanSpace ℝ (Fin n) ↦ scoreAttack F θ v Y k e) =
          fun v ↦ (v k - θ k) * sc (Y e) by ext v; simp [scoreAttack_def, sc]; ring]
      linarith [integral_le_of_isApproxIndistinguishable hε0 hε1 hδ0 (by linarith [hF.κ₁_pos])
        (hM_dp hadj) hm (hbdd Y) (hbdd _)]
    have hsum : ∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
        (if Y e ≠ .unobserved then P.real {Y} * cw y' *
          (∫ v, scoreAttack F θ v Y k e ∂M Y) else 0) ≤
        ∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
          (if Y e ≠ .unobserved then P.real {Y} * cw y' *
            (∫ v, (v k - θ k) * sc (Y e) ∂M (Function.update Y e y') +
             2 * ε * (∫ v, |(v k - θ k) * sc (Y e)| ∂M (Function.update Y e y')) +
             4 * κ₁ * δ) else 0) := by
      refine Finset.sum_le_sum fun Y _ ↦ Finset.sum_le_sum fun y' _ ↦ ?_
      by_cases hY : Y e ≠ .unobserved
      · rw [ite_eq_left hY, ite_eq_left hY]
        by_cases hy' : y' = .unobserved
        · simp [hy', cw]
        · exact mul_le_mul_of_nonneg_left (hstep Y y' hY hy')
            (mul_nonneg measureReal_nonneg (hcw_nn y'))
      · simp [hY]
    have hLHS : ∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
        (if Y e ≠ .unobserved then P.real {Y} * cw y' *
          (∫ v, scoreAttack F θ v Y k e ∂M Y) else 0) =
        ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂P := by
      rw [integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      by_cases hY : Y e ≠ .unobserved
      · simp_rw [ite_eq_left hY]
        rw [show ∑ y' : EdgeObs, P.real {Y} * cw y' * ∫ v, scoreAttack F θ v Y k e ∂M Y =
            P.real {Y} * (∑ y' : EdgeObs, cw y') * ∫ v, scoreAttack F θ v Y k e ∂M Y by
          rw [Finset.mul_sum, Finset.sum_mul], hcw_sum, mul_one]
      · push Not at hY
        simp only [hY, ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero,
          scoreAttack_eq_zero_of_unobserved F θ _ Y k hY, integral_zero, mul_zero]
    have hsplit : ∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
        (if Y e ≠ .unobserved then P.real {Y} * cw y' *
          (∫ v, (v k - θ k) * sc (Y e) ∂M (Function.update Y e y') +
           2 * ε * (∫ v, |(v k - θ k) * sc (Y e)| ∂M (Function.update Y e y')) +
           4 * κ₁ * δ) else 0) =
        (∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
          if Y e ≠ .unobserved then P.real {Y} * cw y' *
            (∫ v, (v k - θ k) * sc (Y e) ∂M (Function.update Y e y')) else 0) +
        (∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
          if Y e ≠ .unobserved then P.real {Y} * cw y' *
            (2 * ε * ∫ v, |(v k - θ k) * sc (Y e)| ∂M (Function.update Y e y')) else 0) +
        (∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
          if Y e ≠ .unobserved then P.real {Y} * cw y' * (4 * κ₁ * δ) else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Y _ ↦ Finset.sum_congr rfl fun y' _ ↦ by
        split_ifs <;> ring
    have hq_eq : parametricProbMatrix F θ e.fst e.snd = q := by
      simp [q, parametricProbMatrix_def]
    have ht1 : ∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
        (if Y e ≠ .unobserved then P.real {Y} * cw y' *
          (∫ v, (v k - θ k) * sc (Y e) ∂M (Function.update Y e y')) else 0) = 0 := by
      have hsw := edgeDataMeasure_cond_swap_sum hp0 hp1 hρ e
        (fun Z o ↦ ∫ v, (v k - θ k) * sc o ∂M Z)
      dsimp only at hsw
      simp_rw [hq_eq] at hsw
      change (∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
          if Y e ≠ .unobserved then P.real {Y} * cw y' *
            (∫ v, (v k - θ k) * sc (Y e) ∂M (Function.update Y e y')) else 0) =
        ∑ Z : EdgeDataset n,
          (if Z e ≠ .unobserved then P.real {Z} *
            ∑ o : EdgeObs, cw o * (∫ v, (v k - θ k) * sc o ∂M Z) else 0) at hsw
      rw [hsw]
      exact Finset.sum_eq_zero fun Z _ ↦ by
        by_cases hZ : Z e ≠ .unobserved
        · rw [ite_eq_left hZ]
          rw [show ∑ o : EdgeObs, cw o * (∫ v, (v k - θ k) * sc o ∂M Z) =
              (∑ o : EdgeObs, cw o * sc o) * (∫ v, (v k - θ k) ∂M Z) by
            simp_rw [integral_mul_const]; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsc_mean, zero_mul, mul_zero]
        · rw [ite_eq_right hZ]
    have ht2 : ∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
        (if Y e ≠ .unobserved then P.real {Y} * cw y' *
          (2 * ε * ∫ v, |(v k - θ k) * sc (Y e)| ∂M (Function.update Y e y')) else 0) ≤
        2 * ε * κ₁ * ∑ Z : EdgeDataset n,
          (if Z e ≠ .unobserved then P.real {Z} * ∫ v, |v k - θ k| ∂M Z else 0) := by
      have hsw := edgeDataMeasure_cond_swap_sum hp0 hp1 hρ e
        (fun Z o ↦ 2 * ε * ∫ v, |(v k - θ k) * sc o| ∂M Z)
      dsimp only at hsw
      simp_rw [hq_eq] at hsw
      change (∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
          if Y e ≠ .unobserved then P.real {Y} * cw y' *
            (2 * ε * ∫ v, |(v k - θ k) * sc (Y e)| ∂M (Function.update Y e y')) else 0) =
        ∑ Z : EdgeDataset n,
          (if Z e ≠ .unobserved then P.real {Z} *
            ∑ o : EdgeObs, cw o * (2 * ε * ∫ v, |(v k - θ k) * sc o| ∂M Z) else 0) at hsw
      rw [hsw, Finset.mul_sum]
      refine Finset.sum_le_sum fun Z _ ↦ ?_
      by_cases hZ : Z e ≠ .unobserved
      · rw [ite_eq_left hZ, ite_eq_left hZ]
        rw [show P.real {Z} * ∑ o : EdgeObs, cw o * (2 * ε * ∫ v, |(v k - θ k) * sc o| ∂M Z) =
            2 * ε * (∑ o : EdgeObs, cw o * |sc o|) * (P.real {Z} * ∫ v, |v k - θ k| ∂M Z) by
          simp_rw [abs_mul, integral_mul_const]
          rw [show ∑ o : EdgeObs, cw o * (2 * ε * ((∫ v, |v k - θ k| ∂M Z) * |sc o|)) =
              2 * ε * (∑ o : EdgeObs, cw o * |sc o|) * (∫ v, |v k - θ k| ∂M Z) by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring]
        rw [show 2 * ε * κ₁ * (P.real {Z} * ∫ v, |v k - θ k| ∂M Z) =
            (2 * ε * κ₁) * (P.real {Z} * ∫ v, |v k - θ k| ∂M Z) by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsc_abs (by positivity))
          (mul_nonneg measureReal_nonneg (integral_nonneg fun _ ↦ abs_nonneg _))
      · rw [ite_eq_right hZ, ite_eq_right hZ, mul_zero]
    have ht3 : ∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
        (if Y e ≠ .unobserved then P.real {Y} * cw y' * (4 * κ₁ * δ) else 0) ≤ 4 * κ₁ * δ := by
      have h4nn : 0 ≤ 4 * κ₁ * δ := mul_nonneg (by linarith [hF.κ₁_pos]) hδ0
      calc ∑ Y : EdgeDataset n, ∑ y' : EdgeObs,
            (if Y e ≠ .unobserved then P.real {Y} * cw y' * (4 * κ₁ * δ) else 0)
          ≤ ∑ Y : EdgeDataset n, P.real {Y} * (4 * κ₁ * δ) := by
            refine Finset.sum_le_sum fun Y _ ↦ ?_
            by_cases hY : Y e ≠ .unobserved
            · simp_rw [ite_eq_left hY]
              rw [show ∑ y' : EdgeObs, P.real {Y} * cw y' * (4 * κ₁ * δ) =
                  P.real {Y} * (∑ y' : EdgeObs, cw y') * (4 * κ₁ * δ) by
                rw [Finset.mul_sum, Finset.sum_mul], hcw_sum, mul_one]
            · simp_rw [ite_eq_right hY, Finset.sum_const_zero]
              exact mul_nonneg measureReal_nonneg h4nn
        _ = 4 * κ₁ * δ := by rw [← Finset.sum_mul, sum_probReal_singleton P, one_mul]
    rw [hLHS, hsplit] at hsum; linarith
  set S : Finset (Pair n) := Finset.univ.filter fun e : Pair n ↦ e.fst = k ∨ e.snd = k
  let deg : EdgeDataset n → ℝ := fun Z ↦ ∑ e ∈ S, if Z e ≠ .unobserved then (1 : ℝ) else 0
  have hS_sum : ∑ e : Pair n, ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂P =
      ∑ e ∈ S, ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂P := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : e.fst = k ∨ e.snd = k
    · simp only [h, ↓reduceIte]
    · push Not at h; simp only [h.1, h.2, or_self, ↓reduceIte,
        scoreAttack_eq_zero_of_not_incident F θ _ _ k h.1 h.2, integral_zero]
  have hle1 : ∑ e ∈ S, ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂P ≤
      2 * ε * κ₁ * (∑ Z : EdgeDataset n, P.real {Z} * (deg Z * ∫ v, |v k - θ k| ∂M Z)) +
      4 * κ₁ * ((n : ℝ) - 1) * δ := by
    have h1 := Finset.sum_le_sum fun e (_ : e ∈ S) ↦ hpair e
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      sum_incident_pairs_card k, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
    refine h1.trans_eq ?_
    have hswap_deg : ∑ e ∈ S, ∑ Z : EdgeDataset n,
        (if Z e ≠ .unobserved then P.real {Z} * ∫ v, |v k - θ k| ∂M Z else 0) =
        ∑ Z : EdgeDataset n, P.real {Z} * (deg Z * ∫ v, |v k - θ k| ∂M Z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Z _ ↦ ?_
      dsimp only [deg]
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    rw [hswap_deg]; ring
  set T : ℝ := R * (n : ℝ) * p
  have hdeg_le : ∀ Z : EdgeDataset n, deg Z ≤ (n : ℝ) := fun Z ↦ by
    calc deg Z ≤ ∑ _e ∈ S, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = (n : ℝ) - 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, sum_incident_pairs_card k,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      _ ≤ (n : ℝ) := by linarith
  have hint_le_two : ∀ Z : EdgeDataset n, ∫ v, |v k - θ k| ∂M Z ≤ 2 := fun Z ↦ by
    have _ := hM_prob Z
    have hm : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ |v k - θ k|) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).sub continuous_const).abs.measurable
    have hbdd : ∀ᵐ v ∂M Z, |v k - θ k| ≤ 2 := (hM_bdd Z).mono fun v hv ↦
      (abs_sub _ _).trans (by linarith [hv k, mem_uncenteredParamBall_iff.mp hθ k])
    have hi : Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦ |v k - θ k|) (M Z) :=
      Integrable.of_bound hm.aestronglyMeasurable 2 (hbdd.mono fun v hv ↦ by
        rwa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)])
    calc ∫ v, |v k - θ k| ∂M Z ≤ ∫ _v, (2 : ℝ) ∂M Z := integral_mono_ae hi (integrable_const 2) hbdd
      _ = 2 := by simp
  have hdeg_split : ∑ Z : EdgeDataset n, P.real {Z} * (deg Z * ∫ v, |v k - θ k| ∂M Z) ≤
      T * (∫ Y, (∫ v, |v k - θ k| ∂M Y) ∂P) +
      2 * (n : ℝ) * P.real {Z : EdgeDataset n | T < deg Z} := by
    have hP_tail : P.real {Z : EdgeDataset n | T < deg Z} =
        ∑ Z : EdgeDataset n, if T < deg Z then P.real {Z} else 0 := by
      rw [← integral_indicator_one (s := {Z : EdgeDataset n | T < deg Z})
          MeasurableSet.of_discrete, integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun Z _ ↦ ?_
      simp only [smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs <;> ring
    rw [integral_fintype Integrable.of_finite, hP_tail, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    simp only [smul_eq_mul]
    refine Finset.sum_le_sum fun Z _ ↦ ?_
    have hi_nn : 0 ≤ ∫ v, |v k - θ k| ∂M Z := integral_nonneg fun _ ↦ abs_nonneg _
    have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
    have hdeg_nn : 0 ≤ deg Z := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    by_cases hgt : T < deg Z
    · simp only [hgt, ↓reduceIte]
      have h1 : deg Z * ∫ v, |v k - θ k| ∂M Z ≤ (n : ℝ) * 2 :=
        mul_le_mul (hdeg_le Z) (hint_le_two Z) hi_nn (Nat.cast_nonneg n)
      nlinarith [mul_nonneg hT_nn hi_nn, measureReal_nonneg (μ := P) (s := {Z})]
    · simp only [hgt, ↓reduceIte, mul_zero, add_zero]
      have hleT : deg Z ≤ T := not_lt.mp hgt
      have h1 : deg Z * ∫ v, |v k - θ k| ∂M Z ≤ T * ∫ v, |v k - θ k| ∂M Z :=
        mul_le_mul_of_nonneg_right hleT hi_nn
      nlinarith [measureReal_nonneg (μ := P) (s := {Z})]
  have htail := edgeDataMeasure_incident_deg_tail_le hn hp0 hp1 hR hρ k
  have h2εκ_nn : 0 ≤ 2 * ε * κ₁ := by linarith [mul_nonneg hε0 hF.κ₁_pos.le]
  have h4κnε_nn : 0 ≤ 4 * κ₁ * (n : ℝ) * ε := by
    have := hF.κ₁_pos; positivity
  rw [hS_sum]
  calc ∑ e ∈ S, ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂P
      ≤ 2 * ε * κ₁ * (∑ Z : EdgeDataset n, P.real {Z} * (deg Z * ∫ v, |v k - θ k| ∂M Z)) +
          4 * κ₁ * ((n : ℝ) - 1) * δ := hle1
    _ ≤ 2 * ε * κ₁ * (T * (∫ Y, (∫ v, |v k - θ k| ∂M Y) ∂P) +
          2 * (n : ℝ) * P.real {Z : EdgeDataset n | T < deg Z}) +
          4 * κ₁ * ((n : ℝ) - 1) * δ := by
        gcongr
    _ = 2 * R * κ₁ * (n : ℝ) * p * ε * (∫ Y, (∫ v, |v k - θ k| ∂M Y) ∂P) +
          4 * κ₁ * (n : ℝ) * ε * P.real {Z : EdgeDataset n | T < deg Z} +
          4 * κ₁ * ((n : ℝ) - 1) * δ := by dsimp only [T]; ring
    _ ≤ 2 * R * κ₁ * (n : ℝ) * p * ε * (∫ Y, (∫ v, |v k - θ k| ∂M Y) ∂P) +
          4 * κ₁ * (n : ℝ) * ε *
            Real.exp (-(((R - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (R - 1) / 3)))) +
          4 * κ₁ * ((n : ℝ) - 1) * δ := by
        gcongr

/-- **Proposition 2.3 (`prop: ranking attack soundness`, `2_Edge_Privacy.tex`)**:
for any $(\varepsilon, \delta)$-edge-DP bounded mechanism `M` under `EdgeSwapAdj` (`|v i| ≤ 1`
a.e.), $2 \le n$, $6 \log n / n < p \le 1$, $0 < \varepsilon < 1$, $0 \le \delta$, and
$\theta \in \Theta$,
$\sum_e \mathbb{E}[A^{(k)}_e] \le 4 \kappa_1 n p \varepsilon \, \mathbb{E}|M(Y)_k - \theta_k|
+ 4 \kappa_1 (n - 1) \delta + 2 \kappa_1 n^{-1}$. -/
theorem prop_ranking_attack_soundness {n : ℕ} (hn : 2 ≤ n)
    {F : ℝ → ℝ} {κ₁ κ₂ p ε δ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (hp_lo : 6 * Real.log n / n < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 ≤ δ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ UncenteredParamBall n)
    {M : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n))}
    (hM_prob : ∀ Y, IsProbabilityMeasure (M Y))
    (hM_dp : IsRelDifferentiallyPrivate EdgeSwapAdj M ε δ)
    (hM_bdd : ∀ Y, ∀ᵐ v ∂M Y, ∀ i, |v i| ≤ 1) (k : Fin n) :
    let P := edgeDataMeasure p (parametricProbMatrix F θ)
    ∑ e : Pair n, ∫ Y, (∫ v, scoreAttack F θ v Y k e ∂M Y) ∂P ≤
      4 * κ₁ * (n : ℝ) * p * ε * (∫ Y, (∫ v, |v k - θ k| ∂M Y) ∂P) +
        4 * κ₁ * ((n : ℝ) - 1) * δ + 2 * κ₁ * (n : ℝ)⁻¹ := by
  intro P
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp0 : 0 < p := lt_trans (by positivity) hp_lo
  have hn16 : 16 ≤ n := sixteen_le_of_six_mul_log_div_lt hn hp_lo hp1
  have hparam := sum_integral_scoreAttack_le_of_edgeSwapAdj_param hn hF hp0 hp1 hε0.le hε1.le
    hδ0 (by norm_num : (1 : ℝ) < 2) hθ hM_prob hM_dp hM_bdd k
  have hnp : 6 * Real.log n < (n : ℝ) * p := by
    have h1 := mul_lt_mul_of_pos_left hp_lo hn_pos
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at h1
  have hlog16 : 4 * Real.log 2 ≤ Real.log n := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (by exact_mod_cast hn16 : (16 : ℝ) ≤ n)
    rwa [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at h1
  have hexp_le : Real.exp (-(((2 - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (2 - 1) / 3)))) ≤
      (2 * (n : ℝ) ^ 2)⁻¹ := by
    have h1 : Real.log (2 * (n : ℝ) ^ 2) ≤
        ((2 - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (2 - 1) / 3)) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hn_pos.ne'), Real.log_pow]
      push_cast
      have hfrac : ((2 - 1 : ℝ) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (2 - 1) / 3)) =
          (3 / 8 : ℝ) * ((n : ℝ) * p) := by ring
      linarith
    calc Real.exp (-(((2 - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (2 - 1) / 3))))
        ≤ Real.exp (-Real.log (2 * (n : ℝ) ^ 2)) := Real.exp_le_exp.mpr (neg_le_neg h1)
      _ = (2 * (n : ℝ) ^ 2)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
  have htail_bd : 4 * κ₁ * (n : ℝ) * ε *
      Real.exp (-(((2 - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (2 - 1) / 3)))) ≤
      2 * κ₁ * (n : ℝ)⁻¹ := by
    have hκ := hF.κ₁_pos
    calc 4 * κ₁ * (n : ℝ) * ε *
          Real.exp (-(((2 - 1) ^ 2 * ((n : ℝ) * p)) / (2 * (1 + (2 - 1) / 3))))
        ≤ 4 * κ₁ * (n : ℝ) * 1 * (2 * (n : ℝ) ^ 2)⁻¹ := by
          refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (by positivity)
          have h4 : 0 ≤ 4 * κ₁ * (n : ℝ) := by positivity
          nlinarith
      _ = 2 * κ₁ * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']; ring
  linarith [hparam, htail_bd]

/-- **Unbounded-mechanism soundness counterexample (Formalization Note 3(c))**: without
`|v i| ≤ 1` a.e., standalone Proposition 2.3 (`2_Edge_Privacy.tex`) fails for every `n ≥ 2`,
`0 < δ ≤ 1`, and `0 < ε < (16 * n)⁻¹`. -/
theorem not_prop_ranking_attack_soundness_unbounded {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε_small : ε < (16 * (n : ℝ))⁻¹) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (M : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n))),
      (∀ Y, IsProbabilityMeasure (M Y)) ∧
      IsRelDifferentiallyPrivate EdgeAdjacent M ε δ ∧
      (∀ Y, Integrable (fun v ↦ ‖WithLp.ofLp v‖) (M Y)) ∧
      let P := edgeDataMeasure 1 (parametricProbMatrix logisticLink (0 : EuclideanSpace ℝ (Fin n)))
      4 * (2 : ℝ) * (n : ℝ) * 1 * ε * (∫ Y, (∫ v, |v ⟨0, by omega⟩ - 0| ∂M Y) ∂P) +
        4 * (2 : ℝ) * ((n : ℝ) - 1) * δ + 2 * (2 : ℝ) * (n : ℝ)⁻¹ <
      ∑ e : Pair n, ∫ Y, (∫ v, scoreAttack logisticLink 0 v Y ⟨0, by omega⟩ e ∂M Y) ∂P := by
  have hn_pos : (0 : ℝ) < n := by positivity
  let k0 : Fin n := ⟨0, by omega⟩; let e0 : Pair n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  let C : ℝ := 8 * ((n : ℝ) - 1) * δ + 4 * (n : ℝ)⁻¹
  have hC_nn : 0 ≤ C := by
    have : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n)); positivity
  have hε_bd : 16 * (n : ℝ) * ε < 1 := by
    have h1 := mul_lt_mul_of_pos_left hε_small (show (0 : ℝ) < 16 * n by positivity)
    rwa [mul_inv_cancel₀ (by positivity)] at h1
  let gap : ℝ := 1 / 4 - 4 * (n : ℝ) * ε; have hgap : 0 < gap := by dsimp [gap]; linarith
  let R : ℝ := (C + 1) / (δ * gap); have hR_pos : 0 < R := by positivity
  let vR : EuclideanSpace ℝ (Fin n) := R • EuclideanSpace.basisFun (Fin n) ℝ k0
  let w : EdgeDataset n → ℝ := fun Y ↦ if Y e0 = .firstWins then δ else 0
  have hw : ∀ Y, 0 ≤ w Y ∧ w Y ≤ δ := fun Y ↦ by dsimp [w]; split_ifs <;> constructor <;> linarith
  let M : EdgeDataset n → Measure (EuclideanSpace ℝ (Fin n)) := fun Y ↦
    ENNReal.ofReal (w Y) • Measure.dirac vR + ENNReal.ofReal (1 - w Y) • Measure.dirac 0
  have hM_prob : ∀ Y, IsProbabilityMeasure (M Y) := fun Y ↦ ⟨by
    simp only [M, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (hw Y).1 (by linarith [(hw Y).2]),
      show w Y + (1 - w Y) = 1 by ring, ENNReal.ofReal_one]⟩
  have hM_dp : IsRelDifferentiallyPrivate EdgeAdjacent M ε δ := fun Y Y' _ ↦ by
    have _ := hM_prob Y; have _ := hM_prob Y'
    rw [isApproxIndistinguishable_iff_forall]; intro E hE
    have h1 : ∀ A : EdgeDataset n, (M A).real E =
        w A * (E.indicator (fun _ ↦ (1 : ℝ)) vR) +
          (1 - w A) * (E.indicator (fun _ ↦ (1 : ℝ)) 0) := fun A ↦ by
      rw [Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw A).1,
        ENNReal.toReal_ofReal (by linarith [(hw A).2]),
        Measure.dirac_apply' _ hE, Measure.dirac_apply' _ hE]
      by_cases hv : vR ∈ E <;> by_cases h0 : (0 : _) ∈ E <;> simp [hv, h0]
    rw [approxIndistinguishableReal_iff, h1 Y, h1 Y']
    set a := E.indicator (fun _ ↦ (1 : ℝ)) vR; set b := E.indicator (fun _ ↦ (1 : ℝ)) 0
    have ha : 0 ≤ a ∧ a ≤ 1 := by by_cases h : vR ∈ E <;> simp [a, h]
    have hb : 0 ≤ b ∧ b ≤ 1 := by by_cases h : (0 : EuclideanSpace ℝ (Fin n)) ∈ E <;> simp [b, h]
    have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε0.le
    have hY := hw Y; have hY' := hw Y'
    rcases le_total a b with h | h <;> constructor <;>
      nlinarith [show 0 ≤ w Y * a + (1 - w Y) * b by nlinarith,
        show 0 ≤ w Y' * a + (1 - w Y') * b by nlinarith]
  have hM_int_of : ∀ (Y : EdgeDataset n) (g : EuclideanSpace ℝ (Fin n) → ℝ), Measurable g →
      Integrable g (M Y) ∧ ∫ v, g v ∂M Y = w Y * g vR + (1 - w Y) * g 0 := fun Y g hg ↦ by
    have h1 := (integrable_dirac' hg.stronglyMeasurable eNorm_lt_top (a := vR)).smul_measure
      (c := ENNReal.ofReal (w Y)) ENNReal.ofReal_ne_top
    have h2 := (integrable_dirac' hg.stronglyMeasurable eNorm_lt_top (a := 0)).smul_measure
      (c := ENNReal.ofReal (1 - w Y)) ENNReal.ofReal_ne_top
    exact ⟨h1.add_measure h2, by
      rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ hg.stronglyMeasurable, integral_dirac' _ _ hg.stronglyMeasurable,
        ENNReal.toReal_ofReal (hw Y).1, ENNReal.toReal_ofReal (by linarith [(hw Y).2]),
        smul_eq_mul, smul_eq_mul]⟩
  set ρ0 := parametricProbMatrix logisticLink (0 : EuclideanSpace ℝ (Fin n))
  set P := edgeDataMeasure 1 ρ0; have hF := isRegularLink_logisticLink
  have hρ := isPairwiseProbMatrix_parametric hF (0 : EuclideanSpace ℝ (Fin n))
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_edgeDataMeasure zero_le_one le_rfl hρ
  have _ := fun e : Pair n ↦
    isProbabilityMeasure_edgePairLaw zero_le_one le_rfl (hρ.nonneg e.fst e.snd) (hρ.le_one _ _)
  have hvk0 : vR k0 = R := by simp [vR, EuclideanSpace.basisFun_apply]
  have hind : ∀ c : ℝ, ∫ Y, w Y * c ∂P = δ * c / 2 := fun c ↦ by
    have hP_e0 : P.real {Y | Y e0 = .firstWins} = 1 / 2 := by
      rw [show {Y : EdgeDataset n | Y e0 = .firstWins} = Function.eval e0 ⁻¹' {.firstWins} from rfl,
        Measure.real, ← Measure.map_apply (measurable_pi_apply e0) MeasurableSet.of_discrete,
        show Measure.map (Function.eval e0) P = edgePairLaw 1 (ρ0 e0.fst e0.snd) from by
          rw [show P = Measure.pi fun e : Pair n ↦ edgePairLaw 1 (ρ0 e.fst e.snd) from
            edgeDataMeasure_def _ _]
          exact (measurePreserving_eval (fun e ↦ edgePairLaw 1 (ρ0 e.fst e.snd)) e0).map_eq,
        show ρ0 e0.fst e0.snd = 1 / 2 by simp [ρ0, parametricProbMatrix_def, hF.apply_zero]]
      simpa [Measure.real] using (edgePairLaw_real_singleton zero_le_one le_rfl
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).2.1
    rw [show (fun Y : EdgeDataset n ↦ w Y * c) = {Y | Y e0 = .firstWins}.indicator (fun _ ↦ δ * c)
        by ext Y; dsimp [w]; by_cases h : Y e0 = .firstWins <;> simp [h],
      integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, hP_e0]; ring
  have hRHS : ∫ Y, (∫ v, |v k0 - 0| ∂M Y) ∂P = δ * R / 2 := by
    have hin : ∀ Y, ∫ v, |v k0 - 0| ∂M Y = w Y * R := fun Y ↦ by
      have hm : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ |v k0 - 0|) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k0).sub continuous_const).abs.measurable
      rw [(hM_int_of Y _ hm).2]; simp [hvk0, abs_of_pos hR_pos]
    simp_rw [hin]; exact hind R
  have hmeas_sc : ∀ (Y : EdgeDataset n) (e : Pair n),
      Measurable fun v : EuclideanSpace ℝ (Fin n) ↦ scoreAttack logisticLink 0 v Y k0 e :=
    fun Y e ↦ ((((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k0).sub continuous_const).neg.mul
      continuous_const).mul continuous_const).measurable
  have hLHS_other : ∀ e : Pair n, e ≠ e0 →
      ∫ Y, (∫ v, scoreAttack logisticLink 0 v Y k0 e ∂M Y) ∂P = 0 := fun e he ↦ by
    set f : EdgeDataset n → ℝ := fun Y ↦ -(w Y * R) * pairDiffVec e k0
    simp_rw [show ∀ Y, ∫ v, scoreAttack logisticLink 0 v Y k0 e ∂M Y =
        f Y * edgeTermScore logisticLink (Y e) e 0 from fun Y ↦ by
      rw [(hM_int_of Y _ (hmeas_sc Y e)).2]
      simp only [scoreAttack_def, f, hvk0, PiLp.zero_apply, sub_zero, neg_zero, zero_mul, mul_zero,
        add_zero]; ring]
    rw [integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]
    set μe := edgePairLaw 1 (ρ0 e.fst e.snd)
    rw [← sum_edgePairLaw_avg (μe := μe) (fun Y ↦ f Y * edgeTermScore logisticLink (Y e) e 0),
      show ∑ Y : EdgeDataset n, ∑ y' : EdgeObs, P.real {Y} * μe.real {y'} *
            (f Y * edgeTermScore logisticLink (Y e) e 0) =
          ∑ Y : EdgeDataset n, ∑ y' : EdgeObs, P.real {Y} * μe.real {y'} *
            (f (Function.update Y e y') * edgeTermScore logisticLink (Y e) e 0) from
        Finset.sum_congr rfl fun Y _ ↦ Finset.sum_congr rfl fun y' _ ↦ by
          simp only [f, w, Function.update_of_ne he.symm],
      edgeDataMeasure_swap_sum zero_le_one le_rfl hρ e
        (fun Z o ↦ f Z * edgeTermScore logisticLink o e 0)]
    exact Finset.sum_eq_zero fun Z _ ↦ by
      rw [show ∑ o : EdgeObs, μe.real {o} * (f Z * edgeTermScore logisticLink o e 0) =
          f Z * ∑ o : EdgeObs, μe.real {o} * edgeTermScore logisticLink o e 0 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        show μe = edgePairLaw 1 (logisticLink ((0 : EuclideanSpace ℝ (Fin n)) e.fst -
          (0 : EuclideanSpace ℝ (Fin n)) e.snd)) by simp [μe, ρ0, parametricProbMatrix_def],
        edgePairLaw_score_mean hF zero_le_one le_rfl 0 e, mul_zero, mul_zero]
  have hLHS_e0 : ∫ Y, (∫ v, scoreAttack logisticLink 0 v Y k0 e0 ∂M Y) ∂P = δ * R / 4 := by
    simp_rw [show ∀ Y, ∫ v, scoreAttack logisticLink 0 v Y k0 e0 ∂M Y = w Y * (R / 2) from
      fun Y ↦ by
        rw [(hM_int_of Y _ (hmeas_sc Y e0)).2]; by_cases hY : Y e0 = .firstWins
        · rw [scoreAttack_of_fst_eq hF 0 vR Y k0 (by simp [hY]) (by simp [e0, k0, Pair.fst_def]),
            scoreAttack_of_fst_eq hF 0 0 Y k0 (by simp [hY]) (by simp [e0, k0, Pair.fst_def])]
          simp only [hY, ↓reduceIte, PiLp.zero_apply, sub_zero, sub_self, hvk0, hF.apply_zero,
            deriv_logisticLink_zero]; ring
        · simp [w, hY, scoreAttack_def]]
    rw [hind (R / 2)]; ring
  refine ⟨M, hM_prob, hM_dp, fun Y ↦ (hM_int_of Y _ (continuous_norm.comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))).measurable).1, ?_⟩
  change 4 * (2 : ℝ) * (n : ℝ) * 1 * ε * (∫ Y, (∫ v, |v k0 - 0| ∂M Y) ∂P) +
      4 * (2 : ℝ) * ((n : ℝ) - 1) * δ + 2 * (2 : ℝ) * (n : ℝ)⁻¹ <
    ∑ e : Pair n, ∫ Y, (∫ v, scoreAttack logisticLink 0 v Y k0 e ∂M Y) ∂P
  rw [Finset.sum_eq_single e0 (fun e _ he ↦ hLHS_other e he) (fun h ↦ absurd (Finset.mem_univ _) h),
    hLHS_e0, hRHS]
  have hdR : δ * R * gap = C + 1 := by dsimp only [R]; field_simp [hδ0.ne', hgap.ne']
  dsimp only [C, gap] at hdR ⊢; linarith


end Papers.arxiv_2507_09388
