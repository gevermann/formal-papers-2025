module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Zhiying Wang, "Balancing
   Client Participation in Federated Learning Using AoI", arXiv:2505.05099 (v1),
   https://arxiv.org/abs/2505.05099. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/


public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2505_05099.ConvergencePrelims

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_05099.AppendixLemmas

/-!
# Convergence Analysis of Federated Averaging under General Client Selection

Formalization of the multi-round federated averaging convergence upper bound
under general partial client participation for arXiv:2505.05099v1 (*Balancing Client Participation
in Federated Learning Using AoI*, Alireza Javani and Zhiying Wang), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2505_05099.th1_convergence_bound_of_skew_ineq`: `T`-round expected objective
  suboptimality upper bound in cleared-denominator selection-skew form (covering `Γ ≥ 0`).
- `Papers.arxiv_2505_05099.trajectorySelectionSkew_ge_of_indep`: automatic trajectory-skew lower
  bound for oblivious selection rounds where `w_t ⟂ᵢ θ^t`.
- `Papers.arxiv_2505_05099.th1_convergence_bound`: `T`-round expected objective suboptimality
  upper bound stated directly via `selectionSkew` and `trajectorySelectionSkew` when
  `0 < localGlobalGap`.

## Source correspondence

Compiled `main.tex` (`arXiv:2505.05099v1`):
- Theorem 1 (`\label{th1}`, `main.tex:668-676`, proof `1465-1588`).

## Formalization Notes

Theorem 1 (`\label{th1}`, `main.tex:668-676`) omits Assumptions 2–3, `K > 1`, `0 < μ ≤ L`,
`0 < ρ_min`, weight normalization, and writes `θ(t)` for `θ(T)`. Because global bounded stochastic
gradients contradict global `μ`-strong convexity (`no_global_bounded_grad_of_strongConvex`),
Assumption 4 is scoped to the `T`-round iterates. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_05099

open MeasureTheory ProbabilityTheory Finset TauCeti Filter Topology
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Multi-Round Federated Convergence Proof -/
section ConvergenceProof

private lemma unroll_linear_recurrence {K : ℕ} {x rhoMin u₀ δ : ℝ} (hx_pos : 0 < x)
    (hx_le : x ≤ 1 / (4 * (K : ℝ) * ((K : ℝ) + 1))) (hK : 1 < K) (hrho : 0 < rhoMin)
    (hu₀ : 0 ≤ u₀) (hδ : 0 ≤ δ) {u : ℕ → ℝ} (hu_zero : u 0 = u₀)
    (hstep : ∀ k < K, u (k + 1) ≤ (1 - x) * u k - x * rhoMin * u₀ + δ) :
    u K ≤ (1 - x * (((K : ℝ) - 1 / 4) + ((K : ℝ) - 1) * rhoMin)) * u₀ + (K : ℝ) * δ := by
  have hK2 : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK; set r := 1 - x
  have hr_nn : 0 ≤ r := by linarith [hx_le.trans (one_div_le_one_div_of_le (by norm_num)
    (show 24 ≤ 4 * (K : ℝ) * ((K : ℝ) + 1) by nlinarith))]
  have hpow_tel : ∀ k : ℕ, r ^ k = 1 - x * ∑ j ∈ range k, r ^ j := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [sum_range_succ, mul_add, pow_succ, ih]; dsimp only [r]; ring
  have hunroll : ∀ k ≤ K, u k ≤ (r ^ k - x * rhoMin * ∑ j ∈ range k, r ^ j) * u₀ +
      (∑ j ∈ range k, r ^ j) * δ := fun k hk ↦ by
    induction k with | zero => simp [hu_zero] | succ k ih =>
      have hkl := Nat.lt_of_succ_le hk; have h2 := mul_le_mul_of_nonneg_left (ih hkl.le) hr_nn
      have hs : ∑ j ∈ range (k + 1), r ^ j = r * (∑ j ∈ range k, r ^ j) + 1 := by
        rw [sum_range_succ', mul_sum, pow_zero]
        exact congrArg (· + 1) (sum_congr rfl fun j _ ↦ pow_succ' r j)
      have := hstep k hkl; rw [hs, pow_succ']; dsimp only [r] at h2 ⊢; linarith
  have hbern : ∀ j : ℕ, 1 - (j : ℝ) * x ≤ r ^ j := fun j ↦ by
    induction j with | zero => simp | succ j ih =>
      have hm := mul_le_mul_of_nonneg_right ih hr_nn; rw [pow_succ]; push_cast
      dsimp only [r] at hm ⊢; nlinarith [show 0 ≤ (j : ℝ) * x ^ 2 by positivity]
  set S_r := ∑ j ∈ range K, r ^ j; have hK_ne : (K : ℝ) ≠ 0 := by linarith
  have hS_up : S_r ≤ K :=
    (sum_le_sum fun _ _ ↦ pow_le_one₀ hr_nn (by dsimp only [r]; linarith)).trans_eq (by simp)
  have hS_lo : (K : ℝ) - 1 / 4 ≤ S_r := by
    refine (show (K : ℝ) - 1 / 4 = ∑ _j ∈ range K, (1 - 1 / (4 * (K : ℝ))) by
      simp; field_simp [hK_ne]).trans_le (sum_le_sum fun j hj ↦ ?_)
    have hj1 : (j : ℝ) + 1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
    have hjx : (j : ℝ) * x ≤ 1 / (4 * (K : ℝ)) := ((mul_le_mul_of_nonneg_right
      (show (j : ℝ) ≤ (K : ℝ) + 1 by linarith) hx_pos.le).trans (mul_le_mul_of_nonneg_left
      hx_le (by positivity))).trans_eq (by field_simp [hK_ne, show (K : ℝ) + 1 ≠ 0 by linarith])
    linarith [hbern j]
  have huK := hunroll K le_rfl; rw [hpow_tel K] at huK
  have h1 : 1 - x * S_r - x * rhoMin * S_r ≤
      1 - x * (((K : ℝ) - 1 / 4) + ((K : ℝ) - 1) * rhoMin) := by
    nlinarith [hx_pos, mul_le_mul_of_nonneg_left hS_lo (show 0 ≤ 1 + rhoMin by linarith)]
  change u K ≤ (1 - x * S_r - x * rhoMin * S_r) * u₀ + S_r * δ at huK
  linarith [huK, mul_le_mul_of_nonneg_right h1 hu₀, mul_le_mul_of_nonneg_right hS_up hδ]

private lemma inner_step_pointwise_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ η : ℝ} {K : ℕ} (hμ : 0 < μ) (hη : 0 < η) (hK : 0 < K) {F_i : E → ℝ} {gradF_i : E → E}
    (hSmooth : HasLipschitzGrad L F_i gradF_i) (hConv : StrongConvexOn Set.univ μ F_i)
    (θ_curr y_ik bar_yk θStar : E) : -2 * η * ⟪bar_yk - θStar, gradF_i y_ik⟫ ≤
      -η * μ * ‖y_ik - θStar‖ ^ 2 - 2 * η * (F_i θ_curr - F_i θStar) +
        (2 / (K : ℝ)) * ‖bar_yk - θ_curr‖ ^ 2 + (3 / (K : ℝ)) * ‖y_ik - θ_curr‖ ^ 2 +
        (K : ℝ) * η ^ 2 * ‖gradF_i y_ik‖ ^ 2 + (K : ℝ) * η ^ 2 * ‖gradF_i θ_curr‖ ^ 2 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK; have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  rw [show bar_yk - θStar = (bar_yk - y_ik) + (y_ik - θStar) by abel, inner_add_left, mul_add]
  have hyoung : ∀ a b : ℝ, 2 * η * (a * b) ≤ (1 / (K : ℝ)) * a ^ 2 + (K : ℝ) * η ^ 2 * b ^ 2 :=
    fun a b ↦ by
      have hd := div_le_div_of_nonneg_right (show (K : ℝ) * (2 * η * (a * b)) ≤
        a ^ 2 + (K : ℝ) ^ 2 * η ^ 2 * b ^ 2 by nlinarith [sq_nonneg (a - (K : ℝ) * η * b)])
        hK_pos.le
      rwa [show (K : ℝ) * (2 * η * (a * b)) / (K : ℝ) = 2 * η * (a * b) by field_simp [hK_ne],
        show (a ^ 2 + (K : ℝ) ^ 2 * η ^ 2 * b ^ 2) / (K : ℝ) =
          (1 / (K : ℝ)) * a ^ 2 + (K : ℝ) * η ^ 2 * b ^ 2 by field_simp [hK_ne]] at hd
  have hy1 : -2 * η * ⟪bar_yk - y_ik, gradF_i y_ik⟫ ≤
      (1 / (K : ℝ)) * ‖bar_yk - y_ik‖ ^ 2 + (K : ℝ) * η ^ 2 * ‖gradF_i y_ik‖ ^ 2 := by
    have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm (bar_yk - y_ik) (gradF_i y_ik))
    linarith [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * η),
      hyoung ‖bar_yk - y_ik‖ ‖gradF_i y_ik‖]
  have htri : ‖bar_yk - y_ik‖ ^ 2 ≤ 2 * ‖bar_yk - θ_curr‖ ^ 2 + 2 * ‖y_ik - θ_curr‖ ^ 2 := by
    rw [show bar_yk - y_ik = (bar_yk - θ_curr) - (y_ik - θ_curr) by abel]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (bar_yk - θ_curr) (y_ik - θ_curr)) 2,
      sq_nonneg (‖bar_yk - θ_curr‖ - ‖y_ik - θ_curr‖)]
  have hsc1 : -2 * η * ⟪y_ik - θStar, gradF_i y_ik⟫ ≤
      -2 * η * (F_i y_ik - F_i θStar) - η * μ * ‖y_ik - θStar‖ ^ 2 := by
    have h1 := hConv.add_inner_add_half_le_of_hasFDerivAt (hSmooth.hasFDerivAt y_ik) θStar
    rw [show ⟪gradF_i y_ik, θStar - y_ik⟫ = -⟪y_ik - θStar, gradF_i y_ik⟫ by
      rw [real_inner_comm, ← inner_neg_left, neg_sub], norm_sub_rev] at h1; nlinarith
  have hsc2 : -2 * η * (F_i y_ik - F_i θ_curr) ≤
      (1 / (K : ℝ)) * ‖y_ik - θ_curr‖ ^ 2 + (K : ℝ) * η ^ 2 * ‖gradF_i θ_curr‖ ^ 2 := by
    have h1 := hConv.add_inner_add_half_le_of_hasFDerivAt (hSmooth.hasFDerivAt θ_curr) y_ik
    have h2 := (neg_le_abs _).trans (abs_real_inner_le_norm (gradF_i θ_curr) (y_ik - θ_curr))
    linarith [mul_le_mul_of_nonneg_left (show -(F_i y_ik - F_i θ_curr) ≤ ‖gradF_i θ_curr‖ *
      ‖y_ik - θ_curr‖ by linarith [h1, h2, show 0 ≤ μ / 2 * ‖y_ik - θ_curr‖ ^ 2 by positivity])
      (by positivity : 0 ≤ 2 * η), hyoung ‖y_ik - θ_curr‖ ‖gradF_i θ_curr‖]
  nlinarith [mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 1 / (K : ℝ)),
    show (1 / (K : ℝ)) * (2 * ‖bar_yk - θ_curr‖ ^ 2 + 2 * ‖y_ik - θ_curr‖ ^ 2) =
      (2 / (K : ℝ)) * ‖bar_yk - θ_curr‖ ^ 2 + (2 / (K : ℝ)) * ‖y_ik - θ_curr‖ ^ 2 by ring,
    show (2 / (K : ℝ)) * ‖y_ik - θ_curr‖ ^ 2 + (1 / (K : ℝ)) * ‖y_ik - θ_curr‖ ^ 2 =
      (3 / (K : ℝ)) * ‖y_ik - θ_curr‖ ^ 2 by ring]

section MeasSpaceVars
variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_norm_sq {V : Ω → E} (hV : MemLp V 2 P) :
    Integrable (fun ω ↦ ‖V ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV

private lemma memLp_smul_of_ae_mem_Icc [NormedSpace ℝ E] {w_i : Ω → ℝ} {V : Ω → E}
    (hw_meas : AEStronglyMeasurable w_i P) (hw_bdd : ∀ᵐ ω ∂P, w_i ω ∈ Set.Icc (0 : ℝ) 1)
    (hV : MemLp V 2 P) : MemLp (fun ω ↦ w_i ω • V ω) 2 P :=
  hV.norm.mono' (hw_meas.smul hV.aestronglyMeasurable) <| hw_bdd.mono fun ω hω ↦ by
    rw [norm_smul, Real.norm_of_nonneg hω.1]; exact mul_le_of_le_one_left (norm_nonneg _) hω.2

section InnerProd
variable [InnerProductSpace ℝ E]

private lemma integrable_inner_of_memLp {U W : Ω → E} (hU : MemLp U 2 P) (hW : MemLp W 2 P) :
    Integrable (fun ω ↦ ⟪U ω, W ω⟫) P :=
  ((integrable_norm_sq hU).add (integrable_norm_sq hW)).mono'
    (hU.aestronglyMeasurable.inner hW.aestronglyMeasurable) (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      nlinarith [abs_real_inner_le_norm (U ω) (W ω), sq_nonneg (‖U ω‖ - ‖W ω‖)])

private lemma memLp_grad_of_lipschitz [IsProbabilityMeasure P] {L : ℝ} {F_i : E → ℝ}
    {gradF_i : E → E} (hSmooth : HasLipschitzGrad L F_i gradF_i) {V : Ω → E} (hV : MemLp V 2 P) :
    MemLp (fun ω ↦ gradF_i (V ω)) 2 P :=
  ((memLp_const ‖gradF_i 0‖).add (hV.norm.const_mul L)).mono'
    (hSmooth.continuous_grad.comp_aestronglyMeasurable hV.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ by
      have hlip := hSmooth.lipschitz (V ω) 0; rw [sub_zero] at hlip
      exact ((norm_add_le (gradF_i 0) (gradF_i (V ω) - gradF_i 0)).trans' (by simp)).trans
        (add_le_add le_rfl hlip))

private lemma integrable_sub_of_lipschitz_isMin [IsProbabilityMeasure P] {L : ℝ} {F_i : E → ℝ}
    {gradF_i : E → E} {θLocalStar_i : E} (hSmooth : HasLipschitzGrad L F_i gradF_i)
    (hMin : IsMinOn F_i Set.univ θLocalStar_i) {V : Ω → E} (hV : MemLp V 2 P) :
    Integrable (fun ω ↦ F_i (V ω) - F_i θLocalStar_i) P :=
  ((integrable_norm_sq (hV.sub (memLp_const θLocalStar_i))).const_mul (L / 2)).mono'
    ((hSmooth.continuous.comp_aestronglyMeasurable hV.aestronglyMeasurable).sub
      aestronglyMeasurable_const) (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (local_sub_nonneg_of_isMin hMin (V ω))]
        exact hSmooth.sub_le_half_mul_norm_sub_sq_of_isMin hMin (V ω))
end InnerProd

private lemma measurable_fedAvgLocal [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ξ] {n K : ℕ} {gradStoch : Fin n → E → Ξ → E}
    (hSM : ∀ i : Fin n, Measurable (Function.uncurry (gradStoch i))) (η : ℝ) (i : Fin n)
    (k : ℕ) : Measurable fun p : E × (Fin K → Ξ) ↦ fedAvgLocal gradStoch p.1 η p.2 i k := by
  induction k with | zero => simpa only [fedAvgLocal_zero] using measurable_fst | succ k ih =>
    by_cases hk : k < K
    · rw [show (fun p : E × (Fin K → Ξ) ↦ fedAvgLocal gradStoch p.1 η p.2 i (k + 1)) = fun p ↦
        fedAvgLocal gradStoch p.1 η p.2 i k -
          η • gradStoch i (fedAvgLocal gradStoch p.1 η p.2 i k) (p.2 ⟨k, hk⟩) from
        funext fun p ↦ fedAvgLocal_succ_of_lt _ _ _ _ _ hk]
      exact ih.sub (((hSM i).comp
        (ih.prodMk ((measurable_pi_apply (⟨k, hk⟩ : Fin K)).comp measurable_snd))).const_smul η)
    · rwa [show (fun p : E × (Fin K → Ξ) ↦ fedAvgLocal gradStoch p.1 η p.2 i (k + 1)) =
        fun p ↦ fedAvgLocal gradStoch p.1 η p.2 i k from
        funext fun p ↦ fedAvgLocal_succ_of_not_lt _ _ _ _ _ hk]

private lemma integral_indep_hasLaw_eq {α : Type*} [MeasurableSpace α] [MeasurableSpace Ξ]
    [IsProbabilityMeasure P] {μ_batch : Measure Ξ} [IsProbabilityMeasure μ_batch] {Z : Ω → α}
    {B : Ω → Ξ} (hZ : AEMeasurable Z P) (hLaw : HasLaw B μ_batch P) (hIndep : Z ⟂ᵢ[P] B)
    {φ : α × Ξ → ℝ} (hφ_meas : AEStronglyMeasurable φ ((P.map Z).prod μ_batch))
    (hφ_int : Integrable (fun ω ↦ φ (Z ω, B ω)) P) : Integrable φ ((P.map Z).prod μ_batch) ∧
      ∫ ω, φ (Z ω, B ω) ∂P = ∫ z, (∫ b, φ (z, b) ∂μ_batch) ∂(P.map Z) := by
  have hZB := hZ.prodMk hLaw.aemeasurable
  have hmap : P.map (fun ω ↦ (Z ω, B ω)) = (P.map Z).prod μ_batch := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ hLaw.aemeasurable).mp hIndep, hLaw.map_eq]
  have hφ_m : AEStronglyMeasurable φ (P.map (fun ω ↦ (Z ω, B ω))) := by rwa [hmap]
  have hint : Integrable φ ((P.map Z).prod μ_batch) := by
    rw [← hmap]; exact (integrable_map_measure hφ_m hZB).mpr hφ_int
  exact ⟨hint, by rw [← integral_map hZB hφ_m, hmap, integral_prod _ hint]⟩

private lemma grad_norm_sq_le_of_unbiased [InnerProductSpace ℝ E] [MeasurableSpace Ξ]
    {μ_batch : Measure Ξ} [IsProbabilityMeasure μ_batch] {G : ℝ} {gradF_i : E → E}
    {gradStoch_i : E → Ξ → E} {θ : E} (hStochMem : MemLp (gradStoch_i θ) 2 μ_batch)
    (hUnbiased : ∫ b, gradStoch_i θ b ∂μ_batch = gradF_i θ)
    (hBound : ∫ b, ‖gradStoch_i θ b‖ ^ 2 ∂μ_batch ≤ G ^ 2) : ‖gradF_i θ‖ ^ 2 ≤ G ^ 2 := by
  have hv := variance_nonneg (fun b ↦ ‖gradStoch_i θ b‖) μ_batch
  rw [ProbabilityTheory.variance_eq_sub hStochMem.norm] at hv; simp only [Pi.pow_apply] at hv
  exact ((pow_le_pow_left₀ (norm_nonneg _)
    (hUnbiased ▸ norm_integral_le_integral_norm _) 2).trans (by linarith only [hv])).trans hBound

private lemma memLp_gradStoch_of_indep [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] [MeasurableSpace Ξ]
    {μ_batch : Measure Ξ} [IsProbabilityMeasure μ_batch] {L σ : ℝ} {F_i : E → ℝ} {gradF_i : E → E}
    {gradStoch_i : E → Ξ → E} (hSmooth : HasLipschitzGrad L F_i gradF_i)
    (hMeas : Measurable (Function.uncurry gradStoch_i))
    (hStochMem : ∀ θ : E, MemLp (gradStoch_i θ) 2 μ_batch)
    (hVar : ∀ θ : E, ∫ b, ‖gradStoch_i θ b - gradF_i θ‖ ^ 2 ∂μ_batch ≤ σ ^ 2)
    {V : Ω → E} {B : Ω → Ξ} (hV_meas : AEMeasurable V P) (hV_mem : MemLp V 2 P)
    (hLaw : HasLaw B μ_batch P) (hIndep : V ⟂ᵢ[P] B) :
    MemLp (fun ω ↦ gradStoch_i (V ω) (B ω)) 2 P := by
  have hVB := hV_meas.prodMk hLaw.aemeasurable
  have hmap : P.map (fun ω ↦ (V ω, B ω)) = (P.map V).prod μ_batch := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hV_meas hLaw.aemeasurable).mp hIndep, hLaw.map_eq]
  have hφ_m : Measurable (fun p : E × Ξ ↦ ‖gradStoch_i p.1 p.2‖ ^ 2) := (hMeas.norm).pow_const 2
  have hgV_int := integrable_norm_sq (memLp_grad_of_lipschitz hSmooth hV_mem)
  have hφ_prod :
      Integrable (fun p : E × Ξ ↦ ‖gradStoch_i p.1 p.2‖ ^ 2) ((P.map V).prod μ_batch) := by
    refine (integrable_prod_iff hφ_m.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun z ↦ integrable_norm_sq (hStochMem z), ?_⟩
    have hdm : Measurable (fun z : E ↦ 2 * σ ^ 2 + 2 * ‖gradF_i z‖ ^ 2) :=
      measurable_const.add (((hSmooth.continuous_grad.measurable.norm).pow_const 2).const_mul 2)
    refine ((integrable_map_measure hdm.aestronglyMeasurable hV_meas).mpr
      ((integrable_const (2 * σ ^ 2)).add (hgV_int.const_mul 2))).mono'
      hφ_m.aestronglyMeasurable.norm.integral_prod_right' (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hz2 : Integrable (fun b ↦ 2 * ‖gradStoch_i z b - gradF_i z‖ ^ 2) μ_batch :=
          (integrable_norm_sq ((hStochMem z).sub (memLp_const (gradF_i z)))).const_mul 2
        have hint : ∫ b, ‖‖gradStoch_i z b‖ ^ 2‖ ∂μ_batch ≤
            ∫ b, (2 * ‖gradStoch_i z b - gradF_i z‖ ^ 2 + 2 * ‖gradF_i z‖ ^ 2) ∂μ_batch :=
          integral_mono (integrable_norm_sq (hStochMem z)).norm (hz2.add (integrable_const _))
            fun b ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
              nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (show ‖gradStoch_i z b‖ ≤
                ‖gradStoch_i z b - gradF_i z‖ + ‖gradF_i z‖ by
                  simpa using norm_add_le (gradStoch_i z b - gradF_i z) (gradF_i z)) 2,
                sq_nonneg (‖gradStoch_i z b - gradF_i z‖ - ‖gradF_i z‖)]
        rw [integral_add hz2 (integrable_const _), integral_const_mul, integral_const,
          probReal_univ, one_smul] at hint; dsimp only at hint ⊢; linarith only [hint, hVar z])
  have hφ_int : Integrable (fun ω ↦ ‖gradStoch_i (V ω) (B ω)‖ ^ 2) P := by
    have hm : AEStronglyMeasurable (fun p : E × Ξ ↦ ‖gradStoch_i p.1 p.2‖ ^ 2)
        (P.map (fun ω ↦ (V ω, B ω))) := by rw [hmap]; exact hφ_m.aestronglyMeasurable
    exact (integrable_map_measure hm hVB).mp (by rwa [hmap])
  exact (memLp_two_iff_integrable_sq_norm
    (hMeas.comp_aemeasurable hVB).aestronglyMeasurable).mpr hφ_int

private lemma integral_weight_mul_gradStoch_sq_le [MeasurableSpace E] [BorelSpace E]
    [IsProbabilityMeasure P] [MeasurableSpace Ξ]
    {μ_batch : Measure Ξ} [IsProbabilityMeasure μ_batch] {G : ℝ} {gradStoch_i : E → Ξ → E}
    (hSM : Measurable (Function.uncurry gradStoch_i)) {Z : Ω → ℝ × E} {B : Ω → Ξ}
    (hZ : AEMeasurable Z P) (hLaw : HasLaw B μ_batch P) (hIndep : Z ⟂ᵢ[P] B) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ᵐ ω ∂P, ∫ b, ‖gradStoch_i (Z ω).2 b‖ ^ 2 ∂μ_batch ≤ G ^ 2)
    (hg_int : Integrable (fun ω ↦ ‖gradStoch_i (Z ω).2 (B ω)‖ ^ 2) P) :
    Integrable (fun ω ↦ φ (Z ω).1 * ‖gradStoch_i (Z ω).2 (B ω)‖ ^ 2) P ∧
      ∫ ω, φ (Z ω).1 * ‖gradStoch_i (Z ω).2 (B ω)‖ ^ 2 ∂P ≤ (∫ ω, φ (Z ω).1 ∂P) * G ^ 2 := by
  have hprod_int : Integrable (fun ω ↦ φ (Z ω).1 * ‖gradStoch_i (Z ω).2 (B ω)‖ ^ 2) P :=
    hg_int.mono'
      (((hφ_meas.comp measurable_fst).comp_aemeasurable hZ).aestronglyMeasurable.mul
        hg_int.aestronglyMeasurable) (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hφ_bdd _).1 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (hφ_bdd _).2)
  have hφm : Measurable (fun p : (ℝ × E) × Ξ ↦ φ p.1.1 * ‖gradStoch_i p.1.2 p.2‖ ^ 2) :=
    (hφ_meas.comp (measurable_fst.comp measurable_fst)).mul
      (((hSM.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).norm).pow_const 2)
  obtain ⟨hp, hfub⟩ := integral_indep_hasLaw_eq hZ hLaw hIndep hφm.aestronglyMeasurable hprod_int
  have hgbar_meas : Measurable (fun z : ℝ × E ↦ ∫ b, ‖gradStoch_i z.2 b‖ ^ 2 ∂μ_batch) :=
    ((((hSM.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).norm).pow_const
      2).stronglyMeasurable.integral_prod_right').measurable
  have hG_map : ∀ᵐ z ∂(P.map Z), ∫ b, ‖gradStoch_i z.2 b‖ ^ 2 ∂μ_batch ≤ G ^ 2 :=
    (ae_map_iff hZ (measurableSet_le hgbar_meas measurable_const)).mpr hG
  have : IsProbabilityMeasure (P.map Z) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hφ_int_map : Integrable (fun z : ℝ × E ↦ φ z.1 * G ^ 2) (P.map Z) :=
    (integrable_const (G ^ 2)).mono'
      ((hφ_meas.comp measurable_fst).aestronglyMeasurable.mul_const _) (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hφ_bdd _).1 (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (hφ_bdd _).2)
  refine ⟨hprod_int, hfub.trans_le ((integral_mono_ae hp.integral_prod_left hφ_int_map
    (hG_map.mono fun z hz ↦ by
      dsimp only; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hz (hφ_bdd _).1)).trans_eq ?_)⟩
  rw [integral_mul_const]; congr 1
  exact integral_map hZ (hφ_meas.comp measurable_fst).aestronglyMeasurable
end MeasSpaceVars

section FullRoundSpace
private lemma single_round_memLp {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ξ]
    {μ_batch : Measure Ξ} [IsProbabilityMeasure μ_batch] {n K : ℕ} {L σ η : ℝ}
    {F : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hSmooth : ∀ i, HasLipschitzGrad L (F i) (gradF i)) {gradStoch : Fin n → E → Ξ → E}
    (hSM : ∀ i, Measurable (Function.uncurry (gradStoch i)))
    (hStochMem : ∀ i θ, MemLp (gradStoch i θ) 2 μ_batch)
    (hVar : ∀ i θ, ∫ b, ‖gradStoch i θ b - gradF i θ‖ ^ 2 ∂μ_batch ≤ σ ^ 2)
    {S_t : Ω → Finset (Fin n)} {w_t : Ω → Fin n → ℝ} {ξ_t : Fin K → Ω → Ξ} {θ_curr θ_next : Ω → E}
    (hθ_next : ∀ ω, θ_next ω = globalAggregate (S_t ω) (w_t ω) fun i ↦
      fedAvgLocal gradStoch (θ_curr ω) η (fun r ↦ ξ_t r ω) i K)
    (hθ_meas : AEMeasurable θ_curr P) (hθ_mem : MemLp θ_curr 2 P)
    (hw_nn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ w_t ω i) (hw_zero : ∀ᵐ ω ∂P, ∀ i ∉ S_t ω, w_t ω i = 0)
    (hw_sum : ∀ᵐ ω ∂P, ∑ i ∈ S_t ω, w_t ω i = 1) (hw_mem : ∀ i, MemLp (fun ω ↦ w_t ω i) 2 P)
    (hξ_law : ∀ k : Fin K, HasLaw (ξ_t k) μ_batch P)
    (hξ_indep : ∀ k : Fin K, (fun ω ↦ (w_t ω, fun i : Fin n ↦ fedAvgLocal gradStoch
      (θ_curr ω) η (fun r ↦ ξ_t r ω) i k.val)) ⟂ᵢ[P] ξ_t k) :
    AEMeasurable θ_next P ∧ MemLp θ_next 2 P := by
  have hwf : ∀ᵐ ω ∂P, ∑ i : Fin n, w_t ω i = 1 := (hw_zero.and hw_sum).mono fun ω ⟨hz, hs⟩ ↦
    (sum_subset (subset_univ _) fun i _ hi ↦ hz i hi).symm.trans hs
  have hwI : ∀ᵐ ω ∂P, ∀ i, w_t ω i ∈ Set.Icc (0 : ℝ) 1 := (hw_nn.and hwf).mono
    fun ω ⟨hnn, hs⟩ i ↦ ⟨hnn i, hs ▸ single_le_sum (fun j _ ↦ hnn j) (mem_univ i)⟩
  let y := fun i k ω ↦ fedAvgLocal gradStoch (θ_curr ω) η (fun r ↦ ξ_t r ω) i k
  have hym : ∀ i k, AEMeasurable (y i k) P := fun i k ↦
    (measurable_fedAvgLocal hSM η i k).comp_aemeasurable
      (hθ_meas.prodMk (AEMeasurable.of_eval fun r ↦ (hξ_law r).aemeasurable))
  have hyg : ∀ k ≤ K, (∀ i, MemLp (y i k) 2 P) ∧ ∀ (hk : k < K) (i : Fin n),
      MemLp (fun ω ↦ gradStoch i (y i k ω) (ξ_t ⟨k, hk⟩ ω)) 2 P := fun k hk ↦ by
    induction k with
    | zero =>
      exact ⟨fun _ ↦ by simpa [y] using hθ_mem, fun hk0 i ↦ memLp_gradStoch_of_indep (hSmooth i)
        (hSM i) (hStochMem i) (hVar i) (hym i 0) (by simpa [y] using hθ_mem) (hξ_law ⟨0, hk0⟩)
        ((hξ_indep ⟨0, hk0⟩).comp ((measurable_pi_apply i).comp measurable_snd) measurable_id)⟩
    | succ k ih =>
      have hkl := Nat.lt_of_succ_le hk; obtain ⟨hyk, hgk⟩ := ih hkl.le
      have hys : ∀ i, MemLp (y i (k + 1)) 2 P := fun i ↦ by
        rw [show y i (k + 1) = fun ω ↦ y i k ω - η • gradStoch i (y i k ω) (ξ_t ⟨k, hkl⟩ ω)
          from funext fun ω ↦ fedAvgLocal_succ_of_lt _ _ _ _ _ hkl]
        exact (hyk i).sub ((hgk hkl i).const_smul η)
      exact ⟨hys, fun hk1 i ↦ memLp_gradStoch_of_indep (hSmooth i) (hSM i) (hStochMem i) (hVar i)
        (hym i (k + 1)) (hys i) (hξ_law ⟨k + 1, hk1⟩)
        ((hξ_indep ⟨k + 1, hk1⟩).comp ((measurable_pi_apply i).comp measurable_snd) measurable_id)⟩
  have hbK : θ_next =ᵐ[P] fun ω ↦ ∑ i : Fin n, w_t ω i • y i K ω := hw_zero.mono fun ω hz ↦ by
    rw [hθ_next ω, globalAggregate_def]
    exact sum_subset (subset_univ _) fun i _ hi ↦ by simp [hz i hi]
  exact ⟨(aemeasurable_fun_sum univ fun i _ ↦
    ((hw_mem i).aestronglyMeasurable.aemeasurable).smul (hym i K)).congr hbK.symm,
    (memLp_finsetSum univ fun i _ ↦ memLp_smul_of_ae_mem_Icc (hw_mem i).aestronglyMeasurable
      (hwI.mono fun _ hω ↦ hω i) ((hyg K le_rfl).1 i)).ae_eq hbK.symm⟩

private lemma single_round_step_le {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ξ]
    {μ_batch : Measure Ξ} [IsProbabilityMeasure μ_batch] {n m K : ℕ} (hm : 0 < m) (hK : 1 < K)
    {L μ G σ Sigma rhoMin rhoMax u_denom : ℝ} (hμ : 0 < μ) (hSigma_nn : 0 ≤ Sigma)
    (hrho : 0 < rhoMin) (hrho_le : rhoMin ≤ rhoMax)
    (hu_ge : 4 * (K : ℝ) * ((K : ℝ) + 1) ≤ u_denom) {F : Fin n → E → ℝ} {gradF : Fin n → E → E}
    {q : Fin n → ℝ} {θStar : E} {θLocalStar : Fin n → E} (hq : IsProbDist q)
    (hSmooth : ∀ i, HasLipschitzGrad L (F i) (gradF i))
    (hConv : ∀ i, StrongConvexOn Set.univ μ (F i))
    (hGlobalMin : IsMinOn (globalLoss F q) Set.univ θStar)
    (hLocalMin : ∀ i, IsMinOn (F i) Set.univ (θLocalStar i)) {gradStoch : Fin n → E → Ξ → E}
    (hSM : ∀ i, Measurable (Function.uncurry (gradStoch i)))
    (hStochMem : ∀ i θ, MemLp (gradStoch i θ) 2 μ_batch)
    (hUnbiased : ∀ i θ, ∫ b, gradStoch i θ b ∂μ_batch = gradF i θ)
    (hVar : ∀ i θ, ∫ b, ‖gradStoch i θ b - gradF i θ‖ ^ 2 ∂μ_batch ≤ σ ^ 2)
    {S_t : Ω → Finset (Fin n)} {w_t : Ω → Fin n → ℝ} {ξ_t : Fin K → Ω → Ξ} {θ_curr θ_next : Ω → E}
    (hθ_next : ∀ ω, θ_next ω = globalAggregate (S_t ω) (w_t ω) fun i ↦
      fedAvgLocal gradStoch (θ_curr ω) (1 / (μ * u_denom)) (fun r ↦ ξ_t r ω) i K)
    (hθ_meas : AEMeasurable θ_curr P) (hθ_mem : MemLp θ_curr 2 P)
    (hScard : ∀ᵐ ω ∂P, (S_t ω).card = m) (hw_nn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ w_t ω i)
    (hw_zero : ∀ᵐ ω ∂P, ∀ i ∉ S_t ω, w_t ω i = 0) (hw_sum : ∀ᵐ ω ∂P, ∑ i ∈ S_t ω, w_t ω i = 1)
    (hw_mem : ∀ i, MemLp (fun ω ↦ w_t ω i) 2 P)
    (hSigma : totalWeightVariance P (fun i ω ↦ w_t ω i) ≤ Sigma)
    (hξ_law : ∀ k : Fin K, HasLaw (ξ_t k) μ_batch P)
    (hξ_indep : ∀ k : Fin K, (fun ω ↦ (w_t ω, fun i : Fin n ↦ fedAvgLocal gradStoch
      (θ_curr ω) (1 / (μ * u_denom)) (fun r ↦ ξ_t r ω) i k.val)) ⟂ᵢ[P] ξ_t k)
    (hG_bound : ∀ (k : Fin K) (i : Fin n), ∀ᵐ ω ∂P, ∫ b, ‖gradStoch i (fedAvgLocal gradStoch
      (θ_curr ω) (1 / (μ * u_denom)) (fun r ↦ ξ_t r ω) i k.val) b‖ ^ 2 ∂μ_batch ≤ G ^ 2)
    (hSkewMin_traj :
      rhoMin * ∫ ω, (globalLoss F q (θ_curr ω) - ∑ k : Fin n, q k * F k (θLocalStar k)) ∂P ≤
        ∫ ω, ∑ k ∈ S_t ω, w_t ω k * (F k (θ_curr ω) - F k (θLocalStar k)) ∂P)
    (hSkewMax : ∫ ω, ∑ k ∈ S_t ω, w_t ω k * (F k θStar - F k (θLocalStar k)) ∂P ≤
      rhoMax * localGlobalGap F q θStar θLocalStar) :
    (AEMeasurable θ_next P ∧ MemLp θ_next 2 P) ∧ ∫ ω, ‖θ_next ω - θStar‖ ^ 2 ∂P ≤
        (1 - (((K : ℝ) - 1 / 4) + ((K : ℝ) - 1) * rhoMin) / u_denom) *
          (∫ ω, ‖θ_curr ω - θStar‖ ^ 2 ∂P) +
        ((8 * (K : ℝ) * ((K : ℝ) + 1) * (m : ℝ) ^ 2 * (Sigma + 1) * G ^ 2 +
            (m : ℝ) * (K : ℝ) * σ ^ 2) / μ ^ 2) / u_denom ^ 2 +
        (2 * (K : ℝ) * (rhoMax - rhoMin) * localGlobalGap F q θStar θLocalStar / μ) /
          u_denom := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; have hKp : 0 < K := Nat.zero_lt_of_lt hK
  have hKne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hKp).ne'
  have hup : 0 < u_denom := by have : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK; nlinarith
  let η : ℝ := 1 / (μ * u_denom); have hηp : 0 < η := by positivity
  have hημ : η * μ = 1 / u_denom := by dsimp only [η]; field_simp [hμ.ne', hup.ne']
  have hwf : ∀ᵐ ω ∂P, ∑ i : Fin n, w_t ω i = 1 := (hw_zero.and hw_sum).mono fun ω ⟨hz, hs⟩ ↦
    (sum_subset (subset_univ _) fun i _ hi ↦ hz i hi).symm.trans hs
  have hwI : ∀ᵐ ω ∂P, ∀ i, w_t ω i ∈ Set.Icc (0 : ℝ) 1 := (hw_nn.and hwf).mono
    fun ω ⟨hnn, hs⟩ i ↦ ⟨hnn i, hs ▸ single_le_sum (fun j _ ↦ hnn j) (mem_univ i)⟩
  let y := fun i k ω ↦ fedAvgLocal gradStoch (θ_curr ω) η (fun r ↦ ξ_t r ω) i k
  have hym : ∀ i k, AEMeasurable (y i k) P := fun i k ↦
    (measurable_fedAvgLocal hSM η i k).comp_aemeasurable
      (hθ_meas.prodMk (AEMeasurable.of_eval fun r ↦ (hξ_law r).aemeasurable))
  have hgs : ∀ (k : Fin K) (i : Fin n), MemLp (y i k.val) 2 P →
      MemLp (fun ω ↦ gradStoch i (y i k.val ω) (ξ_t k ω)) 2 P := fun k i hyk ↦
    memLp_gradStoch_of_indep (hSmooth i) (hSM i) (hStochMem i) (hVar i) (hym i k.val) hyk
      (hξ_law k) ((hξ_indep k).comp ((measurable_pi_apply i).comp measurable_snd) measurable_id)
  have hyg : ∀ k ≤ K, (∀ i, MemLp (y i k) 2 P) ∧ ∀ (hk : k < K) (i : Fin n),
      MemLp (fun ω ↦ gradStoch i (y i k ω) (ξ_t ⟨k, hk⟩ ω)) 2 P := fun k hk ↦ by
    induction k with
    | zero =>
      exact ⟨fun _ ↦ by simpa [y] using hθ_mem,
        fun hk0 i ↦ hgs ⟨0, hk0⟩ i (by simpa [y] using hθ_mem)⟩
    | succ k ih =>
      have hkl := Nat.lt_of_succ_le hk; obtain ⟨hyk, hgk⟩ := ih hkl.le
      have hys : ∀ i, MemLp (y i (k + 1)) 2 P := fun i ↦ by
        rw [show y i (k + 1) = fun ω ↦ y i k ω - η • gradStoch i (y i k ω) (ξ_t ⟨k, hkl⟩ ω)
          from funext fun ω ↦ fedAvgLocal_succ_of_lt _ _ _ _ _ hkl]
        exact (hyk i).sub ((hgk hkl i).const_smul η)
      exact ⟨hys, fun hk1 i ↦ hgs ⟨k + 1, hk1⟩ i (hys i)⟩
  let by_ : ℕ → Ω → E := fun k ω ↦ ∑ i : Fin n, w_t ω i • y i k ω
  have hbm : ∀ k ≤ K, MemLp (by_ k) 2 P := fun k hk ↦ memLp_finsetSum univ fun i _ ↦
    memLp_smul_of_ae_mem_Icc (hw_mem i).aestronglyMeasurable (hwI.mono fun _ hω ↦ hω i)
      ((hyg k hk).1 i)
  have hbK : θ_next =ᵐ[P] by_ K := hw_zero.mono fun ω hz ↦ by
    rw [hθ_next ω, globalAggregate_def]
    exact sum_subset (subset_univ _) fun i _ hi ↦ by simp [hz i hi]
  refine ⟨⟨(aemeasurable_fun_sum univ fun i _ ↦
    ((hw_mem i).aestronglyMeasurable.aemeasurable).smul (hym i K)).congr hbK.symm,
    (hbm K le_rfl).ae_eq hbK.symm⟩, ?_⟩
  have hwms : ∑ i : Fin n, ∫ ω, w_t ω i ∂P = 1 := by
    rw [← integral_finsetSum univ (fun i _ ↦ (hw_mem i).integrable one_le_two)]
    exact (integral_congr_ae hwf).trans (by simp)
  let φ1 : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  let φ2 : ℝ → ℝ := fun x ↦ (max 0 (min 1 x)) ^ 2
  have hφ1m : Measurable φ1 := measurable_const.sup (measurable_const.inf measurable_id)
  have hφ2m : Measurable φ2 := hφ1m.pow_const 2
  have hφ1b : ∀ x, φ1 x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφ2b : ∀ x, φ2 x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨sq_nonneg _, pow_le_one₀ (hφ1b x).1 (hφ1b x).2⟩
  have hφ1e : ∀ i, ∀ᵐ ω ∂P, φ1 (w_t ω i) = w_t ω i := fun i ↦ hwI.mono fun ω hω ↦ by
    simp only [φ1, min_eq_right (hω i).2, max_eq_right (hω i).1]
  have hφ2e : ∀ i, ∀ᵐ ω ∂P, φ2 (w_t ω i) = (w_t ω i) ^ 2 := fun i ↦ (hφ1e i).mono fun ω hω ↦ by
    simp only [φ2, show max 0 (min 1 (w_t ω i)) = w_t ω i from hω]
  have hwg_step : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (r : Fin K) (i : Fin n),
        Integrable (fun ω ↦ φ (w_t ω i) * ‖gradStoch i (y i r.val ω) (ξ_t r ω)‖ ^ 2) P ∧
          ∫ ω, φ (w_t ω i) * ‖gradStoch i (y i r.val ω) (ξ_t r ω)‖ ^ 2 ∂P ≤
            (∫ ω, φ (w_t ω i) ∂P) * G ^ 2 := fun φ hφm hφb r i ↦
    integral_weight_mul_gradStoch_sq_le (hSM i)
      (((hw_mem i).aestronglyMeasurable.aemeasurable).prodMk (hym i r.val)) (hξ_law r)
      ((hξ_indep r).comp ((measurable_pi_apply i).prodMap (measurable_pi_apply i)) measurable_id)
      hφm hφb (hG_bound r i) (integrable_norm_sq ((hyg r.val r.isLt.le).2 r.isLt i))
  have hy_sub_le : ∀ (k : Fin K) (i : Fin n) (ω : Ω),
      ‖y i k.val ω - θ_curr ω‖ ^ 2 ≤ η ^ 2 * (K : ℝ) *
        ∑ r ∈ univ.filter (fun r : Fin K ↦ r.val < k.val),
          ‖gradStoch i (y i r.val ω) (ξ_t r ω)‖ ^ 2 := fun k i ω ↦ by
    let J := univ.filter fun r : Fin K ↦ r.val < k.val
    have hJc : (J.card : ℝ) ≤ K := Nat.cast_le.mpr ((card_le_univ J).trans_eq (Fintype.card_fin K))
    have hr : y i k.val ω - θ_curr ω =
        (-η) • ∑ r ∈ J, (1 : ℝ) • gradStoch i (y i r.val ω) (ξ_t r ω) := by
      dsimp only [y]; rw [fedAvgLocal_eq_localSgdStep _ _ _ _ _ k.isLt.le,
        localSgdStep_eq_sub_sum _ _ _ k.isLt.le]; simp [J, sum_filter, sub_eq_add_neg, neg_smul]
    rw [hr, norm_smul, Real.norm_eq_abs, mul_pow, abs_neg, sq_abs]
    have h1 := mul_le_mul_of_nonneg_left (norm_sum_smul_sq_le_card_mul_sum J
      (fun _ ↦ (1 : ℝ)) (fun r ↦ gradStoch i (y i r.val ω) (ξ_t r ω))) (sq_nonneg η)
    simp only [one_pow, one_mul] at h1
    refine h1.trans ?_; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJc (sq_nonneg η))
      (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hbd : ∀ k : Fin K, ∫ ω, ‖by_ k.val ω - θ_curr ω‖ ^ 2 ∂P ≤
      (m : ℝ) * (Sigma + 1) * (K : ℝ) ^ 2 * η ^ 2 * G ^ 2 := fun k ↦ by
    let J := univ.filter fun r : Fin K ↦ r.val < k.val
    have hJc : (J.card : ℝ) ≤ K := Nat.cast_le.mpr ((card_le_univ J).trans_eq (Fintype.card_fin K))
    have hrhs_i : ∀ i : Fin n, Integrable (fun ω ↦ ∑ r ∈ J,
        φ2 (w_t ω i) * ‖gradStoch i (y i r.val ω) (ξ_t r ω)‖ ^ 2) P := fun i ↦
      integrable_finsetSum J fun r _ ↦ (hwg_step φ2 hφ2m hφ2b r i).1
    have hrhs := (integrable_finsetSum univ fun i _ ↦ hrhs_i i).const_mul
      ((m : ℝ) * (η ^ 2 * (K : ℝ)))
    have hi := integral_mono_ae (integrable_norm_sq ((hbm k.val k.isLt.le).sub hθ_mem)) hrhs
      ((hScard.and (hw_zero.and (hw_sum.and hwI))).mono fun ω ⟨hc, hz, hs, hI⟩ ↦ by
        dsimp only [Pi.sub_apply]
        have h1 : by_ k.val ω = ∑ i ∈ S_t ω, w_t ω i • y i k.val ω :=
          (sum_subset (subset_univ _) fun i _ hi ↦ by simp [hz i hi]).symm
        have h2 : θ_curr ω = ∑ i ∈ S_t ω, w_t ω i • θ_curr ω := by rw [← sum_smul, hs, one_smul]
        rw [show by_ k.val ω - θ_curr ω = ∑ i ∈ S_t ω, w_t ω i • (y i k.val ω - θ_curr ω) by
          rw [h1]; nth_rw 1 [h2]; rw [← sum_sub_distrib]
          exact sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm]
        have hcs := norm_sum_smul_sq_le_card_mul_sum (S_t ω) (w_t ω)
          (fun i ↦ y i k.val ω - θ_curr ω)
        rw [hc] at hcs
        refine hcs.trans ((mul_le_mul_of_nonneg_left
          ((sum_le_univ_sum_of_nonneg fun _ ↦ by positivity).trans (sum_le_sum fun i _ ↦
            show (w_t ω i) ^ 2 * ‖y i k.val ω - θ_curr ω‖ ^ 2 ≤ η ^ 2 * (K : ℝ) *
                ∑ r ∈ J, φ2 (w_t ω i) * ‖gradStoch i (y i r.val ω) (ξ_t r ω)‖ ^ 2 by
              have hφi : φ2 (w_t ω i) = (w_t ω i) ^ 2 := by
                simp only [φ2, min_eq_right (hI i).2, max_eq_right (hI i).1]
              nth_rw 1 [← hφi]
              exact (mul_le_mul_of_nonneg_left (hy_sub_le k i ω) (hφ2b _).1).trans_eq (by
                rw [mul_left_comm, mul_sum]))) (Nat.cast_nonneg m)).trans_eq ?_)
        rw [← mul_sum]; ring)
    rw [integral_const_mul, integral_finsetSum univ fun i _ ↦ hrhs_i i] at hi
    have hsum_i : ∑ i : Fin n, ∫ ω, ∑ r ∈ J,
        φ2 (w_t ω i) * ‖gradStoch i (y i r.val ω) (ξ_t r ω)‖ ^ 2 ∂P ≤
          (Sigma + 1) * ((K : ℝ) * G ^ 2) := by
      have hterm : ∀ i : Fin n, ∫ ω, ∑ r ∈ J,
          φ2 (w_t ω i) * ‖gradStoch i (y i r.val ω) (ξ_t r ω)‖ ^ 2 ∂P ≤
            weightSecondMoment P (fun ω ↦ w_t ω i) * ((K : ℝ) * G ^ 2) := fun i ↦ by
        rw [integral_finsetSum J fun r _ ↦ (hwg_step φ2 hφ2m hφ2b r i).1]
        have h1 : ∑ r ∈ J, ∫ ω, φ2 (w_t ω i) * ‖gradStoch i (y i r.val ω) (ξ_t r ω)‖ ^ 2 ∂P ≤
            (J.card : ℝ) * ((∫ ω, φ2 (w_t ω i) ∂P) * G ^ 2) :=
          (sum_le_sum fun r _ ↦ (hwg_step φ2 hφ2m hφ2b r i).2).trans_eq (by simp)
        have h2 : ∫ ω, φ2 (w_t ω i) ∂P = weightSecondMoment P (fun ω ↦ w_t ω i) := by
          rw [weightSecondMoment_def]; exact integral_congr_ae (hφ2e i)
        rw [h2] at h1
        have hw2n : 0 ≤ weightSecondMoment P (fun ω ↦ w_t ω i) := by
          rw [weightSecondMoment_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
        exact h1.trans (by
          rw [show (J.card : ℝ) * (weightSecondMoment P (fun ω ↦ w_t ω i) * G ^ 2) =
            weightSecondMoment P (fun ω ↦ w_t ω i) * ((J.card : ℝ) * G ^ 2) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJc (sq_nonneg G)) hw2n)
      exact ((sum_le_sum fun i _ ↦ hterm i).trans_eq (sum_mul _ _ _).symm).trans
        (mul_le_mul_of_nonneg_right (by
          linarith only [sum_weightSecondMoment_le hw_mem hw_nn hwf, hSigma]) (by positivity))
    exact (hi.trans (mul_le_mul_of_nonneg_left hsum_i (by positivity))).trans_eq (by ring)
  let Γ := localGlobalGap F q θStar θLocalStar
  let u_seq : ℕ → ℝ := fun k ↦ ∫ ω, ‖by_ k ω - θStar‖ ^ 2 ∂P
  have hu0 : u_seq 0 = ∫ ω, ‖θ_curr ω - θStar‖ ^ 2 ∂P := integral_congr_ae (hwf.mono fun ω hs ↦ by
    dsimp only [by_, y]; simp only [fedAvgLocal_zero, ← sum_smul, hs, one_smul])
  have ⟨hi2, hsk⟩ : Integrable (fun ω ↦ ∑ i : Fin n, w_t ω i * (F i (θ_curr ω) - F i θStar)) P ∧
      -2 * η * ∫ ω, ∑ i : Fin n, w_t ω i * (F i (θ_curr ω) - F i θStar) ∂P ≤
        -(η * μ) * rhoMin * (∫ ω, ‖θ_curr ω - θStar‖ ^ 2 ∂P) + 2 * η * (rhoMax - rhoMin) * Γ := by
    have hFi := fun i ↦ integrable_sub_of_lipschitz_isMin (hSmooth i) (hLocalMin i) hθ_mem
    have hpr : ∀ i, Integrable (fun ω ↦ w_t ω i * (F i (θ_curr ω) - F i (θLocalStar i))) P :=
      fun i ↦ (hFi i).mono' ((hw_mem i).aestronglyMeasurable.mul (hFi i).aestronglyMeasurable)
        (hwI.mono fun ω hω ↦ by
          have hnn := local_sub_nonneg_of_isMin (hLocalMin i) (θ_curr ω)
          rw [Real.norm_of_nonneg (mul_nonneg (hω i).1 hnn)]
          exact mul_le_of_le_one_left hnn (hω i).2)
    have hwFi := integrable_finsetSum univ fun i _ ↦ hpr i
    have hwFs : Integrable (fun ω ↦ ∑ i : Fin n, w_t ω i * (F i θStar - F i (θLocalStar i))) P :=
      integrable_finsetSum univ fun i _ ↦ ((hw_mem i).integrable one_le_two).mul_const _
    have hd : ∀ ω, ∑ i : Fin n, w_t ω i * (F i (θ_curr ω) - F i θStar) =
        (∑ i : Fin n, w_t ω i * (F i (θ_curr ω) - F i (θLocalStar i))) -
          ∑ i : Fin n, w_t ω i * (F i θStar - F i (θLocalStar i)) := fun ω ↦ by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    refine ⟨(hwFi.sub hwFs).congr (ae_of_all P fun ω ↦ (hd ω).symm), ?_⟩
    have hGC := globalLoss_strongConvexOn hq hConv
    have hden_int : Integrable (fun ω ↦
        globalLoss F q (θ_curr ω) - ∑ i : Fin n, q i * F i (θLocalStar i)) P :=
      (integrable_finsetSum univ fun i _ ↦ (hFi i).const_mul (q i)).congr (ae_of_all P fun ω ↦ by
        dsimp only; rw [globalLoss_def, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ ↦ mul_sub (q i) (F i (θ_curr ω)) (F i (θLocalStar i)))
    have hμi := (integrable_norm_sq (hθ_mem.sub (memLp_const θStar))).const_mul (μ / 2)
    have hlow : (μ / 2) * (∫ ω, ‖θ_curr ω - θStar‖ ^ 2 ∂P) + Γ ≤
        ∫ ω, (globalLoss F q (θ_curr ω) - ∑ i : Fin n, q i * F i (θLocalStar i)) ∂P := by
      have hi := integral_mono (hμi.add (integrable_const Γ)) hden_int fun ω ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply, Γ]; rw [localGlobalGap_def]
        linarith only [hGC.half_mul_norm_sub_sq_le_of_isMin hGlobalMin (θ_curr ω)]
      dsimp only [Pi.add_apply] at hi
      rwa [integral_add hμi (integrable_const Γ), integral_const_mul, integral_const,
        probReal_univ, one_smul] at hi
    have ht1 : rhoMin * ((μ / 2) * (∫ ω, ‖θ_curr ω - θStar‖ ^ 2 ∂P) + Γ) ≤
        ∫ ω, ∑ i : Fin n, w_t ω i * (F i (θ_curr ω) - F i (θLocalStar i)) ∂P :=
      (mul_le_mul_of_nonneg_left hlow hrho.le).trans (hSkewMin_traj.trans_eq
        (integral_congr_ae (hw_zero.mono fun ω hz ↦
          sum_subset (subset_univ _) fun i _ hi ↦ by simp [hz i hi])))
    have ht2 : ∫ ω, ∑ i : Fin n, w_t ω i * (F i θStar - F i (θLocalStar i)) ∂P ≤ rhoMax * Γ := by
      rwa [integral_congr_ae (hw_zero.mono fun ω hz ↦
        (sum_subset (subset_univ _) fun i _ hi ↦ by simp [hz i hi]).symm)]
    rw [(integral_congr_ae (ae_of_all P hd)).trans (integral_sub hwFi hwFs)]
    nlinarith only [hηp, ht1, ht2]
  have hgrad_wt_le : ∀ (k : Fin K),
      Integrable (fun ω ↦ ∑ i : Fin n, w_t ω i * ‖gradF i (y i k.val ω)‖ ^ 2) P ∧
        ∫ ω, ∑ i : Fin n, w_t ω i * ‖gradF i (y i k.val ω)‖ ^ 2 ∂P ≤ G ^ 2 := fun k ↦ by
    have hgi : ∀ i : Fin n, Integrable (fun ω ↦ w_t ω i * ‖gradF i (y i k.val ω)‖ ^ 2) P :=
      fun i ↦ by
        have hg2 := integrable_norm_sq
          (memLp_grad_of_lipschitz (hSmooth i) ((hyg k.val k.isLt.le).1 i))
        exact hg2.mono' ((hw_mem i).aestronglyMeasurable.mul hg2.aestronglyMeasurable)
          (hwI.mono fun ω hω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hω i).1 (sq_nonneg _))]
            exact mul_le_of_le_one_left (sq_nonneg _) (hω i).2)
    have hsum_int := integrable_finsetSum univ fun i _ ↦ hgi i
    have hG_all : ∀ᵐ ω ∂P, ∀ i : Fin n, ‖gradF i (y i k.val ω)‖ ^ 2 ≤ G ^ 2 :=
      ae_all_iff.mpr fun i ↦ (hG_bound k i).mono fun ω hω ↦
        grad_norm_sq_le_of_unbiased (hStochMem i _) (hUnbiased i _) hω
    refine ⟨hsum_int, (integral_mono_ae hsum_int (integrable_const (G ^ 2))
      ((hw_nn.and (hwf.and hG_all)).mono fun ω ⟨hnn, hs, hg⟩ ↦
        (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hg i) (hnn i)).trans_eq
          (by rw [← sum_mul, hs, one_mul]))).trans_eq (by simp)⟩
  obtain ⟨hi6, hg0⟩ := hgrad_wt_le ⟨0, hKp⟩
  simp only [y, fedAvgLocal_zero] at hi6 hg0
  let δe := (8 * ((K : ℝ) + 1) * (m : ℝ) ^ 2 * (Sigma + 1) * G ^ 2 + (m : ℝ) * σ ^ 2) * η ^ 2 +
    2 * η * (rhoMax - rhoMin) * Γ
  have hδn : 0 ≤ δe := by
    have := sub_nonneg.mpr hrho_le; have := localGlobalGap_nonneg hq θStar hLocalMin
    dsimp only [δe]; positivity
  have hgmf : ∀ i, Measurable (gradF i) := fun i ↦ (hSmooth i).continuous_grad.measurable
  have hloc : ∀ k < K, u_seq (k + 1) ≤ (1 - η * μ) * u_seq k -
      (η * μ) * rhoMin * (∫ ω, ‖θ_curr ω - θStar‖ ^ 2 ∂P) + δe := fun k hkl ↦ by
    let kF : Fin K := ⟨k, hkl⟩; have hyk := fun i ↦ (hyg k hkl.le).1 i
    obtain ⟨hi5, hgl⟩ := hgrad_wt_le kF
    have ⟨hi4, hydl⟩ :
        Integrable (fun ω ↦ ∑ i : Fin n, w_t ω i * ‖y i k ω - θ_curr ω‖ ^ 2) P ∧
          ∫ ω, ∑ i : Fin n, w_t ω i * ‖y i k ω - θ_curr ω‖ ^ 2 ∂P ≤
            (K : ℝ) ^ 2 * η ^ 2 * G ^ 2 := by
      let J := univ.filter fun r : Fin K ↦ r.val < k
      have hJc : (J.card : ℝ) ≤ K :=
        Nat.cast_le.mpr ((card_le_univ J).trans_eq (Fintype.card_fin K))
      have hy_int : ∀ i : Fin n, Integrable (fun ω ↦ w_t ω i * ‖y i k ω - θ_curr ω‖ ^ 2) P :=
        fun i ↦ by
          have hd2 := integrable_norm_sq ((hyk i).sub hθ_mem)
          exact hd2.mono' ((hw_mem i).aestronglyMeasurable.mul hd2.aestronglyMeasurable)
            (hwI.mono fun ω hω ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (hω i).1 (sq_nonneg _))]
              exact mul_le_of_le_one_left (sq_nonneg _) (hω i).2)
      have hsum_int := integrable_finsetSum univ fun i _ ↦ hy_int i
      have hrhs_i : ∀ i : Fin n, Integrable (fun ω ↦ ∑ r ∈ J,
          φ1 (w_t ω i) * ‖gradStoch i (y i r.val ω) (ξ_t r ω)‖ ^ 2) P := fun i ↦
        integrable_finsetSum J fun r _ ↦ (hwg_step φ1 hφ1m hφ1b r i).1
      have hrhs := (integrable_finsetSum univ fun i _ ↦ hrhs_i i).const_mul (η ^ 2 * (K : ℝ))
      have hi := integral_mono_ae hsum_int hrhs (hwI.mono fun ω hI ↦ by
        dsimp only; rw [mul_sum]
        refine sum_le_sum fun i _ ↦ ?_
        have hφi : φ1 (w_t ω i) = w_t ω i := by
          simp only [φ1, min_eq_right (hI i).2, max_eq_right (hI i).1]
        nth_rw 1 [← hφi]
        exact (mul_le_mul_of_nonneg_left (hy_sub_le kF i ω) (hφ1b _).1).trans_eq (by
          rw [mul_left_comm, mul_sum]))
      rw [integral_const_mul, integral_finsetSum univ fun i _ ↦ hrhs_i i] at hi
      have hsum_i : ∑ i : Fin n, ∫ ω, ∑ r ∈ J,
          φ1 (w_t ω i) * ‖gradStoch i (y i r.val ω) (ξ_t r ω)‖ ^ 2 ∂P ≤ (K : ℝ) * G ^ 2 := by
        have hterm : ∀ i : Fin n, ∫ ω, ∑ r ∈ J,
            φ1 (w_t ω i) * ‖gradStoch i (y i r.val ω) (ξ_t r ω)‖ ^ 2 ∂P ≤
              (∫ ω, w_t ω i ∂P) * ((K : ℝ) * G ^ 2) := fun i ↦ by
          rw [integral_finsetSum J fun r _ ↦ (hwg_step φ1 hφ1m hφ1b r i).1]
          have h1 : ∑ r ∈ J, ∫ ω, φ1 (w_t ω i) * ‖gradStoch i (y i r.val ω) (ξ_t r ω)‖ ^ 2 ∂P ≤
              (J.card : ℝ) * ((∫ ω, φ1 (w_t ω i) ∂P) * G ^ 2) :=
            (sum_le_sum fun r _ ↦ (hwg_step φ1 hφ1m hφ1b r i).2).trans_eq (by simp)
          have h2 : ∫ ω, φ1 (w_t ω i) ∂P = ∫ ω, w_t ω i ∂P := integral_congr_ae (hφ1e i)
          rw [h2] at h1
          have hw1n : 0 ≤ ∫ ω, w_t ω i ∂P :=
            integral_nonneg_of_ae (hw_nn.mono fun _ hω ↦ hω i)
          exact h1.trans (by
            rw [show (J.card : ℝ) * ((∫ ω, w_t ω i ∂P) * G ^ 2) =
              (∫ ω, w_t ω i ∂P) * ((J.card : ℝ) * G ^ 2) by ring]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJc (sq_nonneg G)) hw1n)
        exact ((sum_le_sum fun i _ ↦ hterm i).trans_eq (by rw [← sum_mul, hwms, one_mul]))
      exact ⟨hsum_int, (hi.trans (mul_le_mul_of_nonneg_left hsum_i (by positivity))).trans_eq
        (by ring)⟩
    have hgm := fun i ↦ memLp_grad_of_lipschitz (hSmooth i) (hyk i)
    have hem := fun i ↦ ((hyg k hkl.le).2 hkl i).sub (hgm i)
    let A : Ω → E := fun ω ↦ by_ k ω - θStar - η • ∑ i : Fin n, w_t ω i • gradF i (y i k ω)
    let Err : Ω → E := fun ω ↦
      η • ∑ i : Fin n, w_t ω i • (gradStoch i (y i k ω) (ξ_t kF ω) - gradF i (y i k ω))
    have hAm : MemLp A 2 P := ((hbm k hkl.le).sub (memLp_const θStar)).sub ((memLp_finsetSum
      univ fun i _ ↦ memLp_smul_of_ae_mem_Icc (hw_mem i).aestronglyMeasurable
        (hwI.mono fun _ hω ↦ hω i) (hgm i)).const_smul η)
    have hBm : MemLp Err 2 P := (memLp_finsetSum univ fun i _ ↦ memLp_smul_of_ae_mem_Icc
      (hw_mem i).aestronglyMeasurable (hwI.mono fun _ hω ↦ hω i) (hem i)).const_smul η
    have ⟨hcz, hBv⟩ :
        ∫ ω, ⟪A ω, Err ω⟫ ∂P = 0 ∧ ∫ ω, ‖Err ω‖ ^ 2 ∂P ≤ (m : ℝ) * σ ^ 2 * η ^ 2 := by
      let Z : Ω → (Fin n → ℝ) × (Fin n → E) := fun ω ↦ (w_t ω, fun j ↦ y j k ω)
      have hZ : AEMeasurable Z P := (AEMeasurable.of_eval fun j ↦
        (hw_mem j).aestronglyMeasurable.aemeasurable).prodMk (AEMeasurable.of_eval fun j ↦ hym j k)
      have hpj : ∀ j, Measurable (fun p : ((Fin n → ℝ) × (Fin n → E)) × Ξ ↦ p.1.2 j) :=
        fun j ↦ (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
      have hwA := fun j ↦ memLp_smul_of_ae_mem_Icc (hw_mem j).aestronglyMeasurable
        (hwI.mono fun _ hω ↦ hω j) hAm
      have h_each : ∀ j : Fin n,
          ∫ ω, ⟪w_t ω j • A ω, gradStoch j (y j k ω) (ξ_t kF ω) - gradF j (y j k ω)⟫ ∂P = 0 :=
        fun j ↦ by
          let u_fn : (Fin n → ℝ) × (Fin n → E) → E := fun z ↦ z.1 j •
            ((∑ i : Fin n, z.1 i • z.2 i) - θStar - η • ∑ i : Fin n, z.1 i • gradF i (z.2 i))
          have hu : Measurable u_fn := ((measurable_pi_apply j).comp measurable_fst).smul
            (((measurable_sum univ fun i _ ↦ ((measurable_pi_apply i).comp
              measurable_fst).smul ((measurable_pi_apply i).comp measurable_snd)).sub
                measurable_const).sub ((measurable_sum univ fun i _ ↦
                  ((measurable_pi_apply i).comp measurable_fst).smul
                    ((hgmf i).comp ((measurable_pi_apply i).comp measurable_snd))).const_smul η))
          have hφ : AEStronglyMeasurable (fun p : ((Fin n → ℝ) × (Fin n → E)) × Ξ ↦
                ⟪u_fn p.1, gradStoch j (p.1.2 j) p.2 - gradF j (p.1.2 j)⟫)
              ((P.map Z).prod μ_batch) := ((hu.comp measurable_fst).aestronglyMeasurable).inner
                (((hSM j).comp ((hpj j).prodMk measurable_snd)).sub
                  ((hgmf j).comp (hpj j))).aestronglyMeasurable
          refine (integral_indep_hasLaw_eq hZ (hξ_law kF) (hξ_indep kF) hφ
            (integrable_inner_of_memLp (hwA j) (hem j))).2.trans (integral_eq_zero_of_ae
              (ae_of_all _ fun z ↦ ?_))
          have hb : Integrable (fun b ↦ gradStoch j (z.2 j) b - gradF j (z.2 j)) μ_batch :=
            ((hStochMem j (z.2 j)).integrable one_le_two).sub (integrable_const _)
          change ∫ b, (innerSL ℝ (u_fn z))
            ((fun b ↦ gradStoch j (z.2 j) b - gradF j (z.2 j)) b) ∂μ_batch = 0
          rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ (u_fn z)) hb]; simp [
            integral_sub ((hStochMem j (z.2 j)).integrable one_le_two) (integrable_const _),
            hUnbiased j (z.2 j)]
      have hcz : ∫ ω, ⟪A ω, Err ω⟫ ∂P = 0 := by
        have hd : (fun ω ↦ ⟪A ω, Err ω⟫) = fun ω ↦ η * ∑ j : Fin n,
            ⟪w_t ω j • A ω, gradStoch j (y j k ω) (ξ_t kF ω) - gradF j (y j k ω)⟫ := by
          ext ω; dsimp only [Err]; rw [real_inner_smul_right, inner_sum]
          exact congrArg (η * ·) (sum_congr rfl fun _ _ ↦ by
            rw [real_inner_smul_left, real_inner_smul_right])
        have hi : ∫ ω, ∑ j : Fin n, ⟪w_t ω j • A ω,
              gradStoch j (y j k ω) (ξ_t kF ω) - gradF j (y j k ω)⟫ ∂P =
            ∑ j : Fin n, ∫ ω, ⟪w_t ω j • A ω,
              gradStoch j (y j k ω) (ξ_t kF ω) - gradF j (y j k ω)⟫ ∂P :=
          integral_finsetSum univ fun j _ ↦ integrable_inner_of_memLp (hwA j) (hem j)
        rw [hd, integral_const_mul, hi, sum_eq_zero fun j _ ↦ h_each j, mul_zero]
      refine ⟨hcz, ?_⟩
      have hwe : ∀ j : Fin n, Integrable (fun ω ↦ max 0 (w_t ω j) *
          ‖gradStoch j (y j k ω) (ξ_t kF ω) - gradF j (y j k ω)‖ ^ 2) P := fun j ↦ by
        have he2 := integrable_norm_sq (hem j)
        refine he2.mono' ((aestronglyMeasurable_const.sup
          (hw_mem j).aestronglyMeasurable).mul he2.aestronglyMeasurable) (hwI.mono fun ω hω ↦ ?_)
        rw [max_eq_right (hω j).1, Real.norm_of_nonneg (mul_nonneg (hω j).1 (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (hω j).2
      have hi := integral_mono_ae (integrable_norm_sq hBm)
        ((integrable_finsetSum univ fun j _ ↦ hwe j).const_mul (η ^ 2))
        ((hw_nn.and hwf).mono fun ω ⟨hnn, hs⟩ ↦ by
          dsimp only [Pi.mul_apply, Err]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_left ((norm_sum_smul_sq_le_sum_mul_norm_sq univ
            (fun j _ ↦ hnn j) hs (fun j ↦ gradStoch j (y j k ω) (ξ_t kF ω) -
              gradF j (y j k ω))).trans_eq (sum_congr rfl fun j _ ↦ by
                rw [max_eq_right (hnn j)])) (sq_nonneg η))
      rw [integral_const_mul, integral_finsetSum univ fun j _ ↦ hwe j] at hi
      have hev : ∀ j : Fin n, ∫ ω, max 0 (w_t ω j) *
          ‖gradStoch j (y j k ω) (ξ_t kF ω) - gradF j (y j k ω)‖ ^ 2 ∂P ≤
            (∫ ω, w_t ω j ∂P) * σ ^ 2 := fun j ↦ by
        have hφ : AEStronglyMeasurable (fun p : ((Fin n → ℝ) × (Fin n → E)) × Ξ ↦
              max 0 (p.1.1 j) * ‖gradStoch j (p.1.2 j) p.2 - gradF j (p.1.2 j)‖ ^ 2)
            ((P.map Z).prod μ_batch) := ((measurable_const.sup ((measurable_pi_apply j).comp
          (measurable_fst.comp measurable_fst))).mul (((((hSM j).comp
            ((hpj j).prodMk measurable_snd)).sub ((hgmf j).comp (hpj j))).norm).pow_const
            2)).aestronglyMeasurable
        obtain ⟨hp, hfub⟩ := integral_indep_hasLaw_eq hZ (hξ_law kF) (hξ_indep kF) hφ (hwe j)
        have hm' : Measurable (fun z : (Fin n → ℝ) × (Fin n → E) ↦ max 0 (z.1 j) * σ ^ 2) :=
          (measurable_const.sup ((measurable_pi_apply j).comp measurable_fst)).mul_const _
        have hmi := (integrable_map_measure hm'.aestronglyMeasurable hZ).mpr
          ((integrable_const (0 : ℝ) |>.sup ((hw_mem j).integrable one_le_two)).mul_const _)
        refine hfub.trans_le ((integral_mono hp.integral_prod_left hmi fun z ↦ by
          dsimp only; rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hVar j (z.2 j)) (le_max_left 0 _)).trans_eq ?_)
        rw [integral_map hZ hm'.aestronglyMeasurable, integral_mul_const]
        exact congrArg (· * σ ^ 2) (integral_congr_ae (hw_nn.mono fun ω hnn ↦ by
          dsimp only [Z]; rw [max_eq_right (hnn j)]))
      have hsv : ∑ j : Fin n, ∫ ω, max 0 (w_t ω j) *
          ‖gradStoch j (y j k ω) (ξ_t kF ω) - gradF j (y j k ω)‖ ^ 2 ∂P ≤ σ ^ 2 :=
        (sum_le_sum fun j _ ↦ hev j).trans_eq (by rw [← sum_mul, hwms, one_mul])
      nlinarith only [hi.trans (mul_le_mul_of_nonneg_left hsv (sq_nonneg η)), hm1,
        show 0 ≤ σ ^ 2 * η ^ 2 by positivity]
    have hAB : u_seq (k + 1) = (∫ ω, ‖A ω‖ ^ 2 ∂P) + (∫ ω, ‖Err ω‖ ^ 2 ∂P) := by
      have hci := (integrable_inner_of_memLp hAm hBm).const_mul (-2)
      have hBi := integrable_norm_sq hBm
      have hcb_int : Integrable (fun ω ↦ -2 * ⟪A ω, Err ω⟫ + ‖Err ω‖ ^ 2) P := hci.add hBi
      have hpt : (fun ω ↦ ‖by_ (k + 1) ω - θStar‖ ^ 2) =
          fun ω ↦ ‖A ω‖ ^ 2 + (-2 * ⟪A ω, Err ω⟫ + ‖Err ω‖ ^ 2) := by
        ext ω; rw [show by_ (k + 1) ω - θStar = A ω - Err ω by
          dsimp only [A, Err, by_, y]
          rw [sum_congr rfl fun i _ ↦
            congrArg (w_t ω i • ·) (fedAvgLocal_succ_of_lt _ _ _ _ _ hkl)]
          simp only [smul_sub, sum_sub_distrib, smul_sum, smul_comm η]; abel, norm_sub_sq_real]
        ring
      dsimp only [u_seq]; rw [hpt, integral_add (integrable_norm_sq hAm) hcb_int,
        integral_add hci hBi, integral_const_mul, hcz, mul_zero, zero_add]
    have h1a : Integrable (fun ω ↦ (1 - η * μ) * ‖by_ k ω - θStar‖ ^ 2) P :=
      (integrable_norm_sq ((hbm k hkl.le).sub (memLp_const θStar))).const_mul (1 - η * μ)
    have h1b := hi2.const_mul (-2 * η)
    have h2a : Integrable (fun ω ↦ (2 / (K : ℝ)) * ‖by_ k ω - θ_curr ω‖ ^ 2) P :=
      (integrable_norm_sq ((hbm k hkl.le).sub hθ_mem)).const_mul (2 / (K : ℝ))
    have h2b := hi4.const_mul (3 / (K : ℝ)); have h3a := hi5.const_mul (((K : ℝ) + 1) * η ^ 2)
    have h3b := hi6.const_mul ((K : ℝ) * η ^ 2)
    have hm_ae := integral_mono_ae (integrable_norm_sq hAm)
      (Integrable.add (h1a.add h1b) ((h2a.add h2b).add (h3a.add h3b)))
      ((hw_nn.and hwf).mono fun ω ⟨hnn, hs⟩ ↦ by
        dsimp only [Pi.add_apply]; rw [← add_assoc]
        have hAe : ‖A ω‖ ^ 2 = ‖by_ k ω - θStar‖ ^ 2 +
            (∑ i : Fin n, w_t ω i * (-2 * η * ⟪by_ k ω - θStar, gradF i (y i k ω)⟫)) +
            η ^ 2 * ‖∑ i : Fin n, w_t ω i • gradF i (y i k ω)‖ ^ 2 := by
          dsimp only [A]; rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            real_inner_smul_right, inner_sum]
          have hsi : -2 * (η * ∑ i : Fin n, ⟪by_ k ω - θStar, w_t ω i • gradF i (y i k ω)⟫) =
              ∑ i : Fin n, w_t ω i * (-2 * η * ⟪by_ k ω - θStar, gradF i (y i k ω)⟫) := by
            rw [show -2 * (η * ∑ i : Fin n, ⟪by_ k ω - θStar, w_t ω i • gradF i (y i k ω)⟫) =
              (-2 * η) * ∑ i : Fin n, ⟪by_ k ω - θStar, w_t ω i • gradF i (y i k ω)⟫ by ring,
              mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_right]; ring
          linarith only [hsi]
        have hss := mul_le_mul_of_nonneg_left (norm_sum_smul_sq_le_sum_mul_norm_sq univ
          (fun i _ ↦ hnn i) hs (fun i ↦ gradF i (y i k ω))) (sq_nonneg η)
        have hcd : ‖by_ k ω - θStar‖ ^ 2 ≤ ∑ i : Fin n, w_t ω i * ‖y i k ω - θStar‖ ^ 2 := by
          rw [show by_ k ω - θStar = ∑ i : Fin n, w_t ω i • (y i k ω - θStar) by
            dsimp only [by_]
            nth_rw 1 [show θStar = ∑ i : Fin n, w_t ω i • θStar by rw [← sum_smul, hs, one_smul]]
            rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm]
          exact norm_sum_smul_sq_le_sum_mul_norm_sq univ (fun i _ ↦ hnn i) hs _
        have hsp := (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (inner_step_pointwise_le hμ hηp
          hKp (hSmooth i) (hConv i) (θ_curr ω) (y i k ω) (by_ k ω) θStar) (hnn i)).trans_eq (by
          have hl : ∀ i : Fin n, w_t ω i * (-η * μ * ‖y i k ω - θStar‖ ^ 2 -
              2 * η * (F i (θ_curr ω) - F i θStar) + (2 / (K : ℝ)) * ‖by_ k ω - θ_curr ω‖ ^ 2 +
              (3 / (K : ℝ)) * ‖y i k ω - θ_curr ω‖ ^ 2 +
              (K : ℝ) * η ^ 2 * ‖gradF i (y i k ω)‖ ^ 2 +
              (K : ℝ) * η ^ 2 * ‖gradF i (θ_curr ω)‖ ^ 2) =
                ((-η * μ) * (w_t ω i * ‖y i k ω - θStar‖ ^ 2) +
                  (-2 * η) * (w_t ω i * (F i (θ_curr ω) - F i θStar))) +
                (((2 / (K : ℝ)) * ‖by_ k ω - θ_curr ω‖ ^ 2) * w_t ω i +
                  (3 / (K : ℝ)) * (w_t ω i * ‖y i k ω - θ_curr ω‖ ^ 2)) +
                ((K : ℝ) * η ^ 2 * (w_t ω i * ‖gradF i (y i k ω)‖ ^ 2) +
                  (K : ℝ) * η ^ 2 * (w_t ω i * ‖gradF i (θ_curr ω)‖ ^ 2)) := fun _ ↦ by ring
          simp_rw [hl, sum_add_distrib, ← mul_sum]; rw [hs, mul_one])
        dsimp only [y] at *
        linarith only [hAe, hss, mul_le_mul_of_nonneg_left hcd (mul_pos hηp hμ).le, hsp])
    rw [integral_add' (h1a.add h1b) ((h2a.add h2b).add (h3a.add h3b)), integral_add' h1a h1b,
      integral_add' (h2a.add h2b) (h3a.add h3b), integral_add' h2a h2b, integral_add' h3a h3b]
      at hm_ae
    simp only [integral_const_mul] at hm_ae
    have hM1 : 1 ≤ (m : ℝ) ^ 2 * (Sigma + 1) := by nlinarith only [hm1, hSigma_nn]
    have hms : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm1]
    have hKηG : 0 ≤ (K : ℝ) * η ^ 2 * G ^ 2 := by positivity
    have hb3 : (2 / (K : ℝ)) * (∫ ω, ‖by_ k ω - θ_curr ω‖ ^ 2 ∂P) ≤
        2 * (K : ℝ) * ((m : ℝ) ^ 2 * (Sigma + 1)) * η ^ 2 * G ^ 2 := by
      have hm2 : (m : ℝ) * (Sigma + 1) ≤ (m : ℝ) ^ 2 * (Sigma + 1) :=
        mul_le_mul_of_nonneg_right hms (by linarith only [hSigma_nn])
      exact ((mul_le_mul_of_nonneg_left (hbd kF) (by positivity)).trans_eq (show
        (2 / (K : ℝ)) * ((m : ℝ) * (Sigma + 1) * (K : ℝ) ^ 2 * η ^ 2 * G ^ 2) =
          2 * (K : ℝ) * ((m : ℝ) * (Sigma + 1)) * η ^ 2 * G ^ 2 by field_simp [hKne])).trans
        (by nlinarith only [hm2, hKηG])
    have hb4 : (3 / (K : ℝ)) * (∫ ω, ∑ i : Fin n, w_t ω i * ‖y i k ω - θ_curr ω‖ ^ 2 ∂P) ≤
        3 * (K : ℝ) * ((m : ℝ) ^ 2 * (Sigma + 1)) * η ^ 2 * G ^ 2 :=
      ((mul_le_mul_of_nonneg_left hydl (by positivity)).trans_eq (show
        (3 / (K : ℝ)) * ((K : ℝ) ^ 2 * η ^ 2 * G ^ 2) = 3 * (K : ℝ) * η ^ 2 * G ^ 2 by
          field_simp [hKne])).trans (by nlinarith only [hM1, hKηG])
    have hb5 : ((K : ℝ) + 1) * η ^ 2 * (∫ ω, ∑ i : Fin n, w_t ω i * ‖gradF i (y i k ω)‖ ^ 2 ∂P) ≤
        ((K : ℝ) + 1) * ((m : ℝ) ^ 2 * (Sigma + 1)) * η ^ 2 * G ^ 2 :=
      (mul_le_mul_of_nonneg_left hgl (by positivity)).trans (by
        nlinarith only [hM1, show 0 ≤ ((K : ℝ) + 1) * η ^ 2 * G ^ 2 by positivity])
    have hb6 : (K : ℝ) * η ^ 2 * (∫ ω, ∑ i : Fin n, w_t ω i * ‖gradF i (θ_curr ω)‖ ^ 2 ∂P) ≤
        (K : ℝ) * ((m : ℝ) ^ 2 * (Sigma + 1)) * η ^ 2 * G ^ 2 :=
      (mul_le_mul_of_nonneg_left hg0 (by positivity)).trans (by nlinarith only [hM1, hKηG])
    dsimp only [y] at hb4 hb5; dsimp only [u_seq] at *; rw [hAB]
    have h78 : (7 * (K : ℝ) + 1) * ((m : ℝ) ^ 2 * (Sigma + 1)) * η ^ 2 * G ^ 2 ≤
        8 * ((K : ℝ) + 1) * (m : ℝ) ^ 2 * (Sigma + 1) * G ^ 2 * η ^ 2 := by
      nlinarith only [show 0 ≤ ((m : ℝ) ^ 2 * (Sigma + 1)) * η ^ 2 * G ^ 2 by positivity]
    change ∫ ω, ‖Err ω‖ ^ 2 ∂P ≤ (m : ℝ) * σ ^ 2 * η ^ 2 at hBv
    linarith only [hm_ae, hsk, hb3, hb4, hb5, hb6, hBv, h78]
  have hunrolled := unroll_linear_recurrence (mul_pos hηp hμ)
    (hημ ▸ one_div_le_one_div_of_le (by positivity) hu_ge) hK hrho
    (integral_nonneg fun _ ↦ sq_nonneg _) hδn hu0 hloc
  rw [integral_congr_ae (hbK.mono fun ω hω ↦ congrArg (fun x ↦ ‖x - θStar‖ ^ 2) hω)]
  refine hunrolled.trans_eq ?_; dsimp only [δe, η, Γ]; field_simp [hμ.ne', hup.ne']; ring
end FullRoundSpace

/-- Expected objective suboptimality upper bound after `T` rounds of federated averaging with
partial client participation (`|S_t| = m`), `K > 1` local SGD epochs per round, decaying stepsize
`decayStepsize μ L K`, and variational selection-skew bounds `rhoMin` and `rhoMax` (covering
state-dependent and AoI Markov selection policies without requiring `w t ⟂ᵢ θ^t`). -/
theorem th1_convergence_bound_of_skew_ineq {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ξ] {μ_batch : Measure Ξ} [IsProbabilityMeasure μ_batch]
    {n m K : ℕ} (T : ℕ) (hm : 0 < m) (hK : 1 < K)
    {L μ G σ Sigma rhoMin rhoMax : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hSigma_nonneg : 0 ≤ Sigma) (hrho : 0 < rhoMin) (hrho_le : rhoMin ≤ rhoMax)
    {F : Fin n → E → ℝ} {gradF : Fin n → E → E} {q : Fin n → ℝ}
    {θStar : E} {θLocalStar : Fin n → E} (θ₀ : E)
    (hq : IsProbDist q) (hSmooth : ∀ i : Fin n, HasLipschitzGrad L (F i) (gradF i))
    (hConv : ∀ i : Fin n, StrongConvexOn Set.univ μ (F i))
    (hGlobalMin : IsMinOn (globalLoss F q) Set.univ θStar)
    (hLocalMin : ∀ i : Fin n, IsMinOn (F i) Set.univ (θLocalStar i))
    {gradStoch : Fin n → E → Ξ → E}
    (hStochMeas : ∀ i : Fin n, Measurable (Function.uncurry (gradStoch i)))
    (hStochMem : ∀ (i : Fin n) (θ : E), MemLp (gradStoch i θ) 2 μ_batch)
    (hUnbiased : ∀ (i : Fin n) (θ : E), ∫ b, gradStoch i θ b ∂μ_batch = gradF i θ)
    (hVar : ∀ (i : Fin n) (θ : E), ∫ b, ‖gradStoch i θ b - gradF i θ‖ ^ 2 ∂μ_batch ≤ σ ^ 2)
    {S : ℕ → Ω → Finset (Fin n)} {w : ℕ → Ω → Fin n → ℝ} {ξ : ℕ → Fin K → Ω → Ξ}
    (hScard : ∀ t < T, ∀ᵐ ω ∂P, (S t ω).card = m)
    (hw_nonneg : ∀ t < T, ∀ᵐ ω ∂P, ∀ i : Fin n, 0 ≤ w t ω i)
    (hw_zero : ∀ t < T, ∀ᵐ ω ∂P, ∀ i ∉ S t ω, w t ω i = 0)
    (hw_sum : ∀ t < T, ∀ᵐ ω ∂P, ∑ i ∈ S t ω, w t ω i = 1)
    (hw_mem : ∀ t < T, ∀ i : Fin n, MemLp (fun ω ↦ w t ω i) 2 P)
    (hSigma : ∀ t < T, totalWeightVariance P (fun i ω ↦ w t ω i) ≤ Sigma)
    (hξ_law : ∀ t < T, ∀ k : Fin K, HasLaw (ξ t k) μ_batch P) (hξ_indep : ∀ t < T, ∀ k : Fin K,
      (fun ω ↦ (w t ω, fun i : Fin n ↦
        fedAvgLocal gradStoch (fedAvgGlobal μ L gradStoch S w ξ θ₀ t ω)
          (decayStepsize μ L K t) (fun r ↦ ξ t r ω) i k.val)) ⟂ᵢ[P] ξ t k)
    (hG_bound : ∀ t < T, ∀ (k : Fin K) (i : Fin n), ∀ᵐ ω ∂P, ∫ b, ‖gradStoch i
        (fedAvgLocal gradStoch (fedAvgGlobal μ L gradStoch S w ξ θ₀ t ω)
          (decayStepsize μ L K t) (fun r ↦ ξ t r ω) i k.val) b‖ ^ 2 ∂μ_batch ≤ G ^ 2)
    (hSkewMin : ∀ t < T, ∀ θ' : E,
      rhoMin * (globalLoss F q θ' - ∑ k : Fin n, q k * F k (θLocalStar k)) ≤
        ∫ ω, ∑ k ∈ S t ω, w t ω k * (F k θ' - F k (θLocalStar k)) ∂P)
    (hSkewMin_traj : ∀ t < T,
      rhoMin * ∫ ω, (globalLoss F q (fedAvgGlobal μ L gradStoch S w ξ θ₀ t ω) -
          ∑ k : Fin n, q k * F k (θLocalStar k)) ∂P ≤
        ∫ ω, ∑ k ∈ S t ω, w t ω k *
          (F k (fedAvgGlobal μ L gradStoch S w ξ θ₀ t ω) - F k (θLocalStar k)) ∂P)
    (hSkewMax : ∀ t < T,
      ∫ ω, ∑ k ∈ S t ω, w t ω k * (F k θStar - F k (θLocalStar k)) ∂P ≤
        rhoMax * localGlobalGap F q θStar θLocalStar) :
    ∫ ω, globalLoss F q (fedAvgGlobal μ L gradStoch S w ξ θ₀ T ω) ∂P - globalLoss F q θStar ≤
      convergeBound L μ K m T G σ (localGlobalGap F q θStar θLocalStar) Sigma
        rhoMin rhoMax (‖θ₀ - θStar‖ ^ 2) := by
  let Γ := localGlobalGap F q θStar θLocalStar; let γ := gammaConst μ L K
  let Mv := 16 * G ^ 2 * (K : ℝ) * (m : ℝ) ^ 2 * ((K : ℝ) + 1) * (Sigma + 1) +
    (m : ℝ) * (K : ℝ) * σ ^ 2
  set θ_tr := fedAvgGlobal μ L gradStoch S w ξ θ₀
  have hL : 0 < L := hμ.trans_le hμL; have hK2 : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith only [hK2]
  have hΓn := localGlobalGap_nonneg hq θStar hLocalMin
  have hγ_ge : 4 * (K : ℝ) * ((K : ℝ) + 1) ≤ γ := by
    rw [show γ = gammaConst μ L K from rfl, gammaConst_def]
    exact (le_mul_of_one_le_right (by positivity) ((one_le_div hμ).mpr hμL)).trans_eq (by ring)
  have hγp : 0 < γ := by nlinarith only [hK2, hγ_ge]
  have hGS := globalLoss_hasLipschitzGrad hq hSmooth
  have hbn := remark3_bias_term_nonneg hL.le hμ hK hΓn hrho hrho_le
  have hqn : 0 ≤ (1 / (rhoMin * ((K : ℝ) - 1) * μ ^ 2)) * Mv +
      6 * L * Γ / (((K : ℝ) - 1) * μ ^ 2) := by dsimp only [Mv]; positivity
  by_cases hE : Nontrivial E
  · by_cases hT : T = 0
    · subst hT; simp only [θ_tr, fedAvgGlobal_zero, integral_const, probReal_univ, one_smul]
      rw [convergeBound_def]
      have h1 : (1 / (((0 : ℕ) : ℝ) + γ)) * (L / 2) * (γ * ‖θ₀ - θStar‖ ^ 2) =
          L / 2 * ‖θ₀ - θStar‖ ^ 2 := by
        simp only [Nat.cast_zero, zero_add]; field_simp [hγp.ne']
      nlinarith only [hGS.sub_le_half_mul_norm_sub_sq_of_isMin hGlobalMin θ₀, h1,
        show 0 ≤ (1 / (((0 : ℕ) : ℝ) + γ)) * (L / 2) by positivity, hqn, hbn]
    · have hTp : 0 < T := Nat.pos_of_ne_zero hT
      have hru : rhoMin ≤ L / μ := @selectionSkew_le_L_div_mu E _ _ hE n μ L rhoMin hμ
        hμL F gradF q θLocalStar hq hSmooth hConv hLocalMin Ω _ P _ (S 0) (w 0)
        ((hw_nonneg 0 hTp).mono fun _ h i _ ↦ h i) (hw_sum 0 hTp) (hSkewMin 0 hTp)
      have hr := fun (t : ℕ) (ht : t < T) (hm0 : AEMeasurable (θ_tr t) P)
          (hl0 : MemLp (θ_tr t) 2 P) ↦ single_round_step_le hm hK (u_denom := (t : ℝ) + γ) hμ
          hSigma_nonneg hrho hrho_le (by linarith only [hγ_ge, Nat.cast_nonneg (α := ℝ) t]) hq
          hSmooth hConv hGlobalMin hLocalMin hStochMeas hStochMem hUnbiased hVar
          (θ_curr := θ_tr t) (θ_next := θ_tr (t + 1))
          (fun ω ↦ by simp only [θ_tr, fedAvgGlobal_succ, decayStepsize_def, γ]) hm0 hl0
          (hScard t ht) (hw_nonneg t ht) (hw_zero t ht) (hw_sum t ht) (hw_mem t ht) (hSigma t ht)
          (hξ_law t ht) (fun k ↦ by simpa [θ_tr, decayStepsize_def] using hξ_indep t ht k)
          (fun k i ↦ by simpa [θ_tr, decayStepsize_def] using hG_bound t ht k i)
          (hSkewMin_traj t ht) (hSkewMax t ht)
      have hreg : ∀ t ≤ T, AEMeasurable (θ_tr t) P ∧ MemLp (θ_tr t) 2 P := fun t ht ↦ by
        induction t with
        | zero =>
          have h0 : θ_tr 0 = fun _ ↦ θ₀ := funext fun ω ↦ fedAvgGlobal_zero _ _ _ _ _ _ _ ω
          rw [h0]; exact ⟨aemeasurable_const, memLp_const θ₀⟩
        | succ t ih =>
          have htl := Nat.lt_of_succ_le ht; exact (hr t htl (ih htl.le).1 (ih htl.le).2).1
      let b' := ((K : ℝ) - 1) * rhoMin; let b := ((K : ℝ) - 1 / 4) + ((K : ℝ) - 1) * rhoMin
      let cQ := (8 * (K : ℝ) * ((K : ℝ) + 1) * (m : ℝ) ^ 2 * (Sigma + 1) * G ^ 2 +
        (m : ℝ) * (K : ℝ) * σ ^ 2) / μ ^ 2
      let dL := 2 * (K : ℝ) * (rhoMax - rhoMin) * Γ / μ
      let A₀ := γ * ‖θ₀ - θStar‖ ^ 2 + (1 / (rhoMin * ((K : ℝ) - 1) * μ ^ 2)) * Mv +
        6 * L * Γ / (((K : ℝ) - 1) * μ ^ 2)
      let E₀ := 2 * (K : ℝ) * Γ * (rhoMax / rhoMin - 1) / (((K : ℝ) - 1) * μ)
      have hb_le : b ≤ γ := by
        dsimp only [b, γ]; rw [gammaConst_def]
        exact (show ((K : ℝ) - 1 / 4) + ((K : ℝ) - 1) * rhoMin ≤ 2 * (K : ℝ) * (L / μ) by
          nlinarith only [hK2, (one_le_div hμ).mpr hμL, hrho, hru]).trans
          ((mul_le_mul_of_nonneg_right (show 2 * (K : ℝ) ≤ 4 * (K : ℝ) * ((K : ℝ) + 1) by
            nlinarith only [hK2]) (by positivity)).trans_eq (by ring))
      have hbb' : 1 + b' ≤ b := by dsimp only [b, b']; linarith only [hK2]
      have hE₀n : 0 ≤ E₀ := by
        have := sub_nonneg.mpr ((one_le_div hrho).mpr hrho_le); dsimp only [E₀, Γ]; positivity
      have hcQ : cQ ≤ b' * A₀ := by
        have h1 : b' * ((1 / (rhoMin * ((K : ℝ) - 1) * μ ^ 2)) * Mv) = Mv / μ ^ 2 := by
          dsimp only [b']; field_simp [hrho.ne', hK1.ne', hμ.ne']
        have h4 : cQ ≤ Mv / μ ^ 2 := div_le_div_of_nonneg_right (by
          dsimp only [Mv]; nlinarith only [show 0 ≤ G ^ 2 * (K : ℝ) * (m : ℝ) ^ 2 *
            ((K : ℝ) + 1) * (Sigma + 1) by positivity]) (sq_nonneg μ)
        dsimp only [A₀]; nlinarith only [h1, h4, show 0 ≤ b' * (γ * ‖θ₀ - θStar‖ ^ 2) by
          positivity, show 0 ≤ b' * (6 * L * Γ / (((K : ℝ) - 1) * μ ^ 2)) by positivity]
      have hdL : dL ≤ b * E₀ := (show b' * E₀ = dL by
        dsimp only [b', E₀, dL]; field_simp [hrho.ne', hK1.ne', hμ.ne']) ▸
          mul_le_mul_of_nonneg_right (by linarith only [hbb']) hE₀n
      have hΔ₀ : ∫ ω, ‖θ_tr 0 ω - θStar‖ ^ 2 ∂P ≤ A₀ / γ + E₀ := by
        simp only [θ_tr, fedAvgGlobal_zero, integral_const, probReal_univ, one_smul]
        linarith only [show ‖θ₀ - θStar‖ ^ 2 = (γ * ‖θ₀ - θStar‖ ^ 2) / γ from
            (mul_div_cancel_left₀ _ hγp.ne').symm,
          div_le_div_of_nonneg_right (show γ * ‖θ₀ - θStar‖ ^ 2 ≤ A₀ by
            dsimp only [A₀]; linarith only [hqn]) hγp.le, hE₀n]
      have hΔT := scalar_recurrence_le (Δ := fun t ↦ ∫ ω, ‖θ_tr t ω - θStar‖ ^ 2 ∂P)
        hγp hb_le hbb' (by dsimp only [A₀]; positivity) hcQ hdL hΔ₀
        (fun t ht ↦ (hr t ht (hreg t ht.le).1 (hreg t ht.le).2).2) T le_rfl
      have hTm := (hreg T le_rfl).2
      have hFTi := integrable_sub_of_lipschitz_isMin hGS hGlobalMin hTm
      have hF : Integrable (fun ω ↦ globalLoss F q (θ_tr T ω)) P :=
        (hFTi.add (integrable_const (globalLoss F q θStar))).congr
          (ae_of_all P fun _ ↦ by dsimp only [Pi.add_apply]; ring)
      rw [show ∫ ω, globalLoss F q (θ_tr T ω) ∂P - globalLoss F q θStar =
          ∫ ω, (globalLoss F q (θ_tr T ω) - globalLoss F q θStar) ∂P by
        rw [integral_sub hF (integrable_const _), integral_const, probReal_univ, one_smul]]
      have hsm := (integral_mono hFTi ((integrable_norm_sq (hTm.sub
        (memLp_const θStar))).const_mul (L / 2)) fun ω ↦
          hGS.sub_le_half_mul_norm_sub_sq_of_isMin hGlobalMin _).trans_eq
        (integral_const_mul _ _)
      refine hsm.trans ((mul_le_mul_of_nonneg_left hΔT (by positivity)).trans_eq ?_)
      rw [convergeBound_def]; dsimp only [A₀, E₀, γ, Γ, Mv]
      have hTγ : (T : ℝ) + gammaConst μ L K ≠ 0 := by positivity
      field_simp [hTγ, hK1.ne', hμ.ne', hrho.ne']
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    simp only [show ∀ ω, θ_tr T ω = θStar from fun _ ↦ Subsingleton.elim _ _,
      integral_const, probReal_univ, one_smul, sub_self]; rw [convergeBound_def]
    nlinarith only [show 0 ≤ (1 / ((T : ℝ) + γ)) * (L / 2) by positivity,
      show 0 ≤ γ * ‖θ₀ - θStar‖ ^ 2 by positivity, hqn, hbn]

/-- For an oblivious client selection round where aggregation weights `w_t` are independent of
the current iterate `θ_t`, a uniform lower bound `rhoMin ≤ selectionSkew ... θ'` automatically
implies the trajectory selection-skew bound `rhoMin ≤ trajectorySelectionSkew ... θ_t`. -/
theorem trajectorySelectionSkew_ge_of_indep {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {L rhoMin : ℝ}
    {F : Fin n → E → ℝ} {gradF : Fin n → E → E} {q : Fin n → ℝ}
    {θStar : E} {θLocalStar : Fin n → E}
    (hSmooth : ∀ i : Fin n, HasLipschitzGrad L (F i) (gradF i))
    (hGlobalMin : IsMinOn (globalLoss F q) Set.univ θStar)
    (hLocalMin : ∀ i : Fin n, IsMinOn (F i) Set.univ (θLocalStar i))
    (hΓ_pos : 0 < localGlobalGap F q θStar θLocalStar)
    {S_t : Ω → Finset (Fin n)} {w_t : Ω → Fin n → ℝ} {θ_t : Ω → E}
    (hθ_mem : MemLp θ_t 2 P) (hw_zero : ∀ᵐ ω ∂P, ∀ i ∉ S_t ω, w_t ω i = 0)
    (hw_mem : ∀ i : Fin n, MemLp (fun ω ↦ w_t ω i) 2 P) (hw_indep : w_t ⟂ᵢ[P] θ_t)
    (hSkewMin : ∀ θ' : E, rhoMin ≤ selectionSkew F q θLocalStar P S_t w_t θ') :
    rhoMin ≤ trajectorySelectionSkew F q θLocalStar P S_t w_t θ_t := by
  have hFi := fun i ↦ integrable_sub_of_lipschitz_isMin (hSmooth i) (hLocalMin i) hθ_mem
  have hden_int : Integrable (fun ω ↦
      globalLoss F q (θ_t ω) - ∑ k : Fin n, q k * F k (θLocalStar k)) P :=
    (integrable_finsetSum univ fun k _ ↦ (hFi k).const_mul (q k)).congr (ae_of_all P fun ω ↦ by
      dsimp only; rw [globalLoss_def, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ ↦ mul_sub (q k) (F k (θ_t ω)) (F k (θLocalStar k)))
  have hden_pos :
      0 < ∫ ω, (globalLoss F q (θ_t ω) - ∑ k : Fin n, q k * F k (θLocalStar k)) ∂P :=
    hΓ_pos.trans_le ((show localGlobalGap F q θStar θLocalStar =
      ∫ _, localGlobalGap F q θStar θLocalStar ∂P by simp).trans_le
        (integral_mono (integrable_const _) hden_int fun ω ↦ localGlobalGap_le_sub hGlobalMin _))
  rw [trajectorySelectionSkew_def, le_div_iff₀ hden_pos]
  have hind : ∀ i : Fin n,
      (fun ω ↦ w_t ω i) ⟂ᵢ[P] (fun ω ↦ F i (θ_t ω) - F i (θLocalStar i)) := fun i ↦
    hw_indep.comp (measurable_pi_apply i) ((hSmooth i).continuous.measurable.sub_const _)
  have hpr : ∀ i, Integrable (fun ω ↦ w_t ω i * (F i (θ_t ω) - F i (θLocalStar i))) P :=
    fun i ↦ (hind i).integrable_mul ((hw_mem i).integrable one_le_two) (hFi i)
  rw [integral_congr_ae (hw_zero.mono fun ω hz ↦
      sum_subset (subset_univ _) fun i _ hi ↦ by simp [hz i hi]),
    integral_finsetSum univ fun i _ ↦ hpr i,
    show ∑ i : Fin n, ∫ ω, w_t ω i * (F i (θ_t ω) - F i (θLocalStar i)) ∂P =
      ∫ ω', ∑ i : Fin n, (∫ ω, w_t ω i ∂P) * (F i (θ_t ω') - F i (θLocalStar i)) ∂P by
      rw [integral_finsetSum univ fun i _ ↦ (hFi i).const_mul _]
      exact sum_congr rfl fun i _ ↦ ((hind i).integral_fun_mul_eq_mul_integral
        (hw_mem i).aestronglyMeasurable (hFi i).aestronglyMeasurable).trans
        (integral_const_mul _ _).symm,
    ← integral_const_mul]
  refine integral_mono (hden_int.const_mul rhoMin)
    (integrable_finsetSum univ fun i _ ↦ (hFi i).const_mul _) fun ω' ↦ ?_
  have h1 := (le_div_iff₀ (selectionSkew_denom_pos hGlobalMin hΓ_pos (θ_t ω'))).mp
    (selectionSkew_def F q θLocalStar P S_t w_t (θ_t ω') ▸ hSkewMin (θ_t ω'))
  rw [integral_congr_ae (hw_zero.mono fun ω hz ↦ sum_subset (subset_univ _)
    fun i _ hi ↦ by simp [hz i hi]), integral_finsetSum univ fun i _ ↦
      ((hw_mem i).integrable one_le_two).mul_const _] at h1
  exact h1.trans_eq (sum_congr rfl fun _ _ ↦ integral_mul_const _ _)

/-- Expected objective suboptimality upper bound after `T` rounds of federated averaging with
partial client participation (`|S_t| = m`), `K > 1` local SGD epochs per round, decaying stepsize
`decayStepsize μ L K`, uniform weight-variance bound `Sigma`, and `selectionSkew` /
`trajectorySelectionSkew` bounds when `0 < localGlobalGap` (covering general state-dependent and
AoI Markov client selection policies). -/
theorem th1_convergence_bound {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ξ] {μ_batch : Measure Ξ} [IsProbabilityMeasure μ_batch]
    {n m K : ℕ} (T : ℕ) (hm : 0 < m) (hK : 1 < K)
    {L μ G σ Sigma rhoMin rhoMax : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hSigma_nonneg : 0 ≤ Sigma) (hrho : 0 < rhoMin) (hrho_le : rhoMin ≤ rhoMax)
    {F : Fin n → E → ℝ} {gradF : Fin n → E → E} {q : Fin n → ℝ}
    {θStar : E} {θLocalStar : Fin n → E} (θ₀ : E)
    (hq : IsProbDist q) (hSmooth : ∀ i : Fin n, HasLipschitzGrad L (F i) (gradF i))
    (hConv : ∀ i : Fin n, StrongConvexOn Set.univ μ (F i))
    (hGlobalMin : IsMinOn (globalLoss F q) Set.univ θStar)
    (hLocalMin : ∀ i : Fin n, IsMinOn (F i) Set.univ (θLocalStar i))
    (hΓ_pos : 0 < localGlobalGap F q θStar θLocalStar) {gradStoch : Fin n → E → Ξ → E}
    (hStochMeas : ∀ i : Fin n, Measurable (Function.uncurry (gradStoch i)))
    (hStochMem : ∀ (i : Fin n) (θ : E), MemLp (gradStoch i θ) 2 μ_batch)
    (hUnbiased : ∀ (i : Fin n) (θ : E), ∫ b, gradStoch i θ b ∂μ_batch = gradF i θ)
    (hVar : ∀ (i : Fin n) (θ : E), ∫ b, ‖gradStoch i θ b - gradF i θ‖ ^ 2 ∂μ_batch ≤ σ ^ 2)
    {S : ℕ → Ω → Finset (Fin n)} {w : ℕ → Ω → Fin n → ℝ} {ξ : ℕ → Fin K → Ω → Ξ}
    (hScard : ∀ t < T, ∀ᵐ ω ∂P, (S t ω).card = m)
    (hw_nonneg : ∀ t < T, ∀ᵐ ω ∂P, ∀ i : Fin n, 0 ≤ w t ω i)
    (hw_zero : ∀ t < T, ∀ᵐ ω ∂P, ∀ i ∉ S t ω, w t ω i = 0)
    (hw_sum : ∀ t < T, ∀ᵐ ω ∂P, ∑ i ∈ S t ω, w t ω i = 1)
    (hw_mem : ∀ t < T, ∀ i : Fin n, MemLp (fun ω ↦ w t ω i) 2 P)
    (hSigma : ∀ t < T, totalWeightVariance P (fun i ω ↦ w t ω i) ≤ Sigma)
    (hξ_law : ∀ t < T, ∀ k : Fin K, HasLaw (ξ t k) μ_batch P) (hξ_indep : ∀ t < T, ∀ k : Fin K,
      (fun ω ↦ (w t ω, fun i : Fin n ↦
        fedAvgLocal gradStoch (fedAvgGlobal μ L gradStoch S w ξ θ₀ t ω)
          (decayStepsize μ L K t) (fun r ↦ ξ t r ω) i k.val)) ⟂ᵢ[P] ξ t k)
    (hG_bound : ∀ t < T, ∀ (k : Fin K) (i : Fin n), ∀ᵐ ω ∂P, ∫ b, ‖gradStoch i
        (fedAvgLocal gradStoch (fedAvgGlobal μ L gradStoch S w ξ θ₀ t ω)
          (decayStepsize μ L K t) (fun r ↦ ξ t r ω) i k.val) b‖ ^ 2 ∂μ_batch ≤ G ^ 2)
    (hSkewMin : ∀ t < T, ∀ θ' : E, rhoMin ≤ selectionSkew F q θLocalStar P (S t) (w t) θ')
    (hSkewMin_traj : ∀ t < T,
      rhoMin ≤ trajectorySelectionSkew F q θLocalStar P (S t) (w t)
        (fedAvgGlobal μ L gradStoch S w ξ θ₀ t))
    (hSkewMax : ∀ t < T, selectionSkew F q θLocalStar P (S t) (w t) θStar ≤ rhoMax) :
    ∫ ω, globalLoss F q (fedAvgGlobal μ L gradStoch S w ξ θ₀ T ω) ∂P - globalLoss F q θStar ≤
      convergeBound L μ K m T G σ (localGlobalGap F q θStar θLocalStar)
        Sigma rhoMin rhoMax (‖θ₀ - θStar‖ ^ 2) := by
  set θ_tr := fedAvgGlobal μ L gradStoch S w ξ θ₀
  have hreg : ∀ t ≤ T, AEMeasurable (θ_tr t) P ∧ MemLp (θ_tr t) 2 P := fun t ht ↦ by
    induction t with
    | zero =>
      have h0 : θ_tr 0 = fun _ ↦ θ₀ := funext fun ω ↦ fedAvgGlobal_zero _ _ _ _ _ _ _ ω
      rw [h0]; exact ⟨aemeasurable_const, memLp_const θ₀⟩
    | succ t ih =>
      have htl := Nat.lt_of_succ_le ht
      exact single_round_memLp hSmooth hStochMeas hStochMem hVar
        (fun ω ↦ by simp only [θ_tr, fedAvgGlobal_succ]) (ih htl.le).1 (ih htl.le).2
        (hw_nonneg t htl) (hw_zero t htl) (hw_sum t htl) (hw_mem t htl) (hξ_law t htl)
        (hξ_indep t htl)
  refine th1_convergence_bound_of_skew_ineq T hm hK hμ hμL hSigma_nonneg hrho hrho_le θ₀ hq
    hSmooth hConv hGlobalMin hLocalMin hStochMeas hStochMem hUnbiased hVar hScard hw_nonneg
    hw_zero hw_sum hw_mem hSigma hξ_law hξ_indep hG_bound
    (fun t ht θ' ↦ (le_div_iff₀ (selectionSkew_denom_pos hGlobalMin hΓ_pos θ')).mp
      (by rw [← selectionSkew_def]; exact hSkewMin t ht θ'))
    (fun t ht ↦ ?_)
    (fun t ht ↦ (div_le_iff₀ hΓ_pos).mp
      (by rw [localGlobalGap_def, ← selectionSkew_def]; exact hSkewMax t ht))
  have hFi := fun k ↦ integrable_sub_of_lipschitz_isMin (hSmooth k) (hLocalMin k) (hreg t ht.le).2
  have hden_int : Integrable (fun ω ↦
      globalLoss F q (θ_tr t ω) - ∑ k : Fin n, q k * F k (θLocalStar k)) P :=
    (integrable_finsetSum univ fun k _ ↦ (hFi k).const_mul (q k)).congr (ae_of_all P fun ω ↦ by
      dsimp only; rw [globalLoss_def, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ ↦ mul_sub (q k) (F k (θ_tr t ω)) (F k (θLocalStar k)))
  have hden_pos :
      0 < ∫ ω, (globalLoss F q (θ_tr t ω) - ∑ k : Fin n, q k * F k (θLocalStar k)) ∂P :=
    hΓ_pos.trans_le ((show localGlobalGap F q θStar θLocalStar =
      ∫ _, localGlobalGap F q θStar θLocalStar ∂P by simp).trans_le
        (integral_mono (integrable_const _) hden_int fun ω ↦ localGlobalGap_le_sub hGlobalMin _))
  exact (le_div_iff₀ hden_pos).mp (by rw [← trajectorySelectionSkew_def]; exact hSkewMin_traj t ht)
end ConvergenceProof


end Papers.arxiv_2505_05099
