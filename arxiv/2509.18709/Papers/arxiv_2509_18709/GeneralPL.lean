module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2509_18709.GeneralOpt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2509_18709.AppVerify
/-!
# Polyak-Łojasiewicz Dynamic Regret Bounds for Adaptive Restarts

Formalization of `\label{thm:pl-ub}` (Section 5.2, lines 1083–1098 & proof lines 2237–2356 of
`main.tex`, `arXiv:2509.18709v1`) for Algorithm 3 (`alg:saageneral`)
under `IsGradOptOracle`, `HasPLCondition`, and `HasCdfLipGrad`, plus counterexamples to both
unrepaired expressions in `\label{thm:pl-ub}`.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2509_18709
/-! ### 1. Gradient-Oracle Feasibility, Measurability, and Integrability -/
section GradientOracleAPI
private lemma supportEvent_compl_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ} {G : ℕ → Measure ℝ} {D : ℕ → Ω → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hD : ∀ t < T, Measurable (D t)) (hmap : ∀ t < T, μ.map (D t) = G t)
    (hsupp : ∀ t < T, G t Sᶜ = 0) : μ {ω | ∀ t < T, D t ω ∈ S}ᶜ = 0 := by
  rw [show {ω | ∀ t < T, D t ω ∈ S}ᶜ = ⋃ t : Fin T, D t.val ⁻¹' Sᶜ by ext ω; simp [Fin.exists_iff],
    measure_iUnion_null_iff]; exact fun t ↦ by
      rw [← Measure.map_apply (hD t.val t.isLt) hS.compl, hmap _ t.isLt, hsupp _ t.isLt]
/-- Under `IsGradOptOracle`, `nsaaDecision T δ O x₀ eps D t` remains feasible in `X`. -/
theorem nsaaDecision_mem_of_gradOracle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {S : Set ℝ} {gradF : E → ℝ → E} {O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E}
    (hO : IsGradOptOracle X S gradF O) {T : ℕ} {δ : ℝ} {x₀ : E} (hx₀ : x₀ ∈ X)
    {eps D : ℕ → ℝ} (hD : ∀ k < T, D k ∈ S) {t : ℕ} (ht : t < T) (heps : 0 < eps t) :
    nsaaDecision T δ O x₀ eps D t ∈ X := by
  rcases eq_or_lt_of_le (nsaaEpochStart_le T δ D t) with heq | hlt
  · rwa [nsaaDecision_eq_of_eq T δ O x₀ eps D heq.symm]
  · rw [nsaaDecision_eq_of_lt T δ O x₀ eps D hlt]
    exact (hO D _ (t - 1) (eps t) (by omega)
      (fun k hk ↦ hD k ((Finset.mem_Icc.mp hk).2.trans_lt (by omega))) heps).1
/-- Uniform pathwise bound `|dynamicRegret ... T| ≤ 2 * Cf * T` under `IsGradOptOracle`. -/
theorem abs_dynamicRegret_nsaaDecision_le_of_gradOracle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} {S : Set ℝ} {F : E → ℝ → ℝ} {gradF : E → ℝ → E}
    {G : ℕ → Measure ℝ} {T : ℕ} {δ diamX Cf : ℝ} {O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E} {x₀ : E}
    {xStar : ℕ → E} {eps d : ℕ → ℝ} (hB : IsBoundedProblem X F G T diamX Cf)
    (hO : IsGradOptOracle X S gradF O) (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X)
    (heps : ∀ t < T, 0 < eps t) (hd : ∀ t < T, d t ∈ S) :
    |dynamicRegret (fun t x ↦ ∫ d', F x d' ∂(G t)) (nsaaDecision T δ O x₀ eps d) xStar T| ≤
      2 * Cf * (T : ℝ) := by
  rw [dynamicRegret_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    fun t ht ↦ ?_).trans_eq (by simp; ring : ∑ _t ∈ Finset.range T, (2 * Cf) = 2 * Cf * (T : ℝ)))
  have htT := Finset.mem_range.mp ht; have hb := ((isBoundedProblem_iff.mp hB).2.2.2.2.2.2 t htT).2
  exact (abs_sub _ _).trans ((add_le_add (hb _ (nsaaDecision_mem_of_gradOracle (δ := δ) hO hx₀ hd
    htT (heps t htT))).2 (hb _ (hxStar t htT)).2).trans_eq (two_mul Cf).symm)
/-- Measurability of the cumulative `dynamicRegret` of `nsaaDecision`. -/
theorem measurable_dynamicRegret_nsaaDecision {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {F : E → ℝ → ℝ} {G : ℕ → Measure ℝ} {T : ℕ} (δ : ℝ)
    {O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E} (x₀ : E) (xStar : ℕ → E) {eps : ℕ → ℝ} {D : ℕ → Ω → ℝ}
    (hD : ∀ t < T, Measurable (D t)) (heps : ∀ t < T, 0 < eps t)
    (hf_meas : ∀ t < T, Measurable (fun x : E ↦ ∫ d, F x d ∂(G t)))
    (hO_meas : ∀ s t, s ≤ t → t < T → ∀ ε, 0 < ε → Measurable (fun ω ↦ O (fun k ↦ D k ω) s t ε)) :
    Measurable (fun ω ↦ dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
      (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T) := by
  simp_rw [dynamicRegret_def]; exact Finset.measurable_sum (Finset.range T) fun t ht ↦
    ((hf_meas t (Finset.mem_range.mp ht)).comp (measurable_nsaaDecision δ x₀ hD heps hO_meas
      (Finset.mem_range.mp ht))).sub measurable_const
/-- Integrability of the cumulative `dynamicRegret` of `nsaaDecision` under `IsGradOptOracle`. -/
theorem integrable_dynamicRegret_nsaaDecision_of_gradOracle {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {X : Set E} {S : Set ℝ} {F : E → ℝ → ℝ} {gradF : E → ℝ → E}
    {G : ℕ → Measure ℝ} {T : ℕ} {δ diamX Cf : ℝ} {O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E} {x₀ : E}
    {xStar : ℕ → E} {eps : ℕ → ℝ} (hB : IsBoundedProblem X F G T diamX Cf)
    (hO : IsGradOptOracle X S gradF O) (hS : MeasurableSet S) (hsupp : ∀ t < T, G t Sᶜ = 0)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X) (heps : ∀ t < T, 0 < eps t)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t)) (hmap : ∀ t < T, μ.map (D t) = G t)
    (hf_meas : ∀ t < T, Measurable (fun x : E ↦ ∫ d, F x d ∂(G t)))
    (hO_meas : ∀ s t, s ≤ t → t < T → ∀ ε, 0 < ε → Measurable (fun ω ↦ O (fun k ↦ D k ω) s t ε)) :
    Integrable (fun ω ↦ dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
      (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T) μ :=
  Integrable.of_bound (measurable_dynamicRegret_nsaaDecision δ x₀ xStar hD heps hf_meas
    hO_meas).aestronglyMeasurable (2 * Cf * (T : ℝ)) ((ae_iff.mpr (supportEvent_compl_eq_zero hS
    hD hmap hsupp)).mono fun _ hω ↦ (Real.norm_eq_abs _).trans_le
      (abs_dynamicRegret_nsaaDecision_le_of_gradOracle hB hO hx₀ hxStar heps hω))
end GradientOracleAPI
/-! ### 2. Repaired Polyak-Łojasiewicz Dynamic Regret Upper Bounds (`thm:pl-ub`) -/
section PLRegretBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E}
  {S : Set ℝ} {F : E → ℝ → ℝ} {gradF : E → ℝ → E} {G : ℕ → Measure ℝ} {T : ℕ}
  {δ diamX Cf μPL Lg : ℝ} {O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E} {x₀ : E} {xStar : ℕ → E} {eps : ℕ → ℝ}
private lemma log_two_sq_div_nonneg {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ Real.log (2 * (T : ℝ) ^ 2 / δ) := by
  have : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  exact (Real.log_pos ((lt_div_iff₀ hδ0).mpr (by nlinarith))).le
private lemma one_le_sqrt_log_two_sq_div {T : ℕ} (hT : 2 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : 1 ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ)) := by
  have hT2 : (2 : ℝ) ≤ T := Nat.cast_le.mpr hT; rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (Real.log_exp 1 ▸ (Real.log_lt_log (Real.exp_pos 1)
    (lt_trans (b := (3 : ℝ)) (Real.exp_one_lt_d9.trans (by norm_num))
      ((lt_div_iff₀ hδ0).mpr (by nlinarith)))).le)
private lemma switchCount_ge_sum_ite {T : ℕ} (G : ℕ → Measure ℝ) [DecidableEq (Measure ℝ)] :
    (∑ t ∈ Finset.Ioc 0 (T - 1), if G t = G (t - 1) then 0 else 1) ≤ switchCount G 0 (T - 1) :=
  switchCount_def G 0 (T - 1) ▸ le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl)
private lemma switchCount_le_sub_one (G : ℕ → Measure ℝ) (T : ℕ) :
    switchCount G 0 (T - 1) ≤ T - 1 :=
  switchCount_def G 0 (T - 1) ▸ (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by
    split_ifs <;> omega).trans_eq (by simp [Nat.card_Ioc])
private lemma tvVariation_sub_le_sqrt_log {T : ℕ} (hT : 2 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {G : ℕ → Measure ℝ} {Q : IntervalPartition T} (hQ_var : ∀ k : Fin Q.numParts,
      ∑ t ∈ Finset.Ioc (Q.partStart k) (Q.partEnd k - 1),
        probTvDist (G t) (G (t - 1)) ≤ 1 / Real.sqrt (Q.partLen k : ℝ))
    (k : Fin Q.numParts) {a b s : ℕ} (ha : Q.partStart k ≤ a) (has : a ≤ s) (hsb : s ≤ b)
    (hb : b < Q.partEnd k) :
    tvVariation G a b ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((b - s + 1 : ℕ) : ℝ)) := by
  have h0 := (tvVariation_mono ha (by omega : b ≤ Q.partEnd k - 1)).trans
    (by simpa only [tvVariation_def] using hQ_var k)
  refine h0.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by rw [Q.partLen_def]; omega :
      b - s + 1 ≤ Q.partLen k)))).trans ?_)
  rw [Real.sqrt_div (log_two_sq_div_nonneg (by omega) hδ0 hδ1), one_div, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (one_le_sqrt_log_two_sq_div hT hδ0 hδ1) (Real.sqrt_nonneg _)
private lemma sum_partLen_one_add_log_le {T : ℕ} (hT : 1 ≤ T) (P : IntervalPartition T) :
    ∑ i : Fin P.numParts, (1 + Real.log (P.partLen i : ℝ)) ≤
      (P.numParts : ℝ) * (1 + Real.log ((T : ℝ) / (P.numParts : ℝ))) := by
  have _ : Nonempty (Fin P.numParts) := Fin.pos_iff_nonempty.mp (P.numParts_pos hT)
  simpa [Finset.card_univ, Fintype.card_fin, (by exact_mod_cast P.sum_partLen :
    ∑ i : Fin P.numParts, (P.partLen i : ℝ) = T)] using
    sum_one_add_log_le_mul_one_add_log_div (Finset.univ : Finset (Fin P.numParts))
      Finset.univ_nonempty (fun i ↦ (P.partLen i : ℝ)) fun i _ ↦ Nat.cast_pos.mpr (P.partLen_pos i)
private lemma norm_grad_le_of_ks_avg_bound {d : ℕ → ℝ} (hB : IsBoundedProblem X F G T diamX Cf)
    (hO : IsGradOptOracle X S gradF O) (hLg : HasCdfLipGrad X S gradF Lg) (hS : MeasurableSet S)
    (hsupp : ∀ t < T, G t Sᶜ = 0) (hx₀ : x₀ ∈ X) (heps : ∀ t < T, 0 < eps t)
    (hDsupp : ∀ t < T, d t ∈ S) {s t : ℕ} (hs2 : s ≤ t) (ht : t < T)
    (hl_lt : nsaaEpochStart T δ d t < t) (ksBd avgBd : ℝ)
    (hks : empKsDiff d (nsaaEpochStart T δ d t) (t - 1) s t ≤ ksBd)
    (havg : ∀ x ∈ X, ‖avgGradInterval gradF G s t x - ∫ d', gradF x d' ∂(G t)‖ ≤ avgBd) :
    ‖∫ d', gradF (nsaaDecision T δ O x₀ eps d t) d' ∂(G t)‖ ≤
      eps t + Lg * ksBd + Lg * ksSupInterval d G s t + avgBd := by
  let l := nsaaEpochStart T δ d t; let x := nsaaDecision T δ O x₀ eps d t
  have hx := nsaaDecision_mem_of_gradOracle (δ := δ) hO hx₀ hDsupp ht (heps t ht)
  have hS₁ : ∀ k ∈ Finset.Icc l (t - 1), d k ∈ S := fun k hk ↦
    hDsupp k ((Finset.mem_Icc.mp hk).2.trans_lt (by omega))
  have hS₂ : ∀ k ∈ Finset.Icc s t, d k ∈ S := fun k hk ↦
    hDsupp k ((Finset.mem_Icc.mp hk).2.trans_lt ht)
  have herr1 := (hLg.norm_empGradInterval_sub_empGradInterval_le hS (by omega) hs2 hS₁ hS₂ hx).trans
    (mul_le_mul_of_nonneg_left hks (hasCdfLipGrad_iff.mp hLg).1)
  have herr2 := hLg.norm_empGradInterval_sub_avgGradInterval_le hS hs2 hS₂
    (fun k hk ↦ ((isBoundedProblem_iff.mp hB).2.2.2.2.2.2 k
      ((Finset.mem_Icc.mp hk).2.trans_lt ht)).1)
    (fun k hk ↦ hsupp k ((Finset.mem_Icc.mp hk).2.trans_lt ht)) hx
  have h1 := norm_add_le (empGradInterval gradF d l (t - 1) x - empGradInterval gradF d s t x)
    (empGradInterval gradF d s t x - ∫ d', gradF x d' ∂(G t))
  have h2 := norm_add_le (empGradInterval gradF d s t x - avgGradInterval gradF G s t x)
    (avgGradInterval gradF G s t x - ∫ d', gradF x d' ∂(G t)); rw [sub_add_sub_cancel] at h1 h2
  have horacle : ‖empGradInterval gradF d l (t - 1) x‖ ≤ eps t := by
    dsimp only [x]; rw [nsaaDecision_eq_of_lt T δ O x₀ eps d hl_lt]
    exact (hO d l (t - 1) (eps t) (by omega) hS₁ (heps t ht)).2
  have hsplit := norm_add_le (empGradInterval gradF d l (t - 1) x)
    ((∫ d', gradF x d' ∂(G t)) - empGradInterval gradF d l (t - 1) x)
  rw [add_sub_cancel, norm_sub_rev] at hsplit; linarith [havg x hx]
private lemma sum_nsaa_pl_regret_of_avg_bound {d : ℕ → ℝ} (hT : 1 ≤ T) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hB : IsBoundedProblem X F G T diamX Cf)
    (hPL : HasPLCondition X F gradF G T μPL) (hO : IsGradOptOracle X S gradF O)
    (hLg : HasCdfLipGrad X S gradF Lg) (hS : MeasurableSet S) (hsupp : ∀ t < T, G t Sᶜ = 0)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X) (heps : ∀ t < T, 0 < eps t)
    (hgood : ∀ s t, s ≤ t → t < T → ksSupInterval d G s t ≤
      Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ)))
    (hDsupp : ∀ t < T, d t ∈ S) (Q : IntervalPartition T) {cAvg : ℝ} (hc_nn : 0 ≤ cAvg)
    (hAvg : 2 ≤ T → ∀ (k : Fin Q.numParts) {a b : ℕ}, Q.partStart k ≤ a → a ≤ b →
      b < Q.partEnd k → ∀ x ∈ X, ‖avgGradInterval gradF G a b x - ∫ d', gradF x d' ∂(G b)‖ ≤
        cAvg * Lg * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((b - a + 1 : ℕ) : ℝ))) :
    dynamicRegret (fun t x ↦ ∫ d', F x d' ∂(G t)) (nsaaDecision T δ O x₀ eps d) xStar T ≤
      2 * Cf * ((nsaaEpochPartition T δ d).numParts : ℝ) +
        2 * μPL * ∑ t ∈ Finset.range T, eps t ^ 2 + 8 * μPL * Lg ^ 2 *
          Real.log (2 * (T : ℝ) ^ 2 / δ) * ((nsaaEpochPartition T δ d).numParts : ℝ) +
        16 * μPL * Lg ^ 2 * Real.log (2 * (T : ℝ) ^ 2 / δ) *
          ∑ τ : Fin (nsaaEpochPartition T δ d).numParts,
            (1 + Real.log ((nsaaEpochPartition T δ d).partLen τ : ℝ)) +
        4 * (3 + cAvg) ^ 2 * μPL * Lg ^ 2 * Real.log (2 * (T : ℝ) ^ 2 / δ) *
          ∑ m : Fin (refinePartitions (nsaaEpochPartition T δ d) Q).numParts,
            (1 + Real.log ((refinePartitions (nsaaEpochPartition T δ d) Q).partLen m : ℝ)) := by
  let P := nsaaEpochPartition T δ d; let R := refinePartitions P Q
  let L := Real.log (2 * (T : ℝ) ^ 2 / δ); have hL_nn := log_two_sq_div_nonneg hT hδ0 hδ1
  have hμ := (hasPLCondition_iff.mp hPL).1; have hLg_nn := (hasCdfLipGrad_iff.mp hLg).1
  have hCf := (isBoundedProblem_iff.mp hB).2.2.2.2.2.1
  let reg : ℕ → ℝ := fun t ↦
    (∫ d', F (nsaaDecision T δ O x₀ eps d t) d' ∂(G t)) - (∫ d', F (xStar t) d' ∂(G t))
  have hpl_step : ∀ {t : ℕ}, t < T → ∀ {B : ℝ}, 0 ≤ B →
      ‖∫ d', gradF (nsaaDecision T δ O x₀ eps d t) d' ∂(G t)‖ ≤ eps t + B →
      reg t ≤ 2 * μPL * eps t ^ 2 + 2 * μPL * B ^ 2 := fun {t} ht {B} _ hgn ↦ by
    have hpl := ((hasPLCondition_iff.mp hPL).2 t ht _ (nsaaDecision_mem_of_gradOracle (δ := δ) hO
      hx₀ hDsupp ht (heps t ht))).2.2 (xStar t) (hxStar t ht)
    have hgn_sq : ‖∫ d', gradF (nsaaDecision T δ O x₀ eps d t) d' ∂(G t)‖ ^ 2 ≤
        2 * eps t ^ 2 + 2 * B ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hgn 2; nlinarith [sq_nonneg (eps t - B)]
    have := mul_le_mul_of_nonneg_left hgn_sq hμ.le; dsimp only [reg]; linarith
  let tail : ℕ → ℝ := fun t ↦
    if ht : t < T then (((t - R.partStart (R.partIndex ht) + 1 : ℕ) : ℝ))⁻¹ else 0
  have hint_step : ∀ τ : Fin P.numParts, ∀ t ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ - 1),
      ∀ ht_T : t < T, reg t ≤ 2 * μPL * eps t ^ 2 +
        16 * μPL * Lg ^ 2 * L * (((t - (P.partStart τ + 1) + 1 : ℕ) : ℝ))⁻¹ +
        4 * (3 + cAvg) ^ 2 * μPL * Lg ^ 2 * L * tail t := fun τ t ht ht_T ↦ by
    let m := R.partIndex ht_T; have hm := Finset.mem_Ico.mp ht; have hidx := R.partIndex_spec ht_T
    obtain ⟨τ', hτ1, hτ2⟩ := refinePartitions_sub_left P Q m
    obtain ⟨k, hk1, hk2⟩ := refinePartitions_sub_right P Q m; dsimp only [R, m] at hidx hτ1 hτ2
    have hτ_eq := P.part_unique_of_mem ⟨hτ1.trans hidx.1, lt_of_lt_of_le hidx.2 hτ2⟩
      ⟨Nat.le_of_lt hm.1, lt_of_lt_of_le hm.2 (Nat.sub_le _ 1)⟩; subst τ'
    have hl_eq := nsaaEpochStart_eq_partStart τ (Nat.le_of_lt hm.1)
      (lt_of_lt_of_le hm.2 (Nat.sub_le _ 1))
    have hks_le : empKsDiff d (nsaaEpochStart T δ d t) (t - 1) (R.partStart m) t ≤
        detectThreshold T δ (t - P.partStart τ) (t - R.partStart m + 1) := by
      rw [hl_eq]; by_contra! hgt; exact not_nsaaDetectAt_of_interior τ (Nat.le_of_lt hm.1)
        (Nat.add_lt_of_lt_sub hm.2) ((nsaaDetectAt_iff _ _ _ _).mpr ⟨hl_eq ▸ hm.1, _,
          Finset.mem_Icc.mpr ⟨hl_eq ▸ hτ1, hidx.1⟩, hl_eq ▸ hgt⟩)
    have hgn := norm_grad_le_of_ks_avg_bound hB hO hLg hS hsupp hx₀ heps hDsupp hidx.1 ht_T
      (hl_eq ▸ hm.1) _ _ hks_le fun x hx ↦ hAvg (by have := P.partEnd_le τ; omega) k hk1 hidx.1
      (lt_of_lt_of_le hidx.2 hk2) x hx
    rw [detectThreshold_def] at hgn; have hgs := hgood (R.partStart m) t hidx.1 ht_T
    let A := Real.sqrt (L / ((t - P.partStart τ : ℕ) : ℝ))
    let B := Real.sqrt (L / ((t - R.partStart m + 1 : ℕ) : ℝ))
    have hB_sq : (2 * Lg * A + (3 + cAvg) * Lg * B) ^ 2 ≤ 8 * Lg ^ 2 *
        (L / ((t - P.partStart τ : ℕ) : ℝ)) + 2 * (3 + cAvg) ^ 2 * Lg ^ 2 *
          (L / ((t - R.partStart m + 1 : ℕ) : ℝ)) := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ L / ((t - P.partStart τ : ℕ) : ℝ)),
        ← Real.sq_sqrt (by positivity : 0 ≤ L / ((t - R.partStart m + 1 : ℕ) : ℝ))]
      dsimp only [A, B]; nlinarith [sq_nonneg (2 * Lg * A - (3 + cAvg) * Lg * B)]
    have hpl := hpl_step ht_T (by positivity : 0 ≤ 2 * Lg * A + (3 + cAvg) * Lg * B)
      (by have := mul_le_mul_of_nonneg_left hgs hLg_nn; dsimp only [A, B]; linarith)
    have hmul_sq := mul_le_mul_of_nonneg_left hB_sq (by positivity : 0 ≤ 2 * μPL)
    simp only [m, tail, ht_T, ↓reduceDIte, show t - (P.partStart τ + 1) + 1 = t - P.partStart τ by
      omega, div_eq_mul_inv] at hmul_sq ⊢; linarith
  have hepoch : ∀ τ : Fin P.numParts, ∑ t ∈ Finset.Ico (P.partStart τ) (P.partEnd τ), reg t ≤
      2 * Cf + 2 * μPL * ∑ t ∈ Finset.Ico (P.partStart τ) (P.partEnd τ), eps t ^ 2 +
        8 * μPL * Lg ^ 2 * L + 16 * μPL * Lg ^ 2 * L * (1 + Real.log (P.partLen τ : ℝ)) +
        4 * (3 + cAvg) ^ 2 * μPL * Lg ^ 2 * L *
          ∑ t ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ - 1), tail t := fun τ ↦ by
    have hbot := Finset.sum_eq_sum_Ico_succ_bot (P.partStart_lt_partEnd τ) reg
    have hbot_e := Finset.sum_eq_sum_Ico_succ_bot (P.partStart_lt_partEnd τ) (fun t ↦ eps t ^ 2)
    have hreg_l : reg (P.partStart τ) ≤ 2 * Cf := by
      have hb := ((isBoundedProblem_iff.mp hB).2.2.2.2.2.2 _ (P.partStart_lt τ)).2
      dsimp only [reg]; linarith [(abs_le.mp (hb _ (nsaaDecision_mem_of_gradOracle (δ := δ) hO hx₀
        hDsupp (P.partStart_lt τ) (heps _ (P.partStart_lt τ)))).2).2,
        (abs_le.mp (hb _ (hxStar _ (P.partStart_lt τ))).2).1]
    have hlog_nn : 0 ≤ 1 + Real.log (P.partLen τ : ℝ) := by
      linarith [Real.log_nonneg (Nat.one_le_cast.mpr (P.partLen_pos τ))]
    have he0 : 0 ≤ eps (P.partStart τ) ^ 2 := sq_nonneg _
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (P.partStart_lt_partEnd τ)) with hr_eq | hr_lt
    · simp only [hbot, Finset.Ico_eq_empty_of_le hr_eq.symm.le, Finset.Ico_eq_empty_of_le
        (by omega : P.partEnd τ - 1 ≤ P.partStart τ + 1), Finset.sum_empty, add_zero, mul_zero]
      nlinarith [show 0 ≤ ∑ t ∈ Finset.Ico (P.partStart τ) (P.partEnd τ), eps t ^ 2 from
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, (by positivity : 0 ≤ 8 * μPL * Lg ^ 2 * L),
        (by positivity : 0 ≤ 16 * μPL * Lg ^ 2 * L * (1 + Real.log (P.partLen τ : ℝ)))]
    · have htop := Finset.sum_Ico_succ_top (by omega : P.partStart τ + 1 ≤ P.partEnd τ - 1) reg
      have htop_e := Finset.sum_Ico_succ_top (by omega : P.partStart τ + 1 ≤ P.partEnd τ - 1)
        (fun t ↦ eps t ^ 2); rw [Nat.sub_add_cancel (by omega : 1 ≤ P.partEnd τ)] at htop htop_e
      let r1 := P.partEnd τ - 1; have hr1_T : r1 < T :=
        (by omega : r1 < P.partEnd τ).trans_le (P.partEnd_le τ)
      have hl_r1 : nsaaEpochStart T δ d r1 = P.partStart τ := nsaaEpochStart_eq_partStart τ
        (Nat.le_sub_one_of_lt (P.partStart_lt_partEnd τ)) (Nat.sub_lt (by omega) Nat.one_pos)
      have hreg_r1 : reg r1 ≤ 2 * μPL * eps r1 ^ 2 + 8 * μPL * Lg ^ 2 * L := by
        have hgn := norm_grad_le_of_ks_avg_bound hB hO hLg hS hsupp hx₀ heps hDsupp le_rfl hr1_T
          (hl_r1 ▸ (by omega : P.partStart τ < r1)) (Real.sqrt L) 0
          ((by rw [hl_r1, empKsDiff_eq_kolmogorovSmirnovDist d (by omega) le_rfl]
               exact kolmogorovSmirnovDist_le_one _ _ : empKsDiff d _ _ _ _ ≤ 1).trans
            (one_le_sqrt_log_two_sq_div (by have := P.partEnd_le τ; omega) hδ0 hδ1))
          fun _ _ ↦ by simp [avgGradInterval_self]
        have hpl := hpl_step hr1_T (by positivity : 0 ≤ 2 * Lg * Real.sqrt L)
          (by have := mul_le_mul_of_nonneg_left (by simpa using hgood r1 r1 le_rfl hr1_T :
            ksSupInterval d G r1 r1 ≤ Real.sqrt L) hLg_nn; linarith)
        linarith [show 2 * μPL * (2 * Lg * Real.sqrt L) ^ 2 = 8 * μPL * Lg ^ 2 * L by
          rw [mul_pow, mul_pow, Real.sq_sqrt hL_nn]; ring]
      have hint_sum := Finset.sum_le_sum fun t ht ↦ hint_step τ t ht
        ((Finset.mem_Ico.mp ht).2.trans_le (by omega))
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hint_sum
      have hharm : ∑ t ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ - 1),
          (((t - (P.partStart τ + 1) + 1 : ℕ) : ℝ))⁻¹ ≤ 1 + Real.log (P.partLen τ : ℝ) := by
        rcases le_or_gt (P.partEnd τ - 1) (P.partStart τ + 1) with hem | hne
        · simpa [Finset.Ico_eq_empty_of_le hem] using hlog_nn
        · exact (sum_Ico_inv_le_one_add_log hne).trans (add_le_add_right (Real.log_le_log
            (by exact_mod_cast (by omega : 0 < P.partEnd τ - 1 - (P.partStart τ + 1)))
            (by exact_mod_cast (by rw [P.partLen_def]; omega :
              P.partEnd τ - 1 - (P.partStart τ + 1) ≤ P.partLen τ))) 1)
      have hharm_mul := mul_le_mul_of_nonneg_left hharm (by positivity : 0 ≤ 16 * μPL * Lg ^ 2 * L)
      dsimp only [r1] at hreg_r1; nlinarith [hbot, htop, hbot_e, htop_e, hreg_l, hreg_r1, hint_sum]
  have hsum_ep := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦ hepoch τ
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_ep
  have hR_bd : ∑ τ : Fin P.numParts, ∑ t ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ - 1),
      tail t ≤ ∑ m : Fin R.numParts, (1 + Real.log (R.partLen m : ℝ)) :=
    (Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico (Nat.le_succ _) (Nat.sub_le _ 1)) fun t _ _ ↦ by
        dsimp only [tail]; split_ifs <;> positivity).trans
      ((show ∑ τ : Fin P.numParts, ∑ t ∈ Finset.Ico (P.partStart τ) (P.partEnd τ), tail t =
          ∑ m : Fin R.numParts, ∑ t ∈ Finset.Ico (R.partStart m) (R.partEnd m),
            (((t - R.partStart m + 1 : ℕ) : ℝ))⁻¹ by
        rw [← P.sum_range_eq_sum_Ico, R.sum_range_eq_sum_Ico]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
        have hm := Finset.mem_Ico.mp ht; have htT := hm.2.trans_le (R.partEnd_le m)
        simp [tail, htT, (R.partIndex_eq_iff htT m).mpr hm]) ▸
        Finset.sum_le_sum fun m _ ↦ sum_Ico_inv_le_one_add_log (R.partStart_lt_partEnd m))
  have hR_mul := mul_le_mul_of_nonneg_left hR_bd
    (by positivity : 0 ≤ 4 * (3 + cAvg) ^ 2 * μPL * Lg ^ 2 * L)
  rw [dynamicRegret_def]; rw [← P.sum_range_eq_sum_Ico reg, ← P.sum_range_eq_sum_Ico _,
    show (P.numParts : ℝ) * (2 * Cf) = 2 * Cf * (P.numParts : ℝ) by ring,
    show (P.numParts : ℝ) * (8 * μPL * Lg ^ 2 * L) = 8 * μPL * Lg ^ 2 * L * (P.numParts : ℝ) by
      ring, show (P.numParts : ℝ) * 1 + ∑ x : Fin P.numParts, Real.log (P.partLen x : ℝ) =
      ∑ τ : Fin P.numParts, (1 + Real.log (P.partLen τ : ℝ)) by simp [Finset.sum_add_distrib]]
    at hsum_ep; linarith
private lemma sum_partLen_log_le_of_lt {T S_sw K : ℕ} (hT : 1 ≤ T) (hS_le : S_sw ≤ T - 1)
    (hSK : S_sw < K) (M : IntervalPartition T) (hM_le : M.numParts ≤ K) :
    ∑ i : Fin M.numParts, (1 + Real.log (M.partLen i : ℝ)) ≤
      (K : ℝ) * (1 + Real.log ((T : ℝ) / max (S_sw : ℝ) 1)) := by
  have hmax_pos : (0 : ℝ) < max (S_sw : ℝ) 1 := by positivity
  have hlog_max : 1 ≤ 1 + Real.log ((T : ℝ) / max (S_sw : ℝ) 1) := by
    linarith [Real.log_nonneg ((one_le_div hmax_pos).mpr
      (max_le (Nat.cast_le.mpr (by omega : S_sw ≤ T)) (Nat.one_le_cast.mpr hT)))]
  rcases le_or_gt K T with hKT | hKT
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega : 0 < K)
    have h2 := mul_one_add_log_div_mono (Nat.cast_pos.mpr (M.numParts_pos hT))
      (Nat.cast_le.mpr hM_le) (Nat.cast_le.mpr hKT)
    have hK_ge : max (S_sw : ℝ) 1 ≤ (K : ℝ) :=
      max_le (Nat.cast_le.mpr hSK.le) (Nat.one_le_cast.mpr (by omega : 1 ≤ K))
    have hlog : Real.log ((T : ℝ) / (K : ℝ)) ≤ Real.log ((T : ℝ) / max (S_sw : ℝ) 1) :=
      Real.log_le_log (div_pos (Nat.cast_pos.mpr hT) hK_pos)
        (div_le_div_of_nonneg_left (Nat.cast_nonneg T) hmax_pos hK_ge)
    exact (sum_partLen_one_add_log_le hT M).trans (h2.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) hK_pos.le))
  · have h2 := mul_one_add_log_div_mono (Nat.cast_pos.mpr (M.numParts_pos hT))
      (Nat.cast_le.mpr M.numParts_le) le_rfl
    rw [div_self (Nat.cast_ne_zero.mpr (by omega)), Real.log_one, add_zero, mul_one] at h2
    have hTK : (T : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hKT.le
    exact (sum_partLen_one_add_log_le hT M).trans (h2.trans
      (by linarith [mul_le_mul hTK hlog_max zero_le_one (Nat.cast_nonneg (α := ℝ) K)]))
/-- Pathwise repaired switch-number (`S`) PL dynamic regret bound on `goodEvent T δ G D`
(`\label{thm:pl-ub}` (1)). -/
theorem thm_pl_ub_switch_of_goodEvent {Ω : Type*} (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB : IsBoundedProblem X F G T diamX Cf) (hPL : HasPLCondition X F gradF G T μPL)
    (hO : IsGradOptOracle X S gradF O) (hLg : HasCdfLipGrad X S gradF Lg) (hS : MeasurableSet S)
    (hsupp : ∀ t < T, G t Sᶜ = 0) (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X)
    (heps : ∀ t < T, 0 < eps t) {D : ℕ → Ω → ℝ} {ω : Ω} (hgood : ω ∈ goodEvent T δ G D)
    (hDsupp : ∀ t < T, D t ω ∈ S) :
    dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
        (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T ≤
      104 * μPL * Lg ^ 2 * ((switchCount G 0 (T - 1) : ℝ) + 1) * Real.log (2 * (T : ℝ) ^ 2 / δ) *
          (1 + Real.log ((T : ℝ) / max (switchCount G 0 (T - 1) : ℝ) 1)) +
        2 * μPL * ∑ t ∈ Finset.range T, eps t ^ 2 +
        2 * Cf * ((switchCount G 0 (T - 1) : ℝ) + 1) := by
  classical
  let d : ℕ → ℝ := fun k ↦ D k ω; let P := nsaaEpochPartition T δ d
  let L := Real.log (2 * (T : ℝ) ^ 2 / δ); let S_sw := switchCount G 0 (T - 1)
  change dynamicRegret (fun t x ↦ ∫ d', F x d' ∂(G t)) (nsaaDecision T δ O x₀ eps d) xStar T ≤ _
  have hG := fun k hk ↦ ((isBoundedProblem_iff.mp hB).2.2.2.2.2.2 k hk).1
  have hL_nn := log_two_sq_div_nonneg hT hδ0 hδ1; have hμ := (hasPLCondition_iff.mp hPL).1
  have hLg_nn := (hasCdfLipGrad_iff.mp hLg).1; have hCf := (isBoundedProblem_iff.mp hB).2.2.2.2.2.1
  obtain ⟨Q, hQ_num, hQ_const⟩ := exists_switch_partition hT G (switchCount_ge_sum_ite G)
  have hdec := sum_nsaa_pl_regret_of_avg_bound hT hδ0 hδ1 hB hPL hO hLg hS hsupp hx₀ hxStar heps
    (mem_goodEvent_iff.mp hgood) hDsupp Q le_rfl fun _ k {a b} ha hab hb x _ ↦ by
      rw [avgGradInterval_def, Finset.sum_congr rfl fun u hu ↦ by rw [hQ_const k u b
          (ha.trans (Finset.mem_Icc.mp hu).1) ((Finset.mem_Icc.mp hu).2.trans_lt hb)
          (ha.trans hab) hb], Finset.sum_const, Nat.card_Icc,
        show b + 1 - a = b - a + 1 by omega, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (by positivity : ((b - a + 1 : ℕ) : ℝ) ≠ 0), one_smul, sub_self,
        norm_zero]; positivity
  rw [show (4 : ℝ) * (3 + 0) ^ 2 = 36 by norm_num] at hdec
  let R := refinePartitions P Q; have hS_le : S_sw ≤ T - 1 := switchCount_le_sub_one G T
  have hP_le : P.numParts ≤ S_sw + 1 := nsaaEpochPartition_numParts_le_switch hT hG hgood
  have hP_harm : ∑ i : Fin P.numParts, (1 + Real.log (P.partLen i : ℝ)) ≤
      ((S_sw : ℝ) + 1) * (1 + Real.log ((T : ℝ) / max (S_sw : ℝ) 1)) :=
    (sum_partLen_log_le_of_lt hT hS_le (Nat.lt_succ_self S_sw) P hP_le).trans_eq
      (by push_cast; ring)
  have hR_harm : ∑ i : Fin R.numParts, (1 + Real.log (R.partLen i : ℝ)) ≤
      2 * ((S_sw : ℝ) + 1) * (1 + Real.log ((T : ℝ) / max (S_sw : ℝ) 1)) :=
    (sum_partLen_log_le_of_lt hT hS_le (K := 2 * (S_sw + 1)) (by omega) R
      ((numParts_refinePartitions_le P Q).trans (by omega))).trans_eq (by push_cast; ring)
  have hP_real : (P.numParts : ℝ) ≤ (S_sw : ℝ) + 1 := by exact_mod_cast hP_le
  have hlog_max : 1 ≤ 1 + Real.log ((T : ℝ) / max (S_sw : ℝ) 1) := by
    linarith [Real.log_nonneg ((one_le_div (by positivity : (0 : ℝ) < max (S_sw : ℝ) 1)).mpr
      (max_le (by exact_mod_cast (by omega : S_sw ≤ T)) (Nat.one_le_cast.mpr hT)))]
  have hm1 := mul_le_mul_of_nonneg_left (by nlinarith : (P.numParts : ℝ) ≤
    ((S_sw : ℝ) + 1) * (1 + Real.log ((T : ℝ) / max (S_sw : ℝ) 1)))
    (by positivity : 0 ≤ 8 * μPL * Lg ^ 2 * L)
  have hm2 := mul_le_mul_of_nonneg_left hP_harm (by positivity : 0 ≤ 16 * μPL * Lg ^ 2 * L)
  have hm3 := mul_le_mul_of_nonneg_left hR_harm (by positivity : 0 ≤ 36 * μPL * Lg ^ 2 * L)
  have hm4 := mul_le_mul_of_nonneg_left hP_real (by positivity : 0 ≤ 2 * Cf)
  have hrem : 0 ≤ μPL * Lg ^ 2 * ((S_sw : ℝ) + 1) * L *
      (1 + Real.log ((T : ℝ) / max (S_sw : ℝ) 1)) := by positivity
  dsimp only [d, P, R, L, S_sw] at hm1 hm2 hm3 hm4 hrem; dsimp only [d]
  linear_combination hdec + hm1 + hm2 + hm3 + hm4 + 8 * hrem
/-- Pathwise repaired total-variation (`V`) PL dynamic regret bound on `goodEvent T δ G D`
(`\label{thm:pl-ub}` (2)). -/
theorem thm_pl_ub_tv_of_goodEvent {Ω : Type*} (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB : IsBoundedProblem X F G T diamX Cf) (hPL : HasPLCondition X F gradF G T μPL)
    (hO : IsGradOptOracle X S gradF O) (hLg : HasCdfLipGrad X S gradF Lg) (hS : MeasurableSet S)
    (hsupp : ∀ t < T, G t Sᶜ = 0) (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X)
    (heps : ∀ t < T, 0 < eps t) {D : ℕ → Ω → ℝ} {ω : Ω} (hgood : ω ∈ goodEvent T δ G D)
    (hDsupp : ∀ t < T, D t ω ∈ S) :
    dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
        (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T ≤
      4 * Cf * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
        2 * μPL * ∑ t ∈ Finset.range T, eps t ^ 2 + 384 * μPL * Lg ^ 2 *
          (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
          (1 + Real.log (T : ℝ)) * Real.log (2 * (T : ℝ) ^ 2 / δ) := by
  let d : ℕ → ℝ := fun k ↦ D k ω; let P := nsaaEpochPartition T δ d
  let L := Real.log (2 * (T : ℝ) ^ 2 / δ); let V := tvVariation G 0 (T - 1)
  change dynamicRegret (fun t x ↦ ∫ d', F x d' ∂(G t)) (nsaaDecision T δ O x₀ eps d) xStar T ≤ _
  have hG := fun k hk ↦ ((isBoundedProblem_iff.mp hB).2.2.2.2.2.2 k hk).1
  have hV_nn := tvVariation_nonneg G 0 (T - 1); have hL_nn := log_two_sq_div_nonneg hT hδ0 hδ1
  have hμ := (hasPLCondition_iff.mp hPL).1; have hLg_nn := (hasCdfLipGrad_iff.mp hLg).1
  have hCf := (isBoundedProblem_iff.mp hB).2.2.2.2.2.1
  obtain ⟨Q, hQ_var, hQ_num⟩ := exists_variation_partition hT (v := fun t ↦
    probTvDist (G t) (G (t - 1))) (fun _ ↦ probTvDist_nonneg _ _) hV_nn (by simp [tvVariation_def])
  have hdec := sum_nsaa_pl_regret_of_avg_bound hT hδ0 hδ1 hB hPL hO hLg hS hsupp hx₀ hxStar heps
    (mem_goodEvent_iff.mp hgood) hDsupp Q zero_le_one fun hT2 k {a b} ha hab hb x hx ↦ by
      have hsub := hLg.norm_avgGradInterval_sub_avgGradInterval_le (G := G)
        (fun j hj ↦ hG j ((Finset.mem_Icc.mp hj).2.trans_lt (hb.trans_le (Q.partEnd_le k))))
        (fun j hj ↦ hsupp j ((Finset.mem_Icc.mp hj).2.trans_lt (hb.trans_le (Q.partEnd_le k))))
        le_rfl hab le_rfl hab le_rfl le_rfl hx
      simpa only [avgGradInterval_self, one_mul] using hsub.trans (mul_le_mul_of_nonneg_left
        (tvVariation_sub_le_sqrt_log hT2 hδ0 hδ1 hQ_var k ha le_rfl hab hb) hLg_nn)
  rw [show (4 : ℝ) * (3 + 1) ^ 2 = 64 by norm_num] at hdec; let R := refinePartitions P Q
  have hP_le_V := nsaaEpochPartition_numParts_le_tv hT hδ0 hδ1 hG hgood
  have hVT : 0 ≤ V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hP_bd : (P.numParts : ℝ) ≤ 2 * (V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) := by
    linarith
  have hR_le : (R.numParts : ℝ) ≤ 4 * (V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) := by
    linarith [(by exact_mod_cast (numParts_refinePartitions_le P Q).trans (Nat.sub_le _ _) :
      (R.numParts : ℝ) ≤ (P.numParts : ℝ) + (Q.numParts : ℝ))]
  have hlogT : 1 ≤ 1 + Real.log (T : ℝ) := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hT)]
  have hharm_le : ∀ M : IntervalPartition T, ∑ i : Fin M.numParts,
      (1 + Real.log (M.partLen i : ℝ)) ≤ (M.numParts : ℝ) * (1 + Real.log (T : ℝ)) := fun M ↦
    (Finset.sum_le_sum fun i _ ↦ add_le_add_right (Real.log_le_log
      (Nat.cast_pos.mpr (M.partLen_pos i)) (Nat.cast_le.mpr (M.sum_partLen ▸
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))) 1).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hm1 := mul_le_mul_of_nonneg_left (by nlinarith : (P.numParts : ℝ) ≤
    2 * (V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) * (1 + Real.log (T : ℝ)))
    (by positivity : 0 ≤ 8 * μPL * Lg ^ 2 * L)
  have hm2 := mul_le_mul_of_nonneg_left ((hharm_le P).trans
    (mul_le_mul_of_nonneg_right hP_bd (by linarith))) (by positivity : 0 ≤ 16 * μPL * Lg ^ 2 * L)
  have hm3 := mul_le_mul_of_nonneg_left ((hharm_le R).trans
    (mul_le_mul_of_nonneg_right hR_le (by linarith))) (by positivity : 0 ≤ 64 * μPL * Lg ^ 2 * L)
  have hm4 := mul_le_mul_of_nonneg_left hP_bd (by positivity : 0 ≤ 2 * Cf)
  have hrem : 0 ≤ μPL * Lg ^ 2 * (V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
      (1 + Real.log (T : ℝ)) * L := by positivity
  dsimp only [d, P, R, L, V] at hm1 hm2 hm3 hm4 hrem; dsimp only [d]
  linear_combination hdec + hm1 + hm2 + hm3 + hm4 + 80 * hrem
/-- High-probability switch-number (`S`) dynamic regret bound under `HasPLCondition`
(`\label{thm:pl-ub}` (1)). -/
theorem thm_pl_ub_switch {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hB : IsBoundedProblem X F G T diamX Cf)
    (hPL : HasPLCondition X F gradF G T μPL) (hO : IsGradOptOracle X S gradF O)
    (hLg : HasCdfLipGrad X S gradF Lg) (hS : MeasurableSet S) (hsupp : ∀ t < T, G t Sᶜ = 0)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X) (heps : ∀ t < T, 0 < eps t)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    1 - δ ≤ μ.real {ω | dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
          (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T ≤
        104 * μPL * Lg ^ 2 * ((switchCount G 0 (T - 1) : ℝ) + 1) * Real.log (2 * (T : ℝ) ^ 2 / δ) *
            (1 + Real.log ((T : ℝ) / max (switchCount G 0 (T - 1) : ℝ) 1)) +
          2 * μPL * ∑ t ∈ Finset.range T, eps t ^ 2 +
          2 * Cf * ((switchCount G 0 (T - 1) : ℝ) + 1)} :=
  (goodEvent_inter_support_measureReal_ge hT hδ0 hδ1 hS hD hindep hmap hsupp).trans
    (measureReal_mono fun _ h ↦
      thm_pl_ub_switch_of_goodEvent hT hδ0 hδ1 hB hPL hO hLg hS hsupp hx₀ hxStar heps h.1 h.2)
/-- High-probability total-variation (`V`) dynamic regret bound under `HasPLCondition`
(`\label{thm:pl-ub}` (2)). -/
theorem thm_pl_ub_tv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hB : IsBoundedProblem X F G T diamX Cf)
    (hPL : HasPLCondition X F gradF G T μPL) (hO : IsGradOptOracle X S gradF O)
    (hLg : HasCdfLipGrad X S gradF Lg) (hS : MeasurableSet S) (hsupp : ∀ t < T, G t Sᶜ = 0)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X) (heps : ∀ t < T, 0 < eps t)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    1 - δ ≤ μ.real {ω | dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
          (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T ≤
        4 * Cf * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
          2 * μPL * ∑ t ∈ Finset.range T, eps t ^ 2 + 384 * μPL * Lg ^ 2 *
            (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
            (1 + Real.log (T : ℝ)) * Real.log (2 * (T : ℝ) ^ 2 / δ)} :=
  (goodEvent_inter_support_measureReal_ge hT hδ0 hδ1 hS hD hindep hmap hsupp).trans
    (measureReal_mono fun _ h ↦
      thm_pl_ub_tv_of_goodEvent hT hδ0 hδ1 hB hPL hO hLg hS hsupp hx₀ hxStar heps h.1 h.2)
/-- Joint high-probability switch-number and total-variation dynamic regret bounds under
`HasPLCondition` (`\label{thm:pl-ub}`). -/
theorem thm_pl_ub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hB : IsBoundedProblem X F G T diamX Cf)
    (hPL : HasPLCondition X F gradF G T μPL) (hO : IsGradOptOracle X S gradF O)
    (hLg : HasCdfLipGrad X S gradF Lg) (hS : MeasurableSet S) (hsupp : ∀ t < T, G t Sᶜ = 0)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X) (heps : ∀ t < T, 0 < eps t)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    1 - δ ≤ μ.real {ω | dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
          (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T ≤
        104 * μPL * Lg ^ 2 * ((switchCount G 0 (T - 1) : ℝ) + 1) * Real.log (2 * (T : ℝ) ^ 2 / δ) *
            (1 + Real.log ((T : ℝ) / max (switchCount G 0 (T - 1) : ℝ) 1)) +
          2 * μPL * ∑ t ∈ Finset.range T, eps t ^ 2 +
          2 * Cf * ((switchCount G 0 (T - 1) : ℝ) + 1) ∧
      dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
          (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T ≤
        4 * Cf * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
          2 * μPL * ∑ t ∈ Finset.range T, eps t ^ 2 + 384 * μPL * Lg ^ 2 *
            (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
            (1 + Real.log (T : ℝ)) * Real.log (2 * (T : ℝ) ^ 2 / δ)} :=
  (goodEvent_inter_support_measureReal_ge hT hδ0 hδ1 hS hD hindep hmap hsupp).trans
    (measureReal_mono fun _ h ↦
      ⟨thm_pl_ub_switch_of_goodEvent hT hδ0 hδ1 hB hPL hO hLg hS hsupp hx₀ hxStar heps h.1 h.2,
       thm_pl_ub_tv_of_goodEvent hT hδ0 hδ1 hB hPL hO hLg hS hsupp hx₀ hxStar heps h.1 h.2⟩)
/-- Expected dynamic regret corollary (`\label{thm:pl-ub}`) at confidence level `δ = 1 / T`
for `eps t ≤ c_eps / √(t + 1)`. -/
theorem expected_regret_pl_ub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace E] (hT : 2 ≤ T) {c_eps : ℝ}
    (hB : IsBoundedProblem X F G T diamX Cf) (hPL : HasPLCondition X F gradF G T μPL)
    (hO : IsGradOptOracle X S gradF O) (hLg : HasCdfLipGrad X S gradF Lg) (hS : MeasurableSet S)
    (hsupp : ∀ t < T, G t Sᶜ = 0) (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X)
    (heps : ∀ t < T, 0 < eps t) (heps_ub : ∀ t < T, eps t ≤ c_eps / Real.sqrt ((t + 1 : ℕ) : ℝ))
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t)
    (hf_meas : ∀ t < T, Measurable (fun x : E ↦ ∫ d, F x d ∂(G t)))
    (hO_meas : ∀ s t, s ≤ t → t < T → ∀ ε, 0 < ε → Measurable (fun ω ↦ O (fun k ↦ D k ω) s t ε)) :
    (∫ ω, dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
        (fun t ↦ nsaaDecision T (1 / (T : ℝ)) O x₀ eps (fun k ↦ D k ω) t) xStar T ∂μ ≤
      104 * μPL * Lg ^ 2 * ((switchCount G 0 (T - 1) : ℝ) + 1) * Real.log (2 * (T : ℝ) ^ 3) *
          (1 + Real.log ((T : ℝ) / max (switchCount G 0 (T - 1) : ℝ) 1)) +
        2 * μPL * c_eps ^ 2 * (1 + Real.log (T : ℝ)) +
        2 * Cf * ((switchCount G 0 (T - 1) : ℝ) + 1) + 2 * Cf) ∧
    (∫ ω, dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
        (fun t ↦ nsaaDecision T (1 / (T : ℝ)) O x₀ eps (fun k ↦ D k ω) t) xStar T ∂μ ≤
      4 * Cf * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
        2 * μPL * c_eps ^ 2 * (1 + Real.log (T : ℝ)) + 384 * μPL * Lg ^ 2 *
          (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
          (1 + Real.log (T : ℝ)) * Real.log (2 * (T : ℝ) ^ 3) + 2 * Cf) := by
  let δ : ℝ := 1 / (T : ℝ); have hT1 : 1 ≤ T := by omega
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1; have hδ0 : 0 < δ := one_div_pos.mpr hTpos
  have hδ1 : δ < 1 := (div_lt_one hTpos).mpr (by exact_mod_cast hT)
  have h2T3 : 2 * (T : ℝ) ^ 2 / δ = 2 * (T : ℝ) ^ 3 := by dsimp [δ]; field_simp [hTpos.ne']
  have hG := fun t ht ↦ ((isBoundedProblem_iff.mp hB).2.2.2.2.2.2 t ht).1
  have hCf := (isBoundedProblem_iff.mp hB).2.2.2.2.2.1; have hμ := (hasPLCondition_iff.mp hPL).1
  have hLg_nn := (hasCdfLipGrad_iff.mp hLg).1; have hV_nn := tvVariation_nonneg G 0 (T - 1)
  have heps_sum : ∑ t ∈ Finset.range T, eps t ^ 2 ≤ c_eps ^ 2 * (1 + Real.log (T : ℝ)) :=
    ((Finset.sum_le_sum fun t ht ↦ by
      have hsq := pow_le_pow_left₀ (heps t (Finset.mem_range.mp ht)).le
        (heps_ub t (Finset.mem_range.mp ht)) 2
      rwa [div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv] at hsq).trans_eq
      (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left
      (sum_inv_le_one_add_log T hT1) (sq_nonneg c_eps))
  let E_good : Set Ω := goodEvent T δ G D ∩ {ω | ∀ t < T, D t ω ∈ S}
  have hE_meas : MeasurableSet E_good := (measurableSet_goodEvent hG hD).inter
    ((show {ω | ∀ t < T, D t ω ∈ S} = ⋂ t : Fin T, D t.val ⁻¹' S by ext ω; simp [Fin.forall_iff])
      ▸ MeasurableSet.iInter fun t ↦ hD t.val t.isLt hS)
  have hEc_prob : μ.real E_goodᶜ ≤ δ := (probReal_compl_eq_one_sub hE_meas).trans_le
    (sub_le_comm.mp (goodEvent_inter_support_measureReal_ge hT1 hδ0 hδ1 hS hD hindep hmap hsupp))
  let reg : Ω → ℝ := fun ω ↦ dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
    (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T
  have hint := integrable_dynamicRegret_nsaaDecision_of_gradOracle (δ := δ) hB hO hS hsupp hx₀
    hxStar heps hD hmap hf_meas hO_meas
  have hbad_int : ∫ ω in E_goodᶜ, reg ω ∂μ ≤ 2 * Cf := by
    have hmono : ∫ ω in E_goodᶜ, reg ω ∂μ ≤ ∫ _ in E_goodᶜ, (2 * Cf * (T : ℝ)) ∂μ :=
      integral_mono_ae hint.integrableOn (integrable_const _).integrableOn
        ((ae_restrict_of_ae (ae_iff.mpr (supportEvent_compl_eq_zero hS hD hmap hsupp))).mono
          fun _ hω ↦ (le_abs_self _).trans
            (abs_dynamicRegret_nsaaDecision_le_of_gradOracle hB hO hx₀ hxStar heps hω))
    rw [setIntegral_const, smul_eq_mul] at hmono
    linarith [mul_le_mul_of_nonneg_right hEc_prob (by positivity : 0 ≤ 2 * Cf * (T : ℝ)),
      (by dsimp [δ]; field_simp [hTpos.ne'] : δ * (2 * Cf * (T : ℝ)) = 2 * Cf)]
  have hgood_bd : ∀ {R : ℝ}, 0 ≤ R → (∀ ω ∈ E_good, reg ω ≤ R) → ∫ ω, reg ω ∂μ ≤ R + 2 * Cf :=
    fun {R} hR hbd ↦ by
      have hm := integral_mono_ae hint.integrableOn (integrable_const R).integrableOn
        (ae_restrict_of_forall_mem hE_meas hbd); rw [setIntegral_const, smul_eq_mul] at hm
      linarith [integral_add_compl hE_meas hint,
        mul_le_mul_of_nonneg_right (measureReal_le_one : μ.real E_good ≤ 1) hR]
  have h2T3_ge : 1 ≤ Real.log (2 * (T : ℝ) ^ 3) := by
    have h2 : (2 : ℝ) ≤ T := Nat.cast_le.mpr hT
    exact Real.log_exp 1 ▸ (Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le
      (Real.exp_one_lt_d9.trans (by norm_num)) (by nlinarith : (16 : ℝ) ≤ 2 * (T : ℝ) ^ 3))).le
  have hlogT : 0 ≤ 1 + Real.log (T : ℝ) := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hT1)]
  have hS_le_T : (switchCount G 0 (T - 1) : ℝ) ≤ T :=
    Nat.cast_le.mpr ((switchCount_le_sub_one G T).trans (Nat.sub_le T 1))
  have hlog_max : 0 ≤ 1 + Real.log ((T : ℝ) / max (switchCount G 0 (T - 1) : ℝ) 1) := by
    linarith [Real.log_nonneg ((one_le_div (by positivity)).mpr
      (max_le hS_le_T (Nat.one_le_cast.mpr hT1)))]
  have heps_mul := mul_le_mul_of_nonneg_left heps_sum (by positivity : 0 ≤ 2 * μPL)
  exact ⟨hgood_bd (by positivity) fun ω ⟨hg, hd⟩ ↦ by
      have := h2T3 ▸ thm_pl_ub_switch_of_goodEvent hT1 hδ0 hδ1 hB hPL hO hLg hS hsupp hx₀ hxStar
        heps hg hd; linarith,
    hgood_bd (by positivity) fun ω ⟨hg, hd⟩ ↦ by
      have := h2T3 ▸ thm_pl_ub_tv_of_goodEvent hT1 hδ0 hδ1 hB hPL hO hLg hS hsupp hx₀ hxStar heps
        hg hd; linarith⟩
end PLRegretBounds
/-! ### 3. Counterexamples to Unrepaired Statements in `\label{thm:pl-ub}` -/
section Counterexamples
private def coordProcess (T t : ℕ) (ω : Fin T → ℝ) : ℝ := if h : t < T then ω ⟨t, h⟩ else 0
private lemma coordProcess_eq {T t : ℕ} (ht : t < T) : coordProcess T t = Function.eval ⟨t, ht⟩ :=
  funext fun ω ↦ by simp [coordProcess, ht]
private lemma measurable_coordProcess {T t : ℕ} (ht : t < T) : Measurable (coordProcess T t) :=
  coordProcess_eq ht ▸ measurable_pi_apply (⟨t, ht⟩ : Fin T)
private lemma iIndepFun_coordProcess (T : ℕ) (ν : Fin T → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] :
    iIndepFun (fun i : Fin T ↦ coordProcess T i.val) (Measure.pi ν) :=
  (show (fun i : Fin T ↦ coordProcess T i.val) = fun i ω ↦ ω i by
    ext i ω; simp [coordProcess, i.isLt]) ▸ iIndepFun_pi fun _ ↦ aemeasurable_id
private lemma map_coordProcess {T t : ℕ} (ht : t < T) (ν : Fin T → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] : (Measure.pi ν).map (coordProcess T t) = ν ⟨t, ht⟩ :=
  coordProcess_eq ht ▸ (measurePreserving_eval ν ⟨t, ht⟩).map_eq
/-- Refutes the literal single-`C_f` switch-number bound `+ Cf * (S + 1)` in `\label{thm:pl-ub}`
(1) on a genuine bounded quadratic PL problem at `T = 2`, `δ = 1 / 2`, `S = 0`, `x₀ = 1`. -/
theorem not_thm_pl_ub_switch_single_Cf :
    ¬ (∀ {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Set E) (S : Set ℝ)
      (F : E → ℝ → ℝ) (gradF : E → ℝ → E) (G : ℕ → Measure ℝ) (T : ℕ) (δ diamX Cf μPL Lg : ℝ)
      (O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E) (x₀ : E) (xStar : ℕ → E) (eps : ℕ → ℝ) (D : ℕ → Ω → ℝ),
      1 ≤ T → 0 < δ → δ < 1 → IsBoundedProblem X F G T diamX Cf →
      HasPLCondition X F gradF G T μPL → IsGradOptOracle X S gradF O →
      HasCdfLipGrad X S gradF Lg → MeasurableSet S → (∀ t < T, G t Sᶜ = 0) →
      x₀ ∈ X → (∀ t < T, xStar t ∈ X) → (∀ t < T, 0 < eps t) →
      (∀ t < T, Measurable (D t)) → iIndepFun (fun i : Fin T ↦ D i.val) μ →
      (∀ t < T, μ.map (D t) = G t) → 1 - δ ≤ μ.real {ω |
        dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
            (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T ≤
          104 * μPL * Lg ^ 2 * ((switchCount G 0 (T - 1) : ℝ) + 1) *
              Real.log (2 * (T : ℝ) ^ 2 / δ) *
              (1 + Real.log ((T : ℝ) / max (switchCount G 0 (T - 1) : ℝ) 1)) +
            2 * μPL * ∑ t ∈ Finset.range T, eps t ^ 2 +
            Cf * ((switchCount G 0 (T - 1) : ℝ) + 1)}) := by
  intro hall; let F : ℝ → ℝ → ℝ := fun x _ ↦ 2 * x ^ 2 - 1; let gradF : ℝ → ℝ → ℝ := fun x _ ↦ 4 * x
  let G : ℕ → Measure ℝ := fun _ ↦ Measure.dirac 0
  let μ := Measure.pi (fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ))
  let O0 := fun (_ : ℕ → ℝ) (_ _ : ℕ) (_ : ℝ) ↦ (0 : ℝ)
  have hsupp0 : (Measure.dirac (0 : ℝ)) (Icc 0 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; norm_num
  have hB : IsBoundedProblem (Icc (-1) 1) F G 2 2 1 := ⟨⟨0, by norm_num⟩, convex_Icc _ _,
    isCompact_Icc, by norm_num, fun x hx y hy ↦ by
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩,
    by norm_num, fun _ _ ↦ ⟨inferInstance, fun x hx ↦ ⟨integrable_const _, by
      simp only [G, integral_dirac, F]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [hx.1, hx.2]⟩⟩⟩⟩
  have hPL : HasPLCondition (Icc (-1) 1) F gradF G 2 (1 / 4) := by
    refine ⟨by norm_num, fun t _ x _ ↦ ⟨integrable_const _, ?_, fun y _ ↦ ?_⟩⟩
    · rw [show (fun z ↦ ∫ d, F z d ∂(G t)) = fun z ↦ 2 * z ^ 2 - 1 by ext z; simp [G, F]]
      simp only [G, integral_dirac, gradF]
      exact (by convert ((hasDerivAt_pow 2 x).const_mul 2).sub_const 1 using 1; ring :
        HasDerivAt (fun z : ℝ ↦ 2 * z ^ 2 - 1) (4 * x) x).hasGradientAt
    · simp only [G, integral_dirac, F, gradF, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg y, sq_nonneg x]
  have hind := hall μ (Icc (-1) 1) (Icc 0 1) F gradF G 2 (1 / 2) 2 1 (1 / 4) 0 O0 1 (fun _ ↦ 0)
    (fun _ ↦ 1 / 100) (coordProcess 2) (by norm_num) (by norm_num) (by norm_num) hB hPL
    (fun _ _ _ _ _ _ hε ↦ ⟨by norm_num, by simpa [empGradInterval_def, gradF, O0] using hε.le⟩)
    ⟨le_rfl, fun _ _ _ _ _ _ _ _ ↦ ⟨integrable_const _, integrable_const _, by simp [gradF]⟩⟩
    measurableSet_Icc (fun _ _ ↦ hsupp0) (by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ ht ↦ measurable_coordProcess ht) (iIndepFun_coordProcess 2 _)
    (fun _ ht ↦ map_coordProcess ht _)
  let E0 : Set (Fin 2 → ℝ) := univ.pi fun _ : Fin 2 ↦ ({0} : Set ℝ)
  have hE0_meas : MeasurableSet E0 := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0
  have hE0_prob : μ.real E0 = 1 := by simp [E0, μ, measureReal_def, Measure.pi_pi]
  set rhs : ℝ := 104 * (1 / 4) * 0 ^ 2 * ((switchCount G 0 (2 - 1) : ℝ) + 1) *
      Real.log (2 * ((2 : ℕ) : ℝ) ^ 2 / (1 / 2)) *
      (1 + Real.log (((2 : ℕ) : ℝ) / max (switchCount G 0 (2 - 1) : ℝ) 1)) +
      2 * (1 / 4) * ∑ t ∈ Finset.range 2, (1 / 100 : ℝ) ^ 2 +
      1 * ((switchCount G 0 (2 - 1) : ℝ) + 1)
  have hrhs_lt : rhs < 2 := by dsimp only [rhs]; rw [show switchCount G 0 (2 - 1) = 0 by
    simp [switchCount_def, G]]; norm_num
  have hsub : {ω : Fin 2 → ℝ | dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
      (fun t ↦ nsaaDecision 2 (1 / 2) O0 1 (fun _ ↦ 1 / 100) (fun k ↦ coordProcess 2 k ω) t)
      (fun _ ↦ 0) 2 ≤ rhs} ⊆ E0ᶜ := fun ω hω _ ↦ by
    have hlt1 : nsaaEpochStart 2 (1 / 2) (fun k ↦ coordProcess 2 k ω) 1 < 1 := by
      rw [nsaaEpochStart_succ_of_not_detect (by simp [nsaaDetectAt_iff]), nsaaEpochStart_zero]
      norm_num
    have h1 : dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
        (fun t ↦ nsaaDecision 2 (1 / 2) O0 1 (fun _ ↦ 1 / 100) (fun k ↦ coordProcess 2 k ω) t)
        (fun _ ↦ 0) 2 = 2 := by
      rw [dynamicRegret_def, Finset.sum_range_succ, Finset.sum_range_one,
        nsaaDecision_eq_of_eq 2 (1 / 2) O0 1 (fun _ ↦ 1 / 100) _ (nsaaEpochStart_zero 2 _ _).symm,
        nsaaDecision_eq_of_lt 2 (1 / 2) O0 1 (fun _ ↦ 1 / 100) _ hlt1]; simp [O0, G, F]
    have h2 : dynamicRegret _ _ _ 2 ≤ rhs := hω; linarith
  linarith [hind.trans ((measureReal_mono hsub).trans (probReal_compl_eq_one_sub hE0_meas).le)]
/-- Refutes the literal `ln T · √(ln(2 T^2 / δ))` total-variation bound in `\label{thm:pl-ub}`
(2) on i.i.d. `Uniform[0, 1]` quadratic newsvendor demand at `T = 2 ^ 50`, `δ = exp (-2 * T)`. -/
theorem not_thm_pl_ub_tv_sqrt_log :
    ¬ (∀ {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Set E) (S : Set ℝ)
      (F : E → ℝ → ℝ) (gradF : E → ℝ → E) (G : ℕ → Measure ℝ) (T : ℕ) (δ diamX Cf μPL Lg : ℝ)
      (O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E) (x₀ : E) (xStar : ℕ → E) (eps : ℕ → ℝ) (D : ℕ → Ω → ℝ),
      1 ≤ T → 0 < δ → δ < 1 → IsBoundedProblem X F G T diamX Cf →
      HasPLCondition X F gradF G T μPL → IsGradOptOracle X S gradF O →
      HasCdfLipGrad X S gradF Lg → MeasurableSet S → (∀ t < T, G t Sᶜ = 0) →
      x₀ ∈ X → (∀ t < T, xStar t ∈ X) → (∀ t < T, 0 < eps t) →
      (∀ t < T, Measurable (D t)) → iIndepFun (fun i : Fin T ↦ D i.val) μ →
      (∀ t < T, μ.map (D t) = G t) → 1 - δ ≤ μ.real {ω |
        dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
            (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T ≤
          4 * Cf * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
            2 * μPL * ∑ t ∈ Finset.range T, eps t ^ 2 + 384 * μPL * Lg ^ 2 *
              (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
              Real.log (T : ℝ) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ))}) := by
  intro hall; suffices h : ∀ T : ℕ, (T : ℝ) = (2 : ℝ) ^ 50 → False from
    h (2 ^ 50) (by push_cast; norm_num)
  intro T hT_eq; have hTpos : (0 : ℝ) < (T : ℝ) := by rw [hT_eq]; positivity
  have hT1 : 1 ≤ T := Nat.cast_pos.mp hTpos; let δ : ℝ := Real.exp (-2 * (T : ℝ))
  let μ₀ : Measure ℝ := volume.restrict (Icc 0 1); let G : ℕ → Measure ℝ := fun _ ↦ μ₀
  let μ := Measure.pi (fun _ : Fin T ↦ μ₀); let Oq := fun (D : ℕ → ℝ) (s t : ℕ) (_ : ℝ) ↦
    quadEmpMinimizer D s t
  have hprob0 : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hsupp0 : μ₀ (Icc 0 1)ᶜ = 0 := by simp [μ₀, Measure.restrict_apply measurableSet_Icc.compl]
  have hB_q : IsBoundedProblem (Icc 0 1) (quadLoss 1) G T 1 1 := by
    simpa using isBoundedProblem_quadLoss (a := 1) (xBar := 1) zero_le_one zero_le_one
      (fun _ _ ↦ hprob0) (fun _ _ ↦ hsupp0)
  have hPL_q : HasPLCondition (Icc 0 1) (quadLoss 1) (quadGrad 1) G T 1 := by
    simpa using hasPLCondition_quadLoss (a := 1) (xBar := 1) one_pos (fun _ _ ↦ hprob0)
      (fun _ _ ↦ hsupp0)
  have hLg_q : HasCdfLipGrad (Icc 0 1) (Icc 0 1) (quadGrad 1) 2 := by
    convert hasCdfLipGrad_quadGrad (a := 1) (xBar := 1) one_pos one_pos using 1; norm_num
  have hind := hall μ (Icc 0 1) (Icc 0 1) (quadLoss 1) (quadGrad 1) G T δ 1 1 1 2 Oq 0
    (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 1000) (coordProcess T) hT1 (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by linarith)) hB_q hPL_q (isGradOptOracle_quadGrad 1 1) hLg_q
    measurableSet_Icc (fun _ _ ↦ hsupp0) (by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ ht ↦ measurable_coordProcess ht)
    (iIndepFun_coordProcess T _) (fun _ ht ↦ map_coordProcess ht _)
  have hcost_diff : ∀ x : ℝ, (∫ d, quadLoss 1 x d ∂μ₀) - ∫ d, quadLoss 1 (1 / 2) d ∂μ₀ =
      (x - 1 / 2) ^ 2 := fun x ↦ by
    have hint_id : ∫ d, d ∂μ₀ = 1 / 2 := by
      change ∫ d in Icc (0 : ℝ) 1, d = 1 / 2; rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
    have hint_c : ∀ g : ℝ → ℝ, Continuous g → Integrable g μ₀ := fun g hg ↦
      let ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
      Integrable.of_bound hg.aestronglyMeasurable M ((ae_iff.mpr hsupp0).mono fun d hd ↦ hM d hd)
    have hq_int : ∀ z : ℝ, Integrable (quadLoss 1 z) μ₀ := fun z ↦
      hint_c _ ((funext (quadLoss_def 1 z)) ▸ by fun_prop)
    rw [← integral_sub (hq_int x) (hq_int (1 / 2)), show (fun d ↦ quadLoss 1 x d -
        quadLoss 1 (1 / 2) d) = fun d ↦ ((x - 1 / 2) ^ 2 + (x - 1 / 2)) - (2 * (x - 1 / 2)) * d by
        ext d; simp [quadLoss_def]; ring,
      integral_sub (integrable_const _) ((hint_c _ (by fun_prop)).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hint_id]; ring
  let E_low : Set (Fin T → ℝ) := univ.pi fun _ : Fin T ↦ Icc (0 : ℝ) (1 / 4)
  have hE_meas : MeasurableSet E_low := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hE_prob : μ.real E_low = (1 / 4 : ℝ) ^ T := by
    rw [measureReal_def, Measure.pi_pi, show μ₀ (Icc (0 : ℝ) (1 / 4)) = ENNReal.ofReal (1 / 4) by
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr
        (Icc_subset_Icc_right (by norm_num)), Real.volume_Icc, sub_zero]]; simp
  have hlogT : Real.log (T : ℝ) < 35 := by
    rw [hT_eq, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have hlogL : Real.log (2 * (T : ℝ) ^ 2 / δ) ≤ 3 * (T : ℝ) := by
    rw [show 2 * (T : ℝ) ^ 2 / δ = 2 * (T : ℝ) ^ 2 * Real.exp (2 * (T : ℝ)) by
        dsimp only [δ]; rw [show (-2 * (T : ℝ)) = -(2 * (T : ℝ)) by ring, Real.exp_neg,
          div_inv_eq_mul], Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (pow_ne_zero 2 hTpos.ne'), Real.log_pow, Real.log_exp]
    have : (100 : ℝ) ≤ (T : ℝ) := by rw [hT_eq]; norm_num
    push_cast; linarith [Real.log_two_lt_d9]
  have hsqrtL : Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ)) ≤ 2 * (2 : ℝ) ^ 25 :=
    (Real.sqrt_le_sqrt (by linarith : Real.log (2 * (T : ℝ) ^ 2 / δ) ≤ 4 * (T : ℝ))).trans_eq (by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        show (T : ℝ) = ((2 : ℝ) ^ 25) ^ 2 by rw [hT_eq]; norm_num, Real.sqrt_sq (by positivity)])
  set rhs : ℝ := 4 * 1 * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
      2 * 1 * ∑ t ∈ Finset.range T, (1 / 1000 : ℝ) ^ 2 + 384 * 1 * 2 ^ 2 *
        (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
        Real.log (T : ℝ) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ))
  have hrhs_lt : rhs < (T : ℝ) / 16 := by
    dsimp only [rhs]; rw [show tvVariation G 0 (T - 1) = 0 by
      rw [tvVariation_def, Finset.sum_eq_zero fun _ _ ↦ by simp [G]],
      Real.zero_rpow (by norm_num), zero_mul, zero_add, mul_one, mul_one]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hT_split : (T : ℝ) = (2 : ℝ) ^ 25 * (2 : ℝ) ^ 25 := by rw [hT_eq]; norm_num
    nlinarith [mul_le_mul hlogT.le hsqrtL (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 35),
      Real.log_nonneg (Nat.one_le_cast.mpr hT1), (by norm_num : (1000000 : ℝ) ≤ (2 : ℝ) ^ 25),
      (by positivity : (0 : ℝ) < 2 ^ 25)]
  have hsub : {ω : Fin T → ℝ | dynamicRegret (fun t x ↦ ∫ d, quadLoss 1 x d ∂(G t))
      (fun t ↦ nsaaDecision T δ Oq 0 (fun _ ↦ 1 / 1000) (fun k ↦ coordProcess T k ω) t)
      (fun _ ↦ 1 / 2) T ≤ rhs} ⊆ E_lowᶜ := fun ω hω hmem ↦ by
    have h1 : (T : ℝ) / 16 ≤ dynamicRegret (fun t x ↦ ∫ d, quadLoss 1 x d ∂(G t))
        (fun t ↦ nsaaDecision T δ Oq 0 (fun _ ↦ 1 / 1000) (fun k ↦ coordProcess T k ω) t)
        (fun _ ↦ 1 / 2) T := by
      rw [dynamicRegret_def]; refine (Finset.sum_le_sum fun t ht ↦ ?_).trans_eq'
        (by simp; ring : ∑ _t ∈ Finset.range T, (1 / 16 : ℝ) = (T : ℝ) / 16)
      have hx_mem : nsaaDecision T δ Oq 0 (fun _ ↦ 1 / 1000) (fun k ↦ coordProcess T k ω) t ∈
          Icc (0 : ℝ) (1 / 4) := by
        rcases eq_or_lt_of_le (nsaaEpochStart_le T δ (fun k ↦ coordProcess T k ω) t) with heq | hlt
        · rw [nsaaDecision_eq_of_eq T δ Oq 0 _ _ heq.symm]; norm_num
        · rw [nsaaDecision_eq_of_lt T δ Oq 0 _ _ hlt]; dsimp only [Oq]
          refine quadEmpMinimizer_mem_Icc (xBar := 1 / 4) (by omega) fun k hk ↦ ?_
          have hkT : k < T := (Finset.mem_Icc.mp hk).2.trans_lt
            (by have := Finset.mem_range.mp ht; omega)
          simpa [coordProcess, hkT] using hmem ⟨k, hkT⟩ (mem_univ _)
      dsimp only [G]; rw [hcost_diff]; nlinarith [hx_mem.1, hx_mem.2]
    have h2 : dynamicRegret _ _ _ T ≤ rhs := hω; linarith
  have hδ_lt : δ < (1 / 4 : ℝ) ^ T := by
    have he2 : Real.exp (-2 : ℝ) < 1 / 4 := by
      rw [Real.exp_neg, inv_eq_one_div]; refine one_div_lt_one_div_of_lt (by norm_num) ?_
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith [Real.exp_one_gt_d9]
    rw [show δ = (Real.exp (-2 : ℝ)) ^ T by dsimp only [δ]; rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_lt_pow_left₀ he2 (Real.exp_pos _).le (by omega)
  linarith [hind.trans ((measureReal_mono hsub).trans (probReal_compl_eq_one_sub hE_meas).le)]
end Counterexamples
end Papers.arxiv_2509_18709
end
