module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunmook Choi, Yahya Sattar, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Explore-then-Commit for Nonstationary Linear Bandits with Latent
   Dynamics", arXiv:2510.16208 (v1), https://arxiv.org/abs/2510.16208. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16208.MultiplierProcess
public import Papers.arxiv_2510_16208.OptimizationMethods
public import Papers.arxiv_2510_16208.RegretBounds
public import Papers.arxiv_2510_16208.TruncationBias

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration

/-!
# Main Theorems: Finite-Sample System Identification and $\tilde{\mathcal{O}}(T^{2/3})$ Regret

Main high-probability system identification and regret guarantees of Sunmook Choi, Yahya Sattar,
Yassir Jedra, Maryam Fazel, and Sarah Dean, *Explore-then-Commit for Nonstationary Linear Bandits
with Latent Dynamics* (`arXiv:2510.16208v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_16208.four_le_peSampleComplexity`
* `Papers.arxiv_2510_16208.sysIDErrorBound`
* `Papers.arxiv_2510_16208.sysID_estimation_error_bound`
* `Papers.arxiv_2510_16208.etc_expected_reward_gap_eq_openLoopRegret`
* `Papers.arxiv_2510_16208.etc_regret_of_est_error`
* `Papers.arxiv_2510_16208.etc_finite_sample_regret_bound`
* `Papers.arxiv_2510_16208.noiseSpectralSum_le`
* `Papers.arxiv_2510_16208.etc_asymptotic_regret_Otilde_T_two_thirds`
* `Papers.arxiv_2510_16208.etc_asymptotic_regret_benchmark_witness`

## Source correspondence

* `main.tex` (`arXiv:2510.16208v1`): Theorem 3
  (`\label{thm:regret-bound}`, lines 264–270), Theorem 4 (`\label{thm:sysID}`, lines 315–327),
  and Section 5 (`\label{sec:regret-analysis}`, lines 397–407).
* `supplement.tex` (`arXiv:2510.16208v1`): Section 2.4
  (`\label{supp:subsec:final-parameter-estimation-error}`, lines 446–469).

## Formalization Notes

* Uses repaired Proposition 6 (`regretR2_regretR3_max_le`), repaired Claim 1 (`B Bᵀ + Σ_w`) and
  Claim 2 (`TruncationBias.lean`), and the extra `p` factor in Theorem 4 (`16 p^{3/2}` and
  `√p Λ_w^{(L)}`); the asymptotic rate remains `Õ(T^{2/3})`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator MatrixOrder NNReal ENNReal

namespace Papers.arxiv_2510_16208

/-! ### 1. Sample-Complexity Lower Bound and Deterministic / Probabilistic Helpers -/

/-- For `1 ≤ p, L` and `δ ∈ (0, 1)`, the Rademacher persistence-of-excitation sample complexity
threshold `peSampleComplexity p L 9 (δ / 4)` is at least `4`. -/
theorem four_le_peSampleComplexity {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    4 ≤ peSampleComplexity p L 9 (δ / 4) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hδ4_pos : 0 < δ / 4 := by linarith [hδ.1]
  have hexp_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have harg : Real.exp 1 ≤ 2 * ((L : ℝ) + 1) / (δ / 4) := by
    rw [le_div_iff₀ hδ4_pos]; nlinarith [hδ.2]
  have hlog1 : 1 ≤ Real.log (2 * ((L : ℝ) + 1) / (δ / 4)) := by
    conv_lhs => rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) harg
  have hlog2 : 0 ≤ (p : ℝ) ^ 2 * (L : ℝ) * Real.log (1 + 16 * (p : ℝ) ^ 2 * (L : ℝ)) :=
    mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 16 * (p : ℝ) ^ 2 * (L : ℝ) by positivity]))
  rw [peSampleComplexity_def]
  have hcoef : (4 : ℝ) ≤ 32 * ((L : ℝ) + 1) * 9 := by nlinarith
  have hsum : 1 ≤ Real.log (2 * ((L : ℝ) + 1) / (δ / 4)) +
      (p : ℝ) ^ 2 * (L : ℝ) * Real.log (1 + 16 * (p : ℝ) ^ 2 * (L : ℝ)) := by linarith
  nlinarith [hp1]

private lemma norm_inv_mulVec_le_of_posDef {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {U : Matrix d d ℝ} (hPos : U.PosDef) (x : d → ℝ) :
    ‖WithLp.toLp 2 (U⁻¹.mulVec x)‖ ≤ U.lambdaMin⁻¹ * ‖WithLp.toLp 2 x‖ := by
  have hlmin_pos : 0 < U.lambdaMin := hPos.lambdaMin_pos
  have hinv_le : U⁻¹ ≤ (U.lambdaMin • (1 : Matrix d d ℝ))⁻¹ :=
    (Matrix.PosDef.one.smul hlmin_pos).inv_le_inv
      ((hPos.1.le_lambdaMin_iff_smul_one_le U.lambdaMin).mp le_rfl)
  have hinv_smul : (U.lambdaMin • (1 : Matrix d d ℝ))⁻¹ =
      U.lambdaMin⁻¹ • (1 : Matrix d d ℝ) := Matrix.inv_eq_right_inv
    (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hlmin_pos.ne', Matrix.mul_one, one_smul])
  rw [hinv_smul] at hinv_le
  have hnorm_le : ‖U⁻¹‖ ≤ U.lambdaMin⁻¹ := by
    rw [← hPos.inv.posSemidef.lambdaMax_eq_norm]
    exact ((Matrix.isHermitian_iff_isSymm.mp hPos.inv.1).lambdaMax_le_iff_le_smul_one _).mpr
      hinv_le
  exact (U⁻¹.l2_opNorm_mulVec (WithLp.toLp 2 x)).trans
    (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))

private lemma indepFun_u_w_and_z {Ω : Type*} [MeasurableSpace Ω] {n p H : ℕ}
    {u : ℕ → Ω → Fin p → ℝ} {w : ℕ → Ω → Fin n → ℝ} {z : ℕ → Ω → ℝ} {μ : Measure Ω}
    (h : IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ (w t.1 ω, z t.1 ω)) μ) :
    IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω) (fun ω (t : Fin (H + 1)) ↦ w t.1 ω) μ ∧
      IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω) (fun ω (t : Fin (H + 1)) ↦ z t.1 ω) μ :=
  ⟨h.comp measurable_id (measurable_pi_iff.mpr fun t ↦ measurable_fst.comp (measurable_pi_apply t)),
   h.comp measurable_id (measurable_pi_iff.mpr fun t ↦ measurable_snd.comp (measurable_pi_apply t))⟩

private lemma measurable_latentState_zero {Ω : Type*} [MeasurableSpace Ω] {n p H : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    {u : ℕ → Ω → Fin p → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    (hu : ∀ t ≤ H, Measurable (u t)) (hw : ∀ t ≤ H, Measurable (w t)) :
    ∀ k ≤ H, Measurable (fun ω ↦ latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) k) := by
  intro k hk
  induction k with
  | zero => simp [latentState_zero]
  | succ k ih =>
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [latentState_succ, Pi.add_apply, Matrix.mulVec, dotProduct]
    refine ((Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
        ((measurable_pi_apply j).comp (ih (Nat.le_of_lt hk)))).add
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
        ((measurable_pi_apply j).comp (hu k (by omega))))).add
      ((measurable_pi_apply i).comp (hw k (by omega)))

private lemma measurableSet_truncationSum_le {Ω : Type*} [MeasurableSpace Ω] {n p L H : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {u : ℕ → Ω → Fin p → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    (hu : ∀ t ≤ H, Measurable (u t)) (hw : ∀ t ≤ H, Measurable (w t)) (ε : ℝ) :
    MeasurableSet {ω | ‖WithLp.toLp 2 (∑ t ∈ Finset.Icc (L + 1) H,
      (dotProduct (u t ω)
        ((C * (A ^ L)).mulVec (latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (t - L)))) •
        covariateVec L (fun s ↦ u s ω) t)‖ ≤ ε} := by
  have hx := measurable_latentState_zero A B hu hw
  have hm : Measurable (fun ω ↦ ∑ t ∈ Finset.Icc (L + 1) H,
      (dotProduct (u t ω)
        ((C * (A ^ L)).mulVec (latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (t - L)))) •
        covariateVec L (fun s ↦ u s ω) t) := by
    refine measurable_pi_iff.mpr fun ⟨⟨k, b⟩, a⟩ ↦ ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, covariateVec_apply]
    refine Finset.measurable_sum (Finset.Icc (L + 1) H) fun t ht ↦ ?_
    have ht_mem := Finset.mem_Icc.mp ht
    have hdot : Measurable (fun ω ↦ dotProduct (u t ω) ((C * (A ^ L)).mulVec
        (latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (t - L)))) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.measurable_sum Finset.univ fun c _ ↦
        ((measurable_pi_apply c).comp (hu t ht_mem.2)).mul
          (Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_const.mul ((measurable_pi_apply j).comp (hx (t - L) (by omega))))
    exact hdot.mul (((measurable_pi_apply b).comp (hu (t - 1 - k.1) (by omega))).mul
      ((measurable_pi_apply a).comp (hu t ht_mem.2)))
  exact ((continuous_norm.comp
    (PiLp.continuous_toLp (p := 2) (β := fun _ ↦ ℝ))).measurable.comp hm) measurableSet_Iic

/-! ### 2. Theorem 4: Finite-Sample System Identification (`thm:sysID`) -/

/-- Combined finite-sample estimation error bound appearing in Theorem 4,
summing the truncation-bias term and the sub-Gaussian multiplier-process term. -/
noncomputable def sysIDErrorBound {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (SigmaW : Matrix (Fin n) (Fin n) ℝ) (σz : ℝ≥0) (L H : ℕ) (ρ δ : ℝ) : ℝ :=
  16 * (p : ℝ) * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ρ ^ L * ‖C‖ / (1 - ρ)) *
    Real.sqrt ((L : ℝ) * (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ) /
      ((H : ℝ) - (L : ℝ))) +
  4 * ((σz : ℝ) + Real.sqrt (p : ℝ) * noiseSpectralSum A C SigmaW L) *
    Real.sqrt (((p : ℝ) ^ 2 * (L : ℝ) *
      Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) +
      Real.log (4 * (L : ℝ) / δ)) / ((H : ℝ) - (L : ℝ)))

theorem sysIDErrorBound_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (SigmaW : Matrix (Fin n) (Fin n) ℝ) (σz : ℝ≥0) (L H : ℕ) (ρ δ : ℝ) :
    sysIDErrorBound A B C SigmaW σz L H ρ δ =
      16 * (p : ℝ) * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ρ ^ L * ‖C‖ / (1 - ρ)) *
        Real.sqrt ((L : ℝ) * (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ) /
          ((H : ℝ) - (L : ℝ))) +
      4 * ((σz : ℝ) + Real.sqrt (p : ℝ) * noiseSpectralSum A C SigmaW L) *
        Real.sqrt (((p : ℝ) ^ 2 * (L : ℝ) *
          Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) +
          Real.log (4 * (L : ℝ) / δ)) / ((H : ℝ) - (L : ℝ))) := by rfl

/-- Theorem 4: under `IsSysIdTrajectory` and the sample-complexity
threshold `peSampleComplexity p L 9 (δ / 4) ≤ H - L`, with probability at least `1 - δ`, the
sample Gram matrix `gramUtil L H u` is positive definite and the least-squares Markov parameter
estimate `Ĝ` satisfies the combined truncation-bias and sub-Gaussian multiplier error bound. -/
theorem sysID_estimation_error_bound {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    {SigmaW : Matrix (Fin n) (Fin n) ℝ} {σz : ℝ≥0}
    {u : ℕ → Ω → Fin p → ℝ} {w : ℕ → Ω → Fin n → ℝ} {z : ℕ → Ω → ℝ}
    (hSys : IsSysIdTrajectory A SigmaW σz H u w z μ)
    {ρ δ : ℝ} (hρ : ρ ∈ Set.Ioo (realSpectralRadius A) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hH_sample : peSampleComplexity p L 9 (δ / 4) ≤ (H : ℝ) - (L : ℝ)) :
    1 - δ ≤ μ.real {ω |
      let Ghat := leastSquaresEst L H (fun s ↦ u s ω)
        (fun t ↦ banditReward A B C 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) t)
      (gramUtil L H (fun s ↦ u s ω)).PosDef ∧
      (Ghat - markovParamMatrix A B C L).matrixFrobNorm ≤
        sysIDErrorBound A B C SigmaW σz L H ρ δ} := by
  have : Nonempty ((Fin L × Fin p) × Fin p) := ⟨((⟨0, hL⟩, ⟨0, hp⟩), ⟨0, hp⟩)⟩
  rcases (isSysIdTrajectory_def A SigmaW σz H u w z μ).mp hSys with
    ⟨_, hu_all, hw_all, hz_all, hu_indep, hw_indep, hz_indep, _, _, huwz_indep, _⟩
  have hu_meas : ∀ t ≤ H, Measurable (u t) := fun t ht ↦ (hu_all t ht).1
  have hu_law : ∀ t ≤ H, HasLaw (u t) (rademacherVecMeasure p) μ := fun t ht ↦ (hu_all t ht).2
  have hw_meas : ∀ t ≤ H, Measurable (w t) := fun t ht ↦ (hw_all t ht).1
  have hw_subg : ∀ t ≤ H, HasSubgaussianCovProxy (w t) SigmaW μ := fun t ht ↦ (hw_all t ht).2
  have hz_meas : ∀ t ≤ H, Measurable (z t) := fun t ht ↦ (hz_all t ht).1
  have hz_subg : ∀ t ≤ H, HasSubgaussianMGF (z t) (σz ^ 2) μ := fun t ht ↦ (hz_all t ht).2
  obtain ⟨huw_indep, huz_indep⟩ := indepFun_u_w_and_z huwz_indep
  have hHL_four : (4 : ℝ) ≤ (H : ℝ) - (L : ℝ) :=
    (four_le_peSampleComplexity hp hL hδ).trans hH_sample
  have hHL_pos : 0 < (H : ℝ) - (L : ℝ) := by linarith
  have hδ4 : δ / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  let BadPE : Set Ω := {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin ∧
    (gramUtil L H (fun s ↦ u s ω)).PosDef}ᶜ
  have hBadPE_le : μ.real BadPE ≤ δ / 4 :=
    persistence_of_excitation_rademacher_bad_le hp hL hδ4 hu_meas hu_indep hu_law hH_sample
  let BadU : Set Ω := {ω | ∀ t : Fin (H + 1), u t.1 ω ∈ vertexActions p}ᶜ
  have hBadU_eq : μ.real BadU = 0 := ae_mem_vertexActions_bad_eq_zero hu_law
  let εSum := 4 * (p : ℝ) * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ρ ^ L * ‖C‖ / (1 - ρ)) *
    Real.sqrt ((L : ℝ) * ((H : ℝ) - (L : ℝ)) * (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ))
  let GoodTrunc : Set Ω := {ω | ‖WithLp.toLp 2 (∑ t ∈ Finset.Icc (L + 1) H,
    (dotProduct (u t ω)
      ((C * (A ^ L)).mulVec (latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (t - L)))) •
      covariateVec L (fun s ↦ u s ω) t)‖ ≤ εSum}
  have hBadTrunc_le : μ.real GoodTruncᶜ ≤ δ / 4 := by
    rw [measureReal_compl (measurableSet_truncationSum_le A B C hu_meas hw_meas εSum),
      probReal_univ]
    linarith [truncation_sum_norm_bound hp hL A B C SigmaW hρ hδ hu_meas hu_law hu_indep
      hw_meas hw_subg hw_indep huw_indep]
  obtain ⟨Bad21, hBad21_le, hBad21⟩ :=
    eps21_badEvent_exists hp hL hδ hu_meas hz_meas hz_subg hz_indep huz_indep hHL_four
  obtain ⟨Bad22, hBad22_le, hBad22⟩ :=
    eps22_badEvent_exists hp hL hδ hu_meas hw_meas hw_subg hw_indep huw_indep hHL_four
  set Good : Set Ω := {ω |
    let Ghat := leastSquaresEst L H (fun s ↦ u s ω)
      (fun t ↦ banditReward A B C 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) t)
    (gramUtil L H (fun s ↦ u s ω)).PosDef ∧
    (Ghat - markovParamMatrix A B C L).matrixFrobNorm ≤
      sysIDErrorBound A B C SigmaW σz L H ρ δ}
  have hsub : Goodᶜ ⊆ BadPE ∪ GoodTruncᶜ ∪ Bad21 ∪ Bad22 ∪ BadU := by
    intro ω hω; by_contra hnot
    rw [Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_union] at hnot; push Not at hnot
    rcases hnot with ⟨⟨⟨⟨hpe, htr⟩, h21⟩, h22⟩, hu_v⟩
    have hpe' : ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin ∧
        (gramUtil L H (fun s ↦ u s ω)).PosDef := by
      dsimp only [BadPE] at hpe; rwa [Set.mem_compl_iff, not_not] at hpe
    have htr' : ω ∈ GoodTrunc := by rwa [Set.mem_compl_iff, not_not] at htr
    have hu_v' : ∀ t : Fin (H + 1), u t.1 ω ∈ vertexActions p := by
      dsimp only [BadU] at hu_v; rwa [Set.mem_compl_iff, not_not] at hu_v
    apply hω
    let U := gramUtil L H (fun s ↦ u s ω)
    let uω := fun s ↦ u s ω; let wω := fun s ↦ w s ω; let zω := fun s ↦ z s ω
    let Ghat := leastSquaresEst L H uω (fun t ↦ banditReward A B C 0 uω wω zω t)
    refine ⟨hpe'.2, ?_⟩
    let S1 : (Fin L × Fin p) × Fin p → ℝ := ∑ t ∈ Finset.Icc (L + 1) H,
      (dotProduct (uω t) ((C * (A ^ L)).mulVec (latentState A B 0 uω wω (t - L)))) •
        covariateVec L uω t
    let S21 : (Fin L × Fin p) × Fin p → ℝ :=
      ∑ t ∈ Finset.Icc (L + 1) H, (zω t) • covariateVec L uω t
    let S22 : (Fin L × Fin p) × Fin p → ℝ := ∑ t ∈ Finset.Icc (L + 1) H,
      (dotProduct (uω t) ((noiseRowF A C L).mulVec (pastWindowVec L wω t))) •
        covariateVec L uω t
    have hsum_split : (∑ t ∈ Finset.Icc (L + 1) H,
        effectiveNoise A B C L 0 uω wω zω t • covariateVec L uω t) = (S1 + S22) + S21 := by
      simp only [S1, S22, S21, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [effectiveNoise_def, add_smul, add_smul]
    have hvec_err : vecMarkov Ghat - vecMarkov (markovParamMatrix A B C L) =
        (U⁻¹.mulVec S1 + U⁻¹.mulVec S22) + U⁻¹.mulVec S21 := by
      rw [vecMarkov_leastSquaresEst_sub_eq A B C 0 L H uω wω zω _
        (isUnit_iff_ne_zero.mpr hpe'.2.det_pos.ne') (fun _ _ ↦ rfl),
        hsum_split, Matrix.mulVec_add, Matrix.mulVec_add]
    have hnorm_err : (Ghat - markovParamMatrix A B C L).matrixFrobNorm ≤
        ‖WithLp.toLp 2 (U⁻¹.mulVec S1)‖ + ‖WithLp.toLp 2 (U⁻¹.mulVec S22)‖ +
          ‖WithLp.toLp 2 (U⁻¹.mulVec S21)‖ := by
      rw [frobeniusNorm_sub_eq_norm_vecMarkov_sub, hvec_err, WithLp.toLp_add, WithLp.toLp_add]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h1_le : ‖WithLp.toLp 2 (U⁻¹.mulVec S1)‖ ≤
        16 * (p : ℝ) * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ρ ^ L * ‖C‖ / (1 - ρ)) *
          Real.sqrt ((L : ℝ) * (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ) /
            ((H : ℝ) - (L : ℝ))) := by
      have hlmin_inv : U.lambdaMin⁻¹ ≤ 4 / ((H : ℝ) - (L : ℝ)) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hpe'.2.lambdaMin_pos hHL_pos]; linarith [hpe'.1]
      refine (norm_inv_mulVec_le_of_posDef hpe'.2 S1).trans
        ((mul_le_mul hlmin_inv htr' (norm_nonneg _) (by positivity)).trans_eq ?_)
      have hsq_eq : ((H : ℝ) - (L : ℝ))⁻¹ * Real.sqrt ((L : ℝ) * ((H : ℝ) - (L : ℝ)) *
            (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ)) =
          Real.sqrt ((L : ℝ) * (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ) /
            ((H : ℝ) - (L : ℝ))) := by
        rw [← Real.sqrt_sq (inv_nonneg.mpr hHL_pos.le), ← Real.sqrt_mul (by positivity)]
        congr 1; have hne := hHL_pos.ne'; field_simp
      dsimp [εSum]; rw [← hsq_eq]; ring
    have hlog_le : Real.log (4 / δ) ≤ Real.log (4 * (L : ℝ) / δ) := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      refine Real.log_le_log (div_pos (by norm_num) hδ.1) ?_
      rw [div_le_div_iff₀ hδ.1 hδ.1]; nlinarith [hδ.1]
    have h21_le : ‖WithLp.toLp 2 (U⁻¹.mulVec S21)‖ ≤ 4 * (σz : ℝ) *
        Real.sqrt (((p : ℝ) ^ 2 * (L : ℝ) *
          Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) +
          Real.log (4 * (L : ℝ) / δ)) / ((H : ℝ) - (L : ℝ))) :=
      (hBad21 ω h21 hu_v' hpe'.1 hpe'.2).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (add_le_add le_rfl hlog_le) hHL_pos.le))
        (by positivity))
    rw [sysIDErrorBound_def]
    linarith [hnorm_err, h1_le, hBad22 ω h22 hu_v' hpe'.1 hpe'.2, h21_le]
  have hbad_le : μ.real Goodᶜ ≤ δ := by
    have u1 := measureReal_union_le (μ := μ) (BadPE ∪ GoodTruncᶜ ∪ Bad21 ∪ Bad22) BadU
    have u2 := measureReal_union_le (μ := μ) (BadPE ∪ GoodTruncᶜ ∪ Bad21) Bad22
    have u3 := measureReal_union_le (μ := μ) (BadPE ∪ GoodTruncᶜ) Bad21
    have u4 := measureReal_union_le (μ := μ) BadPE GoodTruncᶜ
    have hm := measureReal_mono hsub (measure_ne_top μ _)
    linarith
  have huniv : (1 : ℝ) ≤ μ.real Good + μ.real Goodᶜ := by
    have h := measureReal_union_le (μ := μ) Good Goodᶜ
    rwa [Set.union_compl_self, probReal_univ] at h
  linarith

/-! ### 3. Expected-Reward Bridge and Finite-Sample Regret -/

private lemma integrable_finsetSum_fn {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_dotProduct_mulVec_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q d : ℕ} (v : Fin q → ℝ) (M : Matrix (Fin q) (Fin d) ℝ) {ξ : Ω → Fin d → ℝ}
    (hξ : ∀ j : Fin d, Integrable (fun ω ↦ ξ ω j) μ) :
    Integrable (fun ω ↦ dotProduct v (M.mulVec (ξ ω))) μ := by
  rw [show (fun ω ↦ dotProduct v (M.mulVec (ξ ω))) =
      fun ω ↦ ∑ a : Fin q, ∑ j : Fin d, (v a * M a j) * ξ ω j by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]]
  exact integrable_finsetSum_fn Finset.univ fun a _ ↦
    integrable_finsetSum_fn Finset.univ fun j _ ↦ (hξ j).const_mul _

private lemma integrable_dotProduct_mulVec_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q d : ℕ} {X : Ω → Fin q → ℝ} {Y : Ω → Fin d → ℝ} (hXY : IndepFun X Y μ)
    (hX : ∀ a : Fin q, Integrable (fun ω ↦ X ω a) μ)
    (hY : ∀ j : Fin d, Integrable (fun ω ↦ Y ω j) μ)
    (M : Matrix (Fin q) (Fin d) ℝ) :
    Integrable (fun ω ↦ dotProduct (X ω) (M.mulVec (Y ω))) μ := by
  rw [show (fun ω ↦ dotProduct (X ω) (M.mulVec (Y ω))) =
      fun ω ↦ ∑ a : Fin q, ∑ j : Fin d, M a j * (X ω a * Y ω j) by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact integrable_finsetSum_fn Finset.univ fun a _ ↦
    integrable_finsetSum_fn Finset.univ fun j _ ↦
      ((hXY.comp (measurable_pi_apply a) (measurable_pi_apply j)).integrable_mul
        (hX a) (hY j)).const_mul _

private lemma banditReward_zero_expand {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) (z : ℕ → ℝ) (t : ℕ) :
    banditReward A B C 0 u w z t =
      (∑ i ∈ Finset.range t,
        (dotProduct (u t) ((markovBlock A B C (t - 1 - i)).mulVec (u i)) +
         dotProduct (u t) ((C * (A ^ (t - 1 - i))).mulVec (w i)))) + z t := by
  rw [banditReward_def, latentState_zero_init_eq_sum, Matrix.mulVec_sum, dotProduct_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, dotProduct_add, markovBlock_def,
      Matrix.mul_assoc]

/-- Expected cumulative reward gap between any open-loop benchmark sequence `uStarSeq` and an
Explore-then-Commit policy `(uExp, uCommitSeq)` equals `openLoopRegret`. -/
theorem etc_expected_reward_gap_eq_openLoopRegret {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {H T : ℕ} (hHT : H ≤ T)
    (uStarSeq uCommitSeq : ℕ → Fin p → ℝ) (uExp : ℕ → Ω → Fin p → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (z : ℕ → Ω → ℝ)
    (huExp_indep : iIndepFun (fun t : Fin (H + 1) ↦ uExp t.1) μ)
    (huExp : ∀ s ≤ H, ∀ a : Fin p, Integrable (fun ω ↦ uExp s ω a) μ ∧
      ∫ ω, uExp s ω a ∂μ = 0)
    (huw_indep : IndepFun (fun ω (t : Fin (H + 1)) ↦ uExp t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ w t.1 ω) μ)
    (hw : ∀ s ≤ T, ∀ j : Fin n, Integrable (fun ω ↦ w s ω j) μ ∧ ∫ ω, w s ω j ∂μ = 0)
    (hz : ∀ t ≤ T, Integrable (z t) μ ∧ ∫ ω, z t ω ∂μ = 0) :
    (∫ ω, cumulativeReward A B C 0 uStarSeq (fun t ↦ w t ω) (fun t ↦ z t ω) T ∂μ) -
        (∫ ω, cumulativeReward A B C 0 (fun t ↦ if t ≤ H then uExp t ω else uCommitSeq t)
          (fun t ↦ w t ω) (fun t ↦ z t ω) T ∂μ) =
      openLoopRegret A B C T H (stackActions T uStarSeq)
        (stackCommitActions H (T - H) uCommitSeq) := by
  have hstar := expected_cumulativeReward_eq_half_quadForm A B C uStarSeq w z T
    (fun i hi ↦ hw i hi.le) hz
  let uPol : Ω → ℕ → Fin p → ℝ := fun ω t ↦ if t ≤ H then uExp t ω else uCommitSeq t
  have hexp_eq : ∀ ω : Ω, cumulativeReward A B C 0 (uPol ω) (fun t ↦ w t ω) (fun t ↦ z t ω) H =
      cumulativeReward A B C 0 (fun t ↦ uExp t ω) (fun t ↦ w t ω) (fun t ↦ z t ω) H := fun ω ↦ by
    simp only [cumulativeReward_def]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htH : t ≤ H := by rw [Finset.mem_range] at ht; omega
    have hst : latentState A B 0 (uPol ω) (fun s ↦ w s ω) t =
        latentState A B 0 (fun s ↦ uExp s ω) (fun s ↦ w s ω) t := by
      rw [latentState_zero_init_eq_sum, latentState_zero_init_eq_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        simp [uPol, show i ≤ H by rw [Finset.mem_range] at hi; omega]
    rw [banditReward_def, banditReward_def, hst]; simp [uPol, htH]
  have hsplit_pol : (fun ω ↦ cumulativeReward A B C 0 (uPol ω) (fun t ↦ w t ω)
        (fun t ↦ z t ω) T) =
      fun ω ↦ cumulativeReward A B C 0 (fun t ↦ uExp t ω) (fun t ↦ w t ω) (fun t ↦ z t ω) H +
        ∑ t ∈ Finset.Icc (H + 1) T,
          banditReward A B C 0 (uPol ω) (fun t ↦ w t ω) (fun t ↦ z t ω) t := by
    ext ω
    rw [cumulativeReward_def, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le (H + 1)) (by omega : H + 1 ≤ T + 1),
      Nat.Ico_zero_eq_range, show Finset.Ico (H + 1) (T + 1) = Finset.Icc (H + 1) T from
        Finset.Ico_succ_right_eq_Icc (H + 1) T, ← cumulativeReward_def, hexp_eq ω]
  have hint_exp : Integrable (fun ω ↦ cumulativeReward A B C 0 (fun t ↦ uExp t ω)
      (fun t ↦ w t ω) (fun t ↦ z t ω) H) μ := by
    simp only [cumulativeReward_def]
    refine integrable_finsetSum_fn (Finset.range (H + 1)) fun t ht ↦ ?_
    have htH : t ≤ H := by rw [Finset.mem_range] at ht; omega
    simp_rw [banditReward_zero_expand]
    refine (integrable_finsetSum_fn (Finset.range t) fun i hi ↦ ?_).add (hz t (htH.trans hHT)).1
    have hit : i < t := Finset.mem_range.mp hi
    refine (integrable_dotProduct_mulVec_indep
      (huExp_indep.indepFun (show (⟨t, by omega⟩ : Fin (H + 1)) ≠ ⟨i, by omega⟩ by
        intro h; have := congrArg Fin.val h; dsimp at this; omega))
      (fun a ↦ (huExp t htH a).1) (fun a ↦ (huExp i (by omega) a).1) _).add
      (integrable_dotProduct_mulVec_indep
        (huw_indep.comp (measurable_pi_apply (⟨t, by omega⟩ : Fin (H + 1)))
          (measurable_pi_apply (⟨i, by omega⟩ : Fin (H + 1))))
        (fun a ↦ (huExp t htH a).1) (fun j ↦ (hw i (by omega) j).1) _)
  have hint_com : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc (H + 1) T,
      banditReward A B C 0 (uPol ω) (fun t ↦ w t ω) (fun t ↦ z t ω) t) μ := by
    refine integrable_finsetSum_fn (Finset.Icc (H + 1) T) fun t ht ↦ ?_
    have ht_mem := Finset.mem_Icc.mp ht
    simp_rw [banditReward_zero_expand, show ∀ ω, uPol ω t = uCommitSeq t from
      fun ω ↦ by simp [uPol, show ¬ (t ≤ H) by omega]]
    refine (integrable_finsetSum_fn (Finset.range t) fun i hi ↦ ?_).add (hz t ht_mem.2).1
    have hit : i < t := Finset.mem_range.mp hi
    refine Integrable.add ?_ (integrable_dotProduct_mulVec_const (uCommitSeq t) _ fun j ↦
      (hw i (by omega) j).1)
    by_cases hiH : i ≤ H
    · simp only [uPol, hiH, ↓reduceIte]
      exact integrable_dotProduct_mulVec_const (uCommitSeq t) _ fun a ↦ (huExp i hiH a).1
    · simp only [uPol, hiH, ↓reduceIte]; exact integrable_const _
  have hexp0 := (expected_exploration_cumulativeReward_eq_zero A B C H uExp w z huExp_indep huExp
    huw_indep (fun t ht ↦ hw t (ht.trans hHT)) (fun t ht ↦ hz t (ht.trans hHT))).1
  have hcom := expected_commit_cumulativeReward_eq_half_quadForm A B C H T uExp uCommitSeq w z
    huExp hw hz
  change (∫ ω, cumulativeReward A B C 0 uStarSeq (fun t ↦ w t ω) (fun t ↦ z t ω) T ∂μ) -
      (∫ ω, cumulativeReward A B C 0 (uPol ω) (fun t ↦ w t ω) (fun t ↦ z t ω) T ∂μ) = _
  rw [hsplit_pol, integral_add hint_exp hint_com, hexp0, zero_add, hstar, hcom,
    openLoopRegret_def]

/-- Deterministic regret bound from parameter estimation error `‖G - Ĝ‖_F ≤ ε`. -/
theorem etc_regret_of_est_error {n p L T H : ℕ} (hHT : H ≤ T) (hL : 1 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ)
    {ρ ε : ℝ} (hρ : ρ ∈ Set.Ioo (realSpectralRadius A) 1)
    (hε : (markovParamMatrix A B C L - Ghat).matrixFrobNorm ≤ ε)
    {uStar : Fin (T + 1) × Fin p → ℝ} (huStar : uStar ∈ hypercubeSet (Fin (T + 1) × Fin p))
    {uPi : Fin (T - H) × Fin p → ℝ} (huPi : uPi ∈ vertexSet (Fin (T - H) × Fin p))
    (huPi_max : ∀ v ∈ vertexSet (Fin (T - H) × Fin p),
      (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (T - H)) v ≤
        (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (T - H)) uPi) :
    openLoopRegret A B C T H uStar uPi ≤
      (p : ℝ) * (max ‖B‖ ‖C‖) ^ 2 *
        ((1 + phiGelfand A ρ * ρ / (1 - ρ)) * (H : ℝ) +
          (phiGelfand A ρ * ρ / (1 - ρ) ^ 2 + 1)) +
      2 * (p : ℝ) * ((T : ℝ) - (H : ℝ)) *
        (Real.sqrt (L : ℝ) * ε +
          (max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ))) := by
  obtain ⟨uTilde, huTilde, huTilde_max⟩ :=
    exists_mem_vertexSet_isMaxOn_hypercubeSet (isSymm_symmToeplitzS A B C (T - H))
      fun _ ↦ by simp
  have hR1 := regretR1_le_of_isMax A B C T H hρ huStar huTilde
    fun v hv ↦ huTilde_max v (vertexSet_subset_hypercubeSet _ hv)
  have hR23 := regretR2_regretR3_max_le hHT hL A B C Ghat hρ hε huTilde huPi
    fun v hv ↦ by linarith [huPi_max v hv]
  rw [openLoopRegret_eq_half_sum_regretR A B C Ghat T H uStar uTilde uPi]
  linarith [le_max_left (regretR2 A B C Ghat T H uTilde uPi) (regretR3 A B C Ghat T H uPi),
    le_max_right (regretR2 A B C Ghat T H uTilde uPi) (regretR3 A B C Ghat T H uPi)]

/-- High-probability finite-sample regret bound combining `sysID_estimation_error_bound` and
`etc_regret_of_est_error`. -/
theorem etc_finite_sample_regret_bound {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p L H T : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hHT : H ≤ T) {A : Matrix (Fin n) (Fin n) ℝ} (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {SigmaW : Matrix (Fin n) (Fin n) ℝ} {σz : ℝ≥0}
    {u : ℕ → Ω → Fin p → ℝ} {w : ℕ → Ω → Fin n → ℝ} {z : ℕ → Ω → ℝ}
    (hSys : IsSysIdTrajectory A SigmaW σz H u w z μ)
    {ρ δ : ℝ} (hρ : ρ ∈ Set.Ioo (realSpectralRadius A) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hH_sample : peSampleComplexity p L 9 (δ / 4) ≤ (H : ℝ) - (L : ℝ))
    {uStar : Fin (T + 1) × Fin p → ℝ} (huStar : uStar ∈ hypercubeSet (Fin (T + 1) × Fin p)) :
    1 - δ ≤ μ.real {ω |
      let Ghat := leastSquaresEst L H (fun s ↦ u s ω)
        (fun t ↦ banditReward A B C 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) t)
      ∀ uPi ∈ vertexSet (Fin (T - H) × Fin p),
        (∀ v ∈ vertexSet (Fin (T - H) × Fin p),
          (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (T - H)) v ≤
            (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (T - H)) uPi) →
        openLoopRegret A B C T H uStar uPi ≤
          (p : ℝ) * (max ‖B‖ ‖C‖) ^ 2 *
            ((1 + phiGelfand A ρ * ρ / (1 - ρ)) * (H : ℝ) +
              (phiGelfand A ρ * ρ / (1 - ρ) ^ 2 + 1)) +
          2 * (p : ℝ) * ((T : ℝ) - (H : ℝ)) *
            (Real.sqrt (L : ℝ) * sysIDErrorBound A B C SigmaW σz L H ρ δ +
              (max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ)))} := by
  have hsys := sysID_estimation_error_bound hp hL B C hSys hρ hδ hH_sample
  refine hsys.trans (measureReal_mono (fun ω hω uPi huPi huPi_max ↦ ?_) (measure_ne_top μ _))
  let rω := fun t ↦ banditReward A B C 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) t
  have hε : (markovParamMatrix A B C L -
      leastSquaresEst L H (fun s ↦ u s ω) rω).matrixFrobNorm ≤
      sysIDErrorBound A B C SigmaW σz L H ρ δ := by
    rw [show markovParamMatrix A B C L - leastSquaresEst L H (fun s ↦ u s ω) rω =
      -(leastSquaresEst L H (fun s ↦ u s ω) rω - markovParamMatrix A B C L) by abel,
      Matrix.matrixFrobNorm_neg]
    exact hω.2
  exact etc_regret_of_est_error hHT hL A B C _ hρ hε huStar huPi huPi_max

/-! ### 4. Uniform Noise Spectral Bound, Theorem 3 (`Õ(T^{2/3})` Regret), and Witness -/

/-- Uniform bound on `noiseSpectralSum A C SigmaW L` independent of the truncation length `L`:
`Λ_w^{(L)} ≤ ‖C‖ √λ_max(Σ_w) (1 + φ(A, ρ) ρ / (1 - ρ))` for every `L : ℕ`. -/
theorem noiseSpectralSum_le {n p : ℕ} (hp : 1 ≤ p) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {SigmaW : Matrix (Fin n) (Fin n) ℝ}
    (hSigmaW : SigmaW.PosSemidef) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (realSpectralRadius A) 1) (L : ℕ) :
    noiseSpectralSum A C SigmaW L ≤
      ‖C‖ * Real.sqrt SigmaW.lambdaMax * (1 + phiGelfand A ρ * ρ / (1 - ρ)) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hρ_pos : 0 < ρ := (realSpectralRadius_nonneg A).trans_lt hρ.1
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hφ_nn : 0 ≤ phiGelfand A ρ := (bddAbove_phiGelfand_set hρ.1).2
  by_cases hn : n = 0
  · subst hn
    have hzero : noiseSpectralSum A C SigmaW L = 0 := by
      rw [noiseSpectralSum_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Subsingleton.elim SigmaW 0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
        Matrix.lambdaMax_zero, Real.sqrt_zero]
    rw [hzero]; positivity
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hS_psd : ∀ k : ℕ, (C * (A ^ k) * SigmaW * (A ^ k)ᵀ * Cᵀ).PosSemidef := fun k ↦ by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.mul_assoc] using hSigmaW.mul_mul_conjTranspose_same (C * (A ^ k))
    have hterm_norm : ∀ k : ℕ,
        Real.sqrt ((C * (A ^ k) * SigmaW * (A ^ k)ᵀ * Cᵀ).lambdaMax) ≤
          ‖C * (A ^ k)‖ * Real.sqrt SigmaW.lambdaMax := fun k ↦ by
      rw [(hS_psd k).lambdaMax_eq_norm, hSigmaW.lambdaMax_eq_norm]
      have htr : ‖(C * (A ^ k))ᵀ‖ = ‖C * (A ^ k)‖ := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.l2_opNorm_conjTranspose (C * (A ^ k))
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc ‖C * (A ^ k) * SigmaW * (A ^ k)ᵀ * Cᵀ‖
          = ‖(C * (A ^ k) * SigmaW) * (C * (A ^ k))ᵀ‖ := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ ≤ ‖C * (A ^ k) * SigmaW‖ * ‖(C * (A ^ k))ᵀ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖C * (A ^ k)‖ * ‖SigmaW‖) * ‖C * (A ^ k)‖ := by
              rw [htr]; exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = (‖C * (A ^ k)‖ * Real.sqrt ‖SigmaW‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; ring
    by_cases hL0 : L = 0
    · subst hL0; simp only [noiseSpectralSum_def, Finset.range_zero, Finset.sum_empty]; positivity
    · rw [noiseSpectralSum_def, ← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hL0)]
      have h0 : Real.sqrt ((C * (A ^ 0) * SigmaW * (A ^ 0)ᵀ * Cᵀ).lambdaMax) ≤
          ‖C‖ * Real.sqrt SigmaW.lambdaMax := by simpa [pow_zero, Matrix.mul_one] using hterm_norm 0
      have hgeom : ∑ k ∈ Finset.Ico 1 L, ρ ^ k ≤ ρ / (1 - ρ) := by
        have hsum : ∑ i ∈ Finset.range (L - 1), ρ ^ i ≤ 1 / (1 - ρ) := by
          rw [le_div_iff₀ h1ρ_pos]; linarith [geom_sum_mul ρ (L - 1), pow_nonneg hρ_pos.le (L - 1)]
        have hshift : ∑ k ∈ Finset.Ico 1 L, ρ ^ k = ρ * ∑ i ∈ Finset.range (L - 1), ρ ^ i := by
          rw [Finset.mul_sum]
          exact (Finset.sum_bij (fun i _ ↦ 1 + i)
            (fun i hi ↦ Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega),
              by rw [Finset.mem_Ico] at hk; omega⟩)
            (fun i _ ↦ by rw [pow_add, pow_one])).symm
        rw [hshift]; exact (mul_le_mul_of_nonneg_left hsum hρ_pos.le).trans_eq (by ring)
      have htail : ∑ k ∈ Finset.Ico 1 L,
            Real.sqrt ((C * (A ^ k) * SigmaW * (A ^ k)ᵀ * Cᵀ).lambdaMax) ≤
          ‖C‖ * Real.sqrt SigmaW.lambdaMax * (phiGelfand A ρ * ρ / (1 - ρ)) := calc
        _ ≤ ∑ k ∈ Finset.Ico 1 L, (‖C‖ * Real.sqrt SigmaW.lambdaMax * phiGelfand A ρ) * ρ ^ k :=
            Finset.sum_le_sum fun k hk ↦ (hterm_norm k).trans <|
              (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_left (norm_pow_le_phiGelfand_mul_pow hρ.1
                  (Finset.mem_Ico.mp hk).1) (norm_nonneg _))) (Real.sqrt_nonneg _)).trans_eq
                (by ring)
        _ = (‖C‖ * Real.sqrt SigmaW.lambdaMax * phiGelfand A ρ) *
              ∑ k ∈ Finset.Ico 1 L, ρ ^ k := by rw [Finset.mul_sum]
        _ ≤ _ := (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
      linarith

private lemma log_le_twelve_rpow {x : ℝ} (hx : 0 < x) : Real.log x ≤ 12 * x ^ ((1 : ℝ) / 12) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ((1 : ℝ) / 12))
  rw [Real.log_rpow hx] at h1; linarith

private noncomputable def regScheduleL (ρ : ℝ) (T : ℕ) : ℕ :=
  max 1 (Nat.ceil (Real.log ((T : ℝ) + 2) / (-Real.log ρ)))

private noncomputable def regScheduleH (ρ : ℝ) (T : ℕ) : ℕ :=
  Nat.ceil ((T : ℝ) ^ ((2 : ℝ) / 3)) + regScheduleL ρ T

private lemma regSchedule_basic {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ1 : ρ < 1) {T : ℕ} (hT2 : 2 ≤ T) :
    let c_L := 1 / (-Real.log ρ)
    let C_L := 2 + c_L
    let C_H := 2 + C_L
    let L := regScheduleL ρ T
    let H := regScheduleH ρ T
    1 ≤ L ∧ c_L * Real.log (T : ℝ) ≤ (L : ℝ) ∧ (L : ℝ) ≤ C_L * (1 + Real.log (T : ℝ)) ∧
      (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (H : ℝ) ∧
      (H : ℝ) ≤ C_H * (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ∧
      L < H ∧ ρ ^ L ≤ 1 / ((T : ℝ) + 2) ∧ (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (H : ℝ) - (L : ℝ) := by
  intro c_L C_L C_H L H
  have hlogρ_pos : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ_pos hρ1)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT_ge1
  have hlog2_le : Real.log 2 ≤ 1 := by
    conv_rhs => rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hL1 : 1 ≤ L := le_max_left _ _
  have harg_nn : 0 ≤ Real.log ((T : ℝ) + 2) / (-Real.log ρ) :=
    div_nonneg (Real.log_nonneg (by linarith)) hlogρ_pos.le
  have hceil_le : Real.log ((T : ℝ) + 2) / (-Real.log ρ) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hL_lb : c_L * Real.log (T : ℝ) ≤ (L : ℝ) := by
    have hlog_le := Real.log_le_log hT_pos (by linarith : (T : ℝ) ≤ (T : ℝ) + 2)
    have hmul := mul_le_mul_of_nonneg_left hlog_le (div_pos one_pos hlogρ_pos).le
    rw [show c_L * Real.log ((T : ℝ) + 2) = Real.log ((T : ℝ) + 2) / (-Real.log ρ) from by
      dsimp [c_L]; rw [one_div_mul_eq_div]] at hmul
    exact hmul.trans hceil_le
  have hL_ub : (L : ℝ) ≤ C_L * (1 + Real.log (T : ℝ)) := by
    have hmax : (L : ℝ) ≤ 1 + (Nat.ceil (Real.log ((T : ℝ) + 2) / (-Real.log ρ)) : ℝ) := by
      have hmax_nat : L ≤ 1 + Nat.ceil (Real.log ((T : ℝ) + 2) / (-Real.log ρ)) :=
        max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      exact_mod_cast hmax_nat
    have hceil_ub := Nat.ceil_lt_add_one harg_nn
    have hlog_add : Real.log ((T : ℝ) + 2) ≤ 1 + Real.log (T : ℝ) := by
      have hT2r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
      have h1 : Real.log ((T : ℝ) + 2) ≤ Real.log (2 * (T : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hT_pos.ne'] at h1; linarith
    have hdiv_ub : Real.log ((T : ℝ) + 2) / (-Real.log ρ) ≤ c_L * (1 + Real.log (T : ℝ)) := by
      dsimp [c_L]; rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hlog_add hlogρ_pos.le
    dsimp [C_L]; nlinarith [hlogT_nn]
  have hT23_ge1 : 1 ≤ (T : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hT_ge1 (by norm_num)
  have hceilH_pos : 1 ≤ Nat.ceil ((T : ℝ) ^ ((2 : ℝ) / 3)) := Nat.ceil_pos.mpr (by positivity)
  have hHL_lt : L < H := by dsimp [H, regScheduleH]; omega
  have hH_lb : (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (H : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ L)
  have hsum_H : (H : ℝ) = (Nat.ceil ((T : ℝ) ^ ((2 : ℝ) / 3)) : ℝ) + (L : ℝ) := by
    dsimp [H, regScheduleH]; push_cast; ring
  have hH_ub : (H : ℝ) ≤ C_H * (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) := by
    have hceilH_ub := Nat.ceil_lt_add_one (by positivity : 0 ≤ (T : ℝ) ^ ((2 : ℝ) / 3))
    have h1 : (Nat.ceil ((T : ℝ) ^ ((2 : ℝ) / 3)) : ℝ) ≤
        2 * (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) := by nlinarith [hT23_ge1, hlogT_nn]
    have h2 : (L : ℝ) ≤ C_L * (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) :=
      hL_ub.trans (by nlinarith [hT23_ge1, hlogT_nn,
        show 0 < C_L by dsimp [C_L, c_L]; positivity])
    dsimp [C_H]; linarith
  have hρL_le : ρ ^ L ≤ 1 / ((T : ℝ) + 2) := by
    have hmul : Real.log ((T : ℝ) + 2) ≤ (L : ℝ) * (-Real.log ρ) :=
      (div_le_iff₀ hlogρ_pos).mp hceil_le
    have hexp : Real.log ρ * (L : ℝ) ≤ Real.log (1 / ((T : ℝ) + 2)) := by
      rw [one_div, Real.log_inv]; linarith
    rw [← Real.rpow_natCast ρ L, Real.rpow_def_of_pos hρ_pos]
    exact (Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_log (by positivity))
  have hHL_diff : (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (H : ℝ) - (L : ℝ) := by
    rw [show (H : ℝ) - (L : ℝ) = (Nat.ceil ((T : ℝ) ^ ((2 : ℝ) / 3)) : ℝ) by linarith]
    exact Nat.le_ceil _
  exact ⟨hL1, hL_lb, hL_ub, hH_lb, hH_ub, hHL_lt, hρL_le, hHL_diff⟩

private lemma regSchedule_pe_and_H_le {p L H T : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) (hT2 : 2 ≤ T)
    {δ C_L C_H M_sc : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hC_L : 0 < C_L) (hC_H : 0 < C_H)
    (hM_eq : M_sc = 576 * C_L * (Real.log (8 / δ) + C_L + 16 * (p : ℝ) ^ 4 * C_L ^ 2))
    (hL_ub : (L : ℝ) ≤ C_L * (1 + Real.log (T : ℝ)))
    (hH_ub : (H : ℝ) ≤ C_H * (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)))
    (hHL_diff : (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (H : ℝ) - (L : ℝ))
    (hT_ceil1 : (13 * C_H) ^ 4 ≤ (T : ℝ)) (hT_ceil2 : (2197 * M_sc) ^ 4 ≤ (T : ℝ)) :
    H ≤ T ∧ peSampleComplexity p L 9 (δ / 4) ≤ (H : ℝ) - (L : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT_ge1
  have hx_ge1 : 1 ≤ 1 + Real.log (T : ℝ) := by linarith
  have hx_sq : 1 + Real.log (T : ℝ) ≤ (1 + Real.log (T : ℝ)) ^ 2 := by nlinarith
  have hlogT_le : 1 + Real.log (T : ℝ) ≤ 13 * (T : ℝ) ^ ((1 : ℝ) / 12) := by
    have h12 := log_le_twelve_rpow hT_pos
    have hr12 : 1 ≤ (T : ℝ) ^ ((1 : ℝ) / 12) := Real.one_le_rpow hT_ge1 (by norm_num)
    linarith
  have hr4 : ∀ c : ℝ, 0 ≤ c → c ^ 4 ≤ (T : ℝ) → c ≤ (T : ℝ) ^ ((1 : ℝ) / 4) := fun c hc hcT ↦
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) <|
      hcT.trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num)
  have hHT_le : H ≤ T := by
    have h1 : (H : ℝ) ≤ (T : ℝ) := calc
      (H : ℝ) ≤ C_H * (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) := hH_ub
      _ ≤ C_H * (T : ℝ) ^ ((2 : ℝ) / 3) * (13 * (T : ℝ) ^ ((1 : ℝ) / 12)) := by gcongr
      _ = (13 * C_H) * ((T : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 12)) := by ring
      _ = (13 * C_H) * (T : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hT_pos]; norm_num
      _ ≤ (T : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right (hr4 _ (by positivity) hT_ceil1) (by positivity)
      _ = (T : ℝ) := by
          rw [← Real.rpow_add hT_pos, show (1 : ℝ) / 4 + 3 / 4 = 1 by norm_num, Real.rpow_one]
    exact_mod_cast h1
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hlog8_nn : 0 ≤ Real.log (8 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ.1]; linarith [hδ.2])
  have hM_nn : 0 ≤ M_sc := by rw [hM_eq]; positivity
  have harg1 : Real.log (2 * ((L : ℝ) + 1) / (δ / 4)) ≤
      (Real.log (8 / δ) + C_L) * (1 + Real.log (T : ℝ)) := by
    rw [show 2 * ((L : ℝ) + 1) / (δ / 4) = (8 / δ) * ((L : ℝ) + 1) by ring,
      Real.log_mul (div_pos (by norm_num) hδ.1).ne' (by positivity)]
    have h1 : Real.log ((L : ℝ) + 1) ≤ (L : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (L : ℝ) + 1)]
    calc Real.log (8 / δ) + Real.log ((L : ℝ) + 1)
        ≤ Real.log (8 / δ) * (1 + Real.log (T : ℝ)) + C_L * (1 + Real.log (T : ℝ)) :=
          add_le_add (le_mul_of_one_le_right hlog8_nn hx_ge1) (h1.trans hL_ub)
      _ = _ := by ring
  have harg2 : (p : ℝ) ^ 2 * (L : ℝ) * Real.log (1 + 16 * (p : ℝ) ^ 2 * (L : ℝ)) ≤
      16 * (p : ℝ) ^ 4 * C_L ^ 2 * (1 + Real.log (T : ℝ)) ^ 2 := by
    have h1 : Real.log (1 + 16 * (p : ℝ) ^ 2 * (L : ℝ)) ≤ 16 * (p : ℝ) ^ 2 * (L : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 16 * (p : ℝ) ^ 2 * (L : ℝ))]
    calc _ ≤ (p : ℝ) ^ 2 * (L : ℝ) * (16 * (p : ℝ) ^ 2 * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 16 * (p : ℝ) ^ 4 * (L : ℝ) ^ 2 := by ring
      _ ≤ 16 * (p : ℝ) ^ 4 * (C_L * (1 + Real.log (T : ℝ))) ^ 2 := by gcongr
      _ = _ := by ring
  have hsc_poly : peSampleComplexity p L 9 (δ / 4) ≤ M_sc * (1 + Real.log (T : ℝ)) ^ 3 := by
    rw [peSampleComplexity_def]
    have hcoef : 32 * ((L : ℝ) + 1) * 9 ≤ 576 * C_L * (1 + Real.log (T : ℝ)) := calc
      32 * ((L : ℝ) + 1) * 9 ≤ 32 * (2 * (L : ℝ)) * 9 := by linarith
      _ = 576 * (L : ℝ) := by ring
      _ ≤ 576 * (C_L * (1 + Real.log (T : ℝ))) := mul_le_mul_of_nonneg_left hL_ub (by norm_num)
      _ = _ := by ring
    have hsum : Real.log (2 * ((L : ℝ) + 1) / (δ / 4)) +
          (p : ℝ) ^ 2 * (L : ℝ) * Real.log (1 + 16 * (p : ℝ) ^ 2 * (L : ℝ)) ≤
        (Real.log (8 / δ) + C_L + 16 * (p : ℝ) ^ 4 * C_L ^ 2) * (1 + Real.log (T : ℝ)) ^ 2 := calc
      _ ≤ (Real.log (8 / δ) + C_L) * (1 + Real.log (T : ℝ)) +
            16 * (p : ℝ) ^ 4 * C_L ^ 2 * (1 + Real.log (T : ℝ)) ^ 2 := add_le_add harg1 harg2
      _ ≤ (Real.log (8 / δ) + C_L) * (1 + Real.log (T : ℝ)) ^ 2 +
            16 * (p : ℝ) ^ 4 * C_L ^ 2 * (1 + Real.log (T : ℝ)) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx_sq (by positivity)) le_rfl
      _ = _ := by ring
    have hlog1_nn : 0 ≤ Real.log (2 * ((L : ℝ) + 1) / (δ / 4)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by linarith [hδ.1])]; nlinarith [hδ.2, hL1r])
    have hlog2_nn : 0 ≤ Real.log (1 + 16 * (p : ℝ) ^ 2 * (L : ℝ)) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 16 * (p : ℝ) ^ 2 * (L : ℝ) by positivity])
    exact (mul_le_mul hcoef hsum (by positivity) (by positivity)).trans_eq (by rw [hM_eq]; ring)
  have hx3 : (1 + Real.log (T : ℝ)) ^ 3 ≤ 2197 * (T : ℝ) ^ ((1 : ℝ) / 4) := calc
    _ ≤ (13 * (T : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 := pow_le_pow_left₀ (by linarith) hlogT_le 3
    _ = 2197 * ((T : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 := by ring
    _ = 2197 * (T : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
  have hsc_T23 : peSampleComplexity p L 9 (δ / 4) ≤ (T : ℝ) ^ ((2 : ℝ) / 3) := calc
    _ ≤ M_sc * (1 + Real.log (T : ℝ)) ^ 3 := hsc_poly
    _ ≤ M_sc * (2197 * (T : ℝ) ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hx3 hM_nn
    _ = (2197 * M_sc) * (T : ℝ) ^ ((1 : ℝ) / 4) := by ring
    _ ≤ (T : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (hr4 _ (by positivity) hT_ceil2) (by positivity)
    _ = (T : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hT_pos]; norm_num
    _ ≤ (T : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
  exact ⟨hHT_le, hsc_T23.trans hHL_diff⟩

private lemma regret_rhs_split (a b c d e f : ℝ) :
    a + b * (c * (d + e) + f) = a + b * f + b * (c * d) + b * (c * e) := by ring

private lemma regret_trunc_term_le {n p L H T : ℕ} (hHT : H ≤ T) (hT2 : 2 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (SigmaW : Matrix (Fin n) (Fin n) ℝ)
    (hSigmaW : SigmaW.PosSemidef) {ρ δ C_L : ℝ} (hρ1 : ρ < 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hC_L : 0 < C_L) (hφ : 0 ≤ phiGelfand A ρ)
    (hL_ub : (L : ℝ) ≤ C_L * (1 + Real.log (T : ℝ)))
    (hHL_diff : (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (H : ℝ) - (L : ℝ))
    (hTH_ρL : ((T : ℝ) - (H : ℝ)) * ρ ^ L ≤ 1) :
    2 * (p : ℝ) * ((T : ℝ) - (H : ℝ)) * (Real.sqrt (L : ℝ) *
      (16 * (p : ℝ) * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ρ ^ L * ‖C‖ / (1 - ρ)) *
        Real.sqrt ((L : ℝ) * (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ) /
          ((H : ℝ) - (L : ℝ))))) ≤
      32 * (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ‖C‖ / (1 - ρ)) * C_L *
        Real.sqrt ((B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ)) *
        (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2 := by
  have hlam_nn : 0 ≤ (B * Bᵀ + SigmaW).lambdaMax := by
    by_cases hn : n = 0
    · subst hn; rw [Subsingleton.elim (B * Bᵀ + SigmaW) 0, Matrix.lambdaMax_zero]
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      exact (Matrix.PosSemidef.add (by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose B) hSigmaW).lambdaMax_nonneg
  have hlog16_nn : 0 ≤ Real.log (16 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ.1]; linarith [hδ.2])
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT_ge1
  have hT23_ge1 : 1 ≤ (T : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hT_ge1 (by norm_num)
  have hx_sq : 1 + Real.log (T : ℝ) ≤ (1 + Real.log (T : ℝ)) ^ 2 := by nlinarith
  have hL_x2 : (L : ℝ) ≤ C_L * ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2) :=
    hL_ub.trans (mul_le_mul_of_nonneg_left
      (hx_sq.trans (le_mul_of_one_le_left (sq_nonneg _) hT23_ge1)) hC_L.le)
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hsqrt_le : Real.sqrt (L : ℝ) *
      Real.sqrt ((L : ℝ) * (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ) /
        ((H : ℝ) - (L : ℝ))) ≤
      (L : ℝ) * Real.sqrt ((B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ)) := by
    have hdiv_le : (L : ℝ) * (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ) /
          ((H : ℝ) - (L : ℝ)) ≤
        (L : ℝ) * ((B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ)) :=
      (div_le_self (by positivity) (hT23_ge1.trans hHL_diff)).trans_eq (by ring)
    calc _ ≤ Real.sqrt (L : ℝ) *
            Real.sqrt ((L : ℝ) * ((B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) *
            Real.sqrt ((B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc]
      _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hT_H_nn : 0 ≤ (T : ℝ) - (H : ℝ) := sub_nonneg.mpr (by exact_mod_cast hHT)
  rw [show 2 * (p : ℝ) * ((T : ℝ) - (H : ℝ)) * (Real.sqrt (L : ℝ) *
      (16 * (p : ℝ) * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ρ ^ L * ‖C‖ / (1 - ρ)) *
        Real.sqrt ((L : ℝ) * (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ) /
          ((H : ℝ) - (L : ℝ))))) =
    (32 * (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ‖C‖ / (1 - ρ))) *
      (((T : ℝ) - (H : ℝ)) * ρ ^ L) *
      (Real.sqrt (L : ℝ) * Real.sqrt ((L : ℝ) * (B * Bᵀ + SigmaW).lambdaMax *
        Real.log (16 / δ) / ((H : ℝ) - (L : ℝ)))) by ring]
  calc _ ≤ (32 * (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ‖C‖ / (1 - ρ))) * 1 *
        ((L : ℝ) * Real.sqrt ((B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ))) := by gcongr
    _ ≤ (32 * (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ‖C‖ / (1 - ρ))) *
          (C_L * ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2) *
            Real.sqrt ((B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ))) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hL_x2 (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by ring

private lemma regret_noise_term_le {p L H T : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) (hLH : L < H)
    (hHT : H ≤ T) (hT2 : 2 ≤ T) {C_L K_num δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hC_L : 0 < C_L)
    (hK_eq : K_num = (p : ℝ) ^ 2 * C_L * (2 * (Real.log (p : ℝ) + 1)) + (Real.log (4 / δ) + 1))
    (hL_ub : (L : ℝ) ≤ C_L * (1 + Real.log (T : ℝ)))
    (hHL_diff : (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (H : ℝ) - (L : ℝ)) :
    ((T : ℝ) - (H : ℝ)) * (Real.sqrt (L : ℝ) *
      Real.sqrt (((p : ℝ) ^ 2 * (L : ℝ) *
        Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) +
        Real.log (4 * (L : ℝ) / δ)) / ((H : ℝ) - (L : ℝ)))) ≤
      Real.sqrt C_L * Real.sqrt K_num *
        ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2) := by
  have hδ_pos : 0 < δ := hδ.1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT_ge1
  have hx_sq : 1 + Real.log (T : ℝ) ≤ (1 + Real.log (T : ℝ)) ^ 2 := by nlinarith
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL_le_T : (L : ℝ) ≤ (T : ℝ) := by exact_mod_cast hLH.le.trans hHT
  have hHL_le_T : (H : ℝ) - (L : ℝ) ≤ (T : ℝ) := by
    have : (H : ℝ) ≤ (T : ℝ) := by exact_mod_cast hHT
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hT_H_nn : 0 ≤ (T : ℝ) - (H : ℝ) := sub_nonneg.mpr (by exact_mod_cast hHT)
  have hT_H_le : (T : ℝ) - (H : ℝ) ≤ (T : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have hT23_ge1 : 1 ≤ (T : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hT_ge1 (by norm_num)
  have hHL1 : (1 : ℝ) ≤ (H : ℝ) - (L : ℝ) := hT23_ge1.trans hHL_diff
  have hprod1 : 1 ≤ (p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hL1r) hHL1
  have hlog_pos1 : 0 ≤ Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) :=
    Real.log_nonneg hprod1
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hlog4_nn : 0 ≤ Real.log (4 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ_pos]; linarith [hδ.2])
  have hK_nn : 0 ≤ K_num := by rw [hK_eq]; positivity
  have hnum_le : (p : ℝ) ^ 2 * (L : ℝ) *
        Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) +
        Real.log (4 * (L : ℝ) / δ) ≤ K_num * (1 + Real.log (T : ℝ)) ^ 2 := by
    have harg1 : (p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ)) ≤ ((p : ℝ) * (T : ℝ)) ^ 2 := by
      calc _ ≤ (p : ℝ) ^ 2 * (T : ℝ) * (T : ℝ) := by gcongr
        _ = _ := by ring
    have hlog1 : Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) ≤
        2 * (Real.log (p : ℝ) + 1) * (1 + Real.log (T : ℝ)) := by
      have h1 := Real.log_le_log (lt_of_lt_of_le zero_lt_one hprod1) harg1
      rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by positivity) hT_pos.ne'] at h1
      nlinarith
    have hlog2 : Real.log (4 * (L : ℝ) / δ) ≤ (Real.log (4 / δ) + 1) * (1 + Real.log (T : ℝ)) := by
      have h1 : Real.log (4 * (L : ℝ) / δ) ≤ Real.log ((4 / δ) * (T : ℝ)) :=
        Real.log_le_log (by positivity) (by rw [mul_div_right_comm]; gcongr)
      rw [Real.log_mul (by positivity) hT_pos.ne'] at h1; nlinarith
    have hK1 : (p : ℝ) ^ 2 * (L : ℝ) *
          Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) ≤
        (p : ℝ) ^ 2 * C_L * (2 * (Real.log (p : ℝ) + 1)) * (1 + Real.log (T : ℝ)) ^ 2 := calc
      _ = (p : ℝ) ^ 2 * ((L : ℝ) * Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ)))) := by
          ring
      _ ≤ (p : ℝ) ^ 2 * ((C_L * (1 + Real.log (T : ℝ))) *
            (2 * (Real.log (p : ℝ) + 1) * (1 + Real.log (T : ℝ)))) := mul_le_mul_of_nonneg_left
          (mul_le_mul hL_ub hlog1 hlog_pos1 (by positivity)) (by positivity)
      _ = _ := by ring
    rw [hK_eq]; nlinarith
  have hsqrt_num : Real.sqrt (((p : ℝ) ^ 2 * (L : ℝ) *
        Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) +
        Real.log (4 * (L : ℝ) / δ)) / ((H : ℝ) - (L : ℝ))) ≤
      Real.sqrt K_num * (1 + Real.log (T : ℝ)) / Real.sqrt ((T : ℝ) ^ ((2 : ℝ) / 3)) := by
    have hlog_pos2 : 0 ≤ Real.log (4 * (L : ℝ) / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ_pos]; nlinarith [hδ.2, hL1r])
    refine (Real.sqrt_le_sqrt
      (div_le_div₀ (by positivity) hnum_le (by positivity) hHL_diff)).trans_eq ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hK_nn, Real.sqrt_sq (by positivity)]
  have hsqrt_L : Real.sqrt (L : ℝ) ≤ Real.sqrt C_L * (1 + Real.log (T : ℝ)) := calc
    _ ≤ Real.sqrt (C_L * (1 + Real.log (T : ℝ))) := Real.sqrt_le_sqrt hL_ub
    _ = Real.sqrt C_L * Real.sqrt (1 + Real.log (T : ℝ)) := Real.sqrt_mul hC_L.le _
    _ ≤ Real.sqrt C_L * (1 + Real.log (T : ℝ)) := by
        gcongr; exact (Real.sqrt_le_sqrt hx_sq).trans_eq (Real.sqrt_sq (by positivity))
  have hratio_T : ((T : ℝ) - (H : ℝ)) / Real.sqrt ((T : ℝ) ^ ((2 : ℝ) / 3)) ≤
      (T : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show Real.sqrt ((T : ℝ) ^ ((2 : ℝ) / 3)) = (T : ℝ) ^ ((1 : ℝ) / 3) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; norm_num]
    refine (div_le_div_of_nonneg_right hT_H_le (by positivity)).trans_eq ?_
    conv_lhs => arg 1; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_sub hT_pos]; norm_num
  have h1 := mul_le_mul hsqrt_L hsqrt_num (Real.sqrt_nonneg _) (by positivity)
  calc ((T : ℝ) - (H : ℝ)) * _
      ≤ ((T : ℝ) - (H : ℝ)) * ((Real.sqrt C_L * (1 + Real.log (T : ℝ))) *
          (Real.sqrt K_num * (1 + Real.log (T : ℝ)) / Real.sqrt ((T : ℝ) ^ ((2 : ℝ) / 3)))) :=
        mul_le_mul_of_nonneg_left h1 hT_H_nn
    _ = (Real.sqrt C_L * Real.sqrt K_num * (1 + Real.log (T : ℝ)) ^ 2) *
          (((T : ℝ) - (H : ℝ)) / Real.sqrt ((T : ℝ) ^ ((2 : ℝ) / 3))) := by ring
    _ ≤ (Real.sqrt C_L * Real.sqrt K_num * (1 + Real.log (T : ℝ)) ^ 2) *
          (T : ℝ) ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_left hratio_T (by positivity)
    _ = _ := by ring

private lemma etc_asymptotic_regret_rhs_le {n p L H T : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hLH : L < H) (hHT : H ≤ T) (hT2 : 2 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (SigmaW : Matrix (Fin n) (Fin n) ℝ) (σz : ℝ≥0)
    (hSigmaW : SigmaW.PosSemidef) {ρ δ C_L C_H C_1 C_2 C_3A C_3B C_reg K_num Λ_inf : ℝ}
    (hρ : ρ ∈ Set.Ioo (realSpectralRadius A) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hC_L : 0 < C_L) (hC_H : 0 < C_H)
    (hK_eq : K_num = (p : ℝ) ^ 2 * C_L * (2 * (Real.log (p : ℝ) + 1)) + (Real.log (4 / δ) + 1))
    (hΛ_eq : Λ_inf = ‖C‖ * Real.sqrt SigmaW.lambdaMax * (1 + phiGelfand A ρ * ρ / (1 - ρ)))
    (hC1 : C_1 = (p : ℝ) * (max ‖B‖ ‖C‖) ^ 2 *
      ((1 + phiGelfand A ρ * ρ / (1 - ρ)) * C_H + (phiGelfand A ρ * ρ / (1 - ρ) ^ 2 + 1)))
    (hC2 : C_2 = 2 * (p : ℝ) * (max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ / (1 - ρ)))
    (hC3A : C_3A = 32 * (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ‖C‖ / (1 - ρ)) *
      C_L * Real.sqrt ((B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ)))
    (hC3B : C_3B = 8 * (p : ℝ) * ((σz : ℝ) + Real.sqrt (p : ℝ) * Λ_inf) *
      Real.sqrt C_L * Real.sqrt K_num)
    (hCreg : C_reg = 1 + C_1 + C_2 + C_3A + C_3B)
    (hL_ub : (L : ℝ) ≤ C_L * (1 + Real.log (T : ℝ)))
    (hH_ub : (H : ℝ) ≤ C_H * (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)))
    (hHL_diff : (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (H : ℝ) - (L : ℝ))
    (hTH_ρL : ((T : ℝ) - (H : ℝ)) * ρ ^ L ≤ 1) :
    (p : ℝ) * (max ‖B‖ ‖C‖) ^ 2 *
        ((1 + phiGelfand A ρ * ρ / (1 - ρ)) * (H : ℝ) +
          (phiGelfand A ρ * ρ / (1 - ρ) ^ 2 + 1)) +
      2 * (p : ℝ) * ((T : ℝ) - (H : ℝ)) *
        (Real.sqrt (L : ℝ) * sysIDErrorBound A B C SigmaW σz L H ρ δ +
          (max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ))) ≤
      C_reg * (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2 := by
  have hρ_pos : 0 < ρ := (realSpectralRadius_nonneg A).trans_lt hρ.1
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hφ_nn : 0 ≤ phiGelfand A ρ := (bddAbove_phiGelfand_set hρ.1).2
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT_ge1
  have hx_sq : 1 + Real.log (T : ℝ) ≤ (1 + Real.log (T : ℝ)) ^ 2 := by nlinarith
  have hT23_ge1 : 1 ≤ (T : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hT_ge1 (by norm_num)
  have hX_ge1 : 1 ≤ (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hT23_ge1 (by nlinarith)
  have hT_H_nn : 0 ≤ (T : ℝ) - (H : ℝ) := sub_nonneg.mpr (by exact_mod_cast hHT)
  have hterm1 : (p : ℝ) * (max ‖B‖ ‖C‖) ^ 2 *
        ((1 + phiGelfand A ρ * ρ / (1 - ρ)) * (H : ℝ) +
          (phiGelfand A ρ * ρ / (1 - ρ) ^ 2 + 1)) ≤
      C_1 * ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2) := by
    have hα_nn : 0 ≤ 1 + phiGelfand A ρ * ρ / (1 - ρ) := by positivity
    have hβ_nn : 0 ≤ phiGelfand A ρ * ρ / (1 - ρ) ^ 2 + 1 := by positivity
    have hH_x2 : (H : ℝ) ≤ C_H * ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2) :=
      hH_ub.trans (by rw [mul_assoc]; gcongr)
    have h1 : (1 + phiGelfand A ρ * ρ / (1 - ρ)) * (H : ℝ) +
          (phiGelfand A ρ * ρ / (1 - ρ) ^ 2 + 1) ≤
        ((1 + phiGelfand A ρ * ρ / (1 - ρ)) * C_H + (phiGelfand A ρ * ρ / (1 - ρ) ^ 2 + 1)) *
          ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2) := by
      have hβ_le := le_mul_of_one_le_right hβ_nn hX_ge1
      nlinarith [mul_le_mul_of_nonneg_left hH_x2 hα_nn]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by rw [hC1]; ring)
  have hterm2 : 2 * (p : ℝ) * ((T : ℝ) - (H : ℝ)) *
        ((max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ))) ≤
      C_2 * ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2) := calc
    _ = C_2 * (((T : ℝ) - (H : ℝ)) * ρ ^ L) := by rw [hC2]; ring
    _ ≤ C_2 * 1 := mul_le_mul_of_nonneg_left hTH_ρL (by rw [hC2]; positivity)
    _ ≤ C_2 * ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hX_ge1 (by rw [hC2]; positivity)
  have hterm3A : _ ≤ C_3A * ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2) :=
    (regret_trunc_term_le hHT hT2 A B C SigmaW hSigmaW hρ.2 hδ hC_L hφ_nn hL_ub hHL_diff
      hTH_ρL).trans_eq (by rw [hC3A]; ring)
  have hterm3B : 2 * (p : ℝ) * ((T : ℝ) - (H : ℝ)) * (Real.sqrt (L : ℝ) *
        (4 * ((σz : ℝ) + Real.sqrt (p : ℝ) * noiseSpectralSum A C SigmaW L) *
          Real.sqrt (((p : ℝ) ^ 2 * (L : ℝ) *
            Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) +
            Real.log (4 * (L : ℝ) / δ)) / ((H : ℝ) - (L : ℝ))))) ≤
      C_3B * ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2) := by
    have hΛ := noiseSpectralSum_le hp A C hSigmaW hρ L
    have hnoise : (σz : ℝ) + Real.sqrt (p : ℝ) * noiseSpectralSum A C SigmaW L ≤
        (σz : ℝ) + Real.sqrt (p : ℝ) * Λ_inf := by rw [hΛ_eq]; gcongr
    have hmid := regret_noise_term_le hp hL hLH hHT hT2 hδ hC_L hK_eq hL_ub hHL_diff
    have hmid_nn : 0 ≤ ((T : ℝ) - (H : ℝ)) * (Real.sqrt (L : ℝ) *
        Real.sqrt (((p : ℝ) ^ 2 * (L : ℝ) *
          Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) +
          Real.log (4 * (L : ℝ) / δ)) / ((H : ℝ) - (L : ℝ)))) :=
      mul_nonneg hT_H_nn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hΛ_nn : 0 ≤ Λ_inf := by rw [hΛ_eq]; positivity
    calc _ = (8 * (p : ℝ) * ((σz : ℝ) + Real.sqrt (p : ℝ) * noiseSpectralSum A C SigmaW L)) *
          (((T : ℝ) - (H : ℝ)) * (Real.sqrt (L : ℝ) *
            Real.sqrt (((p : ℝ) ^ 2 * (L : ℝ) *
              Real.log ((p : ℝ) ^ 2 * (L : ℝ) * ((H : ℝ) - (L : ℝ))) +
              Real.log (4 * (L : ℝ) / δ)) / ((H : ℝ) - (L : ℝ))))) := by ring
      _ ≤ (8 * (p : ℝ) * ((σz : ℝ) + Real.sqrt (p : ℝ) * Λ_inf)) *
            (Real.sqrt C_L * Real.sqrt K_num *
              ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnoise (by positivity)) hmid hmid_nn (by positivity)
      _ = C_3B * ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2) := by rw [hC3B]; ring
  have hcomb : C_1 + C_2 + C_3A + C_3B ≤ C_reg := by linarith
  rw [sysIDErrorBound_def, regret_rhs_split]
  calc _ ≤ (C_1 + C_2 + C_3A + C_3B) * ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2) :=
        (add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3A) hterm3B).trans_eq (by ring)
    _ ≤ C_reg * ((T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hcomb (by positivity)
    _ = _ := by ring

/-- Theorem 3: for any Schur-stable system `(A, B, C)` with PSD
process covariance proxy `SigmaW`, reward noise `σz`, and confidence level `1 - δ`, there exist
explicit schedules `L(T) = Θ(log T)` and `H(T) = Θ(T^{2/3})` such that for all large `T ≥ T₀`,
any `IsSysIdTrajectory` achieves `openLoopRegret ≤ C_reg T^{2/3} (1 + log T)^2` with probability
at least `1 - δ`. -/
theorem etc_asymptotic_regret_Otilde_T_two_thirds.{u} {n p : ℕ} (hp : 1 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (SigmaW : Matrix (Fin n) (Fin n) ℝ) (σz : ℝ≥0)
    (hA : A.IsSchurStable) (hSigmaW : SigmaW.PosSemidef)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (H L : ℕ → ℕ) (c_L C_L C_H C_reg : ℝ) (T₀ : ℕ),
      0 < c_L ∧ 0 < C_L ∧ 0 < C_H ∧ 0 < C_reg ∧ 2 ≤ T₀ ∧
      (∀ T ≥ T₀, 1 ≤ L T ∧ c_L * Real.log (T : ℝ) ≤ (L T : ℝ) ∧
        (L T : ℝ) ≤ C_L * (1 + Real.log (T : ℝ)) ∧
        (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (H T : ℝ) ∧
        (H T : ℝ) ≤ C_H * (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ∧
        L T < H T ∧ H T ≤ T ∧
        peSampleComplexity p (L T) 9 (δ / 4) ≤ (H T : ℝ) - (L T : ℝ)) ∧
      ∀ T ≥ T₀, ∀ {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω]
        {μ : Measure Ω} [IsProbabilityMeasure μ]
        {u : ℕ → Ω → Fin p → ℝ} {w : ℕ → Ω → Fin n → ℝ} {z : ℕ → Ω → ℝ},
        IsSysIdTrajectory A SigmaW σz (H T) u w z μ →
        ∀ {uStar : Fin (T + 1) × Fin p → ℝ}, uStar ∈ hypercubeSet (Fin (T + 1) × Fin p) →
        1 - δ ≤ μ.real {ω |
          let Ghat := leastSquaresEst (L T) (H T) (fun s ↦ u s ω)
            (fun t ↦ banditReward A B C 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) t)
          ∀ uPi ∈ vertexSet (Fin (T - H T) × Fin p),
            (∀ v ∈ vertexSet (Fin (T - H T) × Fin p),
              (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (T - H T)) v ≤
                (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (T - H T)) uPi) →
            openLoopRegret A B C T (H T) uStar uPi ≤
              C_reg * (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2} := by
  let ρ : ℝ := (realSpectralRadius A + 1) / 2
  have hρ_sr : realSpectralRadius A < 1 := (isSchurStable_iff_realSpectralRadius_lt_one A).mp hA
  have hρ_mem : ρ ∈ Set.Ioo (realSpectralRadius A) 1 :=
    ⟨by dsimp only [ρ]; linarith, by dsimp only [ρ]; linarith⟩
  have hρ_pos : 0 < ρ := (realSpectralRadius_nonneg A).trans_lt hρ_mem.1
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_mem.2
  have hlogρ_pos : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ_pos hρ_mem.2)
  have hφ_nn : 0 ≤ phiGelfand A ρ := (bddAbove_phiGelfand_set hρ_mem.1).2
  obtain ⟨c_L, hc_L⟩ : ∃ c_L, c_L = 1 / (-Real.log ρ) := ⟨_, rfl⟩
  obtain ⟨C_L, hC_L⟩ : ∃ C_L, C_L = 2 + c_L := ⟨_, rfl⟩
  obtain ⟨C_H, hC_H⟩ : ∃ C_H, C_H = 2 + C_L := ⟨_, rfl⟩
  have hc_L_pos : 0 < c_L := by rw [hc_L]; positivity
  have hC_L_pos : 0 < C_L := by rw [hC_L]; linarith
  have hC_H_pos : 0 < C_H := by rw [hC_H]; linarith
  obtain ⟨Λ_inf, hΛ⟩ : ∃ Λ_inf,
      Λ_inf = ‖C‖ * Real.sqrt SigmaW.lambdaMax * (1 + phiGelfand A ρ * ρ / (1 - ρ)) := ⟨_, rfl⟩
  obtain ⟨M_sc, hM⟩ : ∃ M_sc,
      M_sc = 576 * C_L * (Real.log (8 / δ) + C_L + 16 * (p : ℝ) ^ 4 * C_L ^ 2) := ⟨_, rfl⟩
  obtain ⟨K_num, hK⟩ : ∃ K_num,
      K_num = (p : ℝ) ^ 2 * C_L * (2 * (Real.log (p : ℝ) + 1)) + (Real.log (4 / δ) + 1) :=
    ⟨_, rfl⟩
  obtain ⟨C_1, hC1⟩ : ∃ C_1, C_1 = (p : ℝ) * (max ‖B‖ ‖C‖) ^ 2 *
      ((1 + phiGelfand A ρ * ρ / (1 - ρ)) * C_H + (phiGelfand A ρ * ρ / (1 - ρ) ^ 2 + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨C_2, hC2⟩ : ∃ C_2,
      C_2 = 2 * (p : ℝ) * (max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ / (1 - ρ)) := ⟨_, rfl⟩
  obtain ⟨C_3A, hC3A⟩ : ∃ C_3A, C_3A = 32 * (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) *
      (phiGelfand A ρ * ‖C‖ / (1 - ρ)) * C_L *
      Real.sqrt ((B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ)) := ⟨_, rfl⟩
  obtain ⟨C_3B, hC3B⟩ : ∃ C_3B, C_3B = 8 * (p : ℝ) * ((σz : ℝ) + Real.sqrt (p : ℝ) * Λ_inf) *
      Real.sqrt C_L * Real.sqrt K_num := ⟨_, rfl⟩
  obtain ⟨C_reg, hCreg⟩ : ∃ C_reg, C_reg = 1 + C_1 + C_2 + C_3A + C_3B := ⟨_, rfl⟩
  let T₀ : ℕ := max 2 (max (Nat.ceil ((13 * C_H) ^ 4)) (Nat.ceil ((2197 * M_sc) ^ 4)))
  have hC_reg_pos : 0 < C_reg := by
    have h1 : 0 ≤ C_1 := by rw [hC1]; positivity
    have h2 : 0 ≤ C_2 := by rw [hC2]; positivity
    have h3 : 0 ≤ C_3A := by rw [hC3A]; positivity
    have h4 : 0 ≤ C_3B := by
      rw [hC3B]
      have : 0 ≤ Λ_inf := by rw [hΛ]; positivity
      positivity
    linarith
  have hsched_full : ∀ T ≥ T₀, 1 ≤ regScheduleL ρ T ∧
      c_L * Real.log (T : ℝ) ≤ (regScheduleL ρ T : ℝ) ∧
      (regScheduleL ρ T : ℝ) ≤ C_L * (1 + Real.log (T : ℝ)) ∧
      (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (regScheduleH ρ T : ℝ) ∧
      (regScheduleH ρ T : ℝ) ≤ C_H * (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ∧
      regScheduleL ρ T < regScheduleH ρ T ∧ regScheduleH ρ T ≤ T ∧
      peSampleComplexity p (regScheduleL ρ T) 9 (δ / 4) ≤
        (regScheduleH ρ T : ℝ) - (regScheduleL ρ T : ℝ) := fun T hT0 ↦ by
    have hT2 : 2 ≤ T := (le_max_left 2 _).trans hT0
    obtain ⟨hL1, hL_lb, hL_ub, hH_lb, hH_ub, hHL_lt, _, hHL_diff⟩ :=
      regSchedule_basic hρ_pos hρ_mem.2 hT2
    rw [← hc_L] at hL_lb hL_ub hH_ub
    rw [← hC_L] at hL_ub hH_ub
    rw [← hC_H] at hH_ub
    have h1 : ((13 * C_H) ^ 4 : ℝ) ≤ (T : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_left _ _).trans ((le_max_right 2 _).trans hT0))
    have h2 : ((2197 * M_sc) ^ 4 : ℝ) ≤ (T : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans ((le_max_right 2 _).trans hT0))
    obtain ⟨hHT_le, hsc_le⟩ := regSchedule_pe_and_H_le hp hL1 hT2 hδ hC_L_pos hC_H_pos hM
      hL_ub hH_ub hHL_diff h1 h2
    exact ⟨hL1, hL_lb, hL_ub, hH_lb, hH_ub, hHL_lt, hHT_le, hsc_le⟩
  refine ⟨regScheduleH ρ, regScheduleL ρ, c_L, C_L, C_H, C_reg, T₀,
    hc_L_pos, hC_L_pos, hC_H_pos, hC_reg_pos, le_max_left 2 _, hsched_full, ?_⟩
  intro T hT0 Ω _ _ μ _ u w z hSys uStar huStar
  have hT2 : 2 ≤ T := (le_max_left 2 _).trans hT0
  obtain ⟨hL1, _, hL_ub, _, hH_ub, hHL_lt, hHT_le, hsc_le⟩ := hsched_full T hT0
  obtain ⟨_, _, _, _, _, _, hρL_le, hHL_diff⟩ := regSchedule_basic hρ_pos hρ_mem.2 hT2
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hT_H_le : (T : ℝ) - (regScheduleH ρ T : ℝ) ≤ (T : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (regScheduleH ρ T)]
  have hTH_ρL : ((T : ℝ) - (regScheduleH ρ T : ℝ)) * ρ ^ regScheduleL ρ T ≤ 1 := calc
    _ ≤ (T : ℝ) * (1 / (T : ℝ)) := mul_le_mul hT_H_le
        (hρL_le.trans (one_div_le_one_div_of_le hT_pos (by linarith)))
        (pow_nonneg hρ_pos.le _) hT_pos.le
    _ = 1 := mul_one_div_cancel hT_pos.ne'
  have hfs := etc_finite_sample_regret_bound hp hL1 hHT_le B C hSys hρ_mem hδ hsc_le huStar
  refine hfs.trans (measureReal_mono (fun ω hω uPi huPi huPi_max ↦ (hω uPi huPi huPi_max).trans
    (etc_asymptotic_regret_rhs_le hp hL1 hHL_lt hHT_le hT2 A B C SigmaW σz hSigmaW hρ_mem hδ
      hC_L_pos hC_H_pos hK hΛ hC1 hC2 hC3A hC3B hCreg hL_ub hH_ub hHL_diff hTH_ρL))
    (measure_ne_top μ _))

/-- Non-vacuity witness instantiating `etc_asymptotic_regret_Otilde_T_two_thirds` on the concrete
`3 × 3` Schur-stable benchmark system `(benchmarkA, benchmarkB, benchmarkC, benchmarkSigmaW,
benchmarkSigmaZ)` with an explicit `StandardBorelSpace` trajectory space, nonempty optimal open-loop
sequence `uStar`, and inhabited commit-phase vertex maximizers `uPi`. -/
theorem etc_asymptotic_regret_benchmark_witness {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (H L : ℕ → ℕ) (C_reg : ℝ) (T₀ : ℕ), 0 < C_reg ∧ 2 ≤ T₀ ∧
      ∀ T ≥ T₀, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
        (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (u : ℕ → Ω → Fin 2 → ℝ) (w : ℕ → Ω → Fin 3 → ℝ) (z : ℕ → Ω → ℝ)
        (uStar : Fin (T + 1) × Fin 2 → ℝ),
        IsSysIdTrajectory benchmarkA benchmarkSigmaW benchmarkSigmaZ (H T) u w z μ ∧
        uStar ∈ hypercubeSet (Fin (T + 1) × Fin 2) ∧
        IsMaxOn (fun v ↦ (1 / 2 : ℝ) *
          quadForm (symmToeplitzS benchmarkA benchmarkB benchmarkC (T + 1)) v)
          (hypercubeSet (Fin (T + 1) × Fin 2)) uStar ∧
        L T < H T ∧ H T ≤ T ∧
        1 - δ ≤ μ.real {ω |
          let Ghat := leastSquaresEst (L T) (H T) (fun s ↦ u s ω)
            (fun t ↦ banditReward benchmarkA benchmarkB benchmarkC 0
              (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) t)
          (∃ uPi ∈ vertexSet (Fin (T - H T) × Fin 2),
            ∀ v ∈ vertexSet (Fin (T - H T) × Fin 2),
              (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (T - H T)) v ≤
                (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (T - H T)) uPi) ∧
          (∀ uPi ∈ vertexSet (Fin (T - H T) × Fin 2),
            (∀ v ∈ vertexSet (Fin (T - H T) × Fin 2),
              (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (T - H T)) v ≤
                (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat (T - H T)) uPi) →
            openLoopRegret benchmarkA benchmarkB benchmarkC T (H T) uStar uPi ≤
              C_reg * (T : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (T : ℝ)) ^ 2)} := by
  have hBenchSigmaW : benchmarkSigmaW.PosSemidef := by
    rw [benchmarkSigmaW_def]; exact Matrix.PosSemidef.one.smul (by positivity)
  obtain ⟨H, L, _, _, _, C_reg, T₀, _, _, _, hC_reg, hT₀, hsched, hreg⟩ :=
    etc_asymptotic_regret_Otilde_T_two_thirds.{0} (by norm_num)
      benchmarkA benchmarkB benchmarkC benchmarkSigmaW benchmarkSigmaZ
      benchmarkA_isSchurStable hBenchSigmaW hδ
  refine ⟨H, L, C_reg, T₀, hC_reg, hT₀, fun T hT ↦ ?_⟩
  obtain ⟨Ω, mΩ, hSB, μ, hProb, u, w, z, hSys⟩ := exists_benchmark_sysIdTrajectory (H T)
  obtain ⟨uStar, huStar_mem, huStar_max⟩ :=
    exists_isMaxOn_openLoop_hypercubeSet benchmarkA benchmarkB benchmarkC T
  obtain ⟨_, _, _, _, _, hLH, hHT, _⟩ := hsched T hT
  refine ⟨Ω, mΩ, hSB, μ, hProb, u, w, z, uStar, hSys, huStar_mem, huStar_max, hLH, hHT, ?_⟩
  refine (hreg T hT hSys huStar_mem).trans (measureReal_mono (fun ω hω ↦ ⟨?_, hω⟩)
    (measure_ne_top μ _))
  let Ghat := leastSquaresEst (L T) (H T) (fun s ↦ u s ω)
    (fun t ↦ banditReward benchmarkA benchmarkB benchmarkC 0
      (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) t)
  obtain ⟨uPi, huPi, huPi_max⟩ := exists_mem_vertexSet_isMaxOn_hypercubeSet
    (isSymm_estSymmToeplitzS Ghat (T - H T)) fun _ ↦ by simp
  exact ⟨uPi, huPi, fun v hv ↦ by linarith [huPi_max v (vertexSet_subset_hypercubeSet _ hv)]⟩

end Papers.arxiv_2510_16208
