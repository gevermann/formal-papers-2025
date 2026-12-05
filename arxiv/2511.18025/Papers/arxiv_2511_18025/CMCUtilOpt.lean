module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Luo, Meng Zhang, Jin Xu, Junting
   Chen, Jianwei Huang, "Correlated-Sequence Differential Privacy", arXiv:2511.18025 (v1),
   https://arxiv.org/abs/2511.18025, DOI: https://doi.org/10.1109/ICCCN65249.2025.11133721.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.TotalVariationAmplification
public import Papers.arxiv_2511_18025.Preliminaries
public import Papers.arxiv_2511_18025.CSDP
public import Papers.arxiv_2511_18025.CSDPGeneralization
public import Papers.arxiv_2511_18025.KSensitivity
public import Papers.arxiv_2511_18025.CorrelationDegree
public import Papers.arxiv_2511_18025.LooseBound
public import Papers.arxiv_2511_18025.CouplingMarkovChain
public import Papers.arxiv_2511_18025.CMCTrajectory

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# CMC Privacy Leakage, Utility MSE Decomposition, and Optimization Problem P1

This module formalizes Section VI (`subsec:cmc-leakage` through Optimization Problem P1) and
Section VII.A (`mean` query sensitivity $d(2) = 2$) of Luo, Zhang, Xu, Chen, and Huang,
*Correlated-Sequence Differential Privacy* (`arXiv:2511.18025v1`), under standard Lean axioms,
building on the genuine multivariate Markovian CMC trajectory law `IsCMCTrajectoryLaw`, bounded
off-diagonal coupling family `cmcBoundedFamily`, and CMC leakage coefficient `cmcLeakageCoeff`
from `Papers.arxiv_2511_18025.CMCTrajectory`:

1. **Proposition 2 (`prop:cmc-leakage`, eq. (841)) — Repaired CMC bound, non-vacuity witness, &
   ergodic counterexample**:
   `franMechanism_cmc_csdpAt` proves the sharp repaired CMC leakage guarantee
   $\ln(1 + \Phi(\lambda, \boldsymbol{A}_t)(e^{d_\le(k)\varepsilon_C} - 1))$, with upper bounds
   `franMechanism_cmc_csdpAt_exp_sub_one` and `franMechanism_cmc_csdpAt_le_budget`;
   `franMechanism_cmc_csdpAt_witness` certifies non-vacuity in both the uncoupled ($k = 1$,
   $\Phi(0, \mathbf{1}) = 2/5$) and coupled ($k = 2$, $20/29 \le \Phi(1, \mathbf{1}) \le 40/49$)
   regimes; and `proposition2_cmc_counterexample` refutes the literal CMC formula
   $d(k)\,\Phi(\lambda, \boldsymbol{A}_t)\,\varepsilon_C$ using the genuine Markovian trajectory
   law of the strictly positive, irreducible Section VII.A chain `twoUserBinaryCMC (1/2)` on
   `xorQueryFin2`.
2. **MSE utility function and bias-variance decomposition (Section VI.C, eq. (858))**:
   `franStalenessBias`, `franMSE`, exact decomposition `franMSE_eq_bias_add_variance`,
   strict monotonicity in $\varepsilon_C$ (`franMSE_strictAnti_epsC`), and zero-AoI identity
   `franMSE_zero_aoi`.
3. **Optimization Problem P1 (Section VI.D, eqs. (877)–(879))**:
   `ProblemP1Feasible`, `problemP1Obj`, `problemP1OptVal`, exact feasibility characterization
   `problemP1Feasible_iff_exists_bias_lt` via the closed-form noise budget
   $\varepsilon_C = \Delta \sqrt{2d / (\bar{l} - B)}$, nonnegativity `problemP1OptVal_nonneg`,
   upper bound `problemP1OptVal_le_of_feasible`, and AoI/coupling-sensitive witness
   `problemP1_witness`.
4. **Section VII.A two-user binary `mean` sensitivity**:
   `twoUserBinaryMean_kSensitivity` proving $d(2) = d_\le(2) = 2$ for `meanQuery 2`.
-/

public section

namespace Papers.arxiv_2511_18025

open MeasureTheory ProbabilityTheory InformationTheory
open PaperLib.InformationTheory
open scoped BigOperators ENNReal Matrix

/-! ### 1. Proposition 2 (`prop:cmc-leakage`): Repaired CMC bound & ergodic counterexample -/

section Proposition2

/-- **Repaired Proposition 2 (`prop:cmc-leakage`)**: under correlation degree `k` on the genuine
Markovian CMC family `cmcBoundedFamily P T lam`, `0 < exactSliceSensitivity 1 f ≤ Δ`, and
`0 < ε_C`, FRAN satisfies
$(\ln(1 + \Phi(\lambda, \boldsymbol{A}_t)(e^{d_\le(k)\varepsilon_C} - 1)),
\mathbf{\Lambda}(\lambda))$-CSDP at time slot `t`. -/
theorem franMechanism_cmc_csdpAt {s m T d : ℕ} (P : CMCTransitionBlocks s m)
    (f : (Fin s → Fin m) → (Fin d → ℝ))
    {Δ ε_C : ℝ} (hs1 : 0 < exactSliceSensitivity 1 f) (hΔ : exactSliceSensitivity 1 f ≤ Δ)
    (hε : 0 < ε_C) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (k : ℕ) (nbr : Fin s → Finset (Fin s)) (lam : ℝ)
    (hDeg : HasCorrelationDegree (cmcBoundedFamily P T lam) t A hA k nbr) :
    IsCSDPAt t (franMechanism f Δ ε_C t A hA)
      (Real.log (1 + cmcLeakageCoeff P T t A hA nbr lam *
        (Real.exp (monotoneKSensitivity k f * ε_C) - 1)))
      (cmcBoundedFamily P T lam) :=
  franMechanism_loose_csdpAt f hs1 hΔ hε t A hA k nbr
    (cmcBoundedFamily P T lam) hDeg (cmcLeakageCoeff_apply P T t A hA nbr lam).symm.le

/-- Exponential-difference upper bound for Repaired Proposition 2: since $\ln(1 + x) \le x$ for
$x \ge 0$, FRAN also satisfies $(\Phi(\lambda, \boldsymbol{A}_t)(e^{d_\le(k)\varepsilon_C} - 1),
\mathbf{\Lambda}(\lambda))$-CSDP at time slot `t`. -/
theorem franMechanism_cmc_csdpAt_exp_sub_one {s m T d : ℕ} (P : CMCTransitionBlocks s m)
    (f : (Fin s → Fin m) → (Fin d → ℝ))
    {Δ ε_C : ℝ} (hs1 : 0 < exactSliceSensitivity 1 f) (hΔ : exactSliceSensitivity 1 f ≤ Δ)
    (hε : 0 < ε_C) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (k : ℕ) (nbr : Fin s → Finset (Fin s)) (lam : ℝ)
    (hDeg : HasCorrelationDegree (cmcBoundedFamily P T lam) t A hA k nbr) :
    IsCSDPAt t (franMechanism f Δ ε_C t A hA)
      (cmcLeakageCoeff P T t A hA nbr lam *
        (Real.exp (monotoneKSensitivity k f * ε_C) - 1))
      (cmcBoundedFamily P T lam) := by
  have hΦ := cmcLeakageCoeff_nonneg P T t A hA nbr lam
  have hexp : 0 ≤ Real.exp (monotoneKSensitivity k f * ε_C) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (monotoneKSensitivity_nonneg k f) hε.le))
  have hx : 0 ≤ cmcLeakageCoeff P T t A hA nbr lam *
      (Real.exp (monotoneKSensitivity k f * ε_C) - 1) := mul_nonneg hΦ hexp
  have hlog : Real.log (1 + cmcLeakageCoeff P T t A hA nbr lam *
      (Real.exp (monotoneKSensitivity k f * ε_C) - 1)) ≤
      cmcLeakageCoeff P T t A hA nbr lam *
        (Real.exp (monotoneKSensitivity k f * ε_C) - 1) := by
    have h1 := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hx)
    linarith
  exact (franMechanism_cmc_csdpAt P f hs1 hΔ hε t A hA k nbr lam hDeg).mono hlog

/-- Worst-case linear upper bound for Repaired Proposition 2: since $\Phi(\lambda,
\boldsymbol{A}_t) \le 1$, FRAN also satisfies $(d_\le(k)\,\varepsilon_C,
\mathbf{\Lambda}(\lambda))$-CSDP at time slot `t`. -/
theorem franMechanism_cmc_csdpAt_le_budget {s m T d : ℕ} (P : CMCTransitionBlocks s m)
    (f : (Fin s → Fin m) → (Fin d → ℝ))
    {Δ ε_C : ℝ} (hs1 : 0 < exactSliceSensitivity 1 f) (hΔ : exactSliceSensitivity 1 f ≤ Δ)
    (hε : 0 < ε_C) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (k : ℕ) (nbr : Fin s → Finset (Fin s)) (lam : ℝ)
    (hDeg : HasCorrelationDegree (cmcBoundedFamily P T lam) t A hA k nbr) :
    IsCSDPAt t (franMechanism f Δ ε_C t A hA)
      (monotoneKSensitivity k f * ε_C)
      (cmcBoundedFamily P T lam) := by
  have hle := log_one_add_mul_exp_sub_one_le
    (cmcLeakageCoeff_nonneg P T t A hA nbr lam)
    (cmcLeakageCoeff_le_one P T t A hA nbr lam)
    (mul_nonneg (monotoneKSensitivity_nonneg k f) hε.le)
  exact (franMechanism_cmc_csdpAt P f hs1 hΔ hε t A hA k nbr lam hDeg).mono hle

/-- Two-bit XOR query on `Fin 2 → Fin 2`, transporting `xorQuery` along `Fin 2 ≃ Bool`. -/
def xorQueryFin2 (x : Fin 2 → Fin 2) (_ : Fin 1) : ℝ :=
  if xor (decide (x 0 = 1)) (decide (x 1 = 1)) then 1 else 0

/-- Evaluation formula for `xorQueryFin2`. -/
lemma xorQueryFin2_apply (x : Fin 2 → Fin 2) (j : Fin 1) :
    xorQueryFin2 x j = if xor (decide (x 0 = 1)) (decide (x 1 = 1)) then 1 else 0 := by rfl

private lemma xorQueryFin2_sensitivities :
    exactSliceSensitivity 1 xorQueryFin2 = 1 ∧
    kSensitivity 2 xorQueryFin2 = 0 ∧
    monotoneKSensitivity 2 xorQueryFin2 = 1 ∧
    monotoneKSensitivity 1 xorQueryFin2 = 1 := by
  have hBdd1 : BddAbove {r : ℝ | ∃ x x' : Fin 2 → Fin 2,
      hammingDist x x' = 1 ∧ r = l1DistVec (xorQueryFin2 x) (xorQueryFin2 x')} :=
    (Set.finite_range fun p : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) ↦
      l1DistVec (xorQueryFin2 p.1) (xorQueryFin2 p.2)).bddAbove.mono
      (by rintro r ⟨x, x', _, rfl⟩; exact ⟨(x, x'), rfl⟩)
  have hBddLe2 : BddAbove {r : ℝ | ∃ x x' : Fin 2 → Fin 2,
      hammingDist x x' ≤ 2 ∧ r = l1DistVec (xorQueryFin2 x) (xorQueryFin2 x')} :=
    (Set.finite_range fun p : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) ↦
      l1DistVec (xorQueryFin2 p.1) (xorQueryFin2 p.2)).bddAbove.mono
      (by rintro r ⟨x, x', _, rfl⟩; exact ⟨(x, x'), rfl⟩)
  have hs1 : exactSliceSensitivity 1 xorQueryFin2 = 1 := by
    rw [exactSliceSensitivity_apply]
    refine le_antisymm (Real.sSup_le ?_ zero_le_one) ?_
    · rintro r ⟨x, x', _, rfl⟩
      rw [l1DistVec_apply, Fin.sum_univ_one, xorQueryFin2_apply, xorQueryFin2_apply]
      split_ifs <;> norm_num
    · refine le_csSup hBdd1 ⟨fun _ ↦ 0, fun i ↦ if i = 0 then 1 else 0, by decide, ?_⟩
      rw [l1DistVec_apply, Fin.sum_univ_one, xorQueryFin2_apply, xorQueryFin2_apply]
      norm_num
  have hs2 : exactSliceSensitivity 2 xorQueryFin2 = 0 := by
    refine le_antisymm ?_ (exactSliceSensitivity_nonneg 2 xorQueryFin2)
    rw [exactSliceSensitivity_apply]
    refine Real.sSup_le ?_ le_rfl
    rintro r ⟨x, x', hx, rfl⟩
    have huniv : (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ x' i) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [hammingDist, Finset.card_fin] using hx)
    have hne : ∀ i : Fin 2, x i ≠ x' i := fun i ↦ by
      have hi : i ∈ Finset.univ.filter fun j : Fin 2 ↦ x j ≠ x' j := by
        rw [huniv]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have hbool : ∀ a b c d : Fin 2, a ≠ c → b ≠ d →
        xor (decide (a = 1)) (decide (b = 1)) = xor (decide (c = 1)) (decide (d = 1)) := by
      decide
    rw [l1DistVec_apply, Fin.sum_univ_one, xorQueryFin2_apply, xorQueryFin2_apply,
      hbool (x 0) (x 1) (x' 0) (x' 1) (hne 0) (hne 1), sub_self, abs_zero]
  have hbs2 : boundedSliceSensitivity 2 xorQueryFin2 = 1 := by
    rw [boundedSliceSensitivity_apply]
    refine le_antisymm (Real.sSup_le ?_ zero_le_one) ?_
    · rintro r ⟨x, x', _, rfl⟩
      rw [l1DistVec_apply, Fin.sum_univ_one, xorQueryFin2_apply, xorQueryFin2_apply]
      split_ifs <;> norm_num
    · refine le_csSup hBddLe2 ⟨fun _ ↦ 0, fun i ↦ if i = 0 then 1 else 0, by decide, ?_⟩
      rw [l1DistVec_apply, Fin.sum_univ_one, xorQueryFin2_apply, xorQueryFin2_apply]
      norm_num
  refine ⟨hs1, ?_, ?_, ?_⟩
  · rw [kSensitivity_apply, hs2, hs1]; norm_num
  · rw [monotoneKSensitivity_apply, hbs2, hs1]; norm_num
  · rw [monotoneKSensitivity_apply, boundedSliceSensitivity_one_eq_exactSliceSensitivity_one, hs1]
    norm_num

/-- Non-degenerate joint witness for Repaired Proposition 2 (`franMechanism_cmc_csdpAt`) on
`twoUserBinaryTransitionBlocks`: certifies non-vacuity and strict aged privacy improvement
(`Real.log (1 + Φ * (exp ε_C - 1)) < ε_C`) in both the uncoupled singleton regime
(`lam = 0`, `k = 1`, `nbr i = {i}`, $\Phi = 2/5$) and the coupled full-neighbourhood regime
(`lam = 1`, `k = 2`, `nbr i = univ`, $20/29 \le \Phi \le 40/49$). -/
theorem franMechanism_cmc_csdpAt_witness {ε_C : ℝ} (hε : 0 < ε_C) :
    let A : Fin 2 → ℕ := fun _ ↦ 1
    let hA : ∀ i : Fin 2, A i ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
    let nbr₁ : Fin 2 → Finset (Fin 2) := fun i ↦ {i}
    let nbr₂ : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
    HasCorrelationDegree (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 0) 1 A hA 1 nbr₁ ∧
    cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr₁ 0 = 2 / 5 ∧
    IsCSDPAt 1 (franMechanism xorQueryFin2 1 ε_C 1 A hA)
      (Real.log (1 + (2 / 5 : ℝ) * (Real.exp ε_C - 1)))
      (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 0) ∧
    Real.log (1 + (2 / 5 : ℝ) * (Real.exp ε_C - 1)) < ε_C ∧
    HasCorrelationDegree (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 1) 1 A hA 2 nbr₂ ∧
    20 / 29 ≤ cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr₂ 1 ∧
    cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr₂ 1 ≤ 40 / 49 ∧
    IsCSDPAt 1 (franMechanism xorQueryFin2 1 ε_C 1 A hA)
      (Real.log (1 + cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr₂ 1 *
        (Real.exp ε_C - 1)))
      (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 1) ∧
    Real.log (1 + cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr₂ 1 *
      (Real.exp ε_C - 1)) < ε_C := by
  dsimp only
  let A : Fin 2 → ℕ := fun _ ↦ 1
  have hA : ∀ i : Fin 2, A i ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
  let nbr₁ : Fin 2 → Finset (Fin 2) := fun i ↦ {i}
  let nbr₂ : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  obtain ⟨hs1, _, hmk2, hmk1⟩ := xorQueryFin2_sensitivities
  have hDeg1 : HasCorrelationDegree (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 0)
      1 A hA 1 nbr₁ :=
    hasCorrelationDegree_cmcBoundedFamily_zero twoUserBinaryTransitionBlocks 1 A hA
  have hPhi1 : cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr₁ 0 = 2 / 5 :=
    cmcLeakageCoeff_twoUserBinary_zero_singleton
  have hCSDP1 : IsCSDPAt 1 (franMechanism xorQueryFin2 1 ε_C 1 A hA)
      (Real.log (1 + (2 / 5 : ℝ) * (Real.exp ε_C - 1)))
      (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 0) := by
    have h := franMechanism_cmc_csdpAt twoUserBinaryTransitionBlocks xorQueryFin2
      (hs1 := by rw [hs1]; exact zero_lt_one) (hΔ := hs1.le) hε 1 A hA 1 nbr₁ 0 hDeg1
    rwa [hPhi1, hmk1, one_mul] at h
  have hLt1 : Real.log (1 + (2 / 5 : ℝ) * (Real.exp ε_C - 1)) < ε_C :=
    log_one_add_mul_exp_sub_one_lt (by norm_num) (by norm_num) hε
  have hDeg2 : HasCorrelationDegree (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 1)
      1 A hA 2 nbr₂ :=
    hasCorrelationDegree_univ (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 1) 1 A hA
  have hPhi2_lo : 20 / 29 ≤ cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr₂ 1 :=
    cmcLeakageCoeff_twoUserBinary_zero_lt_one.2.1
  have hPhi2_hi : cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr₂ 1 ≤ 40 / 49 :=
    cmcLeakageCoeff_twoUserBinary_aged_le 1
  have hCSDP2 : IsCSDPAt 1 (franMechanism xorQueryFin2 1 ε_C 1 A hA)
      (Real.log (1 + cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr₂ 1 *
        (Real.exp ε_C - 1)))
      (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 1) := by
    have h := franMechanism_cmc_csdpAt twoUserBinaryTransitionBlocks xorQueryFin2
      (hs1 := by rw [hs1]; exact zero_lt_one) (hΔ := hs1.le) hε 1 A hA 2 nbr₂ 1 hDeg2
    rwa [hmk2, one_mul] at h
  have hLt2 : Real.log (1 + cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr₂ 1 *
      (Real.exp ε_C - 1)) < ε_C :=
    log_one_add_mul_exp_sub_one_lt (cmcLeakageCoeff_nonneg ..)
      (hPhi2_hi.trans_lt (by norm_num)) hε
  exact ⟨hDeg1, hPhi1, hCSDP1, hLt1, hDeg2, hPhi2_lo, hPhi2_hi, hCSDP2, hLt2⟩

private noncomputable def uniformBinPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞)) (by
    rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)

private lemma uniformBinPMF_apply (a : Fin 2) : uniformBinPMF a = 2⁻¹ :=
  PMF.ofFintype_apply _ a

private noncomputable def ergodicHalfCMC : CouplingMarkovChain 2 2 :=
  twoUserBinaryCMC (1 / 2) (by norm_num) (by norm_num)

private noncomputable def ergodicHalfPMF : PMF (Fin 2 → Fin 2 → Fin 2) :=
  ergodicHalfCMC.trajectoryPMF 2 (productSlicePMF fun _ ↦ uniformBinPMF)

private lemma ergodicHalfCMC_block :
    ergodicHalfCMC.transitionBlock = twoUserBinaryTransitionBlocks.block := by
  funext j k
  simp [ergodicHalfCMC, twoUserBinaryTransitionBlocks_block]

private lemma ergodicHalfCMC_weight_apply (j k : Fin 2) :
    ergodicHalfCMC.couplingWeight j k = 1 / 2 := by
  simp only [ergodicHalfCMC, twoUserBinaryCMC_couplingWeight, twoUserBinaryWeight_apply]
  split_ifs <;> norm_num

private lemma ergodicHalfCMC_userTransProb (j : Fin 2) (x : Fin 2 → Fin 2) (a : Fin 2) :
    ergodicHalfCMC.userTransProb j x a =
      (twoUserBinaryTransition a (x 0) + twoUserBinaryTransition a (x 1)) / 2 := by
  rw [CouplingMarkovChain.userTransProb_apply, Fin.sum_univ_two,
    ergodicHalfCMC_weight_apply, ergodicHalfCMC_weight_apply,
    ergodicHalfCMC_block, twoUserBinaryTransitionBlocks_block,
    twoUserBinaryTransitionBlocks_block]
  ring

private def fin2FunPairEquiv {α : Type*} : (Fin 2 → α) ≃ α × α where
  toFun x := (x 0, x 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext <;> rfl

private lemma ergodicHalf_mu_toReal (x : Fin 2 → Fin 2) :
    (productSlicePMF (fun _ : Fin 2 ↦ uniformBinPMF) x).toReal = 1 / 4 := by
  rw [productSlicePMF_apply, Fin.prod_univ_two, uniformBinPMF_apply, uniformBinPMF_apply,
    ENNReal.toReal_mul]
  norm_num

private lemma ergodicHalf_snap_toReal (x y : Fin 2 → Fin 2) :
    (ergodicHalfCMC.snapshotTransPMF x y).toReal =
      ((twoUserBinaryTransition (y 0) (x 0) + twoUserBinaryTransition (y 0) (x 1)) / 2) *
      ((twoUserBinaryTransition (y 1) (x 0) + twoUserBinaryTransition (y 1) (x 1)) / 2) := by
  rw [CouplingMarkovChain.snapshotTransPMF_apply, Fin.prod_univ_two, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (ergodicHalfCMC.userTransProb_nonneg 0 x (y 0)),
    ENNReal.toReal_ofReal (ergodicHalfCMC.userTransProb_nonneg 1 x (y 1)),
    ergodicHalfCMC_userTransProb, ergodicHalfCMC_userTransProb]

private lemma ergodicHalf_sliceMarginal_toReal (y : Fin 2 → Fin 2) :
    (sliceMarginal ergodicHalfPMF 1 y).toReal =
      if y 0 = y 1 then 27 / 100 else 23 / 100 := by
  rw [ergodicHalfPMF, ergodicHalfCMC.sliceMarginal_trajectoryPMF_two,
    ENNReal.toReal_sum fun x _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, ergodicHalf_mu_toReal, ergodicHalf_snap_toReal]
  have hsum := Fintype.sum_equiv fin2FunPairEquiv
    (fun x : Fin 2 → Fin 2 ↦
      (1 / 4 : ℝ) *
        (((twoUserBinaryTransition (y 0) (x 0) + twoUserBinaryTransition (y 0) (x 1)) / 2) *
         ((twoUserBinaryTransition (y 1) (x 0) + twoUserBinaryTransition (y 1) (x 1)) / 2)))
    (fun p : Fin 2 × Fin 2 ↦
      (1 / 4 : ℝ) *
        (((twoUserBinaryTransition (y 0) p.1 + twoUserBinaryTransition (y 0) p.2) / 2) *
         ((twoUserBinaryTransition (y 1) p.1 + twoUserBinaryTransition (y 1) p.2) / 2)))
    (fun _ ↦ rfl)
  rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : y 0 = 0 ∨ y 0 = 1 := by omega
  have h1 : y 1 = 0 ∨ y 1 = 1 := by omega
  rcases h0 with hy0 | hy0 <;> rcases h1 with hy1 | hy1 <;>
    simp [hy0, hy1, twoUserBinaryTransition_apply] <;> norm_num

private lemma ergodicHalf_sliceMarginal_ne_zero (y : Fin 2 → Fin 2) :
    sliceMarginal ergodicHalfPMF 1 y ≠ 0 := by
  intro h0
  have h := ergodicHalf_sliceMarginal_toReal y
  rw [h0, ENNReal.toReal_zero] at h
  split_ifs at h <;> norm_num at h

private lemma ergodicHalf_mem_cmcBoundedFamily {lam : ℝ} (hlam : 1 / 2 ≤ lam) :
    ergodicHalfPMF ∈ cmcBoundedFamily twoUserBinaryTransitionBlocks 2 lam :=
  mem_cmcBoundedFamily_iff.mpr ⟨ergodicHalfCMC, fun _ ↦ uniformBinPMF, ergodicHalfCMC_block,
    fun j k _ ↦ by rw [ergodicHalfCMC_weight_apply]; exact hlam, rfl⟩

private lemma pmf_bind_real_eq_sum {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (p : PMF α) (K : α → Measure β)
    (hKfin : ∀ a, IsFiniteMeasure (K a)) {E : Set β} (hE : MeasurableSet E) :
    (p.toMeasure.bind K).real E = ∑ a : α, (p a).toReal * (K a).real E := by
  have hKm : Measurable K := measurable_of_countable K
  rw [measureReal_def, Measure.bind_apply hE hKm.aemeasurable, lintegral_fintype]
  have hterm : ∀ a : α, K a E * p.toMeasure {a} = p a * K a E := fun a ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm]
  simp_rw [hterm]
  rw [ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) (measure_ne_top (K a) E)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, measureReal_def]

private lemma laplaceXorFin2_Ioi_one {ε_C : ℝ} (hε : 0 < ε_C) (z : Fin 2 → Fin 2) :
    (laplaceMechanism xorQueryFin2 1 ε_C z).real (Set.univ.pi fun _ : Fin 1 ↦ Set.Ioi (1 : ℝ)) =
      if xor (decide (z 0 = 1)) (decide (z 1 = 1)) then 1 / 2 else Real.exp (-ε_C) / 2 := by
  have hb : 0 < (1 : ℝ) / ε_C := one_div_pos.mpr hε
  rw [laplaceMechanism_apply, measureReal_def, laplacePiMeasure_pi, Fin.prod_univ_one]
  by_cases hxor : xor (decide (z 0 = 1)) (decide (z 1 = 1))
  · have hval : xorQueryFin2 z 0 = 1 := by simp [xorQueryFin2_apply, hxor]
    have hmr := TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb
      (by rw [hval] : xorQueryFin2 z 0 ≤ (1 : ℝ))
    rw [measureReal_def, hval, sub_self, neg_zero, zero_div, Real.exp_zero] at hmr
    simp only [hval, hxor, ↓reduceIte]
    simpa using hmr
  · have hval : xorQueryFin2 z 0 = 0 := by simp [xorQueryFin2_apply, hxor]
    have hmr := TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb
      (by rw [hval]; exact zero_le_one : xorQueryFin2 z 0 ≤ (1 : ℝ))
    rw [measureReal_def, hval, sub_zero, div_div_eq_mul_div, neg_one_mul, div_one] at hmr
    simp only [hval, hxor]
    simpa using hmr

/-- **Counterexample to literal Proposition 2 (`prop:cmc-leakage`, eq. (841))**:
on the genuine multivariate Markovian trajectory law of the strictly positive, irreducible
Section VII.A chain `twoUserBinaryCMC (1/2)` (satisfying both Spectral Stability
$\lambda_{jk} = 1/2 > 0$ and Steady-State Convergence irreducibility
$P^{(jk)}_{ab} \in \{3/10, 7/10\} > 0$), for every $\lambda \ge 1/2$ and every $\varepsilon_C > 0$,
`cmcLeakageCoeff` is non-degenerate ($0 < \Phi(\lambda, \mathbf{1}) \le 40/49 < 1$),
Repaired Proposition 2 yields a strict privacy improvement strictly below $\varepsilon_C$, yet
literal Proposition 2 ($d(2)\,\Phi(\lambda, \mathbf{1})\,\varepsilon_C = 0$) fails on
`xorQueryFin2` ($d(2) = 0, d_\le(2) = 1$). -/
theorem proposition2_cmc_counterexample {ε_C lam : ℝ} (hε : 0 < ε_C) (hlam : 1 / 2 ≤ lam) :
    let A : Fin 2 → ℕ := fun _ ↦ 1
    let hA : ∀ i : Fin 2, A i ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
    let nbr : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
    HasCorrelationDegree (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 lam) 1 A hA 2 nbr ∧
    exactSliceSensitivity 1 xorQueryFin2 = 1 ∧
    kSensitivity 2 xorQueryFin2 = 0 ∧
    monotoneKSensitivity 2 xorQueryFin2 = 1 ∧
    (∃ C : CouplingMarkovChain 2 2, ∃ π : PMF (Fin 2 → Fin 2 → Fin 2),
      C.transitionBlock = twoUserBinaryTransitionBlocks.block ∧
      (∀ j k, 0 < C.couplingWeight j k) ∧
      (∀ j k a b, 0 < C.transitionBlock j k a b) ∧
      IsCMCTrajectoryLaw C π ∧
      π ∈ cmcBoundedFamily twoUserBinaryTransitionBlocks 2 lam) ∧
    0 < cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr lam ∧
    cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr lam ≤ 40 / 49 ∧
    IsCSDPAt 1 (franMechanism xorQueryFin2 1 ε_C 1 A hA)
      (Real.log (1 + cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr lam *
        (Real.exp ε_C - 1)))
      (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 lam) ∧
    Real.log (1 + cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr lam *
      (Real.exp ε_C - 1)) < ε_C ∧
    ¬ IsCSDPAt 1 (franMechanism xorQueryFin2 1 ε_C 1 A hA)
        (kSensitivity 2 xorQueryFin2 *
          cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr lam * ε_C)
        (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 lam) := by
  dsimp only
  let A : Fin 2 → ℕ := fun _ ↦ 1
  have hA : ∀ i : Fin 2, A i ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
  let nbr : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  have hDeg : HasCorrelationDegree (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 lam)
      1 A hA 2 nbr :=
    hasCorrelationDegree_univ (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 lam) 1 A hA
  obtain ⟨hs1, hk2, hmk2, _⟩ := xorQueryFin2_sensitivities
  have hMem : ergodicHalfPMF ∈ cmcBoundedFamily twoUserBinaryTransitionBlocks 2 lam :=
    ergodicHalf_mem_cmcBoundedFamily hlam
  have hWitness : ∃ C : CouplingMarkovChain 2 2, ∃ π : PMF (Fin 2 → Fin 2 → Fin 2),
      C.transitionBlock = twoUserBinaryTransitionBlocks.block ∧
      (∀ j k, 0 < C.couplingWeight j k) ∧
      (∀ j k a b, 0 < C.transitionBlock j k a b) ∧
      IsCMCTrajectoryLaw C π ∧
      π ∈ cmcBoundedFamily twoUserBinaryTransitionBlocks 2 lam :=
    ⟨ergodicHalfCMC, ergodicHalfPMF, ergodicHalfCMC_block,
      fun j k ↦ by rw [ergodicHalfCMC_weight_apply]; norm_num,
      fun j k a b ↦ by
        rw [ergodicHalfCMC_block, twoUserBinaryTransitionBlocks_block,
          twoUserBinaryTransition_apply]
        split_ifs <;> norm_num,
      (isCMCTrajectoryLaw_iff ..).mpr ⟨productSlicePMF fun _ ↦ uniformBinPMF, rfl⟩, hMem⟩
  have hPhi_hi : cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr lam ≤ 40 / 49 :=
    cmcLeakageCoeff_twoUserBinary_aged_le lam
  have hCSDP : IsCSDPAt 1 (franMechanism xorQueryFin2 1 ε_C 1 A hA)
      (Real.log (1 + cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr lam *
        (Real.exp ε_C - 1)))
      (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 lam) := by
    have h := franMechanism_cmc_csdpAt twoUserBinaryTransitionBlocks xorQueryFin2
      (hs1 := by rw [hs1]; exact zero_lt_one) (hΔ := hs1.le) hε 1 A hA 2 nbr lam hDeg
    rwa [hmk2, one_mul] at h
  have hLt : Real.log (1 + cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr lam *
      (Real.exp ε_C - 1)) < ε_C :=
    log_one_add_mul_exp_sub_one_lt (cmcLeakageCoeff_nonneg ..)
      (hPhi_hi.trans_lt (by norm_num)) hε
  have hNotZero : ¬ IsCSDPAt 1 (franMechanism xorQueryFin2 1 ε_C 1 A hA) 0
      (cmcBoundedFamily twoUserBinaryTransitionBlocks 2 lam) := by
    intro hZero
    let x_t : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
    let x_f : Fin 2 → Fin 2 := fun _ ↦ 0
    have hHam : HammingDistOne x_t x_f :=
      (hammingDistOne_iff _ _).mpr ⟨0, by simp [x_t, x_f], fun i hi ↦ by
        fin_cases i
        · exact absurd rfl hi
        · simp [x_t, x_f]⟩
    let E : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi (1 : ℝ)
    have hEm : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi (a := (1 : ℝ))
    have hx_t : sliceMarginal ergodicHalfPMF 1 x_t ≠ 0 := ergodicHalf_sliceMarginal_ne_zero x_t
    have hx_f : sliceMarginal ergodicHalfPMF 1 x_f ≠ 0 := ergodicHalf_sliceMarginal_ne_zero x_f
    have hInd := ((isCSDPAt_iff _ _ _ _).mp hZero ergodicHalfPMF hMem x_t x_f hHam hx_t hx_f)
      |>.approxIndistinguishableReal hEm
    have h1 : (condMechanismOutput ergodicHalfPMF
          (franMechanism xorQueryFin2 1 ε_C 1 A hA) 1 x_t hx_t).real E ≤
        Real.exp 0 *
          (condMechanismOutput ergodicHalfPMF
            (franMechanism xorQueryFin2 1 ε_C 1 A hA) 1 x_f hx_f).real E := by
      simpa [add_zero] using hInd.1
    have hEval : ∀ (y : Fin 2 → Fin 2) (hy : sliceMarginal ergodicHalfPMF 1 y ≠ 0),
        (condMechanismOutput ergodicHalfPMF
          (franMechanism xorQueryFin2 1 ε_C 1 A hA) 1 y hy).real E =
          ∑ z : Fin 2 → Fin 2,
            ((1 / 4 : ℝ) * (ergodicHalfCMC.snapshotTransPMF z y).toReal /
              (sliceMarginal ergodicHalfPMF 1 y).toReal) *
            (if xor (decide (z 0 = 1)) (decide (z 1 = 1)) then 1 / 2
              else Real.exp (-ε_C) / 2) := fun y hy ↦ by
      rw [franMechanism_condOutput_eq_condAgedPMF,
        pmf_bind_real_eq_sum _ _ (fun _ ↦ isFiniteMeasure_laplaceMechanism ..) hEm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hpost : condAgedPMF ergodicHalfPMF 1 A hA y hy z =
          (productSlicePMF (fun _ ↦ uniformBinPMF) z * ergodicHalfCMC.snapshotTransPMF z y) /
            sliceMarginal ergodicHalfPMF 1 y :=
        ergodicHalfCMC.condAgedPMF_trajectoryPMF_two_one
          (productSlicePMF fun _ ↦ uniformBinPMF) y hy z
      rw [hpost, ENNReal.toReal_div, ENNReal.toReal_mul, ergodicHalf_mu_toReal,
        laplaceXorFin2_Ioi_one hε z]
    have hOut_t :
        (condMechanismOutput ergodicHalfPMF
          (franMechanism xorQueryFin2 1 ε_C 1 A hA) 1 x_t hx_t).real E =
          (25 + 21 * Real.exp (-ε_C)) / 92 := by
      rw [hEval x_t hx_t, ergodicHalf_sliceMarginal_toReal x_t]
      simp_rw [ergodicHalf_snap_toReal]
      have hsum := Fintype.sum_equiv fin2FunPairEquiv
        (fun z : Fin 2 → Fin 2 ↦
          ((1 / 4 : ℝ) *
            (((twoUserBinaryTransition (x_t 0) (z 0) +
                twoUserBinaryTransition (x_t 0) (z 1)) / 2) *
             ((twoUserBinaryTransition (x_t 1) (z 0) +
                twoUserBinaryTransition (x_t 1) (z 1)) / 2)) /
            (if x_t 0 = x_t 1 then (27 / 100 : ℝ) else 23 / 100)) *
          (if xor (decide (z 0 = 1)) (decide (z 1 = 1)) then 1 / 2
            else Real.exp (-ε_C) / 2))
        (fun p : Fin 2 × Fin 2 ↦
          ((1 / 4 : ℝ) *
            (((twoUserBinaryTransition (x_t 0) p.1 + twoUserBinaryTransition (x_t 0) p.2) / 2) *
             ((twoUserBinaryTransition (x_t 1) p.1 + twoUserBinaryTransition (x_t 1) p.2) / 2)) /
            (if x_t 0 = x_t 1 then (27 / 100 : ℝ) else 23 / 100)) *
          (if xor (decide (p.1 = 1)) (decide (p.2 = 1)) then 1 / 2
            else Real.exp (-ε_C) / 2)) (fun _ ↦ rfl)
      rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [x_t, twoUserBinaryTransition_apply]
      ring
    have hOut_f :
        (condMechanismOutput ergodicHalfPMF
          (franMechanism xorQueryFin2 1 ε_C 1 A hA) 1 x_f hx_f).real E =
          (25 + 29 * Real.exp (-ε_C)) / 108 := by
      rw [hEval x_f hx_f, ergodicHalf_sliceMarginal_toReal x_f]
      simp_rw [ergodicHalf_snap_toReal]
      have hsum := Fintype.sum_equiv fin2FunPairEquiv
        (fun z : Fin 2 → Fin 2 ↦
          ((1 / 4 : ℝ) *
            (((twoUserBinaryTransition (x_f 0) (z 0) +
                twoUserBinaryTransition (x_f 0) (z 1)) / 2) *
             ((twoUserBinaryTransition (x_f 1) (z 0) +
                twoUserBinaryTransition (x_f 1) (z 1)) / 2)) /
            (if x_f 0 = x_f 1 then (27 / 100 : ℝ) else 23 / 100)) *
          (if xor (decide (z 0 = 1)) (decide (z 1 = 1)) then 1 / 2
            else Real.exp (-ε_C) / 2))
        (fun p : Fin 2 × Fin 2 ↦
          ((1 / 4 : ℝ) *
            (((twoUserBinaryTransition (x_f 0) p.1 + twoUserBinaryTransition (x_f 0) p.2) / 2) *
             ((twoUserBinaryTransition (x_f 1) p.1 + twoUserBinaryTransition (x_f 1) p.2) / 2)) /
            (if x_f 0 = x_f 1 then (27 / 100 : ℝ) else 23 / 100)) *
          (if xor (decide (p.1 = 1)) (decide (p.2 = 1)) then 1 / 2
            else Real.exp (-ε_C) / 2)) (fun _ ↦ rfl)
      rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [x_f, twoUserBinaryTransition_apply]
      ring
    rw [hOut_t, hOut_f, Real.exp_zero, one_mul] at h1
    have hlt : Real.exp (-ε_C) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε)
    linarith
  have hPhi_pos : 0 < cmcLeakageCoeff twoUserBinaryTransitionBlocks 2 1 A hA nbr lam := by
    refine lt_of_le_of_ne (cmcLeakageCoeff_nonneg ..) fun h0 ↦ hNotZero ?_
    have h := hCSDP
    rw [← h0, zero_mul, add_zero, Real.log_one] at h
    exact h
  refine ⟨hDeg, hs1, hk2, hmk2, hWitness, hPhi_pos, hPhi_hi, hCSDP, hLt, ?_⟩
  rw [hk2, zero_mul, zero_mul]
  exact hNotZero

end Proposition2

/-! ### 3. MSE utility function and bias-variance decomposition (Section VI.C, eq. (858)) -/

section UtilityMSE

/-- Expected squared staleness bias
$B(\pi, f, t, \boldsymbol{A}_t) = \mathbb{E}_{X \sim \pi}[\|f(\tilde{\boldsymbol{x}}_t) -
f(X_t)\|_2^2]$ induced by AoI vector `A`. -/
noncomputable def franStalenessBias {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) : ℝ :=
  let _ := Fintype.ofFinite 𝒳
  ∑ X : Fin T → Fin s → 𝒳,
    (π X).toReal * ∑ j : Fin d, (f (franAgedSnapshot t A hA X) j - f (X t) j) ^ 2

/-- Unfolding formula for `franStalenessBias`. -/
lemma franStalenessBias_def {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) :
    franStalenessBias π f t A hA =
      let _ := Fintype.ofFinite 𝒳
      ∑ X : Fin T → Fin s → 𝒳,
        (π X).toReal * ∑ j : Fin d, (f (franAgedSnapshot t A hA X) j - f (X t) j) ^ 2 := by
  rfl

/-- Nonnegativity of `franStalenessBias`. -/
lemma franStalenessBias_nonneg {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) :
    0 ≤ franStalenessBias π f t A hA := by
  rw [franStalenessBias_def]
  dsimp only
  refine Finset.sum_nonneg fun X _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- At zero AoI ($A = 0$), `franStalenessBias` vanishes identically. -/
@[simp, grind =]
lemma franStalenessBias_zero_aoi {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (h0 : ∀ _ : Fin s, 0 ≤ t.1) :
    franStalenessBias π f t (fun _ ↦ 0) h0 = 0 := by
  rw [franStalenessBias_def]
  dsimp only
  simp [franAgedSnapshot_zero]

/-- Expected Mean Squared Error (Section VI.C, eq. (858)):
$l_{\mathrm{MSE}}(\boldsymbol{A}_t, \varepsilon_C) =
  \mathbb{E}[\|M_S(X_{1:t}) - f(\boldsymbol{x}_t)\|^2]$. -/
noncomputable def franMSE {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (Δ ε_C : ℝ) : ℝ :=
  let _ := Fintype.ofFinite 𝒳
  ∑ X : Fin T → Fin s → 𝒳,
    (π X).toReal *
      ∫ y, ∑ j : Fin d, (y j - f (X t) j) ^ 2 ∂franMechanism f Δ ε_C t A hA X

/-- Unfolding formula for `franMSE`. -/
lemma franMSE_def {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (Δ ε_C : ℝ) :
    franMSE π f t A hA Δ ε_C =
      let _ := Fintype.ofFinite 𝒳
      ∑ X : Fin T → Fin s → 𝒳,
        (π X).toReal *
          ∫ y, ∑ j : Fin d, (y j - f (X t) j) ^ 2 ∂franMechanism f Δ ε_C t A hA X := by
  rfl

private lemma integral_sq_sub_laplacePiMeasure_shift {ι : Type*} [Fintype ι]
    {b : ℝ} (hb : 0 < b) (μ ν : ι → ℝ) (j : ι) :
    ∫ y, (y j - ν j) ^ 2 ∂laplacePiMeasure μ b = 2 * b ^ 2 + (μ j - ν j) ^ 2 := by
  have _ : IsProbabilityMeasure (laplacePiMeasure μ b) :=
    isProbabilityMeasure_laplacePiMeasure hb μ
  let proj : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j
  have hint_id : Integrable (fun y : ι → ℝ ↦ y j) (laplacePiMeasure μ b) :=
    proj.integrable_comp (integrable_id_laplacePiMeasure μ b)
  have hint_sub : Integrable (fun y : ι → ℝ ↦ y j - μ j) (laplacePiMeasure μ b) :=
    hint_id.sub (integrable_const _)
  have hint_sq : Integrable (fun y : ι → ℝ ↦ (y j - μ j) ^ 2) (laplacePiMeasure μ b) := by
    have h2 := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) (μ j) 2
    have h2' : Integrable (fun z : ℝ ↦ (z - μ j) ^ 2)
        (TauCeti.Probability.laplaceMeasure (μ j) b) := by
      simpa [sq_abs] using h2
    rw [← laplacePiMeasure_map_eval hb μ j] at h2'
    exact (integrable_map_measure h2'.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp h2'
  have hint_lin : Integrable (fun y : ι → ℝ ↦ 2 * (μ j - ν j) * (y j - μ j))
      (laplacePiMeasure μ b) :=
    hint_sub.const_mul _
  have hmean : ∫ y, (y j - μ j) ∂laplacePiMeasure μ b = 0 := by
    have heval : ∫ y, y j ∂laplacePiMeasure μ b = (∫ y, y ∂laplacePiMeasure μ b) j :=
      proj.integral_comp_comm (integrable_id_laplacePiMeasure μ b)
    rw [integral_sub hint_id (integrable_const _), integral_const, probReal_univ, one_smul,
      heval, integral_id_laplacePiMeasure hb μ, sub_self]
  let f1 : (ι → ℝ) → ℝ := fun y ↦ (y j - μ j) ^ 2
  let f2 : (ι → ℝ) → ℝ := fun y ↦ 2 * (μ j - ν j) * (y j - μ j)
  have hint_12 : Integrable (fun y ↦ f1 y + f2 y) (laplacePiMeasure μ b) := hint_sq.add hint_lin
  have hpoly : (fun y : ι → ℝ ↦ (y j - ν j) ^ 2) = fun y ↦ (f1 y + f2 y) + (μ j - ν j) ^ 2 := by
    ext y; simp only [f1, f2]; ring
  rw [hpoly, integral_add hint_12 (integrable_const _),
    integral_add hint_sq hint_lin, integral_const_mul, hmean, mul_zero, add_zero,
    integral_sq_sub_laplacePiMeasure hb μ j, integral_const, probReal_univ, one_smul]

/-- **Bias-variance decomposition of FRAN MSE (Section VI.C, eq. (858))**:
for `0 < Δ` and `0 < ε_C`, the expected squared error decomposes into the staleness bias
$B(\pi, f, t,
  \boldsymbol{A}_t)$ plus the Laplace noise variance $2 d (\Delta / \varepsilon_C)^2$. -/
theorem franMSE_eq_bias_add_variance {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) {Δ ε_C : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε_C) :
    franMSE π f t A hA Δ ε_C =
      franStalenessBias π f t A hA + 2 * (d : ℝ) * (Δ / ε_C) ^ 2 := by
  let _ := Fintype.ofFinite 𝒳
  have hb : 0 < Δ / ε_C := div_pos hΔ hε
  rw [franMSE_def, franStalenessBias_def]
  dsimp only
  have hinner : ∀ X : Fin T → Fin s → 𝒳,
      (∫ y, ∑ j : Fin d, (y j - f (X t) j) ^ 2 ∂franMechanism f Δ ε_C t A hA X) =
        (∑ j : Fin d, (f (franAgedSnapshot t A hA X) j - f (X t) j) ^ 2) +
          2 * (d : ℝ) * (Δ / ε_C) ^ 2 := by
    intro X
    rw [franMechanism_apply]
    let μ := f (franAgedSnapshot t A hA X)
    have hint : ∀ j : Fin d,
        Integrable (fun y : Fin d → ℝ ↦ (y j - f (X t) j) ^ 2)
          (laplacePiMeasure μ (Δ / ε_C)) := by
      intro j
      have _ : IsProbabilityMeasure (laplacePiMeasure μ (Δ / ε_C)) :=
        isProbabilityMeasure_laplacePiMeasure hb μ
      let proj : (Fin d → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j
      have hint_id : Integrable (fun y : Fin d → ℝ ↦ y j) (laplacePiMeasure μ (Δ / ε_C)) :=
        proj.integrable_comp (integrable_id_laplacePiMeasure μ (Δ / ε_C))
      have hint_sq : Integrable (fun y : Fin d → ℝ ↦ (y j - μ j) ^ 2)
          (laplacePiMeasure μ (Δ / ε_C)) := by
        have h2 := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure
          (b := Δ / ε_C) (μ j) 2
        have h2' : Integrable (fun z : ℝ ↦ (z - μ j) ^ 2)
            (TauCeti.Probability.laplaceMeasure (μ j) (Δ / ε_C)) := by
          simpa [sq_abs] using h2
        rw [← laplacePiMeasure_map_eval hb μ j] at h2'
        exact (integrable_map_measure h2'.aestronglyMeasurable
          (measurable_pi_apply j).aemeasurable).mp h2'
      have hpoly : (fun y : Fin d → ℝ ↦ (y j - f (X t) j) ^ 2) =
          fun y : Fin d → ℝ ↦
            ((y j - μ j) ^ 2 + 2 * (μ j - f (X t) j) * (y j - μ j)) +
              (μ j - f (X t) j) ^ 2 := by
        ext y; ring
      rw [hpoly]
      exact (hint_sq.add ((hint_id.sub (integrable_const _)).const_mul _)).add
        (integrable_const _)
    rw [integral_finsetSum _ fun j _ ↦ hint j]
    simp_rw [integral_sq_sub_laplacePiMeasure_shift hb μ (f (X t)),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum_pi : (∑ X : Fin T → Fin s → 𝒳, (π X).toReal) = 1 := by
    have h := ENNReal.tsum_toReal_eq (fun X : Fin T → Fin s → 𝒳 ↦ π.apply_ne_top X)
    rw [π.tsum_coe, ENNReal.toReal_one, tsum_fintype] at h
    exact h.symm
  rw [hsum_pi, one_mul]

/-- In the fresh-data regime ($A = 0$), `franMSE` equals the pure Laplace variance
$2 d (\Delta / \varepsilon_C)^2$. -/
theorem franMSE_zero_aoi {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (h0 : ∀ _ : Fin s, 0 ≤ t.1) {Δ ε_C : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε_C) :
    franMSE π f t (fun _ ↦ 0) h0 Δ ε_C = 2 * (d : ℝ) * (Δ / ε_C) ^ 2 := by
  rw [franMSE_eq_bias_add_variance π f t (fun _ ↦ 0) h0 hΔ hε,
    franStalenessBias_zero_aoi, zero_add]

/-- For `1 ≤ d` and `0 < Δ`, `franMSE` strictly exceeds `franStalenessBias` for every finite
privacy budget `0 < ε_C`. -/
theorem franMSE_gt_bias {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (hd : 1 ≤ d) {Δ ε_C : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε_C)
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) :
    franStalenessBias π f t A hA < franMSE π f t A hA Δ ε_C := by
  rw [franMSE_eq_bias_add_variance π f t A hA hΔ hε]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hvar : 0 < 2 * (d : ℝ) * (Δ / ε_C) ^ 2 := by positivity
  linarith

/-- Strict anti-monotonicity of `franMSE` in $\varepsilon_C$ (Section VI.C): decreasing
$\varepsilon_C$ (injecting stronger noise) strictly increases MSE whenever `1 ≤ d` and `0 < Δ`. -/
theorem franMSE_strictAnti_epsC {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (hd : 1 ≤ d) {Δ ε₁ ε₂ : ℝ} (hΔ : 0 < Δ) (hε₁ : 0 < ε₁) (hε : ε₁ < ε₂)
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) :
    franMSE π f t A hA Δ ε₂ < franMSE π f t A hA Δ ε₁ := by
  rw [franMSE_eq_bias_add_variance π f t A hA hΔ (hε₁.trans hε),
    franMSE_eq_bias_add_variance π f t A hA hΔ hε₁]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hdiv : Δ / ε₂ < Δ / ε₁ := div_lt_div_of_pos_left hΔ hε₁ hε
  have hsq : (Δ / ε₂) ^ 2 < (Δ / ε₁) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos (div_pos hΔ (hε₁.trans hε)),
      abs_of_pos (div_pos hΔ hε₁)]; exact hdiv)
  have hmul : 2 * (d : ℝ) * (Δ / ε₂) ^ 2 < 2 * (d : ℝ) * (Δ / ε₁) ^ 2 :=
    mul_lt_mul_of_pos_left hsq (by positivity)
  linarith

end UtilityMSE

/-! ### 3. Optimization Problem P1 (Section VI.D, eqs. (877)–(879)) -/

section ProblemP1

/-- Feasibility predicate for Optimization Problem P1 (`eqs. (877)–(879)`):
`p = (A, ε_C)` satisfies `∀ i, A i ≤ t.1`, `0 < ε_C`, and `franMSE π f t A hA Δ ε_C ≤ l_bar`. -/
def ProblemP1Feasible {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (Δ l_bar : ℝ) (p : (Fin s → ℕ) × ℝ) : Prop :=
  ∃ hA : ∀ i, p.1 i ≤ t.1,
    0 < p.2 ∧ franMSE π f t p.1 hA Δ p.2 ≤ l_bar

/-- Unfolding formula for `ProblemP1Feasible`. -/
lemma problemP1Feasible_def {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (Δ l_bar : ℝ) (p : (Fin s → ℕ) × ℝ) :
    ProblemP1Feasible π f t Δ l_bar p =
      (∃ hA : ∀ i, p.1 i ≤ t.1, 0 < p.2 ∧ franMSE π f t p.1 hA Δ p.2 ≤ l_bar) := by rfl

/-- Characterization of `ProblemP1Feasible`. -/
lemma problemP1Feasible_iff {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (Δ l_bar : ℝ) (p : (Fin s → ℕ) × ℝ) :
    ProblemP1Feasible π f t Δ l_bar p ↔
      ∃ hA : ∀ i, p.1 i ≤ t.1, 0 < p.2 ∧ franMSE π f t p.1 hA Δ p.2 ≤ l_bar := Iff.rfl

/-- Privacy-leakage objective of Optimization Problem P1 at `p = (A, ε_C)` under transition block
family `P`, coupling bound `lam`, and correlation degree `k`:
$\ln(1 + \Phi(\lambda, \boldsymbol{A}_t)(e^{d_\le(k)\varepsilon_C} - 1))$. -/
noncomputable def problemP1Obj {s m T d : ℕ} (P : CMCTransitionBlocks s m)
    (f : (Fin s → Fin m) → (Fin d → ℝ)) (t : Fin T)
    (nbr : Fin s → Finset (Fin s)) (k : ℕ) (lam : ℝ)
    (p : (Fin s → ℕ) × ℝ) : ℝ :=
  if hA : ∀ i, p.1 i ≤ t.1 then
    Real.log (1 + cmcLeakageCoeff P T t p.1 hA nbr lam *
      (Real.exp (monotoneKSensitivity k f * p.2) - 1))
  else 0

/-- Evaluation of `problemP1Obj` on an AoI vector satisfying `hA : ∀ i, A i ≤ t.1`. -/
lemma problemP1Obj_apply {s m T d : ℕ} (P : CMCTransitionBlocks s m)
    (f : (Fin s → Fin m) → (Fin d → ℝ)) (t : Fin T)
    (nbr : Fin s → Finset (Fin s)) (k : ℕ) (lam : ℝ)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (ε_C : ℝ) :
    problemP1Obj P f t nbr k lam (A, ε_C) =
      Real.log (1 + cmcLeakageCoeff P T t A hA nbr lam *
        (Real.exp (monotoneKSensitivity k f * ε_C) - 1)) := by
  rw [problemP1Obj, dite_eq_left hA]

/-- Optimal privacy leakage value of Optimization Problem P1 (`eqs. (877)–(879)`). -/
noncomputable def problemP1OptVal {s m T d : ℕ} (P : CMCTransitionBlocks s m)
    (π : PMF (Fin T → Fin s → Fin m)) (f : (Fin s → Fin m) → (Fin d → ℝ))
    (t : Fin T) (nbr : Fin s → Finset (Fin s)) (k : ℕ) (lam Δ l_bar : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ p : (Fin s → ℕ) × ℝ,
    ProblemP1Feasible π f t Δ l_bar p ∧ r = problemP1Obj P f t nbr k lam p}

/-- Unfolding formula for `problemP1OptVal`. -/
lemma problemP1OptVal_def {s m T d : ℕ} (P : CMCTransitionBlocks s m)
    (π : PMF (Fin T → Fin s → Fin m)) (f : (Fin s → Fin m) → (Fin d → ℝ))
    (t : Fin T) (nbr : Fin s → Finset (Fin s)) (k : ℕ) (lam Δ l_bar : ℝ) :
    problemP1OptVal P π f t nbr k lam Δ l_bar =
      sInf {r : ℝ | ∃ p : (Fin s → ℕ) × ℝ,
        ProblemP1Feasible π f t Δ l_bar p ∧ r = problemP1Obj P f t nbr k lam p} := by rfl

/-- Closed-form noise budget $\varepsilon_C^*(\boldsymbol{A}_t) = \Delta \sqrt{2d / (\bar{l} -
B(\pi, f, t, \boldsymbol{A}_t))}$ achieving exact MSE equality `franMSE = l_bar` whenever
$B(\pi, f, t, \boldsymbol{A}_t) < \bar{l}$. -/
theorem problemP1_closedForm_epsC_eq_mse {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (hd : 1 ≤ d) {Δ : ℝ} (hΔ : 0 < Δ)
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) {l_bar : ℝ}
    (hlt : franStalenessBias π f t A hA < l_bar) :
    let ε_star := Δ * Real.sqrt (2 * (d : ℝ) / (l_bar - franStalenessBias π f t A hA))
    0 < ε_star ∧ franMSE π f t A hA Δ ε_star = l_bar := by
  dsimp only
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hgap : 0 < l_bar - franStalenessBias π f t A hA := sub_pos.mpr hlt
  have hrad : 0 < 2 * (d : ℝ) / (l_bar - franStalenessBias π f t A hA) := by positivity
  have hsqrt : 0 < Real.sqrt (2 * (d : ℝ) / (l_bar - franStalenessBias π f t A hA)) :=
    Real.sqrt_pos.mpr hrad
  have hε_pos : 0 < Δ * Real.sqrt (2 * (d : ℝ) / (l_bar - franStalenessBias π f t A hA)) :=
    mul_pos hΔ hsqrt
  refine ⟨hε_pos, ?_⟩
  rw [franMSE_eq_bias_add_variance π f t A hA hΔ hε_pos]
  have hdiv : Δ / (Δ * Real.sqrt (2 * (d : ℝ) / (l_bar - franStalenessBias π f t A hA))) =
      (Real.sqrt (2 * (d : ℝ) / (l_bar - franStalenessBias π f t A hA)))⁻¹ := by
    rw [div_mul_eq_div_div, div_self hΔ.ne', one_div]
  rw [hdiv, inv_pow, Real.sq_sqrt hrad.le, inv_div]
  have hd2_ne : 2 * (d : ℝ) ≠ 0 := by positivity
  field_simp [hd2_ne]
  ring

/-- **Feasibility characterization for Problem P1 (`eqs. (877)–(879)`)**:
for `1 ≤ d` and `0 < Δ`, Problem P1 is feasible if and only if there exists an admissible AoI
vector `A` whose staleness bias `franStalenessBias π f t A hA` is strictly below `l_bar`. -/
theorem problemP1Feasible_iff_exists_bias_lt {𝒳 : Type*} [Finite 𝒳] {s T d : ℕ}
    (hd : 1 ≤ d) {Δ : ℝ} (hΔ : 0 < Δ)
    (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    (t : Fin T) (l_bar : ℝ) :
    (∃ p : (Fin s → ℕ) × ℝ, ProblemP1Feasible π f t Δ l_bar p) ↔
      ∃ (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1), franStalenessBias π f t A hA < l_bar := by
  constructor
  · rintro ⟨⟨A, ε_C⟩, hA, hε, hmse⟩
    exact ⟨A, hA, (franMSE_gt_bias hd hΔ hε π f t A hA).trans_le hmse⟩
  · rintro ⟨A, hA, hlt⟩
    obtain ⟨hε, hmse⟩ := problemP1_closedForm_epsC_eq_mse hd hΔ π f t A hA hlt
    exact ⟨(A, Δ * Real.sqrt (2 * (d : ℝ) / (l_bar - franStalenessBias π f t A hA))),
      hA, hε, hmse.le⟩

/-- Nonnegativity of the optimal objective value `problemP1OptVal` of Problem P1. -/
theorem problemP1OptVal_nonneg {s m T d : ℕ} (P : CMCTransitionBlocks s m)
    (π : PMF (Fin T → Fin s → Fin m)) (f : (Fin s → Fin m) → (Fin d → ℝ))
    (t : Fin T) (nbr : Fin s → Finset (Fin s)) (k : ℕ) (lam Δ l_bar : ℝ) :
    0 ≤ problemP1OptVal P π f t nbr k lam Δ l_bar := by
  rw [problemP1OptVal_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨⟨A, ε_C⟩, hp, rfl⟩
  obtain ⟨hA, hε, _⟩ := hp
  dsimp only at hA hε
  rw [problemP1Obj_apply P f t nbr k lam A hA ε_C]
  exact log_one_add_mul_exp_sub_one_nonneg
    (cmcLeakageCoeff_nonneg P T t A hA nbr lam)
    (mul_nonneg (monotoneKSensitivity_nonneg k f) hε.le)

/-- Every feasible pair `p = (A, ε_C)` upper-bounds the optimal objective value
`problemP1OptVal`. -/
theorem problemP1OptVal_le_of_feasible {s m T d : ℕ} (P : CMCTransitionBlocks s m)
    (π : PMF (Fin T → Fin s → Fin m)) (f : (Fin s → Fin m) → (Fin d → ℝ))
    (t : Fin T) (nbr : Fin s → Finset (Fin s)) (k : ℕ) (lam Δ l_bar : ℝ)
    {p : (Fin s → ℕ) × ℝ} (hp : ProblemP1Feasible π f t Δ l_bar p) :
    problemP1OptVal P π f t nbr k lam Δ l_bar ≤ problemP1Obj P f t nbr k lam p := by
  rw [problemP1OptVal_def]
  refine csInf_le ⟨0, ?_⟩ ⟨p, hp, rfl⟩
  rintro r ⟨⟨A, ε_C⟩, hp', rfl⟩
  obtain ⟨hA, hε, _⟩ := hp'
  dsimp only at hA hε
  rw [problemP1Obj_apply P f t nbr k lam A hA ε_C]
  exact log_one_add_mul_exp_sub_one_nonneg
    (cmcLeakageCoeff_nonneg P T t A hA nbr lam)
    (mul_nonneg (monotoneKSensitivity_nonneg k f) hε.le)

end ProblemP1

/-! ### 4. Section VII.A: Two-user binary `mean` query sensitivity ($d(2) = 2$) -/

section TwoUserBinaryMean

/-- Relative and monotone $k$-sensitivity of `meanQuery s` equal $k$ for $1 \le k \le s$. -/
theorem meanQuery_monotoneKSensitivity {s k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) :
    monotoneKSensitivity k (meanQuery s) = k := by
  refine le_antisymm (monotoneKSensitivity_le k (meanQuery s)) ?_
  calc
    (k : ℝ) = kSensitivity k (meanQuery s) := (meanQuery_kSensitivity hk1 hks).symm
    _ ≤ monotoneKSensitivity k (meanQuery s) := kSensitivity_le_monotoneKSensitivity k _

/-- **Section VII.A (line 926)**: for the two-user binary `mean` query `meanQuery 2`, both the
exact $2$-sensitivity $d(2)$ and the monotone $2$-sensitivity $d_\le(2)$ equal $2$. -/
theorem twoUserBinaryMean_kSensitivity :
    kSensitivity 2 (meanQuery 2) = 2 ∧ monotoneKSensitivity 2 (meanQuery 2) = 2 :=
  ⟨by simpa using meanQuery_kSensitivity (s := 2) (k := 2) (by norm_num) le_rfl,
   by simpa using meanQuery_monotoneKSensitivity (s := 2) (k := 2) (by norm_num) le_rfl⟩

end TwoUserBinaryMean

/-- Non-degenerate joint witness showing `ProblemP1Feasible` and `problemP1OptVal` are jointly
satisfiable on the genuine ergodic Markovian CMC law
`ergodicHalfPMF ∈ cmcBoundedFamily twoUserBinaryTransitionBlocks 2 (1/2)` with `xorQueryFin2`
($d = 1$, $\Delta = 1$, $\bar{l} = 10$, $\varepsilon_C = 1$), and certifying both strict AoI
dependence (`problemP1Obj` at $A = \mathbf{1}$ strictly below $A = \mathbf{0}$) and strict
coupling-strength dependence (`problemP1Obj` at $\lambda = 0$ strictly below $\lambda = 1$). -/
theorem problemP1_witness :
    let A₀ : Fin 2 → ℕ := fun _ ↦ 0
    let A₁ : Fin 2 → ℕ := fun _ ↦ 1
    let nbr : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
    ∃ π : PMF (Fin 2 → Fin 2 → Fin 2),
      π ∈ cmcBoundedFamily twoUserBinaryTransitionBlocks 2 (1 / 2) ∧
      ProblemP1Feasible π xorQueryFin2 (1 : Fin 2) 1 10 (A₀, 1) ∧
      ProblemP1Feasible π xorQueryFin2 (1 : Fin 2) 1 10 (A₁, 1) ∧
      0 ≤ problemP1OptVal twoUserBinaryTransitionBlocks π xorQueryFin2 (1 : Fin 2)
        nbr 2 (1 / 2) 1 10 ∧
      problemP1OptVal twoUserBinaryTransitionBlocks π xorQueryFin2 (1 : Fin 2)
        nbr 2 (1 / 2) 1 10 ≤
        problemP1Obj twoUserBinaryTransitionBlocks xorQueryFin2 (1 : Fin 2)
          nbr 2 (1 / 2) (A₁, 1) ∧
      problemP1Obj twoUserBinaryTransitionBlocks xorQueryFin2 (1 : Fin 2)
          nbr 2 (1 / 2) (A₁, 1) <
        problemP1Obj twoUserBinaryTransitionBlocks xorQueryFin2 (1 : Fin 2)
          nbr 2 (1 / 2) (A₀, 1) ∧
      problemP1Obj twoUserBinaryTransitionBlocks xorQueryFin2 (1 : Fin 2)
          nbr 2 0 (A₁, 1) <
        problemP1Obj twoUserBinaryTransitionBlocks xorQueryFin2 (1 : Fin 2)
          nbr 2 1 (A₁, 1) := by
  dsimp only
  let A₀ : Fin 2 → ℕ := fun _ ↦ 0
  let A₁ : Fin 2 → ℕ := fun _ ↦ 1
  have hA₀ : ∀ i : Fin 2, A₀ i ≤ (1 : Fin 2).1 := fun _ ↦ Nat.zero_le _
  have hA₁ : ∀ i : Fin 2, A₁ i ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
  let nbr : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  obtain ⟨_, _, hmk2, _⟩ := xorQueryFin2_sensitivities
  have hFeas₀ : ProblemP1Feasible ergodicHalfPMF xorQueryFin2 1 1 10 (A₀, 1) := by
    refine ⟨hA₀, zero_lt_one, ?_⟩
    rw [franMSE_zero_aoi ergodicHalfPMF xorQueryFin2 1 hA₀ zero_lt_one zero_lt_one]
    norm_num
  have hBias₁ : franStalenessBias ergodicHalfPMF xorQueryFin2 1 A₁ hA₁ ≤ 1 := by
    rw [franStalenessBias_def]
    dsimp only
    refine (Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left
      (show (∑ j : Fin 1, (xorQueryFin2 (franAgedSnapshot 1 A₁ hA₁ X) j -
          xorQueryFin2 (X 1) j) ^ 2) ≤ 1 by
        rw [Fin.sum_univ_one, xorQueryFin2_apply, xorQueryFin2_apply]
        split_ifs <;> norm_num) ENNReal.toReal_nonneg).trans ?_
    simp only [mul_one]
    have hsum : (∑ X : Fin 2 → Fin 2 → Fin 2, (ergodicHalfPMF X).toReal) = 1 := by
      have h := ENNReal.tsum_toReal_eq
        (fun X : Fin 2 → Fin 2 → Fin 2 ↦ ergodicHalfPMF.apply_ne_top X)
      rw [ergodicHalfPMF.tsum_coe, ENNReal.toReal_one,
        tsum_eq_sum (s := Finset.univ) (fun x hx ↦ absurd (Finset.mem_univ x) hx)] at h
      exact h.symm
    convert hsum.le
  have hFeas₁ : ProblemP1Feasible ergodicHalfPMF xorQueryFin2 1 1 10 (A₁, 1) := by
    refine ⟨hA₁, zero_lt_one, ?_⟩
    rw [franMSE_eq_bias_add_variance ergodicHalfPMF xorQueryFin2 1 A₁ hA₁ zero_lt_one zero_lt_one]
    linarith
  have hexp_pos : 0 < Real.exp (monotoneKSensitivity 2 xorQueryFin2 * 1) - 1 := by
    rw [hmk2, mul_one]
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  have hAoI_lt :
      problemP1Obj twoUserBinaryTransitionBlocks xorQueryFin2 (1 : Fin 2) nbr 2 (1 / 2) (A₁, 1) <
        problemP1Obj twoUserBinaryTransitionBlocks xorQueryFin2 (1 : Fin 2) nbr 2 (1 / 2)
          (A₀, 1) := by
    rw [problemP1Obj_apply twoUserBinaryTransitionBlocks xorQueryFin2 (1 : Fin 2) nbr 2 (1 / 2)
        A₁ hA₁ 1,
      problemP1Obj_apply twoUserBinaryTransitionBlocks xorQueryFin2 (1 : Fin 2) nbr 2 (1 / 2)
        A₀ hA₀ 1]
    refine Real.log_lt_log (by
      have := cmcLeakageCoeff_nonneg twoUserBinaryTransitionBlocks 2 1 A₁ hA₁ nbr (1 / 2)
      nlinarith) ?_
    have hlt := cmcLeakageCoeff_twoUserBinary_aged_lt_fresh (lam := 1 / 2) (by norm_num)
    nlinarith
  have hCoupling_lt :
      problemP1Obj twoUserBinaryTransitionBlocks xorQueryFin2 (1 : Fin 2) nbr 2 0 (A₁, 1) <
        problemP1Obj twoUserBinaryTransitionBlocks xorQueryFin2 (1 : Fin 2) nbr 2 1 (A₁, 1) := by
    rw [problemP1Obj_apply twoUserBinaryTransitionBlocks xorQueryFin2 (1 : Fin 2) nbr 2 0 A₁ hA₁ 1,
      problemP1Obj_apply twoUserBinaryTransitionBlocks xorQueryFin2 (1 : Fin 2) nbr 2 1 A₁ hA₁ 1]
    refine Real.log_lt_log (by
      have := cmcLeakageCoeff_nonneg twoUserBinaryTransitionBlocks 2 1 A₁ hA₁ nbr 0
      nlinarith) ?_
    have hlt := cmcLeakageCoeff_twoUserBinary_zero_lt_one.2.2
    nlinarith
  exact ⟨ergodicHalfPMF, ergodicHalf_mem_cmcBoundedFamily le_rfl, hFeas₀, hFeas₁,
    problemP1OptVal_nonneg ..,
    problemP1OptVal_le_of_feasible _ _ _ _ _ _ _ _ _ hFeas₁,
    hAoI_lt, hCoupling_lt⟩

end Papers.arxiv_2511_18025
