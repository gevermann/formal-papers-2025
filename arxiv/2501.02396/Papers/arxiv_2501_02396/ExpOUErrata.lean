module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02396.ExpOUModel
public import Papers.arxiv_2501_02396.ExpOUMinimalEMM
public import PaperLib.Probability.BrownianMotion.Planar.Correlated
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.BrownianMotion.BesselProcess
import PaperLib.Probability.StochasticCalculus.Girsanov
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Section 7 Strict Local Martingale Counterexample for $\rho > 0$ (`arXiv:2501.02396v1`)

This module formalizes a standard-Lean-axiom counterexample refuting the unconditioned positive-
correlation range $\rho \in (0, 1]$ of Theorem 7.1 (`Sonin_03.01.2025.tex`, lines 448–462) in Yuri
Kabanov and Mikhail A. Sonin, *"On the entropy-minimal martingale measure in the exponential
Ornstein--Uhlenbeck stochastic volatility model"* (`arXiv:2501.02396v1`):

* When $\rho = 1 > 0$, $\mu = \kappa = \theta = v = 0$, $\alpha = \beta = 1$, $\sigma = 10000$,
  $s_0 = 1$, and $T = 1$ on canonical planar glued Wiener space, the candidate measure $Q^o$
  (`expOUMinimalEMM`) equals $P$ (`Q^o \sim P`), yet the exponential OU asset price $S_t$ is a
  strict local martingale satisfying $\mathbb{E}^{Q^o}[S_1] < 1 = S_0$.
* Consequently, $t \mapsto S_{t \wedge 1}$ is not a `Q^o`-martingale and `Q^o` fails to belong to
  the equivalent martingale measure class $\mathcal{M}^e$ (`IsEquivMartingaleMeasure`).

## Main declarations

* `Papers.«arxiv-2501.02396».expOU_rho_pos_strict_local_martingale_counterexample`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2501_02396

private noncomputable def ceRhoPosParams : ExpOUParams where
  μ := 0
  κ := 0
  θ := 0
  v := 0
  ρ := 1
  σ := 10000
  α := 1
  β := 1
  hσ := by norm_num
  hα := by norm_num
  hβ := by norm_num
  hρ := by norm_num

private lemma ceRhoPos_exp_three_lt : Real.exp 3 < 27 := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpow : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [hpow, show (27 : ℝ) = 3 ^ 3 by norm_num]
  exact pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)

private lemma ceRhoPos_ode_contradiction {B_val Y_val V_val : ℝ≥0 → ℝ}
    (hV_cont : Continuous V_val)
    (hY_eq : ∀ s : ℝ≥0, Y_val s = 10000 * Real.exp (V_val s))
    (hB_bdd : ∀ t ∈ Icc (0 : ℝ≥0) 1, |B_val t| ≤ 3)
    (hV_eq : ∀ t ∈ Icc (0 : ℝ≥0) 1,
      V_val t = B_val t + (∫ r in (0 : ℝ)..(t : ℝ), Y_val r.toNNReal) -
        ∫ s in (0 : ℝ)..(t : ℝ), V_val s.toNNReal) : False := by
  let f : ℝ → ℝ := fun s ↦ Y_val s.toNNReal - V_val s.toNNReal
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun s : ℝ ↦ Y_val s.toNNReal) := by
      simp_rw [hY_eq]
      exact continuous_const.mul (Real.continuous_exp.comp (hV_cont.comp continuous_real_toNNReal))
    exact h1.sub (hV_cont.comp continuous_real_toNNReal)
  let X : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, f s
  have hX_eq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      V_val r.toNNReal = X r + B_val r.toNNReal := by
    let r₀ : ℝ≥0 := r.toNNReal
    have hr₀_mem : r₀ ∈ Icc (0 : ℝ≥0) 1 := by
      refine ⟨zero_le, ?_⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]
      exact hr.2
    have hV := hV_eq r₀ hr₀_mem
    have hY_cont_r : Continuous (fun s : ℝ ↦ Y_val s.toNNReal) := by
      simp_rw [hY_eq]
      exact continuous_const.mul (Real.continuous_exp.comp (hV_cont.comp continuous_real_toNNReal))
    have hV_cont_r : Continuous (fun s : ℝ ↦ V_val s.toNNReal) :=
      hV_cont.comp continuous_real_toNNReal
    have hX_sub : X r = (∫ s in (0 : ℝ)..(r₀ : ℝ), Y_val s.toNNReal) -
        ∫ s in (0 : ℝ)..(r₀ : ℝ), V_val s.toNNReal := by
      dsimp only [X, f, r₀]
      rw [Real.coe_toNNReal r hr.1]
      exact intervalIntegral.integral_sub (hY_cont_r.intervalIntegrable 0 r)
        (hV_cont_r.intervalIntegrable 0 r)
    linarith
  have hX_deriv (r : ℝ) : HasDerivAt X (f r) r :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 r)
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  let g : ℝ → ℝ := fun r ↦ -Real.exp (-X r)
  let g' : ℝ → ℝ := fun r ↦ Real.exp (-X r) * f r
  have hg_deriv (r : ℝ) : HasDerivAt g (g' r) r := by
    have h1 := ((hX_deriv r).neg).exp.neg
    refine h1.congr_deriv ?_
    dsimp only [g']; simp only [Pi.neg_apply]; ring
  have hg'_cont : Continuous g' := by
    have hX_cont : Continuous X := intervalIntegral.continuous_primitive
      (fun a b ↦ hf_cont.intervalIntegrable a b) 0
    exact (Real.continuous_exp.comp hX_cont.neg).mul hf_cont
  have hftc : g 1 - g 0 = ∫ r in (0 : ℝ)..1, g' r :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hg_deriv r)
      (hg'_cont.intervalIntegrable 0 1)).symm
  have hg'_ge : ∀ r ∈ Icc (0 : ℝ) 1, (300 : ℝ) ≤ g' r := fun r hr ↦ by
    have hr₀_mem : r.toNNReal ∈ Icc (0 : ℝ≥0) 1 := by
      refine ⟨zero_le, ?_⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]
      exact hr.2
    have hBb : |B_val r.toNNReal| ≤ 3 := hB_bdd r.toNNReal hr₀_mem
    rw [abs_le] at hBb
    have hVr : V_val r.toNNReal = X r + B_val r.toNNReal := hX_eq r hr
    have hYr : Y_val r.toNNReal = 10000 * Real.exp (X r + B_val r.toNNReal) := by
      rw [hY_eq, hVr]
    have hexp_m3 : 1 / 27 ≤ Real.exp (-3) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 3) ceRhoPos_exp_three_lt.le
    have hY_lb : (10000 / 27 : ℝ) * Real.exp (X r) ≤ Y_val r.toNNReal := by
      rw [hYr, Real.exp_add]
      have h1 : Real.exp (-3) ≤ Real.exp (B_val r.toNNReal) := Real.exp_le_exp.mpr hBb.1
      calc (10000 / 27 : ℝ) * Real.exp (X r)
          = 10000 * (1 / 27) * Real.exp (X r) := by ring
        _ ≤ 10000 * Real.exp (-3) * Real.exp (X r) := by gcongr
        _ ≤ 10000 * Real.exp (B_val r.toNNReal) * Real.exp (X r) := by gcongr
        _ = 10000 * (Real.exp (X r) * Real.exp (B_val r.toNNReal)) := by ring
    have hlin : X r + 3 ≤ 70 * Real.exp (X r) := by
      have h1 := Real.add_one_le_exp (X r + 3)
      rw [Real.exp_add] at h1
      have h2 : Real.exp (X r) * Real.exp 3 ≤ Real.exp (X r) * 27 :=
        mul_le_mul_of_nonneg_left ceRhoPos_exp_three_lt.le (Real.exp_pos _).le
      have h3 : Real.exp (X r) * 27 ≤ 70 * Real.exp (X r) := by
        linarith [(Real.exp_pos (X r)).le]
      linarith
    have hf_lb : 300 * Real.exp (X r) ≤ f r := by
      dsimp only [f]
      rw [hVr]
      linarith [(Real.exp_pos (X r)).le]
    dsimp only [g']
    calc (300 : ℝ) = Real.exp (-X r) * (300 * Real.exp (X r)) := by
          rw [mul_comm (300 : ℝ), ← mul_assoc, ← Real.exp_add, neg_add_cancel,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (-X r) * f r := mul_le_mul_of_nonneg_left hf_lb (Real.exp_pos _).le
  have hint_ge : (300 : ℝ) ≤ ∫ r in (0 : ℝ)..1, g' r := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      intervalIntegrable_const (hg'_cont.intervalIntegrable 0 1) hg'_ge
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using h1
  have hX0 : X 0 = 0 := by simp [X]
  have hg0 : g 0 = -1 := by simp [g, hX0]
  have hcontra : Real.exp (-X 1) ≤ -299 := by
    dsimp only [g] at hftc
    rw [hX0, neg_zero, Real.exp_zero] at hftc
    linarith
  linarith [Real.exp_pos (-X 1)]

/-- **Counterexample to Theorem 7.1 (`Sonin_03.01.2025.tex:448-462`) for $\rho > 0$**:
on canonical planar glued Wiener space (`Fin 2 → ℕ → C(unitInterval, ℝ)`) with `ρ = 1 > 0`,
`μ = κ = θ = v = 0`, `α = β = 1`, `σ = 10000`, `s₀ = 1`, and horizon `T = 1`, the candidate
density gives an equivalent probability measure `Q₀ = P`, yet the asset price `S` is a strict
local martingale with `∫ ω, S 1 ω ∂Q₀ < 1`, so `S (min · 1)` is not a `Q₀`-martingale and
`Q₀ ∉ ℳ^e`. -/
theorem expOU_rho_pos_strict_local_martingale_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (p : ExpOUParams) (B W : ℝ≥0 → Ω → ℝ)
      (hBW : IsFilteredCorrelatedBrownian ℱ p.ρ B W P),
      Nontrivial Ω ∧
      0 < p.ρ ∧
      (∀ ω, Continuous (fun t ↦ B t ω)) ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      let hB := hBW.isFilteredPreBrownianReal_fst
      let S := expOUAssetPrice p 1 hB W
      let Q₀ := expOUMinimalEMM p P hB 1
      IsProbabilityMeasure Q₀ ∧ Q₀ ≪ P ∧ P ≪ Q₀ ∧
      ∫ ω, S 1 ω ∂Q₀ < 1 ∧
      ¬ Martingale (fun t ω ↦ S (min t 1) ω) ℱ Q₀ ∧
      ¬ IsEquivMartingaleMeasure ℱ P 1 {S} Q₀ := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 2)
  let X := piGluedWienerProcess (Fin 2)
  let B : ℝ≥0 → Ω → ℝ := X 0
  let p : ExpOUParams := ceRhoPosParams
  have hX_meas : ∀ t : ℝ≥0, StronglyMeasurable (fun (ω : Ω) (i : Fin 2) ↦ X i t ω) := fun t ↦
    (measurable_pi_iff.mpr fun i ↦
      (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural _ hX_meas
  have hind := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hc_all : ∀ i : Fin 2, ∀ ω : Ω, Continuous (X i · ω) := fun i ω ↦
    continuous_gluedWienerProcess (ω i)
  have hBW0 : IsFilteredCorrelatedBrownian ℱ 1 B (correlatedBMCoord 1 X) P :=
    hind.isFilteredCorrelatedBrownian_correlatedBMCoord
      (fun i ↦ .of_forall (hc_all i)) (by norm_num)
  have hcoord_eq : correlatedBMCoord 1 X = B := by
    ext t ω; simp [correlatedBMCoord_apply, B]
  rw [hcoord_eq] at hBW0
  have hBW : IsFilteredCorrelatedBrownian ℱ p.ρ B B P := hBW0
  have hcB_all : ∀ ω : Ω, Continuous (fun t ↦ B t ω) := hc_all 0
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := .of_forall hcB_all
  have hP_prob : IsProbabilityMeasure P := hBW.isProbabilityMeasure
  let hB := hBW.isFilteredPreBrownianReal_fst
  let S := expOUAssetPrice p 1 hB B
  let Q₀ := expOUMinimalEMM p P hB 1
  have hQ₀_eq_P : Q₀ = P := by
    have hzero :
        (fun (t : ℝ≥0) (_ : Ω) ↦ -expOUMarketPriceOfRisk p (t : ℝ)) = (0 : ℝ≥0 → Ω → ℝ) := by
      ext t ω; simp [expOUMarketPriceOfRisk_apply, p, ceRhoPosParams]
    have hZ_ae : expOUMinimalEMMDensity p hB 1 =ᵐ[P] 1 := by
      rw [expOUMinimalEMMDensity_def, hzero]
      exact (hB.stochasticExp_zero_indist hcB).ae_eq_eval 1
    dsimp only [Q₀]
    rw [expOUMinimalEMM_def, girsanovMeasure_def]
    calc P.withDensity (fun ω ↦ ENNReal.ofReal (expOUMinimalEMMDensity p hB 1 ω))
        = P.withDensity (fun _ ↦ ENNReal.ofReal 1) :=
          withDensity_congr_ae (hZ_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
      _ = P := by simp
  let V : ℝ≥0 → Ω → ℝ := expOUVolatilityLog p B
  let Y : ℝ≥0 → Ω → ℝ := expOUStochasticVol p B
  have hB_adap : StronglyAdapted ℱ B := fun t ↦ (hB.adapted t).stronglyMeasurable
  have hV_adap : StronglyAdapted ℱ V := stronglyAdapted_expOUVolatilityLog p hB_adap hcB_all
  have hV_pred : IsStronglyPredictable ℱ V :=
    isStronglyPredictable_expOUVolatilityLog p hB_adap hcB_all
  have hV_cont : ∀ ω, Continuous (fun t ↦ V t ω) := fun ω ↦
    continuous_expOUVolatilityLog p (hcB_all ω)
  have hY_pred : IsStronglyPredictable ℱ Y :=
    (Real.continuous_exp.comp_stronglyMeasurable hV_pred).const_mul p.σ
  have hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω) := fun ω ↦
    continuous_expOUStochasticVol p (hcB_all ω)
  have hY_loc : LocallyBrownianIntegrable ℱ P Y :=
    locallyBrownianIntegrable_of_stronglyPredictable_continuous hY_pred hY_cont
  let Z := hB.stochasticExp Y
  have hSZ_eq (ω : Ω) : S 1 ω = Z 1 ω := by
    dsimp only [S, Z]
    rw [expOUAssetPrice_apply, hB.stochasticExp_apply, itoQuadVar_apply]
    have hint_eq : (∫ s in Ioc (0 : ℝ≥0) 1,
        ((p.μ + p.κ * (s : ℝ)) * Real.exp (V s ω) -
          (1 / 2 : ℝ) * (p.σ * Real.exp (V s ω)) ^ 2) ∂nnvolume) =
        -((1 / 2 : ℝ) * ∫ s in Ioc (0 : ℝ≥0) 1, (Y s ω) ^ 2 ∂nnvolume) := by
      have heq : (fun s : ℝ≥0 ↦ (p.μ + p.κ * (s : ℝ)) * Real.exp (V s ω) -
          (1 / 2 : ℝ) * (p.σ * Real.exp (V s ω)) ^ 2) =
          fun s : ℝ≥0 ↦ -(1 / 2 : ℝ) * (Y s ω) ^ 2 := by
        ext s; simp [p, ceRhoPosParams, Y, expOUStochasticVol_apply, V]
      rw [heq, integral_const_mul]; ring
    rw [hint_eq, one_mul]
    rw [show (fun s ω' ↦ p.σ * Real.exp (expOUVolatilityLog p B s ω')) = Y from rfl]
    congr 1; ring
  have hZ1_int : Integrable (Z 1) P := (hB.supermartingale_stochasticExp hcB hY_loc).integrable 1
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ hittingAfter V (Ici ((n : ℝ) + 1)) 0
  let En : ℕ → Set Ω := fun n ↦ {ω | τ n ω ≤ (1 : WithTop ℝ≥0)}
  have hτ_st (n : ℕ) : IsStoppingTime ℱ (τ n) :=
    Adapted.isStoppingTime_hittingAfter_of_isClosed (fun t ↦ (hV_adap t).measurable)
      hV_cont isClosed_Ici 0
  have hEn_meas (n : ℕ) : MeasurableSet (En n) := ℱ.le 1 _ (hτ_st n 1)
  have hbound_n (n : ℕ) :
      ∫ ω in (En n)ᶜ, Z 1 ω ∂P ≤ 4 / 9 := by
    let Mn : ℝ := (n : ℝ) + 1
    let σn : Ω → WithTop ℝ≥0 := fun ω ↦ τ n ω ⊓ (1 : WithTop ℝ≥0)
    have hσn : IsStoppingTime ℱ σn := (hτ_st n).min (isStoppingTime_const ℱ 1)
    let Yn : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ σn ω then Y s ω else 0
    have hYn_pred : IsStronglyPredictable ℱ Yn := hY_pred.ite_le hσn
    let Kn : ℝ := p.σ * Real.exp Mn
    have hKn_nn : 0 ≤ Kn := (mul_pos p.hσ (Real.exp_pos _)).le
    have hYn_bdd (s : ℝ≥0) (ω : Ω) : |Yn s ω| ≤ Kn := by
      dsimp only [Yn]
      split_ifs with hs
      · have hV_le : V s ω ≤ Mn := by
          by_contra hgt
          push Not at hgt
          have hV0_lt : V 0 ω < Mn := by
            change expOUVolatilityLog p B 0 ω < Mn
            rw [expOUVolatilityLog_zero]
            have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            dsimp only [Mn, p, ceRhoPosParams]; linarith
          have hcont_r : Continuous (fun x : ℝ ↦ V x.toNNReal ω) :=
            (hV_cont ω).comp continuous_real_toNNReal
          have him := intermediate_value_Icc s.coe_nonneg hcont_r.continuousOn
          have hmem : Mn ∈ Icc (V (0 : ℝ).toNNReal ω) (V (s : ℝ).toNNReal ω) := by
            simp only [Real.toNNReal_zero, Real.toNNReal_coe]; exact ⟨hV0_lt.le, hgt.le⟩
          obtain ⟨u, hu, hu_eq⟩ := him hmem
          let u₀ : ℝ≥0 := u.toNNReal
          have hu₀_coe : (u₀ : ℝ) = u := Real.coe_toNNReal u hu.1
          have hu₀_eq : V u₀ ω = Mn := hu_eq
          have hu₀_lt : u₀ < s := by
            refine lt_of_le_of_ne (NNReal.coe_le_coe.mp (hu₀_coe ▸ hu.2)) ?_
            intro heq; rw [heq] at hu₀_eq; linarith
          have hhit : τ n ω ≤ (u₀ : WithTop ℝ≥0) :=
            hittingAfter_le_of_mem zero_le (show V u₀ ω ∈ Ici Mn from hu₀_eq.ge)
          exact (hs.trans inf_le_left).not_gt (hhit.trans_lt (WithTop.coe_lt_coe.mpr hu₀_lt))
        change |Y s ω| ≤ Kn
        rw [show Y s ω = p.σ * Real.exp (V s ω) from rfl,
          abs_of_pos (mul_pos p.hσ (Real.exp_pos _))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hV_le) p.hσ.le
      · simpa only [abs_zero] using hKn_nn
    have hYn_loc : LocallyBrownianIntegrable ℱ P Yn :=
      (brownianIntegrable_of_isStronglyPredictable_bdd hYn_pred Kn
        hYn_bdd).locallyBrownianIntegrable
    let Zn := hB.stochasticExp Yn
    let Rn := girsanovMeasure P Zn 1
    obtain ⟨hmart_Zn, hZn_one, _⟩ :=
      hB.martingale_stochasticExp_of_bdd hcB hYn_pred hKn_nn hYn_bdd
    obtain ⟨hRn_prob, hRnP, _, hBn, hBn_bm⟩ :=
      hB.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc hcB hYn_loc
        (fun s _ ω ↦ hYn_bdd s ω)
    let Bn : ℝ≥0 → Ω → ℝ := girsanovDrift B Yn 1
    change IsFilteredPreBrownianReal ℱ Bn Rn at hBn
    change IsBrownianReal Bn Rn at hBn_bm
    have : IsProbabilityMeasure Rn := hRn_prob
    have hZn_int : Integrable (Zn 1) P := hmart_Zn.integrable 1
    have hZn_nn : 0 ≤ᵐ[P] Zn 1 := .of_forall fun ω ↦ (hB.stochasticExp_pos Yn 1 ω).le
    have hAn_eq : ∫ ω in (En n)ᶜ, Zn 1 ω ∂P = ∫ ω in (En n)ᶜ, Z 1 ω ∂P := by
      refine setIntegral_congr_ae (hEn_meas n).compl ?_
      filter_upwards [(hB.stoppedProcess_stochasticExp_indist hcB hY_loc hσn).ae_eq_eval 1]
        with ω hstop hωA
      have h1_lt : (1 : WithTop ℝ≥0) < τ n ω := lt_of_not_ge hωA
      have h1_le_σ : (1 : WithTop ℝ≥0) ≤ σn ω := le_inf h1_lt.le le_rfl
      rw [stoppedProcess_eq_of_le h1_le_σ] at hstop; exact hstop.symm
    have hEn_eq : ∫ ω in En n, Zn 1 ω ∂P = Rn.real (En n) := by
      have h1 := setIntegral_girsanovMeasure_eq hZn_int.aestronglyMeasurable.aemeasurable
        hZn_nn (hEn_meas n) (fun _ ↦ (1 : ℝ))
      simpa [Rn, smul_eq_mul, mul_one, setIntegral_const] using h1.symm
    let Ssup (ω : Ω) : ℝ := sSup ((fun s ↦ |Bn s ω|) '' Icc 0 1)
    have hS_memLp : MemLp Ssup 2 Rn :=
      hBn.martingale.memLp_sSup_abs_Icc hBn_bm.2 1 (hBn.memLp_eval (p := 2) 1 (by simp))
    have hS_sq_le : ∫ ω, Ssup ω ^ 2 ∂Rn ≤ 4 := by
      have hdoob := hBn.martingale.integral_sq_sSup_abs_Icc_le hBn_bm.2 1
        (hBn.memLp_eval (p := 2) 1 (by simp))
      have hBn_var : ∫ ω, Bn 1 ω ^ 2 ∂Rn = 1 := by
        have hv := (hBn.hasLaw_eval 1).variance_eq
        rw [variance_eq_sub (hBn.memLp_eval (p := 2) 1 (by simp)), hBn.integral_eval,
          variance_id_gaussianReal] at hv
        simpa [Bn, Rn] using hv
      rw [hBn_var, mul_one] at hdoob
      exact hdoob
    let Ssup' : Ω → ℝ := hS_memLp.aestronglyMeasurable.mk Ssup
    have hS_ae : Ssup =ᵐ[Rn] Ssup' := hS_memLp.aestronglyMeasurable.ae_eq_mk
    let Fn : Set Ω := {ω | 3 < Ssup' ω}
    have hFn_meas : MeasurableSet Fn :=
      hS_memLp.aestronglyMeasurable.measurable_mk measurableSet_Ioi
    have hBn_cont_ae : ∀ᵐ ω ∂Rn, Continuous (fun t ↦ Bn t ω) := hBn_bm.2
    have hB0_ae : ∀ᵐ ω ∂Rn, B 0 ω = 0 := hRnP hB.eval_zero_ae_eq_zero
    have hEn_compl_sub : ∀ᵐ ω ∂Rn, ω ∈ (En n)ᶜ → ω ∈ Fn := by
      filter_upwards [hBn_cont_ae, hB0_ae, hS_ae] with ω hcBnω hB0ω hSω hnotEn
      change 3 < Ssup' ω
      rw [← hSω]
      by_contra hle
      push Not at hle
      have hB_bdd : ∀ t ∈ Icc (0 : ℝ≥0) 1, |Bn t ω| ≤ 3 := fun t ht ↦ by
        have hbdd_set : BddAbove ((fun s ↦ |Bn s ω|) '' Icc 0 1) :=
          (isCompact_Icc.image hcBnω.abs).bddAbove
        exact (le_csSup hbdd_set ⟨t, ht, rfl⟩).trans hle
      have h1_lt : (1 : WithTop ℝ≥0) < τ n ω := lt_of_not_ge hnotEn
      have hV_eq : ∀ t ∈ Icc (0 : ℝ≥0) 1,
          V t ω = Bn t ω + (∫ r in (0 : ℝ)..(t : ℝ), Y r.toNNReal ω) -
            ∫ s in (0 : ℝ)..(t : ℝ), V s.toNNReal ω := fun t ht ↦ by
        have hBt_eq : B t ω = Bn t ω + ∫ r in (0 : ℝ)..(t : ℝ), Y r.toNNReal ω := by
          have h1 : Bn t ω = B t ω - ∫ r in Ioc 0 t, Yn r ω ∂nnvolume := by
            simp [Bn, girsanovDrift_apply, min_eq_left ht.2]
          have h2 : ∫ r in Ioc 0 t, Yn r ω ∂nnvolume = ∫ r in Ioc 0 t, Y r ω ∂nnvolume := by
            refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
            have hr_le : (r : WithTop ℝ≥0) ≤ σn ω :=
              le_inf ((WithTop.coe_le_coe.mpr (hr.2.trans ht.2)).trans h1_lt.le)
                (WithTop.coe_le_coe.mpr (hr.2.trans ht.2))
            exact ite_eq_left hr_le
          have h3 : ∫ r in Ioc 0 t, Y r ω ∂nnvolume =
              ∫ r in (0 : ℝ)..(t : ℝ), Y r.toNNReal ω := by
            have h3' : ∫ r in Ioc 0 t, Y r ω ∂nnvolume =
                ∫ r in Ioc 0 t, Y (r : ℝ).toNNReal ω ∂nnvolume :=
              setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by simp
            rw [h3', integral_Ioc_nnvolume_eq_interval (fun r : ℝ ↦ Y r.toNNReal ω) t]
          linarith
        have hV_int := expOUVolatilityLog_eq_integral p (hcB_all ω) t
        have hV_simp : V t ω = B t ω - ∫ s in (0 : ℝ)..(t : ℝ), V s.toNNReal ω := by
          change expOUVolatilityLog p B t ω = _
          rw [hV_int, hB0ω]
          have hcongr : (∫ s in (0 : ℝ)..(t : ℝ), p.θ - p.α * expOUVolatilityLog p B s.toNNReal ω) =
              -∫ s in (0 : ℝ)..(t : ℝ), V s.toNNReal ω := by
            rw [← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            simp [p, ceRhoPosParams, V]
          rw [hcongr]
          simp only [p, ceRhoPosParams, sub_zero, one_mul, zero_add]
          ring
        linarith
      exact ceRhoPos_ode_contradiction (Y_val := fun s ↦ Y s ω) (V_val := fun s ↦ V s ω)
        (hV_cont ω) (fun s ↦ by simp [Y, expOUStochasticVol_apply, p, ceRhoPosParams, V])
        hB_bdd hV_eq
    have hRn_compl_le : Rn.real (En n)ᶜ ≤ Rn.real Fn := by
      have hle_m : Rn (En n)ᶜ ≤ Rn Fn := measure_mono_ae hEn_compl_sub
      exact ENNReal.toReal_mono (measure_ne_top Rn Fn) hle_m
    have hFn_prob : Rn.real Fn ≤ 4 / 9 := by
      have h9 : 9 * Rn.real Fn ≤ 4 := by
        have hconst : 9 * Rn.real Fn = ∫ _ in Fn, (9 : ℝ) ∂Rn := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        have hS'_sq_int : Integrable (fun ω ↦ Ssup' ω ^ 2) Rn :=
          (hS_memLp.ae_eq hS_ae).integrable_sq
        have hmono : ∫ _ in Fn, (9 : ℝ) ∂Rn ≤ ∫ ω in Fn, Ssup' ω ^ 2 ∂Rn := by
          refine integral_mono_ae (integrableOn_const (measure_ne_top Rn Fn))
            hS'_sq_int.integrableOn ((ae_restrict_mem hFn_meas).mono fun ω hω ↦ ?_)
          change (3 : ℝ) < Ssup' ω at hω
          nlinarith
        have hle_tot : ∫ ω in Fn, Ssup' ω ^ 2 ∂Rn ≤ ∫ ω, Ssup' ω ^ 2 ∂Rn :=
          setIntegral_le_integral hS'_sq_int (.of_forall fun _ ↦ sq_nonneg _)
        have hsq_eq : ∫ ω, Ssup' ω ^ 2 ∂Rn = ∫ ω, Ssup ω ^ 2 ∂Rn :=
          integral_congr_ae (hS_ae.symm.mono fun ω h ↦ by simp [h])
        linarith
      linarith
    have hRn_En_ge : 5 / 9 ≤ Rn.real (En n) := by
      have hsum_m : Rn.real (En n) + Rn.real (En n)ᶜ = 1 := by
        rw [← measureReal_union (disjoint_compl_right) (hEn_meas n).compl,
          union_compl_self, probReal_univ]
      linarith
    have hsum := integral_add_compl (hEn_meas n).compl hZn_int
    rw [compl_compl, hAn_eq, hEn_eq, hZn_one 1] at hsum
    linarith
  have htend_En : Tendsto (fun n : ℕ ↦ ∫ ω in En n, Z 1 ω ∂P) atTop (𝓝 0) := by
    have heq (n : ℕ) : ∫ ω in En n, Z 1 ω ∂P = ∫ ω, (En n).indicator (Z 1) ω ∂P :=
      (integral_indicator (hEn_meas n)).symm
    simp_rw [heq]
    rw [← (by simp : ∫ _ : Ω, (0 : ℝ) ∂P = 0)]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ Z 1 ω)
      (fun n ↦ hZ1_int.aestronglyMeasurable.indicator (hEn_meas n)) hZ1_int
      (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
    · rw [norm_indicator_eq_indicator_norm]
      dsimp only [Z]
      simp only [Real.norm_eq_abs, abs_of_pos (hB.stochasticExp_pos Y 1 _)]
      by_cases hω : ω ∈ En n
      · rw [indicator_of_mem hω]
      · rw [indicator_of_notMem hω]; exact hB.stochasticExp_nonneg Y 1 ω
    · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).exists_bound_of_continuousOn
        (hV_cont ω).continuousOn
      obtain ⟨N, hN⟩ := exists_nat_gt M
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hnot : ω ∉ En n := by
        dsimp only [En, τ]
        rw [mem_ofPred_eq, show (1 : WithTop ℝ≥0) = ((1 : ℝ≥0) : WithTop ℝ≥0) from rfl,
          isClosed_Ici.hittingAfter_le_iff (hV_cont ω)]
        rintro ⟨t, ht, ht_ge⟩
        have h1 : V t ω ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM t ht)
        have h2 : M < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
        change (n : ℝ) + 1 ≤ V t ω at ht_ge
        linarith
      simp [hnot]
  obtain ⟨N, hN⟩ := (htend_En.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9))).exists
  have hS_lt : ∫ ω, S 1 ω ∂Q₀ < 1 := by
    rw [hQ₀_eq_P, show S 1 = Z 1 from funext hSZ_eq]
    have hsum := integral_add_compl (hEn_meas N).compl hZ1_int
    rw [compl_compl] at hsum
    linarith [hbound_n N]
  have hnot_mart : ¬ Martingale (fun t ω ↦ S (min t 1) ω) ℱ Q₀ := by
    intro hmart
    rw [hQ₀_eq_P] at hmart
    have hset := hmart.setIntegral_eq (zero_le (a := (1 : ℝ≥0))) MeasurableSet.univ
    simp only [Measure.restrict_univ, min_eq_left (zero_le (a := (1 : ℝ≥0))), min_self] at hset
    have hS0 : (fun ω ↦ S 0 ω) =ᵐ[P] 1 :=
      expOUAssetPrice_zero_ae_eq p 1 hB hcB hB_adap hcB_all
    have h1 : ∫ ω, S 0 ω ∂P = 1 := by
      rw [integral_congr_ae hS0]
      simp only [Pi.one_apply, integral_const, smul_eq_mul, probReal_univ, mul_one]
    rw [hQ₀_eq_P] at hS_lt
    linarith
  have hnot_emm : ¬ IsEquivMartingaleMeasure ℱ P 1 {S} Q₀ := by
    intro hemm
    exact hnot_mart (hemm.1.2.2 S (mem_singleton S))
  have hQ₀_prob : IsProbabilityMeasure Q₀ := by rw [hQ₀_eq_P]; exact hP_prob
  have hQ₀P : Q₀ ≪ P := by rw [hQ₀_eq_P]
  have hPQ₀ : P ≪ Q₀ := by rw [hQ₀_eq_P]
  exact ⟨Ω, inferInstance, ℱ, P, p, B, B, hBW, inferInstance, by norm_num [p, ceRhoPosParams],
    hcB_all, hcB_all, hQ₀_prob, hQ₀P, hPQ₀, hS_lt, hnot_mart, hnot_emm⟩

end Papers.arxiv_2501_02396

end
