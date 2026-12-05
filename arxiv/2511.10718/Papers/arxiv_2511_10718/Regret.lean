module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bracale, Moulinath Banerjee, Cong
   Shi, Yuekai Sun, "Online Price Competition under Generalized Linear Demands",
   arXiv:2511.10718 (v1), https://arxiv.org/abs/2511.10718. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10718.Concentration
public import Papers.arxiv_2511_10718.Contraction
public import Papers.arxiv_2511_10718.Defs
public import Papers.arxiv_2511_10718.GameAndNoise
public import Papers.arxiv_2511_10718.RegretBounds
public import Papers.arxiv_2511_10718.TechnicalLemmas

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Theorem 4.1: Cumulative Regret and Nash Convergence Rates of PML-GLUCB

Formalization of Theorem 4.1 (`\label{theorem_regret_SW}`, `\eqref{eq:conv_sum_NE}`,
`main.tex:412-420`) and its asymptotic rate derivation (`main.tex:886-924`) from Bracale,
Banerjee, Shi, and Sun (`arXiv:2511.10718v1`):
1. `theorem_regret_pml_glucb`: $C_0 + C_1 N^2 \sqrt{T} \log T$ individual regret and cumulative
   squared Nash-equilibrium distance bounds uniformly across horizons $T \ge 2$, regularizations
   $\max_j c_{\mu_j} B_p^2 \le \lambda \le c_\lambda N \log T$, and trajectories satisfying
   cumulative price-variation control, with $T$-independent constants $C_0, C_1 > 0$.
2. `theorem_regret_pml_glucb_unconditional`: variation-explicit unconditional rate
   $C_0 + C_1 \bigl(N^2 \sqrt{T} \log T + \sqrt{\frac{N \log T}{\lambda}} \,
   \mathbb{E}[\sum_{t=0}^{T-1}\sum_{j\in[N]} |p_j^{(t+1)} - p_j^{(t)}|]\bigr)$ without
   price-variation assumptions.

## Source correspondence & formalization notes

`main.tex` (`arXiv:2511.10718v1`): Section 4 (lines 412-420) and
Appendix D (lines 886-924). See `Papers/arxiv_2511_10718/README.md` (`## Formalization Notes`)
for `confRadiusLiteral` (`Proposition 4.2`), simultaneous-move variation (`Lemma D.2`), and
interior best-response regularity (`\eqref{eq:rev_diff}`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2511_10718

/-! ### Theorem 4.1: Cumulative Regret and Nash Convergence Rates -/

section TheoremFourOne

variable {N : ℕ}

private lemma cMu_inf_pos [NeZero N] {U : Fin N → Set ℝ} (link : SmoothLink N U) :
    0 < Finset.univ.inf' Finset.univ_nonempty link.cMu :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ link.cMu_pos j

private lemma cMu_inf_le_sup [NeZero N] {U : Fin N → Set ℝ} (link : SmoothLink N U) :
    Finset.univ.inf' Finset.univ_nonempty link.cMu ≤
      Finset.univ.sup' Finset.univ_nonempty link.cMu :=
  let j0 : Fin N := ⟨0, NeZero.pos N⟩
  (Finset.inf'_le _ (Finset.mem_univ j0)).trans (Finset.le_sup' _ (Finset.mem_univ j0))

private lemma lam_ge_cMin_mul_bP_sq [NeZero N] {U : Fin N → Set ℝ} (link : SmoothLink N U)
    {bP lam : ℝ} (hreg : ∀ j, link.cMu j * bP ^ 2 ≤ lam) :
    Finset.univ.inf' Finset.univ_nonempty link.cMu * bP ^ 2 ≤ lam :=
  let j0 : Fin N := ⟨0, NeZero.pos N⟩
  (mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j0)) (sq_nonneg _)).trans (hreg j0)

/-- Lower bound $1 / 2 \le \log 2$ derived from $1 - 1 / 2 \le e^{-1 / 2}$. -/
lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; simp)
  exact (Real.log_exp (1 / 2 : ℝ)).symm.le.trans (Real.log_le_log (Real.exp_pos _) (by linarith))

private lemma log_one_add_mul_le_const_mul_log_of_two_le {a : ℝ} (ha : 0 ≤ a)
    {T : ℕ} (hT : 2 ≤ T) :
    Real.log (1 + a * (T : ℝ)) ≤ (2 * a + 1) * Real.log (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hlogT_ge := half_le_log_two.trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast hT : (2 : ℝ) ≤ (T : ℝ)))
  have h1a : 1 + a ≤ (T : ℝ) ^ (2 * a) :=
    (by linarith [Real.add_one_le_exp a] : 1 + a ≤ Real.exp a).trans
      ((Real.exp_le_exp.mpr (by nlinarith : a ≤ (2 * a) * Real.log (T : ℝ))).trans_eq
        (by rw [Real.rpow_def_of_pos hT_pos, mul_comm]))
  have hprod : 1 + a * (T : ℝ) ≤ (T : ℝ) ^ (2 * a + 1) :=
    (by rw [add_mul, one_mul]; linarith : 1 + a * (T : ℝ) ≤ (1 + a) * (T : ℝ)).trans
      ((mul_le_mul_of_nonneg_right h1a hT_pos.le).trans_eq
        (by rw [Real.rpow_add hT_pos, Real.rpow_one]))
  exact (Real.log_le_log (by positivity) hprod).trans_eq (Real.log_rpow hT_pos _)

private lemma rpow_neg_gamma_bounds {gamma : ℝ} (hgamma : 1 < gamma) {T : ℕ} (hT : 2 ≤ T) :
    0 < (T : ℝ) ^ (-gamma) ∧ (T : ℝ) ^ (-gamma) < 1 ∧ (T : ℝ) * (T : ℝ) ^ (-gamma) ≤ 1 := by
  have hT_gt1 : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 1 < T)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  refine ⟨Real.rpow_pos_of_pos hT_pos _, Real.rpow_lt_one_of_one_lt_of_neg hT_gt1 (by linarith), ?_⟩
  rw [show (T : ℝ) * (T : ℝ) ^ (-gamma) = (T : ℝ) ^ (1 + -gamma) by
    rw [Real.rpow_add hT_pos, Real.rpow_one]]
  exact Real.rpow_le_one_of_one_le_of_nonpos hT_gt1.le (by linarith)

private lemma log_one_add_cMax_div_le [NeZero N] {cMin cMax bP lam : ℝ}
    (hcMin : 0 < cMin) (hcMax_nn : 0 ≤ cMax) (hbP_pos : 0 < bP)
    {T : ℕ} (hT : 2 ≤ T) (hlam_lo : cMin * bP ^ 2 ≤ lam) :
    Real.log (1 + cMax * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam)) ≤
      (2 * (cMax / cMin) + 1) * Real.log (T : ℝ) := by
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have harg_le : cMax * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam) ≤ (cMax / cMin) * (T : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (hlam_lo.trans (le_mul_of_one_le_left hlam_pos.le hN_ge1))).trans_eq (by field_simp)
  exact (Real.log_le_log (by positivity) (by linarith)).trans
    (log_one_add_mul_le_const_mul_log_of_two_le (div_nonneg hcMax_nn hcMin.le) hT)

private noncomputable def kRhoConst [NeZero N] (pMax : Fin N → ℝ) (B : BoundedParamSpace N)
    {U : Fin N → Set ℝ} (link : SmoothLink N U) (gamma cLam : ℝ) : ℝ :=
  let cMin := Finset.univ.inf' Finset.univ_nonempty link.cMu
  let cMax := Finset.univ.sup' Finset.univ_nonempty link.cMu
  let lMax := Finset.univ.sup' Finset.univ_nonempty link.lMu
  let bThetaMax := Finset.univ.sup' Finset.univ_nonempty B.thetaBound
  (2 * lMax / cMin) * (Real.sqrt lMax * Real.sqrt (2 * (1 + gamma) + (2 * (cMax / cMin) + 1)) +
    bThetaMax * Real.sqrt (cMax * cLam)) * priceNormBound pMax

private lemma kRhoConst_nonneg [NeZero N] (pMax : Fin N → ℝ) (B : BoundedParamSpace N)
    {U : Fin N → Set ℝ} (link : SmoothLink N U) (gamma cLam : ℝ) :
    0 ≤ kRhoConst pMax B link gamma cLam := by
  let j0 : Fin N := ⟨0, NeZero.pos N⟩
  have hcMin := cMu_inf_pos link; have hp := priceNormBound_nonneg pMax
  have hlMax := (link.lMu_pos j0).le.trans (Finset.le_sup' link.lMu (Finset.mem_univ j0))
  have hbTheta := (B.thetaBound_pos j0).le.trans (Finset.le_sup' B.thetaBound (Finset.mem_univ j0))
  dsimp only [kRhoConst]; positivity

private lemma rhoMax_le_const_mul_sqrt_n_log [NeZero N] {pMin pMax : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (hp : ∀ i, pMin i ≤ pMax i) (B : BoundedParamSpace N)
    {U : Fin N → Set ℝ} (link : SmoothLink N U) {gamma cLam : ℝ} (hgamma : 1 < gamma)
    (hcLam : 0 < cLam) (hpMax_pos : 0 < priceNormBound pMax) {T : ℕ} (hT : 2 ≤ T) {lam : ℝ}
    (hlam_lo : (Finset.univ.inf' Finset.univ_nonempty link.cMu) * priceNormBound pMax ^ 2 ≤ lam)
    (hlam_hi : lam ≤ cLam * (N : ℝ) * Real.log (T : ℝ)) :
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦
      rhoScaled N T T (link.lMu j) (link.cMu j) (B.thetaBound j)
        (priceNormBound pMax) lam ((T : ℝ) ^ (-gamma)) * pMax j) ≤
    kRhoConst pMax B link gamma cLam * Real.sqrt ((N : ℝ) * Real.log (T : ℝ)) := by
  set cMin := Finset.univ.inf' Finset.univ_nonempty link.cMu
  set cMax := Finset.univ.sup' Finset.univ_nonempty link.cMu
  set lMax := Finset.univ.sup' Finset.univ_nonempty link.lMu
  set bThetaMax := Finset.univ.sup' Finset.univ_nonempty B.thetaBound
  have hN : 0 < N := NeZero.pos N; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcMin_pos := cMu_inf_pos link; have hcMax_pos := hcMin_pos.trans_le (cMu_inf_le_sup link)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  have hlMax := Finset.le_sup' link.lMu (Finset.mem_univ j)
  have hl_j := (link.lMu_pos j).le; have hc_j := (link.cMu_pos j).le
  have hcMin_le := Finset.inf'_le link.cMu (Finset.mem_univ j)
  have hcMax := Finset.le_sup' link.cMu (Finset.mem_univ j)
  have hbThetaMax := Finset.le_sup' B.thetaBound (Finset.mem_univ j)
  have hlog_div : Real.log ((T : ℝ) / ((T : ℝ) ^ (-gamma))) = (1 + gamma) * Real.log (T : ℝ) := by
    rw [show (T : ℝ) / ((T : ℝ) ^ (-gamma)) = (T : ℝ) ^ (1 + gamma) by
      rw [Real.rpow_neg hT_pos.le, div_inv_eq_mul, Real.rpow_add hT_pos, Real.rpow_one, mul_comm],
      Real.log_rpow hT_pos]
  have hlog2_le : Real.log (1 + link.cMu j * priceNormBound pMax ^ 2 * (T : ℝ) / ((N : ℝ) * lam)) ≤
      (2 * (cMax / cMin) + 1) * Real.log (T : ℝ) :=
    (Real.log_le_log (by positivity) (by gcongr)).trans
      (log_one_add_cMax_div_le (N := N) hcMin_pos hcMax_pos.le hpMax_pos hT hlam_lo)
  have hsum_log : 2 * Real.log ((T : ℝ) / ((T : ℝ) ^ (-gamma))) +
      (N : ℝ) * Real.log (1 + link.cMu j * priceNormBound pMax ^ 2 * (T : ℝ) / ((N : ℝ) * lam)) ≤
      (2 * (1 + gamma) + (2 * (cMax / cMin) + 1)) * ((N : ℝ) * Real.log (T : ℝ)) := by
    have h2g := mul_le_mul_of_nonneg_right hN_ge1
      (by positivity : 0 ≤ 2 * ((1 + gamma) * Real.log (T : ℝ)))
    have hNlog := mul_le_mul_of_nonneg_left hlog2_le hN_pos.le; rw [hlog_div]; linarith
  have hsqrt1 : confRadiusScaled N T T (link.lMu j) (link.cMu j) (priceNormBound pMax)
      lam ((T : ℝ) ^ (-gamma)) ≤
      Real.sqrt lMax * Real.sqrt (2 * (1 + gamma) + (2 * (cMax / cMin) + 1)) *
        Real.sqrt ((N : ℝ) * Real.log (T : ℝ)) := by
    rw [confRadiusScaled_def]; exact (mul_le_mul (Real.sqrt_le_sqrt hlMax)
      (Real.sqrt_le_sqrt hsum_log) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (by rw [Real.sqrt_mul (by positivity), mul_assoc])
  have hsqrt2 : B.thetaBound j * Real.sqrt (link.cMu j * lam) ≤
      bThetaMax * Real.sqrt (cMax * cLam) * Real.sqrt ((N : ℝ) * Real.log (T : ℝ)) :=
    (mul_le_mul hbThetaMax (Real.sqrt_le_sqrt ((mul_le_mul hcMax hlam_hi hlam_pos.le
      hcMax_pos.le).trans_eq (by ring : cMax * (cLam * (N : ℝ) * Real.log (T : ℝ)) =
        (cMax * cLam) * ((N : ℝ) * Real.log (T : ℝ))))) (Real.sqrt_nonneg _)
      ((B.thetaBound_pos j).le.trans hbThetaMax)).trans_eq
      (by rw [Real.sqrt_mul (by positivity), mul_assoc])
  have hlMax_nn := hl_j.trans hlMax; have hbThetaMax_nn := (B.thetaBound_pos j).le.trans hbThetaMax
  have hconf_nn : 0 ≤ confRadiusScaled N T T (link.lMu j) (link.cMu j) (priceNormBound pMax)
      lam ((T : ℝ) ^ (-gamma)) := by rw [confRadiusScaled_def]; positivity
  have hrho_le : rhoScaled N T T (link.lMu j) (link.cMu j) (B.thetaBound j)
      (priceNormBound pMax) lam ((T : ℝ) ^ (-gamma)) ≤
      (2 * lMax / cMin) * (Real.sqrt lMax * Real.sqrt (2 * (1 + gamma) + (2 * (cMax / cMin) + 1)) +
        bThetaMax * Real.sqrt (cMax * cLam)) * Real.sqrt ((N : ℝ) * Real.log (T : ℝ)) := by
    rw [rhoScaled_def]; exact (mul_le_mul (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      hlMax zero_le_two) hcMin_pos hcMin_le) (add_le_add hsqrt1 hsqrt2) (add_nonneg hconf_nn
      (mul_nonneg (B.thetaBound_pos j).le (Real.sqrt_nonneg _))) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul hrho_le (le_priceNormBound hpMin hp j) ((hpMin j).trans (hp j))
    (by positivity)).trans_eq (by dsimp only [kRhoConst]; ring)

private lemma sqrt_n_log_mul_ell_eq (N T : ℕ) (hN : 0 < N) (hT : 1 ≤ T) :
    Real.sqrt ((N : ℝ) * Real.log (T : ℝ)) *
      ((N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt ((T : ℝ) * Real.log (T : ℝ))) =
    (N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hN2 : Real.sqrt (N : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]; norm_num
  rw [Real.sqrt_mul hN_pos.le, Real.sqrt_mul hT_pos.le]
  calc _ = (Real.sqrt (N : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (T : ℝ) *
      (Real.sqrt (Real.log (T : ℝ)) * Real.sqrt (Real.log (T : ℝ))) := by ring
    _ = _ := by rw [hN2, Real.mul_self_sqrt (Real.log_nonneg (by exact_mod_cast hT))]

private lemma envelope_of_goodBound.{u} [NeZero N] {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (hp : ∀ i, pMin i ≤ pMax i) (hpMax_pos : 0 < priceNormBound pMax)
    (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hcurv_ext : ∀ i, ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) → link.cMu i ≤ deriv (link.mu i) u)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue link.mu B.thetaTrue) pStar)
    (hint : ∀ p ∈ jointPriceSet pMin pMax, ∀ i, game.gamma i p ∈ Set.Ioo (pMin i) (pMax i))
    {gamma K_good : ℝ} (hgamma : 1 < gamma) (hK_nn : 0 ≤ K_good) (Rate : ℕ → ℝ → ℝ)
    (hRate_nn : ∀ T, 2 ≤ T → ∀ lam, 0 < lam → 0 ≤ Rate T lam)
    (Extra : ℕ → ℝ → ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω),
      CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue → Prop)
    (hgood_env : ∀ (T : ℕ), 2 ≤ T → ∀ (lam : ℝ),
      (∀ j, link.cMu j * priceNormBound pMax ^ 2 ≤ lam) →
      ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
        (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue),
        Extra T lam Ω mΩ P M →
        ∀ (thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)),
          (∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu B.thetaBound link.cMu link.lMu
            lam ((T : ℝ) ^ (-gamma)) T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
            (thetaHat · ω) (thetaTilde · ω)) →
          ∃ B_good : ℝ, 0 ≤ B_good ∧
            B_good ≤ 8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2) +
              K_good * Rate T lam ∧
            ∀ ω, (fun t ↦ M.price t ω) ∈ goodAnytimeEvent pMin pMax link.mu B.thetaTrue game
                link.lMu link.cMu B.thetaBound lam ((T : ℝ) ^ (-gamma)) T →
              ∑ t ∈ Finset.Icc 1 T, euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 ≤ B_good) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (T : ℕ), 2 ≤ T → ∀ (lam : ℝ),
        (∀ j, link.cMu j * priceNormBound pMax ^ 2 ≤ lam) →
        ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
          (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue),
          Extra T lam Ω mΩ P M →
          ∀ (thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)),
            (∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu B.thetaBound link.cMu link.lMu
              lam ((T : ℝ) ^ (-gamma)) T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
              (thetaHat · ω) (thetaTilde · ω)) →
            (∀ i : Fin N, cumulativeRegret P link.mu B.thetaTrue game.gamma M.price i T ≤
              C₀ + C₁ * Rate T lam) ∧
            (∑ t ∈ Finset.Icc 1 T, ∫ ω, euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 ∂P ≤
              C₀ + C₁ * Rate T lam) := by
  let j0 : Fin N := ⟨0, NeZero.pos N⟩
  set bMax := Finset.univ.sup' Finset.univ_nonempty link.demandBound
  set pMaxSup := Finset.univ.sup' Finset.univ_nonempty pMax
  set c1Max := Finset.univ.sup' Finset.univ_nonempty (revSecondDerivBound B link pMax)
  have hbMax_pos := (link.demandBound_pos j0).trans_le (Finset.le_sup' _ (Finset.mem_univ j0))
  have hpMaxSup_nn := ((hpMin j0).trans (hp j0)).trans (Finset.le_sup' _ (Finset.mem_univ j0))
  have hc1Max_nn := (revSecondDerivBound_nonneg B link ((hpMin j0).trans (hp j0))).trans
    (Finset.le_sup' _ (Finset.mem_univ j0))
  have h1L2_pos : 0 < 1 - game.contractionConst ^ 2 := sub_pos.mpr
    (pow_lt_one₀ game.contractionConst_nonneg game.contractionConst_lt_one two_ne_zero)
  let qScale := max 1 (2 * c1Max * (game.contractionConst ^ 2 + 1))
  let C₀ := qScale * (8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2)) +
    2 * ((2 * priceNormBound pMax) ^ 2 + 2 * bMax * pMaxSup) * (N : ℝ) + 1
  let C₁ := qScale * K_good + 1
  have hqScale_ge1 : 1 ≤ qScale := le_max_left 1 _
  have hq_nn : 0 ≤ qScale := zero_le_one.trans hqScale_ge1
  refine ⟨C₀, C₁, by positivity, by positivity,
    fun T hT lam hreg Ω mΩ P _ M hextra θH θT htraj ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (mul_pos (link.cMu_pos j0) (sq_pos_of_pos hpMax_pos))
    (hreg j0)
  obtain ⟨hdelta0, hdelta1, hT_delta⟩ := rpow_neg_gamma_bounds hgamma hT
  obtain ⟨B_good, hB_nn, hB_le, hB_good⟩ := hgood_env T hT lam hreg Ω mΩ P M hextra θH θT htraj
  have hreg_raw := regret_of_goodBound hpMin hp B link hU hcurv_ext game hNE hint M hlam_pos
    hdelta0 hdelta1 T htraj hB_nn hB_good
  have hnash_raw := nash_expected_sq_of_goodBound hpMin B link hU hcurv_ext game hNE M hlam_pos
    hdelta0 hdelta1 T htraj hB_nn hB_good
  have h2 : K_good ≤ C₁ := by dsimp only [C₁]; linarith [le_mul_of_one_le_left hK_nn hqScale_ge1]
  have hRate := hRate_nn T hT lam hlam_pos
  have hbad_of : ∀ {X : ℝ}, 0 ≤ X → X ≤ (2 * priceNormBound pMax) ^ 2 + 2 * bMax * pMaxSup →
      (T : ℝ) * X * (2 * (N : ℝ) * (T : ℝ) ^ (-gamma)) ≤
        2 * ((2 * priceNormBound pMax) ^ 2 + 2 * bMax * pMaxSup) * (N : ℝ) := fun {X} hX0 hX ↦
    (by ring : (T : ℝ) * X * (2 * (N : ℝ) * (T : ℝ) ^ (-gamma)) =
      (2 * X * (N : ℝ)) * ((T : ℝ) * (T : ℝ) ^ (-gamma))).trans_le
      ((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX zero_le_two)
        (Nat.cast_nonneg N)) hT_delta (by positivity) (by positivity)).trans_eq (mul_one _))
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hquad_le_q : 2 * revSecondDerivBound B link pMax i * (game.contractionConst ^ 2 + 1) ≤
        qScale := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (revSecondDerivBound B link pMax) (Finset.mem_univ i)) zero_le_two)
      (by positivity)).trans (le_max_right _ _)
    have hbad_reg := hbad_of (mul_nonneg (mul_nonneg zero_le_two (link.demandBound_pos i).le)
      ((hpMin i).trans (hp i))) (le_add_of_nonneg_of_le (by positivity) (mul_le_mul
      (mul_le_mul_of_nonneg_left (Finset.le_sup' link.demandBound (Finset.mem_univ i)) zero_le_two)
      (Finset.le_sup' pMax (Finset.mem_univ i)) ((hpMin i).trans (hp i)) (by positivity)))
    have hqK : qScale * K_good ≤ C₁ := by dsimp only [C₁]; linarith
    have hgood_part : 2 * revSecondDerivBound B link pMax i * (game.contractionConst ^ 2 + 1) *
        B_good ≤ qScale * (8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2)) +
          C₁ * Rate T lam :=
      (mul_le_mul_of_nonneg_right hquad_le_q hB_nn).trans
        ((mul_le_mul_of_nonneg_left hB_le hq_nn).trans (by
          rw [mul_add, ← mul_assoc]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hqK hRate)))
    have := hreg_raw i; dsimp only [C₀]; linarith
  · have h1 : 8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2) ≤
        qScale * (8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2)) :=
      le_mul_of_one_le_left (div_nonneg (by positivity) h1L2_pos.le) hqScale_ge1
    have hbad_nash := hbad_of (sq_nonneg _) (le_add_of_le_of_nonneg le_rfl (by positivity))
    have := mul_le_mul_of_nonneg_right h2 hRate; dsimp only [C₀]; linarith

private noncomputable def kVarGoodConst [NeZero N] {pMin : Fin N → ℝ} (pMax : Fin N → ℝ)
    (B : BoundedParamSpace N) {U : Fin N → Set ℝ} (link : SmoothLink N U)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    (gamma cLam cVar : ℝ) : ℝ :=
  let cMin := Finset.univ.inf' Finset.univ_nonempty link.cMu
  let cMax := Finset.univ.sup' Finset.univ_nonempty link.cMu
  let K_ell := (Real.sqrt (2 * max 1 (cMax * priceNormBound pMax ^ 2)) +
      cVar * Real.sqrt (cMax / (cMin * priceNormBound pMax ^ 2))) *
    Real.sqrt (2 * (1 / (cMin * priceNormBound pMax ^ 2)) + 1)
  (2 * anytimeGapConst game.xi / (1 - game.contractionConst) ^ 2) *
    kRhoConst pMax B link gamma cLam * K_ell

private lemma kVarGoodConst_nonneg [NeZero N] {pMin pMax : Fin N → ℝ} (B : BoundedParamSpace N)
    {U : Fin N → Set ℝ} (link : SmoothLink N U)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    {gamma cLam cVar : ℝ} (hcVar : 0 ≤ cVar) :
    0 ≤ kVarGoodConst pMax B link game gamma cLam cVar := by
  have hC2 := (anytimeGapConst_pos game.xi_pos).le
  have hR := kRhoConst_nonneg pMax B link gamma cLam
  have h1L : 0 < 1 - game.contractionConst := sub_pos.mpr game.contractionConst_lt_one
  dsimp only [kVarGoodConst]
  exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC2) (sq_nonneg _)) hR)
    (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hcVar (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _))

private lemma goodBound_var_le [NeZero N] {pMin pMax : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (hp : ∀ i, pMin i ≤ pMax i) (hpMax_pos : 0 < priceNormBound pMax)
    (B : BoundedParamSpace N) {U : Fin N → Set ℝ} (link : SmoothLink N U)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    {gamma cLam cVar : ℝ} (hgamma : 1 < gamma) (hcLam : 0 < cLam) (hcVar : 0 ≤ cVar)
    {T : ℕ} (hT : 2 ≤ T) {lam : ℝ} (hreg : ∀ j, link.cMu j * priceNormBound pMax ^ 2 ≤ lam)
    (hlam_hi : lam ≤ cLam * (N : ℝ) * Real.log (T : ℝ)) :
    nashDistGoodBound pMax game.xi game.contractionConst link.lMu link.cMu B.thetaBound
        (Finset.univ.sup' Finset.univ_nonempty link.cMu) cVar lam ((T : ℝ) ^ (-gamma)) T ≤
      8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2) +
        kVarGoodConst pMax B link game gamma cLam cVar *
          ((N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ)) := by
  set cMin := Finset.univ.inf' Finset.univ_nonempty link.cMu
  set cMax := Finset.univ.sup' Finset.univ_nonempty link.cMu
  set R_max := Finset.univ.sup' Finset.univ_nonempty fun j ↦
    rhoScaled N T T (link.lMu j) (link.cMu j) (B.thetaBound j)
      (priceNormBound pMax) lam ((T : ℝ) ^ (-gamma)) * pMax j
  set P_ell := Real.sqrt (2 * max 1 (cMax * priceNormBound pMax ^ 2)) +
    cVar * Real.sqrt (cMax / lam)
  set L_ell := Real.sqrt ((T : ℝ) * Real.log ((T : ℝ) / ((N : ℝ) * lam) + 1))
  set K_ell := (Real.sqrt (2 * max 1 (cMax * priceNormBound pMax ^ 2)) +
      cVar * Real.sqrt (cMax / (cMin * priceNormBound pMax ^ 2))) *
    Real.sqrt (2 * (1 / (cMin * priceNormBound pMax ^ 2)) + 1)
  have hN : 0 < N := NeZero.pos N; have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcMin_pos := cMu_inf_pos link; have hcMax_pos := hcMin_pos.trans_le (cMu_inf_le_sup link)
  have hlam_lo := lam_ge_cMin_mul_bP_sq link hreg
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hC2_nn := (anytimeGapConst_pos game.xi_pos).le
  have h1L : 0 < 1 - game.contractionConst := sub_pos.mpr game.contractionConst_lt_one
  have hR := kRhoConst_nonneg pMax B link gamma cLam
  have hK_ell_nn : 0 ≤ K_ell := by dsimp only [K_ell]; positivity
  have hP_nn : 0 ≤ P_ell := by dsimp only [P_ell]; positivity
  have hrho_le : R_max ≤
      kRhoConst pMax B link gamma cLam * Real.sqrt ((N : ℝ) * Real.log (T : ℝ)) :=
    rhoMax_le_const_mul_sqrt_n_log hpMin hp B link hgamma hcLam hpMax_pos hT hlam_lo hlam_hi
  have hlog_ell : Real.log ((T : ℝ) / ((N : ℝ) * lam) + 1) ≤
      (2 * (1 / (cMin * priceNormBound pMax ^ 2)) + 1) * Real.log (T : ℝ) := by
    have hdiv_le : (T : ℝ) / ((N : ℝ) * lam) ≤ (1 / (cMin * priceNormBound pMax ^ 2)) * (T : ℝ) :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg T) (by positivity)
        (hlam_lo.trans (le_mul_of_one_le_left hlam_pos.le hN_ge1))).trans_eq (by ring)
    exact (Real.log_le_log (by positivity) (by linarith)).trans
      (log_one_add_mul_le_const_mul_log_of_two_le (by positivity) hT)
  have hsqrt_ell : L_ell ≤ Real.sqrt (2 * (1 / (cMin * priceNormBound pMax ^ 2)) + 1) *
      Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by
    dsimp only [L_ell]; rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hlog_ell hT_pos.le).trans_eq (by ring))
  have hpref_ell : P_ell ≤ Real.sqrt (2 * max 1 (cMax * priceNormBound pMax ^ 2)) +
      cVar * Real.sqrt (cMax / (cMin * priceNormBound pMax ^ 2)) := by
    have := div_le_div_of_nonneg_left hcMax_pos.le (by positivity) hlam_lo
    dsimp only [P_ell]; gcongr
  have hprod_ell : P_ell * (N : ℝ) ^ (3 / 2 : ℝ) * L_ell ≤
      K_ell * ((N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt ((T : ℝ) * Real.log (T : ℝ))) :=
    (by ring : P_ell * (N : ℝ) ^ (3 / 2 : ℝ) * L_ell =
      (P_ell * L_ell) * (N : ℝ) ^ (3 / 2 : ℝ)).trans_le ((mul_le_mul_of_nonneg_right
        ((mul_le_mul hpref_ell hsqrt_ell (Real.sqrt_nonneg _) (by positivity)).trans_eq
          (by dsimp only [K_ell])) (by positivity)).trans_eq (by ring))
  have hterm : (2 * anytimeGapConst game.xi / (1 - game.contractionConst) ^ 2) * R_max *
      (P_ell * (N : ℝ) ^ (3 / 2 : ℝ) * L_ell) ≤
      kVarGoodConst pMax B link game gamma cLam cVar *
        ((N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ)) :=
    (mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left (mul_le_mul hrho_le hprod_ell
      (by positivity) (by positivity)) (by positivity)).trans_eq (by
        dsimp only [kVarGoodConst]; rw [← sqrt_n_log_mul_ell_eq N T hN (by omega)]; ring))
  rw [nashDistGoodBound_def]; dsimp only [R_max, P_ell, L_ell] at hterm; linarith

private noncomputable def kUncondGoodConst [NeZero N] {pMin : Fin N → ℝ} (pMax : Fin N → ℝ)
    (B : BoundedParamSpace N) {U : Fin N → Set ℝ} (link : SmoothLink N U)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    (gamma cLam : ℝ) : ℝ :=
  let cMin := Finset.univ.inf' Finset.univ_nonempty link.cMu
  let cMax := Finset.univ.sup' Finset.univ_nonempty link.cMu
  (2 * anytimeGapConst game.xi / (1 - game.contractionConst) ^ 2) *
    kRhoConst pMax B link gamma cLam *
    max (Real.sqrt (2 * (2 * (cMax / cMin) + 1))) (Real.sqrt cMax)

private lemma kUncondGoodConst_nonneg [NeZero N] {pMin pMax : Fin N → ℝ} (B : BoundedParamSpace N)
    {U : Fin N → Set ℝ} (link : SmoothLink N U)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue) (gamma cLam : ℝ) :
    0 ≤ kUncondGoodConst pMax B link game gamma cLam := by
  have hC2 := (anytimeGapConst_pos game.xi_pos).le
  have hR := kRhoConst_nonneg pMax B link gamma cLam
  dsimp only [kUncondGoodConst]
  exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC2) (sq_nonneg _)) hR)
    (le_max_of_le_left (Real.sqrt_nonneg _))

private lemma uncondBound_var_le [NeZero N] {pMin pMax : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (hp : ∀ i, pMin i ≤ pMax i) (hpMax_pos : 0 < priceNormBound pMax)
    (B : BoundedParamSpace N) {U : Fin N → Set ℝ} (link : SmoothLink N U)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    {gamma cLam : ℝ} (hgamma : 1 < gamma) (hcLam : 0 < cLam) {T : ℕ} (hT : 2 ≤ T) {lam : ℝ}
    (hreg : ∀ j, link.cMu j * priceNormBound pMax ^ 2 ≤ lam)
    (hlam_hi : lam ≤ cLam * (N : ℝ) * Real.log (T : ℝ))
    {varSum : ℝ} (hvarSum : 0 ≤ varSum) :
    nashDistUncondBound pMax game.xi game.contractionConst link.lMu link.cMu B.thetaBound
        (Finset.univ.sup' Finset.univ_nonempty link.cMu) lam ((T : ℝ) ^ (-gamma)) varSum T ≤
      (8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2) +
        kUncondGoodConst pMax B link game gamma cLam *
          ((N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ))) +
      (kUncondGoodConst pMax B link game gamma cLam *
        Real.sqrt ((N : ℝ) * Real.log (T : ℝ) / lam)) * varSum := by
  set cMin := Finset.univ.inf' Finset.univ_nonempty link.cMu
  set cMax := Finset.univ.sup' Finset.univ_nonempty link.cMu
  set R_max := Finset.univ.sup' Finset.univ_nonempty fun j ↦
    rhoScaled N T T (link.lMu j) (link.cMu j) (B.thetaBound j)
      (priceNormBound pMax) lam ((T : ℝ) ^ (-gamma)) * pMax j
  set K_base := Real.sqrt (2 * (2 * (cMax / cMin) + 1))
  set K_var := Real.sqrt cMax
  have hN : 0 < N := NeZero.pos N; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcMin_pos := cMu_inf_pos link; have hcMax_pos := hcMin_pos.trans_le (cMu_inf_le_sup link)
  have hlam_lo := lam_ge_cMin_mul_bP_sq link hreg
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hC2_nn := (anytimeGapConst_pos game.xi_pos).le
  have h1L : 0 < 1 - game.contractionConst := sub_pos.mpr game.contractionConst_lt_one
  have hR := kRhoConst_nonneg pMax B link gamma cLam
  have hrho_le : R_max ≤
      kRhoConst pMax B link gamma cLam * Real.sqrt ((N : ℝ) * Real.log (T : ℝ)) :=
    rhoMax_le_const_mul_sqrt_n_log hpMin hp B link hgamma hcLam hpMax_pos hT hlam_lo hlam_hi
  have hlog_base := log_one_add_cMax_div_le (N := N) hcMin_pos hcMax_pos.le hpMax_pos hT hlam_lo
  set L_base := Real.sqrt (2 * (T : ℝ) * (N : ℝ) *
    Real.log (1 + cMax * priceNormBound pMax ^ 2 * (T : ℝ) / ((N : ℝ) * lam)))
  have hterm1 : Real.sqrt ((N : ℝ) * Real.log (T : ℝ)) * ((N : ℝ) * L_base) ≤
      K_base * ((N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ)) := by
    have hsqrt1 : L_base ≤ K_base * Real.sqrt (N : ℝ) * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by
      calc L_base ≤ Real.sqrt ((K_base ^ 2 * (N : ℝ)) * ((T : ℝ) * Real.log (T : ℝ))) :=
            Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hlog_base (by positivity)).trans_eq (by
              dsimp only [K_base]; rw [Real.sq_sqrt (by positivity)]; ring))
        _ = _ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq (Real.sqrt_nonneg _), mul_assoc]
    have hN_sq : (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; nth_rw 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]; norm_num
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt1 hN_pos.le)
      (Real.sqrt_nonneg _)).trans_eq (by
        calc _ = K_base * (Real.sqrt ((N : ℝ) * Real.log (T : ℝ)) *
              ((N : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)))) := by ring
          _ = _ := by rw [hN_sq, sqrt_n_log_mul_ell_eq N T hN (by omega)])
  have hsqrt_var : Real.sqrt ((N : ℝ) * Real.log (T : ℝ)) * Real.sqrt (cMax / lam) =
      K_var * Real.sqrt ((N : ℝ) * Real.log (T : ℝ) / lam) := by
    rw [← Real.sqrt_mul (by positivity),
      show (N : ℝ) * Real.log (T : ℝ) * (cMax / lam) =
        cMax * ((N : ℝ) * Real.log (T : ℝ) / lam) by ring,
      Real.sqrt_mul hcMax_pos.le]
  have hbase_le : (2 * anytimeGapConst game.xi / (1 - game.contractionConst) ^ 2) *
      (R_max * ((N : ℝ) * L_base)) ≤
        kUncondGoodConst pMax B link game gamma cLam *
          ((N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ)) := by
    have hmul : R_max * ((N : ℝ) * L_base) ≤ kRhoConst pMax B link gamma cLam *
        max K_base K_var * ((N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ)) :=
      ((mul_le_mul_of_nonneg_right hrho_le (by positivity)).trans_eq (mul_assoc _ _ _)).trans
        ((mul_le_mul_of_nonneg_left hterm1 hR).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left K_base K_var)
            (by positivity)) hR).trans_eq (by ring)))
    exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq
      (by dsimp only [kUncondGoodConst]; ring)
  have hvar_le : (2 * anytimeGapConst game.xi / (1 - game.contractionConst) ^ 2) *
      (R_max * Real.sqrt (cMax / lam)) ≤
        kUncondGoodConst pMax B link game gamma cLam *
          Real.sqrt ((N : ℝ) * Real.log (T : ℝ) / lam) := by
    have hmul : R_max * Real.sqrt (cMax / lam) ≤ kRhoConst pMax B link gamma cLam *
        max K_base K_var * Real.sqrt ((N : ℝ) * Real.log (T : ℝ) / lam) :=
      ((mul_le_mul_of_nonneg_right hrho_le (Real.sqrt_nonneg _)).trans_eq
        (by rw [mul_assoc, hsqrt_var])).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right K_base K_var)
          (Real.sqrt_nonneg _)) hR).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq
      (by dsimp only [kUncondGoodConst]; ring)
  have hsplit : nashDistUncondBound pMax game.xi game.contractionConst link.lMu link.cMu
      B.thetaBound cMax lam ((T : ℝ) ^ (-gamma)) varSum T =
      (8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2) +
        (2 * anytimeGapConst game.xi / (1 - game.contractionConst) ^ 2) *
          (R_max * ((N : ℝ) * L_base))) +
      ((2 * anytimeGapConst game.xi / (1 - game.contractionConst) ^ 2) *
        (R_max * Real.sqrt (cMax / lam))) * varSum := by
    rw [nashDistUncondBound_def]; dsimp only [R_max, L_base]; ring
  exact hsplit.le.trans (add_le_add (add_le_add le_rfl hbase_le)
    (mul_le_mul_of_nonneg_right hvar_le hvarSum))

/-- **Theorem 4.1 (`\label{theorem_regret_SW}` & `\eqref{eq:conv_sum_NE}`, `main.tex:412-420`)**:
for $\delta = T^{-\gamma}$ ($\gamma > 1$) and $\max_j c_{\mu_j} B_p^2 \le \lambda \le
c_\lambda N \log T$ ($T \ge 2$), under cumulative price-variation control, there exist
$T$-independent problem constants $C_0, C_1 > 0$ such that for any probability space,
exponential-family PML-GLUCB trajectory, and horizon $T \ge 2$, both individual regret
$\mathrm{Reg}_i(T)$ and cumulative squared Nash-equilibrium distance
$\sum_{t=1}^T \mathbb{E}[\lVert \mathbf{p}^{(t)} - \mathbf{p}^\star \rVert_2^2]$ are bounded by
$C_0 + C_1 N^2 \sqrt{T} \log T$. -/
theorem theorem_regret_pml_glucb.{u} [NeZero N]
    {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i)
    (hp : ∀ i, pMin i ≤ pMax i) (hpMax_pos : 0 < priceNormBound pMax)
    (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hcurv_ext : ∀ i, ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) → link.cMu i ≤ deriv (link.mu i) u)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue link.mu B.thetaTrue) pStar)
    (hint : ∀ p ∈ jointPriceSet pMin pMax, ∀ i, game.gamma i p ∈ Set.Ioo (pMin i) (pMax i))
    {gamma cLam cVar : ℝ} (hgamma : 1 < gamma) (hcLam : 0 < cLam) (hcVar : 0 ≤ cVar) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (T : ℕ), 2 ≤ T → ∀ (lam : ℝ),
        (∀ j, link.cMu j * priceNormBound pMax ^ 2 ≤ lam) →
        lam ≤ cLam * (N : ℝ) * Real.log (T : ℝ) →
        ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
          (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
          (thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)),
            (∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu B.thetaBound link.cMu link.lMu
              lam ((T : ℝ) ^ (-gamma)) T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
              (thetaHat · ω) (thetaTilde · ω)) →
            (∀ ω, ∀ j, ∑ t ∈ Finset.range T, |M.price (t + 1) ω j - M.price t ω j| ≤
              cVar * Real.sqrt ((T : ℝ) * Real.log (1 + (T : ℝ) / ((N : ℝ) * lam)))) →
            (∀ i : Fin N, cumulativeRegret P link.mu B.thetaTrue game.gamma M.price i T ≤
              C₀ + C₁ * (N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ)) ∧
            (∑ t ∈ Finset.Icc 1 T, ∫ ω, euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 ∂P ≤
              C₀ + C₁ * (N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ)) := by
  let Extra : ℕ → ℝ → ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω),
      CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue → Prop :=
    fun T lam _ _ _ M ↦ lam ≤ cLam * (N : ℝ) * Real.log (T : ℝ) ∧
      ∀ ω, ∀ j, ∑ t ∈ Finset.range T, |M.price (t + 1) ω j - M.price t ω j| ≤
        cVar * Real.sqrt ((T : ℝ) * Real.log (1 + (T : ℝ) / ((N : ℝ) * lam)))
  obtain ⟨C₀, C₁, hC₀, hC₁, hmain⟩ := envelope_of_goodBound.{u} hpMin hp hpMax_pos B link hU
    hcurv_ext game hNE hint hgamma (kVarGoodConst_nonneg B link game hcVar)
    (fun T _ ↦ (N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ))
    (fun T hT _ _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T) : (1 : ℝ) ≤ (T : ℝ))))
    Extra
    (fun T hT lam hreg _ _ _ _ M ⟨hlam_hi, hvar⟩ _ _ htraj ↦
      have hlam_pos : 0 < lam := lt_of_lt_of_le
        (mul_pos (link.cMu_pos _) (sq_pos_of_pos hpMax_pos)) (hreg ⟨0, NeZero.pos N⟩)
      let ⟨hB_nn, hB_good⟩ := explicit_var_goodBound_ok hpMin hp B link game hNE M hlam_pos
        (fun j ↦ Finset.le_sup' link.cMu (Finset.mem_univ j)) hreg T htraj hvar
      ⟨_, hB_nn, goodBound_var_le hpMin hp hpMax_pos B link game hgamma hcLam hcVar hT hreg
        hlam_hi, hB_good⟩)
  refine ⟨C₀, C₁, hC₀, hC₁, fun T hT lam hreg hlam_hi Ω mΩ P _ M θH θT htraj hvar ↦ ?_⟩
  have h := hmain T hT lam hreg M ⟨hlam_hi, hvar⟩ θH θT htraj
  exact ⟨fun i ↦ (h.1 i).trans_eq (by ring), h.2.trans_eq (by ring)⟩

/-- **Unconditional Theorem 4.1 (`\label{theorem_regret_SW}`, variation-explicit form without
price-variation hypotheses)**: for $\delta = T^{-\gamma}$ ($\gamma > 1$) and
$\max_j c_{\mu_j} B_p^2 \le \lambda \le c_\lambda N \log T$ ($T \ge 2$), unconditionally along
any `IsPMLGLUCBTrajectory`, there exist $T$- and $\lambda$-independent constants $C_0, C_1 > 0$
such that both individual regret $\mathrm{Reg}_i(T)$ and $\sum_{t=1}^T \mathbb{E}[\lVert
\mathbf{p}^{(t)} - \mathbf{p}^\star \rVert_2^2]$ are bounded by
$C_0 + C_1 \bigl(N^2 \sqrt{T} \log T + \sqrt{\frac{N \log T}{\lambda}} \,
\mathbb{E}[\sum_{t=0}^{T-1}\sum_{j\in[N]} |p_j^{(t+1)} - p_j^{(t)}|]\bigr)$. -/
theorem theorem_regret_pml_glucb_unconditional.{u} [NeZero N]
    {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i)
    (hp : ∀ i, pMin i ≤ pMax i) (hpMax_pos : 0 < priceNormBound pMax)
    (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hcurv_ext : ∀ i, ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) → link.cMu i ≤ deriv (link.mu i) u)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue link.mu B.thetaTrue) pStar)
    (hint : ∀ p ∈ jointPriceSet pMin pMax, ∀ i, game.gamma i p ∈ Set.Ioo (pMin i) (pMax i))
    {gamma cLam : ℝ} (hgamma : 1 < gamma) (hcLam : 0 < cLam) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (T : ℕ), 2 ≤ T → ∀ (lam : ℝ),
        (∀ j, link.cMu j * priceNormBound pMax ^ 2 ≤ lam) →
        lam ≤ cLam * (N : ℝ) * Real.log (T : ℝ) →
        ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
          (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
          (thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)),
            (∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu B.thetaBound link.cMu link.lMu
              lam ((T : ℝ) ^ (-gamma)) T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
              (thetaHat · ω) (thetaTilde · ω)) →
            (∀ i : Fin N, cumulativeRegret P link.mu B.thetaTrue game.gamma M.price i T ≤
              C₀ + C₁ * ((N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ) +
                Real.sqrt ((N : ℝ) * Real.log (T : ℝ) / lam) *
                  ∫ ω, ∑ t ∈ Finset.range T, ∑ j : Fin N,
                    |M.price (t + 1) ω j - M.price t ω j| ∂P)) ∧
            (∑ t ∈ Finset.Icc 1 T, ∫ ω, euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 ∂P ≤
              C₀ + C₁ * ((N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ) +
                Real.sqrt ((N : ℝ) * Real.log (T : ℝ) / lam) *
                  ∫ ω, ∑ t ∈ Finset.range T, ∑ j : Fin N,
                    |M.price (t + 1) ω j - M.price t ω j| ∂P)) := by
  let j0 : Fin N := ⟨0, NeZero.pos N⟩
  set bMax := Finset.univ.sup' Finset.univ_nonempty link.demandBound
  set pMaxSup := Finset.univ.sup' Finset.univ_nonempty pMax
  set c1Max := Finset.univ.sup' Finset.univ_nonempty (revSecondDerivBound B link pMax)
  have hbMax_pos := (link.demandBound_pos j0).trans_le (Finset.le_sup' _ (Finset.mem_univ j0))
  have hpMaxSup_nn := ((hpMin j0).trans (hp j0)).trans (Finset.le_sup' _ (Finset.mem_univ j0))
  have hc1Max_nn := (revSecondDerivBound_nonneg B link ((hpMin j0).trans (hp j0))).trans
    (Finset.le_sup' _ (Finset.mem_univ j0))
  have h1L2_pos : 0 < 1 - game.contractionConst ^ 2 := sub_pos.mpr
    (pow_lt_one₀ game.contractionConst_nonneg game.contractionConst_lt_one two_ne_zero)
  let K_uncond := kUncondGoodConst pMax B link game gamma cLam
  have hK_nn : 0 ≤ K_uncond := kUncondGoodConst_nonneg B link game gamma cLam
  let qScale := max 1 (2 * c1Max * (game.contractionConst ^ 2 + 1))
  let C₀ := qScale * (8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2)) +
    2 * ((2 * priceNormBound pMax) ^ 2 + 2 * bMax * pMaxSup) * (N : ℝ) + 1
  let C₁ := qScale * K_uncond + 1
  have hqScale_ge1 : 1 ≤ qScale := le_max_left 1 _
  have hq_nn : 0 ≤ qScale := zero_le_one.trans hqScale_ge1
  refine ⟨C₀, C₁, by positivity, by positivity,
    fun T hT lam hreg hlam_hi Ω mΩ P _ M θH θT htraj ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le
    (mul_pos (link.cMu_pos j0) (sq_pos_of_pos hpMax_pos)) (hreg j0)
  obtain ⟨hdelta0, hdelta1, hT_delta⟩ := rpow_neg_gamma_bounds hgamma hT
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T) : (1 : ℝ) ≤ (T : ℝ))
  let A := 8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2) +
    K_uncond * ((N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ))
  let B_aff := K_uncond * Real.sqrt ((N : ℝ) * Real.log (T : ℝ) / lam)
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hB_nn : 0 ≤ B_aff := by dsimp only [B_aff]; positivity
  have hB_good : ∀ ω, (fun t ↦ M.price t ω) ∈ goodAnytimeEvent pMin pMax link.mu B.thetaTrue
      game link.lMu link.cMu B.thetaBound lam ((T : ℝ) ^ (-gamma)) T →
    ∑ t ∈ Finset.Icc 1 T, euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 ≤
      A + B_aff * ∑ t ∈ Finset.range T, ∑ j : Fin N,
        |M.price (t + 1) ω j - M.price t ω j| := fun ω hω ↦
    (sum_sq_euclNorm_sub_nash_le_nashDistUncondBound hpMin hp game hNE
      (isPMLGLUCBTrajectory_iff.mp (htraj ω)).1 (fun j ↦ (link.lMu_pos j).le) link.cMu_pos
      (fun j ↦ (B.thetaBound_pos j).le) hlam_pos
      (fun j ↦ Finset.le_sup' link.cMu (Finset.mem_univ j)) hreg T hω).trans
      (uncondBound_var_le hpMin hp hpMax_pos B link game hgamma hcLam hT hreg hlam_hi
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hreg_raw := regret_of_affine_goodBound hpMin hp B link hU hcurv_ext game hNE hint M
    hlam_pos hdelta0 hdelta1 T htraj hA_nn hB_nn hB_good
  have hnash_raw := nash_expected_sq_of_affine_goodBound hpMin B link hU hcurv_ext game hNE M
    hlam_pos hdelta0 hdelta1 T htraj hA_nn hB_nn hB_good
  let E_var := ∫ ω, ∑ t ∈ Finset.range T, ∑ j : Fin N,
    |M.price (t + 1) ω j - M.price t ω j| ∂P
  let S := (N : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.log (T : ℝ) +
    Real.sqrt ((N : ℝ) * Real.log (T : ℝ) / lam) * E_var
  have hE_nn : 0 ≤ E_var := integral_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hAB_eq : A + B_aff * E_var =
      8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2) + K_uncond * S := by
    dsimp only [A, B_aff, S]; ring
  have hbad_of : ∀ {X : ℝ}, 0 ≤ X → X ≤ (2 * priceNormBound pMax) ^ 2 + 2 * bMax * pMaxSup →
      (T : ℝ) * X * (2 * (N : ℝ) * (T : ℝ) ^ (-gamma)) ≤
        2 * ((2 * priceNormBound pMax) ^ 2 + 2 * bMax * pMaxSup) * (N : ℝ) := fun {X} _ hX ↦
    (by ring : (T : ℝ) * X * (2 * (N : ℝ) * (T : ℝ) ^ (-gamma)) =
      (2 * X * (N : ℝ)) * ((T : ℝ) * (T : ℝ) ^ (-gamma))).trans_le
      ((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX zero_le_two)
        (Nat.cast_nonneg N)) hT_delta (by positivity) (by positivity)).trans_eq (mul_one _))
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hquad_le_q : 2 * revSecondDerivBound B link pMax i * (game.contractionConst ^ 2 + 1) ≤
        qScale := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (revSecondDerivBound B link pMax) (Finset.mem_univ i)) zero_le_two)
      (by positivity)).trans (le_max_right _ _)
    have hbad_reg := hbad_of (mul_nonneg (mul_nonneg zero_le_two (link.demandBound_pos i).le)
      ((hpMin i).trans (hp i))) (le_add_of_nonneg_of_le (by positivity) (mul_le_mul
      (mul_le_mul_of_nonneg_left (Finset.le_sup' link.demandBound (Finset.mem_univ i)) zero_le_two)
      (Finset.le_sup' pMax (Finset.mem_univ i)) ((hpMin i).trans (hp i)) (by positivity)))
    have hqK : qScale * K_uncond ≤ C₁ := by dsimp only [C₁]; linarith
    have hgood_part : 2 * revSecondDerivBound B link pMax i * (game.contractionConst ^ 2 + 1) *
        (A + B_aff * E_var) ≤
          qScale * (8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2)) + C₁ * S :=
      (mul_le_mul_of_nonneg_right hquad_le_q (add_nonneg hA_nn (mul_nonneg hB_nn hE_nn))).trans
        ((by rw [hAB_eq]; ring : qScale * (A + B_aff * E_var) =
          qScale * (8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2)) +
            (qScale * K_uncond) * S).trans_le
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hqK hS_nn)))
    have := hreg_raw i; dsimp only [C₀, S, E_var] at *; linarith
  · have h1 : 8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2) ≤
        qScale * (8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2)) :=
      le_mul_of_one_le_left (div_nonneg (by positivity) h1L2_pos.le) hqScale_ge1
    have h2 : K_uncond ≤ C₁ := by
      dsimp only [C₁]; linarith [le_mul_of_one_le_left hK_nn hqScale_ge1]
    have hbad_nash := hbad_of (sq_nonneg _) (le_add_of_le_of_nonneg le_rfl (by positivity))
    have := mul_le_mul_of_nonneg_right h2 hS_nn
    rw [hAB_eq] at hnash_raw; dsimp only [C₀, S, E_var] at *; linarith

end TheoremFourOne

end Papers.arxiv_2511_10718
