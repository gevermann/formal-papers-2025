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
public import Papers.arxiv_2511_10718.TechnicalLemmas

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Step 2 Expected Regret and Explicit $\lambda$-Dependent Bounds

Formalization of Step 2 (`\eqref{ineq:regret-nash}`, `\eqref{eq:regret_dependence_on_lambda}`,
`main.tex:860-922`) of Bracale, Banerjee, Shi, and Sun (`arXiv:2511.10718v1`):
1. **Confidence monotonicity and elliptical aggregation**: `rhoScaled_mono_step`,
   `sum_totalUcbBonusScaled_le`, explicit good-event Nash-distance bounds `nashDistGoodBound` and
   `nashDistUncondBound` (parameterized by cumulative price variation).
2. **Good-event decomposition and explicit $\lambda$-dependent bounds**: measurability of
   `goodAnytimeEvent` via Lipschitz continuity of the best-response map on `jointPriceSet`,
   $\mathcal{G} \cup \mathcal{G}^c$ decomposition (`regret_of_goodBound`,
   `nash_expected_sq_of_goodBound`, `regret_of_affine_goodBound`,
   `nash_expected_sq_of_affine_goodBound`), and explicit non-asymptotic bounds under cumulative
   price-variation control (`sum_expected_sq_euclNorm_sub_nash_le_explicit_of_variation`,
   `cumulativeRegret_le_explicit_of_variation`).

## Main declarations

- `Papers.arxiv_2511_10718.rhoScaled_mono_step`,
  `Papers.arxiv_2511_10718.sum_totalUcbBonusScaled_le`,
  `Papers.arxiv_2511_10718.le_priceNormBound`.
- `Papers.arxiv_2511_10718.nashDistGoodBound`,
  `Papers.arxiv_2511_10718.nashDistGoodBound_def`,
  `Papers.arxiv_2511_10718.nashDistGoodBound_nonneg`,
  `Papers.arxiv_2511_10718.sum_sq_euclNorm_sub_nash_le_nashDistGoodBound`.
- `Papers.arxiv_2511_10718.nashDistUncondBound`,
  `Papers.arxiv_2511_10718.nashDistUncondBound_def`,
  `Papers.arxiv_2511_10718.nashDistUncondBound_nonneg`,
  `Papers.arxiv_2511_10718.sum_sq_euclNorm_sub_nash_le_nashDistUncondBound`.
- `Papers.arxiv_2511_10718.regret_of_goodBound`,
  `Papers.arxiv_2511_10718.nash_expected_sq_of_goodBound`,
  `Papers.arxiv_2511_10718.regret_of_affine_goodBound`,
  `Papers.arxiv_2511_10718.nash_expected_sq_of_affine_goodBound`.
- `Papers.arxiv_2511_10718.explicit_var_goodBound_ok`,
  `Papers.arxiv_2511_10718.sum_expected_sq_euclNorm_sub_nash_le_explicit_of_variation`,
  `Papers.arxiv_2511_10718.cumulativeRegret_le_explicit_of_variation`.

## Source correspondence & formalization notes

`main.tex` (`arXiv:2511.10718v1`): Appendix D (lines 859-922).
See `Papers/arxiv_2511_10718/README.md` (`## Formalization Notes`) for `confRadiusLiteral`,
simultaneous-move price variation in Lemma D.2, and interior best-response regularity in
`\eqref{eq:rev_diff}`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2511_10718

/-! ### 1. Confidence Monotonicity and Elliptical Potential Aggregation -/

section ConfidenceAndPotential

variable {N : ℕ}

/-- Monotonicity of the scaled confidence multiplier $\widetilde{\rho}_i^{(s)}(\delta)$ in the
step index $s \le T$ (`main.tex:886`). -/
theorem rhoScaled_mono_step (hN : 0 < N) {lMu cMu bTheta bP lam delta : ℝ}
    (hlMu : 0 ≤ lMu) (hcMu : 0 < cMu) (hlam : 0 < lam) {s T : ℕ} (hsT : s ≤ T) :
    rhoScaled N T s lMu cMu bTheta bP lam delta ≤
      rhoScaled N T T lMu cMu bTheta bP lam delta := by
  rw [rhoScaled_def, rhoScaled_def, confRadiusScaled_def, confRadiusScaled_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog := Real.log_le_log (by positivity : 0 < 1 + cMu * bP ^ 2 * (s : ℝ) / ((N : ℝ) * lam))
    (by gcongr : 1 + cMu * bP ^ 2 * (s : ℝ) / ((N : ℝ) * lam) ≤
      1 + cMu * bP ^ 2 * (T : ℝ) / ((N : ℝ) * lam))
  gcongr

/-- Upper bound on the cumulative UCB bonus $\sum_{t=0}^{T-1} \sigma^{(t)}(\delta)$ in terms of
the terminal confidence multiplier and the simultaneous-move elliptical potential sum. -/
theorem sum_totalUcbBonusScaled_le [NeZero N] {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i)
    {p : ℕ → (Fin N → ℝ)} (hp : ∀ t, p t ∈ jointPriceSet pMin pMax)
    {lMu cMu bTheta : Fin N → ℝ} (hlMu : ∀ i, 0 ≤ lMu i) (hcMu : ∀ i, 0 < cMu i)
    (hbTheta : ∀ i, 0 ≤ bTheta i) {lam delta : ℝ} (hlam : 0 < lam) (T : ℕ) :
    ∑ t ∈ Finset.range T,
      totalUcbBonusScaled p T t lMu cMu bTheta (priceNormBound pMax) lam delta ≤
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦
      rhoScaled N T T (lMu j) (cMu j) (bTheta j) (priceNormBound pMax) lam delta * pMax j) *
    ∑ t ∈ Finset.range T, ∑ j : Fin N,
      invMatNorm (designMatrix p lam (cMu j) t) (Function.update (p t) j (p (t + 1) j)) := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
  rw [totalUcbBonusScaled_def, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [ucbBonusScaled_def]
  obtain ⟨hp_lo, hp_hi⟩ := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp (hp (t + 1)) j)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul (rhoScaled_mono_step (NeZero.pos N) (hlMu j)
    (hcMu j) hlam (Finset.mem_range.mp ht).le) hp_hi ((hpMin j).trans hp_lo)
    (rhoScaled_nonneg (hlMu j) (hcMu j) (hbTheta j) T T)).trans (Finset.le_sup' (fun k ↦
      rhoScaled N T T (lMu k) (cMu k) (bTheta k) (priceNormBound pMax) lam delta * pMax k)
      (Finset.mem_univ j))) (invMatNorm_nonneg _ _)

/-- Explicit non-asymptotic upper bound on $\sum_{t=1}^T \lVert \mathbf{p}^{(t)} -
\mathbf{p}^\star \rVert_2^2$ on the good anytime event $\mathcal{G}$ under cumulative
price-variation control. -/
noncomputable def nashDistGoodBound {N : ℕ} [NeZero N] (pMax : Fin N → ℝ)
    (xi : Fin N → ℝ) (contractionConst : ℝ) (lMu cMu bTheta : Fin N → ℝ)
    (cMax cVar lam delta : ℝ) (T : ℕ) : ℝ :=
  (2 * anytimeGapConst xi / (1 - contractionConst) ^ 2) *
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦
      rhoScaled N T T (lMu j) (cMu j) (bTheta j) (priceNormBound pMax) lam delta * pMax j) *
    ((Real.sqrt (2 * max 1 (cMax * priceNormBound pMax ^ 2)) +
        cVar * Real.sqrt (cMax / lam)) *
      (N : ℝ) ^ (3 / 2 : ℝ) *
      Real.sqrt ((T : ℝ) * Real.log ((T : ℝ) / ((N : ℝ) * lam) + 1))) +
  8 * priceNormBound pMax ^ 2 / (1 - contractionConst ^ 2)

/-- Explicit non-asymptotic upper bound on $\sum_{t=1}^T \lVert \mathbf{p}^{(t)} -
\mathbf{p}^\star \rVert_2^2$ on the good anytime event $\mathcal{G}$ parameterized by cumulative
price variation `varSum`. -/
noncomputable def nashDistUncondBound {N : ℕ} [NeZero N] (pMax : Fin N → ℝ)
    (xi : Fin N → ℝ) (contractionConst : ℝ) (lMu cMu bTheta : Fin N → ℝ)
    (cMax lam delta varSum : ℝ) (T : ℕ) : ℝ :=
  (2 * anytimeGapConst xi / (1 - contractionConst) ^ 2) *
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦
      rhoScaled N T T (lMu j) (cMu j) (bTheta j) (priceNormBound pMax) lam delta * pMax j) *
    ((N : ℝ) * Real.sqrt (2 * (T : ℝ) * (N : ℝ) *
        Real.log (1 + cMax * priceNormBound pMax ^ 2 * (T : ℝ) / ((N : ℝ) * lam))) +
      varSum * Real.sqrt (cMax / lam)) +
  8 * priceNormBound pMax ^ 2 / (1 - contractionConst ^ 2)

/-- Unfolding formula for `nashDistGoodBound`. -/
lemma nashDistGoodBound_def {N : ℕ} [NeZero N] (pMax : Fin N → ℝ)
    (xi : Fin N → ℝ) (contractionConst : ℝ) (lMu cMu bTheta : Fin N → ℝ)
    (cMax cVar lam delta : ℝ) (T : ℕ) :
    nashDistGoodBound pMax xi contractionConst lMu cMu bTheta cMax cVar lam delta T =
      (2 * anytimeGapConst xi / (1 - contractionConst) ^ 2) *
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦
          rhoScaled N T T (lMu j) (cMu j) (bTheta j) (priceNormBound pMax) lam delta * pMax j) *
        ((Real.sqrt (2 * max 1 (cMax * priceNormBound pMax ^ 2)) +
            cVar * Real.sqrt (cMax / lam)) *
          (N : ℝ) ^ (3 / 2 : ℝ) *
          Real.sqrt ((T : ℝ) * Real.log ((T : ℝ) / ((N : ℝ) * lam) + 1))) +
      8 * priceNormBound pMax ^ 2 / (1 - contractionConst ^ 2) := by
  rfl

/-- Unfolding formula for `nashDistUncondBound`. -/
lemma nashDistUncondBound_def {N : ℕ} [NeZero N] (pMax : Fin N → ℝ)
    (xi : Fin N → ℝ) (contractionConst : ℝ) (lMu cMu bTheta : Fin N → ℝ)
    (cMax lam delta varSum : ℝ) (T : ℕ) :
    nashDistUncondBound pMax xi contractionConst lMu cMu bTheta cMax lam delta varSum T =
      (2 * anytimeGapConst xi / (1 - contractionConst) ^ 2) *
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦
          rhoScaled N T T (lMu j) (cMu j) (bTheta j) (priceNormBound pMax) lam delta * pMax j) *
        ((N : ℝ) * Real.sqrt (2 * (T : ℝ) * (N : ℝ) *
            Real.log (1 + cMax * priceNormBound pMax ^ 2 * (T : ℝ) / ((N : ℝ) * lam))) +
          varSum * Real.sqrt (cMax / lam)) +
      8 * priceNormBound pMax ^ 2 / (1 - contractionConst ^ 2) := by
  rfl

/-- Coordinate upper price bound $\bar{p}_j \le B_p$. -/
lemma le_priceNormBound {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i)
    (hp : ∀ i, pMin i ≤ pMax i) (j : Fin N) : pMax j ≤ priceNormBound pMax := by
  rw [priceNormBound_def, ← Real.sqrt_sq ((hpMin j).trans (hp j))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k ↦ pMax k ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

private lemma euclNorm_sub_sq_le_four_mul_priceNormBound_sq {pMin pMax p q : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (hp : p ∈ jointPriceSet pMin pMax)
    (hq : q ∈ jointPriceSet pMin pMax) :
    euclNorm (fun j ↦ p j - q j) ^ 2 ≤ (2 * priceNormBound pMax) ^ 2 := by
  have h1 := euclNorm_sub_triangle p 0 q
  have h2 : euclNorm (fun j ↦ p j - (0 : Fin N → ℝ) j) = euclNorm p := by simp
  have h3 : euclNorm (fun j ↦ (0 : Fin N → ℝ) j - q j) = euclNorm q := by
    rw [euclNorm_eq_sqrt_sum_sq, euclNorm_eq_sqrt_sum_sq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.zero_apply]; ring)
  exact pow_le_pow_left₀ (euclNorm_nonneg _)
    (by linarith [euclNorm_le_priceNormBound hpMin hp, euclNorm_le_priceNormBound hpMin hq]) 2

private lemma maxRho_nonneg [NeZero N] {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i)
    (hp : ∀ i, pMin i ≤ pMax i) {lMu cMu bTheta : Fin N → ℝ} (hlMu : ∀ i, 0 ≤ lMu i)
    (hcMu : ∀ i, 0 < cMu i) (hbTheta : ∀ i, 0 ≤ bTheta i) (lam delta : ℝ) (T : ℕ) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦
      rhoScaled N T T (lMu j) (cMu j) (bTheta j) (priceNormBound pMax) lam delta * pMax j :=
  let j0 : Fin N := ⟨0, NeZero.pos N⟩
  (mul_nonneg (rhoScaled_nonneg (hlMu j0) (hcMu j0) (hbTheta j0) T T)
    ((hpMin j0).trans (hp j0))).trans (Finset.le_sup' (f := fun j ↦
      rhoScaled N T T (lMu j) (cMu j) (bTheta j) (priceNormBound pMax) lam delta * pMax j)
      (Finset.mem_univ j0))

private lemma sum_sq_euclNorm_sub_nash_le_of_elliptical_bound [NeZero N]
    {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i) (hp_box : ∀ i, pMin i ≤ pMax i)
    {mu : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    (game : StrongConcaveContractionGame N pMin pMax mu thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue mu thetaTrue) pStar)
    {p : ℕ → (Fin N → ℝ)} (hp : ∀ t, p t ∈ jointPriceSet pMin pMax)
    {lMu cMu bTheta : Fin N → ℝ} (hlMu : ∀ i, 0 ≤ lMu i) (hcMu : ∀ i, 0 < cMu i)
    (hbTheta : ∀ i, 0 ≤ bTheta i) {lam delta E : ℝ} (hlam : 0 < lam) {T : ℕ}
    (hE : ∑ t ∈ Finset.range T, ∑ j : Fin N,
      invMatNorm (designMatrix p lam (cMu j) t) (Function.update (p t) j (p (t + 1) j)) ≤ E)
    (hG : p ∈ goodAnytimeEvent pMin pMax mu thetaTrue game lMu cMu bTheta lam delta T) :
    ∑ t ∈ Finset.Icc 1 T, euclNorm (fun j ↦ p t j - pStar j) ^ 2 ≤
      (2 * anytimeGapConst game.xi / (1 - game.contractionConst) ^ 2) *
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦
          rhoScaled N T T (lMu j) (cMu j) (bTheta j) (priceNormBound pMax) lam delta * pMax j) *
        E + 8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2) := by
  have h1 := sum_sq_euclNorm_sub_nash_le_of_goodAnytimeEvent hpMin game hNE hp hlMu hcMu hbTheta hG
  have hC2_nn := (anytimeGapConst_pos game.xi_pos).le
  have h1L2_pos : 0 < 1 - game.contractionConst ^ 2 := sub_pos.mpr
    (pow_lt_one₀ game.contractionConst_nonneg game.contractionConst_lt_one two_ne_zero)
  have h4 : 2 * euclNorm (fun j ↦ p 0 j - pStar j) ^ 2 / (1 - game.contractionConst ^ 2) ≤
      8 * priceNormBound pMax ^ 2 / (1 - game.contractionConst ^ 2) := by
    have hp0 := euclNorm_sub_sq_le_four_mul_priceNormBound_sq hpMin (hp 0)
      (mem_jointPriceSet_iff.mpr hNE.mem)
    rw [div_le_div_iff_of_pos_right h1L2_pos]; linarith
  have hsum_bon := (sum_totalUcbBonusScaled_le hpMin hp hlMu hcMu hbTheta hlam (delta := delta)
    T).trans (mul_le_mul_of_nonneg_left hE
      (maxRho_nonneg hpMin hp_box hlMu hcMu hbTheta lam delta T))
  have hterm1 := (mul_le_mul_of_nonneg_left hsum_bon (by positivity :
    0 ≤ 2 * anytimeGapConst game.xi / (1 - game.contractionConst) ^ 2)).trans_eq
    (mul_assoc _ _ _).symm
  linarith

/-- Nonnegativity of `nashDistGoodBound` when the variation constant is nonnegative for $T > 0$.
-/
lemma nashDistGoodBound_nonneg [NeZero N] {pMin pMax : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (hp : ∀ i, pMin i ≤ pMax i)
    {xi : Fin N → ℝ} {contractionConst : ℝ} (hxi : ∀ i, 0 < xi i) (hc0 : 0 ≤ contractionConst)
    (hc1 : contractionConst < 1) {lMu cMu bTheta : Fin N → ℝ}
    (hlMu : ∀ i, 0 ≤ lMu i) (hcMu : ∀ i, 0 < cMu i) (hbTheta : ∀ i, 0 ≤ bTheta i)
    {cMax cVar lam delta : ℝ} (hlam : 0 < lam) (hcMax : ∀ j, cMu j ≤ cMax) (T : ℕ)
    (hcVar : 0 < T → 0 ≤ cVar) :
    0 ≤ nashDistGoodBound pMax xi contractionConst lMu cMu bTheta cMax cVar lam delta T := by
  let j0 : Fin N := ⟨0, NeZero.pos N⟩
  have hC2 := (anytimeGapConst_pos hxi).le; have hbp := priceNormBound_nonneg pMax
  have hmaxRho_nn := maxRho_nonneg hpMin hp hlMu hcMu hbTheta lam delta T
  have hcMax_pos := lt_of_lt_of_le (hcMu j0) (hcMax j0)
  have h1L2_pos : 0 < 1 - contractionConst ^ 2 := sub_pos.mpr (pow_lt_one₀ hc0 hc1 two_ne_zero)
  rw [nashDistGoodBound]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, zero_add]; positivity
  · have := hcVar hT; have := Real.log_nonneg
      (le_add_of_nonneg_left (by positivity : 0 ≤ (T : ℝ) / ((N : ℝ) * lam))); positivity

/-- Deterministic cumulative squared Nash-distance bound on `goodAnytimeEvent` under cumulative
price-variation control. -/
lemma sum_sq_euclNorm_sub_nash_le_nashDistGoodBound [NeZero N]
    {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i) (hp_box : ∀ i, pMin i ≤ pMax i)
    {mu : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    (game : StrongConcaveContractionGame N pMin pMax mu thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue mu thetaTrue) pStar)
    {p : ℕ → (Fin N → ℝ)} (hp : ∀ t, p t ∈ jointPriceSet pMin pMax)
    {lMu cMu bTheta : Fin N → ℝ} (hlMu : ∀ i, 0 ≤ lMu i) (hcMu : ∀ i, 0 < cMu i)
    (hbTheta : ∀ i, 0 ≤ bTheta i) {lam delta cMax cVar : ℝ} (hlam : 0 < lam)
    (hcMax : ∀ j, cMu j ≤ cMax) (hreg : ∀ j, cMu j * priceNormBound pMax ^ 2 ≤ lam) (T : ℕ)
    (hvar : ∀ j, ∑ t ∈ Finset.range T, |p (t + 1) j - p t j| ≤
      cVar * Real.sqrt ((T : ℝ) * Real.log (1 + (T : ℝ) / ((N : ℝ) * lam))))
    (hG : p ∈ goodAnytimeEvent pMin pMax mu thetaTrue game lMu cMu bTheta lam delta T) :
    ∑ t ∈ Finset.Icc 1 T, euclNorm (fun j ↦ p t j - pStar j) ^ 2 ≤
      nashDistGoodBound pMax game.xi game.contractionConst lMu cMu bTheta cMax cVar lam delta T :=
  (sum_sq_euclNorm_sub_nash_le_of_elliptical_bound hpMin hp_box game hNE hp hlMu hcMu hbTheta hlam
    (elliptical_potential_simultaneous_of_variation p hlam hcMu hcMax (NeZero.pos N)
      (fun t ↦ euclNorm_le_priceNormBound hpMin (hp t)) hreg T hvar) hG).trans_eq
    (by rw [nashDistGoodBound])

/-- Nonnegativity of `nashDistUncondBound`. -/
lemma nashDistUncondBound_nonneg [NeZero N] {pMin pMax : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (hp : ∀ i, pMin i ≤ pMax i)
    {xi : Fin N → ℝ} {contractionConst : ℝ} (hxi : ∀ i, 0 < xi i) (hc0 : 0 ≤ contractionConst)
    (hc1 : contractionConst < 1) {lMu cMu bTheta : Fin N → ℝ}
    (hlMu : ∀ i, 0 ≤ lMu i) (hcMu : ∀ i, 0 < cMu i) (hbTheta : ∀ i, 0 ≤ bTheta i)
    {cMax lam delta varSum : ℝ} (hlam : 0 < lam) (hcMax : ∀ j, cMu j ≤ cMax)
    (hvarSum : 0 ≤ varSum) (T : ℕ) :
    0 ≤ nashDistUncondBound pMax xi contractionConst lMu cMu bTheta cMax lam delta varSum T := by
  let j0 : Fin N := ⟨0, NeZero.pos N⟩
  have hC2 := (anytimeGapConst_pos hxi).le; have hbp := priceNormBound_nonneg pMax
  have hmaxRho_nn := maxRho_nonneg hpMin hp hlMu hcMu hbTheta lam delta T
  have hcMax_pos := lt_of_lt_of_le (hcMu j0) (hcMax j0)
  have h1L2_pos : 0 < 1 - contractionConst ^ 2 := sub_pos.mpr (pow_lt_one₀ hc0 hc1 two_ne_zero)
  have := Real.log_nonneg (le_add_of_nonneg_right (by positivity :
    0 ≤ cMax * priceNormBound pMax ^ 2 * (T : ℝ) / ((N : ℝ) * lam)))
  rw [nashDistUncondBound]; positivity

/-- Unconditional deterministic cumulative squared Nash-distance bound on `goodAnytimeEvent`
parameterized by the cumulative price variation $\sum_{t=0}^{T-1} \sum_{j=1}^N
|p_j^{(t+1)} - p_j^{(t)}|$. -/
lemma sum_sq_euclNorm_sub_nash_le_nashDistUncondBound [NeZero N]
    {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i) (hp_box : ∀ i, pMin i ≤ pMax i)
    {mu : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    (game : StrongConcaveContractionGame N pMin pMax mu thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue mu thetaTrue) pStar)
    {p : ℕ → (Fin N → ℝ)} (hp : ∀ t, p t ∈ jointPriceSet pMin pMax)
    {lMu cMu bTheta : Fin N → ℝ} (hlMu : ∀ i, 0 ≤ lMu i) (hcMu : ∀ i, 0 < cMu i)
    (hbTheta : ∀ i, 0 ≤ bTheta i) {lam delta cMax : ℝ} (hlam : 0 < lam)
    (hcMax : ∀ j, cMu j ≤ cMax) (hreg : ∀ j, cMu j * priceNormBound pMax ^ 2 ≤ lam) (T : ℕ)
    (hG : p ∈ goodAnytimeEvent pMin pMax mu thetaTrue game lMu cMu bTheta lam delta T) :
    ∑ t ∈ Finset.Icc 1 T, euclNorm (fun j ↦ p t j - pStar j) ^ 2 ≤
      nashDistUncondBound pMax game.xi game.contractionConst lMu cMu bTheta cMax lam delta
        (∑ t ∈ Finset.range T, ∑ j : Fin N, |p (t + 1) j - p t j|) T := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h3 := elliptical_potential_simultaneous_unconditional p hlam hcMu (NeZero.pos N)
    (fun t ↦ euclNorm_le_priceNormBound hpMin (hp t)) hreg T
  have hbase_le : (∑ j : Fin N, Real.sqrt (2 * (T : ℝ) * (N : ℝ) *
        Real.log (1 + cMu j * priceNormBound pMax ^ 2 * (T : ℝ) / ((N : ℝ) * lam)))) ≤
      (N : ℝ) * Real.sqrt (2 * (T : ℝ) * (N : ℝ) *
        Real.log (1 + cMax * priceNormBound pMax ^ 2 * (T : ℝ) / ((N : ℝ) * lam))) := by
    calc _ ≤ ∑ _j : Fin N, Real.sqrt (2 * (T : ℝ) * (N : ℝ) *
          Real.log (1 + cMax * priceNormBound pMax ^ 2 * (T : ℝ) / ((N : ℝ) * lam))) := by
          refine Finset.sum_le_sum fun j _ ↦ Real.sqrt_le_sqrt ?_
          have hc := (hcMu j).le
          have hlog := Real.log_le_log (by positivity :
            0 < 1 + cMu j * priceNormBound pMax ^ 2 * (T : ℝ) / ((N : ℝ) * lam)) (by
            have := hcMax j; gcongr :
            1 + cMu j * priceNormBound pMax ^ 2 * (T : ℝ) / ((N : ℝ) * lam) ≤
            1 + cMax * priceNormBound pMax ^ 2 * (T : ℝ) / ((N : ℝ) * lam))
          gcongr
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar_le : (∑ t ∈ Finset.range T, ∑ j : Fin N, |p (t + 1) j - p t j| *
        Real.sqrt (cMu j / lam)) ≤
      (∑ t ∈ Finset.range T, ∑ j : Fin N, |p (t + 1) j - p t j|) * Real.sqrt (cMax / lam) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hcMax j) hlam.le)) (abs_nonneg _)
  exact (sum_sq_euclNorm_sub_nash_le_of_elliptical_bound hpMin hp_box game hNE hp hlMu hcMu
    hbTheta hlam (h3.trans (add_le_add hbase_le hvar_le)) hG).trans_eq (by rw [nashDistUncondBound])

end ConfidenceAndPotential

/-! ### 2. Good-Event Decomposition and Explicit Bounds in Expectation -/

section ExpectedBounds

variable {N : ℕ}

private lemma measurable_designMatrix_inv_entry {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ → Ω → (Fin N → ℝ)} (hpMeas : ∀ t, Measurable (p t))
    (lam cMu : ℝ) (s : ℕ) (j k : Fin N) :
    Measurable fun ω ↦ (designMatrix (fun r ↦ p r ω) lam cMu s)⁻¹ j k := by
  have hentry : ∀ a b : Fin N, Measurable fun ω ↦ designMatrix (fun r ↦ p r ω) lam cMu s a b :=
    fun a b ↦ by
      rw [show (fun ω ↦ designMatrix (fun r ↦ p r ω) lam cMu s a b) = fun ω ↦
        (∑ r ∈ Finset.Icc 1 s, p r ω a * p r ω b) + (lam / cMu) * (if a = b then (1 : ℝ) else 0)
        from funext fun ω ↦ by simp [designMatrix_def, Matrix.add_apply, Matrix.sum_apply,
          Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul]]
      exact (Finset.measurable_sum _ fun r _ ↦ ((measurable_pi_apply a).comp (hpMeas r)).mul
        ((measurable_pi_apply b).comp (hpMeas r))).add measurable_const
  have hdet : ∀ (M : Ω → Matrix (Fin N) (Fin N) ℝ),
      (∀ a b, Measurable fun ω ↦ M ω a b) → Measurable fun ω ↦ (M ω).det := fun M hM ↦ by
    simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact Finset.measurable_sum _ fun σ _ ↦
      measurable_const.mul (Finset.measurable_prod _ fun a _ ↦ hM (σ a) a)
  have hadj : Measurable fun ω ↦ (designMatrix (fun r ↦ p r ω) lam cMu s).adjugate j k := by
    simp_rw [Matrix.adjugate_apply]; refine hdet _ fun a b ↦ ?_
    by_cases hak : a = k
    · subst hak; simp only [Matrix.updateRow_self]; exact measurable_const
    · simp only [Matrix.updateRow_ne hak]; exact hentry a b
  rw [show (fun ω ↦ (designMatrix (fun r ↦ p r ω) lam cMu s)⁻¹ j k) = fun ω ↦
      (designMatrix (fun r ↦ p r ω) lam cMu s).det⁻¹ *
        (designMatrix (fun r ↦ p r ω) lam cMu s).adjugate j k from
    funext fun ω ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']]
  exact (hdet _ hentry).inv.mul hadj

private lemma measurable_gamma_comp {Ω : Type*} [MeasurableSpace Ω]
    {pMin pMax : Fin N → ℝ} {mu : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    (game : StrongConcaveContractionGame N pMin pMax mu thetaTrue)
    {p : Ω → (Fin N → ℝ)} (hp_meas : Measurable p)
    (hp_mem : ∀ ω, p ω ∈ jointPriceSet pMin pMax) (i : Fin N) :
    Measurable fun ω ↦ game.gamma i (p ω) := by
  let S := jointPriceSet pMin pMax
  let f : ↥S → ℝ := fun x ↦ game.gamma i x.1
  have hlip : LipschitzWith (Real.sqrt N).toNNReal f := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
    have hcoord : |game.gamma i x.1 - game.gamma i y.1| ≤
        euclNorm (fun j ↦ game.gamma j x.1 - game.gamma j y.1) := by
      rw [euclNorm_eq_sqrt_sum_sq, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum
        (f := fun j ↦ (game.gamma j x.1 - game.gamma j y.1) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    have hcontr : euclNorm (fun j ↦ game.gamma j x.1 - game.gamma j y.1) ≤
        game.contractionConst * euclNorm (fun j ↦ x.1 j - y.1 j) := by
      simpa only [jointBestResponse_apply] using game.gamma_contraction x.1 x.2 y.1 y.2
    have heucl_le : euclNorm (fun j ↦ x.1 j - y.1 j) ≤ Real.sqrt N * dist x y := by
      rw [euclNorm_eq_sqrt_sum_sq, show Real.sqrt (N : ℝ) * dist x y =
          Real.sqrt ((N : ℝ) * dist x y ^ 2) by
        rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq dist_nonneg]]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ j : Fin N, (x.1 j - y.1 j) ^ 2
          ≤ ∑ _j : Fin N, dist x y ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hle : |x.1 j - y.1 j| ≤ dist x y := by
              simpa only [Real.dist_eq, Subtype.dist_eq] using dist_le_pi_dist x.1 y.1 j
            exact sq_le_sq' (by linarith [abs_le.mp hle, dist_nonneg (x := x) (y := y)])
              (by linarith [abs_le.mp hle])
        _ = (N : ℝ) * dist x y ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have h1 := hcoord.trans (hcontr.trans (mul_le_of_le_one_left (euclNorm_nonneg _)
      game.contractionConst_lt_one.le))
    simpa only [f, Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg N)] using h1.trans heucl_le
  exact hlip.continuous.measurable.comp (hp_meas.subtype_mk (h := hp_mem))

private lemma measurableSet_goodAnytimeEvent {Ω : Type*} [MeasurableSpace Ω]
    [NeZero N] {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (B : BoundedParamSpace N) (link : SmoothLink N U)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    {p : ℕ → Ω → (Fin N → ℝ)} (hPriceMeas : ∀ t, Measurable (p t))
    (hp_mem : ∀ ω t, p t ω ∈ jointPriceSet pMin pMax) (lam delta : ℝ) (T : ℕ) :
    MeasurableSet {ω | (fun t ↦ p t ω) ∈
      goodAnytimeEvent pMin pMax link.mu B.thetaTrue game
        link.lMu link.cMu B.thetaBound lam delta T} := by
  rw [show {ω | (fun t ↦ p t ω) ∈ goodAnytimeEvent pMin pMax link.mu B.thetaTrue game
      link.lMu link.cMu B.thetaBound lam delta T} = ⋂ t ∈ Finset.Icc 1 T,
      {ω | euclNorm (fun i ↦ p t ω i - game.gamma i (p (t - 1) ω)) ^ 2 ≤
        anytimeGapConst game.xi * totalUcbBonusScaled (fun s ↦ p s ω) T (t - 1)
          link.lMu link.cMu B.thetaBound (priceNormBound pMax) lam delta}
    from Set.ext fun ω ↦ by simp [mem_goodAnytimeEvent_iff]]
  refine Finset.measurableSet_biInter _ fun t _ ↦ measurableSet_le ?_ ?_
  · simp_rw [euclNorm_eq_sqrt_sum_sq]
    exact (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp (hPriceMeas t)).sub
        (measurable_gamma_comp game (hPriceMeas (t - 1)) (fun ω ↦ hp_mem ω (t - 1)) i)).pow_const
          2)).pow_const 2
  · simp_rw [totalUcbBonusScaled_def, ucbBonusScaled_def, invMatNorm_def]
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
    have hp_meas := (measurable_pi_apply i).comp (hPriceMeas (t - 1 + 1))
    have hv_meas : ∀ j : Fin N,
        Measurable fun ω ↦ Function.update (p (t - 1) ω) i (p (t - 1 + 1) ω i) j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp_rw [Function.update_self]; exact hp_meas
      · simp_rw [Function.update_of_ne hji]
        exact (measurable_pi_apply j).comp (hPriceMeas (t - 1))
    refine (measurable_const.mul hp_meas).mul (Real.continuous_sqrt.measurable.comp ?_)
    simp_rw [dotProduct, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦ (hv_meas j).mul (Finset.measurable_sum _ fun k _ ↦
      (measurable_designMatrix_inv_entry hPriceMeas lam (link.cMu i) (t - 1) j k).mul (hv_meas k))

private lemma integral_le_of_goodEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Set Ω} (hG_meas : MeasurableSet G)
    {f : Ω → ℝ} (hf_meas : Measurable f) {B_good M_tot : ℝ} (hB_nn : 0 ≤ B_good)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_tot : ∀ ω, f ω ≤ M_tot) (hf_good : ∀ ω ∈ G, f ω ≤ B_good) :
    ∫ ω, f ω ∂P ≤ B_good + M_tot * P.real Gᶜ := by
  have hf_int : Integrable f P := Integrable.of_bound hf_meas.aestronglyMeasurable M_tot
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn ω)]; exact hf_tot ω)
  let g : Ω → ℝ := G.indicator (fun _ ↦ B_good) + Gᶜ.indicator (fun _ ↦ M_tot)
  have hg_int : Integrable g P := ((integrable_const B_good).indicator hG_meas).add
    ((integrable_const M_tot).indicator hG_meas.compl)
  have hmono := integral_mono hf_int hg_int fun ω ↦ by
    by_cases hω : ω ∈ G
    · simp only [g, Pi.add_apply, Set.indicator_of_mem hω,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]; exact hf_good ω hω
    · simp only [g, Pi.add_apply, Set.indicator_of_notMem hω,
        Set.indicator_of_mem (Set.mem_compl hω), zero_add]; exact hf_tot ω
  have hg_eq : ∫ ω, g ω ∂P = P.real G * B_good + P.real Gᶜ * M_tot := by
    simp only [g, Pi.add_apply]
    rw [integral_add ((integrable_const B_good).indicator hG_meas)
      ((integrable_const M_tot).indicator hG_meas.compl), integral_indicator_const B_good hG_meas,
      integral_indicator_const M_tot hG_meas.compl, smul_eq_mul, smul_eq_mul]
  have hPG_le1 : P.real G ≤ 1 := by
    rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using measure_mono (μ := P) (Set.subset_univ G))
  nlinarith

private lemma integral_le_of_goodEvent_affine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Set Ω} (hG_meas : MeasurableSet G)
    {f g : Ω → ℝ} (hf_meas : Measurable f) {A B M_tot : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg_nn : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g P)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_tot : ∀ ω, f ω ≤ M_tot)
    (hf_good : ∀ ω ∈ G, f ω ≤ A + B * g ω) :
    ∫ ω, f ω ∂P ≤ A + B * ∫ ω, g ω ∂P + M_tot * P.real Gᶜ := by
  have hf_int : Integrable f P := Integrable.of_bound hf_meas.aestronglyMeasurable M_tot
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn ω)]; exact hf_tot ω)
  let h : Ω → ℝ := fun ω ↦ A + B * g ω + Gᶜ.indicator (fun _ ↦ M_tot) ω
  have hh_int : Integrable h P := ((integrable_const A).add (hg_int.const_mul B)).add
    ((integrable_const M_tot).indicator hG_meas.compl)
  have hmono := integral_mono hf_int hh_int fun ω ↦ by
    dsimp only [h]
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]
      exact hf_good ω hω
    · rw [Set.indicator_of_mem (Set.mem_compl hω)]
      have hABg : 0 ≤ A + B * g ω := add_nonneg hA (mul_nonneg hB (hg_nn ω))
      linarith [hf_tot ω]
  have hh_eq : ∫ ω, h ω ∂P = A + B * ∫ ω, g ω ∂P + M_tot * P.real Gᶜ := by
    have h1 : ∫ ω, h ω ∂P =
        (∫ ω, A + B * g ω ∂P) + ∫ ω, Gᶜ.indicator (fun _ ↦ M_tot) ω ∂P :=
      integral_add ((integrable_const A).add (hg_int.const_mul B))
        ((integrable_const M_tot).indicator hG_meas.compl)
    have h2 : ∫ ω, A + B * g ω ∂P = (∫ _ : Ω, A ∂P) + ∫ ω, B * g ω ∂P :=
      integral_add (integrable_const A) (hg_int.const_mul B)
    rw [h1, h2, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_indicator_const M_tot hG_meas.compl, smul_eq_mul, mul_comm M_tot]
  exact hmono.trans_eq hh_eq

private lemma measurable_model_price {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NeZero N] {b : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    (M : CanonicalExpFamilyModel N mΩ P b thetaTrue) (t : ℕ) : Measurable (M.price t) := by
  cases t with
  | zero => exact M.price_zero_measurable.measurable
  | succ s => exact ((M.price_succ_measurable ⟨0, NeZero.pos N⟩ s).mono
      ((M.augFilt ⟨0, NeZero.pos N⟩).le' s)).measurable

private lemma integrable_priceVarSum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NeZero N] {b : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i)
    (M : CanonicalExpFamilyModel N mΩ P b thetaTrue)
    (hprice_mem : ∀ ω t, M.price t ω ∈ jointPriceSet pMin pMax) (T : ℕ) :
    Integrable
      (fun ω ↦ ∑ t ∈ Finset.range T, ∑ j : Fin N, |M.price (t + 1) ω j - M.price t ω j|) P := by
  have hPriceMeas : ∀ t, Measurable (M.price t) := measurable_model_price M
  have hmeas : Measurable
      (fun ω ↦ ∑ t ∈ Finset.range T, ∑ j : Fin N, |M.price (t + 1) ω j - M.price t ω j|) := by
    simp_rw [← Real.norm_eq_abs]
    exact Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun j _ ↦
      (((measurable_pi_apply j).comp (hPriceMeas (t + 1))).sub
        ((measurable_pi_apply j).comp (hPriceMeas t))).norm
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((T : ℝ) * (N : ℝ) * priceNormBound pMax) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    abs_nonneg _)]
  calc ∑ t ∈ Finset.range T, ∑ j : Fin N, |M.price (t + 1) ω j - M.price t ω j|
      ≤ ∑ _t ∈ Finset.range T, ∑ _j : Fin N, priceNormBound pMax :=
        Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ by
          obtain ⟨hlo1, hhi1⟩ := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp
            (hprice_mem ω (t + 1)) j)
          obtain ⟨hlo0, hhi0⟩ := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp
            (hprice_mem ω t) j)
          have hp_nn : 0 ≤ pMax j := (hpMin j).trans (hlo0.trans hhi0)
          have hle_pmax : |M.price (t + 1) ω j - M.price t ω j| ≤ pMax j :=
            abs_le.mpr ⟨by linarith [hpMin j], by linarith [hpMin j]⟩
          have hpmax_le : pMax j ≤ priceNormBound pMax := by
            rw [priceNormBound_def, ← Real.sqrt_sq hp_nn]
            exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k ↦ pMax k ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
          exact hle_pmax.trans hpmax_le
    _ = (T : ℝ) * (N : ℝ) * priceNormBound pMax := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
          nsmul_eq_mul]; ring

private lemma goodAnytimeEvent_meas_and_compl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NeZero N] {U : Fin N → Set ℝ}
    {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i) (B : BoundedParamSpace N)
    (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hcurv_ext : ∀ i, ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) → link.cMu i ≤ deriv (link.mu i) u)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
    {thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)} {lam delta : ℝ}
    (hlam : 0 < lam) (hdelta0 : 0 < delta) (hdelta1 : delta < 1) (T : ℕ)
    (htraj : ∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu B.thetaBound link.cMu link.lMu
      lam delta T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
      (thetaHat · ω) (thetaTilde · ω)) :
    (∀ ω t, M.price t ω ∈ jointPriceSet pMin pMax) ∧
      MeasurableSet {ω | (fun t ↦ M.price t ω) ∈
        goodAnytimeEvent pMin pMax link.mu B.thetaTrue game
          link.lMu link.cMu B.thetaBound lam delta T} ∧
      P.real {ω | (fun t ↦ M.price t ω) ∈
        goodAnytimeEvent pMin pMax link.mu B.thetaTrue game
          link.lMu link.cMu B.thetaBound lam delta T}ᶜ ≤ 2 * (N : ℝ) * delta := by
  have hPriceMeas : ∀ t, Measurable (M.price t) := measurable_model_price M
  have hprice_mem : ∀ ω t, M.price t ω ∈ jointPriceSet pMin pMax :=
    fun ω ↦ (isPMLGLUCBTrajectory_iff.mp (htraj ω)).1
  exact ⟨hprice_mem,
    measurableSet_goodAnytimeEvent B link game hPriceMeas hprice_mem lam delta T,
    prob_compl_goodAnytimeEvent_le B link hU hpMin hcurv_ext game M hlam hdelta0 hdelta1 T htraj⟩

private lemma measurable_instRegret {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NeZero N] {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ} (B : BoundedParamSpace N)
    (link : SmoothLink N U) (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
    (hprice_mem : ∀ ω t, M.price t ω ∈ jointPriceSet pMin pMax) (t : ℕ) (i : Fin N) :
    Measurable fun ω ↦ instRegret link.mu B.thetaTrue game.gamma i (M.price t ω) := by
  have hPriceMeas : ∀ s, Measurable (M.price s) := measurable_model_price M
  have hmu_cont : Continuous (link.mu i) :=
    (show link.mu i = deriv (link.cumulant i) from funext (link.mu_eq_deriv i)) ▸
      (link.cumulant_contDiff i).continuous_deriv (by norm_num)
  have hinner : ∀ (q : Ω → (Fin N → ℝ)), Measurable q →
      Measurable fun ω ↦ innerVec (B.thetaTrue i) (q ω) := fun q hq ↦ by
    simp_rw [innerVec_def]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ((measurable_pi_apply j).comp hq)
  simp_rw [instRegret_def, unilateralRevenue_def, expectedRevenue_def, Function.update_self]
  have hgamma_t := measurable_gamma_comp game (hPriceMeas t) (fun ω ↦ hprice_mem ω t) i
  have hupd_meas : Measurable fun ω ↦
      Function.update (M.price t ω) i (game.gamma i (M.price t ω)) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp_rw [Function.update_self]; exact hgamma_t
      · simp_rw [Function.update_of_ne hji]; exact (measurable_pi_apply j).comp (hPriceMeas t)
  exact (hgamma_t.mul (hmu_cont.measurable.comp (hinner _ hupd_meas))).sub
    (((measurable_pi_apply i).comp (hPriceMeas t)).mul
      (hmu_cont.measurable.comp (hinner _ (hPriceMeas t))))

private lemma measurable_nashSq_at {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NeZero N] {b : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    (M : CanonicalExpFamilyModel N mΩ P b thetaTrue) (pStar : Fin N → ℝ) (t : ℕ) :
    Measurable fun ω ↦ euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 := by
  have hPriceMeas := measurable_model_price M t
  simp_rw [euclNorm_eq_sqrt_sum_sq]
  exact (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j _ ↦
    (((measurable_pi_apply j).comp hPriceMeas).sub measurable_const).pow_const 2)).pow_const 2

private lemma integrable_nashSq_at {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NeZero N] {b : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i)
    (M : CanonicalExpFamilyModel N mΩ P b thetaTrue)
    (hprice_mem : ∀ ω t, M.price t ω ∈ jointPriceSet pMin pMax) {pStar : Fin N → ℝ}
    (hpStar_mem : pStar ∈ jointPriceSet pMin pMax) (t : ℕ) :
    Integrable (fun ω ↦ euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2) P :=
  Integrable.of_bound (measurable_nashSq_at M pStar t).aestronglyMeasurable
    ((2 * priceNormBound pMax) ^ 2) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact euclNorm_sub_sq_le_four_mul_priceNormBound_sq hpMin (hprice_mem ω t) hpStar_mem)

/-- Event-decomposition bound for `cumulativeRegret` given a deterministic good-event bound
`B_good` on $\sum_{t=1}^T \lVert \mathbf{p}^{(t)} - \mathbf{p}^\star \rVert_2^2$. -/
lemma regret_of_goodBound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NeZero N] {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (hp : ∀ i, pMin i ≤ pMax i) (B : BoundedParamSpace N)
    (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hcurv_ext : ∀ i, ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) → link.cMu i ≤ deriv (link.mu i) u)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue link.mu B.thetaTrue) pStar)
    (hint : ∀ p ∈ jointPriceSet pMin pMax, ∀ i, game.gamma i p ∈ Set.Ioo (pMin i) (pMax i))
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
    {thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)} {lam delta B_good : ℝ}
    (hlam : 0 < lam) (hdelta0 : 0 < delta) (hdelta1 : delta < 1) (T : ℕ)
    (htraj : ∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu B.thetaBound link.cMu link.lMu
      lam delta T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
      (thetaHat · ω) (thetaTilde · ω))
    (hB_nn : 0 ≤ B_good)
    (hB_good : ∀ ω, (fun t ↦ M.price t ω) ∈ goodAnytimeEvent pMin pMax link.mu B.thetaTrue game
        link.lMu link.cMu B.thetaBound lam delta T →
      ∑ t ∈ Finset.Icc 1 T, euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 ≤ B_good)
    (i : Fin N) :
    cumulativeRegret P link.mu B.thetaTrue game.gamma M.price i T ≤
      2 * revSecondDerivBound B link pMax i * (game.contractionConst ^ 2 + 1) * B_good +
        (T : ℝ) * (2 * link.demandBound i * pMax i) * (2 * (N : ℝ) * delta) := by
  have hPriceMeas : ∀ t, Measurable (M.price t) := measurable_model_price M
  have hprice_mem : ∀ ω t, M.price t ω ∈ jointPriceSet pMin pMax :=
    fun ω ↦ (isPMLGLUCBTrajectory_iff.mp (htraj ω)).1
  have hG_meas := measurableSet_goodAnytimeEvent B link game hPriceMeas hprice_mem lam delta T
  have hcompl :=
    prob_compl_goodAnytimeEvent_le B link hU hpMin hcurv_ext game M hlam hdelta0 hdelta1 T htraj
  have hquad_nn : 0 ≤ 2 * revSecondDerivBound B link pMax i * (game.contractionConst ^ 2 + 1) := by
    have := revSecondDerivBound_nonneg B link ((hpMin i).trans (hp i)); positivity
  have hmu_cont : Continuous (link.mu i) :=
    (show link.mu i = deriv (link.cumulant i) from funext (link.mu_eq_deriv i)) ▸
      (link.cumulant_contDiff i).continuous_deriv (by norm_num)
  have hinner : ∀ (q : Ω → (Fin N → ℝ)), Measurable q →
      Measurable fun ω ↦ innerVec (B.thetaTrue i) (q ω) := fun q hq ↦ by
    simp_rw [innerVec_def]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ((measurable_pi_apply j).comp hq)
  have hinst_meas : ∀ t : ℕ,
      Measurable fun ω ↦ instRegret link.mu B.thetaTrue game.gamma i (M.price t ω) := fun t ↦ by
    simp_rw [instRegret_def, unilateralRevenue_def, expectedRevenue_def, Function.update_self]
    have hgamma_t := measurable_gamma_comp game (hPriceMeas t) (fun ω ↦ hprice_mem ω t) i
    have hupd_meas : Measurable fun ω ↦
        Function.update (M.price t ω) i (game.gamma i (M.price t ω)) :=
      measurable_pi_iff.mpr fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp_rw [Function.update_self]; exact hgamma_t
        · simp_rw [Function.update_of_ne hji]; exact (measurable_pi_apply j).comp (hPriceMeas t)
    exact (hgamma_t.mul (hmu_cont.measurable.comp (hinner _ hupd_meas))).sub
      (((measurable_pi_apply i).comp (hPriceMeas t)).mul
        (hmu_cont.measurable.comp (hinner _ (hPriceMeas t))))
  have hint_le := integral_le_of_goodEvent (P := P) hG_meas
    (Finset.measurable_sum _ fun t _ ↦ hinst_meas t) (mul_nonneg hquad_nn hB_nn)
    (M_tot := (T : ℝ) * (2 * link.demandBound i * pMax i))
    (fun ω ↦ Finset.sum_nonneg fun t _ ↦ instRegret_nonneg game (hprice_mem ω t))
    (fun ω ↦ (Finset.sum_le_sum fun t _ ↦ instRegret_le_two_mul_demandBound_mul_priceBound B link
      hU game hpMin (hprice_mem ω t)).trans_eq
      (by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]))
    (fun ω hω ↦ (Finset.sum_le_sum fun t _ ↦ instRegret_le_mul_euclNorm_sub_nash_sq B link hU
      game hpMin hNE (hprice_mem ω t) (hint (M.price t ω) (hprice_mem ω t) i)).trans
      ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (hB_good ω hω) hquad_nn)))
  have hM_nn : 0 ≤ (T : ℝ) * (2 * link.demandBound i * pMax i) := by
    have := (link.demandBound_pos i).le; have := (hpMin i).trans (hp i); positivity
  have hcr : cumulativeRegret P link.mu B.thetaTrue game.gamma M.price i T =
      ∫ ω, ∑ t ∈ Finset.Icc 1 T, instRegret link.mu B.thetaTrue game.gamma i (M.price t ω) ∂P :=
    cumulativeRegret_def P link.mu B.thetaTrue game.gamma M.price i T
  rw [hcr]; exact hint_le.trans (add_le_add_right (mul_le_mul_of_nonneg_left hcompl hM_nn) _)

/-- Event-decomposition bound for $\sum_{t=1}^T \mathbb{E}[\lVert \mathbf{p}^{(t)} -
\mathbf{p}^\star \rVert_2^2]$ given a deterministic good-event bound `B_good`. -/
lemma nash_expected_sq_of_goodBound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NeZero N] {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hcurv_ext : ∀ i, ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) → link.cMu i ≤ deriv (link.mu i) u)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue link.mu B.thetaTrue) pStar)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
    {thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)} {lam delta B_good : ℝ}
    (hlam : 0 < lam) (hdelta0 : 0 < delta) (hdelta1 : delta < 1) (T : ℕ)
    (htraj : ∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu B.thetaBound link.cMu link.lMu
      lam delta T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
      (thetaHat · ω) (thetaTilde · ω))
    (hB_nn : 0 ≤ B_good)
    (hB_good : ∀ ω, (fun t ↦ M.price t ω) ∈ goodAnytimeEvent pMin pMax link.mu B.thetaTrue game
        link.lMu link.cMu B.thetaBound lam delta T →
      ∑ t ∈ Finset.Icc 1 T, euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 ≤ B_good) :
    ∑ t ∈ Finset.Icc 1 T, ∫ ω, euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 ∂P ≤
      B_good + (T : ℝ) * (2 * priceNormBound pMax) ^ 2 * (2 * (N : ℝ) * delta) := by
  have hPriceMeas : ∀ t, Measurable (M.price t) := measurable_model_price M
  have hpStar_mem := mem_jointPriceSet_iff.mpr hNE.mem
  have hprice_mem : ∀ ω t, M.price t ω ∈ jointPriceSet pMin pMax :=
    fun ω ↦ (isPMLGLUCBTrajectory_iff.mp (htraj ω)).1
  have hG_meas := measurableSet_goodAnytimeEvent B link game hPriceMeas hprice_mem lam delta T
  have hcompl :=
    prob_compl_goodAnytimeEvent_le B link hU hpMin hcurv_ext game M hlam hdelta0 hdelta1 T htraj
  have hmeas_sq : ∀ t : ℕ, Measurable fun ω ↦ euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 :=
    fun t ↦ by
      simp_rw [euclNorm_eq_sqrt_sum_sq]
      exact (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j _ ↦
        (((measurable_pi_apply j).comp (hPriceMeas t)).sub measurable_const).pow_const 2)).pow_const
        2
  have hint_t : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2) P := fun t _ ↦
    Integrable.of_bound (hmeas_sq t).aestronglyMeasurable ((2 * priceNormBound pMax) ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact euclNorm_sub_sq_le_four_mul_priceNormBound_sq hpMin (hprice_mem ω t) hpStar_mem)
  rw [(integral_finsetSum (Finset.Icc 1 T) hint_t).symm]
  exact (integral_le_of_goodEvent (P := P) hG_meas (Finset.measurable_sum _ fun t _ ↦ hmeas_sq t)
    hB_nn (M_tot := (T : ℝ) * (2 * priceNormBound pMax) ^ 2)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun ω ↦ (Finset.sum_le_sum fun t _ ↦ euclNorm_sub_sq_le_four_mul_priceNormBound_sq hpMin
      (hprice_mem ω t) hpStar_mem).trans_eq
      (by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul])) hB_good).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hcompl (by positivity)) _)

/-- Event-decomposition bound for `cumulativeRegret` given an affine good-event bound
$A + B \sum_{t=0}^{T-1} \sum_{j=1}^N |p_j^{(t+1)} - p_j^{(t)}|$ on
$\sum_{t=1}^T \lVert \mathbf{p}^{(t)} - \mathbf{p}^\star \rVert_2^2$. -/
lemma regret_of_affine_goodBound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NeZero N] {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (hp : ∀ i, pMin i ≤ pMax i) (B : BoundedParamSpace N)
    (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hcurv_ext : ∀ i, ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) → link.cMu i ≤ deriv (link.mu i) u)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue link.mu B.thetaTrue) pStar)
    (hint : ∀ p ∈ jointPriceSet pMin pMax, ∀ i, game.gamma i p ∈ Set.Ioo (pMin i) (pMax i))
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
    {thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)} {lam delta A B_aff : ℝ}
    (hlam : 0 < lam) (hdelta0 : 0 < delta) (hdelta1 : delta < 1) (T : ℕ)
    (htraj : ∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu B.thetaBound link.cMu link.lMu
      lam delta T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
      (thetaHat · ω) (thetaTilde · ω))
    (hA : 0 ≤ A) (hB : 0 ≤ B_aff)
    (hB_good : ∀ ω, (fun t ↦ M.price t ω) ∈ goodAnytimeEvent pMin pMax link.mu B.thetaTrue game
        link.lMu link.cMu B.thetaBound lam delta T →
      ∑ t ∈ Finset.Icc 1 T, euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 ≤
        A + B_aff * ∑ t ∈ Finset.range T, ∑ j : Fin N, |M.price (t + 1) ω j - M.price t ω j|)
    (i : Fin N) :
    cumulativeRegret P link.mu B.thetaTrue game.gamma M.price i T ≤
      2 * revSecondDerivBound B link pMax i * (game.contractionConst ^ 2 + 1) *
        (A + B_aff * ∫ ω, ∑ t ∈ Finset.range T, ∑ j : Fin N,
          |M.price (t + 1) ω j - M.price t ω j| ∂P) +
        (T : ℝ) * (2 * link.demandBound i * pMax i) * (2 * (N : ℝ) * delta) := by
  obtain ⟨hprice_mem, hG_meas, hcompl⟩ :=
    goodAnytimeEvent_meas_and_compl hpMin B link hU hcurv_ext game M hlam hdelta0 hdelta1 T htraj
  have hquad_nn : 0 ≤ 2 * revSecondDerivBound B link pMax i * (game.contractionConst ^ 2 + 1) := by
    have := revSecondDerivBound_nonneg B link ((hpMin i).trans (hp i)); positivity
  have hint_le := integral_le_of_goodEvent_affine (P := P) hG_meas
    (Finset.measurable_sum _ fun t _ ↦ measurable_instRegret B link game M hprice_mem t i)
    (mul_nonneg hquad_nn hA) (mul_nonneg hquad_nn hB)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (integrable_priceVarSum hpMin M hprice_mem T)
    (M_tot := (T : ℝ) * (2 * link.demandBound i * pMax i))
    (fun ω ↦ Finset.sum_nonneg fun t _ ↦ instRegret_nonneg game (hprice_mem ω t))
    (fun ω ↦ (Finset.sum_le_sum fun t _ ↦ instRegret_le_two_mul_demandBound_mul_priceBound B link
      hU game hpMin (hprice_mem ω t)).trans_eq
      (by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]))
    (fun ω hω ↦ ((Finset.sum_le_sum fun t _ ↦ instRegret_le_mul_euclNorm_sub_nash_sq B link hU
      game hpMin hNE (hprice_mem ω t) (hint (M.price t ω) (hprice_mem ω t) i)).trans
      ((Finset.mul_sum _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_left (hB_good ω hω) hquad_nn))).trans_eq (by ring))
  have hM_nn : 0 ≤ (T : ℝ) * (2 * link.demandBound i * pMax i) := by
    have := (link.demandBound_pos i).le; have := (hpMin i).trans (hp i); positivity
  rw [cumulativeRegret_def]
  linarith [mul_le_mul_of_nonneg_left hcompl hM_nn]

/-- Event-decomposition bound for $\sum_{t=1}^T \mathbb{E}[\lVert \mathbf{p}^{(t)} -
\mathbf{p}^\star \rVert_2^2]$ given an affine good-event bound
$A + B \sum_{t=0}^{T-1} \sum_{j=1}^N |p_j^{(t+1)} - p_j^{(t)}|$. -/
lemma nash_expected_sq_of_affine_goodBound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NeZero N] {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hcurv_ext : ∀ i, ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) → link.cMu i ≤ deriv (link.mu i) u)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue link.mu B.thetaTrue) pStar)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
    {thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)} {lam delta A B_aff : ℝ}
    (hlam : 0 < lam) (hdelta0 : 0 < delta) (hdelta1 : delta < 1) (T : ℕ)
    (htraj : ∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu B.thetaBound link.cMu link.lMu
      lam delta T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
      (thetaHat · ω) (thetaTilde · ω))
    (hA : 0 ≤ A) (hB : 0 ≤ B_aff)
    (hB_good : ∀ ω, (fun t ↦ M.price t ω) ∈ goodAnytimeEvent pMin pMax link.mu B.thetaTrue game
        link.lMu link.cMu B.thetaBound lam delta T →
      ∑ t ∈ Finset.Icc 1 T, euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 ≤
        A + B_aff * ∑ t ∈ Finset.range T, ∑ j : Fin N, |M.price (t + 1) ω j - M.price t ω j|) :
    ∑ t ∈ Finset.Icc 1 T, ∫ ω, euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 ∂P ≤
      A + B_aff * ∫ ω, ∑ t ∈ Finset.range T, ∑ j : Fin N,
          |M.price (t + 1) ω j - M.price t ω j| ∂P +
        (T : ℝ) * (2 * priceNormBound pMax) ^ 2 * (2 * (N : ℝ) * delta) := by
  have hpStar_mem := mem_jointPriceSet_iff.mpr hNE.mem
  obtain ⟨hprice_mem, hG_meas, hcompl⟩ :=
    goodAnytimeEvent_meas_and_compl hpMin B link hU hcurv_ext game M hlam hdelta0 hdelta1 T htraj
  rw [(integral_finsetSum (Finset.Icc 1 T) fun t _ ↦
    integrable_nashSq_at hpMin M hprice_mem hpStar_mem t).symm]
  exact (integral_le_of_goodEvent_affine (P := P) hG_meas
    (Finset.measurable_sum _ fun t _ ↦ measurable_nashSq_at M pStar t) hA hB
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (integrable_priceVarSum hpMin M hprice_mem T)
    (M_tot := (T : ℝ) * (2 * priceNormBound pMax) ^ 2)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun ω ↦ (Finset.sum_le_sum fun t _ ↦ euclNorm_sub_sq_le_four_mul_priceNormBound_sq hpMin
      (hprice_mem ω t) hpStar_mem).trans_eq
      (by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul])) hB_good).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hcompl (by positivity)) _)

private lemma probMeasure_nonempty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  have : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun ω _ ↦ h ⟨ω⟩
  simpa [this] using measure_univ (μ := P)

/-- Package nonnegativity and the deterministic good-event bound for `nashDistGoodBound` under
cumulative price-variation control. -/
lemma explicit_var_goodBound_ok {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NeZero N] {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (hp : ∀ i, pMin i ≤ pMax i) (B : BoundedParamSpace N)
    (link : SmoothLink N U) (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    {pStar : Fin N → ℝ} (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue link.mu B.thetaTrue) pStar)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
    {thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)} {lam delta cMax cVar : ℝ}
    (hlam : 0 < lam) (hcMax : ∀ j, link.cMu j ≤ cMax)
    (hreg : ∀ j, link.cMu j * priceNormBound pMax ^ 2 ≤ lam) (T : ℕ)
    (htraj : ∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu B.thetaBound link.cMu link.lMu
      lam delta T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
      (thetaHat · ω) (thetaTilde · ω))
    (hvar : ∀ ω, ∀ j, ∑ t ∈ Finset.range T, |M.price (t + 1) ω j - M.price t ω j| ≤
      cVar * Real.sqrt ((T : ℝ) * Real.log (1 + (T : ℝ) / ((N : ℝ) * lam)))) :
    0 ≤ nashDistGoodBound pMax game.xi game.contractionConst link.lMu link.cMu B.thetaBound
        cMax cVar lam delta T ∧
      ∀ ω, (fun t ↦ M.price t ω) ∈ goodAnytimeEvent pMin pMax link.mu B.thetaTrue game
          link.lMu link.cMu B.thetaBound lam delta T →
        ∑ t ∈ Finset.Icc 1 T, euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 ≤
          nashDistGoodBound pMax game.xi game.contractionConst link.lMu link.cMu B.thetaBound
            cMax cVar lam delta T :=
  let ⟨ω₀⟩ := probMeasure_nonempty P
  let j0 : Fin N := ⟨0, NeZero.pos N⟩
  ⟨nashDistGoodBound_nonneg hpMin hp game.xi_pos game.contractionConst_nonneg
    game.contractionConst_lt_one (fun j ↦ (link.lMu_pos j).le) link.cMu_pos
    (fun j ↦ (B.thetaBound_pos j).le) hlam hcMax T fun hT ↦
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
      have := Nat.cast_pos.mpr hT
      nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hvar ω₀ j0))
        (Real.sqrt_pos.mpr (mul_pos this (Real.log_pos (lt_add_of_pos_right 1 (by positivity))))),
    fun ω hω ↦ sum_sq_euclNorm_sub_nash_le_nashDistGoodBound hpMin hp game hNE
      (isPMLGLUCBTrajectory_iff.mp (htraj ω)).1 (fun j ↦ (link.lMu_pos j).le) link.cMu_pos
      (fun j ↦ (B.thetaBound_pos j).le) hlam hcMax hreg T (hvar ω) hω⟩

/-- **Explicit non-asymptotic cumulative Nash-distance bound (`\eqref{ineq:regret-nash}`,
`main.tex:881-922`)**: combining Proposition 4.2, Step 1 contraction, confidence-multiplier
monotonicity, and Lemma D.2 under cumulative price-variation control. -/
theorem sum_expected_sq_euclNorm_sub_nash_le_explicit_of_variation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [NeZero N]
    {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i)
    (hp : ∀ i, pMin i ≤ pMax i) (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hcurv_ext : ∀ i, ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) → link.cMu i ≤ deriv (link.mu i) u)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue link.mu B.thetaTrue) pStar)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
    {thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)} {lam delta cMax cVar : ℝ}
    (hlam : 0 < lam) (hcMax : ∀ j, link.cMu j ≤ cMax)
    (hreg : ∀ j, link.cMu j * priceNormBound pMax ^ 2 ≤ lam) (hdelta0 : 0 < delta)
    (hdelta1 : delta < 1) (T : ℕ)
    (htraj : ∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu B.thetaBound link.cMu link.lMu
      lam delta T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
      (thetaHat · ω) (thetaTilde · ω))
    (hvar : ∀ ω, ∀ j, ∑ t ∈ Finset.range T, |M.price (t + 1) ω j - M.price t ω j| ≤
      cVar * Real.sqrt ((T : ℝ) * Real.log (1 + (T : ℝ) / ((N : ℝ) * lam)))) :
    ∑ t ∈ Finset.Icc 1 T, ∫ ω, euclNorm (fun j ↦ M.price t ω j - pStar j) ^ 2 ∂P ≤
      nashDistGoodBound pMax game.xi game.contractionConst
        link.lMu link.cMu B.thetaBound cMax cVar lam delta T +
      (T : ℝ) * (2 * priceNormBound pMax) ^ 2 * (2 * (N : ℝ) * delta) :=
  let ⟨hB_nn, hB_good⟩ := explicit_var_goodBound_ok hpMin hp B link game hNE M hlam hcMax hreg
    T htraj hvar
  nash_expected_sq_of_goodBound hpMin B link hU hcurv_ext game hNE M hlam hdelta0 hdelta1 T
    htraj hB_nn hB_good

/-- **Explicit non-asymptotic regret bound (`\eqref{eq:regret_dependence_on_lambda}`,
`main.tex:860-908`)**: explicit dependence of $\mathrm{Reg}_i(T)$ on $N, T, \lambda, \delta$,
and problem constants under cumulative price-variation control. -/
theorem cumulativeRegret_le_explicit_of_variation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [NeZero N]
    {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i)
    (hp : ∀ i, pMin i ≤ pMax i) (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hcurv_ext : ∀ i, ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) → link.cMu i ≤ deriv (link.mu i) u)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue link.mu B.thetaTrue) pStar)
    (hint : ∀ p ∈ jointPriceSet pMin pMax, ∀ i, game.gamma i p ∈ Set.Ioo (pMin i) (pMax i))
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
    {thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)} {lam delta cMax cVar : ℝ}
    (hlam : 0 < lam) (hcMax : ∀ j, link.cMu j ≤ cMax)
    (hreg : ∀ j, link.cMu j * priceNormBound pMax ^ 2 ≤ lam) (hdelta0 : 0 < delta)
    (hdelta1 : delta < 1) (T : ℕ)
    (htraj : ∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu B.thetaBound link.cMu link.lMu
      lam delta T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
      (thetaHat · ω) (thetaTilde · ω))
    (hvar : ∀ ω, ∀ j, ∑ t ∈ Finset.range T, |M.price (t + 1) ω j - M.price t ω j| ≤
      cVar * Real.sqrt ((T : ℝ) * Real.log (1 + (T : ℝ) / ((N : ℝ) * lam)))) (i : Fin N) :
    cumulativeRegret P link.mu B.thetaTrue game.gamma M.price i T ≤
      2 * revSecondDerivBound B link pMax i * (game.contractionConst ^ 2 + 1) *
        nashDistGoodBound pMax game.xi game.contractionConst
          link.lMu link.cMu B.thetaBound cMax cVar lam delta T +
      (T : ℝ) * (2 * link.demandBound i * pMax i) * (2 * (N : ℝ) * delta) :=
  let ⟨hB_nn, hB_good⟩ := explicit_var_goodBound_ok hpMin hp B link game hNE M hlam hcMax hreg
    T htraj hvar
  regret_of_goodBound hpMin hp B link hU hcurv_ext game hNE hint M hlam hdelta0 hdelta1 T
    htraj hB_nn hB_good i

end ExpectedBounds

end Papers.arxiv_2511_10718
