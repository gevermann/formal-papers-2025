module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Yuanwei Liu,
   and Zhiguo Ding, "Capacity Characterization of Pinching-Antenna Systems", arXiv:2506.14298 (v1),
   https://arxiv.org/abs/2506.14298v1. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2506_14298.UplinkRateProfile
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort

/-!
# Array Gain Scaling and Asymptotic Uplink Capacity Degradation (`arXiv:2506.14298`)

Asymptotic analysis of the two-user pinching-antenna system (PASS) as the number of activated
pinching antennas $N \to \infty$, covering Section III-D-4 and Appendix D:

1. **Coherent-combining array gain upper bound**: triangle-inequality upper bound
   $\lvert h_k(\mathbf{q}) \rvert^2 \le \frac{\eta}{N} \left(\sum_{n=1}^N
   \frac{1}{\sqrt{d_k^2 + (q_n - x_k)^2}}\right)^2$ and the supremum array gain bound
   $A_k^{\triangleleft}$ over $\mathcal{P}$ (as well as its spacing-only relaxation over
   $\mathcal{P}_{\mathrm{spacing}}(\Delta)$), plus compactness attainment of $A_k^{\triangleleft}$
   and counterexample refuting printed Eq. (49a) (omitted LoS propagation phase).
2. **$\mathcal{O}((\ln N)^2 / N)$ scaling law (Lemma 3)**: sorting and logarithmic telescoping
   bounds proving $A_k^{\triangleleft} \le \frac{4\eta}{N}\left(\frac{1}{d_k} +
   \frac{2}{\Delta}\ln N\right)^2$ for all $N \ge 1$ and $A_k^{\triangleleft} =
   \mathcal{O}((\ln N)^2 / N)$ as $N \to \infty$.
3. **Asymptotic rate and capacity region collapse**: convergence of $A_k^{\triangleleft}$,
   effective channel gains $\lvert h_k(\mathbf{q}) \rvert^2$, per-user rates
   $r_k^{\mathrm{U}}(\mathbf{q})$, sum-rate bounds $r_{1,2}^{\mathrm{U}}(\mathbf{q})$, and the
   full uplink capacity region $\mathcal{C}_{\mathrm{M}}^{\mathrm{U}}$ to zero as $N \to \infty$.

## Main declarations

- `eq49a_missing_los_phase_counterexample`, `arrayGainObjective`, `arrayGainObjective_def`,
  `arrayGainObjective_nonneg`, `normSq_effectiveChannel_le_arrayGainObjective`
  (in `Papers.arxiv_2506_14298`).
- `arrayGainUpperBound`, `arrayGainUpperBound_def`, `spacingArrayGainUpperBound`,
  `spacingArrayGainUpperBound_def`, `spacingArrayGainUpperBound_nonneg`,
  `arrayGainUpperBound_nonneg`, `arrayGainUpperBound_le_spacingArrayGainUpperBound`,
  `normSq_effectiveChannel_le_arrayGainUpperBound`,
  `exists_isFeasibleBeamformer_arrayGainObjective_eq_arrayGainUpperBound`.
- `sum_inv_sqrt_le_of_isSpacingFeasible`, `arrayGainObjective_le_log_sq_div`,
  `spacingArrayGainUpperBound_le_log_sq_div`, `arrayGainUpperBound_le_log_sq_div`.
- `IsExpandingWaveguideSeq`, `isExpandingWaveguideSeq_def`, `isExpandingWaveguideSeq_iff`,
  `expandingWaveguideSeq`, `expandingWaveguideSeq_def`,
  `isExpandingWaveguideSeq_expandingWaveguideSeq`,
  `exists_feasibleBeamformer_normSq_effectiveChannel_pos`,
  `exists_singlePinch_normSq_effectiveChannel_pos`,
  `isBigO_spacingArrayGainUpperBound_log_sq_div`, `isBigO_arrayGainUpperBound_log_sq_div`,
  `tendsto_log_sq_div_natCast_zero`, `tendsto_spacingArrayGainUpperBound_zero`,
  `tendsto_arrayGainUpperBound_zero`.
- `tendsto_normSq_effectiveChannel_zero`, `tendsto_perUserRate_zero`,
  `tendsto_sumRateBound_zero`, `asymptoticRateRadius`, `asymptoticRateRadius_def`,
  `asymptoticRateRadius_nonneg`, `tendsto_asymptoticRateRadius_zero`,
  `spacingUplinkCapacityRegion`, `spacingUplinkCapacityRegion_def`,
  `convex_spacingUplinkCapacityRegion`, `zero_mem_spacingUplinkCapacityRegion`,
  `zero_mem_uplinkCapacityRegion`, `zero_mem_uplinkCapacityRegion_of_isExpandingWaveguideSeq`,
  `uplinkCapacityRegion_subset_spacingUplinkCapacityRegion`,
  `spacingUplinkCapacityRegion_subset_closedBall_asymptoticRateRadius`,
  `uplinkCapacityRegion_subset_closedBall_asymptoticRateRadius`,
  `tendsto_zero_of_mem_spacingUplinkCapacityRegion`,
  `tendsto_zero_of_mem_uplinkCapacityRegion`,
  `exists_isMaxOn_Ici_of_tendsto_zero`, `not_monotoneOn_Ici_of_tendsto_zero`,
  `exists_optimal_antenna_count_spacingArrayGainUpperBound`,
  `not_monotoneOn_spacingArrayGainUpperBound`,
  `exists_optimal_antenna_count_arrayGainUpperBound`,
  `not_monotoneOn_arrayGainUpperBound`.

## Source correspondence

In `Manuscript.tex` (`arXiv:2506.14298v1`):
- Section III-D-4 & Remark 6:
  `eq49a_missing_los_phase_counterexample`, `normSq_effectiveChannel_le_arrayGainObjective`,
  `arrayGainUpperBound`, `exists_isFeasibleBeamformer_arrayGainObjective_eq_arrayGainUpperBound`,
  `isBigO_spacingArrayGainUpperBound_log_sq_div`, `isBigO_arrayGainUpperBound_log_sq_div`,
  `tendsto_spacingArrayGainUpperBound_zero`, `tendsto_arrayGainUpperBound_zero`,
  `tendsto_normSq_effectiveChannel_zero`, `tendsto_perUserRate_zero`,
  `tendsto_sumRateBound_zero`, `tendsto_zero_of_mem_spacingUplinkCapacityRegion`,
  `tendsto_zero_of_mem_uplinkCapacityRegion`,
  `exists_optimal_antenna_count_spacingArrayGainUpperBound`,
  `exists_optimal_antenna_count_arrayGainUpperBound`.
- Appendix D:
  `sum_inv_sqrt_le_of_isSpacingFeasible`, `arrayGainObjective_le_log_sq_div`,
  `expandingWaveguideSeq`, `isExpandingWaveguideSeq_expandingWaveguideSeq`.

## Formalization notes

- **Omitted free-space LoS propagation phase in Eq. (49a) (Section III-D-4,
  `Manuscript.tex:546–550`)**: Printed Eq. (49a) writes
  $\lvert h_k(\mathbf{q})\rvert^2 = \frac{\eta}{N} \left\lvert \sum_{n=1}^N
  \frac{\mathrm{e}^{-\mathrm{j}\phi_n}}{\sqrt{d_k^2 + (q_n - x_k)^2}} \right\rvert^2$,
  omitting the free-space line-of-sight propagation phase factor
  $\mathrm{e}^{-\mathrm{j} k_0 \lVert \mathbf{u}_k - \bm{\psi}_n \rVert}$ from Eq. (1)
  (`Manuscript.tex:122`). While the triangle-inequality upper bound in Eq. (49b) remains
  unconditionally valid, Eq. (49a) itself fails whenever the antenna elements experience unequal
  free-space propagation phases modulo $2\pi$; see `eq49a_missing_los_phase_counterexample`
  (documented in `Papers/arxiv_2506_14298/README.md` under `## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_14298

open scoped Topology
open Filter

/-! ### Coherent array gain objective and supremum upper bounds -/

/-- Coherent-combining array gain upper bound objective
$\frac{\eta}{N} \left(\sum_{n=1}^N \frac{1}{\sqrt{d_k^2 + (q_n - x_k)^2}}\right)^2$
evaluated at pinching beamformer `q : Fin N → ℝ` for user `k : Fin 2`. -/
def arrayGainObjective (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (k : Fin 2) : ℝ :=
  (c.η / (N : ℝ)) *
    (∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2)) ^ 2

/-- Definitional unfolding of `arrayGainObjective`. -/
lemma arrayGainObjective_def (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (k : Fin 2) :
    arrayGainObjective c q k =
      (c.η / (N : ℝ)) *
        (∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2)) ^ 2 := rfl

/-- Nonnegativity of `arrayGainObjective` when `0 ≤ c.η`. -/
theorem arrayGainObjective_nonneg (c : WaveguideConfig) {N : ℕ} (hη : 0 ≤ c.η)
    (q : Fin N → ℝ) (k : Fin 2) :
    0 ≤ arrayGainObjective c q k := by
  rw [arrayGainObjective_def]
  exact mul_nonneg (div_nonneg hη (Nat.cast_nonneg N)) (sq_nonneg _)

private lemma norm_exp_neg_I_mul_real (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have h : -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal]

/-- Triangle-inequality array gain bound:
$\lvert h_k(\mathbf{q}) \rvert^2 \le \frac{\eta}{N} \left(\sum_{n=1}^N
\frac{1}{\sqrt{d_k^2 + (q_n - x_k)^2}}\right)^2$. -/
theorem normSq_effectiveChannel_le_arrayGainObjective (c : WaveguideConfig) {N : ℕ}
    (hη : 0 ≤ c.η) (q : Fin N → ℝ) (k : Fin 2) :
    ‖effectiveChannel c q k‖ ^ 2 ≤ arrayGainObjective c q k := by
  rw [effectiveChannel_def, arrayGainObjective_def]
  have hnorm_le : ‖effectiveChannel c q k‖ ≤
      (√c.η / √(N : ℝ)) *
        ∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2) := by
    rw [effectiveChannel_def, norm_mul, norm_div, norm_one,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsum : ‖∑ n : Fin N, spatialChannel c k (q n) *
          Complex.exp (-Complex.I * (inWaveguidePhase c (q n) : ℂ))‖ ≤
        √c.η * ∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [norm_mul, norm_exp_neg_I_mul_real, mul_one]
      have hsp : ‖spatialChannel c k (q n)‖ =
          √c.η / √(c.lateralDistSq k + (c.userX k - q n) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), normSq_spatialChannel hη k (q n),
          Real.sqrt_div hη]
      rw [hsp, show (c.userX k - q n) ^ 2 = (q n - c.userX k) ^ 2 by ring, div_eq_mul_one_div]
    calc
      (1 / √(N : ℝ)) * ‖∑ n : Fin N, spatialChannel c k (q n) *
            Complex.exp (-Complex.I * (inWaveguidePhase c (q n) : ℂ))‖
        ≤ (1 / √(N : ℝ)) *
            (√c.η * ∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (√c.η / √(N : ℝ)) *
            ∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2) := by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [effectiveChannel_def] at hsq
  refine hsq.trans_eq ?_
  rw [mul_pow, div_pow, Real.sq_sqrt hη, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Supremum array gain upper bound $A_k^{\triangleleft} = \sup_{\mathbf{q} \in \mathcal{P}}
\frac{\eta}{N} \left(\sum_{n=1}^N \frac{1}{\sqrt{d_k^2 + (q_n - x_k)^2}}\right)^2$ over the
feasible beamformer set $\mathcal{P}$. -/
def arrayGainUpperBound (c : WaveguideConfig) (N : ℕ) (k : Fin 2) : ℝ :=
  sSup ((fun q ↦ arrayGainObjective c q k) '' {q : Fin N → ℝ | IsFeasibleBeamformer c q})

/-- Definitional unfolding of `arrayGainUpperBound`. -/
lemma arrayGainUpperBound_def (c : WaveguideConfig) (N : ℕ) (k : Fin 2) :
    arrayGainUpperBound c N k =
      sSup ((fun q ↦ arrayGainObjective c q k) '' {q : Fin N → ℝ | IsFeasibleBeamformer c q}) := rfl

/-- Spacing-only relaxation $A_{k,\mathrm{spacing}}^{\triangleleft} =
\sup_{\mathbf{q} \in \mathcal{P}_{\mathrm{spacing}}(\Delta)} \frac{\eta}{N}
\left(\sum_{n=1}^N \frac{1}{\sqrt{d_k^2 + (q_n - x_k)^2}}\right)^2$, which is always inhabited
for every $N \in \mathbb{N}$ regardless of waveguide length. -/
def spacingArrayGainUpperBound (c : WaveguideConfig) (N : ℕ) (k : Fin 2) : ℝ :=
  sSup ((fun q ↦ arrayGainObjective c q k) '' {q : Fin N → ℝ | IsSpacingFeasible c.Δ q})

/-- Definitional unfolding of `spacingArrayGainUpperBound`. -/
lemma spacingArrayGainUpperBound_def (c : WaveguideConfig) (N : ℕ) (k : Fin 2) :
    spacingArrayGainUpperBound c N k =
      sSup ((fun q ↦ arrayGainObjective c q k) '' {q : Fin N → ℝ | IsSpacingFeasible c.Δ q}) := rfl

private lemma nonempty_isSpacingFeasible (N : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    {q : Fin N → ℝ | IsSpacingFeasible Δ q}.Nonempty := by
  refine ⟨fun n : Fin N ↦ (n : ℝ) * Δ, fun i j hij ↦ ?_⟩
  have hij_ne : ((i : ℤ) - (j : ℤ)) ≠ 0 := by
    intro h
    apply hij
    apply Fin.ext
    omega
  have habs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs hij_ne
    have h2 : (1 : ℝ) ≤ ((|(i : ℤ) - (j : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  have hdiff : |(i : ℝ) * Δ - (j : ℝ) * Δ| = |(i : ℝ) - (j : ℝ)| * Δ := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hΔ]
  rw [hdiff]
  nlinarith

private lemma arrayGainObjective_le_card_mul (c : WaveguideConfig) {N : ℕ}
    (hη : 0 ≤ c.η) (hd : 0 < c.d) (q : Fin N → ℝ) (k : Fin 2) :
    arrayGainObjective c q k ≤ (N : ℝ) * (c.η / c.lateralDistSq k) := by
  rw [arrayGainObjective_def]
  have hlat : 0 < c.lateralDistSq k := c.lateralDistSq_pos_of_pos hd k
  have hterm : ∀ n : Fin N,
      1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2) ≤ 1 / √(c.lateralDistSq k) := by
    intro n
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr hlat) ?_
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (q n - c.userX k)])
  have hsum : ∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2) ≤
      (N : ℝ) * (1 / √(c.lateralDistSq k)) := by
    calc
      ∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2)
        ≤ ∑ _n : Fin N, (1 / √(c.lateralDistSq k)) := Finset.sum_le_sum fun n _ ↦ hterm n
      _ = (N : ℝ) * (1 / √(c.lateralDistSq k)) := by simp
  have hsum_nn : 0 ≤ ∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsq := pow_le_pow_left₀ hsum_nn hsum 2
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc
      (c.η / (N : ℝ)) * (∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2)) ^ 2
        ≤ (c.η / (N : ℝ)) * ((N : ℝ) * (1 / √(c.lateralDistSq k))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (div_nonneg hη hN_pos.le)
      _ = (N : ℝ) * (c.η / c.lateralDistSq k) := by
          rw [mul_pow, one_div_pow, Real.sq_sqrt hlat.le]
          field_simp [hN_pos.ne', hlat.ne']

private lemma bddAbove_arrayGainObjective_spacing (c : WaveguideConfig) (N : ℕ)
    (hη : 0 ≤ c.η) (hd : 0 < c.d) (k : Fin 2) :
    BddAbove ((fun q ↦ arrayGainObjective c q k) '' {q : Fin N → ℝ | IsSpacingFeasible c.Δ q}) := by
  refine ⟨(N : ℝ) * (c.η / c.lateralDistSq k), ?_⟩
  rintro _ ⟨q, _, rfl⟩
  exact arrayGainObjective_le_card_mul c hη hd q k

private lemma bddAbove_arrayGainObjective_feasible (c : WaveguideConfig) (N : ℕ)
    (hη : 0 ≤ c.η) (hd : 0 < c.d) (k : Fin 2) :
    BddAbove
      ((fun q ↦ arrayGainObjective c q k) '' {q : Fin N → ℝ | IsFeasibleBeamformer c q}) := by
  refine ⟨(N : ℝ) * (c.η / c.lateralDistSq k), ?_⟩
  rintro _ ⟨q, _, rfl⟩
  exact arrayGainObjective_le_card_mul c hη hd q k

/-- Nonnegativity of `spacingArrayGainUpperBound` when `0 ≤ c.η`, `0 < c.d`, and `0 ≤ c.Δ`. -/
theorem spacingArrayGainUpperBound_nonneg (c : WaveguideConfig) (N : ℕ)
    (hη : 0 ≤ c.η) (hd : 0 < c.d) (hΔ : 0 ≤ c.Δ) (k : Fin 2) :
    0 ≤ spacingArrayGainUpperBound c N k := by
  rw [spacingArrayGainUpperBound_def]
  rcases nonempty_isSpacingFeasible N hΔ with ⟨q₀, hq₀⟩
  exact (arrayGainObjective_nonneg c hη q₀ k).trans
    (le_csSup (bddAbove_arrayGainObjective_spacing c N hη hd k) ⟨q₀, hq₀, rfl⟩)

/-- Nonnegativity of `arrayGainUpperBound` when the feasible beamformer set is nonempty,
`0 ≤ c.η`, and `0 < c.d`. -/
theorem arrayGainUpperBound_nonneg (c : WaveguideConfig) (N : ℕ)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (hη : 0 ≤ c.η) (hd : 0 < c.d) (k : Fin 2) :
    0 ≤ arrayGainUpperBound c N k := by
  rw [arrayGainUpperBound_def]
  rcases hne with ⟨q, hq⟩
  exact (arrayGainObjective_nonneg c hη q k).trans
    (le_csSup (bddAbove_arrayGainObjective_feasible c N hη hd k) ⟨q, hq, rfl⟩)

/-- `arrayGainUpperBound` is bounded above by the spacing-only relaxation
`spacingArrayGainUpperBound` when the feasible beamformer set is nonempty, `0 ≤ c.η`,
and `0 < c.d`. -/
theorem arrayGainUpperBound_le_spacingArrayGainUpperBound (c : WaveguideConfig) (N : ℕ)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (hη : 0 ≤ c.η) (hd : 0 < c.d) (k : Fin 2) :
    arrayGainUpperBound c N k ≤ spacingArrayGainUpperBound c N k := by
  rw [arrayGainUpperBound_def, spacingArrayGainUpperBound_def]
  rcases hne with ⟨q₀, hq₀⟩
  refine csSup_le ⟨arrayGainObjective c q₀ k, q₀, hq₀, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact le_csSup (bddAbove_arrayGainObjective_spacing c N hη hd k) ⟨q, hq.2, rfl⟩

/-- For any feasible beamformer `q`, $\lvert h_k(\mathbf{q}) \rvert^2 \le A_k^{\triangleleft}$
when `0 ≤ c.η` and `0 < c.d`. -/
theorem normSq_effectiveChannel_le_arrayGainUpperBound (c : WaveguideConfig) {N : ℕ}
    (hη : 0 ≤ c.η) (hd : 0 < c.d) {q : Fin N → ℝ} (hq : IsFeasibleBeamformer c q)
    (k : Fin 2) :
    ‖effectiveChannel c q k‖ ^ 2 ≤ arrayGainUpperBound c N k := by
  refine (normSq_effectiveChannel_le_arrayGainObjective c hη q k).trans ?_
  rw [arrayGainUpperBound_def]
  exact le_csSup (bddAbove_arrayGainObjective_feasible c N hη hd k) ⟨q, hq, rfl⟩

/-- Compiling counterexample on the physically exact 28 GHz benchmark `benchConfig`
($4 \eta k_0^2 = 1$, $\lambda_{\mathrm{g}} < 2\pi / k_0$) with $N = 2$ and user $k = 1$
(`0 : Fin 2`), showing that printed Eq. (49a) (`Manuscript.tex:548`), which omits the free-space
LoS propagation phase $\mathrm{e}^{-\mathrm{j} k_0 \lVert \mathbf{u}_k - \bm{\psi}_n \rVert}$,
disagrees with $\lvert h_k(\mathbf{q}) \rvert^2$ for an explicit feasible pinching beamformer
$\mathbf{q} \in \mathcal{P}$. -/
theorem eq49a_missing_los_phase_counterexample :
    ∃ q : Fin 2 → ℝ,
      benchConfig.IsAdmissible ∧
      IsFeasibleBeamformer benchConfig q ∧
      ‖effectiveChannel benchConfig q 0‖ ^ 2 ≠
        (benchConfig.η / 2) *
          ‖∑ n : Fin 2,
            Complex.exp (-(Complex.I * ↑(inWaveguidePhase benchConfig (q n)))) /
              ↑(Real.sqrt
                (benchConfig.lateralDistSq 0 + (q n - benchConfig.userX 0) ^ 2))‖ ^ 2 := by
  let q : Fin 2 → ℝ := ![benchConfig.x₁, benchConfig.x₁ + benchConfig.lamG]
  have hc := benchConfig_isAdmissible
  have hq : IsFeasibleBeamformer benchConfig q := by
    refine ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases n <;> (dsimp only [q]; rw [benchConfig_def]; norm_num)
    · fin_cases i <;> fin_cases j <;>
        first | contradiction | (dsimp only [q]; rw [benchConfig_def]; norm_num)
  refine ⟨q, hc, hq, ?_⟩
  set r₀ : ℝ := √(benchConfig.lateralDistSq 0 + (benchConfig.userX 0 - q 0) ^ 2)
  set r₁ : ℝ := √(benchConfig.lateralDistSq 0 + (benchConfig.userX 0 - q 1) ^ 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (hc.lateralDistSq_add_sq_pos 0 (q 0))
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (hc.lateralDistSq_add_sq_pos 0 (q 1))
  have hr₀_sq : r₀ ^ 2 = 10 := by
    dsimp only [r₀, q]; rw [Real.sq_sqrt (hc.lateralDistSq_add_sq_pos 0 _).le]
    rw [WaveguideConfig.lateralDistSq_def, WaveguideConfig.userY_zero,
      WaveguideConfig.userX_zero, benchConfig_def]
    norm_num
  have hr₁_sq : r₁ ^ 2 = 10 + benchConfig.lamG ^ 2 := by
    dsimp only [r₁, q]; rw [Real.sq_sqrt (hc.lateralDistSq_add_sq_pos 0 _).le]
    rw [WaveguideConfig.lateralDistSq_def, WaveguideConfig.userY_zero,
      WaveguideConfig.userX_zero, benchConfig_def]
    norm_num
  have hr₀_gt3 : 3 < r₀ := by nlinarith
  have hr₁_gt_r₀ : r₀ < r₁ := by nlinarith [sq_pos_of_pos hc.lamG_pos]
  let u : ℂ := Complex.exp (-(Complex.I * (inWaveguidePhase benchConfig (q 0) : ℂ)))
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [(by ring : -(Complex.I * (inWaveguidePhase benchConfig (q 0) : ℂ)) =
      -Complex.I * (inWaveguidePhase benchConfig (q 0) : ℂ)), norm_exp_neg_I_mul_real]
  have hu₁ : Complex.exp (-(Complex.I * (inWaveguidePhase benchConfig (q 1) : ℂ))) = u := by
    have hφ₁ : inWaveguidePhase benchConfig (q 1) =
        inWaveguidePhase benchConfig (q 0) + 2 * Real.pi := by
      rw [inWaveguidePhase_def, inWaveguidePhase_def, norm_pinchVec_sub_feedVec,
        norm_pinchVec_sub_feedVec,
        abs_of_nonneg (by dsimp only [q]; rw [benchConfig_def]; norm_num),
        abs_of_nonneg (by dsimp only [q]; rw [benchConfig_def]; norm_num)]
      dsimp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hc.lamG_pos.ne']; ring
    dsimp only [u]; rw [hφ₁]
    have harg : -(Complex.I * (((inWaveguidePhase benchConfig (q 0) + 2 * Real.pi : ℝ) : ℂ))) =
        -(Complex.I * (inWaveguidePhase benchConfig (q 0) : ℂ)) +
          (-1 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hrhs :
      (benchConfig.η / 2) *
        ‖∑ n : Fin 2,
          Complex.exp (-(Complex.I * ↑(inWaveguidePhase benchConfig (q n)))) /
            ↑(Real.sqrt
              (benchConfig.lateralDistSq 0 + (q n - benchConfig.userX 0) ^ 2))‖ ^ 2 =
      (benchConfig.η / 2) * ((1 / r₀) ^ 2 + (1 / r₁) ^ 2 + 2 * (1 / r₀) * (1 / r₁)) := by
    rw [Fin.sum_univ_two,
      show √(benchConfig.lateralDistSq 0 + (q 0 - benchConfig.userX 0) ^ 2) = r₀ by
        dsimp only [r₀]; congr 1,
      show √(benchConfig.lateralDistSq 0 + (q 1 - benchConfig.userX 0) ^ 2) = r₁ by
        dsimp only [r₁]; congr 1; ring,
      hu₁,
      show u / (r₀ : ℂ) + u / (r₁ : ℂ) = u * (((1 / r₀ + 1 / r₁ : ℝ) : ℂ)) by push_cast; ring,
      norm_mul, hu_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    congr 1; ring
  set θ : ℝ := benchConfig.k₀ * (r₁ - r₀)
  have hlhs :
      ‖effectiveChannel benchConfig q 0‖ ^ 2 =
        (benchConfig.η / 2) *
          ((1 / r₀) ^ 2 + (1 / r₁) ^ 2 + 2 * (1 / r₀) * (1 / r₁) * Real.cos θ) := by
    rw [effectiveChannel_def, Fin.sum_univ_two, spatialChannel_def, spatialChannel_def,
      norm_userVec_sub_pinchVec, norm_userVec_sub_pinchVec,
      show Complex.exp (-Complex.I * (inWaveguidePhase benchConfig (q 0) : ℂ)) = u by
        dsimp only [u]; congr 1; ring,
      show Complex.exp (-Complex.I * (inWaveguidePhase benchConfig (q 1) : ℂ)) = u by
        rw [← hu₁]; congr 1; ring]
    set e₀ : ℂ := Complex.exp (-Complex.I * ((benchConfig.k₀ * r₀ : ℝ) : ℂ))
    rw [show Complex.exp (-Complex.I * ((benchConfig.k₀ * r₁ : ℝ) : ℂ)) =
        e₀ * Complex.exp (-Complex.I * (θ : ℂ)) by
      dsimp only [e₀, θ]; rw [← Complex.exp_add]; congr 1; push_cast; ring]
    have hprod :
        ((1 / √((2 : ℕ) : ℝ)) : ℂ) *
          (((√benchConfig.η : ℝ) : ℂ) * e₀ / (r₀ : ℂ) * u +
            ((√benchConfig.η : ℝ) : ℂ) * (e₀ * Complex.exp (-Complex.I * (θ : ℂ))) /
              (r₁ : ℂ) * u) =
        (((1 / √(2 : ℝ)) * √benchConfig.η : ℝ) : ℂ) * (u * e₀) *
          (((1 / r₀ : ℝ) : ℂ) + ((1 / r₁ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) := by
      push_cast; ring
    rw [hprod, norm_mul, norm_mul, norm_mul, hu_norm, one_mul,
      (norm_exp_neg_I_mul_real _ : ‖e₀‖ = 1), mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, div_pow, one_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hc.η_pos.le,
      (by ring : (1 / (2 : ℝ)) * benchConfig.η = benchConfig.η / 2)]
    congr 1
    set z : ℂ := ((1 / r₀ : ℝ) : ℂ) + ((1 / r₁ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
    have harg_neg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hz_re : z.re = 1 / r₀ + (1 / r₁) * Real.cos θ := by
      dsimp only [z]
      rw [harg_neg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hz_im : z.im = -((1 / r₁) * Real.sin θ) := by
      dsimp only [z]
      rw [harg_neg, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg]
      ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, hz_re, hz_im]
    linear_combination ((1 / r₁) ^ 2) * Real.cos_sq_add_sin_sq θ
  have hk₀_pos : 0 < benchConfig.k₀ := by rw [benchConfig_def]; positivity
  have hθ_pos : 0 < θ := mul_pos hk₀_pos (sub_pos.mpr hr₁_gt_r₀)
  have hθ_lt : θ < Real.pi := by
    have hdiff_lt : r₁ - r₀ < benchConfig.lamG ^ 2 / 6 := by nlinarith
    have h1 : θ < benchConfig.k₀ * (benchConfig.lamG ^ 2 / 6) :=
      mul_lt_mul_of_pos_left hdiff_lt hk₀_pos
    have h2 : benchConfig.k₀ * (benchConfig.lamG ^ 2 / 6) < Real.pi := by
      rw [benchConfig_def]; nlinarith [Real.pi_pos]
    linarith
  have hcos_lt : Real.cos θ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ_lt.le hθ_pos
  rw [hlhs, hrhs]
  refine ne_of_lt (mul_lt_mul_of_pos_left ?_ (div_pos hc.η_pos zero_lt_two))
  nlinarith [mul_pos (one_div_pos.mpr hr₀_pos) (one_div_pos.mpr hr₁_pos)]

/-- When the feasible beamformer set $\mathcal{P}$ is nonempty, the coherent-combining array-gain
upper bound $A_k^{\triangleleft}$ in Eq. (50) is attained by some feasible beamformer
$\mathbf{q} \in \mathcal{P}$. -/
theorem exists_isFeasibleBeamformer_arrayGainObjective_eq_arrayGainUpperBound
    (c : WaveguideConfig) {N : ℕ} (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (k : Fin 2) :
    ∃ q : Fin N → ℝ, IsFeasibleBeamformer c q ∧
      arrayGainObjective c q k = arrayGainUpperBound c N k := by
  have hcont : Continuous fun q : Fin N → ℝ ↦ arrayGainObjective c q k := by
    rw [show (fun q : Fin N → ℝ ↦ arrayGainObjective c q k) = fun q : Fin N → ℝ ↦
        (c.η / (N : ℝ)) *
          (∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2)) ^ 2 from
      funext fun q ↦ arrayGainObjective_def c q k]
    refine continuous_const.mul ((continuous_finsetSum Finset.univ fun n _ ↦ ?_).pow 2)
    refine continuous_const.div
      (continuous_const.add (((continuous_apply n).sub continuous_const).pow 2)).sqrt
      fun q ↦ (Real.sqrt_pos.mpr ?_).ne'
    rw [show (q n - c.userX k) ^ 2 = (c.userX k - q n) ^ 2 by ring]
    exact hc.lateralDistSq_add_sq_pos k (q n)
  obtain ⟨q, hq_mem, hq_max⟩ :=
    (isCompact_isFeasibleBeamformer c).exists_isMaxOn hne hcont.continuousOn
  rw [arrayGainUpperBound_def]
  exact ⟨q, hq_mem, le_antisymm
    (le_csSup (bddAbove_arrayGainObjective_feasible c N hc.η_pos.le hc.d_pos k) ⟨q, hq_mem, rfl⟩)
    (csSup_le (hne.image _) (by rintro _ ⟨q', hq', rfl⟩; exact hq_max hq'))⟩

/-! ### Sorting and logarithmic telescoping bound (Lemma 3) -/

private lemma sub_le_orderEmb_sub {M N : ℕ} (e : Fin M ↪o Fin N) {i j : Fin M} (hij : i ≤ j) :
    (j : ℕ) - (i : ℕ) ≤ (e j : ℕ) - (e i : ℕ) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (j : ℕ) = (i : ℕ) + d := ⟨(j : ℕ) - (i : ℕ), by omega⟩
  induction d generalizing j with
  | zero =>
    have hji : j = i := Fin.ext (by omega)
    subst hji
    simp
  | succ d ih =>
    have hmid_lt : (i : ℕ) + d < M := by omega
    let mid : Fin M := ⟨(i : ℕ) + d, hmid_lt⟩
    have hmid_val : (mid : ℕ) = (i : ℕ) + d := rfl
    have himid : i ≤ mid := Fin.mk_le_mk.mpr (by omega)
    have hmidj : mid < j := Fin.mk_lt_mk.mpr (by omega)
    have he_lt : (e mid : ℕ) < (e j : ℕ) := e.lt_iff_lt.mpr hmidj
    have hih := ih himid rfl
    have he_mono : (e i : ℕ) ≤ (e mid : ℕ) := e.le_iff_le.mpr himid
    change (j : ℕ) - (i : ℕ) ≤ (e j : ℕ) - (e i : ℕ)
    omega

private lemma sorted_spacing_gap {N : ℕ} {Δ : ℝ} {q : Fin N → ℝ}
    (hq : IsSpacingFeasible Δ q) (hmono : Monotone q) {i j : Fin N} (hij : i ≤ j) :
    (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) * Δ ≤ q j - q i := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (j : ℕ) = (i : ℕ) + d := ⟨(j : ℕ) - (i : ℕ), by omega⟩
  induction d generalizing j with
  | zero =>
    have hji : j = i := Fin.ext (by omega)
    subst hji
    simp
  | succ d ih =>
    have hmid_lt : (i : ℕ) + d < N := by omega
    let mid : Fin N := ⟨(i : ℕ) + d, hmid_lt⟩
    have hmid_val : (mid : ℕ) = (i : ℕ) + d := rfl
    have himid : i ≤ mid := Fin.mk_le_mk.mpr (by omega)
    have hmidj : mid < j := Fin.mk_lt_mk.mpr (by omega)
    have hih := ih himid rfl
    have hstep : Δ ≤ q j - q mid := by
      have hsep := hq mid j hmidj.ne
      have hle : q mid ≤ q j := hmono hmidj.le
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hsep
      exact hsep
    have hnat : (j : ℕ) - (i : ℕ) = ((mid : ℕ) - (i : ℕ)) + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

private lemma one_div_succ_le_two_mul_log_sub (m : ℕ) :
    1 / ((m + 1 : ℕ) : ℝ) ≤
      2 * (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) := by
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hstep1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 2 * (1 / ((m + 2 : ℕ) : ℝ)) := by
    rw [mul_one_div, div_le_div_iff₀ hm1_pos hm2_pos]
    push_cast
    linarith
  have hstep2 : 1 / ((m + 2 : ℕ) : ℝ) ≤
      Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
    have hexp := Real.add_one_le_exp (-(1 / ((m + 2 : ℕ) : ℝ)))
    have hquot : -(1 / ((m + 2 : ℕ) : ℝ)) + 1 =
        ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
      push_cast
      field_simp [hm2_pos.ne']
      ring
    rw [hquot] at hexp
    have hlog := Real.log_le_log (div_pos hm1_pos hm2_pos) hexp
    rw [Real.log_div hm1_pos.ne' hm2_pos.ne', Real.log_exp] at hlog
    linarith
  linarith

private lemma sum_range_inv_sqrt_le (c : WaveguideConfig) {N : ℕ} (hN : 1 ≤ N)
    (hd : 0 < c.d) (hΔ : 0 < c.Δ) (k : Fin 2) :
    ∑ m ∈ Finset.range N, 1 / √(c.lateralDistSq k + (((m : ℝ) * c.Δ) ^ 2)) ≤
      1 / √(c.lateralDistSq k) + (2 / c.Δ) * Real.log (N : ℝ) := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have h0 : 1 / √(c.lateralDistSq k + (((0 : ℕ) : ℝ) * c.Δ) ^ 2) =
      1 / √(c.lateralDistSq k) := by
    simp
  have hlat : 0 < c.lateralDistSq k := c.lateralDistSq_pos_of_pos hd k
  have htail : ∑ m ∈ Finset.range M,
        1 / √(c.lateralDistSq k + ((((m + 1 : ℕ) : ℝ) * c.Δ) ^ 2)) ≤
      (2 / c.Δ) * Real.log ((M + 1 : ℕ) : ℝ) := by
    have hterm : ∀ m ∈ Finset.range M,
        1 / √(c.lateralDistSq k + ((((m + 1 : ℕ) : ℝ) * c.Δ) ^ 2)) ≤
          (2 / c.Δ) * (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) := by
      intro m _
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * c.Δ := by positivity
      have hsqrt_ge : ((m + 1 : ℕ) : ℝ) * c.Δ ≤
          √(c.lateralDistSq k + ((((m + 1 : ℕ) : ℝ) * c.Δ) ^ 2)) := by
        calc
          ((m + 1 : ℕ) : ℝ) * c.Δ
            = √((((m + 1 : ℕ) : ℝ) * c.Δ) ^ 2) := (Real.sqrt_sq hm1_pos.le).symm
          _ ≤ √(c.lateralDistSq k + ((((m + 1 : ℕ) : ℝ) * c.Δ) ^ 2)) :=
              Real.sqrt_le_sqrt (by linarith)
      have h1 : 1 / √(c.lateralDistSq k + ((((m + 1 : ℕ) : ℝ) * c.Δ) ^ 2)) ≤
          1 / (((m + 1 : ℕ) : ℝ) * c.Δ) :=
        one_div_le_one_div_of_le hm1_pos hsqrt_ge
      have h2 : 1 / (((m + 1 : ℕ) : ℝ) * c.Δ) = (1 / c.Δ) * (1 / ((m + 1 : ℕ) : ℝ)) := by
        field_simp [hΔ.ne']
      have h3 := one_div_succ_le_two_mul_log_sub m
      calc
        1 / √(c.lateralDistSq k + ((((m + 1 : ℕ) : ℝ) * c.Δ) ^ 2))
          ≤ (1 / c.Δ) * (1 / ((m + 1 : ℕ) : ℝ)) := h1.trans_eq h2
        _ ≤ (1 / c.Δ) * (2 * (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (2 / c.Δ) * (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have htele : ∑ m ∈ Finset.range M,
          (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) =
        Real.log ((M + 1 : ℕ) : ℝ) := by
      have hsub := Finset.sum_range_sub (fun m : ℕ ↦ Real.log ((m + 1 : ℕ) : ℝ)) M
      push_cast at hsub ⊢
      simpa only [add_assoc, one_add_one_eq_two, Real.log_one, sub_zero] using hsub
    rw [htele]
  linarith

/-- Elementary spacing bound: for any $N \ge 1$, $d > 0$, $\Delta > 0$, and spacing-feasible
beamformer `q : Fin N → ℝ`,
$\sum_{n=1}^N \frac{1}{\sqrt{d_k^2 + (q_n - x_k)^2}} \le 2\left(\frac{1}{d_k} +
\frac{2}{\Delta}\ln N\right)$. -/
theorem sum_inv_sqrt_le_of_isSpacingFeasible (c : WaveguideConfig) {N : ℕ} (hN : 1 ≤ N)
    (hd : 0 < c.d) (hΔ : 0 < c.Δ) {q : Fin N → ℝ} (hq : IsSpacingFeasible c.Δ q)
    (k : Fin 2) :
    ∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2) ≤
      2 * (1 / √(c.lateralDistSq k) + (2 / c.Δ) * Real.log (N : ℝ)) := by
  let σ : Equiv.Perm (Fin N) := Tuple.sort q
  let q' : Fin N → ℝ := q ∘ σ
  have hq'_feas : IsSpacingFeasible c.Δ q' := fun i j hij ↦ hq (σ i) (σ j) (σ.injective.ne hij)
  have hq'_mono : Monotone q' := Tuple.monotone_sort q
  have hsum_perm : ∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2) =
      ∑ n : Fin N, 1 / √(c.lateralDistSq k + (q' n - c.userX k) ^ 2) :=
    (Equiv.sum_comp σ fun n ↦ 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2)).symm
  rw [hsum_perm]
  let L : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ q' n ≤ c.userX k)
  let R : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ ¬ q' n ≤ c.userX k)
  have hsplit : ∑ n : Fin N, 1 / √(c.lateralDistSq k + (q' n - c.userX k) ^ 2) =
      (∑ n ∈ L, 1 / √(c.lateralDistSq k + (q' n - c.userX k) ^ 2)) +
        (∑ n ∈ R, 1 / √(c.lateralDistSq k + (q' n - c.userX k) ^ 2)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin N ↦ q' n ≤ c.userX k) _).symm
  rw [hsplit]
  have hlat : 0 < c.lateralDistSq k := c.lateralDistSq_pos_of_pos hd k
  let term : ℕ → ℝ := fun m ↦ 1 / √(c.lateralDistSq k + (((m : ℝ) * c.Δ) ^ 2))
  have hL_le : ∑ n ∈ L, 1 / √(c.lateralDistSq k + (q' n - c.userX k) ^ 2) ≤
      ∑ m ∈ Finset.range N, term m := by
    rcases Nat.eq_zero_or_pos L.card with hcard0 | hcard_pos
    · rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    · let eL : Fin L.card ↪o Fin N := L.orderEmbOfFin rfl
      have hsum_eL : ∑ n ∈ L, 1 / √(c.lateralDistSq k + (q' n - c.userX k) ^ 2) =
          ∑ j : Fin L.card, 1 / √(c.lateralDistSq k + (q' (eL j) - c.userX k) ^ 2) := by
        conv_lhs => rw [← Finset.image_orderEmbOfFin_univ L rfl]
        exact Finset.sum_image fun _ _ _ _ h ↦ eL.injective h
      rw [hsum_eL]
      let last : Fin L.card := ⟨L.card - 1, Nat.sub_lt hcard_pos zero_lt_one⟩
      have hlast_mem : eL last ∈ L := Finset.orderEmbOfFin_mem L rfl last
      have hlast_le : q' (eL last) ≤ c.userX k := (Finset.mem_filter.mp hlast_mem).2
      have hterm_L : ∀ j : Fin L.card,
          1 / √(c.lateralDistSq k + (q' (eL j) - c.userX k) ^ 2) ≤
            term (L.card - 1 - (j : ℕ)) := by
        intro j
        have hj_le : j ≤ last := Fin.mk_le_mk.mpr (by omega)
        have hidx : L.card - 1 - (j : ℕ) ≤ (eL last : ℕ) - (eL j : ℕ) :=
          sub_le_orderEmb_sub eL hj_le
        have hgap := sorted_spacing_gap hq'_feas hq'_mono (eL.le_iff_le.mpr hj_le)
        have hnat_cast : ((L.card - 1 - (j : ℕ) : ℕ) : ℝ) ≤
            (((eL last : ℕ) - (eL j : ℕ) : ℕ) : ℝ) := Nat.cast_le.mpr hidx
        have hdiff_le : ((L.card - 1 - (j : ℕ) : ℕ) : ℝ) * c.Δ ≤ c.userX k - q' (eL j) := by
          have h1 := mul_le_mul_of_nonneg_right hnat_cast hΔ.le
          linarith
        have hsq_le : (((L.card - 1 - (j : ℕ) : ℕ) : ℝ) * c.Δ) ^ 2 ≤
            (q' (eL j) - c.userX k) ^ 2 := by
          have hnn : 0 ≤ ((L.card - 1 - (j : ℕ) : ℕ) : ℝ) * c.Δ := by positivity
          have hsq1 := pow_le_pow_left₀ hnn hdiff_le 2
          linarith [show (c.userX k - q' (eL j)) ^ 2 = (q' (eL j) - c.userX k) ^ 2 by ring]
        refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) ?_
        exact Real.sqrt_le_sqrt (by linarith)
      refine (Finset.sum_le_sum fun j _ ↦ hterm_L j).trans ?_
      have hrev : ∑ j : Fin L.card, term (L.card - 1 - (j : ℕ)) =
          ∑ j : Fin L.card, term (j : ℕ) := by
        refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
        congr 1
        simp [Fin.revPerm]
        omega
      rw [hrev, Fin.sum_univ_eq_sum_range term L.card]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by simpa using Finset.card_le_univ L))
        fun _ _ _ ↦ by positivity
  have hR_le : ∑ n ∈ R, 1 / √(c.lateralDistSq k + (q' n - c.userX k) ^ 2) ≤
      ∑ m ∈ Finset.range N, term m := by
    rcases Nat.eq_zero_or_pos R.card with hcard0 | hcard_pos
    · rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    · let eR : Fin R.card ↪o Fin N := R.orderEmbOfFin rfl
      have hsum_eR : ∑ n ∈ R, 1 / √(c.lateralDistSq k + (q' n - c.userX k) ^ 2) =
          ∑ j : Fin R.card, 1 / √(c.lateralDistSq k + (q' (eR j) - c.userX k) ^ 2) := by
        conv_lhs => rw [← Finset.image_orderEmbOfFin_univ R rfl]
        exact Finset.sum_image fun _ _ _ _ h ↦ eR.injective h
      rw [hsum_eR]
      let first : Fin R.card := ⟨0, hcard_pos⟩
      have hfirst_mem : eR first ∈ R := Finset.orderEmbOfFin_mem R rfl first
      have hfirst_gt : c.userX k < q' (eR first) := lt_of_not_ge (Finset.mem_filter.mp hfirst_mem).2
      have hterm_R : ∀ j : Fin R.card,
          1 / √(c.lateralDistSq k + (q' (eR j) - c.userX k) ^ 2) ≤ term (j : ℕ) := by
        intro j
        have h0_le : first ≤ j := Fin.mk_le_mk.mpr (Nat.zero_le _)
        have hidx : (j : ℕ) ≤ (eR j : ℕ) - (eR first : ℕ) := by
          simpa [first] using sub_le_orderEmb_sub eR h0_le
        have hgap := sorted_spacing_gap hq'_feas hq'_mono (eR.le_iff_le.mpr h0_le)
        have hnat_cast : ((j : ℕ) : ℝ) ≤ (((eR j : ℕ) - (eR first : ℕ) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hidx
        have hdiff_le : ((j : ℕ) : ℝ) * c.Δ ≤ q' (eR j) - c.userX k := by
          have h1 := mul_le_mul_of_nonneg_right hnat_cast hΔ.le
          linarith
        have hsq_le : (((j : ℕ) : ℝ) * c.Δ) ^ 2 ≤ (q' (eR j) - c.userX k) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdiff_le 2
        refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) ?_
        exact Real.sqrt_le_sqrt (by linarith)
      refine (Finset.sum_le_sum fun j _ ↦ hterm_R j).trans ?_
      rw [Fin.sum_univ_eq_sum_range term R.card]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by simpa using Finset.card_le_univ R))
        fun _ _ _ ↦ by positivity
  have hrange : ∑ m ∈ Finset.range N, term m ≤
      1 / √(c.lateralDistSq k) + (2 / c.Δ) * Real.log (N : ℝ) :=
    sum_range_inv_sqrt_le c hN hd hΔ k
  linarith

/-- Quantitative logarithmic array gain bound for any spacing-feasible beamformer `q : Fin N → ℝ`
with $N \ge 1$, $d > 0$, $\Delta > 0$, and $\eta \ge 0$. -/
theorem arrayGainObjective_le_log_sq_div (c : WaveguideConfig) {N : ℕ} (hN : 1 ≤ N)
    (hη : 0 ≤ c.η) (hd : 0 < c.d) (hΔ : 0 < c.Δ) {q : Fin N → ℝ}
    (hq : IsSpacingFeasible c.Δ q) (k : Fin 2) :
    arrayGainObjective c q k ≤
      (4 * c.η / (N : ℝ)) *
        (1 / √(c.lateralDistSq k) + (2 / c.Δ) * Real.log (N : ℝ)) ^ 2 := by
  rw [arrayGainObjective_def]
  have hsum_nn : 0 ≤ ∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsq := pow_le_pow_left₀ hsum_nn (sum_inv_sqrt_le_of_isSpacingFeasible c hN hd hΔ hq k) 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    (c.η / (N : ℝ)) * (∑ n : Fin N, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2)) ^ 2
      ≤ (c.η / (N : ℝ)) *
          (2 * (1 / √(c.lateralDistSq k) + (2 / c.Δ) * Real.log (N : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg hη hN_pos.le)
    _ = (4 * c.η / (N : ℝ)) *
          (1 / √(c.lateralDistSq k) + (2 / c.Δ) * Real.log (N : ℝ)) ^ 2 := by ring

/-- Quantitative logarithmic bound on `spacingArrayGainUpperBound` for all $N \ge 1$. -/
theorem spacingArrayGainUpperBound_le_log_sq_div (c : WaveguideConfig) {N : ℕ} (hN : 1 ≤ N)
    (hη : 0 ≤ c.η) (hd : 0 < c.d) (hΔ : 0 < c.Δ) (k : Fin 2) :
    spacingArrayGainUpperBound c N k ≤
      (4 * c.η / (N : ℝ)) *
        (1 / √(c.lateralDistSq k) + (2 / c.Δ) * Real.log (N : ℝ)) ^ 2 := by
  rw [spacingArrayGainUpperBound_def]
  refine csSup_le ?_ ?_
  · rcases nonempty_isSpacingFeasible N hΔ.le with ⟨q₀, hq₀⟩
    exact ⟨arrayGainObjective c q₀ k, q₀, hq₀, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact arrayGainObjective_le_log_sq_div c hN hη hd hΔ hq k

/-- Quantitative logarithmic bound on $A_k^{\triangleleft} = \mathrm{arrayGainUpperBound}\ c\ N\ k$
for all $N \ge 1$ whenever the feasible beamformer set is nonempty. -/
theorem arrayGainUpperBound_le_log_sq_div (c : WaveguideConfig) {N : ℕ} (hN : 1 ≤ N)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (hη : 0 ≤ c.η) (hd : 0 < c.d) (hΔ : 0 < c.Δ) (k : Fin 2) :
    arrayGainUpperBound c N k ≤
      (4 * c.η / (N : ℝ)) *
        (1 / √(c.lateralDistSq k) + (2 / c.Δ) * Real.log (N : ℝ)) ^ 2 :=
  (arrayGainUpperBound_le_spacingArrayGainUpperBound c N hne hη hd k).trans
    (spacingArrayGainUpperBound_le_log_sq_div c hN hη hd hΔ k)

/-! ### Expanding waveguide sequences, Big-O scaling, and $N \to \infty$ convergence -/

/-- Sequence `c : ℕ → WaveguideConfig` of admissible waveguide configurations sharing the
channel gain, height, $y$-axis, noise, spacing, and user-location parameters of `c₀` while
accommodating $N$ feasible pinching antennas for every $N \in \mathbb{N}$. -/
def IsExpandingWaveguideSeq (c₀ : WaveguideConfig) (c : ℕ → WaveguideConfig) : Prop :=
  (∀ N : ℕ, (c N).IsAdmissible) ∧
  (∀ N : ℕ,
    (c N).η = c₀.η ∧ (c N).d = c₀.d ∧ (c N).yₚ = c₀.yₚ ∧ (c N).σSq = c₀.σSq ∧
    (c N).Δ = c₀.Δ ∧ (c N).x₁ = c₀.x₁ ∧ (c N).y₁ = c₀.y₁ ∧
    (c N).x₂ = c₀.x₂ ∧ (c N).y₂ = c₀.y₂) ∧
  (∀ N : ℕ, {q : Fin N → ℝ | IsFeasibleBeamformer (c N) q}.Nonempty)

/-- Definitional unfolding of `IsExpandingWaveguideSeq`. -/
lemma isExpandingWaveguideSeq_def (c₀ : WaveguideConfig) (c : ℕ → WaveguideConfig) :
    IsExpandingWaveguideSeq c₀ c ↔
      (∀ N : ℕ, (c N).IsAdmissible) ∧
      (∀ N : ℕ,
        (c N).η = c₀.η ∧ (c N).d = c₀.d ∧ (c N).yₚ = c₀.yₚ ∧ (c N).σSq = c₀.σSq ∧
        (c N).Δ = c₀.Δ ∧ (c N).x₁ = c₀.x₁ ∧ (c N).y₁ = c₀.y₁ ∧
        (c N).x₂ = c₀.x₂ ∧ (c N).y₂ = c₀.y₂) ∧
      (∀ N : ℕ, {q : Fin N → ℝ | IsFeasibleBeamformer (c N) q}.Nonempty) := Iff.rfl

/-- Equivalence characterization of `IsExpandingWaveguideSeq`. -/
@[simp, grind =] theorem isExpandingWaveguideSeq_iff (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) :
    IsExpandingWaveguideSeq c₀ c ↔
      (∀ N : ℕ, (c N).IsAdmissible) ∧
      (∀ N : ℕ,
        (c N).η = c₀.η ∧ (c N).d = c₀.d ∧ (c N).yₚ = c₀.yₚ ∧ (c N).σSq = c₀.σSq ∧
        (c N).Δ = c₀.Δ ∧ (c N).x₁ = c₀.x₁ ∧ (c N).y₁ = c₀.y₁ ∧
        (c N).x₂ = c₀.x₂ ∧ (c N).y₂ = c₀.y₂) ∧
      (∀ N : ℕ, {q : Fin N → ℝ | IsFeasibleBeamformer (c N) q}.Nonempty) := Iff.rfl

/-- Canonical expanding waveguide sequence constructed from `c₀` by widening the upper
deployment endpoint to `max c₀.qₘₐₓ (c₀.x₂ + (2 * N + 1) * max c₀.Δ c₀.lamG)`. -/
def expandingWaveguideSeq (c₀ : WaveguideConfig) (N : ℕ) : WaveguideConfig where
  η := c₀.η
  k₀ := c₀.k₀
  lamG := c₀.lamG
  d := c₀.d
  yₚ := c₀.yₚ
  q₀ := c₀.q₀
  qₘₐₓ := max c₀.qₘₐₓ (c₀.x₂ + (2 * (N : ℝ) + 1) * max c₀.Δ c₀.lamG)
  σSq := c₀.σSq
  Δ := c₀.Δ
  x₁ := c₀.x₁
  y₁ := c₀.y₁
  x₂ := c₀.x₂
  y₂ := c₀.y₂
  qF := c₀.qF

/-- Definitional unfolding of `expandingWaveguideSeq`. -/
lemma expandingWaveguideSeq_def (c₀ : WaveguideConfig) (N : ℕ) :
    expandingWaveguideSeq c₀ N =
      { η := c₀.η, k₀ := c₀.k₀, lamG := c₀.lamG, d := c₀.d, yₚ := c₀.yₚ, q₀ := c₀.q₀,
        qₘₐₓ := max c₀.qₘₐₓ (c₀.x₂ + (2 * (N : ℝ) + 1) * max c₀.Δ c₀.lamG),
        σSq := c₀.σSq, Δ := c₀.Δ, x₁ := c₀.x₁, y₁ := c₀.y₁, x₂ := c₀.x₂, y₂ := c₀.y₂,
        qF := c₀.qF } := rfl

/-- For every admissible base configuration `c₀`, `expandingWaveguideSeq c₀` satisfies
`IsExpandingWaveguideSeq c₀`. -/
theorem isExpandingWaveguideSeq_expandingWaveguideSeq {c₀ : WaveguideConfig}
    (hc₀ : c₀.IsAdmissible) :
    IsExpandingWaveguideSeq c₀ (expandingWaveguideSeq c₀) := by
  refine ⟨fun N ↦ ?_, fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun N ↦ ?_⟩
  · rw [expandingWaveguideSeq_def]
    exact ⟨hc₀.η_pos, hc₀.lamG_pos, hc₀.d_pos, hc₀.σSq_pos, hc₀.Δ_nonneg, hc₀.x₁_le_x₂,
      hc₀.q₀_le_x₁, hc₀.x₂_le_qₘₐₓ.trans (le_max_left _ _),
      hc₀.q₀_le_qF, hc₀.qF_le_qₘₐₓ.trans (le_max_left _ _)⟩
  · set L : ℝ := max c₀.Δ c₀.lamG
    have hL_nn : 0 ≤ L := hc₀.Δ_nonneg.trans (le_max_left _ _)
    refine ⟨fun n : Fin N ↦ c₀.x₂ + (2 * (n : ℝ)) * L, fun n ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [expandingWaveguideSeq_def]
      refine ⟨hc₀.q₀_le_x₁.trans (hc₀.x₁_le_x₂.trans
        (by linarith [(by positivity : 0 ≤ 2 * (n : ℝ) * L)])), ?_⟩
      have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr n.isLt.le
      have hmul : (2 * (n : ℝ)) * L ≤ (2 * (N : ℝ) + 1) * L :=
        mul_le_mul_of_nonneg_right (by linarith) hL_nn
      exact (add_le_add_right hmul c₀.x₂).trans (le_max_right _ _)
    · rw [expandingWaveguideSeq_def]
      have hij_ne : ((i : ℤ) - (j : ℤ)) ≠ 0 := by
        intro h
        apply hij
        apply Fin.ext
        omega
      have habs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs hij_ne
        have h2 : (1 : ℝ) ≤ ((|(i : ℤ) - (j : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
        simpa [Int.cast_abs] using h2
      have hdiff : |(c₀.x₂ + (2 * (i : ℝ)) * L) - (c₀.x₂ + (2 * (j : ℝ)) * L)| =
          |(i : ℝ) - (j : ℝ)| * (2 * L) := by
        have hsub : (c₀.x₂ + (2 * (i : ℝ)) * L) - (c₀.x₂ + (2 * (j : ℝ)) * L) =
            ((i : ℝ) - (j : ℝ)) * (2 * L) := by ring
        rw [hsub, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hL_nn)]
      rw [hdiff]
      have hΔL : c₀.Δ ≤ L := le_max_left _ _
      nlinarith [hc₀.Δ_nonneg]

/-- For an admissible configuration `c₀` with nonnegative wavenumber `0 ≤ c₀.k₀` and any
$N \ge 1$, there exists a beamformer `q : Fin N → ℝ` feasible for `expandingWaveguideSeq c₀ N`
(and spacing-feasible for `c₀.Δ`) whose effective channel gain $\lvert h_k(\mathbf{q})\rvert^2$
is strictly positive. -/
theorem exists_feasibleBeamformer_normSq_effectiveChannel_pos (c₀ : WaveguideConfig)
    (hc₀ : c₀.IsAdmissible) (hk₀ : 0 ≤ c₀.k₀) {N : ℕ} (hN : 1 ≤ N) (k : Fin 2) :
    ∃ q : Fin N → ℝ,
      IsFeasibleBeamformer (expandingWaveguideSeq c₀ N) q ∧
      IsSpacingFeasible c₀.Δ q ∧
      0 < ‖effectiveChannel (expandingWaveguideSeq c₀ N) q k‖ ^ 2 := by
  set L : ℝ := max c₀.Δ c₀.lamG
  have hL_pos : 0 < L := lt_of_lt_of_le hc₀.lamG_pos (le_max_right _ _)
  have hΔL : c₀.Δ ≤ L := le_max_left _ _
  have hlamL : c₀.lamG ≤ L := le_max_right _ _
  set φ : ℝ → ℝ := fun x ↦
    c₀.k₀ * √(c₀.lateralDistSq k + (c₀.userX k - x) ^ 2) +
      2 * Real.pi * |x - c₀.q₀| / c₀.lamG
  have hφ_cont : Continuous φ := by
    refine (continuous_const.mul (Continuous.sqrt (continuous_const.add
      ((continuous_const.sub continuous_id).pow 2)))).add ?_
    exact (continuous_const.mul
      (continuous_abs.comp (continuous_id.sub continuous_const))).div_const _
  have huser_le : c₀.userX k ≤ c₀.x₂ := by
    fin_cases k
    · simpa [WaveguideConfig.userX_zero] using hc₀.x₁_le_x₂
    · simp [WaveguideConfig.userX_one]
  have hq₀_le : c₀.q₀ ≤ c₀.x₂ := hc₀.q₀_le_x₁.trans hc₀.x₁_le_x₂
  have hex : ∀ n : Fin N, ∃ x ∈ Set.Icc (c₀.x₂ + (2 * (n : ℝ)) * L)
      (c₀.x₂ + (2 * (n : ℝ)) * L + c₀.lamG), ∃ m : ℤ, φ x = (m : ℝ) * (2 * Real.pi) := by
    intro n
    set lo : ℝ := c₀.x₂ + (2 * (n : ℝ)) * L
    set hi : ℝ := lo + c₀.lamG
    have hlo_le_hi : lo ≤ hi := by linarith [hc₀.lamG_pos]
    have hq₀_lo : c₀.q₀ ≤ lo := by linarith [(by positivity : 0 ≤ 2 * (n : ℝ) * L)]
    have hq₀_hi : c₀.q₀ ≤ hi := hq₀_lo.trans hlo_le_hi
    have hu_lo : c₀.userX k ≤ lo :=
      huser_le.trans (by linarith [(by positivity : 0 ≤ 2 * (n : ℝ) * L)])
    have hsqrt_le : √(c₀.lateralDistSq k + (c₀.userX k - lo) ^ 2) ≤
        √(c₀.lateralDistSq k + (c₀.userX k - hi) ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hdiff1 : 0 ≤ lo - c₀.userX k := sub_nonneg.mpr hu_lo
      have hdiff2 : lo - c₀.userX k ≤ hi - c₀.userX k := by linarith
      have hsq : (lo - c₀.userX k) ^ 2 ≤ (hi - c₀.userX k) ^ 2 :=
        pow_le_pow_left₀ hdiff1 hdiff2 2
      have h1 : (c₀.userX k - lo) ^ 2 = (lo - c₀.userX k) ^ 2 := by ring
      have h2 : (c₀.userX k - hi) ^ 2 = (hi - c₀.userX k) ^ 2 := by ring
      linarith
    have hφ_gap : φ lo + 2 * Real.pi ≤ φ hi := by
      dsimp only [φ]
      rw [abs_of_nonneg (sub_nonneg.mpr hq₀_lo), abs_of_nonneg (sub_nonneg.mpr hq₀_hi)]
      have hphase : 2 * Real.pi * (lo - c₀.q₀) / c₀.lamG + 2 * Real.pi =
          2 * Real.pi * (hi - c₀.q₀) / c₀.lamG := by
        dsimp only [hi]
        field_simp [hc₀.lamG_pos.ne']
        ring
      have hk_mul : c₀.k₀ * √(c₀.lateralDistSq k + (c₀.userX k - lo) ^ 2) ≤
          c₀.k₀ * √(c₀.lateralDistSq k + (c₀.userX k - hi) ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt_le hk₀
      linarith
    let m : ℤ := ⌈φ lo / (2 * Real.pi)⌉
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hm_ge : φ lo ≤ (m : ℝ) * (2 * Real.pi) :=
      (div_le_iff₀ h2pi).mp (Int.le_ceil _)
    have hm_le : (m : ℝ) * (2 * Real.pi) ≤ φ hi := by
      have hlt : (m : ℝ) < φ lo / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
      have hmul : (m : ℝ) * (2 * Real.pi) < (φ lo / (2 * Real.pi) + 1) * (2 * Real.pi) :=
        mul_lt_mul_of_pos_right hlt h2pi
      have heq : (φ lo / (2 * Real.pi) + 1) * (2 * Real.pi) = φ lo + 2 * Real.pi := by
        field_simp [h2pi.ne']
      linarith
    obtain ⟨x, hxIcc, hxφ⟩ := intermediate_value_Icc hlo_le_hi hφ_cont.continuousOn
      ⟨hm_ge, hm_le⟩
    exact ⟨x, hxIcc, m, hxφ⟩
  let q : Fin N → ℝ := fun n ↦ (hex n).choose
  have hq_Icc : ∀ n : Fin N, q n ∈ Set.Icc (c₀.x₂ + (2 * (n : ℝ)) * L)
      (c₀.x₂ + (2 * (n : ℝ)) * L + c₀.lamG) := fun n ↦ (hex n).choose_spec.1
  have hq_phase : ∀ n : Fin N, ∃ m : ℤ, φ (q n) = (m : ℝ) * (2 * Real.pi) :=
    fun n ↦ (hex n).choose_spec.2
  have hq_sp : IsSpacingFeasible c₀.Δ q := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij_lt | hij_gt
    · have hij_succ : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij_lt
      have hqi := (hq_Icc i).2
      have hqj := (hq_Icc j).1
      have hgap : c₀.Δ ≤ q j - q i := by nlinarith
      rw [abs_sub_comm]
      exact hgap.trans (le_abs_self _)
    · have hji_succ : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij_gt
      have hqj := (hq_Icc j).2
      have hqi := (hq_Icc i).1
      have hgap : c₀.Δ ≤ q i - q j := by nlinarith
      exact hgap.trans (le_abs_self _)
  have hq_feas : IsFeasibleBeamformer (expandingWaveguideSeq c₀ N) q := by
    refine ⟨fun n ↦ ?_, hq_sp⟩
    rw [expandingWaveguideSeq_def]
    refine ⟨hq₀_le.trans ((by linarith [(by positivity : 0 ≤ 2 * (n : ℝ) * L)] :
      c₀.x₂ ≤ c₀.x₂ + (2 * (n : ℝ)) * L).trans (hq_Icc n).1), ?_⟩
    have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr n.isLt.le
    exact (hq_Icc n).2.trans ((by nlinarith :
      c₀.x₂ + (2 * (n : ℝ)) * L + c₀.lamG ≤ c₀.x₂ + (2 * (N : ℝ) + 1) * L).trans
      (le_max_right _ _))
  refine ⟨q, hq_feas, hq_sp, ?_⟩
  let r : Fin N → ℝ := fun n ↦ √c₀.η / √(c₀.lateralDistSq k + (c₀.userX k - q n) ^ 2)
  have hr_pos : ∀ n : Fin N, 0 < r n := fun n ↦ by
    dsimp only [r]
    exact div_pos (Real.sqrt_pos.mpr hc₀.η_pos)
      (Real.sqrt_pos.mpr (c₀.lateralDistSq_add_sq_pos_of_pos hc₀.d_pos k (q n)))
  have hterm : ∀ n : Fin N,
      spatialChannel (expandingWaveguideSeq c₀ N) k (q n) *
        Complex.exp (-Complex.I * (inWaveguidePhase (expandingWaveguideSeq c₀ N) (q n) : ℂ)) =
      (r n : ℂ) := by
    intro n
    rcases hq_phase n with ⟨m, hm⟩
    have hsp_eq : spatialChannel (expandingWaveguideSeq c₀ N) k (q n) = spatialChannel c₀ k (q n) :=
      rfl
    have hph_eq : inWaveguidePhase (expandingWaveguideSeq c₀ N) (q n) = inWaveguidePhase c₀ (q n) :=
      rfl
    rw [hsp_eq, hph_eq, spatialChannel_def, inWaveguidePhase_def,
      norm_userVec_sub_pinchVec, norm_pinchVec_sub_feedVec]
    set dist : ℝ := √(c₀.lateralDistSq k + (c₀.userX k - q n) ^ 2)
    have hexp_prod :
        Complex.exp (-Complex.I * ((c₀.k₀ * dist : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * |q n - c₀.q₀| / c₀.lamG : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (φ (q n) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp only [φ, dist]
      push_cast
      ring
    have hexp_one : Complex.exp (-Complex.I * (φ (q n) : ℂ)) = 1 := by
      rw [hm]
      have harg : -Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    calc
      ((√c₀.η : ℝ) : ℂ) * Complex.exp (-Complex.I * ((c₀.k₀ * dist : ℝ) : ℂ)) /
          ((dist : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * |q n - c₀.q₀| / c₀.lamG : ℝ) : ℂ))
        = (((√c₀.η : ℝ) : ℂ) / ((dist : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * ((c₀.k₀ * dist : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((2 * Real.pi * |q n - c₀.q₀| / c₀.lamG : ℝ) : ℂ))) := by
          ring
      _ = (r n : ℂ) * Complex.exp (-Complex.I * (φ (q n) : ℂ)) := by
          rw [hexp_prod]
          dsimp only [r, dist]
          push_cast
          rfl
      _ = (r n : ℂ) := by rw [hexp_one, mul_one]
  have heff : effectiveChannel (expandingWaveguideSeq c₀ N) q k =
      (((1 / √(N : ℝ)) * ∑ n : Fin N, r n : ℝ) : ℂ) := by
    rw [effectiveChannel_def]
    simp_rw [hterm]
    push_cast
    rfl
  have hsum_nn : 0 ≤ ∑ n : Fin N, r n := Finset.sum_nonneg fun n _ ↦ (hr_pos n).le
  rw [heff, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) hsum_nn)]
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have hsum_pos : 0 < ∑ n : Fin N, r n :=
    Finset.sum_pos (fun n _ ↦ hr_pos n) Finset.univ_nonempty
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact sq_pos_of_pos (mul_pos (div_pos one_pos (Real.sqrt_pos.mpr hN_pos)) hsum_pos)

/-- For any admissible configuration `c`, placing a single pinching antenna directly above user `k`
(`q := fun _ ↦ c.userX k`) yields a feasible, spacing-feasible single-pinch beamformer with
strictly positive effective channel gain $\lvert h_k(\mathbf{q})\rvert^2 = \eta / d_k^2 > 0$
(without any sign assumption on `c.k₀`). -/
theorem exists_singlePinch_normSq_effectiveChannel_pos (c : WaveguideConfig) (hc : c.IsAdmissible)
    (k : Fin 2) :
    ∃ q : Fin 1 → ℝ,
      IsFeasibleBeamformer c q ∧
      IsSpacingFeasible c.Δ q ∧
      0 < ‖effectiveChannel c q k‖ ^ 2 := by
  let q : Fin 1 → ℝ := fun _ ↦ c.userX k
  have hsp : IsSpacingFeasible c.Δ q := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  refine ⟨q, ⟨fun _ ↦ hc.userX_mem_Icc k, hsp⟩, hsp, ?_⟩
  rw [normSq_effectiveChannel_single hc.η_pos.le (c.userX k) k]
  exact div_pos hc.η_pos (hc.lateralDistSq_add_sq_pos k (c.userX k))

private lemma spacingArrayGainUpperBound_of_isExpandingWaveguideSeq {c₀ : WaveguideConfig}
    {c : ℕ → WaveguideConfig} (hseq : IsExpandingWaveguideSeq c₀ c) (N : ℕ) (k : Fin 2) :
    spacingArrayGainUpperBound (c N) N k = spacingArrayGainUpperBound c₀ N k := by
  have hp := hseq.2.1 N
  have hobj : ∀ q : Fin N → ℝ, arrayGainObjective (c N) q k = arrayGainObjective c₀ q k := by
    intro q
    rw [arrayGainObjective_def, arrayGainObjective_def, hp.1,
      WaveguideConfig.lateralDistSq_def, WaveguideConfig.lateralDistSq_def,
      WaveguideConfig.userY_def, WaveguideConfig.userY_def,
      WaveguideConfig.userX_def, WaveguideConfig.userX_def,
      hp.2.1, hp.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2]
  rw [spacingArrayGainUpperBound_def, spacingArrayGainUpperBound_def, hp.2.2.2.2.1]
  simp_rw [hobj]

/-- The spacing-relaxed array gain bound scales as $\mathcal{O}((\ln N)^2 / N)$ as $N \to \infty$.
-/
theorem isBigO_spacingArrayGainUpperBound_log_sq_div (c : WaveguideConfig)
    (hη : 0 ≤ c.η) (hd : 0 < c.d) (hΔ : 0 < c.Δ) (k : Fin 2) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ spacingArrayGainUpperBound c N k)
      (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
  have hlat : 0 < c.lateralDistSq k := c.lateralDistSq_pos_of_pos hd k
  set A : ℝ := 1 / √(c.lateralDistSq k)
  set B : ℝ := 2 / c.Δ
  set C : ℝ := 4 * c.η * (2 * A ^ 2 + 2 * B ^ 2)
  have hC : 0 ≤ C := by positivity
  refine Asymptotics.IsBigO.of_bound C ?_
  have hlog_ge : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [Filter.eventually_ge_atTop 1, hlog_ge] with N hN1 hlog1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsp_nn : 0 ≤ spacingArrayGainUpperBound c N k :=
    spacingArrayGainUpperBound_nonneg c N hη hd hΔ.le k
  have hrhs_nn : 0 ≤ (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by positivity
  rw [Real.norm_of_nonneg hsp_nn, Real.norm_of_nonneg hrhs_nn]
  have hle := spacingArrayGainUpperBound_le_log_sq_div c hN1 hη hd hΔ k
  have hab_sq :
      (A + B * Real.log (N : ℝ)) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
    have hsq_nn : 0 ≤ (A - B * Real.log (N : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  have hlog_sq : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
  have hcomb : 2 * A ^ 2 + 2 * B ^ 2 * (Real.log (N : ℝ)) ^ 2 ≤
      (2 * A ^ 2 + 2 * B ^ 2) * (Real.log (N : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg A, sq_nonneg B]
  calc
    spacingArrayGainUpperBound c N k
      ≤ (4 * c.η / (N : ℝ)) * (A + B * Real.log (N : ℝ)) ^ 2 := hle
    _ ≤ (4 * c.η / (N : ℝ)) * ((2 * A ^ 2 + 2 * B ^ 2) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hab_sq.trans hcomb) (by positivity)
    _ = C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
        dsimp only [C]
        ring

/-- Given an admissible base configuration `c₀` with minimum inter-antenna spacing $\Delta > 0$
and an expanding waveguide sequence `c`, the array gain upper bound $A_k^{\triangleleft}(N)$ scales
as $\mathcal{O}((\ln N)^2 / N)$ as $N \to \infty$. -/
theorem isBigO_arrayGainUpperBound_log_sq_div (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) (k : Fin 2) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ arrayGainUpperBound (c N) N k)
      (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans
    (isBigO_spacingArrayGainUpperBound_log_sq_div c₀ hc₀.η_pos.le hc₀.d_pos hΔ k)
  filter_upwards with N
  have hcN := hseq.1 N
  have hneN := hseq.2.2 N
  have hsp_nn : 0 ≤ spacingArrayGainUpperBound c₀ N k :=
    spacingArrayGainUpperBound_nonneg c₀ N hc₀.η_pos.le hc₀.d_pos hΔ.le k
  rw [Real.norm_of_nonneg (arrayGainUpperBound_nonneg (c N) N hneN hcN.η_pos.le hcN.d_pos k),
    Real.norm_of_nonneg hsp_nn, one_mul,
    ← spacingArrayGainUpperBound_of_isExpandingWaveguideSeq hseq N k]
  exact arrayGainUpperBound_le_spacingArrayGainUpperBound (c N) N hneN hcN.η_pos.le hcN.d_pos k

/-- $(\ln N)^2 / N \to 0$ as $N \to \infty$. -/
theorem tendsto_log_sq_div_natCast_zero :
    Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) Filter.atTop (𝓝 0) := by
  have hreal : Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ (2 : ℝ) / x ^ (1 : ℝ))
      Filter.atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one).tendsto_div_nhds_zero
  have hnat := hreal.comp tendsto_natCast_atTop_atTop
  refine hnat.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N _
  rw [Function.comp_apply, ← Real.rpow_natCast (Real.log (N : ℝ)) 2, Nat.cast_ofNat,
    Real.rpow_one]

/-- The spacing-relaxed array gain bound converges to `0` as $N \to \infty$. -/
theorem tendsto_spacingArrayGainUpperBound_zero (c : WaveguideConfig)
    (hη : 0 ≤ c.η) (hd : 0 < c.d) (hΔ : 0 < c.Δ) (k : Fin 2) :
    Filter.Tendsto (fun N : ℕ ↦ spacingArrayGainUpperBound c N k) Filter.atTop (𝓝 0) :=
  (isBigO_spacingArrayGainUpperBound_log_sq_div c hη hd hΔ k).trans_tendsto
    tendsto_log_sq_div_natCast_zero

/-- Along an expanding waveguide sequence `c`, the array gain upper bound
$A_k^{\triangleleft}(N)$ converges to `0` as $N \to \infty$. -/
theorem tendsto_arrayGainUpperBound_zero (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) (k : Fin 2) :
    Filter.Tendsto (fun N : ℕ ↦ arrayGainUpperBound (c N) N k) Filter.atTop (𝓝 0) :=
  (isBigO_arrayGainUpperBound_log_sq_div c₀ c hseq hc₀ hΔ k).trans_tendsto
    tendsto_log_sq_div_natCast_zero

/-- For any eventually spacing-feasible sequence of beamformers `q : (N : ℕ) → Fin N → ℝ`,
the squared effective channel gain $\lvert h_k(\mathbf{q}(N)) \rvert^2 \to 0$ as $N \to \infty$. -/
theorem tendsto_normSq_effectiveChannel_zero (c : WaveguideConfig)
    (hη : 0 ≤ c.η) (hd : 0 < c.d) (hΔ : 0 < c.Δ)
    (q : (N : ℕ) → Fin N → ℝ) (hq : ∀ᶠ N : ℕ in Filter.atTop, IsSpacingFeasible c.Δ (q N))
    (k : Fin 2) :
    Filter.Tendsto (fun N : ℕ ↦ ‖effectiveChannel c (q N) k‖ ^ 2) Filter.atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_spacingArrayGainUpperBound_zero c hη hd hΔ k)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
  filter_upwards [hq] with N hqN
  exact (normSq_effectiveChannel_le_arrayGainObjective c hη (q N) k).trans
    (le_csSup (bddAbove_arrayGainObjective_spacing c N hη hd k) ⟨q N, hqN, rfl⟩)

/-- For any eventually spacing-feasible sequence of beamformers, the per-user rate bound
$r_k^{\mathrm{U}}(\mathbf{q}(N)) \to 0$ as $N \to \infty$. -/
theorem tendsto_perUserRate_zero (c : WaveguideConfig) (hc : c.IsAdmissible) (hΔ : 0 < c.Δ)
    (Pₖ : ℝ) (q : (N : ℕ) → Fin N → ℝ)
    (hq : ∀ᶠ N : ℕ in Filter.atTop, IsSpacingFeasible c.Δ (q N)) (k : Fin 2) :
    Filter.Tendsto (fun N : ℕ ↦ perUserRate c Pₖ (q N) k) Filter.atTop (𝓝 0) := by
  have hch := tendsto_normSq_effectiveChannel_zero c hc.η_pos.le hc.d_pos hΔ q hq k
  have harg : Filter.Tendsto (fun N : ℕ ↦ 1 + Pₖ * ‖effectiveChannel c (q N) k‖ ^ 2 / c.σSq)
      Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hch).div_const c.σSq)
  have hlog :
      Filter.Tendsto (fun N : ℕ ↦ Real.log (1 + Pₖ * ‖effectiveChannel c (q N) k‖ ^ 2 / c.σSq))
      Filter.atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp harg
  rw [Real.log_one] at hlog
  simpa [perUserRate_def, Real.logb] using hlog.div_const (Real.log 2)

/-- For any eventually spacing-feasible sequence of beamformers, the sum-rate bound
$r_{1,2}^{\mathrm{U}}(\mathbf{q}(N)) \to 0$ as $N \to \infty$. -/
theorem tendsto_sumRateBound_zero (c : WaveguideConfig) (hc : c.IsAdmissible) (hΔ : 0 < c.Δ)
    (P₁ P₂ : ℝ) (q : (N : ℕ) → Fin N → ℝ)
    (hq : ∀ᶠ N : ℕ in Filter.atTop, IsSpacingFeasible c.Δ (q N)) :
    Filter.Tendsto (fun N : ℕ ↦ sumRateBound c P₁ P₂ (q N)) Filter.atTop (𝓝 0) := by
  have h0 := tendsto_normSq_effectiveChannel_zero c hc.η_pos.le hc.d_pos hΔ q hq 0
  have h1 := tendsto_normSq_effectiveChannel_zero c hc.η_pos.le hc.d_pos hΔ q hq 1
  have harg : Filter.Tendsto (fun N : ℕ ↦
      1 + (P₁ * ‖effectiveChannel c (q N) 0‖ ^ 2 + P₂ * ‖effectiveChannel c (q N) 1‖ ^ 2) / c.σSq)
      Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (((tendsto_const_nhds.mul h0).add (tendsto_const_nhds.mul h1)).div_const c.σSq)
  have hlog : Filter.Tendsto (fun N : ℕ ↦
      Real.log (1 + (P₁ * ‖effectiveChannel c (q N) 0‖ ^ 2 +
        P₂ * ‖effectiveChannel c (q N) 1‖ ^ 2) / c.σSq)) Filter.atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp harg
  rw [Real.log_one] at hlog
  simpa [sumRateBound_def, Real.logb] using hlog.div_const (Real.log 2)

/-- Uniform sum-rate radius bounding `uplinkCapacityRegion c N P₁ P₂` for any $N \in \mathbb{N}$:
$\log_2(1 + (P_1 A_{1,\mathrm{spacing}}^{\triangleleft}(N) +
P_2 A_{2,\mathrm{spacing}}^{\triangleleft}(N)) / \sigma^2)$. -/
def asymptoticRateRadius (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) : ℝ :=
  Real.logb 2
    (1 + (P₁ * spacingArrayGainUpperBound c N 0 + P₂ * spacingArrayGainUpperBound c N 1) / c.σSq)

/-- Definitional unfolding of `asymptoticRateRadius`. -/
lemma asymptoticRateRadius_def (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) :
    asymptoticRateRadius c N P₁ P₂ =
      Real.logb 2
        (1 + (P₁ * spacingArrayGainUpperBound c N 0 +
          P₂ * spacingArrayGainUpperBound c N 1) / c.σSq) := rfl

private lemma asymptoticRateRadius_of_isExpandingWaveguideSeq {c₀ : WaveguideConfig}
    {c : ℕ → WaveguideConfig} (hseq : IsExpandingWaveguideSeq c₀ c) (N : ℕ) (P₁ P₂ : ℝ) :
    asymptoticRateRadius (c N) N P₁ P₂ = asymptoticRateRadius c₀ N P₁ P₂ := by
  rw [asymptoticRateRadius_def, asymptoticRateRadius_def,
    spacingArrayGainUpperBound_of_isExpandingWaveguideSeq hseq N 0,
    spacingArrayGainUpperBound_of_isExpandingWaveguideSeq hseq N 1,
    (hseq.2.1 N).2.2.2.1]

/-- Nonnegativity of `asymptoticRateRadius` when `c.IsAdmissible`, `0 ≤ P₁`, and `0 ≤ P₂`. -/
theorem asymptoticRateRadius_nonneg (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    0 ≤ asymptoticRateRadius c N P₁ P₂ := by
  rw [asymptoticRateRadius_def]
  apply Real.logb_nonneg (by norm_num)
  have hs0 : 0 ≤ spacingArrayGainUpperBound c N 0 :=
    spacingArrayGainUpperBound_nonneg c N hc.η_pos.le hc.d_pos hc.Δ_nonneg 0
  have hs1 : 0 ≤ spacingArrayGainUpperBound c N 1 :=
    spacingArrayGainUpperBound_nonneg c N hc.η_pos.le hc.d_pos hc.Δ_nonneg 1
  have hnum : 0 ≤ P₁ * spacingArrayGainUpperBound c N 0 + P₂ * spacingArrayGainUpperBound c N 1 :=
    add_nonneg (mul_nonneg hP₁ hs0) (mul_nonneg hP₂ hs1)
  linarith [div_nonneg hnum hc.σSq_pos.le]

/-- `asymptoticRateRadius c N P₁ P₂ → 0` as $N \to \infty$ when `c.IsAdmissible`, `0 < c.Δ`,
`0 ≤ P₁`, and `0 ≤ P₂`. -/
theorem tendsto_asymptoticRateRadius_zero (c : WaveguideConfig) (hc : c.IsAdmissible)
    (hΔ : 0 < c.Δ) (P₁ P₂ : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ asymptoticRateRadius c N P₁ P₂) Filter.atTop (𝓝 0) := by
  have h0 := tendsto_spacingArrayGainUpperBound_zero c hc.η_pos.le hc.d_pos hΔ 0
  have h1 := tendsto_spacingArrayGainUpperBound_zero c hc.η_pos.le hc.d_pos hΔ 1
  have harg : Filter.Tendsto (fun N : ℕ ↦
      1 + (P₁ * spacingArrayGainUpperBound c N 0 +
        P₂ * spacingArrayGainUpperBound c N 1) / c.σSq) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (((tendsto_const_nhds.mul h0).add (tendsto_const_nhds.mul h1)).div_const c.σSq)
  have hlog : Filter.Tendsto (fun N : ℕ ↦
      Real.log (1 + (P₁ * spacingArrayGainUpperBound c N 0 +
        P₂ * spacingArrayGainUpperBound c N 1) / c.σSq)) Filter.atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp harg
  rw [Real.log_one] at hlog
  simpa [asymptoticRateRadius_def, Real.logb] using hlog.div_const (Real.log 2)

/-- Unbounded-aperture uplink capacity region $\mathcal{C}_{\mathrm{spacing}}^{\mathrm{U}}$ over
all spacing-feasible pinching beamformers $\mathbf{q} \in \mathcal{P}_{\mathrm{spacing}}(\Delta)$
(inhabited for every $N \in \mathbb{N}$ regardless of waveguide length). -/
def spacingUplinkCapacityRegion (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ
    (⋃ q ∈ {q : Fin N → ℝ | IsSpacingFeasible c.Δ q}, uplinkSpecificCapacityRegion c P₁ P₂ q)

/-- Definitional unfolding of `spacingUplinkCapacityRegion`. -/
lemma spacingUplinkCapacityRegion_def (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) :
    spacingUplinkCapacityRegion c N P₁ P₂ =
      convexHull ℝ
        (⋃ q ∈ {q : Fin N → ℝ | IsSpacingFeasible c.Δ q},
          uplinkSpecificCapacityRegion c P₁ P₂ q) := rfl

/-- Convexity of `spacingUplinkCapacityRegion`. -/
theorem convex_spacingUplinkCapacityRegion (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) :
    Convex ℝ (spacingUplinkCapacityRegion c N P₁ P₂) :=
  convex_convexHull ℝ _

/-- For every $N \in \mathbb{N}$, `(0, 0)` belongs to `spacingUplinkCapacityRegion c N P₁ P₂`
when `0 ≤ c.Δ`, `0 ≤ P₁`, `0 ≤ P₂`, and `0 < c.σSq`. -/
theorem zero_mem_spacingUplinkCapacityRegion (c : WaveguideConfig) (N : ℕ)
    (hΔ : 0 ≤ c.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) :
    (0, 0) ∈ spacingUplinkCapacityRegion c N P₁ P₂ := by
  rcases nonempty_isSpacingFeasible N hΔ with ⟨q₀, hq₀⟩
  rw [spacingUplinkCapacityRegion_def]
  exact subset_convexHull ℝ _
    (Set.mem_biUnion hq₀ (zero_mem_uplinkSpecificCapacityRegion c hP₁ hP₂ hσ q₀))

/-- Whenever the feasible beamformer set is nonempty, `(0, 0)` belongs to
`uplinkCapacityRegion c N P₁ P₂`. -/
theorem zero_mem_uplinkCapacityRegion (c : WaveguideConfig) (N : ℕ)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) :
    (0, 0) ∈ uplinkCapacityRegion c N P₁ P₂ := by
  rcases hne with ⟨q₀, hq₀⟩
  rw [uplinkCapacityRegion_def]
  exact subset_convexHull ℝ _
    (Set.mem_biUnion hq₀ (zero_mem_uplinkSpecificCapacityRegion c hP₁ hP₂ hσ q₀))

/-- Along any expanding waveguide sequence `c`, `(0, 0)` belongs to
`uplinkCapacityRegion (c N) N P₁ P₂` for every $N \in \mathbb{N}$. -/
theorem zero_mem_uplinkCapacityRegion_of_isExpandingWaveguideSeq {c₀ : WaveguideConfig}
    {c : ℕ → WaveguideConfig} (hseq : IsExpandingWaveguideSeq c₀ c) (N : ℕ)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    (0, 0) ∈ uplinkCapacityRegion (c N) N P₁ P₂ :=
  zero_mem_uplinkCapacityRegion (c N) N (hseq.2.2 N) hP₁ hP₂ (hseq.1 N).σSq_pos

/-- Box-constrained `uplinkCapacityRegion` is contained in `spacingUplinkCapacityRegion`. -/
theorem uplinkCapacityRegion_subset_spacingUplinkCapacityRegion (c : WaveguideConfig) (N : ℕ)
    (P₁ P₂ : ℝ) :
    uplinkCapacityRegion c N P₁ P₂ ⊆ spacingUplinkCapacityRegion c N P₁ P₂ := by
  rw [uplinkCapacityRegion_def, spacingUplinkCapacityRegion_def]
  refine convexHull_mono ?_
  intro r hr
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hr ⊢
  rcases hr with ⟨q, hq, hrq⟩
  exact ⟨q, hq.2, hrq⟩

/-- Every rate pair `r ∈ spacingUplinkCapacityRegion c N P₁ P₂` lies in
`Metric.closedBall 0 (asymptoticRateRadius c N P₁ P₂)` for any $N \in \mathbb{N}$. -/
theorem spacingUplinkCapacityRegion_subset_closedBall_asymptoticRateRadius (c : WaveguideConfig)
    (N : ℕ) (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    spacingUplinkCapacityRegion c N P₁ P₂ ⊆
      Metric.closedBall (0 : ℝ × ℝ) (asymptoticRateRadius c N P₁ P₂) := by
  set B : Set (ℝ × ℝ) :=
    {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 + r.2 ≤ asymptoticRateRadius c N P₁ P₂}
  have hB_conv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    simp only [B, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hx hy ⊢
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    have hax : a * (x.1 + x.2) ≤ a * asymptoticRateRadius c N P₁ P₂ :=
      mul_le_mul_of_nonneg_left hx.2.2 ha
    have hby : b * (y.1 + y.2) ≤ b * asymptoticRateRadius c N P₁ P₂ :=
      mul_le_mul_of_nonneg_left hy.2.2 hb
    have hsum : (a + b) * asymptoticRateRadius c N P₁ P₂ = asymptoticRateRadius c N P₁ P₂ := by
      rw [hab, one_mul]
    nlinarith
  have hcap_sub : spacingUplinkCapacityRegion c N P₁ P₂ ⊆ B := by
    rw [spacingUplinkCapacityRegion_def]
    refine convexHull_min ?_ hB_conv
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hr
    rcases hr with ⟨q, hq, hrq⟩
    rw [mem_uplinkSpecificCapacityRegion_iff] at hrq
    refine ⟨hrq.1, hrq.2.1, hrq.2.2.2.2.trans ?_⟩
    rw [sumRateBound_def, asymptoticRateRadius_def]
    have hpos : 0 < 1 + (P₁ * ‖effectiveChannel c q 0‖ ^ 2 +
        P₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq := by
      have hnum : 0 ≤ P₁ * ‖effectiveChannel c q 0‖ ^ 2 + P₂ * ‖effectiveChannel c q 1‖ ^ 2 :=
        add_nonneg (mul_nonneg hP₁ (sq_nonneg _)) (mul_nonneg hP₂ (sq_nonneg _))
      linarith [div_nonneg hnum hc.σSq_pos.le]
    apply Real.logb_le_logb_of_le (by norm_num) hpos
    have hch0 : ‖effectiveChannel c q 0‖ ^ 2 ≤ spacingArrayGainUpperBound c N 0 :=
      (normSq_effectiveChannel_le_arrayGainObjective c hc.η_pos.le q 0).trans
        (le_csSup (bddAbove_arrayGainObjective_spacing c N hc.η_pos.le hc.d_pos 0) ⟨q, hq, rfl⟩)
    have hch1 : ‖effectiveChannel c q 1‖ ^ 2 ≤ spacingArrayGainUpperBound c N 1 :=
      (normSq_effectiveChannel_le_arrayGainObjective c hc.η_pos.le q 1).trans
        (le_csSup (bddAbove_arrayGainObjective_spacing c N hc.η_pos.le hc.d_pos 1) ⟨q, hq, rfl⟩)
    gcongr
    exact hc.σSq_pos.le
  intro r hr
  have hrB := hcap_sub hr
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le
    (by rw [Real.norm_of_nonneg hrB.1]; linarith [hrB.2.1, hrB.2.2])
    (by rw [Real.norm_of_nonneg hrB.2.1]; linarith [hrB.1, hrB.2.2])

/-- Quantitative closed-ball bound for `uplinkCapacityRegion c N P₁ P₂`. -/
theorem uplinkCapacityRegion_subset_closedBall_asymptoticRateRadius (c : WaveguideConfig)
    (N : ℕ) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    uplinkCapacityRegion c N P₁ P₂ ⊆
      Metric.closedBall (0 : ℝ × ℝ) (asymptoticRateRadius c N P₁ P₂) :=
  (uplinkCapacityRegion_subset_spacingUplinkCapacityRegion c N P₁ P₂).trans
    (spacingUplinkCapacityRegion_subset_closedBall_asymptoticRateRadius c N hc hP₁ hP₂)

/-- Asymptotic collapse of the unbounded-aperture uplink capacity region
$\mathcal{C}_{\mathrm{spacing}}^{\mathrm{U}}$ as $N \to \infty$: any sequence `r : ℕ → ℝ × ℝ`
with `r N ∈ spacingUplinkCapacityRegion c N P₁ P₂` for sufficiently large $N$ converges to
`(0, 0)`. -/
theorem tendsto_zero_of_mem_spacingUplinkCapacityRegion (c : WaveguideConfig) (hc : c.IsAdmissible)
    (hΔ : 0 < c.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (r : ℕ → ℝ × ℝ)
    (hr : ∀ᶠ N : ℕ in Filter.atTop, r N ∈ spacingUplinkCapacityRegion c N P₁ P₂) :
    Filter.Tendsto r Filter.atTop (𝓝 (0, 0)) := by
  rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_asymptoticRateRadius_zero c hc hΔ P₁ P₂)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hr] with N hrN
  have hmem := spacingUplinkCapacityRegion_subset_closedBall_asymptoticRateRadius c N hc hP₁ hP₂ hrN
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

/-- Asymptotic collapse of the uplink capacity region $\mathcal{C}_{\mathrm{M}}^{\mathrm{U}}$
along an expanding waveguide sequence `c`: any sequence `r : ℕ → ℝ × ℝ` with
`r N ∈ uplinkCapacityRegion (c N) N P₁ P₂` for sufficiently large $N$ converges to `(0, 0)` as
$N \to \infty$. -/
theorem tendsto_zero_of_mem_uplinkCapacityRegion (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (r : ℕ → ℝ × ℝ)
    (hr : ∀ᶠ N : ℕ in Filter.atTop, r N ∈ uplinkCapacityRegion (c N) N P₁ P₂) :
    Filter.Tendsto r Filter.atTop (𝓝 (0, 0)) := by
  rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_asymptoticRateRadius_zero c₀ hc₀ hΔ P₁ P₂)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hr] with N hrN
  have hmem := uplinkCapacityRegion_subset_closedBall_asymptoticRateRadius (c N) N
    (hseq.1 N) hP₁ hP₂ hrN
  rw [asymptoticRateRadius_of_isExpandingWaveguideSeq hseq N P₁ P₂,
    Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem

/-! ### Optimal finite antenna count and non-monotonicity for array gain bounds (Remark 6) -/

/-- Any sequence `f : ℕ → ℝ` that is strictly positive at `N = 1` and converges to `0` as
`N → ∞` attains its strictly positive global maximum over `{N : ℕ | 1 ≤ N}` at some finite
`NOpt ≥ 1`. -/
theorem exists_isMaxOn_Ici_of_tendsto_zero {f : ℕ → ℝ} (hf1 : 0 < f 1)
    (htend : Filter.Tendsto f Filter.atTop (𝓝 0)) :
    ∃ NOpt ∈ Set.Ici 1, 0 < f NOpt ∧ IsMaxOn f (Set.Ici 1) NOpt := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hf1))
  set K : ℕ := max 1 M
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 M⟩
  obtain ⟨NOpt, hNOpt_mem, hNOpt_max⟩ := Finset.exists_max_image (Finset.Icc 1 K) f ⟨1, h1_mem⟩
  have hf1_le : f 1 ≤ f NOpt := hNOpt_max 1 h1_mem
  refine ⟨NOpt, (Finset.mem_Icc.mp hNOpt_mem).1, hf1.trans_le hf1_le, fun n hn ↦ ?_⟩
  rcases le_or_gt n K with hnK | hKn
  · exact hNOpt_max n (Finset.mem_Icc.mpr ⟨hn, hnK⟩)
  · exact (hM n ((le_max_right 1 M).trans hKn.le)).le.trans hf1_le

/-- Any sequence `f : ℕ → ℝ` that is strictly positive at `N = 1` and converges to `0` as
`N → ∞` fails to be monotone on `{N : ℕ | 1 ≤ N}`. -/
theorem not_monotoneOn_Ici_of_tendsto_zero {f : ℕ → ℝ} (hf1 : 0 < f 1)
    (htend : Filter.Tendsto f Filter.atTop (𝓝 0)) :
    ¬ MonotoneOn f (Set.Ici 1) := by
  intro hmono
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hf1))
  have hlt : f (max 1 M) < f 1 := hM (max 1 M) (le_max_right 1 M)
  have hle : f 1 ≤ f (max 1 M) :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_max_left 1 M)) (le_max_left 1 M)
  linarith

private lemma arrayGainUpperBound_one_pos {c : WaveguideConfig} (hc : c.IsAdmissible) (k : Fin 2) :
    0 < arrayGainUpperBound c 1 k := by
  let q : Fin 1 → ℝ := fun _ ↦ c.userX k
  have hq : IsFeasibleBeamformer c q :=
    ⟨fun _ ↦ hc.userX_mem_Icc k, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hobj_pos : 0 < arrayGainObjective c q k := by
    rw [arrayGainObjective_def]
    have hlat : 0 < c.lateralDistSq k := hc.lateralDistSq_pos k
    have hterm : 0 < ∑ n : Fin 1, 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2) :=
      Finset.sum_pos (fun n _ ↦ one_div_pos.mpr
        (Real.sqrt_pos.mpr (by linarith [sq_nonneg (q n - c.userX k)]))) Finset.univ_nonempty
    exact mul_pos (div_pos hc.η_pos (Nat.cast_pos.mpr zero_lt_one)) (sq_pos_of_pos hterm)
  exact hobj_pos.trans_le
    (le_csSup (bddAbove_arrayGainObjective_feasible c 1 hc.η_pos.le hc.d_pos k) ⟨q, hq, rfl⟩)

/-- Existence of an optimal finite antenna count $N^\star \ge 1$ maximizing
`spacingArrayGainUpperBound c N k` over $N \ge 1$ when `c.IsAdmissible` and `0 < c.Δ`. -/
theorem exists_optimal_antenna_count_spacingArrayGainUpperBound (c : WaveguideConfig)
    (hc : c.IsAdmissible) (hΔ : 0 < c.Δ) (k : Fin 2) :
    ∃ NOpt ∈ Set.Ici 1, 0 < spacingArrayGainUpperBound c NOpt k ∧
      IsMaxOn (fun N : ℕ ↦ spacingArrayGainUpperBound c N k) (Set.Ici 1) NOpt :=
  exists_isMaxOn_Ici_of_tendsto_zero
    ((arrayGainUpperBound_one_pos hc k).trans_le
      (arrayGainUpperBound_le_spacingArrayGainUpperBound c 1
        ⟨fun _ ↦ c.userX k, ⟨fun _ ↦ hc.userX_mem_Icc k,
          fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩⟩ hc.η_pos.le hc.d_pos k))
    (tendsto_spacingArrayGainUpperBound_zero c hc.η_pos.le hc.d_pos hΔ k)

/-- `spacingArrayGainUpperBound c N k` is not monotone in $N \ge 1$ when `c.IsAdmissible` and
`0 < c.Δ`. -/
theorem not_monotoneOn_spacingArrayGainUpperBound (c : WaveguideConfig)
    (hc : c.IsAdmissible) (hΔ : 0 < c.Δ) (k : Fin 2) :
    ¬ MonotoneOn (fun N : ℕ ↦ spacingArrayGainUpperBound c N k) (Set.Ici 1) :=
  not_monotoneOn_Ici_of_tendsto_zero
    ((arrayGainUpperBound_one_pos hc k).trans_le
      (arrayGainUpperBound_le_spacingArrayGainUpperBound c 1
        ⟨fun _ ↦ c.userX k, ⟨fun _ ↦ hc.userX_mem_Icc k,
          fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩⟩ hc.η_pos.le hc.d_pos k))
    (tendsto_spacingArrayGainUpperBound_zero c hc.η_pos.le hc.d_pos hΔ k)

/-- Existence of an optimal finite antenna count $N^\star \ge 1$ maximizing
`arrayGainUpperBound (c N) N k` along any expanding waveguide sequence `c`. -/
theorem exists_optimal_antenna_count_arrayGainUpperBound (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) (k : Fin 2) :
    ∃ NOpt ∈ Set.Ici 1, 0 < arrayGainUpperBound (c NOpt) NOpt k ∧
      IsMaxOn (fun N : ℕ ↦ arrayGainUpperBound (c N) N k) (Set.Ici 1) NOpt :=
  exists_isMaxOn_Ici_of_tendsto_zero (arrayGainUpperBound_one_pos (hseq.1 1) k)
    (tendsto_arrayGainUpperBound_zero c₀ c hseq hc₀ hΔ k)

/-- `arrayGainUpperBound (c N) N k` is not monotone in $N \ge 1$ along any expanding waveguide
sequence `c`. -/
theorem not_monotoneOn_arrayGainUpperBound (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) (k : Fin 2) :
    ¬ MonotoneOn (fun N : ℕ ↦ arrayGainUpperBound (c N) N k) (Set.Ici 1) :=
  not_monotoneOn_Ici_of_tendsto_zero (arrayGainUpperBound_one_pos (hseq.1 1) k)
    (tendsto_arrayGainUpperBound_zero c₀ c hseq hc₀ hΔ k)

end Papers.arxiv_2506_14298

end
