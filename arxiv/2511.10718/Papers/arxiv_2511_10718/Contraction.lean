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
public import Papers.arxiv_2511_10718.Defs
public import Papers.arxiv_2511_10718.GameAndNoise
public import Papers.arxiv_2511_10718.TechnicalLemmas

/-!
# Nash Contraction and Instantaneous Regret Bounds

Formalization of the inductive trajectory-to-Nash-equilibrium contraction bounds and the
instantaneous regret bounds (including the quadratic regret bound and the uniform bound
$R_i^{(t)} \le 2 B_i \bar{p}_i$) from Appendix C (`main.tex:804-872`) of Bracale, Banerjee, Shi,
and Sun (`arXiv:2511.10718v1`).

## Main declarations

- `Papers.arxiv_2511_10718.jointBestResponse_eq_of_isNashEquilibriumOn`,
  `Papers.arxiv_2511_10718.euclNorm_sub_nash_le_of_goodAnytimeEvent`,
  `Papers.arxiv_2511_10718.sum_sq_euclNorm_sub_nash_le_of_goodAnytimeEvent`.
- `Papers.arxiv_2511_10718.instRegret_nonneg`,
  `Papers.arxiv_2511_10718.instRegret_le_mul_euclNorm_sub_nash_sq`,
  `Papers.arxiv_2511_10718.instRegret_le_two_mul_demandBound_mul_priceBound`.

## Source correspondence and formalization notes

`main.tex` (`arXiv:2511.10718v1`): Appendix C (lines 804–872).
The quadratic instantaneous regret bound `instRegret_le_mul_euclNorm_sub_nash_sq` assumes interior
best responses ($\Gamma_i(\mathbf{p}_{-i}) \in (\underline{p}_i, \bar{p}_i)$), ensuring
$\partial_{p_i}\mathrm{rev}_i = 0$ at the maximizer; see `README.md#formalization-notes`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2511_10718

/-! ### 1. Trajectory-to-Nash-Equilibrium Contraction -/

section StepOneContraction

variable {N : ℕ}

/-- Triangle inequality for Euclidean coordinate differences `euclNorm (fun i ↦ u i - w i)`. -/
lemma euclNorm_sub_triangle (u v w : Fin N → ℝ) :
    euclNorm (fun i ↦ u i - w i) ≤
      euclNorm (fun i ↦ u i - v i) + euclNorm (fun i ↦ v i - w i) := by
  have heq : toEucl (fun i ↦ u i - w i) =
      toEucl (fun i ↦ u i - v i) + toEucl (fun i ↦ v i - w i) := by
    ext i; simp only [toEucl_apply, PiLp.add_apply]; ring
  rw [euclNorm_def, euclNorm_def, euclNorm_def, heq]; exact norm_add_le _ _

/-- Positivity of $\min_{i \in [N]} \xi_i$ when every strong concavity modulus $\xi_i$ is
positive. -/
lemma minXiConst_pos [NeZero N] {xi : Fin N → ℝ} (hxi : ∀ i, 0 < xi i) :
    0 < minXiConst xi :=
  minXiConst_def xi ▸ (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hxi i

/-- Positivity of the anytime gap constant $C_2 = 4 / \min_i \xi_i$. -/
lemma anytimeGapConst_pos [NeZero N] {xi : Fin N → ℝ} (hxi : ∀ i, 0 < xi i) :
    0 < anytimeGapConst xi :=
  anytimeGapConst_def xi ▸ div_pos (by norm_num) (minXiConst_pos hxi)

/-- Nonnegativity of the scaled confidence multiplier $\widetilde{\rho}_i^{(s)}(\delta)$. -/
lemma rhoScaled_nonneg {lMu cMu bTheta bP lam delta : ℝ}
    (hlMu : 0 ≤ lMu) (hcMu : 0 < cMu) (hbTheta : 0 ≤ bTheta) (T s : ℕ) :
    0 ≤ rhoScaled N T s lMu cMu bTheta bP lam delta := by
  rw [rhoScaled_def, confRadiusScaled_def]; positivity

/-- Nonnegativity of the joint scaled UCB bonus $\widetilde{\sigma}^{(s)}(\delta)$ along any
feasible price sequence. -/
lemma totalUcbBonusScaled_nonneg {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i)
    {p : ℕ → (Fin N → ℝ)} (hp : ∀ t, p t ∈ jointPriceSet pMin pMax)
    {lMu cMu bTheta : Fin N → ℝ} (hlMu : ∀ i, 0 ≤ lMu i) (hcMu : ∀ i, 0 < cMu i)
    (hbTheta : ∀ i, 0 ≤ bTheta i) (T s : ℕ) (bP lam delta : ℝ) :
    0 ≤ totalUcbBonusScaled p T s lMu cMu bTheta bP lam delta := by
  rw [totalUcbBonusScaled_def]; refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [ucbBonusScaled_def]
  have hp_nn : 0 ≤ p (s + 1) i :=
    (hpMin i).trans (mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp (hp (s + 1)) i)).1
  exact mul_nonneg (mul_nonneg (rhoScaled_nonneg (hlMu i) (hcMu i) (hbTheta i) T s) hp_nn)
    (invMatNorm_nonneg _ _)

/-- Fixed-point characterization $\boldsymbol{\Gamma}(\mathbf{p}^\star) = \mathbf{p}^\star$ for a
constrained pure Nash equilibrium $\mathbf{p}^\star$ under strong concavity. -/
theorem jointBestResponse_eq_of_isNashEquilibriumOn
    {pMin pMax : Fin N → ℝ} {mu : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    (game : StrongConcaveContractionGame N pMin pMax mu thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue mu thetaTrue) pStar) :
    jointBestResponse game.gamma pStar = pStar := by
  have hpStar_mem : pStar ∈ jointPriceSet pMin pMax := mem_jointPriceSet_iff.mpr hNE.mem
  ext i; rw [jointBestResponse_apply]
  have hbr_star := GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn.mp hNE i
  have hbr_gamma := isBestResponseMap_iff.mp game.gamma_isBestResponse i pStar hpStar_mem
  have hgap := strong_concavity_revenue_gap game hpStar_mem hbr_star.mem
  have hopt : unilateralRevenue mu thetaTrue i pStar (game.gamma i pStar) ≤
      unilateralRevenue mu thetaTrue i pStar (pStar i) :=
    by simpa only [unilateralRevenue_def] using hbr_star.le hbr_gamma.mem
  have hsq := nonpos_of_mul_nonpos_right (by linarith :
    (game.xi i / 2) * (pStar i - game.gamma i pStar) ^ 2 ≤ 0) (half_pos (game.xi_pos i))
  nlinarith [sq_nonneg (pStar i - game.gamma i pStar)]

/-- **Inductive trajectory-to-Nash contraction (`main.tex:831-839`)**: on the
good anytime event $\mathcal{G}$, for every round $t \in [T]$,
$\lVert \mathbf{p}^{(t)} - \mathbf{p}^\star \rVert_2 \le \sqrt{C_2} \sum_{j=0}^{t-1}
L_{\boldsymbol{\Gamma}}^j \sqrt{\sigma^{(t-j-1)}(\delta)} + L_{\boldsymbol{\Gamma}}^{t-1}
\lVert \mathbf{p}^{(0)} - \mathbf{p}^\star \rVert_2$. -/
theorem euclNorm_sub_nash_le_of_goodAnytimeEvent [NeZero N]
    {pMin pMax : Fin N → ℝ} {mu : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    (game : StrongConcaveContractionGame N pMin pMax mu thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue mu thetaTrue) pStar)
    {p : ℕ → (Fin N → ℝ)} (hp : ∀ t, p t ∈ jointPriceSet pMin pMax)
    {lMu cMu bTheta : Fin N → ℝ} {lam delta : ℝ} {T : ℕ}
    (hG : p ∈ goodAnytimeEvent pMin pMax mu thetaTrue game lMu cMu bTheta lam delta T)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    euclNorm (fun i ↦ p t i - pStar i) ≤
      Real.sqrt (anytimeGapConst game.xi) *
        (∑ j ∈ Finset.range t, game.contractionConst ^ j *
          Real.sqrt (totalUcbBonusScaled p T (t - j - 1) lMu cMu bTheta
            (priceNormBound pMax) lam delta)) +
        game.contractionConst ^ (t - 1) * euclNorm (fun i ↦ p 0 i - pStar i) := by
  set C₂ := anytimeGapConst game.xi; set L := game.contractionConst
  set σ : ℕ → ℝ := fun s ↦
    totalUcbBonusScaled p T s lMu cMu bTheta (priceNormBound pMax) lam delta
  have hpStar_mem := mem_jointPriceSet_iff.mpr hNE.mem
  have hfp := jointBestResponse_eq_of_isNashEquilibriumOn game hNE
  have hC₂_nn := (anytimeGapConst_pos game.xi_pos).le; have hL_nn := game.contractionConst_nonneg
  have hone_step : ∀ s ∈ Finset.Icc 1 T, euclNorm (fun i ↦ p s i - pStar i) ≤
      Real.sqrt C₂ * Real.sqrt (σ (s - 1)) + L * euclNorm (fun i ↦ p (s - 1) i - pStar i) := by
    intro s hs
    have hgap : euclNorm (fun i ↦ p s i - game.gamma i (p (s - 1))) ≤
        Real.sqrt C₂ * Real.sqrt (σ (s - 1)) := by
      rw [← Real.sqrt_sq (euclNorm_nonneg _), ← Real.sqrt_mul hC₂_nn]
      exact Real.sqrt_le_sqrt (mem_goodAnytimeEvent_iff.mp hG s hs)
    have hcontr : euclNorm (fun i ↦ game.gamma i (p (s - 1)) - pStar i) ≤
        L * euclNorm (fun i ↦ p (s - 1) i - pStar i) := by
      rw [show (fun i ↦ game.gamma i (p (s - 1)) - pStar i) =
        fun i ↦ jointBestResponse game.gamma (p (s - 1)) i -
          jointBestResponse game.gamma pStar i by ext i; rw [hfp, jointBestResponse_apply]]
      exact game.gamma_contraction (p (s - 1)) (hp (s - 1)) pStar hpStar_mem
    linarith [euclNorm_sub_triangle (p s) (fun i ↦ game.gamma i (p (s - 1))) pStar]
  suffices hmain : ∀ m : ℕ, 1 ≤ m → m ≤ T → euclNorm (fun i ↦ p m i - pStar i) ≤
      Real.sqrt C₂ * (∑ j ∈ Finset.range m, L ^ j * Real.sqrt (σ (m - j - 1))) +
        L ^ (m - 1) * euclNorm (fun i ↦ p 0 i - pStar i) from
    let ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht; hmain t ht1 htT
  intro m; induction m with
  | zero => intro hm1; omega
  | succ k ih =>
    intro _ hkT
    have hstep := hone_step (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hkT⟩)
    simp only [Nat.add_sub_cancel] at hstep ⊢
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, Nat.zero_add,
        Nat.sub_zero, Nat.sub_self] at hstep ⊢
      linarith [mul_le_mul_of_nonneg_right game.contractionConst_lt_one.le
        (euclNorm_nonneg (fun i ↦ p 0 i - pStar i))]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hsum_split : ∑ j ∈ Finset.range (k + 1), L ^ j * Real.sqrt (σ ((k + 1) - j - 1)) =
          Real.sqrt (σ k) + L * ∑ j ∈ Finset.range k, L ^ j * Real.sqrt (σ (k - j - 1)) := by
        rw [Finset.sum_range_succ', pow_zero, one_mul, show k + 1 - 0 - 1 = k by omega, add_comm,
          Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
          rw [show k + 1 - (j + 1) - 1 = k - j - 1 by omega, pow_succ', mul_assoc])
      have hpow_eq : L * L ^ (k - 1) = L ^ k :=
        (pow_succ' L (k - 1)).symm.trans (congrArg (L ^ ·) (Nat.sub_add_cancel hk1))
      exact (hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih hk1 (by omega))
        hL_nn))).trans_eq (by rw [hsum_split, mul_add, ← mul_assoc L (L ^ (k - 1)), hpow_eq]; ring)

/-- **Cumulative squared Nash-distance bound (`main.tex:842-847`)**: on the good anytime event
$\mathcal{G}$,
$\sum_{t=1}^T \lVert \mathbf{p}^{(t)} - \mathbf{p}^\star \rVert_2^2 \le
\frac{2 C_2}{(1 - L_{\boldsymbol{\Gamma}})^2} \sum_{t=0}^{T-1} \sigma^{(t)}(\delta) +
\frac{2 \lVert \mathbf{p}^{(0)} - \mathbf{p}^\star \rVert_2^2}{1 - L_{\boldsymbol{\Gamma}}^2}$. -/
theorem sum_sq_euclNorm_sub_nash_le_of_goodAnytimeEvent [NeZero N]
    {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i)
    {mu : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    (game : StrongConcaveContractionGame N pMin pMax mu thetaTrue) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue mu thetaTrue) pStar)
    {p : ℕ → (Fin N → ℝ)} (hp : ∀ t, p t ∈ jointPriceSet pMin pMax)
    {lMu cMu bTheta : Fin N → ℝ} (hlMu : ∀ i, 0 ≤ lMu i) (hcMu : ∀ i, 0 < cMu i)
    (hbTheta : ∀ i, 0 ≤ bTheta i) {lam delta : ℝ} {T : ℕ}
    (hG : p ∈ goodAnytimeEvent pMin pMax mu thetaTrue game lMu cMu bTheta lam delta T) :
    ∑ t ∈ Finset.Icc 1 T, euclNorm (fun i ↦ p t i - pStar i) ^ 2 ≤
      (2 * anytimeGapConst game.xi / (1 - game.contractionConst) ^ 2) *
        (∑ t ∈ Finset.range T, totalUcbBonusScaled p T t lMu cMu bTheta
          (priceNormBound pMax) lam delta) +
      2 * euclNorm (fun i ↦ p 0 i - pStar i) ^ 2 / (1 - game.contractionConst ^ 2) := by
  set C₂ := anytimeGapConst game.xi; set L := game.contractionConst
  set σ : ℕ → ℝ := fun k ↦ totalUcbBonusScaled p T k lMu cMu bTheta (priceNormBound pMax) lam delta
  have hC₂_nn := (anytimeGapConst_pos game.xi_pos).le; have hL_nn := game.contractionConst_nonneg
  have hL_lt1 := game.contractionConst_lt_one
  have hterm_sq : ∀ t ∈ Finset.Icc 1 T, euclNorm (fun i ↦ p t i - pStar i) ^ 2 ≤
      2 * C₂ * (∑ j ∈ Finset.range t, L ^ j * Real.sqrt (σ (t - j - 1))) ^ 2 +
      2 * euclNorm (fun i ↦ p 0 i - pStar i) ^ 2 * (L ^ 2) ^ (t - 1) := fun t ht ↦ by
    set A := Real.sqrt C₂ * (∑ j ∈ Finset.range t, L ^ j * Real.sqrt (σ (t - j - 1)))
    set B := L ^ (t - 1) * euclNorm (fun i ↦ p 0 i - pStar i)
    have h1 := pow_le_pow_left₀ (euclNorm_nonneg _)
      (euclNorm_sub_nash_le_of_goodAnytimeEvent game hNE hp hG ht) 2
    have h2 : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have hA : A ^ 2 = C₂ * (∑ j ∈ Finset.range t, L ^ j * Real.sqrt (σ (t - j - 1))) ^ 2 := by
      dsimp only [A]; rw [mul_pow, Real.sq_sqrt hC₂_nn]
    have hB : B ^ 2 = euclNorm (fun i ↦ p 0 i - pStar i) ^ 2 * (L ^ 2) ^ (t - 1) := by
      dsimp only [B]; ring
    linarith
  have hsum1 : ∑ t ∈ Finset.Icc 1 T,
      2 * C₂ * (∑ j ∈ Finset.range t, L ^ j * Real.sqrt (σ (t - j - 1))) ^ 2 ≤
      (2 * C₂ / (1 - L) ^ 2) * ∑ t ∈ Finset.range T, σ t := by
    rw [← Finset.mul_sum]
    have hconv := discounted_conv_sq_sum_le (fun k ↦ Real.sqrt (σ k)) hL_nn hL_lt1 T
    rw [Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt
      (totalUcbBonusScaled_nonneg hpMin hp hlMu hcMu hbTheta T k _ _ _)] at hconv
    exact (mul_le_mul_of_nonneg_left hconv (by positivity)).trans_eq (by ring)
  have hsum2 :
      ∑ t ∈ Finset.Icc 1 T, 2 * euclNorm (fun i ↦ p 0 i - pStar i) ^ 2 * (L ^ 2) ^ (t - 1) ≤
      2 * euclNorm (fun i ↦ p 0 i - pStar i) ^ 2 / (1 - L ^ 2) := by
    rw [← Finset.mul_sum]
    have hL2_nn := sq_nonneg L; have hL2_lt1 : L ^ 2 < 1 := pow_lt_one₀ hL_nn hL_lt1 two_ne_zero
    have hgeom : ∑ t ∈ Finset.Icc 1 T, (L ^ 2) ^ (t - 1) ≤ 1 / (1 - L ^ 2) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp_rw [Nat.add_sub_cancel_left]
      rw [geom_sum_eq hL2_lt1.ne, div_le_iff_of_neg (sub_neg.mpr hL2_lt1)]
      have hprod : 1 / (1 - L ^ 2) * (L ^ 2 - 1) = -1 := by
        rw [show L ^ 2 - 1 = -(1 - L ^ 2) by ring, one_div, mul_neg,
          inv_mul_cancel₀ (sub_pos.mpr hL2_lt1).ne']
      linarith [pow_nonneg hL2_nn (Order.succ T - 1)]
    exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
  exact (Finset.sum_le_sum hterm_sq).trans
    (Finset.sum_add_distrib.trans_le (add_le_add hsum1 hsum2))

end StepOneContraction

/-! ### 2. Instantaneous Dynamic Regret Bounds -/

section InstantaneousRegret

variable {N : ℕ}

/-- Nonnegativity of instantaneous dynamic benchmark regret $R_i^{(t)} \ge 0$ at any feasible price
profile $\mathbf{p} \in \mathcal{P}$. -/
theorem instRegret_nonneg
    {pMin pMax : Fin N → ℝ} {mu : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    (game : StrongConcaveContractionGame N pMin pMax mu thetaTrue)
    {i : Fin N} {p : Fin N → ℝ} (hp : p ∈ jointPriceSet pMin pMax) :
    0 ≤ instRegret mu thetaTrue game.gamma i p := by
  rw [instRegret_def]
  have hle := (isBestResponseMap_iff.mp game.gamma_isBestResponse i p hp).le
    (mem_jointPriceSet_iff.mp hp i)
  rw [Function.update_eq_self, ← unilateralRevenue_def] at hle; linarith

/-- **Quadratic Nash-distance bound on instantaneous regret (`main.tex:806-821`)**: when
$\Gamma_i(\mathbf{p}_{-i}) \in (\underline{p}_i, \bar{p}_i)$ is an interior best response,
$R_i^{(t)} \le 2 C_{i,1} (L_{\boldsymbol{\Gamma}}^2 + 1)
\lVert \mathbf{p} - \mathbf{p}^\star \rVert_2^2$. -/
theorem instRegret_le_mul_euclNorm_sub_nash_sq {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    (hpMin : ∀ i, 0 ≤ pMin i) {pStar : Fin N → ℝ}
    (hNE : GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
      (expectedRevenue link.mu B.thetaTrue) pStar)
    {i : Fin N} {p : Fin N → ℝ} (hp : p ∈ jointPriceSet pMin pMax)
    (hint : game.gamma i p ∈ Set.Ioo (pMin i) (pMax i)) :
    instRegret link.mu B.thetaTrue game.gamma i p ≤
      2 * revSecondDerivBound B link pMax i * (game.contractionConst ^ 2 + 1) *
        euclNorm (fun j ↦ p j - pStar j) ^ 2 := by
  have hpStar_mem := mem_jointPriceSet_iff.mpr hNE.mem
  have hfp := jointBestResponse_eq_of_isNashEquilibriumOn game hNE
  obtain ⟨hlo, hhi⟩ := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp i)
  have hsmooth : instRegret link.mu B.thetaTrue game.gamma i p ≤
      revSecondDerivBound B link pMax i * (game.gamma i p - p i) ^ 2 := by
    rw [instRegret_def, show expectedRevenue link.mu B.thetaTrue i p =
      unilateralRevenue link.mu B.thetaTrue i p (p i) by
        rw [unilateralRevenue_def, Function.update_eq_self]]
    exact smoothness_revenue_upper_bound B link hU game hpMin hp hint
      (mem_jointPriceSet_iff.mp hp i)
  have hcoord_le : (game.gamma i p - p i) ^ 2 ≤ euclNorm (fun j ↦ game.gamma j p - p j) ^ 2 := by
    rw [euclNorm_eq_sqrt_sum_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.single_le_sum (f := fun j ↦ (game.gamma j p - p j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsymm : euclNorm (fun j ↦ pStar j - p j) = euclNorm (fun j ↦ p j - pStar j) := by
    rw [euclNorm_eq_sqrt_sum_sq, euclNorm_eq_sqrt_sum_sq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hcontr : euclNorm (fun j ↦ game.gamma j p - pStar j) ≤
      game.contractionConst * euclNorm (fun j ↦ p j - pStar j) := by
    rw [show (fun j ↦ game.gamma j p - pStar j) =
      fun j ↦ jointBestResponse game.gamma p j - jointBestResponse game.gamma pStar j by
        ext j; rw [hfp, jointBestResponse_apply]]
    exact game.gamma_contraction p hp pStar hpStar_mem
  set A := euclNorm (fun j ↦ game.gamma j p - pStar j)
  set D := euclNorm (fun j ↦ p j - pStar j)
  have h1 := pow_le_pow_left₀ (euclNorm_nonneg _) (by
    simpa only [A, D, hsymm] using euclNorm_sub_triangle (fun j ↦ game.gamma j p) pStar p) 2
  have h2 : (A + D) ^ 2 ≤ 2 * A ^ 2 + 2 * D ^ 2 := by nlinarith [sq_nonneg (A - D)]
  have h3 : A ^ 2 ≤ game.contractionConst ^ 2 * D ^ 2 :=
    (pow_le_pow_left₀ (euclNorm_nonneg _) hcontr 2).trans_eq (by ring)
  have h4 : (euclNorm fun j ↦ game.gamma j p - p j) ^ 2 ≤
      2 * (game.contractionConst ^ 2 + 1) * D ^ 2 := by nlinarith
  exact (hsmooth.trans (mul_le_mul_of_nonneg_left (hcoord_le.trans h4)
    (revSecondDerivBound_nonneg B link ((hpMin i).trans (hlo.trans hhi))))).trans_eq (by ring)

/-- **Uniform instantaneous regret bound $R_i^{(t)} \le 2 B_i \bar{p}_i$ (`main.tex:871`)**:
for any feasible price profile $\mathbf{p} \in \mathcal{P}$, instantaneous regret is bounded by
$2 B_i \bar{p}_i$. -/
theorem instRegret_le_two_mul_demandBound_mul_priceBound {U : Fin N → Set ℝ}
    {pMin pMax : Fin N → ℝ} (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    (hpMin : ∀ i, 0 ≤ pMin i) {i : Fin N} {p : Fin N → ℝ} (hp : p ∈ jointPriceSet pMin pMax) :
    instRegret link.mu B.thetaTrue game.gamma i p ≤ 2 * link.demandBound i * pMax i := by
  have hbr := isBestResponseMap_iff.mp game.gamma_isBestResponse i p hp
  have hp_upd : Function.update p i (game.gamma i p) ∈ jointPriceSet pMin pMax := by
    rw [mem_jointPriceSet_iff]; intro j; by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hbr.mem
    · rw [Function.update_of_ne hji]; exact mem_jointPriceSet_iff.mp hp j
  have hu_upd := hU i (innerVec_mem_indexInterval (B.thetaSet_compact i)
    (jointPriceSet_isCompact pMin pMax) (B.thetaTrue_mem i) hp_upd)
  have hu_p := hU i (innerVec_mem_indexInterval (B.thetaSet_compact i)
    (jointPriceSet_isCompact pMin pMax) (B.thetaTrue_mem i) hp)
  obtain ⟨hγ_lo, hγ_hi⟩ := mem_priceSet_iff.mp hbr.mem
  obtain ⟨hp_lo, _⟩ := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp i)
  have hpMax_nn : 0 ≤ pMax i := ((hpMin i).trans hγ_lo).trans hγ_hi
  have hrev_star : unilateralRevenue link.mu B.thetaTrue i p (game.gamma i p) ≤
      link.demandBound i * pMax i := by
    rw [unilateralRevenue_def, expectedRevenue_def, Function.update_self]
    exact (mul_le_mul hγ_hi (link.mu_le_on i _ hu_upd) (link.mu_nonneg_on i _ hu_upd)
      hpMax_nn).trans_eq (by ring)
  have hrev_p : 0 ≤ expectedRevenue link.mu B.thetaTrue i p := by
    rw [expectedRevenue_def]; exact mul_nonneg ((hpMin i).trans hp_lo) (link.mu_nonneg_on i _ hu_p)
  have hB_pMax_nn := mul_nonneg (link.demandBound_pos i).le hpMax_nn
  rw [instRegret_def]; linarith

end InstantaneousRegret

end Papers.arxiv_2511_10718
