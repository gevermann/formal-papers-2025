module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Quanquan Gu, "Variance-Aware
   Feel-Good Thompson Sampling for Contextual Bandits", arXiv:2511.02123 (v1),
   https://arxiv.org/abs/2511.02123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02123.Defs

/-!
# Adapted Conditional Sub-Gaussian MGF Bounds and Squared-Loss CGF Inequality

Formalization of the adapted-multiplier conditional sub-Gaussian MGF bound, conditional zero-mean
and conditional second-moment bounds (Section 3.1, lines 256–257), and the per-step conditional
cumulant generating function bound for centered squared-loss differences (Appendix C.1, Eq. (C.4))
from Xuheng Li and Quanquan Gu,
*Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits* (`arXiv:2511.02123v1`).

## Main declarations

* `Papers.arxiv_2511_02123.aestronglyMeasurable_of_isCondSubgaussianNoise`,
  `Papers.arxiv_2511_02123.integrable_exp_mul_of_abs_le`: ambient measurability and exponential
  integrability for bounded adapted multipliers under `IsCondSubgaussianNoise`.
* `Papers.arxiv_2511_02123.condExp_exp_mul_le_of_isCondSubgaussianNoise`: conditional
  sub-Gaussian MGF bound $\mathbb{E}[\exp(Y \epsilon) \mid \mathcal{G}] \le
  \exp(\sigma^2 Y^2 / 8)$ for any bounded $\mathcal{G}$-measurable multiplier $Y$.
* `Papers.arxiv_2511_02123.condExp_eq_zero_of_isCondSubgaussianNoise`,
  `Papers.arxiv_2511_02123.condExp_sq_le_of_isCondSubgaussianNoise`: conditional zero-mean
  $\mathbb{E}[\epsilon \mid \mathcal{G}] = 0$ and conditional variance bound
  $\mathbb{E}[\epsilon^2 \mid \mathcal{G}] \le \sigma^2 / 4$ deduced from `IsCondSubgaussianNoise`.
* `Papers.arxiv_2511_02123.condExp_exp_neg_scaledLossDiff_le`,
  `log_condExp_exp_neg_scaledLossDiff_le`: Eq. (C.4), proving integrability, a.e. strict
  positivity, and
  $\log \mathbb{E}[\exp(-\eta_s \Delta L_s(f)) \mid \mathcal{G}_s] \le -\frac{\eta_s}{2}
  \mathrm{LS}_s(f)$.

## Source correspondence

* `camera_ready.tex`:
  * Section 3.1 (lines 256–258): `condExp_eq_zero_of_isCondSubgaussianNoise`,
    `condExp_sq_le_of_isCondSubgaussianNoise`.
  * Appendix C.1, Eq. (C.4) (`\label{eq:use_subgaussian}`, lines 688–699):
    `condExp_exp_mul_le_of_isCondSubgaussianNoise`,
    `one_le_condExp_exp_mul_of_isCondSubgaussianNoise`,
    `condExp_exp_neg_scaledLossDiff_le`, `log_condExp_exp_neg_scaledLossDiff_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02123

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-! ### Adapted-Multiplier Conditional Sub-Gaussian MGF Bounds -/

section AdaptedSubgaussian

private lemma measurable_int_floor_real : Measurable (fun x : ℝ ↦ (⌊x⌋ : ℝ)) := by
  intro U _hU
  have heq : (fun x : ℝ ↦ (⌊x⌋ : ℝ)) ⁻¹' U =
      ⋃ k ∈ {k : ℤ | (k : ℝ) ∈ U}, Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
    exact ⟨fun hx ↦ ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
      fun ⟨k, hk, hle, hlt⟩ ↦ by rw [Int.floor_eq_iff.mpr ⟨hle, hlt⟩]; exact hk⟩
  rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ measurableSet_Ico

/-- Any variable satisfying `IsCondSubgaussianNoise` is `AEStronglyMeasurable` with respect to
the ambient measure `P`. -/
theorem aestronglyMeasurable_of_isCondSubgaussianNoise {Ω : Type*}
    {G : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {eps : Ω → ℝ} {sigmaSq : ℝ} (hsub : IsCondSubgaussianNoise G eps sigmaSq P) :
    AEStronglyMeasurable eps P := by
  have hexp : AEStronglyMeasurable (fun ω ↦ Real.exp (1 * eps ω)) P :=
    (hsub 1).1.aestronglyMeasurable
  have hlog : AEStronglyMeasurable (fun ω ↦ Real.log (Real.exp (1 * eps ω))) P :=
    (Real.measurable_log.comp_aemeasurable hexp.aemeasurable).aestronglyMeasurable
  refine hlog.congr (ae_of_all P fun ω ↦ ?_)
  simp [Real.log_exp]

/-- Exponential integrability `Integrable (fun ω ↦ Real.exp (Y ω * eps ω)) P` for any
`G`-measurable multiplier `Y` bounded by `M` when `eps` satisfies `IsCondSubgaussianNoise`. -/
theorem integrable_exp_mul_of_abs_le {Ω : Type*}
    {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hG : G ≤ mΩ) {P : Measure Ω}
    {eps Y : Ω → ℝ} {sigmaSq M : ℝ}
    (hY_meas : StronglyMeasurable[G] Y) (hY_bd : ∀ ω, |Y ω| ≤ M)
    (hsub : IsCondSubgaussianNoise G eps sigmaSq P) :
    Integrable (fun ω ↦ Real.exp (Y ω * eps ω)) P := by
  have heps_meas := aestronglyMeasurable_of_isCondSubgaussianNoise hsub
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (Y ω * eps ω)) P :=
    Real.continuous_exp.comp_aestronglyMeasurable
      (((hY_meas.mono hG).aestronglyMeasurable).mul heps_meas)
  refine ((hsub M).1.add (hsub (-M)).1).mono' hmeas (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  obtain ⟨hlow, hhigh⟩ := abs_le.mp (hY_bd ω)
  rcases le_total 0 (eps ω) with heps | heps
  · have hle : Real.exp (Y ω * eps ω) ≤ Real.exp (M * eps ω) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hhigh heps)
    linarith [Real.exp_pos ((-M) * eps ω)]
  · have hle : Real.exp (Y ω * eps ω) ≤ Real.exp ((-M) * eps ω) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hlow heps)
    linarith [Real.exp_pos (M * eps ω)]

private lemma ae_le_of_forall_setIntegral_le {Ω : Type*}
    {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hG : G ≤ mΩ) {P : Measure Ω}
    {u v : Ω → ℝ} (hu_meas : StronglyMeasurable[G] u) (hv_meas : StronglyMeasurable[G] v)
    (hu_int : Integrable u P) (hv_int : Integrable v P)
    (hset : ∀ E : Set Ω, MeasurableSet[G] E → ∫ ω in E, u ω ∂P ≤ ∫ ω in E, v ω ∂P) :
    u ≤ᵐ[P] v := by
  let E : Set Ω := (fun ω ↦ u ω - v ω) ⁻¹' Set.Ioi 0
  have hE_G : MeasurableSet[G] E := (hu_meas.sub hv_meas).measurable measurableSet_Ioi
  have hE : MeasurableSet E := hG E hE_G
  have hint_le : ∫ ω in E, (u ω - v ω) ∂P ≤ 0 := by
    rw [integral_sub hu_int.integrableOn hv_int.integrableOn]
    linarith [hset E hE_G]
  have hnonneg : 0 ≤ᵐ[P.restrict E] fun ω ↦ u ω - v ω := by
    filter_upwards [ae_restrict_mem hE] with ω hω
    exact le_of_lt hω
  have hint_eq : ∫ ω in E, (u ω - v ω) ∂P = 0 :=
    le_antisymm hint_le (setIntegral_nonneg_of_ae_restrict hnonneg)
  have hae_zero : (fun ω ↦ u ω - v ω) =ᵐ[P.restrict E] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg (hu_int.sub hv_int).integrableOn).mp hint_eq
  have hfalse : ∀ᵐ _ω ∂(P.restrict E), False := by
    filter_upwards [hae_zero, ae_restrict_mem hE] with ω h0 hm
    exact (ne_of_gt hm) h0
  have hPE : P E = 0 := by
    rw [ae_iff] at hfalse
    simpa [Measure.restrict_apply_univ] using hfalse
  rw [Filter.EventuallyLE, ae_iff]
  have heq : {ω | ¬ u ω ≤ v ω} = E := by
    ext ω
    simp [E, sub_pos]
  rwa [heq]

/-- **Adapted-multiplier conditional sub-Gaussian MGF bound**: if `eps` is conditionally
`sigmaSq`-sub-Gaussian given `G ≤ mΩ` (`0 ≤ sigmaSq`) and `Y : Ω → ℝ` is `G`-measurable with
`|Y ω| ≤ M` (`0 ≤ M`), then `exp (Y * eps)` is `P`-integrable and
`P[exp (Y * eps) | G] ≤ exp (sigmaSq * Y ^ 2 / 8)` `P`-a.e. -/
theorem condExp_exp_mul_le_of_isCondSubgaussianNoise {Ω : Type*}
    (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hG : G ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {eps Y : Ω → ℝ} {sigmaSq M : ℝ} (hsigma : 0 ≤ sigmaSq) (hM : 0 ≤ M)
    (hY_meas : StronglyMeasurable[G] Y) (hY_bd : ∀ ω, |Y ω| ≤ M)
    (hsub : IsCondSubgaussianNoise G eps sigmaSq P) :
    Integrable (fun ω ↦ Real.exp (Y ω * eps ω)) P ∧
      ∀ᵐ ω ∂P, (P[fun ω' ↦ Real.exp (Y ω' * eps ω') | G]) ω ≤
        Real.exp (sigmaSq * Y ω ^ 2 / 8) := by
  have hint_Y := integrable_exp_mul_of_abs_le hG hY_meas hY_bd hsub
  refine ⟨hint_Y, ?_⟩
  have hv_eq : (fun ω ↦ Real.exp (sigmaSq / 8 * Y ω ^ 2)) =
      fun ω ↦ Real.exp (sigmaSq * Y ω ^ 2 / 8) := by
    ext ω; congr 1; ring
  have hv_meas : StronglyMeasurable[G] (fun ω ↦ Real.exp (sigmaSq * Y ω ^ 2 / 8)) := by
    rw [← hv_eq]
    exact Real.continuous_exp.comp_stronglyMeasurable ((hY_meas.pow 2).const_mul (sigmaSq / 8))
  have hv_int : Integrable (fun ω ↦ Real.exp (sigmaSq * Y ω ^ 2 / 8)) P := by
    refine (integrable_const (Real.exp (sigmaSq * M ^ 2 / 8))).mono'
      (hv_meas.mono hG).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hsq : Y ω ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hY_bd ω)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hsigma) (by norm_num)
  refine ae_le_of_forall_setIntegral_le hG stronglyMeasurable_condExp hv_meas
    integrable_condExp hv_int fun E hE ↦ ?_
  rw [setIntegral_condExp hG hint_Y hE]
  let S : ℕ → Ω → ℝ := fun n ω ↦ (⌊((n : ℝ) + 1) * Y ω⌋ : ℝ) / ((n : ℝ) + 1)
  have hS_diff : ∀ (n : ℕ) (ω : Ω), |S n ω - Y ω| ≤ 1 / ((n : ℝ) + 1) := by
    intro n ω
    set N : ℝ := (n : ℝ) + 1
    have hN : 0 < N := by positivity
    have h1 : Y ω - 1 / N ≤ S n ω := by
      rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN]
      linarith [Int.lt_floor_add_one (N * Y ω), mul_comm (Y ω) N]
    have h2 : S n ω ≤ Y ω := by
      dsimp only [S]
      rw [div_le_iff₀ hN]
      linarith [Int.floor_le (N * Y ω), mul_comm (Y ω) N]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hS_bd : ∀ (n : ℕ) (ω : Ω), |S n ω| ≤ M + 1 := by
    intro n ω
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have htri : |S n ω| ≤ |S n ω - Y ω| + |Y ω| := by
      simpa using abs_add_le (S n ω - Y ω) (Y ω)
    linarith [hS_diff n ω, hY_bd ω]
  have hS_meas : ∀ n : ℕ, StronglyMeasurable[G] (S n) := by
    intro n
    have hSn_eq : S n = fun ω ↦ ((n : ℝ) + 1)⁻¹ * (⌊((n : ℝ) + 1) * Y ω⌋ : ℝ) := by
      ext ω; simp [S, div_eq_inv_mul]
    rw [hSn_eq]
    exact ((measurable_int_floor_real.comp
      (hY_meas.const_mul ((n : ℝ) + 1)).measurable).stronglyMeasurable).const_mul (((n : ℝ) + 1)⁻¹)
  have hS_tend : ∀ ω : Ω, Filter.Tendsto (fun n ↦ S n ω) Filter.atTop (nhds (Y ω)) := by
    intro ω
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using hS_diff n ω) hinv
  have hstep : ∀ n : ℕ, ∫ ω in E, Real.exp (S n ω * eps ω) ∂P ≤
      ∫ ω in E, Real.exp (sigmaSq * (S n ω) ^ 2 / 8) ∂P := by
    intro n
    set N : ℝ := (n : ℝ) + 1
    have hN : 0 < N := by positivity
    let K : ℕ := Nat.ceil (N * M) + 1
    let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    let Ek : ℤ → Set Ω := fun k ↦ E ∩ (fun ω ↦ N * Y ω) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1)
    have hEk_G : ∀ k : ℤ, MeasurableSet[G] (Ek k) := fun k ↦
      hE.inter ((hY_meas.const_mul N).measurable measurableSet_Ico)
    have hEk_m : ∀ k ∈ I, MeasurableSet (Ek k) := fun k _ ↦ hG _ (hEk_G k)
    have hEk_val : ∀ (k : ℤ), ∀ ω ∈ Ek k, S n ω = (k : ℝ) / N := by
      intro k ω hω
      dsimp only [S]
      rw [show ((n : ℝ) + 1) = N from rfl, Int.floor_eq_iff.mpr hω.2]
    have hdisj : (I : Set ℤ).PairwiseDisjoint Ek := by
      intro k₁ _ k₂ _ hk
      refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hk ?_
      rw [← Int.floor_eq_iff.mpr h1.2, ← Int.floor_eq_iff.mpr h2.2]
    have hunion : (⋃ k ∈ I, Ek k) = E := by
      ext ω
      simp only [Set.mem_iUnion, Ek, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
      refine ⟨fun ⟨_, _, hωE, _⟩ ↦ hωE, fun hωE ↦ ?_⟩
      refine ⟨⌊N * Y ω⌋, ?_, hωE, Int.floor_le _, Int.lt_floor_add_one _⟩
      rw [Finset.mem_Icc]
      obtain ⟨hy1, hy2⟩ := abs_le.mp (hY_bd ω)
      have hceil : N * M ≤ (Nat.ceil (N * M) : ℝ) := Nat.le_ceil _
      have hlow_r : ((-(K : ℤ) : ℤ) : ℝ) < (⌊N * Y ω⌋ : ℝ) := by
        have hK_eq : ((-(K : ℤ) : ℤ) : ℝ) = -(Nat.ceil (N * M) : ℝ) - 1 := by
          push_cast [K]; ring
        rw [hK_eq]
        have hmul_low : -(N * M) ≤ N * Y ω := by nlinarith
        linarith [Int.lt_floor_add_one (N * Y ω)]
      have hhigh_r : (⌊N * Y ω⌋ : ℝ) ≤ ((K : ℤ) : ℝ) := by
        have hK_eq : ((K : ℤ) : ℝ) = (Nat.ceil (N * M) : ℝ) + 1 := by push_cast [K]; ring
        rw [hK_eq]
        have hmul_high : N * Y ω ≤ N * M := mul_le_mul_of_nonneg_left hy2 hN.le
        linarith [Int.floor_le (N * Y ω)]
      exact ⟨(Int.cast_lt.mp hlow_r).le, Int.cast_le.mp hhigh_r⟩
    have hint_lhs_n : Integrable (fun ω ↦ Real.exp (S n ω * eps ω)) P :=
      integrable_exp_mul_of_abs_le hG (hS_meas n) (hS_bd n) hsub
    have hint_rhs_n : Integrable (fun ω ↦ Real.exp (sigmaSq * (S n ω) ^ 2 / 8)) P := by
      have hmeas_n : StronglyMeasurable[G] (fun ω ↦ Real.exp (sigmaSq * (S n ω) ^ 2 / 8)) := by
        have heq_n : (fun ω ↦ Real.exp (sigmaSq * (S n ω) ^ 2 / 8)) =
            fun ω ↦ Real.exp (sigmaSq / 8 * (S n ω) ^ 2) := by ext ω; congr 1; ring
        rw [heq_n]
        exact Real.continuous_exp.comp_stronglyMeasurable
          (((hS_meas n).pow 2).const_mul (sigmaSq / 8))
      refine (integrable_const (Real.exp (sigmaSq * (M + 1) ^ 2 / 8))).mono'
        (hmeas_n.mono hG).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      have hsq : (S n ω) ^ 2 ≤ (M + 1) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (add_nonneg hM zero_le_one)]; exact hS_bd n ω)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hsigma) (by norm_num)
    rw [← hunion, integral_biUnion_finset I hEk_m hdisj (fun _ _ ↦ hint_lhs_n.integrableOn),
      integral_biUnion_finset I hEk_m hdisj (fun _ _ ↦ hint_rhs_n.integrableOn)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    set lam : ℝ := (k : ℝ) / N
    have hlhs_k : ∫ ω in Ek k, Real.exp (S n ω * eps ω) ∂P =
        ∫ ω in Ek k, Real.exp (lam * eps ω) ∂P :=
      setIntegral_congr_fun (hG _ (hEk_G k)) fun ω hω ↦ by rw [hEk_val k ω hω]
    have hrhs_k : ∫ ω in Ek k, Real.exp (sigmaSq * (S n ω) ^ 2 / 8) ∂P =
        ∫ ω in Ek k, Real.exp (sigmaSq * lam ^ 2 / 8) ∂P :=
      setIntegral_congr_fun (hG _ (hEk_G k)) fun ω hω ↦ by rw [hEk_val k ω hω]
    rw [hlhs_k, hrhs_k, ← setIntegral_condExp hG (hsub lam).1 (hEk_G k)]
    exact integral_mono_ae integrable_condExp.integrableOn (integrable_const _).integrableOn
      (ae_restrict_of_ae (hsub lam).2)
  have htend_lhs : Filter.Tendsto (fun n ↦ ∫ ω in E, Real.exp (S n ω * eps ω) ∂P)
      Filter.atTop (nhds (∫ ω in E, Real.exp (Y ω * eps ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ Real.exp ((M + 1) * eps ω) + Real.exp (-(M + 1) * eps ω)) ?_ ?_ ?_ ?_
    · intro n
      exact (integrable_exp_mul_of_abs_le hG (hS_meas n) (hS_bd n)
        hsub).aestronglyMeasurable.restrict
    · exact ((hsub (M + 1)).1.add (hsub (-(M + 1))).1).integrableOn
    · intro n
      refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      obtain ⟨hlow, hhigh⟩ := abs_le.mp (hS_bd n ω)
      rcases le_total 0 (eps ω) with heps | heps
      · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hhigh heps),
          Real.exp_pos (-(M + 1) * eps ω)]
      · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hlow heps),
          Real.exp_pos ((M + 1) * eps ω)]
    · refine ae_of_all _ fun ω ↦ ?_
      exact Real.continuous_exp.continuousAt.tendsto.comp ((hS_tend ω).mul_const (eps ω))
  have htend_rhs : Filter.Tendsto (fun n ↦ ∫ ω in E, Real.exp (sigmaSq * (S n ω) ^ 2 / 8) ∂P)
      Filter.atTop (nhds (∫ ω in E, Real.exp (sigmaSq * Y ω ^ 2 / 8) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ Real.exp (sigmaSq * (M + 1) ^ 2 / 8)) ?_ (integrable_const _) ?_ ?_
    · intro n
      have heq_n : (fun ω ↦ Real.exp (sigmaSq * (S n ω) ^ 2 / 8)) =
          fun ω ↦ Real.exp (sigmaSq / 8 * (S n ω) ^ 2) := by ext ω; congr 1; ring
      rw [heq_n]
      exact ((Real.continuous_exp.comp_stronglyMeasurable
        (((hS_meas n).pow 2).const_mul (sigmaSq / 8))).mono hG).aestronglyMeasurable.restrict
    · intro n
      refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      have hsq : (S n ω) ^ 2 ≤ (M + 1) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (add_nonneg hM zero_le_one)]; exact hS_bd n ω)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hsigma) (by norm_num)
    · refine ae_of_all _ fun ω ↦ ?_
      have hcont : Continuous (fun z : ℝ ↦ Real.exp (sigmaSq * z ^ 2 / 8)) := by fun_prop
      exact hcont.continuousAt.tendsto.comp (hS_tend ω)
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hstep)

private lemma condExp_nonpos_of_isCondSubgaussianNoise {Ω : Type*}
    (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hG : G ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {eps : Ω → ℝ} {sigmaSq : ℝ}
    (hint_eps : Integrable eps P) (hsub : IsCondSubgaussianNoise G eps sigmaSq P) :
    P[eps | G] ≤ᵐ[P] 0 := by
  refine ae_le_of_forall_setIntegral_le hG stronglyMeasurable_condExp stronglyMeasurable_const
    integrable_condExp (integrable_const 0) fun E hE ↦ ?_
  rw [setIntegral_condExp hG hint_eps hE]
  simp only [Pi.zero_apply, integral_zero]
  have hlam : ∀ lam : ℝ, 0 < lam →
      ∫ ω in E, eps ω ∂P ≤ P.real E * ((Real.exp (sigmaSq * lam ^ 2 / 8) - 1) / lam) := by
    intro lam hlam
    have h1 : ∫ ω in E, (1 + lam * eps ω) ∂P ≤ ∫ ω in E, Real.exp (lam * eps ω) ∂P :=
      integral_mono ((integrable_const 1).add (hint_eps.const_mul lam)).integrableOn
        (hsub lam).1.integrableOn fun ω ↦ by linarith [Real.add_one_le_exp (lam * eps ω)]
    have h2 : ∫ ω in E, Real.exp (lam * eps ω) ∂P ≤
        ∫ _ω in E, Real.exp (sigmaSq * lam ^ 2 / 8) ∂P := by
      rw [← setIntegral_condExp hG (hsub lam).1 hE]
      exact integral_mono_ae integrable_condExp.integrableOn (integrable_const _).integrableOn
        (ae_restrict_of_ae (hsub lam).2)
    have hlhs : ∫ ω in E, (1 + lam * eps ω) ∂P = P.real E + lam * ∫ ω in E, eps ω ∂P := by
      rw [integral_add (integrable_const 1).integrableOn (hint_eps.const_mul lam).integrableOn,
        setIntegral_const, smul_eq_mul, mul_one, integral_const_mul]
    have hrhs : ∫ _ω in E, Real.exp (sigmaSq * lam ^ 2 / 8) ∂P =
        P.real E * Real.exp (sigmaSq * lam ^ 2 / 8) := by
      rw [setIntegral_const, smul_eq_mul]
    have hdiv : ∫ ω in E, eps ω ∂P ≤
        (P.real E * (Real.exp (sigmaSq * lam ^ 2 / 8) - 1)) / lam := by
      rw [le_div_iff₀ hlam]
      linarith
    exact hdiv.trans_eq (mul_div_assoc _ _ _)
  have htend : Filter.Tendsto
      (fun lam : ℝ ↦ P.real E * ((Real.exp (sigmaSq * lam ^ 2 / 8) - 1) / lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hderiv : HasDerivAt (fun lam : ℝ ↦ Real.exp (sigmaSq / 8 * lam ^ 2)) 0 0 := by
      refine ((Real.hasDerivAt_exp (sigmaSq / 8 * (0 : ℝ) ^ 2)).comp (0 : ℝ)
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (sigmaSq / 8))).congr_deriv ?_
      norm_num
    have hslope := hderiv.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) fun _ hx ↦ ne_of_gt hx)
    simp only [sq, mul_zero, zero_add, Real.exp_zero, smul_eq_mul] at hslope
    have hmul := (hslope.const_mul (P.real E)).congr' (Filter.Eventually.of_forall fun lam ↦ by
      change P.real E * (lam⁻¹ * (Real.exp (sigmaSq / 8 * (lam * lam)) - 1)) =
        P.real E * ((Real.exp (sigmaSq * lam ^ 2 / 8) - 1) / lam)
      have h_arg : sigmaSq / 8 * (lam * lam) = sigmaSq * lam ^ 2 / 8 := by ring
      rw [h_arg, div_eq_mul_inv]
      ring)
    simpa using hmul
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Filter.Eventually.mp self_mem_nhdsWithin (Filter.Eventually.of_forall hlam))

/-- Conditional zero-mean property deduced from conditional sub-Gaussianity:
any conditionally sub-Gaussian noise variable `eps` is `P`-integrable and satisfies
`P[eps | G] = 0` `P`-a.e. -/
theorem condExp_eq_zero_of_isCondSubgaussianNoise {Ω : Type*}
    (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hG : G ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {eps : Ω → ℝ} {sigmaSq : ℝ}
    (hsub : IsCondSubgaussianNoise G eps sigmaSq P) :
    Integrable eps P ∧ P[eps | G] =ᵐ[P] 0 := by
  have hint_eps : Integrable eps P := by
    refine ((hsub 1).1.add (hsub (-1)).1).mono'
      (aestronglyMeasurable_of_isCondSubgaussianNoise hsub) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    rcases le_total 0 (eps ω) with heps | heps
    · rw [abs_of_nonneg heps]
      linarith [Real.add_one_le_exp (1 * eps ω), Real.exp_pos ((-1) * eps ω)]
    · rw [abs_of_nonpos heps]
      linarith [Real.add_one_le_exp ((-1) * eps ω), Real.exp_pos (1 * eps ω)]
  refine ⟨hint_eps, ?_⟩
  have hle := condExp_nonpos_of_isCondSubgaussianNoise G hG hint_eps hsub
  have hsub_neg : IsCondSubgaussianNoise G (-eps) sigmaSq P := by
    intro lam
    refine ⟨?_, ?_⟩
    · exact (hsub (-lam)).1.congr (ae_of_all P fun ω ↦ by simp)
    · have heq : (fun ω' ↦ Real.exp (lam * (-eps) ω')) =
          fun ω' ↦ Real.exp ((-lam) * eps ω') := by
        ext ω'; simp
      rw [heq]
      filter_upwards [(hsub (-lam)).2] with ω hω
      simpa [neg_sq] using hω
  have hle_neg := condExp_nonpos_of_isCondSubgaussianNoise G hG hint_eps.neg hsub_neg
  have hneg_eq : P[-eps | G] =ᵐ[P] -P[eps | G] := condExp_neg eps G
  filter_upwards [hle, hle_neg, hneg_eq] with ω h1 h2 h3
  simp only [Pi.zero_apply, Pi.neg_apply] at h1 h2 h3 ⊢
  linarith

/-- Conditional Jensen lower bound for adapted multipliers: under `IsCondSubgaussianNoise`,
for any bounded `G`-measurable `Y`, `1 ≤ P[exp (Y * eps) | G]` `P`-a.e. -/
theorem one_le_condExp_exp_mul_of_isCondSubgaussianNoise {Ω : Type*}
    (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hG : G ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {eps Y : Ω → ℝ} {sigmaSq M : ℝ}
    (hY_meas : StronglyMeasurable[G] Y) (hY_bd : ∀ ω, |Y ω| ≤ M)
    (hsub : IsCondSubgaussianNoise G eps sigmaSq P) :
    ∀ᵐ ω ∂P, 1 ≤ (P[fun ω' ↦ Real.exp (Y ω' * eps ω') | G]) ω := by
  obtain ⟨hint_eps, hcond_zero⟩ := condExp_eq_zero_of_isCondSubgaussianNoise G hG hsub
  have hint_Yeps : Integrable (fun ω ↦ Y ω * eps ω) P := by
    refine (hint_eps.norm.const_mul M).mono'
      (((hY_meas.mono hG).aestronglyMeasurable).mul hint_eps.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hY_bd ω) (abs_nonneg _)
  have hint_exp := integrable_exp_mul_of_abs_le hG hY_meas hY_bd hsub
  have hmono : P[fun ω' ↦ 1 + Y ω' * eps ω' | G] ≤ᵐ[P]
      P[fun ω' ↦ Real.exp (Y ω' * eps ω') | G] :=
    condExp_mono ((integrable_const (1 : ℝ)).add hint_Yeps) hint_exp
      (ae_of_all P fun ω ↦ by linarith [Real.add_one_le_exp (Y ω * eps ω)])
  have hadd : P[fun ω' ↦ 1 + Y ω' * eps ω' | G] =ᵐ[P]
      P[fun _ : Ω ↦ (1 : ℝ) | G] + P[fun ω' ↦ Y ω' * eps ω' | G] :=
    condExp_add (integrable_const (1 : ℝ)) hint_Yeps G
  have hmul := condExp_mul_of_stronglyMeasurable_left (m := G) hY_meas hint_Yeps hint_eps
  have hconst : P[fun _ : Ω ↦ (1 : ℝ) | G] = fun _ ↦ 1 := condExp_const hG (1 : ℝ)
  filter_upwards [hmono, hadd, hmul, hcond_zero] with ω hmo had hmu hz
  rw [hconst, Pi.add_apply] at had
  rw [Pi.zero_apply] at hz
  change P[fun ω' ↦ Y ω' * eps ω' | G] ω = Y ω * P[eps | G] ω at hmu
  linarith [hmu, mul_eq_zero_of_right (Y ω) hz]

private lemma sq_le_exp_add_exp_neg_sub_two' (u : ℝ) :
    u ^ 2 ≤ Real.exp u + Real.exp (-u) - 2 := by
  suffices h : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ Real.exp x + Real.exp (-x) - 2 by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · have hm := h (-u) (neg_nonneg.mpr hu)
      simp only [neg_sq, neg_neg] at hm
      linarith
  intro x hx
  let g₁ : ℝ → ℝ := fun y ↦ Real.exp y - Real.exp (-y) - 2 * y
  have hg₁_d : ∀ s : ℝ, HasDerivAt g₁ (Real.exp s + Real.exp (-s) - 2) s := fun s ↦
    (((Real.hasDerivAt_exp s).sub ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))).sub
      (by simpa using (hasDerivAt_id s).const_mul (2 : ℝ))).congr_deriv (by ring)
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ g₁ t := fun t ht ↦ by
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun s _ ↦ (hg₁_d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg₁_d s).hasDerivWithinAt) fun s _ ↦ by
        have hmul : Real.exp s * Real.exp (-s) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith [sq_nonneg (Real.exp s - 1), Real.exp_pos s, Real.exp_pos (-s)]
    have h0 := hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    have hg0 : g₁ 0 = 0 := by simp [g₁]
    linarith
  let g₂ : ℝ → ℝ := fun y ↦ Real.exp y + Real.exp (-y) - 2 - y ^ 2
  have hg₂_d : ∀ s : ℝ, HasDerivAt g₂ (g₁ s) s := fun s ↦
    ((((Real.hasDerivAt_exp s).add ((Real.hasDerivAt_exp (-s)).comp s
      (hasDerivAt_neg s))).sub_const 2).sub (by simpa using hasDerivAt_pow 2 s)).congr_deriv
      (by dsimp only [g₁]; ring)
  have hm2 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
    (fun s _ ↦ (hg₂_d s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg₂_d s).hasDerivWithinAt) fun s hs ↦
      h1 s (by rw [interior_Icc] at hs; exact hs.1.le)
  have h02 := hm2 (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  have hg20 : g₂ 0 = 0 := by dsimp only [g₂]; norm_num
  dsimp only [g₂] at h02
  linarith

/-- Conditional second-moment bound deduced from conditional sub-Gaussianity:
$\mathbb{E}[\epsilon^2 \mid \mathcal{G}] \le \sigma^2 / 4$ `P`-a.e. -/
theorem condExp_sq_le_of_isCondSubgaussianNoise {Ω : Type*}
    (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hG : G ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {eps : Ω → ℝ} {sigmaSq : ℝ}
    (hsub : IsCondSubgaussianNoise G eps sigmaSq P) :
    (P[fun ω ↦ eps ω ^ 2 | G]) ≤ᵐ[P] fun _ ↦ sigmaSq / 4 := by
  have hint_sq := (integral_sq_le_of_isCondSubgaussianNoise G hG
    (aestronglyMeasurable_of_isCondSubgaussianNoise hsub) hsub).1
  refine ae_le_of_forall_setIntegral_le hG stronglyMeasurable_condExp stronglyMeasurable_const
    integrable_condExp (integrable_const _) fun E hE ↦ ?_
  rw [setIntegral_condExp hG hint_sq hE, setIntegral_const, smul_eq_mul]
  have hlam : ∀ lam : ℝ, 0 < lam →
      ∫ ω in E, eps ω ^ 2 ∂P ≤
        P.real E * (2 * ((Real.exp (sigmaSq * lam ^ 2 / 8) - 1) / lam ^ 2)) := by
    intro lam hlam
    have hint_rhs : IntegrableOn
        (fun ω ↦ Real.exp (lam * eps ω) + (Real.exp ((-lam) * eps ω) - 2)) E P :=
      ((hsub lam).1.add ((hsub (-lam)).1.sub (integrable_const 2))).integrableOn
    have hmono : ∫ ω in E, lam ^ 2 * eps ω ^ 2 ∂P ≤
        ∫ ω in E, (Real.exp (lam * eps ω) + (Real.exp ((-lam) * eps ω) - 2)) ∂P :=
      integral_mono (hint_sq.const_mul (lam ^ 2)).integrableOn hint_rhs fun ω ↦ by
        have h := sq_le_exp_add_exp_neg_sub_two' (lam * eps ω)
        rw [mul_pow, show -(lam * eps ω) = (-lam) * eps ω by ring] at h
        linarith
    have hrhs_eq : ∫ ω in E, (Real.exp (lam * eps ω) + (Real.exp ((-lam) * eps ω) - 2)) ∂P =
        (∫ ω in E, Real.exp (lam * eps ω) ∂P) +
          (∫ ω in E, Real.exp ((-lam) * eps ω) ∂P) - 2 * P.real E := by
      have hadd := integral_add ((hsub lam).1.integrableOn (s := E))
        (((hsub (-lam)).1.sub (integrable_const 2)).integrableOn (s := E))
      have hsub2 := integral_sub ((hsub (-lam)).1.integrableOn (s := E))
        ((integrable_const (2 : ℝ)).integrableOn (s := E))
      simp only [Pi.sub_apply] at hadd
      rw [hadd, hsub2, setIntegral_const, smul_eq_mul]
      ring
    have hb1 : ∫ ω in E, Real.exp (lam * eps ω) ∂P ≤
        P.real E * Real.exp (sigmaSq * lam ^ 2 / 8) := by
      rw [← setIntegral_condExp hG (hsub lam).1 hE, ← smul_eq_mul, ← setIntegral_const]
      exact integral_mono_ae integrable_condExp.integrableOn (integrable_const _).integrableOn
        (ae_restrict_of_ae (hsub lam).2)
    have hb2 : ∫ ω in E, Real.exp ((-lam) * eps ω) ∂P ≤
        P.real E * Real.exp (sigmaSq * lam ^ 2 / 8) := by
      rw [← setIntegral_condExp hG (hsub (-lam)).1 hE, ← smul_eq_mul, ← setIntegral_const]
      exact integral_mono_ae integrable_condExp.integrableOn (integrable_const _).integrableOn
        (ae_restrict_of_ae <| by
          filter_upwards [(hsub (-lam)).2] with ω hω; simpa [neg_sq] using hω)
    rw [integral_const_mul, hrhs_eq] at hmono
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    have hdiv : ∫ ω in E, eps ω ^ 2 ∂P ≤
        (2 * P.real E * (Real.exp (sigmaSq * lam ^ 2 / 8) - 1)) / lam ^ 2 := by
      rw [le_div_iff₀ hlam2]
      linarith
    exact hdiv.trans_eq (by ring)
  have htend : Filter.Tendsto
      (fun lam : ℝ ↦ P.real E * (2 * ((Real.exp (sigmaSq * lam ^ 2 / 8) - 1) / lam ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P.real E * (sigmaSq / 4))) := by
    have hderiv0 : HasDerivAt (fun u : ℝ ↦ Real.exp (sigmaSq / 8 * u)) (sigmaSq / 8) 0 :=
      ((Real.hasDerivAt_exp (sigmaSq / 8 * 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul (sigmaSq / 8))).congr_deriv (by simp)
    have hcomp : Filter.Tendsto (fun lam : ℝ ↦ lam ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun lam : ℝ ↦ lam ^ 2) := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
        exact pow_ne_zero 2 hlam.ne'
    have hslope := hderiv0.tendsto_slope_zero.comp hcomp
    simp only [mul_zero, Real.exp_zero, smul_eq_mul] at hslope
    have hmul := (hslope.const_mul (2 * P.real E)).congr' (Filter.Eventually.of_forall fun lam ↦ by
      simp only [Function.comp_def, zero_add]
      change (2 * P.real E) * ((lam ^ 2)⁻¹ * (Real.exp (sigmaSq / 8 * lam ^ 2) - 1)) =
        P.real E * (2 * ((Real.exp (sigmaSq * lam ^ 2 / 8) - 1) / lam ^ 2))
      have h_arg : sigmaSq / 8 * lam ^ 2 = sigmaSq * lam ^ 2 / 8 := by ring
      rw [h_arg, div_eq_mul_inv]
      ring)
    rwa [show (2 * P.real E) * (sigmaSq / 8) = P.real E * (sigmaSq / 4) by ring] at hmul
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Filter.Eventually.mp self_mem_nhdsWithin (Filter.Eventually.of_forall hlam))

end AdaptedSubgaussian

/-! ### Conditional CGF Bound for Scaled Squared-Loss Differences (Appendix C.1, Eq. (C.4)) -/

section LossDiffCGF

variable {𝒳 𝒜 Ω : Type*}

/-- **Conditional MGF bounds for scaled squared-loss differences**:
for a `[0, 1]`-bounded reward class `ℱ`, `f_star, f : ℱ`, `0 < alpha`, `0 ≤ sigma s`, and
conditionally `sigma s ^ 2`-sub-Gaussian noise `eps` (`r ω = f_star (x ω, a ω) + eps ω`), the
exponential of `-invVarWeight alpha sigma s * sqLossDiff ...` is `P`-integrable and its
conditional expectation given `G` lies `P`-a.e. between `exp (-η_s * LS_s(f))` and
`exp (-(η_s / 2) * LS_s(f))`. -/
theorem condExp_exp_neg_scaledLossDiff_le (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (hG : G ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star f : ℱ)
    {alpha : ℝ} (halpha : 0 < alpha) {sigma : ℕ → ℝ} (s : ℕ) (hsigma : 0 ≤ sigma s)
    (x : Ω → 𝒳) (a : Ω → 𝒜) (r eps : Ω → ℝ)
    (hr : ∀ ω, r ω = f_star.1 (x ω, a ω) + eps ω)
    (hf_G : ∀ g : ℱ, StronglyMeasurable[G] (fun ω ↦ g.1 (x ω, a ω)))
    (hsub : IsCondSubgaussianNoise G eps (sigma s ^ 2) P) :
    Integrable (fun ω ↦ Real.exp (-(invVarWeight alpha sigma s *
      sqLossDiff f.1 f_star.1 (x ω) (a ω) (r ω)))) P ∧
    (∀ᵐ ω ∂P, Real.exp (-invVarWeight alpha sigma s *
      leastSqErr f.1 f_star.1 (x ω) (a ω)) ≤
        (P[fun ω' ↦ Real.exp (-(invVarWeight alpha sigma s *
          sqLossDiff f.1 f_star.1 (x ω') (a ω') (r ω'))) | G]) ω) ∧
    (∀ᵐ ω ∂P, (P[fun ω' ↦ Real.exp (-(invVarWeight alpha sigma s *
      sqLossDiff f.1 f_star.1 (x ω') (a ω') (r ω'))) | G]) ω ≤
        Real.exp (-(invVarWeight alpha sigma s / 2) *
          leastSqErr f.1 f_star.1 (x ω) (a ω))) := by
  set η : ℝ := invVarWeight alpha sigma s
  have hreg_pos : 0 < regStd alpha sigma s := regStd_pos halpha sigma s
  have hη_pos : 0 < η := by
    change 0 < ((regStd alpha sigma s) ^ 2)⁻¹
    positivity
  let Δ : Ω → ℝ := fun ω ↦ f.1 (x ω, a ω) - f_star.1 (x ω, a ω)
  let Y : Ω → ℝ := fun ω ↦ 2 * η * Δ ω
  let A : Ω → ℝ := fun ω ↦ Real.exp (-η * leastSqErr f.1 f_star.1 (x ω) (a ω))
  have hΔ_meas : StronglyMeasurable[G] Δ := (hf_G f).sub (hf_G f_star)
  have hY_meas : StronglyMeasurable[G] Y := hΔ_meas.const_mul (2 * η)
  have hY_bd : ∀ ω, |Y ω| ≤ 2 * η := fun ω ↦ by
    dsimp only [Y]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * η)]
    exact mul_le_of_le_one_right (by positivity) (abs_sub_le_one_of_mem hℱ f.2 f_star.2 _)
  have hA_meas : StronglyMeasurable[G] A := by
    have hA_eq : A = fun ω ↦ Real.exp (-η * (Δ ω) ^ 2) := by
      ext ω; simp only [A, leastSqErr_def, Δ]
    rw [hA_eq]
    exact Real.continuous_exp.comp_stronglyMeasurable ((hΔ_meas.pow 2).const_mul (-η))
  have hA_le_one : ∀ ω, A ω ≤ 1 := fun ω ↦ by
    dsimp only [A]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη_pos.le) (leastSqErr_nonneg _ _ _ _))
  have hdecomp : (fun ω ↦ Real.exp (-(η * sqLossDiff f.1 f_star.1 (x ω) (a ω) (r ω)))) =
      fun ω ↦ A ω * Real.exp (Y ω * eps ω) := by
    ext ω
    rw [hr ω, sqLossDiff_add_noise]
    dsimp only [A, Y, Δ]
    rw [← Real.exp_add]
    congr 1
    ring
  obtain ⟨hint_Yeps, hcond_le⟩ := condExp_exp_mul_le_of_isCondSubgaussianNoise G hG
    (sq_nonneg _) (by positivity : 0 ≤ 2 * η) hY_meas hY_bd hsub
  have hint_F : Integrable
      (fun ω ↦ Real.exp (-(η * sqLossDiff f.1 f_star.1 (x ω) (a ω) (r ω)))) P := by
    rw [hdecomp]
    refine hint_Yeps.mono'
      (((hA_meas.mono hG).aestronglyMeasurable).mul hint_Yeps.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hA_le_one ω)
  have hcond_mul : P[fun ω' ↦ Real.exp (-(η * sqLossDiff f.1 f_star.1 (x ω') (a ω') (r ω'))) | G]
      =ᵐ[P] fun ω ↦ A ω * (P[fun ω' ↦ Real.exp (Y ω' * eps ω') | G]) ω := by
    rw [hdecomp]
    refine condExp_mul_of_stronglyMeasurable_left (m := G) hA_meas ?_ hint_Yeps
    change Integrable (fun ω ↦ A ω * Real.exp (Y ω * eps ω)) P
    rwa [← hdecomp]
  have hcond_one := one_le_condExp_exp_mul_of_isCondSubgaussianNoise G hG hY_meas hY_bd hsub
  have hsigma_eta : sigma s ^ 2 * η ≤ 1 := by
    change sigma s ^ 2 * ((regStd alpha sigma s) ^ 2)⁻¹ ≤ 1
    have hsq_le : sigma s ^ 2 ≤ regStd alpha sigma s ^ 2 :=
      pow_le_pow_left₀ hsigma (sigma_le_regStd alpha sigma s) 2
    exact (mul_le_mul_of_nonneg_right hsq_le (inv_nonneg.mpr (sq_nonneg _))).trans_eq
      (mul_inv_cancel₀ (pow_ne_zero 2 hreg_pos.ne'))
  refine ⟨hint_F, ?_, ?_⟩
  · filter_upwards [hcond_mul, hcond_one] with ω hcm h1
    rw [hcm]
    exact le_mul_of_one_le_right (Real.exp_pos _).le h1
  · filter_upwards [hcond_mul, hcond_le] with ω hcm hle
    rw [hcm]
    calc A ω * (P[fun ω' ↦ Real.exp (Y ω' * eps ω') | G]) ω
        ≤ A ω * Real.exp (sigma s ^ 2 * Y ω ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = Real.exp (-η * leastSqErr f.1 f_star.1 (x ω) (a ω) +
            (sigma s ^ 2 * η) * ((η / 2) * leastSqErr f.1 f_star.1 (x ω) (a ω))) := by
          simp only [A, Y, Δ, leastSqErr_def, ← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-(η / 2) * leastSqErr f.1 f_star.1 (x ω) (a ω)) := by
          refine Real.exp_le_exp.mpr ?_
          have hls_nonneg : 0 ≤ (η / 2) * leastSqErr f.1 f_star.1 (x ω) (a ω) :=
            mul_nonneg (by positivity) (leastSqErr_nonneg _ _ _ _)
          have hm := mul_le_of_le_one_left hls_nonneg hsigma_eta
          linarith

/-- **Logarithmic conditional CGF bound for scaled squared-loss differences**:
`P`-a.e. strict positivity of the conditional MGF and the conditional CGF bound
`log P[exp (-η_s * sqLossDiff) | G] ≤ -(η_s / 2) * leastSqErr`. -/
theorem log_condExp_exp_neg_scaledLossDiff_le (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (hG : G ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star f : ℱ)
    {alpha : ℝ} (halpha : 0 < alpha) {sigma : ℕ → ℝ} (s : ℕ) (hsigma : 0 ≤ sigma s)
    (x : Ω → 𝒳) (a : Ω → 𝒜) (r eps : Ω → ℝ)
    (hr : ∀ ω, r ω = f_star.1 (x ω, a ω) + eps ω)
    (hf_G : ∀ g : ℱ, StronglyMeasurable[G] (fun ω ↦ g.1 (x ω, a ω)))
    (hsub : IsCondSubgaussianNoise G eps (sigma s ^ 2) P) :
    (∀ᵐ ω ∂P, 0 < (P[fun ω' ↦ Real.exp (-(invVarWeight alpha sigma s *
      sqLossDiff f.1 f_star.1 (x ω') (a ω') (r ω'))) | G]) ω) ∧
    (∀ᵐ ω ∂P, Real.log ((P[fun ω' ↦ Real.exp (-(invVarWeight alpha sigma s *
      sqLossDiff f.1 f_star.1 (x ω') (a ω') (r ω'))) | G]) ω) ≤
        -(invVarWeight alpha sigma s / 2) * leastSqErr f.1 f_star.1 (x ω) (a ω)) := by
  obtain ⟨_, hlow, hhigh⟩ := condExp_exp_neg_scaledLossDiff_le G hG hℱ f_star f halpha s hsigma
    x a r eps hr hf_G hsub
  have hpos : ∀ᵐ ω ∂P, 0 < (P[fun ω' ↦ Real.exp (-(invVarWeight alpha sigma s *
      sqLossDiff f.1 f_star.1 (x ω') (a ω') (r ω'))) | G]) ω := by
    filter_upwards [hlow] with ω hω
    exact lt_of_lt_of_le (Real.exp_pos _) hω
  refine ⟨hpos, ?_⟩
  filter_upwards [hpos, hhigh] with ω hp hh
  exact (Real.log_le_log hp hh).trans_eq (Real.log_exp _)

end LossDiffCGF

end Papers.arxiv_2511_02123
