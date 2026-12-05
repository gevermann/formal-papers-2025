module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.SPDESolution

/-!
# Moment Estimates and Synchronous Nonlinear-to-OU Coupling

Proves `integrable_and_integral_le_of_ae_tendsto`, `integral_norm_add_sq_of_indepFun`, Lie–Trotter
convergence `tendsto_spdeLieTrotter`, **Theorem 3.2**, and
`norm_spdeMildSol_sub_linear_sq_le`.
-/

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped BigOperators InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2510_01950

public section

/-! ### 1. Fatou limit helper and independent zero-mean Hilbert increment identity -/

/-- Fatou limit principle: if nonnegative integrable `f m` converge `P`-a.e. to
`AEStronglyMeasurable` `g ≥ 0` and `∫ f m ∂P ≤ B m` with `B m → b`, then `Integrable g P` and
`∫ g ∂P ≤ b`. -/
theorem integrable_and_integral_le_of_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {B : ℕ → ℝ} {b : ℝ}
    (hf_nn : ∀ m ω, 0 ≤ f m ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf_int : ∀ m, Integrable (f m) P) (hg_meas : AEStronglyMeasurable g P)
    (hf_le : ∀ m, ∫ ω, f m ω ∂P ≤ B m) (hB : Tendsto B atTop (𝓝 b))
    (htend : ∀ᵐ ω ∂P, Tendsto (fun m ↦ f m ω) atTop (𝓝 (g ω))) :
    Integrable g P ∧ ∫ ω, g ω ∂P ≤ b := by
  have hb_nn : 0 ≤ b := ge_of_tendsto hB (Eventually.of_forall fun m ↦
    (integral_nonneg (hf_nn m)).trans (hf_le m))
  have hlint_eq : ∀ m, ∫⁻ ω, ENNReal.ofReal (f m ω) ∂P = ENNReal.ofReal (∫ ω, f m ω ∂P) :=
    fun m ↦ (ofReal_integral_eq_lintegral_ofReal (hf_int m)
      (Eventually.of_forall (hf_nn m))).symm
  have hlim_ae : (fun ω ↦ ENNReal.ofReal (g ω)) =ᵐ[P]
      fun ω ↦ liminf (fun m ↦ ENNReal.ofReal (f m ω)) atTop := by
    filter_upwards [htend] with ω hω
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω).liminf_eq.symm
  have hfatou : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ ENNReal.ofReal b := by
    calc ∫⁻ ω, ENNReal.ofReal (g ω) ∂P
        = ∫⁻ ω, liminf (fun m ↦ ENNReal.ofReal (f m ω)) atTop ∂P := lintegral_congr_ae hlim_ae
      _ ≤ liminf (fun m ↦ ∫⁻ ω, ENNReal.ofReal (f m ω) ∂P) atTop :=
          lintegral_liminf_le' fun m ↦ (hf_int m).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun m ↦ ENNReal.ofReal (B m)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun m ↦ ?_)
          rw [hlint_eq m]
          exact ENNReal.ofReal_le_ofReal (hf_le m)
      _ = ENNReal.ofReal b :=
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB).liminf_eq
  have hg_int : Integrable g P := by
    have hto := integrable_toReal_of_lintegral_ne_top hg_meas.aemeasurable.ennreal_ofReal
      (hfatou.trans_lt ENNReal.ofReal_lt_top).ne
    exact hto.congr (Eventually.of_forall fun ω ↦ ENNReal.toReal_ofReal (hg_nn ω))
  refine ⟨hg_int, (ENNReal.ofReal_le_ofReal_iff hb_nn).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)]
  exact hfatou

/-- Orthogonal `L²` norm-square identity `E[‖U + Ξ‖²] = E[‖U‖²] + E[‖Ξ‖²]` for independent
square-integrable Hilbert-valued random variables with `E[Ξ] = 0`. -/
theorem integral_norm_add_sq_of_indepFun {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {U Ξ : Ω → H}
    (hind : IndepFun Ξ U P) (hU : MemLp U 2 P) (hΞ : MemLp Ξ 2 P) (hΞ0 : ∫ ω, Ξ ω ∂P = 0) :
    ∫ ω, ‖U ω + Ξ ω‖ ^ 2 ∂P = (∫ ω, ‖U ω‖ ^ 2 ∂P) + ∫ ω, ‖Ξ ω‖ ^ 2 ∂P := by
  have hU_int : Integrable U P := hU.integrable one_le_two
  have hΞ_int : Integrable Ξ P := hΞ.integrable one_le_two
  have hcross_int : Integrable (fun ω ↦ ⟪Ξ ω, U ω⟫_ℝ) P :=
    (hΞ.norm.integrable_mul hU.norm).mono'
      (hΞ.aestronglyMeasurable.inner hU.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ norm_inner_le_norm (Ξ ω) (U ω))
  have hcross_zero : ∫ ω, ⟪Ξ ω, U ω⟫_ℝ ∂P = 0 := by
    have hb := hind.integral_bilin hΞ_int hU_int (innerSL ℝ)
    change ∫ ω, ⟪Ξ ω, U ω⟫_ℝ ∂P = ⟪∫ x, Ξ x ∂P, ∫ x, U x ∂P⟫_ℝ at hb
    rw [hb, hΞ0, inner_zero_left]
  have h12_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2 + ‖Ξ ω‖ ^ 2) P :=
    hU.norm.integrable_sq.add hΞ.norm.integrable_sq
  have hexp : (fun ω ↦ ‖U ω + Ξ ω‖ ^ 2) =
      fun ω ↦ (‖U ω‖ ^ 2 + ‖Ξ ω‖ ^ 2) + 2 * ⟪Ξ ω, U ω⟫_ℝ := by
    ext ω; rw [norm_add_sq_real, real_inner_comm]; ring
  rw [hexp, integral_add h12_int (hcross_int.const_mul 2),
    integral_add hU.norm.integrable_sq hΞ.norm.integrable_sq, integral_const_mul, hcross_zero,
    mul_zero, add_zero]

/-! ### 2. Deterministic mild step `spdeDetStep` and energy contraction -/

/-- Deterministic mild evolution step `Φ_h(v)` for SPDE `(2.4)` (`z = 0`). -/
noncomputable abbrev spdeDetStep (ε δ γ K M : ℝ) (hK : 0 ≤ K) (h : ℝ≥0) (v : StateSpace) :
    StateSpace :=
  mildSemilinearSolution (spdeSemigroup K M hK) (fun _ ↦ spdeDriftOp ε δ γ K) v 0 h

/-- At `h = 0`, `spdeDetStep ε δ γ K M hK 0 v = v`. -/
theorem spdeDetStep_zero (ε δ γ K M : ℝ) (hK : 0 ≤ K) (v : StateSpace) :
    spdeDetStep ε δ γ K M hK 0 v = v :=
  mildSemilinearSolution_apply_zero _ _ v 0

/-- Global Lipschitz bound on `spdeDetStep` from `norm_sub_le_exp_of_isMildSemilinearSolution`. -/
theorem norm_spdeDetStep_sub_le {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (γ : ℝ) {K : ℝ} (hK : 0 ≤ K) (M : ℝ) (h : ℝ≥0) (u v : StateSpace) :
    ‖spdeDetStep ε δ γ K M hK h u - spdeDetStep ε δ γ K M hK h v‖ ≤
      Real.exp ((c2Const ε γ K / 2) * (h : ℝ)) * ‖u - v‖ := by
  have hu := isMildSemilinearSolution_mildSemilinearSolution (spdeSemigroup K M hK)
    (continuous_spdeDriftOp ε δ γ K) (spdeDriftLipConst_nonneg ε γ K)
    (fun _ ↦ norm_spdeDriftOp_sub_le ε δ γ K) u (z := (0 : ℝ≥0 → StateSpace)) continuous_const
  have hv := isMildSemilinearSolution_mildSemilinearSolution (spdeSemigroup K M hK)
    (continuous_spdeDriftOp ε δ γ K) (spdeDriftLipConst_nonneg ε γ K)
    (fun _ ↦ norm_spdeDriftOp_sub_le ε δ γ K) v (z := (0 : ℝ≥0 → StateSpace)) continuous_const
  rw [spdeSemigroup_def] at hu hv
  have hbd := norm_sub_le_exp_of_isMildSemilinearSolution sineBasis (spdeEigenvalue_nonneg hK M)
    (lam := 0) (K := 2 * K + 1 - γ - ε) (fun k ↦ spdeEigenvalue_nonneg hK M k) le_rfl
    (continuous_spdeDriftOp ε δ γ K) (fun _ x y ↦ inner_sub_spdeDriftOp_sub_le hε hε1 hδ γ K x y)
    hu hv h
  dsimp only [spdeDetStep]; rw [spdeSemigroup_def]
  exact hbd.trans_eq (by rw [c2Const_def]; congr 2; ring)

/-- `spdeDetStep` maps `0` to `0`. -/
@[simp] theorem spdeDetStep_apply_zero (ε δ γ : ℝ) {K : ℝ} (hK : 0 ≤ K) (M : ℝ) (h : ℝ≥0) :
    spdeDetStep ε δ γ K M hK h 0 = 0 := by
  have h0 : IsMildSemilinearSolution (spdeSemigroup K M hK) (fun _ ↦ spdeDriftOp ε δ γ K)
      0 (0 : ℝ≥0 → StateSpace) (fun _ ↦ 0) :=
    ⟨continuous_const, fun t ↦ by simp [mildSemilinearPicard_apply]⟩
  have heq := eq_mildSemilinearSolution_of_isMildSemilinearSolution
    (continuous_spdeDriftOp ε δ γ K) (spdeDriftLipConst_nonneg ε γ K)
    (fun _ ↦ norm_spdeDriftOp_sub_le ε δ γ K) (z := (0 : ℝ≥0 → StateSpace)) continuous_const h0
  exact (congr_fun heq h).symm

/-- Energy bound `‖spdeDetStep h v‖² ≤ exp(c2Const ε γ K * h) * ‖v‖²`. -/
theorem norm_spdeDetStep_sq_le_c2 {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (γ : ℝ) {K : ℝ} (hK : 0 ≤ K) (M : ℝ) (h : ℝ≥0) (v : StateSpace) :
    ‖spdeDetStep ε δ γ K M hK h v‖ ^ 2 ≤ Real.exp (c2Const ε γ K * (h : ℝ)) * ‖v‖ ^ 2 := by
  have hlip := norm_spdeDetStep_sub_le hε hε1 hδ γ hK M h v 0
  rw [spdeDetStep_apply_zero ε δ γ hK M h, sub_zero, sub_zero] at hlip
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
  refine hsq.trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring

/-- Continuity of `spdeDetStep`. -/
theorem continuous_spdeDetStep {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (γ : ℝ) {K : ℝ} (hK : 0 ≤ K) (M : ℝ) (h : ℝ≥0) :
    Continuous (spdeDetStep ε δ γ K M hK h) := by
  refine (LipschitzWith.of_dist_le_mul (K := (Real.exp ((c2Const ε γ K / 2) * (h : ℝ))).toNNReal)
    fun u v ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
  exact norm_spdeDetStep_sub_le hε hε1 hδ γ hK M h u v

/-! ### 3. Lie–Trotter splitting, discrete noise convergence, and pathwise `L²` limit -/

/-- Uniform time grid `t_j = (j / m) * t` on `[0, t]`. -/
noncomputable def spdeGridPt (t : ℝ≥0) (m j : ℕ) : ℝ≥0 := ((j : ℝ≥0) / (m : ℝ≥0)) * t
@[simp] theorem spdeGridPt_zero (t : ℝ≥0) (m : ℕ) : spdeGridPt t m 0 = 0 := by simp [spdeGridPt]

theorem spdeGridPt_self (t : ℝ≥0) {m : ℕ} (hm : m ≠ 0) : spdeGridPt t m m = t := by
  apply NNReal.eq; simp only [spdeGridPt, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_self (Nat.cast_ne_zero.mpr hm), one_mul]

theorem spdeGridPt_succ (t : ℝ≥0) (m j : ℕ) :
    spdeGridPt t m (j + 1) = spdeGridPt t m j + t / (m : ℝ≥0) := by
  apply NNReal.eq; simp only [spdeGridPt, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_one, Nat.cast_add, Nat.cast_one]
  rw [add_div, add_mul, one_div, inv_mul_eq_div]

theorem spdeGridPt_le (t : ℝ≥0) {m j : ℕ} (hj : j ≤ m) : spdeGridPt t m j ≤ t := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hj0 : j = 0 := Nat.le_zero.mp hj; subst hj0; simp
  · apply NNReal.coe_le_coe.mp
    simp only [spdeGridPt, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
    exact mul_le_of_le_one_left t.coe_nonneg
      ((div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))).mpr (by exact_mod_cast hj))

/-- Truncated `m`-mode colored Wiener increment over `[t_j, t_{j+1}]`. -/
noncomputable abbrev spdeWienerInc {Ω : Type*} (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0)
    (m j : ℕ) (ω : Ω) : StateSpace :=
  ∑ k ∈ Finset.range m, (Real.exp (-dirichletEig k * ρ) *
    (B k (spdeGridPt t m (j + 1)) ω - B k (spdeGridPt t m j) ω)) • sineBasis k

theorem repr_spdeWienerInc {Ω : Type*} (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0)
    (m j k : ℕ) (ω : Ω) : sineBasis.repr (spdeWienerInc B ρ t m j ω) k =
      if k < m then Real.exp (-dirichletEig k * ρ) *
        (B k (spdeGridPt t m (j + 1)) ω - B k (spdeGridPt t m j) ω) else 0 := by
  simp only [spdeWienerInc, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, sineBasis.repr_self, lp.single_apply, Pi.single_apply]
  by_cases hk : k < m
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [Ne.symm hlk]
    · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Finset.sum_eq_zero]
    intro l hl; simp [show k ≠ l from fun h ↦ hk (h ▸ Finset.mem_range.mp hl)]

/-- Discrete stochastic convolution `Z^{(m)}_r` driven by `spdeWienerInc`. -/
noncomputable def spdeNoiseApprox {Ω : Type*} (K M : ℝ) (hK : 0 ≤ K)
    (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0) (m : ℕ) : ℕ → Ω → StateSpace
  | 0, _ => 0
  | j + 1, ω =>
      spdeSemigroup K M hK (t / (m : ℝ≥0)) (spdeNoiseApprox K M hK B ρ t m j ω) +
        spdeWienerInc B ρ t m j ω

/-- Lie–Trotter operator-splitting iterates `Y^{(m)}_r` starting from `P_m u₀`. -/
noncomputable def spdeLieTrotter {Ω : Type*} (ε δ γ K M : ℝ) (hK : 0 ≤ K)
    (u₀ : StateSpace) (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0) (m : ℕ) : ℕ → Ω → StateSpace
  | 0, _ => sineBasis.galerkinProj m u₀
  | j + 1, ω =>
      spdeDetStep ε δ γ K M hK (t / (m : ℝ≥0))
        (spdeLieTrotter ε δ γ K M hK u₀ B ρ t m j ω) + spdeWienerInc B ρ t m j ω

@[simp] theorem spdeLieTrotter_zero {Ω : Type*} (ε δ γ K M : ℝ) (hK : 0 ≤ K)
    (u₀ : StateSpace) (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0) (m : ℕ) (ω : Ω) :
    spdeLieTrotter ε δ γ K M hK u₀ B ρ t m 0 ω = sineBasis.galerkinProj m u₀ := by rfl

@[simp] theorem spdeLieTrotter_succ {Ω : Type*} (ε δ γ K M : ℝ) (hK : 0 ≤ K)
    (u₀ : StateSpace) (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0) (m j : ℕ) (ω : Ω) :
    spdeLieTrotter ε δ γ K M hK u₀ B ρ t m (j + 1) ω =
      spdeDetStep ε δ γ K M hK (t / (m : ℝ≥0))
        (spdeLieTrotter ε δ γ K M hK u₀ B ρ t m j ω) + spdeWienerInc B ρ t m j ω := by rfl

private lemma repr_spdeNoiseApprox_of_ge {Ω : Type*} (K M : ℝ) (hK : 0 ≤ K)
    (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0) {m k : ℕ} (hk : m ≤ k) :
    ∀ j : ℕ, ∀ ω : Ω, sineBasis.repr (spdeNoiseApprox K M hK B ρ t m j ω) k = 0
  | 0, _ => by simp [spdeNoiseApprox]
  | j + 1, ω => by
      simp only [spdeNoiseApprox, map_add, lp.coeFn_add, Pi.add_apply, repr_spdeWienerInc,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk), add_zero]
      rw [spdeSemigroup_def, HilbertBasis.spectralSemigroup_apply,
        HilbertBasis.repr_spectralSemigroupOp, repr_spdeNoiseApprox_of_ge K M hK B ρ t hk j ω,
        mul_zero]

theorem stocConvMode_eq_ornsteinUhlenbeckPathwise {Ω : Type*} {K M ρ : ℝ} (hK : 0 ≤ K)
    (hρ : 0 < ρ) {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodBrownianEvent B) (s : ℝ≥0)
    (k : ℕ) :
    stocConvMode K M ρ B k s ω =
      ornsteinUhlenbeckPathwise (spdeEigenvalue K M k) 0
        (Real.exp (-dirichletEig k * ρ)) 0 (B k) s ω := by
  have hsol := isMildSemilinearSolution_spdeMildSol 1 1 (2 * K) hK M ρ 0 B ω
  have h0_drift : (fun (_ : ℝ≥0) u ↦ spdeDriftOp 1 1 (2 * K) K u) = fun _ _ ↦ 0 := by
    ext _ u; rw [spdeDriftOp_one 1 (2 * K) K zero_lt_one u, sub_self, zero_smul]
  rw [h0_drift] at hsol
  have hz_sol : IsMildSemilinearSolution (spdeSemigroup K M hK) (fun _ _ ↦ 0) 0
      (fun r ↦ spdeStocConv K M ρ B r ω) (fun r ↦ spdeStocConv K M ρ B r ω) :=
    ⟨continuous_spdeStocConv K M ρ B ω, fun r ↦ by
      rw [mildSemilinearPicard_of_apply_zero_eq_zero _ _ _ (spdeStocConv_zero K M ρ B ω)]
      simp⟩
  have heq_sol := hsol.unique continuous_const le_rfl (fun _ _ _ ↦ by simp) hz_sol
  have hrepr := repr_spdeMildSol_one zero_lt_one (2 * K) hK M hρ 0 hω s k
  rw [congr_fun heq_sol s, repr_spdeStocConv, map_zero, lp.coeFn_zero, Pi.zero_apply,
    ouModeDamping_apply, add_sub_cancel_right, ouModeSigma_apply] at hrepr
  exact hrepr

/-- On `goodBrownianEvent B`, every coordinate Brownian trajectory `s ↦ B k s ω` is continuous. -/
theorem continuous_of_mem_goodBrownianEvent {Ω : Type*} {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : ω ∈ goodBrownianEvent B) (k : ℕ) :
    Continuous fun s : ℝ≥0 ↦ B k s ω := by
  have hsc : Continuous fun s : ℝ≥0 ↦ stocConvMode 0 1 1 B k s ω := by
    have hc : Continuous fun s : ℝ≥0 ↦ ⟪sineBasis k, spdeStocConv 0 1 1 B s ω⟫_ℝ :=
      continuous_const.inner (continuous_spdeStocConv 0 1 1 B ω)
    exact hc.congr fun s ↦ by rw [← sineBasis.repr_apply_apply, repr_spdeStocConv]
  have heq : (fun s : ℝ≥0 ↦ B k s ω) = fun s : ℝ≥0 ↦
      Real.exp (dirichletEig k) * stocConvMode 0 1 1 B k s ω + B k 0 ω := by
    ext s
    rw [stocConvMode_eq_ornsteinUhlenbeckPathwise (M := 1) le_rfl zero_lt_one hω s k,
      ornsteinUhlenbeckPathwise_apply, spdeEigenvalue_apply]
    simp only [zero_div, zero_mul, mul_one, sub_zero, zero_add]
    rw [mul_zero, zero_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      sub_add_cancel]
  rw [heq]
  exact (continuous_const.mul hsc).add continuous_const

private lemma stocConvMode_step_eq {Ω : Type*} {K M ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodBrownianEvent B) (s h : ℝ≥0) (k : ℕ) :
    stocConvMode K M ρ B k (s + h) ω -
      Real.exp (-spdeEigenvalue K M k * (h : ℝ)) * stocConvMode K M ρ B k s ω =
      Real.exp (-dirichletEig k * ρ) * (B k (s + h) ω - B k s ω) -
        spdeEigenvalue K M k * Real.exp (-dirichletEig k * ρ) *
          ∫ u in (s : ℝ)..((s + h : ℝ≥0) : ℝ),
            Real.exp (-spdeEigenvalue K M k * (((s + h : ℝ≥0) : ℝ) - u)) *
              (B k u.toNNReal ω - B k s ω) := by
  let α : ℝ := spdeEigenvalue K M k
  let σ : ℝ := Real.exp (-dirichletEig k * ρ)
  let w : ℝ → ℝ := fun u ↦ B k u.toNNReal ω - B k 0 ω
  have hw_cont : Continuous w :=
    ((continuous_of_mem_goodBrownianEvent hω k).comp continuous_real_toNNReal).sub continuous_const
  rw [stocConvMode_eq_ornsteinUhlenbeckPathwise hK hρ hω (s + h) k,
    stocConvMode_eq_ornsteinUhlenbeckPathwise hK hρ hω s k]
  simp only [ornsteinUhlenbeckPathwise_apply, sub_zero, mul_zero, add_zero, zero_add]
  change (σ * (B k (s + h) ω - B k 0 ω) - α * σ *
      ∫ u in (0 : ℝ)..((s + h : ℝ≥0) : ℝ), Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u)) * w u) -
    Real.exp (-α * (h : ℝ)) * (σ * (B k s ω - B k 0 ω) - α * σ *
      ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (-α * ((s : ℝ) - u)) * w u) = _
  have hint_adj := (intervalIntegral.integral_add_adjacent_intervals
    ((by fun_prop : Continuous fun u : ℝ ↦
      Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u)) * w u).intervalIntegrable
      (μ := volume) 0 (s : ℝ))
    ((by fun_prop : Continuous fun u : ℝ ↦
      Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u)) * w u).intervalIntegrable
      (μ := volume) (s : ℝ) ((s + h : ℝ≥0) : ℝ))).symm
  have hint_first : ∫ u in (0 : ℝ)..(s : ℝ),
      Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u)) * w u =
      Real.exp (-α * (h : ℝ)) * ∫ u in (0 : ℝ)..(s : ℝ), Real.exp (-α * ((s : ℝ) - u)) * w u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hexp_int : α * (∫ u in (s : ℝ)..((s + h : ℝ≥0) : ℝ),
      Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u))) = 1 - Real.exp (-α * (h : ℝ)) := by
    rcases eq_or_lt_of_le (spdeEigenvalue_nonneg hK M k) with hα0 | hα_pos
    · dsimp [α]; rw [← hα0]; simp
    · have hGd : ∀ u ∈ uIcc (s : ℝ) ((s + h : ℝ≥0) : ℝ),
          HasDerivAt (fun r : ℝ ↦ α⁻¹ * Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - r)))
            (Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u))) u := fun u _ ↦ by
        have hd :=
          ((((hasDerivAt_id u).const_sub ((s + h : ℝ≥0) : ℝ)).const_mul (-α)).exp).const_mul α⁻¹
        dsimp only [id] at hd
        exact hd.congr_deriv (by field_simp [α, hα_pos.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
        ((by fun_prop : Continuous fun u : ℝ ↦
          Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u))).intervalIntegrable (μ := volume) _ _)]
      rw [sub_self, mul_zero, Real.exp_zero, mul_one,
        show ((s + h : ℝ≥0) : ℝ) - (s : ℝ) = (h : ℝ) by push_cast; ring]
      field_simp [α, hα_pos.ne']
  have hint_second : ∫ u in (s : ℝ)..((s + h : ℝ≥0) : ℝ),
      Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u)) * (B k u.toNNReal ω - B k s ω) =
      (∫ u in (s : ℝ)..((s + h : ℝ≥0) : ℝ), Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u)) * w u) -
        (B k s ω - B k 0 ω) * ∫ u in (s : ℝ)..((s + h : ℝ≥0) : ℝ),
          Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u)) := by
    have heq_fn : (fun u : ℝ ↦ Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u)) *
        (B k u.toNNReal ω - B k s ω)) =
      fun u : ℝ ↦ Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u)) * w u -
        (B k s ω - B k 0 ω) * Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u)) := by
      ext u; dsimp [w]; ring
    rw [heq_fn, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun u : ℝ ↦
        Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u)) * w u).intervalIntegrable
        (μ := volume) _ _)
      ((by fun_prop : Continuous fun u : ℝ ↦
        (B k s ω - B k 0 ω) * Real.exp (-α * (((s + h : ℝ≥0) : ℝ) - u))).intervalIntegrable
        (μ := volume) _ _),
      intervalIntegral.integral_const_mul]
  rw [hint_second, hint_adj, hint_first]
  linear_combination -(σ * (B k s ω - B k 0 ω)) * hexp_int

private lemma abs_repr_spdeNoiseApprox_sub_le {Ω : Type*} {K M ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodBrownianEvent B) (t : ℝ≥0) {m k : ℕ}
    (hk : k < m) {Mmod : ℝ} (hMmod_nn : 0 ≤ Mmod)
    (hmod : ∀ u v : ℝ≥0, u ≤ v → v ≤ t → (v : ℝ) - (u : ℝ) ≤ (t : ℝ) / (m : ℝ) →
      |B k v ω - B k u ω| ≤ Mmod) :
    ∀ j ≤ m,
      |sineBasis.repr (spdeNoiseApprox K M hK B ρ t m j ω) k -
        stocConvMode K M ρ B k (spdeGridPt t m j) ω| ≤
        Real.exp (-dirichletEig k * ρ) * Mmod := by
  intro j hj
  induction j with
  | zero =>
    have h0_stoc : stocConvMode K M ρ B k 0 ω = 0 := by
      rw [← repr_spdeStocConv, spdeStocConv_zero]; simp
    simp only [spdeNoiseApprox, map_zero, lp.coeFn_zero, Pi.zero_apply, spdeGridPt_zero,
      h0_stoc, sub_self, abs_zero]
    exact mul_nonneg (Real.exp_pos _).le hMmod_nn
  | succ j ih =>
    have hj_le : j ≤ m := Nat.le_of_succ_le hj
    have hstep := stocConvMode_step_eq (M := M) hK hρ hω (spdeGridPt t m j) (t / (m : ℝ≥0)) k
    rw [← spdeGridPt_succ t m j] at hstep
    have hz_succ : sineBasis.repr (spdeNoiseApprox K M hK B ρ t m (j + 1) ω) k =
        Real.exp (-spdeEigenvalue K M k * ((t / (m : ℝ≥0) : ℝ≥0) : ℝ)) *
          sineBasis.repr (spdeNoiseApprox K M hK B ρ t m j ω) k +
        Real.exp (-dirichletEig k * ρ) *
          (B k (spdeGridPt t m (j + 1)) ω - B k (spdeGridPt t m j) ω) := by
      simp only [spdeNoiseApprox, map_add, lp.coeFn_add, Pi.add_apply, repr_spdeWienerInc,
        ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      congr 1
      rw [spdeSemigroup_def, HilbertBasis.spectralSemigroup_apply,
        HilbertBasis.repr_spectralSemigroupOp, max_eq_left (NNReal.coe_nonneg _)]
    let α : ℝ := spdeEigenvalue K M k
    let σ : ℝ := Real.exp (-dirichletEig k * ρ)
    have hα_nn : 0 ≤ α := spdeEigenvalue_nonneg hK M k
    have hdiff : sineBasis.repr (spdeNoiseApprox K M hK B ρ t m (j + 1) ω) k -
        stocConvMode K M ρ B k (spdeGridPt t m (j + 1)) ω =
        Real.exp (-α * ((t / (m : ℝ≥0) : ℝ≥0) : ℝ)) *
          (sineBasis.repr (spdeNoiseApprox K M hK B ρ t m j ω) k -
            stocConvMode K M ρ B k (spdeGridPt t m j) ω) +
        α * σ * ∫ u in (spdeGridPt t m j : ℝ)..(spdeGridPt t m (j + 1) : ℝ),
          Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u)) *
            (B k u.toNNReal ω - B k (spdeGridPt t m j) ω) := by
      dsimp [α, σ] at *; linarith [hz_succ, hstep]
    rw [hdiff]
    have hgrid_le : spdeGridPt t m j ≤ spdeGridPt t m (j + 1) := by
      rw [spdeGridPt_succ t m j]; exact le_self_add
    have hgrid_top : spdeGridPt t m (j + 1) ≤ t := spdeGridPt_le t hj
    have hint_bd : |α * σ * ∫ u in (spdeGridPt t m j : ℝ)..(spdeGridPt t m (j + 1) : ℝ),
        Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u)) *
          (B k u.toNNReal ω - B k (spdeGridPt t m j) ω)| ≤
        (1 - Real.exp (-α * ((t / (m : ℝ≥0) : ℝ≥0) : ℝ))) * (σ * Mmod) := by
      rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
      · rw [← hα0]; simp
      · rw [abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_pos (Real.exp_pos _)]
        have hle1 : |∫ u in (spdeGridPt t m j : ℝ)..(spdeGridPt t m (j + 1) : ℝ),
            Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u)) *
              (B k u.toNNReal ω - B k (spdeGridPt t m j) ω)| ≤
            ∫ u in (spdeGridPt t m j : ℝ)..(spdeGridPt t m (j + 1) : ℝ),
              Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u)) * Mmod := by
          refine (intervalIntegral.abs_integral_le_integral_abs
              (NNReal.coe_le_coe.mpr hgrid_le)).trans
            (intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hgrid_le)
              (((by fun_prop : Continuous fun u : ℝ ↦
                Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u))).mul
                (((continuous_of_mem_goodBrownianEvent hω k).comp continuous_real_toNNReal).sub
                  continuous_const)).abs.intervalIntegrable (μ := volume) _ _)
              (((by fun_prop : Continuous fun u : ℝ ↦
                Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u))).mul
                continuous_const).intervalIntegrable (μ := volume) _ _)
              fun u hu ↦ ?_)
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hu1 : spdeGridPt t m j ≤ u.toNNReal := NNReal.coe_le_coe.mp (by
            rw [Real.coe_toNNReal u ((NNReal.coe_nonneg _).trans hu.1)]; exact hu.1)
          have hu2 : u.toNNReal ≤ spdeGridPt t m (j + 1) := Real.toNNReal_le_iff_le_coe.mpr hu.2
          have hgap : (u.toNNReal : ℝ) - (spdeGridPt t m j : ℝ) ≤ (t : ℝ) / (m : ℝ) := by
            rw [Real.coe_toNNReal u ((NNReal.coe_nonneg _).trans hu.1)]
            have hstep_coe : (spdeGridPt t m (j + 1) : ℝ) - (spdeGridPt t m j : ℝ) =
                (t : ℝ) / (m : ℝ) := by
              rw [spdeGridPt_succ t m j]; simp
            linarith [hu.2]
          exact hmod _ _ hu1 (hu2.trans hgrid_top) hgap
        have hexp_val : α * (∫ u in (spdeGridPt t m j : ℝ)..(spdeGridPt t m (j + 1) : ℝ),
            Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u))) =
            1 - Real.exp (-α * ((t / (m : ℝ≥0) : ℝ≥0) : ℝ)) := by
          have hGd : ∀ u ∈ uIcc (spdeGridPt t m j : ℝ) (spdeGridPt t m (j + 1) : ℝ),
              HasDerivAt (fun r : ℝ ↦ α⁻¹ * Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - r)))
                (Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u))) u := fun u _ ↦ by
            have hd := ((((hasDerivAt_id u).const_sub
              (spdeGridPt t m (j + 1) : ℝ)).const_mul (-α)).exp).const_mul α⁻¹
            dsimp only [id] at hd
            exact hd.congr_deriv (by field_simp [α, hα_pos.ne'])
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
            ((by fun_prop : Continuous fun u : ℝ ↦
              Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u))).intervalIntegrable
              (μ := volume) _ _)]
          rw [sub_self, mul_zero, Real.exp_zero, mul_one,
            show (spdeGridPt t m (j + 1) : ℝ) - (spdeGridPt t m j : ℝ) =
              ((t / (m : ℝ≥0) : ℝ≥0) : ℝ) by rw [spdeGridPt_succ t m j]; push_cast; ring]
          field_simp [α, hα_pos.ne']
        rw [intervalIntegral.integral_mul_const] at hle1
        calc α * σ * |∫ u in (spdeGridPt t m j : ℝ)..(spdeGridPt t m (j + 1) : ℝ),
              Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u)) *
                (B k u.toNNReal ω - B k (spdeGridPt t m j) ω)|
            ≤ α * σ * ((∫ u in (spdeGridPt t m j : ℝ)..(spdeGridPt t m (j + 1) : ℝ),
                Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u))) * Mmod) :=
              mul_le_mul_of_nonneg_left hle1 (by dsimp [σ]; positivity)
          _ = (α * ∫ u in (spdeGridPt t m j : ℝ)..(spdeGridPt t m (j + 1) : ℝ),
                Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u))) * (σ * Mmod) := by ring
          _ = (1 - Real.exp (-α * ((t / (m : ℝ≥0) : ℝ≥0) : ℝ))) * (σ * Mmod) := by rw [hexp_val]
    calc |Real.exp (-α * ((t / (m : ℝ≥0) : ℝ≥0) : ℝ)) *
            (sineBasis.repr (spdeNoiseApprox K M hK B ρ t m j ω) k -
              stocConvMode K M ρ B k (spdeGridPt t m j) ω) +
          α * σ * ∫ u in (spdeGridPt t m j : ℝ)..(spdeGridPt t m (j + 1) : ℝ),
            Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u)) *
              (B k u.toNNReal ω - B k (spdeGridPt t m j) ω)|
        ≤ |Real.exp (-α * ((t / (m : ℝ≥0) : ℝ≥0) : ℝ)) *
            (sineBasis.repr (spdeNoiseApprox K M hK B ρ t m j ω) k -
              stocConvMode K M ρ B k (spdeGridPt t m j) ω)| +
          |α * σ * ∫ u in (spdeGridPt t m j : ℝ)..(spdeGridPt t m (j + 1) : ℝ),
            Real.exp (-α * ((spdeGridPt t m (j + 1) : ℝ) - u)) *
              (B k u.toNNReal ω - B k (spdeGridPt t m j) ω)| := abs_add_le _ _
      _ ≤ Real.exp (-α * ((t / (m : ℝ≥0) : ℝ≥0) : ℝ)) * (σ * Mmod) +
            (1 - Real.exp (-α * ((t / (m : ℝ≥0) : ℝ≥0) : ℝ))) * (σ * Mmod) := by
          refine add_le_add ?_ hint_bd
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (ih hj_le) (Real.exp_pos _).le
      _ = σ * Mmod := by ring

/-- Maximum grid error `max_{j ≤ m} ‖Z^{(m)}_j(ω) - W_L^ρ(t_j, ω)‖` on `[0, t]`. -/
noncomputable def spdeNoiseGridErr {Ω : Type*} (K M : ℝ) (hK : 0 ≤ K)
    (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0) (m : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)) fun j ↦
    ‖spdeNoiseApprox K M hK B ρ t m j ω - spdeStocConv K M ρ B (spdeGridPt t m j) ω‖

private lemma tendsto_spdeNoiseGridErr {Ω : Type*} {K M ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodBrownianEvent B) (t : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ spdeNoiseGridErr K M hK B ρ t (m + 1) ω) atTop (𝓝 0) := by
  let N : ℕ := Nat.ceil (t : ℝ)
  have htN : t ≤ (N : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t : ℝ)
  let uDom : ℕ → ℝ := fun k ↦
    (2 * goodBrownianConst B N ω * (((k : ℝ) + 1) ^ 2 * Real.exp (-dirichletEig k * ρ))) ^ 2
  have huDom_sum : Summable uDom := by
    have hs : Summable fun k : ℕ ↦ (2 * goodBrownianConst B N ω) ^ 2 *
        (((k : ℝ) + 1) ^ 4 * Real.exp (-dirichletEig k * (2 * ρ))) := by
      have hpoly : Summable fun k : ℕ ↦
          ((k : ℝ) + 1) ^ 4 * Real.exp (-dirichletEig k * (2 * ρ)) := by
        have hr : Real.exp (-(π ^ 2 * ρ)) < 1 := Real.exp_lt_one_iff.mpr (by
          have : 0 < π ^ 2 * ρ := mul_pos (sq_pos_of_pos pi_pos) hρ; linarith)
        have hgeo := ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
          (Real.exp (-(π ^ 2 * ρ)))).mul_left ((24 : ℝ) / (π ^ 2 * ρ) ^ 4)
        have hgeo' : Summable fun k : ℕ ↦
            (24 / (π ^ 2 * ρ) ^ 4) * Real.exp (-((k : ℝ) + 1) * (π ^ 2 * ρ)) :=
          hgeo.congr fun k ↦ by
            congr 1; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeo'
        let u : ℝ := (π ^ 2 * ρ) * ((k : ℝ) + 1) ^ 2
        have hterm : u ^ 4 / 24 ≤ Real.exp u := by
          have hs5 := Real.sum_le_exp_of_nonneg (show 0 ≤ u by positivity) 5
          exact ((Finset.single_le_sum (fun j _ ↦ by positivity)
            (Finset.mem_range.mpr (by omega : 4 < 5))).trans hs5).trans_eq'
            (by norm_num [Nat.factorial])
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hpow : ((k : ℝ) + 1) ^ 4 ≤ ((k : ℝ) + 1) ^ 8 := pow_le_pow_right₀ hk1 (by omega)
        have hdiv : ((k : ℝ) + 1) ^ 4 ≤ (24 / (π ^ 2 * ρ) ^ 4) * Real.exp u := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have hu4 : u ^ 4 = (π ^ 2 * ρ) ^ 4 * ((k : ℝ) + 1) ^ 8 := by dsimp [u]; ring
          have h1 : (π ^ 2 * ρ) ^ 4 * ((k : ℝ) + 1) ^ 4 ≤ u ^ 4 := by
            rw [hu4]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
          linarith
        calc ((k : ℝ) + 1) ^ 4 * Real.exp (-dirichletEig k * (2 * ρ))
            ≤ ((24 / (π ^ 2 * ρ) ^ 4) * Real.exp u) * Real.exp (-dirichletEig k * (2 * ρ)) :=
              mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
          _ = (24 / (π ^ 2 * ρ) ^ 4) * Real.exp (u - dirichletEig k * (2 * ρ)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ (24 / (π ^ 2 * ρ) ^ 4) * Real.exp (-((k : ℝ) + 1) * (π ^ 2 * ρ)) := by
              gcongr; dsimp [u]; rw [dirichletEig_apply, mul_pow]
              have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
              nlinarith [mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg π) hρ.le)]
      exact hpoly.mul_left _
    refine hs.congr fun k ↦ ?_
    dsimp [uDom]
    rw [mul_pow (2 * goodBrownianConst B N ω), mul_pow (((k : ℝ) + 1) ^ 2), ← pow_mul,
      ← Real.exp_nat_mul]
    congr 3; push_cast; ring
  have hcoord_dom : ∀ (m j : ℕ), j ≤ m + 1 → ∀ k : ℕ,
      (sineBasis.repr (spdeNoiseApprox K M hK B ρ t (m + 1) j ω -
        spdeStocConv K M ρ B (spdeGridPt t (m + 1) j) ω) k) ^ 2 ≤ uDom k := fun m j hj k ↦ by
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_spdeStocConv]
    have habs : |sineBasis.repr (spdeNoiseApprox K M hK B ρ t (m + 1) j ω) k -
        stocConvMode K M ρ B k (spdeGridPt t (m + 1) j) ω| ≤
        2 * goodBrownianConst B N ω * (((k : ℝ) + 1) ^ 2 * Real.exp (-dirichletEig k * ρ)) := by
      by_cases hk : k < m + 1
      · have hC_nn : 0 ≤ goodBrownianConst B N ω := by
          have h0 := abs_sub_le_goodBrownianConst hω (zero_le : (0 : ℝ≥0) ≤ (N : ℝ≥0)) 0
          simpa using h0
        have hbd := abs_repr_spdeNoiseApprox_sub_le (M := M) hK hρ hω t hk
          (Mmod := 2 * goodBrownianConst B N ω * ((k : ℝ) + 1) ^ 2)
          (by positivity)
          (fun u v huv hvt _ ↦ by
            have huN : u ≤ (N : ℝ≥0) := (huv.trans hvt).trans htN
            have hvN : v ≤ (N : ℝ≥0) := hvt.trans htN
            have h1 := abs_sub_le_goodBrownianConst hω hvN k
            have h2 := abs_sub_le_goodBrownianConst hω huN k
            have htri : |B k v ω - B k u ω| ≤ |B k v ω - B k 0 ω| + |B k u ω - B k 0 ω| := by
              rw [show B k v ω - B k u ω = (B k v ω - B k 0 ω) - (B k u ω - B k 0 ω) by ring]
              exact abs_sub _ _
            linarith) j hj
        exact hbd.trans_eq (by ring)
      · rw [repr_spdeNoiseApprox_of_ge K M hK B ρ t (not_lt.mp hk) j ω, zero_sub, abs_neg]
        exact abs_stocConvMode_le (M := M) hK hρ hω ((spdeGridPt_le t hj).trans htN) k
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have htail_lim : Tendsto (fun K₀ : ℕ ↦ ∑' k : ℕ, uDom (k + K₀)) atTop (𝓝 0) := by
    have hhas := huDom_sum.hasSum.tendsto_sum_nat
    have heq : (fun K₀ : ℕ ↦ ∑' k : ℕ, uDom (k + K₀)) =
        fun K₀ : ℕ ↦ (∑' k : ℕ, uDom k) - ∑ k ∈ Finset.range K₀, uDom k := funext fun K₀ ↦ by
      linarith [huDom_sum.sum_add_tsum_nat_add K₀]
    rw [heq]; simpa [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, uDom k)).sub hhas
  obtain ⟨K₀, hK₀⟩ := (htail_lim.eventually (Iio_mem_nhds (half_pos hε2))).exists
  let η : ℝ := Real.sqrt ((ε ^ 2 / 2) / ((K₀ : ℝ) + 1))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have huc : ∀ k < K₀, ∃ M_k : ℕ, ∀ m ≥ M_k, ∀ u v : ℝ≥0,
      u ≤ v → v ≤ t → (v : ℝ) - (u : ℝ) ≤ (t : ℝ) / ((m + 1 : ℕ) : ℝ) →
      |B k v ω - B k u ω| ≤ η := fun k _ ↦ by
    have hcomp : IsCompact (Icc (0 : ℝ≥0) t) := isCompact_Icc
    obtain ⟨δ₀, hδ₀, huc_k⟩ := Metric.uniformContinuousOn_iff.mp
      (hcomp.uniformContinuousOn_of_continuous
        (continuous_of_mem_goodBrownianEvent hω k).continuousOn) η hη_pos
    obtain ⟨M_k, hM_k⟩ := exists_nat_gt ((t : ℝ) / δ₀)
    refine ⟨M_k, fun m hm u v huv hvt hgap ↦ ?_⟩
    have hlt_δ : (t : ℝ) / ((m + 1 : ℕ) : ℝ) < δ₀ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (t : ℝ) / δ₀ < ((m + 1 : ℕ) : ℝ) :=
        hM_k.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
      linarith [(div_lt_iff₀ hδ₀).mp h1]
    have hdist : dist v u < δ₀ := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv))]
      exact hgap.trans_lt hlt_δ
    simpa [Real.dist_eq] using (huc_k v ⟨zero_le, hvt⟩ u ⟨zero_le, huv.trans hvt⟩ hdist).le
  choose M_fn hM_fn using huc
  let M_all : ℕ := max K₀ ((Finset.range K₀).sup fun k ↦ if hk : k < K₀ then M_fn k hk else 0)
  refine ⟨M_all, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    unfold spdeNoiseGridErr
    exact le_trans (norm_nonneg _) (Finset.le_sup'
      (fun j ↦ ‖spdeNoiseApprox K M hK B ρ t (m + 1) j ω -
        spdeStocConv K M ρ B (spdeGridPt t (m + 1) j) ω‖)
      (Finset.mem_range.mpr (Nat.zero_lt_succ _))))]
  have hcell : ∀ j ∈ Finset.range (m + 2),
      ‖spdeNoiseApprox K M hK B ρ t (m + 1) j ω -
        spdeStocConv K M ρ B (spdeGridPt t (m + 1) j) ω‖ ^ 2 < ε ^ 2 := fun j hj ↦ by
    have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let diff := spdeNoiseApprox K M hK B ρ t (m + 1) j ω -
      spdeStocConv K M ρ B (spdeGridPt t (m + 1) j) ω
    have hnorm_sq : ‖diff‖ ^ 2 = ∑' k : ℕ, (sineBasis.repr diff k) ^ 2 := by
      rw [← sineBasis.tsum_norm_sq_inner]
      refine tsum_congr fun k ↦ ?_
      rw [← sineBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    have hs_diff : Summable fun k : ℕ ↦ (sineBasis.repr diff k) ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (hcoord_dom m j hj_le) huDom_sum
    rw [hnorm_sq, ← hs_diff.sum_add_tsum_nat_add K₀]
    have htail_le : (∑' k : ℕ, (sineBasis.repr diff (k + K₀)) ^ 2) ≤
        ∑' k : ℕ, uDom (k + K₀) :=
      (hs_diff.comp_injective (add_left_injective K₀)).tsum_le_tsum
        (fun k ↦ hcoord_dom m j hj_le (k + K₀))
        (huDom_sum.comp_injective (add_left_injective K₀))
    have hhead_le : (∑ k ∈ Finset.range K₀, (sineBasis.repr diff k) ^ 2) ≤
        (K₀ : ℝ) * η ^ 2 := by
      calc ∑ k ∈ Finset.range K₀, (sineBasis.repr diff k) ^ 2
          ≤ ∑ _ ∈ Finset.range K₀, η ^ 2 := Finset.sum_le_sum fun k hk_mem ↦ by
            have hk : k < K₀ := Finset.mem_range.mp hk_mem
            have hk_m : k < m + 1 :=
              (lt_of_lt_of_le hk ((le_max_left _ _).trans hm)).trans (Nat.lt_succ_self m)
            have hm_ge : M_fn k hk ≤ m := by
              have hsup : M_fn k hk ≤ (Finset.range K₀).sup
                  fun l ↦ if hl : l < K₀ then M_fn l hl else 0 := by
                have h1 := Finset.le_sup (f := fun l ↦ if hl : l < K₀ then M_fn l hl else 0) hk_mem
                simpa [hk] using h1
              exact hsup.trans ((le_max_right _ _).trans hm)
            have hbd := abs_repr_spdeNoiseApprox_sub_le (M := M) hK hρ hω t hk_m
              hη_pos.le (hM_fn k hk m hm_ge) j hj_le
            have hexp_le1 : Real.exp (-dirichletEig k * ρ) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [dirichletEig_nonneg k])
            have habs_le : |sineBasis.repr diff k| ≤ η := by
              dsimp [diff]; rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_spdeStocConv]
              exact hbd.trans (mul_le_of_le_one_left hη_pos.le hexp_le1)
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        _ = (K₀ : ℝ) * η ^ 2 := by simp
    have hη_sq : (K₀ : ℝ) * η ^ 2 ≤ ε ^ 2 / 2 := by
      dsimp [η]
      rw [Real.sq_sqrt (by positivity), ← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith [hK₀]
  unfold spdeNoiseGridErr
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (m + 1)))
    fun j ↦ ‖spdeNoiseApprox K M hK B ρ t (m + 1) j ω -
      spdeStocConv K M ρ B (spdeGridPt t (m + 1) j) ω‖
  rw [hj₀_eq]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hcell j₀ hj₀_mem)

/-- Deterministic Duhamel step identity `(spdeDetStep h v - S(h) v)` vs `(D(t_j + h) - S(h) D(t_j))`
giving pathwise convergence `spdeLieTrotter ... (m + 1) (m + 1) ω → spdeMildSol ... t ω` on
`goodBrownianEvent B`. -/
theorem tendsto_spdeLieTrotter {Ω : Type*} (ε δ γ : ℝ) {K : ℝ} (hK : 0 ≤ K) (M : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (u₀ : StateSpace) {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : ω ∈ goodBrownianEvent B) (t : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) (m + 1) ω)
      atTop (𝓝 (spdeMildSol ε δ γ K M ρ u₀ B t ω)) := by
  let S := spdeSemigroup K M hK
  let F : ℝ≥0 → StateSpace → StateSpace := fun _ ↦ spdeDriftOp ε δ γ K
  let L : ℝ := spdeDriftLipConst ε γ K
  have hL : 0 ≤ L := spdeDriftLipConst_nonneg ε γ K
  have hF_cont : Continuous (Function.uncurry F) := continuous_spdeDriftOp ε δ γ K
  have hF_lip : ∀ s x y, ‖F s x - F s y‖ ≤ L * ‖x - y‖ := fun _ ↦ norm_spdeDriftOp_sub_le ε δ γ K
  have hS_bd : S.HasGrowthBound 0 1 := by
    refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl
      fun r hr ↦ ?_
    dsimp [S]
    rw [zero_mul, Real.exp_zero, mul_one, spdeSemigroup_def,
      HilbertBasis.spectralSemigroup_realOperator]
    exact (sineBasis.norm_spectralSemigroupOp_le_exp (spdeEigenvalue_nonneg hK M)
      (fun k ↦ spdeEigenvalue_nonneg hK M k) hr).trans_eq (by simp)
  have hS_orb : ∀ x : StateSpace, Continuous fun r : ℝ≥0 ↦ S r x := fun x ↦
    ((S.continuous_realOperator_apply x).comp NNReal.continuous_coe).congr fun r ↦ by
      simp [S.realOperator_coe]
  let z : ℝ≥0 → StateSpace := fun s ↦ spdeStocConv K M ρ B s ω
  have hz_cont : Continuous z := continuous_spdeStocConv K M ρ B ω
  have hz0 : z 0 = 0 := spdeStocConv_zero K M ρ B ω
  let X : ℝ≥0 → StateSpace := fun s ↦ spdeMildSol ε δ γ K M ρ u₀ B s ω
  have hX_eq : X = mildSemilinearSolution S F u₀ z :=
    eq_mildSemilinearSolution_of_isMildSemilinearSolution hF_cont hL hF_lip hz_cont
      (isMildSemilinearSolution_spdeMildSol ε δ γ hK M ρ u₀ B ω)
  let oscFn : ℝ≥0 × ℝ≥0 → StateSpace := fun p ↦ z (min (p.1 + p.2) t) - S p.2 (z p.1)
  have hosc_cont : Continuous oscFn := by
    refine (hz_cont.comp ((continuous_fst.add continuous_snd).min continuous_const)).sub ?_
    have hreal : Continuous (Function.uncurry fun (r : ℝ) (v : StateSpace) ↦ S.realOperator r v) :=
      continuousOn_univ.mp <| S.continuousOn_realOperator_apply continuous_fst.continuousOn
        continuous_snd.continuousOn
    have heq : (fun p : ℝ≥0 × StateSpace ↦ S p.1 p.2) =
        fun p ↦ S.realOperator (p.1 : ℝ) p.2 :=
      funext fun p ↦ DFunLike.congr_fun (S.realOperator_coe p.1).symm p.2
    have hcomp_app : Continuous fun p : ℝ≥0 × StateSpace ↦ S p.1 p.2 := by
      rw [heq]
      exact hreal.comp ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd)
    exact hcomp_app.comp (continuous_snd.prodMk (hz_cont.comp continuous_fst))
  let oscErr : ℕ → ℝ := fun m ↦
    sSup ((fun p : ℝ≥0 × ℝ≥0 ↦ ‖oscFn p‖) '' (Icc 0 t ×ˢ Icc 0 (t / ((m + 1 : ℕ) : ℝ≥0))))
  have hosc_nn : ∀ m : ℕ, 0 ≤ oscErr m := fun m ↦ (norm_nonneg (oscFn (0, 0))).trans
    (le_csSup (((isCompact_Icc.prod isCompact_Icc).image hosc_cont.norm).bddAbove)
      ⟨(0, 0), ⟨⟨le_rfl, zero_le⟩, ⟨le_rfl, zero_le⟩⟩, rfl⟩)
  have hosc_lim : Tendsto oscErr atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hcomp : IsCompact (Icc (0 : ℝ≥0) t ×ˢ Icc (0 : ℝ≥0) t) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (hcomp.uniformContinuousOn_of_continuous hosc_cont.norm.continuousOn) (η / 2) (half_pos hη)
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((t : ℝ) / δ₀)
    refine ⟨M₀, fun m hm ↦ ?_⟩
    have hm_lt : (t : ℝ) / ((m + 1 : ℕ) : ℝ) < δ₀ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (t : ℝ) / δ₀ < ((m + 1 : ℕ) : ℝ) :=
        hM₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
      linarith [(div_lt_iff₀ hδ₀).mp h1]
    have hne : ((fun p : ℝ≥0 × ℝ≥0 ↦ ‖oscFn p‖) ''
        (Icc 0 t ×ˢ Icc 0 (t / ((m + 1 : ℕ) : ℝ≥0)))).Nonempty :=
      ⟨‖oscFn (0, 0)‖, (0, 0), ⟨⟨le_rfl, zero_le⟩, ⟨le_rfl, zero_le⟩⟩, rfl⟩
    have hsup_le : oscErr m ≤ η / 2 := csSup_le hne (by
      rintro _ ⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩
      have hr_le_t : r ≤ t := hr.2.trans (NNReal.coe_le_coe.mp (by
        simp only [NNReal.coe_div, NNReal.coe_natCast]
        exact div_le_self t.coe_nonneg (by exact_mod_cast Nat.succ_pos m)))
      have h0 : ‖oscFn (s, 0)‖ = 0 := by simp [oscFn, min_eq_left hs.2]
      have hdist : dist (s, r) (s, (0 : ℝ≥0)) < δ₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, NNReal.dist_eq, NNReal.coe_zero,
          sub_zero, abs_of_nonneg r.coe_nonneg]
        exact (NNReal.coe_le_coe.mpr hr.2).trans_lt hm_lt
      have hclose := huc (s, r) ⟨hs, ⟨zero_le, hr_le_t⟩⟩ (s, 0) ⟨hs, ⟨le_rfl, zero_le⟩⟩ hdist
      rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (norm_nonneg _)] at hclose
      exact hclose.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hosc_nn m)]
    exact hsup_le.trans_lt (half_lt_self hη)
  have hstep_bound : ∀ m : ℕ,
      ‖spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) (m + 1) ω - X t‖ ≤
        Real.exp (L * Real.exp (L * (t : ℝ)) * (t : ℝ)) *
          ‖sineBasis.galerkinProj (m + 1) u₀ - u₀‖ +
        (1 + L * Real.exp (L * Real.exp (L * (t : ℝ)) * (t : ℝ)) *
          Real.exp (L * (t : ℝ)) * (t : ℝ)) *
          (spdeNoiseGridErr K M hK B ρ t (m + 1) ω + Real.exp (L * (t : ℝ)) * oscErr m) := by
    intro m
    let h : ℝ≥0 := t / ((m + 1 : ℕ) : ℝ≥0)
    have hh_le_t : h ≤ t := NNReal.coe_le_coe.mp (by
      simp only [h, NNReal.coe_div, NNReal.coe_natCast]
      exact div_le_self t.coe_nonneg (by exact_mod_cast Nat.succ_pos m))
    have hsum_mh : ((m + 1 : ℕ) : ℝ) * (h : ℝ) = (t : ℝ) := by
      simp only [h, NNReal.coe_div, NNReal.coe_natCast]
      exact mul_div_cancel₀ _ (by positivity)
    let δm : ℝ := spdeNoiseGridErr K M hK B ρ t (m + 1) ω + Real.exp (L * (t : ℝ)) * oscErr m
    let α : ℝ := L * Real.exp (L * (t : ℝ))
    have hα_nn : 0 ≤ α := by positivity
    let Dm : ℕ → StateSpace := fun j ↦
      spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω -
        spdeNoiseApprox K M hK B ρ t (m + 1) j ω
    let Dt : ℕ → StateSpace := fun j ↦ X (spdeGridPt t (m + 1) j) - z (spdeGridPt t (m + 1) j)
    have hrec : ∀ j ≤ m + 1,
        ‖Dm j - Dt j‖ ≤ (1 + α * (h : ℝ)) ^ j * ‖Dm 0 - Dt 0‖ +
          ((∑ i ∈ Finset.range j, (1 + α * (h : ℝ)) ^ i) * (α * (h : ℝ))) * δm := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_le : j ≤ m + 1 := Nat.le_of_succ_le hj
        let tj := spdeGridPt t (m + 1) j
        have htj_succ : spdeGridPt t (m + 1) (j + 1) = tj + h := spdeGridPt_succ t (m + 1) j
        have hF_shift : Continuous (Function.uncurry fun s x ↦ F (tj + s) x) := hF_cont
        have hDm_succ : Dm (j + 1) = S h (Dm j) +
            ∫ u in (0 : ℝ)..(h : ℝ), S.realOperator ((h : ℝ) - u)
              (F u.toNNReal (spdeDetStep ε δ γ K M hK u.toNNReal
                (spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω))) := by
          have hsol_step := (isMildSemilinearSolution_mildSemilinearSolution S hF_cont hL hF_lip
            (spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω)
            (z := (0 : ℝ≥0 → StateSpace)) continuous_const).eq_at h
          rw [mildSemilinearPicard_apply] at hsol_step
          simp only [Pi.zero_apply, map_zero, sub_self, add_zero] at hsol_step
          change (spdeDetStep ε δ γ K M hK h (spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω) +
              spdeWienerInc B ρ t (m + 1) j ω) -
            (S h (spdeNoiseApprox K M hK B ρ t (m + 1) j ω) +
              spdeWienerInc B ρ t (m + 1) j ω) =
            S h (spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω -
              spdeNoiseApprox K M hK B ρ t (m + 1) j ω) +
            ∫ u in (0 : ℝ)..(h : ℝ), S.realOperator ((h : ℝ) - u)
              (F u.toNNReal (spdeDetStep ε δ γ K M hK u.toNNReal
                (spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω)))
          dsimp [spdeDetStep, S, F] at *; rw [hsol_step, map_sub]; abel
        have hDt_succ : Dt (j + 1) = S h (Dt j) +
            ∫ u in (0 : ℝ)..(h : ℝ), S.realOperator ((h : ℝ) - u)
              (F u.toNNReal (X (tj + u.toNNReal))) := by
          have hsol_shift := (isMildSemilinearSolution_mildSemilinearSolution S hF_shift hL
            (fun u x y ↦ hF_lip (tj + u) x y) (X tj) (z := fun u ↦ z (tj + u) - S u (z tj))
            ((hz_cont.comp (continuous_const.add continuous_id)).sub (hS_orb (z tj)))).eq_at h
          rw [mildSemilinearPicard_of_apply_zero_eq_zero _ _ _ (by simp)] at hsol_shift
          have heq_shift : ∀ u : ℝ≥0,
              mildSemilinearSolution S (fun s x ↦ F (tj + s) x) (X tj)
                (fun s ↦ z (tj + s) - S s (z tj)) u = X (tj + u) := fun u ↦ by
            rw [hX_eq] at *
            exact (mildSemilinearSolution_add S hF_cont hL hF_lip u₀ hz_cont tj u).symm
          simp_rw [heq_shift] at hsol_shift
          change X (spdeGridPt t (m + 1) (j + 1)) - z (spdeGridPt t (m + 1) (j + 1)) =
            S h (X tj - z tj) +
              ∫ u in (0 : ℝ)..(h : ℝ), S.realOperator ((h : ℝ) - u)
                (F u.toNNReal (X (tj + u.toNNReal)))
          rw [htj_succ, hsol_shift, map_sub]; abel
        have hdiff_step : ‖Dm (j + 1) - Dt (j + 1)‖ ≤ ‖Dm j - Dt j‖ +
            L * ∫ u in (0 : ℝ)..(h : ℝ),
              ‖spdeDetStep ε δ γ K M hK u.toNNReal
                (spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω) - X (tj + u.toNNReal)‖ := by
          have hsub_add (a b c d : StateSpace) : (a + b) - (c + d) = (a - c) + (b - d) := by abel
          rw [hDm_succ, hDt_succ, hsub_add, ← map_sub]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · have h1 := (S h).le_opNorm (Dm j - Dt j)
            have h2 := hS_bd.norm_le_mul_exp_max_zero_mul_of_le h.coe_nonneg le_rfl
            rw [S.realOperator_coe, max_self, zero_mul, Real.exp_zero, mul_one] at h2
            exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) h2)
          · let g1 : ℝ≥0 → StateSpace := fun u ↦
              F u (spdeDetStep ε δ γ K M hK u (spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω))
            let g2 : ℝ≥0 → StateSpace := fun u ↦ F u (X (tj + u))
            have hg1 : Continuous fun u : ℝ ↦ S.realOperator ((h : ℝ) - u) (g1 u.toNNReal) := by
              dsimp [g1, S]
              simp_rw [spdeSemigroup_def, HilbertBasis.spectralSemigroup_realOperator]
              exact continuous_spectral_duhamel sineBasis (spdeEigenvalue K M)
                (spdeEigenvalue_nonneg hK M)
                (hF_cont.comp (continuous_real_toNNReal.prodMk
                  ((isMildSemilinearSolution_mildSemilinearSolution S hF_cont hL hF_lip _
                    (z := (0 : ℝ≥0 → StateSpace)) continuous_const).continuous.comp
                    continuous_real_toNNReal))) (h : ℝ)
            have hg2 : Continuous fun u : ℝ ↦ S.realOperator ((h : ℝ) - u) (g2 u.toNNReal) := by
              dsimp [g2, S]
              simp_rw [spdeSemigroup_def, HilbertBasis.spectralSemigroup_realOperator]
              exact continuous_spectral_duhamel sineBasis (spdeEigenvalue K M)
                (spdeEigenvalue_nonneg hK M)
                (hF_cont.comp (continuous_real_toNNReal.prodMk
                  ((continuous_spdeMildSol ε δ γ K M ρ u₀ B ω).comp
                    (continuous_const.add continuous_real_toNNReal)))) (h : ℝ)
            rw [← intervalIntegral.integral_sub (hg1.intervalIntegrable (μ := volume) 0 (h : ℝ))
              (hg2.intervalIntegrable (μ := volume) 0 (h : ℝ)),
              ← intervalIntegral.integral_const_mul]
            refine (intervalIntegral.norm_integral_le_integral_norm h.coe_nonneg).trans
              (intervalIntegral.integral_mono_on h.coe_nonneg
                ((hg1.sub hg2).norm.intervalIntegrable (μ := volume) 0 (h : ℝ))
                ((continuous_const.mul (((isMildSemilinearSolution_mildSemilinearSolution S hF_cont
                  hL hF_lip _ (z := (0 : ℝ≥0 → StateSpace)) continuous_const).continuous.comp
                  continuous_real_toNNReal).sub ((continuous_spdeMildSol ε δ γ K M ρ u₀ B ω).comp
                    (continuous_const.add continuous_real_toNNReal))).norm).intervalIntegrable
                  (μ := volume) 0 (h : ℝ))
                fun u hu ↦ ?_)
            rw [← map_sub]
            have hop := (S.realOperator ((h : ℝ) - u)).le_opNorm (g1 u.toNNReal - g2 u.toNNReal)
            have hnormS := hS_bd.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hu.2) le_rfl
            rw [max_self, zero_mul, Real.exp_zero, mul_one] at hnormS
            exact (hop.trans (mul_le_of_le_one_left (norm_nonneg _) hnormS)).trans
              (hF_lip u.toNNReal _ _)
        have hintegrand_le : ∀ u ∈ Icc (0 : ℝ) (h : ℝ),
            ‖spdeDetStep ε δ γ K M hK u.toNNReal
              (spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω) - X (tj + u.toNNReal)‖ ≤
              Real.exp (L * (t : ℝ)) * (‖Dm j - Dt j‖ + δm) := fun u hu ↦ by
          let uNN := u.toNNReal
          have huNN_le : uNN ≤ h := Real.toNNReal_le_iff_le_coe.mpr hu.2
          have h1 : ‖spdeDetStep ε δ γ K M hK uNN
              (spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω) -
              spdeDetStep ε δ γ K M hK uNN (X tj)‖ ≤
              Real.exp (L * (t : ℝ)) *
                ‖spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω - X tj‖ := by
            have hstab := norm_sub_le_of_isMildSemilinearSolution hS_bd hF_cont hF_cont hL hF_lip
              (z₁ := (0 : ℝ≥0 → StateSpace)) (z₂ := (0 : ℝ≥0 → StateSpace))
              continuous_const continuous_const rfl rfl
              (isMildSemilinearSolution_mildSemilinearSolution S hF_cont hL hF_lip
                (spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω) continuous_const)
              (isMildSemilinearSolution_mildSemilinearSolution S hF_cont hL hF_lip
                (X tj) continuous_const)
              (huNN_le.trans hh_le_t)
            simp only [max_self, zero_mul, Real.exp_zero, one_mul, mul_one, sub_self, norm_zero,
              intervalIntegral.integral_zero, mul_zero,
              Set.Nonempty.image_const (nonempty_Icc.mpr (zero_le (a := t))),
              csSup_singleton, add_zero] at hstab
            exact (hstab.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (NNReal.coe_le_coe.mpr (huNN_le.trans hh_le_t)) hL))
              (norm_nonneg _))).trans_eq (mul_comm _ _)
          have h2 : ‖spdeDetStep ε δ γ K M hK uNN (X tj) - X (tj + uNN)‖ ≤
              Real.exp (L * (t : ℝ)) * oscErr m := by
            have hu_shift : IsMildSemilinearSolution S F (X tj)
                (fun r ↦ z (tj + r) - S r (z tj)) (fun r ↦ X (tj + r)) := by
              have hsol := isMildSemilinearSolution_mildSemilinearSolution S hF_shift hL
                (fun r x y ↦ hF_lip (tj + r) x y) (X tj)
                (z := fun r ↦ z (tj + r) - S r (z tj))
                ((hz_cont.comp (continuous_const.add continuous_id)).sub (hS_orb (z tj)))
              have heq_fn : mildSemilinearSolution S (fun r x ↦ F (tj + r) x) (X tj)
                  (fun r ↦ z (tj + r) - S r (z tj)) = fun r ↦ X (tj + r) := funext fun r ↦ by
                rw [hX_eq]
                exact (mildSemilinearSolution_add S hF_cont hL hF_lip u₀ hz_cont tj r).symm
              rw [heq_fn] at hsol; exact hsol
            have hstab := norm_sub_le_of_isMildSemilinearSolution hS_bd hF_cont hF_cont hL hF_lip
              (z₁ := (0 : ℝ≥0 → StateSpace)) (z₂ := fun r ↦ z (tj + r) - S r (z tj))
              continuous_const
              ((hz_cont.comp (continuous_const.add continuous_id)).sub (hS_orb (z tj)))
              rfl (by simp)
              (isMildSemilinearSolution_mildSemilinearSolution S hF_cont hL hF_lip
                (X tj) continuous_const)
              hu_shift huNN_le
            simp only [max_self, zero_mul, Real.exp_zero, one_mul, mul_one, sub_self, norm_zero,
              intervalIntegral.integral_zero, mul_zero, Pi.zero_apply, zero_sub, norm_neg,
              zero_add, add_zero] at hstab
            have hexp_le : Real.exp (L * (uNN : ℝ)) ≤ Real.exp (L * (t : ℝ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (NNReal.coe_le_coe.mpr (huNN_le.trans hh_le_t)) hL)
            have hsup_osc : sSup ((fun r : ℝ≥0 ↦ ‖z (tj + r) - S r (z tj)‖) '' Icc 0 h) ≤
                oscErr m := by
              refine csSup_le ((nonempty_Icc.mpr zero_le).image _) ?_
              rintro _ ⟨r, hr, rfl⟩
              have htjr_le : tj + r ≤ t := by
                calc tj + r ≤ tj + h := add_le_add_right hr.2 tj
                  _ = spdeGridPt t (m + 1) (j + 1) := htj_succ.symm
                  _ ≤ t := spdeGridPt_le t hj
              have heq_osc : ‖z (tj + r) - S r (z tj)‖ = ‖oscFn (tj, r)‖ := by
                simp [oscFn, min_eq_left htjr_le]
              dsimp only; rw [heq_osc]
              exact le_csSup (((isCompact_Icc.prod isCompact_Icc).image hosc_cont.norm).bddAbove)
                ⟨(tj, r), ⟨⟨zero_le, spdeGridPt_le t hj_le⟩, hr⟩, rfl⟩
            exact (hstab.trans (mul_le_mul hsup_osc hexp_le (Real.exp_pos _).le
              (hosc_nn m))).trans_eq (mul_comm _ _)
          have hYj : ‖spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω - X tj‖ ≤
              ‖Dm j - Dt j‖ + spdeNoiseGridErr K M hK B ρ t (m + 1) ω := by
            have htri := norm_add_le (Dm j - Dt j)
              (spdeNoiseApprox K M hK B ρ t (m + 1) j ω - z tj)
            have hsum_eq : (Dm j - Dt j) +
                (spdeNoiseApprox K M hK B ρ t (m + 1) j ω - z tj) =
                spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω - X tj := by
              dsimp [Dm, Dt]; abel
            rw [hsum_eq] at htri
            exact htri.trans (add_le_add le_rfl (Finset.le_sup'
              (fun i ↦ ‖spdeNoiseApprox K M hK B ρ t (m + 1) i ω -
                spdeStocConv K M ρ B (spdeGridPt t (m + 1) i) ω‖)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le))))
          have htri_main := norm_sub_le_norm_sub_add_norm_sub
            (spdeDetStep ε δ γ K M hK uNN (spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω))
            (spdeDetStep ε δ γ K M hK uNN (X tj)) (X (tj + uNN))
          have hexp_ge1 : 1 ≤ Real.exp (L * (t : ℝ)) :=
            Real.one_le_exp (mul_nonneg hL t.coe_nonneg)
          have hosc_exp : Real.exp (L * (t : ℝ)) * oscErr m ≤
              Real.exp (L * (t : ℝ)) * (Real.exp (L * (t : ℝ)) * oscErr m) := by
            simpa [one_mul] using mul_le_mul_of_nonneg_right hexp_ge1
              (mul_nonneg (Real.exp_pos _).le (hosc_nn m))
          dsimp [δm]
          linarith [mul_le_mul_of_nonneg_left hYj (Real.exp_pos (L * (t : ℝ))).le]
        have hint_le : ∫ u in (0 : ℝ)..(h : ℝ),
            ‖spdeDetStep ε δ γ K M hK u.toNNReal
              (spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) j ω) - X (tj + u.toNNReal)‖ ≤
            (h : ℝ) * (Real.exp (L * (t : ℝ)) * (‖Dm j - Dt j‖ + δm)) := by
          refine (intervalIntegral.integral_mono_on h.coe_nonneg
            ((((isMildSemilinearSolution_mildSemilinearSolution S hF_cont hL hF_lip _
              (z := (0 : ℝ≥0 → StateSpace)) continuous_const).continuous.comp
              continuous_real_toNNReal).sub ((continuous_spdeMildSol ε δ γ K M ρ u₀ B ω).comp
                (continuous_const.add continuous_real_toNNReal))).norm.intervalIntegrable
              (μ := volume) 0 (h : ℝ))
            (intervalIntegrable_const (μ := volume)) hintegrand_le).trans_eq
            (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
        have hstep_one : ‖Dm (j + 1) - Dt (j + 1)‖ ≤
            (1 + α * (h : ℝ)) * ‖Dm j - Dt j‖ + (α * (h : ℝ)) * δm := by
          have hm1 := mul_le_mul_of_nonneg_left hint_le hL
          dsimp [α]; linarith [hdiff_step]
        have hih := mul_le_mul_of_nonneg_left (ih hj_le) (by positivity : 0 ≤ 1 + α * (h : ℝ))
        rw [Finset.sum_range_succ']
        calc ‖Dm (j + 1) - Dt (j + 1)‖
            ≤ (1 + α * (h : ℝ)) * ‖Dm j - Dt j‖ + (α * (h : ℝ)) * δm := hstep_one
          _ ≤ (1 + α * (h : ℝ)) * ((1 + α * (h : ℝ)) ^ j * ‖Dm 0 - Dt 0‖ +
                (∑ i ∈ Finset.range j, (1 + α * (h : ℝ)) ^ i) * (α * (h : ℝ)) * δm) +
                (α * (h : ℝ)) * δm := add_le_add hih le_rfl
          _ = (1 + α * (h : ℝ)) ^ (j + 1) * ‖Dm 0 - Dt 0‖ +
                ((∑ k ∈ Finset.range j, (1 + α * (h : ℝ)) ^ (k + 1) + 1) *
                  (α * (h : ℝ))) * δm := by
              have hsum_pow : (1 + α * (h : ℝ)) * ∑ k ∈ Finset.range j, (1 + α * (h : ℝ)) ^ k =
                  ∑ k ∈ Finset.range j, (1 + α * (h : ℝ)) ^ (k + 1) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ (pow_succ' _ k).symm
              rw [pow_succ', ← hsum_pow]; ring
    have hm1 := hrec (m + 1) le_rfl
    have hpow_exp : ∀ i ≤ m + 1, (1 + α * (h : ℝ)) ^ i ≤ Real.exp (α * (t : ℝ)) := fun i hi ↦ by
      calc (1 + α * (h : ℝ)) ^ i
          ≤ (Real.exp (α * (h : ℝ))) ^ i :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (α * (h : ℝ))]) i
        _ = Real.exp ((i : ℝ) * (α * (h : ℝ))) := (Real.exp_nat_mul _ i).symm
        _ ≤ Real.exp (α * (t : ℝ)) := Real.exp_le_exp.mpr (by
            have hi_le : (i : ℝ) * (h : ℝ) ≤ (t : ℝ) := by
              calc (i : ℝ) * (h : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (h : ℝ) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.coe_nonneg
                _ = (t : ℝ) := hsum_mh
            nlinarith)
    have hsum_le : (∑ i ∈ Finset.range (m + 1), (1 + α * (h : ℝ)) ^ i) * (α * (h : ℝ)) ≤
        Real.exp (α * (t : ℝ)) * (α * (t : ℝ)) := by
      have hs1 : ∑ i ∈ Finset.range (m + 1), (1 + α * (h : ℝ)) ^ i ≤
          ((m + 1 : ℕ) : ℝ) * Real.exp (α * (t : ℝ)) := by
        calc ∑ i ∈ Finset.range (m + 1), (1 + α * (h : ℝ)) ^ i
            ≤ ∑ _ ∈ Finset.range (m + 1), Real.exp (α * (t : ℝ)) :=
              Finset.sum_le_sum fun i hi ↦ hpow_exp i (Nat.le_of_lt (Finset.mem_range.mp hi))
          _ = ((m + 1 : ℕ) : ℝ) * Real.exp (α * (t : ℝ)) := by simp
      calc (∑ i ∈ Finset.range (m + 1), (1 + α * (h : ℝ)) ^ i) * (α * (h : ℝ))
          ≤ (((m + 1 : ℕ) : ℝ) * Real.exp (α * (t : ℝ))) * (α * (h : ℝ)) :=
            mul_le_mul_of_nonneg_right hs1 (by positivity)
        _ = Real.exp (α * (t : ℝ)) * (α * (((m + 1 : ℕ) : ℝ) * (h : ℝ))) := by ring
        _ = Real.exp (α * (t : ℝ)) * (α * (t : ℝ)) := by rw [hsum_mh]
    have hD0 : Dm 0 - Dt 0 = sineBasis.galerkinProj (m + 1) u₀ - u₀ := by
      simp [Dm, Dt, spdeLieTrotter, spdeNoiseApprox, X, z, hz0]
    have hgrid_end : spdeGridPt t (m + 1) (m + 1) = t := spdeGridPt_self t (Nat.succ_ne_zero m)
    have htri_end : ‖spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) (m + 1) ω - X t‖ ≤
        ‖Dm (m + 1) - Dt (m + 1)‖ + spdeNoiseGridErr K M hK B ρ t (m + 1) ω := by
      have htri := norm_add_le (Dm (m + 1) - Dt (m + 1))
        (spdeNoiseApprox K M hK B ρ t (m + 1) (m + 1) ω - z t)
      have heq : (Dm (m + 1) - Dt (m + 1)) +
          (spdeNoiseApprox K M hK B ρ t (m + 1) (m + 1) ω - z t) =
          spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) (m + 1) ω - X t := by
        dsimp [Dm, Dt]; rw [hgrid_end]; abel
      rw [heq] at htri
      refine htri.trans (add_le_add le_rfl ?_)
      have hmem : m + 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (Nat.lt_succ_self _)
      have hle := Finset.le_sup' (fun j ↦ ‖spdeNoiseApprox K M hK B ρ t (m + 1) j ω -
        spdeStocConv K M ρ B (spdeGridPt t (m + 1) j) ω‖) hmem
      rw [hgrid_end] at hle; exact hle
    have hnoise_nn : 0 ≤ spdeNoiseGridErr K M hK B ρ t (m + 1) ω :=
      (norm_nonneg _).trans (Finset.le_sup'
        (fun j ↦ ‖spdeNoiseApprox K M hK B ρ t (m + 1) j ω -
          spdeStocConv K M ρ B (spdeGridPt t (m + 1) j) ω‖)
        (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
    have hδm_nn : 0 ≤ δm := add_nonneg hnoise_nn (mul_nonneg (Real.exp_pos _).le (hosc_nn m))
    have hnoise_le_δ : spdeNoiseGridErr K M hK B ρ t (m + 1) ω ≤ δm := by
      dsimp [δm]; linarith [mul_nonneg (Real.exp_pos (L * (t : ℝ))).le (hosc_nn m)]
    rw [hD0] at hm1
    calc ‖spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) (m + 1) ω - X t‖
        ≤ ‖Dm (m + 1) - Dt (m + 1)‖ + spdeNoiseGridErr K M hK B ρ t (m + 1) ω := htri_end
      _ ≤ ((1 + α * (h : ℝ)) ^ (m + 1) * ‖sineBasis.galerkinProj (m + 1) u₀ - u₀‖ +
            ((∑ i ∈ Finset.range (m + 1), (1 + α * (h : ℝ)) ^ i) * (α * (h : ℝ))) * δm) +
            δm := add_le_add hm1 hnoise_le_δ
      _ ≤ (Real.exp (α * (t : ℝ)) * ‖sineBasis.galerkinProj (m + 1) u₀ - u₀‖ +
            (Real.exp (α * (t : ℝ)) * (α * (t : ℝ))) * δm) + δm :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hpow_exp (m + 1) le_rfl)
            (norm_nonneg _)) (mul_le_mul_of_nonneg_right hsum_le hδm_nn)) le_rfl
      _ = Real.exp (L * Real.exp (L * (t : ℝ)) * (t : ℝ)) *
            ‖sineBasis.galerkinProj (m + 1) u₀ - u₀‖ +
          (1 + L * Real.exp (L * Real.exp (L * (t : ℝ)) * (t : ℝ)) *
            Real.exp (L * (t : ℝ)) * (t : ℝ)) * δm := by dsimp [α]; ring
  -- Squeeze `‖Y^{(m+1)}_{m+1} - X t‖ → 0`
  have hproj_lim : Tendsto (fun m : ℕ ↦ ‖sineBasis.galerkinProj (m + 1) u₀ - u₀‖) atTop (𝓝 0) := by
    have h1 := ((tendsto_add_atTop_iff_nat 1).mpr (sineBasis.tendsto_galerkinProj u₀)).sub_const u₀
    simpa using h1.norm
  have hrhs_lim : Tendsto (fun m : ℕ ↦
      Real.exp (L * Real.exp (L * (t : ℝ)) * (t : ℝ)) *
        ‖sineBasis.galerkinProj (m + 1) u₀ - u₀‖ +
      (1 + L * Real.exp (L * Real.exp (L * (t : ℝ)) * (t : ℝ)) *
        Real.exp (L * (t : ℝ)) * (t : ℝ)) *
        (spdeNoiseGridErr K M hK B ρ t (m + 1) ω + Real.exp (L * (t : ℝ)) * oscErr m))
      atTop (𝓝 0) := by
    have hsum0 := (tendsto_spdeNoiseGridErr (M := M) hK hρ hω t).add
      (hosc_lim.const_mul (Real.exp (L * (t : ℝ))))
    simpa using (hproj_lim.const_mul (Real.exp (L * Real.exp (L * (t : ℝ)) * (t : ℝ)))).add
      (hsum0.const_mul (1 + L * Real.exp (L * Real.exp (L * (t : ℝ)) * (t : ℝ)) *
        Real.exp (L * (t : ℝ)) * (t : ℝ)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hstep_bound hrhs_lim

/-- Filtration adaptedness and `c2Const` energy bound of `spdeLieTrotter`. -/
private lemma memLp_and_integral_spdeLieTrotter_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {K : ℝ} (hK : 0 ≤ K) (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (u₀ : StateSpace) (t : ℝ≥0) (m : ℕ) :
    ∀ j ≤ m,
      StronglyMeasurable[ℱ (spdeGridPt t m j)] (spdeLieTrotter ε δ γ K M hK u₀ B ρ t m j) ∧
      MemLp (spdeLieTrotter ε δ γ K M hK u₀ B ρ t m j) 2 P ∧
      ∫ ω, ‖spdeLieTrotter ε δ γ K M hK u₀ B ρ t m j ω‖ ^ 2 ∂P ≤
        Real.exp (c2Const ε γ K * (spdeGridPt t m j : ℝ)) * ‖u₀‖ ^ 2 +
          trQ ρ * (((t : ℝ) / (m : ℝ)) *
            ∑ i ∈ Finset.range j,
              Real.exp (c2Const ε γ K * (((j - 1 - i : ℕ) : ℝ) * ((t : ℝ) / (m : ℝ))))) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let _ : MeasurableSpace StateSpace := borel StateSpace
  have _ : BorelSpace StateSpace := ⟨rfl⟩
  let h : ℝ≥0 := t / (m : ℝ≥0)
  have hh_coe : (h : ℝ) = (t : ℝ) / (m : ℝ) := by simp [h]
  intro j hj
  induction j with
  | zero =>
    refine ⟨stronglyMeasurable_const, memLp_const _, ?_⟩
    simp only [spdeLieTrotter, spdeGridPt_zero, NNReal.coe_zero, mul_zero, Real.exp_zero,
      one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, integral_const,
      probReal_univ, one_smul]
    have hPN : ‖sineBasis.galerkinProj m u₀‖ ≤ ‖u₀‖ := by
      simpa using (sineBasis.galerkinProj m).le_opNorm u₀ |>.trans
        (mul_le_of_le_one_left (norm_nonneg _) (sineBasis.norm_galerkinProj_le_one m))
    exact pow_le_pow_left₀ (norm_nonneg _) hPN 2
  | succ j ih =>
    have hj_le : j ≤ m := Nat.le_of_succ_le hj
    obtain ⟨hYj_sm, hYj_lp, hYj_bd⟩ := ih hj_le
    let tj := spdeGridPt t m j
    let tj1 := spdeGridPt t m (j + 1)
    have htj1_eq : tj1 = tj + h := spdeGridPt_succ t m j
    have htj_le : tj ≤ tj1 := by rw [htj1_eq]; exact le_self_add
    let U : Ω → StateSpace := fun ω ↦
      spdeDetStep ε δ γ K M hK h (spdeLieTrotter ε δ γ K M hK u₀ B ρ t m j ω)
    let Ξ : Ω → StateSpace := spdeWienerInc B ρ t m j
    have hU_sm_j : StronglyMeasurable[ℱ tj] U :=
      (continuous_spdeDetStep hε hε1 hδ γ hK M h).comp_stronglyMeasurable hYj_sm
    have hU_sm_j1 : StronglyMeasurable[ℱ tj1] U := hU_sm_j.mono (ℱ.mono htj_le)
    have hΞ_sm_j1 : StronglyMeasurable[ℱ tj1] Ξ :=
      Finset.stronglyMeasurable_fun_sum (Finset.range m) fun k _ ↦
        (stronglyMeasurable_const.mul ((hB.isCylindricalPreBrownian.stronglyAdapted k tj1).sub
          ((hB.isCylindricalPreBrownian.stronglyAdapted k tj).mono
            (ℱ.mono htj_le)))).smul_const (sineBasis k)
    have hU_lp : MemLp U 2 P := by
      refine (hYj_lp.norm.const_mul (Real.exp ((c2Const ε γ K / 2) * (h : ℝ)))).mono'
        (hU_sm_j.mono (ℱ.le tj)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      have h1 := norm_spdeDetStep_sub_le hε hε1 hδ γ hK M h
        (spdeLieTrotter ε δ γ K M hK u₀ B ρ t m j ω) 0
      simpa only [spdeDetStep_apply_zero ε δ γ hK M h, sub_zero, Pi.mul_apply] using h1
    have hΞ_lp : MemLp Ξ 2 P :=
      memLp_finsetSum (Finset.range m) fun k _ ↦ by
        have hm1 := hB.isCylindricalPreBrownian.memLp_smul_sub k htj_le
          stronglyMeasurable_const
          (memLp_const (Real.exp (-dirichletEig k * ρ) • sineBasis k))
        exact hm1.ae_eq (Eventually.of_forall fun ω ↦ by dsimp; rw [smul_smul, mul_comm])
    have hΞ_zero : ∫ ω, Ξ ω ∂P = 0 := by
      change ∫ ω, (∑ k ∈ Finset.range m,
          (Real.exp (-dirichletEig k * ρ) * (B k tj1 ω - B k tj ω)) • sineBasis k) ∂P = 0
      rw [integral_finsetSum (Finset.range m) fun k _ ↦ by
        have hfilt := hB.isCylindricalPreBrownian.isFilteredPreBrownianReal k
        exact (((hfilt.integrable_eval tj1).sub
          (hfilt.integrable_eval tj)).const_mul _).smul_const _]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_smul_const, integral_const_mul]
      have hfilt := hB.isCylindricalPreBrownian.isFilteredPreBrownianReal k
      have hlaw := hfilt.hasLaw_sub_of_le htj_le
      have hint0 := hlaw.integral_comp (f := id) measurable_id.aestronglyMeasurable
      simp only [Function.comp_apply, id_eq, integral_id_gaussianReal] at hint0
      change (Real.exp (-dirichletEig k * ρ) * ∫ ω, (B k tj1 - B k tj) ω ∂P) • sineBasis k = 0
      rw [hint0, mul_zero, zero_smul]
    have hind : IndepFun Ξ U P := by
      let φ : (ℕ → ℝ) → StateSpace := fun x ↦
        ∑ k ∈ Finset.range m, (Real.exp (-dirichletEig k * ρ) * x k) • sineBasis k
      have hφ_meas : Measurable φ := (by fun_prop : Continuous φ).measurable
      have hcomap : MeasurableSpace.comap Ξ inferInstance ≤
          MeasurableSpace.comap (fun ω (k : ℕ) ↦ B k tj1 ω - B k tj ω) inferInstance := by
        have heq : Ξ = φ ∘ fun ω (k : ℕ) ↦ B k tj1 ω - B k tj ω := rfl
        rw [heq, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hφ_meas.comap_le
      exact (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right
        (indep_of_indep_of_le_left (hB.isCylindricalPreBrownian.indep_pi_sub htj_le) hcomap)
        hU_sm_j.measurable.comap_le)
    have hΞ_sq_le : ∫ ω, ‖Ξ ω‖ ^ 2 ∂P ≤ trQ ρ * (h : ℝ) := by
      have hparseval : ∀ ω, ‖Ξ ω‖ ^ 2 = ∑ k ∈ Finset.range m,
          Real.exp (-2 * dirichletEig k * ρ) * (B k tj1 ω - B k tj ω) ^ 2 := fun ω ↦ by
        rw [← sineBasis.tsum_norm_sq_inner]
        have htsum : (∑' k : ℕ, ‖⟪sineBasis k, Ξ ω⟫_ℝ‖ ^ 2) =
            ∑ k ∈ Finset.range m, ‖⟪sineBasis k, Ξ ω⟫_ℝ‖ ^ 2 :=
          tsum_eq_sum fun k hk ↦ by
            rw [← sineBasis.repr_apply_apply, repr_spdeWienerInc,
              ite_eq_right_iff.mpr fun hlt ↦ absurd (Finset.mem_range.mpr hlt) hk,
              norm_zero, zero_pow two_ne_zero]
        rw [htsum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← sineBasis.repr_apply_apply, repr_spdeWienerInc,
          ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mp hk) hnot,
          Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
      simp_rw [hparseval]
      rw [integral_finsetSum _ fun k _ ↦ by
        have hm1 := hB.isCylindricalPreBrownian.memLp_smul_sub k htj_le
          stronglyMeasurable_const (memLp_const (1 : ℝ))
        have hm2 : MemLp (fun ω ↦ B k tj1 ω - B k tj ω) 2 P :=
          hm1.ae_eq (Eventually.of_forall fun ω ↦ by simp)
        exact hm2.integrable_sq.const_mul _]
      have hterm_eq : ∀ k ∈ Finset.range m,
          ∫ ω, Real.exp (-2 * dirichletEig k * ρ) * (B k tj1 ω - B k tj ω) ^ 2 ∂P =
            Real.exp (-2 * dirichletEig k * ρ) * (h : ℝ) := fun k _ ↦ by
        rw [integral_const_mul]; congr 1
        have hfilt := hB.isCylindricalPreBrownian.isFilteredPreBrownianReal k
        have hlaw := hfilt.hasLaw_sub_of_le htj_le
        have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
        have hv := variance_eq_sub (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := tj1 - tj) 2)
        simp only [variance_id_gaussianReal, id_eq, integral_id_gaussianReal, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Pi.pow_apply] at hv
        have hsub_nn : ((tj1 - tj : ℝ≥0) : ℝ) = (h : ℝ) := by
          rw [htj1_eq, add_tsub_cancel_left]
        simpa only [Function.comp_apply, Pi.sub_apply, ← hv, hsub_nn] using hcomp
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ h.coe_nonneg
      rw [trQ_def]
      have hs : Summable fun k : ℕ ↦ Real.exp (-2 * dirichletEig k * ρ) :=
        (summable_exp_neg_dirichletEig (mul_pos two_pos hρ)).congr fun k ↦ by congr 1; ring
      exact hs.sum_le_tsum (Finset.range m) fun _ _ ↦ (Real.exp_pos _).le
    refine ⟨hU_sm_j1.add hΞ_sm_j1, hU_lp.add hΞ_lp, ?_⟩
    change ∫ ω, ‖U ω + Ξ ω‖ ^ 2 ∂P ≤ _
    rw [integral_norm_add_sq_of_indepFun hind hU_lp hΞ_lp hΞ_zero]
    have hU_sq_le : ∫ ω, ‖U ω‖ ^ 2 ∂P ≤
        Real.exp (c2Const ε γ K * (h : ℝ)) *
          ∫ ω, ‖spdeLieTrotter ε δ γ K M hK u₀ B ρ t m j ω‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      exact integral_mono hU_lp.norm.integrable_sq (hYj_lp.norm.integrable_sq.const_mul _)
        fun ω ↦ norm_spdeDetStep_sq_le_c2 hε hε1 hδ γ hK M h _
    have hstep1 := add_le_add
      (hU_sq_le.trans (mul_le_mul_of_nonneg_left hYj_bd (Real.exp_pos _).le)) hΞ_sq_le
    refine hstep1.trans_eq ?_
    rw [spdeGridPt_succ t m j, NNReal.coe_add, hh_coe]
    have hexp_add : Real.exp (c2Const ε γ K * ((t : ℝ) / (m : ℝ))) *
        Real.exp (c2Const ε γ K * (spdeGridPt t m j : ℝ)) =
        Real.exp (c2Const ε γ K * ((spdeGridPt t m j : ℝ) + (t : ℝ) / (m : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsum_shift : Real.exp (c2Const ε γ K * ((t : ℝ) / (m : ℝ))) *
        ∑ i ∈ Finset.range j,
          Real.exp (c2Const ε γ K * (((j - 1 - i : ℕ) : ℝ) * ((t : ℝ) / (m : ℝ)))) + 1 =
        ∑ i ∈ Finset.range (j + 1),
          Real.exp (c2Const ε γ K * (((j + 1 - 1 - i : ℕ) : ℝ) * ((t : ℝ) / (m : ℝ)))) := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, zero_mul,
         mul_zero, Real.exp_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < j := Finset.mem_range.mp hi
      rw [← Real.exp_add]; congr 1
      have hnat : ((j - i : ℕ) : ℝ) = ((j - 1 - i : ℕ) : ℝ) + 1 := by
        have h1 : j - i = (j - 1 - i) + 1 := by omega
        exact_mod_cast h1
      rw [hnat]; ring
    linear_combination (‖u₀‖ ^ 2) * hexp_add + (trQ ρ * ((t : ℝ) / (m : ℝ))) * hsum_shift

/-- `L²(P)` membership of `spdeMildSol ε δ γ K M ρ u₀ B t` and sharp `c2Const` energy bound. -/
theorem memLp_and_integral_norm_sq_spdeMildSol_le_c2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {K : ℝ} (hK : 0 ≤ K) (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (u₀ : StateSpace) (t : ℝ≥0) :
    MemLp (spdeMildSol ε δ γ K M ρ u₀ B t) 2 P ∧
      ∫ ω, ‖spdeMildSol ε δ γ K M ρ u₀ B t ω‖ ^ 2 ∂P ≤
        ‖u₀‖ ^ 2 * Real.exp (c2Const ε γ K * (t : ℝ)) +
          trQ ρ * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c2Const ε γ K * ((t : ℝ) - s)) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let C₂ : ℝ := c2Const ε γ K
  let Bseq : ℕ → ℝ := fun m ↦
    Real.exp (C₂ * (t : ℝ)) * ‖u₀‖ ^ 2 +
      trQ ρ * (((t : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        ∑ i ∈ Finset.range (m + 1),
          Real.exp (C₂ * (((m - i : ℕ) : ℝ) * ((t : ℝ) / ((m + 1 : ℕ) : ℝ)))))
  have hB_lim : Tendsto Bseq atTop
      (𝓝 (‖u₀‖ ^ 2 * Real.exp (C₂ * (t : ℝ)) +
        trQ ρ * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (C₂ * ((t : ℝ) - s)))) := by
    dsimp [Bseq]
    rw [mul_comm (‖u₀‖ ^ 2)]
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
      have hfactor : (fun m : ℕ ↦ ((t : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          ∑ i ∈ Finset.range (m + 1),
            Real.exp (C₂ * (((m - i : ℕ) : ℝ) * ((t : ℝ) / ((m + 1 : ℕ) : ℝ))))) =
          fun m : ℕ ↦ Real.exp (-C₂ * ((t : ℝ) / ((m + 1 : ℕ) : ℝ))) *
            ((t : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (m + 1),
              Real.exp (C₂ * ((t : ℝ) - ((i : ℝ) / ((m + 1 : ℕ) : ℝ)) * (t : ℝ))))) := by
        ext m
        have hcoe_div : (t : ℝ) / ((m + 1 : ℕ) : ℝ) = (t : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ :=
          div_eq_mul_inv _ _
        rw [hcoe_div, show Real.exp (-C₂ * ((t : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹)) *
            ((t : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (m + 1),
              Real.exp (C₂ * ((t : ℝ) - ((i : ℝ) / ((m + 1 : ℕ) : ℝ)) * (t : ℝ))))) =
            ((t : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹) * (Real.exp (-C₂ * ((t : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹)) *
              ∑ i ∈ Finset.range (m + 1),
                Real.exp (C₂ * ((t : ℝ) - ((i : ℝ) / ((m + 1 : ℕ) : ℝ)) * (t : ℝ)))) by ring]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← Real.exp_add]; congr 1
        have hsub : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := Nat.cast_sub hi_le
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hsub]; push_cast; field_simp [hm1_ne]; ring
      rw [hfactor]
      have hexp1 : Tendsto (fun m : ℕ ↦ Real.exp (-C₂ * ((t : ℝ) / ((m + 1 : ℕ) : ℝ))))
          atTop (𝓝 1) := by
        have hdiv0 : Tendsto (fun m : ℕ ↦ -C₂ * ((t : ℝ) / ((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))).const_mul (-C₂)
        exact (Real.continuous_exp.tendsto' 0 1 Real.exp_zero).comp hdiv0
      let H : ℝ → ℝ := fun u ↦ Real.exp (C₂ * ((t : ℝ) - u * (t : ℝ)))
      have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1) := (by fun_prop : Continuous H).continuousOn
      have hriem := ((TauCeti.PDE.tendsto_riemannSum_range_zero_one hH_cont).comp
        (tendsto_add_atTop_nat 1)).const_mul (t : ℝ)
      have hint_eq : (t : ℝ) * (∫ u in (0 : ℝ)..1, H u) =
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (C₂ * ((t : ℝ) - s)) := by
        have hcomp := intervalIntegral.integral_comp_mul_right
          (fun s : ℝ ↦ Real.exp (C₂ * ((t : ℝ) - s))) ht_pos.ne' (a := (0 : ℝ)) (b := 1)
        simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
        dsimp [H]
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
      rw [← hint_eq] at *
      simpa [one_mul] using hexp1.mul hriem
  have hsm_X : AEStronglyMeasurable (spdeMildSol ε δ γ K M ρ u₀ B t) P :=
    ((stronglyAdapted_spdeMildSol hB ε δ γ K M ρ u₀ t).mono (ℱ.le t)).aestronglyMeasurable
  obtain ⟨hint_sq, hbd_sq⟩ := integrable_and_integral_le_of_ae_tendsto
    (f := fun m ω ↦ ‖spdeLieTrotter ε δ γ K M hK u₀ B ρ t (m + 1) (m + 1) ω‖ ^ 2)
    (g := fun ω ↦ ‖spdeMildSol ε δ γ K M ρ u₀ B t ω‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
    (fun m ↦ (memLp_and_integral_spdeLieTrotter_le hB hε hε1 hδ γ hK M hρ u₀ t
      (m + 1) (m + 1) le_rfl).2.1.norm.integrable_sq)
    (hsm_X.norm.pow 2)
    (fun m ↦ by
      have hm_bd := (memLp_and_integral_spdeLieTrotter_le hB hε hε1 hδ γ hK M hρ u₀ t
        (m + 1) (m + 1) le_rfl).2.2
      rw [spdeGridPt_self t (Nat.succ_ne_zero m)] at hm_bd
      simpa only [Bseq, C₂, Nat.add_sub_cancel] using hm_bd) hB_lim (by
      filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
      exact ((tendsto_spdeLieTrotter ε δ γ hK M hρ u₀ hω t).norm).pow 2)
  have hmemLp : MemLp (spdeMildSol ε δ γ K M ρ u₀ B t) 2 P := by
    rw [← integrable_norm_rpow_iff hsm_X two_ne_zero ENNReal.ofNat_ne_top]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hint_sq
  exact ⟨hmemLp, hbd_sq⟩

/-- `L²(P)` membership of `spdeMildSol`. -/
theorem memLp_spdeMildSol_two {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ} (hB : IsNormalCylindricalBrownian ℱ B P)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (γ : ℝ) {K : ℝ} (hK : 0 ≤ K) (M : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (u₀ : StateSpace) (t : ℝ≥0) :
    MemLp (spdeMildSol ε δ γ K M ρ u₀ B t) 2 P :=
  (memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB hε hε1 hδ γ hK M hρ u₀ t).1
theorem c2Const_le_c1Const {ε : ℝ} (hε : 0 < ε) (γ K : ℝ) : c2Const ε γ K ≤ c1Const ε γ K := by
  rw [c2Const_def, c1Const_def]; linarith [inv_pos.mpr hε]
/-- Unconditional integral form of Theorem 3.2. -/
theorem integral_norm_sq_spdeMildSol_le_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (γ : ℝ) {K : ℝ} (hK : 0 ≤ K) (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (u₀ : StateSpace) (t : ℝ≥0) :
    ∫ ω, ‖spdeMildSol ε δ γ K M ρ u₀ B t ω‖ ^ 2 ∂P ≤
      ‖u₀‖ ^ 2 * Real.exp (c1Const ε γ K * (t : ℝ)) +
        trQ ρ * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c1Const ε γ K * ((t : ℝ) - s)) := by
  have hc2 := (memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB hε hε1 hδ γ hK M hρ u₀ t).2
  have hle := c2Const_le_c1Const hε γ K
  have htr_nn : 0 ≤ trQ ρ := by rw [trQ_def]; exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  refine hc2.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ htr_nn))
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle t.coe_nonneg)) (sq_nonneg _)
  · exact intervalIntegral.integral_mono_on t.coe_nonneg
      ((by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (c2Const ε γ K * ((t : ℝ) - s))).intervalIntegrable (μ := volume) 0 (t : ℝ))
      ((by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (c1Const ε γ K * ((t : ℝ) - s))).intervalIntegrable (μ := volume) 0 (t : ℝ))
      fun s hs ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hs.2))

/-- **Theorem 3.2 (`\label{thm:3.2}`, `tex:528-537`)**: for every `u₀ ∈ L²((0, 1))`, `t ≥ 0`, and
`c1Const ε γ K ≠ 0` (covering both the paper's `C₁ > 0` regime at `L570` and `C₁ < 0`),
`E[‖X(t)‖_{L²}²] ≤ ‖u₀‖_{L²}² e^{C₁ t} + (Tr(Q_ρ) / C₁)(e^{C₁ t} - 1)`. -/
theorem integral_norm_sq_spdeMildSol_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {K : ℝ} (hK : 0 ≤ K) (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (u₀ : StateSpace) (t : ℝ≥0) (hC1 : c1Const ε γ K ≠ 0) :
    ∫ ω, ‖spdeMildSol ε δ γ K M ρ u₀ B t ω‖ ^ 2 ∂P ≤
      ‖u₀‖ ^ 2 * Real.exp (c1Const ε γ K * (t : ℝ)) +
        (trQ ρ / c1Const ε γ K) * (Real.exp (c1Const ε γ K * (t : ℝ)) - 1) := by
  refine (integral_norm_sq_spdeMildSol_le_integral hB hε hε1 hδ γ hK M hρ u₀ t).trans_eq ?_
  congr 1
  let C₁ : ℝ := c1Const ε γ K
  have hGd : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
      HasDerivAt (fun r : ℝ ↦ -C₁⁻¹ * Real.exp (C₁ * ((t : ℝ) - r)))
        (Real.exp (C₁ * ((t : ℝ) - s))) s := fun s _ ↦ by
    have hd := ((((hasDerivAt_id s).const_sub (t : ℝ)).const_mul C₁).exp).const_mul (-C₁⁻¹)
    dsimp only [id] at hd
    exact hd.congr_deriv (by field_simp [C₁, hC1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (C₁ * ((t : ℝ) - s))).intervalIntegrable _ _)]
  rw [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  dsimp [C₁]; field_simp [hC1]; ring

/-! ### 5. Synchronous nonlinear-to-OU pathwise coupling -/

/-- Global pathwise `L²` bound between `spdeMildSol ε δ γ K M ρ u₀ B t ω` and its linear OU
counterpart `Z(s, ω) = spdeMildSol 1 δ (γ + ε - 1) K M ρ u₀ B s ω`:
`‖X(t) - Z(t)‖² ≤ ∫_0^t exp((c2Const ε γ K + 1)(t - s)) * ‖F_ε(Z(s)) - F_1(Z(s))‖² ds`. -/
theorem norm_spdeMildSol_sub_linear_sq_le {Ω : Type*} {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (γ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (M ρ : ℝ) (u₀ : StateSpace) (B : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    let Z : ℝ≥0 → StateSpace := fun s ↦ spdeMildSol 1 δ (γ + ε - 1) K M ρ u₀ B s ω
    ‖spdeMildSol ε δ γ K M ρ u₀ B t ω - Z t‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((c2Const ε γ K + 1) * ((t : ℝ) - s)) *
        ‖spdeDriftOp ε δ γ K (Z s.toNNReal) -
          spdeDriftOp 1 δ (γ + ε - 1) K (Z s.toNNReal)‖ ^ 2 := by
  dsimp only
  let X : ℝ≥0 → StateSpace := fun s ↦ spdeMildSol ε δ γ K M ρ u₀ B s ω
  let Z : ℝ≥0 → StateSpace := fun s ↦ spdeMildSol 1 δ (γ + ε - 1) K M ρ u₀ B s ω
  have hX := isMildSemilinearSolution_spdeMildSol ε δ γ hK M ρ u₀ B ω
  have hZ := isMildSemilinearSolution_spdeMildSol 1 δ (γ + ε - 1) hK M ρ u₀ B ω
  let w : ℝ → StateSpace := fun s ↦ X s.toNNReal - Z s.toNNReal
  let f : ℝ → StateSpace := fun s ↦
    spdeDriftOp ε δ γ K (X s.toNNReal) - spdeDriftOp 1 δ (γ + ε - 1) K (Z s.toNNReal)
  have hF1 : Continuous (spdeDriftOp ε δ γ K) :=
    (continuous_spdeDriftOp ε δ γ K).comp ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)
  have hF2 : Continuous (spdeDriftOp 1 δ (γ + ε - 1) K) :=
    (continuous_spdeDriftOp 1 δ (γ + ε - 1) K).comp
      ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)
  have hw_eq : ∀ τ : ℝ, 0 ≤ τ → w τ =
      sineBasis.spectralSemigroupOp (spdeEigenvalue K M) (spdeEigenvalue_nonneg hK M) τ (w 0) +
      ∫ s in (0 : ℝ)..τ,
        sineBasis.spectralSemigroupOp (spdeEigenvalue K M) (spdeEigenvalue_nonneg hK M)
          (τ - s) (f s) := fun τ hτ ↦ by
    have h1 := hX.eq_at τ.toNNReal; have h2 := hZ.eq_at τ.toNNReal
    rw [mildSemilinearPicard_apply] at h1 h2
    have hc1 : Continuous fun s : ℝ ↦
        spdeDriftOp ε δ γ K (spdeMildSol ε δ γ K M ρ u₀ B s.toNNReal ω) :=
      hF1.comp (hX.continuous.comp continuous_real_toNNReal)
    have hc2 : Continuous fun s : ℝ ↦
        spdeDriftOp 1 δ (γ + ε - 1) K (spdeMildSol 1 δ (γ + ε - 1) K M ρ u₀ B s.toNNReal ω) :=
      hF2.comp (hZ.continuous.comp continuous_real_toNNReal)
    have hi1 := (continuous_spectral_duhamel sineBasis (spdeEigenvalue K M)
      (spdeEigenvalue_nonneg hK M) hc1 τ).intervalIntegrable (μ := volume) 0 τ
    have hi2 := (continuous_spectral_duhamel sineBasis (spdeEigenvalue K M)
      (spdeEigenvalue_nonneg hK M) hc2 τ).intervalIntegrable (μ := volume) 0 τ
    dsimp [w, f, X, Z]; rw [Real.toNNReal_zero, hX.apply_zero, hZ.apply_zero, h1, h2]
    simp only [spdeSemigroup_def, HilbertBasis.spectralSemigroup_apply,
      HilbertBasis.spectralSemigroup_realOperator, Real.coe_toNNReal τ hτ, map_sub]
    rw [intervalIntegral.integral_sub hi1 hi2]; abel
  let α : ℝ := -(c2Const ε γ K + 1)
  let g : ℝ → ℝ := fun s ↦
    ‖spdeDriftOp ε δ γ K (Z s.toNNReal) - spdeDriftOp 1 δ (γ + ε - 1) K (Z s.toNNReal)‖ ^ 2
  have hbound := spectral_duhamel_energy_bound sineBasis (spdeEigenvalue K M)
    (spdeEigenvalue_nonneg hK M) (lam := 0) (α := α)
    (fun k ↦ spdeEigenvalue_nonneg hK M k) le_rfl
    ((hX.continuous.sub hZ.continuous).comp continuous_real_toNNReal)
    ((hF1.comp (hX.continuous.comp continuous_real_toNNReal)).sub
      (hF2.comp (hZ.continuous.comp continuous_real_toNNReal)))
    hw_eq
    (((hF1.comp (hZ.continuous.comp continuous_real_toNNReal)).sub
      (hF2.comp (hZ.continuous.comp continuous_real_toNNReal))).norm.pow 2)
    (fun τ _ ↦ by
      let rem := spdeDriftOp ε δ γ K (Z τ.toNNReal) -
        spdeDriftOp 1 δ (γ + ε - 1) K (Z τ.toNNReal)
      have hsplit : ⟪w τ, f τ⟫_ℝ =
          ⟪w τ, spdeDriftOp ε δ γ K (X τ.toNNReal) - spdeDriftOp ε δ γ K (Z τ.toNNReal)⟫_ℝ +
          ⟪w τ, rem⟫_ℝ := by
        rw [← inner_add_right]; congr 1; dsimp [f, rem]; abel
      have hdiss := inner_sub_spdeDriftOp_sub_le hε hε1 hδ γ K (X τ.toNNReal) (Z τ.toNNReal)
      have hcs := real_inner_le_norm (w τ) rem
      have hyoung : 2 * (‖w τ‖ * ‖rem‖) ≤ ‖w τ‖ ^ 2 + ‖rem‖ ^ 2 := by
        nlinarith [sq_nonneg (‖w τ‖ - ‖rem‖)]
      dsimp [α, g, w, rem] at hdiss hcs hyoung hsplit ⊢
      rw [c2Const_def]; linarith)
    t.coe_nonneg
  dsimp [w, X, Z] at hbound
  simp only [Real.toNNReal_coe, Real.toNNReal_zero, hX.apply_zero, hZ.apply_zero, sub_self,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hbound
  have hrhs : Real.exp (α * (t : ℝ)) *
      (∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((c2Const ε γ K + 1) * ((t : ℝ) - s)) * g s) =
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (α * s) * g s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; dsimp [α]; ring
  exact le_of_mul_le_mul_left (hbound.trans_eq hrhs.symm) (Real.exp_pos (α * (t : ℝ)))

/-- Exact agreement `spdeMildSol ε δ γ K M ρ u₀ B t ω = spdeMildSol 1 δ (γ + ε - 1) K M ρ u₀ B t ω`
whenever the linear OU comparison trajectory `Z` stays a.e. within `[-1 + δ, 1 - δ]` on `[0, t]`. -/
theorem spdeMildSol_eq_linear_of_ae_abs_le {Ω : Type*} {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (γ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (M ρ : ℝ) (u₀ : StateSpace) (B : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) {t : ℝ≥0}
    (hZ_le : ∀ s ≤ t, ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      |spdeMildSol 1 δ (γ + ε - 1) K M ρ u₀ B s ω x| ≤ 1 - δ) :
    spdeMildSol ε δ γ K M ρ u₀ B t ω =
      spdeMildSol 1 δ (γ + ε - 1) K M ρ u₀ B t ω := by
  let Z : ℝ≥0 → StateSpace := fun s ↦ spdeMildSol 1 δ (γ + ε - 1) K M ρ u₀ B s ω
  have hbd := norm_spdeMildSol_sub_linear_sq_le hε hε1 hδ γ hK M ρ u₀ B ω t
  dsimp only at hbd
  have hzero : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((c2Const ε γ K + 1) * ((t : ℝ) - s)) *
      ‖spdeDriftOp ε δ γ K (Z s.toNNReal) -
        spdeDriftOp 1 δ (γ + ε - 1) K (Z s.toNNReal)‖ ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ ?_),
      intervalIntegral.integral_zero]
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hs_le : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hdrift : spdeDriftOp ε δ γ K (Z s.toNNReal) =
        spdeDriftOp 1 δ (γ + ε - 1) K (Z s.toNNReal) := by
      apply Lp.ext
      filter_upwards [spdeDriftOp_ae_eq hε hε1 hδ γ K (Z s.toNNReal),
        spdeDriftOp_ae_eq zero_lt_one le_rfl hδ (γ + ε - 1) K (Z s.toNNReal),
        hZ_le s.toNNReal hs_le] with x h1 h2 hx
      rw [h1, h2, spdeDriftFun_eq_linear_of_abs_le hε hδ hδ1 hx, spdeDriftFun_apply,
        drift_one δ (γ + ε - 1) hδ]; ring
    simp [hdrift]
  rw [hzero] at hbd
  have hnorm0 : ‖spdeMildSol ε δ γ K M ρ u₀ B t ω - Z t‖ = 0 := by
    nlinarith [norm_nonneg (spdeMildSol ε δ γ K M ρ u₀ B t ω - Z t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end

end Papers.arxiv_2510_01950
