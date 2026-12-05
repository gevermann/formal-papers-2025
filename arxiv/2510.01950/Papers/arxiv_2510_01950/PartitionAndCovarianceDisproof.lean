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

public import Papers.arxiv_2510_01950.LogSobolevDisproofs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

/-!
# Partition Function Invariance and Two-Point Covariance Disproof (Sections 5.1–5.2)

This module formalizes Section 5.1 (`\label{sec:6.1}`, `tex:1329-1400`) and Theorem 5.2 in
Section 5.2 (`\label{sec:5.2}`, `tex:1401-1467`) of Kaiyuan Cui and Fuzhou Gong
(`arXiv:2510.01950v1`):

1. **§5.1 Periodic 1D Ising Hamiltonian and Continuum Action**:
   `isingNext`, `isingHamiltonian`, `discretePeriodicGrad`, `isingHamiltonian_eq_discreteGrad`,
   `continuumAction`, and `renormPartitionFun`.
2. **§5.1 Theorem 5.1 (`\label{thm:6.1}`, `tex:1362-1368`)**:
   `exists_renorm_free_energy_eq_one_of_dissipative` and `exists_renorm_partition_invariant`,
   proving invariance of the renormalized partition function `\mathcal{Z}(T) = 1` under the
   renormalization relation `(4.18)` via upper bound `≤ 1`, Jensen's inequality, and the moment
   estimates of Theorems 3.2 and 3.4.
3. **§5.2 Disproof of Theorem 5.2 (`\label{thm:6.3}`, `tex:1445-1451`)**:
   `not_thm_6_3_covariance_bound`, refuting the claimed uniform two-point covariance inequality.
-/

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2510_01950

public section

/-! ### 1. Periodic 1D Ising Hamiltonian -/

/-- Periodic right-shift `i ↦ (i + 1) mod N` on `Fin N` (`σ_{N+1} = σ_1`, `tex:1335`). -/
@[expose]
def isingNext {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Periodic left-shift `i ↦ (i + N - 1) mod N` on `Fin N`. -/
@[expose]
def isingPrev {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Periodic shift `isingNext` as an explicit permutation `Fin N ≃ Fin N`. -/
@[expose]
def isingNextEquiv (N : ℕ) [NeZero N] : Fin N ≃ Fin N where
  toFun := isingNext
  invFun := isingPrev
  left_inv i := by
    have hN : 0 < N := NeZero.pos N
    ext; dsimp [isingNext, isingPrev]
    by_cases hi : i.1 + 1 = N
    · rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hlt : i.1 + 1 < N := by omega
      rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + N - 1 = i.1 + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv i := by
    have hN : 0 < N := NeZero.pos N
    ext; dsimp [isingNext, isingPrev]
    by_cases hi0 : i.1 = 0
    · have hmod : (0 + N - 1) % N = N - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hi0, hmod, show N - 1 + 1 = N by omega, Nat.mod_self]
    · have hmod : (i.1 + N - 1) % N = i.1 - 1 := by
        rw [show i.1 + N - 1 = (i.1 - 1) + N by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]

/-- 1D nearest-neighbor periodic Ising Hamiltonian `\mathcal{H}(σ)` (`\label{eq:ising}`,
`tex:1333`). -/
@[expose]
noncomputable def isingHamiltonian {N : ℕ} [NeZero N] (K γ : ℝ) (σ : Fin N → ℝ) : ℝ :=
  -K * (∑ i : Fin N, σ i * σ (isingNext i)) + (γ / 2) * ∑ i : Fin N, (σ i) ^ 2

/-- Periodic discrete gradient `(∂σ)_i = σ_i - σ_{i+1}` (`tex:1342`). -/
@[expose]
def discretePeriodicGrad {N : ℕ} [NeZero N] (σ : Fin N → ℝ) (i : Fin N) : ℝ :=
  σ i - σ (isingNext i)

/-- Discrete-gradient rewrite of the periodic 1D Ising Hamiltonian (`\label{eq:discreteham}`,
`tex:1345-1348`):
`\mathcal{H}(σ) = (1/2) K ∑_i |∂σ_i|² + ((γ - 2K)/2) ∑_i σ_i²`. -/
theorem isingHamiltonian_eq_discreteGrad {N : ℕ} [NeZero N] (K γ : ℝ) (σ : Fin N → ℝ) :
    isingHamiltonian K γ σ =
      (1 / 2) * K * (∑ i : Fin N, (discretePeriodicGrad σ i) ^ 2) +
        ((γ - 2 * K) / 2) * ∑ i : Fin N, (σ i) ^ 2 := by
  have hshift : (∑ i : Fin N, (σ (isingNext i)) ^ 2) = ∑ i : Fin N, (σ i) ^ 2 :=
    Fintype.sum_equiv (isingNextEquiv N) (fun i ↦ (σ (isingNext i)) ^ 2)
      (fun i ↦ (σ i) ^ 2) fun _ ↦ rfl
  have hexp : (∑ i : Fin N, (discretePeriodicGrad σ i) ^ 2) =
      (∑ i : Fin N, (σ i) ^ 2) - 2 * (∑ i : Fin N, σ i * σ (isingNext i)) +
        ∑ i : Fin N, (σ (isingNext i)) ^ 2 := by
    have hpt : ∀ i : Fin N, (discretePeriodicGrad σ i) ^ 2 =
        ((σ i) ^ 2 - 2 * (σ i * σ (isingNext i))) + (σ (isingNext i)) ^ 2 := fun i ↦ by
      dsimp [discretePeriodicGrad]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [isingHamiltonian, hexp, hshift]
  ring

/-! ### 2. Continuum Action, Partition Function, and Theorem 5.1 -/

/-- Continuum Ginzburg–Landau/Ising action
`\mathcal{S}(v) = (K/2) ∫₀¹ |∂_x v(x)|² dx + ((γ - 2K)/2) ∫₀¹ v(x)² dx` (`tex:1352`). -/
@[expose]
noncomputable def continuumAction (K γ : ℝ) (v : ℝ → ℝ) : ℝ :=
  (K / 2) * (∫ x in (0 : ℝ)..1, (deriv v x) ^ 2) +
    ((γ - 2 * K) / 2) * ∫ x in (0 : ℝ)..1, (v x) ^ 2

/-- Renormalized SPDE partition function
`\mathcal{Z}(T) = E[exp(G - \mathcal{S}_{\hat{K}, \hat{γ}}(X(T)))]` (`\label{eq:conparti}`,
`tex:1357-1359`). -/
@[expose]
noncomputable def renormPartitionFun {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    (G K γ : ℝ) (X : Ω → ℝ → ℝ) : ℝ :=
  ∫ ω, Real.exp (G - continuumAction K γ (X ω)) ∂P

/-- Parseval `L²` identity `∫₀¹ (sineSeriesEval v x)² dx = ‖v‖²` for smooth Dirichlet states. -/
theorem integral_sineSeriesEval_sq_eq_norm_sq {v : StateSpace} (hv : IsSmoothDirichletState v) :
    ∫ x in (0 : ℝ)..1, (sineSeriesEval v x) ^ 2 = ‖v‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← real_inner_self_eq_norm_sq, L2.inner_def v v]
  refine integral_congr_ae ((sineSeriesEval_ae_eq (hv 1)).mono fun x hx ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hx, sq]

private lemma exp_integral_le_integral_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P)
    (hexp : Integrable (fun ω ↦ Real.exp (Y ω)) P) :
    Real.exp (∫ ω, Y ω ∂P) ≤ ∫ ω, Real.exp (Y ω) ∂P := by
  let m : ℝ := ∫ ω, Y ω ∂P
  have hpt : ∀ ω : Ω, 1 + (Y ω - m) ≤ Real.exp (-m) * Real.exp (Y ω) := fun ω ↦ by
    calc 1 + (Y ω - m) = (Y ω - m) + 1 := by ring
      _ ≤ Real.exp (Y ω - m) := Real.add_one_le_exp (Y ω - m)
      _ = Real.exp (-m) * Real.exp (Y ω) := by
          rw [← Real.exp_add]; congr 1; ring
  have hint_lhs : Integrable (fun ω ↦ 1 + (Y ω - m)) P :=
    (integrable_const (1 : ℝ)).add (hY.sub (integrable_const m))
  have hint_le := integral_mono hint_lhs (hexp.const_mul (Real.exp (-m))) hpt
  have hlhs_eval : ∫ ω, (1 + (Y ω - m)) ∂P = 1 := by
    have hsub : Integrable (fun ω ↦ Y ω - m) P := hY.sub (integrable_const m)
    rw [integral_add (integrable_const 1) hsub, integral_sub hY (integrable_const m),
      integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul]
    dsimp [m]; ring
  rw [hlhs_eval, integral_const_mul] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (Real.exp_pos m).le
  have hexp_cancel : Real.exp m * (Real.exp (-m) * ∫ ω, Real.exp (Y ω) ∂P) =
      ∫ ω, Real.exp (Y ω) ∂P := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rwa [mul_one, hexp_cancel] at hmul

/-- **Theorem 5.1 (Fixed-Scale Core, `tex:1362-1397`)**:
for any dissipative parameter tuple (`0 < ε ≤ 1`, `0 < δ`, `0 < K`, `2 * K ≤ γ`, `M ≠ 0`,
`0 < ρ`, `c2Const ε γ K ≤ 0`), there exists a nonnegative free-energy constant `G ≥ 0` such that
`renormPartitionFun P G K γ (spdePointwise ε δ γ K M ρ u₀ B T) = 1`. -/
theorem exists_renorm_free_energy_eq_one_of_dissipative {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {ε δ γ K M ρ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hK : 0 < K) (hγK : 2 * K ≤ γ) (hM : M ≠ 0) (hρ : 0 < ρ)
    (hc2 : c2Const ε γ K ≤ 0) {u : ℝ → ℝ} (hu : IsCompactlySupportedSmooth01 u) (T : ℝ≥0) :
    ∃ G : ℝ, 0 ≤ G ∧
      renormPartitionFun P G K γ
        (spdePointwise ε δ γ K M ρ (toStateSpaceOfCont u hu.contDiff.continuous) B T) = 1 := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let u₀ : StateSpace := toStateSpaceOfCont u hu.contDiff.continuous
  let X : Ω → ℝ → ℝ := spdePointwise ε δ γ K M ρ u₀ B T
  have hD_int := (integral_deriv_spdePointwise_sq_and_pow_four_le hB hε hε1 hδ γ hK hM hρ hc2
    hu T).1
  have hL2_lp := (memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB hε hε1 hδ γ hK.le M hρ u₀ T).1
  have hL2_ae : (fun ω ↦ ∫ x in (0 : ℝ)..1, (X ω x) ^ 2) =ᵐ[P]
      fun ω ↦ ‖spdeMildSol ε δ γ K M ρ u₀ B T ω‖ ^ 2 := by
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    have hsm := isSmoothDirichletState_spdeMildSol hε hε1 hδ γ hK hM hρ
      (isSmoothDirichletState_toStateSpaceOfCont hu) hω T
    exact integral_sineSeriesEval_sq_eq_norm_sq hsm
  have hL2_int : Integrable (fun ω ↦ ∫ x in (0 : ℝ)..1, (X ω x) ^ 2) P :=
    hL2_lp.norm.integrable_sq.congr hL2_ae.symm
  let S_rv : Ω → ℝ := fun ω ↦ continuumAction K γ (X ω)
  have hS_int : Integrable S_rv P :=
    (hD_int.const_mul (K / 2)).add (hL2_int.const_mul ((γ - 2 * K) / 2))
  have hS_nn : ∀ ω : Ω, 0 ≤ S_rv ω := fun ω ↦ by
    dsimp [S_rv, continuumAction]
    have h1 : 0 ≤ ∫ x in (0 : ℝ)..1, (deriv (X ω) x) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x in (0 : ℝ)..1, (X ω x) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hc1 : 0 ≤ K / 2 := by positivity
    have hc2_nn : 0 ≤ (γ - 2 * K) / 2 := by linarith
    exact add_nonneg (mul_nonneg hc1 h1) (mul_nonneg hc2_nn h2)
  have hexp_int : Integrable (fun ω ↦ Real.exp (-S_rv ω)) P := by
    have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (-S_rv ω)) P :=
      (Real.continuous_exp.measurable.comp_aemeasurable
        hS_int.aestronglyMeasurable.neg.aemeasurable).aestronglyMeasurable
    refine (integrable_const (1 : ℝ)).mono' hm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hS_nn ω])
  let g_val : ℝ := ∫ ω, Real.exp (-S_rv ω) ∂P
  have hg_le1 : g_val ≤ 1 := by
    calc g_val ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
          integral_mono hexp_int (integrable_const 1) fun ω ↦
            Real.exp_le_one_iff.mpr (by linarith [hS_nn ω])
      _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hg_pos : 0 < g_val :=
    (Real.exp_pos _).trans_le (exp_integral_le_integral_exp hS_int.neg hexp_int)
  let G : ℝ := -Real.log g_val
  refine ⟨G, neg_nonneg.mpr (Real.log_nonpos hg_pos.le hg_le1), ?_⟩
  rw [renormPartitionFun]
  have hfn : (fun ω ↦ Real.exp (G - S_rv ω)) = fun ω ↦ Real.exp G * Real.exp (-S_rv ω) := by
    ext ω; rw [sub_eq_add_neg, Real.exp_add]
  rw [hfn, integral_const_mul]
  change Real.exp (-Real.log g_val) * g_val = 1
  rw [Real.exp_neg, Real.exp_log hg_pos, inv_mul_cancel₀ hg_pos.ne']

/-- **Theorem 5.1 (`\label{thm:6.1}`, `tex:1362-1368`)**:
under the renormalization relation `(4.18)` (`K(T) = T^{-κ}`, `ε(T) = 1/T`, `δ(T) = 1/T`,
`γ(T) = n² γ*`, `ρ(T) = 1/T`), there exist a scale threshold `T₀ ≥ 1` and a nonnegative
free-energy shift `G : ℝ≥0 → ℝ` such that `\mathcal{Z}(T) = 1` remains invariant across all
`T ≥ T₀`. -/
theorem exists_renorm_partition_invariant {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) (n : ℕ) [NeZero n] {κ γ_star : ℝ}
    (hκ : 0 < κ) (hγ : 1 < γ_star) (M : ℝ≥0 → ℝ) (hM : ∀ T, M T ≠ 0)
    {u : ℝ → ℝ} (hu : IsCompactlySupportedSmooth01 u) :
    ∃ (T₀ : ℝ≥0) (G : ℝ≥0 → ℝ), (1 : ℝ≥0) ≤ T₀ ∧
      (∀ T ≥ T₀, 0 ≤ G T ∧
        renormPartitionFun P (G T) ((T : ℝ) ^ (-κ)) ((n : ℝ) ^ 2 * γ_star)
          (spdePointwise (1 / (T : ℝ)) (1 / (T : ℝ)) ((n : ℝ) ^ 2 * γ_star) ((T : ℝ) ^ (-κ))
            (M T) (1 / (T : ℝ)) (toStateSpaceOfCont u hu.contDiff.continuous) B T) = 1) ∧
      ∀ T₁ ≥ T₀, ∀ T₂ ≥ T₀,
        renormPartitionFun P (G T₁) ((T₁ : ℝ) ^ (-κ)) ((n : ℝ) ^ 2 * γ_star)
          (spdePointwise (1 / (T₁ : ℝ)) (1 / (T₁ : ℝ)) ((n : ℝ) ^ 2 * γ_star) ((T₁ : ℝ) ^ (-κ))
            (M T₁) (1 / (T₁ : ℝ)) (toStateSpaceOfCont u hu.contDiff.continuous) B T₁) =
        renormPartitionFun P (G T₂) ((T₂ : ℝ) ^ (-κ)) ((n : ℝ) ^ 2 * γ_star)
          (spdePointwise (1 / (T₂ : ℝ)) (1 / (T₂ : ℝ)) ((n : ℝ) ^ 2 * γ_star) ((T₂ : ℝ) ^ (-κ))
            (M T₂) (1 / (T₂ : ℝ)) (toStateSpaceOfCont u hu.contDiff.continuous) B T₂) := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  have hη : 0 < (n : ℝ) ^ 2 * γ_star - 1 := by nlinarith
  have ht_rpow : Tendsto (fun t : ℝ ↦ t ^ (-κ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hκ
  have hev : ∀ᶠ t : ℝ in atTop, 2 * t ^ (-κ) ≤ (n : ℝ) ^ 2 * γ_star - 1 := by
    have hlt := ht_rpow.eventually
      (gt_mem_nhds (by positivity : 0 < ((n : ℝ) ^ 2 * γ_star - 1) / 2))
    filter_upwards [hlt] with t ht using by linarith
  rw [eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  let T₀ : ℝ≥0 := max 1 R₀.toNNReal
  have hT₀_ge1 : (1 : ℝ≥0) ≤ T₀ := le_max_left 1 _
  have hex_T : ∀ T : ℝ≥0, ∃ G : ℝ, T ≥ T₀ → 0 ≤ G ∧
      renormPartitionFun P G ((T : ℝ) ^ (-κ)) ((n : ℝ) ^ 2 * γ_star)
        (spdePointwise (1 / (T : ℝ)) (1 / (T : ℝ)) ((n : ℝ) ^ 2 * γ_star) ((T : ℝ) ^ (-κ))
          (M T) (1 / (T : ℝ)) (toStateSpaceOfCont u hu.contDiff.continuous) B T) = 1 := fun T ↦ by
    by_cases hT : T ≥ T₀
    · have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT₀_ge1.trans hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le zero_lt_one hT1
      have hTR₀ : R₀ ≤ (T : ℝ) := by
        rcases le_or_gt R₀ 0 with hle | hgt
        · linarith
        · have hle_nn : R₀.toNNReal ≤ T := (le_max_right 1 R₀.toNNReal).trans hT
          have hc : (R₀.toNNReal : ℝ) ≤ (T : ℝ) := by exact_mod_cast hle_nn
          rwa [Real.coe_toNNReal R₀ hgt.le] at hc
      have h2K : 2 * (T : ℝ) ^ (-κ) ≤ (n : ℝ) ^ 2 * γ_star - 1 := hR₀ (T : ℝ) hTR₀
      have hinv_le : 1 / (T : ℝ) ≤ 1 := div_le_one_of_le₀ hT1 hT_pos.le
      have hinv_pos : 0 < 1 / (T : ℝ) := div_pos one_pos hT_pos
      have hK_pos : 0 < (T : ℝ) ^ (-κ) := Real.rpow_pos_of_pos hT_pos _
      have hc2 : c2Const (1 / (T : ℝ)) ((n : ℝ) ^ 2 * γ_star) ((T : ℝ) ^ (-κ)) ≤ 0 := by
        rw [c2Const_def]; linarith
      obtain ⟨G_T, hG_nn, hG_eq⟩ := exists_renorm_free_energy_eq_one_of_dissipative hB
        hinv_pos hinv_le hinv_pos hK_pos (by linarith) (hM T) hinv_pos hc2 hu T
      exact ⟨G_T, fun _ ↦ ⟨hG_nn, hG_eq⟩⟩
    · exact ⟨0, fun h ↦ absurd h hT⟩
  choose G hG using hex_T
  refine ⟨T₀, G, hT₀_ge1, fun T hT ↦ hG T hT, fun T₁ hT₁ T₂ hT₂ ↦ ?_⟩
  rw [(hG T₁ hT₁).2, (hG T₂ hT₂).2]

/-! ### 3. Disproof of Theorem 5.2 (`\label{thm:6.3}`, `tex:1445-1451`) -/

private noncomputable def disproofS : ℝ := 1 / 1000000

private noncomputable def disproofRho : ℝ := disproofS ^ 2

private noncomputable def disproofM : ℝ := 1 / disproofRho

private noncomputable def disproofX1 : ℝ := 1 / 2 - disproofS / 2

private noncomputable def disproofX2 : ℝ := 1 / 2 + disproofS / 2

private noncomputable def disproofX : Fin 2 → ℝ := ![disproofX1, disproofX2]

private lemma disproofX_zero : disproofX 0 = disproofX1 := rfl

private lemma disproofX_one : disproofX 1 = disproofX2 := rfl

private noncomputable def disproofPref : ℝ := (8 * π * disproofRho) ^ (-(1 / 2 : ℝ))

private lemma disproof_basic_props :
    0 < disproofS ∧ 0 < disproofRho ∧ Real.sqrt disproofRho = disproofS ∧ 0 < disproofM ∧
      (∀ i : Fin 2, disproofX i ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective disproofX ∧
      160000 < disproofPref ∧ disproofPref < 250000 := by
  have hs_pos : 0 < disproofS := by unfold disproofS; norm_num
  have hρ_pos : 0 < disproofRho := by unfold disproofRho; positivity
  have hsqrt_ρ : Real.sqrt disproofRho = disproofS := by
    unfold disproofRho; exact Real.sqrt_sq hs_pos.le
  have hM_pos : 0 < disproofM := by unfold disproofM; exact one_div_pos.mpr hρ_pos
  have hx_mem : ∀ i : Fin 2, disproofX i ∈ Ioo (0 : ℝ) 1 := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; rw [disproofX_zero]; unfold disproofX1 disproofS; constructor <;> norm_num
    · have hi1 : i = 1 := by ext; omega
      subst hi1; rw [disproofX_one]; unfold disproofX2 disproofS; constructor <;> norm_num
  have hx_inj : Function.Injective disproofX := by
    intro i j hij
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · rw [hi0, hj0]
    · have hj1 : j = 1 := by ext; omega
      exfalso
      rw [hi0, hj1, disproofX_zero, disproofX_one] at hij
      unfold disproofX1 disproofX2 disproofS at hij; norm_num at hij
    · have hi1 : i = 1 := by ext; omega
      exfalso
      rw [hi1, hj0, disproofX_one, disproofX_zero] at hij
      unfold disproofX1 disproofX2 disproofS at hij; norm_num at hij
    · have hi1 : i = 1 := by ext; omega
      have hj1 : j = 1 := by ext; omega
      rw [hi1, hj1]
  have hP_eq : disproofPref = 1000000 / Real.sqrt (8 * π) := by
    unfold disproofPref disproofRho disproofS
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      show (8 * π * ((1 / 1000000 : ℝ) ^ 2)) = (8 * π) / (1000000 : ℝ) ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num), inv_div]
  have hsqrt8pi_bounds : 4 < Real.sqrt (8 * π) ∧ Real.sqrt (8 * π) < 6 := by
    refine ⟨?_, ?_⟩
    · rw [Real.lt_sqrt (by norm_num)]; nlinarith [Real.pi_gt_d2]
    · rw [Real.sqrt_lt' (by norm_num)]; nlinarith [Real.pi_lt_four]
  have hP_lo : 160000 < disproofPref := by
    rw [hP_eq]
    exact (lt_div_iff₀ (by linarith only [hsqrt8pi_bounds.1])).mpr
      (by linarith only [hsqrt8pi_bounds.2])
  have hP_hi : disproofPref < 250000 := by
    rw [hP_eq]
    exact (div_lt_iff₀ (by linarith only [hsqrt8pi_bounds.1])).mpr
      (by linarith only [hsqrt8pi_bounds.1])
  exact ⟨hs_pos, hρ_pos, hsqrt_ρ, hM_pos, hx_mem, hx_inj, hP_lo, hP_hi⟩

private lemma disproof_cHat_and_rhs_bounds :
    0 < cHat disproofRho disproofX ∧
      ((Real.exp ((1 - 20 - 1 + 4 * 1) * 1) - 1) / (1 - 20 - 1 + 4 * 1)) ^ 2 *
        ((2 : ℝ) ^ 4 / (cHat disproofRho disproofX) ^ 2) *
        kKernel disproofRho (disproofX 0) (disproofX 0) *
        kKernel disproofRho (disproofX 1) (disproofX 1) ≤ 2000 := by
  obtain ⟨hs_pos, hρ_pos, hsqrt_ρ, _, hx_mem, _, hP_lo, hP_hi⟩ := disproof_basic_props
  have hsqrt8pi_gt4 : 4 < Real.sqrt (8 * π) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith [Real.pi_gt_d2]
  have hcSelf_le : ∀ i : Fin 2, cSelfConst (disproofX i) ≤ 50 := by
    intro i
    have hpi2 : 2 * π ^ 2 / 3 ≤ 11 := by nlinarith [pi_pos, Real.pi_lt_four]
    by_cases hi0 : i = 0
    · subst hi0; rw [disproofX_zero, cSelfConst_apply]
      have hv : 2 * (1 / disproofX1 ^ 2 + 1 / (disproofX1 - 1) ^ 2) ≤ 39 := by
        unfold disproofX1 disproofS; norm_num
      linarith only [hv, hpi2]
    · have hi1 : i = 1 := by ext; omega
      subst hi1; rw [disproofX_one, cSelfConst_apply]
      have hv : 2 * (1 / disproofX2 ^ 2 + 1 / (disproofX2 - 1) ^ 2) ≤ 39 := by
        unfold disproofX2 disproofS; norm_num
      linarith only [hv, hpi2]
  have herr_diag : ∀ i : Fin 2, cSelfConst (disproofX i) / Real.sqrt (8 * π) * disproofS ≤ 1 :=
    fun i ↦ by
      have hdiv : cSelfConst (disproofX i) / Real.sqrt (8 * π) ≤ 50 / 4 :=
        (div_le_div_of_nonneg_right (hcSelf_le i) (by linarith only [hsqrt8pi_gt4])).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt8pi_gt4.le)
      unfold disproofS
      linarith only [hdiv]
  have hdiag_upper : ∀ i : Fin 2, kKernel disproofRho (disproofX i) (disproofX i) ≤
      disproofPref + 1 := fun i ↦ by
    have h := kKernel_self_le_add hρ_pos (hx_mem i)
    rw [hsqrt_ρ] at h
    change kKernel disproofRho (disproofX i) (disproofX i) ≤
      disproofPref + cSelfConst (disproofX i) / Real.sqrt (8 * π) * disproofS at h
    exact h.trans (add_le_add le_rfl (herr_diag i))
  have hdiag_lower : ∀ i : Fin 2, disproofPref - 1 ≤
      kKernel disproofRho (disproofX i) (disproofX i) := fun i ↦ by
    have h := kKernel_self_sub_le hρ_pos (hx_mem i)
    rw [hsqrt_ρ] at h
    change disproofPref - cSelfConst (disproofX i) / Real.sqrt (8 * π) * disproofS ≤
      kKernel disproofRho (disproofX i) (disproofX i) at h
    exact (sub_le_sub_left (herr_diag i) disproofPref).trans h
  have hoff_upper : 9 * |kKernel disproofRho disproofX1 disproofX2| ≤ 8 * disproofPref + 9 := by
    have h := abs_kKernel_le_sharp hρ_pos (hx_mem 0) (hx_mem 1)
    rw [disproofX_zero, disproofX_one] at h
    have hdiff_sq : -(disproofX2 - disproofX1) ^ 2 / (8 * disproofRho) = -(1 / 8 : ℝ) := by
      unfold disproofX1 disproofX2 disproofRho
      field_simp [hs_pos.ne']; ring
    rw [hdiff_sq, ← Real.sqrt_eq_rpow, hsqrt_ρ] at h
    change |kKernel disproofRho disproofX1 disproofX2| ≤
      disproofPref * Real.exp (-(1 / 8 : ℝ)) +
        Real.sqrt 2 * π ^ (3 / 2 : ℝ) * disproofS / 6 at h
    have hexp18 : 9 * Real.exp (-(1 / 8 : ℝ)) ≤ 8 := by
      have h1 : (9 : ℝ) / 8 ≤ Real.exp (1 / 8 : ℝ) := by
        have ha := Real.add_one_le_exp (1 / 8 : ℝ); linarith only [ha]
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(1 / 8 : ℝ))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
      linarith only [hm]
    have hrem : Real.sqrt 2 * π ^ (3 / 2 : ℝ) * disproofS / 6 ≤ 1 := by
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hspi : Real.sqrt π ≤ 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith only [Real.pi_lt_four]⟩
      have hpi32 : π ^ (3 / 2 : ℝ) ≤ 8 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add pi_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
        have hm := mul_le_mul Real.pi_lt_four.le hspi (Real.sqrt_nonneg π) (by norm_num)
        linarith only [hm]
      have hprod : Real.sqrt 2 * π ^ (3 / 2 : ℝ) ≤ 16 :=
        (mul_le_mul hsq2 hpi32 (Real.rpow_nonneg pi_pos.le _) zero_le_two).trans_eq (by norm_num)
      unfold disproofS; linarith only [hprod]
    have hp_mul : 9 * (disproofPref * Real.exp (-(1 / 8 : ℝ))) ≤ 8 * disproofPref := by
      have hm := mul_le_mul_of_nonneg_left hexp18 (by linarith only [hP_lo] : 0 ≤ disproofPref)
      linarith only [hm]
    linarith only [h, hp_mul, hrem]
  have hcHat_ge : 15000 ≤ cHat disproofRho disproofX := by
    refine gershgorin_le_cHat fun i ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0
      have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [he, Finset.sum_singleton, disproofX_zero, disproofX_one]
      have hd := hdiag_lower 0
      rw [disproofX_zero] at hd
      linarith only [hd, hoff_upper, hP_lo]
    · have hi1 : i = 1 := by ext; omega
      subst hi1
      have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [he, Finset.sum_singleton, disproofX_one, disproofX_zero]
      have hd := hdiag_lower 1
      rw [disproofX_one] at hd
      rw [kKernel_symm disproofRho disproofX2 disproofX1]
      linarith only [hd, hoff_upper, hP_lo]
  refine ⟨by linarith only [hcHat_ge], ?_⟩
  have hf1 : ((Real.exp ((1 - 20 - 1 + 4 * 1) * 1) - 1) / (1 - 20 - 1 + 4 * 1)) ^ 2 ≤ 1 / 4 := by
    rw [show (1 - 20 - 1 + 4 * 1 : ℝ) * 1 = -16 by norm_num,
      show (1 - 20 - 1 + 4 * 1 : ℝ) = -16 by norm_num]
    have h0 : 0 ≤ (Real.exp (-16) - 1) / (-16) :=
      div_nonneg_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by norm_num))) (by norm_num)
    have h1 : (Real.exp (-16) - 1) / (-16) ≤ 1 / 2 := by linarith [Real.exp_pos (-16 : ℝ)]
    nlinarith
  have hf2 : (2 : ℝ) ^ 4 / (cHat disproofRho disproofX) ^ 2 ≤ 16 / (15000 : ℝ) ^ 2 := by
    rw [show (2 : ℝ) ^ 4 = 16 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hcHat_ge 2)
  have hk0_le : kKernel disproofRho (disproofX 0) (disproofX 0) ≤ 250001 := by
    linarith only [hdiag_upper 0, hP_hi]
  have hk1_le : kKernel disproofRho (disproofX 1) (disproofX 1) ≤ 250001 := by
    linarith only [hdiag_upper 1, hP_hi]
  have hk0_nn : 0 ≤ kKernel disproofRho (disproofX 0) (disproofX 0) := by
    linarith only [hdiag_lower 0, hP_lo]
  have hk1_nn : 0 ≤ kKernel disproofRho (disproofX 1) (disproofX 1) := by
    linarith only [hdiag_lower 1, hP_lo]
  have hprod1 : ((Real.exp ((1 - 20 - 1 + 4 * 1) * 1) - 1) / (1 - 20 - 1 + 4 * 1)) ^ 2 *
      ((2 : ℝ) ^ 4 / (cHat disproofRho disproofX) ^ 2) ≤ (1 / 4) * (16 / (15000 : ℝ) ^ 2) :=
    mul_le_mul hf1 hf2 (by positivity) (by norm_num)
  have hprod2 : kKernel disproofRho (disproofX 0) (disproofX 0) *
      kKernel disproofRho (disproofX 1) (disproofX 1) ≤ 250001 * 250001 :=
    mul_le_mul hk0_le hk1_le hk1_nn (by norm_num)
  rw [mul_assoc]
  exact (mul_le_mul hprod1 hprod2 (mul_nonneg hk0_nn hk1_nn) (by norm_num)).trans (by norm_num)

private lemma disproof_kKernel_offdiag_ge :
    80000 ≤ kKernel disproofRho disproofX1 disproofX2 := by
  obtain ⟨hs_pos, hρ_pos, _, _, _, _, hP_lo, _⟩ := disproof_basic_props
  rw [kKernel_eq_theta_sum hρ_pos disproofX1 disproofX2]
  change 80000 ≤ disproofPref * ∑' n : ℤ,
    (Real.exp (-(2 * (n : ℝ) + disproofX2 - disproofX1) ^ 2 / (8 * disproofRho)) -
      Real.exp (-(2 * (n : ℝ) + disproofX2 + disproofX1) ^ 2 / (8 * disproofRho)))
  let g_th : ℤ → ℝ := fun n ↦
    Real.exp (-(2 * (n : ℝ) + disproofX2 - disproofX1) ^ 2 / (8 * disproofRho)) -
      Real.exp (-(2 * (n : ℝ) + disproofX2 + disproofX1) ^ 2 / (8 * disproofRho))
  have hs1 : Summable fun n : ℤ ↦
      Real.exp (-(2 * (n : ℝ) + disproofX2 - disproofX1) ^ 2 / (8 * disproofRho)) := by
    have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-(disproofX2 - disproofX1) / 2)
      (by positivity : 0 < 2 * disproofRho)
    refine h.congr fun n ↦ ?_
    simp only [pow_zero, one_mul]; congr 1; field_simp; ring
  have hs2 : Summable fun n : ℤ ↦
      Real.exp (-(2 * (n : ℝ) + disproofX2 + disproofX1) ^ 2 / (8 * disproofRho)) := by
    have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-(disproofX2 + disproofX1) / 2)
      (by positivity : 0 < 2 * disproofRho)
    refine h.congr fun n ↦ ?_
    simp only [pow_zero, one_mul]; congr 1; field_simp; ring
  have hsplit := (hs1.sub hs2).tsum_eq_add_tsum_ite 0
  have hg0 : 3 / 4 ≤ g_th 0 := by
    dsimp only [g_th]
    simp only [Int.cast_zero, mul_zero, zero_add]
    have h1 : -(disproofX2 - disproofX1) ^ 2 / (8 * disproofRho) = -(1 / 8 : ℝ) := by
      unfold disproofX1 disproofX2 disproofRho; field_simp [hs_pos.ne']; ring
    have h2 : -(disproofX2 + disproofX1) ^ 2 / (8 * disproofRho) = -(1 / (8 * disproofRho)) := by
      have hsum1 : disproofX2 + disproofX1 = 1 := by unfold disproofX1 disproofX2; ring
      rw [hsum1]; ring
    rw [h1, h2]
    have hexp1 : 7 / 8 ≤ Real.exp (-(1 / 8 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
    have hexp2 : Real.exp (-(1 / (8 * disproofRho))) ≤ 8 * disproofRho := by
      have h := exp_neg_div_le_self one_pos (by positivity : 0 < 8 * disproofRho)
      rwa [neg_div, div_one] at h
    have h8ρ : 8 * disproofRho ≤ 1 / 8 := by unfold disproofRho disproofS; norm_num
    linarith only [hexp1, hexp2, h8ρ]
  have htail_ge : -(1 / 4 : ℝ) ≤ ∑' n : ℤ, (if n = 0 then 0 else g_th n) := by
    have hz1 : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
      simpa [one_div] using (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
    have hz_nat : Summable fun k : ℕ ↦ 16 * disproofRho / (k : ℝ) ^ 2 :=
      (hasSum_zeta_two.summable.mul_left (16 * disproofRho)).congr fun _ ↦ by ring
    have hz_int : Summable fun n : ℤ ↦ 16 * disproofRho / (n : ℝ) ^ 2 := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hz_nat.congr fun _ ↦ by push_cast; rfl,
        hz_nat.congr fun _ ↦ by push_cast; ring⟩
    have hdom : Summable fun n : ℤ ↦ if n = 0 then (0 : ℝ) else 16 * disproofRho / (n : ℝ) ^ 2 :=
      Summable.of_nonneg_of_le
        (fun n ↦ by
          by_cases hn : n = 0
          · simp [hn]
          · simp only [hn, ↓reduceIte]; positivity)
        (fun n ↦ by
          by_cases hn : n = 0
          · simp [hn]
          · simp [hn])
        hz_int
    have hnorm_le : ∀ n : ℤ, ‖if n = 0 then 0 else g_th n‖ ≤
        if n = 0 then (0 : ℝ) else 16 * disproofRho / (n : ℝ) ^ 2 := fun n ↦ by
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, Real.norm_eq_abs, g_th]
        have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have hsq1 : (n : ℝ) ^ 2 ≤ (2 * (n : ℝ) + disproofX2 - disproofX1) ^ 2 := by
          have hdx : |disproofX2 - disproofX1| ≤ 1 := by
            unfold disproofX1 disproofX2 disproofS; norm_num
          have htri : 2 * |(n : ℝ)| - |disproofX2 - disproofX1| ≤
              |2 * (n : ℝ) + (disproofX2 - disproofX1)| := by
            have h := abs_sub_abs_le_abs_sub (2 * (n : ℝ)) (-(disproofX2 - disproofX1))
            rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos two_pos] at h
            exact h
          have hge : |(n : ℝ)| ≤ |2 * (n : ℝ) + disproofX2 - disproofX1| := by
            rw [add_sub_assoc]; linarith only [hn_abs, hdx, htri]
          have hp := pow_le_pow_left₀ (abs_nonneg _) hge 2
          rwa [sq_abs, sq_abs] at hp
        have hsq2 : (n : ℝ) ^ 2 ≤ (2 * (n : ℝ) + disproofX2 + disproofX1) ^ 2 := by
          have hsum1 : disproofX2 + disproofX1 = 1 := by unfold disproofX1 disproofX2; ring
          rw [add_assoc, hsum1]
          rcases le_or_gt (n : ℝ) (-1) with hle | hgt
          · nlinarith
          · have hn1 : 1 ≤ n := by
              have : -1 < n := by exact_mod_cast hgt
              omega
            have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
            nlinarith
        have hn_sq_pos : 0 < (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
        have he1 : Real.exp (-(2 * (n : ℝ) + disproofX2 - disproofX1) ^ 2 / (8 * disproofRho)) ≤
            8 * disproofRho / (n : ℝ) ^ 2 :=
          (Real.exp_le_exp.mpr (by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_right hsq1 (by positivity))).trans
            (exp_neg_div_le_self hn_sq_pos (by positivity))
        have he2 : Real.exp (-(2 * (n : ℝ) + disproofX2 + disproofX1) ^ 2 / (8 * disproofRho)) ≤
            8 * disproofRho / (n : ℝ) ^ 2 :=
          (Real.exp_le_exp.mpr (by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_right hsq2 (by positivity))).trans
            (exp_neg_div_le_self hn_sq_pos (by positivity))
        rw [abs_le]
        have hpos1 := Real.exp_pos
          (-(2 * (n : ℝ) + disproofX2 - disproofX1) ^ 2 / (8 * disproofRho))
        have hpos2 := Real.exp_pos
          (-(2 * (n : ℝ) + disproofX2 + disproofX1) ^ 2 / (8 * disproofRho))
        have h88 : 8 * disproofRho / (n : ℝ) ^ 2 + 8 * disproofRho / (n : ℝ) ^ 2 =
            16 * disproofRho / (n : ℝ) ^ 2 := by ring
        have h8_nn : 0 ≤ 8 * disproofRho / (n : ℝ) ^ 2 := by positivity
        exact ⟨by linarith only [he2, hpos1, h88, h8_nn],
          by linarith only [he1, hpos2, h88, h8_nn]⟩
    have hts_le : ‖∑' n : ℤ, (if n = 0 then 0 else g_th n)‖ ≤
        ∑' n : ℤ, (if n = 0 then (0 : ℝ) else 16 * disproofRho / (n : ℝ) ^ 2) :=
      (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hdom hnorm_le).norm).trans
        ((Summable.of_norm_bounded hdom hnorm_le).norm.tsum_le_tsum hnorm_le hdom)
    have hdom_eval :
        (∑' n : ℤ, (if n = 0 then (0 : ℝ) else 16 * disproofRho / (n : ℝ) ^ 2)) ≤ 1 / 4 := by
      have hle_full : (∑' n : ℤ, (if n = 0 then (0 : ℝ) else 16 * disproofRho / (n : ℝ) ^ 2)) ≤
          ∑' n : ℤ, 16 * disproofRho / (n : ℝ) ^ 2 :=
        hdom.tsum_le_tsum (fun n ↦ by by_cases hn : n = 0 <;> simp [hn]) hz_int
      have hsplit4 := tsum_int_split_zero_neg_one (fun n : ℤ ↦ 16 * disproofRho / (n : ℝ) ^ 2)
        hz_int
      have hshift_z : ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 = π ^ 2 / 6 := by
        have hz := hasSum_zeta_two.tsum_eq
        have hsp := hasSum_zeta_two.summable.sum_add_tsum_nat_add 1
        simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, div_zero, zero_add, hz] at hsp
        simpa only [Nat.cast_add, Nat.cast_one] using hsp
      have hs_pos_tail : ∑' k : ℕ, 16 * disproofRho / (((k : ℤ) + 1 : ℤ) : ℝ) ^ 2 =
          16 * disproofRho * (π ^ 2 / 6) := by
        calc ∑' k : ℕ, 16 * disproofRho / (((k : ℤ) + 1 : ℤ) : ℝ) ^ 2
            = ∑' k : ℕ, 16 * disproofRho * (1 / ((k : ℝ) + 1) ^ 2) :=
              tsum_congr fun _ ↦ by push_cast; ring
          _ = 16 * disproofRho * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := tsum_mul_left
          _ = 16 * disproofRho * (π ^ 2 / 6) := by rw [hshift_z]
      have hs_neg_tail : ∑' k : ℕ, 16 * disproofRho / ((-((k : ℤ) + 2) : ℤ) : ℝ) ^ 2 ≤
          16 * disproofRho * (π ^ 2 / 6) := by
        have hs_n : Summable fun k : ℕ ↦ 16 * disproofRho / ((-((k : ℤ) + 2) : ℤ) : ℝ) ^ 2 :=
          hz_int.comp_injective fun _ _ h ↦ by omega
        have hs_p : Summable fun k : ℕ ↦ 16 * disproofRho * (1 / ((k : ℝ) + 1) ^ 2) :=
          hz1.mul_left _
        refine (hs_n.tsum_le_tsum (fun k ↦ ?_) hs_p).trans_eq (by rw [tsum_mul_left, hshift_z])
        push_cast; rw [neg_sq]
        calc 16 * disproofRho / ((k : ℝ) + 2) ^ 2
            ≤ 16 * disproofRho / ((k : ℝ) + 1) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_left₀ (by positivity) (by linarith only : (k : ℝ) + 1 ≤ (k : ℝ) + 2) 2)
          _ = 16 * disproofRho * (1 / ((k : ℝ) + 1) ^ 2) := by ring
      have h0_val : (16 * disproofRho / ((0 : ℤ) : ℝ) ^ 2 +
          16 * disproofRho / ((-1 : ℤ) : ℝ) ^ 2) = 16 * disproofRho := by norm_num
      have hpi_sq : π ^ 2 ≤ 16 := by
        have hm := mul_le_mul Real.pi_lt_four.le Real.pi_lt_four.le pi_pos.le (by norm_num)
        linarith only [hm]
      have hfull_le : ∑' n : ℤ, 16 * disproofRho / (n : ℝ) ^ 2 ≤ 1 / 4 := by
        rw [hsplit4, h0_val, hs_pos_tail]
        have hρ_val : 16 * disproofRho = 16 / (1000000 : ℝ) ^ 2 := by
          unfold disproofRho disproofS; ring
        have h1 : 16 * disproofRho * (π ^ 2 / 6) ≤ 16 * disproofRho * (16 / 6) :=
          mul_le_mul_of_nonneg_left (by linarith only [hpi_sq]) (by positivity)
        linarith only [hs_neg_tail, h1, hρ_val]
      exact hle_full.trans hfull_le
    rw [Real.norm_eq_abs] at hts_le
    have habs_lo := (abs_le.mp (hts_le.trans hdom_eval)).1
    linarith only [habs_lo]
  change 80000 ≤ disproofPref * ∑' n : ℤ, g_th n
  rw [hsplit]
  have hsum_half : 1 / 2 ≤ g_th 0 + ∑' n : ℤ, (if n = 0 then 0 else g_th n) := by
    linarith only [hg0, htail_ge]
  calc (80000 : ℝ) = 160000 * (1 / 2) := by norm_num
    _ ≤ disproofPref * (g_th 0 + ∑' n : ℤ, (if n = 0 then 0 else g_th n)) :=
        mul_le_mul hP_lo.le hsum_half (by norm_num) (by linarith only [hP_lo])

private lemma disproof_cov_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ} (hB : IsNormalCylindricalBrownian ℱ B P) :
    1990 ≤ cov[fun ω ↦ spdePointwise 1 (1 / 2) 20 1 disproofM disproofRho 0 B 1 ω disproofX1,
      fun ω ↦ spdePointwise 1 (1 / 2) 20 1 disproofM disproofRho 0 B 1 ω disproofX2; P] := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨_, hρ_pos, _, hM_pos, _, _, _, _⟩ := disproof_basic_props
  have hdamp0 : 0 < ouModeDamping 1 disproofM 20 0 := by
    rw [ouModeDamping_apply]; linarith [spdeEigenvalue_nonneg zero_le_one disproofM 0]
  rw [covariance_spdePointwise_one_zero hB (by norm_num : (0 : ℝ) < 1 / 2)
    one_pos hM_pos.ne' hρ_pos 1 hdamp0 disproofX1 disproofX2]
  have hs_cov : Summable fun k : ℕ ↦
      sineModeIterDeriv 0 k disproofX1 * sineModeIterDeriv 0 k disproofX2 *
        (ouModeVar 1 disproofM 20 disproofRho (1 : ℝ) k : ℝ) := by
    refine Summable.of_norm_bounded
      ((summable_exp_neg_dirichletEig (by positivity : 0 < 2 * disproofRho)).mul_left
        (2 / (2 * ouModeDamping 1 disproofM 20 0))) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (ouModeVar 1 disproofM 20 disproofRho (1 : ℝ) k).coe_nonneg]
    have h1 : |sineModeIterDeriv 0 k disproofX1| * |sineModeIterDeriv 0 k disproofX2| ≤ 2 := by
      have ha1 : |sineModeIterDeriv 0 k disproofX1| ≤ Real.sqrt 2 := by
        simpa using abs_sineModeIterDeriv_le 0 k disproofX1
      have ha2 : |sineModeIterDeriv 0 k disproofX2| ≤ Real.sqrt 2 := by
        simpa using abs_sineModeIterDeriv_le 0 k disproofX2
      exact (mul_le_mul ha1 ha2 (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt zero_le_two)
    have hd_k := ouModeDamping_pos_of_zero_pos one_pos hM_pos.ne' hdamp0 k
    have hd_ge : ouModeDamping 1 disproofM 20 0 ≤ ouModeDamping 1 disproofM 20 k := by
      rw [ouModeDamping_apply, ouModeDamping_apply, spdeEigenvalue_apply, spdeEigenvalue_apply,
        show dirichletEig 0 = π ^ 2 by rw [dirichletEig_apply]; ring]
      have hc : 0 ≤ (1 : ℝ) / (4 * disproofM ^ 2) := by positivity
      linarith [mul_le_mul_of_nonneg_left (pi_sq_le_dirichletEig k) hc]
    have hv_le : (ouModeVar 1 disproofM 20 disproofRho (1 : ℝ) k : ℝ) ≤
        Real.exp (-dirichletEig k * (2 * disproofRho)) / (2 * ouModeDamping 1 disproofM 20 0) := by
      rw [ouModeVar_apply, coe_ornsteinUhlenbeckVar hd_k zero_le_one, ouModeSigma_apply]
      have hexp_sq : (Real.exp (-dirichletEig k * disproofRho)) ^ 2 =
          Real.exp (-dirichletEig k * (2 * disproofRho)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h1m : 1 - Real.exp (-2 * ouModeDamping 1 disproofM 20 k * 1) ≤ 1 := by
        linarith [Real.exp_pos (-2 * ouModeDamping 1 disproofM 20 k * 1)]
      rw [hexp_sq]
      exact (mul_le_of_le_one_right (div_nonneg (Real.exp_pos _).le (by positivity)) h1m).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith))
    calc |sineModeIterDeriv 0 k disproofX1| * |sineModeIterDeriv 0 k disproofX2| *
          (ouModeVar 1 disproofM 20 disproofRho (1 : ℝ) k : ℝ)
        ≤ 2 * (Real.exp (-dirichletEig k * (2 * disproofRho)) /
            (2 * ouModeDamping 1 disproofM 20 0)) :=
          mul_le_mul h1 hv_le (ouModeVar 1 disproofM 20 disproofRho (1 : ℝ) k).coe_nonneg
            zero_le_two
      _ = 2 / (2 * ouModeDamping 1 disproofM 20 0) *
          Real.exp (-dirichletEig k * (2 * disproofRho)) := by ring
  have hs_tr : Summable fun k : ℕ ↦ Real.exp (-2 * dirichletEig k * disproofRho) :=
    (summable_exp_neg_dirichletEig (by positivity : 0 < 2 * disproofRho)).congr
      fun k ↦ by congr 1; ring
  have hs_ker_raw : Summable fun k : ℕ ↦
      2 * Real.sin (((k : ℝ) + 1) * π * disproofX1) *
        Real.sin (((k : ℝ) + 1) * π * disproofX2) *
        Real.exp (-2 * dirichletEig k * disproofRho) := by
    refine Summable.of_norm_bounded (hs_tr.mul_left 2) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos (Real.exp_pos _)]
    have hsin_prod : |Real.sin (((k : ℝ) + 1) * π * disproofX1)| *
        |Real.sin (((k : ℝ) + 1) * π * disproofX2)| ≤ 1 := by
      simpa only [mul_one] using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one
    calc 2 * |Real.sin (((k : ℝ) + 1) * π * disproofX1)| *
          |Real.sin (((k : ℝ) + 1) * π * disproofX2)| *
          Real.exp (-2 * dirichletEig k * disproofRho)
        = (2 * (|Real.sin (((k : ℝ) + 1) * π * disproofX1)| *
            |Real.sin (((k : ℝ) + 1) * π * disproofX2)|)) *
            Real.exp (-2 * dirichletEig k * disproofRho) := by ring
      _ ≤ (2 * 1) * Real.exp (-2 * dirichletEig k * disproofRho) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_prod zero_le_two)
            (Real.exp_pos _).le
      _ = 2 * Real.exp (-2 * dirichletEig k * disproofRho) := by ring
  obtain ⟨c_lim, hc_def⟩ : ∃ c : ℝ, ((1 - Real.exp (-36)) / 36 : ℝ) = c := ⟨_, rfl⟩
  have hs_ker : Summable fun k : ℕ ↦
      c_lim * (2 * Real.sin (((k : ℝ) + 1) * π * disproofX1) *
        Real.sin (((k : ℝ) + 1) * π * disproofX2) *
        Real.exp (-2 * dirichletEig k * disproofRho)) := hs_ker_raw.mul_left c_lim
  have hts_ker : (∑' k : ℕ,
      c_lim * (2 * Real.sin (((k : ℝ) + 1) * π * disproofX1) *
        Real.sin (((k : ℝ) + 1) * π * disproofX2) *
        Real.exp (-2 * dirichletEig k * disproofRho))) =
      c_lim * kKernel disproofRho disproofX1 disproofX2 := by
    rw [tsum_mul_left, ← kKernel_eq_tsum_sine hρ_pos]
  have hs_q : Summable fun k : ℕ ↦
      dirichletEig k * Real.exp (-2 * dirichletEig k * disproofRho) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le)
      (fun k ↦ ?_) ((summable_exp_neg_dirichletEig hρ_pos).mul_left disproofRho⁻¹)
    have hu : dirichletEig k * disproofRho ≤ Real.exp (dirichletEig k * disproofRho) := by
      linarith [Real.add_one_le_exp (dirichletEig k * disproofRho)]
    have hm := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hρ_pos.le)
    have hcancel : disproofRho⁻¹ * (dirichletEig k * disproofRho) = dirichletEig k := by
      field_simp [hρ_pos.ne']
    rw [hcancel] at hm
    calc dirichletEig k * Real.exp (-2 * dirichletEig k * disproofRho)
        ≤ (disproofRho⁻¹ * Real.exp (dirichletEig k * disproofRho)) *
            Real.exp (-2 * dirichletEig k * disproofRho) :=
          mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      _ = disproofRho⁻¹ * Real.exp (-dirichletEig k * disproofRho) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hs_err : Summable fun k : ℕ ↦
      (Real.exp (-36) / 18) * Real.exp (-2 * dirichletEig k * disproofRho) +
        (disproofRho ^ 2 / 16) *
          (dirichletEig k * Real.exp (-2 * dirichletEig k * disproofRho)) :=
    (hs_tr.mul_left (Real.exp (-36) / 18)).add (hs_q.mul_left (disproofRho ^ 2 / 16))
  have hpt_err : ∀ k : ℕ,
      |sineModeIterDeriv 0 k disproofX1 * sineModeIterDeriv 0 k disproofX2 *
          (ouModeVar 1 disproofM 20 disproofRho (1 : ℝ) k : ℝ) -
        c_lim * (2 * Real.sin (((k : ℝ) + 1) * π * disproofX1) *
          Real.sin (((k : ℝ) + 1) * π * disproofX2) *
          Real.exp (-2 * dirichletEig k * disproofRho))| ≤
      (Real.exp (-36) / 18) * Real.exp (-2 * dirichletEig k * disproofRho) +
        (disproofRho ^ 2 / 16) *
          (dirichletEig k * Real.exp (-2 * dirichletEig k * disproofRho)) := fun k ↦ by
    rw [← hc_def, sineModeIterDeriv_zero, sineModeIterDeriv_zero]
    obtain ⟨α_k, hα_def⟩ : ∃ a : ℝ, ouModeDamping 1 disproofM 20 k = a := ⟨_, rfl⟩
    have hα_eq : α_k = 18 + dirichletEig k * disproofRho ^ 2 / 4 := by
      rw [← hα_def, ouModeDamping_apply, spdeEigenvalue_apply]
      unfold disproofM
      field_simp [hρ_pos.ne']; ring
    have hα_ge18 : 18 ≤ α_k := by
      rw [hα_eq]; linarith [mul_nonneg (dirichletEig_nonneg k) (sq_nonneg disproofRho)]
    have hd_k : 0 < ouModeDamping 1 disproofM 20 k := by linarith [hα_def, hα_ge18]
    rw [ouModeVar_apply, coe_ornsteinUhlenbeckVar hd_k zero_le_one, ouModeSigma_apply, hα_def]
    have hexp_sq : (Real.exp (-dirichletEig k * disproofRho)) ^ 2 =
        Real.exp (-2 * dirichletEig k * disproofRho) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hfac_eq :
        (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * disproofX1)) *
          (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * disproofX2)) *
          (((Real.exp (-dirichletEig k * disproofRho)) ^ 2 / (2 * α_k)) *
            (1 - Real.exp (-2 * α_k * 1))) -
        ((1 - Real.exp (-36)) / 36) *
          (2 * Real.sin (((k : ℝ) + 1) * π * disproofX1) *
            Real.sin (((k : ℝ) + 1) * π * disproofX2) *
            Real.exp (-2 * dirichletEig k * disproofRho)) =
        (2 * Real.sin (((k : ℝ) + 1) * π * disproofX1) *
          Real.sin (((k : ℝ) + 1) * π * disproofX2) *
          Real.exp (-2 * dirichletEig k * disproofRho)) *
          ((1 - Real.exp (-2 * α_k)) / (2 * α_k) - (1 - Real.exp (-36)) / 36) := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      calc (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * disproofX1)) *
            (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * π * disproofX2)) *
            (((Real.exp (-dirichletEig k * disproofRho)) ^ 2 / (2 * α_k)) *
              (1 - Real.exp (-2 * α_k * 1))) -
          ((1 - Real.exp (-36)) / 36) *
            (2 * Real.sin (((k : ℝ) + 1) * π * disproofX1) *
              Real.sin (((k : ℝ) + 1) * π * disproofX2) *
              Real.exp (-2 * dirichletEig k * disproofRho))
          = ((Real.sqrt 2 * Real.sqrt 2) * Real.sin (((k : ℝ) + 1) * π * disproofX1) *
              Real.sin (((k : ℝ) + 1) * π * disproofX2) *
              (Real.exp (-dirichletEig k * disproofRho)) ^ 2) *
              ((1 - Real.exp (-2 * α_k * 1)) / (2 * α_k)) -
            ((1 - Real.exp (-36)) / 36) *
              (2 * Real.sin (((k : ℝ) + 1) * π * disproofX1) *
                Real.sin (((k : ℝ) + 1) * π * disproofX2) *
                Real.exp (-2 * dirichletEig k * disproofRho)) := by ring
        _ = _ := by rw [hsq2, hexp_sq, mul_one (-2 * α_k)]; ring
    rw [hfac_eq, abs_mul]
    have hamp_le : |2 * Real.sin (((k : ℝ) + 1) * π * disproofX1) *
        Real.sin (((k : ℝ) + 1) * π * disproofX2) *
        Real.exp (-2 * dirichletEig k * disproofRho)| ≤
        2 * Real.exp (-2 * dirichletEig k * disproofRho) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
      have hsin_prod : |Real.sin (((k : ℝ) + 1) * π * disproofX1)| *
          |Real.sin (((k : ℝ) + 1) * π * disproofX2)| ≤ 1 := by
        simpa only [mul_one] using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one
      calc 2 * |Real.sin (((k : ℝ) + 1) * π * disproofX1)| *
            |Real.sin (((k : ℝ) + 1) * π * disproofX2)| *
            Real.exp (-2 * dirichletEig k * disproofRho)
          = (2 * (|Real.sin (((k : ℝ) + 1) * π * disproofX1)| *
              |Real.sin (((k : ℝ) + 1) * π * disproofX2)|)) *
              Real.exp (-2 * dirichletEig k * disproofRho) := by ring
        _ ≤ (2 * 1) * Real.exp (-2 * dirichletEig k * disproofRho) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_prod zero_le_two)
              (Real.exp_pos _).le
        _ = 2 * Real.exp (-2 * dirichletEig k * disproofRho) := by ring
    have hα_pos : 0 < α_k := by linarith only [hα_ge18]
    have hdiff_α : |(1 - Real.exp (-2 * α_k)) / (2 * α_k) - (1 - Real.exp (-36)) / 36| ≤
        Real.exp (-36) / 36 + dirichletEig k * disproofRho ^ 2 / 32 := by
      have hexp_le36 : Real.exp (-2 * α_k) ≤ Real.exp (-36) :=
        Real.exp_le_exp.mpr (by linarith only [hα_ge18])
      have hinv_diff : 1 / 36 - 1 / (2 * α_k) ≤ dirichletEig k * disproofRho ^ 2 / 32 := by
        have h1 : 1 / 36 - 1 / (2 * α_k) = (α_k - 18) / (36 * α_k) := by
          field_simp [hα_pos.ne']; ring
        have hnum : α_k - 18 = dirichletEig k * disproofRho ^ 2 / 4 := by
          linarith only [hα_eq]
        rw [h1, hnum]
        have hden : (8 : ℝ) ≤ 36 * α_k := by linarith only [hα_ge18]
        calc (dirichletEig k * disproofRho ^ 2 / 4) / (36 * α_k)
            ≤ (dirichletEig k * disproofRho ^ 2 / 4) / 8 :=
              div_le_div_of_nonneg_left
                (div_nonneg (mul_nonneg (dirichletEig_nonneg k) (sq_nonneg disproofRho))
                  (by norm_num))
                (by norm_num) hden
          _ = dirichletEig k * disproofRho ^ 2 / 32 := by ring
      have h36_sub : (1 - Real.exp (-36)) / 36 = 1 / 36 - Real.exp (-36) / 36 :=
        sub_div 1 (Real.exp (-36)) 36
      have hup : (1 - Real.exp (-2 * α_k)) / (2 * α_k) - (1 - Real.exp (-36)) / 36 ≤
          Real.exp (-36) / 36 := by
        have hle1 : (1 - Real.exp (-2 * α_k)) / (2 * α_k) ≤ 1 / 36 := by
          have h1m : 1 - Real.exp (-2 * α_k) ≤ 1 := by linarith [Real.exp_pos (-2 * α_k)]
          exact (div_le_div_of_nonneg_right h1m (by positivity)).trans
            (one_div_le_one_div_of_le (by norm_num) (by linarith only [hα_ge18]))
        linarith only [hle1, h36_sub]
      have hlo : -((Real.exp (-36) / 36) + dirichletEig k * disproofRho ^ 2 / 32) ≤
          (1 - Real.exp (-2 * α_k)) / (2 * α_k) - (1 - Real.exp (-36)) / 36 := by
        have hge : (1 - Real.exp (-2 * α_k)) / (2 * α_k) ≥
            1 / (2 * α_k) - Real.exp (-36) / 36 := by
          rw [sub_div]
          have he_le : Real.exp (-2 * α_k) / (2 * α_k) ≤ Real.exp (-36) / 36 :=
            (div_le_div_of_nonneg_right hexp_le36 (by positivity)).trans
              (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num)
                (by linarith only [hα_ge18]))
          linarith only [he_le]
        have he36_pos : 0 < Real.exp (-36 : ℝ) := Real.exp_pos _
        linarith only [hge, hinv_diff, h36_sub, he36_pos]
      exact abs_le.mpr
        ⟨hlo, by linarith [hup, mul_nonneg (dirichletEig_nonneg k) (sq_nonneg disproofRho)]⟩
    calc |2 * Real.sin (((k : ℝ) + 1) * π * disproofX1) *
            Real.sin (((k : ℝ) + 1) * π * disproofX2) *
            Real.exp (-2 * dirichletEig k * disproofRho)| *
          |(1 - Real.exp (-2 * α_k)) / (2 * α_k) - (1 - Real.exp (-36)) / 36|
        ≤ (2 * Real.exp (-2 * dirichletEig k * disproofRho)) *
            (Real.exp (-36) / 36 + dirichletEig k * disproofRho ^ 2 / 32) :=
          mul_le_mul hamp_le hdiff_α (abs_nonneg _) (by positivity)
      _ = (Real.exp (-36) / 18) * Real.exp (-2 * dirichletEig k * disproofRho) +
            (disproofRho ^ 2 / 16) *
              (dirichletEig k * Real.exp (-2 * dirichletEig k * disproofRho)) := by ring
  have hts_diff :
      |(∑' k : ℕ, sineModeIterDeriv 0 k disproofX1 * sineModeIterDeriv 0 k disproofX2 *
          (ouModeVar 1 disproofM 20 disproofRho (1 : ℝ) k : ℝ)) -
        ∑' k : ℕ, c_lim * (2 * Real.sin (((k : ℝ) + 1) * π * disproofX1) *
          Real.sin (((k : ℝ) + 1) * π * disproofX2) *
          Real.exp (-2 * dirichletEig k * disproofRho))| ≤
      (Real.exp (-36) / 18) * trQ disproofRho +
        (disproofRho ^ 2 / 16) * qPartialHalfNormSq disproofRho := by
    rw [← hs_cov.tsum_sub hs_ker, ← Real.norm_eq_abs]
    have hs_sub := hs_cov.sub hs_ker
    refine (norm_tsum_le_tsum_norm hs_sub.norm).trans
      ((hs_sub.norm.tsum_le_tsum
        (fun k ↦ by rw [Real.norm_eq_abs]; exact hpt_err k) hs_err).trans_eq ?_)
    have hs_a := hs_tr.mul_left (Real.exp (-36) / 18)
    have hs_b := hs_q.mul_left (disproofRho ^ 2 / 16)
    rw [hs_a.tsum_add hs_b, tsum_mul_left, tsum_mul_left, trQ_def, qPartialHalfNormSq_def]
  have hexp36_small : Real.exp (-36 : ℝ) ≤ 1 / (2 : ℝ) ^ 36 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp36 : (2 : ℝ) ^ 36 ≤ Real.exp 36 :=
      (pow_le_pow_left₀ zero_le_two h2e 36).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hp36
  have herr1_le : (Real.exp (-36) / 18) * trQ disproofRho ≤ 1 := by
    have htr_bd := trQ_le hρ_pos
    have htr_nn : 0 ≤ trQ disproofRho := by
      rw [trQ_def]; exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    have htr_num : 1 / (12 * disproofRho) = (1000000 : ℝ) ^ 2 / 12 := by
      unfold disproofRho disproofS; norm_num
    rw [htr_num] at htr_bd
    calc (Real.exp (-36) / 18) * trQ disproofRho
        ≤ ((1 / (2 : ℝ) ^ 36) / 18) * ((1000000 : ℝ) ^ 2 / 12) :=
          mul_le_mul (div_le_div_of_nonneg_right hexp36_small (by norm_num))
            htr_bd htr_nn (by norm_num)
      _ ≤ 1 := by norm_num
  have herr2_le : (disproofRho ^ 2 / 16) * qPartialHalfNormSq disproofRho ≤ 1 := by
    calc (disproofRho ^ 2 / 16) * qPartialHalfNormSq disproofRho
        ≤ (disproofRho ^ 2 / 16) * (1 / (48 * disproofRho ^ 2)) :=
          mul_le_mul_of_nonneg_left (qPartialHalfNormSq_le hρ_pos) (by positivity)
      _ = 1 / 768 := by field_simp [hρ_pos.ne']; ring
      _ ≤ 1 := by norm_num
  have hker_ge : 2000 ≤ ∑' k : ℕ, c_lim *
      (2 * Real.sin (((k : ℝ) + 1) * π * disproofX1) *
        Real.sin (((k : ℝ) + 1) * π * disproofX2) *
        Real.exp (-2 * dirichletEig k * disproofRho)) := by
    rw [hts_ker]
    have hc_ge : 1 / 40 ≤ c_lim := by rw [← hc_def]; linarith only [hexp36_small]
    calc (2000 : ℝ) = (1 / 40) * 80000 := by norm_num
      _ ≤ c_lim * kKernel disproofRho disproofX1 disproofX2 :=
          mul_le_mul hc_ge disproof_kKernel_offdiag_ge (by norm_num) (by linarith only [hc_ge])
  have hlo := (abs_sub_le_iff.mp hts_diff).2
  change 1990 ≤ ∑' k : ℕ, sineModeIterDeriv 0 k disproofX1 * sineModeIterDeriv 0 k disproofX2 *
    (ouModeVar 1 disproofM 20 disproofRho (1 : ℝ) k : ℝ)
  linarith only [hlo, hker_ge, herr1_le, herr2_le]

/-- **Refutation of Theorem 5.2 (`\label{thm:6.3}`, `tex:1445-1451`)**:
the claimed two-point covariance upper bound fails under all standing §2.1 hypotheses. -/
theorem not_thm_6_3_covariance_bound :
    ¬ (∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (B : ℕ → ℝ≥0 → Ω → ℝ),
        @IsNormalCylindricalBrownian Ω ℕ mΩ ℱ B P →
        ∀ (ε δ γ K M ρ : ℝ) (T : ℝ≥0) (u : ℝ → ℝ) (hu : IsCompactlySupportedSmooth01 u),
          IsModelRegime ε δ γ K M ρ T →
          c2Const ε γ K ≤ 0 →
          1 - γ - ε + 4 * K < 0 →
          ∀ (x : Fin 2 → ℝ),
            (∀ i, x i ∈ Ioo (0 : ℝ) 1) →
            Function.Injective x →
            0 < cHat ρ x →
            let X : Fin 2 → Ω → ℝ := fun i ω ↦ spdePointwise ε δ γ K M ρ
              (toStateSpaceOfCont u hu.contDiff.continuous) B T ω (x i)
            |cov[X 0, X 1; P]| ^ 2 ≤
              ((Real.exp ((1 - γ - ε + 4 * K) * (T : ℝ)) - 1) / (1 - γ - ε + 4 * K)) ^ 2 *
                ((2 : ℝ) ^ 4 / (cHat ρ x) ^ 2) *
                kKernel ρ (x 0) (x 0) * kKernel ρ (x 1) (x 1)) := by
  intro hall
  obtain ⟨Ω, mΩ, _, P, ℱ, B, hB⟩ := exists_isNormalCylindricalBrownian ℕ
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨_, hρ_pos, _, hM_pos, hx_mem, hx_inj, _, _⟩ := disproof_basic_props
  obtain ⟨hcHat_pos, hrhs_le⟩ := disproof_cHat_and_rhs_bounds
  have hu0 : IsCompactlySupportedSmooth01 (0 : ℝ → ℝ) :=
    ⟨contDiff_const, by rw [tsupport, Function.support_zero, closure_empty]; exact empty_subset _⟩
  have hu0_eq : toStateSpaceOfCont (0 : ℝ → ℝ) hu0.contDiff.continuous = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_toStateSpaceOfCont hu0.contDiff.continuous,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with y h1 h2
    rw [h1, h2]
  have hineq := hall Ω mΩ P ℱ B hB 1 (1 / 2) 20 1 disproofM disproofRho 1 0 hu0
    (by rw [isModelRegime_iff]; refine ⟨zero_lt_one, le_rfl, by norm_num, by norm_num, one_pos,
          hM_pos, hρ_pos, zero_lt_one⟩)
    (by rw [c2Const_def]; norm_num)
    (by norm_num)
    disproofX hx_mem hx_inj hcHat_pos
  dsimp only at hineq
  simp only [hu0_eq, NNReal.coe_one] at hineq
  have hcov_ge := disproof_cov_ge hB
  have hx0 : disproofX 0 = disproofX1 := rfl
  have hx1 : disproofX 1 = disproofX2 := rfl
  have hlhs_gt : 2000 <
      |cov[fun ω ↦ spdePointwise 1 (1 / 2) 20 1 disproofM disproofRho 0 B 1 ω (disproofX 0),
        fun ω ↦ spdePointwise 1 (1 / 2) 20 1 disproofM disproofRho 0 B 1 ω (disproofX 1); P]| ^
        2 := by
    rw [hx0, hx1]
    have habs : (1990 : ℝ) ≤
        |cov[fun ω ↦ spdePointwise 1 (1 / 2) 20 1 disproofM disproofRho 0 B 1 ω disproofX1,
          fun ω ↦ spdePointwise 1 (1 / 2) 20 1 disproofM disproofRho 0 B 1 ω disproofX2; P]| :=
      hcov_ge.trans (le_abs_self _)
    calc (2000 : ℝ) < 1990 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) habs 2
  linarith only [hineq, hrhs_le, hlhs_gt]


end

end Papers.arxiv_2510_01950
