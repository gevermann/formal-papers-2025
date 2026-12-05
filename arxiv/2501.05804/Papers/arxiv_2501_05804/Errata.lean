module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato,
"Hamilton-Jacobi equations involving a Caputo time-fractional derivative",
arXiv:2501.05804 (v1), https://arxiv.org/abs/2501.05804.
Original paper copyright (c) 2025 Daniela Di Donato, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2501.05804/README.md.
-/

public import Papers.arxiv_2501_05804.SubsolutionWitnesses

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies (`arXiv:2501.05804v1`)

This module formalizes genuine-carrier counterexamples demonstrating why three mathematical errata
in `main.tex` (`arXiv:2501.05804v1`) fail as printed (additional
regularity and slope counterexamples for `Proposition 2.6` and its Remark are formalized in
`ErrataRegularity.lean`), matching the sharp repaired theorems proved in
`InverseSubordinatorPDE.lean`, `IntrinsicHopfLax.lean`, `IntrinsicRegularity.lean`,
`ShiftedHopfLax.lean`, `Subsolution.lean`, and `SubsolutionWitnesses.lean`:

1. **Proposition 2.2 (`\label{Prop2.2}`, `main.tex` lines 265 and 480)**: the boundary Dirac
   coefficient is written as `t ^ β / Γ(1 - β)` rather than `t ^ (-β) / Γ(1 - β)`. Under the
   Laplace transform at `s = 1` (`β = 1 / 2`), `t ^ (-β) / Γ(1 - β)` yields `1` (matching the
   boundary Laplace trace in `integral_exp_neg_mul_inverseStableDensity_time`) while
   `t ^ β / Γ(1 - β)` yields `1 / 2 ≠ 1`; moreover `D_{(0,t]}^{1-β} (τ ↦ τ ^ (-β) / Γ(1 - β)) = 0`
   on `(0, ∞)` (consistent with `main.tex` line 480) whereas
   `D_{(0,t]}^{1-β} (τ ↦ τ ^ β / Γ(1 - β)) ≠ 0`.
2. **Proposition 2.6(1) (`\label{prop2.6}`, `main.tex` line 304)**: placing deterministic `t`
   instead of stochastic `E_t` on the right-hand side makes the spatial modulus inequality false
   for `quadraticLag` on `euclideanCube 1 0 1` (`u_β(1, t) ≳ t ^ (-β)` whereas
   `C * √(L(t⁻¹ • (1 - 0))) = (C / √2) * t⁻¹` as `t → ∞`).
3. **Lemma 2.4, Remark Eq. (13), and Theorem 3.2 (`main.tex` lines 402, 414, 438)**: the condition
   `E_t ≥ 1` fails on a set of strictly positive probability for every `0 < β < 1` and `t > 0`,
   and omitting `E_t ≥ 1` invalidates `Lemma 2.4` on `euclideanCube 1 0 (1 / 10)` and invalidates
   `Theorem 3.2` on `euclideanCube 1 10 (101 / 10)` (where `K = 1 / 10 < 1`).

## Main declarations

* **Erratum 1 (`Proposition 2.2`)**: `integral_exp_neg_mul_rpow_neg_div_gamma`,
  `integral_exp_neg_mul_rpow_pos_div_gamma_half`, `erratum_prop2_2_laplace_boundary_mismatch`,
  `riemannLiouvilleDeriv_rpow_neg_div_gamma`, `riemannLiouvilleDeriv_rpow_pos_div_gamma`,
  `erratum_prop2_2_riemannLiouvilleDeriv_nonzero`.
* **Erratum 2 (`Proposition 2.6(1)`)**: `half_le_setIntegral_Ioc_inverseStableDensity`,
  `intrinsicHopfLax_tentCube_one_zero_eq`, `intrinsicHopfLax_tentCube_one_one_ge`,
  `erratum_prop2_6_one_deterministic_t_false`.
* **Erratum 3 (`Lemma 2.4`, `Remark (13)`, `Theorem 3.2`)**:
  `prob_inverseStableSubordinator_lt_one_pos`, `not_ae_one_le_inverseStableSubordinator`,
  `erratum_lemma2_4_pathwise_without_one_le`, `erratum_lemma2_4_expectation_without_one_le`,
  `erratum_theorem3_2_without_one_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_05804

/-! ### Erratum 1: Boundary Dirac coefficient in `Proposition 2.2` (`main.tex:265, 480`) -/

section Prop2_2Erratum

/-- Laplace transform of the corrected boundary coefficient `t ↦ t ^ (-β) / Γ(1 - β)`: for
`0 < β < 1` and `s > 0`,
`∫ t in Ioi 0, exp (-s * t) * (t ^ (-β) / Γ(1 - β)) = s ^ (β - 1)`. -/
theorem integral_exp_neg_mul_rpow_neg_div_gamma {β s : ℝ} (hβ1 : β < 1) (hs : 0 < s) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (t ^ (-β) / Real.Gamma (1 - β))) =
      s ^ (β - 1) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hG : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  have hΓ : (∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (-β)) = Real.Gamma (1 - β) := by
    rw [Real.Gamma_eq_integral h1β]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show (1 - β) - 1 = -β by ring]
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-u) * u ^ (-β)) 0 hs
  simp only [mul_zero, smul_eq_mul] at hchg
  have hpull : (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * (s * t) ^ (-β)) =
      s ^ (-β) * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (-β) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Real.mul_rpow hs.le ht.le, neg_mul]
    ring
  rw [hpull, hΓ] at hchg
  have hs_pow_ne : s ^ (-β) ≠ 0 := (Real.rpow_pos_of_pos hs (-β)).ne'
  have hbase : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (-β)) =
      s ^ (β - 1) * Real.Gamma (1 - β) := by
    have h1 := congrArg (fun x : ℝ ↦ (s ^ (-β))⁻¹ * x) hchg
    rw [inv_mul_cancel_left₀ hs_pow_ne] at h1
    rw [h1, ← mul_assoc, ← Real.rpow_neg hs.le, neg_neg, ← Real.rpow_neg_one,
      ← Real.rpow_add hs, add_comm]
    congr 2
    ring
  calc
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (t ^ (-β) / Real.Gamma (1 - β))) =
        (Real.Gamma (1 - β))⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (-β) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    _ = (Real.Gamma (1 - β))⁻¹ * (s ^ (β - 1) * Real.Gamma (1 - β)) := by rw [hbase]
    _ = s ^ (β - 1) := by field_simp [hG.ne']

/-- At `β = 1 / 2` and `s = 1`, the Laplace transform of the paper's misprinted boundary
coefficient `t ↦ t ^ (1 / 2) / Γ(1 - 1 / 2)` equals `1 / 2`. -/
theorem integral_exp_neg_mul_rpow_pos_div_gamma_half :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t) * (t ^ (1 / 2 : ℝ) / Real.Gamma (1 - 1 / 2))) =
      1 / 2 := by
  have hΓ32 : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (1 / 2 : ℝ)) = Real.Gamma (3 / 2) := by
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 3 / 2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    norm_num
  have hΓ_step : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    have h1 := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
    norm_num at h1 ⊢
    exact h1
  have hG12 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  calc
    (∫ t in Ioi (0 : ℝ), Real.exp (-t) * (t ^ (1 / 2 : ℝ) / Real.Gamma (1 - 1 / 2))) =
        (Real.Gamma (1 / 2 : ℝ))⁻¹ *
          ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (1 / 2 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      norm_num; ring
    _ = (Real.Gamma (1 / 2 : ℝ))⁻¹ * ((1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ)) := by
      rw [hΓ32, hΓ_step]
    _ = 1 / 2 := by field_simp [hG12]

/-- Laplace-domain discrepancy for `Proposition 2.2` (`\label{Prop2.2}`, `main.tex` line 265)
at `β = 1 / 2` and `s = 1`: the printed coefficient `t ^ β / Γ(1 - β)` integrates against
`e^(-t)` to `1 / 2`, whereas the true boundary trace `t ^ (-β) / Γ(1 - β)` integrates to `1`. -/
theorem erratum_prop2_2_laplace_boundary_mismatch :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t) * (t ^ (1 / 2 : ℝ) / Real.Gamma (1 - 1 / 2))) = 1 / 2 ∧
      (∫ t in Ioi (0 : ℝ),
        Real.exp (-t) * (t ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2))) = 1 ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-t) * (t ^ (1 / 2 : ℝ) / Real.Gamma (1 - 1 / 2))) ≠
        ∫ t in Ioi (0 : ℝ),
          Real.exp (-t) * (t ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) := by
  have hpos := integral_exp_neg_mul_rpow_pos_div_gamma_half
  have hneg := integral_exp_neg_mul_rpow_neg_div_gamma (β := (1 / 2 : ℝ)) (s := 1)
    (by norm_num) one_pos
  simp only [neg_one_mul, Real.one_rpow] at hneg
  refine ⟨hpos, hneg, ?_⟩
  rw [hpos, hneg]
  norm_num

/-- Annihilation of the true boundary coefficient `τ ↦ τ ^ (-β) / Γ(1 - β)` under
`D_{(0,t]}^{1 - β}` for all `0 < β < 1` and `t > 0`, validating the reduction in `main.tex`
line 480. -/
theorem riemannLiouvilleDeriv_rpow_neg_div_gamma {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    riemannLiouvilleDeriv (1 - β) 0 (fun τ : ℝ ↦ τ ^ (-β) / Real.Gamma (1 - β)) t = 0 := by
  rw [riemannLiouvilleDeriv_def]
  have hfun : (fun τ : ℝ ↦ τ ^ (-β) / Real.Gamma (1 - β)) =
      (Real.Gamma (1 - β))⁻¹ • fun τ : ℝ ↦ (τ - 0) ^ ((1 - β) - 1) := by
    ext τ
    simp [smul_eq_mul, div_eq_inv_mul, show (1 - β) - 1 = -β by ring]
  have hsmul : riemannLiouvilleIntegral (1 - (1 - β)) 0
      ((Real.Gamma (1 - β))⁻¹ • fun τ : ℝ ↦ (τ - 0) ^ ((1 - β) - 1)) =
      fun x : ℝ ↦ (Real.Gamma (1 - β))⁻¹ *
        riemannLiouvilleIntegral (1 - (1 - β)) 0 (fun τ : ℝ ↦ (τ - 0) ^ ((1 - β) - 1)) x := by
    ext x
    rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul]
  rw [hfun, hsmul, deriv_const_mul_field]
  have h0 := riemannLiouvilleDeriv_sub_rpow_self (sub_pos.mpr hβ1) (by linarith) ht
  rw [riemannLiouvilleDeriv_def] at h0
  rw [h0, mul_zero]

/-- Explicit nonzero value of `D_{(0,t]}^{1 - β}` applied to the misprinted boundary coefficient
`τ ↦ τ ^ β / Γ(1 - β)` for all `0 < β < 1` and `t > 0`. -/
theorem riemannLiouvilleDeriv_rpow_pos_div_gamma {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    riemannLiouvilleDeriv (1 - β) 0 (fun τ : ℝ ↦ τ ^ β / Real.Gamma (1 - β)) t =
      (2 * β * Real.Gamma (β + 1) / (Real.Gamma (2 * β + 1) * Real.Gamma (1 - β))) *
        t ^ (2 * β - 1) := by
  rw [riemannLiouvilleDeriv_def]
  let c : ℝ := Real.Gamma (β + 1) / (Real.Gamma (2 * β + 1) * Real.Gamma (1 - β))
  have hev : riemannLiouvilleIntegral (1 - (1 - β)) 0
      (fun τ : ℝ ↦ τ ^ β / Real.Gamma (1 - β)) =ᶠ[𝓝 t] fun τ : ℝ ↦ c * τ ^ (2 * β) := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    have hfun : (fun s : ℝ ↦ s ^ β / Real.Gamma (1 - β)) =
        (Real.Gamma (1 - β))⁻¹ • fun s : ℝ ↦ (s - 0) ^ β := by
      ext s; simp [smul_eq_mul, div_eq_inv_mul]
    rw [show (1 : ℝ) - (1 - β) = β by ring, hfun, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub_rpow hβ0 (by linarith) hτ_pos, sub_zero,
      show β + β = 2 * β by ring]
    dsimp only [c]
    ring
  have hd : HasDerivAt (fun τ : ℝ ↦ c * τ ^ (2 * β)) (c * (2 * β * t ^ (2 * β - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul c
  have hderiv := (hd.congr_of_eventuallyEq hev).deriv
  refine hderiv.trans ?_
  dsimp only [c]
  ring

/-- Contradiction with `main.tex` line 480 when using `t ^ β / Γ(1 - β)` from `Proposition 2.2`:
at `β = 1 / 2` and `t = 1`, `D_{(0,t]}^{1 - β} (τ ↦ τ ^ β / Γ(1 - β)) t = 1 / 2 ≠ 0`, whereas
`D_{(0,t]}^{1 - β} (τ ↦ τ ^ (-β) / Γ(1 - β)) t = 0`. -/
theorem erratum_prop2_2_riemannLiouvilleDeriv_nonzero :
    riemannLiouvilleDeriv (1 - 1 / 2 : ℝ) 0
        (fun τ : ℝ ↦ τ ^ (1 / 2 : ℝ) / Real.Gamma (1 - 1 / 2)) 1 = 1 / 2 ∧
      riemannLiouvilleDeriv (1 - 1 / 2 : ℝ) 0
        (fun τ : ℝ ↦ τ ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) 1 = 0 ∧
      riemannLiouvilleDeriv (1 - 1 / 2 : ℝ) 0
        (fun τ : ℝ ↦ τ ^ (1 / 2 : ℝ) / Real.Gamma (1 - 1 / 2)) 1 ≠ 0 := by
  have hpos := riemannLiouvilleDeriv_rpow_pos_div_gamma (β := (1 / 2 : ℝ)) (t := 1)
    (by norm_num) (by norm_num) one_pos
  have hneg := riemannLiouvilleDeriv_rpow_neg_div_gamma (β := (1 / 2 : ℝ)) (t := 1)
    (by norm_num) (by norm_num) one_pos
  have hΓ32 : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) :=
    Real.Gamma_add_one (by norm_num)
  have hG12 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hval : (2 * (1 / 2 : ℝ) * Real.Gamma ((1 / 2 : ℝ) + 1) /
      (Real.Gamma (2 * (1 / 2 : ℝ) + 1) * Real.Gamma (1 - 1 / 2 : ℝ))) *
        (1 : ℝ) ^ (2 * (1 / 2 : ℝ) - 1) = 1 / 2 := by
    rw [hΓ32, Real.one_rpow, show 2 * (1 / 2 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two,
      show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]
    field_simp [hG12]
  rw [hval] at hpos
  refine ⟨hpos, hneg, ?_⟩
  rw [hpos]
  norm_num

end Prop2_2Erratum

/-! ### Erratum 2: Deterministic-`t` bound in `Proposition 2.6(1)` (`main.tex:304`) -/

section Prop2_6Erratum

private theorem ae_pos_inverseStableSubordinator_err {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    ∀ᵐ ω ∂(stableSubPathLaw (2 * β)), 0 < inverseStableSubordinator t ω := by
  have hmap_0 : (stableSubPathLaw (2 * β)) {ω | inverseStableSubordinator t ω ≤ 0} = 0 := by
    have hmeas := measurable_inverseStableSubordinator t
    have heq : (stableSubPathLaw (2 * β)) {ω | inverseStableSubordinator t ω ≤ 0} =
        ((stableSubPathLaw (2 * β)).map (inverseStableSubordinator t)) (Iic 0) := by
      rw [Measure.map_apply hmeas measurableSet_Iic]; rfl
    rw [heq, map_inverseStableSubordinator hβ0 hβ1 ht, withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero_iff measurableSet_Iic
        (measurable_inverseStableDensity β t).ennreal_ofReal]
    filter_upwards with r hr
    simp [inverseStableDensity_of_nonpos_left β hr t]
  rw [ae_iff]
  convert hmap_0 using 2
  ext ω; simp [not_lt]

/-- Markov lower tail bound for `inverseStableDensity`: for `0 < β < 1`, `t > 0`, and any cutoff
`M > 0` satisfying `2 * E[E_t] ≤ M`, the probability mass of `(0, M]` is at least `1 / 2`. -/
theorem half_le_setIntegral_Ioc_inverseStableDensity {β t M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) (hM : 0 < M) (hM_mom : 2 * inverseStableMomentConst 1 β * t ^ β ≤ M) :
    (1 / 2 : ℝ) ≤ ∫ r in Ioc (0 : ℝ) M, inverseStableDensity β r t := by
  have hint_oi := integrableOn_inverseStableDensity hβ0 hβ1 ht
  have hint_ioc : IntegrableOn (fun r : ℝ ↦ inverseStableDensity β r t) (Ioc 0 M) volume :=
    hint_oi.mono_set Ioc_subset_Ioi_self
  have hint_ioi : IntegrableOn (fun r : ℝ ↦ inverseStableDensity β r t) (Ioi M) volume :=
    hint_oi.mono_set (Ioi_subset_Ioi hM.le)
  have hsum :
      (∫ r in Ioc (0 : ℝ) M, inverseStableDensity β r t) +
          (∫ r in Ioi M, inverseStableDensity β r t) = 1 := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi hint_ioc hint_ioi,
      Ioc_union_Ioi_eq_Ioi hM.le, setIntegral_inverseStableDensity_Ioi hβ0 hβ1 ht]
  have hint_id_oi :
      IntegrableOn (fun r : ℝ ↦ r * inverseStableDensity β r t) (Ioi 0) volume := by
    simpa [Real.rpow_one] using integrableOn_rpow_mul_inverseStableDensity hβ0 hβ1 ht one_pos
  have hint_id_ioi :
      IntegrableOn (fun r : ℝ ↦ r * inverseStableDensity β r t) (Ioi M) volume :=
    hint_id_oi.mono_set (Ioi_subset_Ioi hM.le)
  have hmarkov : M * (∫ r in Ioi M, inverseStableDensity β r t) ≤
      inverseStableMomentConst 1 β * t ^ β := by
    calc
      M * (∫ r in Ioi M, inverseStableDensity β r t) =
          ∫ r in Ioi M, M * inverseStableDensity β r t := (integral_const_mul _ _).symm
      _ ≤ ∫ r in Ioi M, r * inverseStableDensity β r t := by
          refine setIntegral_mono_on (hint_ioi.const_mul M) hint_id_ioi measurableSet_Ioi
            fun r hr ↦ ?_
          exact mul_le_mul_of_nonneg_right (mem_Ioi.mp hr).le (inverseStableDensity_nonneg hβ0 r t)
      _ ≤ ∫ r in Ioi (0 : ℝ), r * inverseStableDensity β r t := by
          refine setIntegral_mono_set hint_id_oi ?_ (Ioi_subset_Ioi hM.le).eventuallySubset
          exact ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
            mul_nonneg (mem_Ioi.mp hr).le (inverseStableDensity_nonneg hβ0 r t)
      _ = inverseStableMomentConst 1 β * t ^ β := integral_id_mul_inverseStableDensity hβ0 hβ1 ht
  have htail_le : (∫ r in Ioi M, inverseStableDensity β r t) ≤ 1 / 2 := by
    rw [le_div_iff₀ zero_lt_two]
    have h2 : M * ((∫ r in Ioi M, inverseStableDensity β r t) * 2) ≤ M * 1 := by linarith
    exact le_of_mul_le_mul_left h2 hM
  linarith

/-- Exact zero value of `u_β` at the lower corner `cube1Pt 0` of `euclideanCube 1 0 1` for
every `0 < β < 1` and `t > 0`. -/
theorem intrinsicHopfLax_tentCube_one_zero_eq {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
        (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β t
        (cube1Pt 0 ⟨le_rfl, zero_le_one⟩) = 0 := by
  rw [intrinsicHopfLax_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_pos_inverseStableSubordinator_err hβ0 hβ1 ht] with ω hω
  rw [fiberHopfLax_tentCube_one_zero_one_eq hω ⟨le_rfl, zero_le_one⟩]
  simp [hω.not_ge]

/-- Uniform tail lower bound on `u_β(cube1Pt 1, t)` for `euclideanCube 1 0 1`: for any `0 < β < 1`
and `t > 0`, with `M = max 1 (2 * C(1, β) * t ^ β)`, we have `1 / (4 * M) ≤ u_β(cube1Pt 1, t)`. -/
theorem intrinsicHopfLax_tentCube_one_one_ge {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    1 / (4 * max 1 (2 * inverseStableMomentConst 1 β * t ^ β)) ≤
      intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
        (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β t
        (cube1Pt 1 ⟨zero_le_one, le_rfl⟩) := by
  have hsec := isSectionOf_val_tentCube 1 0 1 zero_le_one
  have hπ := continuous_tentCube 1 0 1 zero_le_one
  have hf : Continuous (Subtype.val : euclideanCube 1 0 1 → EuclideanSpace ℝ (Fin 1)) :=
    continuous_subtype_val
  let M : ℝ := max 1 (2 * inverseStableMomentConst 1 β * t ^ β)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hM_mom : 2 * inverseStableMomentConst 1 β * t ^ β ≤ M := le_max_right _ _
  have hhalf := half_le_setIntegral_Ioc_inverseStableDensity hβ0 hβ1 ht hM_pos hM_mom
  have hint_oi := integrableOn_fiberHopfLax_mul_inverseStableDensity hsec hπ hf
    continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht
    (cube1Pt 1 ⟨zero_le_one, le_rfl⟩)
  have hint_ioc : IntegrableOn (fun r : ℝ ↦
      fiberHopfLax hsec hπ quadraticLag r (cube1Pt 1 ⟨zero_le_one, le_rfl⟩) *
        inverseStableDensity β r t) (Ioc 0 M) volume :=
    hint_oi.mono_set Ioc_subset_Ioi_self
  have hker_nn : ∀ {r : ℝ}, 0 < r →
      0 ≤ fiberHopfLax hsec hπ quadraticLag r (cube1Pt 1 ⟨zero_le_one, le_rfl⟩) := by
    intro r hr
    rw [fiberHopfLax_tentCube_one_zero_one_eq hr ⟨zero_le_one, le_rfl⟩]
    split_ifs with hr1 <;> [linarith; positivity]
  have hker_ge : ∀ {r : ℝ}, 0 < r → r ≤ M →
      1 / (2 * M) ≤ fiberHopfLax hsec hπ quadraticLag r (cube1Pt 1 ⟨zero_le_one, le_rfl⟩) := by
    intro r hr hrM
    rw [fiberHopfLax_tentCube_one_zero_one_eq hr ⟨zero_le_one, le_rfl⟩]
    split_ifs with hr1
    · have h12 : 1 / (2 * M) ≤ 1 / 2 :=
        one_div_le_one_div_of_le zero_lt_two (by linarith)
      linarith
    · rw [one_pow]
      exact div_le_div_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)
        (by positivity : (0 : ℝ) < 2 * r) (by linarith : 2 * r ≤ 2 * M)
  rw [intrinsicHopfLax_eq_integral_density hsec hπ hf continuous_quadraticLag
    bddBelow_range_quadraticLag hβ0 hβ1 ht]
  calc
    1 / (4 * M) = (1 / (2 * M)) * (1 / 2) := by ring
    _ ≤ (1 / (2 * M)) * ∫ r in Ioc (0 : ℝ) M, inverseStableDensity β r t :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ = ∫ r in Ioc (0 : ℝ) M, (1 / (2 * M)) * inverseStableDensity β r t :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ r in Ioc (0 : ℝ) M,
          fiberHopfLax hsec hπ quadraticLag r (cube1Pt 1 ⟨zero_le_one, le_rfl⟩) *
            inverseStableDensity β r t := by
        refine setIntegral_mono_on
          ((integrableOn_inverseStableDensity hβ0 hβ1 ht).mono_set Ioc_subset_Ioi_self
            |>.const_mul _)
          hint_ioc measurableSet_Ioc fun r hr ↦ ?_
        exact mul_le_mul_of_nonneg_right (hker_ge hr.1 hr.2) (inverseStableDensity_nonneg hβ0 r t)
    _ ≤ ∫ r in Ioi (0 : ℝ),
          fiberHopfLax hsec hπ quadraticLag r (cube1Pt 1 ⟨zero_le_one, le_rfl⟩) *
            inverseStableDensity β r t := by
        refine setIntegral_mono_set hint_oi ?_ Ioc_subset_Ioi_self.eventuallySubset
        exact ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
          mul_nonneg (hker_nn (mem_Ioi.mp hr)) (inverseStableDensity_nonneg hβ0 r t)

/-- Counterexample to the deterministic-`t` version of `Proposition 2.6(1)` (`\label{prop2.6}`,
`main.tex` line 304): on the compact metric domain `euclideanCube 1 0 1` with open quotient map
`tentCube 1 0 1 zero_le_one`, intrinsically `1`-Lipschitz section `Subtype.val`, and
`L = quadraticLag`, for every `0 < β < 1`, every constant `C : ℝ`, and every `T : ℝ`, there exists
`t > max 0 T` violating
`|u_β(x, t) - u_β(y, t)| ≤ C * max(√(L((f x - f y)/t)), √(L((f y - f x)/t)))`
at `x = 1`, `y = 0`. -/
theorem erratum_prop2_6_one_deterministic_t_false {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (C T : ℝ) :
    ∃ t > max 0 T,
      C * max (Real.sqrt (quadraticLag (t⁻¹ • ((cube1Pt 1 ⟨zero_le_one, le_rfl⟩ :
          EuclideanSpace ℝ (Fin 1)) - (cube1Pt 0 ⟨le_rfl, zero_le_one⟩ :
          EuclideanSpace ℝ (Fin 1))))))
        (Real.sqrt (quadraticLag (t⁻¹ • ((cube1Pt 0 ⟨le_rfl, zero_le_one⟩ :
          EuclideanSpace ℝ (Fin 1)) - (cube1Pt 1 ⟨zero_le_one, le_rfl⟩ :
          EuclideanSpace ℝ (Fin 1)))))) <
        |intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
            (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β t
            (cube1Pt 1 ⟨zero_le_one, le_rfl⟩) -
          intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
            (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β t
            (cube1Pt 0 ⟨le_rfl, zero_le_one⟩)| := by
  let x := cube1Pt 1 ⟨zero_le_one, le_rfl⟩
  let y := cube1Pt 0 ⟨le_rfl, zero_le_one⟩
  let A : ℝ := max C 0 / Real.sqrt 2
  have hA_nn : 0 ≤ A := div_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)
  have hC1_nn : 0 ≤ inverseStableMomentConst 1 β :=
    inverseStableMomentConst_nonneg zero_le_one hβ0.le
  have hpow_tend : Tendsto (fun t : ℝ ↦ t ^ (1 - β)) atTop atTop :=
    tendsto_rpow_atTop (sub_pos.mpr hβ1)
  have hev : ∀ᶠ t : ℝ in atTop,
      max 0 T < t ∧ 4 * A < t ∧ 8 * inverseStableMomentConst 1 β * A < t ^ (1 - β) := by
    refine (eventually_gt_atTop (max 0 T)).and
      ((eventually_gt_atTop (4 * A)).and
        (hpow_tend.eventually_gt_atTop (8 * inverseStableMomentConst 1 β * A)))
  obtain ⟨t, ht_max, ht_A, ht_pow⟩ := hev.exists
  have ht_pos : 0 < t := lt_of_le_of_lt (le_max_left 0 T) ht_max
  refine ⟨t, ht_max, ?_⟩
  have hx0 : (x : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 :=
    cube1Pt_val_ofLp 1 ⟨zero_le_one, le_rfl⟩ 0
  have hy0 : (y : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 :=
    cube1Pt_val_ofLp 0 ⟨le_rfl, zero_le_one⟩ 0
  have hnorm_xy : ‖(x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    have hsub :
        |(x : EuclideanSpace ℝ (Fin 1)).ofLp 0 - (y : EuclideanSpace ℝ (Fin 1)).ofLp 0| = 1 := by
      rw [hx0, hy0]; norm_num
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    exact hsub
  have hnorm_yx : ‖(y : EuclideanSpace ℝ (Fin 1)) - (x : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    rw [norm_sub_rev, hnorm_xy]
  have hrhs_eq : max (Real.sqrt (quadraticLag (t⁻¹ • ((x : EuclideanSpace ℝ (Fin 1)) - y.1))))
      (Real.sqrt (quadraticLag (t⁻¹ • ((y : EuclideanSpace ℝ (Fin 1)) - x.1)))) =
      (1 / Real.sqrt 2) * t⁻¹ := by
    rw [sqrt_quadraticLag, sqrt_quadraticLag, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht_pos), hnorm_xy, hnorm_yx, mul_one, max_self]
  have hCA : C * ((1 / Real.sqrt 2) * t⁻¹) ≤ A * t⁻¹ := by
    have h1 : C * (1 / Real.sqrt 2) ≤ A := by
      dsimp only [A]
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    calc
      C * ((1 / Real.sqrt 2) * t⁻¹) = (C * (1 / Real.sqrt 2)) * t⁻¹ := by ring
      _ ≤ A * t⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr ht_pos.le)
  have hM_bound : 4 * max 1 (2 * inverseStableMomentConst 1 β * t ^ β) * A < t := by
    have h2 : 4 * (2 * inverseStableMomentConst 1 β * t ^ β) * A < t := by
      have hmul := mul_lt_mul_of_pos_right ht_pow (Real.rpow_pos_of_pos ht_pos β)
      rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one] at hmul
      linarith
    rcases le_total 1 (2 * inverseStableMomentConst 1 β * t ^ β) with h | h
    · rw [max_eq_right h]; exact h2
    · rw [max_eq_left h]; linarith
  have h4M_pos : 0 < 4 * max 1 (2 * inverseStableMomentConst 1 β * t ^ β) := by positivity
  have hAt_lt : A * t⁻¹ < 1 / (4 * max 1 (2 * inverseStableMomentConst 1 β * t ^ β)) := by
    rw [← div_eq_mul_inv, div_lt_div_iff₀ ht_pos h4M_pos, one_mul]
    linarith
  have h_u0 : intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
      (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β t y = 0 :=
    intrinsicHopfLax_tentCube_one_zero_eq hβ0 hβ1 ht_pos
  have h_u1 := intrinsicHopfLax_tentCube_one_one_ge hβ0 hβ1 ht_pos
  have h_abs : 1 / (4 * max 1 (2 * inverseStableMomentConst 1 β * t ^ β)) ≤
      |intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
          (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β t x -
        intrinsicHopfLax (isSectionOf_val_tentCube 1 0 1 zero_le_one)
          (continuous_tentCube 1 0 1 zero_le_one) quadraticLag β t y| := by
    rw [h_u0, sub_zero]
    exact h_u1.trans (le_abs_self _)
  rw [hrhs_eq]
  linarith

end Prop2_6Erratum

/-! ### Erratum 3: Unreachable `E_t ≥ 1`, `Lemma 2.4`, and `Theorem 3.2` without `1 ≤ K` -/

section SubsolutionErratum

/-- For every `0 < β < 1` and `t > 0`, the event `{ω | inverseStableSubordinator t ω < 1}` has
strictly positive probability under `stableSubPathLaw (2 * β)`. -/
theorem prob_inverseStableSubordinator_lt_one_pos {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    0 < (stableSubPathLaw (2 * β)).real {ω | inverseStableSubordinator t ω < 1} := by
  have hsub : {ω | inverseStableSubordinator t ω ≤ 1 / 2} ⊆
      {ω | inverseStableSubordinator t ω < 1} :=
    fun ω hω ↦ lt_of_le_of_lt (show inverseStableSubordinator t ω ≤ 1 / 2 from hω) (by norm_num)
  have hle : (stableSubPathLaw (2 * β)).real {ω | inverseStableSubordinator t ω ≤ 1 / 2} ≤
      (stableSubPathLaw (2 * β)).real {ω | inverseStableSubordinator t ω < 1} :=
    measureReal_mono hsub (measure_ne_top _ _)
  rw [prob_inverseStableSubordinator_le_eq_integral hβ0 hβ1 ht (by norm_num)] at hle
  have hint_ioc :
      IntegrableOn (fun r : ℝ ↦ inverseStableDensity β r t) (Ioc 0 (1 / 2)) volume :=
    (integrableOn_inverseStableDensity hβ0 hβ1 ht).mono_set Ioc_subset_Ioi_self
  have hnn_ioc :
      0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (1 / 2))] fun r : ℝ ↦ inverseStableDensity β r t :=
    ae_of_all _ fun r ↦ inverseStableDensity_nonneg hβ0 r t
  have hpos_int : 0 < ∫ r in Ioc (0 : ℝ) (1 / 2), inverseStableDensity β r t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn_ioc hint_ioc]
    have hsub_supp :
        Ioo (0 : ℝ) (1 / 2) ⊆
          Function.support (fun r : ℝ ↦ inverseStableDensity β r t) ∩ Ioc 0 (1 / 2) := by
      intro r hr
      refine ⟨?_, hr.1, hr.2.le⟩
      have hpos_d : 0 < inverseStableDensity β r t := by
        rw [inverseStableDensity_of_pos hr.1 ht]
        have hsd : 0 < stableSubDensity (2 * β) 1 (t * r ^ (-1 / β)) :=
          (stableSubDensity_pos_iff (by linarith) (by linarith) one_pos).mpr
            (mul_pos ht (Real.rpow_pos_of_pos hr.1 _))
        exact mul_pos (mul_pos (div_pos ht hβ0) (Real.rpow_pos_of_pos hr.1 _)) hsd
      exact ne_of_gt hpos_d
    have hvol : (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) (1 / 2)) := by
      rw [Real.volume_Ioo]
      norm_num
    exact lt_of_lt_of_le hvol (measure_mono hsub_supp)
  exact lt_of_lt_of_le hpos_int hle

/-- Consequently `∀ᵐ ω ∂(stableSubPathLaw (2 * β)), 1 ≤ inverseStableSubordinator t ω` is false
for every `0 < β < 1` and `t > 0`, refuting the standing `E_t ≥ 1` hypothesis in `Lemma 2.4`,
`Remark (13)`, and `Theorem 3.2` (`main.tex` lines 402, 414, 438). -/
theorem not_ae_one_le_inverseStableSubordinator {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    ¬ ∀ᵐ ω ∂(stableSubPathLaw (2 * β)), 1 ≤ inverseStableSubordinator t ω := by
  intro hae
  have h0 : (stableSubPathLaw (2 * β)) {ω | inverseStableSubordinator t ω < 1} = 0 := by
    rw [ae_iff] at hae
    convert hae using 2
    ext ω; simp [not_le]
  have hpos := prob_inverseStableSubordinator_lt_one_pos hβ0 hβ1 ht
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl _ hpos

private theorem fiberHopfLax_tentCube_interval_ge {a b : ℝ} (hab : a ≤ b) {r x₀ : ℝ} (hr : 0 < r)
    (hx₀ : x₀ ∈ Icc a b) :
    x₀ - r / 2 ≤
      fiberHopfLax (isSectionOf_val_tentCube 1 a b hab) (continuous_tentCube 1 a b hab)
        quadraticLag r (cube1IntervalPt a b x₀ hx₀) := by
  rw [fiberHopfLax_tentCube_interval_eq hab hr hx₀]
  split_ifs
  · linarith
  · have h2r : 0 < 2 * r := by positivity
    have hsq : 2 * r * ((x₀ - a) - r / 2) ≤ (x₀ - a) ^ 2 := by
      nlinarith [sq_nonneg ((x₀ - a) - r)]
    have hdiv := (le_div_iff₀' h2r).mpr hsq
    linarith

/-- Pathwise counterexample to `Lemma 2.4` (`\label{Lemma2.4}`, `main.tex` line 414) when
`E_t ≥ 1` fails: on `euclideanCube 1 0 (1 / 10)` (`K = 1 / 10`), taking `0 < r₁ = 1 / 100 <
r₂ = 1 / 50 < 1`, `x = 1 / 10`, `y = 0`, we have
`fiberHopfLax ... r₂ x = 9 / 100 > 1 / 100 = (√2 * K) * ((r₂ - r₁) * √(L((f x - f y)/(r₂ - r₁)))) +
  fiberHopfLax ... r₁ y`. -/
theorem erratum_lemma2_4_pathwise_without_one_le :
    let hab : (0 : ℝ) ≤ 1 / 10 := by norm_num
    let hsec := isSectionOf_val_tentCube 1 0 (1 / 10) hab
    let hπ := continuous_tentCube 1 0 (1 / 10) hab
    let x := cube1IntervalPt 0 (1 / 10) (1 / 10) ⟨hab, le_rfl⟩
    let y := cube1IntervalPt 0 (1 / 10) 0 ⟨le_rfl, hab⟩
    (Real.sqrt 2 * intrinsicSectionBound (tentCube 1 0 (1 / 10) hab) Subtype.val) *
        (((1 / 50 : ℝ) - 1 / 100) *
          Real.sqrt (quadraticLag (((1 / 50 : ℝ) - 1 / 100)⁻¹ • (x.1 - y.1)))) +
        fiberHopfLax hsec hπ quadraticLag (1 / 100) y <
      fiberHopfLax hsec hπ quadraticLag (1 / 50) x := by
  intro hab hsec hπ x y
  have hx : fiberHopfLax hsec hπ quadraticLag (1 / 50) x = 9 / 100 := by
    dsimp only [x]
    rw [fiberHopfLax_tentCube_interval_eq hab (by norm_num) ⟨hab, le_rfl⟩]
    norm_num
  have hy : fiberHopfLax hsec hπ quadraticLag (1 / 100) y = 0 := by
    dsimp only [y]
    rw [fiberHopfLax_tentCube_interval_eq hab (by norm_num) ⟨le_rfl, hab⟩]
    norm_num
  have hK : intrinsicSectionBound (tentCube 1 0 (1 / 10) hab) Subtype.val = 1 / 10 := by
    simp
  have hx0 : (x : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 / 10 :=
    cube1IntervalPt_val_ofLp 0 (1 / 10) (1 / 10) ⟨hab, le_rfl⟩ 0
  have hy0 : (y : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 :=
    cube1IntervalPt_val_ofLp 0 (1 / 10) 0 ⟨le_rfl, hab⟩ 0
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1))‖ = 1 / 10 := by
    have hsub :
        |(x : EuclideanSpace ℝ (Fin 1)).ofLp 0 - (y : EuclideanSpace ℝ (Fin 1)).ofLp 0| =
          1 / 10 := by
      rw [hx0, hy0]; norm_num
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    exact hsub
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hrhs :
      (Real.sqrt 2 * intrinsicSectionBound (tentCube 1 0 (1 / 10) hab) Subtype.val) *
          (((1 / 50 : ℝ) - 1 / 100) *
            Real.sqrt (quadraticLag (((1 / 50 : ℝ) - 1 / 100)⁻¹ • (x.1 - y.1)))) =
        1 / 100 := by
    have hdiff_pos : (0 : ℝ) < (1 / 50 : ℝ) - 1 / 100 := by norm_num
    rw [hK, sqrt_quadraticLag, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdiff_pos),
      hnorm]
    field_simp [hsq2]
    norm_num
  rw [hx, hy, hrhs]
  norm_num

/-- Expectation counterexample to `Lemma 2.4` (`\label{Lemma2.4}`, `main.tex` line 416) without
`E_t ≥ 1`: on `euclideanCube 1 0 (1 / 10)` (`K = 1 / 10 < 1`) with `x = 1 / 10` and `y = 0`, for
every `0 < β < 1` there exists `t > 0` such that for all `0 < s < t`,
`u_β(x, t) > K * ‖f x - f y‖ + u_β(y, s)`. -/
theorem erratum_lemma2_4_expectation_without_one_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let hab : (0 : ℝ) ≤ 1 / 10 := by norm_num
    let hsec := isSectionOf_val_tentCube 1 0 (1 / 10) hab
    let hπ := continuous_tentCube 1 0 (1 / 10) hab
    let x := cube1IntervalPt 0 (1 / 10) (1 / 10) ⟨hab, le_rfl⟩
    let y := cube1IntervalPt 0 (1 / 10) 0 ⟨le_rfl, hab⟩
    ∃ t > 0, ∀ s ∈ Ioo 0 t,
      intrinsicSectionBound (tentCube 1 0 (1 / 10) hab) Subtype.val *
          ‖(x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1))‖ +
        intrinsicHopfLax hsec hπ quadraticLag β s y <
      intrinsicHopfLax hsec hπ quadraticLag β t x := by
  intro hab hsec hπ x y
  have hf : Continuous (Subtype.val : euclideanCube 1 0 (1 / 10) → EuclideanSpace ℝ (Fin 1)) :=
    continuous_subtype_val
  have hC_pos : 0 < inverseStableMomentConst 1 β :=
    inverseStableMomentConst_pos zero_le_one hβ0.le
  let t : ℝ := (1 / (20 * inverseStableMomentConst 1 β)) ^ (1 / β)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht_pow : inverseStableMomentConst 1 β * t ^ β = 1 / 20 := by
    dsimp only [t]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
    field_simp [hC_pos.ne']
  refine ⟨t, ht_pos, fun s hs ↦ ?_⟩
  have hus : intrinsicHopfLax hsec hπ quadraticLag β s y = 0 := by
    rw [intrinsicHopfLax_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_pos_inverseStableSubordinator_err hβ0 hβ1 hs.1] with ω hω
    rw [fiberHopfLax_tentCube_interval_eq hab hω ⟨le_rfl, hab⟩]
    simp [hω.not_ge]
  have hut : 3 / 40 ≤ intrinsicHopfLax hsec hπ quadraticLag β t x := by
    rw [intrinsicHopfLax_eq_integral_density hsec hπ hf continuous_quadraticLag
      bddBelow_range_quadraticLag hβ0 hβ1 ht_pos]
    have hint_oi := integrableOn_fiberHopfLax_mul_inverseStableDensity hsec hπ hf
      continuous_quadraticLag bddBelow_range_quadraticLag hβ0 hβ1 ht_pos x
    have hint_lo : IntegrableOn
        (fun r : ℝ ↦ (1 / 10 - r / 2) * inverseStableDensity β r t) (Ioi 0) volume := by
      have h1 := (integrableOn_inverseStableDensity hβ0 hβ1 ht_pos).const_mul (1 / 10 : ℝ)
      have h2 : IntegrableOn (fun r : ℝ ↦ r * inverseStableDensity β r t) (Ioi 0) volume := by
        simpa [Real.rpow_one] using
          integrableOn_rpow_mul_inverseStableDensity hβ0 hβ1 ht_pos one_pos
      exact IntegrableOn.congr_fun (h1.sub (h2.const_mul (1 / 2 : ℝ)))
        (fun r _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have hmono : (∫ r in Ioi (0 : ℝ), (1 / 10 - r / 2) * inverseStableDensity β r t) ≤
        ∫ r in Ioi (0 : ℝ), fiberHopfLax hsec hπ quadraticLag r x * inverseStableDensity β r t := by
      refine setIntegral_mono_on hint_lo hint_oi measurableSet_Ioi fun r hr ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (fiberHopfLax_tentCube_interval_ge hab (mem_Ioi.mp hr) ⟨hab, le_rfl⟩)
        (inverseStableDensity_nonneg hβ0 r t)
    have heval : (∫ r in Ioi (0 : ℝ), (1 / 10 - r / 2) * inverseStableDensity β r t) =
        3 / 40 := by
      have hsub_fn : (fun r : ℝ ↦ (1 / 10 - r / 2) * inverseStableDensity β r t) =
          fun r : ℝ ↦ (1 / 10 : ℝ) * inverseStableDensity β r t -
            (1 / 2 : ℝ) * (r * inverseStableDensity β r t) := by
        ext r; ring
      have hint_a := (integrableOn_inverseStableDensity hβ0 hβ1 ht_pos).const_mul (1 / 10 : ℝ)
      have hint_b : IntegrableOn
          (fun r : ℝ ↦ (1 / 2 : ℝ) * (r * inverseStableDensity β r t)) (Ioi 0) volume := by
        have h2 : IntegrableOn (fun r : ℝ ↦ r * inverseStableDensity β r t) (Ioi 0) volume := by
          simpa [Real.rpow_one] using
            integrableOn_rpow_mul_inverseStableDensity hβ0 hβ1 ht_pos one_pos
        exact h2.const_mul (1 / 2 : ℝ)
      rw [hsub_fn, integral_sub hint_a hint_b, integral_const_mul, integral_const_mul,
        setIntegral_inverseStableDensity_Ioi hβ0 hβ1 ht_pos,
        integral_id_mul_inverseStableDensity hβ0 hβ1 ht_pos, ht_pow]
      norm_num
    linarith
  have hK : intrinsicSectionBound (tentCube 1 0 (1 / 10) hab) Subtype.val = 1 / 10 := by
    simp
  have hx0 : (x : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 / 10 :=
    cube1IntervalPt_val_ofLp 0 (1 / 10) (1 / 10) ⟨hab, le_rfl⟩ 0
  have hy0 : (y : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 :=
    cube1IntervalPt_val_ofLp 0 (1 / 10) 0 ⟨le_rfl, hab⟩ 0
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin 1)) - (y : EuclideanSpace ℝ (Fin 1))‖ = 1 / 10 := by
    have hsub :
        |(x : EuclideanSpace ℝ (Fin 1)).ofLp 0 - (y : EuclideanSpace ℝ (Fin 1)).ofLp 0| =
          1 / 10 := by
      rw [hx0, hy0]; norm_num
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    exact hsub
  rw [hus, hK, hnorm]
  linarith

private theorem hasDerivAt_piecewise_space_shift {a r y₀ : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ ↦ a + if r ≤ y - a then (y - a) - r / 2 else (y - a) ^ 2 / (2 * r))
      (if r ≤ y₀ - a then 1 else (y₀ - a) / r) y₀ := by
  let g : ℝ → ℝ := fun u ↦ if r ≤ u then u - r / 2 else u ^ 2 / (2 * r)
  have hg : HasDerivAt g (if r ≤ y₀ - a then 1 else (y₀ - a) / r) (y₀ - a) := by
    rcases lt_trichotomy (y₀ - a) r with hur | heq_r | hru
    · simp only [hur.not_ge, ↓reduceIte]
      have hbase : HasDerivAt (fun u : ℝ ↦ u ^ 2 / (2 * r)) ((y₀ - a) / r) (y₀ - a) := by
        refine ((hasDerivAt_pow 2 (y₀ - a)).div_const (2 * r)).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hr.ne']
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hur] with u hu
      simp [g, (mem_Iio.mp hu).not_ge]
    · simp only [heq_r, le_rfl, ↓reduceIte, hasDerivAt_iff_tendsto]
      have hlim : Tendsto (fun u : ℝ ↦ |u - r|⁻¹ * |g u - g r - (u - r) * 1|) (𝓝 r) (𝓝 0) := by
        have hupper : ∀ u : ℝ, |u - r|⁻¹ * |g u - g r - (u - r) * 1| ≤ |u - r| / (2 * r) := by
          intro u
          by_cases hu : r ≤ u
          · simp only [g, hu, ↓reduceIte, le_rfl]
            rw [show u - r / 2 - (r - r / 2) - (u - r) * 1 = 0 by ring, abs_zero, mul_zero]
            exact div_nonneg (abs_nonneg _) (by positivity)
          · have hu_lt : u < r := not_le.mp hu
            have hne : |u - r| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hu_lt.ne)
            have hcalc : g u - g r - (u - r) * 1 = (u - r) ^ 2 / (2 * r) := by
              simp only [g, hu, ↓reduceIte, le_rfl]; field_simp [hr.ne']; ring
            rw [hcalc, abs_div, abs_pow, abs_of_pos (by positivity : 0 < 2 * r)]
            exact le_of_eq (by field_simp [hne])
        refine squeeze_zero (fun _ ↦ by positivity) hupper ?_
        have h0 : Tendsto (fun u : ℝ ↦ |u - r| / (2 * r)) (𝓝 r) (𝓝 (|r - r| / (2 * r))) :=
          (((continuous_id.sub continuous_const).abs).div_const _).continuousAt.tendsto
        simpa using h0
      simpa [g, smul_eq_mul, Real.norm_eq_abs, heq_r] using hlim
    · simp only [hru.le, ↓reduceIte]
      have hbase : HasDerivAt (fun u : ℝ ↦ u - r / 2) 1 (y₀ - a) :=
        (hasDerivAt_id' (y₀ - a)).sub_const (r / 2)
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hru] with u hu
      simp [g, (mem_Ioi.mp hu).le]
  have hsub : HasDerivAt (fun y : ℝ ↦ y - a) 1 y₀ := (hasDerivAt_id' y₀).sub_const a
  simpa [g] using ((hg.comp y₀ hsub).const_add a).congr_deriv (mul_one _)

private theorem hasDerivAt_piecewise_time_shift {a u₀ r₀ : ℝ} (hu₀ : 0 < u₀) (hr₀ : 0 < r₀) :
    HasDerivAt (fun r : ℝ ↦ a + if r ≤ u₀ then u₀ - r / 2 else u₀ ^ 2 / (2 * r))
      (if r₀ ≤ u₀ then -(1 / 2) else -(u₀ ^ 2) / (2 * r₀ ^ 2)) r₀ := by
  let g : ℝ → ℝ := fun r ↦ if r ≤ u₀ then u₀ - r / 2 else u₀ ^ 2 / (2 * r)
  have hg : HasDerivAt g (if r₀ ≤ u₀ then -(1 / 2) else -(u₀ ^ 2) / (2 * r₀ ^ 2)) r₀ := by
    rcases lt_trichotomy r₀ u₀ with hru | rfl | hur
    · simp only [hru.le, ↓reduceIte]
      have hbase : HasDerivAt (fun r : ℝ ↦ u₀ - r / 2) (-(1 / 2)) r₀ :=
        (((hasDerivAt_id' r₀).div_const 2).const_sub u₀).congr_deriv (by ring)
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hru] with r hr
      simp [g, (mem_Iio.mp hr).le]
    · simp only [le_rfl, ↓reduceIte, hasDerivAt_iff_tendsto]
      have hev : ∀ᶠ r in 𝓝 r₀,
          |r - r₀|⁻¹ * |g r - g r₀ - (r - r₀) * (-(1 / 2))| ≤ |r - r₀| / (2 * (r₀ / 2)) := by
        filter_upwards [Ioi_mem_nhds (by linarith : r₀ / 2 < r₀)] with r hr2
        have hr_pos : 0 < r := lt_trans (by positivity) (mem_Ioi.mp hr2)
        by_cases hr : r ≤ r₀
        · simp only [g, hr, ↓reduceIte, le_rfl]
          rw [show r₀ - r / 2 - (r₀ - r₀ / 2) - (r - r₀) * -(1 / 2) = 0 by ring, abs_zero,
            mul_zero]
          exact div_nonneg (abs_nonneg _) (by positivity)
        · have hr_gt : r₀ < r := not_le.mp hr
          have hne : |r - r₀| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hr_gt.ne')
          have hcalc : g r - g r₀ - (r - r₀) * (-(1 / 2)) = (r - r₀) ^ 2 / (2 * r) := by
            simp only [g, hr, ↓reduceIte, le_rfl]; field_simp [hr_pos.ne']; ring
          rw [hcalc, abs_div, abs_pow, abs_of_pos (by positivity : 0 < 2 * r)]
          have heq1 : |r - r₀|⁻¹ * (|r - r₀| ^ 2 / (2 * r)) = |r - r₀| / (2 * r) := by
            field_simp [hne]
          rw [heq1]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (by linarith [mem_Ioi.mp hr2])
      have hlim : Tendsto (fun r : ℝ ↦ |r - r₀|⁻¹ * |g r - g r₀ - (r - r₀) * (-(1 / 2))|)
          (𝓝 r₀) (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hev ?_
        have h0 : Tendsto (fun r : ℝ ↦ |r - r₀| / (2 * (r₀ / 2))) (𝓝 r₀)
            (𝓝 (|r₀ - r₀| / (2 * (r₀ / 2)))) :=
          (((continuous_id.sub continuous_const).abs).div_const _).continuousAt.tendsto
        simpa using h0
      simpa [g, smul_eq_mul, Real.norm_eq_abs] using hlim
    · simp only [hur.not_ge, ↓reduceIte]
      have hbase : HasDerivAt (fun r : ℝ ↦ u₀ ^ 2 / (2 * r)) (-(u₀ ^ 2) / (2 * r₀ ^ 2)) r₀ := by
        have hinv := (hasDerivAt_inv hr₀.ne').const_mul (u₀ ^ 2 / 2)
        refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv (by ring)
        dsimp; ring
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hur] with r hr
      simp [g, (mem_Ioi.mp hr).not_ge]
  simpa [g] using hg.const_add a

/-- Counterexample to `Theorem 3.2` (`\label{Teorema3.2}`, `main.tex` line 402) when `E_t ≥ 1`
fails and the repair `1 ≤ K` is omitted: on the compact domain `Y = euclideanCube 1 10 (101 / 10)`
(`K = 1 / 10 < 1`) with open quotient map `tentCube 1 10 (101 / 10)`, continuous intrinsically
`1`-Lipschitz sublinear section `Subtype.val`, and `L = quadraticLag`, at the interior point
`x = q = 201 / 20`, for every `0 < β < 1` there exist `t > 0` and `D : EuclideanSpace ℝ (Fin 1)`
such that `u_β` has genuine spatial Fréchet gradient `D`, genuine time derivative with
Riemann–Liouville integrable derivative in the Caputo integral, and yet
`∂^β_{(0,t]} u_β(x, t) + (⟪D, q⟫ - (√2 * K) * √(L(f q))) > 0`. -/
theorem erratum_theorem3_2_without_one_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let a : ℝ := 10
    let b : ℝ := 101 / 10
    let hab : a ≤ b := by norm_num
    let hsec := isSectionOf_val_tentCube 1 a b hab
    let hπ := continuous_tentCube 1 a b hab
    let x := cube1IntervalPt a b (201 / 20) (by norm_num)
    ∃ t > 0, ∃ D : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦
        intrinsicHopfLax hsec hπ quadraticLag β t (cubeClamp 1 a b hab v))
        ((innerSL ℝ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) (x : EuclideanSpace ℝ (Fin 1)) ∧
      (∀ τ > 0, DifferentiableAt ℝ (fun s : ℝ ↦
        intrinsicHopfLax hsec hπ quadraticLag β s x) τ) ∧
      RiemannLiouvilleIntegrable (1 - β) 0 (deriv fun s : ℝ ↦
        intrinsicHopfLax hsec hπ quadraticLag β s x) t ∧
      0 < caputoDeriv β 0 (fun s : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β s x) t +
        (⟪D, (x : EuclideanSpace ℝ (Fin 1))⟫ -
          (Real.sqrt 2 * intrinsicSectionBound (tentCube 1 a b hab) Subtype.val) *
            Real.sqrt (quadraticLag (x : EuclideanSpace ℝ (Fin 1)))) := by
  intro a b hab hsec hπ x
  have hf : Continuous (Subtype.val : euclideanCube 1 a b → EuclideanSpace ℝ (Fin 1)) :=
    continuous_subtype_val
  have hC_pos : 0 < inverseStableMomentConst 1 β :=
    inverseStableMomentConst_pos zero_le_one hβ0.le
  let t : ℝ := (1 / (40 * inverseStableMomentConst 1 β)) ^ (1 / β)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht_pow : inverseStableMomentConst 1 β * t ^ β = 1 / 40 := by
    dsimp only [t]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
    field_simp [hC_pos.ne']
  have h120_mom : 2 * inverseStableMomentConst 1 β * t ^ β ≤ (1 / 20 : ℝ) := by
    rw [mul_assoc, ht_pow]; norm_num
  have hhalf := half_le_setIntegral_Ioc_inverseStableDensity hβ0 hβ1 ht_pos (by norm_num) h120_mom
  let Φ₀ : ℝ → ℝ → ℝ := fun y r ↦ a + if r ≤ y - a then (y - a) - r / 2 else (y - a) ^ 2 / (2 * r)
  let Φ₀' : ℝ → ℝ → ℝ := fun y r ↦ if r ≤ y - a then 1 else (y - a) / r
  let F : ℝ → ℝ → ℝ := fun y r ↦ Φ₀ y r * inverseStableDensity β r t
  let F' : ℝ → ℝ → ℝ := fun y r ↦ Φ₀' y r * inverseStableDensity β r t
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hS : Ioo a b ∈ 𝓝 (201 / 20 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hF_meas : ∀ y : ℝ, Measurable (F y) := fun y ↦ by
    have hm : Measurable (Φ₀ y) :=
      measurable_const.add
        (Measurable.ite measurableSet_Iic (measurable_const.sub (measurable_id.div_const 2))
          (measurable_const.div (measurable_const.mul measurable_id)))
    exact hm.mul (measurable_inverseStableDensity β t)
  have hF'_meas : Measurable (F' (201 / 20)) := by
    have hm : Measurable (Φ₀' (201 / 20)) :=
      Measurable.ite measurableSet_Iic measurable_const (measurable_const.div measurable_id)
    exact hm.mul (measurable_inverseStableDensity β t)
  have hF_int : Integrable (F (201 / 20)) μ := by
    refine ((integrableOn_inverseStableDensity hβ0 hβ1 ht_pos).const_mul (11 : ℝ)).mono'
      (hF_meas (201 / 20)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := mem_Ioi.mp hr
    have hΦ_abs : |Φ₀ (201 / 20) r| ≤ 11 := by
      dsimp only [Φ₀, a]
      split_ifs with h
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by positivity)]
        have hlt : 1 / 20 < r := by linarith
        have hdiv : (201 / 20 - 10) ^ 2 / (2 * r) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inverseStableDensity_nonneg hβ0 r t)]
    exact mul_le_mul_of_nonneg_right hΦ_abs (inverseStableDensity_nonneg hβ0 r t)
  have hbound : ∀ᵐ r ∂μ, ∀ y ∈ Ioo a b, ‖F' y r‖ ≤ inverseStableDensity β r t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr y hy
    have hr_pos : 0 < r := mem_Ioi.mp hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inverseStableDensity_nonneg hβ0 r t)]
    refine mul_le_of_le_one_left (inverseStableDensity_nonneg hβ0 r t) ?_
    dsimp only [Φ₀']
    split_ifs with hry
    · norm_num
    · have hya : 0 ≤ y - a := sub_nonneg.mpr hy.1.le
      rw [abs_of_nonneg (div_nonneg hya hr_pos.le), div_le_one hr_pos]
      exact (not_le.mp hry).le
  have hdiff_s : ∀ᵐ r ∂μ, ∀ y ∈ Ioo a b, HasDerivAt (F · r) (F' y r) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr y _
    exact (hasDerivAt_piecewise_space_shift (mem_Ioi.mp hr)).mul_const
      (inverseStableDensity β r t)
  obtain ⟨hF'_int, hderiv_s⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (Eventually.of_forall fun y ↦ (hF_meas y).aestronglyMeasurable) hF_int
    hF'_meas.aestronglyMeasurable hbound (integrableOn_inverseStableDensity hβ0 hβ1 ht_pos) hdiff_s
  let d0 : ℝ := ∫ r in Ioi (0 : ℝ), F' (201 / 20) r
  have hd0_ge : 1 / 2 ≤ d0 := by
    have hnn_F' : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ F' (201 / 20) r := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_
      have hr_pos : 0 < r := mem_Ioi.mp hr
      refine mul_nonneg ?_ (inverseStableDensity_nonneg hβ0 r t)
      dsimp only [Φ₀', a]
      split_ifs <;> positivity
    calc
      1 / 2 ≤ ∫ r in Ioc (0 : ℝ) (1 / 20), inverseStableDensity β r t := hhalf
      _ = ∫ r in Ioc (0 : ℝ) (1 / 20), F' (201 / 20) r := by
          refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
          have hle : r ≤ 201 / 20 - a := by dsimp [a]; linarith [hr.2]
          simp [F', Φ₀', hle]
      _ ≤ ∫ r in Ioi (0 : ℝ), F' (201 / 20) r :=
          setIntegral_mono_set hF'_int hnn_F' Ioc_subset_Ioi_self.eventuallySubset
  have hev_s : (fun y : ℝ ↦ ∫ r in Ioi (0 : ℝ), F y r) =ᶠ[𝓝 (201 / 20)]
      fun y : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β t
        (cubeClamp 1 a b hab (WithLp.toLp 2 fun _ : Fin 1 ↦ y)) := by
    filter_upwards [hS] with y hy
    have hyIcc : y ∈ Icc a b := ⟨hy.1.le, hy.2.le⟩
    have hclamp : max a (min b y) = y := by rw [min_eq_right hy.2.le, max_eq_right hy.1.le]
    have hpt : cubeClamp 1 a b hab (WithLp.toLp 2 fun _ : Fin 1 ↦ y) =
        cube1IntervalPt a b y hyIcc := by
      ext j; simp [cubeClamp_ofLp, cube1IntervalPt_val_ofLp, hclamp]
    rw [hpt, intrinsicHopfLax_eq_integral_density hsec hπ hf continuous_quadraticLag
      bddBelow_range_quadraticLag hβ0 hβ1 ht_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [fiberHopfLax_tentCube_interval_eq hab hr hyIcc]
  have hd_u : HasDerivAt (fun y : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β t
      (cubeClamp 1 a b hab (WithLp.toLp 2 fun _ : Fin 1 ↦ y))) d0 (201 / 20) :=
    hderiv_s.congr_of_eventuallyEq hev_s.symm
  let eval0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
  have heval0 : ∀ v : EuclideanSpace ℝ (Fin 1), eval0 v = v.ofLp 0 := fun _ ↦ rfl
  let D : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ d0
  have hFDeriv : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦
      intrinsicHopfLax hsec hπ quadraticLag β t (cubeClamp 1 a b hab v))
      ((innerSL ℝ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) (x : EuclideanSpace ℝ (Fin 1)) := by
    have heval_x : eval0 (x : EuclideanSpace ℝ (Fin 1)) = 201 / 20 := by
      rw [heval0]
      exact cube1IntervalPt_val_ofLp a b (201 / 20) (by norm_num) 0
    have hcomp := (heval_x ▸ hd_u).comp_hasFDerivAt (x : EuclideanSpace ℝ (Fin 1))
      eval0.hasFDerivAt
    have hlin : (d0 • eval0) = (innerSL ℝ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
      ext v
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, heval0,
        innerSL_apply_apply, PiLp.inner_apply]
      simp [D, mul_comm]
    have hfn : (fun v : EuclideanSpace ℝ (Fin 1) ↦
        intrinsicHopfLax hsec hπ quadraticLag β t
          (cubeClamp 1 a b hab (WithLp.toLp 2 fun _ : Fin 1 ↦ eval0 v))) =
        fun v : EuclideanSpace ℝ (Fin 1) ↦
          intrinsicHopfLax hsec hπ quadraticLag β t (cubeClamp 1 a b hab v) := by
      ext v
      congr 2
      ext j
      fin_cases j
      simp [heval0]
    rw [hlin] at hcomp
    simpa only [Function.comp_def, hfn] using hcomp
  have htime : ∀ τ > 0, HasDerivAt (fun s : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β s x)
      (∫ u in Ioi (0 : ℝ),
        (if τ ^ β * u ^ (-β) ≤ 1 / 20 then -(1 / 2 : ℝ)
          else -((1 / 20 : ℝ) ^ 2) / (2 * (τ ^ β * u ^ (-β)) ^ 2)) *
          (β * τ ^ (β - 1) * u ^ (-β)) * stableSubDensity (2 * β) 1 u) τ ∧
      |deriv (fun s : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β s x) τ| ≤
        (1 / (2 * Real.Gamma β)) * τ ^ (β - 1) := by
    intro τ hτ
    have hα0 : 0 < 2 * β := by linarith
    have hα2 : 2 * β < 2 := by linarith
    let Ψ₀ : ℝ → ℝ := fun r ↦ a + if r ≤ 1 / 20 then 1 / 20 - r / 2 else (1 / 20) ^ 2 / (2 * r)
    let Ψ₀' : ℝ → ℝ := fun r ↦ if r ≤ 1 / 20 then -(1 / 2) else -((1 / 20) ^ 2) / (2 * r ^ 2)
    let G : ℝ → ℝ → ℝ := fun s u ↦ Ψ₀ (s ^ β * u ^ (-β)) * stableSubDensity (2 * β) 1 u
    let G' : ℝ → ℝ → ℝ := fun s u ↦
      Ψ₀' (s ^ β * u ^ (-β)) * (β * s ^ (β - 1) * u ^ (-β)) * stableSubDensity (2 * β) 1 u
    let ν : Measure ℝ := volume.restrict (Ioi 0)
    have hT : Ioo (τ / 2) (2 * τ) ∈ 𝓝 τ := Ioo_mem_nhds (by linarith) (by linarith)
    have hG_meas : ∀ s : ℝ, Measurable (G s) := fun s ↦ by
      have hm_r : Measurable (fun u : ℝ ↦ s ^ β * u ^ (-β)) :=
        measurable_const.mul (measurable_id.pow_const (-β))
      have hmΨ : Measurable Ψ₀ :=
        measurable_const.add
          (Measurable.ite measurableSet_Iic (measurable_const.sub (measurable_id.div_const 2))
            (measurable_const.div (measurable_const.mul measurable_id)))
      exact (hmΨ.comp hm_r).mul (measurable_stableSubDensity (2 * β) 1)
    have hG'_meas : Measurable (G' τ) := by
      have hm_r : Measurable (fun u : ℝ ↦ τ ^ β * u ^ (-β)) :=
        measurable_const.mul (measurable_id.pow_const (-β))
      have hmΨ' : Measurable Ψ₀' :=
        Measurable.ite measurableSet_Iic measurable_const
          (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2)))
      have hm_dt : Measurable (fun u : ℝ ↦ β * τ ^ (β - 1) * u ^ (-β)) :=
        measurable_const.mul (measurable_id.pow_const (-β))
      exact ((hmΨ'.comp hm_r).mul hm_dt).mul (measurable_stableSubDensity (2 * β) 1)
    have hG_int : Integrable (G τ) ν := by
      refine ((integrableOn_stableSubDensity (2 * β) 1).const_mul (11 : ℝ)).mono'
        (hG_meas τ).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hr_pos : 0 < τ ^ β * u ^ (-β) :=
        mul_pos (Real.rpow_pos_of_pos hτ _) (Real.rpow_pos_of_pos (mem_Ioi.mp hu) _)
      have hΨ_abs : |Ψ₀ (τ ^ β * u ^ (-β))| ≤ 11 := by
        dsimp only [Ψ₀, a]
        split_ifs with h
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonneg (by positivity)]
          have hlt : 1 / 20 < τ ^ β * u ^ (-β) := not_le.mp h
          have hdiv : (1 / 20 : ℝ) ^ 2 / (2 * (τ ^ β * u ^ (-β))) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith
          linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stableSubDensity_nonneg (2 * β) 1 u)]
      exact mul_le_mul_of_nonneg_right hΨ_abs (stableSubDensity_nonneg (2 * β) 1 u)
    have hΨ'_bound : ∀ {r : ℝ}, 0 < r → |Ψ₀' r| ≤ 1 / 2 := by
      intro r hr
      dsimp only [Ψ₀']
      split_ifs with h
      · norm_num
      · have hlt : (1 / 20 : ℝ) < r := not_le.mp h
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 20) ^ 2),
          abs_of_pos (by positivity : 0 < 2 * r ^ 2), div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith
    let B : ℝ → ℝ := fun u ↦ ((1 / 2 : ℝ) * β * (τ / 2) ^ (β - 1)) *
      (u ^ (-β) * stableSubDensity (2 * β) 1 u)
    have hB_int : Integrable B ν :=
      (integrableOn_rpow_neg_mul_stableSubDensity hα0 hα2 one_pos hβ0).const_mul _
    have hbound_t : ∀ᵐ u ∂ν, ∀ s ∈ Ioo (τ / 2) (2 * τ), ‖G' s u‖ ≤ B u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
      have hu_pos : 0 < u := mem_Ioi.mp hu
      have hs_pos : 0 < s := lt_trans (by positivity) hs.1
      have hr_pos : 0 < s ^ β * u ^ (-β) :=
        mul_pos (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_pos_of_pos hu_pos _)
      have hpow_le : s ^ (β - 1) ≤ (τ / 2) ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hs.1.le (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (stableSubDensity_nonneg (2 * β) 1 u),
        abs_of_nonneg (mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg hs_pos.le _))
          (Real.rpow_nonneg hu_pos.le _))]
      calc
        |Ψ₀' (s ^ β * u ^ (-β))| * (β * s ^ (β - 1) * u ^ (-β)) * stableSubDensity (2 * β) 1 u ≤
            (1 / 2 : ℝ) * (β * (τ / 2) ^ (β - 1) * u ^ (-β)) * stableSubDensity (2 * β) 1 u := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (hΨ'_bound hr_pos) ?_
            (by positivity) (by norm_num)) (stableSubDensity_nonneg (2 * β) 1 u)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hβ0.le)
            (Real.rpow_nonneg hu_pos.le _)
        _ = B u := by dsimp [B]; ring
    have hdiff_t : ∀ᵐ u ∂ν, ∀ s ∈ Ioo (τ / 2) (2 * τ), HasDerivAt (G · u) (G' s u) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
      have hu_pos : 0 < u := mem_Ioi.mp hu
      have hs_pos : 0 < s := lt_trans (by positivity) hs.1
      have hr_pos : 0 < s ^ β * u ^ (-β) :=
        mul_pos (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_pos_of_pos hu_pos _)
      have hd_r : HasDerivAt (fun w : ℝ ↦ w ^ β * u ^ (-β)) (β * s ^ (β - 1) * u ^ (-β)) s :=
        ((Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')).mul_const (u ^ (-β))).congr_deriv
          (by ring)
      exact ((hasDerivAt_piecewise_time_shift (a := a) (by norm_num) hr_pos).comp s hd_r).mul_const
        (stableSubDensity (2 * β) 1 u)
    obtain ⟨hG'_int, hderiv_t⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hT
      (Eventually.of_forall fun s ↦ (hG_meas s).aestronglyMeasurable) hG_int
      hG'_meas.aestronglyMeasurable hbound_t hB_int hdiff_t
    have hev_t : (fun s : ℝ ↦ ∫ u in Ioi (0 : ℝ), G s u) =ᶠ[𝓝 τ]
        fun s : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β s x := by
      filter_upwards [hT] with s hs
      have hs_pos : 0 < s := lt_trans (by positivity) hs.1
      rw [intrinsicHopfLax_eq_integral_stableSubDensity hsec hπ hf continuous_quadraticLag
        bddBelow_range_quadraticLag hβ0 hβ1 hs_pos]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hr_pos : 0 < s ^ β * u ^ (-β) :=
        mul_pos (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_pos_of_pos (mem_Ioi.mp hu) _)
      dsimp only [G, Ψ₀]
      rw [fiberHopfLax_tentCube_interval_eq hab hr_pos (by norm_num)]
      norm_num [a]
    have hderiv_t' := hderiv_t.congr_of_eventuallyEq hev_t.symm
    refine ⟨hderiv_t', ?_⟩
    rw [hderiv_t'.deriv]
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
    have hneg_mom : (∫ u in Ioi (0 : ℝ), u ^ (-β) * stableSubDensity (2 * β) 1 u) =
        1 / (β * Real.Gamma β) := by
      rw [integral_rpow_neg_mul_stableSubDensity_one hβ0 hβ1 hβ0,
        div_self hβ0.ne', Real.Gamma_one]
    calc
      |∫ u in Ioi (0 : ℝ), G' τ u| ≤ ∫ u in Ioi (0 : ℝ), ‖G' τ u‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (0 : ℝ), ((1 / 2 : ℝ) * β * τ ^ (β - 1)) *
            (u ^ (-β) * stableSubDensity (2 * β) 1 u) := by
          refine setIntegral_mono_on hG'_int.norm
            ((integrableOn_rpow_neg_mul_stableSubDensity hα0 hα2 one_pos hβ0).const_mul _)
            measurableSet_Ioi fun u hu ↦ ?_
          have hu_pos : 0 < u := mem_Ioi.mp hu
          have hr_pos : 0 < τ ^ β * u ^ (-β) :=
            mul_pos (Real.rpow_pos_of_pos hτ _) (Real.rpow_pos_of_pos hu_pos _)
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (stableSubDensity_nonneg (2 * β) 1 u),
            abs_of_nonneg (mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg hτ.le _))
              (Real.rpow_nonneg hu_pos.le _))]
          calc
            |Ψ₀' (τ ^ β * u ^ (-β))| * (β * τ ^ (β - 1) * u ^ (-β)) *
                stableSubDensity (2 * β) 1 u ≤
                (1 / 2 : ℝ) * (β * τ ^ (β - 1) * u ^ (-β)) *
                  stableSubDensity (2 * β) 1 u := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hΨ'_bound hr_pos) (by positivity))
                (stableSubDensity_nonneg (2 * β) 1 u)
            _ = ((1 / 2 : ℝ) * β * τ ^ (β - 1)) *
                  (u ^ (-β) * stableSubDensity (2 * β) 1 u) := by ring
      _ = ((1 / 2 : ℝ) * β * τ ^ (β - 1)) *
            ∫ u in Ioi (0 : ℝ), u ^ (-β) * stableSubDensity (2 * β) 1 u :=
          integral_const_mul _ _
      _ = (1 / (2 * Real.Gamma β)) * τ ^ (β - 1) := by
          rw [hneg_mom]; field_simp [hβ0.ne', hGβ.ne']
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hint_rpow : RiemannLiouvilleIntegrable (1 - β) 0 (fun τ : ℝ ↦ τ ^ (β - 1)) t := by
    rw [riemannLiouvilleIntegrable_iff]
    have hval :
        (∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • τ ^ (β - 1)) =
          Real.Gamma β := by
      have hrl := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) h1β (by linarith : -1 < β - 1)
        ht_pos
      rw [riemannLiouvilleIntegral_def] at hrl
      simpa [show 1 - β + (β - 1) + 1 = 1 by ring, show 1 - β + (β - 1) = 0 by ring] using hrl
    have hne : (∫ τ in Ioo (0 : ℝ) t,
        ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • τ ^ (β - 1)) ≠ 0 := by
      rw [hval]; exact hGβ.ne'
    by_contra hnot
    exact hne (integral_undef hnot)
  have hrl : RiemannLiouvilleIntegrable (1 - β) 0 (deriv fun s : ℝ ↦
      intrinsicHopfLax hsec hπ quadraticLag β s x) t := by
    let Ft : ℝ → ℝ := fun s ↦ intrinsicHopfLax hsec hπ quadraticLag β s x
    have hm_deriv : AEStronglyMeasurable
        (fun τ : ℝ ↦ ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • deriv Ft τ)
        (volume.restrict (Ioo 0 t)) := by
      have hm1 : Measurable (fun τ : ℝ ↦ (t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) :=
        ((measurable_const.sub measurable_id).pow_const _).div_const _
      exact (hm1.mul (measurable_deriv Ft)).aestronglyMeasurable
    have hint_dom := hint_rpow.smul (1 / (2 * Real.Gamma β))
    rw [riemannLiouvilleIntegrable_iff] at hint_dom ⊢
    refine hint_dom.mono' hm_deriv ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hle := (htime τ hτ.1).2
    have hker_nn : 0 ≤ (t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β) :=
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) hG1β.le
    rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hker_nn]
    calc
      ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * |deriv Ft τ| ≤
          ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) *
            ((1 / (2 * Real.Gamma β)) * τ ^ (β - 1)) := mul_le_mul_of_nonneg_left hle hker_nn
      _ = ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) *
            ((1 / (2 * Real.Gamma β)) • τ ^ (β - 1)) := by rw [smul_eq_mul]
  have hcap_ge : -(1 / 2 : ℝ) ≤
      caputoDeriv β 0 (fun s : ℝ ↦ intrinsicHopfLax hsec hπ quadraticLag β s x) t := by
    have hneg_lo :
        riemannLiouvilleIntegral (1 - β) 0
            (-(1 / (2 * Real.Gamma β)) • fun τ : ℝ ↦ τ ^ (β - 1)) t = -(1 / 2) := by
      rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul]
      have hrl_val := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) h1β
        (by linarith : -1 < β - 1) ht_pos
      simp only [sub_zero, show 1 - β + (β - 1) = 0 by ring, show β - 1 + 1 = β by ring,
        zero_add, Real.rpow_zero, Real.Gamma_one, div_one, mul_one] at hrl_val
      rw [hrl_val]
      field_simp [hGβ.ne']
    rw [caputoDeriv_def, ← hneg_lo]
    refine riemannLiouvilleIntegral_mono_on h1β (hint_rpow.smul _) hrl fun τ hτ ↦ ?_
    have hle := (abs_le.mp (htime τ hτ.1).2).1
    simpa [smul_eq_mul] using hle
  have hinner : ⟪D, (x : EuclideanSpace ℝ (Fin 1))⟫ = d0 * (201 / 20) := by
    rw [PiLp.inner_apply]
    simp [D, x, cube1IntervalPt_val_ofLp, RCLike.inner_apply, conj_trivial, mul_comm]
  have hK : intrinsicSectionBound (tentCube 1 a b hab) Subtype.val = 1 / 10 := by
    rw [intrinsicSectionBound_tentCube_one]
    norm_num [a, b]
  have hnorm_x : ‖(x : EuclideanSpace ℝ (Fin 1))‖ = 201 / 20 := by
    rw [EuclideanSpace.norm_eq]
    dsimp only [x]
    simp only [Fin.sum_univ_one, cube1IntervalPt_val_ofLp, Real.norm_eq_abs]
    rw [abs_of_nonneg (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hL :
      (Real.sqrt 2 * intrinsicSectionBound (tentCube 1 a b hab) Subtype.val) *
          Real.sqrt (quadraticLag (x : EuclideanSpace ℝ (Fin 1))) =
        (1 / 10 : ℝ) * (201 / 20) := by
    rw [hK, sqrt_quadraticLag, hnorm_x]
    field_simp [hsq2]
  refine ⟨t, ht_pos, D, hFDeriv, fun τ hτ ↦ (htime τ hτ).1.differentiableAt, hrl, ?_⟩
  rw [hinner, hL]
  nlinarith

end SubsolutionErratum

end Papers.arxiv_2501_05804
