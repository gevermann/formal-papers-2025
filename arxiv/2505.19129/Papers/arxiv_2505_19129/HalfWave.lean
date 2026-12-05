

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Mengda Wu, Yonghui Xia, Meirong
   Zhang, "A novel and application-oriented inverse nodal problem for Sturm-Liouville
   operators", arXiv:2505.19129, https://arxiv.org/abs/2505.19129. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19129.Variational

import PaperLib.Analysis.PlanarHamiltonian.Classification
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Half-Wave Representation, Three-Parameter System, and Uniqueness of Optimal Potentials

Section 3 (Sections 3.1–3.3) of Y. He, M. Wu, Y. Xia, and M. Zhang, *A novel and
application-oriented inverse nodal problem for Sturm-Liouville operators* (`arXiv:2505.19129`,
`INP20250626.tex`), formalized on the canonical Lebesgue space
`Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))`:

1. **Section 3 — Eigenvalue lower bound (Lemma 3.1)**:
   - `slDirichletEigenvalue_gt_const_of_isOptimalNodalPotential`: for every `1 < p < ∞`,
     `1 ≤ i < m`, `T_* ∈ (0, 1)`, almost-everywhere constant target `q₀ =ᵐ c₀`, and optimal nodal
     potential `q_hat`, the shifted eigenvalue `μ = λ_m(q_hat) - c₀` is strictly positive
     (handling both `T_* = i / m` and `T_* ≠ i / m`).
2. **Section 3.1 — First integrals and periodic half-wave representation**:
   - `sq_deriv_scaledNodalEigenfun_left_const` and `sq_deriv_scaledNodalEigenfun_right_const`:
     exact first-integral conservation on `[0, T_*]` and `[T_*, 1]` with `u_m(0) = u_m(T_*) = 0`.
   - `exists_halfWave_turningPoints_of_isOptimalNodalPotential`: turning-point amplitudes
     `h_m, h_tilde_m > 0`, dimensionless parameters `α_m, β_m`, periodic `ODE.symmPeriodicSol`
     representations with evenly distributed nodes of periods `2 * T_* / i` on `[0, T_*]` and
     `2 * (1 - T_*) / (m - i)` on `[T_*, 1]`, period equations, and exact parameter bounds
     (`0 < α_m ∧ β_m ∈ (0, 1)` when `ε = -1`, `α_m ∈ (0, 1) ∧ 0 < β_m` when `ε = 1`).
3. **Section 3.2 — Sign of `ε` (Theorem 3.2), three-parameter reduction (Theorem 3.5, Remark 3.6),
   and potential reconstruction**:
   - `multiplier_sign_of_isOptimalNodalPotential_of_ae_eq_const` (and `lt` / `gt` corollaries):
     `T_* < i / m → c < 0` (`ε = -1`) and `i / m < T_* → 0 < c` (`ε = 1`).
   - `exists_nodalParams_of_isOptimalNodalPotential`: sharp spectral-window membership
     `μ ∈ nodalSpectralWindow i m T_*`, inverse-time parameter expressions, period equations,
     mass-balance equation `i * lowerNodalV = (m - i) * upperNodalV` and `nodalMismatchG = 0`,
     explicit `L^p` norm formulas (in both `p.toReal` and `(p.toReal - 1) * p.toReal.conjExponent`
     exponent forms), and sign-free almost-everywhere potential reconstruction
     `optimalNodalProfile` of `q_hat - q₀` depending solely on `(p.toReal, i, m, T_*, μ)`.
4. **Section 3.3 — Monotonicity of `G` and uniqueness of `λ_m` and `q_hat` (Theorem 3.7,
   strengthened to the sharp threshold `3 / 2 ≤ p < ∞`)**:
   - `deriv_nodalMismatchG_neg_of_lt_div`, `strictAntiOn_nodalMismatchG_of_lt_div`,
     `deriv_nodalMismatchG_pos_of_div_lt`, `strictMonoOn_nodalMismatchG_of_div_lt`,
     `injOn_nodalMismatchG`, and `existsUnique_nodalMismatchG_eq_zero` for all `3 / 2 ≤ p`.
   - `unique_isOptimalNodalPotential_of_ae_eq_const`,
     `existsUnique_isOptimalNodalPotential_of_ae_eq_const`,
     `existsUnique_isOptimalNodalPotential_const_lp`, and
     `existsUnique_isOptimalNodalPotential_zero` across all `T_* ∈ (0, 1)` (both `T_* = i / m`
     and `T_* ≠ i / m`) and all `3 / 2 ≤ p.toReal` (`p ≠ ∞`), strictly generalizing `p > 3 / 2`.
5. **Domain-authentic `[Nontrivial]` witness**:
   - `existsUnique_isOptimalNodalPotential_two_one_two_quarter_zero_witness`: active uniqueness,
     non-vanishing, negative-multiplier, and spectral-window witness at
     `p = 2, i = 1, m = 2, T_* = 1 / 4, q₀ = 0`.

## Main declarations

* `slDirichletEigenvalue_gt_const_of_isOptimalNodalPotential`.
* `sq_deriv_scaledNodalEigenfun_left_const`, `sq_deriv_scaledNodalEigenfun_right_const`,
  `exists_halfWave_turningPoints_of_isOptimalNodalPotential`.
* `multiplier_neg_of_isOptimalNodalPotential_of_lt_div`,
  `multiplier_pos_of_isOptimalNodalPotential_of_div_lt`,
  `multiplier_sign_of_isOptimalNodalPotential_of_ae_eq_const`.
* `optimalNodalProfile`, `optimalNodalProfile_def`, `optimalNodalProfile_apply`,
  `exists_nodalParams_of_isOptimalNodalPotential`, `norm_sub_eq_of_isOptimalNodalPotential`,
  `ae_eq_optimalNodalProfile_of_isOptimalNodalPotential`,
  `eq_of_isOptimalNodalPotential_of_eigenvalue_eq`.
* `deriv_nodalMismatchG_neg_of_lt_div`, `strictAntiOn_nodalMismatchG_of_lt_div`,
  `deriv_nodalMismatchG_pos_of_div_lt`, `strictMonoOn_nodalMismatchG_of_div_lt`,
  `injOn_nodalMismatchG`, `existsUnique_nodalMismatchG_eq_zero`.
* `unique_isOptimalNodalPotential_of_ae_eq_const`,
  `existsUnique_isOptimalNodalPotential_of_ae_eq_const`,
  `existsUnique_isOptimalNodalPotential_const_lp`, `existsUnique_isOptimalNodalPotential_zero`,
  `existsUnique_isOptimalNodalPotential_two_one_two_quarter_zero_witness`.

## Source correspondence

Corresponds to Section 3 (Sections 3.1–3.3) of `INP20250626.tex` (arXiv v2):
* Section 3, Lemma 3.1: `slDirichletEigenvalue_gt_const_of_isOptimalNodalPotential`.
* Section 3.1, first integrals and periodic half-wave representation:
  `sq_deriv_scaledNodalEigenfun_left_const`, `sq_deriv_scaledNodalEigenfun_right_const`,
  `exists_halfWave_turningPoints_of_isOptimalNodalPotential`.
* Section 3.2, Theorem 3.2: `multiplier_neg_of_isOptimalNodalPotential_of_lt_div`,
  `multiplier_pos_of_isOptimalNodalPotential_of_div_lt`,
  `multiplier_sign_of_isOptimalNodalPotential_of_ae_eq_const`.
* Section 3.2, Theorem 3.5 and Remark 3.6: `exists_nodalParams_of_isOptimalNodalPotential`,
  `norm_sub_eq_of_isOptimalNodalPotential`, `ae_eq_optimalNodalProfile_of_isOptimalNodalPotential`.
* Section 3.3, Theorem 3.7: `deriv_nodalMismatchG_neg_of_lt_div`,
  `strictAntiOn_nodalMismatchG_of_lt_div`, `deriv_nodalMismatchG_pos_of_div_lt`,
  `strictMonoOn_nodalMismatchG_of_div_lt`, `injOn_nodalMismatchG`,
  `existsUnique_nodalMismatchG_eq_zero`, `unique_isOptimalNodalPotential_of_ae_eq_const`,
  `existsUnique_isOptimalNodalPotential_of_ae_eq_const`.
-/

@[expose] public section

open Filter Function MeasureTheory ODE Set
open scoped ENNReal Topology

namespace Papers.«arxiv_2505_19129»

/-! ### 1. Section 4 — Eigenvalue Lower Bound (`Lemma \label{lam}`) -/

section EigenvalueLowerBound

private lemma toReal_gt_one {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) : 1 < p.toReal := by
  simpa using ENNReal.toReal_strict_mono hp_top hp

private lemma one_lt_two_mul_conj_sub_one {p : ℝ} (hp : 1 < p) :
    1 < 2 * p.conjExponent - 1 := by
  have hp' : 1 < p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.lt
  linarith

private lemma sub_one_mul_conj {p : ℝ} (hp : 1 < p) :
    (p - 1) * p.conjExponent = p := by
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have h1 : p.conjExponent = p / (p - 1) := hpq.conjExponent_eq.symm ▸ rfl
  rw [h1, mul_div_cancel₀ _ (sub_pos.mpr hp).ne']

private lemma half_sub_one_mul_two_conj_sub_two {p : ℝ} (hp : 1 < p) :
    (p - 1) / 2 * (2 * p.conjExponent - 2) = 1 := by
  have h := sub_one_mul_conj hp
  have hsub : (p - 1) * (p.conjExponent - 1) = 1 := by
    have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
    have h1 : p.conjExponent = p / (p - 1) := hpq.conjExponent_eq.symm ▸ rfl
    rw [h1]
    field_simp [(sub_pos.mpr hp).ne']
    ring
  linarith

private lemma two_conj_sub_two_mul_half_sub_one {p : ℝ} (hp : 1 < p) :
    (2 * p.conjExponent - 2) * ((p - 1) / 2) = 1 := by
  linarith [half_sub_one_mul_two_conj_sub_two hp]

/-- **Eigenvalue lower bound for optimal nodal potentials**: for `1 < p < ∞`, `1 ≤ i < m`, an
almost-everywhere constant target potential `q₀ =ᵐ c₀`, and any real `T_star` admitting an optimal
nodal potential `q_hat` (covering both `T_star = i / m` and `T_star ≠ i / m`), the `m`-th Dirichlet
eigenvalue satisfies `c₀ < λ_m(q_hat)`. -/
theorem slDirichletEigenvalue_gt_const_of_isOptimalNodalPotential
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {T_star c₀ : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hi : 1 ≤ i) (him : i < m)
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (hopt : IsOptimalNodalPotential p i m T_star q₀ q_hat) :
    c₀ < slDirichletEigenvalue q_hat 0 1 m := by
  by_cases hT : T_star = (i : ℝ) / (m : ℝ)
  · subst hT
    have hq_eq : q_hat = q₀ :=
      (isOptimalNodalPotential_div_iff_eq_of_ae_eq_const hi him hq₀).mp hopt
    rw [hq_eq, slDirichletEigenvalue_congr_ae hq₀,
      slDirichletEigenvalue_const zero_lt_one (by omega) c₀]
    have hpos : 0 < ((m : ℝ) * Real.pi / (1 - 0)) ^ 2 := by
      have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity [Real.pi_pos]
    linarith
  · have hne : slDirichletNode q₀ 0 1 i m ≠ T_star := by
      rw [slDirichletNode_eq_div_of_ae_eq_const hi him hq₀]
      exact Ne.symm hT
    have hq_ne : q_hat ≠ q₀ := hopt.ne_of_node_ne hne
    obtain ⟨c, hc_ne, hdual, -⟩ :=
      exists_nodalLagrangeMultiplier_critical_system hp hp_top hi him hopt hne
    have hq : 1 < 2 * p.toReal.conjExponent - 1 :=
      one_lt_two_mul_conj_sub_one (toReal_gt_one hp hp_top)
    by_cases hc : 0 < c
    · have hhwL := isDirichletHalfWaveOn_scaledNodalEigenfun_left hp hp_top hi him hq_ne hc_ne
        hq₀ hdual
      dsimp only at hhwL
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h] at hhwL
      linarith [mu_pos_of_isDirichletHalfWaveOn_pos_one hq hhwL]
    · have hhwR := isDirichletHalfWaveOn_scaledNodalEigenfun_right hp hp_top hi him hq_ne hc_ne
        hq₀ hdual
      dsimp only at hhwR
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, neg_neg] at hhwR
      linarith [mu_pos_of_isDirichletHalfWaveOn_pos_one hq hhwR]

end EigenvalueLowerBound

/-! ### 2. Section 4.1 — First Integrals and Periodic Half-Wave Representation -/

section FirstIntegralsAndHalfWave

private lemma energy_const_of_isCaratheodorySLSolOn_power
    {lam c₀ ε p_star a b : ℝ} {u u' : ℝ → ℝ}
    (hab : a < b) (hp_star : 1 < p_star)
    (hsol : IsCaratheodorySLSolOn (fun x ↦ c₀ + ε * |u x| ^ (2 * p_star - 2)) lam a b u u')
    (hua : u a = 0) :
    ∀ x ∈ Icc a b,
      u' x ^ 2 - (ε / p_star) * |u x| ^ (2 * p_star) + (lam - c₀) * u x ^ 2 = u' a ^ 2 := by
  have hp_pos : 0 < p_star := zero_lt_one.trans hp_star
  have hq_gt : 1 < 2 * p_star - 1 := by linarith
  have hq_pos : 0 < 2 * p_star - 1 := zero_lt_one.trans hq_gt
  have hexp_nn : 0 ≤ 2 * p_star - 2 := by linarith
  have hq_cont : ContinuousOn (fun x ↦ c₀ + ε * |u x| ^ (2 * p_star - 2)) (Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul
      (hsol.continuousOn_left.abs.rpow_const fun _ _ ↦ Or.inr hexp_nn))
  let E : ℝ → ℝ := fun x ↦ u' x ^ 2 + planarPotentialU (lam - c₀) ε (2 * p_star - 1) (u x)
  have hE_eq : ∀ x : ℝ, E x =
      u' x ^ 2 - (ε / p_star) * |u x| ^ (2 * p_star) + (lam - c₀) * u x ^ 2 := fun x ↦ by
    dsimp only [E]
    rw [planarPotentialU_apply, show (2 * p_star - 1) + 1 = 2 * p_star by ring]
    field_simp [hp_pos.ne']
    ring
  have hE_cont : ContinuousOn E (Icc a b) :=
    (hsol.continuousOn_right.pow 2).add
      ((continuous_planarPotentialU_of_neg_one_lt (lam - c₀) ε (by linarith)).comp_continuousOn
        hsol.continuousOn_left)
  have hE_deriv : ∀ x ∈ Ioo a b, HasDerivAt E 0 x := fun x hx ↦ by
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdu : HasDerivAt u (u' x) x :=
      ((hsol.hasDerivWithinAt_left (Ioo_subset_Icc_self hx)).hasDerivAt hnhds)
    have hdu' : HasDerivAt u' (planarForceQ (lam - c₀) ε (2 * p_star - 1) (u x)) x := by
      have h1 := (hsol.hasDerivWithinAt_right_of_continuousOn hq_cont
        (Ioo_subset_Icc_self hx)).hasDerivAt hnhds
      refine h1.congr_deriv ?_
      rw [planarForceQ_apply, signedPow_apply, show (2 * p_star - 1) - 1 = 2 * p_star - 2 by ring]
      ring
    exact ((hdu'.fun_pow 2).add
      ((hasDerivAt_planarPotentialU (lam - c₀) ε hq_pos (u x)).comp x hdu)).congr_deriv (by ring)
  have hdiff : DifferentiableOn ℝ E (interior (Icc a b)) := fun x hx ↦
    (hE_deriv x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt
  have h0 : ∀ x ∈ interior (Icc a b), deriv E x = 0 := fun x hx ↦
    (hE_deriv x (by rwa [interior_Icc] at hx)).deriv
  intro x hx
  have hconst : E x = E a := le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Icc a b) hE_cont hdiff (fun y hy ↦ (h0 y hy).le)
      ⟨le_rfl, hab.le⟩ hx hx.1)
    (monotoneOn_of_deriv_nonneg (convex_Icc a b) hE_cont hdiff (fun y hy ↦ (h0 y hy).ge)
      ⟨le_rfl, hab.le⟩ hx hx.1)
  rw [hE_eq x, hE_eq a, hua, abs_zero, Real.zero_rpow (by positivity),
    zero_pow two_ne_zero] at hconst
  linarith

/-- **Left-subinterval first-integral conservation**: for `1 < p < ∞`, `1 ≤ i < m`, `q_hat ≠ q₀`,
`c ≠ 0`, an almost-everywhere constant target `q₀ =ᵐ c₀`, and the dual Euler–Lagrange relation, the
scaled nodal eigenfunction `u_m` and its left derivative `uL'` satisfy
`uL' x ^ 2 - (ε / p^*) * |u_m x| ^ (2 * p^*) + (λ_m(q_hat) - c₀) * u_m x ^ 2 = uL' 0 ^ 2` on
`[0, T_{i,m}(q_hat)]`. -/
theorem sq_deriv_scaledNodalEigenfun_left_const {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {c₀ : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0)
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    let ε : ℝ := if 0 < c then 1 else -1
    let μ : ℝ := slDirichletEigenvalue q_hat 0 1 m - c₀
    let p_star : ℝ := p.toReal.conjExponent
    let u : ℝ → ℝ := scaledNodalEigenfun p i m q₀ q_hat c
    let uL' : ℝ → ℝ := scaledNodalEigenfunDerivLeft p i m q₀ q_hat c
    ∀ x ∈ Icc (0 : ℝ) (slDirichletNode q_hat 0 1 i m),
      uL' x ^ 2 - (ε / p_star) * |u x| ^ (2 * p_star) + μ * u x ^ 2 = uL' 0 ^ 2 := by
  intro ε μ p_star u uL'
  have hr1 : 1 < p.toReal := toReal_gt_one hp hp_top
  have hp_star : 1 < p_star := (Real.HolderConjugate.conjExponent hr1).symm.lt
  have hT := slDirichletNode_mem_Ioo zero_lt_one (lpIntegrableOn q_hat) hi him
  have hsol_orig := isCaratheodorySLSolOn_scaledNodalEigenfun_left hp hp_top hi him hq_ne hc hdual
  have hae_pot :
      (fun x ↦ q₀ x + ε * |u x| ^ (2 * p_star - 2))
        =ᵐ[volume.restrict (Icc (0 : ℝ) (slDirichletNode q_hat 0 1 i m))]
      fun x ↦ c₀ + ε * |u x| ^ (2 * p_star - 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hT.2.le) hq₀]
      with x hx
    rw [hx]
  exact energy_const_of_isCaratheodorySLSolOn_power hT.1 hp_star
    (hsol_orig.congr hae_pot (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (scaledNodalEigenfun_zero p i m q₀ q_hat c)

/-- **Right-subinterval first-integral conservation**: for `1 < p < ∞`, `1 ≤ i < m`, `q_hat ≠ q₀`,
`c ≠ 0`, an almost-everywhere constant target `q₀ =ᵐ c₀`, and the dual Euler–Lagrange relation, the
scaled nodal eigenfunction `u_m` and its right derivative `uR'` satisfy
`uR' x ^ 2 + (ε / p^*) * |u_m x| ^ (2 * p^*) + (λ_m(q_hat) - c₀) * u_m x ^ 2 =
uR' (T_{i,m}(q_hat)) ^ 2` on `[T_{i,m}(q_hat), 1]`. -/
theorem sq_deriv_scaledNodalEigenfun_right_const {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {c₀ : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hq_ne : q_hat ≠ q₀) (hc : c ≠ 0)
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    let ε : ℝ := if 0 < c then 1 else -1
    let μ : ℝ := slDirichletEigenvalue q_hat 0 1 m - c₀
    let p_star : ℝ := p.toReal.conjExponent
    let u : ℝ → ℝ := scaledNodalEigenfun p i m q₀ q_hat c
    let uR' : ℝ → ℝ := scaledNodalEigenfunDerivRight p i m q₀ q_hat c
    ∀ x ∈ Icc (slDirichletNode q_hat 0 1 i m) (1 : ℝ),
      uR' x ^ 2 + (ε / p_star) * |u x| ^ (2 * p_star) + μ * u x ^ 2 =
        uR' (slDirichletNode q_hat 0 1 i m) ^ 2 := by
  intro ε μ p_star u uR'
  have hr1 : 1 < p.toReal := toReal_gt_one hp hp_top
  have hp_star : 1 < p_star := (Real.HolderConjugate.conjExponent hr1).symm.lt
  have hT := slDirichletNode_mem_Ioo zero_lt_one (lpIntegrableOn q_hat) hi him
  have hsol_orig := isCaratheodorySLSolOn_scaledNodalEigenfun_right hp hp_top hi him hq_ne hc hdual
  have hae_pot :
      (fun x ↦ q₀ x - ε * |u x| ^ (2 * p_star - 2))
        =ᵐ[volume.restrict (Icc (slDirichletNode q_hat 0 1 i m) (1 : ℝ))]
      fun x ↦ c₀ + (-ε) * |u x| ^ (2 * p_star - 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hT.1.le) hq₀]
      with x hx
    rw [hx]; ring
  intro x hx
  have h := energy_const_of_isCaratheodorySLSolOn_power hT.2 hp_star
    (hsol_orig.congr hae_pot (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (scaledNodalEigenfun_node hi him q₀ q_hat c) x hx
  linarith [show -(-ε / p_star) * |u x| ^ (2 * p_star) = (ε / p_star) * |u x| ^ (2 * p_star) by
    ring]

private lemma turning_param_lt_one_of_pos_one {μ p X : ℝ} (hμ : 0 < μ) (hX : 0 < X)
    (hQ : planarForceQ μ 1 (2 * p.conjExponent - 1) X < 0) :
    X ^ (2 * p.conjExponent - 2) / μ < 1 := by
  rw [planarForceQ_apply, one_mul, signedPow_apply, abs_of_pos hX,
    show 2 * p.conjExponent - 1 - 1 = 2 * p.conjExponent - 2 by ring] at hQ
  have hlt : X ^ (2 * p.conjExponent - 2) < μ := by
    nlinarith
  exact (div_lt_one hμ).mpr hlt

private lemma turning_amplitude_eq_rpow {μ p X : ℝ} (hp : 1 < p) (hμ : 0 < μ) (hX : 0 < X) :
    X = (μ * (X ^ (2 * p.conjExponent - 2) / μ)) ^ ((p - 1) / 2) := by
  rw [mul_div_cancel₀ _ hμ.ne', ← Real.rpow_mul hX.le,
    two_conj_sub_two_mul_half_sub_one hp, Real.rpow_one]

private lemma halfWave_period_eq_lowerNodalT {μ ε p a b X : ℝ} {k : ℕ}
    (hμ : 0 < μ) (hX : 0 < X)
    (hlen : b - a = (k : ℝ) * (signChangingTimeMap μ ε (2 * p.conjExponent - 1) X / 2)) :
    b - a = 2 * (k : ℝ) * lowerNodalT p ε (X ^ (2 * p.conjExponent - 2) / μ) / Real.sqrt μ := by
  rw [hlen, signChangingTimeMap_eq_four_div_sqrt_mul_halfWaveMoment hμ hX,
    lowerNodalT_eq_halfWaveMoment, show -ε * (X ^ (2 * p.conjExponent - 2) / μ) =
      -ε * X ^ (2 * p.conjExponent - 2) / μ by ring]
  ring

private lemma halfWave_period_eq_upperNodalT {μ ε p a b X : ℝ} {k : ℕ}
    (hμ : 0 < μ) (hX : 0 < X)
    (hlen : b - a = (k : ℝ) * (signChangingTimeMap μ (-ε) (2 * p.conjExponent - 1) X / 2)) :
    b - a = 2 * (k : ℝ) * upperNodalT p ε (X ^ (2 * p.conjExponent - 2) / μ) / Real.sqrt μ := by
  rw [hlen, signChangingTimeMap_eq_four_div_sqrt_mul_halfWaveMoment hμ hX,
    upperNodalT_eq_halfWaveMoment, show -(-ε) * X ^ (2 * p.conjExponent - 2) / μ =
      ε * (X ^ (2 * p.conjExponent - 2) / μ) by ring]
  ring

private lemma symmPeriodicSol_periodic_of_halfWave {μ ε q a b X s : ℝ} {k : ℕ}
    (hq : 1 < q) (hk : 1 ≤ k)
    (hturn : IsSignChangingTurningPoint μ ε q X s) (hQX : planarForceQ μ ε q X < 0)
    (hlen : b - a = (k : ℝ) * (signChangingTimeMap μ ε q X / 2)) :
    Function.Periodic (fun x ↦ symmPeriodicSol (planarPotentialU μ ε q)
        (planarPotentialU μ ε q X) X (x - a))
      (2 * (b - a) / (k : ℝ)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hlt : ∀ y ∈ Ico 0 X, planarPotentialU μ ε q y < planarPotentialU μ ε q X :=
    fun y hy ↦ hturn.2.1.symm ▸ hturn.2.2 y hy
  have hUc : Continuous (planarPotentialU μ ε q) :=
    continuous_planarPotentialU_of_neg_one_lt μ ε (by linarith)
  have hint : IntervalIntegrable (fun u ↦
      (Real.sqrt (planarPotentialU μ ε q X - planarPotentialU μ ε q u))⁻¹) volume 0 X :=
    intervalIntegrable_inv_sqrt_right_turning hturn.1 (hasDerivAt_planarPotentialU μ ε hq0) hlt rfl
      hQX
  have hper4 : 2 * (b - a) / (k : ℝ) =
      4 * quadratureTime (planarPotentialU μ ε q) (planarPotentialU μ ε q X) 0 X := by
    rw [hlen, ← four_mul_quadratureTime_eq_signChangingTimeMap]
    field_simp [hk_ne]
  intro x
  dsimp only
  rw [hper4,
    show x + 4 * quadratureTime (planarPotentialU μ ε q) (planarPotentialU μ ε q X) 0 X - a =
      (x - a) + 4 * quadratureTime (planarPotentialU μ ε q) (planarPotentialU μ ε q X) 0 X by ring]
  exact symmPeriodicSol_periodic hturn.1 hUc (planarPotentialU_neg μ ε q) hlt hint (x - a)

/-- **Turning-point and periodic half-wave representation**: for `1 < p < ∞`, `1 ≤ i < m`, an
almost-everywhere constant target `q₀ =ᵐ c₀`, any real `T_star ≠ i / m` admitting an optimal nodal
potential `q_hat`, and any nonzero multiplier `c` satisfying the dual Euler–Lagrange relation,
there exist positive turning-point amplitudes `h_m, h_tilde_m > 0` with dimensionless parameters
`α_m = h_m^{2 p^* - 2} / μ` and `β_m = h_tilde_m^{2 p^* - 2} / μ` (`μ = λ_m(q_hat) - c₀ > 0`,
`ε = if 0 < c then 1 else -1`) such that:
- `u_m` agrees up to sign on `[0, T_star]` with `ODE.symmPeriodicSol` of period `2 * T_star / i`
  and on `[T_star, 1]` with `ODE.symmPeriodicSol` of period `2 * (1 - T_star) / (m - i)`,
- `h_m = (μ * α_m) ^ ((p - 1) / 2)` and `h_tilde_m = (μ * β_m) ^ ((p - 1) / 2)`,
- the subinterval period equations hold via `ODE.lowerNodalT` and `ODE.upperNodalT`, and
- `(ε = -1 → 0 < α_m ∧ β_m ∈ Ioo 0 1)` and `(ε = 1 → α_m ∈ Ioo 0 1 ∧ 0 < β_m)`. -/
theorem exists_halfWave_turningPoints_of_isOptimalNodalPotential
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {T_star c₀ : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m)
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (hopt : IsOptimalNodalPotential p i m T_star q₀ q_hat)
    (hTne : T_star ≠ (i : ℝ) / (m : ℝ)) (hc_ne : c ≠ 0)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    let ε : ℝ := if 0 < c then 1 else -1
    let μ : ℝ := slDirichletEigenvalue q_hat 0 1 m - c₀
    let p_star : ℝ := p.toReal.conjExponent
    let q_exp : ℝ := 2 * p_star - 1
    let u : ℝ → ℝ := scaledNodalEigenfun p i m q₀ q_hat c
    0 < μ ∧
    ∃ h_m h_tilde_m s_L s_R : ℝ,
      let α_m : ℝ := h_m ^ (2 * p_star - 2) / μ
      let β_m : ℝ := h_tilde_m ^ (2 * p_star - 2) / μ
      0 < h_m ∧ 0 < h_tilde_m ∧ 0 < s_L ∧ 0 < s_R ∧
      IsSignChangingTurningPoint μ ε q_exp h_m s_L ∧
      IsSignChangingTurningPoint μ (-ε) q_exp h_tilde_m s_R ∧
      planarForceQ μ ε q_exp h_m < 0 ∧
      planarForceQ μ (-ε) q_exp h_tilde_m < 0 ∧
      T_star = (i : ℝ) * (signChangingTimeMap μ ε q_exp h_m / 2) ∧
      1 - T_star = ((m - i : ℕ) : ℝ) * (signChangingTimeMap μ (-ε) q_exp h_tilde_m / 2) ∧
      (EqOn u (fun x ↦ symmPeriodicSol (planarPotentialU μ ε q_exp)
          (planarPotentialU μ ε q_exp h_m) h_m (x - 0)) (Icc 0 T_star) ∨
        EqOn u (fun x ↦ -symmPeriodicSol (planarPotentialU μ ε q_exp)
          (planarPotentialU μ ε q_exp h_m) h_m (x - 0)) (Icc 0 T_star)) ∧
      (EqOn u (fun x ↦ symmPeriodicSol (planarPotentialU μ (-ε) q_exp)
          (planarPotentialU μ (-ε) q_exp h_tilde_m) h_tilde_m (x - T_star)) (Icc T_star 1) ∨
        EqOn u (fun x ↦ -symmPeriodicSol (planarPotentialU μ (-ε) q_exp)
          (planarPotentialU μ (-ε) q_exp h_tilde_m) h_tilde_m (x - T_star)) (Icc T_star 1)) ∧
      Function.Periodic (fun x ↦ symmPeriodicSol (planarPotentialU μ ε q_exp)
          (planarPotentialU μ ε q_exp h_m) h_m (x - 0)) (2 * T_star / (i : ℝ)) ∧
      Function.Periodic (fun x ↦ symmPeriodicSol (planarPotentialU μ (-ε) q_exp)
          (planarPotentialU μ (-ε) q_exp h_tilde_m) h_tilde_m (x - T_star))
        (2 * (1 - T_star) / ((m - i : ℕ) : ℝ)) ∧
      h_m = (μ * α_m) ^ ((p.toReal - 1) / 2) ∧
      h_tilde_m = (μ * β_m) ^ ((p.toReal - 1) / 2) ∧
      T_star = 2 * (i : ℝ) * lowerNodalT p.toReal ε α_m / Real.sqrt μ ∧
      1 - T_star = 2 * ((m - i : ℕ) : ℝ) * upperNodalT p.toReal ε β_m / Real.sqrt μ ∧
      (ε = -1 → 0 < α_m ∧ β_m ∈ Ioo 0 1) ∧
      (ε = 1 → α_m ∈ Ioo 0 1 ∧ 0 < β_m) := by
  intro ε μ p_star q_exp u
  have hr1 : 1 < p.toReal := toReal_gt_one hp hp_top
  have hq : 1 < q_exp := one_lt_two_mul_conj_sub_one hr1
  have hμ_pos : 0 < μ := sub_pos.mpr
    (slDirichletEigenvalue_gt_const_of_isOptimalNodalPotential hp hp_top hi him hq₀ hopt)
  have hne : slDirichletNode q₀ 0 1 i m ≠ T_star := by
    rw [slDirichletNode_eq_div_of_ae_eq_const hi him hq₀]
    exact Ne.symm hTne
  have hq_ne : q_hat ≠ q₀ := hopt.ne_of_node_ne hne
  have hε_cases : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
  have hneg_ε_cases : -ε = 1 ∨ -ε = -1 := by rcases hε_cases with h | h <;> simp [h]
  have hhwL :=
    isDirichletHalfWaveOn_scaledNodalEigenfun_left hp hp_top hi him hq_ne hc_ne hq₀ hdual
  have hhwR :=
    isDirichletHalfWaveOn_scaledNodalEigenfun_right hp hp_top hi him hq_ne hc_ne hq₀ hdual
  dsimp only at hhwL hhwR
  rw [hopt.node_eq] at hhwL hhwR
  obtain ⟨_, _, h_m, s_L, hsL_pos, hturnL, hQL, hlenL, heqL⟩ :=
    (isDirichletHalfWaveOn_iff_exists_turningPoint hε_cases hq).mp hhwL
  obtain ⟨_, _, h_tilde_m, s_R, hsR_pos, hturnR, hQR, hlenR, heqR⟩ :=
    (isDirichletHalfWaveOn_iff_exists_turningPoint hneg_ε_cases hq).mp hhwR
  have hL_per := symmPeriodicSol_periodic_of_halfWave hq hi hturnL hQL hlenL
  rw [sub_zero] at hL_per hlenL
  have hR_per := symmPeriodicSol_periodic_of_halfWave hq (by omega) hturnR hQR hlenR
  refine ⟨hμ_pos, h_m, h_tilde_m, s_L, s_R, hturnL.1, hturnR.1, hsL_pos, hsR_pos,
    hturnL, hturnR, hQL, hQR, hlenL, hlenR, heqL, heqR, hL_per, hR_per,
    turning_amplitude_eq_rpow hr1 hμ_pos hturnL.1,
    turning_amplitude_eq_rpow hr1 hμ_pos hturnR.1, ?_, ?_, ?_, ?_⟩
  · simpa only [sub_zero] using
      halfWave_period_eq_lowerNodalT (a := (0 : ℝ)) hμ_pos hturnL.1 (by rwa [sub_zero])
  · exact halfWave_period_eq_upperNodalT hμ_pos hturnR.1 hlenR
  · intro hε_neg
    refine ⟨div_pos (Real.rpow_pos_of_pos hturnL.1 _) hμ_pos,
      div_pos (Real.rpow_pos_of_pos hturnR.1 _) hμ_pos, ?_⟩
    rw [hε_neg, neg_neg] at hQR
    exact turning_param_lt_one_of_pos_one hμ_pos hturnR.1 hQR
  · intro hε_pos
    refine ⟨⟨div_pos (Real.rpow_pos_of_pos hturnL.1 _) hμ_pos, ?_⟩,
      div_pos (Real.rpow_pos_of_pos hturnR.1 _) hμ_pos⟩
    rw [hε_pos] at hQL
    exact turning_param_lt_one_of_pos_one hμ_pos hturnL.1 hQL

end FirstIntegralsAndHalfWave

/-! ### 3. Section 4.2 — Sign of `ε`, Three-Parameter System, and Potential Reconstruction -/

section ThreeParameterReduction

/-- **Negative Lagrange multiplier below the free node**: for `1 < p < ∞`, `1 ≤ i < m`, an
almost-everywhere constant target `q₀ =ᵐ c₀`, and any real `T_star < i / m` admitting an optimal
nodal potential `q_hat`, every nonzero multiplier `c` satisfying the dual Euler–Lagrange relation
is strictly negative (`c < 0`, so `ε = -1`). -/
theorem multiplier_neg_of_isOptimalNodalPotential_of_lt_div
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {T_star c₀ : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hTim : T_star < (i : ℝ) / (m : ℝ))
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (hopt : IsOptimalNodalPotential p i m T_star q₀ q_hat) (hc_ne : c ≠ 0)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    c < 0 := by
  have hr1 : 1 < p.toReal := toReal_gt_one hp hp_top
  obtain ⟨hμ_pos, h_m, h_tilde_m, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hperL, hperR, _, hε1⟩ :=
    exists_halfWave_turningPoints_of_isOptimalNodalPotential hp hp_top hi him hq₀ hopt hTim.ne
      hc_ne hdual
  by_contra hnot
  have hc_pos : 0 < c := lt_of_le_of_ne (not_lt.mp hnot) hc_ne.symm
  have hε_eq : (if (0 : ℝ) < c then (1 : ℝ) else -1) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd hc_pos h
  obtain ⟨hα_Ioo, hβ_pos⟩ := hε1 hε_eq
  rw [hε_eq] at hperL hperR
  have hlo_gt : Real.pi / 2 < lowerNodalT p.toReal 1
      (h_m ^ (2 * p.toReal.conjExponent - 2) / (slDirichletEigenvalue q_hat 0 1 m - c₀)) :=
    lowerNodalT_one_mem_Ioi hr1 hα_Ioo
  have hhi_lt : upperNodalT p.toReal 1
      (h_tilde_m ^ (2 * p.toReal.conjExponent - 2) / (slDirichletEigenvalue q_hat 0 1 m - c₀)) <
      Real.pi / 2 :=
    (upperNodalT_one_mem_Ioo hr1 hβ_pos).2
  have hT_lt : T_star / (2 * (i : ℝ)) < (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)) := by
    have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmi_pos : 0 < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_div_iff₀ (by positivity) (by positivity), Nat.cast_sub him.le]
    have hmT : T_star * (m : ℝ) < (i : ℝ) := (lt_div_iff₀ hm_pos).mp hTim
    nlinarith
  have hsq_pos : 0 < Real.sqrt (slDirichletEigenvalue q_hat 0 1 m - c₀) := Real.sqrt_pos.mpr hμ_pos
  have hi_ne : (i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hmi_ne : ((m - i : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hL_eq : T_star / (2 * (i : ℝ)) =
      lowerNodalT p.toReal 1
        (h_m ^ (2 * p.toReal.conjExponent - 2) / (slDirichletEigenvalue q_hat 0 1 m - c₀)) /
        Real.sqrt (slDirichletEigenvalue q_hat 0 1 m - c₀) := by
    rw [hperL]; field_simp [hi_ne, hsq_pos.ne']
  have hR_eq : (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)) =
      upperNodalT p.toReal 1
        (h_tilde_m ^ (2 * p.toReal.conjExponent - 2) / (slDirichletEigenvalue q_hat 0 1 m - c₀)) /
        Real.sqrt (slDirichletEigenvalue q_hat 0 1 m - c₀) := by
    rw [hperR]; field_simp [hmi_ne, hsq_pos.ne']
  rw [hL_eq, hR_eq, div_lt_div_iff_of_pos_right hsq_pos] at hT_lt
  linarith

/-- **Positive Lagrange multiplier above the free node**: for `1 < p < ∞`, `1 ≤ i < m`, an
almost-everywhere constant target `q₀ =ᵐ c₀`, and any real `i / m < T_star` admitting an optimal
nodal potential `q_hat`, every nonzero multiplier `c` satisfying the dual Euler–Lagrange relation
is strictly positive (`0 < c`, so `ε = +1`). -/
theorem multiplier_pos_of_isOptimalNodalPotential_of_div_lt
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {T_star c₀ : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hTim : (i : ℝ) / (m : ℝ) < T_star)
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (hopt : IsOptimalNodalPotential p i m T_star q₀ q_hat) (hc_ne : c ≠ 0)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    0 < c := by
  have hr1 : 1 < p.toReal := toReal_gt_one hp hp_top
  obtain ⟨hμ_pos, h_m, h_tilde_m, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hperL, hperR, hεm1, _⟩ :=
    exists_halfWave_turningPoints_of_isOptimalNodalPotential hp hp_top hi him hq₀ hopt hTim.ne'
      hc_ne hdual
  by_contra hnot
  have hε_eq : (if (0 : ℝ) < c then (1 : ℝ) else -1) = -1 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  obtain ⟨hα_pos, hβ_Ioo⟩ := hεm1 hε_eq
  rw [hε_eq] at hperL hperR
  have hlo_lt : lowerNodalT p.toReal (-1)
      (h_m ^ (2 * p.toReal.conjExponent - 2) / (slDirichletEigenvalue q_hat 0 1 m - c₀)) <
      Real.pi / 2 :=
    (lowerNodalT_neg_one_mem_Ioo hr1 hα_pos).2
  have hhi_gt : Real.pi / 2 < upperNodalT p.toReal (-1)
      (h_tilde_m ^ (2 * p.toReal.conjExponent - 2) / (slDirichletEigenvalue q_hat 0 1 m - c₀)) :=
    upperNodalT_neg_one_mem_Ioi hr1 hβ_Ioo
  have hT_gt : (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)) < T_star / (2 * (i : ℝ)) := by
    have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmi_pos : 0 < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_div_iff₀ (by positivity) (by positivity), Nat.cast_sub him.le]
    have hmT : (i : ℝ) < T_star * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hTim
    nlinarith
  have hsq_pos : 0 < Real.sqrt (slDirichletEigenvalue q_hat 0 1 m - c₀) := Real.sqrt_pos.mpr hμ_pos
  have hi_ne : (i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hmi_ne : ((m - i : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hL_eq : T_star / (2 * (i : ℝ)) =
      lowerNodalT p.toReal (-1)
        (h_m ^ (2 * p.toReal.conjExponent - 2) / (slDirichletEigenvalue q_hat 0 1 m - c₀)) /
        Real.sqrt (slDirichletEigenvalue q_hat 0 1 m - c₀) := by
    rw [hperL]; field_simp [hi_ne, hsq_pos.ne']
  have hR_eq : (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)) =
      upperNodalT p.toReal (-1)
        (h_tilde_m ^ (2 * p.toReal.conjExponent - 2) / (slDirichletEigenvalue q_hat 0 1 m - c₀)) /
        Real.sqrt (slDirichletEigenvalue q_hat 0 1 m - c₀) := by
    rw [hperR]; field_simp [hmi_ne, hsq_pos.ne']
  rw [hL_eq, hR_eq, div_lt_div_iff_of_pos_right hsq_pos] at hT_gt
  linarith

/-- **Unified Lagrange multiplier sign**: for `1 < p < ∞`, `1 ≤ i < m`, an almost-everywhere
constant target `q₀ =ᵐ c₀`, any real `T_star ≠ i / m` admitting an optimal nodal potential `q_hat`,
and any nonzero multiplier `c` satisfying the dual Euler–Lagrange relation,
`(if 0 < c then 1 else -1) = if T_star < i / m then -1 else 1`. -/
theorem multiplier_sign_of_isOptimalNodalPotential_of_ae_eq_const
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {T_star c₀ : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hTne : T_star ≠ (i : ℝ) / (m : ℝ))
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (hopt : IsOptimalNodalPotential p i m T_star q₀ q_hat) (hc_ne : c ≠ 0)
    (hdual : (fun x ↦ ‖q_hat - q₀‖ ^ (1 - p.toReal) * Real.lpDualPower p.toReal (q_hat x - q₀ x))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 i m x) :
    (if (0 : ℝ) < c then (1 : ℝ) else -1) =
      if T_star < (i : ℝ) / (m : ℝ) then -1 else 1 := by
  rcases lt_or_gt_of_ne hTne with hlt | hgt
  · have hc_neg :=
      multiplier_neg_of_isOptimalNodalPotential_of_lt_div hp hp_top hi him hlt hq₀ hopt hc_ne hdual
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc_neg.not_gt,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  · have hc_pos :=
      multiplier_pos_of_isOptimalNodalPotential_of_div_lt hp hp_top hi him hgt hq₀ hopt hc_ne hdual
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc_pos h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt]

/-- Explicit sign-free potential difference profile `q_hat(x) - q₀(x)` reconstructed solely from
`(p, i, m, T_*, μ)` via the canonical turning-point amplitudes `h_m`, `h_tilde_m` and symmetric
periodic half-wave solutions `ODE.symmPeriodicSol`. -/
noncomputable def optimalNodalProfile (p : ℝ) (i m : ℕ) (T_star μ x : ℝ) : ℝ :=
  let ε : ℝ := if T_star < (i : ℝ) / (m : ℝ) then -1 else 1
  let p_star : ℝ := p.conjExponent
  let q_exp : ℝ := 2 * p_star - 1
  let α : ℝ := lowerNodalTInv p ε (Real.sqrt μ * T_star / (2 * (i : ℝ)))
  let β : ℝ := upperNodalTInv p ε (Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)))
  let h_m : ℝ := (μ * α) ^ ((p - 1) / 2)
  let h_tilde_m : ℝ := (μ * β) ^ ((p - 1) / 2)
  if x ≤ T_star then
    ε * |symmPeriodicSol (planarPotentialU μ ε q_exp)
      (planarPotentialU μ ε q_exp h_m) h_m (x - 0)| ^ (2 * p_star - 2)
  else
    -ε * |symmPeriodicSol (planarPotentialU μ (-ε) q_exp)
      (planarPotentialU μ (-ε) q_exp h_tilde_m) h_tilde_m (x - T_star)| ^ (2 * p_star - 2)

/-- Function-level unfolding of `ODE.optimalNodalProfile`. -/
theorem optimalNodalProfile_def (p : ℝ) (i m : ℕ) (T_star μ : ℝ) :
    optimalNodalProfile p i m T_star μ = fun x ↦
      let ε : ℝ := if T_star < (i : ℝ) / (m : ℝ) then -1 else 1
      let p_star : ℝ := p.conjExponent
      let q_exp : ℝ := 2 * p_star - 1
      let α : ℝ := lowerNodalTInv p ε (Real.sqrt μ * T_star / (2 * (i : ℝ)))
      let β : ℝ := upperNodalTInv p ε (Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)))
      let h_m : ℝ := (μ * α) ^ ((p - 1) / 2)
      let h_tilde_m : ℝ := (μ * β) ^ ((p - 1) / 2)
      if x ≤ T_star then
        ε * |symmPeriodicSol (planarPotentialU μ ε q_exp)
          (planarPotentialU μ ε q_exp h_m) h_m (x - 0)| ^ (2 * p_star - 2)
      else
        -ε * |symmPeriodicSol (planarPotentialU μ (-ε) q_exp)
          (planarPotentialU μ (-ε) q_exp h_tilde_m) h_tilde_m (x - T_star)| ^ (2 * p_star - 2) :=
  rfl

@[simp, grind =]
theorem optimalNodalProfile_apply (p : ℝ) (i m : ℕ) (T_star μ x : ℝ) :
    optimalNodalProfile p i m T_star μ x =
      let ε : ℝ := if T_star < (i : ℝ) / (m : ℝ) then -1 else 1
      let p_star : ℝ := p.conjExponent
      let q_exp : ℝ := 2 * p_star - 1
      let α : ℝ := lowerNodalTInv p ε (Real.sqrt μ * T_star / (2 * (i : ℝ)))
      let β : ℝ := upperNodalTInv p ε (Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)))
      let h_m : ℝ := (μ * α) ^ ((p - 1) / 2)
      let h_tilde_m : ℝ := (μ * β) ^ ((p - 1) / 2)
      if x ≤ T_star then
        ε * |symmPeriodicSol (planarPotentialU μ ε q_exp)
          (planarPotentialU μ ε q_exp h_m) h_m (x - 0)| ^ (2 * p_star - 2)
      else
        -ε * |symmPeriodicSol (planarPotentialU μ (-ε) q_exp)
          (planarPotentialU μ (-ε) q_exp h_tilde_m) h_tilde_m (x - T_star)| ^ (2 * p_star - 2) :=
  rfl

private lemma integral_sq_halfWave_eq_lowerNodalV {μ ε p a b X s : ℝ} {k : ℕ} {u : ℝ → ℝ}
    (hp : 1 < p) (hμ : 0 < μ) (hab : a < b)
    (hturn : IsSignChangingTurningPoint μ ε (2 * p.conjExponent - 1) X s)
    (hQX : planarForceQ μ ε (2 * p.conjExponent - 1) X < 0)
    (hlen : b - a = (k : ℝ) * (signChangingTimeMap μ ε (2 * p.conjExponent - 1) X / 2))
    (heq : EqOn u (fun x ↦ symmPeriodicSol (planarPotentialU μ ε (2 * p.conjExponent - 1))
        (planarPotentialU μ ε (2 * p.conjExponent - 1) X) X (x - a)) (Icc a b) ∨
      EqOn u (fun x ↦ -symmPeriodicSol (planarPotentialU μ ε (2 * p.conjExponent - 1))
        (planarPotentialU μ ε (2 * p.conjExponent - 1) X) X (x - a)) (Icc a b)) :
    (∫ x in a..b, u x ^ 2) =
      2 * (μ ^ (p - 1) / Real.sqrt μ) *
        ((k : ℝ) * lowerNodalV p ε (X ^ (2 * p.conjExponent - 2) / μ)) := by
  have hq : 1 < 2 * p.conjExponent - 1 := one_lt_two_mul_conj_sub_one hp
  have hα_pos : 0 < X ^ (2 * p.conjExponent - 2) / μ :=
    div_pos (Real.rpow_pos_of_pos hturn.1 _) hμ
  have hsq_int : (∫ x in a..b, u x ^ 2) = ∫ x in a..b, |u x| ^ (2 : ℝ) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Real.rpow_two, sq_abs]
  rw [hsq_int, integral_abs_rpow_of_isDirichletHalfWaveOn hq zero_le_two hab hturn hQX hlen heq]
  have hker : (∫ t in (0 : ℝ)..1,
        t ^ (2 : ℝ) / Real.sqrt (signChangingKernel μ ε (2 * p.conjExponent - 1) X t)) =
      (Real.sqrt μ)⁻¹ * halfWaveMoment 2 p (-ε * (X ^ (2 * p.conjExponent - 2) / μ)) := by
    rw [halfWaveMoment_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [signChangingKernel_eq_mul_halfWaveKernel hμ.ne', Real.sqrt_mul hμ.le, Real.rpow_two,
      show -ε * X ^ (2 * p.conjExponent - 2) / μ = -ε * (X ^ (2 * p.conjExponent - 2) / μ) by
        ring]
    ring
  have hX2 : X ^ (2 : ℝ) = μ ^ (p - 1) * (X ^ (2 * p.conjExponent - 2) / μ) ^ (p - 1) := by
    rw [← Real.mul_rpow hμ.le hα_pos.le]
    conv_lhs =>
      rw [turning_amplitude_eq_rpow hp hμ hturn.1, ← Real.rpow_mul (mul_pos hμ hα_pos).le]
    congr 1
    ring
  rw [hker, hX2, lowerNodalV_eq_mul_halfWaveMoment]
  ring

private lemma integral_sq_halfWave_eq_upperNodalV {μ ε p a b X s : ℝ} {k : ℕ} {u : ℝ → ℝ}
    (hp : 1 < p) (hμ : 0 < μ) (hab : a < b)
    (hturn : IsSignChangingTurningPoint μ (-ε) (2 * p.conjExponent - 1) X s)
    (hQX : planarForceQ μ (-ε) (2 * p.conjExponent - 1) X < 0)
    (hlen : b - a = (k : ℝ) * (signChangingTimeMap μ (-ε) (2 * p.conjExponent - 1) X / 2))
    (heq : EqOn u (fun x ↦ symmPeriodicSol (planarPotentialU μ (-ε) (2 * p.conjExponent - 1))
        (planarPotentialU μ (-ε) (2 * p.conjExponent - 1) X) X (x - a)) (Icc a b) ∨
      EqOn u (fun x ↦ -symmPeriodicSol (planarPotentialU μ (-ε) (2 * p.conjExponent - 1))
        (planarPotentialU μ (-ε) (2 * p.conjExponent - 1) X) X (x - a)) (Icc a b)) :
    (∫ x in a..b, u x ^ 2) =
      2 * (μ ^ (p - 1) / Real.sqrt μ) *
        ((k : ℝ) * upperNodalV p ε (X ^ (2 * p.conjExponent - 2) / μ)) := by
  have h := integral_sq_halfWave_eq_lowerNodalV (ε := -ε) hp hμ hab hturn hQX hlen heq
  rw [lowerNodalV_eq_mul_halfWaveMoment, neg_neg] at h
  rwa [upperNodalV_eq_mul_halfWaveMoment]

private lemma integral_rpow_halfWave_eq_lowerNodalU {μ ε p a b X s : ℝ} {k : ℕ} {u : ℝ → ℝ}
    (hp : 1 < p) (hμ : 0 < μ) (hab : a < b)
    (hturn : IsSignChangingTurningPoint μ ε (2 * p.conjExponent - 1) X s)
    (hQX : planarForceQ μ ε (2 * p.conjExponent - 1) X < 0)
    (hlen : b - a = (k : ℝ) * (signChangingTimeMap μ ε (2 * p.conjExponent - 1) X / 2))
    (heq : EqOn u (fun x ↦ symmPeriodicSol (planarPotentialU μ ε (2 * p.conjExponent - 1))
        (planarPotentialU μ ε (2 * p.conjExponent - 1) X) X (x - a)) (Icc a b) ∨
      EqOn u (fun x ↦ -symmPeriodicSol (planarPotentialU μ ε (2 * p.conjExponent - 1))
        (planarPotentialU μ ε (2 * p.conjExponent - 1) X) X (x - a)) (Icc a b)) :
    (∫ x in a..b, |u x| ^ (2 * p.conjExponent)) =
      2 * (k : ℝ) * (μ * (X ^ (2 * p.conjExponent - 2) / μ)) ^ p / Real.sqrt μ *
        lowerNodalU p ε (X ^ (2 * p.conjExponent - 2) / μ) := by
  have hq : 1 < 2 * p.conjExponent - 1 := one_lt_two_mul_conj_sub_one hp
  have hp_star_pos : 0 < p.conjExponent :=
    zero_lt_one.trans (Real.HolderConjugate.conjExponent hp).symm.lt
  have hα_pos : 0 < X ^ (2 * p.conjExponent - 2) / μ :=
    div_pos (Real.rpow_pos_of_pos hturn.1 _) hμ
  rw [integral_abs_rpow_of_isDirichletHalfWaveOn hq (by positivity) hab hturn hQX hlen heq]
  have hker : (∫ t in (0 : ℝ)..1,
        t ^ (2 * p.conjExponent) /
          Real.sqrt (signChangingKernel μ ε (2 * p.conjExponent - 1) X t)) =
      (Real.sqrt μ)⁻¹ * lowerNodalU p ε (X ^ (2 * p.conjExponent - 2) / μ) := by
    rw [lowerNodalU_eq_halfWavePowerMoment, halfWavePowerMoment_apply,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [signChangingKernel_eq_mul_halfWaveKernel hμ.ne', Real.sqrt_mul hμ.le,
      show -ε * X ^ (2 * p.conjExponent - 2) / μ = -ε * (X ^ (2 * p.conjExponent - 2) / μ) by
        ring]
    ring
  have hXp : X ^ (2 * p.conjExponent) = (μ * (X ^ (2 * p.conjExponent - 2) / μ)) ^ p := by
    conv_lhs =>
      rw [turning_amplitude_eq_rpow hp hμ hturn.1, ← Real.rpow_mul (mul_pos hμ hα_pos).le]
    congr 1
    linarith [sub_one_mul_conj hp]
  rw [hker, hXp]
  ring

private lemma integral_rpow_halfWave_eq_upperNodalU {μ ε p a b X s : ℝ} {k : ℕ} {u : ℝ → ℝ}
    (hp : 1 < p) (hμ : 0 < μ) (hab : a < b)
    (hturn : IsSignChangingTurningPoint μ (-ε) (2 * p.conjExponent - 1) X s)
    (hQX : planarForceQ μ (-ε) (2 * p.conjExponent - 1) X < 0)
    (hlen : b - a = (k : ℝ) * (signChangingTimeMap μ (-ε) (2 * p.conjExponent - 1) X / 2))
    (heq : EqOn u (fun x ↦ symmPeriodicSol (planarPotentialU μ (-ε) (2 * p.conjExponent - 1))
        (planarPotentialU μ (-ε) (2 * p.conjExponent - 1) X) X (x - a)) (Icc a b) ∨
      EqOn u (fun x ↦ -symmPeriodicSol (planarPotentialU μ (-ε) (2 * p.conjExponent - 1))
        (planarPotentialU μ (-ε) (2 * p.conjExponent - 1) X) X (x - a)) (Icc a b)) :
    (∫ x in a..b, |u x| ^ (2 * p.conjExponent)) =
      2 * (k : ℝ) * (μ * (X ^ (2 * p.conjExponent - 2) / μ)) ^ p / Real.sqrt μ *
        upperNodalU p ε (X ^ (2 * p.conjExponent - 2) / μ) := by
  have h := integral_rpow_halfWave_eq_lowerNodalU (ε := -ε) hp hμ hab hturn hQX hlen heq
  rw [lowerNodalU_eq_halfWavePowerMoment, neg_neg] at h
  rwa [upperNodalU_eq_halfWavePowerMoment]

private lemma ae_eq_optimalNodalProfile_of_halfWave {p : ℝ≥0∞} {i m : ℕ}
    {T_star μ c h_m h_tilde_m : ℝ} {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hsign : (if (0 : ℝ) < c then (1 : ℝ) else -1) =
      if T_star < (i : ℝ) / (m : ℝ) then -1 else 1)
    (hinv : (fun x ↦ q_hat x - q₀ x) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x ↦
        if x ≤ T_star then
          (if (0 : ℝ) < c then (1 : ℝ) else -1) *
            |scaledNodalEigenfun p i m q₀ q_hat c x| ^ (2 * p.toReal.conjExponent - 2)
        else
          -(if (0 : ℝ) < c then (1 : ℝ) else -1) *
            |scaledNodalEigenfun p i m q₀ q_hat c x| ^ (2 * p.toReal.conjExponent - 2))
    (hh_m_eq : h_m = (μ * lowerNodalTInv p.toReal (if T_star < (i : ℝ) / (m : ℝ) then -1 else 1)
        (Real.sqrt μ * T_star / (2 * (i : ℝ)))) ^ ((p.toReal - 1) / 2))
    (hht_m_eq : h_tilde_m =
      (μ * upperNodalTInv p.toReal (if T_star < (i : ℝ) / (m : ℝ) then -1 else 1)
        (Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)))) ^ ((p.toReal - 1) / 2))
    (heqL : EqOn (scaledNodalEigenfun p i m q₀ q_hat c)
        (fun x ↦ symmPeriodicSol
          (planarPotentialU μ (if T_star < (i : ℝ) / (m : ℝ) then -1 else 1)
            (2 * p.toReal.conjExponent - 1))
          (planarPotentialU μ (if T_star < (i : ℝ) / (m : ℝ) then -1 else 1)
            (2 * p.toReal.conjExponent - 1) h_m) h_m (x - 0)) (Icc 0 T_star) ∨
      EqOn (scaledNodalEigenfun p i m q₀ q_hat c)
        (fun x ↦ -symmPeriodicSol
          (planarPotentialU μ (if T_star < (i : ℝ) / (m : ℝ) then -1 else 1)
            (2 * p.toReal.conjExponent - 1))
          (planarPotentialU μ (if T_star < (i : ℝ) / (m : ℝ) then -1 else 1)
            (2 * p.toReal.conjExponent - 1) h_m) h_m (x - 0)) (Icc 0 T_star))
    (heqR : EqOn (scaledNodalEigenfun p i m q₀ q_hat c)
        (fun x ↦ symmPeriodicSol
          (planarPotentialU μ (-(if T_star < (i : ℝ) / (m : ℝ) then -1 else 1))
            (2 * p.toReal.conjExponent - 1))
          (planarPotentialU μ (-(if T_star < (i : ℝ) / (m : ℝ) then -1 else 1))
            (2 * p.toReal.conjExponent - 1) h_tilde_m) h_tilde_m (x - T_star)) (Icc T_star 1) ∨
      EqOn (scaledNodalEigenfun p i m q₀ q_hat c)
        (fun x ↦ -symmPeriodicSol
          (planarPotentialU μ (-(if T_star < (i : ℝ) / (m : ℝ) then -1 else 1))
            (2 * p.toReal.conjExponent - 1))
          (planarPotentialU μ (-(if T_star < (i : ℝ) / (m : ℝ) then -1 else 1))
            (2 * p.toReal.conjExponent - 1) h_tilde_m) h_tilde_m (x - T_star)) (Icc T_star 1)) :
    (fun x ↦ q_hat x - q₀ x) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      optimalNodalProfile p.toReal i m T_star μ := by
  filter_upwards [hinv, ae_restrict_mem measurableSet_Icc] with x hx hxI
  rw [hx, optimalNodalProfile_apply, hsign]
  by_cases hle : x ≤ T_star
  · have habs : |scaledNodalEigenfun p i m q₀ q_hat c x| =
        |symmPeriodicSol
          (planarPotentialU μ (if T_star < (i : ℝ) / (m : ℝ) then -1 else 1)
            (2 * p.toReal.conjExponent - 1))
          (planarPotentialU μ (if T_star < (i : ℝ) / (m : ℝ) then -1 else 1)
            (2 * p.toReal.conjExponent - 1) h_m) h_m (x - 0)| := by
      rcases heqL with h1 | h1
      · rw [h1 ⟨hxI.1, hle⟩]
      · rw [h1 ⟨hxI.1, hle⟩, abs_neg]
    simp only [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    rw [habs, hh_m_eq]
  · have hgt : T_star ≤ x := (lt_of_not_ge hle).le
    have habs : |scaledNodalEigenfun p i m q₀ q_hat c x| =
        |symmPeriodicSol
          (planarPotentialU μ (-(if T_star < (i : ℝ) / (m : ℝ) then -1 else 1))
            (2 * p.toReal.conjExponent - 1))
          (planarPotentialU μ (-(if T_star < (i : ℝ) / (m : ℝ) then -1 else 1))
            (2 * p.toReal.conjExponent - 1) h_tilde_m) h_tilde_m (x - T_star)| := by
      rcases heqR with h1 | h1
      · rw [h1 ⟨hgt, hxI.2⟩]
      · rw [h1 ⟨hgt, hxI.2⟩, abs_neg]
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    rw [habs, hht_m_eq]

/-- **Three-parameter reduction, `L^p` norm formula, and potential reconstruction**: for
`1 < p < ∞`, `1 ≤ i < m`, an almost-everywhere constant target `q₀ =ᵐ c₀`, and any real
`T_star ≠ i / m` admitting an optimal nodal potential `q_hat`, let `μ = λ_m(q_hat) - c₀`,
`ε = if T_star < i / m then -1 else 1`,
`α_m = lowerNodalTInv p.toReal ε (√μ * T_star / (2 i))`, and
`β_m = upperNodalTInv p.toReal ε (√μ * (1 - T_star) / (2 (m - i)))`. Then:
1. `μ ∈ ODE.nodalSpectralWindow i m T_star` (in particular `0 < μ`),
2. `(α_m, β_m)` lies in `(0, ∞) × (0, 1)` when `T_star < i / m` and in `(0, 1) × (0, ∞)` when
   `i / m < T_star`,
3. the subinterval period equations hold via `ODE.lowerNodalT` and `ODE.upperNodalT`,
4. the mass-balance equation
   `i * lowerNodalV p.toReal ε α_m = (m - i) * upperNodalV p.toReal ε β_m` holds, equivalently
   `ODE.nodalMismatchG p.toReal i m T_star μ = 0`,
5. `‖q_hat - q₀‖ ^ p.toReal` equals the explicit quartic-moment combination of `ODE.lowerNodalU`
   and `ODE.upperNodalU` (recorded in both `p.toReal` and `(p.toReal - 1) * p.toReal.conjExponent`
   exponent forms), and
6. `q_hat - q₀ =ᵐ ODE.optimalNodalProfile p.toReal i m T_star μ` on `[0, 1]`. -/
theorem exists_nodalParams_of_isOptimalNodalPotential
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {T_star c₀ : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hi : 1 ≤ i) (him : i < m) (hTne : T_star ≠ (i : ℝ) / (m : ℝ))
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (hopt : IsOptimalNodalPotential p i m T_star q₀ q_hat) :
    let μ : ℝ := slDirichletEigenvalue q_hat 0 1 m - c₀
    let ε : ℝ := if T_star < (i : ℝ) / (m : ℝ) then -1 else 1
    let α_m : ℝ := lowerNodalTInv p.toReal ε (Real.sqrt μ * T_star / (2 * (i : ℝ)))
    let β_m : ℝ :=
      upperNodalTInv p.toReal ε (Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)))
    μ ∈ nodalSpectralWindow i m T_star ∧
    (T_star < (i : ℝ) / (m : ℝ) → 0 < α_m ∧ β_m ∈ Ioo 0 1) ∧
    ((i : ℝ) / (m : ℝ) < T_star → α_m ∈ Ioo 0 1 ∧ 0 < β_m) ∧
    T_star = 2 * (i : ℝ) * lowerNodalT p.toReal ε α_m / Real.sqrt μ ∧
    1 - T_star = 2 * ((m - i : ℕ) : ℝ) * upperNodalT p.toReal ε β_m / Real.sqrt μ ∧
    (i : ℝ) * lowerNodalV p.toReal ε α_m = ((m - i : ℕ) : ℝ) * upperNodalV p.toReal ε β_m ∧
    nodalMismatchG p.toReal i m T_star μ = 0 ∧
    ‖q_hat - q₀‖ ^ p.toReal =
      2 * (i : ℝ) * (μ * α_m) ^ p.toReal / Real.sqrt μ * lowerNodalU p.toReal ε α_m +
      2 * ((m - i : ℕ) : ℝ) * (μ * β_m) ^ p.toReal / Real.sqrt μ * upperNodalU p.toReal ε β_m ∧
    ‖q_hat - q₀‖ ^ p.toReal =
      2 * (i : ℝ) * (μ * α_m) ^ ((p.toReal - 1) * p.toReal.conjExponent) / Real.sqrt μ *
        lowerNodalU p.toReal ε α_m +
      2 * ((m - i : ℕ) : ℝ) * (μ * β_m) ^ ((p.toReal - 1) * p.toReal.conjExponent) / Real.sqrt μ *
        upperNodalU p.toReal ε β_m ∧
    ((fun x ↦ q_hat x - q₀ x) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      optimalNodalProfile p.toReal i m T_star μ) := by
  intro μ ε α_m β_m
  have hr1 : 1 < p.toReal := toReal_gt_one hp hp_top
  have hT_Ioo : T_star ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_mem_nodalConstraintSet hi him hopt.1
  have hne : slDirichletNode q₀ 0 1 i m ≠ T_star := by
    rw [slDirichletNode_eq_div_of_ae_eq_const hi him hq₀]
    exact Ne.symm hTne
  obtain ⟨c, hc_ne, hdual, _, hinv, hsq_eq, hnorm_eq, -⟩ :=
    exists_nodalLagrangeMultiplier_critical_system hp hp_top hi him hopt hne
  have hsign : (if (0 : ℝ) < c then (1 : ℝ) else -1) = ε :=
    multiplier_sign_of_isOptimalNodalPotential_of_ae_eq_const hp hp_top hi him hTne hq₀ hopt
      hc_ne hdual
  obtain ⟨hμ_pos, h_m, h_tilde_m, _, _, _, _, _, _, hturnL, hturnR, hQL, hQR,
      hlenL, hlenR, heqL, heqR, _, _, hh_eq, hht_eq, hperL, hperR, hεm1, hε1⟩ :=
    exists_halfWave_turningPoints_of_isOptimalNodalPotential hp hp_top hi him hq₀ hopt hTne
      hc_ne hdual
  rw [hsign] at hturnL hturnR hQL hQR hlenL hlenR heqL heqR hperL hperR hεm1 hε1
  set α₀ : ℝ := h_m ^ (2 * p.toReal.conjExponent - 2) / μ
  set β₀ : ℝ := h_tilde_m ^ (2 * p.toReal.conjExponent - 2) / μ
  have hsq_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
  have hi_ne : (i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hmi_ne : ((m - i : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hy₁_eq : Real.sqrt μ * T_star / (2 * (i : ℝ)) = lowerNodalT p.toReal ε α₀ := by
    rw [hperL]
    dsimp only [μ]
    field_simp [hi_ne, hsq_pos.ne']
  have hy₂_eq : Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)) =
      upperNodalT p.toReal ε β₀ := by
    rw [hperR]
    dsimp only [μ]
    field_simp [hmi_ne, hsq_pos.ne']
  have hα_eq : α_m = α₀ := by
    dsimp only [α_m]; rw [hy₁_eq]
    rcases lt_or_gt_of_ne hTne with hlt | hgt
    · have hε_eq : ε = -1 := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      obtain ⟨hα0_pos, _⟩ := hεm1 hε_eq
      rw [hε_eq]
      exact lowerNodalTInv_neg_one_lowerNodalT hr1 (by linarith)
    · have hε_eq : ε = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt
      obtain ⟨hα0_Ioo, _⟩ := hε1 hε_eq
      rw [hε_eq]
      exact lowerNodalTInv_one_lowerNodalT hr1 hα0_Ioo.2
  have hβ_eq : β_m = β₀ := by
    dsimp only [β_m]; rw [hy₂_eq]
    rcases lt_or_gt_of_ne hTne with hlt | hgt
    · have hε_eq : ε = -1 := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      obtain ⟨_, hβ0_Ioo⟩ := hεm1 hε_eq
      rw [hε_eq]
      exact upperNodalTInv_neg_one_upperNodalT hr1 hβ0_Ioo.2
    · have hε_eq : ε = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt
      obtain ⟨_, hβ0_pos⟩ := hε1 hε_eq
      rw [hε_eq]
      exact upperNodalTInv_one_upperNodalT hr1 (by linarith)
  have hμ_win : μ ∈ nodalSpectralWindow i m T_star := by
    rcases lt_or_gt_of_ne hTne with hlt | hgt
    · have hε_eq : ε = -1 := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      obtain ⟨hα0_pos, hβ0_Ioo⟩ := hεm1 hε_eq
      rw [mem_nodalSpectralWindow_iff_of_lt_div hr1 hi him hT_Ioo.1 hlt]
      refine ⟨hμ_pos, ?_, ?_⟩
      · have hα_pos : α_m ∈ Ioi 0 := mem_Ioi.mpr (hα_eq ▸ hα0_pos)
        simpa only [α_m, hε_eq] using hα_pos
      · have hβ_Ioo : β_m ∈ Ioo 0 1 := hβ_eq ▸ hβ0_Ioo
        simpa only [β_m, hε_eq] using hβ_Ioo
    · have hε_eq : ε = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt
      obtain ⟨hα0_Ioo, hβ0_pos⟩ := hε1 hε_eq
      rw [mem_nodalSpectralWindow_iff_of_div_lt hr1 hi him hgt hT_Ioo.2]
      refine ⟨hμ_pos, ?_, ?_⟩
      · have hα_Ioo : α_m ∈ Ioo 0 1 := hα_eq ▸ hα0_Ioo
        simpa only [α_m, hε_eq] using hα_Ioo
      · have hβ_pos : β_m ∈ Ioi 0 := mem_Ioi.mpr (hβ_eq ▸ hβ0_pos)
        simpa only [β_m, hε_eq] using hβ_pos
  have hV_bal : (i : ℝ) * lowerNodalV p.toReal ε α_m =
      ((m - i : ℕ) : ℝ) * upperNodalV p.toReal ε β_m := by
    have hL_sq := integral_sq_halfWave_eq_lowerNodalV hr1 hμ_pos hT_Ioo.1 hturnL hQL
      (by rwa [sub_zero]) heqL
    have hR_sq := integral_sq_halfWave_eq_upperNodalV hr1 hμ_pos hT_Ioo.2 hturnR hQR hlenR heqR
    rw [hL_sq, hR_sq] at hsq_eq
    have hfac_ne : (2 * (μ ^ (p.toReal - 1) / Real.sqrt μ)) ≠ 0 := by
      have : 0 < μ ^ (p.toReal - 1) := Real.rpow_pos_of_pos hμ_pos _
      positivity
    rw [hα_eq, hβ_eq]
    exact mul_left_cancel₀ hfac_ne hsq_eq
  have hG_zero : nodalMismatchG p.toReal i m T_star μ = 0 := by
    rw [nodalMismatchG_apply]
    exact sub_eq_zero.mpr hV_bal
  have hnorm_p : ‖q_hat - q₀‖ ^ p.toReal =
      2 * (i : ℝ) * (μ * α_m) ^ p.toReal / Real.sqrt μ * lowerNodalU p.toReal ε α_m +
      2 * ((m - i : ℕ) : ℝ) * (μ * β_m) ^ p.toReal / Real.sqrt μ * upperNodalU p.toReal ε β_m := by
    have hu_cont := continuousOn_scaledNodalEigenfun hi him q₀ q_hat c
    have hexp_nn : 0 ≤ 2 * p.toReal.conjExponent := by
      have : 1 < p.toReal.conjExponent := (Real.HolderConjugate.conjExponent hr1).symm.lt
      linarith
    have hint_f : ContinuousOn
        (fun x ↦ |scaledNodalEigenfun p i m q₀ q_hat c x| ^ (2 * p.toReal.conjExponent))
        (Icc (0 : ℝ) 1) :=
      hu_cont.abs.rpow_const fun _ _ ↦ Or.inr hexp_nn
    have hintL := (hint_f.mono (Icc_subset_Icc_right hT_Ioo.2.le)).intervalIntegrable_of_Icc
      (μ := volume) hT_Ioo.1.le
    have hintR := (hint_f.mono (Icc_subset_Icc_left hT_Ioo.1.le)).intervalIntegrable_of_Icc
      (μ := volume) hT_Ioo.2.le
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hintL hintR).symm
    rw [hnorm_eq, hsplit,
      integral_rpow_halfWave_eq_lowerNodalU hr1 hμ_pos hT_Ioo.1 hturnL hQL
        (by rwa [sub_zero]) heqL,
      integral_rpow_halfWave_eq_upperNodalU hr1 hμ_pos hT_Ioo.2 hturnR hQR hlenR heqR,
      hα_eq, hβ_eq]
  have hnorm_paper : ‖q_hat - q₀‖ ^ p.toReal =
      2 * (i : ℝ) * (μ * α_m) ^ ((p.toReal - 1) * p.toReal.conjExponent) / Real.sqrt μ *
        lowerNodalU p.toReal ε α_m +
      2 * ((m - i : ℕ) : ℝ) * (μ * β_m) ^ ((p.toReal - 1) * p.toReal.conjExponent) / Real.sqrt μ *
        upperNodalU p.toReal ε β_m := by
    rwa [sub_one_mul_conj hr1]
  have hprof : (fun x ↦ q_hat x - q₀ x) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      optimalNodalProfile p.toReal i m T_star μ :=
    ae_eq_optimalNodalProfile_of_halfWave hsign hinv
      (by change h_m = (μ * α_m) ^ ((p.toReal - 1) / 2); rw [hα_eq]; exact hh_eq)
      (by change h_tilde_m = (μ * β_m) ^ ((p.toReal - 1) / 2); rw [hβ_eq]; exact hht_eq)
      heqL heqR
  refine ⟨hμ_win, fun hlt ↦ ?_, fun hgt ↦ ?_, hα_eq ▸ hperL, hβ_eq ▸ hperR, hV_bal, hG_zero,
    hnorm_p, hnorm_paper, hprof⟩
  · have hε_eq : ε = -1 := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    rw [hα_eq, hβ_eq]
    exact hεm1 hε_eq
  · have hε_eq : ε = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt
    rw [hα_eq, hβ_eq]
    exact hε1 hε_eq

/-- Explicit `L^p` norm formula `‖q_hat - q₀‖ = { ... } ^ (1 / p.toReal)` for an optimal nodal
potential `q_hat` with `1 < p < ∞`, `1 ≤ i < m`, `T_star ≠ i / m`, and `q₀ =ᵐ c₀`, expressed
directly in terms of the shifted eigenvalue `μ = λ_m(q_hat) - c₀`. -/
theorem norm_sub_eq_of_isOptimalNodalPotential
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {T_star c₀ : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hi : 1 ≤ i) (him : i < m) (hTne : T_star ≠ (i : ℝ) / (m : ℝ))
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (hopt : IsOptimalNodalPotential p i m T_star q₀ q_hat) :
    let μ : ℝ := slDirichletEigenvalue q_hat 0 1 m - c₀
    let ε : ℝ := if T_star < (i : ℝ) / (m : ℝ) then -1 else 1
    let α_m : ℝ := lowerNodalTInv p.toReal ε (Real.sqrt μ * T_star / (2 * (i : ℝ)))
    let β_m : ℝ :=
      upperNodalTInv p.toReal ε (Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)))
    ‖q_hat - q₀‖ =
      (2 * (i : ℝ) * (μ * α_m) ^ ((p.toReal - 1) * p.toReal.conjExponent) / Real.sqrt μ *
          lowerNodalU p.toReal ε α_m +
        2 * ((m - i : ℕ) : ℝ) * (μ * β_m) ^ ((p.toReal - 1) * p.toReal.conjExponent) /
          Real.sqrt μ * upperNodalU p.toReal ε β_m) ^ (1 / p.toReal) := by
  have hr_pos : 0 < p.toReal := zero_lt_one.trans (toReal_gt_one hp hp_top)
  have hqno :=
    (exists_nodalParams_of_isOptimalNodalPotential hp hp_top hi him hTne hq₀ hopt).2.2.2.2.2.2.2.2.1
  dsimp only at hqno ⊢
  rw [← hqno, one_div, Real.rpow_rpow_inv (norm_nonneg _) hr_pos.ne']

/-- Explicit almost-everywhere potential reconstruction `q_hat - q₀ =ᵐ ODE.optimalNodalProfile`
from `ODE.exists_nodalParams_of_isOptimalNodalPotential`. -/
theorem ae_eq_optimalNodalProfile_of_isOptimalNodalPotential
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {T_star c₀ : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hi : 1 ≤ i) (him : i < m) (hTne : T_star ≠ (i : ℝ) / (m : ℝ))
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (hopt : IsOptimalNodalPotential p i m T_star q₀ q_hat) :
    (fun x ↦ q_hat x - q₀ x) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      optimalNodalProfile p.toReal i m T_star (slDirichletEigenvalue q_hat 0 1 m - c₀) :=
  (exists_nodalParams_of_isOptimalNodalPotential hp hp_top hi him hTne hq₀ hopt).2.2.2.2.2.2.2.2.2

/-- **Eigenvalue-determines-potential theorem**: For `1 < p < ∞`, `1 ≤ i < m`, `T_* ≠ i / m`, and
`q₀ =ᵐ c₀`, any two optimal nodal potentials `q₁, q₂` with the same `m`-th Dirichlet eigenvalue are
equal in `Lp ℝ p (volume.restrict (Icc 0 1))`. -/
theorem eq_of_isOptimalNodalPotential_of_eigenvalue_eq
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {i m : ℕ} {T_star c₀ : ℝ}
    {q₀ q₁ q₂ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hi : 1 ≤ i) (him : i < m) (hTne : T_star ≠ (i : ℝ) / (m : ℝ))
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (h₁ : IsOptimalNodalPotential p i m T_star q₀ q₁)
    (h₂ : IsOptimalNodalPotential p i m T_star q₀ q₂)
    (hlam : slDirichletEigenvalue q₁ 0 1 m = slDirichletEigenvalue q₂ 0 1 m) :
    q₁ = q₂ := by
  have hp₁ := ae_eq_optimalNodalProfile_of_isOptimalNodalPotential hp hp_top hi him hTne hq₀ h₁
  have hp₂ := ae_eq_optimalNodalProfile_of_isOptimalNodalPotential hp hp_top hi him hTne hq₀ h₂
  rw [hlam] at hp₁
  have hae : (q₁ : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (q₂ : ℝ → ℝ) := by
    filter_upwards [hp₁.trans hp₂.symm] with x hx
    linarith
  exact Lp.ext hae

end ThreeParameterReduction

/-! ### 4. Section 5 — Monotonicity of `G` and Uniqueness of `λ_m` and `q_hat` (`3 / 2 ≤ p`) -/

section Uniqueness

private lemma hasDerivAt_scaledV_comp_inv_of_pos_general {p L μ : ℝ}
    (hp : 3 / 2 ≤ p) (hL : 0 < L) (hμ : 0 < μ)
    (hσ : 0 < halfWaveMomentInv p (Real.sqrt μ * L / 2)) :
    ∃ d < 0,
      HasDerivAt (fun x : ℝ ↦ halfWaveScaledV p (halfWaveMomentInv p (Real.sqrt x * L / 2)))
        d μ := by
  have hp1 : 1 < p := by linarith
  let y : ℝ := Real.sqrt μ * L / 2
  let σ : ℝ := halfWaveMomentInv p y
  have hy : 0 < y := by positivity
  have hσ_gt : -1 < σ := halfWaveMomentInv_mem_Ioi hp1 hy
  have hy_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt x * L / 2)
      (1 / (2 * Real.sqrt μ) * L / 2) μ :=
    (((Real.hasDerivAt_sqrt hμ.ne').mul_const L).div_const 2)
  have hinv_deriv : HasDerivAt (halfWaveMomentInv p) ((deriv (halfWaveMoment 0 p) σ)⁻¹) y :=
    hasDerivAt_halfWaveMomentInv hp1 hy
  have hV_deriv : HasDerivAt (halfWaveScaledV p) (deriv (halfWaveScaledV p) σ) σ :=
    (hasDerivAt_halfWaveScaledV_of_pos hp1 hσ).differentiableAt.hasDerivAt
  have hcomp := hV_deriv.comp μ (hinv_deriv.comp μ hy_deriv)
  have hdV : 0 < deriv (halfWaveScaledV p) σ :=
    deriv_halfWaveScaledV_pos_of_three_halves_le hp hσ
  have hdinv : (deriv (halfWaveMoment 0 p) σ)⁻¹ < 0 :=
    inv_neg''.mpr (deriv_halfWaveMoment_neg 0 hp1 hσ_gt)
  have hdy : 0 < 1 / (2 * Real.sqrt μ) * L / 2 := by positivity
  refine ⟨deriv (halfWaveScaledV p) σ * ((deriv (halfWaveMoment 0 p) σ)⁻¹ *
    (1 / (2 * Real.sqrt μ) * L / 2)), ?_, hcomp⟩
  exact mul_neg_of_pos_of_neg hdV (mul_neg_of_neg_of_pos hdinv hdy)

private lemma hasDerivAt_scaledV_comp_inv_of_neg_general {p L μ : ℝ}
    (hp : 1 < p) (hL : 0 < L) (hμ : 0 < μ)
    (hσ : halfWaveMomentInv p (Real.sqrt μ * L / 2) < 0) :
    ∃ d > 0,
      HasDerivAt (fun x : ℝ ↦ halfWaveScaledV p (halfWaveMomentInv p (Real.sqrt x * L / 2)))
        d μ := by
  let y : ℝ := Real.sqrt μ * L / 2
  let σ : ℝ := halfWaveMomentInv p y
  have hy : 0 < y := by positivity
  have hσ_gt : -1 < σ := halfWaveMomentInv_mem_Ioi hp hy
  have hy_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt x * L / 2)
      (1 / (2 * Real.sqrt μ) * L / 2) μ :=
    (((Real.hasDerivAt_sqrt hμ.ne').mul_const L).div_const 2)
  have hinv_deriv : HasDerivAt (halfWaveMomentInv p) ((deriv (halfWaveMoment 0 p) σ)⁻¹) y :=
    hasDerivAt_halfWaveMomentInv hp hy
  have hV_deriv : HasDerivAt (halfWaveScaledV p) (deriv (halfWaveScaledV p) σ) σ :=
    (hasDerivAt_halfWaveScaledV_of_neg hp ⟨hσ_gt, hσ⟩).differentiableAt.hasDerivAt
  have hcomp := hV_deriv.comp μ (hinv_deriv.comp μ hy_deriv)
  have hdV : deriv (halfWaveScaledV p) σ < 0 :=
    deriv_halfWaveScaledV_neg_of_neg hp ⟨hσ_gt, hσ⟩
  have hdinv : (deriv (halfWaveMoment 0 p) σ)⁻¹ < 0 :=
    inv_neg''.mpr (deriv_halfWaveMoment_neg 0 hp hσ_gt)
  have hdy : 0 < 1 / (2 * Real.sqrt μ) * L / 2 := by positivity
  refine ⟨deriv (halfWaveScaledV p) σ * ((deriv (halfWaveMoment 0 p) σ)⁻¹ *
    (1 / (2 * Real.sqrt μ) * L / 2)), ?_, hcomp⟩
  exact mul_pos_of_neg_of_neg hdV (mul_neg_of_neg_of_pos hdinv hdy)

private lemma hasDerivAt_nodalMismatchG_neg_of_lt_div {p : ℝ} {i m : ℕ} {T_star μ : ℝ}
    (hp : 3 / 2 ≤ p) (hi : 1 ≤ i) (him : i < m)
    (hT₀ : 0 < T_star) (hTim : T_star < (i : ℝ) / (m : ℝ))
    (hμ : μ ∈ nodalSpectralWindow i m T_star) :
    ∃ d < 0, HasDerivAt (nodalMismatchG p i m T_star) d μ := by
  have hp1 : 1 < p := by linarith
  have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmi_pos : 0 < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT₁ : T_star < 1 := hTim.trans ((div_lt_one hm_pos).mpr (Nat.cast_lt.mpr him))
  have h1T : 0 < 1 - T_star := sub_pos.mpr hT₁
  obtain ⟨hμ_pos, hlo, hhi⟩ :=
    (mem_nodalSpectralWindow_iff_of_lt_div (p := p) hp1 hi him hT₀ hTim).mp hμ
  have hL₁_eq : ∀ x : ℝ, Real.sqrt x * (T_star / (i : ℝ)) / 2 =
      Real.sqrt x * T_star / (2 * (i : ℝ)) := fun x ↦ by ring
  have hL₂_eq : ∀ x : ℝ, Real.sqrt x * ((1 - T_star) / ((m - i : ℕ) : ℝ)) / 2 =
      Real.sqrt x * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)) := fun x ↦ by ring
  have hσ₁ : 0 < halfWaveMomentInv p (Real.sqrt μ * (T_star / (i : ℝ)) / 2) := by
    rw [hL₁_eq]
    simpa [lowerNodalTInv_apply] using mem_Ioi.mp hlo
  have hσ₂ : halfWaveMomentInv p (Real.sqrt μ * ((1 - T_star) / ((m - i : ℕ) : ℝ)) / 2) < 0 := by
    rw [hL₂_eq]
    have hneg : 0 < -halfWaveMomentInv p
        (Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ))) := by
      simpa [upperNodalTInv_apply] using hhi.1
    linarith
  obtain ⟨d₁, hd₁_neg, hd₁⟩ :=
    hasDerivAt_scaledV_comp_inv_of_pos_general hp (div_pos hT₀ hi_pos) hμ_pos hσ₁
  obtain ⟨d₂, hd₂_pos, hd₂⟩ :=
    hasDerivAt_scaledV_comp_inv_of_neg_general hp1 (div_pos h1T hmi_pos) hμ_pos hσ₂
  have hopen : IsOpen (nodalSpectralWindow i m T_star) := by
    rw [nodalSpectralWindow_def]; exact isOpen_Ioo
  have hev : nodalMismatchG p i m T_star =ᶠ[𝓝 μ]
      fun x : ℝ ↦
        (i : ℝ) * halfWaveScaledV p (halfWaveMomentInv p (Real.sqrt x * (T_star / (i : ℝ)) / 2)) -
        ((m - i : ℕ) : ℝ) * halfWaveScaledV p
          (halfWaveMomentInv p (Real.sqrt x * ((1 - T_star) / ((m - i : ℕ) : ℝ)) / 2)) := by
    filter_upwards [hopen.mem_nhds hμ] with x hx
    rw [nodalMismatchG_eq_halfWaveScaledV hp1 hi him ⟨hT₀, hT₁⟩ hx, hL₁_eq, hL₂_eq]
  refine ⟨(i : ℝ) * d₁ - ((m - i : ℕ) : ℝ) * d₂,
    sub_neg.mpr ((mul_neg_of_pos_of_neg hi_pos hd₁_neg).trans (mul_pos hmi_pos hd₂_pos)),
    ((hd₁.const_mul (i : ℝ)).sub (hd₂.const_mul ((m - i : ℕ) : ℝ))).congr_of_eventuallyEq hev⟩

private lemma hasDerivAt_nodalMismatchG_pos_of_div_lt {p : ℝ} {i m : ℕ} {T_star μ : ℝ}
    (hp : 3 / 2 ≤ p) (hi : 1 ≤ i) (him : i < m)
    (hTim : (i : ℝ) / (m : ℝ) < T_star) (hT₁ : T_star < 1)
    (hμ : μ ∈ nodalSpectralWindow i m T_star) :
    ∃ d > 0, HasDerivAt (nodalMismatchG p i m T_star) d μ := by
  have hp1 : 1 < p := by linarith
  have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmi_pos : 0 < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT₀ : 0 < T_star := (div_pos hi_pos hm_pos).trans hTim
  have h1T : 0 < 1 - T_star := sub_pos.mpr hT₁
  obtain ⟨hμ_pos, hlo, hhi⟩ :=
    (mem_nodalSpectralWindow_iff_of_div_lt (p := p) hp1 hi him hTim hT₁).mp hμ
  have hL₁_eq : ∀ x : ℝ, Real.sqrt x * (T_star / (i : ℝ)) / 2 =
      Real.sqrt x * T_star / (2 * (i : ℝ)) := fun x ↦ by ring
  have hL₂_eq : ∀ x : ℝ, Real.sqrt x * ((1 - T_star) / ((m - i : ℕ) : ℝ)) / 2 =
      Real.sqrt x * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)) := fun x ↦ by ring
  have hσ₁ : halfWaveMomentInv p (Real.sqrt μ * (T_star / (i : ℝ)) / 2) < 0 := by
    rw [hL₁_eq]
    have hneg : 0 < -halfWaveMomentInv p (Real.sqrt μ * T_star / (2 * (i : ℝ))) := by
      simpa [lowerNodalTInv_apply] using hlo.1
    linarith
  have hσ₂ : 0 < halfWaveMomentInv p (Real.sqrt μ * ((1 - T_star) / ((m - i : ℕ) : ℝ)) / 2) := by
    rw [hL₂_eq]
    simpa [upperNodalTInv_apply] using mem_Ioi.mp hhi
  obtain ⟨d₁, hd₁_pos, hd₁⟩ :=
    hasDerivAt_scaledV_comp_inv_of_neg_general hp1 (div_pos hT₀ hi_pos) hμ_pos hσ₁
  obtain ⟨d₂, hd₂_neg, hd₂⟩ :=
    hasDerivAt_scaledV_comp_inv_of_pos_general hp (div_pos h1T hmi_pos) hμ_pos hσ₂
  have hopen : IsOpen (nodalSpectralWindow i m T_star) := by
    rw [nodalSpectralWindow_def]; exact isOpen_Ioo
  have hev : nodalMismatchG p i m T_star =ᶠ[𝓝 μ]
      fun x : ℝ ↦
        (i : ℝ) * halfWaveScaledV p (halfWaveMomentInv p (Real.sqrt x * (T_star / (i : ℝ)) / 2)) -
        ((m - i : ℕ) : ℝ) * halfWaveScaledV p
          (halfWaveMomentInv p (Real.sqrt x * ((1 - T_star) / ((m - i : ℕ) : ℝ)) / 2)) := by
    filter_upwards [hopen.mem_nhds hμ] with x hx
    rw [nodalMismatchG_eq_halfWaveScaledV hp1 hi him ⟨hT₀, hT₁⟩ hx, hL₁_eq, hL₂_eq]
  refine ⟨(i : ℝ) * d₁ - ((m - i : ℕ) : ℝ) * d₂,
    sub_pos.mpr ((mul_neg_of_pos_of_neg hmi_pos hd₂_neg).trans (mul_pos hi_pos hd₁_pos)),
    ((hd₁.const_mul (i : ℝ)).sub (hd₂.const_mul ((m - i : ℕ) : ℝ))).congr_of_eventuallyEq hev⟩

/-- Negative derivative of `ODE.nodalMismatchG` below the free node: for `3 / 2 ≤ p`, `1 ≤ i < m`,
`0 < T_star < i / m`, and `μ ∈ ODE.nodalSpectralWindow i m T_star`,
`deriv (ODE.nodalMismatchG p i m T_star) μ < 0`. -/
theorem deriv_nodalMismatchG_neg_of_lt_div {p : ℝ} {i m : ℕ} {T_star μ : ℝ}
    (hp : 3 / 2 ≤ p) (hi : 1 ≤ i) (him : i < m)
    (hT₀ : 0 < T_star) (hTim : T_star < (i : ℝ) / (m : ℝ))
    (hμ : μ ∈ nodalSpectralWindow i m T_star) :
    deriv (nodalMismatchG p i m T_star) μ < 0 := by
  obtain ⟨d, hd_neg, hd⟩ := hasDerivAt_nodalMismatchG_neg_of_lt_div hp hi him hT₀ hTim hμ
  rwa [hd.deriv]

/-- Strict antitonicity of `ODE.nodalMismatchG` below the free node: for `3 / 2 ≤ p`, `1 ≤ i < m`,
and `0 < T_star < i / m`, `ODE.nodalMismatchG p i m T_star` is strictly decreasing on
`ODE.nodalSpectralWindow i m T_star`. -/
theorem strictAntiOn_nodalMismatchG_of_lt_div {p : ℝ} {i m : ℕ} {T_star : ℝ}
    (hp : 3 / 2 ≤ p) (hi : 1 ≤ i) (him : i < m)
    (hT₀ : 0 < T_star) (hTim : T_star < (i : ℝ) / (m : ℝ)) :
    StrictAntiOn (nodalMismatchG p i m T_star) (nodalSpectralWindow i m T_star) := by
  have hconv : Convex ℝ (nodalSpectralWindow i m T_star) := by
    rw [nodalSpectralWindow_def]; exact convex_Ioo _ _
  have hcont : ContinuousOn (nodalMismatchG p i m T_star) (nodalSpectralWindow i m T_star) :=
    fun μ hμ ↦
      (hasDerivAt_nodalMismatchG_neg_of_lt_div
        hp hi him hT₀ hTim hμ).choose_spec.2.continuousAt.continuousWithinAt
  have hint : interior (nodalSpectralWindow i m T_star) = nodalSpectralWindow i m T_star := by
    rw [nodalSpectralWindow_def, interior_Ioo]
  refine strictAntiOn_of_deriv_neg hconv hcont fun μ hμ ↦ ?_
  rw [hint] at hμ
  exact deriv_nodalMismatchG_neg_of_lt_div hp hi him hT₀ hTim hμ

/-- Positive derivative of `ODE.nodalMismatchG` above the free node: for `3 / 2 ≤ p`, `1 ≤ i < m`,
`i / m < T_star < 1`, and `μ ∈ ODE.nodalSpectralWindow i m T_star`,
`0 < deriv (ODE.nodalMismatchG p i m T_star) μ`. -/
theorem deriv_nodalMismatchG_pos_of_div_lt {p : ℝ} {i m : ℕ} {T_star μ : ℝ}
    (hp : 3 / 2 ≤ p) (hi : 1 ≤ i) (him : i < m)
    (hTim : (i : ℝ) / (m : ℝ) < T_star) (hT₁ : T_star < 1)
    (hμ : μ ∈ nodalSpectralWindow i m T_star) :
    0 < deriv (nodalMismatchG p i m T_star) μ := by
  obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_nodalMismatchG_pos_of_div_lt hp hi him hTim hT₁ hμ
  rwa [hd.deriv]

/-- Strict monotonicity of `ODE.nodalMismatchG` above the free node: for `3 / 2 ≤ p`, `1 ≤ i < m`,
and `i / m < T_star < 1`, `ODE.nodalMismatchG p i m T_star` is strictly increasing on
`ODE.nodalSpectralWindow i m T_star`. -/
theorem strictMonoOn_nodalMismatchG_of_div_lt {p : ℝ} {i m : ℕ} {T_star : ℝ}
    (hp : 3 / 2 ≤ p) (hi : 1 ≤ i) (him : i < m)
    (hTim : (i : ℝ) / (m : ℝ) < T_star) (hT₁ : T_star < 1) :
    StrictMonoOn (nodalMismatchG p i m T_star) (nodalSpectralWindow i m T_star) := by
  have hconv : Convex ℝ (nodalSpectralWindow i m T_star) := by
    rw [nodalSpectralWindow_def]; exact convex_Ioo _ _
  have hcont : ContinuousOn (nodalMismatchG p i m T_star) (nodalSpectralWindow i m T_star) :=
    fun μ hμ ↦
      (hasDerivAt_nodalMismatchG_pos_of_div_lt
        hp hi him hTim hT₁ hμ).choose_spec.2.continuousAt.continuousWithinAt
  have hint : interior (nodalSpectralWindow i m T_star) = nodalSpectralWindow i m T_star := by
    rw [nodalSpectralWindow_def, interior_Ioo]
  refine strictMonoOn_of_deriv_pos hconv hcont fun μ hμ ↦ ?_
  rw [hint] at hμ
  exact deriv_nodalMismatchG_pos_of_div_lt hp hi him hTim hT₁ hμ

/-- Injectivity of `ODE.nodalMismatchG`: for `3 / 2 ≤ p`, `1 ≤ i < m`, and
`T_star ∈ Ioo 0 1` with `T_star ≠ i / m`, `ODE.nodalMismatchG p i m T_star` is injective on
`ODE.nodalSpectralWindow i m T_star`. -/
theorem injOn_nodalMismatchG {p : ℝ} {i m : ℕ} {T_star : ℝ}
    (hp : 3 / 2 ≤ p) (hi : 1 ≤ i) (him : i < m)
    (hT : T_star ∈ Ioo (0 : ℝ) 1) (hne : T_star ≠ (i : ℝ) / (m : ℝ)) :
    InjOn (nodalMismatchG p i m T_star) (nodalSpectralWindow i m T_star) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (strictAntiOn_nodalMismatchG_of_lt_div hp hi him hT.1 hlt).injOn
  · exact (strictMonoOn_nodalMismatchG_of_div_lt hp hi him hgt hT.2).injOn

/-- Unique spectral root of `ODE.nodalMismatchG`: for `3 / 2 ≤ p`, `1 ≤ i < m`, and
`T_star ∈ Ioo 0 1` with `T_star ≠ i / m`, there exists a unique
`μ ∈ ODE.nodalSpectralWindow i m T_star` solving `ODE.nodalMismatchG p i m T_star μ = 0`. -/
theorem existsUnique_nodalMismatchG_eq_zero {p : ℝ} {i m : ℕ} {T_star : ℝ}
    (hp : 3 / 2 ≤ p) (hi : 1 ≤ i) (him : i < m)
    (hT : T_star ∈ Ioo (0 : ℝ) 1) (hne : T_star ≠ (i : ℝ) / (m : ℝ)) :
    ∃! μ : ℝ, μ ∈ nodalSpectralWindow i m T_star ∧ nodalMismatchG p i m T_star μ = 0 := by
  let p_e : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := by linarith
  have hp1_e : (1 : ℝ≥0∞) < p_e := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff hp_pos |>.mpr (by linarith)
  have hp_top : p_e ≠ ∞ := ENNReal.ofReal_ne_top
  have : Fact (1 ≤ p_e) := ⟨hp1_e.le⟩
  have hp_toReal : p_e.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  obtain ⟨q_hat, hopt⟩ :=
    exists_isOptimalNodalPotential (p := p_e) hp1_e hp_top hi him hT 0
  have hq0_zero : ((0 : Lp ℝ p_e (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℝ) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := Lp.coeFn_zero ℝ p_e _
  have hparams := exists_nodalParams_of_isOptimalNodalPotential hp1_e hp_top hi him hne
    hq0_zero hopt
  have hμ_win : slDirichletEigenvalue q_hat 0 1 m ∈ nodalSpectralWindow i m T_star := by
    simpa only [sub_zero] using hparams.1
  have hμ_root : nodalMismatchG p i m T_star (slDirichletEigenvalue q_hat 0 1 m) = 0 := by
    simpa only [sub_zero, hp_toReal] using hparams.2.2.2.2.2.2.1
  refine ⟨slDirichletEigenvalue q_hat 0 1 m, ⟨hμ_win, hμ_root⟩, fun μ' ⟨hμ'_win, hμ'_root⟩ ↦ ?_⟩
  exact injOn_nodalMismatchG hp hi him hT hne hμ'_win hμ_win (hμ'_root.trans hμ_root.symm)

private lemma one_lt_of_three_halves_le_toReal {p : ℝ≥0∞}
    (hp : 3 / 2 ≤ p.toReal) (hp_top : p ≠ ∞) : 1 < p := by
  have hp_pos : 0 < p.toReal := by linarith
  rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff hp_pos |>.mpr (by linarith)

/-- **Uniqueness of optimal nodal potentials (`3 / 2 ≤ p < ∞`)**: for `3 / 2 ≤ p.toReal`,
`p ≠ ∞`, `1 ≤ i < m`, an almost-everywhere constant target `q₀ =ᵐ c₀`, and any real `T_star`, any
two optimal nodal potentials `q₁, q₂` are equal in `Lp ℝ p (volume.restrict (Icc 0 1))`. -/
theorem unique_isOptimalNodalPotential_of_ae_eq_const
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3 / 2 ≤ p.toReal) (hp_top : p ≠ ∞) {i m : ℕ}
    {T_star c₀ : ℝ} {q₀ q₁ q₂ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hi : 1 ≤ i) (him : i < m)
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀)
    (h₁ : IsOptimalNodalPotential p i m T_star q₀ q₁)
    (h₂ : IsOptimalNodalPotential p i m T_star q₀ q₂) :
    q₁ = q₂ := by
  by_cases hT : T_star = (i : ℝ) / (m : ℝ)
  · subst hT
    rw [(isOptimalNodalPotential_div_iff_eq_of_ae_eq_const hi him hq₀).mp h₁,
      (isOptimalNodalPotential_div_iff_eq_of_ae_eq_const hi him hq₀).mp h₂]
  · have hp1 : 1 < p := one_lt_of_three_halves_le_toReal hp hp_top
    have hT_Ioo : T_star ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_mem_nodalConstraintSet hi him h₁.1
    have hp₁ := exists_nodalParams_of_isOptimalNodalPotential hp1 hp_top hi him hT hq₀ h₁
    have hp₂ := exists_nodalParams_of_isOptimalNodalPotential hp1 hp_top hi him hT hq₀ h₂
    have hμ_eq : slDirichletEigenvalue q₁ 0 1 m - c₀ = slDirichletEigenvalue q₂ 0 1 m - c₀ :=
      injOn_nodalMismatchG hp hi him hT_Ioo hT hp₁.1 hp₂.1
        (hp₁.2.2.2.2.2.2.1.trans hp₂.2.2.2.2.2.2.1.symm)
    exact eq_of_isOptimalNodalPotential_of_eigenvalue_eq hp1 hp_top hi him hT hq₀ h₁ h₂
      (by linarith)

/-- **Existence and uniqueness of optimal nodal potentials (`3 / 2 ≤ p < ∞`)**: for
`3 / 2 ≤ p.toReal`, `p ≠ ∞`, `1 ≤ i < m`, `T_star ∈ Ioo 0 1`, and an almost-everywhere constant
target `q₀ =ᵐ c₀`, there exists a unique optimal nodal potential
`q_hat ∈ Lp ℝ p (volume.restrict (Icc 0 1))`. -/
theorem existsUnique_isOptimalNodalPotential_of_ae_eq_const
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3 / 2 ≤ p.toReal) (hp_top : p ≠ ∞) {i m : ℕ}
    {T_star c₀ : ℝ} {q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hi : 1 ≤ i) (him : i < m) (hT : T_star ∈ Ioo (0 : ℝ) 1)
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀) :
    ∃! q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)),
      IsOptimalNodalPotential p i m T_star q₀ q_hat := by
  have hp1 : 1 < p := one_lt_of_three_halves_le_toReal hp hp_top
  obtain ⟨q_hat, hopt⟩ := exists_isOptimalNodalPotential hp1 hp_top hi him hT q₀
  exact ⟨q_hat, hopt, fun _ h' ↦
    unique_isOptimalNodalPotential_of_ae_eq_const hp hp_top hi him hq₀ h' hopt⟩

/-- Specialization of `ODE.existsUnique_isOptimalNodalPotential_of_ae_eq_const` to
`Lp.const p _ c₀` (`3 / 2 ≤ p.toReal`, `p ≠ ∞`). -/
theorem existsUnique_isOptimalNodalPotential_const_lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3 / 2 ≤ p.toReal) (hp_top : p ≠ ∞) {i m : ℕ}
    {T_star : ℝ} (hi : 1 ≤ i) (him : i < m) (hT : T_star ∈ Ioo (0 : ℝ) 1) (c₀ : ℝ) :
    ∃! q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)),
      IsOptimalNodalPotential p i m T_star
        (Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) c₀) q_hat :=
  existsUnique_isOptimalNodalPotential_of_ae_eq_const hp hp_top hi him hT (Lp.coeFn_const p _ c₀)

/-- Zero-target specialization of `ODE.existsUnique_isOptimalNodalPotential_of_ae_eq_const`
(`3 / 2 ≤ p.toReal`, `p ≠ ∞`). -/
theorem existsUnique_isOptimalNodalPotential_zero
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3 / 2 ≤ p.toReal) (hp_top : p ≠ ∞) {i m : ℕ}
    {T_star : ℝ} (hi : 1 ≤ i) (him : i < m) (hT : T_star ∈ Ioo (0 : ℝ) 1) :
    ∃! q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)),
      IsOptimalNodalPotential p i m T_star 0 q_hat :=
  existsUnique_isOptimalNodalPotential_of_ae_eq_const hp hp_top hi him hT (Lp.coeFn_zero ℝ p _)

end Uniqueness

/-! ### 5. Domain-Authentic `[Nontrivial]` Uniqueness Witness -/

section Witness

/-- Concrete `[Nontrivial]` uniqueness witness on `Lp ℝ 2 (volume.restrict (Icc 0 1))`: at
`p = 2, i = 1, m = 2, T_* = 1 / 4, q₀ = 0`, `4 * π²` lies in `ODE.nodalSpectralWindow 1 2 (1 / 4)`,
and there is a unique optimal nodal potential `q_hat`, which satisfies `q_hat ≠ 0`,
`λ₂(q_hat) ∈ ODE.nodalSpectralWindow 1 2 (1 / 4)`, `ODE.nodalMismatchG 2 1 2 (1 / 4) λ₂ = 0`,
and admits a strictly negative Lagrange multiplier `c < 0`. -/
theorem existsUnique_isOptimalNodalPotential_two_one_two_quarter_zero_witness :
    Nontrivial (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) ∧
    4 * Real.pi ^ 2 ∈ nodalSpectralWindow 1 2 (1 / 4) ∧
    (∃! q_hat : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)),
      IsOptimalNodalPotential 2 1 2 (1 / 4) 0 q_hat) ∧
    (∃ q_hat : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)),
      IsOptimalNodalPotential 2 1 2 (1 / 4) 0 q_hat ∧
      q_hat ≠ 0 ∧
      slDirichletEigenvalue q_hat 0 1 2 ∈ nodalSpectralWindow 1 2 (1 / 4) ∧
      nodalMismatchG 2 1 2 (1 / 4) (slDirichletEigenvalue q_hat 0 1 2) = 0 ∧
      ∃ c : ℝ, c < 0 ∧
        (fun x ↦ ‖q_hat - (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))‖ ^
            (1 - (2 : ℝ≥0∞).toReal) *
            Real.lpDualPower (2 : ℝ≥0∞).toReal
              (q_hat x - ((0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℝ) x))
          =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ c * slNodeGradKernel q_hat 0 1 1 2 x) := by
  have hp : (3 / 2 : ℝ) ≤ (2 : ℝ≥0∞).toReal := by norm_num
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hT : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hTim : (1 / 4 : ℝ) < ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
  have hwin4 : 4 * Real.pi ^ 2 ∈ nodalSpectralWindow 1 2 (1 / 4) := by
    rw [nodalSpectralWindow_eq_Ioo_of_lt_div le_rfl one_lt_two (by norm_num) hTim, mem_Ioo]
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    norm_num
    constructor <;> nlinarith
  obtain ⟨q_hat, hopt, huniq⟩ :=
    existsUnique_isOptimalNodalPotential_zero (p := 2) hp hp_top le_rfl one_lt_two hT
  have hne : slDirichletNode (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) 0 1 1 2 ≠ 1 / 4 := by
    rw [slDirichletNode_zero_lp 2 le_rfl one_lt_two]; norm_num
  have hq_ne : q_hat ≠ 0 := hopt.ne_of_node_ne hne
  have hq0_zero : ((0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℝ) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := Lp.coeFn_zero ℝ 2 _
  have hparams := exists_nodalParams_of_isOptimalNodalPotential hp1 hp_top le_rfl one_lt_two
    hTim.ne hq0_zero hopt
  obtain ⟨c, hc_ne, hdual, -⟩ :=
    exists_nodalLagrangeMultiplier_critical_system hp1 hp_top le_rfl one_lt_two hopt hne
  have hc_neg : c < 0 :=
    multiplier_neg_of_isOptimalNodalPotential_of_lt_div hp1 hp_top le_rfl one_lt_two hTim
      hq0_zero hopt hc_ne hdual
  refine ⟨MeasureTheory.Lp.nontrivial_lp_two_Icc_zero_one, hwin4, ⟨q_hat, hopt, huniq⟩, q_hat,
    hopt, hq_ne, ?_, ?_, c, hc_neg, hdual⟩
  · simpa only [sub_zero] using hparams.1
  · simpa only [sub_zero, ENNReal.toReal_ofNat] using hparams.2.2.2.2.2.2.1

end Witness

end Papers.«arxiv_2505_19129»
