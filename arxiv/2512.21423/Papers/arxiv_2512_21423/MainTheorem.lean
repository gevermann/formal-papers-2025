module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabir Narayanan, Abigail Perryman, A. Shadi
   Tahvildar-Zadeh, "Asymptotic Momentum of Dirac Particles in One Space Dimension",
   arXiv:2512.21423 (v2), https://arxiv.org/abs/2512.21423v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21423.Defs
public import Papers.arxiv_2512_21423.SinglePacketAsymptotics
public import Papers.arxiv_2512_21423.TrajectoryStability

import Papers.arxiv_2512_21423.Barriers
import Papers.arxiv_2512_21423.BlochAndPackets
import Papers.arxiv_2512_21423.DiracCauchy
import Papers.arxiv_2512_21423.StationaryPhase
import Papers.arxiv_2512_21423.Trajectories
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Main Asymptotic Momentum, Energy, and Trajectory Theorems (§2.4 & §3)

Macroscopic Theorem 2.1 (`\label{thm:main}`, §3.3) formalization for `arXiv:2512.21423v2` under
standard Lean axioms:
1. `TwoPacketTrajectoryAsymptoticsComplex` & `TwoPacketTrajectoryAsymptotics`: generalized complex
   and chiral-basis two-packet asymptotic splitting predicates along Bohmian trajectories on
   `[0, T]` and `[T_star, T]`.
2. `thm_main_two_packet`: quantitative two-packet splitting Theorem 2.1 for
   arbitrary normalized complex initial amplitudes `(aMinus, aPlus)` with `‖aMinus‖ ^ 2 +
   ‖aPlus‖ ^ 2 = 1` and nonvanishing positive- and negative-energy eigenspinor projections
   `eigenAmpMinus aMinus aPlus p₀ ≠ 0`, `eigenAmpPlus aMinus aPlus p₀ ≠ 0`.
3. `thm_main`: unconditional Theorem 2.1 for all normalized `(aMinus, aPlus)` with `‖aMinus‖ ^ 2 +
   ‖aPlus‖ ^ 2 = 1`, unifying two-packet splitting (`thm_main_two_packet`) with both degenerate
   single-packet eigenspinor limits (`single_packet_pos_asymptotics_of_eigenAmpPlus_zero` and
   `single_packet_neg_asymptotics_of_eigenAmpMinus_zero`).
4. `thm_main_mixed`: unconditional mixed-angle specialization of `thm_main` for all `ϑ : ℝ`.
5. `thm_main_chiral_pos`: specialization of `thm_main_two_packet` to the chiral-basis initial
   packet (`aMinus = 1, aPlus = 0`, `ϑ = 0`, `spaUPos`) with `hyperbolaSPlus` / `hyperbolaSMinus`.

Related regimes live in sibling modules: single-packet eigenspinor asymptotics live in
`SinglePacketAsymptotics.lean`, and physical-unit macroscopic rescaling lives in
`PhysicalAsymptotics.lean`.
-/

public noncomputable section

namespace Papers.arxiv_2512_21423

open Complex (I)
open Filter MeasureTheory Real Set
open scoped ContDiff Real Topology

private lemma energy0_def' (p₀ : ℝ) : energy0 p₀ = Real.sqrt (1 + p₀ ^ 2) := rfl

private lemma energy0_pos' (p₀ : ℝ) : 0 < energy0 p₀ :=
  Real.sqrt_pos.mpr (by positivity)

private lemma abs_lt_energy0' (p₀ : ℝ) : |p₀| < energy0 p₀ := by
  rw [← Real.sqrt_sq_eq_abs p₀, energy0_def']
  exact Real.sqrt_lt_sqrt (sq_nonneg p₀) (by linarith)

private lemma abs_vel0_lt_one' (p₀ : ℝ) : |vel0 p₀| < 1 := by
  have hE := energy0_pos' p₀
  change |p₀ / energy0 p₀| < 1
  rw [abs_div, abs_of_pos hE, div_lt_one hE]
  exact abs_lt_energy0' p₀

private lemma continuous_gaussianAmp'' (σ : ℝ) : Continuous (gaussianAmp σ) :=
  (contDiff_gaussianAmp (n := 0) σ).continuous

private lemma diracDensity_bessel_cont (ψ₀ : ℝ → Fin 2 → ℂ) (hψ₀ : ContDiff ℝ 1 ψ₀)
    (w t : ℝ) : Continuous (fun s ↦ diracDensity (diracBesselSmooth w ψ₀ t s)) := by
  have hsm := (isMacroDiracSolution_diracBesselSmooth w hψ₀).contDiff
  simp_rw [diracDensity_def]
  exact (((contDiff_pi.mp hsm 0).continuous.comp (continuous_const.prodMk continuous_id)).norm.pow
    2).add (((contDiff_pi.mp hsm 1).continuous.comp
      (continuous_const.prodMk continuous_id)).norm.pow 2)

private lemma trajectory_linear_drift_bound {ψ : ℝ → ℝ → Fin 2 → ℂ} {q : ℝ → ℝ}
    {a b v_lim δ : ℝ} (hc : ContinuousOn q (Icc a b))
    (hd : ∀ τ ∈ Ioo a b, HasDerivAt q (bohmVelocity (ψ τ (q τ))) τ)
    (hbd : ∀ τ ∈ Ioo a b, |bohmVelocity (ψ τ (q τ)) - v_lim| ≤ δ)
    {t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) :
    |q t - (q t' + v_lim * (t - t'))| ≤ δ * |t - t'| := by
  let f (τ : ℝ) : ℝ := q τ - (q t' + v_lim * (τ - t'))
  let f' (τ : ℝ) : ℝ := bohmVelocity (ψ τ (q τ)) - v_lim
  have hfc : ContinuousOn f (Icc a b) :=
    hc.sub (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub
      continuousOn_const)))
  have hfd : ∀ τ ∈ Ioo a b, HasDerivAt f (f' τ) τ := fun τ hτ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ q t' + v_lim * (x - t')) v_lim τ :=
      ((((hasDerivAt_id' τ).sub_const t').const_mul v_lim).const_add (q t')).congr_deriv
        (mul_one v_lim)
    exact (hd τ hτ).sub hlin
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (δ := 0) (K := 0) (ε := δ)
    ht' hfc hfd (by simp [f])
    (fun τ hτ ↦ by rw [Real.norm_eq_abs, zero_mul, zero_add]; exact hbd τ hτ) t ht
  simpa [f, gronwallBound_K0, Real.norm_eq_abs, mul_comm] using hgr

/-- Generalized asymptotic two-packet splitting behavior along a single Bohmian trajectory `q` of
`ψ` on `[0, T]` for arbitrary normalized complex initial amplitudes `(aMinus, aPlus)`: classical
global existence on `[0, T]`, closeness within `δ` to a monotonic generalized barrier-trapped
trajectory `q_tilde` of `U` on `[t₁, T]`, convergence of Bohmian velocity, momentum, and energy to
`(±|v₀|, p₀, ±E₀)` on `[T_star, T]`, and straight-line drift
`|q t - (q t' ± |v₀| (t - t'))| ≤ δ |t - t'|` on `[T_star, T]`. -/
abbrev TwoPacketTrajectoryAsymptoticsComplex (ψ U : ℝ → ℝ → Fin 2 → ℂ) (aMinus aPlus : ℂ)
    (p₀ σ M T T_star δ qp₀ q₀ : ℝ) : Prop :=
  let q := bohmTrajectory ψ M T 0 q₀
  let Θ_abs := thetaPos 1 |p₀|
  let r := ‖leftPacketAmp aMinus aPlus p₀‖ / ‖rightPacketAmp aMinus aPlus p₀‖
  let sgn_q : ℝ := if qp₀ < q₀ then 1 else -1
  let E_sgn : ℝ := if 0 < p₀ * sgn_q then 1 else -1
  (ContinuousOn q (Icc 0 T) ∧ q 0 = q₀ ∧
    (∀ t ∈ Icc 0 T, |q t| ≤ M ∧ 0 < diracDensity (ψ t (q t))) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt q (bohmVelocity (ψ t (q t))) t)) ∧
  (∃ t₁ ∈ Ico (|vel0 p₀| / 2 * T) T,
    let q_tilde := bohmTrajectory U M T t₁ (q t₁)
    (if qp₀ < q₀ then
      (∀ t ∈ Icc t₁ T, genHyperbolaSPlus Θ_abs r σ |vel0 p₀| t ≤ q_tilde t) ∧
        MonotoneOn q_tilde (Icc t₁ T)
    else
      (∀ t ∈ Icc t₁ T, q_tilde t ≤ genHyperbolaSMinus Θ_abs r σ |vel0 p₀| t) ∧
        AntitoneOn q_tilde (Icc t₁ T)) ∧
    (∀ t ∈ Icc t₁ T, |q t - q_tilde t| < δ)) ∧
  (∀ t ∈ Icc T_star T,
    |bohmVelocity (ψ t (q t)) - sgn_q * (|vel0 p₀|)| < δ ∧
    |bohmMomentumSpinor 1 (ψ t (q t)) - p₀| < δ ∧
    |bohmEnergySpinor 1 (ψ t (q t)) - E_sgn * energy0 p₀| < δ) ∧
  (∀ t ∈ Icc T_star T, ∀ t' ∈ Icc T_star T,
    |q t - (q t' + sgn_q * (|vel0 p₀|) * (t - t'))| ≤ δ * |t - t'|)

/-- Asymptotic two-packet splitting behavior along a single Bohmian trajectory `q` of `ψ` on
`[0, T]` in the chiral-basis regime (`r = tan (Θ_abs / 2)`): classical global existence on `[0, T]`,
closeness within `δ` to a monotonic barrier-trapped trajectory `q_tilde` of the two-packet SPA `U`
on `[t₁, T]`, convergence of Bohmian velocity, momentum, and energy to `(±|v₀|, p₀, ±E₀)` on
`[T_star, T]`, and straight-line drift `|q t - (q t' ± |v₀| (t - t'))| ≤ δ |t - t'|` on
`[T_star, T]`. -/
abbrev TwoPacketTrajectoryAsymptotics (ψ U : ℝ → ℝ → Fin 2 → ℂ)
    (p₀ σ M T T_star δ qp₀ q₀ : ℝ) : Prop :=
  let q := bohmTrajectory ψ M T 0 q₀
  let Θ_abs := thetaPos 1 |p₀|
  let sgn_q : ℝ := if qp₀ < q₀ then 1 else -1
  let E_sgn : ℝ := if 0 < p₀ * sgn_q then 1 else -1
  (ContinuousOn q (Icc 0 T) ∧ q 0 = q₀ ∧
    (∀ t ∈ Icc 0 T, |q t| ≤ M ∧ 0 < diracDensity (ψ t (q t))) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt q (bohmVelocity (ψ t (q t))) t)) ∧
  (∃ t₁ ∈ Ico (|vel0 p₀| / 2 * T) T,
    let q_tilde := bohmTrajectory U M T t₁ (q t₁)
    (if qp₀ < q₀ then
      (∀ t ∈ Icc t₁ T, hyperbolaSPlus Θ_abs σ |vel0 p₀| t ≤ q_tilde t) ∧
        MonotoneOn q_tilde (Icc t₁ T)
    else
      (∀ t ∈ Icc t₁ T, q_tilde t ≤ hyperbolaSMinus Θ_abs σ |vel0 p₀| t) ∧
        AntitoneOn q_tilde (Icc t₁ T)) ∧
    (∀ t ∈ Icc t₁ T, |q t - q_tilde t| < δ)) ∧
  (∀ t ∈ Icc T_star T,
    |bohmVelocity (ψ t (q t)) - sgn_q * (|vel0 p₀|)| < δ ∧
    |bohmMomentumSpinor 1 (ψ t (q t)) - p₀| < δ ∧
    |bohmEnergySpinor 1 (ψ t (q t)) - E_sgn * energy0 p₀| < δ) ∧
  (∀ t ∈ Icc T_star T, ∀ t' ∈ Icc T_star T,
    |q t - (q t' + sgn_q * (|vel0 p₀|) * (t - t'))| ≤ δ * |t - t'|)

private lemma packet_ratio_chiral {p₀ : ℝ} (hp₀ : p₀ ≠ 0) :
    ‖leftPacketAmp 1 0 p₀‖ / ‖rightPacketAmp 1 0 p₀‖ = Real.tan (thetaPos 1 |p₀| / 2) := by
  let Θ_abs := thetaPos 1 |p₀|
  have hΘ : Θ_abs ∈ Ioo 0 (π / 2) := thetaPos_one_abs_mem_Ioo hp₀
  have hcos_pos : 0 < Real.cos (Θ_abs / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, pi_pos], by linarith [hΘ.2, pi_pos]⟩
  have hsin_pos : 0 < Real.sin (Θ_abs / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hΘ.1]) (by linarith [hΘ.2, pi_pos])
  have hl_norm : ‖(Real.sin (Θ_abs / 2) : ℂ)‖ = Real.sin (Θ_abs / 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hsin_pos.le]
  have hr_norm : ‖(Real.cos (Θ_abs / 2) : ℂ)‖ = Real.cos (Θ_abs / 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hcos_pos.le]
  by_cases hp : 0 < p₀
  · have hth : thetaPos 1 p₀ = Θ_abs := by dsimp [Θ_abs]; rw [abs_of_pos hp]
    have hl : leftPacketAmp 1 0 p₀ = (Real.sin (Θ_abs / 2) : ℂ) := by
      change (if 0 < p₀ then eigenAmpPlus 1 0 p₀ else eigenAmpMinus 1 0 p₀) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      change (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * 1 - (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * 0 = _
      rw [hth]; ring
    have hr : rightPacketAmp 1 0 p₀ = (Real.cos (Θ_abs / 2) : ℂ) := by
      change (if 0 < p₀ then eigenAmpMinus 1 0 p₀ else eigenAmpPlus 1 0 p₀) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      change (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * 1 + (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * 0 = _
      rw [hth]; ring
    rw [hl, hr, hl_norm, hr_norm, ← Real.tan_eq_sin_div_cos]
  · have hp_neg : p₀ < 0 := lt_of_le_of_ne (not_lt.mp hp) hp₀
    have hth : thetaPos 1 p₀ / 2 = π / 2 - Θ_abs / 2 := by
      rw [thetaPos_one_of_neg hp_neg]; dsimp [Θ_abs]; ring
    have hl : leftPacketAmp 1 0 p₀ = (Real.sin (Θ_abs / 2) : ℂ) := by
      change (if 0 < p₀ then eigenAmpPlus 1 0 p₀ else eigenAmpMinus 1 0 p₀) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      change (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * 1 + (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * 0 = _
      rw [hth, Real.cos_pi_div_two_sub]; ring
    have hr : rightPacketAmp 1 0 p₀ = (Real.cos (Θ_abs / 2) : ℂ) := by
      change (if 0 < p₀ then eigenAmpMinus 1 0 p₀ else eigenAmpPlus 1 0 p₀) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      change (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * 1 - (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * 0 = _
      rw [hth, Real.sin_pi_div_two_sub]; ring
    rw [hl, hr, hl_norm, hr_norm, ← Real.tan_eq_sin_div_cos]

/-- Equivalence between `genHyperbolaSMinus` and `hyperbolaSMinus` for chiral initial data
`aMinus = 1, aPlus = 0`. -/
lemma genHyperbolaSMinus_chiral {p₀ : ℝ} (hp₀ : p₀ ≠ 0) (σ v₀ t : ℝ) :
    genHyperbolaSMinus (thetaPos 1 |p₀|)
        (‖leftPacketAmp 1 0 p₀‖ / ‖rightPacketAmp 1 0 p₀‖) σ v₀ t =
      hyperbolaSMinus (thetaPos 1 |p₀|) σ v₀ t := by
  have hΘ := thetaPos_one_abs_mem_Ioo hp₀
  rw [packet_ratio_chiral hp₀]
  change σ ^ 2 * genBarrierCMinus (thetaPos 1 |p₀|) (Real.tan (thetaPos 1 |p₀| / 2)) /
      (v₀ * t) = σ ^ 2 * barrierCMinus (thetaPos 1 |p₀|) / (v₀ * t)
  rw [show genBarrierCMinus (thetaPos 1 |p₀|) (Real.tan (thetaPos 1 |p₀| / 2)) =
      barrierCMinus (thetaPos 1 |p₀|) from min_eq_right (barrierCMinus_lt_zero hΘ).le]

/-- Equivalence between `genHyperbolaSPlus` and `hyperbolaSPlus` for chiral initial data
`aMinus = 1, aPlus = 0`. -/
lemma genHyperbolaSPlus_chiral {p₀ : ℝ} (hp₀ : p₀ ≠ 0) (σ v₀ t : ℝ) :
    genHyperbolaSPlus (thetaPos 1 |p₀|)
        (‖leftPacketAmp 1 0 p₀‖ / ‖rightPacketAmp 1 0 p₀‖) σ v₀ t =
      hyperbolaSPlus (thetaPos 1 |p₀|) σ v₀ t := by
  rw [packet_ratio_chiral hp₀]
  rfl

/-- **Theorem 2.1** in the two-packet regime for arbitrary normalized complex
initial amplitudes `(aMinus, aPlus)` with `‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1` and nonvanishing
eigenspinor projections (`eigenAmpMinus aMinus aPlus p₀ ≠ 0`, `eigenAmpPlus aMinus aPlus p₀ ≠ 0`).
For any `ε, δ > 0`, `p₀ ≠ 0`, and `σ > 0`, there exist `T > 0`, `T_* ∈ (|v₀| T / 2, T)`, `M > 0`,
and `Ω₀ > 0` such that for all `w > Ω₀`:
1. The exact Dirac solution `ψ := diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ)` is
   uniformly within `δ` of the two-packet SPA `spaUComplex aMinus aPlus w p₀ σ` on
   `[|v₀| T / 2, T] × ℝ`, with `besselFirstZero * energy0 p₀ < w * t`.
2. There exist `A > 0` and `-Aσ < qm₀ < qp₀ < Aσ` such that the annulus
   `(-Aσ, qm₀) ∪ (qp₀, Aσ)` is `ε`-typical under `quantumEquilibriumMeasure`.
3. Every Bohmian trajectory starting in `(-Aσ, qm₀) ∪ (qp₀, Aσ)` satisfies
   `TwoPacketTrajectoryAsymptoticsComplex`. -/
theorem thm_main_two_packet {ε δ p₀ σ : ℝ} (aMinus aPlus : ℂ)
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1)
    (hcM : eigenAmpMinus aMinus aPlus p₀ ≠ 0)
    (hcP : eigenAmpPlus aMinus aPlus p₀ ≠ 0)
    (hε : 0 < ε) (hδ : 0 < δ) (hp₀ : p₀ ≠ 0) (hσ : 0 < σ) :
    ∃ T > 0, ∃ T_star ∈ Ioo (|vel0 p₀| / 2 * T) T, ∃ M > 0, ∃ Ω₀ > 0,
      ∀ {w : ℝ}, Ω₀ < w →
        let ψ₀ := psiComplexInit aMinus aPlus w p₀ σ
        let ψ := diracBesselSmooth w ψ₀
        let U := spaUComplex aMinus aPlus w p₀ σ
        (∀ t ∈ Icc (|vel0 p₀| / 2 * T) T, ∀ s : ℝ,
          (∀ i : Fin 2, ‖ψ t s i - U t s i‖ < δ) ∧
          besselFirstZero * energy0 p₀ < w * t) ∧
        ∃ A > 0, ∃ qm₀ qp₀ : ℝ, -A * σ < qm₀ ∧ qm₀ < qp₀ ∧ qp₀ < A * σ ∧
          IsQuantumTypicalWithin ψ₀ ε
            (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) qm₀ ∪ Ioo qp₀ (A * σ)) ∧
          ∀ q₀ ∈ Ioo (-A * σ) qm₀ ∪ Ioo qp₀ (A * σ),
            TwoPacketTrajectoryAsymptoticsComplex ψ U aMinus aPlus p₀ σ M T T_star δ qp₀ q₀ := by
  have hE := energy0_pos' p₀
  have hv_pos : 0 < |vel0 p₀| := abs_pos.mpr (div_ne_zero hp₀ hE.ne')
  have hv_lt1 : |vel0 p₀| < 1 := abs_vel0_lt_one' p₀
  let c_min := min (‖rightPacketAmp aMinus aPlus p₀‖ ^ 2) (‖leftPacketAmp aMinus aPlus p₀‖ ^ 2)
  have hcmin_pos : 0 < c_min := by
    dsimp [c_min]
    change 0 < min (‖if 0 < p₀ then eigenAmpMinus aMinus aPlus p₀
        else eigenAmpPlus aMinus aPlus p₀‖ ^ 2)
      (‖if 0 < p₀ then eigenAmpPlus aMinus aPlus p₀
        else eigenAmpMinus aMinus aPlus p₀‖ ^ 2)
    by_cases hp : 0 < p₀ <;> simp only [hp, ↓reduceIte]
    · exact lt_min (sq_pos_of_pos (norm_pos_iff.mpr hcM))
        (sq_pos_of_pos (norm_pos_iff.mpr hcP))
    · exact lt_min (sq_pos_of_pos (norm_pos_iff.mpr hcP))
        (sq_pos_of_pos (norm_pos_iff.mpr hcM))
  let ε₁ := min (ε / 4) c_min
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) hcmin_pos
  have hε₁_c : ε₁ ≤ c_min := min_le_right _ _
  have hε₁_eps : ε₁ ≤ ε / 4 := min_le_left _ _
  obtain ⟨K, hK_pos, hK_tail⟩ := exists_gaussian_tail_cutoff hσ (by norm_num : (0 : ℝ) < 1 / 2)
  have hK_mass : 1 / 2 ≤ ∫ x in (-K * σ)..(K * σ), gaussianAmp σ x ^ 2 := by
    have h1 := integral_gaussianAmp_sq_Icc_ge hσ hK_pos.le
    linarith [hK_tail K le_rfl]
  obtain ⟨A, hA_pos, hA_tail⟩ := exists_gaussian_tail_cutoff hσ (div_pos hε₁_pos zero_lt_four)
  have hA_lt := hA_tail A le_rfl
  let Cσ := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)
  have hCσ_pos : 0 < Cσ := by dsimp [Cσ]; positivity
  let Q := min (ε / (4 * (Cσ ^ 2 + 6 * Cσ + 1))) 1
  have hQ_pos : 0 < Q := lt_min (by positivity) zero_lt_one
  have hQ_le1 : Q ≤ 1 := min_le_right _ _
  have hQ_eps : Q ≤ ε / (4 * (Cσ ^ 2 + 6 * Cσ + 1)) := min_le_left _ _
  let Qm := -Q
  let Qp := Q
  have hQ_lt : Qm < Qp := by dsimp [Qm, Qp]; linarith
  let E₀ := energy0 p₀
  let η_exp := min (c_min / (4 * E₀)) (δ * c_min / (17 * E₀ ^ 2))
  have hη_pos : 0 < η_exp := lt_min (by positivity) (by positivity)
  let Θ_abs := thetaPos 1 |p₀|
  let r := ‖leftPacketAmp aMinus aPlus p₀‖ / ‖rightPacketAmp aMinus aPlus p₀‖
  let C_max := max (-genBarrierCMinus Θ_abs r) (genBarrierCPlus Θ_abs r) + 1
  have hCm_le : -genBarrierCMinus Θ_abs r ≤ C_max := by
    dsimp [C_max]; linarith [le_max_left (-genBarrierCMinus Θ_abs r) (genBarrierCPlus Θ_abs r)]
  have hCp_le : genBarrierCPlus Θ_abs r ≤ C_max := by
    dsimp [C_max]; linarith [le_max_right (-genBarrierCMinus Θ_abs r) (genBarrierCPlus Θ_abs r)]
  have hC_max_pos : 0 < C_max := by
    have h1 : 0 ≤ -genBarrierCMinus Θ_abs r := neg_nonneg.mpr (genBarrierCMinus_nonpos Θ_abs r)
    dsimp [C_max]
    linarith [le_max_left (-genBarrierCMinus Θ_abs r) (genBarrierCPlus Θ_abs r)]
  have htend_exp : Tendsto
      (fun T : ℝ ↦ Real.exp (-(|vel0 p₀| * (T / 2) * (3 * Q / 4) / σ ^ 2))) atTop (𝓝 0) := by
    refine tendsto_exp_atBot.comp ?_
    rw [show (fun T : ℝ ↦ -(|vel0 p₀| * (T / 2) * (3 * Q / 4) / σ ^ 2)) =
        fun T : ℝ ↦ -(|vel0 p₀| * (3 * Q) / (8 * σ ^ 2)) * T by ext T; ring]
    exact tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity))
  obtain ⟨T, hT_exp, hT_gtQ, hT_kσ, hT_hyp⟩ := ((htend_exp.eventually
    (Iic_mem_nhds hη_pos)).and ((eventually_gt_atTop Q).and
      ((eventually_ge_atTop ((K * σ + Q) / |vel0 p₀|)).and
        (eventually_gt_atTop (2 * σ ^ 2 * C_max / (|vel0 p₀| * Q)))))).exists
  have hT_pos : 0 < T := hQ_pos.trans hT_gtQ
  let t₀ := |vel0 p₀| / 2 * T
  let T_star := max (T / 2) (T - Q / 4)
  have hT_star_mem : T_star ∈ Ioo t₀ T := by
    refine ⟨lt_of_lt_of_le ?_ (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    dsimp [t₀]; nlinarith
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  have ht₀_lt_T : t₀ < T := hT_star_mem.1.trans hT_star_mem.2
  have hQ_right : Qp ≤ |vel0 p₀| * T - K * σ := by
    have h1 := (div_le_iff₀ hv_pos).mp hT_kσ
    rw [mul_comm T |vel0 p₀|] at h1
    dsimp [Qp]; linarith
  have hQ_left : -|vel0 p₀| * T + K * σ ≤ Qm := by dsimp [Qm]; linarith [hQ_right]
  have hC_lt_Q : σ ^ 2 * C_max / (|vel0 p₀| * T) < Q / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h2 := (div_lt_iff₀ (by positivity : 0 < |vel0 p₀| * Q)).mp hT_hyp
    linarith [show Q / 2 * (|vel0 p₀| * T) = (|vel0 p₀| * Q) * T / 2 by ring]
  have hQm_hyp : Qm < genHyperbolaSMinus Θ_abs r σ |vel0 p₀| T := by
    have h1 : σ ^ 2 * (-genBarrierCMinus Θ_abs r) / (|vel0 p₀| * T) ≤
        σ ^ 2 * C_max / (|vel0 p₀| * T) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCm_le (sq_nonneg σ)) (by positivity)
    change -Q < σ ^ 2 * genBarrierCMinus Θ_abs r / (|vel0 p₀| * T)
    rw [show σ ^ 2 * genBarrierCMinus Θ_abs r / (|vel0 p₀| * T) =
      -(σ ^ 2 * (-genBarrierCMinus Θ_abs r) / (|vel0 p₀| * T)) by ring]
    linarith
  have hQp_hyp : genHyperbolaSPlus Θ_abs r σ |vel0 p₀| T < Qp := by
    have h1 : σ ^ 2 * genBarrierCPlus Θ_abs r / (|vel0 p₀| * T) ≤
        σ ^ 2 * C_max / (|vel0 p₀| * T) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCp_le (sq_nonneg σ)) (by positivity)
    change σ ^ 2 * genBarrierCPlus Θ_abs r / (|vel0 p₀| * T) < Q
    linarith
  let R := A * σ + T
  let M := A * σ + |vel0 p₀| * T + K * σ + 2 * T + 2
  have hR_nn : 0 ≤ R := by positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  obtain ⟨_, hε_rem_pos, hasym_all⟩ :=
    asymptotic_ratios_of_rem_complex hnorm hp₀ hcM hcP hσ hT_pos.le hR_nn hδ
  set ε_rem := min Cσ (min (gaussianAmp σ (R + T) ^ 2 / (8 * Cσ))
    (min (gaussianAmp σ (R + T) ^ 2 / (4 * E₀) / (12 * Cσ))
      (min (δ * gaussianAmp σ (R + T) ^ 2 / (25 * Cσ))
        (min (δ * (gaussianAmp σ (R + T) ^ 2 / (4 * E₀)) / (81 * Cσ))
          (δ * (gaussianAmp σ (R + T) ^ 2 / (4 * E₀)) ^ 2 / (97 * Cσ ^ 3))))))
  have hε_rem_leC : ε_rem ≤ Cσ := min_le_left _ _
  let ε₀ := min δ (Q / 4)
  have hε₀_pos : 0 < ε₀ := lt_min hδ (by positivity)
  obtain ⟨Ω_pos, hΩ_pos, hpos_fn⟩ :=
    exists_pos_diracDensity_diracBesselSmooth_complex hnorm p₀ hσ hT_pos.le hM_pos.le
  obtain ⟨Ω_spa, hΩ_spa, hspa_fn⟩ :=
    trajectory_closeness_spa_complex hnorm hε₀_pos p₀ hσ hT_pos.le hA_pos.le
  obtain ⟨A_st, _, B_st, _, hstat_all⟩ := stationary_phase_approx_complex_eps
  obtain ⟨Ω_stat0, hΩ_stat0, hstat_eps⟩ := hstat_all hp₀ hT_pos hσ
  let Ω_stat := max Ω_stat0 (spaThreshold δ A_st B_st p₀ T σ)
  let N_rem := Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + T * σ ^ (-(5 / 2 : ℝ)))
  have hN_rem : 0 < N_rem := by dsimp [N_rem]; positivity
  let ε_top := min ε_rem (min δ (min 1 (c_min / (24 * Cσ * (2 * K * σ + 1)))))
  have hε_top_pos : 0 < ε_top :=
    lt_min hε_rem_pos (lt_min hδ (lt_min zero_lt_one (by positivity)))
  let Ω_rem := N_rem / ε_top
  have hΩ_rem_pos : 0 < Ω_rem := div_pos hN_rem hε_top_pos
  let Ω₀ := max Ω_pos (max Ω_spa (max Ω_stat Ω_rem))
  have hΩ₀_pos : 0 < Ω₀ := lt_of_lt_of_le hΩ_pos (le_max_left _ _)
  refine ⟨T, hT_pos, T_star, hT_star_mem, M, hM_pos, Ω₀, hΩ₀_pos, fun {w} hw ↦ ?_⟩
  have hw_pos : 0 < w := hΩ₀_pos.trans hw
  have hw_pos' : Ω_pos < w := lt_of_le_of_lt (le_max_left Ω_pos _) hw
  have hw_spa' : Ω_spa < w :=
    lt_of_le_of_lt ((le_max_left Ω_spa _).trans (le_max_right Ω_pos _)) hw
  have hw_stat' : Ω_stat < w := lt_of_le_of_lt
    (((le_max_left Ω_stat _).trans (le_max_right Ω_spa _)).trans (le_max_right Ω_pos _)) hw
  have hw_rem' : Ω_rem < w := lt_of_le_of_lt
    (((le_max_right Ω_stat Ω_rem).trans (le_max_right Ω_spa _)).trans (le_max_right Ω_pos _)) hw
  have hN_lt_top : N_rem / w < ε_top := (div_lt_iff₀ hw_pos).mpr (by
    have h1 := (div_lt_iff₀ hε_top_pos).mp hw_rem'
    linarith [mul_comm w ε_top])
  have hN_le_rem : N_rem / w ≤ ε_rem := (hN_lt_top.trans_le (min_le_left _ _)).le
  have hN_le_one : N_rem / w ≤ 1 :=
    (hN_lt_top.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))).le
  have hN_le_C : N_rem / w ≤ Cσ := hN_le_rem.trans hε_rem_leC
  have hN_mass : 6 * Cσ * (N_rem / w) * (2 * K * σ) ≤ c_min / 4 := by
    have h1 : N_rem / w ≤ c_min / (24 * Cσ * (2 * K * σ + 1)) :=
      (hN_lt_top.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))).le
    have hmul : 6 * Cσ * (N_rem / w) * (2 * K * σ) ≤
        6 * Cσ * (c_min / (24 * Cσ * (2 * K * σ + 1))) * (2 * K * σ) := by gcongr
    have hdiv : 6 * Cσ * (c_min / (24 * Cσ * (2 * K * σ + 1))) * (2 * K * σ) =
        c_min / 4 * ((2 * K * σ) / (2 * K * σ + 1)) := by
      have hden : 2 * K * σ + 1 ≠ 0 := by positivity
      field_simp [hCσ_pos.ne', hden]; ring
    have hle1 : (2 * K * σ) / (2 * K * σ + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    exact hmul.trans (hdiv ▸ mul_le_of_le_one_right (by positivity) hle1)
  let ψ₀ := psiComplexInit aMinus aPlus w p₀ σ
  let ψ := diracBesselSmooth w ψ₀
  have hpos_rect : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-M) M, 0 < diracDensity (ψ t s) :=
    hpos_fn hw_pos'
  have hψ_sol := isMacroDiracSolution_diracBesselSmooth_psiComplexInit aMinus aPlus w p₀ σ
  have hψ_sm : ContDiff ℝ 1 (Function.uncurry ψ) := hψ_sol.contDiff
  have hψ0 : ψ 0 = ψ₀ := funext (diracBesselSmooth_zero w _)
  refine ⟨fun t ht s ↦ ?_, ?_⟩
  · have ht0 : 0 ≤ t := (by positivity : 0 ≤ |vel0 p₀| / 2 * T).trans ht.1
    have hst := hstat_eps hδ hnorm s hw_stat' ht
    refine ⟨fun i ↦ ?_, hst.2⟩
    simpa only [← diracBesselSol_eq_diracBesselSmooth w _ ht0 s] using hst.1 i
  have hM_Q : |Qm| + T ≤ M ∧ |Qp| + T ≤ M := by
    have hq : |Qm| ≤ 1 ∧ |Qp| ≤ 1 := by
      dsimp [Qm, Qp]; rw [abs_neg, abs_of_pos hQ_pos]; exact ⟨hQ_le1, hQ_le1⟩
    dsimp [M]
    constructor <;> linarith [mul_pos hA_pos hσ, mul_pos hK_pos hσ, mul_nonneg hv_pos.le hT_pos.le]
  have hM_R : A * σ + |vel0 p₀| * T + K * σ + T + 1 + T ≤ M := by dsimp [M]; linarith
  have hbr := bohm_initial_bracket_of_mass_bound_complex hnorm hp₀ hσ hw_pos hT_pos.le le_rfl
    hA_pos.le hK_pos hK_mass hε₁_pos hε₁_c hA_lt hQ_lt hQ_right hQ_left hM_Q hM_R hpos_rect
    (le_refl _) hN_le_C hN_mass
  let qm := bohmTrajectory ψ M T T Qm
  let qp := bohmTrajectory ψ M T T Qp
  have hmid : (∫ s in (qm 0)..(qp 0), diracDensity (ψ₀ s)) ≤ ε / 2 := by
    have hmeas := hbr.2.2.2
    have hm0 := quantumEquilibriumMeasure_Ioo_eq_integral hψ_sm hbr.2.1.le (t := 0)
    have hmT := quantumEquilibriumMeasure_Ioo_eq_integral hψ_sm hQ_lt.le (t := T)
    rw [hψ0] at hm0
    rw [hm0, hmT] at hmeas
    have h1 : 0 ≤ ∫ s in (qm 0)..(qp 0), diracDensity (ψ₀ s) :=
      intervalIntegral.integral_nonneg hbr.2.1.le fun _ _ ↦ diracDensity_nonneg _
    have h2 : 0 ≤ ∫ s in Qm..Qp, diracDensity (ψ T s) :=
      intervalIntegral.integral_nonneg hQ_lt.le fun _ _ ↦ diracDensity_nonneg _
    have heq_int : (∫ s in (qm 0)..(qp 0), diracDensity (ψ₀ s)) =
        ∫ s in Qm..Qp, diracDensity (ψ T s) :=
      (ENNReal.ofReal_eq_ofReal_iff h1 h2).mp hmeas
    have hCeq : Cσ ^ 2 = (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 2) := by
      dsimp [Cσ]; rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; norm_num
    have hpt : ∀ s ∈ Icc Qm Qp, diracDensity (ψ T s) ≤ Cσ ^ 2 + 6 * Cσ + 1 := fun s _ ↦ by
      have h1 := diracDensity_spaUComplex_le hnorm hσ w p₀ T s
      have h2 := abs_diracDensity_psiComplexInit_sub_spaUComplex_le hnorm hσ p₀ hw_pos hT_pos.le
        (le_refl (N_rem / w)) hN_le_C s
      have h2' : |diracDensity (ψ T s) - diracDensity (spaUComplex aMinus aPlus w p₀ σ T s)| ≤
          6 * Cσ * (N_rem / w) := h2
      rw [← hCeq] at h1
      have h3 : 6 * Cσ * (N_rem / w) ≤ 6 * Cσ * 1 := by gcongr
      linarith [(abs_sub_le_iff.mp h2').1]
    have hmono : (∫ s in Qm..Qp, diracDensity (ψ T s)) ≤
        ∫ s in Qm..Qp, (Cσ ^ 2 + 6 * Cσ + 1 : ℝ) :=
      intervalIntegral.integral_mono_on hQ_lt.le
        ((diracDensity_bessel_cont _ (contDiff_psiComplexInit aMinus aPlus w p₀ σ) w
          T).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show Qp - Qm = 2 * Q by dsimp [Qm, Qp]; ring] at hmono
    have hbd : (2 * Q) * (Cσ ^ 2 + 6 * Cσ + 1) ≤ ε / 2 := by
      have hm := mul_le_mul_of_nonneg_right hQ_eps (by positivity : 0 ≤ 2 * (Cσ ^ 2 + 6 * Cσ + 1))
      calc (2 * Q) * (Cσ ^ 2 + 6 * Cσ + 1) = Q * (2 * (Cσ ^ 2 + 6 * Cσ + 1)) := by ring
        _ ≤ (ε / (4 * (Cσ ^ 2 + 6 * Cσ + 1))) * (2 * (Cσ ^ 2 + 6 * Cσ + 1)) := hm
        _ = ε / 2 := by field_simp [(by positivity : Cσ ^ 2 + 6 * Cσ + 1 ≠ 0)]; ring
    exact heq_int.trans_le (hmono.trans hbd)
  have htyp := isQuantumTypicalWithin_annulus_complex hnorm hσ hA_pos.le hbr.2.1
    (hA_lt.le.trans (div_le_self hε₁_pos.le (by norm_num) |>.trans hε₁_eps)) hmid hε
  refine ⟨A, hA_pos, qm 0, qp 0, hbr.1, hbr.2.1, hbr.2.2.1, htyp, fun q₀ hq₀ ↦ ?_⟩
  have hq₀A : |q₀| ≤ A * σ := by
    rcases hq₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr
      ⟨by linarith [h1, hbr.1, hbr.2.1], by linarith [h2, hbr.2.1, hbr.2.2.1]⟩
  have hM_q₀ : |q₀| + T ≤ M := by
    dsimp [M]; linarith [mul_nonneg hv_pos.le hT_pos.le, mul_pos hK_pos hσ]
  have hM_qm0 : |qm 0| + T ≤ M := by
    have : |qm 0| ≤ A * σ := abs_le.mpr ⟨by linarith [hbr.1], by linarith [hbr.2.1, hbr.2.2.1]⟩
    dsimp [M]; linarith [mul_nonneg hv_pos.le hT_pos.le, mul_pos hK_pos hσ]
  have hM_qp0 : |qp 0| + T ≤ M := by
    have : |qp 0| ≤ A * σ := abs_le.mpr ⟨by linarith [hbr.1, hbr.2.1], by linarith [hbr.2.2.1]⟩
    dsimp [M]; linarith [mul_nonneg hv_pos.le hT_pos.le, mul_pos hK_pos hσ]
  let q := bohmTrajectory ψ M T 0 q₀
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT_pos.le⟩
  have hT_mem : T ∈ Icc 0 T := ⟨hT_pos.le, le_rfl⟩
  have hq_c := continuousOn_bohmTrajectory hψ_sm hT_pos.le hM_pos.le h0_mem hpos_rect q₀
  have hq_0 : q 0 = q₀ := bohmTrajectory_init ψ M h0_mem q₀
  have hq_d := hasDerivWithinAt_bohmTrajectory hψ_sm hT_pos.le hM_pos.le h0_mem hM_q₀ hpos_rect
  have hqm_d := hasDerivWithinAt_bohmTrajectory hψ_sm hT_pos.le hM_pos.le hT_mem hM_Q.1 hpos_rect
  have hqp_d := hasDerivWithinAt_bohmTrajectory hψ_sm hT_pos.le hM_pos.le hT_mem hM_Q.2 hpos_rect
  have hqm_eq : ∀ t ∈ Icc 0 T, qm t = bohmTrajectory ψ M T 0 (qm 0) t :=
    eq_bohmTrajectory_of_hasDerivAt hψ_sm hT_pos.le hM_pos.le h0_mem hM_qm0 hpos_rect
      (continuousOn_bohmTrajectory hψ_sm hT_pos.le hM_pos.le hT_mem hpos_rect Qm) rfl hqm_d.2.2.2
  have hqp_eq : ∀ t ∈ Icc 0 T, qp t = bohmTrajectory ψ M T 0 (qp 0) t :=
    eq_bohmTrajectory_of_hasDerivAt hψ_sm hT_pos.le hM_pos.le h0_mem hM_qp0 hpos_rect
      (continuousOn_bohmTrajectory hψ_sm hT_pos.le hM_pos.le hT_mem hpos_rect Qp) rfl hqp_d.2.2.2
  have hq_in_R : ∀ t ∈ Icc 0 T, |q t| ≤ R := fun t ht ↦ by
    have hdisp := abs_bohmTrajectory_sub_le hψ_sm hT_pos.le hM_pos.le h0_mem hpos_rect q₀ ht
    rw [sub_zero, abs_of_nonneg ht.1] at hdisp
    have htri := abs_add_le q₀ (q t - q₀); rw [add_sub_cancel] at htri
    dsimp [R]; linarith [ht.2]
  have hU_sm := contDiff_spaUComplex (n := 1) aMinus aPlus w p₀ σ
  have hU_pos : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-M) M,
      0 < diracDensity (spaUComplex aMinus aPlus w p₀ σ t s) := fun t _ s _ ↦
    diracDensity_spaUComplex_pos_of_unit hnorm hσ w p₀ t s
  have hM_cone : A * σ + 2 * T ≤ M := by dsimp [M]; linarith [mul_pos hK_pos hσ]
  have hbranch_res : (∃ t₁ ∈ Ico t₀ T,
      let q_tilde := bohmTrajectory (spaUComplex aMinus aPlus w p₀ σ) M T t₁ (q t₁)
      (if qp 0 < q₀ then
        (∀ t ∈ Icc t₁ T, genHyperbolaSPlus Θ_abs r σ |vel0 p₀| t ≤ q_tilde t) ∧
          MonotoneOn q_tilde (Icc t₁ T)
      else
        (∀ t ∈ Icc t₁ T, q_tilde t ≤ genHyperbolaSMinus Θ_abs r σ |vel0 p₀| t) ∧
          AntitoneOn q_tilde (Icc t₁ T)) ∧
      (∀ t ∈ Icc t₁ T, |q t - q_tilde t| < δ)) ∧
      (∀ t ∈ Icc T_star T, 3 * Q / 4 < (if qp 0 < q₀ then 1 else -1 : ℝ) * q t) := by
    have hclos {t₁ : ℝ} (ht₁ : t₁ ∈ Ico t₀ T) (hqt₁_bd : |q t₁| ≤ t₁ + A * σ) :
        ∀ t ∈ Icc t₁ T,
          |q t - bohmTrajectory (spaUComplex aMinus aPlus w p₀ σ) M T t₁ (q t₁) t| < δ := by
      have ht₁_0 : 0 ≤ t₁ := (by positivity : 0 ≤ t₀).trans ht₁.1
      have ht₁_mem : t₁ ∈ Icc 0 T := ⟨ht₁_0, ht₁.2.le⟩
      have hM_qt₁ : |q t₁| + T ≤ M := by linarith [ht₁.2.le]
      let q_tilde := bohmTrajectory (spaUComplex aMinus aPlus w p₀ σ) M T t₁ (q t₁)
      have hqt_c := (continuousOn_bohmTrajectory hU_sm hT_pos.le hM_pos.le ht₁_mem hU_pos
        (q t₁)).mono (Icc_subset_Icc_left ht₁_0)
      have hqt_d := hasDerivWithinAt_bohmTrajectory hU_sm hT_pos.le hM_pos.le ht₁_mem hM_qt₁ hU_pos
      have hq_eq_sol : ∀ t ∈ Ioo t₁ T,
          HasDerivAt q (bohmVelocity (diracBesselSol w ψ₀ t (q t))) t :=
        fun t ht ↦ by
          have ht0_t : 0 ≤ t := ht₁_0.trans ht.1.le
          have hd := hq_d.2.2.2 t (Ioo_subset_Ioo_left ht₁_0 ht)
          rwa [show ψ t (q t) = diracBesselSol w ψ₀ t (q t) from
            (diracBesselSol_eq_diracBesselSmooth w _ ht0_t (q t)).symm] at hd
      intro t ht
      refine (hspa_fn hw_spa' ht₁_mem (hq_c.mono (Icc_subset_Icc_left ht₁_0)) hqt_c
        (bohmTrajectory_init _ M ht₁_mem (q t₁)).symm hqt₁_bd hq_eq_sol
        (fun τ hτ ↦ hqt_d.2.2.2 τ (Ioo_subset_Ioo_left ht₁_0 hτ)) t ht).trans_le
        (min_le_left _ _)
    rcases hq₀ with ⟨_, hq₀_lt⟩ | ⟨hq₀_gt, _⟩
    · have hnot : ¬ (qp 0 < q₀) := not_lt.mpr (hq₀_lt.le.trans hbr.2.1.le)
      have hqT_lt : q T < Qm := by
        have hlt := bohmTrajectory_lt_of_lt hψ_sm hT_pos.le hM_pos.le h0_mem hM_q₀ hM_qm0
          hpos_rect hq₀_lt T hT_mem
        rwa [← hqm_eq T hT_mem, show qm T = Qm from bohmTrajectory_init _ M hT_mem Qm] at hlt
      have hqT_hyp : q T < genHyperbolaSMinus Θ_abs r σ |vel0 p₀| T := hqT_lt.trans hQm_hyp
      obtain ⟨t₁, ht₁, hbar, hant, _, hbd⟩ := spa_barrier_branch_left_complex hnorm hp₀ hcM hcP
        hσ ht₀_pos ht₀_lt_T le_rfl hA_pos.le hpos_rect hq₀A hM_cone hqT_hyp
      refine ⟨⟨t₁, ht₁, by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; exact ⟨hbar, hant⟩, hclos ht₁ hbd⟩,
        fun t ht ↦ ?_⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      have hdisp' : |q t - q T| ≤ T - t := by
        have hsub := abs_sub_le_of_hasDerivAt_bohmVelocity ⟨hT_pos.le, le_rfl⟩ hq_c hq_d.2.2.2
          ⟨ht₀_pos.le.trans (hT_star_mem.1.le.trans ht.1), ht.2⟩
        rwa [abs_sub_comm t T, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hsub
      have ht_bd : T - t ≤ Q / 4 := by
        have : T - Q / 4 ≤ t := (le_max_right _ _).trans ht.1
        linarith
      have hqt_lt : q t < -Q + Q / 4 := by linarith [(abs_le.mp hdisp').2, hqT_lt]
      dsimp [Qm] at hqT_lt; linarith
    · have hqT_gt : Qp < q T := by
        have hlt := bohmTrajectory_lt_of_lt hψ_sm hT_pos.le hM_pos.le h0_mem hM_qp0 hM_q₀
          hpos_rect hq₀_gt T hT_mem
        rwa [← hqp_eq T hT_mem, show qp T = Qp from bohmTrajectory_init _ M hT_mem Qp] at hlt
      have hqT_hyp : genHyperbolaSPlus Θ_abs r σ |vel0 p₀| T < q T := hQp_hyp.trans hqT_gt
      obtain ⟨t₁, ht₁, hbar, hmon, _, hbd⟩ := spa_barrier_branch_right_complex hnorm hp₀ hcM hcP
        hσ ht₀_pos ht₀_lt_T le_rfl hA_pos.le hpos_rect hq₀A hM_cone hqT_hyp
      refine ⟨⟨t₁, ht₁, by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hq₀_gt h]; exact ⟨hbar, hmon⟩, hclos ht₁ hbd⟩,
        fun t ht ↦ ?_⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hq₀_gt h]
      have hdisp' : |q t - q T| ≤ T - t := by
        have hsub := abs_sub_le_of_hasDerivAt_bohmVelocity ⟨hT_pos.le, le_rfl⟩ hq_c hq_d.2.2.2
          ⟨ht₀_pos.le.trans (hT_star_mem.1.le.trans ht.1), ht.2⟩
        rwa [abs_sub_comm t T, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hsub
      have ht_bd : T - t ≤ Q / 4 := by
        have : T - Q / 4 ≤ t := (le_max_right _ _).trans ht.1
        linarith
      dsimp [Qp] at hqT_gt; linarith [(abs_le.mp hdisp').1]
  have hasym_on : ∀ t ∈ Icc T_star T,
      |bohmVelocity (ψ t (q t)) - (if qp 0 < q₀ then 1 else -1 : ℝ) * (|vel0 p₀|)| < δ ∧
      |bohmMomentumSpinor 1 (ψ t (q t)) - p₀| < δ ∧
      |bohmEnergySpinor 1 (ψ t (q t)) -
        (if 0 < p₀ * (if qp 0 < q₀ then 1 else -1 : ℝ) then 1 else -1 : ℝ) * energy0 p₀| < δ := by
    intro t ht
    have ht_0T : t ∈ Icc 0 T := ⟨ht₀_pos.le.trans (hT_star_mem.1.le.trans ht.1), ht.2⟩
    have hq_R : q t ∈ Icc (-R) R := abs_le.mp (hq_in_R t ht_0T)
    have hq_low := hbranch_res.2 t ht
    have hq_abs : 3 * Q / 4 < |q t| := by
      split_ifs at hq_low with h
      · exact hq_low.trans_le (by rw [one_mul]; exact le_abs_self _)
      · exact hq_low.trans_le (by rw [neg_one_mul]; exact neg_le_abs _)
    have hq_ne : q t ≠ 0 := abs_pos.mp (lt_trans (by positivity) hq_abs)
    have hexp_le : Real.exp (-(|vel0 p₀| * t * |q t| / σ ^ 2)) ≤ η_exp := by
      have ht_half : T / 2 ≤ t := (le_max_left _ _).trans ht.1
      exact (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left ht_half hv_pos.le) hq_abs.le (by positivity)
        (mul_nonneg hv_pos.le ht_0T.1)) (sq_nonneg σ)))).trans hT_exp
    have has := hasym_all hw_pos ht_0T hq_R hq_ne hexp_le hN_le_rem
    have hsgn_eq : (if 0 < q t then (1 : ℝ) else -1) = if qp 0 < q₀ then 1 else -1 := by
      by_cases hqp : qp 0 < q₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hqp h] at hq_low ⊢
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqp] at hq_low ⊢
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)
    have hEsgn_eq : (if 0 < p₀ * q t then (1 : ℝ) else -1) =
        if 0 < p₀ * (if qp 0 < q₀ then 1 else -1 : ℝ) then 1 else -1 := by
      by_cases hqp : qp 0 < q₀ <;> rcases lt_or_gt_of_ne hp₀ with hp | hp
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hqp h] at hq_low ⊢
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mul_neg_of_neg_of_pos hp
          (by linarith)).le), ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hqp h] at hq_low ⊢
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (mul_pos hp (by linarith)) h,
          ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : 0 < p₀ * 1) h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqp] at hq_low ⊢
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (mul_pos_of_neg_of_neg hp (by linarith)) h,
          ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : 0 < p₀ * (-1)) h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqp] at hq_low ⊢
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mul_neg_of_pos_of_neg hp
          (by linarith)).le), ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
    rw [hsgn_eq, hEsgn_eq] at has
    exact has
  refine ⟨⟨hq_c, hq_0, fun t ht ↦ ⟨hq_d.1 t ht, hq_d.2.1 t ht⟩, hq_d.2.2.2⟩,
    hbranch_res.1, hasym_on, fun t ht t' ht' ↦ ?_⟩
  have hsub : Icc T_star T ⊆ Icc 0 T := Icc_subset_Icc_left (ht₀_pos.le.trans hT_star_mem.1.le)
  have hsub_oo : Ioo T_star T ⊆ Ioo 0 T := Ioo_subset_Ioo_left (ht₀_pos.le.trans hT_star_mem.1.le)
  exact trajectory_linear_drift_bound (hq_c.mono hsub)
    (fun τ hτ ↦ hq_d.2.2.2 τ (hsub_oo hτ))
    (fun τ hτ ↦ (hasym_on τ (Ioo_subset_Icc_self hτ)).1.le) ht ht'

/-- **Unconditional Theorem 2.1** for all normalized complex spinor initial
amplitudes `(aMinus, aPlus)` with `‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1`:
1. On `[|v₀| T / 2, T] × ℝ`, `ψ` is uniformly within `δ` of the SPA `spaUComplex aMinus aPlus`,
   with `besselFirstZero * energy0 p₀ < w * t`.
2. Either both eigenspinor projections are nonzero (`eigenAmpMinus ≠ 0` and `eigenAmpPlus ≠ 0`)
   and trajectories starting in an `ε`-typical splitting annulus `(-Aσ, qm₀) ∪ (qp₀, Aσ)` obey
   `TwoPacketTrajectoryAsymptoticsComplex`, or one eigenspinor projection vanishes and trajectories
   starting in an `ε`-typical core `(-Aσ, Aσ)` obey `SinglePacketTrajectoryAsymptotics` with
   limiting velocity `+vel0 p₀` and energy `+energy0 p₀` (if `eigenAmpPlus = 0`) or `-vel0 p₀`
   and `-energy0 p₀` (if `eigenAmpMinus = 0`). -/
theorem thm_main {ε δ p₀ σ : ℝ} (aMinus aPlus : ℂ)
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1)
    (hε : 0 < ε) (hδ : 0 < δ) (hp₀ : p₀ ≠ 0) (hσ : 0 < σ) :
    ∃ T > 0, ∃ T_star ∈ Ioo (|vel0 p₀| / 2 * T) T, ∃ M > 0, ∃ Ω₀ > 0,
      ∀ {w : ℝ}, Ω₀ < w →
        let ψ₀ := psiComplexInit aMinus aPlus w p₀ σ
        let ψ := diracBesselSmooth w ψ₀
        let U := spaUComplex aMinus aPlus w p₀ σ
        (∀ t ∈ Icc (|vel0 p₀| / 2 * T) T, ∀ s : ℝ,
          (∀ i : Fin 2, ‖ψ t s i - U t s i‖ < δ) ∧
          besselFirstZero * energy0 p₀ < w * t) ∧
        ((eigenAmpMinus aMinus aPlus p₀ ≠ 0 ∧ eigenAmpPlus aMinus aPlus p₀ ≠ 0 ∧
            ∃ A > 0, ∃ qm₀ qp₀ : ℝ, -A * σ < qm₀ ∧ qm₀ < qp₀ ∧ qp₀ < A * σ ∧
              IsQuantumTypicalWithin ψ₀ ε
                (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) qm₀ ∪ Ioo qp₀ (A * σ)) ∧
              ∀ q₀ ∈ Ioo (-A * σ) qm₀ ∪ Ioo qp₀ (A * σ),
                TwoPacketTrajectoryAsymptoticsComplex ψ U aMinus aPlus p₀ σ M T T_star δ qp₀ q₀) ∨
          (eigenAmpPlus aMinus aPlus p₀ = 0 ∧
            ∃ A > 0, IsQuantumTypicalWithin ψ₀ ε (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) (A * σ)) ∧
              ∀ q₀ ∈ Ioo (-A * σ) (A * σ),
                SinglePacketTrajectoryAsymptotics ψ p₀ M T δ (vel0 p₀) (energy0 p₀) q₀) ∨
          (eigenAmpMinus aMinus aPlus p₀ = 0 ∧
            ∃ A > 0, IsQuantumTypicalWithin ψ₀ ε (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) (A * σ)) ∧
              ∀ q₀ ∈ Ioo (-A * σ) (A * σ),
                SinglePacketTrajectoryAsymptotics ψ p₀ M T δ (-vel0 p₀) (-energy0 p₀) q₀)) := by
  by_cases hcP : eigenAmpPlus aMinus aPlus p₀ = 0
  · let T : ℝ := 1
    let T_star : ℝ := (|vel0 p₀| / 2 * T + T) / 2
    have hv_lt1 : |vel0 p₀| < 1 := abs_vel0_lt_one' p₀
    have hT_star : T_star ∈ Ioo (|vel0 p₀| / 2 * T) T := by
      have hv_nn : 0 ≤ |vel0 p₀| := abs_nonneg _
      dsimp [T, T_star]; constructor <;> linarith
    obtain ⟨A, hA, M, hM, Ω_sp, hΩ_sp, hsp⟩ :=
      single_packet_pos_asymptotics_of_eigenAmpPlus_zero aMinus aPlus hnorm p₀ hcP hε hδ hσ
        zero_lt_one
    obtain ⟨A_st, _, B_st, _, hstat_all⟩ := stationary_phase_approx_complex_eps
    obtain ⟨Ω_st0, hΩ_st0, hstat_eps⟩ := hstat_all hp₀ zero_lt_one hσ
    let Ω₀ := max Ω_sp (max Ω_st0 (spaThreshold δ A_st B_st p₀ T σ))
    have hΩ₀ : 0 < Ω₀ := lt_of_lt_of_le hΩ_sp (le_max_left _ _)
    refine ⟨T, zero_lt_one, T_star, hT_star, M, hM, Ω₀, hΩ₀, fun {w} hw ↦ ?_⟩
    have hw_sp : Ω_sp < w := lt_of_le_of_lt (le_max_left _ _) hw
    have hw_st : max Ω_st0 (spaThreshold δ A_st B_st p₀ T σ) < w :=
      lt_of_le_of_lt (le_max_right _ _) hw
    obtain ⟨_, _, hspa, htyp, htraj⟩ := hsp hw_sp
    refine ⟨fun t ht s ↦ ⟨fun i ↦ hspa t ⟨(by positivity : 0 ≤ |vel0 p₀| / 2 * T).trans ht.1,
      ht.2⟩ s i, (hstat_eps hδ hnorm s hw_st ht).2⟩, Or.inr (Or.inl ⟨hcP, A, hA, htyp, htraj⟩)⟩
  · by_cases hcM : eigenAmpMinus aMinus aPlus p₀ = 0
    · let T : ℝ := 1
      let T_star : ℝ := (|vel0 p₀| / 2 * T + T) / 2
      have hv_lt1 : |vel0 p₀| < 1 := abs_vel0_lt_one' p₀
      have hT_star : T_star ∈ Ioo (|vel0 p₀| / 2 * T) T := by
        have hv_nn : 0 ≤ |vel0 p₀| := abs_nonneg _
        dsimp [T, T_star]; constructor <;> linarith
      obtain ⟨A, hA, M, hM, Ω_sp, hΩ_sp, hsp⟩ :=
        single_packet_neg_asymptotics_of_eigenAmpMinus_zero aMinus aPlus hnorm p₀ hcM hε hδ hσ
          zero_lt_one
      obtain ⟨A_st, _, B_st, _, hstat_all⟩ := stationary_phase_approx_complex_eps
      obtain ⟨Ω_st0, hΩ_st0, hstat_eps⟩ := hstat_all hp₀ zero_lt_one hσ
      let Ω₀ := max Ω_sp (max Ω_st0 (spaThreshold δ A_st B_st p₀ T σ))
      have hΩ₀ : 0 < Ω₀ := lt_of_lt_of_le hΩ_sp (le_max_left _ _)
      refine ⟨T, zero_lt_one, T_star, hT_star, M, hM, Ω₀, hΩ₀, fun {w} hw ↦ ?_⟩
      have hw_sp : Ω_sp < w := lt_of_le_of_lt (le_max_left _ _) hw
      have hw_st : max Ω_st0 (spaThreshold δ A_st B_st p₀ T σ) < w :=
        lt_of_le_of_lt (le_max_right _ _) hw
      obtain ⟨_, _, hspa, htyp, htraj⟩ := hsp hw_sp
      refine ⟨fun t ht s ↦ ⟨fun i ↦ hspa t ⟨(by positivity : 0 ≤ |vel0 p₀| / 2 * T).trans ht.1,
        ht.2⟩ s i, (hstat_eps hδ hnorm s hw_st ht).2⟩, Or.inr (Or.inr ⟨hcM, A, hA, htyp, htraj⟩)⟩
    · obtain ⟨T, hT, T_star, hT_star, M, hM, Ω₀, hΩ₀, hmain⟩ :=
        thm_main_two_packet aMinus aPlus hnorm hcM hcP hε hδ hp₀ hσ
      refine ⟨T, hT, T_star, hT_star, M, hM, Ω₀, hΩ₀, fun {w} hw ↦ ?_⟩
      exact ⟨(hmain hw).1, Or.inl ⟨hcM, hcP, (hmain hw).2⟩⟩

/-- **Theorem 2.1** for all mixed real chiral-angle initial packets
`psiMixedInit ϑ w p₀ σ` (`ϑ : ℝ`), specializing `thm_main` to `(cos (ϑ / 2), sin (ϑ / 2))`. -/
theorem thm_main_mixed {ε δ p₀ σ : ℝ} (ϑ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hp₀ : p₀ ≠ 0)
    (hσ : 0 < σ) :
    ∃ T > 0, ∃ T_star ∈ Ioo (|vel0 p₀| / 2 * T) T, ∃ M > 0, ∃ Ω₀ > 0,
      ∀ {w : ℝ}, Ω₀ < w →
        let ψ₀ := psiMixedInit ϑ w p₀ σ
        let ψ := diracBesselSmooth w ψ₀
        let U := spaUMixed ϑ w p₀ σ
        (∀ t ∈ Icc (|vel0 p₀| / 2 * T) T, ∀ s : ℝ,
          (∀ i : Fin 2, ‖ψ t s i - U t s i‖ < δ) ∧
          besselFirstZero * energy0 p₀ < w * t) ∧
        ((eigenAmpMinus (Real.cos (ϑ / 2) : ℂ) (Real.sin (ϑ / 2) : ℂ) p₀ ≠ 0 ∧
            eigenAmpPlus (Real.cos (ϑ / 2) : ℂ) (Real.sin (ϑ / 2) : ℂ) p₀ ≠ 0 ∧
            ∃ A > 0, ∃ qm₀ qp₀ : ℝ, -A * σ < qm₀ ∧ qm₀ < qp₀ ∧ qp₀ < A * σ ∧
              IsQuantumTypicalWithin ψ₀ ε
                (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) qm₀ ∪ Ioo qp₀ (A * σ)) ∧
              ∀ q₀ ∈ Ioo (-A * σ) qm₀ ∪ Ioo qp₀ (A * σ),
                TwoPacketTrajectoryAsymptoticsComplex ψ U
                  (Real.cos (ϑ / 2) : ℂ) (Real.sin (ϑ / 2) : ℂ) p₀ σ M T T_star δ qp₀ q₀) ∨
          (eigenAmpPlus (Real.cos (ϑ / 2) : ℂ) (Real.sin (ϑ / 2) : ℂ) p₀ = 0 ∧
            ∃ A > 0, IsQuantumTypicalWithin ψ₀ ε (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) (A * σ)) ∧
              ∀ q₀ ∈ Ioo (-A * σ) (A * σ),
                SinglePacketTrajectoryAsymptotics ψ p₀ M T δ (vel0 p₀) (energy0 p₀) q₀) ∨
          (eigenAmpMinus (Real.cos (ϑ / 2) : ℂ) (Real.sin (ϑ / 2) : ℂ) p₀ = 0 ∧
            ∃ A > 0, IsQuantumTypicalWithin ψ₀ ε (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) (A * σ)) ∧
              ∀ q₀ ∈ Ioo (-A * σ) (A * σ),
                SinglePacketTrajectoryAsymptotics ψ p₀ M T δ (-vel0 p₀) (-energy0 p₀) q₀)) := by
  have hnorm : ‖(Real.cos (ϑ / 2) : ℂ)‖ ^ 2 + ‖(Real.sin (ϑ / 2) : ℂ)‖ ^ 2 = 1 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  obtain ⟨T, hT, T_star, hT_star, M, hM, Ω₀, hΩ₀, hmain⟩ :=
    thm_main (Real.cos (ϑ / 2) : ℂ) (Real.sin (ϑ / 2) : ℂ) hnorm hε hδ hp₀ hσ
  refine ⟨T, hT, T_star, hT_star, M, hM, Ω₀, hΩ₀, fun {w} hw ↦ ?_⟩
  have hψ₀ : psiMixedInit ϑ w p₀ σ =
      psiComplexInit (Real.cos (ϑ / 2) : ℂ) (Real.sin (ϑ / 2) : ℂ) w p₀ σ :=
    psiMixedInit_eq_psiComplexInit ϑ w p₀ σ
  have hU : spaUMixed ϑ w p₀ σ =
      spaUComplex (Real.cos (ϑ / 2) : ℂ) (Real.sin (ϑ / 2) : ℂ) w p₀ σ :=
    funext fun t ↦ funext fun s ↦ spaUMixed_eq_spaUComplex ϑ w p₀ σ t s
  simpa only [← hψ₀, ← hU] using hmain hw

/-- Specialization of `thm_main_two_packet` to the chiral-basis initial packet
`psiMixedInit 0 w p₀ σ` (`aMinus = 1, aPlus = 0`, `spaUPos`), where `ϑ = 0` and the generalized
hyperbola barriers reduce to `hyperbolaSPlus` and `hyperbolaSMinus`. -/
theorem thm_main_chiral_pos {ε δ p₀ σ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hp₀ : p₀ ≠ 0) (hσ : 0 < σ) :
    ∃ T > 0, ∃ T_star ∈ Ioo (|vel0 p₀| / 2 * T) T, ∃ M > 0, ∃ Ω₀ > 0,
      ∀ {w : ℝ}, Ω₀ < w →
        let ψ := diracBesselSmooth w (psiMixedInit 0 w p₀ σ)
        let U := spaUPos w p₀ σ
        (∀ t ∈ Icc (|vel0 p₀| / 2 * T) T, ∀ s : ℝ,
          (∀ i : Fin 2, ‖ψ t s i - U t s i‖ < δ) ∧
          besselFirstZero * energy0 p₀ < w * t) ∧
        ∃ A > 0, ∃ qm₀ qp₀ : ℝ, -A * σ < qm₀ ∧ qm₀ < qp₀ ∧ qp₀ < A * σ ∧
          IsQuantumTypicalWithin (psiMixedInit 0 w p₀ σ) ε
            (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) qm₀ ∪ Ioo qp₀ (A * σ)) ∧
          ∀ q₀ ∈ Ioo (-A * σ) qm₀ ∪ Ioo qp₀ (A * σ),
            TwoPacketTrajectoryAsymptotics ψ U p₀ σ M T T_star δ qp₀ q₀ := by
  have hnorm : ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by norm_num
  have hE := energy0_pos' p₀
  have hlt := abs_lt.mp (abs_lt_energy0' p₀)
  have hcM : eigenAmpMinus 1 0 p₀ ≠ 0 := by
    change (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * 1 + (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * 0 ≠ 0
    rw [mul_one, mul_zero, add_zero]
    exact Complex.ofReal_ne_zero.mpr (by
      intro h0
      have hsq : Real.cos (thetaPos 1 p₀ / 2) ^ 2 = 0 := by rw [h0]; norm_num
      rw [cos_half_thetaPos_one_sq] at hsq
      have hpos : 0 < (energy0 p₀ + p₀) / (2 * energy0 p₀) := div_pos (by linarith) (by positivity)
      linarith)
  have hcP : eigenAmpPlus 1 0 p₀ ≠ 0 := by
    change (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * 1 - (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * 0 ≠ 0
    rw [mul_one, mul_zero, sub_zero]
    exact Complex.ofReal_ne_zero.mpr (by
      intro h0
      have hsq : Real.sin (thetaPos 1 p₀ / 2) ^ 2 = 0 := by rw [h0]; norm_num
      rw [sin_half_thetaPos_one_sq] at hsq
      have hpos : 0 < (energy0 p₀ - p₀) / (2 * energy0 p₀) := div_pos (by linarith) (by positivity)
      linarith)
  obtain ⟨T, hT, T_star, hT_star, M, hM, Ω₀, hΩ₀, hmain⟩ :=
    thm_main_two_packet (1 : ℂ) (0 : ℂ) hnorm hcM hcP hε hδ hp₀ hσ
  refine ⟨T, hT, T_star, hT_star, M, hM, Ω₀, hΩ₀, fun {w} hw ↦ ?_⟩
  have hψ₀ : psiMixedInit 0 w p₀ σ = psiComplexInit 1 0 w p₀ σ := by
    rw [psiMixedInit_eq_psiComplexInit]; simp
  have hU : spaUPos w p₀ σ = spaUComplex 1 0 w p₀ σ :=
    funext fun t ↦ funext fun s ↦ spaUPos_eq_spaUComplex w p₀ σ t s
  obtain ⟨hspa, A, hA, qm₀, qp₀, hqm, hmp, hqp, htyp, htraj⟩ := hmain hw
  refine ⟨by simpa only [← hψ₀, ← hU] using hspa,
    A, hA, qm₀, qp₀, hqm, hmp, hqp, by simpa only [← hψ₀] using htyp, fun q₀ hq₀ ↦ ?_⟩
  have htr := htraj q₀ hq₀
  simpa only [TwoPacketTrajectoryAsymptoticsComplex, TwoPacketTrajectoryAsymptotics,
    ← hψ₀, ← hU, genHyperbolaSPlus_chiral hp₀, genHyperbolaSMinus_chiral hp₀] using htr

end Papers.arxiv_2512_21423
