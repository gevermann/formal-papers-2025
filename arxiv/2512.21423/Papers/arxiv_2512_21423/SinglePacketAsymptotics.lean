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
public import Papers.arxiv_2512_21423.TrajectoryStability

import Papers.arxiv_2512_21423.Barriers
import Papers.arxiv_2512_21423.BlochAndPackets
import Papers.arxiv_2512_21423.DiracCauchy
import Papers.arxiv_2512_21423.StationaryPhase
import Papers.arxiv_2512_21423.Trajectories
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Single-Packet Asymptotics for Positive- and Negative-Energy Eigenspinor Packets

Formalizes single-packet asymptotics (`arXiv:2512.21423v2`, §2.4 eq. (34) and §3.2 Remark
`\label{Ufull}`, lines 512–514) under standard Lean axioms. Whenever either eigenspinor
projection vanishes (`eigenAmpPlus aMinus aPlus p₀ = 0` for positive energy, or
`eigenAmpMinus aMinus aPlus p₀ = 0` for negative energy) on normalized complex initial data
`psiComplexInit aMinus aPlus w p₀ σ`, the initial wave packet is a unit-modulus scalar multiple of
`energyPacketPos` or `energyPacketNeg`, its SPA `spaUComplex` reduces to a single constant-velocity
packet (`+vel0 p₀` with energy `+energy0 p₀`, or `-vel0 p₀` with energy `-energy0 p₀`), and for
any `ε, δ, σ, T > 0` and `w > Ω₀`, every Bohmian trajectory starting in the `ε`-typical core
`(-Aσ, Aσ)` tracks `q(t') + v_lim (t - t')` within `δ |t - t'|` on all of `[0, T]` with no
splitting.

## Main declarations

- `SinglePacketTrajectoryAsymptotics`: uniform trajectory, velocity, momentum, energy, and
  linear-drift asymptotics predicate on `[0, T]`.
- `single_packet_pos_asymptotics_of_eigenAmpPlus_zero`: single-packet asymptotics for arbitrary
  normalized complex spinor packets with `eigenAmpPlus aMinus aPlus p₀ = 0`.
- `single_packet_neg_asymptotics_of_eigenAmpMinus_zero`: single-packet asymptotics for arbitrary
  normalized complex spinor packets with `eigenAmpMinus aMinus aPlus p₀ = 0` (§3.2 Remark
  `\label{Ufull}`, lines 512–514).
- `energyPacketPos_single_packet_asymptotics`: specialization to `energyPacketPos w (w * p₀) σ`.
- `energyPacketNeg_single_packet_asymptotics`: specialization to `energyPacketNeg w (w * p₀) σ`.
-/

public noncomputable section

namespace Papers.arxiv_2512_21423

open Complex (I)
open Filter MeasureTheory Real Set
open scoped ContDiff Real Topology

/-- Uniform single-packet Bohmian trajectory, velocity, momentum, energy, and linear-drift
asymptotics predicate on `[0, T]` with limiting velocity `v_lim` and energy `E_lim`. -/
abbrev SinglePacketTrajectoryAsymptotics (ψ : ℝ → ℝ → Fin 2 → ℂ)
    (p₀ M T δ v_lim E_lim q₀ : ℝ) : Prop :=
  let q := bohmTrajectory ψ M T 0 q₀
  (ContinuousOn q (Icc 0 T) ∧ q 0 = q₀ ∧
    (∀ t ∈ Icc 0 T, |q t| ≤ M ∧ 0 < diracDensity (ψ t (q t))) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt q (bohmVelocity (ψ t (q t))) t)) ∧
  (∀ t ∈ Icc 0 T,
    |bohmVelocity (ψ t (q t)) - v_lim| < δ ∧
    |bohmMomentumSpinor 1 (ψ t (q t)) - p₀| < δ ∧
    |bohmEnergySpinor 1 (ψ t (q t)) - E_lim| < δ) ∧
  (∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, |q t - (q t' + v_lim * (t - t'))| ≤ δ * |t - t'|)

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

private lemma abs_div_sub_div_le' {N D a b η₁ η₂ : ℝ} (hb : b ≠ 0)
    (hN : |N - a| ≤ η₁) (hD : |D - b| ≤ η₂) (hD_small : η₂ ≤ |b| / 2) :
    |b| / 2 ≤ |D| ∧ |N / D - a / b| ≤ 2 * η₁ / |b| + 2 * |a| * η₂ / b ^ 2 := by
  have hD_lb : |b| / 2 ≤ |D| := by linarith [abs_sub_abs_le_abs_sub b D, abs_sub_comm b D ▸ hD]
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have hD_pos : 0 < |D| := lt_of_lt_of_le (half_pos hb_pos) hD_lb
  have hD_ne : D ≠ 0 := abs_pos.mp hD_pos
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  refine ⟨hD_lb, ?_⟩
  rw [show N / D - a / b = ((N - a) * b - a * (D - b)) / (D * b) by field_simp [hD_ne, hb]; ring,
    abs_div, abs_mul]
  have hnum : |(N - a) * b - a * (D - b)| ≤ η₁ * |b| + |a| * η₂ :=
    (abs_sub _ _).trans <| by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hN (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hD (abs_nonneg _))
  have hη₁ : 0 ≤ η₁ := (abs_nonneg _).trans hN
  have hη₂ : 0 ≤ η₂ := (abs_nonneg _).trans hD
  have hden : b ^ 2 / 2 ≤ |D| * |b| := by nlinarith [abs_nonneg b, sq_abs b]
  refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
  rw [← sq_abs b]; field_simp [hb_pos.ne']

private lemma single_ratios_close_of_perturbation {U V : Fin 2 → ℂ} {ε δ_ρ C d_min : ℝ}
    (hε : 0 ≤ ε) (hC : 0 < C) (hεC : ε ≤ C) (hV0 : ‖V 0‖ ≤ ε) (hV1 : ‖V 1‖ ≤ ε)
    (hU_lb : δ_ρ ≤ diracDensity U) (hU_ub : diracDensity U ≤ 2 * C ^ 2)
    (hK_lb : d_min ≤ |2 * (U 0 * starRingEnd ℂ (U 1)).re|) (hd_pos : 0 < d_min)
    (hsmall_ρ : 4 * C * ε < δ_ρ) (hsmall_K : 6 * C * ε ≤ d_min / 2) :
    0 < diracDensity (U + V) ∧
    |bohmVelocity (U + V) - bohmVelocity U| ≤ 2 * (ε + 2 * C) * ε / (δ_ρ - 4 * C * ε) ∧
    |bohmMomentumSpinor 1 (U + V) - bohmMomentumSpinor 1 U| ≤
      20 * C * ε / d_min + 24 * C ^ 3 * ε / d_min ^ 2 ∧
    |bohmEnergySpinor 1 (U + V) - bohmEnergySpinor 1 U| ≤
      20 * C * ε / d_min + 24 * C ^ 3 * ε / d_min ^ 2 := by
  obtain ⟨hρ_pos, hv_err⟩ := bohmVelocity_sub_le hε hC hV0 hV1 hU_lb hU_ub hsmall_ρ
  have hU_sum : ‖U 0‖ + ‖U 1‖ ≤ 2 * C := le_of_sq_le_sq
    (by nlinarith [sq_nonneg (‖U 0‖ - ‖U 1‖), diracDensity_def U ▸ hU_ub]) (by positivity)
  have hU_norms : ‖U 0‖ ≤ 2 * C ∧ ‖U 1‖ ≤ 2 * C :=
    ⟨by linarith [norm_nonneg (U 1)], by linarith [norm_nonneg (U 0)]⟩
  have hsq_diff (i : Fin 2) : |‖(U + V) i‖ ^ 2 - ‖U i‖ ^ 2| ≤ 5 * C * ε := by
    have hi : ‖V i‖ ≤ ε := by fin_cases i <;> assumption
    have h1 : |‖U i + V i‖ - ‖U i‖| ≤ ε :=
      (abs_norm_sub_norm_le (U i + V i) (U i)).trans (by simpa using hi)
    have h2 : ‖U i + V i‖ + ‖U i‖ ≤ 2 * ‖U i‖ + ε := by linarith [norm_add_le (U i) (V i)]
    change |‖U i + V i‖ ^ 2 - ‖U i‖ ^ 2| ≤ 5 * C * ε
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hUi : ‖U i‖ ≤ 2 * C := by fin_cases i <;> [exact hU_norms.1; exact hU_norms.2]
    exact (mul_le_mul h2 h1 (abs_nonneg _) (by positivity)).trans (by nlinarith)
  have hρ_diff : |diracDensity (U + V) - diracDensity U| ≤ 10 * C * ε := by
    rw [diracDensity_def, diracDensity_def,
      show (‖(U + V) 0‖ ^ 2 + ‖(U + V) 1‖ ^ 2) - (‖U 0‖ ^ 2 + ‖U 1‖ ^ 2) =
        (‖(U + V) 0‖ ^ 2 - ‖U 0‖ ^ 2) + (‖(U + V) 1‖ ^ 2 - ‖U 1‖ ^ 2) by ring]
    exact (abs_add_le _ _).trans (by linarith [hsq_diff 0, hsq_diff 1])
  have hJ_diff : |diracCurrent (U + V) - diracCurrent U| ≤ 10 * C * ε := by
    rw [diracCurrent_def, diracCurrent_def,
      show (‖(U + V) 0‖ ^ 2 - ‖(U + V) 1‖ ^ 2) - (‖U 0‖ ^ 2 - ‖U 1‖ ^ 2) =
        (‖(U + V) 0‖ ^ 2 - ‖U 0‖ ^ 2) - (‖(U + V) 1‖ ^ 2 - ‖U 1‖ ^ 2) by ring]
    exact (abs_sub _ _).trans (by linarith [hsq_diff 0, hsq_diff 1])
  have hK_diff : |2 * ((U + V) 0 * starRingEnd ℂ ((U + V) 1)).re -
      2 * (U 0 * starRingEnd ℂ (U 1)).re| ≤ 6 * C * ε := by
    have hdiff : (U 0 + V 0) * starRingEnd ℂ (U 1 + V 1) - U 0 * starRingEnd ℂ (U 1) =
        (U 0 * starRingEnd ℂ (V 1) + V 0 * starRingEnd ℂ (U 1)) +
          V 0 * starRingEnd ℂ (V 1) := by
      simp only [map_add]; ring
    have hnrm1 : ‖U 0 * starRingEnd ℂ (V 1) + V 0 * starRingEnd ℂ (U 1)‖ ≤ 2 * C * ε := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
      nlinarith [norm_nonneg (U 0), norm_nonneg (U 1)]
    have hnrm2 : ‖V 0 * starRingEnd ℂ (V 1)‖ ≤ C * ε := by
      rw [norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg (V 0), norm_nonneg (V 1)]
    have hnrm : ‖(U 0 + V 0) * starRingEnd ℂ (U 1 + V 1) - U 0 * starRingEnd ℂ (U 1)‖ ≤
        3 * C * ε := by rw [hdiff]; exact (norm_add_le _ _).trans (by linarith)
    rw [show 2 * ((U + V) 0 * starRingEnd ℂ ((U + V) 1)).re -
        2 * (U 0 * starRingEnd ℂ (U 1)).re =
        2 * ((U 0 + V 0) * starRingEnd ℂ (U 1 + V 1) - U 0 * starRingEnd ℂ (U 1)).re by
        simp only [Pi.add_apply, Complex.sub_re]; ring, abs_mul, abs_of_pos zero_lt_two]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hnrm)
      zero_le_two).trans_eq (by ring)
  let KU := 2 * (U 0 * starRingEnd ℂ (U 1)).re
  have hKU_ne : KU ≠ 0 := abs_pos.mp (lt_of_lt_of_le hd_pos hK_lb)
  have hK_sm' : 6 * C * ε ≤ |KU| / 2 := hsmall_K.trans (by linarith)
  obtain ⟨_, hp_err⟩ := abs_div_sub_div_le' hKU_ne hJ_diff hK_diff hK_sm'
  obtain ⟨_, he_err⟩ := abs_div_sub_div_le' hKU_ne hρ_diff hK_diff hK_sm'
  have hdiv_step (a : ℝ) (ha : |a| ≤ 2 * C ^ 2) :
      2 * (10 * C * ε) / |KU| + 2 * |a| * (6 * C * ε) / KU ^ 2 ≤
        20 * C * ε / d_min + 24 * C ^ 3 * ε / d_min ^ 2 := by
    have hsq : d_min ^ 2 ≤ KU ^ 2 := by
      rw [← sq_abs KU]; exact pow_le_pow_left₀ hd_pos.le hK_lb 2
    have h1 : 2 * (10 * C * ε) / |KU| ≤ 20 * C * ε / d_min :=
      (by ring : 2 * (10 * C * ε) / |KU| = 20 * C * ε / |KU|) ▸
        div_le_div_of_nonneg_left (by positivity) hd_pos hK_lb
    have hm : 2 * |a| * (6 * C * ε) ≤ 24 * C ^ 3 * ε :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha zero_le_two)
        (by positivity)).trans_eq (by ring)
    exact add_le_add h1 (div_le_div₀ (by positivity) hm (sq_pos_of_pos hd_pos) hsq)
  rw [bohmMomentumSpinor_def, bohmMomentumSpinor_def, one_mul, one_mul,
    bohmEnergySpinor_def, bohmEnergySpinor_def, one_mul, one_mul]
  exact ⟨hρ_pos, hv_err,
    hp_err.trans (hdiv_step _ ((abs_diracCurrent_le_diracDensity U).trans hU_ub)),
    he_err.trans (hdiv_step _ ((abs_of_nonneg (diracDensity_nonneg U)).symm ▸ hU_ub))⟩

private lemma diracHamiltonianOp_const_mul (c : ℂ) (hbar m : ℝ) (ψ : ℝ → Fin 2 → ℂ) (s : ℝ)
    (i : Fin 2) :
    diracHamiltonianOp hbar m (fun x j ↦ c * ψ x j) s i =
      c * diracHamiltonianOp hbar m ψ s i := by
  fin_cases i
  · simp only [Fin.zero_eta, diracHamiltonianOp_zero, momentumOp_def, deriv_const_mul_field]
    ring
  · simp only [Fin.mk_one, diracHamiltonianOp_one, momentumOp_def, deriv_const_mul_field]
    ring

private lemma spinorL2Inner_const_mul {c : ℂ} (hc : ‖c‖ = 1) (ψ φ : ℝ → Fin 2 → ℂ) :
    spinorL2Inner (fun s i ↦ c * ψ s i) (fun s i ↦ c * φ s i) = spinorL2Inner ψ φ := by
  have hcc : starRingEnd ℂ c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one]
  rw [spinorL2Inner_def, spinorL2Inner_def]
  congr 1; ext s
  simp only [map_mul]
  linear_combination (starRingEnd ℂ (ψ s 0) * φ s 0 + starRingEnd ℂ (ψ s 1) * φ s 1) * hcc

private lemma eigenAmpMinus_def' (aMinus aPlus : ℂ) (p₀ : ℝ) :
    eigenAmpMinus aMinus aPlus p₀ =
      (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * aMinus +
        (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * aPlus := rfl

private lemma eigenAmpPlus_def' (aMinus aPlus : ℂ) (p₀ : ℝ) :
    eigenAmpPlus aMinus aPlus p₀ =
      (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * aMinus -
        (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * aPlus := rfl

private lemma rightPacketAmp_def' (aMinus aPlus : ℂ) (p₀ : ℝ) :
    rightPacketAmp aMinus aPlus p₀ =
      if 0 < p₀ then eigenAmpMinus aMinus aPlus p₀ else eigenAmpPlus aMinus aPlus p₀ := rfl

private lemma leftPacketAmp_def' (aMinus aPlus : ℂ) (p₀ : ℝ) :
    leftPacketAmp aMinus aPlus p₀ =
      if 0 < p₀ then eigenAmpPlus aMinus aPlus p₀ else eigenAmpMinus aMinus aPlus p₀ := rfl

private lemma aMinus_aPlus_of_eigenAmp (aMinus aPlus : ℂ) (p₀ : ℝ) :
    aMinus = (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * eigenAmpMinus aMinus aPlus p₀ +
        (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * eigenAmpPlus aMinus aPlus p₀ ∧
    aPlus = (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * eigenAmpMinus aMinus aPlus p₀ -
        (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * eigenAmpPlus aMinus aPlus p₀ := by
  have h1 : (Real.cos (thetaPos 1 p₀ / 2) : ℂ) ^ 2 +
      (Real.sin (thetaPos 1 p₀ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (thetaPos 1 p₀ / 2)
  rw [eigenAmpMinus_def', eigenAmpPlus_def']
  constructor
  · linear_combination -aMinus * h1
  · linear_combination -aPlus * h1

private lemma norm_eigenAmpMinus_of_zero {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {p₀ : ℝ}
    (hcP : eigenAmpPlus aMinus aPlus p₀ = 0) :
    ‖eigenAmpMinus aMinus aPlus p₀‖ = 1 := by
  have hsq : ‖eigenAmpMinus aMinus aPlus p₀‖ ^ 2 = 1 := by
    have h := norm_sq_eigenAmp_add aMinus aPlus p₀
    rw [hcP, norm_zero, zero_pow two_ne_zero, add_zero, hnorm] at h
    exact h
  nlinarith [norm_nonneg (eigenAmpMinus aMinus aPlus p₀)]

private lemma norm_eigenAmpPlus_of_zero {aMinus aPlus : ℂ}
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {p₀ : ℝ}
    (hcM : eigenAmpMinus aMinus aPlus p₀ = 0) :
    ‖eigenAmpPlus aMinus aPlus p₀‖ = 1 := by
  have hsq : ‖eigenAmpPlus aMinus aPlus p₀‖ ^ 2 = 1 := by
    have h := norm_sq_eigenAmp_add aMinus aPlus p₀
    rw [hcM, norm_zero, zero_pow two_ne_zero, zero_add, hnorm] at h
    exact h
  nlinarith [norm_nonneg (eigenAmpPlus aMinus aPlus p₀)]

private lemma psiComplexInit_eq_const_mul_energyPacketPos {aMinus aPlus : ℂ} {w : ℝ} (hw : 0 < w)
    (p₀ σ : ℝ) (hcP : eigenAmpPlus aMinus aPlus p₀ = 0) (s : ℝ) (i : Fin 2) :
    psiComplexInit aMinus aPlus w p₀ σ s i =
      eigenAmpMinus aMinus aPlus p₀ * energyPacketPos w (w * p₀) σ s i := by
  obtain ⟨haM, haP⟩ := aMinus_aPlus_of_eigenAmp aMinus aPlus p₀
  rw [hcP, mul_zero, add_zero] at haM
  rw [hcP, mul_zero, sub_zero] at haP
  have heq : energyPacketPos w (w * p₀) σ s =
      psiComplexInit (Real.cos (thetaPos 1 p₀ / 2) : ℂ)
        (Real.sin (thetaPos 1 p₀ / 2) : ℂ) w p₀ σ s := by
    rw [← psiMixedInit_thetaPos_eq_energyPacketPos hw p₀ σ s, psiMixedInit_eq_psiComplexInit]
  rw [heq]
  fin_cases i
  · simp only [Fin.zero_eta, psiComplexInit_zero]; conv_lhs => rw [haM]
    ring
  · simp only [Fin.mk_one, psiComplexInit_one]; conv_lhs => rw [haP]
    ring

private lemma psiComplexInit_eq_const_mul_energyPacketNeg {aMinus aPlus : ℂ} {w : ℝ} (hw : 0 < w)
    (p₀ σ : ℝ) (hcM : eigenAmpMinus aMinus aPlus p₀ = 0) (s : ℝ) (i : Fin 2) :
    psiComplexInit aMinus aPlus w p₀ σ s i =
      (-I * eigenAmpPlus aMinus aPlus p₀) * energyPacketNeg w (w * p₀) σ s i := by
  obtain ⟨haM, haP⟩ := aMinus_aPlus_of_eigenAmp aMinus aPlus p₀
  rw [hcM, mul_zero, zero_add] at haM
  rw [hcM, mul_zero, zero_sub] at haP
  rw [(psiComplexInit_energyPacketNeg_eq hw p₀ σ s).symm]
  fin_cases i
  · simp only [Fin.zero_eta, psiComplexInit_zero]; conv_lhs => rw [haM]
    ring_nf; rw [Complex.I_sq]; ring
  · simp only [Fin.mk_one, psiComplexInit_one]; conv_lhs => rw [haP]
    ring_nf; rw [Complex.I_sq]; ring

private lemma spaUComplex_pos_ratios {aMinus aPlus : ℂ} (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1)
    {p₀ σ : ℝ} (hp : eigenAmpPlus aMinus aPlus p₀ = 0) (hσ : 0 < σ) (w t s : ℝ) :
    let U := spaUComplex aMinus aPlus w p₀ σ t s
    let fM := gaussianAmp σ (s - vel0 p₀ * t)
    diracDensity U = fM ^ 2 ∧
    |2 * (U 0 * starRingEnd ℂ (U 1)).re| = (energy0 p₀)⁻¹ * fM ^ 2 ∧
    bohmVelocity U = vel0 p₀ ∧
    bohmMomentumSpinor 1 U = p₀ ∧
    bohmEnergySpinor 1 U = energy0 p₀ := by
  intro U fM
  have hcM : ‖eigenAmpMinus aMinus aPlus p₀‖ = 1 := norm_eigenAmpMinus_of_zero hnorm hp
  have hUρ : diracDensity U = fM ^ 2 := by
    dsimp only [U, fM]
    rw [diracDensity_spaUComplex, hp, hcM, norm_zero, zero_pow two_ne_zero, one_pow]
    ring
  obtain ⟨_, hJ0, hK0⟩ := spaUComplex_formulas aMinus aPlus w p₀ σ t s
  have hUJ : diracCurrent U = vel0 p₀ * fM ^ 2 := by
    dsimp only [U, fM] at hJ0 ⊢
    rw [hJ0, hp, zero_mul, mul_zero, Complex.zero_re, mul_zero, add_zero, rightPacketAmp_def',
      leftPacketAmp_def']
    by_cases hp0 : 0 < p₀
    · simp only [hp0, ↓reduceIte, hcM, one_pow, hp, norm_zero, zero_pow two_ne_zero, zero_mul,
        sub_zero, one_mul, abs_of_pos (vel0_pos hp0)]
    · have hv : |vel0 p₀| = -vel0 p₀ :=
        abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp0) (energy0_pos' p₀).le)
      simp only [hp0, ↓reduceIte, hp, norm_zero, zero_pow two_ne_zero, zero_mul, hcM, one_pow,
        one_mul, zero_sub, hv, neg_mul, sub_neg_eq_add]
      ring
  have hUK : 2 * (U 0 * starRingEnd ℂ (U 1)).re = (energy0 p₀)⁻¹ * fM ^ 2 := by
    dsimp only [U, fM] at hK0 ⊢
    rw [hK0, hp, zero_mul, mul_zero, Complex.zero_re, mul_zero, sub_zero, hcM, one_pow,
      norm_zero, zero_pow two_ne_zero, zero_mul, sub_zero, one_mul]
  have hf_ne : fM ≠ 0 := (gaussianAmp_pos hσ _).ne'
  have hE_ne : energy0 p₀ ≠ 0 := (energy0_pos' p₀).ne'
  refine ⟨hUρ, ?_, ?_, ?_, ?_⟩
  · rw [hUK, abs_mul, abs_of_pos (inv_pos.mpr (energy0_pos' p₀)), abs_of_nonneg (sq_nonneg _)]
  · rw [bohmVelocity_def, ← diracCurrent_def, ← diracDensity_def, hUJ, hUρ]
    field_simp [hf_ne]
  · rw [bohmMomentumSpinor_def, hUJ, hUK, one_mul, show vel0 p₀ = p₀ / energy0 p₀ from rfl]
    field_simp [hf_ne, hE_ne]
  · rw [bohmEnergySpinor_def, hUρ, hUK, one_mul]
    field_simp [hf_ne, hE_ne]

private lemma spaUComplex_neg_ratios {aMinus aPlus : ℂ} (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1)
    {p₀ σ : ℝ} (hm : eigenAmpMinus aMinus aPlus p₀ = 0) (hσ : 0 < σ) (w t s : ℝ) :
    let U := spaUComplex aMinus aPlus w p₀ σ t s
    let fP := gaussianAmp σ (s - (-vel0 p₀) * t)
    diracDensity U = fP ^ 2 ∧
    |2 * (U 0 * starRingEnd ℂ (U 1)).re| = (energy0 p₀)⁻¹ * fP ^ 2 ∧
    bohmVelocity U = -vel0 p₀ ∧
    bohmMomentumSpinor 1 U = p₀ ∧
    bohmEnergySpinor 1 U = -energy0 p₀ := by
  intro U fP
  have hfP : fP = gaussianAmp σ (s + vel0 p₀ * t) := by
    dsimp only [fP]; rw [neg_mul, sub_neg_eq_add]
  have hcP : ‖eigenAmpPlus aMinus aPlus p₀‖ = 1 := norm_eigenAmpPlus_of_zero hnorm hm
  have hUρ : diracDensity U = fP ^ 2 := by
    dsimp only [U]
    rw [diracDensity_spaUComplex, hm, hcP, norm_zero, zero_pow two_ne_zero, one_pow, hfP]
    ring
  obtain ⟨_, hJ0, hK0⟩ := spaUComplex_formulas aMinus aPlus w p₀ σ t s
  have hUJ : diracCurrent U = -vel0 p₀ * fP ^ 2 := by
    dsimp only [U] at hJ0 ⊢
    rw [hJ0, hm, zero_mul, map_zero, zero_mul, Complex.zero_re, mul_zero, add_zero, hfP,
      rightPacketAmp_def', leftPacketAmp_def']
    by_cases hp0 : 0 < p₀
    · simp only [hp0, ↓reduceIte, hm, norm_zero, zero_pow two_ne_zero, zero_mul, hcP, one_pow,
        one_mul, zero_sub, abs_of_pos (vel0_pos hp0)]
      ring
    · have hv : |vel0 p₀| = -vel0 p₀ :=
        abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp0) (energy0_pos' p₀).le)
      simp only [hp0, ↓reduceIte, hcP, one_pow, hm, norm_zero, zero_pow two_ne_zero, zero_mul,
        sub_zero, one_mul, hv]
      ring
  have hUK : 2 * (U 0 * starRingEnd ℂ (U 1)).re = -(energy0 p₀)⁻¹ * fP ^ 2 := by
    dsimp only [U] at hK0 ⊢
    rw [hK0, hm, zero_mul, map_zero, zero_mul, Complex.zero_re, mul_zero, sub_zero, norm_zero,
      zero_pow two_ne_zero, zero_mul, hcP, one_pow, one_mul, zero_sub, hfP]
    ring
  have hf_ne : fP ≠ 0 := (gaussianAmp_pos hσ _).ne'
  have hE_ne : energy0 p₀ ≠ 0 := (energy0_pos' p₀).ne'
  refine ⟨hUρ, ?_, ?_, ?_, ?_⟩
  · rw [hUK, neg_mul, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr (energy0_pos' p₀)),
      abs_of_nonneg (sq_nonneg _)]
  · rw [bohmVelocity_def, ← diracCurrent_def, ← diracDensity_def, hUJ, hUρ]
    field_simp [hf_ne]
  · rw [bohmMomentumSpinor_def, hUJ, hUK, one_mul, show vel0 p₀ = p₀ / energy0 p₀ from rfl]
    field_simp [hf_ne, hE_ne]
  · rw [bohmEnergySpinor_def, hUρ, hUK, one_mul]
    field_simp [hf_ne, hE_ne]

private lemma single_packet_complex_core {ε δ σ T : ℝ} (aMinus aPlus : ℂ)
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) (p₀ v_lim E_lim : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hσ : 0 < σ) (hT : 0 < T) (hv_abs : |v_lim| < 1)
    (hU_ratios : ∀ w t s : ℝ,
      let U := spaUComplex aMinus aPlus w p₀ σ t s
      let f := gaussianAmp σ (s - v_lim * t)
      diracDensity U = f ^ 2 ∧
      |2 * (U 0 * starRingEnd ℂ (U 1)).re| = (energy0 p₀)⁻¹ * f ^ 2 ∧
      bohmVelocity U = v_lim ∧ bohmMomentumSpinor 1 U = p₀ ∧ bohmEnergySpinor 1 U = E_lim) :
    ∃ A > 0, ∃ M > 0, ∃ Ω₀ > 0, ∀ {w : ℝ}, Ω₀ < w →
      let ψ₀ := psiComplexInit aMinus aPlus w p₀ σ
      let ψ := diracBesselSmooth w ψ₀
      let U := spaUComplex aMinus aPlus w p₀ σ
      (∀ t s : ℝ, bohmVelocity (U t s) = v_lim ∧ bohmMomentumSpinor 1 (U t s) = p₀ ∧
        bohmEnergySpinor 1 (U t s) = E_lim) ∧
      (∀ t ∈ Icc 0 T, ∀ s : ℝ, ∀ i : Fin 2, ‖ψ t s i - U t s i‖ < δ) ∧
      IsQuantumTypicalWithin ψ₀ ε (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) (A * σ)) ∧
      ∀ q₀ ∈ Ioo (-A * σ) (A * σ),
        SinglePacketTrajectoryAsymptotics ψ p₀ M T δ v_lim E_lim q₀ := by
  obtain ⟨A, hA_pos, hA_tail⟩ := exists_gaussian_tail_cutoff hσ hε
  let R := A * σ + T
  let M := A * σ + T + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let E₀ := energy0 p₀
  have hE_pos : 0 < E₀ := energy0_pos' p₀
  let Cσ := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)
  have hC_pos : 0 < Cσ := by dsimp [Cσ]; positivity
  let δ_cone := gaussianAmp σ (R + T) ^ 2
  have hδc_pos : 0 < δ_cone := sq_pos_of_pos (gaussianAmp_pos hσ _)
  let δM := gaussianAmp σ (M + T) ^ 2
  have hδM_pos : 0 < δM := sq_pos_of_pos (gaussianAmp_pos hσ _)
  have hδM_le_cone : δM ≤ δ_cone := by
    refine pow_le_pow_left₀ (gaussianAmp_pos hσ _).le ?_ 2
    rw [gaussianAmp_def, gaussianAmp_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_
      (by positivity))) (by positivity)
    have hR0 : 0 ≤ R + T := by dsimp [R]; positivity
    exact neg_le_neg (pow_le_pow_left₀ hR0 (by dsimp [R, M]; linarith) 2)
  let d_min := δ_cone / E₀
  have hd_pos : 0 < d_min := by dsimp [d_min]; positivity
  let ε_rem := min Cσ (min δ (min (δM / (8 * Cσ)) (min (d_min / (12 * Cσ))
    (min (δ * δ_cone / (13 * Cσ)) (min (δ * d_min / (41 * Cσ))
      (δ * d_min ^ 2 / (49 * Cσ ^ 3)))))))
  have hε_pos : 0 < ε_rem := lt_min hC_pos (lt_min hδ (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  let N_rem := Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + T * σ ^ (-(5 / 2 : ℝ)))
  have hN_pos : 0 < N_rem := by dsimp [N_rem]; positivity
  let Ω₀ := N_rem / ε_rem
  have hΩ₀_pos : 0 < Ω₀ := div_pos hN_pos hε_pos
  refine ⟨A, hA_pos, M, hM_pos, Ω₀, hΩ₀_pos, fun {w} hw ↦ ?_⟩
  have hw_pos : 0 < w := hΩ₀_pos.trans hw
  have hN_lt : N_rem / w < ε_rem := (div_lt_iff₀ hw_pos).mpr (by
    have h1 := (div_lt_iff₀ hε_pos).mp hw; linarith [mul_comm w ε_rem])
  have hrem_pt : ∀ t ∈ Icc 0 T, ∀ s : ℝ, ∀ i : Fin 2,
      ‖diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t s i -
        spaUComplex aMinus aPlus w p₀ σ t s i‖ < ε_rem := fun t ht s i ↦ by
    rw [← diracBesselSol_eq_diracBesselSmooth w _ ht.1 s]
    have hbd := norm_diracBesselSol_psiComplexInit_sub_spaUComplex_le_sqrt_two hnorm hw_pos p₀ hσ
      ht.1 s i
    have hle : Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + t * σ ^ (-(5 / 2 : ℝ))) / w ≤ N_rem / w := by
      dsimp [N_rem]; gcongr; exact ht.2
    exact (hbd.trans hle).trans_lt hN_lt
  have hU_bds : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-M) M,
      let U := spaUComplex aMinus aPlus w p₀ σ t s
      gaussianAmp σ (M + T) ^ 2 ≤ diracDensity U ∧ diracDensity U ≤ 2 * Cσ ^ 2 := by
    intro t ht s hs U
    rw [show diracDensity U = diracDensity (spaUComplex aMinus aPlus w p₀ σ t s) from rfl,
      (hU_ratios w t s).1]
    have ht' : |v_lim * t| ≤ T := by
      rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [hv_abs, ht.1, ht.2]
    have hx : |s - v_lim * t| ≤ M + T :=
      (abs_sub s _).trans (add_le_add (abs_le.mpr hs) ht')
    refine ⟨pow_le_pow_left₀ (gaussianAmp_pos hσ _).le (by
      rw [gaussianAmp_def, gaussianAmp_def]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_
        (by positivity))) (by positivity)
      exact neg_le_neg (by simpa [sq_abs] using sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2)) 2,
      ?_⟩
    have hamp : gaussianAmp σ (s - v_lim * t) ≤ Cσ := by
      rw [gaussianAmp_def]
      exact mul_le_of_le_one_right hC_pos.le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hsq := pow_le_pow_left₀ (gaussianAmp_pos hσ _).le hamp 2
    linarith [sq_nonneg Cσ]
  have hU_cone : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-R) R,
      let U := spaUComplex aMinus aPlus w p₀ σ t s
      δ_cone ≤ diracDensity U ∧ diracDensity U ≤ 2 * Cσ ^ 2 ∧
      d_min ≤ |2 * (U 0 * starRingEnd ℂ (U 1)).re| := by
    intro t ht s hs U
    obtain ⟨hρ, hK_abs, _⟩ := hU_ratios w t s
    have hρ' : diracDensity U = gaussianAmp σ (s - v_lim * t) ^ 2 := hρ
    have hK' : |2 * (U 0 * starRingEnd ℂ (U 1)).re| =
        (energy0 p₀)⁻¹ * gaussianAmp σ (s - v_lim * t) ^ 2 := hK_abs
    have ht' : |v_lim * t| ≤ T := by
      rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [hv_abs, ht.1, ht.2]
    have hx : |s - v_lim * t| ≤ R + T :=
      (abs_sub s _).trans (add_le_add (abs_le.mpr hs) ht')
    have hδ_lb : δ_cone ≤ diracDensity U := by
      rw [hρ']
      exact pow_le_pow_left₀ (gaussianAmp_pos hσ _).le (by
        rw [gaussianAmp_def, gaussianAmp_def]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_
          (by positivity))) (by positivity)
        exact neg_le_neg (by simpa [sq_abs] using sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2)) 2
    have hamp : gaussianAmp σ (s - v_lim * t) ≤ Cσ := by
      rw [gaussianAmp_def]
      exact mul_le_of_le_one_right hC_pos.le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hsq : diracDensity U ≤ Cσ ^ 2 := by
      rw [hρ']; exact pow_le_pow_left₀ (gaussianAmp_pos hσ _).le hamp 2
    have hK_lb : d_min ≤ |2 * (U 0 * starRingEnd ℂ (U 1)).re| := by
      rw [hK', ← hρ', inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hδ_lb hE_pos.le
    exact ⟨hδ_lb, by linarith [sq_nonneg Cσ], hK_lb⟩
  have hpert_all : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-R) R,
      let ψ := diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ)
      0 < diracDensity (ψ t s) ∧
      |bohmVelocity (ψ t s) - v_lim| < δ ∧
      |bohmMomentumSpinor 1 (ψ t s) - p₀| < δ ∧
      |bohmEnergySpinor 1 (ψ t s) - E_lim| < δ := by
    intro t ht s hs ψ
    let U := spaUComplex aMinus aPlus w p₀ σ t s
    let V := ψ t s - U
    have hV (i : Fin 2) : ‖V i‖ ≤ ε_rem := (hrem_pt t ht s i).le
    have hU := hU_cone t ht s hs
    have hεC : ε_rem ≤ Cσ := min_le_left _ _
    have hsm_M2 : 4 * Cσ * ε_rem ≤ δM / 2 := by
      have h1 : ε_rem ≤ δM / (8 * Cσ) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (by field_simp [hC_pos.ne']; ring)
    have hsm_ρ : 4 * Cσ * ε_rem < δ_cone := by linarith
    have hsm_K : 6 * Cσ * ε_rem ≤ d_min / 2 := by
      have h1 : ε_rem ≤ d_min / (12 * Cσ) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (by field_simp [hC_pos.ne']; ring)
    have hpert := single_ratios_close_of_perturbation hε_pos.le hC_pos hεC (hV 0) (hV 1) hU.1
      hU.2.1 hU.2.2 hd_pos hsm_ρ hsm_K
    rw [show U + V = ψ t s by dsimp [V]; exact add_sub_cancel _ _] at hpert
    obtain ⟨_, _, hvU, hpU, heU⟩ := hU_ratios w t s
    rw [hvU, hpU, heU] at hpert
    have hv_lt : 2 * (ε_rem + 2 * Cσ) * ε_rem / (δ_cone - 4 * Cσ * ε_rem) < δ := by
      have h1 : ε_rem ≤ δ * δ_cone / (13 * Cσ) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      have h2 : 4 * Cσ * ε_rem ≤ δ_cone / 2 := by linarith
      have hdiv : 2 * (ε_rem + 2 * Cσ) * ε_rem / (δ_cone - 4 * Cσ * ε_rem) ≤
          6 * Cσ * ε_rem / (δ_cone / 2) :=
        div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by linarith)
      have hbd : 6 * Cσ * ε_rem / (δ_cone / 2) ≤ (12 / 13 : ℝ) * δ := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 12 * Cσ / δ_cone)
        calc 6 * Cσ * ε_rem / (δ_cone / 2) = (12 * Cσ / δ_cone) * ε_rem := by ring
          _ ≤ (12 * Cσ / δ_cone) * (δ * δ_cone / (13 * Cσ)) := hm
          _ = (12 / 13 : ℝ) * δ := by field_simp [hC_pos.ne', hδc_pos.ne']
      linarith
    have hpe_lt : 20 * Cσ * ε_rem / d_min + 24 * Cσ ^ 3 * ε_rem / d_min ^ 2 < δ := by
      have h1 : ε_rem ≤ δ * d_min / (41 * Cσ) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have h2 : ε_rem ≤ δ * d_min ^ 2 / (49 * Cσ ^ 3) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      have hb1 : 20 * Cσ * ε_rem / d_min ≤ (20 / 41 : ℝ) * δ := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 20 * Cσ / d_min)
        calc 20 * Cσ * ε_rem / d_min = (20 * Cσ / d_min) * ε_rem := by ring
          _ ≤ (20 * Cσ / d_min) * (δ * d_min / (41 * Cσ)) := hm
          _ = (20 / 41 : ℝ) * δ := by field_simp [hC_pos.ne', hd_pos.ne']
      have hb2 : 24 * Cσ ^ 3 * ε_rem / d_min ^ 2 ≤ (24 / 49 : ℝ) * δ := by
        have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 24 * Cσ ^ 3 / d_min ^ 2)
        calc 24 * Cσ ^ 3 * ε_rem / d_min ^ 2 = (24 * Cσ ^ 3 / d_min ^ 2) * ε_rem := by ring
          _ ≤ (24 * Cσ ^ 3 / d_min ^ 2) * (δ * d_min ^ 2 / (49 * Cσ ^ 3)) := hm
          _ = (24 / 49 : ℝ) * δ := by field_simp [hC_pos.ne', hd_pos.ne']
      linarith
    exact ⟨hpert.1, hpert.2.1.trans_lt hv_lt, hpert.2.2.1.trans_lt hpe_lt,
      hpert.2.2.2.trans_lt hpe_lt⟩
  let ψ₀ := psiComplexInit aMinus aPlus w p₀ σ
  let ψ := diracBesselSmooth w ψ₀
  have hψ_sm : ContDiff ℝ 1 (Function.uncurry ψ) :=
    contDiff_diracBesselSmooth_psiComplexInit aMinus aPlus w p₀ σ
  have hpos_M : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-M) M, 0 < diracDensity (ψ t s) := fun t ht s hs ↦ by
    obtain ⟨hM_lb, hM_ub⟩ := hU_bds t ht s hs
    let U := spaUComplex aMinus aPlus w p₀ σ t s
    let V := ψ t s - U
    have hV (i : Fin 2) : ‖V i‖ ≤ ε_rem := (hrem_pt t ht s i).le
    have h1 : ε_rem ≤ δM / (8 * Cσ) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsm_M : 4 * Cσ * ε_rem < δM := by
      have h2 : 4 * Cσ * ε_rem ≤ δM / 2 :=
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [hC_pos.ne']; ring)
      linarith
    have hres := (bohmVelocity_sub_le hε_pos.le hC_pos (hV 0) (hV 1) hM_lb hM_ub hsm_M).1
    rwa [show U + V = ψ t s by dsimp [V]; exact add_sub_cancel _ _] at hres
  have htyp : IsQuantumTypicalWithin ψ₀ ε (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) (A * σ)) := by
    rw [isQuantumTypicalWithin_iff]
    have hsub : {q₀ : ℝ | ¬ (q₀ ∈ Ioo (-A * σ) (A * σ))} ⊆ Iic (-A * σ) ∪ Ici (A * σ) :=
      fun q₀ hq₀ ↦ by
        simp only [mem_ofPred_eq, mem_Ioo, not_and, not_lt] at hq₀
        rcases le_or_gt q₀ (-A * σ) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (hq₀ h1)
    refine (measure_mono hsub).trans_lt ((measure_psiComplexInit_tail_le hnorm hσ
      hA_pos.le).trans_lt ?_)
    have hA_lt := hA_tail A le_rfl
    rw [← ENNReal.ofReal_lt_ofReal_iff hε] at hA_lt
    exact hA_lt
  refine ⟨fun t s ↦ ⟨(hU_ratios w t s).2.2.1, (hU_ratios w t s).2.2.2.1,
      (hU_ratios w t s).2.2.2.2⟩,
    fun t ht s i ↦ (hrem_pt t ht s i).trans_le (min_le_right _ _ |>.trans (min_le_left _ _)),
    htyp, fun q₀ hq₀ ↦ ?_⟩
  have hq₀A : |q₀| ≤ A * σ := abs_le.mpr ⟨by linarith [hq₀.1], hq₀.2.le⟩
  have hM_q₀ : |q₀| + T ≤ M := by dsimp [M]; linarith
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hq_c := continuousOn_bohmTrajectory hψ_sm hT.le hM_pos.le h0_mem hpos_M q₀
  have hq_0 := bohmTrajectory_init ψ M h0_mem q₀
  have hq_d := hasDerivWithinAt_bohmTrajectory hψ_sm hT.le hM_pos.le h0_mem hM_q₀ hpos_M
  have hq_R : ∀ t ∈ Icc 0 T, |bohmTrajectory ψ M T 0 q₀ t| ≤ R := fun t ht ↦ by
    have hdisp := abs_bohmTrajectory_sub_le hψ_sm hT.le hM_pos.le h0_mem hpos_M q₀ ht
    rw [sub_zero, abs_of_nonneg ht.1] at hdisp
    have htri := abs_add_le q₀ (bohmTrajectory ψ M T 0 q₀ t - q₀); rw [add_sub_cancel] at htri
    dsimp [R]; linarith [ht.2]
  have hq_asym : ∀ t ∈ Icc 0 T,
      |bohmVelocity (ψ t (bohmTrajectory ψ M T 0 q₀ t)) - v_lim| < δ ∧
      |bohmMomentumSpinor 1 (ψ t (bohmTrajectory ψ M T 0 q₀ t)) - p₀| < δ ∧
      |bohmEnergySpinor 1 (ψ t (bohmTrajectory ψ M T 0 q₀ t)) - E_lim| < δ := fun t ht ↦
    (hpert_all t ht (bohmTrajectory ψ M T 0 q₀ t) (abs_le.mp (hq_R t ht))).2
  refine ⟨⟨hq_c, hq_0, fun t ht ↦ ⟨hq_d.1 t ht, hq_d.2.1 t ht⟩, hq_d.2.2.2⟩, hq_asym,
    fun t ht t' ht' ↦ trajectory_linear_drift_bound hq_c hq_d.2.2.2
      (fun τ hτ ↦ (hq_asym τ (Ioo_subset_Icc_self hτ)).1.le) ht ht'⟩

/-- Single-packet asymptotics for arbitrary normalized complex spinor Gaussian initial data
`psiComplexInit aMinus aPlus w p₀ σ` whose negative-energy eigenspinor projection vanishes
(`eigenAmpPlus aMinus aPlus p₀ = 0`): `ψ₀` is a unit-modulus scalar multiple of
`energyPacketPos w (w * p₀) σ`, the Hamiltonian expectation is `+√((w p₀)^2 + w^2)`, and every
trajectory starting in the `ε`-typical core `(-Aσ, Aσ)` tracks `q(t') + vel0 p₀ (t - t')` within
`δ |t - t'|` on `[0, T]` with velocity `vel0 p₀`, momentum `p₀`, and energy `+energy0 p₀`. -/
theorem single_packet_pos_asymptotics_of_eigenAmpPlus_zero {ε δ σ T : ℝ} (aMinus aPlus : ℂ)
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) (p₀ : ℝ) (hcP : eigenAmpPlus aMinus aPlus p₀ = 0)
    (hε : 0 < ε) (hδ : 0 < δ) (hσ : 0 < σ) (hT : 0 < T) :
    ∃ A > 0, ∃ M > 0, ∃ Ω₀ > 0, ∀ {w : ℝ}, Ω₀ < w →
      let ψ₀ := psiComplexInit aMinus aPlus w p₀ σ
      let ψ := diracBesselSmooth w ψ₀
      let U := spaUComplex aMinus aPlus w p₀ σ
      spinorL2Inner ψ₀ (diracHamiltonianOp 1 w ψ₀) = (Real.sqrt ((w * p₀) ^ 2 + w ^ 2) : ℂ) ∧
      (∀ t s : ℝ, bohmVelocity (U t s) = vel0 p₀ ∧ bohmMomentumSpinor 1 (U t s) = p₀ ∧
        bohmEnergySpinor 1 (U t s) = energy0 p₀) ∧
      (∀ t ∈ Icc 0 T, ∀ s : ℝ, ∀ i : Fin 2, ‖ψ t s i - U t s i‖ < δ) ∧
      IsQuantumTypicalWithin ψ₀ ε (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) (A * σ)) ∧
      ∀ q₀ ∈ Ioo (-A * σ) (A * σ),
        SinglePacketTrajectoryAsymptotics ψ p₀ M T δ (vel0 p₀) (energy0 p₀) q₀ := by
  obtain ⟨A, hA_pos, M, hM_pos, Ω₀, hΩ₀_pos, hcore⟩ := single_packet_complex_core aMinus aPlus hnorm
    p₀ (vel0 p₀) (energy0 p₀) hε hδ hσ hT (abs_vel0_lt_one' p₀)
    (fun w t s ↦ spaUComplex_pos_ratios hnorm hcP hσ w t s)
  refine ⟨A, hA_pos, M, hM_pos, Ω₀, hΩ₀_pos, fun {w} hw ↦ ?_⟩
  have hw_pos : 0 < w := hΩ₀_pos.trans hw
  have hcM_norm : ‖eigenAmpMinus aMinus aPlus p₀‖ = 1 := norm_eigenAmpMinus_of_zero hnorm hcP
  have hψ_eq : psiComplexInit aMinus aPlus w p₀ σ =
      fun s i ↦ eigenAmpMinus aMinus aPlus p₀ * energyPacketPos w (w * p₀) σ s i :=
    funext fun s ↦ funext fun i ↦ psiComplexInit_eq_const_mul_energyPacketPos hw_pos p₀ σ hcP s i
  have hH_eq : diracHamiltonianOp 1 w (psiComplexInit aMinus aPlus w p₀ σ) =
      fun s i ↦ eigenAmpMinus aMinus aPlus p₀ *
        diracHamiltonianOp 1 w (energyPacketPos w (w * p₀) σ) s i := by
    rw [hψ_eq]; ext s i; exact diracHamiltonianOp_const_mul _ 1 w _ s i
  have hinner : spinorL2Inner (psiComplexInit aMinus aPlus w p₀ σ)
      (diracHamiltonianOp 1 w (psiComplexInit aMinus aPlus w p₀ σ)) =
      (Real.sqrt ((w * p₀) ^ 2 + w ^ 2) : ℂ) := by
    rw [hH_eq, hψ_eq, spinorL2Inner_const_mul hcM_norm]
    exact spinorL2Inner_diracHamiltonianOp_energyPacketPos hw_pos hσ (w * p₀)
  exact ⟨hinner, hcore hw⟩

/-- Single-packet asymptotics for arbitrary normalized complex spinor Gaussian initial data
`psiComplexInit aMinus aPlus w p₀ σ` whose positive-energy eigenspinor projection vanishes
(`eigenAmpMinus aMinus aPlus p₀ = 0`, Remark in `\label{Ufull}`, lines 512–514): `ψ₀` is a
unit-modulus scalar multiple of `energyPacketNeg w (w * p₀) σ`, the Hamiltonian expectation is
`-√((w p₀)^2 + w^2)`, and every trajectory starting in the `ε`-typical core `(-Aσ, Aσ)` tracks
`q(t') - vel0 p₀ (t - t')` within `δ |t - t'|` on `[0, T]` with velocity `-vel0 p₀`, momentum
`p₀`, and negative energy `-energy0 p₀`. -/
theorem single_packet_neg_asymptotics_of_eigenAmpMinus_zero {ε δ σ T : ℝ} (aMinus aPlus : ℂ)
    (hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) (p₀ : ℝ) (hcM : eigenAmpMinus aMinus aPlus p₀ = 0)
    (hε : 0 < ε) (hδ : 0 < δ) (hσ : 0 < σ) (hT : 0 < T) :
    ∃ A > 0, ∃ M > 0, ∃ Ω₀ > 0, ∀ {w : ℝ}, Ω₀ < w →
      let ψ₀ := psiComplexInit aMinus aPlus w p₀ σ
      let ψ := diracBesselSmooth w ψ₀
      let U := spaUComplex aMinus aPlus w p₀ σ
      spinorL2Inner ψ₀ (diracHamiltonianOp 1 w ψ₀) =
        -(Real.sqrt ((w * p₀) ^ 2 + w ^ 2) : ℂ) ∧
      (∀ t s : ℝ, bohmVelocity (U t s) = -vel0 p₀ ∧ bohmMomentumSpinor 1 (U t s) = p₀ ∧
        bohmEnergySpinor 1 (U t s) = -energy0 p₀) ∧
      (∀ t ∈ Icc 0 T, ∀ s : ℝ, ∀ i : Fin 2, ‖ψ t s i - U t s i‖ < δ) ∧
      IsQuantumTypicalWithin ψ₀ ε (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) (A * σ)) ∧
      ∀ q₀ ∈ Ioo (-A * σ) (A * σ),
        SinglePacketTrajectoryAsymptotics ψ p₀ M T δ (-vel0 p₀) (-energy0 p₀) q₀ := by
  obtain ⟨A, hA_pos, M, hM_pos, Ω₀, hΩ₀_pos, hcore⟩ := single_packet_complex_core aMinus aPlus hnorm
    p₀ (-vel0 p₀) (-energy0 p₀) hε hδ hσ hT ((abs_neg (vel0 p₀)).trans_lt (abs_vel0_lt_one' p₀))
    (fun w t s ↦ spaUComplex_neg_ratios hnorm hcM hσ w t s)
  refine ⟨A, hA_pos, M, hM_pos, Ω₀, hΩ₀_pos, fun {w} hw ↦ ?_⟩
  have hw_pos : 0 < w := hΩ₀_pos.trans hw
  have hcP_norm : ‖-I * eigenAmpPlus aMinus aPlus p₀‖ = 1 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_eigenAmpPlus_of_zero hnorm hcM]
  have hψ_eq : psiComplexInit aMinus aPlus w p₀ σ =
      fun s i ↦ (-I * eigenAmpPlus aMinus aPlus p₀) * energyPacketNeg w (w * p₀) σ s i :=
    funext fun s ↦ funext fun i ↦ psiComplexInit_eq_const_mul_energyPacketNeg hw_pos p₀ σ hcM s i
  have hH_eq : diracHamiltonianOp 1 w (psiComplexInit aMinus aPlus w p₀ σ) =
      fun s i ↦ (-I * eigenAmpPlus aMinus aPlus p₀) *
        diracHamiltonianOp 1 w (energyPacketNeg w (w * p₀) σ) s i := by
    rw [hψ_eq]; ext s i; exact diracHamiltonianOp_const_mul _ 1 w _ s i
  have hinner : spinorL2Inner (psiComplexInit aMinus aPlus w p₀ σ)
      (diracHamiltonianOp 1 w (psiComplexInit aMinus aPlus w p₀ σ)) =
      -(Real.sqrt ((w * p₀) ^ 2 + w ^ 2) : ℂ) := by
    rw [hH_eq, hψ_eq, spinorL2Inner_const_mul hcP_norm]
    exact spinorL2Inner_diracHamiltonianOp_energyPacketNeg hw_pos hσ (w * p₀)
  exact ⟨hinner, hcore hw⟩

/-- True positive-energy eigenspinor Gaussian packet `energyPacketPos w (w * p₀) σ`
(`ϑ = thetaPos 1 p₀`, §2.4 eq. (34)): its Hamiltonian expectation is `+√((w p₀)^2 + w^2)`, its SPA
is the single right-moving packet `phiMinusPacket` with constant velocity `vel0 p₀`, momentum `p₀`,
and positive energy `+energy0 p₀`, and for any `ε, δ, σ, T > 0` and `w > Ω₀`, every trajectory
starting in `(-Aσ, Aσ)` (which has complement `< ε`) tracks `q(t') + vel0 p₀ (t - t')` within
`δ |t - t'|` on the entire interval `[0, T]` with no two-packet splitting. -/
theorem energyPacketPos_single_packet_asymptotics {ε δ σ T : ℝ} (p₀ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hσ : 0 < σ) (hT : 0 < T) :
    ∃ A > 0, ∃ M > 0, ∃ Ω₀ > 0, ∀ {w : ℝ}, Ω₀ < w →
      let ψ₀ := energyPacketPos w (w * p₀) σ
      let ψ := diracBesselSmooth w ψ₀
      let U := spaUMixed (thetaPos 1 p₀) w p₀ σ
      spinorL2Inner ψ₀ (diracHamiltonianOp 1 w ψ₀) = (Real.sqrt ((w * p₀) ^ 2 + w ^ 2) : ℂ) ∧
      (∀ t s : ℝ, bohmVelocity (U t s) = vel0 p₀ ∧ bohmMomentumSpinor 1 (U t s) = p₀ ∧
        bohmEnergySpinor 1 (U t s) = energy0 p₀) ∧
      (∀ t ∈ Icc 0 T, ∀ s : ℝ, ∀ i : Fin 2, ‖ψ t s i - U t s i‖ < δ) ∧
      IsQuantumTypicalWithin ψ₀ ε (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) (A * σ)) ∧
      ∀ q₀ ∈ Ioo (-A * σ) (A * σ),
        let q := bohmTrajectory ψ M T 0 q₀
        (ContinuousOn q (Icc 0 T) ∧ q 0 = q₀ ∧
          (∀ t ∈ Icc 0 T, |q t| ≤ M ∧ 0 < diracDensity (ψ t (q t))) ∧
          (∀ t ∈ Ioo 0 T, HasDerivAt q (bohmVelocity (ψ t (q t))) t)) ∧
        (∀ t ∈ Icc 0 T,
          |bohmVelocity (ψ t (q t)) - vel0 p₀| < δ ∧
          |bohmMomentumSpinor 1 (ψ t (q t)) - p₀| < δ ∧
          |bohmEnergySpinor 1 (ψ t (q t)) - energy0 p₀| < δ) ∧
        (∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T,
          |q t - (q t' + vel0 p₀ * (t - t'))| ≤ δ * |t - t'|) := by
  let aMinus : ℂ := (Real.cos (thetaPos 1 p₀ / 2) : ℂ)
  let aPlus : ℂ := (Real.sin (thetaPos 1 p₀ / 2) : ℂ)
  have hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1 := by
    simp only [aMinus, aPlus, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  have hcP : eigenAmpPlus aMinus aPlus p₀ = 0 := by
    dsimp only [aMinus, aPlus]; rw [eigenAmpPlus_def']; ring
  obtain ⟨A, hA_pos, M, hM_pos, Ω₀, hΩ₀_pos, hmain⟩ :=
    single_packet_pos_asymptotics_of_eigenAmpPlus_zero aMinus aPlus hnorm p₀ hcP hε hδ hσ hT
  refine ⟨A, hA_pos, M, hM_pos, Ω₀, hΩ₀_pos, fun {w} hw ↦ ?_⟩
  have hw_pos : 0 < w := hΩ₀_pos.trans hw
  have hψ₀ : energyPacketPos w (w * p₀) σ = psiComplexInit aMinus aPlus w p₀ σ :=
    funext fun s ↦ by
      rw [← psiMixedInit_thetaPos_eq_energyPacketPos hw_pos p₀ σ s, psiMixedInit_eq_psiComplexInit]
  have hU : spaUMixed (thetaPos 1 p₀) w p₀ σ = spaUComplex aMinus aPlus w p₀ σ :=
    funext fun t ↦ funext fun s ↦ spaUMixed_eq_spaUComplex _ w p₀ σ t s
  dsimp only
  rw [hψ₀, hU]
  exact hmain hw

/-- True negative-energy eigenspinor Gaussian packet `energyPacketNeg w (w * p₀) σ`
(Remark in `\label{Ufull}`, lines 512–514): its Hamiltonian expectation is `-√((w p₀)^2 + w^2)`,
its SPA reduces to the single left-moving packet `phiPlusPacket` with constant velocity `-vel0 p₀`,
momentum `p₀`, and negative energy `-energy0 p₀`, and every trajectory starting in `(-Aσ, Aσ)`
tracks `q(t') - vel0 p₀ (t - t')` within `δ |t - t'|` on `[0, T]` with no splitting. -/
theorem energyPacketNeg_single_packet_asymptotics {ε δ σ T : ℝ} (p₀ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hσ : 0 < σ) (hT : 0 < T) :
    ∃ A > 0, ∃ M > 0, ∃ Ω₀ > 0, ∀ {w : ℝ}, Ω₀ < w →
      let ψ₀ := energyPacketNeg w (w * p₀) σ
      let ψ := diracBesselSmooth w ψ₀
      let U := spaUComplex (I * (Real.sin (thetaPos 1 p₀ / 2) : ℂ))
        (-(I * (Real.cos (thetaPos 1 p₀ / 2) : ℂ))) w p₀ σ
      spinorL2Inner ψ₀ (diracHamiltonianOp 1 w ψ₀) =
        -(Real.sqrt ((w * p₀) ^ 2 + w ^ 2) : ℂ) ∧
      (∀ t s : ℝ, bohmVelocity (U t s) = -vel0 p₀ ∧ bohmMomentumSpinor 1 (U t s) = p₀ ∧
        bohmEnergySpinor 1 (U t s) = -energy0 p₀) ∧
      (∀ t ∈ Icc 0 T, ∀ s : ℝ, ∀ i : Fin 2, ‖ψ t s i - U t s i‖ < δ) ∧
      IsQuantumTypicalWithin ψ₀ ε (fun q₀ ↦ q₀ ∈ Ioo (-A * σ) (A * σ)) ∧
      ∀ q₀ ∈ Ioo (-A * σ) (A * σ),
        SinglePacketTrajectoryAsymptotics ψ p₀ M T δ (-vel0 p₀) (-energy0 p₀) q₀ := by
  let aMinus : ℂ := I * (Real.sin (thetaPos 1 p₀ / 2) : ℂ)
  let aPlus : ℂ := -(I * (Real.cos (thetaPos 1 p₀ / 2) : ℂ))
  have hnorm : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1 := by
    simp only [aMinus, aPlus, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
  have hcM : eigenAmpMinus aMinus aPlus p₀ = 0 := by
    dsimp only [aMinus, aPlus]; rw [eigenAmpMinus_def']; ring
  obtain ⟨A, hA_pos, M, hM_pos, Ω₀, hΩ₀_pos, hmain⟩ :=
    single_packet_neg_asymptotics_of_eigenAmpMinus_zero aMinus aPlus hnorm p₀ hcM hε hδ hσ hT
  refine ⟨A, hA_pos, M, hM_pos, Ω₀, hΩ₀_pos, fun {w} hw ↦ ?_⟩
  have hw_pos : 0 < w := hΩ₀_pos.trans hw
  have hψ₀ : energyPacketNeg w (w * p₀) σ = psiComplexInit aMinus aPlus w p₀ σ :=
    funext fun s ↦ (psiComplexInit_energyPacketNeg_eq hw_pos p₀ σ s).symm
  dsimp only
  rw [hψ₀]
  exact hmain hw

end Papers.arxiv_2512_21423
