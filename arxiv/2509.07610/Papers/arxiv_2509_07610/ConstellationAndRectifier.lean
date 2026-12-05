module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Mehmood, Ioannis Krikidis, Ghassan M.
   Kraidy, "Asymmetric Modulation Design for Fluid-Antenna SWIPT Systems", arXiv:2509.07610
   (v1), https://arxiv.org/abs/2509.07610v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07610.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Constellation Power Moments & Nonlinear Diode Rectifier Model (`arXiv:2509.07610v1`)

Formalizes the constellation geometry, power moments, peak-to-average power ratio (PAPR), and
nonlinear diode direct-current (DC) energy-harvesting model of Mehmood, Krikidis, and Kraidy
(`arXiv:2509.07610v1`, Section II and Section IV-B):

- Polar symbol norm identities `norm_polarPoint` and `norm_polarPoint_of_nonneg`.
- Nonnegativity of average transmit power `constellationAvgPower`, fourth-order moment
  `constellationFourthMoment`, and peak-to-average power ratio `constellationPAPR`.
- Unit-power moment inequalities $1 \le \mathbb{E}_X\{|x|^4\} \le \mathrm{PAPR}(x)$ with strict
  inequality $1 < \mathbb{E}_X\{|x|^4\}$ whenever the constellation is not constant-modulus,
  strict inequality $\mathbb{E}_X\{|x|^4\} < \mathrm{PAPR}(x)$ whenever there exist two distinct
  nonzero symbol moduli, and equality $= 1$ for constant-modulus (APSK) constellations.
- Nonlinear diode DC current model `diodeDC`: sum expansion, boundary value at $\rho = 1$,
  weak and strict antitonicity in phase range $\delta$, antitonicity in power-splitting ratio
  $\rho$, monotonicity in channel norm $\|h\|$, weak and strict monotonicity in fourth-order
  moment $\mathbb{E}_X\{|x|^4\}$, and strict superiority of non-constant-modulus unit-power
  AQAM constellations over constant-modulus APSK constellations.
-/

public section

namespace Papers.arxiv_2509_07610

open MeasureTheory Finset

/-! ### Polar Representation & Constellation Power Moments -/

/-- Modulus of a polar constellation point $r e^{j\theta}$ equals $|r|$. -/
@[simp]
theorem norm_polarPoint (r θ : ℝ) : ‖polarPoint r θ‖ = |r| := by
  rw [polarPoint_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Modulus of a polar constellation point $r e^{j\theta}$ with nonnegative amplitude $r \ge 0$
equals $r$. -/
theorem norm_polarPoint_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPoint r θ‖ = r := by
  rw [norm_polarPoint, abs_of_nonneg hr]

/-- Uniform average symbol energy $\mathbb{E}_X\{|x|^2\}$ is nonnegative. -/
theorem constellationAvgPower_nonneg {M : ℕ} (x : Fin M → ℂ) : 0 ≤ constellationAvgPower x := by
  rw [constellationAvgPower_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Uniform fourth-order symbol moment $\mathbb{E}_X\{|x|^4\}$ is nonnegative. -/
theorem constellationFourthMoment_nonneg {M : ℕ} (x : Fin M → ℂ) :
    0 ≤ constellationFourthMoment x := by
  rw [constellationFourthMoment_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4) (Nat.cast_nonneg _)

/-- Peak-to-average power ratio $\mathrm{PAPR}(x)$ is nonnegative for every constellation `x`. -/
theorem constellationPAPR_nonneg {M : ℕ} (x : Fin M → ℂ) : 0 ≤ constellationPAPR x := by
  rw [constellationPAPR_def]
  split_ifs with hM
  · exact le_rfl
  · obtain ⟨k₀⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hM)
    refine div_nonneg ?_ (constellationAvgPower_nonneg x)
    exact le_trans (sq_nonneg _)
      (Finset.le_sup' (fun k : Fin M ↦ ‖x k‖ ^ 2) (Finset.mem_univ k₀))

/-- For a nonempty constellation with unit average power $\mathbb{E}_X\{|x|^2\} = 1$,
$\mathrm{PAPR}(x)$ equals the peak symbol power $\max_k \|x_k\|^2$. -/
theorem constellationPAPR_eq_max_of_unitPower {M : ℕ} (hM : 0 < M) {x : Fin M → ℂ}
    (hpow : constellationAvgPower x = 1) :
    constellationPAPR x =
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
        (fun k ↦ ‖x k‖ ^ 2) := by
  rw [constellationPAPR_def, dite_eq_right (Nat.ne_of_gt hM), hpow, div_one]

private lemma sum_sq_sub_one_sq {M : ℕ} (x : Fin M → ℂ) :
    ∑ k : Fin M, (‖x k‖ ^ 2 - 1) ^ 2 =
      ∑ k : Fin M, ‖x k‖ ^ 4 - 2 * ∑ k : Fin M, ‖x k‖ ^ 2 + (M : ℝ) := by
  have hterm : ∀ k : Fin M, (‖x k‖ ^ 2 - 1) ^ 2 = ‖x k‖ ^ 4 - 2 * ‖x k‖ ^ 2 + 1 := fun k ↦ by
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma sum_sq_mul_sub_sq_eq {M : ℕ} (m : ℝ) (x : Fin M → ℂ) :
    ∑ k : Fin M, ‖x k‖ ^ 2 * (m - ‖x k‖ ^ 2) =
      m * ∑ k : Fin M, ‖x k‖ ^ 2 - ∑ k : Fin M, ‖x k‖ ^ 4 := by
  have hterm : ∀ k : Fin M, ‖x k‖ ^ 2 * (m - ‖x k‖ ^ 2) = m * ‖x k‖ ^ 2 - ‖x k‖ ^ 4 := fun k ↦ by
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Cauchy-Schwarz / variance lower bound: every nonempty unit-power constellation satisfies
$1 \le \mathbb{E}_X\{|x|^4\}$. -/
theorem one_le_constellationFourthMoment_of_unitPower {M : ℕ} (hM : 0 < M) {x : Fin M → ℂ}
    (hpow : constellationAvgPower x = 1) : 1 ≤ constellationFourthMoment x := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [constellationAvgPower_def, div_eq_one_iff_eq hMne] at hpow
  rw [constellationFourthMoment_def, one_le_div hMpos]
  have hnonneg : 0 ≤ ∑ k : Fin M, (‖x k‖ ^ 2 - 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sum_sq_sub_one_sq, hpow] at hnonneg
  linarith

/-- Strict fourth-moment bound: every nonempty unit-power constellation that is not
constant-modulus satisfies $1 < \mathbb{E}_X\{|x|^4\}$. -/
theorem one_lt_constellationFourthMoment_of_unitPower {M : ℕ} (hM : 0 < M) {x : Fin M → ℂ}
    (hpow : constellationAvgPower x = 1) (hne : ∃ k : Fin M, ‖x k‖ ≠ 1) :
    1 < constellationFourthMoment x := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [constellationAvgPower_def, div_eq_one_iff_eq hMne] at hpow
  rw [constellationFourthMoment_def, one_lt_div hMpos]
  obtain ⟨k₀, hk₀⟩ := hne
  have hsq_ne : ‖x k₀‖ ^ 2 ≠ 1 := by
    intro hsq
    have hfac : (‖x k₀‖ - 1) * (‖x k₀‖ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hk₀ (sub_eq_zero.mp h1)
    · linarith [norm_nonneg (x k₀)]
  have hpos : 0 < ∑ k : Fin M, (‖x k‖ ^ 2 - 1) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero
      (sub_ne_zero.mpr hsq_ne)⟩
  rw [sum_sq_sub_one_sq, hpow] at hpos
  linarith

/-- Upper bound $\mathbb{E}_X\{|x|^4\} \le \mathrm{PAPR}(x)$ for every nonempty unit-power
constellation. -/
theorem constellationFourthMoment_le_papr_of_unitPower {M : ℕ} (hM : 0 < M) {x : Fin M → ℂ}
    (hpow : constellationAvgPower x = 1) :
    constellationFourthMoment x ≤ constellationPAPR x := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsum : ∑ k : Fin M, ‖x k‖ ^ 2 = (M : ℝ) := by
    rwa [constellationAvgPower_def, div_eq_one_iff_eq hMne] at hpow
  rw [constellationPAPR_eq_max_of_unitPower hM hpow, constellationFourthMoment_def,
    div_le_iff₀ hMpos]
  set Pmax := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)) (fun k ↦ ‖x k‖ ^ 2)
  have hnonneg : 0 ≤ ∑ k : Fin M, ‖x k‖ ^ 2 * (Pmax - ‖x k‖ ^ 2) := by
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) ?_
    exact sub_nonneg.mpr (Finset.le_sup' (fun j : Fin M ↦ ‖x j‖ ^ 2) (Finset.mem_univ k))
  rw [sum_sq_mul_sub_sq_eq, hsum] at hnonneg
  linarith

/-- Strict bound $\mathbb{E}_X\{|x|^4\} < \mathrm{PAPR}(x)$ for every nonempty unit-power
constellation having at least two distinct nonzero symbol moduli (excluding the degenerate case
where all nonzero symbols share a common modulus and the remaining symbols lie at the origin). -/
theorem constellationFourthMoment_lt_papr_of_unitPower {M : ℕ} (hM : 0 < M) {x : Fin M → ℂ}
    (hpow : constellationAvgPower x = 1)
    (hne : ∃ j k : Fin M, 0 < ‖x j‖ ∧ ‖x j‖ < ‖x k‖) :
    constellationFourthMoment x < constellationPAPR x := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsum : ∑ k : Fin M, ‖x k‖ ^ 2 = (M : ℝ) := by
    rwa [constellationAvgPower_def, div_eq_one_iff_eq hMne] at hpow
  rw [constellationPAPR_eq_max_of_unitPower hM hpow, constellationFourthMoment_def,
    div_lt_iff₀ hMpos]
  set Pmax := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)) (fun k ↦ ‖x k‖ ^ 2)
  obtain ⟨j, k, hj_pos, hjk⟩ := hne
  have hj_sq_pos : 0 < ‖x j‖ ^ 2 := sq_pos_of_pos hj_pos
  have hj_lt_max : ‖x j‖ ^ 2 < Pmax := by
    have hjk_sq : ‖x j‖ ^ 2 < ‖x k‖ ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos hj_pos, abs_of_pos (lt_trans hj_pos hjk)]
      exact hjk)
    exact lt_of_lt_of_le hjk_sq (Finset.le_sup' (fun i : Fin M ↦ ‖x i‖ ^ 2) (Finset.mem_univ k))
  have hpos : 0 < ∑ i : Fin M, ‖x i‖ ^ 2 * (Pmax - ‖x i‖ ^ 2) := by
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) ?_)
      ⟨j, Finset.mem_univ j, mul_pos hj_sq_pos (sub_pos.mpr hj_lt_max)⟩
    exact sub_nonneg.mpr (Finset.le_sup' (fun l : Fin M ↦ ‖x l‖ ^ 2) (Finset.mem_univ i))
  rw [sum_sq_mul_sub_sq_eq, hsum] at hpos
  linarith

/-- Strict bound $\mathbb{E}_X\{|x|^4\} < \mathrm{PAPR}(x)$ for every nonempty unit-power
constellation of nonzero symbols with non-constant moduli. -/
theorem constellationFourthMoment_lt_papr_of_nonzero_ne {M : ℕ} (hM : 0 < M) {x : Fin M → ℂ}
    (hpow : constellationAvgPower x = 1) (hnz : ∀ k : Fin M, x k ≠ 0)
    (hne : ∃ j k : Fin M, ‖x j‖ ≠ ‖x k‖) :
    constellationFourthMoment x < constellationPAPR x := by
  obtain ⟨j, k, hjk⟩ := hne
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact constellationFourthMoment_lt_papr_of_unitPower hM hpow
      ⟨j, k, norm_pos_iff.mpr (hnz j), hlt⟩
  · exact constellationFourthMoment_lt_papr_of_unitPower hM hpow
      ⟨k, j, norm_pos_iff.mpr (hnz k), hgt⟩

/-- Every nonempty unit-power constellation satisfies $1 \le \mathrm{PAPR}(x)$. -/
theorem one_le_constellationPAPR_of_unitPower {M : ℕ} (hM : 0 < M) {x : Fin M → ℂ}
    (hpow : constellationAvgPower x = 1) : 1 ≤ constellationPAPR x :=
  le_trans (one_le_constellationFourthMoment_of_unitPower hM hpow)
    (constellationFourthMoment_le_papr_of_unitPower hM hpow)

/-- Every nonempty unit-power constellation that is not constant-modulus satisfies
$1 < \mathrm{PAPR}(x)$. -/
theorem one_lt_constellationPAPR_of_unitPower {M : ℕ} (hM : 0 < M) {x : Fin M → ℂ}
    (hpow : constellationAvgPower x = 1) (hne : ∃ k : Fin M, ‖x k‖ ≠ 1) :
    1 < constellationPAPR x :=
  lt_of_lt_of_le (one_lt_constellationFourthMoment_of_unitPower hM hpow hne)
    (constellationFourthMoment_le_papr_of_unitPower hM hpow)

/-- Constant-modulus (APSK) characterization: if $\|x_k\| = 1$ for all $k \in \mathrm{Fin}\,M$
($M > 0$), then $\mathbb{E}_X\{|x|^2\} = \mathbb{E}_X\{|x|^4\} = \mathrm{PAPR}(x) = 1$. -/
theorem constantModulus_moments {M : ℕ} (hM : 0 < M) {x : Fin M → ℂ}
    (hunit : ∀ k : Fin M, ‖x k‖ = 1) :
    constellationAvgPower x = 1 ∧
      constellationFourthMoment x = 1 ∧
      constellationPAPR x = 1 := by
  have hMne : M ≠ 0 := Nat.ne_of_gt hM
  have hMreal : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMne
  have hpow : constellationAvgPower x = 1 := by
    rw [constellationAvgPower_def]
    simp [hunit, div_self hMreal]
  have h4 : constellationFourthMoment x = 1 := by
    rw [constellationFourthMoment_def]
    simp [hunit, div_self hMreal]
  have hpapr : constellationPAPR x = 1 := by
    rw [constellationPAPR_eq_max_of_unitPower hM hpow]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      simp [hunit k]
    · obtain ⟨k₀⟩ := Fin.pos_iff_nonempty.mp hM
      calc
        (1 : ℝ) = ‖x k₀‖ ^ 2 := by simp [hunit k₀]
        _ ≤ _ := Finset.le_sup' (fun j : Fin M ↦ ‖x j‖ ^ 2) (Finset.mem_univ k₀)
  exact ⟨hpow, h4, hpapr⟩

/-! ### Nonlinear Diode Energy-Harvesting Model -/

/-- Explicit constellation-sum form of the nonlinear diode DC current $i_{\mathrm{DC}}(h)$
expanding $\mathbb{E}_X\{|h x|^2\}$ and $\mathbb{E}_X\{|h x|^4\}$ over `Fin M`. -/
theorem diodeDC_eq_sum {M : ℕ} (k₀ k₂ k₄ Rₛ ρ δ : ℝ) (h : ℂ) (x : Fin M → ℂ) :
    diodeDC k₀ k₂ k₄ Rₛ ρ δ h x =
      k₀ + k₂ * Rₛ * (1 - ρ) * ((∑ k : Fin M, ‖h * x k‖ ^ 2) / (M : ℝ)) +
        (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 *
          ((∑ k : Fin M, ‖h * x k‖ ^ 4) / (M : ℝ)) * Real.exp (-(2 / 3 : ℝ) * δ) := by
  have h2 : ‖h‖ ^ 2 * constellationAvgPower x = (∑ k : Fin M, ‖h * x k‖ ^ 2) / (M : ℝ) := by
    rw [constellationAvgPower_def, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_mul]
    ring
  have h4 :
      ‖h‖ ^ 4 * constellationFourthMoment x = (∑ k : Fin M, ‖h * x k‖ ^ 4) / (M : ℝ) := by
    rw [constellationFourthMoment_def, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_mul]
    ring
  rw [diodeDC_def, h2, h4]

/-- At power-splitting ratio $\rho = 1$ (all received power routed to information decoding),
the harvested DC current reduces to the quiescent offset $k_0$. -/
@[simp]
theorem diodeDC_rho_one {M : ℕ} (k₀ k₂ k₄ Rₛ δ : ℝ) (h : ℂ) (x : Fin M → ℂ) :
    diodeDC k₀ k₂ k₄ Rₛ 1 δ h x = k₀ := by
  simp [diodeDC_def]

/-- Weak antitonicity of the diode DC current $i_{\mathrm{DC}}(h)$ with respect to the
constellation phase range $\delta$ for $k_4 \ge 0$. -/
theorem diodeDC_antitone_delta {M : ℕ} {k₀ k₂ k₄ Rₛ ρ δ₁ δ₂ : ℝ}
    (hk₄ : 0 ≤ k₄) (hδ : δ₁ ≤ δ₂) (h : ℂ) (x : Fin M → ℂ) :
    diodeDC k₀ k₂ k₄ Rₛ ρ δ₂ h x ≤ diodeDC k₀ k₂ k₄ Rₛ ρ δ₁ h x := by
  rw [diodeDC_def, diodeDC_def]
  have hexp : Real.exp (-(2 / 3 : ℝ) * δ₂) ≤ Real.exp (-(2 / 3 : ℝ) * δ₁) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hcoeff : 0 ≤ (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 *
      (‖h‖ ^ 4 * constellationFourthMoment x) := by
    refine mul_nonneg ?_ (mul_nonneg (pow_nonneg (norm_nonneg _) 4)
      (constellationFourthMoment_nonneg x))
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk₄) (sq_nonneg _)) (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hexp hcoeff]

/-- Strict antitonicity of the diode DC current $i_{\mathrm{DC}}(h)$ with respect to the
constellation phase range $\delta$ under nondegenerate rectifier and channel conditions
($k_4 > 0$, $R_s \ne 0$, $\rho \ne 1$, $h \ne 0$, $\mathbb{E}_X\{|x|^4\} > 0$). -/
theorem diodeDC_strictAnti_delta {M : ℕ} {k₀ k₂ k₄ Rₛ ρ δ₁ δ₂ : ℝ}
    (hk₄ : 0 < k₄) (hRₛ : Rₛ ≠ 0) (hρ : ρ ≠ 1) {h : ℂ} (hh : h ≠ 0)
    {x : Fin M → ℂ} (hx : 0 < constellationFourthMoment x) (hδ : δ₁ < δ₂) :
    diodeDC k₀ k₂ k₄ Rₛ ρ δ₂ h x < diodeDC k₀ k₂ k₄ Rₛ ρ δ₁ h x := by
  rw [diodeDC_def, diodeDC_def]
  have hexp : Real.exp (-(2 / 3 : ℝ) * δ₂) < Real.exp (-(2 / 3 : ℝ) * δ₁) := by
    apply Real.exp_lt_exp.mpr
    linarith
  have hcoeff : 0 < (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 *
      (‖h‖ ^ 4 * constellationFourthMoment x) := by
    have hR : 0 < Rₛ ^ 2 := sq_pos_of_ne_zero hRₛ
    have hρ' : 0 < (1 - ρ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hρ))
    have hh' : 0 < ‖h‖ ^ 4 := pow_pos (norm_pos_iff.mpr hh) 4
    positivity
  linarith [mul_lt_mul_of_pos_left hexp hcoeff]

/-- Antitonicity of the diode DC current $i_{\mathrm{DC}}(h)$ in the power-splitting ratio
$\rho \in (-\infty, 1]$ for $k_2, k_4, R_s \ge 0$. -/
theorem diodeDC_antitone_rho {M : ℕ} {k₀ k₂ k₄ Rₛ ρ₁ ρ₂ δ : ℝ}
    (hk₂ : 0 ≤ k₂) (hk₄ : 0 ≤ k₄) (hRₛ : 0 ≤ Rₛ)
    (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ ≤ 1) (h : ℂ) (x : Fin M → ℂ) :
    diodeDC k₀ k₂ k₄ Rₛ ρ₂ δ h x ≤ diodeDC k₀ k₂ k₄ Rₛ ρ₁ δ h x := by
  rw [diodeDC_def, diodeDC_def]
  have h1 : 0 ≤ 1 - ρ₂ := sub_nonneg.mpr hρ₂
  have h12 : 1 - ρ₂ ≤ 1 - ρ₁ := sub_le_sub_left hρ₁₂ 1
  have hsq : (1 - ρ₂) ^ 2 ≤ (1 - ρ₁) ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h12)]
    exact h12)
  have hc₂ : 0 ≤ k₂ * Rₛ * (‖h‖ ^ 2 * constellationAvgPower x) :=
    mul_nonneg (mul_nonneg hk₂ hRₛ) (mul_nonneg (sq_nonneg _) (constellationAvgPower_nonneg x))
  have hc₄ : 0 ≤ (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (‖h‖ ^ 4 * constellationFourthMoment x) *
      Real.exp (-(2 / 3 : ℝ) * δ) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk₄) (sq_nonneg _))
        (mul_nonneg (pow_nonneg (norm_nonneg _) 4) (constellationFourthMoment_nonneg x)))
      (Real.exp_nonneg _)
  have term1 : k₂ * Rₛ * (1 - ρ₂) * (‖h‖ ^ 2 * constellationAvgPower x) ≤
      k₂ * Rₛ * (1 - ρ₁) * (‖h‖ ^ 2 * constellationAvgPower x) := by
    have := mul_le_mul_of_nonneg_left h12 hc₂
    linarith
  have term2 : (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ₂) ^ 2 *
        (‖h‖ ^ 4 * constellationFourthMoment x) * Real.exp (-(2 / 3 : ℝ) * δ) ≤
      (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ₁) ^ 2 *
        (‖h‖ ^ 4 * constellationFourthMoment x) * Real.exp (-(2 / 3 : ℝ) * δ) := by
    have := mul_le_mul_of_nonneg_left hsq hc₄
    linarith
  linarith

/-- Monotonicity of the diode DC current $i_{\mathrm{DC}}(h)$ in the channel magnitude $\|h\|$
for $k_2, k_4, R_s \ge 0$ and $\rho \le 1$. -/
theorem diodeDC_mono_channelNorm {M : ℕ} {k₀ k₂ k₄ Rₛ ρ δ : ℝ}
    (hk₂ : 0 ≤ k₂) (hk₄ : 0 ≤ k₄) (hRₛ : 0 ≤ Rₛ) (hρ : ρ ≤ 1)
    {h₁ h₂ : ℂ} (hh : ‖h₁‖ ≤ ‖h₂‖) (x : Fin M → ℂ) :
    diodeDC k₀ k₂ k₄ Rₛ ρ δ h₁ x ≤ diodeDC k₀ k₂ k₄ Rₛ ρ δ h₂ x := by
  rw [diodeDC_def, diodeDC_def]
  have h2 : ‖h₁‖ ^ 2 ≤ ‖h₂‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
  have h4 : ‖h₁‖ ^ 4 ≤ ‖h₂‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hh 4
  have hc₂ : 0 ≤ k₂ * Rₛ * (1 - ρ) * constellationAvgPower x :=
    mul_nonneg (mul_nonneg (mul_nonneg hk₂ hRₛ) (sub_nonneg.mpr hρ))
      (constellationAvgPower_nonneg x)
  have hc₄ : 0 ≤ (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 *
      constellationFourthMoment x * Real.exp (-(2 / 3 : ℝ) * δ) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk₄) (sq_nonneg _))
        (sq_nonneg _)) (constellationFourthMoment_nonneg x))
      (Real.exp_nonneg _)
  have term1 : k₂ * Rₛ * (1 - ρ) * (‖h₁‖ ^ 2 * constellationAvgPower x) ≤
      k₂ * Rₛ * (1 - ρ) * (‖h₂‖ ^ 2 * constellationAvgPower x) := by
    have := mul_le_mul_of_nonneg_left h2 hc₂
    linarith
  have term2 : (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 *
        (‖h₁‖ ^ 4 * constellationFourthMoment x) * Real.exp (-(2 / 3 : ℝ) * δ) ≤
      (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 *
        (‖h₂‖ ^ 4 * constellationFourthMoment x) * Real.exp (-(2 / 3 : ℝ) * δ) := by
    have := mul_le_mul_of_nonneg_left h4 hc₄
    linarith
  linarith

/-- Weak monotonicity of the diode DC current $i_{\mathrm{DC}}(h)$ with respect to the
constellation's average power and fourth-order moment. -/
theorem diodeDC_mono_fourthMoment {M : ℕ} {k₀ k₂ k₄ Rₛ ρ δ : ℝ}
    (hk₄ : 0 ≤ k₄) (h : ℂ) {x₁ x₂ : Fin M → ℂ}
    (hpow : constellationAvgPower x₁ ≤ constellationAvgPower x₂)
    (hk₂ : 0 ≤ k₂) (hRₛ : 0 ≤ Rₛ) (hρ : ρ ≤ 1)
    (h4 : constellationFourthMoment x₁ ≤ constellationFourthMoment x₂) :
    diodeDC k₀ k₂ k₄ Rₛ ρ δ h x₁ ≤ diodeDC k₀ k₂ k₄ Rₛ ρ δ h x₂ := by
  rw [diodeDC_def, diodeDC_def]
  have hc₂ : 0 ≤ k₂ * Rₛ * (1 - ρ) * ‖h‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hk₂ hRₛ) (sub_nonneg.mpr hρ)) (sq_nonneg _)
  have hc₄ : 0 ≤ (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * ‖h‖ ^ 4 *
      Real.exp (-(2 / 3 : ℝ) * δ) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk₄) (sq_nonneg _))
        (sq_nonneg _)) (pow_nonneg (norm_nonneg _) 4))
      (Real.exp_nonneg _)
  have term1 : k₂ * Rₛ * (1 - ρ) * (‖h‖ ^ 2 * constellationAvgPower x₁) ≤
      k₂ * Rₛ * (1 - ρ) * (‖h‖ ^ 2 * constellationAvgPower x₂) := by
    have := mul_le_mul_of_nonneg_left hpow hc₂
    linarith
  have term2 : (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 *
        (‖h‖ ^ 4 * constellationFourthMoment x₁) * Real.exp (-(2 / 3 : ℝ) * δ) ≤
      (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 *
        (‖h‖ ^ 4 * constellationFourthMoment x₂) * Real.exp (-(2 / 3 : ℝ) * δ) := by
    have := mul_le_mul_of_nonneg_left h4 hc₄
    linarith
  linarith

/-- Strict monotonicity of the diode DC current $i_{\mathrm{DC}}(h)$ in the fourth-order
constellation moment at equal average symbol energy under nondegenerate rectifier and channel
conditions ($k_4 > 0$, $R_s \ne 0$, $\rho \ne 1$, $h \ne 0$). -/
theorem diodeDC_strictMono_fourthMoment {M : ℕ} {k₀ k₂ k₄ Rₛ ρ δ : ℝ}
    (hk₄ : 0 < k₄) (hRₛ : Rₛ ≠ 0) (hρ : ρ ≠ 1) {h : ℂ} (hh : h ≠ 0)
    {x₁ x₂ : Fin M → ℂ} (hpow : constellationAvgPower x₁ = constellationAvgPower x₂)
    (h4 : constellationFourthMoment x₁ < constellationFourthMoment x₂) :
    diodeDC k₀ k₂ k₄ Rₛ ρ δ h x₁ < diodeDC k₀ k₂ k₄ Rₛ ρ δ h x₂ := by
  rw [diodeDC_def, diodeDC_def, hpow]
  have hc₄ : 0 < (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * ‖h‖ ^ 4 *
      Real.exp (-(2 / 3 : ℝ) * δ) := by
    have hR : 0 < Rₛ ^ 2 := sq_pos_of_ne_zero hRₛ
    have hρ' : 0 < (1 - ρ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hρ))
    have hh' : 0 < ‖h‖ ^ 4 := pow_pos (norm_pos_iff.mpr hh) 4
    positivity
  have hlt := mul_lt_mul_of_pos_left h4 hc₄
  linarith

/-- Energy-harvesting superiority of asymmetric QAM over constant-modulus APSK: for equal
phase range $\delta$ and unit average symbol energy, any non-constant-modulus constellation
`x_aqam` harvests strictly more DC current than any constant-modulus constellation `x_apsk`. -/
theorem diodeDC_apsk_lt_of_nonconstantModulus {M : ℕ} (hM : 0 < M)
    {k₀ k₂ k₄ Rₛ ρ δ : ℝ} (hk₄ : 0 < k₄) (hRₛ : Rₛ ≠ 0) (hρ : ρ ≠ 1) {h : ℂ} (hh : h ≠ 0)
    {x_apsk x_aqam : Fin M → ℂ} (hapsk : ∀ k : Fin M, ‖x_apsk k‖ = 1)
    (haqam_pow : constellationAvgPower x_aqam = 1)
    (haqam_nonconst : ∃ k : Fin M, ‖x_aqam k‖ ≠ 1) :
    diodeDC k₀ k₂ k₄ Rₛ ρ δ h x_apsk < diodeDC k₀ k₂ k₄ Rₛ ρ δ h x_aqam := by
  obtain ⟨hapsk_pow, hapsk_4, _⟩ := constantModulus_moments hM hapsk
  have haqam_4 : 1 < constellationFourthMoment x_aqam :=
    one_lt_constellationFourthMoment_of_unitPower hM haqam_pow haqam_nonconst
  exact diodeDC_strictMono_fourthMoment hk₄ hRₛ hρ hh
    (hapsk_pow.trans haqam_pow.symm) (by linarith)

end Papers.arxiv_2509_07610
