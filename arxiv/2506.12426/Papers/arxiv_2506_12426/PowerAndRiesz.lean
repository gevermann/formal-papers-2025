module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Ghergu, Nikos I. Kavallaris,
   Yasuhito Miyamoto, "The Gierer-Meinhardt system in the entire space with non-local
   proliferation rates", arXiv:2506.12426, https://arxiv.org/abs/2506.12426, DOI:
   https://doi.org/10.1016/j.jde.2025.113559. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Papers.arxiv_2506_12426.Defs

import Papers.arxiv_2506_12426.ExhaustingBalls
import Papers.arxiv_2506_12426.KernelAsymptotics
import Papers.arxiv_2506_12426.KernelHolder
import Papers.arxiv_2506_12426.RieszNonexistence

/-!
# Power-Decay and Riesz Potential Existence Theorems (`arXiv:2506.12426v1`, Sections 5 & 6)

This module formalizes Theorem 2.2 (`\label{thp}`), Theorem 2.3 (`\label{thl}`), and their
complete proofs in Section 5 and Section 6 of `arXiv:2506.12426v1`
(`GM_Nonlocal.tex`), establishing existence of positive classical
solutions to the steady-state non-local Gierer-Meinhardt system on $\mathbb{R}^N$ under polynomial
kernel decay and for the singular Riesz potential kernel $J(y) = \|y\|^{\theta - N}$
($0 < \theta < N$), together with threshold remarks, the combined Riesz existence-nonexistence
dichotomy, and concrete $\mathbb{R}^3$ witnesses, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.12426».powerKernel_profile_exponent_identity`,
  `Papers.«arxiv-2506.12426».le_powerKernel_profile_exponent`: algebraic decomposition and
  anti-Turing compatibility inequality $a \le a p - (a m / (1 + s)) q$ for polynomial comparison
  profiles.
* `Papers.«arxiv-2506.12426».exists_isPositiveClassicalSolution_powerKernel`: main existence
  result for admissible kernels satisfying `HasPowerKernelDecay` when
  $\max(\theta - 1, 0) / \min(m, p) < a < N / \max(m, p)$ (note that $J \in L^1(\mathbb{R}^N)$
  holds automatically from admissibility and `HasPowerKernelDecay` via
  `integrable_of_hasPowerKernelDecay`).
* `Papers.«arxiv-2506.12426».powerKernel_exponent_range_iff_of_le_one`: simplification of the
  polynomial source-exponent window to $0 < a < N / \max(m, p)$ when $\theta \le 1$.
* `Papers.«arxiv-2506.12426».powerKernel_existence_witness_dim3`: concrete $\mathbb{R}^3$ witness
  ($J(y) = (1 + \|y\|)^{-4}$, $\rho = \Phi_1$) jointly verifying all standing and power-decay
  hypotheses, failure of exponential kernel decay, $L^1(\mathbb{R}^3)$ integrability, and
  existence of a positive classical solution.
* `Papers.«arxiv-2506.12426».rieszKernel_profile_exponent_identity`,
  `Papers.«arxiv-2506.12426».le_rieszKernel_profile_exponent`: algebraic decomposition and
  compatibility bound $a \le (a p - \theta) - ((a m - \theta) / (1 + s)) q$ for Riesz potential
  barrier profiles.
* `Papers.«arxiv-2506.12426».exists_isPositiveClassicalSolution_rieszKernel`: existence of
  positive classical solutions for $J(y) = \|y\|^{\theta - N}$ in the strict anti-Turing regime
  $\sigma < 1$ above the critical decay threshold $\theta / \min(m, p) < a < N / \max(m, p)$
  under $\theta (1 - q / (s + 1)) \le a (p - 1) (1 - \sigma)$.
* `Papers.«arxiv-2506.12426».rieszKernel_lower_bound_gt_powerKernel_lower_bound`,
  `Papers.«arxiv-2506.12426».rieszKernel_compat_of_add_one_le`: strict strengthening of the Riesz
  lower exponent threshold over the $L^1$ power-kernel threshold and automatic validity of the
  secondary compatibility inequality when $q \ge s + 1$.
* `Papers.«arxiv-2506.12426».rieszKernel_dichotomy`: full statement combining nonexistence for
  $a \le \theta / \min(m, p)$ and existence above $\theta / \min(m, p)$.
* `Papers.«arxiv-2506.12426».rieszKernel_existence_witness_dim3`: concrete $\mathbb{R}^3$ witness
  ($\theta = 1/2$, $p = 2$, $q = 3/2$, $m = 1/2$, $s = 1$, $a = 5/4$, $\rho = \Phi_{5/4}$) in the
  non-degenerate regime $q < s + 1$ jointly verifying all hypotheses, $J \notin L^r(\mathbb{R}^3)$
  for all $1 \le r \le \infty$, and existence of a positive classical solution.

## Source correspondence

* Section 2, Theorem 2.2 (`\label{thp}`, `\eqref{ro2}`, lines 311–322):
  `exists_isPositiveClassicalSolution_powerKernel`,
  `powerKernel_exponent_range_iff_of_le_one`,
  `powerKernel_existence_witness_dim3`.
* Section 2, Theorem 2.3 (`\label{thl}`, `\eqref{ro3}`, `\eqref{na1}`, `\eqref{na2}`,
  lines 326–346):
  `exists_isPositiveClassicalSolution_rieszKernel`,
  `rieszKernel_lower_bound_gt_powerKernel_lower_bound`,
  `rieszKernel_compat_of_add_one_le`,
  `rieszKernel_dichotomy`,
  `rieszKernel_existence_witness_dim3`.
* Section 5, Proof of Theorem 2.2 (`\eqref{fi}`–`\eqref{wa1s2}`, lines 965–1090):
  `powerKernel_profile_exponent_identity`,
  `le_powerKernel_profile_exponent`,
  `exists_isPositiveClassicalSolution_powerKernel`.
* Section 6, Proof of Theorem 2.3(ii) (`\eqref{mja}`–`\eqref{mjb}` and lines 1119–1151):
  `rieszKernel_profile_exponent_identity`,
  `le_rieszKernel_profile_exponent`,
  `exists_isPositiveClassicalSolution_rieszKernel`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12426

open MeasureTheory Real
open scoped NNReal ENNReal

/-! ### 1. Polynomial kernel decay: exponent selection, profile algebra, and existence -/

/-- Private helper choosing a Lebesgue integrability exponent $r > 1$ in the intersection of the
admissible Hölder window $\theta - 1 < N / r < \theta$ and the polynomial $L^r(\mathbb{R}^N)$
integrability range $N / r < \min(a m, a p)$ when
$\max(\theta - 1, 0) / \min(m, p) < a < N / \max(m, p)$. -/
private theorem exists_lebesgue_exponent_of_power_bounds {N : ℕ} {θ m p a : ℝ}
    (hθ0 : 0 < θ) (hθN : θ < (N : ℝ)) (hm : 0 < m) (hp : 0 < p)
    (ha_low : max (θ - 1) 0 / min m p < a) (ha_high : a < (N : ℝ) / max m p) :
    0 < a ∧ a * m < (N : ℝ) ∧ a * p < (N : ℝ) ∧
      ∃ r : ℝ, 1 < r ∧ θ - 1 < (N : ℝ) / r ∧ (N : ℝ) / r < θ ∧
        (N : ℝ) < a * p * r ∧ (N : ℝ) < a * m * r := by
  have hmin_pos : 0 < min m p := lt_min hm hp
  have hmax_pos : 0 < max m p := lt_max_of_lt_left hm
  have ha_pos : 0 < a := lt_of_le_of_lt (div_nonneg (le_max_right _ _) hmin_pos.le) ha_low
  have ha_min : max (θ - 1) 0 < a * min m p := (div_lt_iff₀ hmin_pos).mp ha_low
  have ha_max : a * max m p < (N : ℝ) := (lt_div_iff₀ hmax_pos).mp ha_high
  have ham_gt : max (θ - 1) 0 < a * m :=
    ha_min.trans_le (mul_le_mul_of_nonneg_left (min_le_left m p) ha_pos.le)
  have hap_gt : max (θ - 1) 0 < a * p :=
    ha_min.trans_le (mul_le_mul_of_nonneg_left (min_le_right m p) ha_pos.le)
  have ham_lt : a * m < (N : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left m p) ha_pos.le).trans_lt ha_max
  have hap_lt : a * p < (N : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_right m p) ha_pos.le).trans_lt ha_max
  have hθ_gt : max (θ - 1) 0 < θ := max_lt (by linarith) hθ0
  have hupper_gt : max (θ - 1) 0 < min θ (min (a * m) (a * p)) :=
    lt_min hθ_gt (lt_min ham_gt hap_gt)
  set ξ : ℝ := (max (θ - 1) 0 + min θ (min (a * m) (a * p))) / 2
  have hξ_gt : max (θ - 1) 0 < ξ := by dsimp only [ξ]; linarith
  have hξ_pos : 0 < ξ := (le_max_right (θ - 1) 0).trans_lt hξ_gt
  have hξ_lt : ξ < min θ (min (a * m) (a * p)) := by dsimp only [ξ]; linarith
  have hξ_θ : ξ < θ := hξ_lt.trans_le (min_le_left _ _)
  have hξ_am : ξ < a * m := (hξ_lt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hξ_ap : ξ < a * p := (hξ_lt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  set r : ℝ := (N : ℝ) / ξ
  have hr1 : 1 < r := (one_lt_div hξ_pos).mpr (hξ_θ.trans hθN)
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hNr : (N : ℝ) / r = ξ := div_div_cancel₀ (hθ0.trans hθN).ne'
  refine ⟨ha_pos, ham_lt, hap_lt, r, hr1, ?_, ?_, ?_, ?_⟩
  · rw [hNr]
    exact (le_max_left (θ - 1) 0).trans_lt hξ_gt
  · rw [hNr]
    exact hξ_θ
  · exact (div_lt_iff₀ hr_pos).mp (by rwa [hNr])
  · exact (div_lt_iff₀ hr_pos).mp (by rwa [hNr])

/-- Algebraic decomposition of the net activator-inhibitor decay exponent
$a p - (a m / (1 + s)) q = a + a (p - 1) (1 - \sigma)$ for $p \ne 1$ and $s + 1 \ne 0$. -/
theorem powerKernel_profile_exponent_identity {a p q m s : ℝ} (hp : p ≠ 1) (hs : s + 1 ≠ 0) :
    a * p - (a * m / (1 + s)) * q = a + a * (p - 1) * (1 - turingSigma p q m s) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have hs1 : 1 + s ≠ 0 := by rwa [add_comm]
  rw [turingSigma_apply]
  field_simp [hp1, hs, hs1]
  ring

/-- In the anti-Turing regime $\sigma \le 1$ with $a \ge 0$, $p > 1$, and $s > -1$, the polynomial
profile exponents satisfy $a \le a p - (a m / (1 + s)) q$. -/
theorem le_powerKernel_profile_exponent {a p q m s : ℝ}
    (ha : 0 ≤ a) (hp : 1 < p) (hs : -1 < s) (hσ : turingSigma p q m s ≤ 1) :
    a ≤ a * p - (a * m / (1 + s)) * q := by
  rw [powerKernel_profile_exponent_identity hp.ne' (by linarith)]
  have hnonneg : 0 ≤ a * (p - 1) * (1 - turingSigma p q m s) :=
    mul_nonneg (mul_nonneg ha (by linarith)) (by linarith)
  linarith

/-- Main existence theorem for the steady-state non-local Gierer-Meinhardt system under polynomial
kernel decay: in the anti-Turing regime $\sigma \le 1$ with $p > 1$ and $q, m, s > 0$, if $J$ is
an admissible kernel with Riesz exponent $\theta \in (0, N)$ satisfying `HasPowerKernelDecay` and
$\rho \in C^{0,\gamma}(\mathbb{R}^N)$ ($0 < \gamma < 1$) satisfies
$\rho(x) \simeq (1 + \|x\|)^{-a}$ with $\max(\theta - 1, 0) / \min(m, p) < a < N / \max(m, p)$,
then there exist constants $c, C > 0$ such that for all $\lambda > 0$, $\mu \ge C$, and
$\lambda^{p(s+1)/q - m} \ge c \mu$, the system admits a positive classical solution on
$\mathbb{R}^N$. -/
theorem exists_isPositiveClassicalSolution_powerKernel {N : ℕ}
    {θ p q m s a : ℝ} {γ : ℝ≥0} {J ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hp : 1 < p) (hq : 0 < q) (hm : 0 < m) (hs : 0 < s)
    (hσ : turingSigma p q m s ≤ 1)
    (hJ : IsAdmissibleKernel θ J) (hP : HasPowerKernelDecay J)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ_hol : MemHolder γ ρ)
    (ha_low : max (θ - 1) 0 / min m p < a) (ha_high : a < (N : ℝ) / max m p)
    (hρ_asymp : AsympEquiv ρ (powerWeight a)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ lam μ : ℝ, 0 < lam → C ≤ μ →
        c * μ ≤ lam ^ deathRateExponent p q m s →
        ∃ u v : EuclideanSpace ℝ (Fin N) → ℝ,
          IsPositiveClassicalSolution J ρ p q m s lam μ u v := by
  have hN : 1 ≤ N := hJ.one_le_dim
  obtain ⟨hθ0, hθN, hJ_cd, hJ_pos, _⟩ := isAdmissibleKernel_iff.mp hJ
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨ha_pos, ham_lt, hap_lt, r, hr1, hr_low, hr_high, hap_r, ham_r⟩ :=
    exists_lebesgue_exponent_of_power_bounds hθ0 hθN hm hp0 ha_low ha_high
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have ham_pos : 0 < a * m := mul_pos ha_pos hm
  have hap_pos : 0 < a * p := mul_pos ha_pos hp0
  have hpsi_a : psiProfile (N := N) a 0 = phiProfile a :=
    (phiProfile_eq_psiProfile_zero a).symm
  have hpsi_p : psiProfile (N := N) (a * p) (0 * p) = phiProfile (a * p) := by
    rw [zero_mul, ← phiProfile_eq_psiProfile_zero]
  have hpsi_m : psiProfile (N := N) (a * m) (0 * m) = phiProfile (a * m) := by
    rw [zero_mul, ← phiProfile_eq_psiProfile_zero]
  have hLp_p : MemLp (psiProfile (N := N) (a * p) (0 * p)) (ENNReal.ofReal r) volume := by
    rw [hpsi_p]
    exact memLp_phiProfile_ofReal hr_pos hap_r
  have hLp_m : MemLp (psiProfile (N := N) (a * m) (0 * m)) (ENNReal.ofReal r) volume := by
    rw [hpsi_m]
    exact memLp_phiProfile_ofReal hr_pos ham_r
  obtain ⟨hconv_p_int, hconv_p_asymp⟩ :=
    asympEquiv_kernelConv_phiProfile_of_hasPowerKernelDecay hN hJ_cd hJ_pos hP
      (contDiff_phiProfile (a * p)).continuous.aestronglyMeasurable
      (AsympEquiv.refl_of_pos (phiProfile_pos (a * p)))
      hap_pos hap_lt
  obtain ⟨hconv_m_int, hconv_m_asymp⟩ :=
    asympEquiv_kernelConv_phiProfile_of_hasPowerKernelDecay hN hJ_cd hJ_pos hP
      (contDiff_phiProfile (a * m)).continuous.aestronglyMeasurable
      (AsympEquiv.refl_of_pos (phiProfile_pos (a * m)))
      ham_pos ham_lt
  have hconv_p_int' :
      ∀ x, Integrable (fun z ↦ J (x - z) * psiProfile (a * p) (0 * p) z) volume := by
    simpa only [hpsi_p] using hconv_p_int
  have hconv_p_asymp' :
      AsympEquiv (kernelConv J (psiProfile (a * p) (0 * p))) (psiProfile (a * p) 0) := by
    rwa [hpsi_p, ← phiProfile_eq_psiProfile_zero]
  have hconv_m_int' :
      ∀ x, Integrable (fun z ↦ J (x - z) * psiProfile (a * m) (0 * m) z) volume := by
    simpa only [hpsi_m] using hconv_m_int
  have hconv_m_asymp' :
      AsympEquiv (kernelConv J (psiProfile (a * m) (0 * m))) (psiProfile (a * m) 0) := by
    rwa [hpsi_m, ← phiProfile_eq_psiProfile_zero]
  have hρ_psi : AsympEquiv ρ (psiProfile a 0) := by
    rw [hpsi_a]
    exact hρ_asymp.trans (asympEquiv_phiProfile_powerWeight ha_pos.le).symm
  exact exists_isPositiveClassicalSolution_of_profile_conv hJ hp hq hm hs.le hσ
    ha_pos.le le_rfl (by linarith) ham_pos.le le_rfl (by linarith)
    (le_powerKernel_profile_exponent ha_pos.le hp (by linarith) hσ)
    (by norm_num)
    hr1 hr_low hr_high hLp_p hLp_m hγ0 hγ1
    (IsLocHolder.of_memHolder hρ_hol) hρ_psi
    hconv_p_int' hconv_p_asymp' hconv_m_int' hconv_m_asymp'

/-- When $\theta \le 1$ and $m, p > 0$, the polynomial source-decay condition
$\max(\theta - 1, 0) / \min(m, p) < a < N / \max(m, p)$ simplifies to $0 < a < N / \max(m, p)$. -/
theorem powerKernel_exponent_range_iff_of_le_one {N : ℕ} {θ m p a : ℝ}
    (hθ : θ ≤ 1) (hm : 0 < m) (hp : 0 < p) :
    (max (θ - 1) 0 / min m p < a ∧ a < (N : ℝ) / max m p) ↔
      (0 < a ∧ a < (N : ℝ) / max m p) := by
  have hmin_pos : 0 < min m p := lt_min hm hp
  have hmax_zero : max (θ - 1) 0 = 0 := max_eq_right (by linarith)
  refine and_congr_left fun _ ↦ ?_
  rw [div_lt_iff₀ hmin_pos, hmax_zero, mul_pos_iff_of_pos_right hmin_pos]

/-- Concrete multidimensional witness on $\mathbb{R}^3$ ($N = 3$, $p = 2$, $q = m = s = 1$,
$\sigma = 1/2$, $\gamma = 1/2$, $\theta = 1$, $\alpha = 4$, $a = 1$,
$J(y) = (1 + \|y\|)^{-4}$, and $\rho = \Phi_1$) jointly verifying all standing and polynomial
kernel-decay hypotheses, failure of exponential kernel decay for every threshold $M_J$, global
$L^1(\mathbb{R}^3)$ integrability of $J$, and existence of positive mortality rates
$(\lambda, \mu)$ with a positive classical solution $(u, v)$ on $\mathbb{R}^3$. -/
theorem powerKernel_existence_witness_dim3 :
    let J : EuclideanSpace ℝ (Fin 3) → ℝ := powerKernel 4
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := phiProfile 1
    0 < turingSigma 2 1 1 1 ∧ turingSigma 2 1 1 1 ≤ 1 ∧
      IsAdmissibleKernel 1 J ∧ HasPowerKernelDecay J ∧
      (¬ ∃ M_J : ℝ, HasExpKernelDecay J M_J) ∧
      MeasureTheory.Integrable J MeasureTheory.volume ∧
      MemHolder (1 / 2) ρ ∧ AsympEquiv ρ (powerWeight 1) ∧
      max ((1 : ℝ) - 1) 0 / min (1 : ℝ) 2 < 1 ∧
      (1 : ℝ) < ((3 : ℕ) : ℝ) / max (1 : ℝ) 2 ∧
      ∃ lam μ : ℝ, 0 < lam ∧ 0 < μ ∧
        ∃ u v : EuclideanSpace ℝ (Fin 3) → ℝ,
          IsPositiveClassicalSolution J ρ 2 1 1 1 lam μ u v := by
  intro J ρ
  have hσ_pos : 0 < turingSigma 2 1 1 1 := by rw [turingSigma_apply]; norm_num
  have hσ_le : turingSigma 2 1 1 1 ≤ 1 := by rw [turingSigma_apply]; norm_num
  have hJ_adm : IsAdmissibleKernel 1 J :=
    isAdmissibleKernel_powerKernel (by norm_num) (by norm_num) (by norm_num)
  have hJ_pow : HasPowerKernelDecay J :=
    hasPowerKernelDecay_powerKernel (by omega) (by norm_num)
  have hJ_no_exp : ¬ ∃ M_J : ℝ, HasExpKernelDecay J M_J := by
    rintro ⟨M_J, hE⟩
    exact not_hasExpKernelDecay_powerKernel (by omega) (by norm_num) hE
  have hJ_int : Integrable J volume := integrable_powerKernel (by norm_num)
  have hρ_hol : MemHolder (1 / 2) ρ := memHolder_phiProfile (by norm_num) (by norm_num)
  have hρ_asymp : AsympEquiv ρ (powerWeight 1) :=
    asympEquiv_phiProfile_powerWeight (by norm_num)
  have ha_low : max ((1 : ℝ) - 1) 0 / min (1 : ℝ) 2 < 1 := by norm_num
  have ha_high : (1 : ℝ) < ((3 : ℕ) : ℝ) / max (1 : ℝ) 2 := by norm_num
  obtain ⟨c, C, hc, hC, hex⟩ :=
    exists_isPositiveClassicalSolution_powerKernel
      (p := 2) (q := 1) (m := 1) (s := 1) (γ := (1 / 2 : ℝ≥0))
      (θ := 1) (a := 1) (J := J) (ρ := ρ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ_le
      hJ_adm hJ_pow (by norm_num) (by norm_num) hρ_hol
      ha_low ha_high hρ_asymp
  set lam : ℝ := c * C + 1
  have hlam : 0 < lam := by positivity
  have hcurve : c * C ≤ lam ^ deathRateExponent 2 1 1 1 := by
    rw [deathRateExponent_apply]
    norm_num
    have hcc : 0 < c * C := mul_pos hc hC
    dsimp only [lam]
    nlinarith [sq_nonneg (c * C)]
  obtain ⟨u, v, huv⟩ := hex lam C hlam le_rfl hcurve
  exact ⟨hσ_pos, hσ_le, hJ_adm, hJ_pow, hJ_no_exp, hJ_int, hρ_hol, hρ_asymp, ha_low, ha_high,
    ⟨lam, C, hlam, hC, u, v, huv⟩⟩

/-! ### 2. Singular Riesz potential kernel: existence, remarks, dichotomy, and witness -/

/-- Algebraic decomposition of the shifted Riesz potential profile exponent
$(a p - \theta) - ((a m - \theta) / (1 + s)) q = a + a (p - 1) (1 - \sigma) -
\theta (1 - q / (s + 1))$ for $p \ne 1$ and $s + 1 \ne 0$. -/
theorem rieszKernel_profile_exponent_identity {θ a p q m s : ℝ}
    (hp : p ≠ 1) (hs : s + 1 ≠ 0) :
    (a * p - θ) - ((a * m - θ) / (1 + s)) * q =
      a + a * (p - 1) * (1 - turingSigma p q m s) - θ * (1 - q / (s + 1)) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have hs1 : 1 + s ≠ 0 := by rwa [add_comm]
  rw [turingSigma_apply]
  field_simp [hp1, hs, hs1]
  ring

/-- When $p > 1$, $s > -1$, and $\theta (1 - q / (s + 1)) \le a (p - 1) (1 - \sigma)$, the Riesz
potential profile exponents satisfy $a \le (a p - \theta) - ((a m - \theta) / (1 + s)) q$. -/
theorem le_rieszKernel_profile_exponent {θ a p q m s : ℝ}
    (hp : 1 < p) (hs : -1 < s)
    (hna2 : θ * (1 - q / (s + 1)) ≤ a * (p - 1) * (1 - turingSigma p q m s)) :
    a ≤ (a * p - θ) - ((a * m - θ) / (1 + s)) * q := by
  rw [rieszKernel_profile_exponent_identity hp.ne' (by linarith)]
  linarith

/-- Existence of positive classical solutions for the steady-state non-local Gierer-Meinhardt
system driven by the singular Riesz potential kernel $J(y) = \|y\|^{\theta - N}$
($0 < \theta < N$): in the strict anti-Turing regime $\sigma < 1$ with $p > 1$ and $q, m, s > 0$,
if $\rho \in C^{0,\gamma}(\mathbb{R}^N)$ ($0 < \gamma < 1$) satisfies
$\rho(x) \simeq (1 + \|x\|)^{-a}$ with $\theta / \min(m, p) < a < N / \max(m, p)$ and
$\theta (1 - q / (s + 1)) \le a (p - 1) (1 - \sigma)$, then there exist constants $c, C > 0$ such
that for all $\lambda > 0$, $\mu \ge C$, and $\lambda^{p(s+1)/q - m} \ge c \mu$, the system admits
a positive classical solution on $\mathbb{R}^N$. -/
theorem exists_isPositiveClassicalSolution_rieszKernel {N : ℕ}
    {θ p q m s a : ℝ} {γ : ℝ≥0} {ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hθ0 : 0 < θ) (hθN : θ < (N : ℝ))
    (hp : 1 < p) (hq : 0 < q) (hm : 0 < m) (hs : 0 < s)
    (hσ : turingSigma p q m s < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ_hol : MemHolder γ ρ)
    (ha_low : θ / min m p < a) (ha_high : a < (N : ℝ) / max m p)
    (hna2 : θ * (1 - q / (s + 1)) ≤ a * (p - 1) * (1 - turingSigma p q m s))
    (hρ_asymp : AsympEquiv ρ (powerWeight a)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ lam μ : ℝ, 0 < lam → C ≤ μ →
        c * μ ≤ lam ^ deathRateExponent p q m s →
        ∃ u v : EuclideanSpace ℝ (Fin N) → ℝ,
          IsPositiveClassicalSolution (rieszKernel N θ) ρ p q m s lam μ u v := by
  have hJ : IsAdmissibleKernel θ (rieszKernel N θ) := isAdmissibleKernel_rieszKernel hθ0 hθN
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmin_pos : 0 < min m p := lt_min hm hp0
  have hmax_pos : 0 < max m p := lt_max_of_lt_left hm
  have ha_pos : 0 < a := (div_pos hθ0 hmin_pos).trans ha_low
  have ha_min : θ < a * min m p := (div_lt_iff₀ hmin_pos).mp ha_low
  have ha_max : a * max m p < (N : ℝ) := (lt_div_iff₀ hmax_pos).mp ha_high
  have hθ_am : θ < a * m :=
    ha_min.trans_le (mul_le_mul_of_nonneg_left (min_le_left m p) ha_pos.le)
  have hθ_ap : θ < a * p :=
    ha_min.trans_le (mul_le_mul_of_nonneg_left (min_le_right m p) ha_pos.le)
  have ham_N : a * m < (N : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left m p) ha_pos.le).trans_lt ha_max
  have hap_N : a * p < (N : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_right m p) ha_pos.le).trans_lt ha_max
  have ham_sub_pos : 0 < a * m - θ := sub_pos.mpr hθ_am
  set ξ : ℝ := (max (θ - 1) 0 + θ) / 2
  have hθ_gt_max : max (θ - 1) 0 < θ := max_lt (by linarith) hθ0
  have hξ_gt : max (θ - 1) 0 < ξ := by dsimp only [ξ]; linarith
  have hξ_pos : 0 < ξ := (le_max_right (θ - 1) 0).trans_lt hξ_gt
  have hξ_lt_θ : ξ < θ := by dsimp only [ξ]; linarith
  set r : ℝ := (N : ℝ) / ξ
  have hr1 : 1 < r := (one_lt_div hξ_pos).mpr (hξ_lt_θ.trans hθN)
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hNr : (N : ℝ) / r = ξ := div_div_cancel₀ (hθ0.trans hθN).ne'
  have hr_low : θ - 1 < (N : ℝ) / r := by
    rw [hNr]
    exact (le_max_left (θ - 1) 0).trans_lt hξ_gt
  have hr_high : (N : ℝ) / r < θ := by rw [hNr]; exact hξ_lt_θ
  have hap_r : (N : ℝ) < a * p * r :=
    (div_lt_iff₀ hr_pos).mp (by rw [hNr]; exact hξ_lt_θ.trans hθ_ap)
  have ham_r : (N : ℝ) < a * m * r :=
    (div_lt_iff₀ hr_pos).mp (by rw [hNr]; exact hξ_lt_θ.trans hθ_am)
  have hpsi_a : psiProfile (N := N) a 0 = phiProfile a :=
    (phiProfile_eq_psiProfile_zero a).symm
  have hpsi_p : psiProfile (N := N) (a * p) (0 * p) = phiProfile (a * p) := by
    rw [zero_mul, ← phiProfile_eq_psiProfile_zero]
  have hpsi_m : psiProfile (N := N) (a * m) (0 * m) = phiProfile (a * m) := by
    rw [zero_mul, ← phiProfile_eq_psiProfile_zero]
  have hLp_p : MemLp (psiProfile (N := N) (a * p) (0 * p)) (ENNReal.ofReal r) volume := by
    rw [hpsi_p]
    exact memLp_phiProfile_ofReal hr_pos hap_r
  have hLp_m : MemLp (psiProfile (N := N) (a * m) (0 * m)) (ENNReal.ofReal r) volume := by
    rw [hpsi_m]
    exact memLp_phiProfile_ofReal hr_pos ham_r
  obtain ⟨hconv_p_int, hconv_p_asymp⟩ :=
    asympEquiv_kernelConv_rieszKernel_of_asympEquiv hθ0 hθ_ap hap_N
      (contDiff_phiProfile (a * p)).continuous.aestronglyMeasurable
      (AsympEquiv.refl_of_pos (phiProfile_pos (a * p)))
  obtain ⟨hconv_m_int, hconv_m_asymp⟩ :=
    asympEquiv_kernelConv_rieszKernel_of_asympEquiv hθ0 hθ_am ham_N
      (contDiff_phiProfile (a * m)).continuous.aestronglyMeasurable
      (AsympEquiv.refl_of_pos (phiProfile_pos (a * m)))
  have hconv_p_int' : ∀ x,
      Integrable (fun z ↦ rieszKernel N θ (x - z) * psiProfile (a * p) (0 * p) z) volume := by
    simpa only [hpsi_p] using hconv_p_int
  have hconv_p_asymp' : AsympEquiv
      (kernelConv (rieszKernel N θ) (psiProfile (a * p) (0 * p)))
      (psiProfile (a * p - θ) 0) := by
    rwa [hpsi_p, ← phiProfile_eq_psiProfile_zero]
  have hconv_m_int' : ∀ x,
      Integrable (fun z ↦ rieszKernel N θ (x - z) * psiProfile (a * m) (0 * m) z) volume := by
    simpa only [hpsi_m] using hconv_m_int
  have hconv_m_asymp' : AsympEquiv
      (kernelConv (rieszKernel N θ) (psiProfile (a * m) (0 * m)))
      (psiProfile (a * m - θ) 0) := by
    rwa [hpsi_m, ← phiProfile_eq_psiProfile_zero]
  have hρ_psi : AsympEquiv ρ (psiProfile a 0) := by
    rw [hpsi_a]
    exact hρ_asymp.trans (asympEquiv_phiProfile_powerWeight ha_pos.le).symm
  exact exists_isPositiveClassicalSolution_of_profile_conv hJ hp hq hm hs.le hσ.le
    ha_pos.le le_rfl (by linarith) ham_sub_pos.le le_rfl (by linarith)
    (le_rieszKernel_profile_exponent hp (by linarith) hna2)
    (by norm_num)
    hr1 hr_low hr_high hLp_p hLp_m hγ0 hγ1
    (IsLocHolder.of_memHolder hρ_hol) hρ_psi
    hconv_p_int' hconv_p_asymp' hconv_m_int' hconv_m_asymp'

/-- For $\theta > 0$ and $m, p > 0$, the Riesz lower source-decay threshold $\theta / \min(m, p)$
strictly exceeds the $L^1$ power-kernel lower threshold $\max(\theta - 1, 0) / \min(m, p)$. -/
theorem rieszKernel_lower_bound_gt_powerKernel_lower_bound {θ m p : ℝ}
    (hθ : 0 < θ) (hm : 0 < m) (hp : 0 < p) :
    max (θ - 1) 0 / min m p < θ / min m p :=
  div_lt_div_of_pos_right (max_lt (by linarith) hθ) (lt_min hm hp)

/-- When $\theta > 0$, $a \ge 0$, $p > 1$, $s > -1$, $\sigma \le 1$, and $q \ge s + 1$, the Riesz
compatibility condition $\theta (1 - q / (s + 1)) \le a (p - 1) (1 - \sigma)$ holds
automatically. -/
theorem rieszKernel_compat_of_add_one_le {θ a p q m s : ℝ}
    (hθ : 0 < θ) (ha : 0 ≤ a) (hp : 1 < p) (hs : -1 < s)
    (hσ : turingSigma p q m s ≤ 1) (hq : s + 1 ≤ q) :
    θ * (1 - q / (s + 1)) ≤ a * (p - 1) * (1 - turingSigma p q m s) := by
  have hs1 : 0 < s + 1 := by linarith
  have h1_le : 1 ≤ q / (s + 1) := (one_le_div hs1).mpr hq
  have hlhs_nonpos : θ * (1 - q / (s + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hθ.le (by linarith)
  have hrhs_nonneg : 0 ≤ a * (p - 1) * (1 - turingSigma p q m s) :=
    mul_nonneg (mul_nonneg ha (by linarith)) (by linarith)
  exact hlhs_nonpos.trans hrhs_nonneg

/-- Combined nonexistence-existence dichotomy for the steady-state non-local Gierer-Meinhardt
system with the singular Riesz potential kernel $J(y) = \|y\|^{\theta - N}$ ($0 < \theta < N$),
reaction exponents $p > 1$ and $q, m, s > 0$, and source $\rho \in C^{0,\gamma}(\mathbb{R}^N)$
($0 < \gamma < 1$) satisfying $\rho(x) \simeq (1 + \|x\|)^{-a}$ ($a > 0$):
(i) if $a \le \theta / \min(m, p)$, no positive classical solution exists for any $\lambda > 0$
and $\mu \in \mathbb{R}$;
(ii) if $\sigma < 1$, $\theta / \min(m, p) < a < N / \max(m, p)$, and
$\theta (1 - q / (s + 1)) \le a (p - 1) (1 - \sigma)$, there exist mortality thresholds
$c, C > 0$ yielding positive classical solutions whenever $\lambda > 0$, $\mu \ge C$, and
$\lambda^{p(s+1)/q - m} \ge c \mu$. -/
theorem rieszKernel_dichotomy {N : ℕ}
    {θ p q m s a : ℝ} {γ : ℝ≥0} {ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hθ0 : 0 < θ) (hθN : θ < (N : ℝ))
    (hp : 1 < p) (hq : 0 < q) (hm : 0 < m) (hs : 0 < s)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ_hol : MemHolder γ ρ)
    (ha0 : 0 < a) (hρ_asymp : AsympEquiv ρ (powerWeight a)) :
    (a ≤ θ / min m p →
      ∀ lam μ : ℝ, 0 < lam →
        ¬ ∃ u v : EuclideanSpace ℝ (Fin N) → ℝ,
          IsPositiveClassicalSolution (rieszKernel N θ) ρ p q m s lam μ u v) ∧
    (turingSigma p q m s < 1 →
      θ / min m p < a →
      a < (N : ℝ) / max m p →
      θ * (1 - q / (s + 1)) ≤ a * (p - 1) * (1 - turingSigma p q m s) →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ lam μ : ℝ, 0 < lam → C ≤ μ →
          c * μ ≤ lam ^ deathRateExponent p q m s →
          ∃ u v : EuclideanSpace ℝ (Fin N) → ℝ,
            IsPositiveClassicalSolution (rieszKernel N θ) ρ p q m s lam μ u v) :=
  ⟨fun ha_le _ _ hlam ↦
      not_exists_isPositiveClassicalSolution_rieszKernel hθ0 hθN (zero_lt_one.trans hp) hm hlam
        ha0 ha_le hρ_asymp,
   fun hσ ha_low ha_high hna2 ↦
      exists_isPositiveClassicalSolution_rieszKernel hθ0 hθN hp hq hm hs hσ hγ0 hγ1 hρ_hol
        ha_low ha_high hna2 hρ_asymp⟩

/-- Concrete multidimensional witness on $\mathbb{R}^3$ ($N = 3$, $\theta = 1/2$, $p = 2$,
$q = 3/2$, $m = 1/2$, $s = 1$, $\sigma = 3/8$, $a = 5/4$, $\gamma = 1/2$,
$J(y) = \|y\|^{-5/2}$, and $\rho = \Phi_{5/4}$) in the non-degenerate regime $q < s + 1$ where
$\theta (1 - q / (s + 1)) = 1/8 > 0$, jointly verifying admissibility, non-membership of $J$ in
$L^r(\mathbb{R}^3)$ for every $1 \le r \le \infty$, all parameter and compatibility bounds, and
existence of positive mortality rates $(\lambda, \mu)$ with a positive classical solution $(u, v)$
on $\mathbb{R}^3$. -/
theorem rieszKernel_existence_witness_dim3 :
    let J : EuclideanSpace ℝ (Fin 3) → ℝ := rieszKernel 3 (1 / 2)
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := phiProfile (5 / 4)
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < (3 : ℕ) ∧
      IsAdmissibleKernel (1 / 2) J ∧
      (∀ r : ℝ≥0∞, 1 ≤ r → ¬ MeasureTheory.MemLp J r MeasureTheory.volume) ∧
      0 < turingSigma 2 (3 / 2) (1 / 2) 1 ∧
      turingSigma 2 (3 / 2) (1 / 2) 1 < 1 ∧
      MemHolder (1 / 2) ρ ∧ AsympEquiv ρ (powerWeight (5 / 4)) ∧
      (1 / 2 : ℝ) / min (1 / 2 : ℝ) 2 < 5 / 4 ∧
      (5 / 4 : ℝ) < ((3 : ℕ) : ℝ) / max (1 / 2 : ℝ) 2 ∧
      0 < (1 / 2 : ℝ) * (1 - (3 / 2 : ℝ) / (1 + 1)) ∧
      (1 / 2 : ℝ) * (1 - (3 / 2 : ℝ) / (1 + 1)) ≤
        (5 / 4 : ℝ) * (2 - 1) * (1 - turingSigma 2 (3 / 2) (1 / 2) 1) ∧
      ∃ lam μ : ℝ, 0 < lam ∧ 0 < μ ∧
        ∃ u v : EuclideanSpace ℝ (Fin 3) → ℝ,
          IsPositiveClassicalSolution J ρ 2 (3 / 2) (1 / 2) 1 lam μ u v := by
  intro J ρ
  have hθ0 : 0 < (1 / 2 : ℝ) := by norm_num
  have hθ3 : (1 / 2 : ℝ) < (3 : ℕ) := by norm_num
  have hJ_adm : IsAdmissibleKernel (1 / 2) J := isAdmissibleKernel_rieszKernel hθ0 hθ3
  have hJ_not_lp : ∀ r : ℝ≥0∞, 1 ≤ r → ¬ MemLp J r volume :=
    fun r hr ↦ not_memLp_rieszKernel hθ0 hθ3 hr
  have hσ_pos : 0 < turingSigma 2 (3 / 2) (1 / 2) 1 := by rw [turingSigma_apply]; norm_num
  have hσ_lt : turingSigma 2 (3 / 2) (1 / 2) 1 < 1 := by rw [turingSigma_apply]; norm_num
  have hρ_hol : MemHolder (1 / 2) ρ := memHolder_phiProfile (by norm_num) (by norm_num)
  have hρ_asymp : AsympEquiv ρ (powerWeight (5 / 4)) :=
    asympEquiv_phiProfile_powerWeight (by norm_num)
  have ha_low : (1 / 2 : ℝ) / min (1 / 2 : ℝ) 2 < 5 / 4 := by norm_num
  have ha_high : (5 / 4 : ℝ) < ((3 : ℕ) : ℝ) / max (1 / 2 : ℝ) 2 := by norm_num
  have hna2_pos : 0 < (1 / 2 : ℝ) * (1 - (3 / 2 : ℝ) / (1 + 1)) := by norm_num
  have hna2 : (1 / 2 : ℝ) * (1 - (3 / 2 : ℝ) / (1 + 1)) ≤
      (5 / 4 : ℝ) * (2 - 1) * (1 - turingSigma 2 (3 / 2) (1 / 2) 1) := by
    rw [turingSigma_apply]
    norm_num
  obtain ⟨c, C, hc, hC, hex⟩ :=
    exists_isPositiveClassicalSolution_rieszKernel
      (N := 3) (θ := 1 / 2) (p := 2) (q := 3 / 2) (m := 1 / 2) (s := 1)
      (a := 5 / 4) (γ := (1 / 2 : ℝ≥0)) (ρ := ρ)
      hθ0 hθ3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ_lt
      (by norm_num) (by norm_num) hρ_hol ha_low ha_high hna2 hρ_asymp
  set lam : ℝ := c * C + 1
  have hcc : 0 < c * C := mul_pos hc hC
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hlam1 : 1 ≤ lam := by dsimp only [lam]; linarith
  have hcurve : c * C ≤ lam ^ deathRateExponent 2 (3 / 2) (1 / 2) 1 := by
    rw [deathRateExponent_apply]
    calc
      c * C ≤ lam := by dsimp only [lam]; linarith
      _ = lam ^ (1 : ℝ) := (Real.rpow_one lam).symm
      _ ≤ lam ^ ((2 : ℝ) * (1 + 1) / (3 / 2) - 1 / 2) :=
        Real.rpow_le_rpow_of_exponent_le hlam1 (by norm_num)
  obtain ⟨u, v, huv⟩ := hex lam C hlam le_rfl hcurve
  exact ⟨hθ0, hθ3, hJ_adm, hJ_not_lp, hσ_pos, hσ_lt, hρ_hol, hρ_asymp, ha_low, ha_high,
    hna2_pos, hna2, ⟨lam, C, hlam, hC, u, v, huv⟩⟩

end Papers.arxiv_2506_12426
