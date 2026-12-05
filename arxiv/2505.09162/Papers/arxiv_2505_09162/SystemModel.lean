module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bora Bozkurt, Hasan Atalay Gunel, Mohaned
   Chraiti, Ibrahim Hokelek, Ali Gorcin, Ali Ghrayeb, "Theoretical and Experimental Assessment
   of Large Beam Codebook at mmWave Devices: How Much is Enough?", arXiv:2505.09162 (v1),
   https://arxiv.org/abs/2505.09162. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# System Model and ULA Array Gain (`arXiv:2505.09162v1`, Sections II and III-A)

This module formalizes the mmWave phased-array system model and the Uniform Linear Array (ULA)
array-gain and geometric-series reduction from Sections II and III-A of Bozkurt et al.,
*Theoretical and Experimental Assessment of Large Beam Codebook at mmWave Devices: How Much is
Enough?* (`arXiv:2505.09162v1`):

* Discrete $M$-bit phase-shifter settings $\mathcal{\Phi}_M = \{2\pi k / 2^M \mid 0 \le k < 2^M\}$
  and initial $N$-antenna codebook space of cardinality $(2^M)^N$ (yielding $1024^4$ for a
  4-antenna ULA and $1024^{16}$ for a 16-antenna URA with 10-bit phase shifters).
* ULA array manifold vector $\mathbf{a}(\theta)$ (Eqs. (1)–(2)), unit-norm analog beam-steering
  vector $\mathbf{w}(\phi)$, and antenna array gain $G(\mathbf{w}, \theta + \Delta)$ (Eq. (3)).
* Matched optimal steering vector $\mathbf{w}_{\theta+\Delta}$ (Eqs. (4)–(5)) and the sharp maximum
  array gain bound $G(\mathbf{w}, \theta + \Delta) \le N |\beta|^2$ with equality at the matched
  phase profile (Eq. (6)).
* Phase deviation $z = \frac{2\pi}{\lambda} d (\sin(\theta + \Delta) - \sin(\theta))$,
  achievable-to-maximum array gain ratio $D_\theta(\Delta)$ (Eqs. (7a)–(8)), closed-form
  geometric-series and Fejér/Dirichlet kernel identities (Eq. (9)), degradation factor
  $\gamma_{\mathrm{f}} = 10^{\gamma/10}$, and equivalence of
  $D_\theta(\Delta) \ge 1/\gamma_{\mathrm{f}}$ with the cosine alignment inequality (Eq. (10)).
-/

@[expose] public section

namespace Papers.arxiv_2505_09162

open scoped BigOperators
open Complex Real Finset

/-! ## Section II: Discrete Phase Shifters and Initial Codebook Size -/

/-- The $k$-th discrete phase setting $\frac{2\pi k}{2^M}$ of an $M$-bit phase shifter
(Section II, p. 2). -/
noncomputable def phaseShifterAngle (M : ℕ) (k : Fin (2 ^ M)) : ℝ :=
  2 * Real.pi * (k : ℝ) / (2 ^ M : ℝ)

/-- Every discrete phase setting of an $M$-bit phase shifter is non-negative. -/
theorem phaseShifterAngle_nonneg (M : ℕ) (k : Fin (2 ^ M)) :
    0 ≤ phaseShifterAngle M k := by
  unfold phaseShifterAngle
  positivity

/-- Every discrete phase setting of an $M$-bit phase shifter lies strictly below $2\pi$. -/
theorem phaseShifterAngle_lt_two_pi (M : ℕ) (k : Fin (2 ^ M)) :
    phaseShifterAngle M k < 2 * Real.pi := by
  unfold phaseShifterAngle
  have hpow : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
  have hk : (k : ℝ) < (2 ^ M : ℝ) := by exact_mod_cast k.isLt
  rw [div_lt_iff₀ hpow]
  nlinarith [Real.pi_pos]

/-- The index space $\zeta$ of all $N$-antenna steering-vector configurations when each antenna
is controlled by an $M$-bit phase shifter (Section II, p. 2). -/
abbrev InitialCodebookIndex (N M : ℕ) : Type :=
  Fin N → Fin (2 ^ M)

/-- An $N$-antenna array with $M$-bit phase shifters has $(2^M)^N$ total phase-shifter
configurations in the initial codebook $\zeta$ (Section II, p. 2). -/
theorem card_initialCodebookIndex (N M : ℕ) :
    Fintype.card (InitialCodebookIndex N M) = (2 ^ M) ^ N := by
  simp [InitialCodebookIndex]

/-- For the 4-antenna ULA with 10-bit phase shifters in Section V, the initial codebook size is
$1024^4$. -/
theorem card_initialCodebookIndex_ula_experiment :
    Fintype.card (InitialCodebookIndex 4 10) = 1024 ^ 4 := by
  rw [card_initialCodebookIndex]
  norm_num

/-- For the 16-antenna ($4 \times 4$) URA with 10-bit phase shifters in Sections II and V,
the initial codebook size is $1024^{16}$. -/
theorem card_initialCodebookIndex_ura_experiment :
    Fintype.card (InitialCodebookIndex 16 10) = 1024 ^ 16 := by
  rw [card_initialCodebookIndex]
  norm_num

/-! ## Section II & III-A: ULA Array Manifold, Steering Vector, and Array Gain -/

/-- The ULA spatial phase progression $(n : \mathbb{R}) \frac{2\pi}{\lambda} d \sin(\theta)$ at the
$n$-th antenna element (0-indexed, corresponding to $n - 1$ for $n = 1, \dots, N$ in Eq. (1)). -/
noncomputable def ulaPhase (d lam θ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (2 * Real.pi / lam) * d * Real.sin θ

@[simp]
theorem ulaPhase_zero (d lam θ : ℝ) : ulaPhase d lam θ 0 = 0 := by
  simp [ulaPhase]

/-- The ULA array manifold vector $\mathbf{a}(\theta) \in \mathbb{C}^N$ for a ray arriving from
direction of arrival $\theta$ with path-loss factor $\beta$, inter-element spacing $d$, and
wavelength $\lambda$ (Eq. (1) and Eq. (2)). -/
noncomputable def ulaManifoldVec (N : ℕ) (β : ℂ) (d lam θ : ℝ) (n : Fin N) : ℂ :=
  β * Complex.exp (Complex.I * (ulaPhase d lam θ n : ℂ))

/-- The analog beam-steering vector $\mathbf{w}(\phi) \in \mathbb{C}^N$ with phase-shifter profile
$\phi : \mathrm{Fin}\, N \to \mathbb{R}$, normalized by $1/\sqrt{N}$ (Section III-A, p. 3). -/
noncomputable def ulaSteeringVec (N : ℕ) (φ : Fin N → ℝ) (n : Fin N) : ℂ :=
  ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ n : ℂ))

/-- The matched steering phase profile $\phi_n = (n-1)\frac{2\pi}{\lambda} d \sin(\theta)$ that
aligns with the array manifold vector in direction $\theta$ (Eq. (5)). -/
noncomputable def ulaMatchedPhase (N : ℕ) (d lam θ : ℝ) (n : Fin N) : ℝ :=
  ulaPhase d lam θ n

/-- The optimal continuous-phase steering vector $\mathbf{w}_\theta$ pointing toward direction
$\theta$ (Eq. (5)). -/
noncomputable def ulaMatchedSteeringVec (N : ℕ) (d lam θ : ℝ) : Fin N → ℂ :=
  ulaSteeringVec N (ulaMatchedPhase N d lam θ)

/-- Each entry of the ULA array manifold vector has modulus $\|\beta\|$. -/
@[simp]
theorem norm_ulaManifoldVec_apply (N : ℕ) (β : ℂ) (d lam θ : ℝ) (n : Fin N) :
    ‖ulaManifoldVec N β d lam θ n‖ = ‖β‖ := by
  unfold ulaManifoldVec
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Each entry of the ULA steering vector has modulus $1 / \sqrt{N}$. -/
@[simp]
theorem norm_ulaSteeringVec_apply (N : ℕ) (φ : Fin N → ℝ) (n : Fin N) :
    ‖ulaSteeringVec N φ n‖ = 1 / Real.sqrt (N : ℝ) := by
  unfold ulaSteeringVec
  have hcast : (-Complex.I * (φ n : ℂ)) = Complex.I * ((-φ n : ℝ) : ℂ) := by
    push_cast
    ring
  rw [norm_mul, hcast, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- Any ULA steering vector $\mathbf{w}(\phi)$ has unit Euclidean norm squared when $N > 0$. -/
theorem sum_norm_sq_ulaSteeringVec {N : ℕ} (hN : 0 < N) (φ : Fin N → ℝ) :
    ∑ n : Fin N, ‖ulaSteeringVec N φ n‖ ^ 2 = 1 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [norm_ulaSteeringVec_apply, one_div, inv_pow, Real.sq_sqrt (le_of_lt hNr),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (ne_of_gt hNr)

/-- The ULA antenna array gain
$G(\mathbf{w}, \vartheta) = |\mathbf{a}(\vartheta) \cdot \mathbf{w}|^2$
for an incident wave at angle $\vartheta$ and steering phases $\phi$ (Eq. (3)). -/
noncomputable def ulaArrayGain (N : ℕ) (β : ℂ) (d lam : ℝ) (φ : Fin N → ℝ) (ϑ : ℝ) : ℝ :=
  ‖∑ n : Fin N, ulaManifoldVec N β d lam ϑ n * ulaSteeringVec N φ n‖ ^ 2

/-- Expansion of the ULA array gain matching the second equality of Eq. (3):
$G(\mathbf{w}, \vartheta) =
  \frac{|\beta|^2}{N} \left|\sum_{n=1}^N e^{j(\text{phase}_n(\vartheta) - \phi_n)}\right|^2$. -/
theorem ulaArrayGain_eq {N : ℕ} (hN : 0 < N) (β : ℂ) (d lam : ℝ) (φ : Fin N → ℝ) (ϑ : ℝ) :
    ulaArrayGain N β d lam φ ϑ =
      (‖β‖ ^ 2 / (N : ℝ)) *
        ‖∑ n : Fin N, Complex.exp (Complex.I * ((ulaPhase d lam ϑ n - φ n : ℝ) : ℂ))‖ ^ 2 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold ulaArrayGain ulaManifoldVec ulaSteeringVec
  have hterm : ∀ n : Fin N,
      β * Complex.exp (Complex.I * (ulaPhase d lam ϑ n : ℂ)) *
        (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ n : ℂ))) =
      (β * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ulaPhase d lam ϑ n - φ n : ℝ) : ℂ)) := by
    intro n
    have hexp :
        Complex.exp (Complex.I * (ulaPhase d lam ϑ n : ℂ)) *
          Complex.exp (-Complex.I * (φ n : ℂ)) =
        Complex.exp (Complex.I * ((ulaPhase d lam ϑ n - φ n : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      β * Complex.exp (Complex.I * (ulaPhase d lam ϑ n : ℂ)) *
          (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ n : ℂ)))
        = (β * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (ulaPhase d lam ϑ n : ℂ)) *
              Complex.exp (-Complex.I * (φ n : ℂ))) := by ring
      _ = (β * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((ulaPhase d lam ϑ n - φ n : ℝ) : ℂ)) := by rw [hexp]
  simp_rw [hterm, ← Finset.mul_sum, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (N : ℝ)),
    div_pow, one_pow, Real.sq_sqrt (le_of_lt hNr)]
  ring

/-- Upper bound on the ULA array gain for any phase-shifter profile $\phi$ (Eq. (6) and line 203):
$G(\mathbf{w}, \vartheta) \le N |\beta|^2$. -/
theorem ulaArrayGain_le_max (N : ℕ) (β : ℂ) (d lam : ℝ) (φ : Fin N → ℝ) (ϑ : ℝ) :
    ulaArrayGain N β d lam φ ϑ ≤ (N : ℝ) * ‖β‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ulaArrayGain]
  · rw [ulaArrayGain_eq hN]
    have hsum :
        ‖∑ n : Fin N,
          Complex.exp (Complex.I * ((ulaPhase d lam ϑ n - φ n : ℝ) : ℂ))‖ ≤ (N : ℝ) := by
      calc
        ‖∑ n : Fin N, Complex.exp (Complex.I * ((ulaPhase d lam ϑ n - φ n : ℝ) : ℂ))‖
          ≤ ∑ n : Fin N, ‖Complex.exp (Complex.I * ((ulaPhase d lam ϑ n - φ n : ℝ) : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ _n : Fin N, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            exact Complex.norm_exp_I_mul_ofReal _
        _ = (N : ℝ) := by simp
    have hsq :
        ‖∑ n : Fin N, Complex.exp (Complex.I * ((ulaPhase d lam ϑ n - φ n : ℝ) : ℂ))‖ ^ 2 ≤
          (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum 2
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc
      (‖β‖ ^ 2 / (N : ℝ)) *
          ‖∑ n : Fin N, Complex.exp (Complex.I * ((ulaPhase d lam ϑ n - φ n : ℝ) : ℂ))‖ ^ 2
        ≤ (‖β‖ ^ 2 / (N : ℝ)) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (N : ℝ) * ‖β‖ ^ 2 := by
          field_simp [ne_of_gt hNr]

/-- The matched steering vector $\mathbf{w}_\vartheta$ achieves the maximum array gain
$G(\mathbf{w}_\vartheta, \vartheta) = N |\beta|^2$ (Eq. (6)). -/
theorem ulaArrayGain_matched {N : ℕ} (hN : 0 < N) (β : ℂ) (d lam ϑ : ℝ) :
    ulaArrayGain N β d lam (ulaMatchedPhase N d lam ϑ) ϑ = (N : ℝ) * ‖β‖ ^ 2 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [ulaArrayGain_eq hN]
  unfold ulaMatchedPhase
  simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  field_simp [ne_of_gt hNr]

/-- The matched steering phase profile maximizes the ULA array gain over all phase profiles
(Eqs. (4)–(6)). -/
theorem ulaArrayGain_le_matched {N : ℕ} (hN : 0 < N) (β : ℂ) (d lam ϑ : ℝ) (φ : Fin N → ℝ) :
    ulaArrayGain N β d lam φ ϑ ≤ ulaArrayGain N β d lam (ulaMatchedPhase N d lam ϑ) ϑ := by
  rw [ulaArrayGain_matched hN]
  exact ulaArrayGain_le_max N β d lam φ ϑ

/-! ## Section III-A: Phase Deviation, Gain Ratio, and Geometric Series (Eqs. (7a)–(10)) -/

/-- The inter-element phase deviation
$z = \frac{2\pi}{\lambda} d (\sin(\theta + \Delta) - \sin(\theta))$
caused by a DoA deviation $\Delta$ from the steering angle $\theta$ (Section III-A, p. 3). -/
noncomputable def ulaPhaseDev (d lam θ Δ : ℝ) : ℝ :=
  (2 * Real.pi / lam) * d * (Real.sin (θ + Δ) - Real.sin θ)

theorem ulaPhaseDev_def (d lam θ Δ : ℝ) :
    ulaPhaseDev d lam θ Δ = (2 * Real.pi / lam) * d * (Real.sin (θ + Δ) - Real.sin θ) := rfl

@[simp]
theorem ulaPhaseDev_zero (d lam θ : ℝ) : ulaPhaseDev d lam θ 0 = 0 := by
  simp [ulaPhaseDev]

/-- The phase difference between the manifold at $\theta + \Delta$ and the matched steering
phase at $\theta$ equals $n \cdot z$ at element $n$. -/
theorem ulaPhase_sub_ulaMatchedPhase (N : ℕ) (d lam θ Δ : ℝ) (n : Fin N) :
    ulaPhase d lam (θ + Δ) n - ulaMatchedPhase N d lam θ n =
      (n : ℝ) * ulaPhaseDev d lam θ Δ := by
  unfold ulaMatchedPhase ulaPhase ulaPhaseDev
  ring

/-- The normalized ULA array gain ratio $\frac{1}{N^2} \left|\sum_{n=0}^{N-1} e^{j n z}\right|^2$
as a function of the inter-element phase deviation $z$ (Eq. (8)). -/
noncomputable def ulaGainRatio (N : ℕ) (z : ℝ) : ℝ :=
  (1 / (N : ℝ) ^ 2) * ‖∑ n : Fin N, Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z : ℂ))‖ ^ 2

theorem ulaGainRatio_def (N : ℕ) (z : ℝ) :
    ulaGainRatio N z =
      (1 / (N : ℝ) ^ 2) *
        ‖∑ n : Fin N, Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z : ℂ))‖ ^ 2 := rfl

/-- The angular-deviation gain ratio $D_\theta(\Delta)$ for an incident wave at $\theta + \Delta$
when steered toward $\theta$ (Eqs. (7a)–(8)). -/
noncomputable def ulaDeviationGainRatio (N : ℕ) (d lam θ Δ : ℝ) : ℝ :=
  ulaGainRatio N (ulaPhaseDev d lam θ Δ)

/-- When the optimal steering vector achieves the full array gain $N |\beta|^2$, the ratio
$G(\mathbf{w}_\theta, \theta + \Delta) / G(\mathbf{w}_{\theta+\Delta}, \theta + \Delta)$ equals
`ulaDeviationGainRatio N d lam θ Δ` (Eqs. (7a)–(8)). -/
theorem ulaDeviationGainRatio_eq_div {N : ℕ} (hN : 0 < N) {β : ℂ} (hβ : β ≠ 0)
    (d lam θ Δ : ℝ) :
    ulaDeviationGainRatio N d lam θ Δ =
      ulaArrayGain N β d lam (ulaMatchedPhase N d lam θ) (θ + Δ) /
        ulaArrayGain N β d lam (ulaMatchedPhase N d lam (θ + Δ)) (θ + Δ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hβnorm : (0 : ℝ) < ‖β‖ ^ 2 := by positivity
  rw [ulaArrayGain_matched hN, ulaArrayGain_eq hN]
  unfold ulaDeviationGainRatio ulaGainRatio
  have hsum :
      (∑ n : Fin N,
        Complex.exp
          (Complex.I * ((ulaPhase d lam (θ + Δ) n - ulaMatchedPhase N d lam θ n : ℝ) : ℂ))) =
      ∑ n : Fin N, Complex.exp (Complex.I * (((n : ℕ) : ℝ) * ulaPhaseDev d lam θ Δ : ℂ)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ulaPhase_sub_ulaMatchedPhase]
    push_cast
    rfl
  rw [hsum]
  set S :=
    ‖∑ n : Fin N, Complex.exp (Complex.I * (((n : ℕ) : ℝ) * ulaPhaseDev d lam θ Δ : ℂ))‖ ^ 2
  field_simp [ne_of_gt hNr, ne_of_gt hβnorm]

/-- For any finite codebook optimum $\phi_{\mathrm{opt}}$ with positive array gain, the ratio
$G(\mathbf{w}_\theta, \theta + \Delta) / G(\mathbf{w}_{\mathrm{opt}}, \theta + \Delta)$ is bounded
below by `ulaDeviationGainRatio N d lam θ Δ` (inequality (7c)). -/
theorem ulaDeviationGainRatio_le_codebook_ratio {N : ℕ} (hN : 0 < N) {β : ℂ} (hβ : β ≠ 0)
    (d lam θ Δ : ℝ) (φOpt : Fin N → ℝ)
    (hPos : 0 < ulaArrayGain N β d lam φOpt (θ + Δ)) :
    ulaDeviationGainRatio N d lam θ Δ ≤
      ulaArrayGain N β d lam (ulaMatchedPhase N d lam θ) (θ + Δ) /
        ulaArrayGain N β d lam φOpt (θ + Δ) := by
  rw [ulaDeviationGainRatio_eq_div hN hβ]
  exact div_le_div_of_nonneg_left
    (by unfold ulaArrayGain; positivity)
    hPos
    (ulaArrayGain_le_matched hN β d lam (θ + Δ) φOpt)

/-- The normalized ULA gain ratio is always non-negative. -/
theorem ulaGainRatio_nonneg (N : ℕ) (z : ℝ) : 0 ≤ ulaGainRatio N z := by
  unfold ulaGainRatio
  positivity

/-- The normalized ULA gain ratio never exceeds $1$. -/
theorem ulaGainRatio_le_one (N : ℕ) (z : ℝ) : ulaGainRatio N z ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ulaGainRatio]
  · unfold ulaGainRatio
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum :
        ‖∑ n : Fin N, Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z : ℂ))‖ ≤ (N : ℝ) := by
      calc
        ‖∑ n : Fin N, Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z : ℂ))‖
          ≤ ∑ n : Fin N, ‖Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ _n : Fin N, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            exact_mod_cast Complex.norm_exp_I_mul_ofReal (((n : ℕ) : ℝ) * z)
        _ = (N : ℝ) := by simp
    have hsq :
        ‖∑ n : Fin N, Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z : ℂ))‖ ^ 2 ≤ (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum 2
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith

/-- At zero phase deviation $z = 0$, the normalized ULA gain ratio equals $1$. -/
@[simp]
theorem ulaGainRatio_zero {N : ℕ} (hN : 0 < N) : ulaGainRatio N 0 = 1 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold ulaGainRatio
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  field_simp [ne_of_gt hNr]

/-- At zero angle deviation $\Delta = 0$, $D_\theta(0) = 1$ (Section III-A, p. 3). -/
@[simp]
theorem ulaDeviationGainRatio_zero {N : ℕ} (hN : 0 < N) (d lam θ : ℝ) :
    ulaDeviationGainRatio N d lam θ 0 = 1 := by
  unfold ulaDeviationGainRatio
  rw [ulaPhaseDev_zero, ulaGainRatio_zero hN]

/-- Trigonometric identity $1 - \cos(x) = 2 \sin^2(x / 2)$. -/
theorem one_sub_cos_eq_two_sin_sq (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2)
  have h2 : 2 * (x / 2) = x := by ring
  rw [h2] at h
  have hsq := Real.sin_sq_add_cos_sq (x / 2)
  linarith

/-- Complex-exponential chord identity $\|1 - e^{jx}\|^2 = 4 \sin^2(x / 2)$. -/
theorem norm_one_sub_exp_I_mul_sq_eq_four_sin_sq (x : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (x : ℂ))‖ ^ 2 = 4 * Real.sin (x / 2) ^ 2 := by
  rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Complex-exponential chord identity $\|1 - e^{jx}\|^2 = 2 (1 - \cos(x))$. -/
theorem norm_one_sub_exp_I_mul_sq (x : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (x : ℂ))‖ ^ 2 = 2 * (1 - Real.cos x) := by
  rw [norm_one_sub_exp_I_mul_sq_eq_four_sin_sq, one_sub_cos_eq_two_sin_sq]
  ring

/-- Geometric series sum for the ULA steering phase progression:
$\sum_{n=0}^{N-1} e^{j n z} = \frac{1 - e^{j N z}}{1 - e^{j z}}$ when $e^{j z} \ne 1$. -/
theorem sum_exp_I_mul_eq_geom {N : ℕ} {z : ℝ}
    (hz : Complex.exp (Complex.I * (z : ℂ)) ≠ 1) :
    (∑ n : Fin N, Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z : ℂ))) =
      (1 - Complex.exp (Complex.I * ((N : ℝ) * z : ℂ))) /
        (1 - Complex.exp (Complex.I * (z : ℂ))) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => Complex.exp (Complex.I * ((k : ℝ) * z : ℂ)))]
  have hpow : ∀ k : ℕ,
      Complex.exp (Complex.I * ((k : ℝ) * z : ℂ)) = (Complex.exp (Complex.I * (z : ℂ))) ^ k := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  rw [geom_sum_eq hz]
  have hNpow :
      (Complex.exp (Complex.I * (z : ℂ))) ^ N =
        Complex.exp (Complex.I * ((N : ℝ) * z : ℂ)) := by
    rw [← hpow N]
  rw [hNpow, ← neg_div_neg_eq]
  congr 1 <;> ring

/-- First closed-form identity of Eq. (9): for $e^{j z} \ne 1$,
$\mathrm{ulaGainRatio}(N, z) = \frac{1}{N^2} \left|\frac{1 - e^{j N z}}{1 - e^{j z}}\right|^2$. -/
theorem ulaGainRatio_eq_norm_geom_div (N : ℕ) {z : ℝ}
    (hz : Complex.exp (Complex.I * (z : ℂ)) ≠ 1) :
    ulaGainRatio N z =
      (1 / (N : ℝ) ^ 2) *
        ‖(1 - Complex.exp (Complex.I * ((N : ℝ) * z : ℂ))) /
          (1 - Complex.exp (Complex.I * (z : ℂ)))‖ ^ 2 := by
  unfold ulaGainRatio
  rw [sum_exp_I_mul_eq_geom hz]

/-- Second closed-form identity of Eq. (9): when $1 - \cos(z) \ne 0$,
$\mathrm{ulaGainRatio}(N, z) = \frac{1}{N^2} \frac{1 - \cos(N z)}{1 - \cos(z)}$. -/
theorem ulaGainRatio_eq_one_sub_cos_div (N : ℕ) {z : ℝ} (hz : 1 - Real.cos z ≠ 0) :
    ulaGainRatio N z =
      (1 / (N : ℝ) ^ 2) * ((1 - Real.cos ((N : ℝ) * z)) / (1 - Real.cos z)) := by
  have hexp : Complex.exp (Complex.I * (z : ℂ)) ≠ 1 := by
    intro h1
    have hnorm : ‖(1 : ℂ) - Complex.exp (Complex.I * (z : ℂ))‖ ^ 2 = 0 := by
      simp [h1]
    rw [norm_one_sub_exp_I_mul_sq] at hnorm
    exact hz (by linarith)
  rw [ulaGainRatio_eq_norm_geom_div N hexp, norm_div, div_pow]
  have hNz :
      ‖(1 : ℂ) - Complex.exp (Complex.I * ((N : ℝ) * z : ℂ))‖ ^ 2 =
        2 * (1 - Real.cos ((N : ℝ) * z)) := by
    exact_mod_cast norm_one_sub_exp_I_mul_sq ((N : ℝ) * z)
  rw [hNz, norm_one_sub_exp_I_mul_sq, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Dirichlet-kernel squared identity of Eq. (9) and Eq. (34): when $\sin(z / 2) \ne 0$,
$\mathrm{ulaGainRatio}(N, z) = \left(\frac{\sin(N z / 2)}{N \sin(z / 2)}\right)^2$. -/
theorem ulaGainRatio_eq_sin_div_sin_sq (N : ℕ) {z : ℝ} (hz : Real.sin (z / 2) ≠ 0) :
    ulaGainRatio N z =
      (Real.sin ((N : ℝ) * z / 2) / ((N : ℝ) * Real.sin (z / 2))) ^ 2 := by
  have hcos : 1 - Real.cos z ≠ 0 := by
    rw [one_sub_cos_eq_two_sin_sq]
    positivity
  rw [ulaGainRatio_eq_one_sub_cos_div N hcos,
    one_sub_cos_eq_two_sin_sq ((N : ℝ) * z),
    one_sub_cos_eq_two_sin_sq z]
  have hdiv : ((N : ℝ) * z) / 2 = (N : ℝ) * z / 2 := by ring
  rw [hdiv]
  field_simp [hz]

/-- The normalized Dirichlet kernel magnitude
$\left|\frac{\sin(N z / 2)}{N \sin(z / 2)}\right|$, continuously extended by $1$ when
$\sin(z / 2) = 0$ (used in Eqs. (34)–(35) and Eqs. (42)–(46)). -/
noncomputable def dirichletKernelNorm (N : ℕ) (z : ℝ) : ℝ :=
  if Real.sin (z / 2) = 0 then 1
  else |Real.sin ((N : ℝ) * z / 2)| / ((N : ℝ) * |Real.sin (z / 2)|)

theorem dirichletKernelNorm_def (N : ℕ) (z : ℝ) :
    dirichletKernelNorm N z =
      if Real.sin (z / 2) = 0 then 1
      else |Real.sin ((N : ℝ) * z / 2)| / ((N : ℝ) * |Real.sin (z / 2)|) := rfl

@[simp]
theorem dirichletKernelNorm_zero (N : ℕ) : dirichletKernelNorm N 0 = 1 := by
  simp [dirichletKernelNorm]

theorem dirichletKernelNorm_nonneg (N : ℕ) (z : ℝ) : 0 ≤ dirichletKernelNorm N z := by
  unfold dirichletKernelNorm
  split_ifs
  · exact zero_le_one
  · positivity

/-- Squaring `dirichletKernelNorm N z` recovers `ulaGainRatio N z` at $z = 0$ and whenever
$\sin(z / 2) \ne 0$. -/
theorem dirichletKernelNorm_sq_eq_ulaGainRatio {N : ℕ} (hN : 0 < N) {z : ℝ}
    (hz : Real.sin (z / 2) ≠ 0 ∨ z = 0) :
    dirichletKernelNorm N z ^ 2 = ulaGainRatio N z := by
  rcases hz with hsin | rfl
  · simp only [dirichletKernelNorm, hsin, ↓reduceIte,
      ulaGainRatio_eq_sin_div_sin_sq N hsin, div_pow, mul_pow, sq_abs]
  · simp [hN]

/-! ## Section III-A: Degradation Factor and Alignment Inequality (Eq. (10)) -/

/-- The linear degradation factor threshold $\gamma_{\mathrm{f}} = 10^{\gamma / 10}$ corresponding
to an allowable array-gain degradation of $\gamma$ dB (Section III-A, p. 3). -/
noncomputable def degradationFactor (γ_dB : ℝ) : ℝ :=
  (10 : ℝ) ^ (γ_dB / 10)

theorem degradationFactor_def (γ_dB : ℝ) :
    degradationFactor γ_dB = (10 : ℝ) ^ (γ_dB / 10) := rfl

theorem degradationFactor_pos (γ_dB : ℝ) : 0 < degradationFactor γ_dB := by
  unfold degradationFactor
  positivity

/-- For any positive dB loss threshold $\gamma > 0$, the linear degradation factor satisfies
$\gamma_{\mathrm{f}} = 10^{\gamma / 10} > 1$. -/
theorem one_lt_degradationFactor {γ_dB : ℝ} (hγ : 0 < γ_dB) :
    1 < degradationFactor γ_dB := by
  unfold degradationFactor
  exact Real.one_lt_rpow (by norm_num) (by linarith)

/-- The cosine alignment expression
$\cos(z) - \frac{\gamma_{\mathrm{f}}}{N^2}(\cos(N z) - 1) - 1$ from the left-hand side of
Eq. (10) and Eq. (11). -/
noncomputable def ulaPhaseIneq (N : ℕ) (γ_f z : ℝ) : ℝ :=
  Real.cos z - (γ_f / (N : ℝ) ^ 2) * (Real.cos ((N : ℝ) * z) - 1) - 1

theorem ulaPhaseIneq_def (N : ℕ) (γ_f z : ℝ) :
    ulaPhaseIneq N γ_f z =
      Real.cos z - (γ_f / (N : ℝ) ^ 2) * (Real.cos ((N : ℝ) * z) - 1) - 1 := rfl

@[simp]
theorem ulaPhaseIneq_zero (N : ℕ) (γ_f : ℝ) : ulaPhaseIneq N γ_f 0 = 0 := by
  simp [ulaPhaseIneq]

theorem ulaPhaseIneq_neg (N : ℕ) (γ_f z : ℝ) :
    ulaPhaseIneq N γ_f (-z) = ulaPhaseIneq N γ_f z := by
  unfold ulaPhaseIneq
  have hNz : (N : ℝ) * (-z) = -((N : ℝ) * z) := by ring
  rw [Real.cos_neg, hNz, Real.cos_neg]

/-- Equivalence of the array-gain threshold $\mathrm{ulaGainRatio}(N, z) \ge 1/\gamma_{\mathrm{f}}$
and the cosine inequality Eq. (10) whenever $1 - \cos(z) \ne 0$ and $\gamma_{\mathrm{f}} > 0$. -/
theorem ulaPhaseIneq_nonneg_iff_ulaGainRatio_ge (N : ℕ) {γ_f z : ℝ}
    (hγ : 0 < γ_f) (hz : 1 - Real.cos z ≠ 0) :
    0 ≤ ulaPhaseIneq N γ_f z ↔ 1 / γ_f ≤ ulaGainRatio N z := by
  have hcos_pos : 0 < 1 - Real.cos z := by
    have hle : Real.cos z ≤ 1 := Real.cos_le_one z
    exact lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm hz)
  rw [ulaGainRatio_eq_one_sub_cos_div N hz]
  unfold ulaPhaseIneq
  constructor
  · intro h
    rw [one_div, inv_le_iff_one_le_mul₀' hγ]
    have h1 : 1 - Real.cos z ≤ (γ_f / (N : ℝ) ^ 2) * (1 - Real.cos ((N : ℝ) * z)) := by
      linarith
    have h2 :
        1 ≤ (γ_f / (N : ℝ) ^ 2) * (1 - Real.cos ((N : ℝ) * z)) / (1 - Real.cos z) :=
      (le_div_iff₀ hcos_pos).mpr (by linarith)
    calc
      (1 : ℝ) ≤ (γ_f / (N : ℝ) ^ 2) * (1 - Real.cos ((N : ℝ) * z)) / (1 - Real.cos z) := h2
      _ = γ_f * (1 / (N : ℝ) ^ 2 * ((1 - Real.cos ((N : ℝ) * z)) / (1 - Real.cos z))) := by ring
  · intro h
    have h1 :
        1 ≤ (γ_f / (N : ℝ) ^ 2) * (1 - Real.cos ((N : ℝ) * z)) / (1 - Real.cos z) := by
      have h' := mul_le_mul_of_nonneg_right h (le_of_lt hγ)
      rw [one_div_mul_cancel (ne_of_gt hγ)] at h'
      calc
        (1 : ℝ)
          ≤ 1 / (N : ℝ) ^ 2 * ((1 - Real.cos ((N : ℝ) * z)) / (1 - Real.cos z)) * γ_f := h'
        _ = (γ_f / (N : ℝ) ^ 2) * (1 - Real.cos ((N : ℝ) * z)) / (1 - Real.cos z) := by ring
    have h2 := (le_div_iff₀ hcos_pos).mp h1
    linarith

/-- Whenever Eq. (10) holds (`0 ≤ ulaPhaseIneq N γ_f z`) and $|z| < 2\pi$, the normalized ULA
array gain satisfies $\mathrm{ulaGainRatio}(N, z) \ge 1/\gamma_{\mathrm{f}}$ (including at
$z = 0$). -/
theorem ulaGainRatio_ge_of_ulaPhaseIneq_nonneg {N : ℕ} (hN : 0 < N) {γ_f z : ℝ}
    (hγ : 1 ≤ γ_f) (hz : |z| < 2 * Real.pi) (hineq : 0 ≤ ulaPhaseIneq N γ_f z) :
    1 / γ_f ≤ ulaGainRatio N z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [ulaGainRatio_zero hN]
    exact div_le_one_of_le₀ hγ (by linarith)
  · apply (ulaPhaseIneq_nonneg_iff_ulaGainRatio_ge N (by linarith) _).mp hineq
    rw [one_sub_cos_eq_two_sin_sq]
    have hsin : Real.sin (z / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne hz0 with hlt | hgt
      · have h1 : -Real.pi < z / 2 := by
          rw [abs_of_neg hlt] at hz
          linarith
        have h2 : z / 2 < 0 := by linarith
        exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt h2 h1)
      · have h1 : 0 < z / 2 := by linarith
        have h2 : z / 2 < Real.pi := by
          rw [abs_of_pos hgt] at hz
          linarith
        exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h1 h2)
    positivity

private theorem norm_one_add_exp_I_mul_lt_two {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < 2 * Real.pi) :
    ‖(1 : ℂ) + Complex.exp (Complex.I * (z : ℂ))‖ < 2 := by
  have hsin : Real.sin (z / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hz0 with hlt | hgt
    · have h1 : -Real.pi < z / 2 := by
        rw [abs_of_neg hlt] at hz
        linarith
      exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) h1)
    · have h2 : z / 2 < Real.pi := by
        rw [abs_of_pos hgt] at hz
        linarith
      exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) h2)
  have hcos_lt : Real.cos z < 1 := by
    have h1 := one_sub_cos_eq_two_sin_sq z
    have hpos : 0 < 2 * Real.sin (z / 2) ^ 2 := by positivity
    linarith
  have hsq : ‖(1 : ℂ) + Complex.exp (Complex.I * (z : ℂ))‖ ^ 2 < 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) + Complex.exp (Complex.I * (z : ℂ))).re = 1 + Real.cos z := by
      have hmul : Complex.I * (z : ℂ) = (z : ℂ) * Complex.I := mul_comm _ _
      rw [Complex.add_re, Complex.one_re, hmul, Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) + Complex.exp (Complex.I * (z : ℂ))).im = Real.sin z := by
      have hmul : Complex.I * (z : ℂ) = (z : ℂ) * Complex.I := mul_comm _ _
      rw [Complex.add_im, Complex.one_im, zero_add, hmul, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have htrig := Real.sin_sq_add_cos_sq z
    nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) + Complex.exp (Complex.I * (z : ℂ)))]

/-- For $N \ge 2$ and any nonzero phase deviation $z \in (-2\pi, 2\pi) \setminus \{0\}$, the
normalized ULA array gain ratio is strictly less than $1$. -/
theorem ulaGainRatio_lt_one_of_ne_zero {N : ℕ} (hN : 2 ≤ N) {z : ℝ}
    (hz0 : z ≠ 0) (hz : |z| < 2 * Real.pi) :
    ulaGainRatio N z < 1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hNr : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
  unfold ulaGainRatio
  have hsplit :
      (∑ n : Fin (M + 2), Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z : ℂ))) =
        ((1 : ℂ) + Complex.exp (Complex.I * (z : ℂ))) +
          ∑ k : Fin M, Complex.exp (Complex.I * (((k.val + 2 : ℕ) : ℝ) * z : ℂ)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, Fin.val_succ, zero_add, Nat.cast_one]
    rw [← add_assoc]
    simp [Nat.add_assoc]
  have htail :
      ‖∑ k : Fin M, Complex.exp (Complex.I * (((k.val + 2 : ℕ) : ℝ) * z : ℂ))‖ ≤ (M : ℝ) := by
    calc
      ‖∑ k : Fin M, Complex.exp (Complex.I * (((k.val + 2 : ℕ) : ℝ) * z : ℂ))‖
        ≤ ∑ k : Fin M, ‖Complex.exp (Complex.I * (((k.val + 2 : ℕ) : ℝ) * z : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _k : Fin M, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact_mod_cast Complex.norm_exp_I_mul_ofReal (((k.val + 2 : ℕ) : ℝ) * z)
      _ = (M : ℝ) := by simp
  have hlt2 := norm_one_add_exp_I_mul_lt_two hz0 hz
  have hsum_lt :
      ‖∑ n : Fin (M + 2), Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z : ℂ))‖ <
        ((M + 2 : ℕ) : ℝ) := by
    rw [hsplit]
    calc
      ‖((1 : ℂ) + Complex.exp (Complex.I * (z : ℂ))) +
          ∑ k : Fin M, Complex.exp (Complex.I * (((k.val + 2 : ℕ) : ℝ) * z : ℂ))‖
        ≤ ‖(1 : ℂ) + Complex.exp (Complex.I * (z : ℂ))‖ +
            ‖∑ k : Fin M, Complex.exp (Complex.I * (((k.val + 2 : ℕ) : ℝ) * z : ℂ))‖ :=
          norm_add_le _ _
      _ < 2 + (M : ℝ) := by linarith
      _ = ((M + 2 : ℕ) : ℝ) := by push_cast; ring
  have hsq_lt :
      ‖∑ n : Fin (M + 2), Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z : ℂ))‖ ^ 2 <
        ((M + 2 : ℕ) : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (∑ n : Fin (M + 2),
      Complex.exp (Complex.I * (((n : ℕ) : ℝ) * z : ℂ)))]
  rw [one_div, inv_mul_lt_iff₀ (by positivity)]
  linarith

/-- For $N \ge 2$ and $|z| < 2\pi$ (no grating lobes), $\mathrm{ulaGainRatio}(N, z) = 1$ if and
only if $z = 0$. -/
theorem ulaGainRatio_eq_one_iff {N : ℕ} (hN : 2 ≤ N) {z : ℝ} (hz : |z| < 2 * Real.pi) :
    ulaGainRatio N z = 1 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hz0
    exact ne_of_lt (ulaGainRatio_lt_one_of_ne_zero hN hz0 hz) h
  · rintro rfl
    exact ulaGainRatio_zero (by omega)

/-- Characterization of perfect beam alignment (Section III-A, p. 3): for $N \ge 2$,
$d, \lambda > 0$, angles $\theta, \theta + \Delta \in [-\pi/2, \pi/2]$, and $|z| < 2\pi$
(absence of grating lobes), $D_\theta(\Delta) = 1 \iff \Delta = 0$. -/
theorem ulaDeviationGainRatio_eq_one_iff {N : ℕ} (hN : 2 ≤ N) {d lam θ Δ : ℝ}
    (hd : 0 < d) (hlam : 0 < lam)
    (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθΔ : θ + Δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hz : |ulaPhaseDev d lam θ Δ| < 2 * Real.pi) :
    ulaDeviationGainRatio N d lam θ Δ = 1 ↔ Δ = 0 := by
  unfold ulaDeviationGainRatio
  rw [ulaGainRatio_eq_one_iff hN hz, ulaPhaseDev_def]
  have hfac : (2 * Real.pi / lam) * d ≠ 0 := by positivity
  constructor
  · intro h
    have hsin : Real.sin (θ + Δ) = Real.sin θ := by
      rcases mul_eq_zero.mp h with h0 | h0
      · exact absurd h0 hfac
      · linarith
    have heq : θ + Δ = θ := Real.injOn_sin hθΔ hθ hsin
    linarith
  · rintro rfl
    simp

/-- Sharpness of the no-grating-lobe condition $|z| < 2\pi$: at half-wavelength spacing
$d = \lambda / 2$, steering to $\theta = -\pi/2$ and arriving at $\theta + \Delta = \pi/2$
($\Delta = \pi \ne 0$) gives $z = 2\pi$ and $D_{-\pi/2}(\pi) = 1$. -/
theorem ulaDeviationGainRatio_endfire_grating_lobe {N : ℕ} (hN : 0 < N) {lam : ℝ}
    (hlam : 0 < lam) :
    ulaDeviationGainRatio N (lam / 2) lam (-(Real.pi / 2)) Real.pi = 1 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold ulaDeviationGainRatio ulaGainRatio ulaPhaseDev
  have hphase :
      (2 * Real.pi / lam) * (lam / 2) *
          (Real.sin (-(Real.pi / 2) + Real.pi) - Real.sin (-(Real.pi / 2))) =
        2 * Real.pi := by
    have h1 : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
    rw [h1, Real.sin_neg, Real.sin_pi_div_two]
    field_simp [ne_of_gt hlam]
    ring
  rw [hphase]
  have hsum :
      (∑ n : Fin N, Complex.exp (Complex.I * ((((n : ℕ) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)))) =
        ∑ _n : Fin N, (1 : ℂ) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    have heq : Complex.I * ((((n : ℕ) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
        ((n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [heq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Complex.norm_natCast]
  field_simp [ne_of_gt hNr]

end Papers.arxiv_2505_09162
