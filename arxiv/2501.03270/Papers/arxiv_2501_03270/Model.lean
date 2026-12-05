module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "Markov
   branching process with infinite variance and non-homogeneous immigration with infinite mean",
   arXiv:2501.03270, https://arxiv.org/abs/2501.03270v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.KaramataInverse
public import PaperLib.Probability.MarkovBranching.PoissonImmigration
public import PaperLib.Probability.MarkovBranching.ScaleFunctions
public import PaperLib.Probability.MarkovBranching.StationaryImmigration

import PaperLib.Probability.MarkovBranching.RegularVariationConvolution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Model Setup, Standing Assumptions, and Integral Identities (Sections 2–3)

Formalizes the critical Markov branching process with non-homogeneous Poisson immigration (MBPNPI)
$Y(t)$ of Mitov and Yanev (arXiv:2501.03270v1, Sections 2–3):
- Standing model assumptions `Papers.arxiv_2501_03270.IsCriticalMBPNPI` (eqs. `(1)`–`(6)`),
- Kolmogorov backward equation `(1)` and Sevastyanov–Yanev generating functional `(2)`,
- Scale functions $V(x)$, $W(y)$ (`(4)`), immigrant tail scale $\Psi(x)$ and generalized inverse
  $\overleftarrow{\Psi}(y)$ (`(6)`), and kernel $q(t; s)$ (`(7)`–`(8)`),
- Change-of-variables identity `(9)` and Proposition 3.1 (`\label{proposition}`, eq. `(9)`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2501_03270

/-! ### 1. Standing Assumptions and Fundamental Functional Equations (Sections 2–3) -/

/-- Standing assumptions of Mitov and Yanev (arXiv:2501.03270v1, Sections 2–3) for a critical
Markov branching process with infinite-variance offspring law $\nu$, branching rate $\mu > 0$,
infinite-mean (or boundary $\alpha = 1$) immigrant batch law $\eta$, and regularly varying arrival
intensity $r(t) = t^{-\theta} L_R(t) \to 0$. -/
structure IsCriticalMBPNPI (μ : ℝ) (ν η : PMF ℕ) (r : ℝ → ℝ)
    (γ α θ : ℝ) (L l LR : ℝ → ℝ) : Prop where
  /-- Positive exponential lifetime rate $\mu > 0$. -/
  hμ : 0 < μ
  /-- Offspring regular-variation index $\gamma \in (0, 1]$. -/
  hγ : γ ∈ Ioc (0 : ℝ) 1
  /-- Slowly varying factor $L$ in eq. `(3)`. -/
  hL : IsSlowlyVarying L
  /-- Offspring PGF expansion $f(s) = s + (1 - s)^{\gamma + 1} L((1 - s)^{-1})$ on $[0, 1)$,
  eq. `(3)`. -/
  hf : ∀ s ∈ Ico (0 : ℝ) 1,
    TauCeti.Probability.pgf id ν.toMeasure s = s + (1 - s) ^ (γ + 1) * L (1 - s)⁻¹
  /-- Immigrant regular-variation index $\alpha \in (0, 1]$. -/
  hα : α ∈ Ioc (0 : ℝ) 1
  /-- Slowly varying factor $l$ in eq. `(5)`. -/
  hl : IsSlowlyVarying l
  /-- Immigrant PGF expansion $g(s) = 1 - (1 - s)^\alpha l((1 - s)^{-1})$ on $[0, 1)$,
  eq. `(5)`. -/
  hg : ∀ s ∈ Ico (0 : ℝ) 1,
    TauCeti.Probability.pgf id η.toMeasure s = 1 - (1 - s) ^ α * l (1 - s)⁻¹
  /-- Positive immigration intensity decay exponent $\theta > 0$, eq. `(2)`. -/
  hθ : 0 < θ
  /-- Borel measurability of the arrival intensity $r$. -/
  hr_meas : Measurable r
  /-- Local integrability of $r$ on $[0, \infty)$. -/
  hr_loc : LocallyIntegrableOn r (Ici 0) volume
  /-- Non-negativity $r(t) \ge 0$ for $t \ge 0$. -/
  hr_nn : ∀ t ≥ 0, 0 ≤ r t
  /-- Slowly varying factor $L_R$ in eq. `(2)`. -/
  hLR : IsSlowlyVarying LR
  /-- Power-law decomposition $r(t) = t^{-\theta} L_R(t)$ for $t > 0$, eq. `(2)`. -/
  hr_eq : ∀ t > 0, r t = t ^ (-θ) * LR t
  /-- Arrival intensity converges to zero: $r(t) \to 0$ as $t \to \infty$ (Section 1). -/
  hr_tendsto_zero : Tendsto r atTop (𝓝 0)

/-- Cumulative arrival intensity $R(t) = \int_0^t r(u)\,\mathrm{d}u$ (Section 2). -/
@[expose] def cumIntensity (r : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, r u

/-- Zero-state kernel $q(t) = q(t; 0) = 1 - g(F(t; 0))$ (eq. `(8)`). -/
@[expose] def qZero (μ : ℝ) (ν η : PMF ℕ) (t : ℝ) : ℝ := branchingImmigrationQ μ ν η t 0

/-- Cumulative zero-state kernel $Q(t) = \int_0^t q(u)\,\mathrm{d}u$ (Section 3). -/
@[expose] def cumQ (μ : ℝ) (ν η : PMF ℕ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, qZero μ ν η u

/-- Total integral $\Delta(s) = \int_{(0, \infty)} q(u; s)\,\mathrm{d}u$ (Section 3). -/
@[expose] def deltaTotal (μ : ℝ) (ν η : PMF ℕ) (s : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), branchingImmigrationQ μ ν η u s

/-- Total zero-state integral $Q = \Delta(0) = \int_{(0, \infty)} q(u)\,\mathrm{d}u$
(Section 3). -/
@[expose] def qTotal (μ : ℝ) (ν η : PMF ℕ) : ℝ := deltaTotal μ ν η 0

/-- Immigrant tail scale $\Psi(x) = (1 - g(1 - x^{-1}))^{-1}$ for $x \ge 1$, extended by $0$ on
$(-\infty, 1)$ (Section 3, eq. `(6)`). -/
def immigrantScalePsi (η : PMF ℕ) (x : ℝ) : ℝ :=
  if 1 ≤ x then (1 - TauCeti.Probability.pgf id η.toMeasure (1 - x⁻¹))⁻¹ else 0

/-- Generalized inverse $\overleftarrow{\Psi}(y) = \inf \{x > 0 : y \le \Psi(x)\}$ of
`immigrantScalePsi` (Section 3, eq. `(6)`). -/
def immigrantScalePsiInv (η : PMF ℕ) (y : ℝ) : ℝ :=
  generalizedInverse (immigrantScalePsi η) y

namespace IsCriticalMBPNPI

variable {μ : ℝ} {ν η : PMF ℕ} {r : ℝ → ℝ} {γ α θ : ℝ} {L l LR : ℝ → ℝ}

/-- Criticality: the offspring mean equals $1$. -/
theorem offspringMean_eq_one (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    offspringMean ν.toMeasure = 1 :=
  offspringMean_eq_one_of_pgf_rpow ν h.hγ h.hL h.hf

/-- Finite offspring mean follows from criticality. -/
theorem hasFiniteOffspringMean (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    HasFiniteOffspringMean ν.toMeasure := by
  refine ⟨inferInstance, ?_⟩
  have hm := h.offspringMean_eq_one
  by_contra hnot
  rw [offspringMean_def, integral_undef hnot] at hm
  norm_num at hm

/-- Non-degeneracy $\nu(\{1\}) < 1$ of the critical offspring law. -/
theorem nu_one_lt_one (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) : ν 1 < 1 :=
  lt_one_apply_one_of_pgf_rpow h.hγ h.hL h.hf

/-- Positivity $L(x) > 0$ for all $x \ge 1$. -/
theorem L_pos (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {x : ℝ} (hx : 1 ≤ x) : 0 < L x :=
  pos_of_pgf_rpow h.hγ L h.hL h.hf x hx

/-- Non-triviality $\eta(\{0\}) < 1$ of the immigrant batch law. -/
theorem eta_zero_lt_one (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) : η 0 < 1 := by
  by_contra! hge
  have h0_eq : η 0 = 1 := le_antisymm (PMF.coe_le_one η 0) hge
  have hmeas : η.toMeasure = Measure.dirac 0 := by
    refine Measure.ext_iff_singleton.mpr fun n ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
      Measure.dirac_apply' _ (measurableSet_singleton n)]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [h0_eq]
    · have hzero : η n = 0 := by
        have hle : η 0 + η n ≤ ∑' k, η k := by
          have hsum := sum_le_tsum (f := fun k ↦ η k) ({0, n} : Finset ℕ)
          simpa [Finset.sum_pair hn0.symm] using hsum
        rw [η.tsum_coe, h0_eq] at hle
        have hle' : (1 : ℝ≥0∞) + η n ≤ 1 + 0 := by simpa using hle
        exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_left ENNReal.one_ne_top).mp hle')
      simp [hzero, hn0]
  obtain ⟨y, hy_pos, hy1⟩ := (h.hl.1.and (eventually_gt_atTop (1 : ℝ))).exists
  have hs : 1 - y⁻¹ ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hy1.le),
      sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans hy1))⟩
  have hg_ev := h.hg (1 - y⁻¹) hs
  have hpgf1 : TauCeti.Probability.pgf id η.toMeasure (1 - y⁻¹) = 1 := by
    rw [TauCeti.Probability.pgf_def, hmeas, integral_dirac]; simp
  rw [hpgf1, show 1 - (1 - y⁻¹) = y⁻¹ by ring, inv_inv] at hg_ev
  have hmul0 : (y⁻¹) ^ α * l y = 0 := by linarith
  exact (mul_eq_zero.mp hmul0).elim
    (fun h1 ↦ (Real.rpow_pos_of_pos (inv_pos.mpr (zero_lt_one.trans hy1)) α).ne' h1)
    (fun h2 ↦ hy_pos.ne' h2)

/-- Strict inequality $g(s) < 1$ for every $s \in [0, 1)$. -/
theorem pgf_eta_lt_one (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : TauCeti.Probability.pgf id η.toMeasure s < 1 := by
  have h0 := h.eta_zero_lt_one
  have hle : TauCeti.Probability.pgf id η.toMeasure s ≤ 1 := by
    rw [TauCeti.Probability.pgf_def]
    calc ∫ k : ℕ, s ^ k ∂η.toMeasure
        ≤ ∫ _ : ℕ, (1 : ℝ) ∂η.toMeasure := integral_mono
          (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
            (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩))
          (integrable_const 1) fun k ↦ pow_le_one₀ hs.1 hs.2.le
      _ = 1 := by simp
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hsumm_one : Summable (fun k : ℕ ↦ (η k).toReal) :=
    ENNReal.summable_toReal (by rw [η.tsum_coe]; exact ENNReal.one_ne_top)
  have hsumm_s : Summable (fun k : ℕ ↦ (η k).toReal * s ^ k) :=
    hsumm_one.of_nonneg_of_le (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs.1 k))
      fun k ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs.1 hs.2.le)
  have hsum1 : ∑' k : ℕ, (η k).toReal = 1 := by
    have hts := ENNReal.tsum_toReal_eq (fun k ↦ PMF.apply_ne_top η k)
    rw [η.tsum_coe, ENNReal.toReal_one] at hts
    exact hts.symm
  have htsum_eq : ∑' k : ℕ, (η k).toReal * s ^ k = ∑' k : ℕ, (η k).toReal := by
    have hpgf_s := TauCeti.Probability.pgf_eq_tsum η.toMeasure
      (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
    simp only [Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hpgf_s
    rw [← hpgf_s, heq, hsum1]
  have hdiff_zero : ∑' k : ℕ, ((η k).toReal - (η k).toReal * s ^ k) = 0 := by
    rw [hsumm_one.tsum_sub hsumm_s, htsum_eq, sub_self]
  have hall_zero : ∀ k : ℕ, (η k).toReal * (1 - s ^ k) = 0 := by
    intro k
    by_contra hne
    have hpos_k : 0 < (η k).toReal - (η k).toReal * s ^ k :=
      lt_of_le_of_ne (sub_nonneg.mpr (mul_le_of_le_one_right ENNReal.toReal_nonneg
        (pow_le_one₀ hs.1 hs.2.le))) fun h0' ↦ hne (by linarith)
    have hle_sum : (η k).toReal - (η k).toReal * s ^ k ≤
        ∑' n : ℕ, ((η n).toReal - (η n).toReal * s ^ n) :=
      (hsumm_one.sub hsumm_s).le_tsum k fun n _ ↦ sub_nonneg.mpr
        (mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs.1 hs.2.le))
    linarith
  have hzero_pos : ∀ k ≥ 1, (η k).toReal = 0 := fun k hk ↦ by
    have hs_lt : s ^ k < 1 := pow_lt_one₀ hs.1 hs.2 (Nat.one_le_iff_ne_zero.mp hk)
    exact (mul_eq_zero.mp (hall_zero k)).resolve_right (sub_pos.mpr hs_lt).ne'
  have h0_real : (η 0).toReal = 1 := by
    rw [← hsum1, hsumm_one.tsum_eq_zero_add]
    have htail : ∑' k : ℕ, (η (k + 1)).toReal = 0 := by
      simp [hzero_pos _ (Nat.succ_le_succ (Nat.zero_le _))]
    linarith
  have h0_eq : η 0 = 1 := by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top η 0), h0_real, ENNReal.ofReal_one]
  exact h0.ne h0_eq

/-- Positivity $l(x) > 0$ for all $x > 1$. -/
theorem l_pos (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {x : ℝ} (hx : 1 < x) : 0 < l x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hs : 1 - x⁻¹ ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hx.le), sub_lt_self 1 (inv_pos.mpr hx0)⟩
  have hg_ev := h.hg (1 - x⁻¹) hs
  have hlt := h.pgf_eta_lt_one hs
  rw [hg_ev, show 1 - (1 - x⁻¹) = x⁻¹ by ring, inv_inv] at hlt
  exact pos_of_mul_pos_right (by linarith : 0 < (x⁻¹) ^ α * l x)
    (Real.rpow_nonneg (inv_nonneg.mpr hx0.le) α)

/-- Regular variation of $r(t)$ with index $-\theta$ at $+\infty$ (eq. `(2)`). -/
theorem isRegularlyVarying_r (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying r (-θ) := by
  refine (h.hLR.rpow_mul (-θ)).congr ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [h.hr_eq t ht, mul_comm]

/-- Kolmogorov's backward differential equation (eq. `(1)`):
$\frac{\partial}{\partial t} F(t; s) = \mu (f(F(t; s)) - F(t; s))$. -/
theorem backward_kolmogorov_eq (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun τ ↦ continuousBranchingPGF μ ν τ s)
      (μ * (TauCeti.Probability.pgf id ν.toMeasure (continuousBranchingPGF μ ν t s) -
        continuousBranchingPGF μ ν t s)) t :=
  hasDerivAt_continuousBranchingPGF h.hμ ν h.hasFiniteOffspringMean ht hs

/-- Sevastyanov–Yanev PGF formula (eq. `(2)`): $\mathbb{E}[s^{Y(t)}] = \Phi(t; s) =
\exp(-\int_0^t r(t - u)(1 - g(F(u; s)))\,\mathrm{d}u)$ for $t \ge 0$ and $s \in [0, 1]$. -/
theorem sevastyanov_yanev_pgf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf (fun ω ↦ immigrationBranchingCount t (N ω)) P s =
      immigrationPGF μ ν η r t s :=
  pgf_immigrationBranchingCount_eq h.hμ ν η h.hasFiniteOffspringMean h.hr_meas h.hr_loc h.hr_nn
    hN ht hs

/-- Non-extinction probability formula (eq. `(10)`):
$P_t = \mathbb{P}\{Y(t) > 0\} = 1 - \Phi(t; 0) = 1 - \exp(-I(t; 0))$. -/
theorem prob_pos_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 0 < immigrationBranchingCount t (N ω)} = 1 - immigrationPGF μ ν η r t 0 :=
  prob_pos_immigrationBranchingCount_eq h.hμ ν η h.hasFiniteOffspringMean h.hr_meas h.hr_loc
    h.hr_nn hN ht

/-- Conditional PGF formula (eq. `(19)`):
$\mathbb{E}[s^{Y(t)} \mid Y(t) > 0] = 1 - (1 - \Phi(t; s))/(1 - \Phi(t; 0))$. -/
theorem condPGF_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    {t : ℝ} (ht : 0 ≤ t) (hpos : 0 < P.real {ω | 0 < immigrationBranchingCount t (N ω)})
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf (fun ω ↦ immigrationBranchingCount t (N ω))
      (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]) s =
      1 - (1 - immigrationPGF μ ν η r t s) / (1 - immigrationPGF μ ν η r t 0) :=
  condPGF_immigrationBranchingCount_eq h.hμ ν η h.hasFiniteOffspringMean h.hr_meas h.hr_loc
    h.hr_nn hN ht hpos hs

/-! ### 2. Scale Functions $V$, $W$, $\Psi$, $\overleftarrow{\Psi}$ and Kernel $q(t; s)$ -/

/-- Integral representation $V(x) = \int_1^x v^{\gamma - 1} L(v)^{-1}\,\mathrm{d}v$, $x \ge 1$
(Section 3). -/
theorem scaleV_eq_integral (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {x : ℝ} (hx : 1 ≤ x) :
    branchingScaleV ν x = ∫ v in (1 : ℝ)..x, v ^ (γ - 1) / L v :=
  branchingScaleV_eq_integral ν h.hγ h.hL h.hf hx

/-- Regular variation of $V(x)$ with exponent $\gamma$ at $+\infty$ (Section 3). -/
theorem isRegularlyVarying_scaleV (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying (branchingScaleV ν) γ :=
  isRegularlyVarying_branchingScaleV ν h.hγ h.hL h.hf

/-- Divergence $\lim_{y \to +\infty} W(y) = +\infty$ (Section 3). -/
theorem tendsto_scaleW_atTop (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    Tendsto (branchingScaleW ν) atTop atTop :=
  tendsto_branchingScaleW_atTop ν h.hγ h.hL h.hf

/-- Regular variation of $W(y)$ with exponent $\gamma^{-1}$ at $+\infty$ (Section 3). -/
theorem isRegularlyVarying_scaleW (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying (branchingScaleW ν) γ⁻¹ :=
  isRegularlyVarying_branchingScaleW ν h.hγ h.hL h.hf

/-- Scale inversion identity $(1 - F(t; s))^{-1} = W(\mu t + V((1 - s)^{-1}))$ (eq. `(4)`). -/
theorem inv_one_sub_pgf_eq (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {t : ℝ} (ht : 0 ≤ t)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (1 - continuousBranchingPGF μ ν t s)⁻¹ =
      branchingScaleW ν (μ * t + branchingScaleV ν (1 - s)⁻¹) :=
  inv_one_sub_continuousBranchingPGF h.hμ h.offspringMean_eq_one h.nu_one_lt_one ht hs

/-- Extinction scale identity $(1 - F(t; 0))^{-1} = W(\mu t)$ (Section 3). -/
theorem inv_one_sub_pgf_zero_eq (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {t : ℝ} (ht : 0 ≤ t) :
    (1 - continuousBranchingPGF μ ν t 0)⁻¹ = branchingScaleW ν (μ * t) :=
  inv_one_sub_continuousBranchingPGF_zero h.hμ h.offspringMean_eq_one h.nu_one_lt_one ht

/-- Power-law representation $\Psi(x) = x^\alpha / l(x)$ for $x > 1$ (eq. `(6)`). -/
theorem immigrantScalePsi_eq (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {x : ℝ} (hx : 1 < x) :
    immigrantScalePsi η x = x ^ α / l x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hs : 1 - x⁻¹ ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hx.le), sub_lt_self 1 (inv_pos.mpr hx0)⟩
  rw [immigrantScalePsi, ite_eq_left hx.le, h.hg (1 - x⁻¹) hs]
  have h1 : 1 - (1 - x⁻¹) = x⁻¹ := by ring
  rw [h1, inv_inv]
  have h2 : 1 - (1 - (x⁻¹) ^ α * l x) = (x⁻¹) ^ α * l x := by ring
  rw [h2, Real.inv_rpow hx0.le, mul_inv, inv_inv, div_eq_mul_inv]

/-- Global monotonicity of $\Psi(x)$ on $\mathbb{R}$ (Section 3). -/
theorem monotone_immigrantScalePsi (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    Monotone (immigrantScalePsi η) := by
  intro x₁ x₂ hle
  by_cases h1 : 1 ≤ x₁
  · have h2 : 1 ≤ x₂ := h1.trans hle
    have hx₁ : 0 < x₁ := zero_lt_one.trans_le h1
    have hs₁ : 1 - x₁⁻¹ ∈ Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h1), sub_lt_self 1 (inv_pos.mpr hx₁)⟩
    have hs₂ : 1 - x₂⁻¹ ∈ Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h2),
        sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans_le h2))⟩
    rw [immigrantScalePsi, ite_eq_left h1, immigrantScalePsi, ite_eq_left h2]
    have hpos₂ : 0 < 1 - TauCeti.Probability.pgf id η.toMeasure (1 - x₂⁻¹) :=
      sub_pos.mpr (h.pgf_eta_lt_one hs₂)
    refine inv_anti₀ hpos₂ (sub_le_sub_left ?_ 1)
    rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
    refine integral_mono
      (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
        (abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2.le⟩))
      (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
        (abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2.le⟩)) fun k ↦ ?_
    exact pow_le_pow_left₀ hs₁.1 (sub_le_sub_left (inv_anti₀ hx₁ hle) 1) k
  · rw [immigrantScalePsi, ite_eq_right h1]
    by_cases h2 : 1 ≤ x₂
    · have hs₂ : 1 - x₂⁻¹ ∈ Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h2),
          sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans_le h2))⟩
      rw [immigrantScalePsi, ite_eq_left h2]
      exact inv_nonneg.mpr (sub_nonneg.mpr (h.pgf_eta_lt_one hs₂).le)
    · rw [immigrantScalePsi, ite_eq_right h2]

/-- Regular variation of $\Psi(x)$ with index $\alpha$ at $+\infty$ (eq. `(6)`). -/
theorem isRegularlyVarying_immigrantScalePsi (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying (immigrantScalePsi η) α := by
  refine (h.hl.inv.rpow_mul α).congr ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [immigrantScalePsi_eq h hx, div_eq_mul_inv, mul_comm]

/-- Asymptotic inverse property $\overleftarrow{\Psi}(y) \to \infty$ and
$\Psi(\overleftarrow{\Psi}(y)) \sim y$ as $y \to \infty$ (Section 3). -/
theorem isAsymptoticInverseAtTop_immigrantScalePsiInv (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsAsymptoticInverseAtTop (immigrantScalePsi η) (immigrantScalePsiInv η) :=
  h.isRegularlyVarying_immigrantScalePsi.isAsymptoticInverseAtTop_generalizedInverse
    h.hα.1 (h.monotone_immigrantScalePsi.monotoneOn _)

/-- Regular variation of $\overleftarrow{\Psi}(y)$ with index $1 / \alpha$ at $+\infty$
(Comment 5.5-(iii)). -/
theorem isRegularlyVarying_immigrantScalePsiInv (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying (immigrantScalePsiInv η) (1 / α) :=
  h.isRegularlyVarying_immigrantScalePsi.isRegularlyVarying_of_comp_isEquivalent_id
    h.monotone_immigrantScalePsi.measurable h.hα.1
    h.isAsymptoticInverseAtTop_immigrantScalePsiInv

/-- Kernel representation $q(t; s) = 1 / \Psi(W(\mu t + V((1 - s)^{-1})))$ for $t \ge 0$ and
$s \in [0, 1)$ (eq. `(7)`). -/
theorem q_eq_inv_psi_W (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {t : ℝ} (ht : 0 ≤ t)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    branchingImmigrationQ μ ν η t s =
      (immigrantScalePsi η (branchingScaleW ν (μ * t + branchingScaleV ν (1 - s)⁻¹)))⁻¹ := by
  have hF_mem : continuousBranchingPGF μ ν t s ∈ Ico (0 : ℝ) 1 :=
    ⟨continuousBranchingPGF_nonneg μ ν t hs.1,
      continuousBranchingPGF_one_time_lt_one h.hμ ν ht hs⟩
  have hinv := h.inv_one_sub_pgf_eq ht hs
  have hW_ge : 1 ≤ branchingScaleW ν (μ * t + branchingScaleV ν (1 - s)⁻¹) := by
    rw [← hinv]
    exact (one_le_inv₀ (sub_pos.mpr hF_mem.2)).mpr (by linarith [hF_mem.1])
  have hF_eq : continuousBranchingPGF μ ν t s =
      1 - (branchingScaleW ν (μ * t + branchingScaleV ν (1 - s)⁻¹))⁻¹ := by
    rw [← hinv, inv_inv]; ring
  rw [branchingImmigrationQ_def, immigrantScalePsi, ite_eq_left hW_ge, ← hF_eq, inv_inv]

/-- Zero-state kernel identity $q(t) = 1 / \Psi(W(\mu t))$ for $t \ge 0$ (eq. `(8)`). -/
theorem qZero_eq_inv_psi_W (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {t : ℝ} (ht : 0 ≤ t) :
    qZero μ ν η t = (immigrantScalePsi η (branchingScaleW ν (μ * t)))⁻¹ := by
  simpa [qZero] using h.q_eq_inv_psi_W ht (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Ico 0 1)

/-- Regular variation $q(t) \sim t^{-\alpha/\gamma} L_Q(t)$ of index $-\alpha / \gamma$ at
$+\infty$ (eq. `(8)`). -/
theorem isRegularlyVarying_qZero (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying (qZero μ ν η) (-α / γ) := by
  let W_ext : ℝ → ℝ := fun y ↦ if 0 ≤ y then branchingScaleW ν y else 0
  have hW_mono_ext : Monotone W_ext := by
    intro y₁ y₂ hle
    dsimp only [W_ext]
    split_ifs with h₁ h₂ h₃
    · exact (strictMonoOn_branchingScaleW h.offspringMean_eq_one h.nu_one_lt_one).monotoneOn
        h₁ h₂ hle
    · exact absurd (h₁.trans hle) h₂
    · exact zero_le_one.trans (one_le_branchingScaleW ν y₂)
    · exact le_rfl
  have hW_meas : Measurable W_ext := hW_mono_ext.measurable
  have hW_rv : IsRegularlyVarying W_ext γ⁻¹ :=
    h.isRegularlyVarying_scaleW.congr
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hy ↦ (ite_eq_left hy).symm)
  have hPsi_meas : Measurable (immigrantScalePsi η) := h.monotone_immigrantScalePsi.measurable
  have hW_scaled : IsRegularlyVarying (fun t ↦ W_ext (μ * t)) γ⁻¹ := by
    have hlin : IsRegularlyVarying (fun t ↦ μ * t) 1 := by
      simpa [mul_comm, Real.rpow_one] using (isSlowlyVarying_const h.hμ).rpow_mul 1
    simpa using hW_rv.comp hW_meas hlin (measurable_const.mul measurable_id) zero_lt_one
  have hcomp := (h.isRegularlyVarying_immigrantScalePsi.comp hPsi_meas hW_scaled
    (hW_meas.comp (measurable_const.mul measurable_id)) (inv_pos.mpr h.hγ.1)).inv
  have h_exp : -(α * γ⁻¹) = -α / γ := by ring
  rw [h_exp] at hcomp
  refine hcomp.congr ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply, W_ext]
  rw [ite_eq_left (mul_nonneg h.hμ.le ht), ← h.qZero_eq_inv_psi_W ht]

/-- Measurability of $q(\cdot; s)$ on $[0, \infty)$ for every $s \in [0, 1]$. -/
theorem measurable_q_Ici (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Measurable (fun t ↦ if 0 ≤ t then branchingImmigrationQ μ ν η t s else 0) := by
  have hcont_F := continuousOn_continuousBranchingPGF h.hμ ν h.hasFiniteOffspringMean hs
  have hmaps : MapsTo (fun t ↦ continuousBranchingPGF μ ν t s) (Ici 0) (Icc 0 1) :=
    fun t _ ↦ ⟨continuousBranchingPGF_nonneg μ ν t hs.1,
      continuousBranchingPGF_le_one h.hμ ν t hs⟩
  have hcont_q : ContinuousOn (fun t ↦ branchingImmigrationQ μ ν η t s) (Ici 0) :=
    continuousOn_const.sub ((continuousOn_pmf_pgf_Icc η).comp hcont_F hmaps)
  have h_eq : (fun t ↦ if 0 ≤ t then branchingImmigrationQ μ ν η t s else 0) =
      Function.extend (Subtype.val : Ici (0 : ℝ) → ℝ)
        (fun x : Ici (0 : ℝ) ↦ branchingImmigrationQ μ ν η x.1 s) (fun _ ↦ 0) := by
    ext t
    by_cases ht : 0 ≤ t
    · have hmem : t ∈ Ici (0 : ℝ) := ht
      simp [ht, Subtype.val_injective.extend_apply _ _ ⟨t, hmem⟩]
    · simp [ht]
  rw [h_eq]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurable_extend
    (continuousOn_iff_continuous_domRestrict.mp hcont_q).measurable measurable_const

/-- Local integrability of $q(\cdot; s)$ on $[0, \infty)$ for every $s \in [0, 1]$. -/
theorem locallyIntegrableOn_q (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    LocallyIntegrableOn (fun t ↦ branchingImmigrationQ μ ν η t s) (Ici 0) volume := by
  have hcont_F := continuousOn_continuousBranchingPGF h.hμ ν h.hasFiniteOffspringMean hs
  have hmaps : MapsTo (fun t ↦ continuousBranchingPGF μ ν t s) (Ici 0) (Icc 0 1) :=
    fun t _ ↦ ⟨continuousBranchingPGF_nonneg μ ν t hs.1,
      continuousBranchingPGF_le_one h.hμ ν t hs⟩
  exact (continuousOn_const.sub
    ((continuousOn_pmf_pgf_Icc η).comp hcont_F hmaps)).locallyIntegrableOn measurableSet_Ici

/-- Local integrability of $q(t)$ on $[0, \infty)$. -/
theorem locallyIntegrableOn_qZero (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    LocallyIntegrableOn (qZero μ ν η) (Ici 0) volume :=
  h.locallyIntegrableOn_q ⟨le_rfl, zero_le_one⟩

/-- Antitonicity $t_1 \le t_2 \implies q(t_2; s) \le q(t_1; s)$ on $[0, \infty)$ for $s \in [0, 1]$
(Section 3). -/
theorem antitoneOn_q (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : AntitoneOn (fun t ↦ branchingImmigrationQ μ ν η t s) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · simp [branchingImmigrationQ_def, continuousBranchingPGF_one_arg h.hμ ν]
  · have hs_ico : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, hs_lt⟩
    rw [h.q_eq_inv_psi_W ht₁ hs_ico, h.q_eq_inv_psi_W ht₂ hs_ico]
    have hV_nn : 0 ≤ branchingScaleV ν (1 - s)⁻¹ := by
      rw [← branchingScaleV_one ν]
      exact (strictMonoOn_branchingScaleV h.offspringMean_eq_one h.nu_one_lt_one).monotoneOn
        le_rfl ((one_le_inv₀ (sub_pos.mpr hs_lt)).mpr (by linarith [hs.1]))
        ((one_le_inv₀ (sub_pos.mpr hs_lt)).mpr (by linarith [hs.1]))
    have hy₁ : 0 ≤ μ * t₁ + branchingScaleV ν (1 - s)⁻¹ := add_nonneg (mul_nonneg h.hμ.le ht₁) hV_nn
    have hy₂ : 0 ≤ μ * t₂ + branchingScaleV ν (1 - s)⁻¹ := add_nonneg (mul_nonneg h.hμ.le ht₂) hV_nn
    have hW_mono := (strictMonoOn_branchingScaleW h.offspringMean_eq_one h.nu_one_lt_one).monotoneOn
      hy₁ hy₂ (by nlinarith [h.hμ])
    have h1_le_W : 1 ≤ branchingScaleW ν (μ * t₁ + branchingScaleV ν (1 - s)⁻¹) := by
      have hinv := h.inv_one_sub_pgf_eq ht₁ hs_ico
      have hF_mem : continuousBranchingPGF μ ν t₁ s ∈ Ico (0 : ℝ) 1 :=
        ⟨continuousBranchingPGF_nonneg μ ν t₁ hs.1,
          continuousBranchingPGF_one_time_lt_one h.hμ ν ht₁ hs_ico⟩
      rw [← hinv]
      exact (one_le_inv₀ (sub_pos.mpr hF_mem.2)).mpr (by linarith [hF_mem.1])
    have hsW : 1 - (branchingScaleW ν (μ * t₁ + branchingScaleV ν (1 - s)⁻¹))⁻¹ ∈ Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h1_le_W),
        sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans_le h1_le_W))⟩
    have hPsi_pos : 0 < immigrantScalePsi η
        (branchingScaleW ν (μ * t₁ + branchingScaleV ν (1 - s)⁻¹)) := by
      rw [immigrantScalePsi, ite_eq_left h1_le_W]
      exact inv_pos.mpr (sub_pos.mpr (h.pgf_eta_lt_one hsW))
    exact inv_anti₀ hPsi_pos (h.monotone_immigrantScalePsi hW_mono)

/-- Antitonicity of $q(t)$ on $[0, \infty)$. -/
theorem antitoneOn_qZero (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    AntitoneOn (qZero μ ν η) (Ici 0) :=
  h.antitoneOn_q ⟨le_rfl, zero_le_one⟩

/-- Non-negativity $0 \le q(t; s)$ for all $t \in \mathbb{R}$ and $s \in [0, 1]$. -/
theorem q_nonneg (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (t : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ branchingImmigrationQ μ ν η t s := by
  have hF_mem : continuousBranchingPGF μ ν t s ∈ Icc (0 : ℝ) 1 :=
    ⟨continuousBranchingPGF_nonneg μ ν t hs.1, continuousBranchingPGF_le_one h.hμ ν t hs⟩
  rw [branchingImmigrationQ_def, sub_nonneg, TauCeti.Probability.pgf_def]
  calc ∫ k : ℕ, (continuousBranchingPGF μ ν t s) ^ k ∂η.toMeasure
      ≤ ∫ _ : ℕ, (1 : ℝ) ∂η.toMeasure := integral_mono
        (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
          (abs_le.mpr ⟨by linarith [hF_mem.1], hF_mem.2⟩))
        (integrable_const 1) fun k ↦ pow_le_one₀ hF_mem.1 hF_mem.2
    _ = 1 := by simp

/-- Monotonicity $s_1 \le s_2 \implies q(t; s_2) \le q(t; s_1)$ for $s_1, s_2 \in [0, 1]$. -/
theorem q_anti_arg (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (t : ℝ)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1) (hle : s₁ ≤ s₂) :
    branchingImmigrationQ μ ν η t s₂ ≤ branchingImmigrationQ μ ν η t s₁ := by
  have hF_mono : continuousBranchingPGF μ ν t s₁ ≤ continuousBranchingPGF μ ν t s₂ := by
    rw [continuousBranchingPGF_def, continuousBranchingPGF_def,
      TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
    have := isProbabilityMeasure_continuousBranchingMeasure h.hμ ν
    refine integral_mono
      (TauCeti.Probability.integrable_pow_of_abs_le_one
        (measurable_continuousBranchingCount t).aemeasurable
        (abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩))
      (TauCeti.Probability.integrable_pow_of_abs_le_one
        (measurable_continuousBranchingCount t).aemeasurable
        (abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩))
      fun ω ↦ pow_le_pow_left₀ hs₁.1 hle _
  have hF₁ : continuousBranchingPGF μ ν t s₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨continuousBranchingPGF_nonneg μ ν t hs₁.1, continuousBranchingPGF_le_one h.hμ ν t hs₁⟩
  have hF₂ : continuousBranchingPGF μ ν t s₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨continuousBranchingPGF_nonneg μ ν t hs₂.1, continuousBranchingPGF_le_one h.hμ ν t hs₂⟩
  rw [branchingImmigrationQ_def, branchingImmigrationQ_def]
  refine sub_le_sub_left ?_ 1
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  exact integral_mono
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.mpr ⟨by linarith [hF₁.1], hF₁.2⟩))
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.mpr ⟨by linarith [hF₂.1], hF₂.2⟩))
    fun k ↦ pow_le_pow_left₀ hF₁.1 hF_mono k

/-! ### 3. Proposition 3.1, Lemma 3.1, and Lemma 3.2 (Section 3) -/

/-- Change-of-variables identity $\int_0^T q(t; s)\,\mathrm{d}t =
\int_s^{F(T; s)} \frac{1 - g(u)}{\mu (f(u) - u)}\,\mathrm{d}u$ for $T \ge 0$ and
$s \in [0, 1)$ (Section 3, eq. `(9)`). -/
theorem intervalIntegral_q_eq (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {T : ℝ} (hT : 0 ≤ T)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..T, branchingImmigrationQ μ ν η t s) =
      ∫ u in s..(continuousBranchingPGF μ ν T s),
        (1 - TauCeti.Probability.pgf id η.toMeasure u) /
          (μ * (TauCeti.Probability.pgf id ν.toMeasure u - u)) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [continuousBranchingPGF_zero_time h.hμ ν s]
  let φ : ℝ → ℝ := fun t ↦ continuousBranchingPGF μ ν t s
  let φ' : ℝ → ℝ := fun t ↦
    μ * (TauCeti.Probability.pgf id ν.toMeasure (φ t) - φ t)
  let ψ : ℝ → ℝ := fun u ↦
    (1 - TauCeti.Probability.pgf id η.toMeasure u) /
      (μ * (TauCeti.Probability.pgf id ν.toMeasure u - u))
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (continuousOn_continuousBranchingPGF h.hμ ν h.hasFiniteOffspringMean
      (Ico_subset_Icc_self hs)).mono Icc_subset_Ici_self
  have hψ_cont_Ico : ContinuousOn ψ (Ico 0 1) :=
    ContinuousOn.div
      (continuousOn_const.sub ((continuousOn_pmf_pgf_Icc η).mono Ico_subset_Icc_self))
      (continuousOn_const.mul (((continuousOn_pmf_pgf_Icc ν).mono Ico_subset_Icc_self).sub
        continuousOn_id))
      fun u hu ↦ mul_ne_zero h.hμ.ne'
        (sub_pos.mpr (sub_lt_pgf_of_isCritical h.offspringMean_eq_one h.nu_one_lt_one hu)).ne'
  have hφ_mem_Ico : ∀ t ∈ Icc (0 : ℝ) T, φ t ∈ Ico (0 : ℝ) 1 := fun t ht ↦
    ⟨continuousBranchingPGF_nonneg μ ν t hs.1,
      continuousBranchingPGF_one_time_lt_one h.hμ ν ht.1 hs⟩
  obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩ hφ_cont
  let M : ℝ := max s (φ t_max)
  have hM_lt : M < 1 := max_lt hs.2 (hφ_mem_Ico t_max ht_max_mem).2
  have hM_nn : 0 ≤ M := le_max_of_le_left hs.1
  have hφ_maps : MapsTo φ (Icc 0 T) (Icc 0 M) := fun t ht ↦
    ⟨(hφ_mem_Ico t ht).1, le_max_of_le_right (ht_max ht)⟩
  have hψ_cont_M : ContinuousOn ψ (Icc 0 M) :=
    hψ_cont_Ico.mono fun u hu ↦ ⟨hu.1, hu.2.trans_lt hM_lt⟩
  have hint_0M : IntervalIntegrable ψ volume 0 M := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hM_nn]
    exact hψ_cont_M.integrableOn_Icc
  let P : ℝ → ℝ := fun x ↦ ∫ u in s..x, ψ u
  have hP_cont : ContinuousOn P (Icc 0 M) := by
    have hP0 := (intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [uIcc_of_le hM_nn]; exact hψ_cont_M.integrableOn_Icc)).mono Icc_subset_uIcc
    have hs_mem_M : s ∈ Icc 0 M := ⟨hs.1, le_max_left _ _⟩
    have h_eq : EqOn P (fun x ↦ (∫ u in (0 : ℝ)..x, ψ u) - ∫ u in (0 : ℝ)..s, ψ u) (Icc 0 M) := by
      intro x hx
      dsimp only [P]
      have h_split : (∫ u in (0 : ℝ)..s, ψ u) + (∫ u in s..x, ψ u) = ∫ u in (0 : ℝ)..x, ψ u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hint_0M.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le hM_nn])))
          (hint_0M.mono_set
            (uIcc_subset_uIcc (by rwa [uIcc_of_le hM_nn]) (by rwa [uIcc_of_le hM_nn])))
      linarith
    exact (hP0.sub continuousOn_const).congr h_eq
  have hP_deriv : ∀ x ∈ Ioo (0 : ℝ) M, HasDerivAt P (ψ x) x := by
    intro x hx
    have h_eq : P =ᶠ[𝓝 x] fun y ↦ (∫ u in (0 : ℝ)..y, ψ u) - ∫ u in (0 : ℝ)..s, ψ u := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      dsimp only [P]
      have hy_mem : y ∈ Icc 0 M := ⟨hy.1.le, hy.2.le⟩
      have hs_mem_M : s ∈ Icc 0 M := ⟨hs.1, le_max_left _ _⟩
      have h_split : (∫ u in (0 : ℝ)..s, ψ u) + (∫ u in s..y, ψ u) = ∫ u in (0 : ℝ)..y, ψ u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hint_0M.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le hM_nn])))
          (hint_0M.mono_set
            (uIcc_subset_uIcc (by rwa [uIcc_of_le hM_nn]) (by rwa [uIcc_of_le hM_nn])))
      linarith
    have hx_mem_M : x ∈ Icc 0 M := ⟨hx.1.le, hx.2.le⟩
    have h_deriv0 := intervalIntegral.integral_hasDerivAt_right
      (hint_0M.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le hM_nn])))
      ((hψ_cont_M.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      ((hψ_cont_M.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hx.1 hx.2))
    exact (h_deriv0.sub_const _).congr_of_eventuallyEq h_eq
  have hH_cont : ContinuousOn (P ∘ φ) (Icc 0 T) := hP_cont.comp hφ_cont hφ_maps
  have hH_deriv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (P ∘ φ) (branchingImmigrationQ μ ν η t s) t := by
    intro t ht
    have hφ_pos : 0 < φ t := by
      have hW0 : branchingScaleW ν 0 = 1 := by
        have h0 := h.inv_one_sub_pgf_zero_eq le_rfl
        rw [mul_zero, continuousBranchingPGF_zero_time h.hμ ν 0] at h0
        simp
      have hW_gt : 1 < branchingScaleW ν (μ * t) := by
        rw [← hW0]
        exact strictMonoOn_branchingScaleW h.offspringMean_eq_one h.nu_one_lt_one
          le_rfl (mul_nonneg h.hμ.le ht.1.le) (mul_pos h.hμ ht.1)
      have hF0_pos : 0 < continuousBranchingPGF μ ν t 0 := by
        have hinv := h.inv_one_sub_pgf_zero_eq ht.1.le
        have h1 : 1 - continuousBranchingPGF μ ν t 0 = (branchingScaleW ν (μ * t))⁻¹ := by
          rw [← hinv, inv_inv]
        linarith [inv_lt_one_of_one_lt₀ hW_gt]
      have hF0_le : continuousBranchingPGF μ ν t 0 ≤ φ t := by
        rw [continuousBranchingPGF_def]
        dsimp only [φ]
        rw [continuousBranchingPGF_def, TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
        have := isProbabilityMeasure_continuousBranchingMeasure h.hμ ν
        exact integral_mono
          (TauCeti.Probability.integrable_pow_of_abs_le_one
            (measurable_continuousBranchingCount t).aemeasurable
            (abs_le.mpr ⟨by norm_num, zero_le_one⟩))
          (TauCeti.Probability.integrable_pow_of_abs_le_one
            (measurable_continuousBranchingCount t).aemeasurable
            (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩))
          fun ω ↦ pow_le_pow_left₀ le_rfl hs.1 _
      exact hF0_pos.trans_le hF0_le
    have hφ_lt_M : φ t < M := by
      have h_plus : φ t < φ ((t + T) / 2) := by
        have hd : 0 < (T - t) / 2 := half_pos (sub_pos.mpr ht.2)
        have hcomp := continuousBranchingPGF_add h.hμ ν h.hasFiniteOffspringMean hd.le ht.1.le
          (Ico_subset_Icc_self hs)
        rw [show (T - t) / 2 + t = (t + T) / 2 by ring] at hcomp
        dsimp only [φ]
        rw [hcomp]
        have hF_mem : φ t ∈ Ico (0 : ℝ) 1 := hφ_mem_Ico t ⟨ht.1.le, ht.2.le⟩
        have hW_lt : branchingScaleW ν (branchingScaleV ν (1 - φ t)⁻¹) <
            branchingScaleW ν (μ * ((T - t) / 2) + branchingScaleV ν (1 - φ t)⁻¹) := by
          have hV_nn : 0 ≤ branchingScaleV ν (1 - φ t)⁻¹ := by
            rw [← branchingScaleV_one ν]
            exact (strictMonoOn_branchingScaleV h.offspringMean_eq_one h.nu_one_lt_one).monotoneOn
              le_rfl ((one_le_inv₀ (sub_pos.mpr hF_mem.2)).mpr (by linarith [hF_mem.1]))
              ((one_le_inv₀ (sub_pos.mpr hF_mem.2)).mpr (by linarith [hF_mem.1]))
          exact strictMonoOn_branchingScaleW h.offspringMean_eq_one h.nu_one_lt_one
            hV_nn (add_nonneg (mul_nonneg h.hμ.le hd.le) hV_nn)
            (lt_add_of_pos_left _ (mul_pos h.hμ hd))
        rw [branchingScaleW_branchingScaleV h.offspringMean_eq_one h.nu_one_lt_one
          ((one_le_inv₀ (sub_pos.mpr hF_mem.2)).mpr (by linarith [hF_mem.1])),
          ← h.inv_one_sub_pgf_eq hd.le hF_mem] at hW_lt
        have hF₂_lt : continuousBranchingPGF μ ν ((T - t) / 2) (φ t) < 1 :=
          continuousBranchingPGF_one_time_lt_one h.hμ ν hd.le hF_mem
        have h_sub : 1 - continuousBranchingPGF μ ν ((T - t) / 2) (φ t) < 1 - φ t := by
          by_contra! hle_sub
          exact hW_lt.not_ge (inv_anti₀ (sub_pos.mpr hF_mem.2) hle_sub)
        linarith
      exact h_plus.trans_le (le_max_of_le_right (ht_max ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    have hc := (hP_deriv (φ t) ⟨hφ_pos, hφ_lt_M⟩).comp t
      (hasDerivAt_continuousBranchingPGF h.hμ ν h.hasFiniteOffspringMean ht.1
        (Ico_subset_Icc_self hs))
    have hden_ne : μ * (TauCeti.Probability.pgf id ν.toMeasure (φ t) - φ t) ≠ 0 :=
      mul_ne_zero h.hμ.ne'
        (sub_pos.mpr (sub_lt_pgf_of_isCritical h.offspringMean_eq_one h.nu_one_lt_one
          (hφ_mem_Ico t ⟨ht.1.le, ht.2.le⟩))).ne'
    have h_val : ψ (φ t) * (μ * (TauCeti.Probability.pgf id ν.toMeasure (φ t) - φ t)) =
        branchingImmigrationQ μ ν η t s := by
      dsimp only [ψ, φ]
      rw [div_mul_cancel₀ _ hden_ne, branchingImmigrationQ_def]
    rwa [h_val] at hc
  have hq_int : IntervalIntegrable (fun t ↦ branchingImmigrationQ μ ν η t s) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact ((h.locallyIntegrableOn_q (Ico_subset_Icc_self hs)).mono_set
      Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hH_cont hH_deriv hq_int
  have h0 : P (φ 0) = 0 := by
    dsimp only [P, φ]
    rw [continuousBranchingPGF_zero_time h.hμ ν s, intervalIntegral.integral_same]
  simpa [Function.comp_apply, h0, φ, ψ] using h_ftc

/-- **Proposition 3.1** (`\label{proposition}`, eq. `(9)` `\label{QDeltas}`):
When $Q = \int_0^\infty q(u)\,\mathrm{d}u < \infty$, the integral
$\Delta(s) = \int_0^\infty q(u; s)\,\mathrm{d}u$ converges for every $s \in [0, 1]$ and satisfies
$$\Delta(s) = \int_s^1 \frac{1 - g(u)}{\mu (f(u) - u)}\,\mathrm{d}u, \qquad
  Q = \int_0^1 \frac{1 - g(u)}{\mu (f(u) - u)}\,\mathrm{d}u.$$ -/
theorem proposition_3_1 (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume) :
    (∀ s ∈ Icc (0 : ℝ) 1,
      IntegrableOn (fun u ↦ branchingImmigrationQ μ ν η u s) (Ioi 0) volume ∧
      deltaTotal μ ν η s =
        ∫ u in s..1, (1 - TauCeti.Probability.pgf id η.toMeasure u) /
          (μ * (TauCeti.Probability.pgf id ν.toMeasure u - u))) ∧
    qTotal μ ν η =
      ∫ u in (0 : ℝ)..1, (1 - TauCeti.Probability.pgf id η.toMeasure u) /
        (μ * (TauCeti.Probability.pgf id ν.toMeasure u - u)) := by
  let ψ : ℝ → ℝ := fun u ↦
    (1 - TauCeti.Probability.pgf id η.toMeasure u) /
      (μ * (TauCeti.Probability.pgf id ν.toMeasure u - u))
  have hψ_cont : ContinuousOn ψ (Ico 0 1) := by
    refine ContinuousOn.div
      (continuousOn_const.sub ((continuousOn_pmf_pgf_Icc η).mono Ico_subset_Icc_self))
      (continuousOn_const.mul (((continuousOn_pmf_pgf_Icc ν).mono Ico_subset_Icc_self).sub
        continuousOn_id))
      fun u hu ↦ mul_ne_zero h.hμ.ne'
        (sub_pos.mpr (sub_lt_pgf_of_isCritical h.offspringMean_eq_one h.nu_one_lt_one hu)).ne'
  have hψ_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ψ u := fun u hu ↦ by
    have hg_le : TauCeti.Probability.pgf id η.toMeasure u ≤ 1 := by
      rw [TauCeti.Probability.pgf_def]
      calc ∫ k : ℕ, u ^ k ∂η.toMeasure
          ≤ ∫ _ : ℕ, (1 : ℝ) ∂η.toMeasure := integral_mono
            (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
              (abs_le.mpr ⟨by linarith [hu.1], hu.2.le⟩))
            (integrable_const 1) fun k ↦ pow_le_one₀ hu.1 hu.2.le
        _ = 1 := by simp
    exact div_nonneg (sub_nonneg.mpr hg_le)
      (mul_nonneg h.hμ.le
        (sub_pos.mpr (sub_lt_pgf_of_isCritical h.offspringMean_eq_one h.nu_one_lt_one hu)).le)
  have hF0_lim : Tendsto (fun T : ℝ ↦ continuousBranchingPGF μ ν T 0) atTop (𝓝 1) := by
    have hW_top : Tendsto (fun T : ℝ ↦ branchingScaleW ν (μ * T)) atTop atTop :=
      h.tendsto_scaleW_atTop.comp (tendsto_id.const_mul_atTop h.hμ)
    have hinv_lim : Tendsto (fun T : ℝ ↦ 1 - continuousBranchingPGF μ ν T 0) atTop (𝓝 0) := by
      have h_eq : ∀ᶠ T : ℝ in atTop,
          1 - continuousBranchingPGF μ ν T 0 = (branchingScaleW ν (μ * T))⁻¹ := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        rw [← h.inv_one_sub_pgf_zero_eq hT, inv_inv]
      exact (tendsto_inv_atTop_zero.comp hW_top).congr' (EventuallyEq.symm h_eq)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_lim
    simpa using h1
  have h_bound_01 : ∀ T ≥ 0,
      ∫ u in Ioc (0 : ℝ) (continuousBranchingPGF μ ν T 0), ‖ψ u‖ ≤
        ∫ u in Ioi (0 : ℝ), qZero μ ν η u := by
    intro T hT
    have hF0_mem : continuousBranchingPGF μ ν T 0 ∈ Ico (0 : ℝ) 1 :=
      ⟨continuousBranchingPGF_nonneg μ ν T le_rfl,
        continuousBranchingPGF_one_time_lt_one h.hμ ν hT ⟨le_rfl, zero_lt_one⟩⟩
    rw [← intervalIntegral.integral_of_le hF0_mem.1]
    have h_eq_norm : ∫ u in (0 : ℝ)..(continuousBranchingPGF μ ν T 0), ‖ψ u‖ =
        ∫ u in (0 : ℝ)..(continuousBranchingPGF μ ν T 0), ψ u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hF0_mem.1] at hu
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nn u ⟨hu.1, hu.2.trans_lt hF0_mem.2⟩)]
    rw [h_eq_norm, ← h.intervalIntegral_q_eq hT ⟨le_rfl, zero_lt_one⟩,
      intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set hQ_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ h.q_nonneg u ⟨le_rfl, zero_le_one⟩)
      (Eventually.of_forall fun _ hx ↦ hx.1)
  have hint_ψ : IntegrableOn ψ (Ioo 0 1) volume := by
    refine (integrableOn_Ioc_of_intervalIntegral_norm_bounded
      (I := ∫ u in Ioi (0 : ℝ), qZero μ ν η u)
      (f := ψ) (a := fun _ ↦ 0) (b := fun n : ℕ ↦ continuousBranchingPGF μ ν n 0)
      (fun n ↦ ((hψ_cont.mono (fun u (hu : u ∈ Icc 0 (continuousBranchingPGF μ ν n 0)) ↦
        ⟨hu.1, hu.2.trans_lt (continuousBranchingPGF_one_time_lt_one h.hμ ν (Nat.cast_nonneg n)
          ⟨le_rfl, zero_lt_one⟩)⟩)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      tendsto_const_nhds (hF0_lim.comp tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun n ↦ h_bound_01 n (Nat.cast_nonneg n))).mono_set
      Ioo_subset_Ioc_self
  have h_part1 : ∀ s ∈ Icc (0 : ℝ) 1,
      IntegrableOn (fun u ↦ branchingImmigrationQ μ ν η u s) (Ioi 0) volume ∧
      deltaTotal μ ν η s = ∫ u in s..1, ψ u := by
    intro s hs
    have h_int_s : IntegrableOn (fun u ↦ branchingImmigrationQ μ ν η u s) (Ioi 0) volume := by
      have hmeas_s : AEStronglyMeasurable (fun u ↦ branchingImmigrationQ μ ν η u s)
          (volume.restrict (Ioi 0)) := by
        refine (h.measurable_q_Ici hs).aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [ite_eq_left hu.le]
      refine hQ_int.mono' hmeas_s ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (h.q_nonneg u hs)]
      exact h.q_anti_arg u ⟨le_rfl, zero_le_one⟩ hs hs.1
    refine ⟨h_int_s, ?_⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · simp [deltaTotal, branchingImmigrationQ_def, continuousBranchingPGF_one_arg h.hμ ν,
        TauCeti.Probability.pgf_one]
    · have hs_ico : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, hs_lt⟩
      have h_lim_lhs : Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..T, branchingImmigrationQ μ ν η u s)
          atTop (𝓝 (deltaTotal μ ν η s)) :=
        intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) h_int_s tendsto_id
      have h_lim_rhs : Tendsto (fun T : ℝ ↦ ∫ u in s..(continuousBranchingPGF μ ν T s), ψ u)
          atTop (𝓝 (∫ u in s..1, ψ u)) := by
        have hFT_lim : Tendsto (fun T : ℝ ↦ continuousBranchingPGF μ ν T s) atTop (𝓝 1) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hF0_lim tendsto_const_nhds ?_ ?_
          · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
            rw [continuousBranchingPGF_def, continuousBranchingPGF_def,
              TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
            have := isProbabilityMeasure_continuousBranchingMeasure h.hμ ν
            exact integral_mono
              (TauCeti.Probability.integrable_pow_of_abs_le_one
                (measurable_continuousBranchingCount T).aemeasurable
                (abs_le.mpr ⟨by norm_num, zero_le_one⟩))
              (TauCeti.Probability.integrable_pow_of_abs_le_one
                (measurable_continuousBranchingCount T).aemeasurable
                (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩))
              fun ω ↦ pow_le_pow_left₀ le_rfl hs.1 _
          · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
            exact continuousBranchingPGF_le_one h.hμ ν T hs
        have hint_Icc : IntegrableOn ψ (Icc s 1) volume :=
          (hint_ψ.congr_set_ae Ioo_ae_eq_Icc.symm).mono_set (Icc_subset_Icc_left hs.1)
        have hcont_prim := (intervalIntegral.continuousOn_primitive_interval
          (by rw [uIcc_of_le hs.2]; exact hint_Icc)).mono Icc_subset_uIcc
        have h_within : Tendsto (fun T : ℝ ↦ continuousBranchingPGF μ ν T s) atTop
            (𝓝[Icc s 1] 1) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hFT_lim (by
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
            have h0 : continuousBranchingPGF μ ν 0 s = s :=
              continuousBranchingPGF_zero_time h.hμ ν s
            have hle_s : s ≤ continuousBranchingPGF μ ν T s := by
              have hq_nn' : 0 ≤ ∫ u in (0 : ℝ)..T, branchingImmigrationQ μ ν η u s :=
                intervalIntegral.integral_nonneg hT fun u _ ↦ h.q_nonneg u hs
              rw [h.intervalIntegral_q_eq hT hs_ico] at hq_nn'
              by_contra! hlt_s
              have hneg : ∫ u in s..(continuousBranchingPGF μ ν T s), ψ u ≤ 0 := by
                rw [intervalIntegral.integral_symm]
                refine neg_nonpos.mpr (intervalIntegral.integral_nonneg hlt_s.le fun u hu ↦ ?_)
                exact hψ_nn u ⟨(continuousBranchingPGF_nonneg μ ν T hs.1).trans hu.1,
                  hu.2.trans_lt hs_lt⟩
              have hpos_q : 0 < ∫ u in (0 : ℝ)..T, branchingImmigrationQ μ ν η u s := by
                by_cases hT0 : T = 0
                · subst hT0; simp [h0] at hlt_s
                · have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
                  have hq_cont_s :
                      ContinuousOn (fun u ↦ branchingImmigrationQ μ ν η u s) (Icc 0 T) :=
                    (continuousOn_const.sub ((continuousOn_pmf_pgf_Icc η).comp
                      (continuousOn_continuousBranchingPGF h.hμ ν h.hasFiniteOffspringMean hs)
                      fun u _ ↦ ⟨continuousBranchingPGF_nonneg μ ν u hs.1,
                        continuousBranchingPGF_le_one h.hμ ν u hs⟩)).mono Icc_subset_Ici_self
                  exact intervalIntegral.integral_pos hT_pos hq_cont_s
                    (fun u _ ↦ h.q_nonneg u hs) ⟨0, ⟨le_rfl, hT_pos.le⟩, by
                      rw [branchingImmigrationQ_def, continuousBranchingPGF_zero_time h.hμ ν s]
                      exact sub_pos.mpr (h.pgf_eta_lt_one hs_ico)⟩
              rw [h.intervalIntegral_q_eq hT hs_ico] at hpos_q
              linarith
            exact ⟨hle_s, continuousBranchingPGF_le_one h.hμ ν T hs⟩)
        exact (hcont_prim 1 ⟨hs.2, le_rfl⟩).tendsto.comp h_within
      have h_ev_eq : (fun T : ℝ ↦ ∫ u in (0 : ℝ)..T, branchingImmigrationQ μ ν η u s) =ᶠ[atTop]
          fun T : ℝ ↦ ∫ u in s..(continuousBranchingPGF μ ν T s), ψ u := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        exact h.intervalIntegral_q_eq hT hs_ico
      exact tendsto_nhds_unique (h_lim_lhs.congr' h_ev_eq) h_lim_rhs
  exact ⟨h_part1, (h_part1 0 ⟨le_rfl, zero_le_one⟩).2⟩

end IsCriticalMBPNPI

end Papers.arxiv_2501_03270
