module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangjun Ma, Ali Arshad Nasir, Daniel
   Benevides da Costa, "Beamfocusing and Power Allocation for AN-Based PLS in Multiuser XL-MIMO
   with Multiple Eavesdroppers", arXiv:2503.14100 (v1), https://arxiv.org/abs/2503.14100v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2503_14100.PowerAllocation

/-!
# Unknown-CSI Problem P5, Section IV Performance Comparisons, and Non-Vacuity Witnesses

This module formalizes Remark 1 (Problem $\mathcal{P}_5$, Eq. (18)), the performance upper-bound
theorem $\mathrm{S}_2 \ge \mathrm{S}_1$, the Section IV urban microcell path-loss model (Eq. (19)),
the analytical comparisons between near-field and far-field transmission (including an end-to-end
far-field LoS zero-secrecy theorem), artificial noise (AN) injection versus no-AN transmission,
single-user versus multi-user interference, and concrete intended-domain non-vacuity witnesses
(an odd-dimension UPA witness $N_{\mathrm{b}} = 3$ certifying strict unimodality, GSS convergence,
and the Section II-A trace discrepancy, plus a multi-LUE/multi-EUE witness with $K = E = 2$) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_14100.minLueRate`, `Papers.arxiv_2503_14100.IsOptimalP5`,
  `Papers.arxiv_2503_14100.minSecrecyRate_zero_eveChannel`,
  `Papers.arxiv_2503_14100.minLueRate_le_minLueRate_one`,
  `Papers.arxiv_2503_14100.minSecrecyRate_le_of_isOptimalP0`: unknown EUE CSI Problem
  $\mathcal{P}_5$, zero-eavesdropper reduction, optimality of $\epsilon^\star = 1$ for
  $\mathcal{P}_5$, and the $\mathrm{S}_2 \ge \mathrm{S}_1$ upper-bound theorem.
* `Papers.arxiv_2503_14100.urbanMicrocellLSFCdB`,
  `Papers.arxiv_2503_14100.strictAntiOn_urbanMicrocellLSFCdB`: urban microcell path-loss model
  (Eq. (19)) and strict distance monotonicity.
* `Papers.arxiv_2503_14100.secrecyRate_eq_zero_of_collinear_channel`,
  `Papers.arxiv_2503_14100.secrecyRate_eq_zero_of_same_dir_farField_los`,
  `Papers.arxiv_2503_14100.phaseZ_ne_of_dist_ne`: far-field collinear zero-secrecy collapse
  (both abstract and instantiated on `losChannelFarFieldVec`) versus near-field Fresnel distance
  discrimination.
* `Papers.arxiv_2503_14100.secrecyRateFirstDeriv_one_lt_zero`,
  `Papers.arxiv_2503_14100.exists_secrecyRateDiffParam_gt_one_of_deriv_neg`,
  `Papers.arxiv_2503_14100.lueRateParam_lt_zero_interferer`: strict secrecy enhancement from
  null-space AN injection and single-user versus multi-user interference comparison.
* `Papers.arxiv_2503_14100.witness_upa3_full_nonvacuity`,
  `Papers.arxiv_2503_14100.witness_multiuser_nonvacuity`: concrete intended-domain non-vacuity
  witnesses for $N_{\mathrm{b}} = 3$ (odd UPA, strict unimodality + GSS convergence + trace
  erratum) and multi-user ($K = E = 2, N_{\mathrm{b}} = 3$) regimes.

## Source correspondence

* Unknown EUE CSI Problem $\mathcal{P}_5$ and zero-eavesdropper reduction: Section III-B,
  Remark 1, Eq. (18), `journal.tex`, lines 453–463.
* Urban microcell path-loss model, CSI regimes $\mathrm{S}_1$/$\mathrm{S}_2$, near-field vs
  far-field, AN vs no-AN, and single-user vs multi-user comparisons: Section IV, Eq. (19) and
  Figs. 2–3 discussion, `journal.tex`, lines 465–545.

## Formalization Notes

* Concrete counterexample `trace_conjTranspose_mul_nullSpaceANMatrix_witnessHb3` instantiating
  the Section II-A (`journal.tex`, line 236 vs. Eq. (6)) trace discrepancy
  $\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V}) = 2 \ne 3 = N_{\mathrm{b}}$ on an odd-UPA
  channel matrix (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14100

open PaperLib Filter Topology
open scoped Matrix ComplexConjugate goldenRatio

/-! ### Section III-B, Remark 1: Unknown-CSI Problem P5 (Eq. (18)) and S2 >= S1 Upper Bound -/

/-- Worst-case legitimate user spectral efficiency
$\min_{k \in \mathcal{K}} R_{k,k}(\mathbf{W}, \epsilon)$, serving as the objective function of
Problem $\mathcal{P}_5$ under unknown CSI of the eavesdroppers ($\mathrm{S}_1$). -/
noncomputable def minLueRate {Nb K : ℕ} [NeZero K]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ lueRate Hb V Pb sigmaSq W eps k)

/-- Global optimality predicate for Problem $\mathcal{P}_5$ under unknown EUE CSI: a pair
$(\mathbf{W}^\star, \epsilon^\star)$ is jointly feasible (`IsFeasibleP0`) and maximizes
$\min_{k \in \mathcal{K}} R_{k,k}(\mathbf{W}, \epsilon)$ over all feasible pairs. -/
def IsOptimalP5 {Nb K : ℕ} [NeZero K]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wstar : Matrix (Fin Nb) (Fin K) ℂ) (epsStar : ℝ) : Prop :=
  IsFeasibleP0 Wstar epsStar ∧
    ∀ (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ),
      IsFeasibleP0 W eps →
        minLueRate Hb V Pb sigmaSq W eps ≤ minLueRate Hb V Pb sigmaSq Wstar epsStar

@[simp, grind =] theorem isOptimalP5_iff {Nb K : ℕ} [NeZero K]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ)
    (Wstar : Matrix (Fin Nb) (Fin K) ℂ) (epsStar : ℝ) :
    IsOptimalP5 Hb V Pb sigmaSq Wstar epsStar ↔
      IsFeasibleP0 Wstar epsStar ∧
        ∀ (W : Matrix (Fin Nb) (Fin K) ℂ) (eps : ℝ),
          IsFeasibleP0 W eps →
            minLueRate Hb V Pb sigmaSq W eps ≤ minLueRate Hb V Pb sigmaSq Wstar epsStar := Iff.rfl

theorem minLueRate_def {Nb K : ℕ} [NeZero K] (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    (eps : ℝ) :
    minLueRate Hb V Pb sigmaSq W eps =
      Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin K ↦ lueRate Hb V Pb sigmaSq W eps k) := rfl

theorem minLueRate_le {Nb K : ℕ} [NeZero K] (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    (eps : ℝ) (k : Fin K) :
    minLueRate Hb V Pb sigmaSq W eps ≤ lueRate Hb V Pb sigmaSq W eps k :=
  Finset.inf'_le (fun k : Fin K ↦ lueRate Hb V Pb sigmaSq W eps k) (Finset.mem_univ k)

theorem le_minLueRate_iff {Nb K : ℕ} [NeZero K] (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    (eps : ℝ) (t : ℝ) :
    t ≤ minLueRate Hb V Pb sigmaSq W eps ↔
      ∀ k : Fin K, t ≤ lueRate Hb V Pb sigmaSq W eps k := by
  unfold minLueRate; rw [Finset.le_inf'_iff]
  exact ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩

/-- When the eavesdropper channel matrix vanishes ($\mathbf{H}_{\mathrm{e}} = \mathbf{0}$), the
wiretap spectral efficiency $R_{e,k}(\mathbf{W}, \epsilon)$ is identically zero. -/
@[simp, grind =] theorem eveRate_zero_channel {Nb K E : ℕ}
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    (eps : ℝ) (e : Fin E) (k : Fin K) :
    eveRate (0 : Matrix (Fin Nb) (Fin E) ℂ) V Pb sigmaSq W eps e k = 0 := by
  rw [eveRate_def, spectralEfficiency_def, signalGainSq_def, channelInner_def]
  simp

/-- Setting the eavesdropper rate $R_{e,k}$ to zero via $\mathbf{H}_{\mathrm{e}} = \mathbf{0}$
reduces the pairwise secrecy rate $S_{e,k}(\mathbf{W}, \epsilon)$ to the legitimate user rate
$R_{k,k}(\mathbf{W}, \epsilon)$ whenever $R_{k,k}(\mathbf{W}, \epsilon) \ge 0$. -/
theorem secrecyRate_zero_eveChannel {Nb K E : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ} (W : Matrix (Fin Nb) (Fin K) ℂ)
    {eps : ℝ} (e : Fin E) (k : Fin K)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    secrecyRate Hb (0 : Matrix (Fin Nb) (Fin E) ℂ) V Pb sigmaSq W eps e k =
      lueRate Hb V Pb sigmaSq W eps k := by
  rw [secrecyRate_def, secrecyRateDiff_def, eveRate_zero_channel, sub_zero,
    posPart_eq_self (lueRate_nonneg Hb V W k heps0 heps1 hPb hK hsigma)]

/-- Zero-eavesdropper reduction from Problem $\mathcal{P}_0$ to Problem $\mathcal{P}_5$: setting
$\mathbf{H}_{\mathrm{e}} = \mathbf{0}$ (so $R_{e,k}(\mathbf{W}, \epsilon) = 0$ for all $e, k$)
reduces `minSecrecyRate` identically to `minLueRate`. -/
theorem minSecrecyRate_zero_eveChannel {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ}
    (W : Matrix (Fin Nb) (Fin K) ℂ) {eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    minSecrecyRate Hb (0 : Matrix (Fin Nb) (Fin E) ℂ) V Pb sigmaSq W eps =
      minLueRate Hb V Pb sigmaSq W eps := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  obtain ⟨e0, _⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin E)).Nonempty)
  apply le_antisymm
  · rw [le_minLueRate_iff]
    intro k
    calc minSecrecyRate Hb (0 : Matrix (Fin Nb) (Fin E) ℂ) V Pb sigmaSq W eps
        ≤ secrecyRate Hb (0 : Matrix (Fin Nb) (Fin E) ℂ) V Pb sigmaSq W eps e0 k :=
          minSecrecyRate_le Hb 0 V Pb sigmaSq W eps e0 k
      _ = lueRate Hb V Pb sigmaSq W eps k :=
          secrecyRate_zero_eveChannel Hb V W e0 k heps0 heps1 hPb hK hsigma
  · rw [le_minSecrecyRate_iff]
    intro e k
    rw [secrecyRate_zero_eveChannel Hb V W e k heps0 heps1 hPb hK hsigma]
    exact minLueRate_le Hb V Pb sigmaSq W eps k

/-- For any fixed beamfocusing matrix $\mathbf{W}$, the legitimate user rate
$R_{k,k}(\mathbf{W}, \epsilon)$ is monotone nondecreasing in $\epsilon \in (0, 1]$ and is
therefore maximized at full signal power $\epsilon^\star = 1$. -/
theorem lueRate_le_lueRate_one {Nb K : ℕ} (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ} (W : Matrix (Fin Nb) (Fin K) ℂ)
    {eps : ℝ} (k : Fin K) (heps : IsFeasiblePowerAlloc eps)
    (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    lueRate Hb V Pb sigmaSq W eps k ≤ lueRate Hb V Pb sigmaSq W 1 k := by
  rw [lueRate_eq_lueRateParam Hb V sigmaSq W k (ne_of_gt heps.1) (ne_of_gt hPb) (Nat.ne_of_gt hK),
    lueRate_eq_lueRateParam Hb V sigmaSq W k one_ne_zero (ne_of_gt hPb) (Nat.ne_of_gt hK)]
  exact monotoneOn_lueRateParam (signalGainSq_nonneg (fun m ↦ Hb m k) W k)
    (interfererPower_nonneg (fun m ↦ Hb m k) W k) (Nat.cast_pos.mpr hK) hPb hsigma
    heps.1.le zero_le_one heps.2

/-- Optimal power allocation for Problem $\mathcal{P}_5$: under unknown EUE CSI, full signal power
allocation $\epsilon^\star = 1$ (zero AN power) maximizes the worst-case legitimate user rate
`minLueRate` for every beamfocusing matrix $\mathbf{W}$. -/
theorem minLueRate_le_minLueRate_one {Nb K : ℕ} [NeZero K] (Hb : Matrix (Fin Nb) (Fin K) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ} (W : Matrix (Fin Nb) (Fin K) ℂ)
    {eps : ℝ} (heps : IsFeasiblePowerAlloc eps) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    minLueRate Hb V Pb sigmaSq W eps ≤ minLueRate Hb V Pb sigmaSq W 1 := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  rw [le_minLueRate_iff]
  intro k
  exact (minLueRate_le Hb V Pb sigmaSq W eps k).trans
    (lueRate_le_lueRate_one Hb V W k heps hPb hK hsigma)

/-- Any globally optimal solution $(\mathbf{W}^\star, \epsilon^\star)$ of Problem $\mathcal{P}_5$
remains globally optimal when setting $\epsilon = 1$, achieving the same optimal objective
value. -/
theorem IsOptimalP5.eps_one_optimal {Nb K : ℕ} [NeZero K]
    {Hb : Matrix (Fin Nb) (Fin K) ℂ} {V : Matrix (Fin Nb) (Fin Nb) ℂ} {Pb sigmaSq : ℝ}
    {Wstar : Matrix (Fin Nb) (Fin K) ℂ} {epsStar : ℝ}
    (hopt : IsOptimalP5 Hb V Pb sigmaSq Wstar epsStar) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    IsOptimalP5 Hb V Pb sigmaSq Wstar 1 ∧
      minLueRate Hb V Pb sigmaSq Wstar 1 = minLueRate Hb V Pb sigmaSq Wstar epsStar := by
  have hle : minLueRate Hb V Pb sigmaSq Wstar epsStar ≤ minLueRate Hb V Pb sigmaSq Wstar 1 :=
    minLueRate_le_minLueRate_one Hb V Wstar hopt.1.2 hPb hsigma
  have hge : minLueRate Hb V Pb sigmaSq Wstar 1 ≤ minLueRate Hb V Pb sigmaSq Wstar epsStar :=
    hopt.2 Wstar 1 ⟨hopt.1.1, zero_lt_one, le_rfl⟩
  have heq : minLueRate Hb V Pb sigmaSq Wstar 1 = minLueRate Hb V Pb sigmaSq Wstar epsStar :=
    le_antisymm hge hle
  exact ⟨⟨⟨hopt.1.1, zero_lt_one, le_rfl⟩, fun W eps hW ↦ (hopt.2 W eps hW).trans hle⟩, heq⟩

/-- Pointwise objective bound between $\mathcal{P}_0$ and $\mathcal{P}_5$: for every feasible
$(\mathbf{W}, \epsilon)$, the worst-case secrecy rate `minSecrecyRate` is bounded above by the
worst-case legitimate user rate `minLueRate`. -/
theorem minSecrecyRate_le_minLueRate {Nb K E : ℕ} [NeZero K] [NeZero E]
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) {Pb sigmaSq : ℝ} (W : Matrix (Fin Nb) (Fin K) ℂ)
    {eps : ℝ} (heps : IsFeasiblePowerAlloc eps) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    minSecrecyRate Hb He V Pb sigmaSq W eps ≤ minLueRate Hb V Pb sigmaSq W eps := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  obtain ⟨e0, _⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin E)).Nonempty)
  rw [le_minLueRate_iff]
  intro k
  exact (minSecrecyRate_le Hb He V Pb sigmaSq W eps e0 k).trans
    (secrecyRate_le_lueRate Hb He V Pb sigmaSq W eps e0 k
      (lueRate_nonneg Hb V W k heps.1 heps.2 hPb hK hsigma)
      (eveRate_nonneg He V W e0 k heps.1 heps.2 hPb hK hsigma))

/-- Performance upper-bound theorem of perfect EUE CSI ($\mathrm{S}_2$, solving $\mathcal{P}_0$)
over unknown EUE CSI ($\mathrm{S}_1$, solving $\mathcal{P}_5$): for any optimal solution
$(\mathbf{W}_2^\star, \epsilon_2^\star)$ of $\mathcal{P}_0$ and any feasible solution
$(\mathbf{W}_1, \epsilon_1)$ (in particular any optimal solution of $\mathcal{P}_5$), the true
minimum secrecy rate of $(\mathbf{W}_1, \epsilon_1)$ is at most that of
$(\mathbf{W}_2^\star, \epsilon_2^\star)$ and at most its $\mathcal{P}_5$ objective value. -/
theorem minSecrecyRate_le_of_isOptimalP0 {Nb K E : ℕ} [NeZero K] [NeZero E]
    {Hb : Matrix (Fin Nb) (Fin K) ℂ} {He : Matrix (Fin Nb) (Fin E) ℂ}
    {V : Matrix (Fin Nb) (Fin Nb) ℂ} {Pb sigmaSq : ℝ}
    {W1 W2Star : Matrix (Fin Nb) (Fin K) ℂ} {eps1 eps2Star : ℝ}
    (hFeas1 : IsFeasibleP0 W1 eps1)
    (hOpt2 : IsOptimalP0 Hb He V Pb sigmaSq W2Star eps2Star)
    (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    minSecrecyRate Hb He V Pb sigmaSq W1 eps1 ≤
      minSecrecyRate Hb He V Pb sigmaSq W2Star eps2Star ∧
    minSecrecyRate Hb He V Pb sigmaSq W1 eps1 ≤
      minLueRate Hb V Pb sigmaSq W1 eps1 :=
  ⟨hOpt2.2 W1 eps1 hFeas1, minSecrecyRate_le_minLueRate Hb He V W1 hFeas1.2 hPb hsigma⟩

/-- Specialization of the $\mathrm{S}_2 \ge \mathrm{S}_1$ upper bound to an optimal solution of
Problem $\mathcal{P}_5$. -/
theorem minSecrecyRate_le_of_isOptimalP5_isOptimalP0 {Nb K E : ℕ} [NeZero K] [NeZero E]
    {Hb : Matrix (Fin Nb) (Fin K) ℂ} {He : Matrix (Fin Nb) (Fin E) ℂ}
    {V : Matrix (Fin Nb) (Fin Nb) ℂ} {Pb sigmaSq : ℝ}
    {W1 W2Star : Matrix (Fin Nb) (Fin K) ℂ} {eps1 eps2Star : ℝ}
    (hOpt1 : IsOptimalP5 Hb V Pb sigmaSq W1 eps1)
    (hOpt2 : IsOptimalP0 Hb He V Pb sigmaSq W2Star eps2Star)
    (hPb : 0 < Pb) (hsigma : 0 < sigmaSq) :
    minSecrecyRate Hb He V Pb sigmaSq W1 eps1 ≤
      minSecrecyRate Hb He V Pb sigmaSq W2Star eps2Star ∧
    minSecrecyRate Hb He V Pb sigmaSq W1 eps1 ≤
      minLueRate Hb V Pb sigmaSq W1 eps1 :=
  minSecrecyRate_le_of_isOptimalP0 hOpt1.1 hOpt2 hPb hsigma

/-! ### Section IV: Urban Microcell Path-Loss Model and Analytical Comparisons (Eq. (19)) -/

/-- Urban microcell large-scale fading coefficient (LSFC) in decibels:
$\beta_{u\mathrm{i}}[\mathrm{dB}] = -33.05 - 36.7 \log_{10}(d_{u\mathrm{i}})$. -/
noncomputable def urbanMicrocellLSFCdB (dist : ℝ) : ℝ :=
  -33.05 - 36.7 * Real.logb 10 dist

theorem urbanMicrocellLSFCdB_def (dist : ℝ) :
    urbanMicrocellLSFCdB dist = -33.05 - 36.7 * Real.logb 10 dist := rfl

@[simp, grind =] theorem urbanMicrocellLSFCdB_one :
    urbanMicrocellLSFCdB 1 = -33.05 := by
  unfold urbanMicrocellLSFCdB; simp

/-- The urban microcell path-loss formula `urbanMicrocellLSFCdB` is strictly decreasing with
respect to the 3D propagation distance $d > 0$. -/
theorem strictAntiOn_urbanMicrocellLSFCdB :
    StrictAntiOn urbanMicrocellLSFCdB (Set.Ioi 0) := by
  intro d1 hd1 d2 hd2 hlt
  unfold urbanMicrocellLSFCdB
  have hlog : Real.logb 10 d1 < Real.logb 10 d2 :=
    Real.logb_lt_logb (by norm_num) hd1 hlt
  linarith

theorem channelInner_scale_left {Nb : ℕ} (c : ℂ) (hu w : Fin Nb → ℂ) :
    channelInner (fun m ↦ c * hu m) w = star c * channelInner hu w := by
  rw [channelInner_def, channelInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [star_mul', mul_assoc]

theorem signalGainSq_scale_left {Nb K : ℕ} (c : ℂ) (hu : Fin Nb → ℂ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) :
    signalGainSq (fun m ↦ c * hu m) W k = ‖c‖ ^ 2 * signalGainSq hu W k := by
  rw [signalGainSq_def, signalGainSq_def, channelInner_scale_left, norm_mul, norm_star, mul_pow]

theorem interfererPower_scale_left {Nb K : ℕ} (c : ℂ) (hu : Fin Nb → ℂ)
    (W : Matrix (Fin Nb) (Fin K) ℂ) (k : Fin K) :
    interfererPower (fun m ↦ c * hu m) W k = ‖c‖ ^ 2 * interfererPower hu W k := by
  rw [interfererPower_def, interfererPower_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [channelInner_scale_left, norm_mul, norm_star, mul_pow]

theorem anJammingPower_scale_left {Nb : ℕ} (c : ℂ) (hu : Fin Nb → ℂ)
    (V : Matrix (Fin Nb) (Fin Nb) ℂ) :
    anJammingPower (fun m ↦ c * hu m) V = ‖c‖ ^ 2 * anJammingPower hu V := by
  rw [anJammingPower_def, anJammingPower_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [channelInner_scale_left, norm_mul, norm_star, mul_pow]

/-- Far-field collinear null-space AN collapse: if eavesdropper $e$'s channel vector is collinear
with legitimate user $k$'s channel vector ($\mathbf{h}_{e\mathrm{b}} = c \mathbf{h}_{k\mathrm{b}}$),
the null-space AN projection matrix $\mathbf{V}$ produces identically zero AN jamming power at
eavesdropper $e$. -/
theorem anJammingPower_eq_zero_of_collinear_channel {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (hInv : IsUnit (Hbᴴ * Hb)) (e : Fin E) (k : Fin K) (c : ℂ)
    (hcol : ∀ m : Fin Nb, He m e = c * Hb m k) :
    anJammingPower (fun m ↦ He m e) (nullSpaceANMatrix Hb) = 0 := by
  have hfun : (fun m ↦ He m e) = fun m ↦ c * Hb m k := funext hcol
  rw [hfun, anJammingPower_scale_left, anJammingPower_lue_eq_zero Hb hInv k, mul_zero]

/-- Far-field collinear zero-secrecy theorem: when eavesdropper $e$'s channel is collinear with
legitimate user $k$'s channel ($\mathbf{h}_{e\mathrm{b}} = c \mathbf{h}_{k\mathrm{b}}$) with
relative gain $\|c\| \ge 1$, the eavesdropper spectral efficiency is at least the legitimate user
spectral efficiency and the secrecy rate $S_{e,k}(\mathbf{W}, \epsilon)$ is identically zero for
every beamfocusing matrix $\mathbf{W}$, power allocation $\epsilon \in (0, 1]$, and transmit power
budget $P_{\mathrm{b}} > 0$. -/
theorem secrecyRate_eq_zero_of_collinear_channel {Nb K E : ℕ}
    (Hb : Matrix (Fin Nb) (Fin K) ℂ) (He : Matrix (Fin Nb) (Fin E) ℂ)
    (hInv : IsUnit (Hbᴴ * Hb)) (Pb sigmaSq : ℝ) (W : Matrix (Fin Nb) (Fin K) ℂ)
    (eps : ℝ) (e : Fin E) (k : Fin K) (c : ℂ)
    (hcol : ∀ m : Fin Nb, He m e = c * Hb m k) (hc : 1 ≤ ‖c‖)
    (heps : 0 < eps) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    secrecyRate Hb He (nullSpaceANMatrix Hb) Pb sigmaSq W eps e k = 0 := by
  rw [secrecyRate_def]
  apply posPart_eq_zero
  rw [secrecyRateDiff_def, lueRate_def, eveRate_def,
    spectralEfficiency_def, spectralEfficiency_def]
  have hfun : (fun m ↦ He m e) = fun m ↦ c * Hb m k := funext hcol
  have han0 : anJammingPower (fun m ↦ He m e) (nullSpaceANMatrix Hb) = 0 :=
    anJammingPower_eq_zero_of_collinear_channel Hb He hInv e k c hcol
  have hnoise_eq :
      effectiveNoiseVar true eps Pb K (fun m ↦ He m e) (nullSpaceANMatrix Hb) sigmaSq =
        effectiveNoiseVar false eps Pb K (fun m ↦ Hb m k) (nullSpaceANMatrix Hb) sigmaSq := by
    rw [effectiveNoiseVar_eve_eq, effectiveNoiseVar_lue_eq, han0, mul_zero, zero_add]
  rw [hnoise_eq, hfun, signalGainSq_scale_left, interfererPower_scale_left]
  set A1 := signalGainSq (fun m ↦ Hb m k) W k
  set B1 := interfererPower (fun m ↦ Hb m k) W k
  set sig := effectiveNoiseVar false eps Pb K (fun m ↦ Hb m k) (nullSpaceANMatrix Hb) sigmaSq
  have hA1 : 0 ≤ A1 := signalGainSq_nonneg _ _ _
  have hB1 : 0 ≤ B1 := interfererPower_nonneg _ _ _
  have hsig : 0 < sig := by
    unfold sig
    rw [effectiveNoiseVar_lue_eq]
    exact mul_pos (inv_pos.mpr (signalPowerFactor_pos heps hPb hK)) hsigma
  have hcsq : 1 ≤ ‖c‖ ^ 2 := by nlinarith
  have hden1 : 0 < B1 + sig := add_pos_of_nonneg_of_pos hB1 hsig
  have hden2 : 0 < ‖c‖ ^ 2 * B1 + sig :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hB1) hsig
  have hpos1 : 0 < 1 + A1 / (B1 + sig) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hA1 hden1.le)
  have hle : A1 / (B1 + sig) ≤ ‖c‖ ^ 2 * A1 / (‖c‖ ^ 2 * B1 + sig) := by
    rw [div_le_div_iff₀ hden1 hden2]
    have hdiff : ‖c‖ ^ 2 * A1 * (B1 + sig) - A1 * (‖c‖ ^ 2 * B1 + sig) =
        A1 * sig * (‖c‖ ^ 2 - 1) := by ring
    have hnonneg : 0 ≤ A1 * sig * (‖c‖ ^ 2 - 1) :=
      mul_nonneg (mul_nonneg hA1 hsig.le) (sub_nonneg.mpr hcsq)
    linarith
  have hlog : Real.log (1 + A1 / (B1 + sig)) ≤
      Real.log (1 + ‖c‖ ^ 2 * A1 / (‖c‖ ^ 2 * B1 + sig)) :=
    Real.log_le_log hpos1 (by linarith)
  linarith

/-- End-to-end far-field LoS zero-secrecy collapse: if LUE-$k$ and EUE-$e$ have far-field
planar-wave LoS channels `losChannelFarFieldVec` in the exact same angular direction $(\theta,
\phi)$ with $\beta_e \ge \beta_k > 0$, then their secrecy rate vanishes identically under
null-space AN precoding for every beamfocusing matrix $\mathbf{W}$ and every $\epsilon > 0$. -/
theorem secrecyRate_eq_zero_of_same_dir_farField_los {K E : ℕ} (dims : UPADims)
    (lam betaK betaE theta phi dK dE : ℝ)
    (Hb : Matrix (Fin dims.nb) (Fin K) ℂ) (He : Matrix (Fin dims.nb) (Fin E) ℂ)
    (hInv : IsUnit (Hbᴴ * Hb)) (Pb sigmaSq : ℝ) (W : Matrix (Fin dims.nb) (Fin K) ℂ)
    (eps : ℝ) (e : Fin E) (k : Fin K)
    (hHb_col : ∀ m : Fin dims.nb, Hb m k = losChannelFarFieldVec dims lam betaK theta phi dK m)
    (hHe_col : ∀ m : Fin dims.nb, He m e = losChannelFarFieldVec dims lam betaE theta phi dE m)
    (hbetaK : 0 < betaK) (hbeta_le : betaK ≤ betaE)
    (heps : 0 < eps) (hPb : 0 < Pb) (hK : 0 < K) (hsigma : 0 < sigmaSq) :
    secrecyRate Hb He (nullSpaceANMatrix Hb) Pb sigmaSq W eps e k = 0 := by
  obtain ⟨c, hcnorm, hcol⟩ :=
    losChannelFarFieldVec_collinear dims lam betaK betaE theta phi dK dE hbetaK
      (hbetaK.le.trans hbeta_le)
  have hc1 : 1 ≤ ‖c‖ := by
    rw [hcnorm, Real.one_le_sqrt, one_le_div hbetaK]
    exact hbeta_le
  refine secrecyRate_eq_zero_of_collinear_channel Hb He hInv Pb sigmaSq W eps e k c ?_ hc1
    heps hPb hK hsigma
  intro m
  rw [hHe_col m, hHb_col m, hcol m]

/-- Near-field Fresnel distance discrimination along the same direction: unlike the far-field
planar-wave phase `phaseZFarField` (which depends only on angle $\phi$), the spherical-wave
near-field phase `phaseZ` at element $\bar{n} \ne 0$ distinguishes any two distinct nonzero
distances $d_1 \ne d_2$ along the exact same elevation angle $\phi$ whenever $\sin \phi \ne 0$. -/
theorem phaseZ_ne_of_dist_ne {lam phi d1 d2 : ℝ} {nBar : ℤ}
    (hlam : lam ≠ 0) (hphi : Real.sin phi ≠ 0) (hn : nBar ≠ 0)
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hdd : d1 ≠ d2) :
    phaseZ lam phi d1 nBar ≠ phaseZ lam phi d2 nBar := by
  intro heq
  have hsub1 := phaseZ_sub_phaseZFarField lam phi d1 nBar hlam
  have hsub2 := phaseZ_sub_phaseZFarField lam phi d2 nBar hlam
  have hdiff :
      -(Real.pi * lam * (nBar : ℝ) ^ 2 / (4 * d1)) * Real.sin phi ^ 2 =
        -(Real.pi * lam * (nBar : ℝ) ^ 2 / (4 * d2)) * Real.sin phi ^ 2 := by
    linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnr : (nBar : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hn)
  have hsin : Real.sin phi ^ 2 ≠ 0 := pow_ne_zero 2 hphi
  have h4d1 : 4 * d1 ≠ 0 := mul_ne_zero (by norm_num) hd1
  have h4d2 : 4 * d2 ≠ 0 := mul_ne_zero (by norm_num) hd2
  apply hdd
  have hdiv :
      Real.pi * lam * (nBar : ℝ) ^ 2 / (4 * d1) =
        Real.pi * lam * (nBar : ℝ) ^ 2 / (4 * d2) := by
    have hcancel := mul_right_cancel₀ hsin hdiff
    linarith
  rw [div_eq_div_iff h4d1 h4d2] at hdiv
  have hnum_ne : Real.pi * lam * (nBar : ℝ) ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hpi hlam) hnr
  have h4 : 4 * d2 = 4 * d1 := mul_left_cancel₀ hnum_ne hdiv
  linarith

/-- Explicit threshold for a negative secrecy-rate derivative at full signal power ($\epsilon = 1$):
because $(1 - \epsilon) = 0$ at $\epsilon = 1$, the AN jamming power $V$ enters
`secrecyRateFirstDeriv` at $\epsilon = 1$ linearly and solely in the negative eavesdropper term, so
$\frac{\partial S_{e,k}}{\partial \epsilon}\big|_{\epsilon = 1} < 0$ whenever $V$ exceeds the
explicit noise-and-gain threshold. -/
theorem secrecyRateFirstDeriv_one_lt_zero {A1 B1 A2 B2 Vjam K Nb Pb sigmaSq : ℝ}
    (hB1 : 0 ≤ B1) (hA1 : 0 ≤ A1) (hB2 : 0 ≤ B2) (hA2 : 0 ≤ A2)
    (hK : 0 < K) (hNb : 0 < Nb) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq)
    (hV : A1 * sigmaSq * (Nb * (sigmaSq * K + B2 * Pb) * (sigmaSq * K + (A2 + B2) * Pb)) <
      A2 * (sigmaSq * Nb + Pb * Vjam) *
        ((sigmaSq * K + B1 * Pb) * (sigmaSq * K + (A1 + B1) * Pb))) :
    secrecyRateFirstDeriv A1 B1 A2 B2 Vjam K Nb Pb sigmaSq 1 < 0 := by
  rw [secrecyRateFirstDeriv_def]
  have hc : 0 < sigmaSq * K := mul_pos hsigma hK
  have hd1 : 0 < (sigmaSq * K + B1 * Pb) * (sigmaSq * K + (A1 + B1) * Pb) :=
    mul_pos (add_pos_of_pos_of_nonneg hc (mul_nonneg hB1 hPb.le))
      (add_pos_of_pos_of_nonneg hc (mul_nonneg (add_nonneg hA1 hB1) hPb.le))
  have hd2 : 0 < (sigmaSq * K * Nb + B2 * Nb * Pb * 1 + K * Pb * Vjam * (1 - 1)) *
      (sigmaSq * K * Nb + (A2 + B2) * Nb * Pb * 1 + K * Pb * Vjam * (1 - 1)) := by
    have hrew : (sigmaSq * K * Nb + B2 * Nb * Pb * 1 + K * Pb * Vjam * (1 - 1)) *
        (sigmaSq * K * Nb + (A2 + B2) * Nb * Pb * 1 + K * Pb * Vjam * (1 - 1)) =
        Nb ^ 2 * ((sigmaSq * K + B2 * Pb) * (sigmaSq * K + (A2 + B2) * Pb)) := by ring
    rw [hrew]
    exact mul_pos (sq_pos_of_pos hNb)
      (mul_pos (add_pos_of_pos_of_nonneg hc (mul_nonneg hB2 hPb.le))
        (add_pos_of_pos_of_nonneg hc (mul_nonneg (add_nonneg hA2 hB2) hPb.le)))
  have hsub_neg :
      A1 * sigmaSq /
        ((sigmaSq * K + B1 * Pb * 1) * (sigmaSq * K + (A1 + B1) * Pb * 1)) -
      A2 * Nb * (sigmaSq * Nb + Pb * Vjam) /
        ((sigmaSq * K * Nb + B2 * Nb * Pb * 1 + K * Pb * Vjam * (1 - 1)) *
         (sigmaSq * K * Nb + (A2 + B2) * Nb * Pb * 1 + K * Pb * Vjam * (1 - 1))) < 0 := by
    rw [sub_lt_zero]
    have hd1' : 0 < (sigmaSq * K + B1 * Pb * 1) * (sigmaSq * K + (A1 + B1) * Pb * 1) := by
      simpa using hd1
    rw [div_lt_div_iff₀ hd1' hd2]
    nlinarith [hNb, hV]
  exact mul_neg_of_pos_of_neg (mul_pos hK hPb) hsub_neg

/-- Strict secrecy enhancement from null-space AN injection: whenever the marginal secrecy-rate
derivative at full signal power ($\epsilon = 1$) is negative, there exists a power allocation
factor $\epsilon \in (0, 1)$ allocating positive power $(1 - \epsilon) P_{\mathrm{b}} > 0$ to
null-space AN that achieves a strictly higher secrecy rate difference than no-AN transmission
($\epsilon = 1$). -/
theorem exists_secrecyRateDiffParam_gt_one_of_deriv_neg
    {A1 B1 A2 B2 Vjam K Nb Pb sigmaSq : ℝ}
    (hA1 : 0 ≤ A1) (hB1 : 0 ≤ B1) (hA2 : 0 ≤ A2) (hB2 : 0 ≤ B2) (hV : 0 ≤ Vjam)
    (hK : 0 < K) (hNb : 0 < Nb) (hPb : 0 < Pb) (hsigma : 0 < sigmaSq)
    (hneg : secrecyRateFirstDeriv A1 B1 A2 B2 Vjam K Nb Pb sigmaSq 1 < 0) :
    ∃ eps : ℝ, IsFeasiblePowerAlloc eps ∧ eps < 1 ∧
      secrecyRateDiffParam A1 B1 A2 B2 Vjam K Nb Pb sigmaSq 1 <
        secrecyRateDiffParam A1 B1 A2 B2 Vjam K Nb Pb sigmaSq eps := by
  let f := secrecyRateDiffParam A1 B1 A2 B2 Vjam K Nb Pb sigmaSq
  have hderiv : HasDerivAt f (secrecyRateFirstDeriv A1 B1 A2 B2 Vjam K Nb Pb sigmaSq 1) 1 :=
    hasDerivAt_secrecyRateDiffParam hA1 hB1 hA2 hB2 hV hK hNb hPb hsigma zero_le_one le_rfl
  have hleft : Tendsto (slope f 1) (𝓝[<] 1)
      (𝓝 (secrecyRateFirstDeriv A1 B1 A2 B2 Vjam K Nb Pb sigmaSq 1)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hderiv).1
  have hev1 : ∀ᶠ eps in 𝓝[<] (1 : ℝ), slope f 1 eps < 0 :=
    hleft.eventually (Iio_mem_nhds hneg)
  have hev2 : ∀ᶠ eps in 𝓝[<] (1 : ℝ), eps ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨eps, hslope, hIoo⟩ := (hev1.and hev2).exists
  refine ⟨eps, ⟨hIoo.1, hIoo.2.le⟩, hIoo.2, ?_⟩
  rw [slope_def_field] at hslope
  have hsub_neg : eps - 1 < 0 := sub_neg.mpr hIoo.2
  have hdiff_pos : 0 < f eps - f 1 := by
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ (f eps - f 1) / (eps - 1) := div_nonneg_of_nonpos hle hsub_neg.le
    linarith
  linarith

/-- Single-user versus multi-user interference comparison: for any positive desired signal gain
$A_1 > 0$, positive transmit power $P_{\mathrm{b}} > 0$, and positive power allocation
$\epsilon > 0$, any positive multiuser interference $B_1 > 0$ strictly reduces the legitimate user
spectral efficiency below the interference-free single-LUE rate ($B_1 = 0$). -/
theorem lueRateParam_lt_zero_interferer {A1 B1 K Pb sigmaSq eps : ℝ}
    (hA1 : 0 < A1) (hB1 : 0 < B1) (hK : 0 < K) (hPb : 0 < Pb)
    (hsigma : 0 < sigmaSq) (heps : 0 < eps) :
    lueRateParam A1 B1 K Pb sigmaSq eps < lueRateParam A1 0 K Pb sigmaSq eps := by
  rw [lueRateParam_def, lueRateParam_def]
  simp only [zero_mul, add_zero]
  have hc : 0 < sigmaSq * K := mul_pos hsigma hK
  have hB : 0 < B1 * Pb * eps := mul_pos (mul_pos hB1 hPb) heps
  have hA : 0 < A1 * Pb * eps := mul_pos (mul_pos hA1 hPb) heps
  have hden : sigmaSq * K < sigmaSq * K + B1 * Pb * eps := lt_add_of_pos_right _ hB
  have hdiv : A1 * Pb * eps / (sigmaSq * K + B1 * Pb * eps) < A1 * Pb * eps / (sigmaSq * K) :=
    div_lt_div_of_pos_left hA hc hden
  have hpos : 0 < 1 + A1 * Pb * eps / (sigmaSq * K + B1 * Pb * eps) :=
    add_pos zero_lt_one (div_pos hA (add_pos hc hB))
  exact Real.log_lt_log hpos (by linarith)

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Odd-dimension UPA geometry with $\bar{N}_{\mathrm{b}}^x = 1, \bar{N}_{\mathrm{b}}^z = 0$
($N_{\mathrm{b}} = 3$). -/
def witnessUPADims : UPADims := ⟨1, 0⟩

/-- Concrete 3-antenna ($N_{\mathrm{b}} = 3$), 1-LUE channel matrix
$\mathbf{H}_{\mathrm{b}} = [1, 0, 0]^{\mathrm{T}}$. -/
def witnessHb3 : Matrix (Fin 3) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if (i : ℕ) = 0 then 1 else 0

/-- Concrete 3-antenna ($N_{\mathrm{b}} = 3$), 1-EUE channel matrix
$\mathbf{H}_{\mathrm{e}} = [1, 1, 0]^{\mathrm{T}}$ with both a component along the LUE channel
($A_2 = 1$) and an orthogonal null-space component ($V = 1$), satisfying $A_2 N_{\mathrm{b}} = 3 >
1 = K V$. -/
def witnessHe3 : Matrix (Fin 3) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then 1 else 0

/-- Concrete unit-norm beamfocusing matrix $\mathbf{W} = [1, 0, 0]^{\mathrm{T}}$ matched to the
LUE channel. -/
def witnessW3 : Matrix (Fin 3) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if (i : ℕ) = 0 then 1 else 0

theorem witnessHb3_conjTranspose_mul_self :
    witnessHb3ᴴ * witnessHb3 = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i; fin_cases j
  simp [witnessHb3, Matrix.mul_apply]

theorem isUnit_witnessHb3_conjTranspose_mul_self :
    IsUnit (witnessHb3ᴴ * witnessHb3) := by
  rw [witnessHb3_conjTranspose_mul_self]
  exact isUnit_one

theorem nullSpaceANMatrix_witnessHb3 :
    nullSpaceANMatrix witnessHb3 =
      Matrix.of (fun i j : Fin 3 ↦ if i = j ∧ (i : ℕ) ≠ 0 then (1 : ℂ) else 0) := by
  rw [nullSpaceANMatrix_def, witnessHb3_conjTranspose_mul_self, inv_one, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessHb3, Matrix.mul_apply]

/-- Concrete counterexample witnessing the Section II-A (`journal.tex`, line 236 vs. Eq. (6))
trace discrepancy on the 3-antenna UPA channel `witnessHb3`:
$\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V}) = 2 \ne 3 = N_{\mathrm{b}}$. -/
theorem trace_conjTranspose_mul_nullSpaceANMatrix_witnessHb3 :
    Matrix.trace ((nullSpaceANMatrix witnessHb3)ᴴ * nullSpaceANMatrix witnessHb3) = 2 ∧
    Matrix.trace ((nullSpaceANMatrix witnessHb3)ᴴ * nullSpaceANMatrix witnessHb3) ≠ (3 : ℂ) := by
  have htr := trace_conjTranspose_mul_nullSpaceANMatrix witnessHb3
    isUnit_witnessHb3_conjTranspose_mul_self
  have h2 : Matrix.trace ((nullSpaceANMatrix witnessHb3)ᴴ * nullSpaceANMatrix witnessHb3) = 2 := by
    rw [htr]; norm_num
  exact ⟨h2, by rw [h2]; norm_num⟩

theorem isFeasibleP0_witness3 : IsFeasibleP0 witnessW3 (1 / 2 : ℝ) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [isFeasibleBeamfocusing_iff, frobeniusNormSq_def]
  simp [witnessW3, Fin.sum_univ_three]

theorem signalGainSq_witness3_lue :
    signalGainSq (fun m ↦ witnessHb3 m 0) witnessW3 0 = 1 := by
  rw [signalGainSq_def, channelInner_def]
  simp [witnessHb3, witnessW3]

theorem signalGainSq_witness3_eve :
    signalGainSq (fun m ↦ witnessHe3 m 0) witnessW3 0 = 1 := by
  rw [signalGainSq_def, channelInner_def]
  simp [witnessHe3, witnessW3]

theorem anJammingPower_witness3_eve :
    anJammingPower (fun m ↦ witnessHe3 m 0) (nullSpaceANMatrix witnessHb3) = 1 := by
  rw [nullSpaceANMatrix_witnessHb3, anJammingPower_def]
  simp_rw [channelInner_def]
  simp [witnessHe3, Fin.sum_univ_three]

/-- Full joint intended-domain non-vacuity witness on an odd-dimension UPA ($N_{\mathrm{b}} = 3$,
$K = E = 1$, $P_{\mathrm{b}} = 10$, $\sigma^2 = 1$): the Gram matrix is invertible,
$\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{V}) = 2 \ne 3$, $(\mathbf{W}, 1/2)$ is jointly
feasible for $\mathcal{P}_0$, null-space AN cancels at the LUE while jamming the EUE with
$V = 1$, the Eq. (17) regime $A_2 N_{\mathrm{b}} > K V$ holds, `secrecyRate` is strictly unimodal
on $[1/10, 1]$ with a unique interior maximizer $\epsilon^\star \in (1/10, 1)$ to which golden
section search converges, and `minSecrecyRate` is strictly positive. -/
theorem witness_upa3_full_nonvacuity :
    witnessUPADims.nb = 3 ∧
    IsUnit (witnessHb3ᴴ * witnessHb3) ∧
    IsFeasibleP0 witnessW3 (1 / 2 : ℝ) ∧
    anJammingPower (fun m ↦ witnessHb3 m 0) (nullSpaceANMatrix witnessHb3) = 0 ∧
    anJammingPower (fun m ↦ witnessHe3 m 0) (nullSpaceANMatrix witnessHb3) = 1 ∧
    (∃ epsStar ∈ Set.Ioo (1 / 10 : ℝ) 1,
      Optimization.GoldenSection.IsStrictlyUnimodalOn
        (fun eps ↦ secrecyRate witnessHb3 witnessHe3 (nullSpaceANMatrix witnessHb3)
          10 1 witnessW3 eps 0 0) (1 / 10) 1 epsStar ∧
      Tendsto (fun n ↦ (gssPowerAllocIter witnessHb3 witnessHe3 (nullSpaceANMatrix witnessHb3)
        10 1 witnessW3 0 0 (1 / 10) n).leftProbe) atTop (𝓝 epsStar)) ∧
    0 < minSecrecyRate witnessHb3 witnessHe3 (nullSpaceANMatrix witnessHb3)
      10 1 witnessW3 (1 / 2) := by
  have hqL : 0 < exactStationaryQuad 1 1 1 1 3 10 1 (1 / 10) := by
    rw [exactStationaryQuad_def]; norm_num
  have hqR : exactStationaryQuad 1 1 1 1 3 10 1 1 < 0 := by
    rw [exactStationaryQuad_def]; norm_num
  have hnnL : 0 ≤ secrecyRateDiffParam 1 0 1 0 1 1 3 10 1 (1 / 10) := by
    rw [secrecyRateDiffParam_def, lueRateParam_def, eveRateParam_def, sub_nonneg]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hnnR : 0 ≤ secrecyRateDiffParam 1 0 1 0 1 1 3 10 1 1 := by
    rw [secrecyRateDiffParam_def, lueRateParam_def, eveRateParam_def, sub_nonneg]
    exact Real.log_le_log (by norm_num) (by norm_num)
  obtain ⟨epsStar, hepsStar, hunim_param⟩ :=
    exists_isStrictlyUnimodalOn_secrecyRateParam (A1 := 1) (A2 := 1) (Vjam := 1)
      (K := 1) (Nb := 3) (Pb := 10) (sigmaSq := 1) (epsMin := 1 / 10)
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_lt_one
      (by norm_num) (by norm_num) (by norm_num) hqL hqR hnnL hnnR
  have hfun_eq : ∀ eps ∈ Set.Icc (1 / 10 : ℝ) 1,
      secrecyRate witnessHb3 witnessHe3 (nullSpaceANMatrix witnessHb3) 10 1 witnessW3 eps 0 0 =
        secrecyRateParam 1 0 1 0 1 1 3 10 1 eps := by
    intro eps heps
    rw [secrecyRate_eq_secrecyRateParam witnessHb3 witnessHe3 (nullSpaceANMatrix witnessHb3)
      1 witnessW3 0 0 (by linarith [heps.1]) (by norm_num) one_ne_zero (by norm_num),
      signalGainSq_witness3_lue, signalGainSq_witness3_eve,
      interfererPower_eq_zero_of_subsingleton, interfererPower_eq_zero_of_subsingleton,
      anJammingPower_witness3_eve]
    norm_num
  have hunim : Optimization.GoldenSection.IsStrictlyUnimodalOn
      (fun eps ↦ secrecyRate witnessHb3 witnessHe3 (nullSpaceANMatrix witnessHb3)
        10 1 witnessW3 eps 0 0) (1 / 10) 1 epsStar := by
    rw [Optimization.GoldenSection.isStrictlyUnimodalOn_def] at hunim_param ⊢
    refine ⟨hunim_param.1, ?_, ?_⟩
    · intro x hx y hy hxy
      dsimp only
      rw [hfun_eq x ⟨hx.1, hx.2.trans hepsStar.2.le⟩, hfun_eq y ⟨hy.1, hy.2.trans hepsStar.2.le⟩]
      exact hunim_param.2.1 hx hy hxy
    · intro x hx y hy hxy
      dsimp only
      rw [hfun_eq x ⟨hepsStar.1.le.trans hx.1, hx.2⟩, hfun_eq y ⟨hepsStar.1.le.trans hy.1, hy.2⟩]
      exact hunim_param.2.2 hx hy hxy
  have hconv := (gssPowerAllocIter_converges_of_unimodal witnessHb3 witnessHe3
    (nullSpaceANMatrix witnessHb3) 10 1 witnessW3 0 0 (by norm_num) hunim).2
  refine ⟨by decide, isUnit_witnessHb3_conjTranspose_mul_self, isFeasibleP0_witness3,
    anJammingPower_lue_eq_zero witnessHb3 isUnit_witnessHb3_conjTranspose_mul_self 0,
    anJammingPower_witness3_eve, ⟨epsStar, hepsStar, hunim, hconv⟩, ?_⟩
  have hmin :
      minSecrecyRate witnessHb3 witnessHe3 (nullSpaceANMatrix witnessHb3) 10 1 witnessW3 (1 / 2) =
        secrecyRate witnessHb3 witnessHe3 (nullSpaceANMatrix witnessHb3) 10 1 witnessW3 (1 / 2)
          0 0 := by
    apply le_antisymm
    · exact minSecrecyRate_le witnessHb3 witnessHe3 (nullSpaceANMatrix witnessHb3) 10 1
        witnessW3 (1 / 2) 0 0
    · rw [le_minSecrecyRate_iff]
      intro e k; fin_cases e; fin_cases k; exact le_rfl
  rw [hmin, hfun_eq (1 / 2) ⟨by norm_num, by norm_num⟩, secrecyRateParam_def, posPart_pos_iff,
    secrecyRateDiffParam_def, sub_pos, lueRateParam_def, eveRateParam_def]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Concrete multi-user 3-antenna ($N_{\mathrm{b}} = 3$), 2-LUE ($K = 2$) channel matrix
$\mathbf{H}_{\mathrm{b}} = [\mathbf{e}_1, \mathbf{e}_2]$. -/
def witnessHbMulti : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Concrete multi-user 3-antenna ($N_{\mathrm{b}} = 3$), 2-EUE ($E = 2$) channel matrix with
both collinear and null-space components. -/
noncomputable def witnessHeMulti : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 / 2 : ℂ) else if (i : ℕ) = 2 then 1 else 0

/-- Concrete multi-user beamfocusing matrix $\mathbf{W} = [\mathbf{e}_1, \mathbf{e}_2]$ satisfying
$\|\mathbf{W}\|_{\mathrm{F}}^2 = 2 = K$. -/
def witnessWMulti : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

theorem witnessHbMulti_conjTranspose_mul_self :
    witnessHbMultiᴴ * witnessHbMulti = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessHbMulti, Matrix.mul_apply, Fin.sum_univ_three]

theorem isUnit_witnessHbMulti_conjTranspose_mul_self :
    IsUnit (witnessHbMultiᴴ * witnessHbMulti) := by
  rw [witnessHbMulti_conjTranspose_mul_self]
  exact isUnit_one

theorem nullSpaceANMatrix_witnessHbMulti :
    nullSpaceANMatrix witnessHbMulti =
      Matrix.of (fun i j : Fin 3 ↦ if (i : ℕ) = 2 ∧ (j : ℕ) = 2 then (1 : ℂ) else 0) := by
  rw [nullSpaceANMatrix_def, witnessHbMulti_conjTranspose_mul_self, inv_one, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessHbMulti, Matrix.mul_apply, Fin.sum_univ_two]

/-- Multi-LUE, multi-EUE intended-domain non-vacuity witness ($N_{\mathrm{b}} = 3, K = 2, E = 2$):
the Gram matrix is invertible, $(\mathbf{W}, 1/2)$ is jointly feasible for $\mathcal{P}_0$,
null-space AN vanishes at both LUEs while jamming both EUEs with $V = 1 > 0$, and the worst-case
secrecy rate `minSecrecyRate` across all 4 LUE-EUE pairs is strictly positive. -/
theorem witness_multiuser_nonvacuity :
    IsUnit (witnessHbMultiᴴ * witnessHbMulti) ∧
    IsFeasibleP0 witnessWMulti (1 / 2 : ℝ) ∧
    (∀ k : Fin 2,
      anJammingPower (fun m ↦ witnessHbMulti m k) (nullSpaceANMatrix witnessHbMulti) = 0) ∧
    (∀ e : Fin 2,
      anJammingPower (fun m ↦ witnessHeMulti m e) (nullSpaceANMatrix witnessHbMulti) = 1) ∧
    0 < minSecrecyRate witnessHbMulti witnessHeMulti (nullSpaceANMatrix witnessHbMulti)
      2 1 witnessWMulti (1 / 2) := by
  have hfeas : IsFeasibleP0 witnessWMulti (1 / 2 : ℝ) := by
    refine ⟨?_, by norm_num, by norm_num⟩
    rw [isFeasibleBeamfocusing_iff, frobeniusNormSq_def]
    simp [witnessWMulti, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have heveJam : ∀ e : Fin 2,
      anJammingPower (fun m ↦ witnessHeMulti m e) (nullSpaceANMatrix witnessHbMulti) = 1 := by
    intro e
    rw [nullSpaceANMatrix_witnessHbMulti, anJammingPower_def]
    simp_rw [channelInner_def]
    fin_cases e <;> simp [witnessHeMulti, Fin.sum_univ_three]
  refine ⟨isUnit_witnessHbMulti_conjTranspose_mul_self, hfeas,
    fun k ↦ anJammingPower_lue_eq_zero witnessHbMulti
      isUnit_witnessHbMulti_conjTranspose_mul_self k,
    heveJam, ?_⟩
  have hpos_pair : ∀ (e : Fin 2) (k : Fin 2),
      0 < secrecyRate witnessHbMulti witnessHeMulti (nullSpaceANMatrix witnessHbMulti)
        2 1 witnessWMulti (1 / 2) e k := by
    intro e k
    rw [secrecyRate_def, posPart_pos_iff, secrecyRateDiff_def, sub_pos,
      lueRate_def, eveRate_def, spectralEfficiency_def, spectralEfficiency_def,
      effectiveNoiseVar_lue_eq, effectiveNoiseVar_eve_eq, heveJam e,
      signalPowerFactor_def, anPowerFactor_def]
    have hlue_sig : signalGainSq (fun m ↦ witnessHbMulti m k) witnessWMulti k = 1 := by
      rw [signalGainSq_def, channelInner_def]
      fin_cases k <;> simp [witnessHbMulti, witnessWMulti, Fin.sum_univ_three]
    have hlue_int : interfererPower (fun m ↦ witnessHbMulti m k) witnessWMulti k = 0 := by
      rw [interfererPower_def]
      simp_rw [channelInner_def]
      fin_cases k <;> simp [witnessHbMulti, witnessWMulti, Fin.sum_univ_three, Fin.sum_univ_two]
    have heve_sig : signalGainSq (fun m ↦ witnessHeMulti m e) witnessWMulti k ≤ 1 / 4 := by
      rw [signalGainSq_def, channelInner_def]
      fin_cases e <;> fin_cases k <;>
        simp [witnessHeMulti, witnessWMulti, Fin.sum_univ_three] <;> norm_num
    have heve_int : 0 ≤ interfererPower (fun m ↦ witnessHeMulti m e) witnessWMulti k :=
      interfererPower_nonneg _ _ _
    rw [hlue_sig, hlue_int]
    apply Real.log_lt_log
    · have hden : (0 : ℝ) < interfererPower (fun m ↦ witnessHeMulti m e) witnessWMulti k +
          ((1 / 2 : ℝ) * 2 / ((2 : ℕ) : ℝ))⁻¹ * ((1 - 1 / 2) * 2 / ((3 : ℕ) : ℝ) * 1 + 1) := by
        have h1 : (0 : ℝ) < ((1 / 2 : ℝ) * 2 / ((2 : ℕ) : ℝ))⁻¹ *
            ((1 - 1 / 2) * 2 / ((3 : ℕ) : ℝ) * 1 + 1) := by
          norm_num
        linarith
      have hnum : 0 ≤ signalGainSq (fun m ↦ witnessHeMulti m e) witnessWMulti k :=
        signalGainSq_nonneg _ _ _
      linarith [div_nonneg hnum hden.le]
    · have hden : (8 / 3 : ℝ) ≤ interfererPower (fun m ↦ witnessHeMulti m e) witnessWMulti k +
          ((1 / 2 : ℝ) * 2 / ((2 : ℕ) : ℝ))⁻¹ * ((1 - 1 / 2) * 2 / ((3 : ℕ) : ℝ) * 1 + 1) := by
        have h1 : ((1 / 2 : ℝ) * 2 / ((2 : ℕ) : ℝ))⁻¹ *
            ((1 - 1 / 2) * 2 / ((3 : ℕ) : ℝ) * 1 + 1) = (8 / 3 : ℝ) := by
          norm_num
        linarith
      have hdiv :
          signalGainSq (fun m ↦ witnessHeMulti m e) witnessWMulti k /
            (interfererPower (fun m ↦ witnessHeMulti m e) witnessWMulti k +
              ((1 / 2 : ℝ) * 2 / ((2 : ℕ) : ℝ))⁻¹ *
                ((1 - 1 / 2) * 2 / ((3 : ℕ) : ℝ) * 1 + 1)) ≤
          (1 / 4 : ℝ) / (8 / 3 : ℝ) :=
        div_le_div₀ (by norm_num) heve_sig (by norm_num) hden
      have hrhs : (1 : ℝ) + 1 / (0 + ((1 / 2 : ℝ) * 2 / ((2 : ℕ) : ℝ))⁻¹ * 1) = 3 / 2 := by
        norm_num
      linarith
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin 2 × Fin 2)))
    Finset.univ_nonempty (fun p ↦ secrecyRate witnessHbMulti witnessHeMulti
      (nullSpaceANMatrix witnessHbMulti) 2 1 witnessWMulti (1 / 2) p.1 p.2)
  rw [minSecrecyRate_def, hp]
  exact hpos_pair p.1 p.2

end Papers.arxiv_2503_14100
