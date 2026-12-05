module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.HitTimeLaplace
public import Papers.arxiv_2511_11076.SeriesCriteria

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Explosion Laplace Transform Dichotomy and Dynkin–Yushkevich Systems

Formalization of the remaining preliminary lemmas in Section 5.3 (`\label{preliminaries}`) of
Pilipenko and Tkachenko (`arXiv:2511.11076`):

1. Monotonicity and convergence `lim_{n → ∞} f_i^n = f_i` (`\label{lemma convergence of f}`):
   `hitTimeLaplace_antitone_right`, `hitTimeLaplace_monotone_left`,
   `tendsto_hitTimeLaplace_explosionLaplace`.
2. Zero-one dichotomy linking `lim_{i → ∞} f_i ∈ {0, 1}`, strict positivity of `f_i`, and
   almost-sure explosion `σ_∞ < ∞` (`\label{lemma Lap. transf. mom. of exp. link}`):
   `explosionLaplace_dichotomy_pos`, `explosionLaplace_dichotomy_zero`.
3. Dynkin–Yushkevich Poisson partial sum bridge `poissonPartialSum` and finite-interval system
   uniqueness, comparison, and expected-profit formulas (`\label{lemma solution profit}`,
   `\label{corollary inequality}`, `\label{lemma D-Y}`):
   `birthDeathSystem_unique`, `birthDeathSystem_mono`, `birthDeathSystem_eq_expected_profit`.

## Main declarations

* `hitTimeLaplace_antitone_right`, `hitTimeLaplace_monotone_left`,
  `tendsto_hitTimeLaplace_explosionLaplace`.
* `explosionLaplace_nonneg`, `explosionLaplace_dichotomy_pos`, `explosionLaplace_dichotomy_zero`.
* `poissonPartialSum`, `poissonPartialSum_jumpLaplaceDefect_eq_sum_speedMeasure`,
  `birthDeathSystem_unique`, `birthDeathSystem_mono`, `birthDeathSystem_eq_expected_profit`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex` (Section 5.3,
`\label{preliminaries}`, lines 535–615):
* `\label{lemma convergence of f}`: `hitTimeLaplace_antitone_right`,
  `hitTimeLaplace_monotone_left`, `tendsto_hitTimeLaplace_explosionLaplace`.
* `\label{lemma Lap. transf. mom. of exp. link}`: `explosionLaplace_dichotomy_pos`,
  `explosionLaplace_dichotomy_zero`.
* `\label{lemma solution profit}`, `\label{corollary inequality}`, `\label{lemma D-Y}`:
  `poissonPartialSum`, `poissonPartialSum_jumpLaplaceDefect_eq_sum_speedMeasure`,
  `birthDeathSystem_unique`, `birthDeathSystem_mono`, `birthDeathSystem_eq_expected_profit`.

-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11076

/-! ### 1. Monotonicity and Convergence of `hitTimeLaplace` (`\label{lemma convergence of f}`) -/

/-- Lemma `\ref{lemma convergence of f}` (1): for a fixed initial state `i`, the sequence
`n ↦ f_i^n` is antitone on `{n | i ≤ n}`. -/
theorem hitTimeLaplace_antitone_right {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    AntitoneOn (fun n ↦ hitTimeLaplace p μPlus μMinus n i) (Ici i) := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  intro a ha b hb hab
  have hia : i ≤ a := ha
  clear ha hb; dsimp only
  rw [hitTimeLaplace_def, hitTimeLaplace_def]
  refine integral_mono_ae (integrable_ennrealExpNeg_hitTime hμ b)
    (integrable_ennrealExpNeg_hitTime hμ a) ?_
  filter_upwards [ae_canonicalCtrw_eval_zero p μPlus μMinus i,
    ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ (Measure.dirac i)] with ω h0 ⟨hnn, hpos⟩
  refine ennrealExpNeg_anti ?_
  have hle_step : chainHitStep canonicalChain a ω ≤ chainHitStep canonicalChain b ω := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hak ih =>
      exact ih.trans (chainHitStep_mono_of_ge_zero hnn (by change ω.1 0 ≤ k; omega))
  change ctrwHitTime canonicalChain canonicalTauPlus canonicalTauMinus a ω ≤
    ctrwHitTime canonicalChain canonicalTauPlus canonicalTauMinus b ω
  rw [ctrwHitTime_eq_jumpTime_chainHitStep hpos a, ctrwHitTime_eq_jumpTime_chainHitStep hpos b]
  induction hsb : chainHitStep canonicalChain b ω using WithTop.recTopCoe with
  | top => simp
  | coe mb =>
    rw [hsb] at hle_step
    induction hsa : chainHitStep canonicalChain a ω using WithTop.recTopCoe with
    | top => rw [hsa] at hle_step; exact absurd hle_step (not_le_of_gt (WithTop.coe_lt_top mb))
    | coe ma =>
      rw [hsa] at hle_step
      exact ENNReal.ofReal_le_ofReal
        ((ctrwJumpTime_strictMono (X := canonicalChain) hpos).monotone
          (WithTop.coe_le_coe.mp hle_step))

/-- Lemma `\ref{lemma convergence of f}` (2): for a fixed target state `n`, the mapping
`i ↦ f_i^n` is monotone on `{i | i ≤ n}`. -/
theorem hitTimeLaplace_monotone_left {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) (n : ℕ) :
    MonotoneOn (fun i ↦ hitTimeLaplace p μPlus μMinus n i) (Iic n) := by
  have hadj : ∀ k < n,
      hitTimeLaplace p μPlus μMinus n k ≤ hitTimeLaplace p μPlus μMinus n (k + 1) := by
    intro k; induction k with
    | zero =>
      intro hn; rw [hitTimeLaplace_zero hμ (by omega)]
      have hφ := rightWaitLaplace_pos_and_lt_one hμ 0
      nlinarith [hitTimeLaplace_nonneg (p := p) (μPlus := μPlus) (μMinus := μMinus) n 1]
    | succ m ih =>
      intro hmn; have hprev := ih (by omega)
      have hstep' : hitTimeLaplace p μPlus μMinus n (m + 1) =
          p (m + 1) * rightWaitLaplace μPlus (m + 1) *
              hitTimeLaplace p μPlus μMinus n (m + 1 + 1) +
            (1 - p (m + 1)) * leftWaitLaplace μMinus (m + 1) *
              hitTimeLaplace p μPlus μMinus n m := by
        simpa [Nat.add_sub_cancel] using hitTimeLaplace_step hp hμ (show 1 ≤ m + 1 by omega) hmn
      obtain ⟨hp0, hp1⟩ := hp.2 (m + 1) (by omega)
      have hφp := rightWaitLaplace_pos_and_lt_one hμ (m + 1)
      have hφm := leftWaitLaplace_pos_and_lt_one hμ (m + 1)
      have hnn1 := hitTimeLaplace_nonneg (p := p) (μPlus := μPlus) (μMinus := μMinus) n (m + 1 + 1)
      have hnn0 := hitTimeLaplace_nonneg (p := p) (μPlus := μPlus) (μMinus := μMinus) n m
      have hc1 : 0 < p (m + 1) * rightWaitLaplace μPlus (m + 1) := mul_pos hp0 hφp.1
      have hc2 : 0 < (1 - p (m + 1)) * leftWaitLaplace μMinus (m + 1) :=
        mul_pos (sub_pos.mpr hp1) hφm.1
      have hc_sum : p (m + 1) * rightWaitLaplace μPlus (m + 1) +
          (1 - p (m + 1)) * leftWaitLaplace μMinus (m + 1) < 1 := by nlinarith
      nlinarith
  intro a ha b hb hab
  have hbn : b ≤ n := hb; clear ha hb; dsimp only
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    have hkn : k < n := Nat.lt_of_succ_le hbn; exact (ih hkn.le).trans (hadj k hkn)

/-- Lemma `\ref{lemma convergence of f}` (3): for every initial state `i`,
`lim_{n → ∞} f_i^n = f_i`. -/
theorem tendsto_hitTimeLaplace_explosionLaplace {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    Tendsto (fun n ↦ hitTimeLaplace p μPlus μMinus n i) atTop
      (𝓝 (explosionLaplace p μPlus μMinus i)) := by
  have := hμ.1; have := hμ.2.1
  simp_rw [hitTimeLaplace_def]; rw [explosionLaplace_def]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (measurable_ennrealExpNeg.comp_aemeasurable
      (aemeasurable_canonicalCtrwHitTime hμ n)).aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (ennrealExpNeg_nonneg _)]; exact ennrealExpNeg_le_one _) ?_
  filter_upwards [ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ (Measure.dirac i)]
    with ω ⟨hnn, hpos⟩
  exact (continuous_ennrealExpNeg.tendsto _).comp (tendsto_ctrwHitTime_ctrwExplosionTime hnn hpos)

/-! ### 2. Zero-One Dichotomy (`\label{lemma Lap. transf. mom. of exp. link}`) -/

theorem explosionLaplace_nonneg {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ} (i : ℕ) :
    0 ≤ explosionLaplace p μPlus μMinus i := by
  rw [explosionLaplace_def]; exact integral_nonneg fun ω ↦ ennrealExpNeg_nonneg _

private lemma explosionLaplace_zero_eq {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) :
    explosionLaplace p μPlus μMinus 0 =
      rightWaitLaplace μPlus 0 * explosionLaplace p μPlus μMinus 1 :=
  tendsto_nhds_unique ((tendsto_hitTimeLaplace_explosionLaplace hp hμ 0).congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn; exact hitTimeLaplace_zero hμ hn))
    ((tendsto_hitTimeLaplace_explosionLaplace hp hμ 1).const_mul _)

private lemma explosionLaplace_step_eq {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) {i : ℕ} (hi : 1 ≤ i) :
    explosionLaplace p μPlus μMinus i =
      p i * rightWaitLaplace μPlus i * explosionLaplace p μPlus μMinus (i + 1) +
        (1 - p i) * leftWaitLaplace μMinus i * explosionLaplace p μPlus μMinus (i - 1) :=
  tendsto_nhds_unique ((tendsto_hitTimeLaplace_explosionLaplace hp hμ i).congr' (by
    filter_upwards [eventually_gt_atTop i] with n hn; exact hitTimeLaplace_step hp hμ hi hn))
    (((tendsto_hitTimeLaplace_explosionLaplace hp hμ (i + 1)).const_mul _).add
      ((tendsto_hitTimeLaplace_explosionLaplace hp hμ (i - 1)).const_mul _))

private lemma tridiagonal_dirichlet_eq_zero {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {N : ℕ} {w : ℕ → ℝ}
    (hw0 : w 0 = rightWaitLaplace μPlus 0 * w 1)
    (hws : ∀ {k : ℕ}, 1 ≤ k → k < N →
      w k = p k * rightWaitLaplace μPlus k * w (k + 1) +
        (1 - p k) * leftWaitLaplace μMinus k * w (k - 1))
    (hwN : w N = 0) {i : ℕ} (hiN : i ≤ N) : w i = 0 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · obtain rfl := Nat.le_zero.mp hiN; exact hwN
  · have hpos_inc : ∀ (u : ℕ → ℝ), u 0 = rightWaitLaplace μPlus 0 * u 1 →
        (∀ {k : ℕ}, 1 ≤ k → k < N → u k = p k * rightWaitLaplace μPlus k * u (k + 1) +
          (1 - p k) * leftWaitLaplace μMinus k * u (k - 1)) →
        0 < u 0 → ∀ k ≤ N, 0 < u k ∧ ∀ j < k, u j < u k := by
      intro u hu0 hus hu0_pos k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hkN
        rcases eq_or_ne k 0 with rfl | hk0
        · exact ⟨hu0_pos, fun j hj ↦ by omega⟩
        · rcases eq_or_ne k 1 with rfl | hk1
          · have hφ0 := rightWaitLaplace_pos_and_lt_one hμ 0
            exact ⟨by nlinarith, fun j hj ↦ (by omega : j = 0) ▸ (by nlinarith : u 0 < u 1)⟩
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            rw [Nat.succ_eq_add_one] at hkN ih ⊢
            have ihm := ih m (by omega) (by omega)
            have hstep := hus (show 1 ≤ m by omega) (by omega)
            obtain ⟨hp0, hp1⟩ := hp.2 m (by omega)
            have hφp := rightWaitLaplace_pos_and_lt_one hμ m
            have hφm := leftWaitLaplace_pos_and_lt_one hμ m
            have hm_prev : u (m - 1) < u m := ihm.2 (m - 1) (by omega)
            have hm_pos : 0 < u m := ihm.1
            have hum1_pos : 0 ≤ u (m - 1) := by
              rcases eq_or_ne (m - 1) 0 with h0 | hne0
              · rw [h0]; exact hu0_pos.le
              · exact (ih (m - 1) (by omega) (by omega)).1.le
            have hc1 : 0 < p m * rightWaitLaplace μPlus m := mul_pos hp0 hφp.1
            have hc2 : 0 < (1 - p m) * leftWaitLaplace μMinus m := mul_pos (sub_pos.mpr hp1) hφm.1
            have hc_sum : p m * rightWaitLaplace μPlus m +
                (1 - p m) * leftWaitLaplace μMinus m < 1 := by nlinarith
            have hlt : u m < u (m + 1) := by nlinarith
            refine ⟨hm_pos.trans hlt, fun j hj ↦ ?_⟩
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjm
            · exact hlt
            · exact (ihm.2 j hjm).trans hlt
    have hw0_eq : w 0 = 0 := by
      rcases lt_trichotomy (w 0) 0 with hlt | heq | hgt
      · linarith [(hpos_inc (fun k ↦ -w k) (by rw [hw0]; ring)
          (fun hk hkN ↦ by rw [hws hk hkN]; ring) (by linarith) N le_rfl).1]
      · exact heq
      · linarith [(hpos_inc w hw0 hws hgt N le_rfl).1]
    have hw_all : ∀ k ≤ N, w k = 0 := by
      intro k; induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hkN
        rcases eq_or_ne k 0 with rfl | hk0
        · exact hw0_eq
        · rcases eq_or_ne k 1 with rfl | hk1
          · have h01 := hw0; rw [hw0_eq] at h01
            exact (mul_eq_zero.mp h01.symm).resolve_left
              (rightWaitLaplace_pos_and_lt_one hμ 0).1.ne'
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            have hstep := hws (show 1 ≤ m by omega) (by omega)
            rw [ih m (by omega) (by omega), ih (m - 1) (by omega) (by omega)] at hstep
            have hmul0 : (p m * rightWaitLaplace μPlus m) * w (m + 1) = 0 := by linarith
            exact (mul_eq_zero.mp hmul0).resolve_left
              (mul_pos (hp.2 m (by omega)).1 (rightWaitLaplace_pos_and_lt_one hμ m).1).ne'
    exact hw_all i hiN

private lemma explosionLaplace_eq_mul_of_le {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {i N : ℕ} (hiN : i ≤ N) :
    explosionLaplace p μPlus μMinus i =
      hitTimeLaplace p μPlus μMinus N i * explosionLaplace p μPlus μMinus N := by
  rcases eq_or_ne N 0 with rfl | hN0
  · obtain rfl := Nat.le_zero.mp hiN; rw [hitTimeLaplace_self hμ 0, one_mul]
  · refine sub_eq_zero.mp (tridiagonal_dirichlet_eq_zero hp hμ
      (w := fun k ↦ explosionLaplace p μPlus μMinus k -
        hitTimeLaplace p μPlus μMinus N k * explosionLaplace p μPlus μMinus N) ?_ ?_ ?_ hiN)
    · rw [explosionLaplace_zero_eq hp hμ, hitTimeLaplace_zero hμ (by omega)]; ring
    · intro k hk hkN
      rw [explosionLaplace_step_eq hp hμ hk, hitTimeLaplace_step hp hμ hk hkN]; ring
    · rw [hitTimeLaplace_self hμ N, one_mul, sub_self]

private lemma explosionLaplace_pos_iff_forall_pos {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) :
    (∃ i, 0 < explosionLaplace p μPlus μMinus i) ↔
      ∀ i, 0 < explosionLaplace p μPlus μMinus i := by
  refine ⟨fun ⟨i₀, hi₀⟩ ↦ ?_, fun h ↦ ⟨0, h 0⟩⟩
  by_contra! hnot; obtain ⟨k₀, hk₀⟩ := hnot
  have hk₀_eq : explosionLaplace p μPlus μMinus k₀ = 0 :=
    le_antisymm hk₀ (explosionLaplace_nonneg k₀)
  have hstep_both : ∀ m : ℕ, explosionLaplace p μPlus μMinus (m + 1) = 0 →
      explosionLaplace p μPlus μMinus (m + 1 + 1) = 0 ∧
        explosionLaplace p μPlus μMinus m = 0 := by
    intro m hm1
    have hstep := explosionLaplace_step_eq hp hμ (show 1 ≤ m + 1 by omega)
    rw [hm1, Nat.add_sub_cancel] at hstep
    obtain ⟨hp0, hp1⟩ := hp.2 (m + 1) (by omega)
    have hc1 := mul_pos hp0 (rightWaitLaplace_pos_and_lt_one hμ (m + 1)).1
    have hc2 := mul_pos (sub_pos.mpr hp1) (leftWaitLaplace_pos_and_lt_one hμ (m + 1)).1
    have hnn2 := explosionLaplace_nonneg (p := p) (μPlus := μPlus) (μMinus := μMinus) (m + 1 + 1)
    have hnn0 := explosionLaplace_nonneg (p := p) (μPlus := μPlus) (μMinus := μMinus) m
    exact ⟨by nlinarith, by nlinarith⟩
  have hzero_up : ∀ d : ℕ, explosionLaplace p μPlus μMinus (k₀ + d) = 0 := by
    intro d; induction d with
    | zero => simpa using hk₀_eq
    | succ d ih =>
      rcases eq_or_ne (k₀ + d) 0 with h0 | hne0
      · have hstep := explosionLaplace_zero_eq hp hμ
        rw [h0] at ih; rw [ih] at hstep
        have h10 : explosionLaplace p μPlus μMinus 1 = 0 :=
          (mul_eq_zero.mp hstep.symm).resolve_left (rightWaitLaplace_pos_and_lt_one hμ 0).1.ne'
        have hsum : k₀ + (d + 1) = 1 := by omega
        rwa [hsum]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne0
        rw [hm] at ih; rw [show k₀ + (d + 1) = m + 1 + 1 by omega]; exact (hstep_both m ih).1
  have hzero_down : ∀ d k : ℕ, k + d = k₀ → explosionLaplace p μPlus μMinus k = 0 := by
    intro d; induction d with
    | zero =>
      intro k hk
      have hkk₀ : k = k₀ := by omega
      subst hkk₀; exact hk₀_eq
    | succ d ih => intro k hk; exact (hstep_both k (ih (k + 1) (by omega))).2
  rcases le_total i₀ k₀ with hle | hge
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle; linarith [hzero_down d i₀ hd.symm]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge; linarith [hzero_up d]

private lemma measurableSet_explosionTime_lt_top :
    MeasurableSet {ω : CanonicalCtrwSpace |
      liminf (fun n ↦ canonicalCtrwHitTimeMeas n ω) atTop < ⊤} :=
  measurableSet_lt (Measurable.liminf measurable_canonicalCtrwHitTimeMeas) measurable_const

private lemma ae_explosionTime_eq_liminf_hitTimeMeas {ν₀ : Measure ℕ} [IsProbabilityMeasure ν₀]
    (p : ℕ → ℝ) {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) :
    ∀ᵐ ω ∂canonicalCtrwMeasure ν₀ p μPlus μMinus,
      canonicalCtrwExplosionTime ω = liminf (fun n ↦ canonicalCtrwHitTimeMeas n ω) atTop := by
  filter_upwards [ae_all_iff.mpr (ae_canonicalCtrwHitTime_eq_meas_of_wait (ν₀ := ν₀) (p := p) hμ)]
    with ω hω
  exact liminf_congr (Filter.Eventually.of_forall hω)

private lemma measure_explosionTime_lt_top_eq (ν₀ : Measure ℕ) [IsProbabilityMeasure ν₀]
    (p : ℕ → ℝ) {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) :
    (canonicalCtrwMeasure ν₀ p μPlus μMinus) {ω | canonicalCtrwExplosionTime ω < ⊤} =
      (canonicalCtrwMeasure ν₀ p μPlus μMinus)
        {ω | liminf (fun n ↦ canonicalCtrwHitTimeMeas n ω) atTop < ⊤} :=
  measure_congr ((ae_explosionTime_eq_liminf_hitTimeMeas p hμ).mono
    fun ω hω ↦ by simp [hω])

private lemma explosionProb_dirac_eq_one_of_tendsto_one {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    (htend : Tendsto (explosionLaplace p μPlus μMinus) atTop (𝓝 1)) (i : ℕ) :
    (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus)
      {ω | canonicalCtrwExplosionTime ω < ⊤} = 1 := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  let E : Set CanonicalCtrwSpace :=
    {ω | liminf (fun n ↦ canonicalCtrwHitTimeMeas n ω) atTop < ⊤}
  have hE_meas : MeasurableSet E := measurableSet_explosionTime_lt_top
  let H : CanonicalCtrwSpace → ℝ := E.indicator 1
  have hH_meas : Measurable H := measurable_const.indicator hE_meas
  have hH_bdd : ∀ ω, |H ω| ≤ 1 := fun ω ↦ by dsimp only [H, Set.indicator]; split_ifs <;> norm_num
  let g : ℕ → ℝ := fun k ↦ ∫ ω, H ω ∂(canonicalCtrwMeasure (Measure.dirac k) p μPlus μMinus)
  have hg_eq_prob : ∀ k : ℕ,
      g k = (canonicalCtrwMeasure (Measure.dirac k) p μPlus μMinus).real
        {ω | canonicalCtrwExplosionTime ω < ⊤} := fun k ↦ by
    dsimp only [g, H]
    rw [integral_indicator_one hE_meas, Measure.real_def]
    dsimp only [E]
    rw [← measure_explosionTime_lt_top_eq (Measure.dirac k) p hμ, ← Measure.real_def]
  have hae_step : ∀ k : ℕ,
      ∀ᵐ ω ∂canonicalCtrwMeasure (Measure.dirac k) p μPlus μMinus,
        H ω = H (shiftOneCtrw ω) := fun k ↦ by
    filter_upwards [ae_canonicalCtrw_tau_pos (ν₀ := Measure.dirac k) (p := p) hμ,
      ae_explosionTime_eq_liminf_hitTimeMeas (ν₀ := Measure.dirac k) p hμ]
      with ω hpos h1
    have h2' : canonicalCtrwExplosionTime (shiftOneCtrw ω) =
        liminf (fun n ↦ canonicalCtrwHitTimeMeas n (shiftOneCtrw ω)) atTop :=
      liminf_congr (Filter.Eventually.of_forall fun n ↦
        canonicalCtrwHitTime_eq_meas_of_pos fun j m ↦ by
          simpa only [canonicalTauPlus_def, canonicalTauMinus_def, shiftOneCtrw_def] using
            hpos j (m + 1))
    have hiff : canonicalCtrwExplosionTime ω < ⊤ ↔
        canonicalCtrwExplosionTime (shiftOneCtrw ω) < ⊤ := by
      rw [canonicalExplosionTime_eq_step_add_shift hpos, ENNReal.add_lt_top]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ENNReal.ofReal_lt_top, h⟩⟩
    simp only [H, E, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ← h1, ← h2', hiff]
  have hg0 : g 0 = g 1 := by
    dsimp only [g]; rw [integral_congr_ae (hae_step 0)]
    simpa [integral_birthDeathKernel_zero] using integral_step_mul_shiftOneCtrw (p := p) hμ 0
      (w := fun _ _ _ ↦ (1 : ℝ)) measurable_const zero_le_one (fun _ _ _ ↦ by norm_num)
      hH_meas hH_bdd
  have hg_step : ∀ k ≥ 1, g k = p k * g (k + 1) + (1 - p k) * g (k - 1) := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]; obtain ⟨hp0, hp1⟩ := hp.2 (m + 1) hk
    dsimp only [g]; rw [integral_congr_ae (hae_step (m + 1))]
    simpa [integral_birthDeathKernel_succ_of_nonneg_of_le_one hp0.le hp1.le] using
      integral_step_mul_shiftOneCtrw (p := p) hμ (m + 1)
        (w := fun _ _ _ ↦ (1 : ℝ)) measurable_const zero_le_one (fun _ _ _ ↦ by norm_num)
        hH_meas hH_bdd
  have hg_const : ∀ k : ℕ, g k = g 0 := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · rfl
      · rcases eq_or_ne k 1 with rfl | hk1
        · exact hg0.symm
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hs := hg_step m (by omega)
          rw [ih m (by omega), ih (m - 1) (by omega)] at hs
          exact mul_left_cancel₀ (hp.2 m (by omega)).1.ne' (by linarith)
  have hf_le_g : ∀ k : ℕ, explosionLaplace p μPlus μMinus k ≤ g k := fun k ↦ by
    rw [explosionLaplace_def]; dsimp only [g]
    refine integral_mono_ae (integrable_ennrealExpNeg_explosionTime hμ)
      (Integrable.of_bound hH_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hH_bdd ω)) ?_
    filter_upwards [ae_explosionTime_eq_liminf_hitTimeMeas (ν₀ := Measure.dirac k) p hμ]
      with ω hω
    simp only [H, E, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ← hω]
    split_ifs with hlt
    · exact ennrealExpNeg_le_one _
    · rw [top_le_iff.mp (not_lt.mp hlt), ennrealExpNeg_top]
  have hg_le_one : ∀ k : ℕ, g k ≤ 1 := fun k ↦ by
    rw [hg_eq_prob k, Measure.real]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hg0_one : g 0 = 1 := tendsto_nhds_unique tendsto_const_nhds
    ((tendsto_of_tendsto_of_tendsto_of_le_of_le htend tendsto_const_nhds hf_le_g hg_le_one).congr
      hg_const)
  have hgi_one : (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus).real
      {ω | canonicalCtrwExplosionTime ω < ⊤} = 1 := by
    rw [← hg_eq_prob i, hg_const i, hg0_one]
  rwa [Measure.real, ENNReal.toReal_eq_one_iff] at hgi_one

private lemma measure_dirac_explosion_lt_top_eq_zero_of_laplace_zero
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {k : ℕ} (hk : explosionLaplace p μPlus μMinus k = 0) :
    (canonicalCtrwMeasure (Measure.dirac k) p μPlus μMinus)
      {ω | canonicalCtrwExplosionTime ω < ⊤} = 0 := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  rw [explosionLaplace_def, integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ ennrealExpNeg_nonneg _)
    (integrable_ennrealExpNeg_explosionTime hμ)] at hk
  refine measure_mono_null (t := {ω | ennrealExpNeg (canonicalCtrwExplosionTime ω) ≠ 0}) ?_ ?_
  · intro ω (hlt : canonicalCtrwExplosionTime ω < ⊤)
    simp only [Set.mem_ofPred_eq, ne_eq, ennrealExpNeg_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne]
    exact (Real.exp_pos _).ne'
  · exact ae_iff.mp hk

/-- Lemma `\ref{lemma Lap. transf. mom. of exp. link}` (part a): positive explosion Laplace
transform, convergence `lim_{i → ∞} f_i = 1`, and almost-sure explosion are equivalent. -/
theorem explosionLaplace_dichotomy_pos {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    (P₀ : Measure ℕ) [IsProbabilityMeasure P₀] :
    (Tendsto (explosionLaplace p μPlus μMinus) atTop (𝓝 1) ↔
        ∃ i, 0 < explosionLaplace p μPlus μMinus i) ∧
      ((∃ i, 0 < explosionLaplace p μPlus μMinus i) ↔
        ∀ i, 0 < explosionLaplace p μPlus μMinus i) ∧
      ((∀ i, 0 < explosionLaplace p μPlus μMinus i) ↔
        (canonicalCtrwMeasure P₀ p μPlus μMinus)
          {ω | canonicalCtrwExplosionTime ω < ⊤} = 1) := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  have h12 : Tendsto (explosionLaplace p μPlus μMinus) atTop (𝓝 1) ↔
      ∃ i, 0 < explosionLaplace p μPlus μMinus i := by
    refine ⟨fun htend ↦ ?_, fun ⟨i₀, hi₀⟩ ↦ ?_⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.mp
        (htend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      exact ⟨N, by linarith [hN N le_rfl]⟩
    · have hquot : ∀ᶠ N in atTop,
          explosionLaplace p μPlus μMinus N =
            explosionLaplace p μPlus μMinus i₀ / hitTimeLaplace p μPlus μMinus N i₀ := by
        filter_upwards [eventually_ge_atTop i₀] with N hN
        have hfac := explosionLaplace_eq_mul_of_le hp hμ hN
        have hpos_fN : 0 < hitTimeLaplace p μPlus μMinus N i₀ := by
          by_contra! hle
          have h0 : hitTimeLaplace p μPlus μMinus N i₀ = 0 :=
            le_antisymm hle (hitTimeLaplace_nonneg N i₀)
          rw [h0, zero_mul] at hfac; linarith
        exact eq_div_of_mul_eq hpos_fN.ne' (by linarith)
      refine Tendsto.congr' (EventuallyEq.symm hquot) ?_
      have hdiv := (tendsto_const_nhds (x := explosionLaplace p μPlus μMinus i₀)).div
        (tendsto_hitTimeLaplace_explosionLaplace hp hμ i₀) hi₀.ne'
      rwa [div_self hi₀.ne'] at hdiv
  have h23 := explosionLaplace_pos_iff_forall_pos hp hμ
  let E : Set CanonicalCtrwSpace :=
    {ω | liminf (fun n ↦ canonicalCtrwHitTimeMeas n ω) atTop < ⊤}
  have hE_meas : MeasurableSet E := measurableSet_explosionTime_lt_top
  have h34 : (∀ i, 0 < explosionLaplace p μPlus μMinus i) ↔
      (canonicalCtrwMeasure P₀ p μPlus μMinus) {ω | canonicalCtrwExplosionTime ω < ⊤} = 1 := by
    rw [measure_explosionTime_lt_top_eq P₀ p hμ,
      canonicalCtrwMeasure_apply_eq_lintegral P₀ p hμ hE_meas]
    refine ⟨fun hall ↦ ?_, fun hP₀ ↦ ?_⟩
    · have htend := h12.mpr (h23.mpr hall)
      have h1 : ∀ i : ℕ, canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus E = 1 := fun i ↦ by
        rw [← measure_explosionTime_lt_top_eq (Measure.dirac i) p hμ]
        exact explosionProb_dirac_eq_one_of_tendsto_one hp hμ htend i
      simp_rw [h1]; simp
    · by_contra! hnot
      have hnot_ex : ¬ ∃ i, 0 < explosionLaplace p μPlus μMinus i := fun h ↦ by
        obtain ⟨k, hk⟩ := hnot; linarith [h23.mp h k]
      have hall_zero : ∀ i, explosionLaplace p μPlus μMinus i = 0 := fun i ↦
        le_antisymm (by by_contra! hpos; exact hnot_ex ⟨i, hpos⟩) (explosionLaplace_nonneg i)
      have h0 : ∀ i : ℕ, canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus E = 0 := fun i ↦ by
        rw [← measure_explosionTime_lt_top_eq (Measure.dirac i) p hμ]
        exact measure_dirac_explosion_lt_top_eq_zero_of_laplace_zero hμ (hall_zero i)
      simp_rw [h0] at hP₀; simp at hP₀
  exact ⟨h12, h23, h34⟩

/-- Lemma `\ref{lemma Lap. transf. mom. of exp. link}` (part b): vanishing explosion Laplace
transform, convergence `lim_{i → ∞} f_i = 0`, and almost-sure non-explosion are equivalent. -/
theorem explosionLaplace_dichotomy_zero {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    (P₀ : Measure ℕ) [IsProbabilityMeasure P₀] :
    (Tendsto (explosionLaplace p μPlus μMinus) atTop (𝓝 0) ↔
        ∃ i, explosionLaplace p μPlus μMinus i = 0) ∧
      ((∃ i, explosionLaplace p μPlus μMinus i = 0) ↔
        ∀ i, explosionLaplace p μPlus μMinus i = 0) ∧
      ((∀ i, explosionLaplace p μPlus μMinus i = 0) ↔
        (canonicalCtrwMeasure P₀ p μPlus μMinus)
          {ω | canonicalCtrwExplosionTime ω = ⊤} = 1) := by
  have := hμ.1; have := hμ.2.1
  obtain ⟨hpos12, hpos23, _⟩ := explosionLaplace_dichotomy_pos hp hμ P₀
  have hzero_iff : ∀ i, explosionLaplace p μPlus μMinus i = 0 ↔
      ¬ 0 < explosionLaplace p μPlus μMinus i := fun i ↦
    ⟨fun h ↦ by linarith, fun h ↦ le_antisymm (not_lt.mp h) (explosionLaplace_nonneg i)⟩
  have h23 : (∃ i, explosionLaplace p μPlus μMinus i = 0) ↔
      ∀ i, explosionLaplace p μPlus μMinus i = 0 := by
    simp only [hzero_iff, ← not_forall, ← not_exists]; exact hpos23.not.symm
  have h12 : Tendsto (explosionLaplace p μPlus μMinus) atTop (𝓝 0) ↔
      ∃ i, explosionLaplace p μPlus μMinus i = 0 := by
    refine ⟨fun htend ↦ ?_, fun hex ↦ ?_⟩
    · by_contra! hnot
      have hall_pos : ∀ i, 0 < explosionLaplace p μPlus μMinus i :=
        fun i ↦ lt_of_le_of_ne (explosionLaplace_nonneg i) (Ne.symm (hnot i))
      exact zero_ne_one (tendsto_nhds_unique htend (hpos12.mpr (hpos23.mpr hall_pos)))
    · rw [show explosionLaplace p μPlus μMinus = fun _ ↦ 0 from funext (h23.mp hex)]
      exact tendsto_const_nhds
  let E : Set CanonicalCtrwSpace :=
    {ω | liminf (fun n ↦ canonicalCtrwHitTimeMeas n ω) atTop < ⊤}
  have hE_meas : MeasurableSet E := measurableSet_explosionTime_lt_top
  have hcongr_top : (canonicalCtrwMeasure P₀ p μPlus μMinus)
      {ω | canonicalCtrwExplosionTime ω = ⊤} =
      (canonicalCtrwMeasure P₀ p μPlus μMinus) Eᶜ :=
    measure_congr ((ae_explosionTime_eq_liminf_hitTimeMeas (ν₀ := P₀) p hμ).mono
      fun ω hω ↦ by simp [E, hω, not_lt, top_le_iff])
  have h34 : (∀ i, explosionLaplace p μPlus μMinus i = 0) ↔
      (canonicalCtrwMeasure P₀ p μPlus μMinus) {ω | canonicalCtrwExplosionTime ω = ⊤} = 1 := by
    rw [hcongr_top, prob_compl_eq_one_iff hE_meas,
      canonicalCtrwMeasure_apply_eq_lintegral P₀ p hμ hE_meas]
    refine ⟨fun hall ↦ ?_, fun hzero ↦ ?_⟩
    · have h0 : ∀ i : ℕ, canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus E = 0 := fun i ↦ by
        rw [← measure_explosionTime_lt_top_eq (Measure.dirac i) p hμ]
        exact measure_dirac_explosion_lt_top_eq_zero_of_laplace_zero hμ (hall i)
      simp_rw [h0]; simp
    · by_contra! hnot; obtain ⟨k₀, hk₀⟩ := hnot
      have htend1 := hpos12.mpr
        ⟨k₀, lt_of_le_of_ne (explosionLaplace_nonneg k₀) (Ne.symm hk₀)⟩
      have h1 : ∀ i : ℕ, canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus E = 1 := fun i ↦ by
        rw [← measure_explosionTime_lt_top_eq (Measure.dirac i) p hμ]
        exact explosionProb_dirac_eq_one_of_tendsto_one hp hμ htend1 i
      simp_rw [h1] at hzero; simp at hzero
  exact ⟨h12, h23, h34⟩

/-! ### 3. Dynkin–Yushkevich Poisson Sums and Finite-Interval Systems -/

/-- Dynkin–Yushkevich cumulative Poisson sum `S_j(A)` from Lemma `\ref{lemma D-Y}`:
`S_j(A) = ∑_{k=0}^{j-1} ∑_{i=0}^k A_i (q_{i+1} ⋯ q_k) / (p_i ⋯ p_k)`. -/
noncomputable def poissonPartialSum (p A : ℕ → ℝ) (j : ℕ) : ℝ :=
  birthDeathPoissonSum p A j

/-- Definitional expansion of `poissonPartialSum`. -/
theorem poissonPartialSum_def (p A : ℕ → ℝ) (j : ℕ) :
    poissonPartialSum p A j = birthDeathPoissonSum p A j := (rfl)

@[simp] theorem poissonPartialSum_zero (p A : ℕ → ℝ) : poissonPartialSum p A 0 = 0 :=
  birthDeathPoissonSum_zero p A

theorem poissonPartialSum_succ (p A : ℕ → ℝ) (j : ℕ) :
    poissonPartialSum p A (j + 1) = poissonPartialSum p A j +
      ∑ i ∈ Finset.range (j + 1),
        A i * ((∏ m ∈ Finset.Icc (i + 1) j, (1 - p m)) / (∏ m ∈ Finset.Icc i j, p m)) :=
  birthDeathPoissonSum_succ p A j

/-- Bridge between the Dynkin–Yushkevich Poisson partial sum `S_j(Φ)` and the speed measure /
scale step series `∑_{k < j} (∑_{i ≤ k} ν_i) δ_k`. -/
theorem poissonPartialSum_jumpLaplaceDefect_eq_sum_speedMeasure {p : ℕ → ℝ}
    (hp : BirthDeathRatesValid p) (μPlus μMinus : ℕ → Measure ℝ) (j : ℕ) :
    poissonPartialSum p (jumpLaplaceDefect p μPlus μMinus) j =
      ∑ k ∈ Finset.range j,
        (∑ i ∈ Finset.range (k + 1), speedMeasure p μPlus μMinus i) * scaleStep p k := by
  rw [poissonPartialSum_def, birthDeathPoissonSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [speedMeasure_def, scaleStep_def, birthDeathScaleStep_def, Finset.prod_div_distrib]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [Nat.zero_sub, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty,
      zero_add, div_one]
    have hIcc0 : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc0, Finset.prod_insert (by simp), hp.1, one_mul]; ring
  · have hq_split : (∏ m ∈ Finset.Icc 1 k, (1 - p m)) =
        (∏ m ∈ Finset.Icc 1 i, (1 - p m)) * (∏ m ∈ Finset.Icc (i + 1) k, (1 - p m)) := by
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
        simp only [Finset.mem_Icc] at hm1 hm2; omega)]
      congr 1; ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hp_split : (∏ m ∈ Finset.Icc 1 k, p m) =
        (∏ m ∈ Finset.Icc 1 (i - 1), p m) * (∏ m ∈ Finset.Icc i k, p m) := by
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
        simp only [Finset.mem_Icc] at hm1 hm2; omega)]
      congr 1; ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hq_ne : (∏ m ∈ Finset.Icc 1 i, (1 - p m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ sub_ne_zero.mpr (hp.2 m (Finset.mem_Icc.mp hm).1).2.ne'
    have hp_ne : (∏ m ∈ Finset.Icc i k, p m) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm ↦
      (hp.2 m (by have := (Finset.mem_Icc.mp hm).1; omega)).1.ne'
    have hpi_ne : (∏ m ∈ Finset.Icc 1 (i - 1), p m) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ (hp.2 m (Finset.mem_Icc.mp hm).1).1.ne'
    rw [hq_split, hp_split]; field_simp [hq_ne, hp_ne, hpi_ne]

/-- Lemmas `\ref{lemma solution profit}` and `\ref{lemma D-Y}` (uniqueness and explicit formula):
any solution `y` to the finite-interval Dirichlet–Poisson system `\eqref{eqn: system for y}` on
`{0, …, n}` equals `S_n(A) - S_j(A)`. -/
theorem birthDeathSystem_unique {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    (A : ℕ → ℝ) (n : ℕ) {y : ℕ → ℝ}
    (hy0 : y 0 = A 0 + y 1)
    (hy : ∀ i, 1 ≤ i → i < n → y i = A i + p i * y (i + 1) + (1 - p i) * y (i - 1))
    (hyn : y n = 0) {j : ℕ} (hjn : j ≤ n) :
    y j = poissonPartialSum p A n - poissonPartialSum p A j :=
  eq_birthDeathPoissonSum_sub hp.1 hp.2 A n hy0 hy hyn hjn

/-- Lemma `\ref{corollary inequality}`: comparison principle for solutions to the finite-interval
Dirichlet–Poisson system `\eqref{eqn: system for y}` when `A₁ i ≤ A₂ i` for `i < n`. -/
theorem birthDeathSystem_mono {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {A₁ A₂ : ℕ → ℝ} (n : ℕ) {y₁ y₂ : ℕ → ℝ}
    (hy₁0 : y₁ 0 = A₁ 0 + y₁ 1)
    (hy₁ : ∀ i, 1 ≤ i → i < n → y₁ i = A₁ i + p i * y₁ (i + 1) + (1 - p i) * y₁ (i - 1))
    (hy₁n : y₁ n = 0) (hy₂0 : y₂ 0 = A₂ 0 + y₂ 1)
    (hy₂ : ∀ i, 1 ≤ i → i < n → y₂ i = A₂ i + p i * y₂ (i + 1) + (1 - p i) * y₂ (i - 1))
    (hy₂n : y₂ n = 0) (hA : ∀ i < n, A₁ i ≤ A₂ i) {j : ℕ} (hjn : j ≤ n) :
    y₁ j ≤ y₂ j := by
  rw [birthDeathSystem_unique hp A₁ n hy₁0 hy₁ hy₁n hjn,
    birthDeathSystem_unique hp A₂ n hy₂0 hy₂ hy₂n hjn]
  exact birthDeathPoissonSum_sub_mono hp.1 hp.2 n hA hjn

/-- Lemma `\ref{lemma solution profit}`: probabilistic representation of the solution to
`\eqref{eqn: system for y}` as the expected cumulative reward `mathsf{E}_i ∑_{k < ϰ_n} A_{X_k}`
prior to hitting `{n}`. -/
theorem birthDeathSystem_eq_expected_profit {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {A : ℕ → ℝ} (hA : 0 ≤ A) (n : ℕ) {y : ℕ → ℝ}
    (hy0 : y 0 = A 0 + y 1)
    (hy : ∀ i, 1 ≤ i → i < n → y i = A i + p i * y (i + 1) + (1 - p i) * y (i - 1))
    (hyn : y n = 0) {i : ℕ} (hin : i ≤ n) :
    y i = ∫ ω, (∑ k ∈ Finset.range ((hittingAfter (fun m w ↦ w m) {n} 0 ω).untopD 0), A (ω k))
      ∂(markovChainLaw (Measure.dirac i) (birthDeathKernel p)) := by
  rw [birthDeathSystem_unique hp A n hy0 hy hyn hin]
  exact birthDeathPoissonSum_sub_eq_integral hp.1 hp.2 hA hin

end Papers.arxiv_2511_11076
