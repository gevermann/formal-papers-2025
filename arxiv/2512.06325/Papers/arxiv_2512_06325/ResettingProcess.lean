module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. V. Logachov, O. M. Logachova, A. A. Yambartsev, K. A. Zaykov, "Limit theorems for the Wiener
process with resetting", arXiv:2512.06325 (v1), https://arxiv.org/abs/2512.06325. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2512.06325/README.md. -/

public import Mathlib.Analysis.BoundedVariation
public import Papers.arxiv_2512_06325.PoissonMogulskii

/-!
# Wiener Process with Poisson Resetting and Exponential Tightness in $L^p([0, 1])$

This module formalizes the Wiener process with Poisson resetting at the origin (`wr1.tex` Section 2,
lines 263–290) and proves its exponential tightness in $L^p([0, 1])$ for $1 \le p < \infty$ and in
particular in $L^1([0, 1])$ (`wr1.tex` Section 3.1.1, lines 454–529):

1. **Jump times and last reset time**: `poissonJumpTime ν k ω` ($t_k$) and
   `lastResetTime ν t ω` ($t_{\nu(t)}$), with pathwise characterization
   `lastResetTime ν t ω ≤ a ↔ ν t ω ≤ ν a ω`, measurability, monotonicity, right-continuity,
   almost-sure simplicity of jumps for `IsPoissonProcess`, and the recursive jump-sum identity
   $\xi(t) = w(t) - \sum_{k=1}^{\nu(t)} \xi(t_k-)$ (`wr1.tex` line 267 and `\eqref{16-05-25-1-1}`).
2. **Rescaled resetting trajectories**: `resetTransformCadlag`, `rescaledLastResetTime`,
   `rescaledWienerResetting` ($\xi_n(t) = n^{-1}\xi(nt) = w_n(t) - w_n(t_{\nu(nt)} / n)$ in
   `CadlagUnitInterval`, `\eqref{16-05-25-1-2}`), `rescaledWienerResettingLp`, and
   `rescaledWienerResettingLpOne`, together with cylindrical and Borel measurability.
3. **Bounded-variation compactness (`Logachov et al. Lemma A.1`) and exponential tightness**:
   total-variation compactness of `closure (boundedVariationCadlagSet p M)` in $L^p([0, 1])$
   ($1 \le p < \infty$), the pathwise contraction and variation bounds `\eqref{05.05.1}`,
   `\eqref{28.04.7}`, `\eqref{03.05.1}`, `\eqref{30.04.11}`, and full exponential tightness
   `isExponentiallyTight_rescaledWienerResetting_lp` /
   `isExponentiallyTight_rescaledWienerResetting_lpOne`.

## Main declarations

- `Papers.«arxiv-2512.06325».poissonJumpTime`, `Papers.«arxiv-2512.06325».lastResetTime`,
  `Papers.«arxiv-2512.06325».lastResetTime_le_iff`,
  `Papers.«arxiv-2512.06325».ae_unitJumps_of_isPoissonProcess`.
- `Papers.«arxiv-2512.06325».wienerResetting`,
  `Papers.«arxiv-2512.06325».ae_wienerResetting_eq_sub_sum_leftLim`,
  `Papers.«arxiv-2512.06325».rescaledWienerResetting`,
  `Papers.«arxiv-2512.06325».rescaledWienerResettingLp`,
  `Papers.«arxiv-2512.06325».rescaledWienerResettingLpOne`.
- `Papers.«arxiv-2512.06325».boundedVariationCadlagSet`,
  `Papers.«arxiv-2512.06325».isCompact_closure_boundedVariationCadlagSet`,
  `Papers.«arxiv-2512.06325».limsup_compl_cthickening_boundedVariation_le`,
  `Papers.«arxiv-2512.06325».isExponentiallyTight_rescaledWienerResetting_lp`,
  `Papers.«arxiv-2512.06325».isExponentiallyTight_rescaledWienerResetting_lpOne`.

## Source correspondence

- `wr1.tex` (`arXiv:2512.06325v1`):
  - Section 2 (`\label{dmr}`, lines 263–290, `\eqref{16-05-25-1-1}`, `\eqref{16-05-25-1-2}`):
    `poissonJumpTime`, `lastResetTime`, `wienerResetting`,
    `ae_wienerResetting_eq_sub_sum_leftLim`, `rescaledWienerResetting`,
    `rescaledWienerResettingLpOne`.
  - Section 3.1.1 (`Exponential tightness`, lines 454–529, `\eqref{05.05.1}`, `\eqref{28.04.7}`,
    `\eqref{03.05.1}`, `\eqref{30.04.11}`): `boundedVariationCadlagSet`,
    `isCompact_closure_boundedVariationCadlagSet`,
    `limsup_compl_cthickening_boundedVariation_le`,
    `isExponentiallyTight_rescaledWienerResetting_lpOne`,
    `isExponentiallyTight_rescaledWienerResetting_lp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_06325

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

/-! ### Jump Times $t_k$ and Last Reset Time $t_{\nu(t)}$ -/

/-- The $k$-th jump time $t_k(\omega) = \inf\{s \ge 0 : \nu(s)(\omega) \ge k\}$ of a counting
process $\nu$, with $t_0(\omega) = 0$ (`wr1.tex` line 269). -/
@[expose] noncomputable def poissonJumpTime {Ω : Type*} (ν : ℝ≥0 → Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ≥0 :=
  sInf {s : ℝ≥0 | k ≤ ν s ω}

/-- The last reset time $t_{\nu(t)}(\omega) = \inf\{s \ge 0 : \nu(s)(\omega) \ge \nu(t)(\omega)\}$
prior to or at time $t$ (`wr1.tex` equation `\eqref{16-05-25-1-1}`). -/
@[expose] noncomputable def lastResetTime {Ω : Type*} (ν : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  poissonJumpTime ν (ν t ω) ω

@[simp]
theorem poissonJumpTime_zero {Ω : Type*} (ν : ℝ≥0 → Ω → ℕ) (ω : Ω) :
    poissonJumpTime ν 0 ω = 0 :=
  le_antisymm (csInf_le ⟨0, fun _ _ ↦ zero_le⟩ (Nat.zero_le (ν 0 ω))) zero_le

private lemma exists_nhdsGT_eq_of_isRightContinuous {ν_path : ℝ≥0 → ℕ}
    (hrc : IsRightContinuous ν_path) (a : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ≥0, a < s → dist s a < ε → ν_path s = ν_path a := by
  have hreal : Tendsto (fun s : ℝ≥0 ↦ (ν_path s : ℝ)) (𝓝[>] a) (𝓝 (ν_path a : ℝ)) :=
    (continuous_algebraMap ℕ ℝ |>.tendsto _).comp (hrc a)
  obtain ⟨ε, hε, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hreal (1 / 2) (by norm_num)
  refine ⟨ε, hε, fun s has hds ↦ ?_⟩
  have hlt := hball has hds
  rw [Real.dist_eq] at hlt
  by_contra hne
  rcases lt_trichotomy (ν_path s) (ν_path a) with h1 | h2 | h3
  · have hstep : (ν_path s : ℝ) + 1 ≤ (ν_path a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h1
    linarith [abs_lt.mp hlt]
  · exact hne h2
  · have hstep : (ν_path a : ℝ) + 1 ≤ (ν_path s : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h3
    linarith [abs_lt.mp hlt]

/-- Pathwise Galois equivalence for `poissonJumpTime` on any nondecreasing right-continuous path
reaching level `k`: `t_k(ω) ≤ a ↔ k ≤ ν(a)(ω)`. -/
theorem poissonJumpTime_le_iff {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hmono : Monotone (fun s : ℝ≥0 ↦ ν s ω)) (hrc : IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    {k : ℕ} (hne : ∃ s₀ : ℝ≥0, k ≤ ν s₀ ω) (a : ℝ≥0) :
    poissonJumpTime ν k ω ≤ a ↔ k ≤ ν a ω := by
  refine ⟨fun hle ↦ ?_, fun ha ↦ csInf_le ⟨0, fun _ _ ↦ zero_le⟩ ha⟩
  by_contra hnot
  have hlt : ν a ω < k := not_le.mp hnot
  obtain ⟨ε, hε, hloc⟩ := exists_nhdsGT_eq_of_isRightContinuous hrc a
  let d : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  have hd_pos : (0 : ℝ≥0) < d := Subtype.coe_lt_coe.mp (half_pos hε)
  obtain ⟨s₀, hs₀⟩ := hne
  have hlb : a + d ≤ poissonJumpTime ν k ω := by
    refine le_csInf ⟨s₀, hs₀⟩ fun s (hs : k ≤ ν s ω) ↦ ?_
    by_contra hlt_s
    have hle_ad : s ≤ a + d := (not_le.mp hlt_s).le
    rcases le_or_gt s a with hsa | has
    · exact not_lt_of_ge hs ((hmono hsa).trans_lt hlt)
    · have hdist : dist s a < ε := by
        change |(s : ℝ) - (a : ℝ)| < ε
        have hasR : (a : ℝ) < (s : ℝ) := has
        have hcoe : (s : ℝ) ≤ (a : ℝ) + ε / 2 := hle_ad
        rw [abs_of_pos (sub_pos.mpr hasR)]
        linarith
      have heq : ν s ω = ν a ω := hloc s has hdist
      omega
  exact not_lt_of_ge (hlb.trans hle) (lt_add_of_pos_right a hd_pos)

/-- Pathwise Galois equivalence for `lastResetTime`:
`t_{ν(t)}(ω) ≤ a ↔ ν(t)(ω) ≤ ν(a)(ω)`. -/
theorem lastResetTime_le_iff {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hmono : Monotone (fun s : ℝ≥0 ↦ ν s ω)) (hrc : IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (t a : ℝ≥0) :
    lastResetTime ν t ω ≤ a ↔ ν t ω ≤ ν a ω :=
  poissonJumpTime_le_iff hmono hrc ⟨t, le_rfl⟩ a

/-- Strict lower bound characterization `a < t_{ν(t)}(ω) ↔ ν(a)(ω) < ν(t)(ω)`: if a Poisson jump
occurs in `(a, t]`, then `a < lastResetTime ν t ω`. -/
theorem lt_lastResetTime_iff {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hmono : Monotone (fun s : ℝ≥0 ↦ ν s ω)) (hrc : IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (t a : ℝ≥0) :
    a < lastResetTime ν t ω ↔ ν a ω < ν t ω := by
  rw [← not_le, lastResetTime_le_iff hmono hrc, not_le]

theorem lastResetTime_zero {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω} (h0 : ν 0 ω = 0) :
    lastResetTime ν 0 ω = 0 := by
  rw [lastResetTime, h0, poissonJumpTime_zero]

theorem lastResetTime_le_self {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hmono : Monotone (fun s : ℝ≥0 ↦ ν s ω)) (hrc : IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (t : ℝ≥0) :
    lastResetTime ν t ω ≤ t :=
  (lastResetTime_le_iff hmono hrc t t).mpr le_rfl

theorem nu_lastResetTime_eq {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hmono : Monotone (fun s : ℝ≥0 ↦ ν s ω)) (hrc : IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (t : ℝ≥0) :
    ν (lastResetTime ν t ω) ω = ν t ω :=
  le_antisymm (hmono (lastResetTime_le_self hmono hrc t))
    ((lastResetTime_le_iff hmono hrc t _).mp le_rfl)

theorem lastResetTime_eq_of_nu_eq {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω} {s t : ℝ≥0}
    (h : ν s ω = ν t ω) :
    lastResetTime ν s ω = lastResetTime ν t ω := by
  rw [lastResetTime, lastResetTime, h]

theorem monotone_lastResetTime {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hmono : Monotone (fun s : ℝ≥0 ↦ ν s ω)) (hrc : IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω)) :
    Monotone (fun t : ℝ≥0 ↦ lastResetTime ν t ω) := fun s t hst ↦
  (lastResetTime_le_iff hmono hrc s _).mpr
    ((hmono hst).trans_eq (nu_lastResetTime_eq hmono hrc t).symm)

theorem isRightContinuous_lastResetTime {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hrc : IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω)) :
    IsRightContinuous (fun t : ℝ≥0 ↦ lastResetTime ν t ω) := by
  intro t
  obtain ⟨ε, hε, hloc⟩ := exists_nhdsGT_eq_of_isRightContinuous hrc t
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  exact ⟨ε, hε, fun s hds hts ↦ (lastResetTime_eq_of_nu_eq (hloc s hts hds)).symm⟩

@[fun_prop]
theorem measurable_lastResetTime {Ω : Type*} [MeasurableSpace Ω] {ν : ℝ≥0 → Ω → ℕ}
    (hmeas : ∀ s : ℝ≥0, Measurable (ν s))
    (hmono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hrc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω)) (t : ℝ≥0) :
    Measurable (lastResetTime ν t) := by
  refine measurable_of_Iic fun a ↦ ?_
  have hpre : lastResetTime ν t ⁻¹' Set.Iic a =
      (fun ω ↦ (ν t ω, ν a ω)) ⁻¹' {p : ℕ × ℕ | p.1 ≤ p.2} := by
    ext ω; simp [lastResetTime_le_iff (hmono ω) (hrc ω)]
  rw [hpre]
  exact ((hmeas t).prodMk (hmeas a)) .of_discrete

/-- The $\sigma$-algebra generated by `lastResetTime ν t` is contained in the cylindrical
$\sigma$-algebra of `ν`. -/
theorem comap_lastResetTime_le {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ}
    (hmono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hrc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω)) (t : ℝ≥0) :
    MeasurableSpace.comap (lastResetTime ν t) inferInstance ≤
      MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ ν s ω) MeasurableSpace.pi := by
  let mN : MeasurableSpace Ω := MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ ν s ω) MeasurableSpace.pi
  have hm : @Measurable Ω ℝ≥0 mN _ (lastResetTime ν t) :=
    @measurable_lastResetTime Ω mN ν
      (fun s ↦ (measurable_pi_apply s).comp
        (comap_measurable (m := MeasurableSpace.pi) fun ω u ↦ ν u ω))
      hmono hrc t
  exact @Measurable.comap_le Ω ℝ≥0 mN _ _ hm

/-! ### Wiener Process with Resetting and Almost-Sure Recursive Jump-Sum Formula -/

/-- The Wiener process with resetting at the origin,
$\xi(t) = B(t) - B(t_{\nu(t)})$ (`\eqref{16-05-25-1-1}`, `wr1.tex` line 271). -/
@[expose] noncomputable def wienerResetting {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ν : ℝ≥0 → Ω → ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  B t ω - B (lastResetTime ν t ω) ω

private lemma poissonMeasure_ge_two_le_sq (c : ℝ≥0) :
    poissonMeasure c {k : ℕ | 2 ≤ k} ≤ ENNReal.ofReal ((c : ℝ) ^ 2) := by
  have hcompl : {k : ℕ | 2 ≤ k} = ({0, 1} : Set ℕ)ᶜ := by ext k; simp; omega
  have hpair : ({0, 1} : Set ℕ) = ({0} : Set ℕ) ∪ {1} := rfl
  have h01 : poissonMeasure c {0, 1} =
      ENNReal.ofReal ((1 + (c : ℝ)) * Real.exp (-(c : ℝ))) := by
    rw [hpair, measure_union (by simp) (measurableSet_singleton 1),
      poissonMeasure_singleton, poissonMeasure_singleton]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, pow_one,
      Nat.factorial_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hprob : poissonMeasure c ({0, 1} : Set ℕ)ᶜ =
      1 - poissonMeasure c {0, 1} := by
    rw [measure_compl (MeasurableSet.of_discrete) (measure_ne_top _ _), measure_univ]
  rw [hcompl, hprob, h01, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (mul_nonneg (by positivity) (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt (c : ℝ) 1 with hc1 | hc1
  · have hexp : 1 - (c : ℝ) ≤ Real.exp (-(c : ℝ)) := by
      linarith [Real.add_one_le_exp (-(c : ℝ))]
    have hmul : (1 + (c : ℝ)) * (1 - (c : ℝ)) ≤ (1 + (c : ℝ)) * Real.exp (-(c : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    nlinarith
  · have hnn : 0 ≤ (1 + (c : ℝ)) * Real.exp (-(c : ℝ)) := by positivity
    nlinarith

/-- Almost surely under any homogeneous Poisson process `IsPoissonProcess r ν P`, all jumps are
unit jumps: for every `t ≥ 0` and `k ≤ ν(t)(ω)`, `ν(t_k(ω))(ω) = k`. -/
theorem ae_unitJumps_of_isPoissonProcess {Ω : Type*} [MeasurableSpace Ω] {r : ℝ≥0}
    {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω} (hν : IsPoissonProcess r ν P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ k : ℕ, k ≤ ν t ω → ν (poissonJumpTime ν k ω) ω = k := by
  have := hν.isProbabilityMeasure
  let BadM (M : ℕ) : Set Ω :=
    {ω | ∃ t : ℝ≥0, t ≤ (M + 1 : ℝ≥0) ∧ ∃ k : ℕ, k ≤ ν t ω ∧ ν (poissonJumpTime ν k ω) ω ≠ k}
  have hBad_sub : {ω | ¬ ∀ t : ℝ≥0, ∀ k : ℕ, k ≤ ν t ω → ν (poissonJumpTime ν k ω) ω = k} ⊆
      ⋃ M : ℕ, BadM M := by
    intro ω hω
    push Not at hω
    obtain ⟨t, k, hk, hne⟩ := hω
    obtain ⟨M, hM⟩ := exists_nat_gt (t : ℝ)
    refine Set.mem_iUnion.mpr ⟨M, t, ?_, k, hk, hne⟩
    change (t : ℝ) ≤ ((M + 1 : ℝ≥0) : ℝ)
    push_cast; linarith
  have hBadM_zero : ∀ M : ℕ, P (BadM M) = 0 := by
    intro M
    have hM_pos : (0 : ℝ) < (M + 1 : ℝ) := by positivity
    have hle_N : ∀ N : ℕ, P (BadM M) ≤
        ENNReal.ofReal (((r : ℝ) * (M + 1 : ℝ)) ^ 2 / (N + 1 : ℝ)) := by
      intro N
      have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      let gPt (j : ℕ) : ℝ≥0 := ⟨(M + 1 : ℝ) * (j : ℝ) / (N + 1 : ℝ), by positivity⟩
      have hg_mono : ∀ j : ℕ, gPt j ≤ gPt (j + 1) := fun j ↦ by
        change (M + 1 : ℝ) * (j : ℝ) / (N + 1 : ℝ) ≤ (M + 1 : ℝ) * ((j + 1 : ℕ) : ℝ) / (N + 1 : ℝ)
        gcongr; exact Nat.le_succ j
      have hsub_N : BadM M ⊆
          ⋃ j ∈ Finset.range (N + 1), {ω | 2 ≤ ν (gPt (j + 1)) ω - ν (gPt j) ω} := by
        rintro ω ⟨t, htM, k, hkt, hne⟩
        have hk0 : k ≠ 0 := by
          rintro rfl; exact hne (by simp [hν.eval_zero ω])
        let u : ℝ≥0 := poissonJumpTime ν k ω
        have hu_le_t : u ≤ t := (poissonJumpTime_le_iff (hν.monotone ω) (hν.right_continuous ω)
          ⟨t, hkt⟩ t).mpr hkt
        have hu_le_M : (u : ℝ) ≤ (M + 1 : ℝ) := by
          exact_mod_cast hu_le_t.trans htM
        have hku : k ≤ ν u ω := (poissonJumpTime_le_iff (hν.monotone ω) (hν.right_continuous ω)
          ⟨t, hkt⟩ u).mp le_rfl
        have hku1 : k + 1 ≤ ν u ω := Nat.succ_le_of_lt (lt_of_le_of_ne hku hne.symm)
        have hu_pos : (0 : ℝ) < (u : ℝ) := by
          by_contra hle0
          have hu0 : u = 0 := Subtype.ext (le_antisymm (not_lt.mp hle0) u.2)
          rw [hu0, hν.eval_zero ω] at hku1; omega
        let idx : ℕ := ⌈(u : ℝ) * (N + 1 : ℝ) / (M + 1 : ℝ)⌉₊ - 1
        have hceil_pos : 1 ≤ ⌈(u : ℝ) * (N + 1 : ℝ) / (M + 1 : ℝ)⌉₊ :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        have hceil_le : ⌈(u : ℝ) * (N + 1 : ℝ) / (M + 1 : ℝ)⌉₊ ≤ N + 1 :=
          Nat.ceil_le.mpr ((div_le_iff₀ hM_pos).mpr (by push_cast; nlinarith))
        have hidx_lt : idx < N + 1 := by omega
        have hg_lt_u : gPt idx < u := by
          change (M + 1 : ℝ) * (idx : ℝ) / (N + 1 : ℝ) < (u : ℝ)
          rw [div_lt_iff₀ hN_pos]
          have hlt_c : (idx : ℝ) < (u : ℝ) * (N + 1 : ℝ) / (M + 1 : ℝ) := by
            have h1 := Nat.ceil_lt_add_one (a := (u : ℝ) * (N + 1 : ℝ) / (M + 1 : ℝ))
              (by positivity)
            have hcast : ((⌈(u : ℝ) * (N + 1 : ℝ) / (M + 1 : ℝ)⌉₊ : ℝ)) = (idx : ℝ) + 1 := by
              dsimp only [idx]; exact_mod_cast (Nat.sub_add_cancel hceil_pos).symm
            linarith
          rw [lt_div_iff₀ hM_pos] at hlt_c
          linarith
        have hu_le_g : u ≤ gPt (idx + 1) := by
          change (u : ℝ) ≤ (M + 1 : ℝ) * ((idx + 1 : ℕ) : ℝ) / (N + 1 : ℝ)
          rw [le_div_iff₀ hN_pos]
          have hle_c : (u : ℝ) * (N + 1 : ℝ) / (M + 1 : ℝ) ≤ ((idx + 1 : ℕ) : ℝ) := by
            have h1 := Nat.le_ceil ((u : ℝ) * (N + 1 : ℝ) / (M + 1 : ℝ))
            have hcast : ((idx + 1 : ℕ) : ℝ) = (⌈(u : ℝ) * (N + 1 : ℝ) / (M + 1 : ℝ)⌉₊ : ℝ) := by
              dsimp only [idx]; exact_mod_cast Nat.sub_add_cancel hceil_pos
            linarith
          rw [div_le_iff₀ hM_pos] at hle_c
          linarith
        have hnu_low : ν (gPt idx) ω < k := by
          by_contra hge
          have hle_g := (poissonJumpTime_le_iff (hν.monotone ω) (hν.right_continuous ω)
            ⟨t, hkt⟩ (gPt idx)).mpr (not_lt.mp hge)
          exact not_lt_of_ge hle_g hg_lt_u
        have hnu_high : k + 1 ≤ ν (gPt (idx + 1)) ω := hku1.trans (hν.monotone ω hu_le_g)
        refine Set.mem_biUnion (Finset.mem_range.mpr hidx_lt) ?_
        change 2 ≤ ν (gPt (idx + 1)) ω - ν (gPt idx) ω
        omega
      calc P (BadM M)
          ≤ ∑ j ∈ Finset.range (N + 1), P {ω | 2 ≤ ν (gPt (j + 1)) ω - ν (gPt j) ω} :=
            (measure_mono hsub_N).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ _ ∈ Finset.range (N + 1),
              ENNReal.ofReal (((r : ℝ) * (M + 1 : ℝ) / (N + 1 : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hlaw : P ((fun ω ↦ ν (gPt (j + 1)) ω - ν (gPt j) ω) ⁻¹' {n : ℕ | 2 ≤ n}) =
                poissonMeasure (r * (gPt (j + 1) - gPt j)) {n : ℕ | 2 ≤ n} :=
              (hν.hasLaw_sub (hg_mono j)).measure_eq .of_discrete
            change P ((fun ω ↦ ν (gPt (j + 1)) ω - ν (gPt j) ω) ⁻¹' {n : ℕ | 2 ≤ n}) ≤ _
            rw [hlaw]
            refine (poissonMeasure_ge_two_le_sq _).trans (ENNReal.ofReal_le_ofReal ?_)
            apply le_of_eq
            have hsub_coe : ((r * (gPt (j + 1) - gPt j) : ℝ≥0) : ℝ) =
                (r : ℝ) * (M + 1 : ℝ) / (N + 1 : ℝ) := by
              have hg_coe (k : ℕ) : (gPt k : ℝ) = (M + 1 : ℝ) * (k : ℝ) / (N + 1 : ℝ) := rfl
              rw [NNReal.coe_mul, NNReal.coe_sub (hg_mono j), hg_coe, hg_coe]
              push_cast; field_simp [hN_pos.ne']; ring
            rw [hsub_coe]
        _ = ENNReal.ofReal (((r : ℝ) * (M + 1 : ℝ)) ^ 2 / (N + 1 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; push_cast; field_simp
    have htend : Tendsto
        (fun N : ℕ ↦ ENNReal.ofReal (((r : ℝ) * (M + 1 : ℝ)) ^ 2 / (N + 1 : ℝ)))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle_N)) bot_le
  rw [ae_iff]
  exact measure_mono_null hBad_sub (measure_iUnion_null hBadM_zero)

/-- Pathwise equivalence between `\eqref{16-05-25-1-1}` ($\xi(t) = B(t) - B(t_{\nu(t)})$) and the
recursive jump-sum representation $\xi(t) = B(t) - \sum_{k=1}^{\nu(t)} \xi(t_k-)$ (`wr1.tex`
line 267) on any sample path where `B(0) = 0`, `B` is continuous, and `ν` has unit jumps up to
time `t`. -/
theorem wienerResetting_eq_sub_sum_leftLim {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ}
    {ω : Ω} {t : ℝ≥0} (hB0 : B 0 ω = 0) (hB_cont : Continuous (fun s : ℝ≥0 ↦ B s ω))
    (hmono : Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hrc : IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (hunit : ∀ k : ℕ, k ≤ ν t ω → ν (poissonJumpTime ν k ω) ω = k) :
    (∀ k ∈ Finset.Icc 1 (ν t ω),
      poissonJumpTime ν (k - 1) ω < poissonJumpTime ν k ω ∧
      Tendsto (fun s : ℝ≥0 ↦ wienerResetting B ν s ω) (𝓝[<] (poissonJumpTime ν k ω))
        (𝓝 (B (poissonJumpTime ν k ω) ω - B (poissonJumpTime ν (k - 1) ω) ω))) ∧
    wienerResetting B ν t ω =
      B t ω - ∑ k ∈ Finset.Icc 1 (ν t ω),
        (B (poissonJumpTime ν k ω) ω - B (poissonJumpTime ν (k - 1) ω) ω) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · obtain ⟨hk1, hkt⟩ := Finset.mem_Icc.mp hk
    have hk_prev : k - 1 ≤ ν t ω := by omega
    have hlt : poissonJumpTime ν (k - 1) ω < poissonJumpTime ν k ω := by
      by_contra hge
      have hnu_le : ν (poissonJumpTime ν k ω) ω ≤ ν (poissonJumpTime ν (k - 1) ω) ω :=
        hmono (not_lt.mp hge)
      rw [hunit k hkt, hunit (k - 1) hk_prev] at hnu_le
      omega
    refine ⟨hlt, ?_⟩
    have hmem_nhds : Set.Ioo (poissonJumpTime ν (k - 1) ω) (poissonJumpTime ν k ω) ∈
        𝓝[<] (poissonJumpTime ν k ω) :=
      Ioo_mem_nhdsLT hlt
    have htend_B : Tendsto (fun s : ℝ≥0 ↦ B s ω - B (poissonJumpTime ν (k - 1) ω) ω)
        (𝓝[<] (poissonJumpTime ν k ω))
        (𝓝 (B (poissonJumpTime ν k ω) ω - B (poissonJumpTime ν (k - 1) ω) ω)) :=
      ((hB_cont.tendsto _).mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    refine htend_B.congr' (Filter.mem_of_superset hmem_nhds fun s hs ↦ ?_)
    have hnu_s_lt : ν s ω < k := by
      by_contra hge
      have hle := (poissonJumpTime_le_iff hmono hrc ⟨t, hkt⟩ s).mpr (not_lt.mp hge)
      exact not_lt_of_ge hle hs.2
    have hnu_s_ge : k - 1 ≤ ν s ω := by
      calc k - 1 = ν (poissonJumpTime ν (k - 1) ω) ω := (hunit (k - 1) hk_prev).symm
        _ ≤ ν s ω := hmono hs.1.le
    have hnu_eq : ν s ω = k - 1 := by omega
    simp [wienerResetting, lastResetTime, hnu_eq]
  · have hbij : ∑ k ∈ Finset.Icc 1 (ν t ω),
        (B (poissonJumpTime ν k ω) ω - B (poissonJumpTime ν (k - 1) ω) ω) =
      ∑ j ∈ Finset.range (ν t ω),
        (B (poissonJumpTime ν (j + 1) ω) ω - B (poissonJumpTime ν j ω) ω) := by
      refine Finset.sum_nbij (fun k ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          dsimp only at h
          have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩,
          by dsimp only; omega⟩)
        (fun k hk ↦ ?_)
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [Nat.sub_add_cancel hk1]
    rw [hbij, Finset.sum_range_sub (fun j ↦ B (poissonJumpTime ν j ω) ω),
      poissonJumpTime_zero, hB0, sub_zero]
    rfl

/-- Almost-sure recursive jump-sum representation (`wr1.tex` line 267) for any Wiener process `B`
with continuous paths starting a.s. at `0` and any `IsPoissonProcess r ν P`. -/
theorem ae_wienerResetting_eq_sub_sum_leftLim {Ω : Type*} [MeasurableSpace Ω] {r : ℝ≥0}
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_cont : ∀ ω, Continuous (B · ω))
    (hν : IsPoissonProcess r ν P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∀ k ∈ Finset.Icc 1 (ν t ω),
        poissonJumpTime ν (k - 1) ω < poissonJumpTime ν k ω ∧
        Tendsto (fun s : ℝ≥0 ↦ wienerResetting B ν s ω) (𝓝[<] (poissonJumpTime ν k ω))
          (𝓝 (B (poissonJumpTime ν k ω) ω - B (poissonJumpTime ν (k - 1) ω) ω))) ∧
      wienerResetting B ν t ω =
        B t ω - ∑ k ∈ Finset.Icc 1 (ν t ω),
          (B (poissonJumpTime ν k ω) ω - B (poissonJumpTime ν (k - 1) ω) ω) := by
  filter_upwards [hB.eval_zero_ae_eq_zero, ae_unitJumps_of_isPoissonProcess hν] with ω hB0 hunit t
  exact wienerResetting_eq_sub_sum_leftLim hB0 (hB_cont ω) (hν.monotone ω)
    (hν.right_continuous ω) (hunit t)

/-! ### Rescaled Resetting Trajectories (`\eqref{16-05-25-1-2}`) and Measurability -/

/-- For any continuous `f : C(unitInterval, ℝ)` and any monotone right-continuous time-warping
`τ : unitInterval → unitInterval`, `t ↦ f t - f (τ t)` belongs to `CadlagUnitInterval`
(`wr1.tex` line 487). -/
@[expose] noncomputable def resetTransformCadlag (f : C(unitInterval, ℝ))
    {τ : unitInterval → unitInterval}
    (hmono : Monotone τ) (hrc : ∀ t : unitInterval, t < 1 → Tendsto τ (𝓝[>] t) (𝓝 (τ t))) :
    CadlagUnitInterval where
  toFun t := f t - f (τ t)
  isCadlag := by
    have hτ_cad : ProbabilityTheory.IsCadlagOnIcc (fun t : unitInterval ↦ (τ t : ℝ)) :=
      isCadlagOnIcc_of_monotone_of_rightContinuous
        (fun _ _ hst ↦ Subtype.coe_le_coe.mpr (hmono hst))
        (fun t ht ↦ continuous_subtype_val.continuousAt.tendsto.comp (hrc t ht))
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact ((f.continuous.tendsto t).mono_left nhdsWithin_le_nhds).sub
        ((f.continuous.tendsto (τ t)).comp (hrc t ht))
    · obtain ⟨L, hL⟩ := hτ_cad.exists_tendsto_nhdsLT ht
      have hne_lt : NeBot (𝓝[<] t) := by
        refine ⟨fun hbot ↦ ?_⟩
        obtain ⟨U, hU, htU, hsub⟩ := mem_nhdsWithin.mp (hbot ▸ Filter.empty_mem_iff_bot.mpr rfl)
        obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds htU)
        have ht0R : (0 : ℝ) < t.1 := Subtype.coe_lt_coe.mpr ht
        let s : unitInterval := ⟨max 0 (t.1 - δ / 2), le_max_left _ _,
          max_le zero_le_one (by linarith [t.2.2])⟩
        have hst : s < t := Subtype.coe_lt_coe.mp (max_lt ht0R (by linarith))
        have hds : dist s t < δ := by
          change |max 0 (t.1 - δ / 2) - t.1| < δ
          rw [abs_of_neg (sub_neg.mpr (Subtype.coe_lt_coe.mpr hst))]
          linarith [le_max_right 0 (t.1 - δ / 2)]
        exact hsub ⟨hb hds, hst⟩
      have hL0 : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun s ↦ (τ s).2.1)
      have hL1 : L ≤ 1 := le_of_tendsto hL (Eventually.of_forall fun s ↦ (τ s).2.2)
      have hτ_lt : Tendsto τ (𝓝[<] t) (𝓝 ⟨L, hL0, hL1⟩) :=
        tendsto_subtype_rng.mpr hL
      exact ⟨f t - f ⟨L, hL0, hL1⟩,
        ((f.continuous.tendsto t).mono_left nhdsWithin_le_nhds).sub
          ((f.continuous.tendsto ⟨L, hL0, hL1⟩).comp hτ_lt)⟩

@[simp]
theorem resetTransformCadlag_apply (f : C(unitInterval, ℝ)) {τ : unitInterval → unitInterval}
    (hmono : Monotone τ) (hrc : ∀ t : unitInterval, t < 1 → Tendsto τ (𝓝[>] t) (𝓝 (τ t)))
    (t : unitInterval) :
    resetTransformCadlag f hmono hrc t = f t - f (τ t) := rfl

/-- Rescaled last reset time $\tau_n(t)(\omega) = n^{-1} t_{\nu(nt)}(\omega) \in [0, 1]$. -/
@[expose] noncomputable def rescaledLastResetTime {Ω : Type*} (ν : ℝ≥0 → Ω → ℕ) (n : ℕ) (ω : Ω)
    (t : unitInterval) : unitInterval :=
  clampUnit ((n : ℝ)⁻¹ *
    (lastResetTime ν ⟨(n : ℝ) * t.1, mul_nonneg (Nat.cast_nonneg n) t.2.1⟩ ω : ℝ))

theorem rescaledLastResetTime_coe {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hmono : Monotone (fun s : ℝ≥0 ↦ ν s ω)) (hrc : IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (n : ℕ) (t : unitInterval) :
    (rescaledLastResetTime ν n ω t : ℝ) =
      (n : ℝ)⁻¹ *
        (lastResetTime ν ⟨(n : ℝ) * t.1, mul_nonneg (Nat.cast_nonneg n) t.2.1⟩ ω : ℝ) := by
  rw [rescaledLastResetTime, clampUnit_of_mem]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hle : (lastResetTime ν ⟨(n : ℝ) * t.1, mul_nonneg hnpos.le t.2.1⟩ ω : ℝ) ≤
        (n : ℝ) * t.1 :=
      lastResetTime_le_self hmono hrc _
    refine ⟨by positivity, ?_⟩
    calc (n : ℝ)⁻¹ * (lastResetTime ν ⟨(n : ℝ) * t.1, mul_nonneg hnpos.le t.2.1⟩ ω : ℝ)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * t.1) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnpos.le)
      _ = t.1 := inv_mul_cancel_left₀ hnpos.ne' t.1
      _ ≤ 1 := t.2.2

theorem rescaledLastResetTime_zero {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω} (h0 : ν 0 ω = 0)
    (n : ℕ) :
    rescaledLastResetTime ν n ω 0 = 0 := by
  have h0_arg : (⟨(n : ℝ) * (0 : unitInterval).1,
      mul_nonneg (Nat.cast_nonneg n) (0 : unitInterval).2.1⟩ : ℝ≥0) = (0 : ℝ≥0) := by
    ext; simp
  change clampUnit ((n : ℝ)⁻¹ *
    (lastResetTime ν ⟨(n : ℝ) * (0 : unitInterval).1,
      mul_nonneg (Nat.cast_nonneg n) (0 : unitInterval).2.1⟩ ω : ℝ)) = 0
  rw [h0_arg, lastResetTime_zero h0, NNReal.coe_zero, mul_zero, clampUnit_zero]

theorem monotone_rescaledLastResetTime {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hmono : Monotone (fun s : ℝ≥0 ↦ ν s ω)) (hrc : IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (n : ℕ) :
    Monotone (rescaledLastResetTime ν n ω) := fun _ _ hst ↦
  monotone_clampUnit (mul_le_mul_of_nonneg_left
    (Subtype.coe_le_coe.mpr (monotone_lastResetTime hmono hrc
      (Subtype.coe_le_coe.mp (mul_le_mul_of_nonneg_left
        (Subtype.coe_le_coe.mpr hst) (Nat.cast_nonneg n)))))
    (inv_nonneg.mpr (Nat.cast_nonneg n)))

theorem rightContinuous_rescaledLastResetTime {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hrc : IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω)) (n : ℕ) :
    ∀ t : unitInterval, t < 1 →
      Tendsto (rescaledLastResetTime ν n ω) (𝓝[>] t) (𝓝 (rescaledLastResetTime ν n ω t)) := by
  intro t _
  rcases eq_or_ne n 0 with rfl | hn0
  · have hconst : rescaledLastResetTime ν 0 ω = fun _ ↦ 0 := by
      ext s; simp [rescaledLastResetTime]
    rw [hconst]; exact tendsto_const_nhds
  · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    let scale (s : unitInterval) : ℝ≥0 := ⟨(n : ℝ) * s.1, mul_nonneg hnpos.le s.2.1⟩
    have hscale_cont : Continuous scale :=
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
    have hscale_gt : Tendsto scale (𝓝[>] t) (𝓝[>] (scale t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hscale_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s (hs : t < s) ↦
          Subtype.coe_lt_coe.mp (mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.mpr hs) hnpos)⟩
    have hlast_rc : Tendsto (fun s : unitInterval ↦ lastResetTime ν (scale s) ω) (𝓝[>] t)
        (𝓝 (lastResetTime ν (scale t) ω)) :=
      (isRightContinuous_lastResetTime hrc (scale t)).tendsto.comp hscale_gt
    have hreal : Tendsto (fun s : unitInterval ↦ (n : ℝ)⁻¹ * (lastResetTime ν (scale s) ω : ℝ))
        (𝓝[>] t) (𝓝 ((n : ℝ)⁻¹ * (lastResetTime ν (scale t) ω : ℝ))) :=
      tendsto_const_nhds.mul (continuous_subtype_val.continuousAt.tendsto.comp hlast_rc)
    exact tendsto_subtype_rng.mpr (tendsto_const_nhds.max (tendsto_const_nhds.min hreal))

/-- Rescaled Wiener process with resetting
$\xi_n(t) = w_n(t) - w_n(t_{\nu(nt)} / n) = n^{-1}\xi(nt)$ in `CadlagUnitInterval`
(`\eqref{16-05-25-1-2}`, `wr1.tex` line 289). -/
@[expose] noncomputable def rescaledWienerResetting {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ν : ℝ≥0 → Ω → ℕ)
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (n : ℕ) (ω : Ω) : CadlagUnitInterval :=
  resetTransformCadlag (rescaledBrownianPath B hB_cont n ω)
    (monotone_rescaledLastResetTime (hν_mono ω) (hν_rc ω) n)
    (rightContinuous_rescaledLastResetTime (hν_rc ω) n)

/-- Equation `\eqref{16-05-25-1-2}` (`wr1.tex` line 289): both representations
$\xi_n(t) = w_n(t) - w_n(t_{\nu(nt)} / n)$ and $\xi_n(t) = n^{-1}\xi(nt)$ hold identically. -/
theorem rescaledWienerResetting_apply {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ν : ℝ≥0 → Ω → ℕ)
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (n : ℕ) (ω : Ω) (t : unitInterval) :
    rescaledWienerResetting B ν hB_cont hν_mono hν_rc n ω t =
      (n : ℝ)⁻¹ * wienerResetting B ν ⟨(n : ℝ) * t.1, mul_nonneg (Nat.cast_nonneg n) t.2.1⟩ ω := by
  change rescaledBrownianPath B hB_cont n ω t -
      rescaledBrownianPath B hB_cont n ω (rescaledLastResetTime ν n ω t) = _
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [rescaledBrownianPath_apply]
  · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hcoe := rescaledLastResetTime_coe (hν_mono ω) (hν_rc ω) n t
    have harg : (⟨(n : ℝ) * (rescaledLastResetTime ν n ω t : ℝ),
        mul_nonneg hnpos.le (rescaledLastResetTime ν n ω t).2.1⟩ : ℝ≥0) =
        lastResetTime ν ⟨(n : ℝ) * t.1, mul_nonneg hnpos.le t.2.1⟩ ω := by
      ext; simp [hcoe, mul_inv_cancel_left₀ hnpos.ne']
    simp only [rescaledBrownianPath_apply, harg, wienerResetting, mul_sub]

theorem rescaledWienerResetting_zero {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ν : ℝ≥0 → Ω → ℕ)
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (n : ℕ) {ω : Ω} (hν0 : ν 0 ω = 0) :
    rescaledWienerResetting B ν hB_cont hν_mono hν_rc n ω 0 = 0 := by
  change rescaledBrownianPath B hB_cont n ω 0 -
    rescaledBrownianPath B hB_cont n ω (rescaledLastResetTime ν n ω 0) = 0
  rw [rescaledLastResetTime_zero hν0, sub_self]

/-- Rescaled Wiener process with resetting embedded into $L^p([0, 1])$ (`1 ≤ p`). -/
@[expose] noncomputable def rescaledWienerResettingLp {Ω : Type*} (p : ℝ≥0∞)
    (B : ℝ≥0 → Ω → ℝ) (ν : ℝ≥0 → Ω → ℕ)
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (n : ℕ) (ω : Ω) : Lp ℝ p unitLebesgue :=
  cadlagToLp p (rescaledWienerResetting B ν hB_cont hν_mono hν_rc n ω)

/-- Rescaled Wiener process with resetting embedded into $L^1([0, 1])$ (`wr1.tex` line 295). -/
@[expose] noncomputable def rescaledWienerResettingLpOne {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (ν : ℝ≥0 → Ω → ℕ)
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (n : ℕ) (ω : Ω) : Lp ℝ 1 unitLebesgue :=
  cadlagToLpOne (rescaledWienerResetting B ν hB_cont hν_mono hν_rc n ω)

/-- Carathéodory composition measurability: if `B : ℝ≥0 → Ω → ℝ` has measurable marginals and
continuous sample paths and `τ : Ω → ℝ≥0` is measurable, then `ω ↦ B (τ ω) ω` is measurable. -/
theorem measurable_eval_random_time {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω)) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun ω ↦ B (τ ω) ω) := by
  let idx (m : ℕ) (ω : Ω) : ℕ := ⌊((m : ℝ) + 1) * (τ ω : ℝ)⌋₊
  have hidx_meas (m : ℕ) : Measurable (idx m) := by
    dsimp only [idx]
    have hτR : Measurable (fun ω ↦ (τ ω : ℝ)) := measurable_coe_nnreal_real.comp hτ
    fun_prop
  let stepTime (m k : ℕ) : ℝ≥0 := ⟨(k : ℝ) / ((m : ℝ) + 1), by positivity⟩
  have hstep_coe (m k : ℕ) : (stepTime m k : ℝ) = (k : ℝ) / ((m : ℝ) + 1) := rfl
  let approx (m : ℕ) (ω : Ω) : ℝ := B (stepTime m (idx m ω)) ω
  have happrox_meas (m : ℕ) : Measurable (approx m) := fun E hE ↦ by
    have hpre : approx m ⁻¹' E = ⋃ k : ℕ, (idx m ⁻¹' {k}) ∩ (B (stepTime m k) ⁻¹' E) := by
      ext ω; simp [approx]
    exact hpre ▸ MeasurableSet.iUnion fun k ↦
      (hidx_meas m (measurableSet_singleton k)).inter (hB_meas _ hE)
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have htend_time : Tendsto (fun m : ℕ ↦ stepTime m (idx m ω)) atTop (𝓝 (τ ω)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle1 : (stepTime m (idx m ω) : ℝ) ≤ (τ ω : ℝ) := by
      rw [hstep_coe, div_le_iff₀ hm_pos, mul_comm]
      exact Nat.floor_le (mul_nonneg hm_pos.le (NNReal.coe_nonneg (τ ω)))
    have hlt2 : (τ ω : ℝ) < (stepTime m (idx m ω) : ℝ) + ((m : ℝ) + 1)⁻¹ := by
      rw [hstep_coe]
      have h1 := Nat.lt_floor_add_one (((m : ℝ) + 1) * (τ ω : ℝ))
      have h2 : (τ ω : ℝ) < ((idx m ω : ℝ) + 1) / ((m : ℝ) + 1) :=
        (lt_div_iff₀ hm_pos).mpr (by dsimp only [idx]; linarith)
      rwa [add_div, one_div] at h2
    change |(stepTime m (idx m ω) : ℝ) - (τ ω : ℝ)| < ε
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
    have hinv : ((m : ℝ) + 1)⁻¹ < ε := by
      rw [inv_lt_comm₀ hm_pos hε]
      have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    linarith
  exact (hB_cont ω |>.tendsto (τ ω)).comp htend_time

@[fun_prop]
theorem measurable_rescaledWienerResetting {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ}
    (hB_meas : ∀ u : ℝ≥0, Measurable (B u)) (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_meas : ∀ u : ℝ≥0, Measurable (ν u))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω)) (n : ℕ) :
    Measurable (rescaledWienerResetting B ν hB_cont hν_mono hν_rc n) := by
  refine measurable_of_eval_cadlagUnitInterval fun t ↦ ?_
  simp_rw [rescaledWienerResetting_apply, wienerResetting]
  exact ((hB_meas _).sub (measurable_eval_random_time hB_meas hB_cont
    (measurable_lastResetTime hν_meas hν_mono hν_rc _))).const_mul _

@[fun_prop]
theorem measurable_rescaledWienerResettingLp {Ω : Type*} [MeasurableSpace Ω]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ}
    (hB_meas : ∀ u : ℝ≥0, Measurable (B u)) (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_meas : ∀ u : ℝ≥0, Measurable (ν u))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω)) (n : ℕ) :
    Measurable (rescaledWienerResettingLp p B ν hB_cont hν_mono hν_rc n) :=
  (measurable_cadlagToLp p hp_top).comp
    (measurable_rescaledWienerResetting hB_meas hB_cont hν_meas hν_mono hν_rc n)

@[fun_prop]
theorem measurable_rescaledWienerResettingLpOne {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ}
    (hB_meas : ∀ u : ℝ≥0, Measurable (B u)) (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_meas : ∀ u : ℝ≥0, Measurable (ν u))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω)) (n : ℕ) :
    Measurable (rescaledWienerResettingLpOne B ν hB_cont hν_mono hν_rc n) :=
  measurable_rescaledWienerResettingLp 1 ENNReal.one_ne_top hB_meas hB_cont hν_meas hν_mono
    hν_rc n

/-! ### Bounded-Variation Compactness in $L^p([0, 1])$ and Exponential Tightness (§3.1.1) -/

/-- Equation `\eqref{05.05.1}` (`wr1.tex` line 483): `resetTransformCadlag` is $2$-Lipschitz in the
uniform metric for any fixed time-warping `τ`. -/
theorem dist_resetTransformCadlag_le (w f : C(unitInterval, ℝ))
    {τ : unitInterval → unitInterval} (hmono : Monotone τ)
    (hrc : ∀ t : unitInterval, t < 1 → Tendsto τ (𝓝[>] t) (𝓝 (τ t))) :
    dist (resetTransformCadlag w hmono hrc) (resetTransformCadlag f hmono hrc) ≤
      2 * dist w f := by
  refine CadlagUnitInterval.dist_le_of_forall_abs_sub_le fun t ↦ ?_
  calc |(w t - w (τ t)) - (f t - f (τ t))|
      = |(w t - f t) - (w (τ t) - f (τ t))| := by ring_nf
    _ ≤ |w t - f t| + |w (τ t) - f (τ t)| := abs_sub _ _
    _ = dist (w t) (f t) + dist (w (τ t)) (f (τ t)) := by simp only [Real.dist_eq]
    _ ≤ dist w f + dist w f :=
        add_le_add (ContinuousMap.dist_apply_le_dist t) (ContinuousMap.dist_apply_le_dist (τ t))
    _ = 2 * dist w f := by ring

/-- Total variation bound `wr1.tex` line 492:
$\mathrm{Var}_{[0, 1]} \hat{f} \le 2\,\mathrm{Var}_{[0, 1]} f$. -/
theorem eVariationOn_resetTransformCadlag_le (f : C(unitInterval, ℝ))
    {τ : unitInterval → unitInterval} (hmono : Monotone τ)
    (hrc : ∀ t : unitInterval, t < 1 → Tendsto τ (𝓝[>] t) (𝓝 (τ t))) :
    eVariationOn (fun x : ℝ ↦ resetTransformCadlag f hmono hrc (clampUnit x))
        (Set.Icc (0 : ℝ) 1) ≤
      2 * eVariationOn (extendUnitInterval f) (Set.Icc (0 : ℝ) 1) := by
  have h1 : eVariationOn (fun x : ℝ ↦ f (clampUnit x)) (Set.Icc (0 : ℝ) 1) =
      eVariationOn (extendUnitInterval f) (Set.Icc (0 : ℝ) 1) :=
    eVariationOn.congr fun x hx ↦ by rw [clampUnit_of_mem hx, extendUnitInterval_apply f ⟨x, hx⟩]
  let φ (x : ℝ) : ℝ := (τ (clampUnit x) : ℝ)
  have hφ_mono : MonotoneOn φ (Set.Icc (0 : ℝ) 1) := fun _ _ _ _ hxy ↦
    Subtype.coe_le_coe.mpr (hmono (monotone_clampUnit hxy))
  have hφ_maps : MapsTo φ (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := fun x _ ↦ (τ (clampUnit x)).2
  have h2 : eVariationOn (fun x : ℝ ↦ f (τ (clampUnit x))) (Set.Icc (0 : ℝ) 1) ≤
      eVariationOn (extendUnitInterval f) (Set.Icc (0 : ℝ) 1) := by
    have heq : EqOn (fun x : ℝ ↦ f (τ (clampUnit x))) ((extendUnitInterval f) ∘ φ)
        (Set.Icc (0 : ℝ) 1) := fun x _ ↦ (extendUnitInterval_apply f (τ (clampUnit x))).symm
    rw [eVariationOn.congr heq]
    exact eVariationOn.comp_le_of_monotoneOn (extendUnitInterval f) φ hφ_mono hφ_maps
  rw [two_mul]
  refine (iSup_le fun ⟨k, ⟨u, hu_mono, hu_mem⟩⟩ ↦ ?_).trans (add_le_add h1.le h2)
  calc ∑ i ∈ Finset.range k,
        edist (resetTransformCadlag f hmono hrc (clampUnit (u (i + 1))))
          (resetTransformCadlag f hmono hrc (clampUnit (u i)))
      ≤ ∑ i ∈ Finset.range k,
          (edist (f (clampUnit (u (i + 1)))) (f (clampUnit (u i))) +
            edist (f (τ (clampUnit (u (i + 1))))) (f (τ (clampUnit (u i))))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [resetTransformCadlag_apply, edist_dist, Real.dist_eq,
          ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |(f (clampUnit (u (i + 1))) - f (τ (clampUnit (u (i + 1))))) -
              (f (clampUnit (u i)) - f (τ (clampUnit (u i))))|
            = |(f (clampUnit (u (i + 1))) - f (clampUnit (u i))) -
                (f (τ (clampUnit (u (i + 1)))) - f (τ (clampUnit (u i))))| := by ring_nf
          _ ≤ |f (clampUnit (u (i + 1))) - f (clampUnit (u i))| +
                |f (τ (clampUnit (u (i + 1)))) - f (τ (clampUnit (u i)))| := abs_sub _ _
    _ = (∑ i ∈ Finset.range k, edist (f (clampUnit (u (i + 1)))) (f (clampUnit (u i)))) +
          ∑ i ∈ Finset.range k,
            edist (f (τ (clampUnit (u (i + 1))))) (f (τ (clampUnit (u i)))) :=
        Finset.sum_add_distrib
    _ ≤ eVariationOn (fun x : ℝ ↦ f (clampUnit x)) (Set.Icc (0 : ℝ) 1) +
          eVariationOn (fun x : ℝ ↦ f (τ (clampUnit x))) (Set.Icc (0 : ℝ) 1) :=
        add_le_add (eVariationOn.sum_le (f := fun x : ℝ ↦ f (clampUnit x)) hu_mono hu_mem)
          (eVariationOn.sum_le (f := fun x : ℝ ↦ f (τ (clampUnit x))) hu_mono hu_mem)

/-- Bounded-variation subset $C'_{M, p} \subseteq L^p([0, 1])$ of càdlàg paths vanishing at $0$ with
total variation at most $M$ (`wr1.tex` line 460). -/
@[expose] def boundedVariationCadlagSet (p : ℝ≥0∞) (M : ℝ) :
    Set (Lp ℝ p unitLebesgue) :=
  {u | ∃ g : CadlagUnitInterval, g 0 = 0 ∧
    eVariationOn (fun x : ℝ ↦ g (clampUnit x)) (Set.Icc (0 : ℝ) 1) ≤ ENNReal.ofReal M ∧
    cadlagToLp p g = u}

/-- **Logachov–Suhov–Vvedenskaya–Yambartsev Lemma A.1 (`wr1.tex` line 469)**:
for $1 \le p < \infty$ and $M \ge 0$, the closure of `boundedVariationCadlagSet p M` in
$L^p([0, 1])$ is compact. -/
theorem isCompact_closure_boundedVariationCadlagSet {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {M : ℝ} (hM : 0 ≤ M) :
    IsCompact (closure (boundedVariationCadlagSet p M)) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨TotallyBounded.closure (Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_),
      isClosed_closure.isComplete⟩
  have hp_pos : 0 < p.toReal :=
    lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono hp_top hp.out)
  let C_p : ℝ := (2 * M + 1) ^ (1 - p.toReal⁻¹)
  have hCp_pos : 0 < C_p := Real.rpow_pos_of_pos (by positivity) _
  let η : ℝ := (ε / (2 * C_p)) ^ p.toReal
  have hη_pos : 0 < η := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (M / η)
  let m : ℕ := K + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let cell (j : Fin m) : Set ℝ := Set.Ico ((j.1 : ℝ) / (m : ℝ)) (((j.1 : ℝ) + 1) / (m : ℝ))
  have hcell_meas (j : Fin m) : MeasurableSet (cell j) := measurableSet_Ico
  let stepMap (q : ℝ≥0∞) [Fact (1 ≤ q)] (c : Fin m → ℝ) : Lp ℝ q unitLebesgue :=
    ∑ j : Fin m, c j •
      indicatorConstLp q (hcell_meas j) (measure_ne_top unitLebesgue _) (1 : ℝ)
  have hstep_cont : Continuous (stepMap p) := by dsimp only [stepMap]; fun_prop
  let cube : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-M) M
  have hcube_comp : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg_comp : IsCompact (stepMap p '' cube) := hcube_comp.image hstep_cont
  obtain ⟨net, hnet_fin, hnet_cov⟩ :=
    Metric.totallyBounded_iff.mp himg_comp.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨net, hnet_fin, fun u hu ↦ ?_⟩
  obtain ⟨g, hg0, hg_var, rfl⟩ := hu
  let h : ℝ → ℝ := fun x ↦ g (clampUnit x)
  have hh_bv : BoundedVariationOn h (Set.Icc (0 : ℝ) 1) :=
    (hg_var.trans_lt ENNReal.ofReal_lt_top).ne
  have hg_abs : ∀ t : unitInterval, |g t| ≤ M := by
    intro t
    have hd := hh_bv.dist_le (x := t.1) (y := 0) t.2 ⟨ le_rfl, zero_le_one ⟩
    have ht_clamp : h t.1 = g t := by simp [h, clampUnit_of_mem t.2]
    have h0_clamp : h 0 = 0 := by simp [h, hg0]
    rw [ht_clamp, h0_clamp, Real.dist_eq, sub_zero] at hd
    exact hd.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_var).trans_eq
      (ENNReal.toReal_ofReal hM))
  let c : Fin m → ℝ := fun j ↦ g (clampUnit ((j.1 : ℝ) / (m : ℝ)))
  have hc_mem : c ∈ cube := fun j _ ↦ abs_le.mp (hg_abs _)
  have hstep_ae (q : ℝ≥0∞) [Fact (1 ≤ q)] :
      (↑(stepMap q c) : ℝ → ℝ) =ᵐ[unitLebesgue]
        fun x ↦ ∑ j : Fin m, c j * (cell j).indicator (fun _ ↦ (1 : ℝ)) x := by
    have hfin_ae : ∀ s : Finset (Fin m),
        (↑(∑ j ∈ s, c j •
          indicatorConstLp q (hcell_meas j) (measure_ne_top unitLebesgue _) (1 : ℝ)) :
          ℝ → ℝ) =ᵐ[unitLebesgue]
          fun x ↦ ∑ j ∈ s, c j * (cell j).indicator (fun _ ↦ (1 : ℝ)) x := by
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ q unitLebesgue
      | @insert j s hj ih =>
        filter_upwards [Lp.coeFn_add
          (c j • indicatorConstLp q (hcell_meas j) (measure_ne_top unitLebesgue _) (1 : ℝ))
          (∑ i ∈ s, c i •
            indicatorConstLp q (hcell_meas i) (measure_ne_top unitLebesgue _) (1 : ℝ)),
          Lp.coeFn_smul (c j)
            (indicatorConstLp q (hcell_meas j) (measure_ne_top unitLebesgue _) (1 : ℝ)),
          indicatorConstLp_coeFn (p := q) (hs := hcell_meas j)
            (hμs := measure_ne_top unitLebesgue _) (c := (1 : ℝ)), ih] with x h1 h2 h3 h4
        rw [Finset.sum_insert hj, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4,
          Finset.sum_insert hj]
    exact hfin_ae Finset.univ
  have hstep_lp1 : lpToLpOne p (stepMap p c) = stepMap 1 c := by
    ext1; exact (lpToLpOne_coeFn p _).trans ((hstep_ae p).trans (hstep_ae 1).symm)
  have h_ae_Ico : ∀ᵐ x ∂unitLebesgue, x ∈ Set.Ico (0 : ℝ) 1 := by
    rw [ae_iff, unitLebesgue_def, Measure.restrict_apply' measurableSet_Icc]
    have hsub : {x : ℝ | x ∉ Set.Ico (0 : ℝ) 1} ∩ Set.Icc (0 : ℝ) 1 ⊆ {(1 : ℝ)} := fun x hx ↦ by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Icc, not_and_or,
        not_le, not_lt, Set.mem_singleton_iff] at hx ⊢
      rcases hx.1 with h0 | h1 <;> linarith [hx.2.1, hx.2.2]
    exact measure_mono_null hsub Real.volume_singleton
  let V (j : Fin m) : ℝ :=
    (eVariationOn h (Set.Icc ((j.1 : ℝ) / (m : ℝ)) (((j.1 : ℝ) + 1) / (m : ℝ)))).toReal
  have hV_sum : ∑ j : Fin m, V j ≤ M := by
    let grid (k : ℕ) : ℝ := (k : ℝ) / (m : ℝ)
    have hgrid_mono : Monotone grid := fun a b hab ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hm_pos.le
    have hsum_enn : ∑ k ∈ Finset.range m,
        eVariationOn h (Set.Icc (grid k) (grid (k + 1))) ≤ ENNReal.ofReal M := by
      rw [eVariationOn.sum' h hgrid_mono]
      have h0 : grid 0 = 0 := by simp [grid]
      have hm_eq : grid m = 1 := div_self hm_pos.ne'
      rwa [h0, hm_eq]
    have hfin (j : Fin m) :
        eVariationOn h (Set.Icc ((j.1 : ℝ) / (m : ℝ)) (((j.1 : ℝ) + 1) / (m : ℝ))) ≠ ∞ := by
      refine hh_bv.mono fun x hx ↦ ⟨?_, ?_⟩
      · exact (div_nonneg (Nat.cast_nonneg j.1) hm_pos.le).trans hx.1
      · exact hx.2.trans ((div_le_one hm_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.2))
    have hto := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn).trans_eq
      (ENNReal.toReal_ofReal hM)
    rw [ENNReal.toReal_sum fun k hk ↦ by
      simpa [grid] using hfin ⟨k, Finset.mem_range.mp hk⟩] at hto
    rw [← Fin.sum_univ_eq_sum_range] at hto
    simpa only [V, grid, Nat.cast_add, Nat.cast_one] using hto
  have hdist1 : dist (cadlagToLpOne g) (stepMap 1 c) ≤ M / (m : ℝ) := by
    rw [dist_lpOne_eq_integral_abs_sub]
    have hpt_le : ∀ᵐ x ∂unitLebesgue,
        |((cadlagToLpOne g : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x -
          ((stepMap 1 c : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x| ≤
          ∑ j : Fin m, (cell j).indicator (fun _ ↦ V j) x := by
      filter_upwards [cadlagToLpOne_coeFn g, hstep_ae 1, h_ae_Ico] with x hxg hxs hxIco
      rw [hxg, hxs]
      have hfl_lt : ⌊(m : ℝ) * x⌋₊ < m :=
        (Nat.floor_lt (mul_nonneg hm_pos.le hxIco.1)).mpr (by nlinarith [hxIco.2])
      let j₀ : Fin m := ⟨⌊(m : ℝ) * x⌋₊, hfl_lt⟩
      have hxj₀ : x ∈ cell j₀ := by
        refine ⟨?_, ?_⟩
        · rw [div_le_iff₀ hm_pos, mul_comm]; exact Nat.floor_le (mul_nonneg hm_pos.le hxIco.1)
        · rw [lt_div_iff₀ hm_pos, mul_comm]; exact Nat.lt_floor_add_one ((m : ℝ) * x)
      have hdisj : ∀ j : Fin m, j ≠ j₀ → x ∉ cell j := by
        intro j hne hxj
        apply hne; ext
        rcases lt_trichotomy j.1 j₀.1 with hlt | heq | hgt
        · have hle : ((j.1 : ℝ) + 1) ≤ (j₀.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [(div_le_div_of_nonneg_right hle hm_pos.le), hxj.2, hxj₀.1]
        · exact heq
        · have hle : ((j₀.1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [(div_le_div_of_nonneg_right hle hm_pos.le), hxj₀.2, hxj.1]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Set.indicator_of_notMem (hdisj j hj)])
        (fun hnot ↦ absurd (Finset.mem_univ j₀) hnot),
        Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Set.indicator_of_notMem (hdisj j hj)])
        (fun hnot ↦ absurd (Finset.mem_univ j₀) hnot)]
      simp only [Set.indicator_of_mem hxj₀, mul_one]
      have hbv_j : BoundedVariationOn h
          (Set.Icc ((j₀.1 : ℝ) / (m : ℝ)) (((j₀.1 : ℝ) + 1) / (m : ℝ))) :=
        hh_bv.mono fun y hy ↦ ⟨(div_nonneg (Nat.cast_nonneg _) hm_pos.le).trans hy.1,
          hy.2.trans ((div_le_one hm_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt j₀.2))⟩
      have hd := hbv_j.dist_le ⟨hxj₀.1, hxj₀.2.le⟩
        ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hm_pos.le⟩
      rwa [Real.dist_eq] at hd
    have hint_lhs : Integrable
        (fun x ↦ |((cadlagToLpOne g : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x -
          ((stepMap 1 c : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x|) unitLebesgue :=
      ((memLp_one_iff_integrable.mp (Lp.memLp _)).sub
        (memLp_one_iff_integrable.mp (Lp.memLp _))).abs
    have hint_rhs : Integrable
        (fun x ↦ ∑ j : Fin m, (cell j).indicator (fun _ ↦ V j) x) unitLebesgue :=
      integrable_finsetSum _ fun j _ ↦ (integrable_const (V j)).indicator (hcell_meas j)
    calc ∫ x in Set.Icc (0 : ℝ) 1,
          |((cadlagToLpOne g : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x -
            ((stepMap 1 c : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x|
        ≤ ∫ x, (∑ j : Fin m, (cell j).indicator (fun _ ↦ V j) x) ∂unitLebesgue :=
          integral_mono_ae hint_lhs hint_rhs hpt_le
      _ = ∑ j : Fin m, ∫ x, (cell j).indicator (fun _ ↦ V j) x ∂unitLebesgue :=
          integral_finsetSum _ fun j _ ↦ (integrable_const (V j)).indicator (hcell_meas j)
      _ = ∑ j : Fin m, V j / (m : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_indicator (hcell_meas j), setIntegral_const, smul_eq_mul, Measure.real,
            unitLebesgue_def, Measure.restrict_apply (hcell_meas j)]
          have hsub : cell j ∩ Set.Icc (0 : ℝ) 1 = cell j :=
            Set.inter_eq_left.mpr fun y hy ↦ ⟨(div_nonneg (Nat.cast_nonneg _) hm_pos.le).trans hy.1,
              hy.2.le.trans ((div_le_one hm_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.2))⟩
          rw [hsub, Real.volume_Ico]
          have hlen : ((j.1 : ℝ) + 1) / (m : ℝ) - (j.1 : ℝ) / (m : ℝ) = (m : ℝ)⁻¹ := by
            field_simp [hm_pos.ne']; ring
          rw [hlen, ENNReal.toReal_ofReal (inv_nonneg.mpr hm_pos.le)]
          ring
      _ = (∑ j : Fin m, V j) / (m : ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ M / (m : ℝ) := div_le_div_of_nonneg_right hV_sum hm_pos.le
  have hb_ae : ∀ᵐ x ∂unitLebesgue,
      |((cadlagToLp p g : Lp ℝ p unitLebesgue) : ℝ → ℝ) x -
        ((stepMap p c : Lp ℝ p unitLebesgue) : ℝ → ℝ) x| ≤ 2 * M := by
    filter_upwards [cadlagToLp_coeFn p g, hstep_ae p, h_ae_Ico] with x hxg hxs hxIco
    rw [hxg, hxs]
    have hfl_lt : ⌊(m : ℝ) * x⌋₊ < m :=
      (Nat.floor_lt (mul_nonneg hm_pos.le hxIco.1)).mpr (by nlinarith [hxIco.2])
    let j₀ : Fin m := ⟨⌊(m : ℝ) * x⌋₊, hfl_lt⟩
    have hxj₀ : x ∈ cell j₀ :=
      ⟨(div_le_iff₀ hm_pos).mpr
          (by rw [mul_comm]; exact Nat.floor_le (mul_nonneg hm_pos.le hxIco.1)),
        (lt_div_iff₀ hm_pos).mpr (by rw [mul_comm]; exact Nat.lt_floor_add_one _)⟩
    have hdisj : ∀ j : Fin m, j ≠ j₀ → x ∉ cell j := by
      intro j hne hxj; apply hne; ext
      rcases lt_trichotomy j.1 j₀.1 with hlt | heq | hgt
      · have hle : ((j.1 : ℝ) + 1) ≤ (j₀.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [(div_le_div_of_nonneg_right hle hm_pos.le), hxj.2, hxj₀.1]
      · exact heq
      · have hle : ((j₀.1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith [(div_le_div_of_nonneg_right hle hm_pos.le), hxj₀.2, hxj.1]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Set.indicator_of_notMem (hdisj j hj)])
      (fun hnot ↦ absurd (Finset.mem_univ j₀) hnot)]
    simp only [Set.indicator_of_mem hxj₀, mul_one]
    linarith [abs_sub (g (clampUnit x)) (c j₀), hg_abs (clampUnit x),
      (hg_abs (clampUnit ((j₀.1 : ℝ) / (m : ℝ))) : |c j₀| ≤ M)]
  have hdist_p : dist (cadlagToLp p g) (stepMap p c) < ε / 2 := by
    have h1 := dist_lp_le_of_ae_abs_sub_le hp_top (mul_nonneg zero_le_two hM) hb_ae
    rw [lpToLpOne_cadlagToLp, hstep_lp1] at h1
    have hdiv_lt : M / (m : ℝ) < η := by
      have hm_gt : M / η < (m : ℝ) := by dsimp only [m]; push_cast; linarith [lt_add_one (K : ℝ)]
      exact (div_lt_iff₀ hm_pos).mpr ((div_lt_iff₀ hη_pos).mp hm_gt |> fun h ↦ by linarith)
    have hrpow_lt : dist (cadlagToLpOne g) (stepMap 1 c) ^ p.toReal⁻¹ < ε / (2 * C_p) := by
      calc dist (cadlagToLpOne g) (stepMap 1 c) ^ p.toReal⁻¹
          < η ^ p.toReal⁻¹ :=
            Real.rpow_lt_rpow dist_nonneg (hdist1.trans_lt hdiv_lt) (inv_pos.mpr hp_pos)
        _ = ε / (2 * C_p) := by
            dsimp only [η]; rw [← Real.rpow_mul (div_pos hε (by positivity)).le,
              mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
    calc dist (cadlagToLp p g) (stepMap p c)
        ≤ C_p * dist (cadlagToLpOne g) (stepMap 1 c) ^ p.toReal⁻¹ := h1
      _ < C_p * (ε / (2 * C_p)) := mul_lt_mul_of_pos_left hrpow_lt hCp_pos
      _ = ε / 2 := by field_simp [hCp_pos.ne']
  obtain ⟨y, hy_net, hy_dist⟩ := Set.mem_iUnion₂.mp (hnet_cov ⟨c, hc_mem, rfl⟩)
  refine Set.mem_biUnion hy_net ?_; rw [Metric.mem_ball] at hy_dist ⊢
  linarith [dist_triangle (cadlagToLp p g) (stepMap p c) y]

/-- Equations `\eqref{28.04.7}`, `\eqref{03.05.1}`, and `\eqref{30.04.11}` (`wr1.tex` lines
494–522): for every $N > 0$ and $\varepsilon > 0$, the probability that `rescaledWienerResettingLp`
exits the closed $2\varepsilon$-thickening of
`closure (boundedVariationCadlagSet p (2 * Real.sqrt (2 * N)))` has scaled logarithmic `limsup` at
most `-N`. -/
theorem limsup_compl_cthickening_boundedVariation_le {Ω : Type*} [MeasurableSpace Ω]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_meas : ∀ u : ℝ≥0, Measurable (ν u))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (hν0 : ∀ ω, ν 0 ω = 0)
    {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    limsup (fun n : ℕ ↦
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log
        ((P.map (rescaledWienerResettingLp p B ν hB_cont hν_mono hν_rc n))
          (Metric.cthickening (2 * ε)
            (closure (boundedVariationCadlagSet p (2 * Real.sqrt (2 * N)))))ᶜ)) atTop ≤
      (-N : EReal) := by
  let C_N : Set C(unitInterval, ℝ) := {f | cameronMartinRate f ≤ ENNReal.ofReal N}
  let U_ε : Set C(unitInterval, ℝ) := Metric.thickening ε C_N
  have hF_closed : IsClosed U_εᶜ := Metric.isOpen_thickening.isClosed_compl
  have hsub_event (n : ℕ) :
      rescaledWienerResettingLp p B ν hB_cont hν_mono hν_rc n ⁻¹'
        (Metric.cthickening (2 * ε)
          (closure (boundedVariationCadlagSet p (2 * Real.sqrt (2 * N)))))ᶜ ⊆
      rescaledBrownianPath B hB_cont n ⁻¹' U_εᶜ := by
    intro ω hω hw_in
    apply hω
    obtain ⟨f, hfC, hdist_wf⟩ := Metric.mem_thickening_iff.mp hw_in
    let τ := rescaledLastResetTime ν n ω
    let hat_f := resetTransformCadlag f
      (monotone_rescaledLastResetTime (hν_mono ω) (hν_rc ω) n)
      (rightContinuous_rescaledLastResetTime (hν_rc ω) n)
    have hhat_mem : cadlagToLp p hat_f ∈
        closure (boundedVariationCadlagSet p (2 * Real.sqrt (2 * N))) := by
      refine subset_closure ⟨hat_f, ?_, ?_, rfl⟩
      · change f 0 - f (τ 0) = 0
        dsimp only [τ]
        rw [rescaledLastResetTime_zero (hν0 ω), sub_self]
      · refine (eVariationOn_resetTransformCadlag_le f _ _).trans ?_
        calc 2 * eVariationOn (extendUnitInterval f) (Set.Icc (0 : ℝ) 1)
            ≤ 2 * ENNReal.ofReal (Real.sqrt (2 * N)) :=
              mul_le_mul_of_nonneg_left (eVariationOn_le_of_cameronMartinRate_le hN.le hfC)
                zero_le
          _ = ENNReal.ofReal (2 * Real.sqrt (2 * N)) := by
              rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have hd_lp : dist (rescaledWienerResettingLp p B ν hB_cont hν_mono hν_rc n ω)
        (cadlagToLp p hat_f) ≤ 2 * ε :=
      (dist_cadlagToLp_le_dist p _ _).trans
        ((dist_resetTransformCadlag_le _ f _ _).trans
          (mul_le_mul_of_nonneg_left hdist_wf.le zero_le_two))
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ hhat_mem hd_lp
  have hLDP_w := hasLDP_rescaledBrownian_continuous hB hB_meas hB_cont
  have hub := hLDP_w.upper_bound U_εᶜ hF_closed
  rw [← sInf_image] at hub
  have hinf_ge : ENNReal.ofReal N ≤ sInf (cameronMartinRate '' U_εᶜ) := by
    refine le_sInf ?_
    rintro _ ⟨g, hg, rfl⟩
    by_contra hlt
    exact hg (Metric.self_subset_thickening hε C_N (le_of_lt (not_le.mp hlt)))
  have hneg_le : -(↑(sInf (cameronMartinRate '' U_εᶜ)) : EReal) ≤ (-N : EReal) := by
    have hc := EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_ge)
    rwa [EReal.coe_ennreal_ofReal, max_eq_left hN.le] at hc
  have hcongr : limsup (fun n : ℕ ↦
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log
        ((P.map (rescaledWienerResettingLp p B ν hB_cont hν_mono hν_rc n))
          (Metric.cthickening (2 * ε)
            (closure (boundedVariationCadlagSet p (2 * Real.sqrt (2 * N)))))ᶜ)) atTop =
      limsup (fun n : ℕ ↦
        ((invSpeed (fun n : ℕ ↦ (n : ℝ)) n : ℝ) : EReal) * ENNReal.log
          ((P.map (rescaledWienerResettingLp p B ν hB_cont hν_mono hν_rc n))
            (Metric.cthickening (2 * ε)
              (closure (boundedVariationCadlagSet p (2 * Real.sqrt (2 * N)))))ᶜ)) atTop :=
    limsup_congr ((eventually_gt_atTop 0).mono fun n hn ↦
      (invSpeed_mul_log_eq_of_pos (Nat.cast_pos.mpr hn) _).symm)
  rw [hcongr]
  refine (limsup_le_limsup ((eventually_gt_atTop 0).mono fun n _ ↦ ?_)).trans
    (hub.trans hneg_le)
  have hm_xi := measurable_rescaledWienerResettingLp p hp_top hB_meas hB_cont hν_meas hν_mono
    hν_rc n
  have hm_w := measurable_rescaledBrownianPath hB_meas hB_cont n
  rw [Measure.map_apply hm_xi Metric.isClosed_cthickening.isOpen_compl.measurableSet,
    Measure.map_apply hm_w hF_closed.measurableSet]
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono (hsub_event n)))
    (EReal.coe_nonneg.mpr (invSpeed _ n).2)

private noncomputable def continuousGridApprox (m : ℕ) (w : C(unitInterval, ℝ)) :
    C(unitInterval, ℝ) where
  toFun t := w 0 + ∑ j : Fin (m + 1),
    (w (gridPt m (j.1 + 1)) - w (gridPt m j.1)) * tentWeight m j t
  continuous_toFun := by simp_rw [tentWeight_def]; fun_prop

private lemma continuousGridApprox_zero (m : ℕ) (w : C(unitInterval, ℝ)) :
    continuousGridApprox m w 0 = w 0 := by
  have htent0 : ∀ j : Fin (m + 1), tentWeight m j 0 = 0 := fun j ↦ by
    simp [tentWeight_def]
  simp [continuousGridApprox, htent0]

private lemma continuousGridApprox_eq_linOfGrid (m : ℕ) (w : C(unitInterval, ℝ))
    (t : unitInterval) :
    continuousGridApprox m w t = linOfGrid m (fun k : Fin (m + 2) ↦ w (gridPt m k.1)) t := by
  have h0 : gridPt m 0 = 0 := by ext; simp [gridPt_def]
  simp [continuousGridApprox, linOfGrid_apply, h0]

private lemma eVariationOn_continuousGridApprox_le (m : ℕ) (w : C(unitInterval, ℝ)) :
    eVariationOn (extendUnitInterval (continuousGridApprox m w)) (Set.Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal (2 * ((m : ℝ) + 1) * ‖w‖) := by
  refine iSup_le fun ⟨k, ⟨u, hu_mono, hu_mem⟩⟩ ↦ ?_
  have htent_mono (j : Fin (m + 1)) :
      Monotone fun i : ℕ ↦ tentWeight m j ⟨u i, hu_mem i⟩ := fun a b hab ↦ by
    simp only [tentWeight_def]
    have hm_nn : 0 ≤ (m : ℝ) + 1 := by positivity
    exact max_le_max le_rfl (min_le_min le_rfl
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (hu_mono hab) hm_nn) _))
  have hsum_real :
      ∑ i ∈ Finset.range k,
        |continuousGridApprox m w ⟨u (i + 1), hu_mem (i + 1)⟩ -
          continuousGridApprox m w ⟨u i, hu_mem i⟩| ≤
      2 * ((m : ℝ) + 1) * ‖w‖ := by
    calc ∑ i ∈ Finset.range k,
          |continuousGridApprox m w ⟨u (i + 1), hu_mem (i + 1)⟩ -
            continuousGridApprox m w ⟨u i, hu_mem i⟩|
        ≤ ∑ i ∈ Finset.range k, ∑ j : Fin (m + 1),
            |w (gridPt m (j.1 + 1)) - w (gridPt m j.1)| *
              (tentWeight m j ⟨u (i + 1), hu_mem (i + 1)⟩ -
                tentWeight m j ⟨u i, hu_mem i⟩) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hdiff : continuousGridApprox m w ⟨u (i + 1), hu_mem (i + 1)⟩ -
              continuousGridApprox m w ⟨u i, hu_mem i⟩ =
              ∑ j : Fin (m + 1), (w (gridPt m (j.1 + 1)) - w (gridPt m j.1)) *
                (tentWeight m j ⟨u (i + 1), hu_mem (i + 1)⟩ -
                  tentWeight m j ⟨u i, hu_mem i⟩) := by
            simp only [continuousGridApprox, ContinuousMap.coe_mk, add_sub_add_left_eq_sub,
              ← Finset.sum_sub_distrib, mul_sub]
          rw [hdiff]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (htent_mono j (Nat.le_succ i)))]
      _ = ∑ j : Fin (m + 1), |w (gridPt m (j.1 + 1)) - w (gridPt m j.1)| *
            (tentWeight m j ⟨u k, hu_mem k⟩ - tentWeight m j ⟨u 0, hu_mem 0⟩) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ tentWeight m j ⟨u i, hu_mem i⟩)]
      _ ≤ ∑ _ : Fin (m + 1), (2 * ‖w‖) * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_ ?_ ?_ (by positivity)
          · calc |w (gridPt m (j.1 + 1)) - w (gridPt m j.1)|
                ≤ |w (gridPt m (j.1 + 1))| + |w (gridPt m j.1)| := abs_sub _ _
              _ ≤ ‖w‖ + ‖w‖ := add_le_add (w.norm_coe_le_norm _) (w.norm_coe_le_norm _)
              _ = 2 * ‖w‖ := by ring
          · have hle1 : tentWeight m j ⟨u k, hu_mem k⟩ ≤ 1 :=
              max_le zero_le_one (min_le_left _ _)
            have hge0 : 0 ≤ tentWeight m j ⟨u 0, hu_mem 0⟩ := le_max_left _ _
            linarith
          · exact sub_nonneg.mpr (htent_mono j (Nat.zero_le k))
      _ = 2 * ((m : ℝ) + 1) * ‖w‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have heq : ∑ i ∈ Finset.range k,
      edist (extendUnitInterval (continuousGridApprox m w) (u (i + 1)))
        (extendUnitInterval (continuousGridApprox m w) (u i)) =
      ENNReal.ofReal (∑ i ∈ Finset.range k,
        |continuousGridApprox m w ⟨u (i + 1), hu_mem (i + 1)⟩ -
          continuousGridApprox m w ⟨u i, hu_mem i⟩|) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [extendUnitInterval_apply _ ⟨u (i + 1), hu_mem (i + 1)⟩,
      extendUnitInterval_apply _ ⟨u i, hu_mem i⟩, edist_dist, Real.dist_eq]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal hsum_real

private lemma dist_continuousGridApprox_le {m : ℕ} {w : C(unitInterval, ℝ)} {ε : ℝ}
    (hmod : ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ ((m : ℝ) + 1)⁻¹ → |w s - w t| ≤ ε) :
    dist w (continuousGridApprox m w) ≤ ε := by
  have hε0 : 0 ≤ ε :=
    (abs_nonneg (w 0 - w 0)).trans (hmod 0 0 (by rw [sub_self, abs_zero]; positivity))
  rw [ContinuousMap.dist_le hε0]
  intro t
  rw [continuousGridApprox_eq_linOfGrid]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let k0 : ℕ := min m ⌊((m : ℝ) + 1) * t.1⌋₊
  have hk0_lt : k0 < m + 1 := Nat.lt_succ_of_le (min_le_left _ _)
  have ht_ge : (gridPt m k0 : ℝ) ≤ t.1 := by
    rw [gridPt_coe hk0_lt.le, div_le_iff₀' hm_pos]
    calc (k0 : ℝ) ≤ (⌊((m : ℝ) + 1) * t.1⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      _ ≤ ((m : ℝ) + 1) * t.1 := Nat.floor_le (mul_nonneg hm_pos.le t.2.1)
  have ht_le : t.1 ≤ (gridPt m (k0 + 1) : ℝ) := by
    rw [gridPt_coe (Nat.succ_le_of_lt hk0_lt), le_div_iff₀' hm_pos]
    rcases le_total m ⌊((m : ℝ) + 1) * t.1⌋₊ with hm_le | hfl_le
    · have hk0_eq : k0 = m := min_eq_left hm_le
      rw [hk0_eq]; push_cast; nlinarith [t.2.2]
    · have hk0_eq : k0 = ⌊((m : ℝ) + 1) * t.1⌋₊ := min_eq_right hfl_le
      rw [hk0_eq]; push_cast
      exact (Nat.lt_floor_add_one (((m : ℝ) + 1) * t.1)).le
  have hlen : (gridPt m (k0 + 1) : ℝ) - (gridPt m k0 : ℝ) = ((m : ℝ) + 1)⁻¹ := by
    rw [gridPt_coe (Nat.succ_le_of_lt hk0_lt), gridPt_coe hk0_lt.le]
    push_cast; field_simp [hm_pos.ne']; ring
  let θ : ℝ := ((m : ℝ) + 1) * (t.1 - (gridPt m k0 : ℝ))
  have hθ0 : 0 ≤ θ := mul_nonneg hm_pos.le (sub_nonneg.mpr ht_ge)
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]
    have hdiff : t.1 - (gridPt m k0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by linarith
    calc ((m : ℝ) + 1) * (t.1 - (gridPt m k0 : ℝ))
        ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_left hdiff hm_pos.le
      _ = 1 := mul_inv_cancel₀ hm_pos.ne'
  have hlin_val : linOfGrid m (fun k : Fin (m + 2) ↦ w (gridPt m k.1)) t =
      (1 - θ) * w (gridPt m k0) + θ * w (gridPt m (k0 + 1)) := by
    rw [linOfGrid_apply]
    have htent_val (j : Fin (m + 1)) :
        tentWeight m j t = if j.1 < k0 then 1 else if j.1 = k0 then θ else 0 := by
      rw [tentWeight_def]
      split_ifs with hlt heq
      · have hge1 : 1 ≤ ((m : ℝ) + 1) * t.1 - (j.1 : ℝ) := by
          have hj1 : ((j.1 : ℝ) + 1) ≤ (k0 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have h1 : (k0 : ℝ) ≤ ((m : ℝ) + 1) * t.1 := by
            rw [gridPt_coe hk0_lt.le, div_le_iff₀' hm_pos] at ht_ge; linarith
          linarith
        rw [min_eq_left hge1, max_eq_right zero_le_one]
      · rw [heq]
        have heq_θ : ((m : ℝ) + 1) * t.1 - (k0 : ℝ) = θ := by
          dsimp only [θ]; rw [gridPt_coe hk0_lt.le]; field_simp [hm_pos.ne']
        rw [heq_θ, min_eq_right hθ1, max_eq_right hθ0]
      · have hgt : k0 + 1 ≤ j.1 := by omega
        have hle0 : ((m : ℝ) + 1) * t.1 - (j.1 : ℝ) ≤ 0 := by
          have hj_ge : ((k0 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast hgt
          have h2 : ((m : ℝ) + 1) * t.1 ≤ (k0 : ℝ) + 1 := by
            rw [gridPt_coe (Nat.succ_le_of_lt hk0_lt), le_div_iff₀' hm_pos] at ht_le
            push_cast at ht_le; linarith
          linarith
        rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
    simp_rw [htent_val]
    have hsplit : ∑ j : Fin (m + 1),
          (w (gridPt m (j.1 + 1)) - w (gridPt m j.1)) *
            (if j.1 < k0 then 1 else if j.1 = k0 then θ else 0) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < k0),
          (w (gridPt m (j.1 + 1)) - w (gridPt m j.1))) +
          (w (gridPt m (k0 + 1)) - w (gridPt m k0)) * θ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (m + 1) ↦ j.1 < k0)]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_filter.mp hj).2]
      · rw [Finset.sum_eq_single ⟨k0, hk0_lt⟩]
        · simp
        · intro j hj hne
          have hnot_lt : ¬ j.1 < k0 := (Finset.mem_filter.mp hj).2
          have hne_val : j.1 ≠ k0 := fun h ↦ hne (Fin.ext h)
          simp [hnot_lt, hne_val]
        · intro hnot
          exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_irrefl _⟩)
    have htele : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < k0),
        (w (gridPt m (j.1 + 1)) - w (gridPt m j.1)) =
        w (gridPt m k0) - w (gridPt m 0) := by
      let g_ext (i : ℕ) : ℝ := w (gridPt m (min i (m + 1)))
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < k0),
          (w (gridPt m (j.1 + 1)) - w (gridPt m j.1)) =
          ∑ i ∈ Finset.range k0, (g_ext (i + 1) - g_ext i) := by
        refine Finset.sum_nbij (fun j : Fin (m + 1) ↦ j.1)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_range.mp hi).trans hk0_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
          (fun j _ ↦ ?_)
        dsimp only [g_ext]
        rw [Nat.min_eq_left (Nat.succ_le_of_lt j.2), Nat.min_eq_left j.2.le]
      rw [hbij, Finset.sum_range_sub g_ext]
      dsimp only [g_ext]
      rw [Nat.min_eq_left hk0_lt.le, Nat.min_eq_left (Nat.zero_le _)]
    rw [hsplit, htele]
    ring
  rw [Real.dist_eq, hlin_val]
  have hd1 : |w t - w (gridPt m k0)| ≤ ε :=
    hmod t (gridPt m k0) (by rw [abs_of_nonneg (sub_nonneg.mpr ht_ge)]; linarith)
  have hd2 : |w t - w (gridPt m (k0 + 1))| ≤ ε :=
    hmod t (gridPt m (k0 + 1)) (by rw [abs_of_nonpos (sub_nonpos.mpr ht_le)]; linarith)
  have hcomb : w t - ((1 - θ) * w (gridPt m k0) + θ * w (gridPt m (k0 + 1))) =
      (1 - θ) * (w t - w (gridPt m k0)) + θ * (w t - w (gridPt m (k0 + 1))) := by ring
  rw [hcomb]
  calc |(1 - θ) * (w t - w (gridPt m k0)) + θ * (w t - w (gridPt m (k0 + 1)))|
      ≤ |(1 - θ) * (w t - w (gridPt m k0))| + |θ * (w t - w (gridPt m (k0 + 1)))| :=
        abs_add_le _ _
    _ = (1 - θ) * |w t - w (gridPt m k0)| + θ * |w t - w (gridPt m (k0 + 1))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * ε + θ * ε := add_le_add
        (mul_le_mul_of_nonneg_left hd1 (sub_nonneg.mpr hθ1))
        (mul_le_mul_of_nonneg_left hd2 hθ0)
    _ = ε := by ring

/-- **Exponential tightness of the rescaled Wiener process with resetting in $L^p([0, 1])$**
($1 \le p < \infty$, `wr1.tex` Section 3.1.1 and Remark 1):
the family of laws of `rescaledWienerResettingLp p B ν ... n` is exponentially tight at speed
$n \to +\infty$. -/
theorem isExponentiallyTight_rescaledWienerResetting_lp {Ω : Type*} [MeasurableSpace Ω]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_meas : ∀ u : ℝ≥0, Measurable (ν u))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (hν0 : ∀ ω, ν 0 ω = 0) :
    IsExponentiallyTight atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (rescaledWienerResettingLp p B ν hB_cont hν_mono hν_rc n)) := by
  rw [isExponentiallyTight_iff_forall_real]
  intro M
  obtain ⟨K_w, hKw_comp, hKw_bound⟩ := isExponentiallyTight_iff_forall_real.mp
    (isExponentiallyTight_rescaledBrownian_continuous hB hB_meas hB_cont) M
  let K0 : Set C(unitInterval, ℝ) := K_w ∩ {w | w 0 = 0}
  have hK0_comp : IsCompact K0 :=
    hKw_comp.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨B_norm, hB_pos, hB_norm⟩ := hK0_comp.isBounded.exists_pos_norm_le
  have hequi : ∀ l : ℕ, ∃ m : ℕ, ∀ w ∈ K0,
      ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ ((m : ℝ) + 1)⁻¹ →
        |w s - w t| ≤ (1 / 2 : ℝ) ^ (l + 2) := by
    intro l
    let η : ℝ := (1 / 2 : ℝ) ^ (l + 2)
    have hη : 0 < η := by positivity
    obtain ⟨centers, hfin, hcov⟩ :=
      Metric.totallyBounded_iff.mp hK0_comp.totallyBounded (η / 3) (by positivity)
    have hunif : ∀ c : C(unitInterval, ℝ), ∃ δ : ℝ, 0 < δ ∧
        ∀ s t : unitInterval, dist s t < δ → |c s - c t| < η / 3 := fun c ↦
      Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous c.continuous)
        (η / 3) (by positivity)
    choose δ_fn hδ_pos hδ_mod using hunif
    let s_fin : Finset C(unitInterval, ℝ) := hfin.toFinset
    have hpos_min : ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ s_fin, δ ≤ δ_fn c := by
      rcases s_fin.eq_empty_or_nonempty with hempty | hne
      · exact ⟨1, zero_lt_one, fun _ hc ↦ absurd hc (hempty ▸ Finset.notMem_empty _)⟩
      · exact ⟨s_fin.inf' hne δ_fn, (Finset.lt_inf'_iff hne).mpr fun c _ ↦ hδ_pos c,
          fun c hc ↦ Finset.inf'_le δ_fn hc⟩
    obtain ⟨δ, hδ, hδ_le⟩ := hpos_min
    obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
    refine ⟨m, fun w hw s t hst ↦ ?_⟩
    obtain ⟨c, hc_mem, hdist_wc⟩ := Set.mem_iUnion₂.mp (hcov hw)
    have hc_fin : c ∈ s_fin := hfin.mem_toFinset.mpr hc_mem
    have hinv_lt : ((m : ℝ) + 1)⁻¹ < δ := by
      rw [inv_lt_comm₀ (by positivity) hδ]; linarith [lt_add_one (m : ℝ)]
    have hst_lt : dist s t < δ_fn c :=
      (show dist s t ≤ ((m : ℝ) + 1)⁻¹ from hst).trans_lt (hinv_lt.trans_le (hδ_le c hc_fin))
    have hcs := hδ_mod c s t hst_lt
    have hwc_s : |w s - c s| < η / 3 :=
      (ContinuousMap.dist_apply_le_dist s).trans_lt (Metric.mem_ball.mp hdist_wc)
    have hwc_t : |c t - w t| < η / 3 := by
      rw [abs_sub_comm]
      exact (ContinuousMap.dist_apply_le_dist t).trans_lt (Metric.mem_ball.mp hdist_wc)
    calc |w s - w t|
        = |(w s - c s) + (c s - c t) + (c t - w t)| := by ring_nf
      _ ≤ |w s - c s| + |c s - c t| + |c t - w t| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add hwc_s.le hcs.le) hwc_t.le
      _ = η := by ring
  choose m_grid hm_grid using hequi
  let C_comp (l : ℕ) : Set (Lp ℝ p unitLebesgue) :=
    closure (boundedVariationCadlagSet p (4 * ((m_grid l : ℝ) + 1) * B_norm))
  have hC_comp (l : ℕ) : IsCompact (C_comp l) :=
    isCompact_closure_boundedVariationCadlagSet hp_top (by positivity)
  let K_lp : Set (Lp ℝ p unitLebesgue) :=
    ⋂ l : ℕ, Metric.cthickening (2 * (1 / 2 : ℝ) ^ (l + 2)) (C_comp l)
  have hK_closed : IsClosed K_lp := isClosed_iInter fun _ ↦ Metric.isClosed_cthickening
  have hK_tb : TotallyBounded K_lp := by
    rw [Metric.totallyBounded_iff]
    intro δ hδ
    obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by norm_num : (0 : ℝ) < 4))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hrad : 2 * (1 / 2 : ℝ) ^ (l + 2) < δ / 2 := by
      have hpow : 2 * (1 / 2 : ℝ) ^ (l + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ l := by ring
      linarith
    obtain ⟨net, hnet_fin, hnet_cov⟩ :=
      Metric.totallyBounded_iff.mp (hC_comp l).totallyBounded (δ / 2) (half_pos hδ)
    refine ⟨net, hnet_fin, fun u hu ↦ ?_⟩
    have hul : u ∈ Metric.thickening (δ / 2) (C_comp l) :=
      Metric.cthickening_subset_thickening' (half_pos hδ) hrad (C_comp l)
        (Set.mem_iInter.mp hu l)
    obtain ⟨v, hvC, hduv⟩ := Metric.mem_thickening_iff.mp hul
    obtain ⟨y, hy_net, hdyv⟩ := Set.mem_iUnion₂.mp (hnet_cov hvC)
    refine Set.mem_biUnion hy_net ?_
    rw [Metric.mem_ball] at hdyv ⊢
    linarith [dist_triangle u v y]
  have hK_comp : IsCompact K_lp :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hK_tb, hK_closed.isComplete⟩
  refine ⟨K_lp, hK_comp, ?_⟩
  refine (limsup_le_limsup ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)).trans_lt hKw_bound
  have hm_xi := measurable_rescaledWienerResettingLp p hp_top hB_meas hB_cont hν_meas hν_mono
    hν_rc n
  have hm_w := measurable_rescaledBrownianPath hB_meas hB_cont n
  rw [Measure.map_apply hm_xi hK_closed.isOpen_compl.measurableSet,
    Measure.map_apply hm_w hKw_comp.isClosed.isOpen_compl.measurableSet]
  have hsub_compl :
      rescaledWienerResettingLp p B ν hB_cont hν_mono hν_rc n ⁻¹' K_lpᶜ ⊆
        {ω | B 0 ω ≠ 0} ∪ (rescaledBrownianPath B hB_cont n ⁻¹' K_wᶜ) := by
    intro ω hω
    by_cases h0 : B 0 ω = 0
    · refine Or.inr fun hw_in ↦ hω (Set.mem_iInter.mpr fun l ↦ ?_)
      have hw0 : rescaledBrownianPath B hB_cont n ω 0 = 0 := by
        rw [rescaledBrownianPath_apply]
        have h0_eq : (⟨(n : ℝ) * (0 : unitInterval).1,
            mul_nonneg (Nat.cast_nonneg n) (0 : unitInterval).2.1⟩ : ℝ≥0) = (0 : ℝ≥0) := by
          ext; simp
        rw [h0_eq, h0, mul_zero]
      have hw_K0 : rescaledBrownianPath B hB_cont n ω ∈ K0 := ⟨hw_in, hw0⟩
      let f_l := continuousGridApprox (m_grid l) (rescaledBrownianPath B hB_cont n ω)
      let hat_f := resetTransformCadlag f_l
        (monotone_rescaledLastResetTime (hν_mono ω) (hν_rc ω) n)
        (rightContinuous_rescaledLastResetTime (hν_rc ω) n)
      have hhat_mem : cadlagToLp p hat_f ∈ C_comp l := by
        refine subset_closure ⟨hat_f, ?_, ?_, rfl⟩
        · change f_l 0 - f_l (rescaledLastResetTime ν n ω 0) = 0
          rw [rescaledLastResetTime_zero (hν0 ω), sub_self]
        · refine (eVariationOn_resetTransformCadlag_le f_l _ _).trans ?_
          have hvar_fl : eVariationOn (extendUnitInterval f_l) (Set.Icc (0 : ℝ) 1) ≤
              ENNReal.ofReal (2 * ((m_grid l : ℝ) + 1) * B_norm) :=
            (eVariationOn_continuousGridApprox_le (m_grid l) _).trans
              (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left (hB_norm _ hw_K0) (by positivity)))
          calc 2 * eVariationOn (extendUnitInterval f_l) (Set.Icc (0 : ℝ) 1)
              ≤ 2 * ENNReal.ofReal (2 * ((m_grid l : ℝ) + 1) * B_norm) := by gcongr
            _ = ENNReal.ofReal (4 * ((m_grid l : ℝ) + 1) * B_norm) := by
                rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
                congr 1; ring
      have hd_wf : dist (rescaledBrownianPath B hB_cont n ω) f_l ≤ (1 / 2 : ℝ) ^ (l + 2) :=
        dist_continuousGridApprox_le (hm_grid l _ hw_K0)
      have hd_lp : dist (rescaledWienerResettingLp p B ν hB_cont hν_mono hν_rc n ω)
          (cadlagToLp p hat_f) ≤ 2 * (1 / 2 : ℝ) ^ (l + 2) :=
        (dist_cadlagToLp_le_dist p _ _).trans
          ((dist_resetTransformCadlag_le _ f_l _ _).trans
            (mul_le_mul_of_nonneg_left hd_wf zero_le_two))
      exact Metric.mem_cthickening_of_dist_le _ _ _ _ hhat_mem hd_lp
    · exact Or.inl h0
  have hP_le : P (rescaledWienerResettingLp p B ν hB_cont hν_mono hν_rc n ⁻¹' K_lpᶜ) ≤
      P (rescaledBrownianPath B hB_cont n ⁻¹' K_wᶜ) := by
    calc P (rescaledWienerResettingLp p B ν hB_cont hν_mono hν_rc n ⁻¹' K_lpᶜ)
        ≤ P {ω | B 0 ω ≠ 0} + P (rescaledBrownianPath B hB_cont n ⁻¹' K_wᶜ) :=
          (measure_mono hsub_compl).trans (measure_union_le _ _)
      _ = P (rescaledBrownianPath B hB_cont n ⁻¹' K_wᶜ) := by
          rw [ae_iff.mp hB.eval_zero_ae_eq_zero, zero_add]
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hP_le)
    (EReal.coe_nonneg.mpr (invSpeed _ n).2)

/-- **Exponential tightness of the rescaled Wiener process with resetting in $L^1([0, 1])$**
(`wr1.tex` Section 3.1.1, lines 454–529):
the family of laws of `rescaledWienerResettingLpOne B ν ... n` is exponentially tight at speed
$n \to +\infty$. -/
theorem isExponentiallyTight_rescaledWienerResetting_lpOne {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_meas : ∀ u : ℝ≥0, Measurable (ν u))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (hν0 : ∀ ω, ν 0 ω = 0) :
    IsExponentiallyTight atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (rescaledWienerResettingLpOne B ν hB_cont hν_mono hν_rc n)) :=
  isExponentiallyTight_rescaledWienerResetting_lp 1 ENNReal.one_ne_top hB hB_meas hB_cont
    hν_meas hν_mono hν_rc hν0

end Papers.arxiv_2512_06325
