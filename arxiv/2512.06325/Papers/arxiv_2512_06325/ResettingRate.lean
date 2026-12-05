module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. V. Logachov, O. M. Logachova, A. A. Yambartsev, K. A. Zaykov, "Limit theorems for the Wiener
process with resetting", arXiv:2512.06325 (v1), https://arxiv.org/abs/2512.06325. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2512.06325/README.md. -/

public import Papers.arxiv_2512_06325.CadlagSpace
public import Papers.arxiv_2512_06325.CameronMartin
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Resetting Rate Functional, Excursion Representation, and Cantor Staircase Counterexample

This module defines the nonzero excursion support $M_f^\pm$ (`nonzeroIcc`, `nonzeroIoo`), the
repaired trajectory class $\widetilde{\mathbb{AC}}_0[0, 1]$ (`IsResettingAC0`), and the large
deviation rate functional $I(f)$ (`resettingRateCadlag`, `resettingRate`, `resettingRateLp`) for
the Wiener process with Poisson resetting (`\eqref{17-05-25-1}` of `wr1.tex`).

We establish:
1. Openness of the interior nonzero set `nonzeroIoo f` under the jump-to-zero condition
   $f(t^*) = 0$ at discontinuities, canonical normalization at $t = 1$ (`normalizeAtOne`), and
   almost-everywhere uniqueness of the excursion derivative on `nonzeroIoo f`.
2. The excursion integral formula $f(t) = \int_{a_t}^t \dot{f}(x)\,dx$ on connected components of
   `nonzeroIoo f`, the supremum bound $|f(t)| \le \int_{M_f^\pm} |\dot{f}(x)|\,dx$
   (`wr1.tex`, line 870), and the Cauchy–Schwarz inequality
   $f(t)^2 \le \mathfrak{m}(M_f^\pm) \int_{M_f^\pm} \dot{f}(x)^2\,dx$ (`\eqref{02.05.2}`,
   `wr1.tex` line 874).
3. Explicit evaluation on linear-ramp trajectories (`rampResettingCadlag`, `\eqref{07-06-25-1}`).
4. **Condition 3 Discrepancy (`wr1.tex`, lines 364–369)**: the literal text of Condition 3 of
   $\widetilde{\mathbb{AC}}_0[0, 1]$ requires absolute continuity only between pairs of consecutive
   discontinuities $t^* < t^{**}$, which holds vacuously when $f$ has fewer than two
   discontinuities. Using the Cantor–Lebesgue staircase (`cantorStaircase`), we prove that
   `cantorStaircase` satisfies `IsLiteralResettingAC0` with literal rate $\le \lambda < \infty$,
   violates `wr1.tex` line 870 ($1 = \sup |c| \not\le \int_{M_c^\pm} |\dot{c}| = 0$), and has true
   rate `resettingRate r (continuousToLpOne cantorStaircase) = ∞`.

## Main declarations

- `Papers.«arxiv-2512.06325».nonzeroIcc`, `Papers.«arxiv-2512.06325».nonzeroIoo`,
  `Papers.«arxiv-2512.06325».isOpen_nonzeroIoo`: nonzero support sets $M_f^\pm$ and openness.
- `Papers.«arxiv-2512.06325».normalizeAtOne`,
  `Papers.«arxiv-2512.06325».cadlagToLpOne_eq_imp_eq_of_continuousAt_one`: canonical left-limit
  regularization at $t = 1$ and uniqueness of regular càdlàg representatives in $L^1([0, 1])$.
- `Papers.«arxiv-2512.06325».IsResettingAC0`, `Papers.«arxiv-2512.06325».IsResettingL2Rep`,
  `Papers.«arxiv-2512.06325».resettingRateCadlag`, `Papers.«arxiv-2512.06325».resettingRate`,
  `Papers.«arxiv-2512.06325».resettingRateLp`: repaired $\widetilde{\mathbb{AC}}_0[0, 1]$ class and
  rate functionals on $\mathbb{D}[0, 1]$, $L^1([0, 1])$, and $L^p([0, 1])$.
- `Papers.«arxiv-2512.06325».abs_apply_le_setIntegral_nonzeroIoo`,
  `Papers.«arxiv-2512.06325».sq_apply_le_volume_mul_setIntegral_sq`: excursion supremum and
  Cauchy–Schwarz bounds (`wr1.tex` lines 870–875).
- `Papers.«arxiv-2512.06325».rampResettingCadlag`,
  `Papers.«arxiv-2512.06325».resettingRate_rampResettingCadlag`: linear ramp trajectories
  (`\eqref{07-06-25-1}`, `\eqref{02.05.8}`).
- `Papers.«arxiv-2512.06325».IsLiteralResettingAC0`,
  `Papers.«arxiv-2512.06325».literalResettingRate`, `Papers.«arxiv-2512.06325».cantorStaircase`,
  `Papers.«arxiv-2512.06325».isLiteralResettingAC0_cantorStaircase`,
  `Papers.«arxiv-2512.06325».literalResettingRate_cantorStaircase_le`,
  `Papers.«arxiv-2512.06325».not_isResettingAC0_cantorStaircase`,
  `Papers.«arxiv-2512.06325».resettingRate_cantorStaircase_eq_top`: Condition 3 counterexample
  witness.

## Source correspondence

- `wr1.tex` (`arXiv:2512.06325v1`):
  - Section 2 (`\label{dmr}`, lines 364–399): `IsResettingAC0`, `nonzeroIcc`, `resettingRate`,
    `resettingRateLp`.
  - Section 3.2 (lines 868–875, 909–919): `abs_apply_le_setIntegral_nonzeroIoo`,
    `sq_apply_le_volume_mul_setIntegral_sq`, `rampResettingCadlag`,
    `resettingRate_rampResettingCadlag`.

## Formalization notes

- `wr1.tex`, lines 364–369 ($\widetilde{\mathbb{AC}}_0[0, 1]$ Condition 3): requires absolute
  continuity only between pairs of consecutive discontinuities $t^* < t^{**}$, which is vacuous for
  continuous singular functions such as the Cantor–Lebesgue staircase (`cantorStaircase`). Repaired
  in `IsResettingAC0` by requiring interval-integral representation across every subinterval
  $(a, s]$ free of discontinuities; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_06325

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

/-! ### Nonzero Excursion Support $M_f^\pm$ -/

/-- Nonzero support $M_f^\pm = \{t \in [0, 1] : f(t) \ne 0\}$ of a càdlàg path
(`wr1.tex`, lines 373–376). -/
@[expose] def nonzeroIcc (f : CadlagUnitInterval) : Set ℝ :=
  {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, f ⟨x, hx⟩ ≠ 0}

/-- Interior nonzero support $\{t \in (0, 1) : f(t) \ne 0\}$ of a càdlàg path. -/
@[expose] def nonzeroIoo (f : CadlagUnitInterval) : Set ℝ :=
  {x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1, f ⟨x, hx.1.le, hx.2.le⟩ ≠ 0}

lemma nonzeroIoo_subset_Ioo (f : CadlagUnitInterval) :
    nonzeroIoo f ⊆ Set.Ioo (0 : ℝ) 1 :=
  fun _ ⟨hx, _⟩ ↦ hx

lemma nonzeroIcc_subset_Icc (f : CadlagUnitInterval) :
    nonzeroIcc f ⊆ Set.Icc (0 : ℝ) 1 :=
  fun _ ⟨hx, _⟩ ↦ hx

lemma nonzeroIoo_subset_nonzeroIcc (f : CadlagUnitInterval) :
    nonzeroIoo f ⊆ nonzeroIcc f :=
  fun _ ⟨hx, hne⟩ ↦ ⟨⟨hx.1.le, hx.2.le⟩, hne⟩

lemma nonzeroIcc_diff_nonzeroIoo_subset (f : CadlagUnitInterval) :
    nonzeroIcc f \ nonzeroIoo f ⊆ ({0, 1} : Set ℝ) := by
  intro x ⟨⟨hx, hne⟩, hnot⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · exact Or.inr rfl
    · exact absurd ⟨⟨hx0, hx1⟩, hne⟩ hnot

lemma nonzeroIoo_ae_eq_nonzeroIcc (f : CadlagUnitInterval) :
    nonzeroIoo f =ᵐ[volume] nonzeroIcc f := by
  have hnull : volume (nonzeroIcc f \ nonzeroIoo f) = 0 := by
    refine le_antisymm ((measure_mono (nonzeroIcc_diff_nonzeroIoo_subset f)).trans ?_) bot_le
    have hpair : ({0, 1} : Set ℝ) = {(0 : ℝ)} ∪ {1} := rfl
    rw [hpair]
    exact (measure_union_le _ _).trans_eq (by simp)
  have hcompl : (nonzeroIcc f \ nonzeroIoo f)ᶜ ∈ ae volume :=
    mem_ae_iff.mpr (by rwa [compl_compl])
  filter_upwards [hcompl] with x hx
  exact ⟨fun h ↦ nonzeroIoo_subset_nonzeroIcc f h,
    fun h ↦ Classical.byContradiction fun hnot ↦ hx ⟨h, hnot⟩⟩

@[simp]
theorem volume_nonzeroIcc_eq_volume_nonzeroIoo (f : CadlagUnitInterval) :
    volume (nonzeroIcc f) = volume (nonzeroIoo f) :=
  (measure_congr (nonzeroIoo_ae_eq_nonzeroIcc f)).symm

theorem setIntegral_nonzeroIcc_eq_nonzeroIoo (f : CadlagUnitInterval) (h : ℝ → ℝ) :
    ∫ x in nonzeroIcc f, h x = ∫ x in nonzeroIoo f, h x :=
  (setIntegral_congr_set (nonzeroIoo_ae_eq_nonzeroIcc f)).symm

/-- Under Condition 2 of $\widetilde{\mathbb{AC}}_0[0, 1]$ (`∀ t, ¬ ContinuousAt f t → f t = 0`),
the interior nonzero support `nonzeroIoo f` is an open subset of `ℝ`. -/
theorem isOpen_nonzeroIoo {f : CadlagUnitInterval}
    (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0) :
    IsOpen (nonzeroIoo f) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨hx, hne⟩
  let t : unitInterval := ⟨x, hx.1.le, hx.2.le⟩
  have hcont : ContinuousAt f t := by
    by_contra hnc; exact hne (hjump t hnc)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp hcont |f t| (abs_pos.mpr hne)
  let r : ℝ := min δ (min x (1 - x))
  have hr : 0 < r := lt_min hδ (lt_min hx.1 (sub_pos.mpr hx.2))
  refine ⟨r, hr, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hy_lt1 : |y - x| < δ := hy.trans_le (min_le_left _ _)
  have hy_lt2 : |y - x| < x :=
    hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hy_lt3 : |y - x| < 1 - x :=
    hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [abs_lt] at hy_lt2 hy_lt3
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨hyIoo, fun hy0 ↦ ?_⟩
  have hdist : dist (⟨y, hyIoo.1.le, hyIoo.2.le⟩ : unitInterval) t < δ := hy_lt1
  have hlt := hball hdist
  rw [Real.dist_eq, hy0, zero_sub, abs_neg] at hlt
  exact lt_irrefl _ hlt

/-! ### Canonical Regularization at $t = 1$ -/

/-- Canonical modification of `f : CadlagUnitInterval` at the right endpoint $t = 1$ so that
`normalizeAtOne f` agrees with `f` on $[0, 1)$ and equals $\lim_{s \uparrow 1} f(s)$ at $t = 1$. -/
noncomputable def normalizeAtOne (f : CadlagUnitInterval) : CadlagUnitInterval where
  toFun t :=
    if t < 1 then f t
    else (f.isCadlag.exists_tendsto_nhdsLT (zero_lt_one : (0 : unitInterval) < 1)).choose
  isCadlag := by
    let L1 : ℝ :=
      (f.isCadlag.exists_tendsto_nhdsLT (zero_lt_one : (0 : unitInterval) < 1)).choose
    have hL1 : Tendsto f (𝓝[<] (1 : unitInterval)) (𝓝 L1) :=
      (f.isCadlag.exists_tendsto_nhdsLT (zero_lt_one : (0 : unitInterval) < 1)).choose_spec
    refine ⟨fun t ht1 ↦ ?_, fun t ht0 ↦ ?_⟩
    · simp only [ht1, ↓reduceIte]
      refine (f.isCadlag.tendsto_nhdsGT ht1).congr' ?_
      have hopen : IsOpen (Set.Iio (1 : unitInterval)) := isOpen_Iio
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht1)] with s hs
      change f s = if s < 1 then f s else L1
      simp [show s < 1 from hs]
    · rcases lt_or_eq_of_le (show t ≤ 1 from unitInterval.le_one t) with ht1 | rfl
      · obtain ⟨L, hL⟩ := f.isCadlag.exists_tendsto_nhdsLT ht0
        refine ⟨L, hL.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs1 : s < 1 := lt_trans hs ht1
        change f s = if s < 1 then f s else L1
        simp [hs1]
      · refine ⟨L1, hL1.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
        change f s = if s < 1 then f s else L1
        simp [hs]

theorem normalizeAtOne_apply_of_lt_one (f : CadlagUnitInterval) {t : unitInterval} (ht : t < 1) :
    normalizeAtOne f t = f t := by
  change (if t < 1 then f t else _) = f t
  simp [ht]

theorem tendsto_nhdsLT_one_eq_normalizeAtOne (f : CadlagUnitInterval) :
    Tendsto f (𝓝[<] (1 : unitInterval)) (𝓝 (normalizeAtOne f 1)) := by
  have h1 : ¬ ((1 : unitInterval) < 1) := lt_irrefl 1
  let L1 : ℝ :=
    (f.isCadlag.exists_tendsto_nhdsLT (zero_lt_one : (0 : unitInterval) < 1)).choose
  have hval : normalizeAtOne f 1 = L1 := by
    change (if (1 : unitInterval) < 1 then f 1 else L1) = L1
    simp
  rw [hval]
  exact (f.isCadlag.exists_tendsto_nhdsLT (zero_lt_one : (0 : unitInterval) < 1)).choose_spec

theorem continuousAt_one_normalizeAtOne (f : CadlagUnitInterval) :
    ContinuousAt (normalizeAtOne f) 1 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_nhdsLT_one_eq_normalizeAtOne f) ε hε
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  rcases lt_or_eq_of_le (show s ≤ 1 from unitInterval.le_one s) with hs1 | rfl
  · rw [normalizeAtOne_apply_of_lt_one f hs1]
    exact hlt hs1 hs
  · simp [hε]

theorem continuousAt_normalizeAtOne_iff_of_lt_one (f : CadlagUnitInterval)
    {t : unitInterval} (ht : t < 1) :
    ContinuousAt (normalizeAtOne f) t ↔ ContinuousAt f t := by
  have heq : (normalizeAtOne f : unitInterval → ℝ) =ᶠ[𝓝 t] f := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s (hs : s < 1)
    exact normalizeAtOne_apply_of_lt_one f hs
  exact ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

@[simp]
theorem nonzeroIoo_normalizeAtOne (f : CadlagUnitInterval) :
    nonzeroIoo (normalizeAtOne f) = nonzeroIoo f := by
  ext x
  simp only [nonzeroIoo, Set.mem_ofPred_eq]
  refine exists_congr fun hx ↦ ?_
  have hlt : (⟨x, hx.1.le, hx.2.le⟩ : unitInterval) < 1 := Subtype.coe_lt_coe.mp hx.2
  rw [normalizeAtOne_apply_of_lt_one f hlt]

theorem cadlagToLp_normalizeAtOne (p : ℝ≥0∞) (f : CadlagUnitInterval) :
    cadlagToLp p (normalizeAtOne f) = cadlagToLp p f := by
  ext1
  have hnot1 : ∀ᵐ x ∂unitLebesgue, x ≠ 1 := by
    rw [ae_iff, unitLebesgue_def, Measure.restrict_apply' measurableSet_Icc]
    have hsub : {x : ℝ | ¬ x ≠ 1} ∩ Set.Icc (0 : ℝ) 1 ⊆ {(1 : ℝ)} :=
      fun x hx ↦ not_not.mp hx.1
    exact le_antisymm ((measure_mono hsub).trans_eq (measure_singleton 1)) bot_le
  filter_upwards [cadlagToLp_coeFn p (normalizeAtOne f), cadlagToLp_coeFn p f,
    ae_restrict_mem measurableSet_Icc, hnot1] with x h1 h2 hx hne1
  rw [h1, h2]
  have hlt : clampUnit x < 1 := by
    rw [clampUnit_of_mem hx]
    exact Subtype.coe_lt_coe.mp (lt_of_le_of_ne hx.2 hne1)
  exact normalizeAtOne_apply_of_lt_one f hlt

@[simp]
theorem cadlagToLpOne_normalizeAtOne (f : CadlagUnitInterval) :
    cadlagToLpOne (normalizeAtOne f) = cadlagToLpOne f :=
  cadlagToLp_normalizeAtOne 1 f

/-- Two càdlàg functions continuous at $t = 1$ that represent the same $L^1([0, 1])$ equivalence
class are equal everywhere on $[0, 1]$. -/
theorem cadlagToLpOne_eq_imp_eq_of_continuousAt_one {f g : CadlagUnitInterval}
    (hf1 : ContinuousAt f 1) (hg1 : ContinuousAt g 1)
    (hfg : cadlagToLpOne f = cadlagToLpOne g) : f = g := by
  ext t
  rcases lt_or_eq_of_le (show t ≤ 1 from unitInterval.le_one t) with ht | rfl
  · exact cadlagToLpOne_eq_imp_eq_of_lt_one hfg ht
  · let seq : ℕ → unitInterval := fun k ↦
      ⟨1 - 1 / ((k : ℝ) + 2), ⟨by
        have : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith
        linarith [div_le_one_of_le₀ this (by positivity)],
        by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]⟩⟩
    have hseq_lt (k : ℕ) : seq k < 1 := by
      change (seq k : ℝ) < 1
      dsimp only [seq]
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have hseq_tend : Tendsto seq atTop (𝓝 1) := by
      refine tendsto_subtype_rng.mpr ?_
      change Tendsto (fun k : ℕ ↦ (seq k : ℝ)) atTop (𝓝 1)
      have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun k ↦ by dsimp only [Function.comp_apply, one_div]; push_cast; ring_nf
      simpa [seq] using tendsto_const_nhds.sub hdiv
    exact tendsto_nhds_unique (hf1.tendsto.comp hseq_tend)
      ((hg1.tendsto.comp hseq_tend).congr fun k ↦
        (cadlagToLpOne_eq_imp_eq_of_lt_one hfg (hseq_lt k)).symm)

theorem normalizeAtOne_eq_of_cadlagToLpOne_eq {f g : CadlagUnitInterval}
    (hfg : cadlagToLpOne f = cadlagToLpOne g) :
    normalizeAtOne f = normalizeAtOne g :=
  cadlagToLpOne_eq_imp_eq_of_continuousAt_one
    (continuousAt_one_normalizeAtOne f) (continuousAt_one_normalizeAtOne g)
    (by rw [cadlagToLpOne_normalizeAtOne, cadlagToLpOne_normalizeAtOne, hfg])

lemma normalizeAtOne_jump_zero {f : CadlagUnitInterval}
    (hf0 : f 0 = 0) (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0) :
    normalizeAtOne f 0 = 0 ∧
      ∀ t : unitInterval, ¬ ContinuousAt (normalizeAtOne f) t → normalizeAtOne f t = 0 := by
  refine ⟨by rw [normalizeAtOne_apply_of_lt_one f zero_lt_one, hf0], fun t hnc ↦ ?_⟩
  rcases lt_or_eq_of_le (show t ≤ 1 from unitInterval.le_one t) with ht | rfl
  · rw [normalizeAtOne_apply_of_lt_one f ht]
    exact hjump t fun hc ↦ hnc ((continuousAt_normalizeAtOne_iff_of_lt_one f ht).mpr hc)
  · exact absurd (continuousAt_one_normalizeAtOne f) hnc

/-! ### Repaired Trajectory Class $\widetilde{\mathbb{AC}}_0[0, 1]$ and Excursion Calculus -/

/-- Repaired class $\widetilde{\mathbb{AC}}_0[0, 1]$ (`wr1.tex` lines 364–369, repaired for
Condition 3): càdlàg paths $f$ on $[0, 1]$ with $f(0) = 0$, $f(t^*) = 0$ at every discontinuity
$t^*$, and an integrable excursion derivative $g \in L^1([0, 1])$ such that
$f(s) - f(a) = \int_a^s g(x)\,dx$ across every subinterval $(a, s]$ free of discontinuities. -/
@[expose] def IsResettingAC0 (f : CadlagUnitInterval) : Prop :=
  f 0 = 0 ∧ (∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0) ∧
    ∃ g : ℝ → ℝ, IntegrableOn g (Set.Icc (0 : ℝ) 1) volume ∧
      ∀ a s : unitInterval, a ≤ s →
        (∀ u : unitInterval, a < u → u ≤ s → ContinuousAt f u) →
        f s - f a = ∫ x in a.1..s.1, g x

/-- Predicate that $g \in L^2([0, 1])$ is a valid excursion derivative for $f$ on every
discontinuity-free subinterval $(a, s]$. -/
@[expose] def IsResettingL2Rep (f : CadlagUnitInterval) (g : ℝ → ℝ) : Prop :=
  MemLp g 2 unitLebesgue ∧
    ∀ a s : unitInterval, a ≤ s →
      (∀ u : unitInterval, a < u → u ≤ s → ContinuousAt f u) →
      f s - f a = ∫ x in a.1..s.1, g x

/-- Equivalence of `IsResettingL2Rep` between `f` and `normalizeAtOne f`. -/
theorem isResettingL2Rep_normalizeAtOne_iff {f : CadlagUnitInterval} (g : ℝ → ℝ) :
    IsResettingL2Rep (normalizeAtOne f) g ↔ IsResettingL2Rep f g := by
  refine ⟨fun ⟨hg, hrep⟩ ↦ ⟨hg, fun a s has hcont ↦ ?_⟩,
    fun ⟨hg, hrep⟩ ↦ ⟨hg, fun a s has hcont ↦ ?_⟩⟩
  · rcases lt_or_eq_of_le (show s ≤ 1 from unitInterval.le_one s) with hs1 | rfl
    · have ha1 : a < 1 := lt_of_le_of_lt has hs1
      rw [← normalizeAtOne_apply_of_lt_one f hs1, ← normalizeAtOne_apply_of_lt_one f ha1]
      refine hrep a s has fun u hau hus ↦ ?_
      exact (continuousAt_normalizeAtOne_iff_of_lt_one f (lt_of_le_of_lt hus hs1)).mpr
        (hcont u hau hus)
    · rcases eq_or_lt_of_le has with rfl | ha1
      · simp
      · have hc1 : ContinuousAt f 1 := hcont 1 ha1 le_rfl
        have hf1 : normalizeAtOne f 1 = f 1 := by
          have hne_lt : NeBot (𝓝[<] (1 : unitInterval)) := by
            refine ⟨fun hbot ↦ ?_⟩
            obtain ⟨U, hU, h1U, hsub⟩ :=
              mem_nhdsWithin.mp (hbot ▸ Filter.empty_mem_iff_bot.mpr rfl)
            obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h1U)
            let w : unitInterval := ⟨max 0 (1 - min (1 / 2) (δ / 2)),
              ⟨le_max_left _ _, max_le zero_le_one (by
                have := lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ); linarith)⟩⟩
            have hw_lt : w < 1 := by
              change (w : ℝ) < 1
              exact max_lt zero_lt_one (by
                have := lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ); linarith)
            have hw_ball : w ∈ Metric.ball (1 : unitInterval) δ := by
              change |(w : ℝ) - 1| < δ
              have hw_ge : 1 - min (1 / 2) (δ / 2) ≤ (w : ℝ) := le_max_right _ _
              rw [abs_of_nonpos (sub_nonpos.mpr w.2.2)]
              linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]
            exact Set.notMem_empty w (hsub ⟨hball hw_ball, hw_lt⟩)
          exact tendsto_nhds_unique (tendsto_nhdsLT_one_eq_normalizeAtOne f)
            (hc1.tendsto.mono_left nhdsWithin_le_nhds)
        rw [← hf1, ← normalizeAtOne_apply_of_lt_one f ha1]
        refine hrep a 1 has fun u hau hus ↦ ?_
        rcases lt_or_eq_of_le (show u ≤ 1 from unitInterval.le_one u) with hu1 | rfl
        · exact (continuousAt_normalizeAtOne_iff_of_lt_one f hu1).mpr (hcont u hau hus)
        · exact continuousAt_one_normalizeAtOne f
  · rcases lt_or_eq_of_le (show s ≤ 1 from unitInterval.le_one s) with hs1 | rfl
    · have ha1 : a < 1 := lt_of_le_of_lt has hs1
      rw [normalizeAtOne_apply_of_lt_one f hs1, normalizeAtOne_apply_of_lt_one f ha1]
      refine hrep a s has fun u hau hus ↦ ?_
      exact (continuousAt_normalizeAtOne_iff_of_lt_one f (lt_of_le_of_lt hus hs1)).mp
        (hcont u hau hus)
    · rcases eq_or_lt_of_le has with rfl | ha1
      · simp
      · rw [normalizeAtOne_apply_of_lt_one f ha1]
        have hg1 : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume := integrableOn_of_memLp_two hg
        let seq : ℕ → unitInterval := fun k ↦
          ⟨1 - (1 - a.1) / ((k : ℝ) + 2), ⟨by
            have hdiv : (1 - a.1) / ((k : ℝ) + 2) ≤ 1 - a.1 :=
              div_le_self (sub_nonneg.mpr a.2.2) (by linarith)
            linarith [a.2.1],
            by
              have ha_lt : a.1 < 1 := Subtype.coe_lt_coe.mpr ha1
              have hpos : 0 < (1 - a.1) / ((k : ℝ) + 2) :=
                div_pos (sub_pos.mpr ha_lt) (by positivity)
              linarith⟩⟩
        have hseq_lt (k : ℕ) : seq k < 1 := by
          change (seq k : ℝ) < 1
          have ha_lt : a.1 < 1 := Subtype.coe_lt_coe.mpr ha1
          have hpos : 0 < (1 - a.1) / ((k : ℝ) + 2) :=
            div_pos (sub_pos.mpr ha_lt) (by positivity)
          dsimp only [seq]; linarith
        have hseq_gt (k : ℕ) : a ≤ seq k := by
          refine Subtype.coe_le_coe.mp ?_
          have ha_lt : a.1 < 1 := Subtype.coe_lt_coe.mpr ha1
          have hle : (1 - a.1) / ((k : ℝ) + 2) ≤ (1 - a.1) / 2 :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr ha_lt.le) (by norm_num) (by linarith)
          dsimp only [seq]; linarith
        have hseq_tend : Tendsto seq atTop (𝓝[<] 1) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr ?_,
            Eventually.of_forall hseq_lt⟩
          change Tendsto (fun k : ℕ ↦ (seq k : ℝ)) atTop (𝓝 1)
          have hdiv : Tendsto (fun k : ℕ ↦ (1 - a.1) * (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
            have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
                fun k ↦ by dsimp only [Function.comp_apply, one_div]; push_cast; ring_nf
            simpa using tendsto_const_nhds.mul h0
          simpa [seq, div_eq_mul_inv] using tendsto_const_nhds.sub hdiv
        have hstep (k : ℕ) : f (seq k) - f a = ∫ x in a.1..(seq k).1, g x := by
          refine hrep a (seq k) (hseq_gt k) fun u hau hus ↦ ?_
          have hu1 : u < 1 := lt_of_le_of_lt hus (hseq_lt k)
          exact (continuousAt_normalizeAtOne_iff_of_lt_one f hu1).mp
            (hcont u hau (unitInterval.le_one u))
        have hLHS : Tendsto (fun k : ℕ ↦ f (seq k) - f a) atTop
            (𝓝 (normalizeAtOne f 1 - f a)) :=
          ((tendsto_nhdsLT_one_eq_normalizeAtOne f).comp hseq_tend).sub tendsto_const_nhds
        have hRHS : Tendsto (fun k : ℕ ↦ ∫ x in a.1..(seq k).1, g x) atTop
            (𝓝 (∫ x in a.1..(1 : ℝ), g x)) := by
          have hint_cont : ContinuousOn (fun y : ℝ ↦ ∫ x in a.1..y, g x) (Set.Icc 0 1) := by
            have hint01 : IntervalIntegrable g volume 0 1 :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
                (hg1.mono_set Set.Ioc_subset_Icc_self)
            have hcont0 := intervalIntegral.continuousOn_primitive_interval' hint01
              (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 1)
            rw [Set.uIcc_of_le zero_le_one] at hcont0
            refine (hcont0.sub
              (continuousOn_const (c := ∫ x in (0 : ℝ)..a.1, g x))).congr fun y hy ↦ ?_
            rw [Pi.sub_apply, eq_sub_iff_add_eq']
            have hi1 : IntervalIntegrable g volume 0 a.1 :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le a.2.1).mpr
                (hg1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right a.2.2)))
            have hi2 : IntervalIntegrable g volume a.1 y :=
              intervalIntegrable_iff.mpr (hg1.mono_set
                (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc a.2 hy)))
            exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          have hval_tend : Tendsto (fun k : ℕ ↦ (seq k).1) atTop
              (𝓝[Set.Icc 0 1] (1 : ℝ)) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨continuous_subtype_val.continuousAt.tendsto.comp
                (tendsto_nhdsWithin_iff.mp hseq_tend).1,
               Eventually.of_forall fun k ↦ (seq k).2⟩
          exact (hint_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hval_tend
        exact tendsto_nhds_unique hLHS (hRHS.congr fun k ↦ (hstep k).symm)

/-- Any two $L^2([0, 1])$ excursion derivatives for `f` agree almost everywhere on
`nonzeroIoo f` (by the Lebesgue Differentiation Theorem on open neighborhoods inside
`nonzeroIoo f`). -/
theorem ae_eq_on_nonzeroIoo_of_isResettingL2Rep {f : CadlagUnitInterval}
    (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0) {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsResettingL2Rep f g₁) (h₂ : IsResettingL2Rep f g₂) :
    g₁ =ᵐ[volume.restrict (nonzeroIoo f)] g₂ := by
  have hi1 : IntervalIntegrable g₁ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((integrableOn_of_memLp_two h₁.1).mono_set Set.Ioc_subset_Icc_self)
  have hi2 : IntervalIntegrable g₂ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((integrableOn_of_memLp_two h₂.1).mono_set Set.Ioc_subset_Icc_self)
  have hopen := isOpen_nonzeroIoo hjump
  rw [EventuallyEq, ae_restrict_iff' hopen.measurableSet]
  filter_upwards [hi1.ae_hasDerivAt_integral, hi2.ae_hasDerivAt_integral] with x hx1 hx2 hxU
  have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := nonzeroIoo_subset_Ioo f hxU
  have hxIcc : x ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]; exact ⟨hxIoo.1.le, hxIoo.2.le⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hxU
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  let c : ℝ := x - r
  have hcU : c ∈ nonzeroIoo f := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have : c - x = -r := by dsimp only [c]; ring
    rw [this, abs_neg, abs_of_pos hr]
    dsimp only [r]; linarith)
  have hcIoo : c ∈ Set.Ioo (0 : ℝ) 1 := nonzeroIoo_subset_Ioo f hcU
  have hcIcc : c ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]; exact ⟨hcIoo.1.le, hcIoo.2.le⟩
  have hd1 := hx1 hxIcc c hcIcc
  have hd2 := hx2 hxIcc c hcIcc
  have heq : (fun y : ℝ ↦ ∫ t in c..y, g₁ t) =ᶠ[𝓝 x] (fun y : ℝ ↦ ∫ t in c..y, g₂ t) := by
    filter_upwards [Ioo_mem_nhds (by dsimp only [c]; linarith : c < x)
      (by linarith : x < x + r)] with y hy
    have hy_sub : ∀ z ∈ Set.Icc c y, z ∈ nonzeroIoo f := fun z hz ↦ by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by dsimp only [c, r] at *; linarith [hz.1],
        by dsimp only [c, r] at *; linarith [hz.2, hy.2]⟩
    have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
      nonzeroIoo_subset_Ioo f (hy_sub y ⟨hy.1.le, le_rfl⟩)
    let aPt : unitInterval := ⟨c, hcIoo.1.le, hcIoo.2.le⟩
    let sPt : unitInterval := ⟨y, hyIoo.1.le, hyIoo.2.le⟩
    have has : aPt ≤ sPt := Subtype.coe_le_coe.mp hy.1.le
    have hcont : ∀ u : unitInterval, aPt < u → u ≤ sPt → ContinuousAt f u := by
      intro u hau hus
      have huU : u.1 ∈ nonzeroIoo f :=
        hy_sub u.1 ⟨(Subtype.coe_lt_coe.mp hau).le, Subtype.coe_le_coe.mp hus⟩
      obtain ⟨_, hne⟩ := huU
      by_contra hnc; exact hne (hjump u hnc)
    change (∫ t in c..y, g₁ t) = ∫ t in c..y, g₂ t
    rw [← h₁.2 aPt sPt has hcont, ← h₂.2 aPt sPt has hcont]
  exact (hd1.congr_of_eventuallyEq heq.symm).unique hd2

/-- Excursion representation on connected components of `nonzeroIoo f`: for every point
$t \in (0, 1)$ with $f(t) \ne 0$, there exists a left excursion endpoint $a_t \in [0, t)$ such that
$(a_t, t] \subseteq \mathrm{nonzeroIoo}(f)$ and $f(t) = \int_{a_t}^t g(x)\,dx$. -/
theorem exists_excursion_left_endpoint {f : CadlagUnitInterval}
    (hf0 : f 0 = 0) (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0)
    {g : ℝ → ℝ} (_hg : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume)
    (hrep : ∀ a s : unitInterval, a ≤ s →
      (∀ u : unitInterval, a < u → u ≤ s → ContinuousAt f u) →
      f s - f a = ∫ x in a.1..s.1, g x)
    {t : unitInterval} (ht0 : 0 < t) (ht1 : t < 1) (hne : f t ≠ 0) :
    ∃ a : ℝ, 0 ≤ a ∧ a < t.1 ∧ Set.Ioc a t.1 ⊆ nonzeroIoo f ∧
      f t = ∫ x in a..t.1, g x := by
  have hopen := isOpen_nonzeroIoo hjump
  have htU : t.1 ∈ nonzeroIoo f :=
    ⟨⟨Subtype.coe_lt_coe.mpr ht0, Subtype.coe_lt_coe.mpr ht1⟩, hne⟩
  let S : Set ℝ := {a : ℝ | 0 ≤ a ∧ a ≤ t.1 ∧ Set.Ioo a t.1 ⊆ nonzeroIoo f}
  have htS : t.1 ∈ S := ⟨t.2.1, le_rfl, by simp⟩
  have hbdd : BddBelow S := ⟨0, fun _ ha ↦ ha.1⟩
  let a : ℝ := sInf S
  have ha0 : 0 ≤ a := le_csInf ⟨t.1, htS⟩ fun _ hb ↦ hb.1
  have hat_lt : a < t.1 := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t.1 htU
    let b : ℝ := max 0 (t.1 - δ / 2)
    have hb_lt : b < t.1 := max_lt (Subtype.coe_lt_coe.mpr ht0) (by linarith)
    have hbS : b ∈ S := by
      refine ⟨le_max_left _ _, hb_lt.le, fun x hx ↦ hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hxb : t.1 - δ / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
      exact ⟨by linarith, by linarith [hx.2]⟩
    exact (csInf_le hbdd hbS).trans_lt hb_lt
  have hIoo_sub : Set.Ioo a t.1 ⊆ nonzeroIoo f := by
    intro x hx
    obtain ⟨b, hbS, hbx⟩ := exists_lt_of_csInf_lt ⟨t.1, htS⟩ hx.1
    exact hbS.2.2 ⟨hbx, hx.2⟩
  have ha_notU : a ∉ nonzeroIoo f := by
    intro haU
    have haIoo : a ∈ Set.Ioo (0 : ℝ) 1 := nonzeroIoo_subset_Ioo f haU
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen a haU
    let c : ℝ := max 0 (a - δ / 2)
    have hc_lt : c < a := max_lt haIoo.1 (by linarith)
    have hcS : c ∈ S := by
      refine ⟨le_max_left _ _, (hc_lt.trans hat_lt).le, fun x hx ↦ ?_⟩
      rcases lt_or_ge a x with hax | hxa
      · exact hIoo_sub ⟨hax, hx.2⟩
      · refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hxc : a - δ / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
        exact ⟨by linarith, by linarith⟩
    exact not_lt_of_ge (csInf_le hbdd hcS) hc_lt
  let aPt : unitInterval := ⟨a, ha0, (hat_lt.trans (Subtype.coe_lt_coe.mpr ht1)).le⟩
  have hfa : f aPt = 0 := by
    rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
    · have haPt0 : aPt = 0 := Subtype.ext ha_eq.symm
      rw [haPt0, hf0]
    · by_contra hfa_ne
      exact ha_notU ⟨⟨ha_pos, hat_lt.trans (Subtype.coe_lt_coe.mpr ht1)⟩, hfa_ne⟩
  have hIoc_sub : Set.Ioc a t.1 ⊆ nonzeroIoo f := by
    intro x hx
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · exact hIoo_sub ⟨hx.1, hlt⟩
    · exact htU
  have hcont : ∀ u : unitInterval, aPt < u → u ≤ t → ContinuousAt f u := by
    intro u hau hut
    have huU : u.1 ∈ nonzeroIoo f :=
      hIoc_sub ⟨Subtype.coe_lt_coe.mp hau, Subtype.coe_le_coe.mp hut⟩
    obtain ⟨_, hu_ne⟩ := huU
    by_contra hnc; exact hu_ne (hjump u hnc)
  have hdiff := hrep aPt t (Subtype.coe_le_coe.mp hat_lt.le) hcont
  rw [hfa, sub_zero] at hdiff
  exact ⟨a, ha0, hat_lt, hIoc_sub, hdiff⟩

/-- Supremum bound on `wr1.tex` line 870: for every $f \in \widetilde{\mathbb{AC}}_0[0, 1]$ with
integrable excursion derivative $g$, $|f(t)| \le \int_{M_f^\pm} |g(x)|\,dx$ for all
$t \in [0, 1]$. -/
theorem abs_apply_le_setIntegral_nonzeroIoo {f : CadlagUnitInterval}
    (hf0 : f 0 = 0) (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume)
    (hrep : ∀ a s : unitInterval, a ≤ s →
      (∀ u : unitInterval, a < u → u ≤ s → ContinuousAt f u) →
      f s - f a = ∫ x in a.1..s.1, g x)
    (t : unitInterval) :
    |f t| ≤ ∫ x in nonzeroIoo f, |g x| := by
  have hg_abs : IntegrableOn (fun x ↦ |g x|) (nonzeroIoo f) volume :=
    IntegrableOn.mono_set hg.abs ((nonzeroIoo_subset_Ioo f).trans Set.Ioo_subset_Icc_self)
  have hlt1 : ∀ s : unitInterval, s < 1 → |f s| ≤ ∫ x in nonzeroIoo f, |g x| := by
    intro s hs1
    by_cases hs_ne : f s = 0
    · rw [hs_ne, abs_zero]
      exact setIntegral_nonneg (isOpen_nonzeroIoo hjump).measurableSet fun _ _ ↦ abs_nonneg _
    · have hs0 : 0 < s := by
        rcases eq_or_lt_of_le (show (0 : unitInterval) ≤ s from unitInterval.nonneg s) with
            hs_eq | hpos
        · exact absurd (hs_eq ▸ hf0) hs_ne
        · exact hpos
      obtain ⟨a, _, hat, hsub, hft⟩ :=
        exists_excursion_left_endpoint hf0 hjump hg hrep hs0 hs1 hs_ne
      rw [hft, intervalIntegral.integral_of_le hat.le]
      refine abs_integral_le_integral_abs.trans ?_
      exact setIntegral_mono_set hg_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall hsub)
  rcases lt_or_eq_of_le (show t ≤ 1 from unitInterval.le_one t) with ht1 | rfl
  · exact hlt1 t ht1
  · by_cases hf1 : f 1 = 0
    · rw [hf1, abs_zero]
      exact setIntegral_nonneg (isOpen_nonzeroIoo hjump).measurableSet fun _ _ ↦ abs_nonneg _
    · have hc1 : ContinuousAt f 1 := by
        by_contra hnc; exact hf1 (hjump 1 hnc)
      let seq : ℕ → unitInterval := fun k ↦
        ⟨1 - 1 / ((k : ℝ) + 2), ⟨by
          have : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith
          linarith [div_le_one_of_le₀ this (by positivity)],
          by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]⟩⟩
      have hseq_lt (k : ℕ) : seq k < 1 := by
        change (seq k : ℝ) < 1
        dsimp only [seq]
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
      have hseq_tend : Tendsto seq atTop (𝓝 1) := by
        refine tendsto_subtype_rng.mpr ?_
        change Tendsto (fun k : ℕ ↦ (seq k : ℝ)) atTop (𝓝 1)
        have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun k ↦ by dsimp only [Function.comp_apply, one_div]; push_cast; ring_nf
        simpa [seq] using tendsto_const_nhds.sub hdiv
      exact le_of_tendsto (hc1.tendsto.abs.comp hseq_tend)
        (Eventually.of_forall fun k ↦ hlt1 (seq k) (hseq_lt k))

/-- Equation `(02.05.2)` (`wr1.tex`, line 874): for every $f \in \widetilde{\mathbb{AC}}_0[0, 1]$
with $L^2([0, 1])$ excursion derivative $g$,
$f(t)^2 \le \mathfrak{m}(M_f^\pm) \int_{M_f^\pm} g(x)^2\,dx$ for all $t \in [0, 1]$. -/
theorem sq_apply_le_volume_mul_setIntegral_sq {f : CadlagUnitInterval}
    (hf0 : f 0 = 0) (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0)
    {g : ℝ → ℝ} (hrep : IsResettingL2Rep f g) (t : unitInterval) :
    f t ^ 2 ≤ (volume (nonzeroIcc f)).toReal * ∫ x in nonzeroIcc f, g x ^ 2 := by
  rw [volume_nonzeroIcc_eq_volume_nonzeroIoo, setIntegral_nonzeroIcc_eq_nonzeroIoo]
  have hopen := isOpen_nonzeroIoo hjump
  have hsubIcc : nonzeroIoo f ⊆ Set.Icc (0 : ℝ) 1 :=
    (nonzeroIoo_subset_Ioo f).trans Set.Ioo_subset_Icc_self
  have hg1 : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume := integrableOn_of_memLp_two hrep.1
  have hg2 : IntegrableOn (fun x ↦ g x ^ 2) (nonzeroIoo f) volume :=
    (integrableOn_sq_of_memLp hrep.1).mono_set hsubIcc
  have hvol_lt : volume (nonzeroIoo f) < ∞ :=
    lt_of_le_of_lt (measure_mono hsubIcc) (by simp [Real.volume_Icc])
  have habs := abs_apply_le_setIntegral_nonzeroIoo hf0 hjump hg1 hrep.2 t
  let V : ℝ := (volume (nonzeroIoo f)).toReal
  let E : ℝ := ∫ x in nonzeroIoo f, g x ^ 2
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hE_nn : 0 ≤ E := setIntegral_nonneg hopen.measurableSet fun _ _ ↦ sq_nonneg _
  suffices hle_sqrt : |f t| ≤ Real.sqrt (V * E) by
    calc f t ^ 2 = |f t| ^ 2 := (sq_abs _).symm
      _ ≤ Real.sqrt (V * E) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle_sqrt 2
      _ = V * E := Real.sq_sqrt (mul_nonneg hV_nn hE_nn)
  rcases eq_or_lt_of_le hV_nn with hV0 | hVpos
  · have hnull : volume (nonzeroIoo f) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hV0.symm |>.resolve_right hvol_lt.ne
    have hint0 : ∫ x in nonzeroIoo f, |g x| = 0 := setIntegral_measure_zero _ hnull
    rw [← hV0, zero_mul, Real.sqrt_zero]
    exact le_antisymm (habs.trans_eq hint0) (abs_nonneg _) |> le_of_eq
  · rcases eq_or_lt_of_le hE_nn with hE0 | hEpos
    · rw [← hE0, mul_zero, Real.sqrt_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let c : ℝ := V / (2 * ε)
      have hc : 0 < c := div_pos hVpos (by positivity)
      have hpw : ∫ x in nonzeroIoo f, |g x| ≤
          (c / 2) * E + V / (2 * c) := by
        calc ∫ x in nonzeroIoo f, |g x|
            ≤ ∫ x in nonzeroIoo f, ((c / 2) * g x ^ 2 + 1 / (2 * c)) := by
              refine setIntegral_mono_on (IntegrableOn.mono_set hg1.abs hsubIcc)
                ((hg2.const_mul (c / 2)).add (integrableOn_const (hs := hvol_lt.ne)))
                hopen.measurableSet fun x _ ↦ ?_
              have hsq : 0 ≤ (c * |g x| - 1) ^ 2 := sq_nonneg _
              have hgsq : |g x| ^ 2 = g x ^ 2 := sq_abs _
              have hlin : 2 * c * |g x| ≤ c ^ 2 * g x ^ 2 + 1 := by nlinarith
              rw [← le_div_iff₀' (by positivity : 0 < 2 * c)] at hlin
              refine hlin.trans_eq ?_
              field_simp [hc.ne']
          _ = (c / 2) * E + V / (2 * c) := by
              rw [integral_add (hg2.const_mul (c / 2)) (integrableOn_const (hs := hvol_lt.ne)),
                integral_const_mul, setIntegral_const, Measure.real, smul_eq_mul]
              dsimp only [V, E]; ring
      have hsimpl : (c / 2) * E + V / (2 * c) = ε := by
        rw [← hE0, mul_zero, zero_add]
        dsimp only [c]; field_simp [hVpos.ne', hε.ne']
      exact habs.trans (hpw.trans_eq hsimpl)
    · let c : ℝ := Real.sqrt (V / E)
      have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hVpos hEpos)
      have hpw : ∫ x in nonzeroIoo f, |g x| ≤ (c / 2) * E + V / (2 * c) := by
        calc ∫ x in nonzeroIoo f, |g x|
            ≤ ∫ x in nonzeroIoo f, ((c / 2) * g x ^ 2 + 1 / (2 * c)) := by
              refine setIntegral_mono_on (IntegrableOn.mono_set hg1.abs hsubIcc)
                ((hg2.const_mul (c / 2)).add (integrableOn_const (hs := hvol_lt.ne)))
                hopen.measurableSet fun x _ ↦ ?_
              have hsq : 0 ≤ (c * |g x| - 1) ^ 2 := sq_nonneg _
              have hgsq : |g x| ^ 2 = g x ^ 2 := sq_abs _
              have hlin : 2 * c * |g x| ≤ c ^ 2 * g x ^ 2 + 1 := by nlinarith
              rw [← le_div_iff₀' (by positivity : 0 < 2 * c)] at hlin
              refine hlin.trans_eq ?_
              field_simp [hc.ne']
          _ = (c / 2) * E + V / (2 * c) := by
              rw [integral_add (hg2.const_mul (c / 2)) (integrableOn_const (hs := hvol_lt.ne)),
                integral_const_mul, setIntegral_const, Measure.real, smul_eq_mul]
              dsimp only [V, E]; ring
      have hid : (c / 2) * E + V / (2 * c) = Real.sqrt (V * E) := by
        have h1 : (c / 2) * E + V / (2 * c) = c * E := by
          field_simp [hc.ne']
          nlinarith [Real.sq_sqrt (div_nonneg hV_nn hE_nn), mul_div_cancel₀ V hEpos.ne']
        rw [h1, show c * E = Real.sqrt (V / E * E ^ 2) by
          rw [Real.sqrt_mul (div_nonneg hV_nn hE_nn), Real.sqrt_sq hE_nn]]
        congr 1; field_simp [hEpos.ne']
      exact habs.trans (hpw.trans_eq hid)

/-! ### Rate Functionals on $\mathbb{D}[0, 1]$, $L^1([0, 1])$, and $L^p([0, 1])$ -/

/-- Resetting rate functional on càdlàg paths (`\eqref{17-05-25-1}` of `wr1.tex`):
$\lambda \mathfrak{m}(M_f^\pm) + \frac{1}{2}\int_{M_f^\pm} \dot{f}(t)^2\,dt$ for
$f \in \widetilde{\mathbb{AC}}_0[0, 1]$ with $L^2$ excursion derivative, and $\infty$ otherwise. -/
@[expose] noncomputable def resettingRateCadlag (r : ℝ≥0) (f : CadlagUnitInterval) : ℝ≥0∞ :=
  @ite _ (f 0 = 0 ∧ (∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0))
    (Classical.propDecidable _)
    (⨅ (g : ℝ → ℝ) (_ : IsResettingL2Rep f g),
      (r : ℝ≥0∞) * volume (nonzeroIcc f) +
        ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x in nonzeroIcc f, g x ^ 2))
    ⊤

theorem resettingRateCadlag_def (r : ℝ≥0) (f : CadlagUnitInterval) :
    resettingRateCadlag r f =
      @ite _ (f 0 = 0 ∧ (∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0))
        (Classical.propDecidable _)
        (⨅ (g : ℝ → ℝ) (_ : IsResettingL2Rep f g),
          (r : ℝ≥0∞) * volume (nonzeroIcc f) +
            ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x in nonzeroIcc f, g x ^ 2))
        ⊤ := rfl

/-- Exact closed-form evaluation of `resettingRateCadlag r f` for any valid $L^2([0, 1])$
excursion derivative `g`. -/
theorem resettingRateCadlag_eq_of_isResettingL2Rep (r : ℝ≥0) {f : CadlagUnitInterval}
    (hf0 : f 0 = 0) (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0)
    {g : ℝ → ℝ} (hg : IsResettingL2Rep f g) :
    resettingRateCadlag r f =
      (r : ℝ≥0∞) * volume (nonzeroIcc f) +
        ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x in nonzeroIcc f, g x ^ 2) := by
  have hcond : f 0 = 0 ∧ (∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0) := ⟨hf0, hjump⟩
  rw [resettingRateCadlag]
  split_ifs
  refine le_antisymm (iInf₂_le g hg) (le_iInf₂ fun g' hg' ↦ ?_)
  have hae := ae_eq_on_nonzeroIoo_of_isResettingL2Rep hjump hg hg'
  have hint_eq : ∫ x in nonzeroIcc f, g x ^ 2 = ∫ x in nonzeroIcc f, g' x ^ 2 := by
    rw [setIntegral_nonzeroIcc_eq_nonzeroIoo, setIntegral_nonzeroIcc_eq_nonzeroIoo]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  rw [hint_eq]

theorem isResettingAC0_of_resettingRateCadlag_lt_top {r : ℝ≥0} {f : CadlagUnitInterval}
    (hf : resettingRateCadlag r f < ⊤) : IsResettingAC0 f := by
  rw [resettingRateCadlag] at hf
  split_ifs at hf with hcond
  · obtain ⟨g, hlt⟩ := iInf_lt_iff.mp hf
    obtain ⟨hg, _⟩ := iInf_lt_iff.mp hlt
    exact ⟨hcond.1, hcond.2, g, integrableOn_of_memLp_two hg.1, hg.2⟩
  · exact absurd hf (lt_irrefl ⊤)

theorem resettingRateCadlag_normalizeAtOne_of_jump (r : ℝ≥0) {f : CadlagUnitInterval}
    (hf0 : f 0 = 0) (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0) :
    resettingRateCadlag r (normalizeAtOne f) = resettingRateCadlag r f := by
  have hcond_f : f 0 = 0 ∧ (∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0) := ⟨hf0, hjump⟩
  have hcond_n := normalizeAtOne_jump_zero hf0 hjump
  have hLHS : resettingRateCadlag r (normalizeAtOne f) =
      ⨅ (g : ℝ → ℝ) (_ : IsResettingL2Rep (normalizeAtOne f) g),
        (r : ℝ≥0∞) * volume (nonzeroIcc (normalizeAtOne f)) +
          ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x in nonzeroIcc (normalizeAtOne f), g x ^ 2) := by
    rw [resettingRateCadlag]; split_ifs; rfl
  have hRHS : resettingRateCadlag r f =
      ⨅ (g : ℝ → ℝ) (_ : IsResettingL2Rep f g),
        (r : ℝ≥0∞) * volume (nonzeroIcc f) +
          ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x in nonzeroIcc f, g x ^ 2) := by
    rw [resettingRateCadlag]; split_ifs; rfl
  rw [hLHS, hRHS]
  have hval_eq (g : ℝ → ℝ) :
      (r : ℝ≥0∞) * volume (nonzeroIcc (normalizeAtOne f)) +
          ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x in nonzeroIcc (normalizeAtOne f), g x ^ 2) =
        (r : ℝ≥0∞) * volume (nonzeroIcc f) +
          ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x in nonzeroIcc f, g x ^ 2) := by
    rw [volume_nonzeroIcc_eq_volume_nonzeroIoo, volume_nonzeroIcc_eq_volume_nonzeroIoo,
      setIntegral_nonzeroIcc_eq_nonzeroIoo, setIntegral_nonzeroIcc_eq_nonzeroIoo,
      nonzeroIoo_normalizeAtOne]
  refine le_antisymm
    (le_iInf₂ fun g hg ↦ (iInf₂_le g
      ((isResettingL2Rep_normalizeAtOne_iff g).mpr hg)).trans_eq (hval_eq g))
    (le_iInf₂ fun g hg ↦ (iInf₂_le g
      ((isResettingL2Rep_normalizeAtOne_iff g).mp hg)).trans_eq (hval_eq g).symm)

/-- **Resetting LDP Rate Functional (`\eqref{17-05-25-1}` of Theorem 1, `wr1.tex` lines 382–390)**
on $L^1([0, 1])$, defined via contraction of `resettingRateCadlag r` along `cadlagToLpOne`. -/
@[expose] noncomputable def resettingRate (r : ℝ≥0) : Lp ℝ 1 unitLebesgue → ℝ≥0∞ :=
  contractedRate cadlagToLpOne (resettingRateCadlag r)

theorem resettingRate_def (r : ℝ≥0) :
    resettingRate r = contractedRate cadlagToLpOne (resettingRateCadlag r) := rfl

/-- **Resetting LDP Rate Functional on $L^p([0, 1])$** (`1 ≤ p`, Remark 1, `wr1.tex`
lines 392–399). -/
@[expose] noncomputable def resettingRateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ≥0)
    (u : Lp ℝ p unitLebesgue) : ℝ≥0∞ :=
  resettingRate r (lpToLpOne p u)

/-- Exact evaluation of `resettingRate r` on `cadlagToLpOne f` for any càdlàg path `f` satisfying
$f(0) = 0$ and $f(t^*) = 0$ at discontinuities. -/
theorem resettingRate_cadlagToLpOne (r : ℝ≥0) {f : CadlagUnitInterval}
    (hf0 : f 0 = 0) (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0) :
    resettingRate r (cadlagToLpOne f) = resettingRateCadlag r f := by
  refine le_antisymm contractedRate_le (le_contractedRate_iff.mpr fun h h_eq ↦ ?_)
  by_cases hcond : h 0 = 0 ∧ (∀ t : unitInterval, ¬ ContinuousAt h t → h t = 0)
  · rw [← resettingRateCadlag_normalizeAtOne_of_jump r hcond.1 hcond.2,
      ← resettingRateCadlag_normalizeAtOne_of_jump r hf0 hjump,
      normalizeAtOne_eq_of_cadlagToLpOne_eq h_eq]
  · have hh_top : resettingRateCadlag r h = ⊤ := by
      rw [resettingRateCadlag]; split_ifs; rfl
    rw [hh_top]
    exact le_top

@[simp]
theorem resettingRate_zero (r : ℝ≥0) : resettingRate r 0 = 0 := by
  have h0_eq : (0 : Lp ℝ 1 unitLebesgue) = cadlagToLpOne 0 := by
    ext1
    filter_upwards [Lp.coeFn_zero ℝ 1 unitLebesgue, cadlagToLpOne_coeFn 0] with x h1 h2
    rw [h1, h2]; rfl
  rw [h0_eq, resettingRate_cadlagToLpOne r rfl (fun t hnc ↦ absurd
    (continuous_const.continuousAt (x := t)) hnc)]
  have hrep0 : IsResettingL2Rep 0 0 := ⟨MemLp.zero, fun _ _ _ _ ↦ by simp⟩
  rw [resettingRateCadlag_eq_of_isResettingL2Rep r rfl
    (fun t hnc ↦ absurd (continuous_const.continuousAt (x := t)) hnc) hrep0]
  have hemp : nonzeroIcc 0 = ∅ := by ext x; simp [nonzeroIcc]
  simp [hemp]

/-- Every continuous trajectory $w \in C([0, 1], \mathbb{R})$ with $w(0) = 0$ satisfies
`resettingRate r (continuousToLpOne w) ≤`
`(r : ℝ≥0∞) * volume (nonzeroIcc ...) + cameronMartinRate w`.
In particular `resettingRate r (continuousToLpOne w) ≤ r + cameronMartinRate w`. -/
theorem resettingRate_continuousToLpOne_le (r : ℝ≥0) (w : C(unitInterval, ℝ)) (hw0 : w 0 = 0) :
    resettingRate r (continuousToLpOne w) ≤
      (r : ℝ≥0∞) * volume (nonzeroIcc (CadlagUnitInterval.ofContinuous w)) +
        cameronMartinRate w := by
  rw [← cadlagToLpOne_ofContinuous,
    resettingRate_cadlagToLpOne r hw0 (fun t hnc ↦ absurd (w.continuous.continuousAt (x := t)) hnc)]
  rcases eq_top_or_lt_top (cameronMartinRate w) with htop | hlt
  · simp [htop]
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt' : cameronMartinRate w < cameronMartinRate w + ε :=
      ENNReal.lt_add_right hlt.ne (ENNReal.coe_pos.mpr hε).ne'
    conv_lhs at hlt' => rw [cameronMartinRate_def]
    obtain ⟨g, hlt1⟩ := iInf_lt_iff.mp hlt'
    obtain ⟨⟨hg2, hw_rep⟩, hlt2⟩ := iInf_lt_iff.mp hlt1
    have hgi1 : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume := integrableOn_of_memLp_two hg2
    have hrep_w : IsResettingL2Rep (CadlagUnitInterval.ofContinuous w) g := by
      refine ⟨hg2, fun a s has _ ↦ ?_⟩
      change w s - w a = ∫ x in a.1..s.1, g x
      rw [hw_rep s, hw_rep a, sub_eq_iff_eq_add']
      have hi1 : IntervalIntegrable g volume 0 a.1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le a.2.1).mpr
          (hgi1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right a.2.2)))
      have hi2 : IntervalIntegrable g volume a.1 s.1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (Subtype.coe_le_coe.mpr has)).mpr
          (hgi1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc a.2.1 s.2.2)))
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    rw [resettingRateCadlag_eq_of_isResettingL2Rep r hw0
      (fun t hnc ↦ absurd (w.continuous.continuousAt (x := t)) hnc) hrep_w]
    have hmono : ∫ x in nonzeroIcc (CadlagUnitInterval.ofContinuous w), g x ^ 2 ≤
        ∫ x in Set.Icc (0 : ℝ) 1, g x ^ 2 :=
      setIntegral_mono_set (integrableOn_sq_of_memLp hg2)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (nonzeroIcc_subset_Icc _))
    have hle_energy :
        ENNReal.ofReal ((1 / 2 : ℝ) *
          ∫ x in nonzeroIcc (CadlagUnitInterval.ofContinuous w), g x ^ 2) ≤
        cameronMartinRate w + ε :=
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmono (by positivity))).trans hlt2.le
    calc (r : ℝ≥0∞) * volume (nonzeroIcc (CadlagUnitInterval.ofContinuous w)) +
            ENNReal.ofReal ((1 / 2 : ℝ) *
              ∫ x in nonzeroIcc (CadlagUnitInterval.ofContinuous w), g x ^ 2)
        ≤ (r : ℝ≥0∞) * volume (nonzeroIcc (CadlagUnitInterval.ofContinuous w)) +
            (cameronMartinRate w + ε) := add_le_add le_rfl hle_energy
      _ = (r : ℝ≥0∞) * volume (nonzeroIcc (CadlagUnitInterval.ofContinuous w)) +
            cameronMartinRate w + ε := (add_assoc _ _ _).symm

/-! ### Explicit Ramp Trajectories (`\eqref{07-06-25-1}`, `\eqref{02.05.8}`) -/

/-- Continuous linear-ramp trajectory (`\eqref{07-06-25-1}` of `wr1.tex`, lines 909–911):
$f(t) = 0$ on $[0, s]$ and $f(t) = k (t - s)$ on $[s, 1]$ (`s ∈ [0, 1)`). -/
@[expose] noncomputable def rampResettingContinuous (s k : ℝ) : C(unitInterval, ℝ) where
  toFun t := k * max 0 (t.1 - s)
  continuous_toFun := by fun_prop

/-- Càdlàg linear-ramp trajectory (`\eqref{07-06-25-1}` of `wr1.tex`). -/
@[expose] noncomputable def rampResettingCadlag (s k : ℝ) : CadlagUnitInterval :=
  CadlagUnitInterval.ofContinuous (rampResettingContinuous s k)

@[simp]
theorem rampResettingCadlag_apply (s k : ℝ) (t : unitInterval) :
    rampResettingCadlag s k t = k * max 0 (t.1 - s) := rfl

/-- Exact rate evaluation on linear-ramp trajectories (`\eqref{02.05.8}`, `wr1.tex`
lines 914–919): for $s \in [0, 1)$ and $k \ne 0$,
$I(f_{s, k}) = \lambda (1 - s) + \frac{k^2}{2}(1 - s)$. -/
theorem resettingRate_rampResettingCadlag (r : ℝ≥0) {s k : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hk : k ≠ 0) :
    resettingRate r (cadlagToLpOne (rampResettingCadlag s k)) =
      ENNReal.ofReal ((r : ℝ) * (1 - s) + k ^ 2 / 2 * (1 - s)) := by
  have hf0 : rampResettingCadlag s k 0 = 0 := by
    change k * max 0 ((0 : ℝ) - s) = 0
    rw [max_eq_left (by linarith), mul_zero]
  have hjump : ∀ t : unitInterval, ¬ ContinuousAt (rampResettingCadlag s k) t →
      rampResettingCadlag s k t = 0 :=
    fun t hnc ↦ absurd ((rampResettingContinuous s k).continuous.continuousAt (x := t)) hnc
  rw [resettingRate_cadlagToLpOne r hf0 hjump]
  let g : ℝ → ℝ := (Set.Ioc s 1).indicator (fun _ ↦ k)
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ioc
  have hg_lp : MemLp g 2 unitLebesgue := by
    refine MemLp.of_bound hg_meas.aestronglyMeasurable |k|
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Ioc s 1 <;> simp [g, hx]
  have hrep : IsResettingL2Rep (rampResettingCadlag s k) g := by
    refine ⟨hg_lp, fun a u hau _ ↦ ?_⟩
    have hauR : a.1 ≤ u.1 := Subtype.coe_le_coe.mpr hau
    rw [intervalIntegral.integral_of_le hauR, rampResettingCadlag_apply, rampResettingCadlag_apply]
    have hset : ∫ x in Set.Ioc a.1 u.1, g x =
        k * (volume (Set.Ioc s 1 ∩ Set.Ioc a.1 u.1)).toReal := by
      have hind : ∫ x in Set.Ioc a.1 u.1, (Set.Ioc s 1).indicator (fun _ ↦ k) x =
          ∫ _ in Set.Ioc s 1 ∩ Set.Ioc a.1 u.1, k := by
        rw [← Measure.restrict_restrict measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc]
        rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_comm]
      rw [hind, setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
    rw [hset]
    have hinter : Set.Ioc s 1 ∩ Set.Ioc a.1 u.1 = Set.Ioc (max s a.1) u.1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff]
      exact ⟨fun ⟨⟨h1, _⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, h3⟩, h4⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3.trans u.2.2⟩, ⟨h2, h3⟩⟩⟩
    rw [hinter, Real.volume_Ioc]
    rcases le_total s a.1 with hsa | has_lt
    · rw [max_eq_right hsa, ENNReal.toReal_ofReal (sub_nonneg.mpr hauR),
        max_eq_right (by linarith : 0 ≤ u.1 - s), max_eq_right (by linarith : 0 ≤ a.1 - s)]
      ring
    · rw [max_eq_left has_lt, max_eq_left (by linarith : a.1 - s ≤ 0)]
      rcases le_total s u.1 with hsu | hus
      · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hsu), max_eq_right (sub_nonneg.mpr hsu)]; ring
      · rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero,
          max_eq_left (by linarith : u.1 - s ≤ 0)]; ring
  rw [resettingRateCadlag_eq_of_isResettingL2Rep r hf0 hjump hrep]
  have hsupp : nonzeroIoo (rampResettingCadlag s k) = Set.Ioo s 1 := by
    ext x; simp only [nonzeroIoo, Set.mem_ofPred_eq, Set.mem_Ioo, rampResettingCadlag_apply]
    refine ⟨fun ⟨hx, hne⟩ ↦ ⟨?_, hx.2⟩, fun ⟨hxs, hx1⟩ ↦ ⟨⟨hs0.trans_lt hxs, hx1⟩, ?_⟩⟩
    · by_contra hle
      have hmax : max (0 : ℝ) (x - s) = 0 := max_eq_left (by linarith)
      exact hne (by simp [hmax])
    · rw [max_eq_right (by linarith : 0 ≤ x - s)]
      exact mul_ne_zero hk (by linarith)
  rw [volume_nonzeroIcc_eq_volume_nonzeroIoo, setIntegral_nonzeroIcc_eq_nonzeroIoo, hsupp,
    Real.volume_Ioo]
  have hint_sq : ∫ x in Set.Ioo s 1, g x ^ 2 = k ^ 2 * (1 - s) := by
    have hcongr : ∫ x in Set.Ioo s 1, g x ^ 2 = ∫ _ in Set.Ioo s 1, k ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        simp [g, Set.Ioo_subset_Ioc_self hx]
    rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]
  rw [hint_sq, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg r),
    ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg r) (by linarith)) (by positivity)]
  congr 1; ring

/-! ### Condition 3 Discrepancy: Literal $\widetilde{\mathbb{AC}}_0[0, 1]$ vs. Cantor Staircase -/

/-- Literal transcription of $\widetilde{\mathbb{AC}}_0[0, 1]$ from `wr1.tex`, lines 364–369:
Condition 3 is quantified only over pairs of consecutive points of discontinuity $t^* < t^{**}$. -/
@[expose] def IsLiteralResettingAC0 (f : CadlagUnitInterval) : Prop :=
  f 0 = 0 ∧ (∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0) ∧
    ∀ t₁ t₂ : unitInterval, t₁ < t₂ → ¬ ContinuousAt f t₁ → ¬ ContinuousAt f t₂ →
      (∀ u : unitInterval, t₁ < u → u < t₂ → ContinuousAt f u) →
      ∀ ε > 0, ∀ s < t₂, t₁ ≤ s →
        AbsolutelyContinuousOnInterval (extendUnitInterval f) t₁.1 s.1

/-- Literal rate functional using `IsLiteralResettingAC0` and the pointwise derivative
`deriv (extendUnitInterval f)` (`wr1.tex`, lines 382–390). -/
@[expose] noncomputable def literalResettingRateCadlag (r : ℝ≥0) (f : CadlagUnitInterval) :
    ℝ≥0∞ :=
  @ite _ (IsLiteralResettingAC0 f) (Classical.propDecidable _)
    ((r : ℝ≥0∞) * volume (nonzeroIcc f) +
      ENNReal.ofReal
        ((1 / 2 : ℝ) * ∫ x in nonzeroIcc f, deriv (extendUnitInterval f) x ^ 2))
    ⊤

/-- Literal $L^1([0, 1])$ rate functional induced by `literalResettingRateCadlag r`. -/
@[expose] noncomputable def literalResettingRate (r : ℝ≥0) : Lp ℝ 1 unitLebesgue → ℝ≥0∞ :=
  contractedRate cadlagToLpOne (literalResettingRateCadlag r)

/-- The Cantor–Lebesgue staircase restricted to $[0, 1]$ as a continuous path in
$C([0, 1], \mathbb{R})$. -/
noncomputable def cantorStaircase : C(unitInterval, ℝ) where
  toFun t := TauCeti.cantorFunction t.1
  continuous_toFun := TauCeti.continuous_cantorFunction.comp continuous_subtype_val

@[simp]
theorem cantorStaircase_zero : cantorStaircase 0 = 0 :=
  TauCeti.cantorFunction_zero

@[simp]
theorem cantorStaircase_one : cantorStaircase 1 = 1 :=
  TauCeti.cantorFunction_one

/-- `cantorStaircase` satisfies the literal definition `IsLiteralResettingAC0` of `wr1.tex`
lines 364–369 because it vanishes at $0$ and is continuous everywhere on $[0, 1]$ (making
Conditions 2 and 3 vacuously true). -/
theorem isLiteralResettingAC0_cantorStaircase :
    IsLiteralResettingAC0 (CadlagUnitInterval.ofContinuous cantorStaircase) := by
  refine ⟨cantorStaircase_zero, fun t hnc ↦ ?_, fun t₁ _ _ hnc1 _ _ _ _ _ _ _ ↦ ?_⟩
  · exact absurd (cantorStaircase.continuous.continuousAt (x := t)) hnc
  · exact absurd (cantorStaircase.continuous.continuousAt (x := t₁)) hnc1

/-- Almost everywhere on $(0, 1)$, the pointwise derivative of `extendUnitInterval cantorStaircase`
equals $0$, hence `cantorStaircase` violates the inequality $|f(1)| \le \int_{M_f^\pm} |\dot{f}|$
used in `wr1.tex` line 870. -/
theorem ae_deriv_extendUnitInterval_cantorStaircase_eq_zero :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      deriv (extendUnitInterval cantorStaircase) x = 0 := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [TauCeti.ae_hasDerivAt_cantorFunction] with x hx hxIoo
  have heq : extendUnitInterval cantorStaircase =ᶠ[𝓝 x] TauCeti.cantorFunction := by
    filter_upwards [Ioo_mem_nhds hxIoo.1 hxIoo.2] with y hy
    exact extendUnitInterval_apply cantorStaircase ⟨y, hy.1.le, hy.2.le⟩
  exact (hx.congr_of_eventuallyEq heq).deriv

/-- Under `literalResettingRate r`, `cantorStaircase` is assigned finite rate at most
$r < \infty$. -/
theorem literalResettingRate_cantorStaircase_le (r : ℝ≥0) :
    literalResettingRate r (continuousToLpOne cantorStaircase) ≤ (r : ℝ≥0∞) := by
  rw [← cadlagToLpOne_ofContinuous]
  refine contractedRate_le.trans ?_
  have hcond := isLiteralResettingAC0_cantorStaircase
  have hopen_lit : literalResettingRateCadlag r
      (CadlagUnitInterval.ofContinuous cantorStaircase) =
      (r : ℝ≥0∞) * volume (nonzeroIcc (CadlagUnitInterval.ofContinuous cantorStaircase)) +
        ENNReal.ofReal ((1 / 2 : ℝ) *
          ∫ x in nonzeroIcc (CadlagUnitInterval.ofContinuous cantorStaircase),
            deriv (extendUnitInterval
              (CadlagUnitInterval.ofContinuous cantorStaircase)) x ^ 2) := by
    rw [literalResettingRateCadlag]; split_ifs; rfl
  rw [hopen_lit]
  have hint0 :
      ∫ x in nonzeroIcc (CadlagUnitInterval.ofContinuous cantorStaircase),
        deriv (extendUnitInterval (CadlagUnitInterval.ofContinuous cantorStaircase)) x ^ 2 = 0 := by
    rw [setIntegral_nonzeroIcc_eq_nonzeroIoo]
    have hae : ∀ᵐ x ∂volume.restrict
        (nonzeroIoo (CadlagUnitInterval.ofContinuous cantorStaircase)),
        deriv (extendUnitInterval cantorStaircase) x ^ 2 = 0 := by
      have hsub := nonzeroIoo_subset_Ioo (CadlagUnitInterval.ofContinuous cantorStaircase)
      refine (ae_restrict_of_ae_restrict_of_subset hsub
        ae_deriv_extendUnitInterval_cantorStaircase_eq_zero).mono fun x hx ↦ ?_
      rw [hx, zero_pow two_ne_zero]
    exact (integral_congr_ae hae).trans (by simp)
  rw [hint0, mul_zero, ENNReal.ofReal_zero, add_zero]
  have hvol_le : volume (nonzeroIcc (CadlagUnitInterval.ofContinuous cantorStaircase)) ≤ 1 :=
    (measure_mono (nonzeroIcc_subset_Icc _)).trans_eq (by simp [Real.volume_Icc])
  exact (mul_le_mul_of_nonneg_left hvol_le bot_le).trans_eq (mul_one _)

/-- `cantorStaircase` does NOT belong to the repaired class `IsResettingAC0`. -/
theorem not_isResettingAC0_cantorStaircase :
    ¬ IsResettingAC0 (CadlagUnitInterval.ofContinuous cantorStaircase) := by
  rintro ⟨_, _, g, hg, hrep⟩
  have hi : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hg.mono_set Set.Ioc_subset_Icc_self)
  have hftc : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.cantorFunction y = ∫ t in (0 : ℝ)..y, g t := by
    intro y hy
    have h := hrep 0 ⟨y, hy⟩ (unitInterval.nonneg _)
      (fun u _ _ ↦ cantorStaircase.continuous.continuousAt (x := u))
    simpa [cantorStaircase] using h
  have hae0 : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1), g x = 0 := by
    have hnot1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by simp [ae_iff]
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hi.ae_hasDerivAt_integral, TauCeti.ae_hasDerivAt_cantorFunction,
      hnot1] with x hx1 hx2 hne1 hxIoc
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hne1⟩
    have hxIcc : x ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨hxIoo.1.le, hxIoo.2.le⟩
    have h0Icc : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩
    have hd1 := hx1 hxIcc 0 h0Icc
    have heq : (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, g t) =ᶠ[𝓝 x] TauCeti.cantorFunction := by
      filter_upwards [Ioo_mem_nhds hxIoo.1 hxIoo.2] with y hy
      exact (hftc y ⟨hy.1.le, hy.2.le⟩).symm
    exact ((hx2.congr_of_eventuallyEq heq).unique hd1).symm
  have hint0 : ∫ x in Set.Ioc (0 : ℝ) 1, g x = 0 :=
    (integral_congr_ae hae0).trans (by simp)
  have h1 := hftc 1 ⟨zero_le_one, le_rfl⟩
  rw [TauCeti.cantorFunction_one, intervalIntegral.integral_of_le zero_le_one, hint0] at h1
  norm_num at h1

/-- Under the repaired rate functional `resettingRate r`, `cantorStaircase` has infinite rate
`⊤` (`∞`), contrasting sharply with `literalResettingRate_cantorStaircase_le`. -/
theorem resettingRate_cantorStaircase_eq_top (r : ℝ≥0) :
    resettingRate r (continuousToLpOne cantorStaircase) = ⊤ := by
  rw [← cadlagToLpOne_ofContinuous,
    resettingRate_cadlagToLpOne r cantorStaircase_zero
      (fun t hnc ↦ absurd (cantorStaircase.continuous.continuousAt (x := t)) hnc)]
  by_contra hne_top
  exact not_isResettingAC0_cantorStaircase
    (isResettingAC0_of_resettingRateCadlag_lt_top (lt_top_iff_ne_top.mpr hne_top))

/-! ### Connected Excursion Components of `nonzeroIoo` -/

/-- Left endpoint of the maximal excursion component of `nonzeroIoo f` containing $t$. -/
@[expose] noncomputable def excursionLeft (f : CadlagUnitInterval) (t : unitInterval) : ℝ :=
  sInf {a : ℝ | 0 ≤ a ∧ a ≤ t.1 ∧ Set.Ioo a t.1 ⊆ nonzeroIoo f}

/-- Right endpoint of the maximal excursion component of `nonzeroIoo f` containing $t$. -/
@[expose] noncomputable def excursionRight (f : CadlagUnitInterval) (t : unitInterval) : ℝ :=
  sSup {b : ℝ | t.1 ≤ b ∧ b ≤ 1 ∧ Set.Ioo t.1 b ⊆ nonzeroIoo f}

/-- Structural properties of the maximal excursion interval
`(excursionLeft f t, excursionRight f t)` for $t \in (0, 1)$ with $f(t) \ne 0$. -/
theorem excursion_interval_props {f : CadlagUnitInterval}
    (hf0 : f 0 = 0) (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0)
    {t : unitInterval} (htU : t.1 ∈ nonzeroIoo f) :
    0 ≤ excursionLeft f t ∧ excursionLeft f t < t.1 ∧
      t.1 < excursionRight f t ∧ excursionRight f t ≤ 1 ∧
      Set.Ioo (excursionLeft f t) (excursionRight f t) ⊆ nonzeroIoo f ∧
      excursionLeft f t ∉ nonzeroIoo f ∧ excursionRight f t ∉ nonzeroIoo f ∧
      ∀ ha : excursionLeft f t ∈ Set.Icc (0 : ℝ) 1, f ⟨excursionLeft f t, ha⟩ = 0 := by
  have hopen := isOpen_nonzeroIoo hjump
  have htIoo : t.1 ∈ Set.Ioo (0 : ℝ) 1 := nonzeroIoo_subset_Ioo f htU
  let SL : Set ℝ := {a : ℝ | 0 ≤ a ∧ a ≤ t.1 ∧ Set.Ioo a t.1 ⊆ nonzeroIoo f}
  let SR : Set ℝ := {b : ℝ | t.1 ≤ b ∧ b ≤ 1 ∧ Set.Ioo t.1 b ⊆ nonzeroIoo f}
  have htSL : t.1 ∈ SL := ⟨t.2.1, le_rfl, by simp⟩
  have htSR : t.1 ∈ SR := ⟨le_rfl, t.2.2, by simp⟩
  have hbddL : BddBelow SL := ⟨0, fun _ ha ↦ ha.1⟩
  have hbddR : BddAbove SR := ⟨1, fun _ hb ↦ hb.2.1⟩
  have ha0 : 0 ≤ excursionLeft f t := le_csInf ⟨t.1, htSL⟩ fun _ ha ↦ ha.1
  have hb1 : excursionRight f t ≤ 1 := csSup_le ⟨t.1, htSR⟩ fun _ hb ↦ hb.2.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t.1 htU
  have hat_lt : excursionLeft f t < t.1 := by
    let b : ℝ := max 0 (t.1 - δ / 2)
    have hb_lt : b < t.1 := max_lt htIoo.1 (by linarith)
    have hbSL : b ∈ SL := ⟨le_max_left _ _, hb_lt.le, fun x hx ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hxb : t.1 - δ / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
      exact ⟨by linarith, by linarith [hx.2]⟩)⟩
    exact (csInf_le hbddL hbSL).trans_lt hb_lt
  have htb_lt : t.1 < excursionRight f t := by
    let b : ℝ := min 1 (t.1 + δ / 2)
    have hb_gt : t.1 < b := lt_min htIoo.2 (by linarith)
    have hbSR : b ∈ SR := ⟨hb_gt.le, min_le_left _ _, fun x hx ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hxb : x < t.1 + δ / 2 := lt_of_lt_of_le hx.2 (min_le_right _ _)
      exact ⟨by linarith [hx.1], by linarith⟩)⟩
    exact hb_gt.trans_le (le_csSup hbddR hbSR)
  have hsubL : Set.Ioo (excursionLeft f t) t.1 ⊆ nonzeroIoo f := fun x hx ↦ by
    obtain ⟨a, haSL, hax⟩ := exists_lt_of_csInf_lt ⟨t.1, htSL⟩ hx.1
    exact haSL.2.2 ⟨hax, hx.2⟩
  have hsubR : Set.Ioo t.1 (excursionRight f t) ⊆ nonzeroIoo f := fun x hx ↦ by
    obtain ⟨b, hbSR, hxb⟩ := exists_lt_of_lt_csSup ⟨t.1, htSR⟩ hx.2
    exact hbSR.2.2 ⟨hx.1, hxb⟩
  have hsub : Set.Ioo (excursionLeft f t) (excursionRight f t) ⊆ nonzeroIoo f := fun x hx ↦ by
    rcases lt_trichotomy x t.1 with hlt | rfl | hgt
    · exact hsubL ⟨hx.1, hlt⟩
    · exact htU
    · exact hsubR ⟨hgt, hx.2⟩
  have ha_notU : excursionLeft f t ∉ nonzeroIoo f := fun haU ↦ by
    have haIoo := nonzeroIoo_subset_Ioo f haU
    obtain ⟨η, hη, hballA⟩ := Metric.isOpen_iff.mp hopen _ haU
    let c : ℝ := max 0 (excursionLeft f t - η / 2)
    have hc_lt : c < excursionLeft f t := max_lt haIoo.1 (by linarith)
    have hcSL : c ∈ SL := ⟨le_max_left _ _, (hc_lt.trans hat_lt).le, fun x hx ↦ by
      rcases lt_or_ge (excursionLeft f t) x with hax | hxa
      · exact hsubL ⟨hax, hx.2⟩
      · refine hballA ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hxc : excursionLeft f t - η / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
        exact ⟨by linarith, by linarith⟩⟩
    exact not_lt_of_ge (csInf_le hbddL hcSL) hc_lt
  have hb_notU : excursionRight f t ∉ nonzeroIoo f := fun hbU ↦ by
    have hbIoo := nonzeroIoo_subset_Ioo f hbU
    obtain ⟨η, hη, hballB⟩ := Metric.isOpen_iff.mp hopen _ hbU
    let c : ℝ := min 1 (excursionRight f t + η / 2)
    have hc_gt : excursionRight f t < c := lt_min hbIoo.2 (by linarith)
    have hcSR : c ∈ SR := ⟨(htb_lt.trans hc_gt).le, min_le_left _ _, fun x hx ↦ by
      rcases lt_or_ge x (excursionRight f t) with hxb | hbx
      · exact hsubR ⟨hx.1, hxb⟩
      · refine hballB ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hxc : x < excursionRight f t + η / 2 := lt_of_lt_of_le hx.2 (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩⟩
    exact not_lt_of_ge (le_csSup hbddR hcSR) hc_gt
  refine ⟨ha0, hat_lt, htb_lt, hb1, hsub, ha_notU, hb_notU, fun ha ↦ ?_⟩
  rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
  · have hpt : (⟨excursionLeft f t, ha⟩ : unitInterval) = 0 := Subtype.ext ha_eq.symm
    rw [hpt, hf0]
  · by_contra hne
    exact ha_notU ⟨⟨ha_pos, hat_lt.trans htIoo.2⟩, hne⟩

/-- Excursion integral identity across the whole component
`(excursionLeft f t, excursionRight f t)`: for every
$s \in [\mathrm{excursionLeft}(f, t), \mathrm{excursionRight}(f, t))$,
$f(s) = \int_{\mathrm{excursionLeft}(f, t)}^s g(x)\,dx$. -/
theorem excursion_integral_eq_apply {f : CadlagUnitInterval}
    (hf0 : f 0 = 0) (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0)
    {g : ℝ → ℝ} (hrep : IsResettingL2Rep f g)
    {t : unitInterval} (htU : t.1 ∈ nonzeroIoo f)
    {s : unitInterval} (has : excursionLeft f t ≤ s.1) (hsb : s.1 < excursionRight f t) :
    f s = ∫ x in (excursionLeft f t)..s.1, g x := by
  obtain ⟨ha0, hat_lt, _, hb1, hsub, _, _, hfa⟩ := excursion_interval_props hf0 hjump htU
  let aPt : unitInterval := ⟨excursionLeft f t, ha0, (has.trans hsb.le).trans hb1⟩
  rcases eq_or_lt_of_le has with ha_eq | ha_lt
  · have hs_eq : s = aPt := Subtype.ext ha_eq.symm
    rw [hs_eq, hfa aPt.2]
    exact intervalIntegral.integral_same.symm
  · have hcont : ∀ u : unitInterval, aPt < u → u ≤ s → ContinuousAt f u := fun u hau hus ↦ by
      have huU : u.1 ∈ nonzeroIoo f :=
        hsub ⟨Subtype.coe_lt_coe.mpr hau, (Subtype.coe_le_coe.mpr hus).trans_lt hsb⟩
      obtain ⟨_, hu_ne⟩ := huU
      by_contra hnc; exact hu_ne (hjump u hnc)
    have hdiff := hrep.2 aPt s (Subtype.coe_le_coe.mp has) hcont
    rw [hfa aPt.2, sub_zero] at hdiff
    exact hdiff

/-- Any two maximal excursion intervals of `nonzeroIoo f` are either identical or disjoint. -/
theorem excursion_eq_or_disjoint {f : CadlagUnitInterval}
    (hf0 : f 0 = 0) (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0)
    {s t : unitInterval} (hsU : s.1 ∈ nonzeroIoo f) (htU : t.1 ∈ nonzeroIoo f) :
    (excursionLeft f s, excursionRight f s) = (excursionLeft f t, excursionRight f t) ∨
      Disjoint (Set.Ioo (excursionLeft f s) (excursionRight f s))
        (Set.Ioo (excursionLeft f t) (excursionRight f t)) := by
  by_cases hdisj : Disjoint (Set.Ioo (excursionLeft f s) (excursionRight f s))
      (Set.Ioo (excursionLeft f t) (excursionRight f t))
  · exact Or.inr hdisj
  · refine Or.inl ?_
    obtain ⟨z, hzs, hzt⟩ := Set.not_disjoint_iff.mp hdisj
    obtain ⟨_, _, _, _, hsub_s, ha_s, hb_s, _⟩ := excursion_interval_props hf0 hjump hsU
    obtain ⟨_, _, _, _, hsub_t, ha_t, hb_t, _⟩ := excursion_interval_props hf0 hjump htU
    have ha_eq : excursionLeft f s = excursionLeft f t := by
      rcases lt_trichotomy (excursionLeft f s) (excursionLeft f t) with hlt | heq | hgt
      · exact absurd (hsub_s ⟨hlt, hzt.1.trans hzs.2⟩) ha_t
      · exact heq
      · exact absurd (hsub_t ⟨hgt, hzs.1.trans hzt.2⟩) ha_s
    have hb_eq : excursionRight f s = excursionRight f t := by
      rcases lt_trichotomy (excursionRight f s) (excursionRight f t) with hlt | heq | hgt
      · exact absurd (hsub_t ⟨hzt.1.trans hzs.2, hlt⟩) hb_s
      · exact heq
      · exact absurd (hsub_s ⟨hzs.1.trans hzt.2, hgt⟩) hb_t
    exact Prod.ext ha_eq hb_eq

end Papers.arxiv_2512_06325
