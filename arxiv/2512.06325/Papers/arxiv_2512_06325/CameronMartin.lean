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
public import Papers.arxiv_2512_06325.PathSpaces

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Cameron–Martin Rate Functional, Sublevel Regularity, and Goodness

This module defines the space `IsACZeroOnIcc` ($\mathbb{AC}_0[0, 1]$), the Cameron–Martin rate
functional `cameronMartinRate` ($\hat{I}$) on $C([0, 1], \mathbb{R})$ together with its contracted
counterparts `cameronMartinRateLp` and `cameronMartinRateL1`, the uniform $1/2$-Hölder and total
variation bounds on sublevel sets $\{\hat{I} \le N\}$ (including equation `(28.04.5)` of
`wr1.tex`), and the goodness of `cameronMartinRate` and `cameronMartinRateL1`.

## Main declarations

- `Papers.«arxiv-2512.06325».IsACZeroOnIcc`: absolutely continuous functions on $[0, 1]$ vanishing
  at $0$.
- `Papers.«arxiv-2512.06325».cameronMartinRate`, `Papers.«arxiv-2512.06325».cameronMartinRateLp`,
  `Papers.«arxiv-2512.06325».cameronMartinRateL1`: the Cameron–Martin rate functional on
  $C([0, 1], \mathbb{R})$, $L^p([0, 1])$, and $L^1([0, 1])$.
- `Papers.«arxiv-2512.06325».abs_sub_le_of_cameronMartinRate_le`,
  `Papers.«arxiv-2512.06325».eVariationOn_le_of_cameronMartinRate_le`: $1/2$-Hölder continuity and
  total-variation bound $\mathrm{Var}_{[0, 1]} f \le \sqrt{2N}$ (`\eqref{28.04.5}`).
- `Papers.«arxiv-2512.06325».isGoodRateFunction_cameronMartinRate`,
  `Papers.«arxiv-2512.06325».isGoodRateFunction_cameronMartinRateLp`,
  `Papers.«arxiv-2512.06325».isGoodRateFunction_cameronMartinRateL1`: goodness of $\hat{I}$.

## Source correspondence

- `wr1.tex` (`arXiv:2512.06325v1`):
  - Section 2 (`\label{dmr}`, lines 362–363): `IsACZeroOnIcc`.
  - Proposition `\label{l.2}` (`\eqref{l.2-eq}`, lines 435–447): `cameronMartinRate`,
    `cameronMartinRateL1`, `isGoodRateFunction_cameronMartinRate`,
    `isGoodRateFunction_cameronMartinRateL1`.
  - Equation `\eqref{28.04.5}` (lines 471–474): `eVariationOn_le_of_cameronMartinRate_le`.
-/

public section

namespace Papers.arxiv_2512_06325

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal InnerProductSpace unitInterval

/-! ### $\mathbb{AC}_0[0, 1]$ and Cameron–Martin Rate Functional -/

/-- The class $\mathbb{AC}_0[0, 1]$ of absolutely continuous functions $f \in C([0, 1], \mathbb{R})$
with $f(0) = 0$: there exists $g \in L^1([0, 1])$ such that $f(t) = \int_0^t g(s)\,ds$ for every
$t \in [0, 1]$. -/
@[expose] def IsACZeroOnIcc (f : C(unitInterval, ℝ)) : Prop :=
  f 0 = 0 ∧ ∃ g : ℝ → ℝ, IntegrableOn g (Set.Icc (0 : ℝ) 1) volume ∧
    ∀ t : unitInterval, f t = ∫ s in (0 : ℝ)..t.1, g s

/-- Cameron–Martin rate functional $\hat{I}(f) = \frac{1}{2}\int_0^1 \dot{f}(t)^2\,dt$ for
$f \in \mathbb{AC}_0[0, 1]$ with $\dot{f} \in L^2([0, 1])$, and $\infty$ otherwise
(`\eqref{l.2-eq}`, `wr1.tex` lines 437–444). -/
noncomputable def cameronMartinRate (f : C(unitInterval, ℝ)) : ℝ≥0∞ :=
  ⨅ (g : ℝ → ℝ)
    (_ : MemLp g 2 unitLebesgue ∧ ∀ t : unitInterval, f t = ∫ s in (0 : ℝ)..t.1, g s),
    ENNReal.ofReal ((1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, g t ^ 2)

/-- Definitional expansion of `cameronMartinRate`. -/
theorem cameronMartinRate_def (f : C(unitInterval, ℝ)) :
    cameronMartinRate f =
      ⨅ (g : ℝ → ℝ)
        (_ : MemLp g 2 unitLebesgue ∧ ∀ t : unitInterval, f t = ∫ s in (0 : ℝ)..t.1, g s),
        ENNReal.ofReal ((1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, g t ^ 2) := by
  rfl

/-- Upper bound on `cameronMartinRate f` from any $L^2([0, 1])$ derivative representation. -/
theorem cameronMartinRate_le_of_memLp {f : C(unitInterval, ℝ)} {g : ℝ → ℝ}
    (hg : MemLp g 2 unitLebesgue) (hf : ∀ t : unitInterval, f t = ∫ s in (0 : ℝ)..t.1, g s) :
    cameronMartinRate f ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, g t ^ 2) := by
  rw [cameronMartinRate_def]
  exact iInf₂_le g ⟨hg, hf⟩

lemma integrableOn_of_memLp_two {g : ℝ → ℝ} (hg : MemLp g 2 unitLebesgue) :
    IntegrableOn g (Set.Icc (0 : ℝ) 1) volume :=
  hg.integrable one_le_two

/-- Every path with finite `cameronMartinRate` belongs to `IsACZeroOnIcc`. -/
theorem isACZeroOnIcc_of_cameronMartinRate_lt_top {f : C(unitInterval, ℝ)}
    (hf : cameronMartinRate f < ∞) : IsACZeroOnIcc f := by
  rw [cameronMartinRate_def] at hf
  obtain ⟨g, hlt⟩ := iInf_lt_iff.mp hf
  obtain ⟨⟨hg2, hrep⟩, _⟩ := iInf_lt_iff.mp hlt
  exact ⟨by simpa using hrep 0, g, integrableOn_of_memLp_two hg2, hrep⟩

/-- `cameronMartinRate` vanishes at the zero path. -/
@[simp]
theorem cameronMartinRate_zero : cameronMartinRate 0 = 0 :=
  le_antisymm
    ((cameronMartinRate_le_of_memLp (g := 0) MemLp.zero fun _ ↦ by simp).trans (by simp))
    bot_le

/-- Contracted Cameron–Martin rate functional on $L^p([0, 1])$ (`1 ≤ p`). -/
@[expose] noncomputable def cameronMartinRateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p unitLebesgue → ℝ≥0∞ :=
  contractedRate (continuousToLp p) cameronMartinRate

theorem cameronMartinRateLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    cameronMartinRateLp p = contractedRate (continuousToLp p) cameronMartinRate := by rfl

/-- Contracted Cameron–Martin rate functional on $L^1([0, 1])$. -/
@[expose] noncomputable def cameronMartinRateL1 : Lp ℝ 1 unitLebesgue → ℝ≥0∞ :=
  contractedRate continuousToLpOne cameronMartinRate

theorem cameronMartinRateL1_def :
    cameronMartinRateL1 = contractedRate continuousToLpOne cameronMartinRate := by rfl

private lemma le_sqrt_mul_of_forall_pos_le {X A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ c : ℝ, 0 < c → X ≤ (c / 2) * A + B / (2 * c)) : X ≤ Real.sqrt (A * B) := by
  rcases eq_or_lt_of_le hA with rfl | hApos
  · rw [zero_mul, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hc : 0 < B / (2 * ε) + 1 := by positivity
    have h1 := h (B / (2 * ε) + 1) hc
    have h2 : B / (2 * (B / (2 * ε) + 1)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : (B / (2 * ε)) * (2 * ε) = B := div_mul_cancel₀ B (by positivity)
      linarith
    linarith
  · rcases eq_or_lt_of_le hB with rfl | hBpos
    · rw [mul_zero, Real.sqrt_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := h (2 * ε / A) (div_pos (by positivity) hApos)
      have h2 : (2 * ε / A / 2) * A = ε := by field_simp [hApos.ne']
      simp only [zero_div, add_zero] at h1
      linarith
    · let c : ℝ := Real.sqrt (B / A)
      have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hBpos hApos)
      have hid : (c / 2) * A + B / (2 * c) = Real.sqrt (A * B) := by
        have h1 : (c / 2) * A + B / (2 * c) = c * A := by
          field_simp [hc.ne']
          nlinarith [Real.sq_sqrt (div_nonneg hB hA), mul_div_cancel₀ B hApos.ne']
        rw [h1, show c * A = Real.sqrt (B / A * A ^ 2) by
          rw [Real.sqrt_mul (div_nonneg hB hA), Real.sqrt_sq hA]]
        congr 1; field_simp [hApos.ne']
      exact (h c hc).trans_eq hid

private lemma integral_Ioc_abs_le_amgm {g : ℝ → ℝ}
    (hg : IntegrableOn (fun t ↦ g t ^ 2) (Set.Icc (0 : ℝ) 1) volume)
    (hg1 : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hc : 0 < c) :
    ∫ s in Set.Ioc a b, |g s| ≤
      ((c / 2) * ∫ s in Set.Ioc a b, g s ^ 2) + (b - a) / (2 * c) := by
  have hsub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  have hint2 : IntegrableOn (fun s ↦ g s ^ 2) (Set.Ioc a b) volume := hg.mono_set hsub
  calc ∫ s in Set.Ioc a b, |g s|
      ≤ ∫ s in Set.Ioc a b, ((c / 2) * g s ^ 2 + 1 / (2 * c)) := by
        refine setIntegral_mono_on (hg1.mono_set hsub).abs
          ((hint2.const_mul (c / 2)).add (integrableOn_const (hs := measure_Ioc_lt_top.ne)))
          measurableSet_Ioc fun s _ ↦ ?_
        have hsq : 0 ≤ (c * |g s| - 1) ^ 2 := sq_nonneg _
        have hgsq : |g s| ^ 2 = g s ^ 2 := sq_abs _
        have hlin : 2 * c * |g s| ≤ c ^ 2 * g s ^ 2 + 1 := by nlinarith
        rw [← le_div_iff₀' (by positivity : 0 < 2 * c)] at hlin
        refine hlin.trans_eq ?_
        field_simp [hc.ne']
    _ = ((c / 2) * ∫ s in Set.Ioc a b, g s ^ 2) + (b - a) / (2 * c) := by
        have hc1 : IntegrableOn (fun s ↦ (c / 2) * g s ^ 2) (Set.Ioc a b) volume :=
          hint2.const_mul (c / 2)
        have hc2 : IntegrableOn (fun _ : ℝ ↦ 1 / (2 * c)) (Set.Ioc a b) volume :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hsplit : ∫ s in Set.Ioc a b, ((c / 2) * g s ^ 2 + 1 / (2 * c)) =
            (∫ s in Set.Ioc a b, (c / 2) * g s ^ 2) +
              ∫ _ in Set.Ioc a b, (1 / (2 * c) : ℝ) :=
          integral_add (μ := volume.restrict (Set.Ioc a b)) hc1 hc2
        rw [hsplit, integral_const_mul, setIntegral_const, Measure.real,
          Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
        ring

lemma integrableOn_sq_of_memLp {g : ℝ → ℝ} (hg : MemLp g 2 unitLebesgue) :
    IntegrableOn (fun u ↦ g u ^ 2) (Set.Icc (0 : ℝ) 1) volume := by
  simpa [unitLebesgue_def, IntegrableOn, Real.norm_eq_abs, sq_abs] using
    hg.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma abs_sub_le_of_memLp_rep {f : C(unitInterval, ℝ)} {g : ℝ → ℝ}
    (hg : MemLp g 2 unitLebesgue) (hf : ∀ t : unitInterval, f t = ∫ s in (0 : ℝ)..t.1, g s)
    (s t : unitInterval) :
    |f t - f s| ≤
      Real.sqrt (∫ u in Set.Icc (0 : ℝ) 1, g u ^ 2) * Real.sqrt |(t : ℝ) - s| := by
  have hg2 := integrableOn_sq_of_memLp hg
  have hg1 : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume := integrableOn_of_memLp_two hg
  have hA : 0 ≤ ∫ u in Set.Icc (0 : ℝ) 1, g u ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  suffices hord : ∀ u v : unitInterval, (u : ℝ) ≤ v →
      |f v - f u| ≤ Real.sqrt (∫ w in Set.Icc (0 : ℝ) 1, g w ^ 2) * Real.sqrt ((v : ℝ) - u) by
    rcases le_total (s : ℝ) t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hord s t hst
    · rw [abs_sub_comm, abs_sub_comm (t : ℝ) s, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hord t s hts
  intro u v huv
  have hdiff : f v - f u = ∫ w in u.1..v.1, g w := by
    rw [hf v, hf u, sub_eq_iff_eq_add']
    have hi1 : IntervalIntegrable g volume 0 u.1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le u.2.1).mpr
        (hg1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right u.2.2)))
    have hi2 : IntervalIntegrable g volume u.1 v.1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
        (hg1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc u.2.1 v.2.2)))
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  rw [← Real.sqrt_mul hA]
  refine le_sqrt_mul_of_forall_pos_le hA (sub_nonneg.mpr huv) fun c hc ↦ ?_
  rw [hdiff, intervalIntegral.integral_of_le huv]
  refine (abs_integral_le_integral_abs.trans
    (integral_Ioc_abs_le_amgm hg2 hg1 u.2.1 huv v.2.2 hc)).trans ?_
  have hmono : ∫ w in Set.Ioc u.1 v.1, g w ^ 2 ≤ ∫ w in Set.Icc (0 : ℝ) 1, g w ^ 2 :=
    setIntegral_mono_set hg2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun w hw ↦ ⟨u.2.1.trans hw.1.le, hw.2.trans v.2.2⟩)
  linarith [mul_le_mul_of_nonneg_left hmono (div_nonneg hc.le zero_le_two)]

/-- Paths in the sublevel set $\{\hat{I} \le N\}$ satisfy the uniform $1/2$-Hölder bound
$|f(t) - f(s)| \le \sqrt{2N}\sqrt{|t - s|}$. -/
theorem abs_sub_le_of_cameronMartinRate_le {f : C(unitInterval, ℝ)} {N : ℝ} (hN : 0 ≤ N)
    (hf : cameronMartinRate f ≤ ENNReal.ofReal N) (s t : unitInterval) :
    |f t - f s| ≤ Real.sqrt (2 * N) * Real.sqrt |(t : ℝ) - s| := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have harg_pos : 0 < N + ε ^ 2 / (2 * (|(t : ℝ) - s| + 1)) := by positivity
  have hlt : cameronMartinRate f < ENNReal.ofReal (N + ε ^ 2 / (2 * (|(t : ℝ) - s| + 1))) :=
    lt_of_le_of_lt hf ((ENNReal.ofReal_lt_ofReal_iff harg_pos).mpr
      (lt_add_of_pos_right N (by positivity)))
  rw [cameronMartinRate_def] at hlt
  obtain ⟨g, hlt1⟩ := iInf_lt_iff.mp hlt
  obtain ⟨⟨hg2, hrep⟩, hlt2⟩ := iInf_lt_iff.mp hlt1
  have hval : (1 / 2 : ℝ) * ∫ u in Set.Icc (0 : ℝ) 1, g u ^ 2 <
      N + ε ^ 2 / (2 * (|(t : ℝ) - s| + 1)) :=
    (ENNReal.ofReal_lt_ofReal_iff harg_pos).mp hlt2
  have hpos : 0 < Real.sqrt (|(t : ℝ) - s| + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : Real.sqrt (∫ u in Set.Icc (0 : ℝ) 1, g u ^ 2) ≤
      Real.sqrt (2 * N) + ε / Real.sqrt (|(t : ℝ) - s| + 1) := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    have hsq1 : Real.sqrt (2 * N) ^ 2 = 2 * N := Real.sq_sqrt (by positivity)
    have hsq2 : (ε / Real.sqrt (|(t : ℝ) - s| + 1)) ^ 2 = ε ^ 2 / (|(t : ℝ) - s| + 1) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
    have hcross : 0 ≤ 2 * Real.sqrt (2 * N) * (ε / Real.sqrt (|(t : ℝ) - s| + 1)) := by
      positivity
    have hval2 : ∫ u in Set.Icc (0 : ℝ) 1, g u ^ 2 ≤ 2 * N + ε ^ 2 / (|(t : ℝ) - s| + 1) := by
      have hmul : 2 * ((1 / 2 : ℝ) * ∫ u in Set.Icc (0 : ℝ) 1, g u ^ 2) <
          2 * (N + ε ^ 2 / (2 * (|(t : ℝ) - s| + 1))) := by linarith
      have hrhs : 2 * (N + ε ^ 2 / (2 * (|(t : ℝ) - s| + 1))) =
          2 * N + ε ^ 2 / (|(t : ℝ) - s| + 1) := by field_simp
      linarith
    linarith [show (Real.sqrt (2 * N) + ε / Real.sqrt (|(t : ℝ) - s| + 1)) ^ 2 =
      Real.sqrt (2 * N) ^ 2 + 2 * Real.sqrt (2 * N) * (ε / Real.sqrt (|(t : ℝ) - s| + 1)) +
        (ε / Real.sqrt (|(t : ℝ) - s| + 1)) ^ 2 by ring]
  calc |f t - f s|
      ≤ (Real.sqrt (2 * N) + ε / Real.sqrt (|(t : ℝ) - s| + 1)) * Real.sqrt |(t : ℝ) - s| :=
        (abs_sub_le_of_memLp_rep hg2 hrep s t).trans
          (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
    _ = Real.sqrt (2 * N) * Real.sqrt |(t : ℝ) - s| +
        ε * (Real.sqrt |(t : ℝ) - s| / Real.sqrt (|(t : ℝ) - s| + 1)) := by ring
    _ ≤ Real.sqrt (2 * N) * Real.sqrt |(t : ℝ) - s| + ε * 1 := by
        gcongr; exact (div_le_one hpos).mpr (Real.sqrt_le_sqrt (by linarith))
    _ = Real.sqrt (2 * N) * Real.sqrt |(t : ℝ) - s| + ε := by ring

/-- Equation `(28.04.5)` of `wr1.tex`: every path in $\{\hat{I} \le N\}$ ($N \ge 0$) has total
variation on $[0, 1]$ bounded above by $\sqrt{2N}$. -/
theorem eVariationOn_le_of_cameronMartinRate_le {f : C(unitInterval, ℝ)} {N : ℝ} (hN : 0 ≤ N)
    (hf : cameronMartinRate f ≤ ENNReal.ofReal N) :
    eVariationOn (extendUnitInterval f) (Set.Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal (Real.sqrt (2 * N)) := by
  rw [eVariationOn]
  refine iSup_le fun ⟨k, ⟨v, hv_mono, hv_mem⟩⟩ ↦ ?_
  let u : Fin (k + 1) → ℝ := fun j ↦ v j.1
  have hu_mono : Monotone u := fun _ _ hij ↦ hv_mono hij
  have hu_mem : ∀ j : Fin (k + 1), u j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ hv_mem j.1
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let εR : ℝ := (ε : ℝ)
  have hεR : 0 < εR := NNReal.coe_pos.mpr hε
  have harg_pos : 0 < N + εR ^ 2 / 2 := by positivity
  have hlt : cameronMartinRate f < ENNReal.ofReal (N + εR ^ 2 / 2) :=
    lt_of_le_of_lt hf ((ENNReal.ofReal_lt_ofReal_iff harg_pos).mpr
      (lt_add_of_pos_right N (by positivity)))
  rw [cameronMartinRate_def] at hlt
  obtain ⟨g, hlt1⟩ := iInf_lt_iff.mp hlt
  obtain ⟨⟨hg2, hrep⟩, hlt2⟩ := iInf_lt_iff.mp hlt1
  have hval : (1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, g t ^ 2 < N + εR ^ 2 / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff harg_pos).mp hlt2
  have hgi2 := integrableOn_sq_of_memLp hg2
  have hgi1 : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume := integrableOn_of_memLp_two hg2
  have hreal : ∑ i : Fin k, |f ⟨u i.succ, hu_mem i.succ⟩ - f ⟨u i.castSucc, hu_mem i.castSucc⟩| ≤
      Real.sqrt (2 * (N + εR ^ 2 / 2)) := by
    rw [← mul_one (2 * (N + εR ^ 2 / 2))]
    refine le_sqrt_mul_of_forall_pos_le (by positivity) zero_le_one fun c hc ↦ ?_
    have hdisj : PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k))
        (fun i : Fin k ↦ Set.Ioc (u i.castSucc) (u i.succ)) := by
      intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
      rcases lt_trichotomy i j with hlt' | rfl | hgt'
      · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt'
        linarith [hu_mono hle, hxi.2, hxj.1]
      · exact hij rfl
      · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt'
        linarith [hu_mono hle, hxj.2, hxi.1]
    have hsum_int : ∑ i : Fin k, ∫ s in Set.Ioc (u i.castSucc) (u i.succ), g s ^ 2 ≤
        ∫ s in Set.Icc (0 : ℝ) 1, g s ^ 2 := by
      rw [← integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioc) hdisj
        (fun i _ ↦ hgi2.mono_set fun x hx ↦
          ⟨(hu_mem i.castSucc).1.trans hx.1.le, hx.2.trans (hu_mem i.succ).2⟩)]
      refine setIntegral_mono_set hgi2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun x hx ↦ ?_)
      obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨(hu_mem i.castSucc).1.trans hi.1.le, hi.2.trans (hu_mem i.succ).2⟩
    have htele : ∑ i : Fin k, (u i.succ - u i.castSucc) ≤ 1 := by
      have htsum : ∑ i : Fin k, (u i.succ - u i.castSucc) = v k - v 0 :=
        (Fin.sum_univ_eq_sum_range (fun i ↦ v (i + 1) - v i) k).trans (Finset.sum_range_sub v k)
      linarith [(hv_mem k).2, (hv_mem 0).1]
    have hterm : ∀ i : Fin k,
        |f ⟨u i.succ, hu_mem i.succ⟩ - f ⟨u i.castSucc, hu_mem i.castSucc⟩| ≤
          ((c / 2) * ∫ s in Set.Ioc (u i.castSucc) (u i.succ), g s ^ 2) +
            (u i.succ - u i.castSucc) / (2 * c) := by
      intro i
      have hle_i := hu_mono (Fin.castSucc_le_succ i)
      have hdiff : f ⟨u i.succ, hu_mem i.succ⟩ - f ⟨u i.castSucc, hu_mem i.castSucc⟩ =
          ∫ s in (u i.castSucc)..(u i.succ), g s := by
        rw [hrep ⟨u i.succ, hu_mem i.succ⟩, hrep ⟨u i.castSucc, hu_mem i.castSucc⟩,
          sub_eq_iff_eq_add']
        have hi1 : IntervalIntegrable g volume 0 (u i.castSucc) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (hu_mem i.castSucc).1).mpr
            (hgi1.mono_set (Set.Ioc_subset_Icc_self.trans
              (Set.Icc_subset_Icc_right (hu_mem i.castSucc).2)))
        have hi2 : IntervalIntegrable g volume (u i.castSucc) (u i.succ) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hle_i).mpr
            (hgi1.mono_set (Set.Ioc_subset_Icc_self.trans
              (Set.Icc_subset_Icc (hu_mem i.castSucc).1 (hu_mem i.succ).2)))
        exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      rw [hdiff, intervalIntegral.integral_of_le hle_i]
      exact abs_integral_le_integral_abs.trans
        (integral_Ioc_abs_le_amgm hgi2 hgi1 (hu_mem i.castSucc).1 hle_i (hu_mem i.succ).2 hc)
    calc ∑ i : Fin k, |f ⟨u i.succ, hu_mem i.succ⟩ - f ⟨u i.castSucc, hu_mem i.castSucc⟩|
        ≤ (c / 2) * (∑ i : Fin k, ∫ s in Set.Ioc (u i.castSucc) (u i.succ), g s ^ 2) +
            (∑ i : Fin k, (u i.succ - u i.castSucc)) / (2 * c) := by
          rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ ↦ hterm i
      _ ≤ (c / 2) * (2 * (N + εR ^ 2 / 2)) + 1 / (2 * c) := by
          have hint_le : ∫ s in Set.Icc (0 : ℝ) 1, g s ^ 2 ≤ 2 * (N + εR ^ 2 / 2) := by linarith
          have hc2_pos : 0 < 2 * c := by positivity
          exact add_le_add
            (mul_le_mul_of_nonneg_left (hsum_int.trans hint_le) (div_nonneg hc.le zero_le_two))
            (div_le_div_of_nonneg_right htele hc2_pos.le)
  have hsqrt : Real.sqrt (2 * (N + εR ^ 2 / 2)) ≤ Real.sqrt (2 * N) + εR := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : Real.sqrt (2 * N) ^ 2 = 2 * N := Real.sq_sqrt (by positivity)
    have h2 : 0 ≤ 2 * Real.sqrt (2 * N) * εR := by positivity
    linarith [show (Real.sqrt (2 * N) + εR) ^ 2 =
      Real.sqrt (2 * N) ^ 2 + 2 * Real.sqrt (2 * N) * εR + εR ^ 2 by ring]
  calc ∑ i ∈ Finset.range k, edist (extendUnitInterval f (v (i + 1))) (extendUnitInterval f (v i))
      = ∑ i : Fin k,
          edist (extendUnitInterval f (u i.succ)) (extendUnitInterval f (u i.castSucc)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        rfl
    _ = ENNReal.ofReal
          (∑ i : Fin k, |f ⟨u i.succ, hu_mem i.succ⟩ -
            f ⟨u i.castSucc, hu_mem i.castSucc⟩|) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [extendUnitInterval_apply f ⟨u i.succ, hu_mem i.succ⟩,
          extendUnitInterval_apply f ⟨u i.castSucc, hu_mem i.castSucc⟩, edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (Real.sqrt (2 * N) + εR) := ENNReal.ofReal_le_ofReal (hreal.trans hsqrt)
    _ = ENNReal.ofReal (Real.sqrt (2 * N)) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) hεR.le, ENNReal.ofReal_coe_nnreal]

/-! ### Goodness of Cameron–Martin Rate Functionals -/

/-- Uniform grid point `j / K` in `unitInterval` for `j ≤ K`. -/
@[expose] noncomputable def cmGridPt (K j : ℕ) (hj : j ≤ K) : unitInterval :=
  ⟨(j : ℝ) / (K : ℝ), ⟨by positivity,
    if hK : K = 0 then by simp [hK]
    else by rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK))]; exact_mod_cast hj⟩⟩

@[simp]
theorem cmGridPt_coe (K j : ℕ) (hj : j ≤ K) : (cmGridPt K j hj : ℝ) = (j : ℝ) / (K : ℝ) := rfl

@[simp]
theorem cmGridPt_val (K j : ℕ) (hj : j ≤ K) : (cmGridPt K j hj).1 = (j : ℝ) / (K : ℝ) := rfl

/-- Clamped floor index `min (K - 1) ⌊t * K⌋₊` on `unitInterval`. -/
@[expose] noncomputable def cmFloorIdx (K : ℕ) (t : unitInterval) : ℕ :=
  min (K - 1) ⌊(t : ℝ) * (K : ℝ)⌋₊

theorem cmFloorIdx_def (K : ℕ) (t : unitInterval) :
    cmFloorIdx K t = min (K - 1) ⌊(t : ℝ) * (K : ℝ)⌋₊ := rfl

lemma cmFloorIdx_lt {K : ℕ} (hK : 1 ≤ K) (t : unitInterval) : cmFloorIdx K t < K :=
  Nat.lt_of_le_pred hK (min_le_left _ _)

lemma mem_Icc_cmFloorIdx {K : ℕ} (hK : 1 ≤ K) (t : unitInterval) :
    (cmFloorIdx K t : ℝ) / (K : ℝ) ≤ t.1 ∧
      t.1 ≤ ((cmFloorIdx K t + 1 : ℕ) : ℝ) / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rcases le_total (K - 1) ⌊(t : ℝ) * (K : ℝ)⌋₊ with hge | hle
  · have hidx : cmFloorIdx K t = K - 1 := min_eq_left hge
    have hsub1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK]; push_cast; rfl
    refine ⟨?_, ?_⟩
    · rw [hidx, hsub1, div_le_iff₀ hKpos]
      have : ((K - 1 : ℕ) : ℝ) ≤ ⌊(t : ℝ) * (K : ℝ)⌋₊ := by exact_mod_cast hge
      rw [hsub1] at this; linarith [Nat.floor_le (mul_nonneg t.2.1 hKpos.le)]
    · have hplus : cmFloorIdx K t + 1 = K := by rw [hidx]; exact Nat.sub_add_cancel hK
      rw [hplus, div_self hKpos.ne']; exact t.2.2
  · have hidx : cmFloorIdx K t = ⌊(t : ℝ) * (K : ℝ)⌋₊ := min_eq_right hle
    refine ⟨?_, ?_⟩
    · rw [hidx, div_le_iff₀ hKpos]; exact Nat.floor_le (mul_nonneg t.2.1 hKpos.le)
    · rw [hidx, le_div_iff₀ hKpos]; push_cast; exact (Nat.lt_floor_add_one _).le

/-- Discrete Dirichlet energy of `f` on the uniform `K`-mesh of `[0, 1]`. -/
@[expose] noncomputable def discreteEnergy (K : ℕ) (f : C(unitInterval, ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin K,
    (K : ℝ) * (f (cmGridPt K (k.1 + 1) (Nat.succ_le_of_lt k.2)) - f (cmGridPt K k.1 k.2.le)) ^ 2

theorem discreteEnergy_def (K : ℕ) (f : C(unitInterval, ℝ)) :
    discreteEnergy K f = (1 / 2 : ℝ) * ∑ k : Fin K,
      (K : ℝ) *
        (f (cmGridPt K (k.1 + 1) (Nat.succ_le_of_lt k.2)) - f (cmGridPt K k.1 k.2.le)) ^ 2 := rfl

lemma discreteEnergy_le_of_cameronMartinRate_le {f : C(unitInterval, ℝ)} {N : ℝ}
    (hN : 0 ≤ N) (hf : cameronMartinRate f ≤ ENNReal.ofReal N) (K : ℕ) :
    discreteEnergy K f ≤ N := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : cameronMartinRate f < ENNReal.ofReal (N + ε) :=
    lt_of_le_of_lt hf ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  rw [cameronMartinRate_def] at hlt
  obtain ⟨g, hlt1⟩ := iInf_lt_iff.mp hlt
  obtain ⟨⟨hg2, hrep⟩, hlt2⟩ := iInf_lt_iff.mp hlt1
  have hval : (1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, g t ^ 2 < N + ε :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt2
  rcases eq_or_ne K 0 with rfl | hK
  · simp [discreteEnergy]; linarith
  · have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    have hgi2 := integrableOn_sq_of_memLp hg2
    have hgi1 : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume := integrableOn_of_memLp_two hg2
    have hdisj : PairwiseDisjoint ((Finset.univ : Finset (Fin K)) : Set (Fin K))
        (fun k : Fin K ↦ Set.Ioc ((k.1 : ℝ) / (K : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (K : ℝ))) := by
      intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
      rcases lt_trichotomy i j with hlt' | rfl | hgt'
      · have : (((i.1 + 1 : ℕ) : ℝ) / (K : ℝ)) ≤ (j.1 : ℝ) / (K : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt') hKpos.le
        linarith [hxi.2, hxj.1]
      · exact hij rfl
      · have : (((j.1 + 1 : ℕ) : ℝ) / (K : ℝ)) ≤ (i.1 : ℝ) / (K : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt') hKpos.le
        linarith [hxj.2, hxi.1]
    have hsum : ∑ k : Fin K,
        (K : ℝ) *
          (f (cmGridPt K (k.1 + 1) (Nat.succ_le_of_lt k.2)) - f (cmGridPt K k.1 k.2.le)) ^ 2 ≤
        ∫ s in Set.Icc (0 : ℝ) 1, g s ^ 2 := by
      calc ∑ k : Fin K, (K : ℝ) *
            (f (cmGridPt K (k.1 + 1) (Nat.succ_le_of_lt k.2)) - f (cmGridPt K k.1 k.2.le)) ^ 2
          ≤ ∑ k : Fin K,
              ∫ s in Set.Ioc ((k.1 : ℝ) / (K : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (K : ℝ)), g s ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk_le : k.1 + 1 ≤ K := Nat.succ_le_of_lt k.2
            let a : ℝ := (k.1 : ℝ) / (K : ℝ)
            let b : ℝ := ((k.1 + 1 : ℕ) : ℝ) / (K : ℝ)
            have ha0 : 0 ≤ a := by positivity
            have hab : a ≤ b :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k.1) hKpos.le
            have hb1 : b ≤ 1 := by rw [div_le_one hKpos]; exact_mod_cast hk_le
            have hba : b - a = (K : ℝ)⁻¹ := by
              dsimp only [a, b]; push_cast; field_simp [hKpos.ne']; ring
            have hdiff : f (cmGridPt K (k.1 + 1) hk_le) - f (cmGridPt K k.1 k.2.le) =
                ∫ s in a..b, g s := by
              rw [hrep (cmGridPt K (k.1 + 1) hk_le), hrep (cmGridPt K k.1 k.2.le),
                sub_eq_iff_eq_add']
              have hi1 : IntervalIntegrable g volume 0 a :=
                (intervalIntegrable_iff_integrableOn_Ioc_of_le ha0).mpr
                  (hgi1.mono_set (Set.Ioc_subset_Icc_self.trans
                    (Set.Icc_subset_Icc_right (hab.trans hb1))))
              have hi2 : IntervalIntegrable g volume a b :=
                (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
                  (hgi1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha0 hb1)))
              exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
            have hA : 0 ≤ ∫ s in Set.Ioc a b, g s ^ 2 :=
              setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
            have habs : |f (cmGridPt K (k.1 + 1) hk_le) - f (cmGridPt K k.1 k.2.le)| ≤
                Real.sqrt ((∫ s in Set.Ioc a b, g s ^ 2) * (b - a)) :=
              le_sqrt_mul_of_forall_pos_le hA (sub_nonneg.mpr hab) fun c hc ↦ by
                rw [hdiff, intervalIntegral.integral_of_le hab]
                exact abs_integral_le_integral_abs.trans
                  (integral_Ioc_abs_le_amgm hgi2 hgi1 ha0 hab hb1 hc)
            have hsq : (f (cmGridPt K (k.1 + 1) hk_le) - f (cmGridPt K k.1 k.2.le)) ^ 2 ≤
                (∫ s in Set.Ioc a b, g s ^ 2) * (b - a) := by
              calc _ = |f (cmGridPt K (k.1 + 1) hk_le) - f (cmGridPt K k.1 k.2.le)| ^ 2 :=
                    (sq_abs _).symm
                _ ≤ Real.sqrt ((∫ s in Set.Ioc a b, g s ^ 2) * (b - a)) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) habs 2
                _ = (∫ s in Set.Ioc a b, g s ^ 2) * (b - a) :=
                    Real.sq_sqrt (mul_nonneg hA (sub_nonneg.mpr hab))
            calc (K : ℝ) * (f (cmGridPt K (k.1 + 1) hk_le) - f (cmGridPt K k.1 k.2.le)) ^ 2
                ≤ (K : ℝ) * ((∫ s in Set.Ioc a b, g s ^ 2) * (K : ℝ)⁻¹) := by
                  rw [← hba]; exact mul_le_mul_of_nonneg_left hsq hKpos.le
              _ = ∫ s in Set.Ioc a b, g s ^ 2 := by field_simp [hKpos.ne']
        _ ≤ ∫ s in Set.Icc (0 : ℝ) 1, g s ^ 2 := by
            rw [← integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioc) hdisj
              (fun k _ ↦ hgi2.mono_set fun x hx ↦
                ⟨(by positivity : (0 : ℝ) ≤ (k.1 : ℝ) / (K : ℝ)).trans hx.1.le,
                  hx.2.trans (by rw [div_le_one hKpos]; exact_mod_cast Nat.succ_le_of_lt k.2)⟩)]
            refine setIntegral_mono_set hgi2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall fun x hx ↦ ?_)
            obtain ⟨k, _, hxIoc⟩ := Set.mem_iUnion₂.mp hx
            exact ⟨(by positivity : (0 : ℝ) ≤ (k.1 : ℝ) / (K : ℝ)).trans hxIoc.1.le,
              hxIoc.2.trans (by rw [div_le_one hKpos]; exact_mod_cast Nat.succ_le_of_lt k.2)⟩
    dsimp only [discreteEnergy]; linarith

private noncomputable def dyadicStepDeriv (f : C(unitInterval, ℝ)) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k : Fin (2 ^ m),
    ((2 ^ m : ℝ) * (f (cmGridPt (2 ^ m) (k.1 + 1) (Nat.succ_le_of_lt k.2)) -
      f (cmGridPt (2 ^ m) k.1 k.2.le))) *
      (Set.Ico ((k.1 : ℝ) / (2 ^ m : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (2 ^ m : ℝ))).indicator 1 x

private lemma memLp_dyadicStepDeriv (f : C(unitInterval, ℝ)) (m : ℕ) :
    MemLp (dyadicStepDeriv f m) 2 unitLebesgue := by
  have hmeas : Measurable (dyadicStepDeriv f m) :=
    Finset.measurable_sum _ fun _ _ ↦ (measurable_const.indicator measurableSet_Ico).const_mul _
  refine MemLp.of_bound hmeas.aestronglyMeasurable
    (∑ k : Fin (2 ^ m),
      |(2 ^ m : ℝ) * (f (cmGridPt (2 ^ m) (k.1 + 1) (Nat.succ_le_of_lt k.2)) -
        f (cmGridPt (2 ^ m) k.1 k.2.le))|)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  by_cases hx : x ∈ Set.Ico ((k.1 : ℝ) / (2 ^ m : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (2 ^ m : ℝ))
  · rw [Set.indicator_of_mem hx, Pi.one_apply, abs_one, mul_one]
  · rw [Set.indicator_of_notMem hx, abs_zero, mul_zero]; exact abs_nonneg _

private lemma integral_Icc_eq_sum_dyadic (p : ℕ) (h : ℝ → ℝ)
    (hh : IntegrableOn h (Set.Icc (0 : ℝ) 1) volume) :
    ∫ x in Set.Icc (0 : ℝ) 1, h x =
      ∑ k ∈ Finset.range (2 ^ p),
        ∫ x in Set.Ico ((k : ℝ) / (2 ^ p : ℝ)) (((k + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)), h x := by
  have hpos2 : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
  have hunion : (⋃ k ∈ Finset.range (2 ^ p),
      Set.Ico ((k : ℝ) / (2 ^ p : ℝ)) (((k + 1 : ℕ) : ℝ) / (2 ^ p : ℝ))) =
      Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Ico]; constructor
    · rintro ⟨k, hk, h1, h2⟩
      exact ⟨(by positivity : (0 : ℝ) ≤ (k : ℝ) / (2 ^ p : ℝ)).trans h1,
        h2.trans_le (by rw [div_le_one hpos2]; exact_mod_cast hk)⟩
    · rintro ⟨hx0, hx1⟩
      let k : ℕ := ⌊x * (2 ^ p : ℝ)⌋₊
      have hk_lt : k < 2 ^ p := by
        refine (Nat.floor_lt (mul_nonneg hx0 hpos2.le)).mpr ?_
        push_cast
        calc x * (2 ^ p : ℝ) < 1 * (2 ^ p : ℝ) := mul_lt_mul_of_pos_right (hx1 : x < 1) hpos2
          _ = (2 ^ p : ℝ) := one_mul _
      refine ⟨k, hk_lt, ?_, ?_⟩
      · rw [div_le_iff₀ hpos2]; exact Nat.floor_le (mul_nonneg hx0 hpos2.le)
      · rw [lt_div_iff₀ hpos2]; push_cast; exact Nat.lt_floor_add_one _
  have hdisj : PairwiseDisjoint (Finset.range (2 ^ p) : Set ℕ)
      (fun k ↦ Set.Ico ((k : ℝ) / (2 ^ p : ℝ)) (((k + 1 : ℕ) : ℝ) / (2 ^ p : ℝ))) := by
    intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have : (((i + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)) ≤ (j : ℝ) / (2 ^ p : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hpos2.le
      linarith [hxi.2, hxj.1]
    · exact hij rfl
    · have : (((j + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)) ≤ (i : ℝ) / (2 ^ p : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hpos2.le
      linarith [hxj.2, hxi.1]
  rw [setIntegral_congr_set Ico_ae_eq_Icc.symm, ← hunion,
    integral_biUnion_finset (Finset.range (2 ^ p)) (fun _ _ ↦ measurableSet_Ico) hdisj
      (fun k hk ↦ hh.mono_set fun x hx ↦
        ⟨(by positivity : (0 : ℝ) ≤ (k : ℝ) / (2 ^ p : ℝ)).trans hx.1,
          hx.2.le.trans (by rw [div_le_one hpos2]; exact_mod_cast Finset.mem_range.mp hk)⟩)]

private lemma integral_Ico_dyadicStepDeriv (f : C(unitInterval, ℝ)) {m p j : ℕ}
    (hpm : p ≤ m) (hj : j ≤ 2 ^ p) :
    ∫ x in Set.Ico (0 : ℝ) ((j : ℝ) / (2 ^ p : ℝ)), dyadicStepDeriv f m x =
      f (cmGridPt (2 ^ p) j hj) - f 0 := by
  obtain ⟨q, hq⟩ := pow_dvd_pow 2 hpm
  have hqR : (2 ^ m : ℝ) = (2 ^ p : ℝ) * (q : ℝ) := by exact_mod_cast hq
  have hqpos : 0 < q := by
    by_contra hq0
    exact (pow_pos (by decide : 0 < 2) m).ne' (by simp [hq, Nat.eq_zero_of_not_pos hq0])
  have hjq_le : j * q ≤ 2 ^ m := by nlinarith
  have hstep_eq (x : ℝ) : dyadicStepDeriv f m x =
      ∑ k ∈ Finset.range (2 ^ m),
        ((2 ^ m : ℝ) *
          (f (cmGridPt (2 ^ m) (min (k + 1) (2 ^ m)) (min_le_right _ _)) -
            f (cmGridPt (2 ^ m) (min k (2 ^ m)) (min_le_right _ _)))) *
          (Set.Ico ((k : ℝ) / (2 ^ m : ℝ)) (((k + 1 : ℕ) : ℝ) / (2 ^ m : ℝ))).indicator 1 x := by
    rw [dyadicStepDeriv, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : min (k.1 + 1) (2 ^ m) = k.1 + 1 := min_eq_left (Nat.succ_le_of_lt k.2)
    have hk0 : min k.1 (2 ^ m) = k.1 := min_eq_left k.2.le
    congr 2; congr 1
    · congr 1; ext; simp only [cmGridPt, hk1]
    · congr 1; ext; simp only [cmGridPt, hk0]
  simp_rw [hstep_eq]
  have hsub_fin : Finset.range (j * q) ⊆ Finset.range (2 ^ m) :=
    Finset.range_mono hjq_le
  rw [integral_finsetSum _ fun k _ ↦
    ((integrableOn_const (hs := measure_Ico_lt_top.ne)).indicator measurableSet_Ico).const_mul _]
  rw [← Finset.sum_sdiff hsub_fin, Finset.sum_eq_zero, zero_add]
  · have hcongr : ∑ k ∈ Finset.range (j * q),
        ∫ x in Set.Ico (0 : ℝ) ((j : ℝ) / (2 ^ p : ℝ)),
          ((2 ^ m : ℝ) *
            (f (cmGridPt (2 ^ m) (min (k + 1) (2 ^ m)) (min_le_right _ _)) -
              f (cmGridPt (2 ^ m) (min k (2 ^ m)) (min_le_right _ _)))) *
            (Set.Ico ((k : ℝ) / (2 ^ m : ℝ)) (((k + 1 : ℕ) : ℝ) / (2 ^ m : ℝ))).indicator 1 x =
        ∑ k ∈ Finset.range (j * q),
          (f (cmGridPt (2 ^ m) (min (k + 1) (2 ^ m)) (min_le_right _ _)) -
            f (cmGridPt (2 ^ m) (min k (2 ^ m)) (min_le_right _ _))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < j * q := Finset.mem_range.mp hk
      have hsub : Set.Ico ((k : ℝ) / (2 ^ m : ℝ)) (((k + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) ⊆
          Set.Ico (0 : ℝ) ((j : ℝ) / (2 ^ p : ℝ)) := by
        intro x hx
        refine ⟨(by positivity : (0 : ℝ) ≤ (k : ℝ) / (2 ^ m : ℝ)).trans hx.1, hx.2.trans_le ?_⟩
        have h1 : (((k + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) ≤ ((j * q : ℕ) : ℝ) / (2 ^ m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hk_lt) (by positivity)
        refine h1.trans_eq ?_; rw [hqR]; push_cast; field_simp [hqpos.ne']
      rw [integral_const_mul, setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub]
      simp only [Pi.one_apply]
      rw [setIntegral_const, Measure.real, Real.volume_Ico]
      have hlen : (((k + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) - (k : ℝ) / (2 ^ m : ℝ) =
          ((2 ^ m : ℝ))⁻¹ := by
        push_cast; field_simp; ring
      rw [hlen, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]; field_simp
    rw [hcongr,
      Finset.sum_range_sub (fun k ↦ f (cmGridPt (2 ^ m) (min k (2 ^ m)) (min_le_right _ _)))]
    have h0 : cmGridPt (2 ^ m) (min 0 (2 ^ m)) (min_le_right _ _) = 0 := by
      ext; simp [cmGridPt]
    have hjq : cmGridPt (2 ^ m) (min (j * q) (2 ^ m)) (min_le_right _ _) =
        cmGridPt (2 ^ p) j hj := by
      have hmin : min (j * q) (2 ^ m) = j * q := min_eq_left hjq_le
      ext
      change ((min (j * q) (2 ^ m) : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) =
        (j : ℝ) / ((2 ^ p : ℕ) : ℝ)
      push_cast [hmin]
      rw [hqR]
      field_simp [hqpos.ne']
    rw [h0, hjq]
  · intro k hk
    have hk_ge : j * q ≤ k := by simpa using (Finset.mem_sdiff.mp hk).2
    have hdisj : Disjoint (Set.Ico (0 : ℝ) ((j : ℝ) / (2 ^ p : ℝ)))
        (Set.Ico ((k : ℝ) / (2 ^ m : ℝ)) (((k + 1 : ℕ) : ℝ) / (2 ^ m : ℝ))) := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      have h1 : (j : ℝ) / (2 ^ p : ℝ) ≤ (k : ℝ) / (2 ^ m : ℝ) := by
        have h2 : ((j * q : ℕ) : ℝ) / (2 ^ m : ℝ) ≤ (k : ℝ) / (2 ^ m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hk_ge) (by positivity)
        refine Eq.trans_le ?_ h2; rw [hqR]; push_cast; field_simp [hqpos.ne']
      linarith [hx1.2, hx2.1]
    rw [integral_const_mul, setIntegral_indicator measurableSet_Ico, hdisj.inter_eq,
      setIntegral_empty, mul_zero]

private lemma integral_dyadicStepDeriv_sq (f : C(unitInterval, ℝ)) (m : ℕ) :
    (1 / 2 : ℝ) * ∫ x in Set.Icc (0 : ℝ) 1, dyadicStepDeriv f m x ^ 2 =
      discreteEnergy (2 ^ m) f := by
  have hsq : ∀ x : ℝ, dyadicStepDeriv f m x ^ 2 =
      ∑ k : Fin (2 ^ m),
        ((2 ^ m : ℝ) * (f (cmGridPt (2 ^ m) (k.1 + 1) (Nat.succ_le_of_lt k.2)) -
          f (cmGridPt (2 ^ m) k.1 k.2.le))) ^ 2 *
          (Set.Ico ((k.1 : ℝ) / (2 ^ m : ℝ))
            (((k.1 + 1 : ℕ) : ℝ) / (2 ^ m : ℝ))).indicator 1 x := by
    intro x; rw [dyadicStepDeriv, sq, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_eq_single k₁
      (fun k₂ _ hne ↦ by
        by_cases h1 :
            x ∈ Set.Ico ((k₁.1 : ℝ) / (2 ^ m : ℝ)) (((k₁.1 + 1 : ℕ) : ℝ) / (2 ^ m : ℝ))
        · have h2 :
              x ∉ Set.Ico ((k₂.1 : ℝ) / (2 ^ m : ℝ)) (((k₂.1 + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) := by
            intro hx2
            rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
            · have : (((k₁.1 + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) ≤ (k₂.1 : ℝ) / (2 ^ m : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt)
                  (by positivity)
              linarith [h1.2, hx2.1]
            · exact hne rfl
            · have : (((k₂.1 + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) ≤ (k₁.1 : ℝ) / (2 ^ m : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt)
                  (by positivity)
              linarith [hx2.2, h1.1]
          rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; simp
        · rw [Set.indicator_of_notMem h1]; simp)
      (fun hnot ↦ absurd hk₁ hnot)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hx : x ∈ Set.Ico ((k.1 : ℝ) / (2 ^ m : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (2 ^ m : ℝ))
    · rw [Set.indicator_of_mem hx]; simp [sq]
    · rw [Set.indicator_of_notMem hx]; simp
  simp_rw [hsq]
  rw [integral_finsetSum _ fun k _ ↦
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ico).const_mul _]
  dsimp only [discreteEnergy]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : Set.Ico ((k.1 : ℝ) / (2 ^ m : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) ⊆
      Set.Icc (0 : ℝ) 1 :=
    fun x hx ↦ ⟨(by positivity : (0 : ℝ) ≤ (k.1 : ℝ) / (2 ^ m : ℝ)).trans hx.1,
      hx.2.le.trans (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt k.2)⟩
  rw [integral_const_mul, setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub]
  simp only [Pi.one_apply]
  rw [setIntegral_const, Measure.real, Real.volume_Ico]
  have hlen : (((k.1 + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) - (k.1 : ℝ) / (2 ^ m : ℝ) = ((2 ^ m : ℝ))⁻¹ := by
    push_cast; field_simp; ring
  rw [hlen, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
  set d : ℝ := f (cmGridPt (2 ^ m) (k.1 + 1) (Nat.succ_le_of_lt k.2)) -
    f (cmGridPt (2 ^ m) k.1 k.2.le)
  push_cast
  have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
  field_simp [h2m_ne]

private lemma inner_dyadicStepDeriv_diff_of_le (f : C(unitInterval, ℝ)) {p m : ℕ} (hpm : p ≤ m) :
    ∫ x in Set.Icc (0 : ℝ) 1,
      (dyadicStepDeriv f (m + 1) x - dyadicStepDeriv f m x) * dyadicStepDeriv f p x = 0 := by
  have hint_prod : IntegrableOn
      (fun x ↦ (dyadicStepDeriv f (m + 1) x - dyadicStepDeriv f m x) * dyadicStepDeriv f p x)
      (Set.Icc (0 : ℝ) 1) volume :=
    ((memLp_dyadicStepDeriv f (m + 1)).sub (memLp_dyadicStepDeriv f m)).integrable_mul
      (memLp_dyadicStepDeriv f p)
  rw [integral_Icc_eq_sum_dyadic p _ hint_prod]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_lt : k < 2 ^ p := Finset.mem_range.mp hk
  have hk_le : k + 1 ≤ 2 ^ p := Nat.succ_le_of_lt hk_lt
  let a : ℝ := (k : ℝ) / (2 ^ p : ℝ)
  let b : ℝ := ((k + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)
  let c : ℝ := (2 ^ p : ℝ) *
    (f (cmGridPt (2 ^ p) (k + 1) hk_le) - f (cmGridPt (2 ^ p) k hk_lt.le))
  have hconst : EqOn (dyadicStepDeriv f p) (fun _ ↦ c) (Set.Ico a b) := by
    intro x hx; rw [dyadicStepDeriv, Finset.sum_eq_single ⟨k, hk_lt⟩]
    · change ((2 ^ p : ℝ) * _) * (Set.Ico a b).indicator 1 x = c
      rw [Set.indicator_of_mem hx]; simp [c]
    · intro j _ hne
      have hne_val : j.1 ≠ k := fun hval ↦ hne (Fin.ext hval)
      have hnot : x ∉ Set.Ico ((j.1 : ℝ) / (2 ^ p : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)) := by
        intro hxj
        rcases lt_trichotomy j.1 k with hlt | heq | hgt
        · have : (((j.1 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)) ≤ a :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (by positivity)
          linarith [hxj.2, hx.1]
        · exact hne_val heq
        · have : b ≤ (j.1 : ℝ) / (2 ^ p : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) (by positivity)
          linarith [hx.2, hxj.1]
      rw [Set.indicator_of_notMem hnot]; simp
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hrew : EqOn
      (fun x ↦ (dyadicStepDeriv f (m + 1) x - dyadicStepDeriv f m x) * dyadicStepDeriv f p x)
      (fun x ↦ c * (dyadicStepDeriv f (m + 1) x - dyadicStepDeriv f m x)) (Set.Ico a b) := by
    intro x hx; dsimp only; rw [hconst hx]; ring
  have hsub_Icc : Set.Ico a b ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨(by positivity : (0 : ℝ) ≤ a).trans hx.1,
      hx.2.le.trans (by rw [div_le_one (by positivity)]; exact_mod_cast hk_le)⟩
  have hi_m1 := (integrableOn_of_memLp_two (memLp_dyadicStepDeriv f (m + 1))).mono_set hsub_Icc
  have hi_m := (integrableOn_of_memLp_two (memLp_dyadicStepDeriv f m)).mono_set hsub_Icc
  rw [setIntegral_congr_fun measurableSet_Ico hrew, integral_const_mul, integral_sub hi_m1 hi_m]
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
  have hIco_union : Set.Ico (0 : ℝ) a ∪ Set.Ico a b = Set.Ico (0 : ℝ) b :=
    Set.Ico_union_Ico_eq_Ico (by positivity) hab
  have heval : ∀ n : ℕ, p ≤ n → ∫ x in Set.Ico a b, dyadicStepDeriv f n x =
      f (cmGridPt (2 ^ p) (k + 1) hk_le) - f (cmGridPt (2 ^ p) k hk_lt.le) := by
    intro n hpn
    have hi_0a : IntegrableOn (dyadicStepDeriv f n) (Set.Ico (0 : ℝ) a) volume :=
      (integrableOn_of_memLp_two (memLp_dyadicStepDeriv f n)).mono_set fun x hx ↦
        ⟨hx.1, (hx.2.le.trans hab).trans
          (by rw [div_le_one (by positivity)]; exact_mod_cast hk_le)⟩
    have hi_ab : IntegrableOn (dyadicStepDeriv f n) (Set.Ico a b) volume :=
      (integrableOn_of_memLp_two (memLp_dyadicStepDeriv f n)).mono_set hsub_Icc
    have hadd : ∫ x in Set.Ico (0 : ℝ) b, dyadicStepDeriv f n x =
        (∫ x in Set.Ico (0 : ℝ) a, dyadicStepDeriv f n x) +
          ∫ x in Set.Ico a b, dyadicStepDeriv f n x := by
      rw [← hIco_union,
        setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico hi_0a hi_ab]
    rw [integral_Ico_dyadicStepDeriv f hpn hk_le,
      integral_Ico_dyadicStepDeriv f hpn hk_lt.le] at hadd
    linarith
  rw [heval (m + 1) (hpm.trans (Nat.le_succ m)), heval m hpm, sub_self, mul_zero]

private lemma cameronMartinRate_le_of_forall_discreteEnergy_le {f : C(unitInterval, ℝ)}
    (hf0 : f 0 = 0) {N : ℝ} (_ : 0 ≤ N) (hE : ∀ m : ℕ, discreteEnergy (2 ^ m) f ≤ N) :
    cameronMartinRate f ≤ ENNReal.ofReal N := by
  let G : ℕ → Lp ℝ 2 unitLebesgue := fun m ↦
    (memLp_dyadicStepDeriv f m).toLp (dyadicStepDeriv f m)
  have hnorm_sq : ∀ m : ℕ, ‖G m‖ ^ 2 = 2 * discreteEnergy (2 ^ m) f := by
    intro m
    have h1 : ⟪G m, G m⟫_ℝ = ‖G m‖ ^ 2 := real_inner_self_eq_norm_sq (G m)
    rw [L2.inner_def] at h1
    have hae : ∀ᵐ x ∂unitLebesgue, ⟪(G m : ℝ → ℝ) x, (G m : ℝ → ℝ) x⟫_ℝ =
        dyadicStepDeriv f m x ^ 2 := by
      filter_upwards [MemLp.coeFn_toLp (memLp_dyadicStepDeriv f m)] with x hx
      rw [hx]; simp [sq]
    rw [integral_congr_ae hae] at h1
    change ∫ x in Set.Icc (0 : ℝ) 1, dyadicStepDeriv f m x ^ 2 = ‖G m‖ ^ 2 at h1
    linarith [integral_dyadicStepDeriv_sq f m]
  have horth_le : ∀ {p m : ℕ}, p ≤ m → inner ℝ (G (m + 1) - G m) (G p) = 0 := by
    intro p m hpm
    rw [L2.inner_def]
    have hae : ∀ᵐ x ∂unitLebesgue,
        ⟪((G (m + 1) - G m : Lp ℝ 2 unitLebesgue) : ℝ → ℝ) x, (G p : ℝ → ℝ) x⟫_ℝ =
        (dyadicStepDeriv f (m + 1) x - dyadicStepDeriv f m x) * dyadicStepDeriv f p x := by
      filter_upwards [Lp.coeFn_sub (G (m + 1)) (G m),
        MemLp.coeFn_toLp (memLp_dyadicStepDeriv f (m + 1)),
        MemLp.coeFn_toLp (memLp_dyadicStepDeriv f m),
        MemLp.coeFn_toLp (memLp_dyadicStepDeriv f p)] with x hsub h1 h2 h3
      rw [hsub, Pi.sub_apply, h1, h2, h3]; simp [mul_comm]
    rw [integral_congr_ae hae]
    exact inner_dyadicStepDeriv_diff_of_le f hpm
  have hpyth : ∀ m : ℕ, ‖G (m + 1)‖ ^ 2 = ‖G m‖ ^ 2 + ‖G (m + 1) - G m‖ ^ 2 := by
    intro m
    have hsplit : G (m + 1) = G m + (G (m + 1) - G m) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, real_inner_comm, horth_le le_rfl]; ring
  have hsum_sq : Summable fun m : ℕ ↦ ‖G (m + 1) - G m‖ ^ 2 := by
    refine summable_of_sum_range_le (c := 2 * N) (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have htele : ∑ m ∈ Finset.range n, ‖G (m + 1) - G m‖ ^ 2 = ‖G n‖ ^ 2 - ‖G 0‖ ^ 2 := by
      have : ∀ m, ‖G (m + 1) - G m‖ ^ 2 = ‖G (m + 1)‖ ^ 2 - ‖G m‖ ^ 2 := fun m ↦ by
        linarith [hpyth m]
      simp_rw [this]; exact Finset.sum_range_sub (fun m ↦ ‖G m‖ ^ 2) n
    rw [htele, hnorm_sq n]; linarith [hE n, sq_nonneg ‖G 0‖]
  have hcauchy : CauchySeq G := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hsum_sq.hasSum.tendsto_sum_nat.cauchySeq (ε ^ 2)
      (sq_pos_of_pos hε)
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    suffices hord : ∀ p q : ℕ, M ≤ p → p ≤ q → dist (G p) (G q) < ε by
      rcases le_total m n with hmn | hnm
      · exact hord m n hm hmn
      · rw [dist_comm]; exact hord n m hn hnm
    intro p q hp hpq
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    have hdiff_sq : ∀ r : ℕ, ‖G (p + r) - G p‖ ^ 2 =
        ∑ k ∈ Finset.range r, ‖G (p + k + 1) - G (p + k)‖ ^ 2 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hsplit : G (p + (r + 1)) - G p =
            (G (p + r) - G p) + (G (p + r + 1) - G (p + r)) := by
          rw [← Nat.add_assoc]; abel
        have horth : inner ℝ (G (p + r + 1) - G (p + r)) (G (p + r) - G p) = 0 := by
          rw [inner_sub_right, horth_le le_rfl, horth_le (Nat.le_add_right p r), sub_zero]
        rw [hsplit, norm_add_sq_real, real_inner_comm, horth, ih, Finset.sum_range_succ]; ring
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq
    have htail : ∑ k ∈ Finset.range r, ‖G (p + k + 1) - G (p + k)‖ ^ 2 < ε ^ 2 := by
      have hdist := hM (p + r) (hp.trans (Nat.le_add_right p r)) p hp
      change |∑ k ∈ Finset.range (p + r), ‖G (k + 1) - G k‖ ^ 2 -
        ∑ k ∈ Finset.range p, ‖G (k + 1) - G k‖ ^ 2| < ε ^ 2 at hdist
      rw [abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_add_right p r)) fun _ _ _ ↦ sq_nonneg _))] at hdist
      have hsub_eq : ∑ k ∈ Finset.range (p + r), ‖G (k + 1) - G k‖ ^ 2 -
          ∑ k ∈ Finset.range p, ‖G (k + 1) - G k‖ ^ 2 =
          ∑ k ∈ Finset.range r, ‖G (p + k + 1) - G (p + k)‖ ^ 2 := by
        rw [Finset.sum_range_add]; ring
      linarith
    have hlt_sq : ‖G (p + r) - G p‖ ^ 2 < ε ^ 2 := by linarith [hdiff_sq r]
    nlinarith [norm_nonneg (G (p + r) - G p)]
  obtain ⟨G_lim, hG_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  let g : ℝ → ℝ := (G_lim : ℝ → ℝ)
  have hg2 : MemLp g 2 unitLebesgue := Lp.memLp G_lim
  have hnorm_lim : (1 / 2 : ℝ) * ∫ x in Set.Icc (0 : ℝ) 1, g x ^ 2 ≤ N := by
    have h1 : ⟪G_lim, G_lim⟫_ℝ = ‖G_lim‖ ^ 2 := real_inner_self_eq_norm_sq G_lim
    rw [L2.inner_def] at h1
    change ∫ x in Set.Icc (0 : ℝ) 1, ⟪g x, g x⟫_ℝ = ‖G_lim‖ ^ 2 at h1
    have hsq_eq : ∫ x in Set.Icc (0 : ℝ) 1, g x ^ 2 = ‖G_lim‖ ^ 2 := by
      simpa [sq] using h1
    rw [hsq_eq]
    have hle : ‖G_lim‖ ^ 2 ≤ 2 * N :=
      le_of_tendsto' ((hG_lim.norm).pow 2) fun m ↦ by linarith [hnorm_sq m, hE m]
    linarith
  have hrep_dyadic : ∀ (p j : ℕ) (hj : j ≤ 2 ^ p),
      f (cmGridPt (2 ^ p) j hj) = ∫ s in (0 : ℝ)..(cmGridPt (2 ^ p) j hj).1, g s := by
    intro p j hj
    have htend : Tendsto
        (fun m ↦ ∫ s in (0 : ℝ)..(cmGridPt (2 ^ p) j hj).1, dyadicStepDeriv f m s)
        atTop (𝓝 (∫ s in (0 : ℝ)..(cmGridPt (2 ^ p) j hj).1, g s)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp hG_lim)
      have h0le : (0 : ℝ) ≤ (cmGridPt (2 ^ p) j hj).1 := (cmGridPt (2 ^ p) j hj).2.1
      have hle1 : (cmGridPt (2 ^ p) j hj).1 ≤ 1 := (cmGridPt (2 ^ p) j hj).2.2
      have hi1 : IntervalIntegrable (dyadicStepDeriv f m) volume 0 (cmGridPt (2 ^ p) j hj).1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h0le).mpr
          ((integrableOn_of_memLp_two (memLp_dyadicStepDeriv f m)).mono_set
            (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hle1)))
      have hi2 : IntervalIntegrable g volume 0 (cmGridPt (2 ^ p) j hj).1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h0le).mpr
          ((integrableOn_of_memLp_two hg2).mono_set
            (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hle1)))
      rw [← intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_of_le h0le]
      have hdiff_mem : MemLp (fun s ↦ dyadicStepDeriv f m s - g s) 2 unitLebesgue :=
        (memLp_dyadicStepDeriv f m).sub hg2
      have hsq_eq : ∫ s in Set.Icc (0 : ℝ) 1, (dyadicStepDeriv f m s - g s) ^ 2 =
          ‖G m - G_lim‖ ^ 2 := by
        have h1 : ⟪G m - G_lim, G m - G_lim⟫_ℝ = ‖G m - G_lim‖ ^ 2 :=
          real_inner_self_eq_norm_sq (G m - G_lim)
        rw [L2.inner_def] at h1
        have hae : ∀ᵐ s ∂unitLebesgue,
            ⟪((G m - G_lim : Lp ℝ 2 unitLebesgue) : ℝ → ℝ) s,
              ((G m - G_lim : Lp ℝ 2 unitLebesgue) : ℝ → ℝ) s⟫_ℝ =
            (dyadicStepDeriv f m s - g s) ^ 2 := by
          filter_upwards [Lp.coeFn_sub (G m) G_lim,
            MemLp.coeFn_toLp (memLp_dyadicStepDeriv f m)] with s hsub hm'
          rw [hsub, Pi.sub_apply, hm']; simp [g, sq]
        rw [integral_congr_ae hae] at h1
        exact h1
      have hL1_le : ∫ s in Set.Icc (0 : ℝ) 1, |dyadicStepDeriv f m s - g s| ≤
          ‖G m - G_lim‖ := by
        have hA : 0 ≤ ∫ s in Set.Icc (0 : ℝ) 1, (dyadicStepDeriv f m s - g s) ^ 2 :=
          setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
        have hle := le_sqrt_mul_of_forall_pos_le hA zero_le_one fun c hc ↦ by
          have ham := integral_Ioc_abs_le_amgm (integrableOn_sq_of_memLp hdiff_mem)
            (integrableOn_of_memLp_two hdiff_mem) le_rfl zero_le_one le_rfl hc
          rw [setIntegral_congr_set Ioc_ae_eq_Icc,
            setIntegral_congr_set Ioc_ae_eq_Icc, sub_zero] at ham
          exact ham
        rw [mul_one, hsq_eq, Real.sqrt_sq (norm_nonneg _)] at hle; exact hle
      calc ‖∫ s in Set.Ioc (0 : ℝ) (cmGridPt (2 ^ p) j hj).1, (dyadicStepDeriv f m s - g s)‖
          ≤ ∫ s in Set.Ioc (0 : ℝ) (cmGridPt (2 ^ p) j hj).1, |dyadicStepDeriv f m s - g s| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ s in Set.Icc (0 : ℝ) 1, |dyadicStepDeriv f m s - g s| :=
            setIntegral_mono_set (integrableOn_of_memLp_two hdiff_mem).abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun _ hx ↦ ⟨hx.1.le, hx.2.trans hle1⟩)
        _ ≤ ‖G m - G_lim‖ := hL1_le
    have hev : ∀ᶠ m in atTop,
        ∫ s in (0 : ℝ)..(cmGridPt (2 ^ p) j hj).1, dyadicStepDeriv f m s =
          f (cmGridPt (2 ^ p) j hj) := by
      refine (eventually_ge_atTop p).mono fun m hm ↦ ?_
      rw [intervalIntegral.integral_of_le (cmGridPt (2 ^ p) j hj).2.1,
        ← setIntegral_congr_set Ico_ae_eq_Ioc]
      have hcpt : (cmGridPt (2 ^ p) j hj).1 = (j : ℝ) / ((2 ^ p : ℕ) : ℝ) := rfl
      rw [hcpt]
      push_cast
      rw [integral_Ico_dyadicStepDeriv f hm hj, hf0, sub_zero]
    exact tendsto_nhds_unique tendsto_const_nhds (htend.congr' hev)
  have hrep_all : ∀ t : unitInterval, f t = ∫ s in (0 : ℝ)..t.1, g s := by
    let Fg_fn : unitInterval → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t.1, g s
    have hFg_cont : Continuous Fg_fn := by
      have hg_sq := integrableOn_sq_of_memLp hg2
      have hg_1 := integrableOn_of_memLp_two hg2
      have hA : 0 ≤ ∫ u in Set.Icc (0 : ℝ) 1, g u ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
      let C : ℝ := Real.sqrt (∫ u in Set.Icc (0 : ℝ) 1, g u ^ 2) + 1
      have hC : 0 < C := by positivity
      rw [Metric.continuous_iff]
      intro t ε hε
      refine ⟨(ε / C) ^ 2, sq_pos_of_pos (div_pos hε hC), fun s hst ↦ ?_⟩
      have hbound : |(∫ w in (0 : ℝ)..s.1, g w) - (∫ w in (0 : ℝ)..t.1, g w)| ≤
          Real.sqrt (∫ u in Set.Icc (0 : ℝ) 1, g u ^ 2) * Real.sqrt |(s : ℝ) - t| := by
        have hord : ∀ u v : unitInterval, (u : ℝ) ≤ v →
            |(∫ w in (0 : ℝ)..v.1, g w) - (∫ w in (0 : ℝ)..u.1, g w)| ≤
              Real.sqrt (∫ w in Set.Icc (0 : ℝ) 1, g w ^ 2) * Real.sqrt ((v : ℝ) - u) := by
          intro u v huv
          have hdiff : (∫ w in (0 : ℝ)..v.1, g w) - (∫ w in (0 : ℝ)..u.1, g w) =
              ∫ w in u.1..v.1, g w := by
            rw [sub_eq_iff_eq_add']
            have hi1 : IntervalIntegrable g volume 0 u.1 :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le u.2.1).mpr
                (hg_1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right u.2.2)))
            have hi2 : IntervalIntegrable g volume u.1 v.1 :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
                (hg_1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc u.2.1 v.2.2)))
            exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
          rw [hdiff, intervalIntegral.integral_of_le huv, ← Real.sqrt_mul hA]
          refine le_sqrt_mul_of_forall_pos_le hA (sub_nonneg.mpr huv) fun c hc ↦ ?_
          refine (abs_integral_le_integral_abs.trans
            (integral_Ioc_abs_le_amgm hg_sq hg_1 u.2.1 huv v.2.2 hc)).trans ?_
          have hmono : ∫ w in Set.Ioc u.1 v.1, g w ^ 2 ≤ ∫ w in Set.Icc (0 : ℝ) 1, g w ^ 2 :=
            setIntegral_mono_set hg_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall fun w hw ↦ ⟨u.2.1.trans hw.1.le, hw.2.trans v.2.2⟩)
          linarith [mul_le_mul_of_nonneg_left hmono (div_nonneg hc.le zero_le_two)]
        rcases le_total (t : ℝ) s with hts | hst'
        · rw [abs_of_nonneg (sub_nonneg.mpr hts)]; exact hord t s hts
        · rw [abs_sub_comm, abs_sub_comm (s : ℝ) t, abs_of_nonneg (sub_nonneg.mpr hst')]
          exact hord s t hst'
      change dist _ _ < ε
      rw [Real.dist_eq]
      have hd : |(s : ℝ) - t| < (ε / C) ^ 2 := hst
      have hsqrt : Real.sqrt |(s : ℝ) - t| < ε / C := by
        rw [← Real.sqrt_sq (div_pos hε hC).le]; exact Real.sqrt_lt_sqrt (abs_nonneg _) hd
      calc |(∫ w in (0 : ℝ)..s.1, g w) - (∫ w in (0 : ℝ)..t.1, g w)|
          ≤ C * Real.sqrt |(s : ℝ) - t| :=
            hbound.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
              (Real.sqrt_nonneg _))
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hsqrt hC
        _ = ε := mul_div_cancel₀ ε hC.ne'
    intro t
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp ((f.continuous.sub hFg_cont).continuousAt (x := t)) ε hε
    obtain ⟨p, hp⟩ := exists_nat_gt δ⁻¹
    have hp2 : (p : ℝ) < (2 ^ p : ℝ) := by exact_mod_cast p.lt_two_pow_self
    have h2pos : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
    let j : ℕ := cmFloorIdx (2 ^ p) t
    have hj_le : j ≤ 2 ^ p := (cmFloorIdx_lt (K := 2 ^ p) Nat.one_le_two_pow t).le
    have hmem := mem_Icc_cmFloorIdx (K := 2 ^ p) Nat.one_le_two_pow t
    have hdist : dist (cmGridPt (2 ^ p) j hj_le) t < δ := by
      change |(j : ℝ) / ((2 ^ p : ℕ) : ℝ) - t.1| < δ
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmem.1)]
      push_cast at hmem ⊢
      have hlen : ((j : ℝ) + 1) / (2 ^ p : ℝ) - (j : ℝ) / (2 ^ p : ℝ) =
          ((2 ^ p : ℝ))⁻¹ := by
        field_simp; ring
      have hinv : ((2 ^ p : ℝ))⁻¹ < δ := (inv_lt_comm₀ h2pos hδ).mpr (hp.trans hp2)
      linarith [hmem.2]
    have hdiff := hball hdist
    change dist (f (cmGridPt (2 ^ p) j hj_le) - Fg_fn (cmGridPt (2 ^ p) j hj_le))
      (f t - Fg_fn t) < ε at hdiff
    have hzero : f (cmGridPt (2 ^ p) j hj_le) - Fg_fn (cmGridPt (2 ^ p) j hj_le) = 0 :=
      sub_eq_zero.mpr (hrep_dyadic p j hj_le)
    rw [hzero, dist_zero_left, Real.norm_eq_abs] at hdiff
    rw [Real.dist_eq]
    exact hdiff.le
  exact (cameronMartinRate_le_of_memLp hg2 hrep_all).trans (ENNReal.ofReal_le_ofReal hnorm_lim)

/-- Arzelà–Ascoli compactness criterion on `C(unitInterval, ℝ)` from closedness, uniform pointwise
bound `B`, and equicontinuity. -/
theorem isCompact_of_isClosed_of_equicontinuous_unitInterval {K : Set C(unitInterval, ℝ)}
    (hclosed : IsClosed K) {B : ℝ} (hbound : ∀ f ∈ K, ∀ t : unitInterval, |f t| ≤ B)
    (hequi : ∀ t₀ : unitInterval, ∀ ε > 0, ∃ δ > 0,
      ∀ t : unitInterval, dist t t₀ < δ → ∀ f ∈ K, |f t - f t₀| < ε) :
    IsCompact K := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact unitInterval ℝ
  let A : Set (BoundedContinuousFunction unitInterval ℝ) := e.symm ⁻¹' K
  have hA_closed : IsClosed A := hclosed.preimage e.symm.continuous
  have hA_comp : IsCompact A := by
    refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-B) B) isCompact_Icc A hA_closed
      (fun f t hf ↦ abs_le.mp (hbound (e.symm f) hf t)) (fun t₀ ↦ ?_)
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := hequi t₀ ε hε
    refine ⟨δ, hδ, fun t ht ⟨g, hgK⟩ ↦ ?_⟩
    change dist (g t₀) (g t) < ε
    rw [Real.dist_eq, abs_sub_comm]
    exact hδ_lt t ht (e.symm g) hgK
  have hK_eq : K = e.symm '' A := by
    ext g; constructor
    · intro hg; exact ⟨e g, by simpa [A] using hg, e.symm_apply_apply g⟩
    · rintro ⟨h, hh, rfl⟩; exact hh
  rw [hK_eq]
  exact hA_comp.image e.symm.continuous

/-- The Cameron–Martin rate functional `cameronMartinRate` is a good rate function on
$C([0, 1], \mathbb{R})$ (Proposition `\label{l.2}` of `wr1.tex`). -/
theorem isGoodRateFunction_cameronMartinRate : IsGoodRateFunction cameronMartinRate := by
  have hcomp : ∀ α : ℝ≥0∞, α ≠ ∞ →
      IsCompact {f : C(unitInterval, ℝ) | cameronMartinRate f ≤ α} := by
    intro α hα
    let N : ℝ := α.toReal
    have hN : 0 ≤ N := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hα]
    let S : Set C(unitInterval, ℝ) := {f | cameronMartinRate f ≤ ENNReal.ofReal N}
    have hclosed : IsClosed S := by
      rw [← closure_eq_iff_isClosed]
      refine subset_antisymm (fun f hf ↦ ?_) subset_closure
      obtain ⟨u, huS, hutend⟩ := mem_closure_iff_seq_limit.mp hf
      have heval : ∀ t : unitInterval, Tendsto (fun n ↦ u n t) atTop (𝓝 (f t)) :=
        fun t ↦ ((by fun_prop : Continuous fun g : C(unitInterval, ℝ) ↦ g t).tendsto f).comp
          hutend
      have hf0 : f 0 = 0 := tendsto_nhds_unique (heval 0) (by
        simp_rw [fun n ↦ (isACZeroOnIcc_of_cameronMartinRate_lt_top
          (lt_of_le_of_lt (huS n) ENNReal.ofReal_lt_top)).1]
        exact tendsto_const_nhds)
      refine cameronMartinRate_le_of_forall_discreteEnergy_le hf0 hN fun m ↦ ?_
      have hEtend : Tendsto (fun n ↦ discreteEnergy (2 ^ m) (u n)) atTop
          (𝓝 (discreteEnergy (2 ^ m) f)) := by
        dsimp only [discreteEnergy]
        refine tendsto_const_nhds.mul ?_
        have hsum_tend : ∀ s : Finset (Fin (2 ^ m)),
            Tendsto (fun n ↦ ∑ k ∈ s, ((2 ^ m : ℕ) : ℝ) *
              (u n (cmGridPt (2 ^ m) (k.1 + 1) (Nat.succ_le_of_lt k.2)) -
                u n (cmGridPt (2 ^ m) k.1 k.2.le)) ^ 2) atTop
              (𝓝 (∑ k ∈ s, ((2 ^ m : ℕ) : ℝ) *
                (f (cmGridPt (2 ^ m) (k.1 + 1) (Nat.succ_le_of_lt k.2)) -
                  f (cmGridPt (2 ^ m) k.1 k.2.le)) ^ 2)) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert k s hk ih =>
            simp_rw [Finset.sum_insert hk]
            exact (tendsto_const_nhds.mul (((heval _).sub (heval _)).pow 2)).add ih
        exact hsum_tend Finset.univ
      exact le_of_tendsto' hEtend fun n ↦
        discreteEnergy_le_of_cameronMartinRate_le hN (huS n) (2 ^ m)
    refine isCompact_of_isClosed_of_equicontinuous_unitInterval hclosed
      (B := Real.sqrt (2 * N)) (fun f hf t ↦ ?_) (fun t₀ ε hε ↦ ?_)
    · have hf0 : f 0 = 0 :=
        (isACZeroOnIcc_of_cameronMartinRate_lt_top (lt_of_le_of_lt hf ENNReal.ofReal_lt_top)).1
      have h1 := abs_sub_le_of_cameronMartinRate_le hN hf 0 t
      rw [hf0, sub_zero, Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1] at h1
      have h2 : Real.sqrt (t : ℝ) ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt t.2.2
      nlinarith [Real.sqrt_nonneg (2 * N), Real.sqrt_nonneg (t : ℝ)]
    · let C : ℝ := Real.sqrt (2 * N) + 1
      have hC : 0 < C := by positivity
      refine ⟨(ε / C) ^ 2, sq_pos_of_pos (div_pos hε hC), fun t ht g hgS ↦ ?_⟩
      change dist ((t : ℝ)) t₀ < (ε / C) ^ 2 at ht
      rw [Real.dist_eq] at ht
      have hsqrt : Real.sqrt |(t : ℝ) - t₀| < ε / C := by
        rw [← Real.sqrt_sq (div_pos hε hC).le]; exact Real.sqrt_lt_sqrt (abs_nonneg _) ht
      calc |g t - g t₀|
          ≤ Real.sqrt (2 * N) * Real.sqrt |(t : ℝ) - t₀| :=
            abs_sub_le_of_cameronMartinRate_le hN hgS t₀ t
        _ ≤ C * Real.sqrt |(t : ℝ) - t₀| :=
            mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (Real.sqrt_nonneg _)
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hsqrt hC
        _ = ε := mul_div_cancel₀ ε hC.ne'
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr fun α ↦ ?_, hcomp⟩
  rcases eq_or_ne α ∞ with rfl | hα
  · simp
  · exact (hcomp α hα).isClosed

/-- The contracted Cameron–Martin rate functional `cameronMartinRateLp p` is a good rate function
on $L^p([0, 1])$ (`1 ≤ p`). -/
theorem isGoodRateFunction_cameronMartinRateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsGoodRateFunction (cameronMartinRateLp p) :=
  isGoodRateFunction_cameronMartinRate.contractedRate (continuous_continuousToLp p)

/-- The contracted Cameron–Martin rate functional `cameronMartinRateL1` is a good rate function on
$L^1([0, 1])$ (Proposition `\label{l.2}` and Lemma `\label{l.1}` of `wr1.tex`). -/
theorem isGoodRateFunction_cameronMartinRateL1 : IsGoodRateFunction cameronMartinRateL1 :=
  isGoodRateFunction_cameronMartinRateLp 1

end Papers.arxiv_2512_06325
