module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, Antti V. Vähäkangas,
   "Limits at infinity for Hajłasz-Sobolev functions in metric spaces", arXiv:2506.05037v1,
   https://arxiv.org/abs/2506.05037v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05037.MetricMeasure
public import Papers.arxiv_2506_05037.Medians

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Hajłasz–Sobolev Spaces, Capacity, and Quasicontinuity

This module formalizes fractional Hajłasz–Sobolev spaces $\dot{M}^{s,p}(X)$ and $M^{s,p}(X)$
($0 < s \le 1$, $0 < p < \infty$), the $M^{s,p}$-capacity $\mathrm{Cap}_{M^{s,p}}$, and
$M^{s,p}$-quasicontinuous functions on metric measure spaces, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.05037».lpQuasiNorm`, `Papers.«arxiv-2506.05037».InLp`:
  $L^p$ quasi-norm on `X → ℝ≥0∞` and membership in $L^p(X)$ for `EReal`-valued functions.
* `Papers.«arxiv-2506.05037».IsSGradient`:
  fractional $s$-gradients $\mathcal{D}_s(u)$, closure under negation, absolute value,
  addition, subtraction, scalar multiplication, clamping, and bounded countable suprema.
* `Papers.«arxiv-2506.05037».hajlaszDotSeminorm`, `Papers.«arxiv-2506.05037».MemDotHajlasz`,
  `Papers.«arxiv-2506.05037».hajlaszNorm`, `Papers.«arxiv-2506.05037».MemHajlasz`,
  `Papers.«arxiv-2506.05037».memHajlasz_cutoff`:
  homogeneous and inhomogeneous Hajłasz–Sobolev spaces $\dot{M}^{s,p}(X)$ and $M^{s,p}(X)$,
  a.e. invariance, scaling, quasi-triangle bounds, clamping stability, and Lipschitz cutoffs.
* `Papers.«arxiv-2506.05037».hajlaszCapacity`, `Papers.«arxiv-2506.05037».hajlaszCapacity_mono`,
  `Papers.«arxiv-2506.05037».hajlaszCapacity_iUnion_le`,
  `Papers.«arxiv-2506.05037».hajlaszCapacity_eq_iInf_open`,
  `Papers.«arxiv-2506.05037».measure_le_hajlaszCapacity`:
  $M^{s,p}$-capacity, monotonicity, countable quasi-subadditivity, outer capacity property, and
  measure domination.
* `Papers.«arxiv-2506.05037».IsMSpQuasicontinuous`,
  `Papers.«arxiv-2506.05037».isMSpQuasicontinuous_open`,
  `Papers.«arxiv-2506.05037».hajlaszCapacity_open_diff_null`,
  `Papers.«arxiv-2506.05037».hajlaszCapacity_ne_eq_zero_of_ae_eq`:
  $M^{s,p}$-quasicontinuity, open exceptional set reduction, algebraic closure, null-set
  invariance on open sets, and $M^{s,p}$-quasieverywhere uniqueness of a.e.-equal
  quasicontinuous functions.
* `Papers.«arxiv-2506.05037».exists_memHajlasz_quasicontinuous_witness_real`:
  non-vacuity witness on completed Lebesgue measure on $\mathbb{R}$.

## Source correspondence

* `AV_Limit_at_infinity.tex`, Section 4 part 1
  (`s.function_spaces`): `def:d.haj`, `def:d.h_cap`, `lem:l.cap_basic`, `def:d.qc`,
  `lem:prop0`, and `lem:prop0-1`.
-/

@[expose] public section

namespace Papers.arxiv_2506_05037

open MeasureTheory Set Filter ENNReal
open scoped NNReal Topology

noncomputable section

private lemma two_rpow_lt_top (x : ℝ) : (2 : ℝ≥0∞) ^ x < ⊤ := by
  rcases le_or_gt 0 x with hx | hx
  · exact ENNReal.rpow_lt_top_of_nonneg hx ofNat_ne_top
  · exact (ENNReal.rpow_le_one_of_one_le_of_neg one_le_two hx).trans_lt one_lt_top

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  simpa only [max_comm (0 : ℝ)] using abs_max_sub_max_le_abs a b 0

private lemma abs_min_one_sub_le (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
  have h : ∀ x y : ℝ, min 1 x - min 1 y ≤ |x - y| := fun x y ↦ by
    rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy <;>
      simp [hx, hy] <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
  exact abs_le.mpr ⟨by linarith [h b a, abs_sub_comm a b], h a b⟩

/-! ### 1. L^p Quasi-Norm and InLp -/

section LpQuasiNorm

variable {X : Type*} [MeasurableSpace X]

/-- The `L^p` quasi-norm `(∫⁻ x, f x ^ p ∂μ) ^ (1 / p)` for `f : X → ℝ≥0∞` and `0 < p < ∞`. -/
def lpQuasiNorm (p : ℝ) (μ : Measure X) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, f x ^ p ∂μ) ^ (1 / p)

lemma lpQuasiNorm_def (p : ℝ) (μ : Measure X) (f : X → ℝ≥0∞) :
    lpQuasiNorm p μ f = (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) := rfl

theorem lpQuasiNorm_rpow {p : ℝ} (hp : 0 < p) (μ : Measure X) (f : X → ℝ≥0∞) :
    lpQuasiNorm p μ f ^ p = ∫⁻ x, f x ^ p ∂μ := by
  rw [lpQuasiNorm_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

@[simp]
theorem lpQuasiNorm_zero {p : ℝ} (hp : 0 < p) (μ : Measure X) :
    lpQuasiNorm p μ (0 : X → ℝ≥0∞) = 0 := by
  rw [lpQuasiNorm_def]; simp_rw [Pi.zero_apply, ENNReal.zero_rpow_of_pos hp]
  rw [lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

theorem lpQuasiNorm_congr_ae {p : ℝ} {μ : Measure X} {f g : X → ℝ≥0∞} (hfg : f =ᵐ[μ] g) :
    lpQuasiNorm p μ f = lpQuasiNorm p μ g := by
  rw [lpQuasiNorm_def, lpQuasiNorm_def, lintegral_congr_ae (hfg.mono fun _ h ↦ by rw [h])]

theorem lpQuasiNorm_mono_ae {p : ℝ} (hp : 0 ≤ p) {μ : Measure X} {f g : X → ℝ≥0∞}
    (hfg : f ≤ᵐ[μ] g) : lpQuasiNorm p μ f ≤ lpQuasiNorm p μ g :=
  ENNReal.rpow_le_rpow (lintegral_mono_ae (hfg.mono fun _ h ↦ ENNReal.rpow_le_rpow h hp))
    (one_div_nonneg.mpr hp)

theorem lpQuasiNorm_mono {p : ℝ} (hp : 0 ≤ p) {μ : Measure X} {f g : X → ℝ≥0∞}
    (hfg : ∀ x, f x ≤ g x) : lpQuasiNorm p μ f ≤ lpQuasiNorm p μ g :=
  lpQuasiNorm_mono_ae hp (ae_of_all _ hfg)

theorem lpQuasiNorm_const_mul {p : ℝ} (hp : 0 < p) {μ : Measure X} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (f : X → ℝ≥0∞) : lpQuasiNorm p μ (fun x ↦ c * f x) = c * lpQuasiNorm p μ f := by
  have hcp : c ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le hc
  simp only [lpQuasiNorm_def, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    lintegral_const_mul' (c ^ p) _ hcp, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem lpQuasiNorm_const_smul {p : ℝ} (hp : 0 < p) {μ : Measure X} (c : ℝ≥0)
    (f : X → ℝ≥0∞) : lpQuasiNorm p μ (c • f) = (c : ℝ≥0∞) * lpQuasiNorm p μ f := by
  have heq : c • f = fun x ↦ (c : ℝ≥0∞) * f x := by ext x; simp [ENNReal.smul_def]
  rw [heq]; exact lpQuasiNorm_const_mul hp ENNReal.coe_ne_top f

theorem lpQuasiNorm_const_mul_aemeasurable {p : ℝ} (hp : 0 < p) {μ : Measure X} (c : ℝ≥0∞)
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    lpQuasiNorm p μ (fun x ↦ c * f x) = c * lpQuasiNorm p μ f := by
  simp only [lpQuasiNorm_def, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    lintegral_const_mul'' (c ^ p) (hf.pow_const p),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem lpQuasiNorm_add_le_of_one_le {p : ℝ} (hp : 1 ≤ p) {μ : Measure X} {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    lpQuasiNorm p μ (f + g) ≤ lpQuasiNorm p μ f + lpQuasiNorm p μ g :=
  ENNReal.lintegral_Lp_add_le hf hg hp

theorem lpQuasiNorm_add_le_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {μ : Measure X}
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (g : X → ℝ≥0∞) :
    lpQuasiNorm p μ (f + g) ≤ (2 : ℝ≥0∞) ^ (1 / p - 1) * (lpQuasiNorm p μ f + lpQuasiNorm p μ g) :=
  ENNReal.lintegral_Lp_add_le_of_le_one hf hp0.le hp1

theorem lpQuasiNorm_add_le {p : ℝ} (hp : 0 < p) {μ : Measure X} {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    lpQuasiNorm p μ (f + g) ≤
      max 1 ((2 : ℝ≥0∞) ^ (1 / p - 1)) * (lpQuasiNorm p μ f + lpQuasiNorm p μ g) := by
  rcases le_or_gt 1 p with hp1 | hp1
  · exact (lpQuasiNorm_add_le_of_one_le hp1 hf hg).trans
      (le_mul_of_one_le_left bot_le (le_max_left _ _))
  · exact (lpQuasiNorm_add_le_of_le_one hp hp1.le hf g).trans
      (mul_le_mul_left (le_max_right _ _) _)

theorem lpQuasiNorm_add_rpow_le {p : ℝ} (hp : 0 < p) {μ : Measure X} {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    lpQuasiNorm p μ (f + g) ^ p ≤
      (2 : ℝ≥0∞) ^ p * (lpQuasiNorm p μ f ^ p + lpQuasiNorm p μ g ^ p) := by
  rw [lpQuasiNorm_rpow hp, lpQuasiNorm_rpow hp, lpQuasiNorm_rpow hp]
  refine (lintegral_mono fun _ ↦
    ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ofNat_ne_top),
    lintegral_add_left' (hf.pow_const p)]

theorem lpQuasiNorm_lt_top_iff {p : ℝ} (hp : 0 < p) {μ : Measure X} {f : X → ℝ≥0∞} :
    lpQuasiNorm p μ f < ⊤ ↔ ∫⁻ x, f x ^ p ∂μ < ⊤ := by
  rw [lpQuasiNorm_def, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)]

theorem lpQuasiNorm_eq_zero_iff_ae {p : ℝ} (hp : 0 < p) {μ : Measure X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) : lpQuasiNorm p μ f = 0 ↔ f =ᵐ[μ] 0 := by
  rw [lpQuasiNorm_def, ENNReal.rpow_eq_zero_iff]; constructor
  · rintro (⟨h0, _⟩ | ⟨_, hneg⟩)
    · rw [lintegral_eq_zero_iff' (hf.pow_const p)] at h0
      exact h0.mono fun _ hx ↦
        ((ENNReal.rpow_eq_zero_iff.mp hx).resolve_right fun h ↦ hp.not_ge h.2.le).1
    · exact absurd (one_div_pos.mpr hp) hneg.not_gt
  · intro h0; refine Or.inl ⟨?_, one_div_pos.mpr hp⟩
    rw [lintegral_eq_zero_iff' (hf.pow_const p)]; exact h0.mono fun _ hx ↦ by simp [hx, hp]

/-- Membership in `L^p(X)` for an `EReal`-valued function: `u ∈ L^0(X)` and
`lpQuasiNorm p μ (fun x ↦ (u x).abs) < ⊤`. -/
def InLp (p : ℝ) (μ : Measure X) (u : X → EReal) : Prop :=
  InL0 μ u ∧ lpQuasiNorm p μ (fun x ↦ (u x).abs) < ⊤

lemma inLp_def (p : ℝ) (μ : Measure X) (u : X → EReal) :
    InLp p μ u = (InL0 μ u ∧ lpQuasiNorm p μ (fun x ↦ (u x).abs) < ⊤) := rfl

@[grind =]
lemma inLp_iff {p : ℝ} {μ : Measure X} {u : X → EReal} :
    InLp p μ u ↔ InL0 μ u ∧ lpQuasiNorm p μ (fun x ↦ (u x).abs) < ⊤ := Iff.rfl

namespace InLp

variable {p : ℝ} {μ : Measure X} {u v : X → EReal}

lemma inL0 (hu : InLp p μ u) : InL0 μ u := hu.1
lemma measurable (hu : InLp p μ u) : Measurable u := hu.1.measurable
lemma lpQuasiNorm_lt_top (hu : InLp p μ u) : lpQuasiNorm p μ (fun x ↦ (u x).abs) < ⊤ := hu.2

theorem lintegral_rpow_lt_top (hp : 0 < p) (hu : InLp p μ u) :
    ∫⁻ x, (u x).abs ^ p ∂μ < ⊤ := (lpQuasiNorm_lt_top_iff hp).mp hu.2

theorem zero (hp : 0 < p) (μ : Measure X) : InLp p μ (0 : X → EReal) :=
  ⟨InL0.const μ 0, by
    rw [show (fun x : X ↦ ((0 : X → EReal) x).abs) = (0 : X → ℝ≥0∞) by ext x; simp,
      lpQuasiNorm_zero hp]
    exact ENNReal.zero_lt_top⟩

theorem congr_ae {μ : Measure X} [μ.IsComplete] {u v : X → EReal} (hu : InLp p μ u)
    (huv : u =ᵐ[μ] v) : InLp p μ v :=
  ⟨hu.1.congr_ae huv, by
    rw [← lpQuasiNorm_congr_ae (huv.mono fun _ hx ↦ congrArg EReal.abs hx)]; exact hu.2⟩

theorem neg (hu : InLp p μ u) : InLp p μ (fun x ↦ -u x) :=
  ⟨hu.1.neg, by simpa only [EReal.abs_neg] using hu.2⟩

theorem erealAbs (hu : InLp p μ u) :
    InLp p μ (fun x ↦ Papers.arxiv_2506_05037.erealAbs (u x)) :=
  ⟨hu.1.erealAbs, by
    rw [show (fun x ↦ (Papers.arxiv_2506_05037.erealAbs (u x)).abs) = fun x ↦ (u x).abs by
      ext x; cases u x <;> simp [erealAbs_coe, EReal.abs_def]]
    exact hu.2⟩

theorem const_mul (hp : 0 < p) (hu : InLp p μ u) (c : ℝ) :
    InLp p μ (fun x ↦ (c : EReal) * u x) := by
  refine ⟨hu.1.const_mul c, ?_⟩
  rw [show (fun x ↦ ((c : EReal) * u x).abs) = fun x ↦ ENNReal.ofReal |c| * (u x).abs by
    ext x; rw [EReal.abs_mul, EReal.abs_def]]
  rw [lpQuasiNorm_const_mul (μ := μ) hp ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2

theorem add (hp : 0 < p) (hu : InLp p μ u) (hv : InLp p μ v) :
    InLp p μ (fun x ↦ u x + v x) :=
  ⟨hu.1.add hv.1, (lpQuasiNorm_mono (μ := μ) hp.le fun x ↦ abs_add_le_ereal (u x) (v x)).trans_lt
    ((lpQuasiNorm_add_le (μ := μ) hp (measurable_ereal_abs.comp hu.measurable).aemeasurable
      (measurable_ereal_abs.comp hv.measurable).aemeasurable).trans_lt (ENNReal.mul_lt_top
        (max_lt ENNReal.one_lt_top (two_rpow_lt_top _)) (ENNReal.add_lt_top.mpr ⟨hu.2, hv.2⟩)))⟩

theorem sub (hp : 0 < p) (hu : InLp p μ u) (hv : InLp p μ v) :
    InLp p μ (fun x ↦ u x - v x) := by simpa only [sub_eq_add_neg] using hu.add hp hv.neg

end InLp

end LpQuasiNorm

/-! ### 2. Fractional s-Gradients and Clamping -/

section SGradients

/-- Truncation of an `EReal` value onto `[0, 1]`. -/
def clamp01 (x : EReal) : EReal := min 1 (max 0 x)

lemma clamp01_def (x : EReal) : clamp01 x = min 1 (max 0 x) := rfl
lemma clamp01_nonneg (x : EReal) : 0 ≤ clamp01 x := le_min zero_le_one (le_max_left 0 x)
lemma clamp01_le_one (x : EReal) : clamp01 x ≤ 1 := min_le_left 1 (max 0 x)
lemma clamp01_ne_bot (x : EReal) : clamp01 x ≠ ⊥ :=
  ((EReal.bot_lt_coe 0).trans_le (clamp01_nonneg x)).ne'
lemma clamp01_ne_top (x : EReal) : clamp01 x ≠ ⊤ :=
  ((clamp01_le_one x).trans_lt (EReal.coe_lt_top 1)).ne

lemma clamp01_eq_one_of_one_le {x : EReal} (hx : 1 ≤ x) : clamp01 x = 1 := by
  rw [clamp01_def, max_eq_right (zero_le_one.trans hx), min_eq_left hx]

private lemma clamp01_coe_real (r : ℝ) :
    clamp01 (r : EReal) = ((min (1 : ℝ) (max (0 : ℝ) r) : ℝ) : EReal) := by
  rw [clamp01_def, ← EReal.coe_zero, ← EReal.coe_one,
    ← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_strictMono.monotone.map_min]

lemma clamp01_abs_le (x : EReal) : (clamp01 x).abs ≤ x.abs := by
  cases x with
  | bot => simp
  | top => simp
  | coe r =>
    rw [clamp01_coe_real, EReal.abs_def, EReal.abs_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (le_min zero_le_one (le_max_left 0 r))]
    rcases le_total r 0 with hr0 | hr0
    · simp [hr0]
    · exact (min_le_right 1 _).trans (by rw [max_eq_right hr0]; exact le_abs_self r)

lemma clamp01_toReal_eq {x : EReal} (hx_bot : x ≠ ⊥) (hx_top : x ≠ ⊤) :
    (clamp01 x).toReal = min 1 (max 0 x.toReal) := by
  conv_lhs => rw [← EReal.coe_toReal hx_top hx_bot, clamp01_coe_real, EReal.toReal_coe]

lemma abs_toReal_clamp01_sub_le {x y : EReal} (hx_bot : x ≠ ⊥) (hx_top : x ≠ ⊤)
    (hy_bot : y ≠ ⊥) (hy_top : y ≠ ⊤) :
    |(clamp01 x).toReal - (clamp01 y).toReal| ≤ |x.toReal - y.toReal| := by
  rw [clamp01_toReal_eq hx_bot hx_top, clamp01_toReal_eq hy_bot hy_top]
  exact (abs_min_one_sub_le _ _).trans (abs_max_zero_sub_le _ _)

theorem measurable_clamp01 : Measurable clamp01 :=
  measurable_const.min (measurable_const.max measurable_id)

lemma InL0.clamp01 {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → EReal}
    (hu : InL0 μ u) : InL0 μ (fun x ↦ Papers.arxiv_2506_05037.clamp01 (u x)) :=
  ⟨measurable_clamp01.comp hu.measurable,
    ae_of_all _ fun x ↦ ⟨clamp01_ne_bot (u x), clamp01_ne_top (u x)⟩⟩

lemma InLp.clamp01 {X : Type*} [MeasurableSpace X] {p : ℝ} (hp : 0 ≤ p) {μ : Measure X}
    {u : X → EReal} (hu : InLp p μ u) :
    InLp p μ (fun x ↦ Papers.arxiv_2506_05037.clamp01 (u x)) :=
  ⟨hu.inL0.clamp01,
    (lpQuasiNorm_mono hp fun x ↦ clamp01_abs_le (u x)).trans_lt hu.lpQuasiNorm_lt_top⟩

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- `IsSGradient s μ u g` holds when `u ∈ L^0(X)`, `g : X → ℝ≥0∞` is measurable, and outside a
`μ`-null set `E`, all pairs `x, y ∉ E` have finite `u x, u y` satisfying
`|(u x).toReal - (u y).toReal| ≤ dist x y ^ s * (g x + g y)`. -/
def IsSGradient (s : ℝ) (μ : Measure X) (u : X → EReal) (g : X → ℝ≥0∞) : Prop :=
  InL0 μ u ∧ Measurable g ∧
    ∃ E : Set X, μ E = 0 ∧ ∀ ⦃x : X⦄, x ∉ E → ∀ ⦃y : X⦄, y ∉ E →
      u x ≠ ⊥ ∧ u x ≠ ⊤ ∧ u y ≠ ⊥ ∧ u y ≠ ⊤ ∧
      ENNReal.ofReal |(u x).toReal - (u y).toReal| ≤
        ENNReal.ofReal (dist x y ^ s) * (g x + g y)

lemma isSGradient_def (s : ℝ) (μ : Measure X) (u : X → EReal) (g : X → ℝ≥0∞) :
    IsSGradient s μ u g =
      (InL0 μ u ∧ Measurable g ∧
        ∃ E : Set X, μ E = 0 ∧ ∀ ⦃x : X⦄, x ∉ E → ∀ ⦃y : X⦄, y ∉ E →
          u x ≠ ⊥ ∧ u x ≠ ⊤ ∧ u y ≠ ⊥ ∧ u y ≠ ⊤ ∧
          ENNReal.ofReal |(u x).toReal - (u y).toReal| ≤
            ENNReal.ofReal (dist x y ^ s) * (g x + g y)) := rfl

@[grind =]
lemma isSGradient_iff {s : ℝ} {μ : Measure X} {u : X → EReal} {g : X → ℝ≥0∞} :
    IsSGradient s μ u g ↔
      InL0 μ u ∧ Measurable g ∧
        ∃ E : Set X, μ E = 0 ∧ ∀ ⦃x : X⦄, x ∉ E → ∀ ⦃y : X⦄, y ∉ E →
          u x ≠ ⊥ ∧ u x ≠ ⊤ ∧ u y ≠ ⊥ ∧ u y ≠ ⊤ ∧
          ENNReal.ofReal |(u x).toReal - (u y).toReal| ≤
            ENNReal.ofReal (dist x y ^ s) * (g x + g y) := Iff.rfl

namespace IsSGradient

lemma inL0 {s : ℝ} {μ : Measure X} {u : X → EReal} {g : X → ℝ≥0∞}
    (hg : IsSGradient s μ u g) : InL0 μ u := hg.1
lemma measurable {s : ℝ} {μ : Measure X} {u : X → EReal} {g : X → ℝ≥0∞}
    (hg : IsSGradient s μ u g) : Measurable g := hg.2.1

theorem le_of_forall {s : ℝ} {μ : Measure X} {u : X → EReal} {g : X → ℝ≥0∞}
    (hu : InL0 μ u) (hg : Measurable g)
    (hpt : ∀ x y : X, u x ≠ ⊥ → u x ≠ ⊤ → u y ≠ ⊥ → u y ≠ ⊤ →
      ENNReal.ofReal |(u x).toReal - (u y).toReal| ≤
        ENNReal.ofReal (dist x y ^ s) * (g x + g y)) :
    IsSGradient s μ u g :=
  ⟨hu, hg, {x | u x = ⊥ ∨ u x = ⊤},
    by rw [show {x | u x = ⊥ ∨ u x = ⊤} = {x | ¬ (u x ≠ ⊥ ∧ u x ≠ ⊤)} by
        ext x; simp only [mem_ofPred_eq]; tauto]; exact ae_iff.mp hu.ae_finite,
    fun x hx y hy ↦ ⟨(not_or.mp hx).1, (not_or.mp hx).2, (not_or.mp hy).1, (not_or.mp hy).2,
      hpt x y (not_or.mp hx).1 (not_or.mp hx).2 (not_or.mp hy).1 (not_or.mp hy).2⟩⟩

theorem congr_ae {s : ℝ} {μ : Measure X} [μ.IsComplete] {u v : X → EReal} {g : X → ℝ≥0∞}
    (hg : IsSGradient s μ u g) (huv : u =ᵐ[μ] v) : IsSGradient s μ v g := by
  rcases hg with ⟨hu, hg_meas, E, hE, hpt⟩
  refine ⟨hu.congr_ae huv, hg_meas, E ∪ {x | u x ≠ v x},
    measure_union_null hE (ae_iff.mp huv), fun x hx y hy ↦ ?_⟩
  rw [← not_not.mp fun h ↦ hx (Or.inr h), ← not_not.mp fun h ↦ hy (Or.inr h)]
  exact hpt (fun h ↦ hx (Or.inl h)) (fun h ↦ hy (Or.inl h))

theorem mono_ae {s : ℝ} {μ : Measure X} {u : X → EReal} {g₁ g₂ : X → ℝ≥0∞}
    (hg : IsSGradient s μ u g₁) (hg₂ : Measurable g₂) (hle : g₁ ≤ᵐ[μ] g₂) :
    IsSGradient s μ u g₂ := by
  rcases hg with ⟨hu, _, E, hE, hpt⟩
  refine ⟨hu, hg₂, E ∪ {x | ¬ g₁ x ≤ g₂ x}, measure_union_null hE (ae_iff.mp hle),
    fun x hx y hy ↦ ?_⟩
  obtain ⟨hxb, hxt, hyb, hyt, hineq⟩ := hpt (fun h ↦ hx (Or.inl h)) (fun h ↦ hy (Or.inl h))
  exact ⟨hxb, hxt, hyb, hyt, hineq.trans (mul_le_mul_right
    (add_le_add (not_not.mp fun h ↦ hx (Or.inr h)) (not_not.mp fun h ↦ hy (Or.inr h))) _)⟩

theorem const (s : ℝ) (μ : Measure X) (c : ℝ) : IsSGradient s μ (fun _ ↦ (c : EReal)) 0 :=
  le_of_forall (InL0.const μ c) measurable_zero fun _ _ _ _ _ _ ↦ by simp

theorem neg {s : ℝ} {μ : Measure X} {u : X → EReal} {g : X → ℝ≥0∞}
    (hg : IsSGradient s μ u g) : IsSGradient s μ (fun x ↦ -u x) g := by
  rcases hg with ⟨hu, hg_meas, E, hE, hpt⟩
  refine ⟨hu.neg, hg_meas, E, hE, fun x hx y hy ↦ ?_⟩
  obtain ⟨hxb, hxt, hyb, hyt, hineq⟩ := hpt hx hy
  exact ⟨by simp [hxt], by simp [hxb], by simp [hyt], by simp [hyb],
    by simpa only [EReal.toReal_neg_eq, neg_sub_neg, abs_sub_comm] using hineq⟩

theorem abs {s : ℝ} {μ : Measure X} {u : X → EReal} {g : X → ℝ≥0∞}
    (hg : IsSGradient s μ u g) :
    IsSGradient s μ (fun x ↦ Papers.arxiv_2506_05037.erealAbs (u x)) g := by
  rcases hg with ⟨hu, hg_meas, E, hE, hpt⟩
  refine ⟨hu.erealAbs, hg_meas, E, hE, fun x hx y hy ↦ ?_⟩
  obtain ⟨hxb, hxt, hyb, hyt, hineq⟩ := hpt hx hy
  refine ⟨erealAbs_ne_bot _, erealAbs_ne_top_iff.mpr ⟨hxb, hxt⟩,
    erealAbs_ne_bot _, erealAbs_ne_top_iff.mpr ⟨hyb, hyt⟩, ?_⟩
  dsimp only; rw [← EReal.coe_toReal hxt hxb, ← EReal.coe_toReal hyt hyb, erealAbs_coe,
    erealAbs_coe, EReal.toReal_coe, EReal.toReal_coe]
  exact (ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub _ _)).trans hineq

theorem add {s : ℝ} {μ : Measure X} {u₁ u₂ : X → EReal} {g₁ g₂ : X → ℝ≥0∞}
    (hg₁ : IsSGradient s μ u₁ g₁) (hg₂ : IsSGradient s μ u₂ g₂) :
    IsSGradient s μ (fun x ↦ u₁ x + u₂ x) (fun x ↦ g₁ x + g₂ x) := by
  rcases hg₁ with ⟨hu₁, hg₁m, E₁, hE₁, hpt₁⟩
  rcases hg₂ with ⟨hu₂, hg₂m, E₂, hE₂, hpt₂⟩
  refine ⟨hu₁.add hu₂, hg₁m.add hg₂m, E₁ ∪ E₂, measure_union_null hE₁ hE₂,
    fun x hx y hy ↦ ?_⟩
  obtain ⟨hx₁b, hx₁t, hy₁b, hy₁t, h₁⟩ := hpt₁ (fun h ↦ hx (Or.inl h)) (fun h ↦ hy (Or.inl h))
  obtain ⟨hx₂b, hx₂t, hy₂b, hy₂t, h₂⟩ := hpt₂ (fun h ↦ hx (Or.inr h)) (fun h ↦ hy (Or.inr h))
  refine ⟨EReal.add_ne_bot_iff.mpr ⟨hx₁b, hx₂b⟩, EReal.add_ne_top hx₁t hx₂t,
    EReal.add_ne_bot_iff.mpr ⟨hy₁b, hy₂b⟩, EReal.add_ne_top hy₁t hy₂t, ?_⟩
  rw [EReal.toReal_add hx₁t hx₁b hx₂t hx₂b, EReal.toReal_add hy₁t hy₁b hy₂t hy₂b,
    add_sub_add_comm]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact (add_le_add h₁ h₂).trans_eq (by rw [← mul_add, add_add_add_comm])

theorem sub {s : ℝ} {μ : Measure X} {u₁ u₂ : X → EReal} {g₁ g₂ : X → ℝ≥0∞}
    (hg₁ : IsSGradient s μ u₁ g₁) (hg₂ : IsSGradient s μ u₂ g₂) :
    IsSGradient s μ (fun x ↦ u₁ x - u₂ x) (fun x ↦ g₁ x + g₂ x) := by
  simpa only [sub_eq_add_neg] using hg₁.add hg₂.neg

theorem const_mul {s : ℝ} {μ : Measure X} {u : X → EReal} {g : X → ℝ≥0∞}
    (hg : IsSGradient s μ u g) (c : ℝ) :
    IsSGradient s μ (fun x ↦ (c : EReal) * u x) (fun x ↦ ENNReal.ofReal |c| * g x) := by
  rcases hg with ⟨hu, hg_meas, E, hE, hpt⟩
  refine ⟨hu.const_mul c, measurable_const.mul hg_meas, E, hE, fun x hx y hy ↦ ?_⟩
  obtain ⟨hxb, hxt, hyb, hyt, hineq⟩ := hpt hx hy
  have hcx : (c : EReal) * u x = ((c * (u x).toReal : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hxt hxb, ← EReal.coe_mul]
  have hcy : (c : EReal) * u y = ((c * (u y).toReal : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hyt hyb, ← EReal.coe_mul]
  refine ⟨by dsimp only; rw [hcx]; exact EReal.coe_ne_bot _,
    by dsimp only; rw [hcx]; exact EReal.coe_ne_top _,
    by dsimp only; rw [hcy]; exact EReal.coe_ne_bot _,
    by dsimp only; rw [hcy]; exact EReal.coe_ne_top _, ?_⟩
  dsimp only; rw [hcx, hcy, EReal.toReal_coe, EReal.toReal_coe, ← mul_sub, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg c)]
  exact (mul_le_mul_right hineq _).trans_eq (by rw [← mul_add, mul_left_comm])

theorem add_const {s : ℝ} {μ : Measure X} {u : X → EReal} {g : X → ℝ≥0∞}
    (hg : IsSGradient s μ u g) (c : ℝ) : IsSGradient s μ (fun x ↦ u x + (c : EReal)) g := by
  simpa only [Pi.zero_apply, add_zero] using hg.add (const s μ c)

theorem sub_const {s : ℝ} {μ : Measure X} {u : X → EReal} {g : X → ℝ≥0∞}
    (hg : IsSGradient s μ u g) (c : ℝ) : IsSGradient s μ (fun x ↦ u x - (c : EReal)) g := by
  simpa only [sub_eq_add_neg, ← EReal.coe_neg] using hg.add_const (-c)

theorem clamp01 {s : ℝ} {μ : Measure X} {u : X → EReal} {g : X → ℝ≥0∞}
    (hg : IsSGradient s μ u g) :
    IsSGradient s μ (fun x ↦ Papers.arxiv_2506_05037.clamp01 (u x)) g := by
  rcases hg with ⟨hu, hg_meas, E, hE, hpt⟩
  refine ⟨hu.clamp01, hg_meas, E, hE, fun x hx y hy ↦ ?_⟩
  obtain ⟨hxb, hxt, hyb, hyt, hineq⟩ := hpt hx hy
  exact ⟨clamp01_ne_bot _, clamp01_ne_top _, clamp01_ne_bot _, clamp01_ne_top _,
    (ENNReal.ofReal_le_ofReal (abs_toReal_clamp01_sub_le hxb hxt hyb hyt)).trans hineq⟩

theorem iSup_of_mem_Icc {s : ℝ} {μ : Measure X} {v : ℕ → X → EReal} {g : ℕ → X → ℝ≥0∞}
    (hv : ∀ i, IsSGradient s μ (v i) (g i)) (hbnd : ∀ i x, 0 ≤ v i x ∧ v i x ≤ 1) :
    IsSGradient s μ (fun x ↦ ⨆ i, v i x) (fun x ↦ ⨆ i, g i x) := by
  classical
  have hfin_i : ∀ i x, v i x ≠ ⊥ ∧ v i x ≠ ⊤ := fun i x ↦
    ⟨((EReal.bot_lt_coe 0).trans_le (hbnd i x).1).ne',
      ((hbnd i x).2.trans_lt (EReal.coe_lt_top 1)).ne⟩
  have hfin_v : ∀ x, (⨆ i, v i x) ≠ ⊥ ∧ (⨆ i, v i x) ≠ ⊤ := fun x ↦
    ⟨((EReal.bot_lt_coe 0).trans_le (le_ciSup_of_le (OrderTop.bddAbove _) 0 (hbnd 0 x).1)).ne',
      ((ciSup_le fun i ↦ (hbnd i x).2).trans_lt (EReal.coe_lt_top 1)).ne⟩
  let E : ℕ → Set X := fun i ↦ ((hv i).2.2).choose
  have hbdd : ∀ x, BddAbove (Set.range fun i ↦ (v i x).toReal) := fun x ↦
    ⟨1, by rintro _ ⟨i, rfl⟩; exact (EReal.toReal_le_toReal (hbnd i x).2 (hfin_i i x).1
      (EReal.coe_ne_top 1)).trans_eq (EReal.toReal_coe 1)⟩
  have htoReal_iSup : ∀ x : X, (⨆ i, v i x).toReal = ⨆ i, (v i x).toReal := fun x ↦
    le_antisymm ((EReal.toReal_le_toReal (ciSup_le fun i ↦ by
      rw [← EReal.coe_toReal (hfin_i i x).2 (hfin_i i x).1, EReal.coe_le_coe_iff]
      exact le_ciSup (hbdd x) i) (hfin_v x).1 (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _))
      (ciSup_le fun i ↦ EReal.toReal_le_toReal (le_iSup (fun j ↦ v j x) i)
        (hfin_i i x).1 (hfin_v x).2)
  refine ⟨⟨Measurable.iSup fun i ↦ (hv i).inL0.measurable, ae_of_all _ hfin_v⟩,
    Measurable.iSup fun i ↦ (hv i).measurable,
    ⋃ i, E i, measure_iUnion_null fun i ↦ ((hv i).2.2).choose_spec.1, fun x hx y hy ↦ ?_⟩
  refine ⟨(hfin_v x).1, (hfin_v x).2, (hfin_v y).1, (hfin_v y).2, ?_⟩
  set K : ℝ≥0∞ := ENNReal.ofReal (dist x y ^ s) * ((⨆ i, g i x) + (⨆ i, g i y))
  rcases eq_or_ne K ⊤ with hK | hK
  · rw [hK]; exact le_top
  · set k : ℝ := K.toReal
    have hK_eq : ENNReal.ofReal k = K := ENNReal.ofReal_toReal hK
    have h_diff : ∀ i : ℕ, |(v i x).toReal - (v i y).toReal| ≤ k := fun i ↦
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (((((hv i).2.2).choose_spec.2 (fun h ↦ hx (mem_iUnion.mpr ⟨i, h⟩))
          (fun h ↦ hy (mem_iUnion.mpr ⟨i, h⟩))).2.2.2.2.trans (mul_le_mul_right
            (add_le_add (le_iSup (fun j ↦ g j x) i) (le_iSup (fun j ↦ g j y) i)) _)).trans_eq
          hK_eq.symm)
    rw [← hK_eq]; refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
    · rw [htoReal_iSup x, htoReal_iSup y, sub_le_iff_le_add]
      exact ciSup_le fun i ↦ by linarith [(abs_sub_le_iff.mp (h_diff i)).1, le_ciSup (hbdd y) i]
    · rw [htoReal_iSup x, htoReal_iSup y, sub_le_iff_le_add]
      exact ciSup_le fun i ↦ by linarith [(abs_sub_le_iff.mp (h_diff i)).2, le_ciSup (hbdd x) i]

end IsSGradient

theorem isSGradient_congr_ae {s : ℝ} {μ : Measure X} [μ.IsComplete] {u v : X → EReal}
    {g : X → ℝ≥0∞} (huv : u =ᵐ[μ] v) : IsSGradient s μ u g ↔ IsSGradient s μ v g :=
  ⟨fun h ↦ h.congr_ae huv, fun h ↦ h.congr_ae huv.symm⟩

theorem isSGradient_neg_iff {s : ℝ} {μ : Measure X} {u : X → EReal} {g : X → ℝ≥0∞} :
    IsSGradient s μ (fun x ↦ -u x) g ↔ IsSGradient s μ u g :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsSGradient.neg⟩

end SGradients

/-! ### 3. Homogeneous and Inhomogeneous Hajłasz–Sobolev Spaces -/

section HajlaszSpaces

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The homogeneous Hajłasz–Sobolev quasi-seminorm `‖u‖_{\dot{M}^{s,p}(X)}`. -/
def hajlaszDotSeminorm (s p : ℝ) (μ : Measure X) (u : X → EReal) : ℝ≥0∞ :=
  sInf { r | ∃ g, IsSGradient s μ u g ∧ r = lpQuasiNorm p μ g }

lemma hajlaszDotSeminorm_def (s p : ℝ) (μ : Measure X) (u : X → EReal) :
    hajlaszDotSeminorm s p μ u =
      sInf { r | ∃ g, IsSGradient s μ u g ∧ r = lpQuasiNorm p μ g } := rfl

theorem hajlaszDotSeminorm_le {s p : ℝ} {μ : Measure X} {u : X → EReal} {g : X → ℝ≥0∞}
    (hg : IsSGradient s μ u g) : hajlaszDotSeminorm s p μ u ≤ lpQuasiNorm p μ g :=
  sInf_le ⟨g, hg, rfl⟩

theorem hajlaszDotSeminorm_lt_iff {s p : ℝ} {μ : Measure X} {u : X → EReal} {a : ℝ≥0∞} :
    hajlaszDotSeminorm s p μ u < a ↔ ∃ g, IsSGradient s μ u g ∧ lpQuasiNorm p μ g < a := by
  rw [hajlaszDotSeminorm_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨g, hg, rfl⟩, hlt⟩ ↦ ⟨g, hg, hlt⟩,
    fun ⟨g, hg, hlt⟩ ↦ ⟨lpQuasiNorm p μ g, ⟨g, hg, rfl⟩, hlt⟩⟩

/-- Membership in the homogeneous Hajłasz–Sobolev space `\dot{M}^{s,p}(X)`. -/
def MemDotHajlasz (s p : ℝ) (μ : Measure X) (u : X → EReal) : Prop :=
  InL0 μ u ∧ ∃ g, IsSGradient s μ u g ∧ lpQuasiNorm p μ g < ⊤

lemma memDotHajlasz_def (s p : ℝ) (μ : Measure X) (u : X → EReal) :
    MemDotHajlasz s p μ u =
      (InL0 μ u ∧ ∃ g, IsSGradient s μ u g ∧ lpQuasiNorm p μ g < ⊤) := rfl

@[grind =]
lemma memDotHajlasz_iff {s p : ℝ} {μ : Measure X} {u : X → EReal} :
    MemDotHajlasz s p μ u ↔ InL0 μ u ∧ ∃ g, IsSGradient s μ u g ∧ lpQuasiNorm p μ g < ⊤ :=
  Iff.rfl

lemma MemDotHajlasz.inL0 {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemDotHajlasz s p μ u) : InL0 μ u := hu.1

theorem memDotHajlasz_iff_hajlaszDotSeminorm_lt_top {s p : ℝ} {μ : Measure X} {u : X → EReal} :
    MemDotHajlasz s p μ u ↔ hajlaszDotSeminorm s p μ u < ⊤ := by
  rw [memDotHajlasz_iff, hajlaszDotSeminorm_lt_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨g, hg, hlt⟩ ↦ ⟨hg.inL0, g, hg, hlt⟩⟩

/-- The inhomogeneous Hajłasz–Sobolev quasi-norm `‖u‖_{M^{s,p}(X)}`. -/
def hajlaszNorm (s p : ℝ) (μ : Measure X) (u : X → EReal) : ℝ≥0∞ :=
  lpQuasiNorm p μ (fun x ↦ (u x).abs) + hajlaszDotSeminorm s p μ u

lemma hajlaszNorm_def (s p : ℝ) (μ : Measure X) (u : X → EReal) :
    hajlaszNorm s p μ u =
      lpQuasiNorm p μ (fun x ↦ (u x).abs) + hajlaszDotSeminorm s p μ u := rfl

/-- Membership in the inhomogeneous Hajłasz–Sobolev space `M^{s,p}(X)`. -/
def MemHajlasz (s p : ℝ) (μ : Measure X) (u : X → EReal) : Prop :=
  MemDotHajlasz s p μ u ∧ lpQuasiNorm p μ (fun x ↦ (u x).abs) < ⊤

lemma memHajlasz_def (s p : ℝ) (μ : Measure X) (u : X → EReal) :
    MemHajlasz s p μ u =
      (MemDotHajlasz s p μ u ∧ lpQuasiNorm p μ (fun x ↦ (u x).abs) < ⊤) := rfl

@[grind =]
lemma memHajlasz_iff {s p : ℝ} {μ : Measure X} {u : X → EReal} :
    MemHajlasz s p μ u ↔ MemDotHajlasz s p μ u ∧ lpQuasiNorm p μ (fun x ↦ (u x).abs) < ⊤ :=
  Iff.rfl

lemma MemHajlasz.memDotHajlasz {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemHajlasz s p μ u) : MemDotHajlasz s p μ u := hu.1
lemma MemHajlasz.inL0 {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemHajlasz s p μ u) : InL0 μ u := hu.1.inL0
lemma MemHajlasz.inLp {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemHajlasz s p μ u) : InLp p μ u := ⟨hu.inL0, hu.2⟩

theorem memHajlasz_iff_hajlaszNorm_lt_top {s p : ℝ} {μ : Measure X} {u : X → EReal} :
    MemHajlasz s p μ u ↔ hajlaszNorm s p μ u < ⊤ := by
  rw [memHajlasz_iff, memDotHajlasz_iff_hajlaszDotSeminorm_lt_top, hajlaszNorm_def,
    ENNReal.add_lt_top, and_comm]

theorem hajlaszDotSeminorm_congr_ae (s p : ℝ) {μ : Measure X} [μ.IsComplete] {u v : X → EReal}
    (huv : u =ᵐ[μ] v) : hajlaszDotSeminorm s p μ u = hajlaszDotSeminorm s p μ v := by
  simp only [hajlaszDotSeminorm_def, isSGradient_congr_ae huv]

theorem hajlaszNorm_congr_ae (s p : ℝ) {μ : Measure X} [μ.IsComplete] {u v : X → EReal}
    (huv : u =ᵐ[μ] v) : hajlaszNorm s p μ u = hajlaszNorm s p μ v := by
  rw [hajlaszNorm_def, hajlaszNorm_def, hajlaszDotSeminorm_congr_ae s p huv,
    lpQuasiNorm_congr_ae (huv.mono fun _ h ↦ congrArg EReal.abs h)]

theorem memDotHajlasz_congr_ae {s p : ℝ} {μ : Measure X} [μ.IsComplete] {u v : X → EReal}
    (huv : u =ᵐ[μ] v) : MemDotHajlasz s p μ u ↔ MemDotHajlasz s p μ v := by
  simp only [memDotHajlasz_iff_hajlaszDotSeminorm_lt_top, hajlaszDotSeminorm_congr_ae s p huv]

theorem memHajlasz_congr_ae {s p : ℝ} {μ : Measure X} [μ.IsComplete] {u v : X → EReal}
    (huv : u =ᵐ[μ] v) : MemHajlasz s p μ u ↔ MemHajlasz s p μ v := by
  simp only [memHajlasz_iff_hajlaszNorm_lt_top, hajlaszNorm_congr_ae s p huv]

theorem MemDotHajlasz.congr_ae {s p : ℝ} {μ : Measure X} [μ.IsComplete] {u v : X → EReal}
    (hu : MemDotHajlasz s p μ u) (huv : u =ᵐ[μ] v) : MemDotHajlasz s p μ v :=
  (memDotHajlasz_congr_ae huv).mp hu

theorem MemHajlasz.congr_ae {s p : ℝ} {μ : Measure X} [μ.IsComplete] {u v : X → EReal}
    (hu : MemHajlasz s p μ u) (huv : u =ᵐ[μ] v) : MemHajlasz s p μ v :=
  (memHajlasz_congr_ae huv).mp hu

@[simp]
theorem hajlaszDotSeminorm_const {s p : ℝ} (hp : 0 < p) (μ : Measure X) (c : ℝ) :
    hajlaszDotSeminorm s p μ (fun _ ↦ (c : EReal)) = 0 :=
  le_antisymm ((hajlaszDotSeminorm_le (IsSGradient.const s μ c)).trans_eq (lpQuasiNorm_zero hp μ))
    bot_le

@[simp]
theorem hajlaszDotSeminorm_zero {s p : ℝ} (hp : 0 < p) (μ : Measure X) :
    hajlaszDotSeminorm s p μ (0 : X → EReal) = 0 := hajlaszDotSeminorm_const hp μ 0

@[simp]
theorem hajlaszNorm_zero {s p : ℝ} (hp : 0 < p) (μ : Measure X) :
    hajlaszNorm s p μ (0 : X → EReal) = 0 := by
  rw [hajlaszNorm_def, show (fun x : X ↦ ((0 : X → EReal) x).abs) = (0 : X → ℝ≥0∞) by ext x; simp,
    lpQuasiNorm_zero hp, hajlaszDotSeminorm_zero hp, add_zero]

theorem MemDotHajlasz.const {s p : ℝ} (hp : 0 < p) (μ : Measure X) (c : ℝ) :
    MemDotHajlasz s p μ (fun _ ↦ (c : EReal)) := by
  rw [memDotHajlasz_iff_hajlaszDotSeminorm_lt_top, hajlaszDotSeminorm_const hp]; exact zero_lt_top

theorem MemHajlasz.zero {s p : ℝ} (hp : 0 < p) (μ : Measure X) :
    MemHajlasz s p μ (0 : X → EReal) := by
  rw [memHajlasz_iff_hajlaszNorm_lt_top, hajlaszNorm_zero hp]; exact zero_lt_top

@[simp]
theorem hajlaszDotSeminorm_neg (s p : ℝ) (μ : Measure X) (u : X → EReal) :
    hajlaszDotSeminorm s p μ (fun x ↦ -u x) = hajlaszDotSeminorm s p μ u := by
  simp only [hajlaszDotSeminorm_def, isSGradient_neg_iff]

@[simp]
theorem hajlaszNorm_neg (s p : ℝ) (μ : Measure X) (u : X → EReal) :
    hajlaszNorm s p μ (fun x ↦ -u x) = hajlaszNorm s p μ u := by
  simp only [hajlaszNorm_def, EReal.abs_neg, hajlaszDotSeminorm_neg]

theorem MemDotHajlasz.neg {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemDotHajlasz s p μ u) : MemDotHajlasz s p μ (fun x ↦ -u x) := by
  rwa [memDotHajlasz_iff_hajlaszDotSeminorm_lt_top, hajlaszDotSeminorm_neg,
    ← memDotHajlasz_iff_hajlaszDotSeminorm_lt_top]

theorem MemHajlasz.neg {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemHajlasz s p μ u) : MemHajlasz s p μ (fun x ↦ -u x) := by
  rwa [memHajlasz_iff_hajlaszNorm_lt_top, hajlaszNorm_neg, ← memHajlasz_iff_hajlaszNorm_lt_top]

theorem hajlaszDotSeminorm_abs_le (s p : ℝ) (μ : Measure X) (u : X → EReal) :
    hajlaszDotSeminorm s p μ (fun x ↦ erealAbs (u x)) ≤ hajlaszDotSeminorm s p μ u :=
  le_sInf fun _ ⟨_, hg, hrg⟩ ↦ hrg ▸ hajlaszDotSeminorm_le hg.abs

theorem hajlaszNorm_abs_le (s p : ℝ) (μ : Measure X) (u : X → EReal) :
    hajlaszNorm s p μ (fun x ↦ erealAbs (u x)) ≤ hajlaszNorm s p μ u := by
  rw [hajlaszNorm_def, hajlaszNorm_def,
    show (fun x ↦ (erealAbs (u x)).abs) = fun x ↦ (u x).abs by
      ext x; cases u x <;> simp [erealAbs_coe, EReal.abs_def]]
  exact add_le_add le_rfl (hajlaszDotSeminorm_abs_le s p μ u)

theorem MemDotHajlasz.abs {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemDotHajlasz s p μ u) : MemDotHajlasz s p μ (fun x ↦ erealAbs (u x)) :=
  memDotHajlasz_iff_hajlaszDotSeminorm_lt_top.mpr ((hajlaszDotSeminorm_abs_le s p μ u).trans_lt
    (memDotHajlasz_iff_hajlaszDotSeminorm_lt_top.mp hu))

theorem MemHajlasz.abs {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemHajlasz s p μ u) : MemHajlasz s p μ (fun x ↦ erealAbs (u x)) :=
  memHajlasz_iff_hajlaszNorm_lt_top.mpr ((hajlaszNorm_abs_le s p μ u).trans_lt
    (memHajlasz_iff_hajlaszNorm_lt_top.mp hu))

private lemma hajlaszDotSeminorm_add_const_le (s p : ℝ) (μ : Measure X) (u : X → EReal) (c : ℝ) :
    hajlaszDotSeminorm s p μ (fun x ↦ u x + (c : EReal)) ≤ hajlaszDotSeminorm s p μ u :=
  le_sInf fun _ ⟨_, hg, hrg⟩ ↦ hrg ▸ hajlaszDotSeminorm_le (hg.add_const c)

theorem hajlaszDotSeminorm_add_const (s p : ℝ) (μ : Measure X) (u : X → EReal) (c : ℝ) :
    hajlaszDotSeminorm s p μ (fun x ↦ u x + (c : EReal)) = hajlaszDotSeminorm s p μ u := by
  refine le_antisymm (hajlaszDotSeminorm_add_const_le s p μ u c) ?_
  have h := hajlaszDotSeminorm_add_const_le s p μ (fun x ↦ u x + (c : EReal)) (-c)
  rwa [show (fun x ↦ (u x + (c : EReal)) + ((-c : ℝ) : EReal)) = u by
    ext x; cases u x with
    | bot => simp
    | top => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add, add_neg_cancel_right]] at h

theorem hajlaszDotSeminorm_sub_const (s p : ℝ) (μ : Measure X) (u : X → EReal) (c : ℝ) :
    hajlaszDotSeminorm s p μ (fun x ↦ u x - (c : EReal)) = hajlaszDotSeminorm s p μ u := by
  simpa only [sub_eq_add_neg, ← EReal.coe_neg] using hajlaszDotSeminorm_add_const s p μ u (-c)

theorem MemDotHajlasz.add_const {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemDotHajlasz s p μ u) (c : ℝ) : MemDotHajlasz s p μ (fun x ↦ u x + (c : EReal)) := by
  rwa [memDotHajlasz_iff_hajlaszDotSeminorm_lt_top, hajlaszDotSeminorm_add_const,
    ← memDotHajlasz_iff_hajlaszDotSeminorm_lt_top]

theorem MemDotHajlasz.sub_const {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemDotHajlasz s p μ u) (c : ℝ) : MemDotHajlasz s p μ (fun x ↦ u x - (c : EReal)) := by
  rwa [memDotHajlasz_iff_hajlaszDotSeminorm_lt_top, hajlaszDotSeminorm_sub_const,
    ← memDotHajlasz_iff_hajlaszDotSeminorm_lt_top]

theorem hajlaszDotSeminorm_const_mul_le {s p : ℝ} (hp : 0 < p) (μ : Measure X) (c : ℝ)
    (u : X → EReal) :
    hajlaszDotSeminorm s p μ (fun x ↦ (c : EReal) * u x) ≤
      ENNReal.ofReal |c| * hajlaszDotSeminorm s p μ u := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [show (fun x : X ↦ ((0 : ℝ) : EReal) * u x) = (0 : X → EReal) by ext x; simp,
      hajlaszDotSeminorm_zero hp]; exact bot_le
  set k : ℝ≥0∞ := ENNReal.ofReal |c|
  have hk_ne0 : k ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne'
  have hinv_le : k⁻¹ * hajlaszDotSeminorm s p μ (fun x ↦ (c : EReal) * u x) ≤
      hajlaszDotSeminorm s p μ u := le_sInf fun r ⟨g, hg, hrg⟩ ↦ by
    have har : hajlaszDotSeminorm s p μ (fun x ↦ (c : EReal) * u x) ≤ k * r :=
      hrg ▸ (hajlaszDotSeminorm_le (hg.const_mul c)).trans_eq
        (lpQuasiNorm_const_mul (μ := μ) hp ENNReal.ofReal_ne_top g)
    exact (mul_le_mul_right har k⁻¹).trans_eq
      (by rw [← mul_assoc, ENNReal.inv_mul_cancel hk_ne0 ENNReal.ofReal_ne_top, one_mul])
  calc hajlaszDotSeminorm s p μ (fun x ↦ (c : EReal) * u x)
      = k * (k⁻¹ * hajlaszDotSeminorm s p μ (fun x ↦ (c : EReal) * u x)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hk_ne0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ k * hajlaszDotSeminorm s p μ u := by gcongr

theorem hajlaszDotSeminorm_const_mul {s p : ℝ} (hp : 0 < p) (μ : Measure X) (c : ℝ)
    (u : X → EReal) :
    hajlaszDotSeminorm s p μ (fun x ↦ (c : EReal) * u x) =
      ENNReal.ofReal |c| * hajlaszDotSeminorm s p μ u := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [show (fun x : X ↦ ((0 : ℝ) : EReal) * u x) = (0 : X → EReal) by ext x; simp,
      hajlaszDotSeminorm_zero hp]; simp
  refine le_antisymm (hajlaszDotSeminorm_const_mul_le hp μ c u) ?_
  have hk_ne0 : ENNReal.ofReal |c| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne'
  have h := hajlaszDotSeminorm_const_mul_le (s := s) hp μ c⁻¹ (fun x ↦ (c : EReal) * u x)
  rw [show (fun x ↦ ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * u x)) = u by
    ext x; rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc, EReal.coe_one, one_mul],
    abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr hc)] at h
  calc ENNReal.ofReal |c| * hajlaszDotSeminorm s p μ u
      ≤ ENNReal.ofReal |c| * ((ENNReal.ofReal |c|)⁻¹ *
          hajlaszDotSeminorm s p μ (fun x ↦ (c : EReal) * u x)) := mul_le_mul_right h _
    _ = hajlaszDotSeminorm s p μ (fun x ↦ (c : EReal) * u x) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hk_ne0 ENNReal.ofReal_ne_top, one_mul]

theorem hajlaszNorm_const_mul {s p : ℝ} (hp : 0 < p) (μ : Measure X) (c : ℝ) (u : X → EReal) :
    hajlaszNorm s p μ (fun x ↦ (c : EReal) * u x) = ENNReal.ofReal |c| * hajlaszNorm s p μ u := by
  rw [hajlaszNorm_def, hajlaszNorm_def, show (fun x ↦ ((c : EReal) * u x).abs) =
      fun x ↦ ENNReal.ofReal |c| * (u x).abs by ext x; rw [EReal.abs_mul, EReal.abs_def],
    lpQuasiNorm_const_mul (μ := μ) hp ENNReal.ofReal_ne_top, hajlaszDotSeminorm_const_mul hp,
    mul_add]

theorem MemDotHajlasz.const_mul {s p : ℝ} (hp : 0 < p) {μ : Measure X} {u : X → EReal}
    (hu : MemDotHajlasz s p μ u) (c : ℝ) : MemDotHajlasz s p μ (fun x ↦ (c : EReal) * u x) := by
  rw [memDotHajlasz_iff_hajlaszDotSeminorm_lt_top, hajlaszDotSeminorm_const_mul hp]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memDotHajlasz_iff_hajlaszDotSeminorm_lt_top.mp hu)

theorem MemHajlasz.const_mul {s p : ℝ} (hp : 0 < p) {μ : Measure X} {u : X → EReal}
    (hu : MemHajlasz s p μ u) (c : ℝ) : MemHajlasz s p μ (fun x ↦ (c : EReal) * u x) := by
  rw [memHajlasz_iff_hajlaszNorm_lt_top, hajlaszNorm_const_mul hp]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memHajlasz_iff_hajlaszNorm_lt_top.mp hu)

theorem hajlaszDotSeminorm_add_le {s p : ℝ} (hp : 0 < p) (μ : Measure X) (u₁ u₂ : X → EReal) :
    hajlaszDotSeminorm s p μ (fun x ↦ u₁ x + u₂ x) ≤
      max 1 ((2 : ℝ≥0∞) ^ (1 / p - 1)) *
        (hajlaszDotSeminorm s p μ u₁ + hajlaszDotSeminorm s p μ u₂) := by
  set K : ℝ≥0∞ := max 1 ((2 : ℝ≥0∞) ^ (1 / p - 1))
  have hK_ne0 : K ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hK_top : K ≠ ⊤ := (max_lt ENNReal.one_lt_top (two_rpow_lt_top _)).ne
  rcases eq_or_ne (hajlaszDotSeminorm s p μ u₁) ⊤ with h₁ | h₁
  · simp [h₁, ENNReal.mul_top hK_ne0]
  rcases eq_or_ne (hajlaszDotSeminorm s p μ u₂) ⊤ with h₂ | h₂
  · simp [h₂, ENNReal.mul_top hK_ne0]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / (2 * K)
  have h2K_ne0 : 2 * K ≠ 0 := mul_ne_zero two_ne_zero hK_ne0
  have h2K_top : 2 * K ≠ ⊤ := ENNReal.mul_ne_top ofNat_ne_top hK_top
  have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' h2K_top
  obtain ⟨g₁, hg₁, hlt₁⟩ := hajlaszDotSeminorm_lt_iff.mp (ENNReal.lt_add_right h₁ hδ_pos.ne')
  obtain ⟨g₂, hg₂, hlt₂⟩ := hajlaszDotSeminorm_lt_iff.mp (ENNReal.lt_add_right h₂ hδ_pos.ne')
  calc hajlaszDotSeminorm s p μ (fun x ↦ u₁ x + u₂ x)
      ≤ lpQuasiNorm p μ (g₁ + g₂) := hajlaszDotSeminorm_le (hg₁.add hg₂)
    _ ≤ K * (lpQuasiNorm p μ g₁ + lpQuasiNorm p μ g₂) :=
        lpQuasiNorm_add_le hp hg₁.measurable.aemeasurable hg₂.measurable.aemeasurable
    _ ≤ K * ((hajlaszDotSeminorm s p μ u₁ + δ) + (hajlaszDotSeminorm s p μ u₂ + δ)) := by gcongr
    _ = K * (hajlaszDotSeminorm s p μ u₁ + hajlaszDotSeminorm s p μ u₂) + (2 * K) * δ := by ring
    _ = K * (hajlaszDotSeminorm s p μ u₁ + hajlaszDotSeminorm s p μ u₂) + ε := by
        rw [ENNReal.mul_div_cancel h2K_ne0 h2K_top]

theorem hajlaszDotSeminorm_add_le_of_one_le {s p : ℝ} (hp : 1 ≤ p) (μ : Measure X)
    (u₁ u₂ : X → EReal) :
    hajlaszDotSeminorm s p μ (fun x ↦ u₁ x + u₂ x) ≤
      hajlaszDotSeminorm s p μ u₁ + hajlaszDotSeminorm s p μ u₂ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hle : (2 : ℝ≥0∞) ^ (1 / p - 1) ≤ 1 := by
    rcases (sub_nonpos.mpr (div_le_one_of_le₀ hp hp0.le)).eq_or_lt with h0 | hneg
    · rw [h0, ENNReal.rpow_zero]
    · exact ENNReal.rpow_le_one_of_one_le_of_neg one_le_two hneg
  simpa only [max_eq_left hle, one_mul] using hajlaszDotSeminorm_add_le hp0 μ u₁ u₂

theorem hajlaszNorm_add_le {s p : ℝ} (hp : 0 < p) (μ : Measure X) (u₁ u₂ : X → EReal) :
    hajlaszNorm s p μ (fun x ↦ u₁ x + u₂ x) ≤
      max 1 ((2 : ℝ≥0∞) ^ (1 / p - 1)) * (hajlaszNorm s p μ u₁ + hajlaszNorm s p μ u₂) := by
  set K : ℝ≥0∞ := max 1 ((2 : ℝ≥0∞) ^ (1 / p - 1))
  have hK_ne0 : K ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  rcases eq_or_ne (hajlaszNorm s p μ u₁) ⊤ with h₁ | h₁
  · simp [h₁, ENNReal.mul_top hK_ne0]
  rcases eq_or_ne (hajlaszNorm s p μ u₂) ⊤ with h₂ | h₂
  · simp [h₂, ENNReal.mul_top hK_ne0]
  have hm₁ := memHajlasz_iff_hajlaszNorm_lt_top.mpr h₁.lt_top
  have hm₂ := memHajlasz_iff_hajlaszNorm_lt_top.mpr h₂.lt_top
  calc hajlaszNorm s p μ (fun x ↦ u₁ x + u₂ x)
      ≤ K * (lpQuasiNorm p μ (fun x ↦ (u₁ x).abs) + lpQuasiNorm p μ (fun x ↦ (u₂ x).abs)) +
          K * (hajlaszDotSeminorm s p μ u₁ + hajlaszDotSeminorm s p μ u₂) :=
        add_le_add ((lpQuasiNorm_mono (μ := μ) hp.le fun x ↦ abs_add_le_ereal (u₁ x) (u₂ x)).trans
          (lpQuasiNorm_add_le (μ := μ) hp
            (measurable_ereal_abs.comp hm₁.inL0.measurable).aemeasurable
            (measurable_ereal_abs.comp hm₂.inL0.measurable).aemeasurable))
          (hajlaszDotSeminorm_add_le hp μ u₁ u₂)
    _ = K * (hajlaszNorm s p μ u₁ + hajlaszNorm s p μ u₂) := by
        rw [hajlaszNorm_def, hajlaszNorm_def]; ring

theorem MemDotHajlasz.add {s p : ℝ} (hp : 0 < p) {μ : Measure X} {u₁ u₂ : X → EReal}
    (hu₁ : MemDotHajlasz s p μ u₁) (hu₂ : MemDotHajlasz s p μ u₂) :
    MemDotHajlasz s p μ (fun x ↦ u₁ x + u₂ x) := by
  rw [memDotHajlasz_iff_hajlaszDotSeminorm_lt_top] at hu₁ hu₂ ⊢
  exact (hajlaszDotSeminorm_add_le hp μ u₁ u₂).trans_lt (ENNReal.mul_lt_top
    (max_lt ENNReal.one_lt_top (two_rpow_lt_top _)) (ENNReal.add_lt_top.mpr ⟨hu₁, hu₂⟩))

theorem MemDotHajlasz.sub {s p : ℝ} (hp : 0 < p) {μ : Measure X} {u₁ u₂ : X → EReal}
    (hu₁ : MemDotHajlasz s p μ u₁) (hu₂ : MemDotHajlasz s p μ u₂) :
    MemDotHajlasz s p μ (fun x ↦ u₁ x - u₂ x) := by
  simpa only [sub_eq_add_neg] using hu₁.add hp hu₂.neg

theorem MemHajlasz.add {s p : ℝ} (hp : 0 < p) {μ : Measure X} {u₁ u₂ : X → EReal}
    (hu₁ : MemHajlasz s p μ u₁) (hu₂ : MemHajlasz s p μ u₂) :
    MemHajlasz s p μ (fun x ↦ u₁ x + u₂ x) :=
  ⟨hu₁.memDotHajlasz.add hp hu₂.memDotHajlasz, (hu₁.inLp.add hp hu₂.inLp).2⟩

theorem MemHajlasz.sub {s p : ℝ} (hp : 0 < p) {μ : Measure X} {u₁ u₂ : X → EReal}
    (hu₁ : MemHajlasz s p μ u₁) (hu₂ : MemHajlasz s p μ u₂) :
    MemHajlasz s p μ (fun x ↦ u₁ x - u₂ x) := by
  simpa only [sub_eq_add_neg] using hu₁.add hp hu₂.neg

theorem hajlaszDotSeminorm_clamp01_le (s p : ℝ) (μ : Measure X) (u : X → EReal) :
    hajlaszDotSeminorm s p μ (fun x ↦ clamp01 (u x)) ≤ hajlaszDotSeminorm s p μ u :=
  le_sInf fun _ ⟨_, hg, hrg⟩ ↦ hrg ▸ hajlaszDotSeminorm_le hg.clamp01

theorem hajlaszNorm_clamp01_le {s p : ℝ} (hp : 0 ≤ p) (μ : Measure X) (u : X → EReal) :
    hajlaszNorm s p μ (fun x ↦ clamp01 (u x)) ≤ hajlaszNorm s p μ u :=
  add_le_add (lpQuasiNorm_mono hp fun x ↦ clamp01_abs_le (u x))
    (hajlaszDotSeminorm_clamp01_le s p μ u)

theorem MemDotHajlasz.clamp01 {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : MemDotHajlasz s p μ u) : MemDotHajlasz s p μ (fun x ↦ clamp01 (u x)) :=
  memDotHajlasz_iff_hajlaszDotSeminorm_lt_top.mpr ((hajlaszDotSeminorm_clamp01_le s p μ u).trans_lt
    (memDotHajlasz_iff_hajlaszDotSeminorm_lt_top.mp hu))

theorem MemHajlasz.clamp01 {s p : ℝ} (hp : 0 ≤ p) {μ : Measure X} {u : X → EReal}
    (hu : MemHajlasz s p μ u) : MemHajlasz s p μ (fun x ↦ clamp01 (u x)) :=
  memHajlasz_iff_hajlaszNorm_lt_top.mpr ((hajlaszNorm_clamp01_le hp μ u).trans_lt
    (memHajlasz_iff_hajlaszNorm_lt_top.mp hu))

/-- Any `[0, 1]`-valued `(1 / R)`-Lipschitz function supported in a ball of finite measure belongs
to `M^{s,p}(X)` for all `0 < s ≤ 1` and `0 < p < ∞`. -/
theorem memHajlasz_of_lipschitz_ball [OpensMeasurableSpace X] {s p : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hp : 0 < p) {μ : Measure X} (O : X) {R R' : ℝ} (hR : 0 < R)
    (hball : μ (Metric.ball O R') < ⊤) {f : X → ℝ}
    (hf_bnd : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hf_supp : ∀ x, x ∉ Metric.ball O R' → f x = 0)
    (hf_lip : ∀ x y, |f x - f y| ≤ dist x y / R) :
    MemHajlasz s p μ (fun x ↦ (f x : EReal)) := by
  have huL0 : InL0 μ (fun x ↦ (f x : EReal)) := InL0.of_continuous μ (Metric.continuous_iff.mpr
    fun x ε hε ↦ ⟨ε * R, mul_pos hε hR, fun y hy ↦ (hf_lip y x).trans_lt ((div_lt_iff₀ hR).mpr hy)⟩)
  let B : Set X := Metric.ball O R'
  let c : ℝ≥0∞ := ENNReal.ofReal (R ^ (-s))
  let g : X → ℝ≥0∞ := B.indicator fun _ ↦ c
  have hlip_s : ∀ x y : X, |f x - f y| ≤ dist x y ^ s * R ^ (-s) := fun x y ↦ by
    have hdx : 0 ≤ dist x y := dist_nonneg
    rw [Real.rpow_neg hR.le, ← div_eq_mul_inv, ← Real.div_rpow hdx hR.le s]
    rcases le_or_gt (dist x y) R with hle | hlt
    · refine (hf_lip x y).trans ?_
      rcases eq_or_lt_of_le (div_nonneg hdx hR.le) with h0 | hpos
      · rw [← h0, Real.zero_rpow hs0.ne']
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos
          ((div_le_one hR).mpr hle) hs1
    · exact (abs_sub_le_iff.mpr ⟨by linarith [(hf_bnd x).2, (hf_bnd y).1],
        by linarith [(hf_bnd y).2, (hf_bnd x).1]⟩).trans
        (Real.one_le_rpow ((one_le_div hR).mpr hlt.le) hs0.le)
  have hgrad : IsSGradient s μ (fun x ↦ (f x : EReal)) g := by
    refine IsSGradient.le_of_forall huL0
      (measurable_const.indicator Metric.isOpen_ball.measurableSet) fun x y _ _ _ _ ↦ ?_
    rw [EReal.toReal_coe, EReal.toReal_coe]
    by_cases hxy : x ∈ B ∨ y ∈ B
    · have hc_le : c ≤ g x + g y := hxy.elim
        (fun hx ↦ (le_of_eq (indicator_of_mem hx (fun _ ↦ c)).symm).trans le_self_add)
        (fun hy ↦ (le_of_eq (indicator_of_mem hy (fun _ ↦ c)).symm).trans le_add_self)
      have hmul : ENNReal.ofReal |f x - f y| ≤ ENNReal.ofReal (dist x y ^ s) * c := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg s)]
        exact ENNReal.ofReal_le_ofReal (hlip_s x y)
      exact hmul.trans (mul_le_mul_right hc_le _)
    · push Not at hxy
      rw [hf_supp x hxy.1, hf_supp y hxy.2, sub_self, abs_zero, ENNReal.ofReal_zero]; exact bot_le
  have hg_lp : lpQuasiNorm p μ g < ⊤ := by
    rw [lpQuasiNorm_lt_top_iff hp, show (fun x ↦ g x ^ p) = B.indicator fun _ ↦ c ^ p by
      ext x; by_cases hx : x ∈ B <;> simp [g, hx, ENNReal.zero_rpow_of_pos hp],
      lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top) hball
  have hf_lp : lpQuasiNorm p μ (fun x ↦ ((f x : EReal)).abs) < ⊤ := by
    rw [lpQuasiNorm_lt_top_iff hp]
    refine (lintegral_mono (g := B.indicator fun _ ↦ (1 : ℝ≥0∞)) fun x ↦ by
      dsimp only
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, EReal.abs_def, abs_of_nonneg (hf_bnd x).1]
        simpa using ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.mpr (hf_bnd x).2) hp.le
      · rw [indicator_of_notMem hx, hf_supp x hx, EReal.abs_def, abs_zero, ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_pos hp]).trans_lt ?_
    rwa [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const, one_mul]
  exact ⟨⟨huL0, g, hgrad, hg_lp⟩, hf_lp⟩

/-- The tent cutoff `x ↦ max 0 (1 - dist x O / R)` belongs to `M^{s,p}(X)`. -/
theorem memHajlasz_cutoff [OpensMeasurableSpace X] {s p : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) {μ : Measure X} (O : X) {R : ℝ} (hR : 0 < R)
    (hball : μ (Metric.ball O R) < ⊤) :
    MemHajlasz s p μ (fun x ↦ ((max 0 (1 - dist x O / R) : ℝ) : EReal)) := by
  refine memHajlasz_of_lipschitz_ball hs0 hs1 hp O hR hball
    (fun x ↦ ⟨le_max_left _ _,
      max_le zero_le_one (by linarith [div_nonneg (dist_nonneg (x := x) (y := O)) hR.le])⟩) ?_ ?_
  · intro x hx; rw [Metric.mem_ball, not_lt] at hx
    rw [max_eq_left]; linarith [(one_le_div hR).mpr hx]
  · intro x y
    refine (abs_max_zero_sub_le _ _).trans ?_
    rw [show (1 - dist x O / R) - (1 - dist y O / R) = (dist y O - dist x O) / R by ring,
      abs_div, abs_of_pos hR, abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_dist_sub_le x y O) hR.le

/-- The plateau cutoff `x ↦ max 0 (min 1 (2 - dist x O / R))` equals `1` on `closedBall O R`,
vanishes outside `ball O (2 * R)`, and belongs to `M^{s,p}(X)`. -/
theorem memHajlasz_ball_cutoff [OpensMeasurableSpace X] {s p : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) {μ : Measure X} (O : X) {R : ℝ} (hR : 0 < R)
    (hball : μ (Metric.ball O (2 * R)) < ⊤) :
    MemHajlasz s p μ (fun x ↦ ((max 0 (min 1 (2 - dist x O / R)) : ℝ) : EReal)) := by
  refine memHajlasz_of_lipschitz_ball hs0 hs1 hp O hR hball
    (fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) ?_ ?_
  · intro x hx; rw [Metric.mem_ball, not_lt] at hx; rw [max_eq_left]
    exact (min_le_right _ _).trans
      (by linarith [(le_div_iff₀ hR).mpr (by linarith : 2 * R ≤ dist x O)])
  · intro x y
    refine ((abs_max_zero_sub_le _ _).trans (abs_min_one_sub_le _ _)).trans ?_
    rw [show (2 - dist x O / R) - (2 - dist y O / R) = (dist y O - dist x O) / R by ring,
      abs_div, abs_of_pos hR, abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_dist_sub_le x y O) hR.le

end HajlaszSpaces

/-! ### 4. M^{s,p}-Capacity -/

section HajlaszCapacity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The `M^{s,p}`-capacity of `E ⊆ X`. -/
def hajlaszCapacity (s p : ℝ) (μ : Measure X) (E : Set X) : ℝ≥0∞ :=
  sInf { r | ∃ u, MemHajlasz s p μ u ∧
    (∃ U, IsOpen U ∧ E ⊆ U ∧ ∀ x ∈ U, (1 : EReal) ≤ u x) ∧
    r = hajlaszNorm s p μ u ^ p }

lemma hajlaszCapacity_def (s p : ℝ) (μ : Measure X) (E : Set X) :
    hajlaszCapacity s p μ E = sInf { r | ∃ u, MemHajlasz s p μ u ∧
      (∃ U, IsOpen U ∧ E ⊆ U ∧ ∀ x ∈ U, (1 : EReal) ≤ u x) ∧
      r = hajlaszNorm s p μ u ^ p } := rfl

theorem hajlaszCapacity_le {s p : ℝ} {μ : Measure X} {E U : Set X} {u : X → EReal}
    (hu : MemHajlasz s p μ u) (hU : IsOpen U) (hEU : E ⊆ U)
    (h1 : ∀ x ∈ U, (1 : EReal) ≤ u x) : hajlaszCapacity s p μ E ≤ hajlaszNorm s p μ u ^ p :=
  sInf_le ⟨u, hu, ⟨U, hU, hEU, h1⟩, rfl⟩

theorem hajlaszCapacity_lt_iff {s p : ℝ} {μ : Measure X} {E : Set X} {a : ℝ≥0∞} :
    hajlaszCapacity s p μ E < a ↔ ∃ u, MemHajlasz s p μ u ∧
      (∃ U, IsOpen U ∧ E ⊆ U ∧ ∀ x ∈ U, (1 : EReal) ≤ u x) ∧ hajlaszNorm s p μ u ^ p < a := by
  rw [hajlaszCapacity_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨u, hu, hU, rfl⟩, hlt⟩ ↦ ⟨u, hu, hU, hlt⟩,
    fun ⟨u, hu, hU, hlt⟩ ↦ ⟨hajlaszNorm s p μ u ^ p, ⟨u, hu, hU, rfl⟩, hlt⟩⟩

@[simp]
theorem hajlaszCapacity_empty {s p : ℝ} (hp : 0 < p) (μ : Measure X) :
    hajlaszCapacity s p μ (∅ : Set X) = 0 := le_antisymm (by
  simpa [hajlaszNorm_zero hp, ENNReal.zero_rpow_of_pos hp] using
    hajlaszCapacity_le (E := (∅ : Set X)) (MemHajlasz.zero (s := s) hp μ) isOpen_empty Subset.rfl
      (fun _ hx ↦ hx.elim)) bot_le

theorem hajlaszCapacity_mono {s p : ℝ} {μ : Measure X} {E F : Set X} (hEF : E ⊆ F) :
    hajlaszCapacity s p μ E ≤ hajlaszCapacity s p μ F := by
  refine sInf_le_sInf ?_; rintro _ ⟨u, hu, ⟨U, hU, hFU, h1⟩, rfl⟩
  exact ⟨u, hu, ⟨U, hU, hEF.trans hFU, h1⟩, rfl⟩

theorem measure_le_hajlaszCapacity [OpensMeasurableSpace X] {s p : ℝ} (hp : 0 < p)
    (μ : Measure X) (E : Set X) : μ E ≤ hajlaszCapacity s p μ E := by
  refine le_sInf ?_; rintro _ ⟨u, _, ⟨U, hU, hEU, h1⟩, rfl⟩
  have hU_le : μ U ≤ lpQuasiNorm p μ (fun x ↦ (u x).abs) ^ p := by
    rw [lpQuasiNorm_rpow hp, ← one_mul (μ U), ← setLIntegral_const]
    refine (setLIntegral_mono' hU.measurableSet fun x hx ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    have h1x : (1 : ℝ≥0∞) ≤ (u x).abs := by
      have hux := h1 x hx
      cases hxval : u x with
      | bot => rw [hxval] at hux; exact absurd hux (not_le_of_gt (EReal.bot_lt_coe 1))
      | top => simp
      | coe r =>
        rw [hxval] at hux; change ((1 : ℝ) : EReal) ≤ (r : EReal) at hux
        rw [EReal.coe_le_coe_iff] at hux; rw [EReal.abs_def, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hux.trans (le_abs_self r))
    simpa using ENNReal.rpow_le_rpow h1x hp.le
  exact (measure_mono hEU).trans (hU_le.trans (ENNReal.rpow_le_rpow
    (le_self_add.trans_eq (hajlaszNorm_def s p μ u).symm) hp.le))

theorem measure_eq_zero_of_hajlaszCapacity_eq_zero [OpensMeasurableSpace X] {s p : ℝ}
    (hp : 0 < p) {μ : Measure X} {E : Set X} (hE : hajlaszCapacity s p μ E = 0) :
    μ E = 0 := le_antisymm ((measure_le_hajlaszCapacity hp μ E).trans_eq hE) bot_le

theorem hajlaszCapacity_eq_iInf_open (s p : ℝ) (μ : Measure X) (E : Set X) :
    hajlaszCapacity s p μ E =
      sInf { r | ∃ U, IsOpen U ∧ E ⊆ U ∧ r = hajlaszCapacity s p μ U } := by
  refine le_antisymm (le_sInf fun _ ⟨_, _, hEU, h⟩ ↦ h ▸ hajlaszCapacity_mono hEU)
    (le_sInf fun _ ⟨u, hu, ⟨U, hU, hEU, h1⟩, h⟩ ↦ h ▸ le_trans (sInf_le
      (s := { r | ∃ U, IsOpen U ∧ E ⊆ U ∧ r = hajlaszCapacity s p μ U }) ⟨U, hU, hEU, rfl⟩)
      (hajlaszCapacity_le hu hU Subset.rfl h1))

private lemma abs_iSup_of_mem_Icc {v : ℕ → EReal} (hbnd : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    (⨆ i, v i).abs = ⨆ i, (v i).abs := by
  have h0 : 0 ≤ ⨆ i, v i := le_ciSup_of_le (OrderTop.bddAbove _) 0 (hbnd 0).1
  have h1 : ⨆ i, v i ≤ 1 := ciSup_le fun i ↦ (hbnd i).2
  have hfin_i : ∀ i, v i ≠ ⊥ ∧ v i ≠ ⊤ := fun i ↦
    ⟨((EReal.bot_lt_coe 0).trans_le (hbnd i).1).ne', ((hbnd i).2.trans_lt (EReal.coe_lt_top 1)).ne⟩
  have hfin : (⨆ i, v i) ≠ ⊥ ∧ (⨆ i, v i) ≠ ⊤ :=
    ⟨((EReal.bot_lt_coe 0).trans_le h0).ne', (h1.trans_lt (EReal.coe_lt_top 1)).ne⟩
  have habs_ofReal : ∀ {x : EReal}, 0 ≤ x → x ≠ ⊤ → x.abs = ENNReal.ofReal x.toReal := by
    intro x hx0 hxt; have hxb : x ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le hx0).ne'
    conv_lhs =>
      rw [← EReal.coe_toReal hxt hxb, EReal.abs_def, abs_of_nonneg (EReal.toReal_nonneg hx0)]
  refine le_antisymm ?_ (ciSup_le fun i ↦ ?_)
  · rw [habs_ofReal h0 hfin.2]
    have hM_top : (⨆ i, (v i).abs) ≠ ⊤ := ((ciSup_le fun i ↦ by
      rw [habs_ofReal (hbnd i).1 (hfin_i i).2, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((EReal.toReal_le_toReal (hbnd i).2 (hfin_i i).1
        (EReal.coe_ne_top 1)).trans_eq (EReal.toReal_coe 1))).trans_lt ENNReal.one_lt_top).ne
    rw [ENNReal.ofReal_le_iff_le_toReal hM_top]
    refine (EReal.toReal_le_toReal (ciSup_le fun i ↦ ?_) hfin.1 (EReal.coe_ne_top _)).trans_eq
      (EReal.toReal_coe _)
    rw [← EReal.coe_toReal (hfin_i i).2 (hfin_i i).1, EReal.coe_le_coe_iff,
      ← ENNReal.ofReal_le_iff_le_toReal hM_top, ← habs_ofReal (hbnd i).1 (hfin_i i).2]
    exact le_iSup (fun j ↦ (v j).abs) i
  · rw [habs_ofReal (hbnd i).1 (hfin_i i).2, habs_ofReal h0 hfin.2]
    exact ENNReal.ofReal_le_ofReal (EReal.toReal_le_toReal (le_iSup v i) (hfin_i i).1 hfin.2)

theorem hajlaszCapacity_iUnion_le_const (s : ℝ) {p : ℝ} (hp : 0 < p) (μ : Measure X)
    (E : ℕ → Set X) :
    hajlaszCapacity s p μ (⋃ i, E i) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p + 1)) * ∑' i, hajlaszCapacity s p μ (E i) := by
  have hc_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ (p + 1)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two (by linarith))
  have hc_ne0 : ENNReal.ofReal ((2 : ℝ) ^ (p + 1)) ≠ 0 := (zero_lt_one.trans_le hc_ge1).ne'
  rcases eq_or_ne (∑' i, hajlaszCapacity s p μ (E i)) ⊤ with htop | hsum_ne_top
  · rw [htop, ENNReal.mul_top hc_ne0]; exact le_top
  have hcap_lt : ∀ i, hajlaszCapacity s p μ (E i) < ⊤ := fun i ↦
    (le_tsum (fun j ↦ hajlaszCapacity s p μ (E j)) i).trans_lt hsum_ne_top.lt_top
  have h2p_ne0 : (2 : ℝ≥0∞) ^ p * 3 ≠ 0 :=
    mul_ne_zero (ENNReal.rpow_pos two_pos ofNat_ne_top).ne' (by norm_num)
  have h2p_top : (2 : ℝ≥0∞) ^ p * 3 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ofNat_ne_top) ofNat_ne_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ p * 3)
  have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' h2p_top
  let η : ℕ → ℝ≥0∞ := fun i ↦ δ * (2⁻¹ : ℝ≥0∞) ^ (i + 1)
  have hη_pos : ∀ i, 0 < η i := fun i ↦
    ENNReal.mul_pos hδ_pos.ne' (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ofNat_ne_top))
  have hη_top : ∀ i, η i ≠ ⊤ := fun i ↦ ENNReal.mul_ne_top
    (ENNReal.div_lt_top ENNReal.coe_ne_top h2p_ne0).ne
    (pow_ne_top (ENNReal.inv_lt_top.mpr two_pos).ne)
  have hη_sum : ∑' i, η i = δ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel two_ne_zero ofNat_ne_top, mul_one]
  have hpick : ∀ i : ℕ, ∃ (v : X → EReal) (U : Set X) (g : X → ℝ≥0∞),
      (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧ IsOpen U ∧ E i ⊆ U ∧ (∀ x ∈ U, (1 : EReal) ≤ v x) ∧
      IsSGradient s μ v g ∧
      lpQuasiNorm p μ (fun x ↦ (v x).abs) ^ p ≤ hajlaszCapacity s p μ (E i) + η i ∧
      lpQuasiNorm p μ g ^ p ≤ hajlaszCapacity s p μ (E i) + 2 * η i := fun i ↦ by
    obtain ⟨u, _, ⟨U, hU, hEU, h1U⟩, hu_lt⟩ :=
      hajlaszCapacity_lt_iff.mp (ENNReal.lt_add_right (hcap_lt i).ne (hη_pos i).ne')
    let v : X → EReal := fun x ↦ clamp01 (u x)
    have hv_norm := (ENNReal.rpow_le_rpow (hajlaszNorm_clamp01_le hp.le μ u) hp.le).trans hu_lt.le
    have hlt_root : hajlaszDotSeminorm s p μ v <
        (hajlaszCapacity s p μ (E i) + η i + η i) ^ (1 / p) := by
      have hroot := ENNReal.rpow_lt_rpow (((ENNReal.rpow_le_rpow (le_add_self.trans_eq
        (hajlaszNorm_def s p μ v).symm) hp.le).trans hv_norm).trans_lt (ENNReal.lt_add_right
          (ENNReal.add_ne_top.mpr ⟨(hcap_lt i).ne, hη_top i⟩) (hη_pos i).ne')) (one_div_pos.mpr hp)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hroot
    obtain ⟨g, hg, hg_lt⟩ := hajlaszDotSeminorm_lt_iff.mp hlt_root
    have hg_p : lpQuasiNorm p μ g ^ p ≤ hajlaszCapacity s p μ (E i) + 2 * η i := by
      have hpow := ENNReal.rpow_le_rpow hg_lt.le hp.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hpow
      simpa only [two_mul, add_assoc] using hpow
    exact ⟨v, U, g, fun _ ↦ ⟨clamp01_nonneg _, clamp01_le_one _⟩, hU, hEU,
      fun x hx ↦ le_of_eq (clamp01_eq_one_of_one_le (h1U x hx)).symm, hg,
      (ENNReal.rpow_le_rpow (le_self_add.trans_eq (hajlaszNorm_def s p μ v).symm) hp.le).trans
        hv_norm, hg_p⟩
  choose v U g hv_bnd hU_open hEU hv1 hg_grad hv_lp hg_lp using hpick
  let vSup : X → EReal := fun x ↦ ⨆ i, v i x
  let gSup : X → ℝ≥0∞ := fun x ↦ ⨆ i, g i x
  have hvSup_lp_p : lpQuasiNorm p μ (fun x ↦ (vSup x).abs) ^ p ≤
      (∑' i, hajlaszCapacity s p μ (E i)) + δ := by
    rw [lpQuasiNorm_rpow hp]
    refine (lintegral_mono (g := fun x ↦ ∑' i, (v i x).abs ^ p) fun x ↦ by
      rw [show (vSup x).abs = ⨆ i, (v i x).abs from abs_iSup_of_mem_Icc fun i ↦ hv_bnd i x,
        ENNReal.iSup_rpow_of_pos hp]
      exact iSup_le fun i ↦ le_tsum (fun j ↦ (v j x).abs ^ p) i).trans ?_
    rw [lintegral_tsum (f := fun i x ↦ (v i x).abs ^ p) fun i ↦
      ((measurable_ereal_abs.comp (hg_grad i).inL0.measurable).pow_const p).aemeasurable]
    simp_rw [← lpQuasiNorm_rpow hp]
    exact (tsum_le_tsum hv_lp).trans_eq (by rw [tsum_add, hη_sum])
  have hgSup_lp_p : lpQuasiNorm p μ gSup ^ p ≤ (∑' i, hajlaszCapacity s p μ (E i)) + 2 * δ := by
    rw [lpQuasiNorm_rpow hp]
    refine (lintegral_mono (g := fun x ↦ ∑' i, g i x ^ p) fun x ↦ by
      dsimp only [gSup]; rw [ENNReal.iSup_rpow_of_pos hp]
      exact iSup_le fun i ↦ le_tsum (fun j ↦ g j x ^ p) i).trans ?_
    rw [lintegral_tsum (f := fun i x ↦ g i x ^ p) fun i ↦
      ((hg_grad i).measurable.pow_const p).aemeasurable]
    simp_rw [← lpQuasiNorm_rpow hp]
    exact (tsum_le_tsum hg_lp).trans_eq (by rw [tsum_add, ENNReal.tsum_mul_left, hη_sum])
  have hnorm_p : hajlaszNorm s p μ vSup ^ p ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p + 1)) * (∑' i, hajlaszCapacity s p μ (E i)) + ε := by
    have h2pow : ENNReal.ofReal ((2 : ℝ) ^ (p + 1)) = (2 : ℝ≥0∞) ^ p * 2 := by
      rw [Real.rpow_add two_pos, Real.rpow_one,
        ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two p),
        ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
    refine ((ENNReal.rpow_le_rpow (add_le_add le_rfl (hajlaszDotSeminorm_le
      (IsSGradient.iSup_of_mem_Icc hg_grad hv_bnd))) hp.le).trans
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le)).trans ?_
    calc (2 : ℝ≥0∞) ^ p * (lpQuasiNorm p μ (fun x ↦ (vSup x).abs) ^ p + lpQuasiNorm p μ gSup ^ p)
        ≤ (2 : ℝ≥0∞) ^ p * (((∑' i, hajlaszCapacity s p μ (E i)) + δ) +
            ((∑' i, hajlaszCapacity s p μ (E i)) + 2 * δ)) := by gcongr
      _ = ((2 : ℝ≥0∞) ^ p * 2) * (∑' i, hajlaszCapacity s p μ (E i)) +
            ((2 : ℝ≥0∞) ^ p * 3) * δ := by ring
      _ = ENNReal.ofReal ((2 : ℝ) ^ (p + 1)) * (∑' i, hajlaszCapacity s p μ (E i)) + ε := by
          rw [h2pow, ENNReal.mul_div_cancel h2p_ne0 h2p_top]
  have hvSup_mem : MemHajlasz s p μ vSup := by
    rw [memHajlasz_iff_hajlaszNorm_lt_top, ← ENNReal.rpow_lt_top_iff_of_pos hp]
    exact hnorm_p.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum_ne_top.lt_top, ENNReal.coe_lt_top⟩)
  exact (hajlaszCapacity_le hvSup_mem (isOpen_iUnion hU_open) (iUnion_mono hEU) fun x hx ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx; exact (hv1 i x hi).trans (le_iSup (fun j ↦ v j x) i)).trans
    hnorm_p

theorem hajlaszCapacity_iUnion_le (s : ℝ) {p : ℝ} (hp : 0 < p) (μ : Measure X) :
    ∃ c : ℝ≥0∞, 1 ≤ c ∧ c < ⊤ ∧ ∀ E : ℕ → Set X,
      hajlaszCapacity s p μ (⋃ i, E i) ≤ c * ∑' i, hajlaszCapacity s p μ (E i) :=
  ⟨ENNReal.ofReal ((2 : ℝ) ^ (p + 1)),
    (by rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two (by linarith))),
    ENNReal.ofReal_lt_top, fun E ↦ hajlaszCapacity_iUnion_le_const s hp μ E⟩

theorem hajlaszCapacity_union_le_const (s : ℝ) {p : ℝ} (hp : 0 < p) (μ : Measure X)
    (E₁ E₂ : Set X) :
    hajlaszCapacity s p μ (E₁ ∪ E₂) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p + 1)) *
        (hajlaszCapacity s p μ E₁ + hajlaszCapacity s p μ E₂) := by
  let F : ℕ → Set X := fun n ↦ if n = 0 then E₁ else if n = 1 then E₂ else ∅
  have hU : E₁ ∪ E₂ = ⋃ n, F n := by
    ext x; simp only [mem_union, mem_iUnion, F]; constructor
    · rintro (h | h)
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
    · rintro ⟨n, hn⟩; rcases n with _ | _ | n <;> simp_all
  have hsum : ∑' n, hajlaszCapacity s p μ (F n) =
      hajlaszCapacity s p μ E₁ + hajlaszCapacity s p μ E₂ := by
    rw [tsum_eq_sum (s := {0, 1}) fun n hn ↦ by
      have hn0 : n ≠ 0 := fun h ↦ hn (by simp [h])
      have hn1 : n ≠ 1 := fun h ↦ hn (by simp [h])
      simp [F, hn0, hn1, hajlaszCapacity_empty hp]]
    simp [F]
  rw [hU, ← hsum]; exact hajlaszCapacity_iUnion_le_const s hp μ F

theorem hajlaszCapacity_ball_lt_top [OpensMeasurableSpace X] {s p : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hp : 0 < p) {μ : Measure X} (O : X) {r : ℝ} (hr : 0 < r)
    (hball : μ (Metric.ball O (4 * r)) < ⊤) :
    hajlaszCapacity s p μ (Metric.ball O r) < ⊤ := by
  have h2r : (0 : ℝ) < 2 * r := by positivity
  let u : X → EReal := fun x ↦ ((max 0 (min 1 (2 - dist x O / (2 * r))) : ℝ) : EReal)
  have hu : MemHajlasz s p μ u :=
    memHajlasz_ball_cutoff hs0 hs1 hp O h2r (by rwa [show 2 * (2 * r) = 4 * r by ring])
  have h1 : ∀ x ∈ Metric.ball O (2 * r), (1 : EReal) ≤ u x := fun x hx ↦ by
    rw [Metric.mem_ball] at hx
    have h2 : 1 ≤ 2 - dist x O / (2 * r) := by linarith [(div_le_one h2r).mpr hx.le]
    exact EReal.coe_le_coe_iff.mpr
      (by rw [max_eq_right (le_min zero_le_one (by linarith)), min_eq_left h2])
  have hle := hajlaszCapacity_le hu Metric.isOpen_ball (Metric.ball_subset_ball (by linarith)) h1
  exact hle.trans_lt (ENNReal.rpow_lt_top_of_nonneg hp.le
    (memHajlasz_iff_hajlaszNorm_lt_top.mp hu).ne)

end HajlaszCapacity

/-! ### 5. M^{s,p}-Quasicontinuity and Quasieverywhere Uniqueness -/

section Quasicontinuity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- `u : X → EReal` is `M^{s,p}`-quasicontinuous if `u ∈ L^0(X)` and for every `ε > 0`, there is a
set `E` with `Cap_{M^{s,p}}(E) < ε` such that `u` is finite on `Eᶜ` and `x ↦ (u x).toReal` is
continuous on `Eᶜ`. -/
def IsMSpQuasicontinuous (s p : ℝ) (μ : Measure X) (u : X → EReal) : Prop :=
  InL0 μ u ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ E : Set X,
    hajlaszCapacity s p μ E < ε ∧
    (∀ x ∈ Eᶜ, u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
    ContinuousOn (fun x ↦ (u x).toReal) Eᶜ

lemma isMSpQuasicontinuous_def (s p : ℝ) (μ : Measure X) (u : X → EReal) :
    IsMSpQuasicontinuous s p μ u =
      (InL0 μ u ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ E : Set X,
        hajlaszCapacity s p μ E < ε ∧
        (∀ x ∈ Eᶜ, u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
        ContinuousOn (fun x ↦ (u x).toReal) Eᶜ) := rfl

@[grind =]
lemma isMSpQuasicontinuous_iff {s p : ℝ} {μ : Measure X} {u : X → EReal} :
    IsMSpQuasicontinuous s p μ u ↔
      InL0 μ u ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ E : Set X,
        hajlaszCapacity s p μ E < ε ∧
        (∀ x ∈ Eᶜ, u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
        ContinuousOn (fun x ↦ (u x).toReal) Eᶜ := Iff.rfl

lemma IsMSpQuasicontinuous.inL0 {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : IsMSpQuasicontinuous s p μ u) : InL0 μ u := hu.1

theorem isMSpQuasicontinuous_open {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : IsMSpQuasicontinuous s p μ u) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ E : Set X, IsOpen E ∧ hajlaszCapacity s p μ E < ε ∧
      (∀ x ∈ Eᶜ, u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
      ContinuousOn (fun x ↦ (u x).toReal) Eᶜ := by
  obtain ⟨E₀, hcap, hfin, hcont⟩ := hu.2 ε hε
  rw [hajlaszCapacity_eq_iInf_open, sInf_lt_iff] at hcap
  obtain ⟨_, ⟨U, hU, hEU, rfl⟩, hU_lt⟩ := hcap
  have hcompl : Uᶜ ⊆ E₀ᶜ := compl_subset_compl.mpr hEU
  exact ⟨U, hU, hU_lt, fun x hx ↦ hfin x (hcompl hx), hcont.mono hcompl⟩

theorem isMSpQuasicontinuous_iff_open {s p : ℝ} {μ : Measure X} {u : X → EReal} :
    IsMSpQuasicontinuous s p μ u ↔
      InL0 μ u ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ E : Set X, IsOpen E ∧
        hajlaszCapacity s p μ E < ε ∧
        (∀ x ∈ Eᶜ, u x ≠ ⊥ ∧ u x ≠ ⊤) ∧
        ContinuousOn (fun x ↦ (u x).toReal) Eᶜ :=
  ⟨fun hu ↦ ⟨hu.inL0, fun _ hε ↦ isMSpQuasicontinuous_open hu hε⟩,
    fun ⟨huL0, h⟩ ↦ ⟨huL0, fun ε hε ↦ let ⟨E, _, hc, hf, ht⟩ := h ε hε; ⟨E, hc, hf, ht⟩⟩⟩

private lemma hajlaszCapacity_union_lt_of_open_pair {s p : ℝ} (hp : 0 < p) {μ : Measure X}
    {u v : X → EReal} (hu : IsMSpQuasicontinuous s p μ u) (hv : IsMSpQuasicontinuous s p μ v)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ E₁ E₂ : Set X, IsOpen E₁ ∧ IsOpen E₂ ∧ hajlaszCapacity s p μ (E₁ ∪ E₂) < ε ∧
      (∀ x ∈ E₁ᶜ, u x ≠ ⊥ ∧ u x ≠ ⊤) ∧ ContinuousOn (fun x ↦ (u x).toReal) E₁ᶜ ∧
      (∀ x ∈ E₂ᶜ, v x ≠ ⊥ ∧ v x ≠ ⊤) ∧ ContinuousOn (fun x ↦ (v x).toReal) E₂ᶜ := by
  set C : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (p + 1))
  have hC_ge1 : (1 : ℝ≥0∞) ≤ C := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two (by linarith))
  have hC_ne0 : C ≠ 0 := (zero_lt_one.trans_le hC_ge1).ne'
  have hC_top : C ≠ ⊤ := ENNReal.ofReal_ne_top
  set δ : ℝ≥0∞ := min 1 ε / (2 * C)
  have h2C_ne0 : 2 * C ≠ 0 := mul_ne_zero two_ne_zero hC_ne0
  have h2C_top : 2 * C ≠ ⊤ := ENNReal.mul_ne_top ofNat_ne_top hC_top
  have hδ_pos : 0 < δ := ENNReal.div_pos (lt_min zero_lt_one hε).ne' h2C_top
  obtain ⟨E₁, hE₁_open, hE₁_cap, hfin₁, hcont₁⟩ := isMSpQuasicontinuous_open hu hδ_pos
  obtain ⟨E₂, hE₂_open, hE₂_cap, hfin₂, hcont₂⟩ := isMSpQuasicontinuous_open hv hδ_pos
  have hcap_sum : hajlaszCapacity s p μ (E₁ ∪ E₂) < ε := by
    have hlt_mul : C * (hajlaszCapacity s p μ E₁ + hajlaszCapacity s p μ E₂) < C * (δ + δ) :=
      (ENNReal.mul_lt_mul_iff_right hC_ne0 hC_top).mpr (ENNReal.add_lt_add hE₁_cap hE₂_cap)
    have hmul_eq : C * (δ + δ) = min 1 ε := by
      rw [← two_mul, ← mul_assoc, mul_comm C 2, ENNReal.mul_div_cancel h2C_ne0 h2C_top]
    exact (hajlaszCapacity_union_le_const s hp μ E₁ E₂).trans_lt
      ((hlt_mul.trans_eq hmul_eq).trans_le (min_le_right 1 ε))
  exact ⟨E₁, E₂, hE₁_open, hE₂_open, hcap_sum, hfin₁, hcont₁, hfin₂, hcont₂⟩

namespace IsMSpQuasicontinuous

theorem of_continuous [OpensMeasurableSpace X] {s p : ℝ} (hp : 0 < p) (μ : Measure X)
    {f : X → ℝ} (hf : Continuous f) :
    IsMSpQuasicontinuous s p μ (fun x ↦ (f x : EReal)) :=
  ⟨InL0.of_continuous μ hf, fun _ hε ↦ ⟨∅, by simpa [hajlaszCapacity_empty hp] using hε,
    fun _ _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
    by simpa only [EReal.toReal_coe] using hf.continuousOn⟩⟩

theorem const {s p : ℝ} (hp : 0 < p) (μ : Measure X) (c : ℝ) :
    IsMSpQuasicontinuous s p μ (fun _ ↦ (c : EReal)) :=
  ⟨InL0.const μ c, fun _ hε ↦ ⟨∅, by simpa [hajlaszCapacity_empty hp] using hε,
    fun _ _ ↦ ⟨EReal.coe_ne_bot c, EReal.coe_ne_top c⟩,
    by simpa only [EReal.toReal_coe] using continuousOn_const⟩⟩

theorem neg {s p : ℝ} {μ : Measure X} {u : X → EReal} (hu : IsMSpQuasicontinuous s p μ u) :
    IsMSpQuasicontinuous s p μ (fun x ↦ -u x) := by
  refine ⟨hu.inL0.neg, fun ε hε ↦ ?_⟩
  obtain ⟨E, hcap, hfin, hcont⟩ := hu.2 ε hε
  refine ⟨E, hcap, fun x hx ↦ ⟨by simp [(hfin x hx).2], by simp [(hfin x hx).1]⟩, ?_⟩
  rw [show (fun x ↦ (-u x).toReal) = -fun x ↦ (u x).toReal by ext x; exact EReal.toReal_neg_eq]
  exact hcont.neg

theorem abs {s p : ℝ} {μ : Measure X} {u : X → EReal} (hu : IsMSpQuasicontinuous s p μ u) :
    IsMSpQuasicontinuous s p μ (fun x ↦ Papers.arxiv_2506_05037.erealAbs (u x)) := by
  refine ⟨hu.inL0.erealAbs, fun ε hε ↦ ?_⟩
  obtain ⟨E, hcap, hfin, hcont⟩ := hu.2 ε hε
  refine ⟨E, hcap, fun x hx ↦ ⟨erealAbs_ne_bot _, erealAbs_ne_top_iff.mpr (hfin x hx)⟩,
    hcont.abs.congr fun x hx ↦ by
      change (erealAbs (u x)).toReal = |(u x).toReal|
      conv_lhs =>
        rw [← EReal.coe_toReal (hfin x hx).2 (hfin x hx).1, erealAbs_coe, EReal.toReal_coe]⟩

theorem add_const {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : IsMSpQuasicontinuous s p μ u) (c : ℝ) :
    IsMSpQuasicontinuous s p μ (fun x ↦ u x + (c : EReal)) := by
  refine ⟨hu.inL0.add_const c, fun ε hε ↦ ?_⟩
  obtain ⟨E, hcap, hfin, hcont⟩ := hu.2 ε hε
  refine ⟨E, hcap, fun x hx ↦ ⟨EReal.add_ne_bot_iff.mpr ⟨(hfin x hx).1, EReal.coe_ne_bot c⟩,
    EReal.add_ne_top (hfin x hx).2 (EReal.coe_ne_top c)⟩,
    (hcont.add (continuousOn_const (c := c))).congr fun x hx ↦ by
      change (u x + (c : EReal)).toReal = (u x).toReal + c
      rw [EReal.toReal_add (hfin x hx).2 (hfin x hx).1 (EReal.coe_ne_top c)
        (EReal.coe_ne_bot c), EReal.toReal_coe]⟩

theorem sub_const {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : IsMSpQuasicontinuous s p μ u) (c : ℝ) :
    IsMSpQuasicontinuous s p μ (fun x ↦ u x - (c : EReal)) := by
  simpa only [sub_eq_add_neg, ← EReal.coe_neg] using hu.add_const (-c)

theorem const_mul {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : IsMSpQuasicontinuous s p μ u) (c : ℝ) :
    IsMSpQuasicontinuous s p μ (fun x ↦ (c : EReal) * u x) := by
  refine ⟨hu.inL0.const_mul c, fun ε hε ↦ ?_⟩
  obtain ⟨E, hcap, hfin, hcont⟩ := hu.2 ε hε
  refine ⟨E, hcap, fun x hx ↦ ?_, ((continuousOn_const (c := c)).mul hcont).congr fun x _ ↦ by
    change ((c : EReal) * u x).toReal = c * (u x).toReal; rw [EReal.toReal_mul, EReal.toReal_coe]⟩
  have hux : ((u x).toReal : EReal) = u x := EReal.coe_toReal (hfin x hx).2 (hfin x hx).1
  dsimp only; rw [← hux, ← EReal.coe_mul]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

theorem clamp01 {s p : ℝ} {μ : Measure X} {u : X → EReal}
    (hu : IsMSpQuasicontinuous s p μ u) :
    IsMSpQuasicontinuous s p μ (fun x ↦ Papers.arxiv_2506_05037.clamp01 (u x)) := by
  refine ⟨hu.inL0.clamp01, fun ε hε ↦ ?_⟩
  obtain ⟨E, hcap, hfin, hcont⟩ := hu.2 ε hε
  refine ⟨E, hcap, fun _ _ ↦ ⟨clamp01_ne_bot _, clamp01_ne_top _⟩,
    ((continuous_const.min (continuous_const.max continuous_id)).comp_continuousOn hcont).congr
      fun x hx ↦ clamp01_toReal_eq (hfin x hx).1 (hfin x hx).2⟩

theorem add {s p : ℝ} (hp : 0 < p) {μ : Measure X} {u v : X → EReal}
    (hu : IsMSpQuasicontinuous s p μ u) (hv : IsMSpQuasicontinuous s p μ v) :
    IsMSpQuasicontinuous s p μ (fun x ↦ u x + v x) := by
  refine ⟨hu.inL0.add hv.inL0, fun ε hε ↦ ?_⟩
  obtain ⟨E₁, E₂, _, _, hcap_sum, hfin₁, hcont₁, hfin₂, hcont₂⟩ :=
    hajlaszCapacity_union_lt_of_open_pair hp hu hv hε
  refine ⟨E₁ ∪ E₂, hcap_sum, fun x hx ↦ ?_, ?_⟩
  · rw [compl_union] at hx
    exact ⟨EReal.add_ne_bot_iff.mpr ⟨(hfin₁ x hx.1).1, (hfin₂ x hx.2).1⟩,
      EReal.add_ne_top (hfin₁ x hx.1).2 (hfin₂ x hx.2).2⟩
  · rw [compl_union]
    exact ((hcont₁.mono inter_subset_left).add (hcont₂.mono inter_subset_right)).congr
      fun x hx ↦ EReal.toReal_add (hfin₁ x hx.1).2 (hfin₁ x hx.1).1
        (hfin₂ x hx.2).2 (hfin₂ x hx.2).1

theorem sub {s p : ℝ} (hp : 0 < p) {μ : Measure X} {u v : X → EReal}
    (hu : IsMSpQuasicontinuous s p μ u) (hv : IsMSpQuasicontinuous s p μ v) :
    IsMSpQuasicontinuous s p μ (fun x ↦ u x - v x) := by
  simpa only [sub_eq_add_neg] using hu.add hp hv.neg

end IsMSpQuasicontinuous

/-- Removing a `μ`-null set from an open set preserves `M^{s,p}`-capacity. -/
theorem hajlaszCapacity_open_diff_null {μ : Measure X} [μ.IsComplete] (s p : ℝ) {G E : Set X}
    (hG : IsOpen G) (hE : μ E = 0) :
    hajlaszCapacity s p μ G = hajlaszCapacity s p μ (G \ E) := by
  classical
  refine le_antisymm ?_ (hajlaszCapacity_mono Set.sdiff_subset)
  rcases eq_or_ne (hajlaszCapacity s p μ (G \ E)) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨u, hu, ⟨U, hU, hGEU, h1U⟩, hu_lt⟩ :=
    hajlaszCapacity_lt_iff.mp (ENNReal.lt_add_right hfin (ENNReal.coe_pos.mpr hε).ne')
  let u_tilde : X → EReal := fun x ↦ if x ∈ E then 1 else u x
  have hae : u_tilde =ᵐ[μ] u := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hE
    dsimp only [u_tilde, mem_ofPred_eq] at hx
    split_ifs at hx with hxE
    · exact hxE
    · exact absurd rfl hx
  have h1_union : ∀ x ∈ G ∪ U, (1 : EReal) ≤ u_tilde x := fun x hx ↦ by
    dsimp only [u_tilde]; split_ifs with hxE
    · exact le_rfl
    · exact h1U x (hx.elim (fun hxG ↦ hGEU ⟨hxG, hxE⟩) id)
  have hcap_le := hajlaszCapacity_le (hu.congr_ae hae.symm) (hG.union hU) subset_union_left
    h1_union
  rw [hajlaszNorm_congr_ae s p hae] at hcap_le
  exact hcap_le.trans hu_lt.le

/-- If two `M^{s,p}`-quasicontinuous functions agree `μ`-almost everywhere, then they agree
`M^{s,p}`-quasieverywhere (`0 < p < ∞`). -/
theorem hajlaszCapacity_ne_eq_zero_of_ae_eq {μ : Measure X} [μ.IsComplete] {s p : ℝ}
    (hp : 0 < p) {u v : X → EReal} (hu : IsMSpQuasicontinuous s p μ u)
    (hv : IsMSpQuasicontinuous s p μ v) (huv : u =ᵐ[μ] v) :
    hajlaszCapacity s p μ {x | u x ≠ v x} = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  obtain ⟨E₁, E₂, hE₁_open, hE₂_open, hE_cap, hfin₁, hcont₁, hfin₂, hcont₂⟩ :=
    hajlaszCapacity_union_lt_of_open_pair hp hu hv (ENNReal.coe_pos.mpr hε)
  let E : Set X := E₁ ∪ E₂
  have hcompl_eq : Eᶜ = E₁ᶜ ∩ E₂ᶜ := compl_union E₁ E₂
  have hcont_diff : ContinuousOn (fun x ↦ (u x).toReal - (v x).toReal) Eᶜ :=
    (hcont₁.mono (hcompl_eq ▸ inter_subset_left)).sub
      (hcont₂.mono (hcompl_eq ▸ inter_subset_right))
  obtain ⟨U, hU_open, hU_inter⟩ :=
    continuousOn_iff'.mp hcont_diff ({0}ᶜ : Set ℝ) isClosed_singleton.isOpen_compl
  have hU_diff : U \ E = {x ∈ Eᶜ | u x ≠ v x} := by
    have hpre : (fun x ↦ (u x).toReal - (v x).toReal) ⁻¹' ({0}ᶜ : Set ℝ) ∩ Eᶜ =
        {x ∈ Eᶜ | u x ≠ v x} := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff, sub_ne_zero,
        mem_ofPred_eq]
      refine ⟨fun ⟨hneq, hxE⟩ ↦ ⟨hxE, fun heq ↦ hneq (by rw [heq])⟩, fun ⟨hxE, hneq⟩ ↦
        ⟨fun hto ↦ hneq ?_, hxE⟩⟩
      have hxE' : x ∈ E₁ᶜ ∩ E₂ᶜ := hcompl_eq ▸ hxE
      rw [← EReal.coe_toReal (hfin₁ x hxE'.1).2 (hfin₁ x hxE'.1).1,
        ← EReal.coe_toReal (hfin₂ x hxE'.2).2 (hfin₂ x hxE'.2).1, hto]
    rw [← hpre, hU_inter]; simp only [Set.sdiff_eq]
  have hsub : {x | u x ≠ v x} ⊆ U ∪ E := fun x hx ↦ by
    classical
    by_cases hxE : x ∈ E
    · exact Or.inr hxE
    · exact Or.inl (by rw [hU_diff]; exact ⟨hxE, hx⟩ : x ∈ U \ E).1
  have hnull : μ (U \ E) = 0 := by
    rw [hU_diff]; exact measure_mono_null (fun _ hx ↦ hx.2) (ae_iff.mp huv)
  have hsdiff_eq : (U ∪ E) \ (U \ E) = E := by
    ext x; simp only [Set.mem_sdiff, mem_union, not_and, not_not]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim h2 id, fun h ↦ ⟨Or.inr h, fun _ ↦ h⟩⟩
  calc hajlaszCapacity s p μ {x | u x ≠ v x}
      ≤ hajlaszCapacity s p μ (U ∪ E) := hajlaszCapacity_mono hsub
    _ = hajlaszCapacity s p μ ((U ∪ E) \ (U \ E)) :=
        hajlaszCapacity_open_diff_null s p (hU_open.union (hE₁_open.union hE₂_open)) hnull
    _ = hajlaszCapacity s p μ E := by rw [hsdiff_eq]
    _ ≤ (ε : ℝ≥0∞) := hE_cap.le

end Quasicontinuity

/-! ### 6. Non-Vacuity Witness on Completed ℝ -/

section NonVacuity

open scoped Papers.arxiv_2506_05037

/-- Non-vacuity witness on `(NullMeasurableSpace ℝ volume, volume.completion)`: the cutoff
`u x = max 0 (1 - dist x 0)` lies in `M^{1,2}`, is `M^{1,2}`-quasicontinuous, and witnesses
`0 < Cap_{M^{1,2}}(ball 0 (1 / 2)) < ⊤`. -/
theorem exists_memHajlasz_quasicontinuous_witness_real :
    ∃ (u : NullMeasurableSpace ℝ volume → EReal),
      MemHajlasz 1 2 (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u ∧
      IsMSpQuasicontinuous 1 2 (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u ∧
      0 < hajlaszCapacity 1 2 (volume.completion : Measure (NullMeasurableSpace ℝ volume))
        (Metric.ball ((0 : ℝ) : NullMeasurableSpace ℝ volume) (1 / 2)) ∧
      hajlaszCapacity 1 2 (volume.completion : Measure (NullMeasurableSpace ℝ volume))
        (Metric.ball ((0 : ℝ) : NullMeasurableSpace ℝ volume) (1 / 2)) < ⊤ := by
  let μ : Measure (NullMeasurableSpace ℝ volume) := volume.completion
  let O : NullMeasurableSpace ℝ volume := (0 : ℝ)
  have hstand := isStandingMetricMeasure_real_completion
  refine ⟨fun x ↦ ((max (0 : ℝ) (1 - dist x O) : ℝ) : EReal), ?_, ?_, ?_, ?_⟩
  · simpa only [div_one] using memHajlasz_cutoff (s := 1) (p := 2) zero_lt_one le_rfl
      (by norm_num) O zero_lt_one (hstand.measure_ball_lt_top O zero_lt_one)
  · exact IsMSpQuasicontinuous.of_continuous (by norm_num) μ
      (continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const)))
  · exact (hstand.measure_ball_pos O (r := 1 / 2) (by norm_num)).trans_le
      (measure_le_hajlaszCapacity (s := 1) (p := 2) (by norm_num) μ _)
  · refine hajlaszCapacity_ball_lt_top zero_lt_one le_rfl (by norm_num) O (by norm_num) ?_
    simpa only [show (4 : ℝ) * (1 / 2) = 2 by norm_num] using
      hstand.measure_ball_lt_top O (by norm_num)

end NonVacuity

end

end Papers.arxiv_2506_05037
