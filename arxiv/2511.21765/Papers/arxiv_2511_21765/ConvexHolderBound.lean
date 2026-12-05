module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hariprasad M, "Convex Holder bound and its
   applications", arXiv:2511.21765 (v1), https://arxiv.org/abs/2511.21765. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.Real.ConjExponents
public import PaperLib.MeasureTheory.Measure.MeasureTheory.ConvexHolder
public import Mathlib.MeasureTheory.Measure.Count

/-!
# The Convex Hölder Bound (Theorem 2.1)

This module formalizes Section 2.2 of Hariprasad M, *Convex Holder bound and its applications*
(`arXiv:2511.21765v1`), establishing the convex Hölder interpolation bound for $L^s$ norms between
$L^l$ and $L^m$ norms ($l < s < m$, including $m = \infty$), along with its discrete weighted
finite-sum and infinite-series specializations.

## Main declarations

* `Papers.arxiv_2511_21765.convex_holder_exponent_equations`: algebraic verification of the
  exponent splitting system $\alpha + \beta = s$, $\alpha p = l$, $\beta q = m$, and
  $l / p + m (p - 1) / p = s$.
* `Papers.arxiv_2511_21765.convex_holder_bound`: Theorem 2.1 (and its displayed bound in the proof)
  in `eLpNorm` form for finite exponents $l < s < m$.
* `Papers.arxiv_2511_21765.convex_holder_bound_real`: real-valued `eLpNorm'` form of Theorem 2.1.
* `Papers.arxiv_2511_21765.convex_holder_bound_top`: the $m = \infty$ limit of Theorem 2.1.
* `Papers.arxiv_2511_21765.convex_holder_bound_finset`: weighted finite-sum specialization for
  nonnegative sequences on a `Finset`.
* `Papers.arxiv_2511_21765.convex_holder_bound_finset_top`: weighted finite-sum specialization at
  the $m = \infty$ endpoint.
* `Papers.arxiv_2511_21765.convex_holder_bound_tsum`: infinite-series specialization over `ℕ` for
  nonnegative sequences.

## Source correspondence

* `dinus_inequality_1_.tex` (lines 139–184):
  * Theorem 2.1 (lines 140–143, restated in the displayed bound of the proof at line 173):
    `Papers.arxiv_2511_21765.convex_holder_bound`,
    `Papers.arxiv_2511_21765.convex_holder_bound_real`.
  * Exponent linear system (lines 146–168):
    `Papers.arxiv_2511_21765.convex_holder_exponent_equations`.
  * Endpoint $m = \infty$ (lines 176–180):
    `Papers.arxiv_2511_21765.convex_holder_bound_top`.
-/

@[expose] public section

open Filter MeasureTheory Set
open Real (HolderConjugate holderConjugate_iff)
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_21765

/-! ### 1. Exponent Splitting System and General Measure-Space Bound -/

/-- Verification of the exponent linear system from the proof of Theorem 2.1
(`dinus_inequality_1_.tex` lines 146–168): for $0 < l < s < m$, setting
$\alpha = l (m - s) / (m - l)$, $\beta = m (s - l) / (m - l)$, $p = (m - l) / (m - s)$, and
$q = (m - l) / (s - l)$ gives $\alpha + \beta = s$, $\alpha p = l$, $\beta q = m$,
$l / p + m (p - 1) / p = s$, $q = p / (p - 1)$, and `Real.HolderConjugate p q`. -/
theorem convex_holder_exponent_equations {l s m : ℝ} (hl : 0 < l) (hls : l < s) (hsm : s < m) :
    let α := l * (m - s) / (m - l)
    let β := m * (s - l) / (m - l)
    let p := (m - l) / (m - s)
    let q := (m - l) / (s - l)
    α + β = s ∧ α * p = l ∧ β * q = m ∧ l * (1 / p) + m * ((p - 1) / p) = s ∧
      q = p / (p - 1) ∧ HolderConjugate p q := by
  have hml : 0 < m - l := sub_pos.mpr (hls.trans hsm)
  have hms : 0 < m - s := sub_pos.mpr hsm
  have hsl : 0 < s - l := sub_pos.mpr hls
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hml.ne']
    ring
  · field_simp [hml.ne', hms.ne']
  · field_simp [hml.ne', hsl.ne']
  · field_simp [hml.ne', hms.ne']
    ring
  · have hp_sub : (m - l) / (m - s) - 1 = (s - l) / (m - s) := by
      field_simp [hms.ne']
      ring
    rw [hp_sub, div_div_div_cancel_right₀ hms.ne']
  · rw [holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div hms]
      linarith
    · rw [inv_div, inv_div, ← add_div]
      field_simp [hml.ne']
      ring

/-- **Theorem 2.1 (Convex Hölder bound, `dinus_inequality_1_.tex`, Section 2.2)**:
for any measure space `(α, μ)`, normed group `E`, `AEStronglyMeasurable` function `f : α → E`, and
exponents `0 < l < s < m` (in particular, `1 ≤ l < s < m`),
\[
  (\|f\|_s)^s \le (\|f\|_l)^{l \frac{m - s}{m - l}} (\|f\|_m)^{m \frac{s - l}{m - l}}.
\]
-/
theorem convex_holder_bound {α : Type*} {E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ)
    {l s m : ℝ} (hl : 0 < l) (hls : l < s) (hsm : s < m) :
    eLpNorm f (ENNReal.ofReal s) μ ^ s ≤
      eLpNorm f (ENNReal.ofReal l) μ ^ (l * (m - s) / (m - l)) *
        eLpNorm f (ENNReal.ofReal m) μ ^ (m * (s - l) / (m - l)) :=
  by
  have _ := hf
  exact PaperLib.MeasureTheory.eLpNorm_rpow_le_eLpNorm_rpow_mul_eLpNorm_rpow hl hls hsm

/-- Real-valued `eLpNorm'` form of Theorem 2.1 when `f ∈ L^l(μ) ∩ L^m(μ)`. -/
theorem convex_holder_bound_real {α : Type*} {E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ)
    {l s m : ℝ} (hl : 0 < l) (hls : l < s) (hsm : s < m)
    (hl_top : eLpNorm f (ENNReal.ofReal l) μ ≠ ⊤)
    (hm_top : eLpNorm f (ENNReal.ofReal m) μ ≠ ⊤) :
    (eLpNorm' f s μ).toReal ^ s ≤
      (eLpNorm' f l μ).toReal ^ (l * (m - s) / (m - l)) *
        (eLpNorm' f m μ).toReal ^ (m * (s - l) / (m - l)) :=
  PaperLib.MeasureTheory.eLpNorm'_rpow_le_eLpNorm'_rpow_mul_eLpNorm'_rpow
    hf hl hls hsm hl_top hm_top

/-- **Endpoint $m = \infty$ of Theorem 2.1 (`dinus_inequality_1_.tex` line 179)**:
for $0 < l < s$,
\[
  (\|f\|_s)^s \le (\|f\|_l)^l (\|f\|_\infty)^{s - l}.
\]
-/
theorem convex_holder_bound_top {α : Type*} {E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ)
    {l s : ℝ} (hl : 0 < l) (hls : l < s) :
    eLpNorm f (ENNReal.ofReal s) μ ^ s ≤
      eLpNorm f (ENNReal.ofReal l) μ ^ l * eLpNorm f ⊤ μ ^ (s - l) :=
  by
  have _ := hf
  exact PaperLib.MeasureTheory.eLpNorm_rpow_le_eLpNorm_rpow_mul_eLpNorm_top_rpow hl hls

/-! ### 2. Weighted Finite-Sum and Infinite-Series Specializations -/

/-- Weighted finite-sum specialization of Theorem 2.1: for a finite set `I`, nonnegative weights
`w : I → ℝ`, nonnegative values `g : I → ℝ`, and `0 < l < s < m`,
\[
  \sum_{i \in I} w_i g_i^s \le
    \Biggl(\sum_{i \in I} w_i g_i^l\Biggr)^{\frac{m - s}{m - l}}
    \Biggl(\sum_{i \in I} w_i g_i^m\Biggr)^{\frac{s - l}{m - l}}.
\]
-/
theorem convex_holder_bound_finset {ι : Type*} (I : Finset ι) {w g : ι → ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hg : ∀ i ∈ I, 0 ≤ g i)
    {l s m : ℝ} (hl : 0 < l) (hls : l < s) (hsm : s < m) :
    ∑ i ∈ I, w i * g i ^ s ≤
      (∑ i ∈ I, w i * g i ^ l) ^ ((m - s) / (m - l)) *
        (∑ i ∈ I, w i * g i ^ m) ^ ((s - l) / (m - l)) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let μ : Measure ι :=
    Measure.sum fun i : I ↦ ENNReal.ofReal (w i) • Measure.dirac (i : ι)
  have h_sum_eq : ∀ {p : ℝ}, 0 < p →
      (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) = ENNReal.ofReal (∑ i ∈ I, w i * g i ^ p) := by
    intro p hp
    rw [lintegral_sum_measure, tsum_fintype]
    have h_each : ∀ i : I,
        (∫⁻ x, ‖g x‖ₑ ^ p ∂(ENNReal.ofReal (w i) • Measure.dirac (i : ι))) =
          ENNReal.ofReal (w i * g i ^ p) := by
      intro i
      rw [lintegral_smul_measure, lintegral_dirac]
      have hgi : 0 ≤ g i := hg i i.2
      have hwi : 0 ≤ w i := hw i i.2
      rw [Real.eNorm_eq_ofReal hgi, ENNReal.ofReal_rpow_of_nonneg hgi hp.le, smul_eq_mul,
        ← ENNReal.ofReal_mul hwi]
    have h_sum_coe :
        (∑ i : I, ENNReal.ofReal (w i * g i ^ p)) =
          ∑ x ∈ I, ENNReal.ofReal (w x * g x ^ p) :=
      Finset.sum_coe_sort I (fun x ↦ ENNReal.ofReal (w x * g x ^ p))
    rw [Finset.sum_congr rfl fun i _ ↦ h_each i, h_sum_coe, ENNReal.ofReal_sum_of_nonneg]
    intro i hi
    exact mul_nonneg (hw i hi) (Real.rpow_nonneg (hg i hi) p)
  have hs : 0 < s := hl.trans hls
  have hm : 0 < m := hs.trans hsm
  have hml : 0 < m - l := sub_pos.mpr (hls.trans hsm)
  have hms : 0 < m - s := sub_pos.mpr hsm
  have hsl : 0 < s - l := sub_pos.mpr hls
  have hmeas : AEStronglyMeasurable g μ := Measurable.aestronglyMeasurable fun _ _ ↦ trivial
  have h_interp := convex_holder_bound (μ := μ) (f := g) hmeas hl hls hsm
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top hmeas,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hl).ne' ENNReal.ofReal_ne_top hmeas,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal hl.le, ENNReal.toReal_ofReal hm.le,
    eLpNorm', eLpNorm', eLpNorm',
    ← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    h_sum_eq hs, h_sum_eq hl, h_sum_eq hm] at h_interp
  have h_exp1 : (1 / l) * (l * (m - s) / (m - l)) = (m - s) / (m - l) := by
    field_simp [hl.ne', hml.ne']
  have h_exp2 : (1 / m) * (m * (s - l) / (m - l)) = (s - l) / (m - l) := by
    field_simp [hm.ne', hml.ne']
  rw [h_exp1, h_exp2] at h_interp
  have h_suml_nn : 0 ≤ ∑ i ∈ I, w i * g i ^ l :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg (hg i hi) l)
  have h_summ_nn : 0 ≤ ∑ i ∈ I, w i * g i ^ m :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg (hg i hi) m)
  rw [ENNReal.ofReal_rpow_of_nonneg h_suml_nn (div_nonneg hms.le hml.le),
    ENNReal.ofReal_rpow_of_nonneg h_summ_nn (div_nonneg hsl.le hml.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h_suml_nn _)] at h_interp
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg h_suml_nn _) (Real.rpow_nonneg h_summ_nn _))).mp h_interp

/-- Finite-sum specialization of the $m = \infty$ endpoint (line 179): for a finite set `I`,
nonnegative `g : I → ℝ` bounded above by `M` (`g i ≤ M` for all `i ∈ I`), and `0 < l < s`,
\[
  \sum_{i \in I} g_i^s \le \Biggl(\sum_{i \in I} g_i^l\Biggr) M^{s - l}.
\]
-/
theorem convex_holder_bound_finset_top {ι : Type*} (I : Finset ι) {g : ι → ℝ} {M : ℝ}
    (hg : ∀ i ∈ I, 0 ≤ g i) (hgM : ∀ i ∈ I, g i ≤ M)
    {l s : ℝ} (hl : 0 < l) (hls : l < s) :
    ∑ i ∈ I, g i ^ s ≤ (∑ i ∈ I, g i ^ l) * M ^ (s - l) := by
  have hsl : 0 < s - l := sub_pos.mpr hls
  calc
    ∑ i ∈ I, g i ^ s = ∑ i ∈ I, g i ^ l * g i ^ (s - l) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      conv_lhs => rw [(by ring : s = l + (s - l))]
      exact Real.rpow_add_of_nonneg (hg i hi) hl.le hsl.le
    _ ≤ ∑ i ∈ I, g i ^ l * M ^ (s - l) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hg i hi) (hgM i hi) hsl.le) (Real.rpow_nonneg (hg i hi) l)
    _ = (∑ i ∈ I, g i ^ l) * M ^ (s - l) := (Finset.sum_mul _ _ _).symm

/-- Infinite-series specialization of Theorem 2.1 over `ℕ`: for a nonnegative sequence `g : ℕ → ℝ`
and exponents `0 < l < s < m` such that `∑' n, g n ^ l` and `∑' n, g n ^ m` converge,
\[
  \sum_{n=0}^{\infty} g(n)^s \le
    \Biggl(\sum_{n=0}^{\infty} g(n)^l\Biggr)^{\frac{m - s}{m - l}}
    \Biggl(\sum_{n=0}^{\infty} g(n)^m\Biggr)^{\frac{s - l}{m - l}}.
\]
-/
theorem convex_holder_bound_tsum {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    {l s m : ℝ} (hl : 0 < l) (hls : l < s) (hsm : s < m)
    (hsuml : Summable fun n ↦ g n ^ l) (hsumm : Summable fun n ↦ g n ^ m) :
    (∑' n, g n ^ s) ≤
      (∑' n, g n ^ l) ^ ((m - s) / (m - l)) * (∑' n, g n ^ m) ^ ((s - l) / (m - l)) := by
  have hs : 0 < s := hl.trans hls
  have hm : 0 < m := hs.trans hsm
  have hml : 0 < m - l := sub_pos.mpr (hls.trans hsm)
  have hms : 0 < m - s := sub_pos.mpr hsm
  have hsl : 0 < s - l := sub_pos.mpr hls
  have h_lint_eq : ∀ {p : ℝ}, 0 < p → Summable (fun n ↦ g n ^ p) →
      (∫⁻ n, ‖g n‖ₑ ^ p ∂Measure.count) = ENNReal.ofReal (∑' n, g n ^ p) := by
    intro p hp hsump
    rw [lintegral_count]
    have h_term : ∀ n, ‖g n‖ₑ ^ p = ENNReal.ofReal (g n ^ p) := fun n ↦ by
      rw [Real.eNorm_eq_ofReal (hg n), ENNReal.ofReal_rpow_of_nonneg (hg n) hp.le]
    simp_rw [h_term]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (hg n) p) hsump).symm
  have hsums : Summable fun n ↦ g n ^ s := by
    refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (hg n) s) (fun n ↦ ?_)
      (hsuml.add hsumm)
    rcases le_total (g n) 1 with hle | hgt
    · calc
        g n ^ s ≤ g n ^ l := Real.rpow_le_rpow_of_exponent_ge' (hg n) hle hl.le hls.le
        _ ≤ g n ^ l + g n ^ m := le_add_of_nonneg_right (Real.rpow_nonneg (hg n) m)
    · calc
        g n ^ s ≤ g n ^ m := Real.rpow_le_rpow_of_exponent_le hgt hsm.le
        _ ≤ g n ^ l + g n ^ m := le_add_of_nonneg_left (Real.rpow_nonneg (hg n) l)
  have hmeas : AEStronglyMeasurable g Measure.count :=
    Measurable.aestronglyMeasurable fun _ _ ↦ trivial
  have h_interp := convex_holder_bound (μ := Measure.count) (f := g) hmeas hl hls hsm
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top hmeas,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hl).ne' ENNReal.ofReal_ne_top hmeas,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal hl.le, ENNReal.toReal_ofReal hm.le,
    eLpNorm', eLpNorm', eLpNorm',
    ← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    h_lint_eq hs hsums, h_lint_eq hl hsuml, h_lint_eq hm hsumm] at h_interp
  have h_exp1 : (1 / l) * (l * (m - s) / (m - l)) = (m - s) / (m - l) := by
    field_simp [hl.ne', hml.ne']
  have h_exp2 : (1 / m) * (m * (s - l) / (m - l)) = (s - l) / (m - l) := by
    field_simp [hm.ne', hml.ne']
  rw [h_exp1, h_exp2] at h_interp
  have h_tsuml_nn : 0 ≤ ∑' n, g n ^ l := tsum_nonneg fun n ↦ Real.rpow_nonneg (hg n) l
  have h_tsumm_nn : 0 ≤ ∑' n, g n ^ m := tsum_nonneg fun n ↦ Real.rpow_nonneg (hg n) m
  rw [ENNReal.ofReal_rpow_of_nonneg h_tsuml_nn (div_nonneg hms.le hml.le),
    ENNReal.ofReal_rpow_of_nonneg h_tsumm_nn (div_nonneg hsl.le hml.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h_tsuml_nn _)] at h_interp
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg h_tsuml_nn _) (Real.rpow_nonneg h_tsumm_nn _))).mp h_interp

end Papers.arxiv_2511_21765
