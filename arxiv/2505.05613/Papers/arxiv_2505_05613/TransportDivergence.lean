module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Azize, Yulian Wu, Junya Honda,
   Francesco Orabona, Shinji Ito, Debabrota Basu, "Optimal Regret of Bernoulli Bandits under
   Global Differential Privacy", arXiv:2505.05613 (v1), https://arxiv.org/abs/2505.05613v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.Distributions.Bernoulli.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Private KL–TV Transport Divergence for Differentially Private Bernoulli Bandits

Extended-real Bernoulli KL divergence $\mathrm{kl}(p, q)$ on $[0, 1]^2$, private transport
divergence $\mathrm{d}_\epsilon(x, y)$ and class variants (`arXiv:2505.05613v1`), closed forms,
high-privacy asymptotics, Legendre / MGF tilt bounds, and unit-interval clipping.

## Main declarations
- `Papers.arxiv_2505_05613.bernoulliKL`, `Papers.arxiv_2505_05613.privateTransportDiv`,
  `Papers.arxiv_2505_05613.classTransportDiv`, `Papers.arxiv_2505_05613.classInfTransportDiv`.
- `Papers.arxiv_2505_05613.lowPrivacyThreshold`, `Papers.arxiv_2505_05613.highPrivacyThreshold`,
  `Papers.arxiv_2505_05613.privateTransportDiv_eq_piecewise`,
  `Papers.arxiv_2505_05613.tendsto_privateTransportDiv_div_nhdsWithin_zero`,
  `Papers.arxiv_2505_05613.mgf_tilt_eq_privateTransportDiv_of_ge`,
  `Papers.arxiv_2505_05613.privateTransportDiv_sub_le_mgf_tilt_of_ge`,
  `Papers.arxiv_2505_05613.unitClip`.

## Source correspondence
- `sections/background.tex`, lines 42–43: `bernoulliKL`.
- `sections/lower_bound.tex`, lines 13–51 (`\label{eq:d_eps}`, Implications (a)–(c)):
  `privateTransportDiv`, `privateTransportDiv_le_min`, `privateTransportDiv_le_min_six`,
  `lowPrivacyThreshold_le_iff_log_le`, `tendsto_privateTransportDiv_div_nhdsWithin_zero`,
  `classTransportDiv`, `classInfTransportDiv`.
- `sections/upper_bound.tex`, line 100: `unitClip`.
- `appendix/ub_proof.tex`, lines 5–109 (Appendix F, Lemma 22):
  `isLeast_privateTransportObjective_of_le`, `privateTransportDiv_eq_of_le`,
  `isLeast_privateTransportObjective_of_ge`, `privateTransportDiv_eq_of_ge`,
  `privateTransportDiv_eq_piecewise`.
- `appendix/conc_proof.tex`, lines 134–250 (Appendix D, Lemma 19):
  `log_mgf_sub_eq_highPrivacyThreshold`, `cgf_bernoulliMeasure_sub_eq_highPrivacyThreshold`,
  `mgf_tilt_eq_privateTransportDiv_of_ge`, `mgf_tilt_eq_privateTransportDiv_of_le`,
  `privateTransportDiv_sub_le_mgf_tilt_of_ge`, `privateTransportDiv_sub_le_mgf_tilt_of_le`.

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2505_05613
open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### 1. Extended-Real Bernoulli KL Divergence -/
/-- Extended-real relative entropy $\mathrm{kl}(p, q) \in [0, \infty]$ between Bernoulli parameters,
defined by boundary limits at $q \in \{0, 1\}$ and $\infty$ outside $[0, 1]^2$. -/
noncomputable def bernoulliKL (p q : ℝ) : ℝ≥0∞ :=
  if p ∈ Set.Icc 0 1 then
    if q = 0 then (if p = 0 then 0 else ⊤)
    else if q = 1 then (if p = 1 then 0 else ⊤)
    else if q ∈ Set.Ioo 0 1 then ENNReal.ofReal (binaryKLDiv p q) else ⊤
  else ⊤
/-- Definitional unfolding of `bernoulliKL`. -/
theorem bernoulliKL_def (p q : ℝ) : bernoulliKL p q =
    if p ∈ Set.Icc 0 1 then
      if q = 0 then (if p = 0 then 0 else ⊤)
      else if q = 1 then (if p = 1 then 0 else ⊤)
      else if q ∈ Set.Ioo 0 1 then ENNReal.ofReal (binaryKLDiv p q) else ⊤
    else ⊤ := rfl
/-- Diagonal vanishing `bernoulliKL q q = 0` on `Set.Icc 0 1`. -/
@[simp] theorem bernoulliKL_self {q : ℝ} (hq : q ∈ Set.Icc 0 1) : bernoulliKL q q = 0 := by
  rw [bernoulliKL_def]; split_ifs with hq0 hq1 hq_Ioo <;> [rfl; rfl; simp;
    exact False.elim (hq_Ioo ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), lt_of_le_of_ne hq.2 hq1⟩)]
/-- Interior agreement `bernoulliKL p q = ENNReal.ofReal (binaryKLDiv p q)` on `[0, 1] × (0, 1)`. -/
@[simp] theorem bernoulliKL_of_mem_Ioo {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    bernoulliKL p q = ENNReal.ofReal (binaryKLDiv p q) := by
  simp [bernoulliKL_def, hp, hq.1.ne', hq.2.ne, hq]
/-- Right boundary evaluation `bernoulliKL p 0` on `Set.Icc 0 1`. -/
@[simp] theorem bernoulliKL_zero_right {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    bernoulliKL p 0 = if p = 0 then 0 else ⊤ := by simp [bernoulliKL_def, hp]
/-- Right boundary evaluation `bernoulliKL p 1` on `Set.Icc 0 1`. -/
@[simp] theorem bernoulliKL_one_right {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    bernoulliKL p 1 = if p = 1 then 0 else ⊤ := by simp [bernoulliKL_def, hp]
private lemma bernoulliKL_eq_top_of_zero_right {p : ℝ} (hp : p ≠ 0) : bernoulliKL p 0 = ⊤ := by
  simp [bernoulliKL_def, hp]
/-- Complement symmetry `bernoulliKL (1 - p) (1 - q) = bernoulliKL p q`. -/
@[simp] theorem bernoulliKL_one_sub {p q : ℝ} : bernoulliKL (1 - p) (1 - q) = bernoulliKL p q := by
  have hIcc (x : ℝ) : 1 - x ∈ Set.Icc 0 1 ↔ x ∈ Set.Icc 0 1 :=
    ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩, fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hIoo : 1 - q ∈ Set.Ioo 0 1 ↔ q ∈ Set.Ioo 0 1 :=
    ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩, fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have h0 (x : ℝ) : 1 - x = 0 ↔ x = 1 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h1 (x : ℝ) : 1 - x = 1 ↔ x = 0 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [bernoulliKL_def, bernoulliKL_def]; simp only [hIcc, hIoo, h0, h1, binaryKLDiv_one_sub]
  by_cases hp : p ∈ Set.Icc 0 1
  · by_cases hq0 : q = 0 <;> [subst hq0; by_cases hq1 : q = 1] <;> simp_all
  · simp [hp]
/-- Identity of indiscernibles `bernoulliKL p q = 0 ↔ p = q` on `Set.Icc 0 1`. -/
@[simp] theorem bernoulliKL_eq_zero_iff {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    bernoulliKL p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bernoulliKL_self hp⟩
  by_cases hq0 : q = 0
  · subst hq0; by_cases hp0 : p = 0 <;> [exact hp0; simp [hp, hp0] at h]
  · by_cases hq1 : q = 1
    · subst hq1; by_cases hp1 : p = 1 <;> [exact hp1; simp [hp, hp1] at h]
    · have hq_Ioo : q ∈ Set.Ioo 0 1 := ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), lt_of_le_of_ne hq.2 hq1⟩
      rw [bernoulliKL_of_mem_Ioo hp hq_Ioo, ENNReal.ofReal_eq_zero] at h
      exact (binaryKLDiv_eq_zero_iff hp hq_Ioo).mp (le_antisymm h (binaryKLDiv_nonneg hp hq_Ioo))

/-! ### 2. Private KL–TV Transport Divergence and Distribution-Class Generalizations -/

/-- Private KL–TV transport divergence
$\mathrm{d}_\epsilon(x, y) = \inf_{z \in [x \wedge y, x \vee y]} \{\epsilon |z - x| +
\mathrm{kl}(z, y)\}$ defined via `bernoulliKL`. -/
noncomputable def privateTransportDiv (ε x y : ℝ) : ℝ :=
  (⨅ z ∈ Set.Icc (min x y) (max x y), (ENNReal.ofReal (ε * |z - x|) + bernoulliKL z y)).toReal
/-- Definitional unfolding of `privateTransportDiv`. -/
theorem privateTransportDiv_def (ε x y : ℝ) : privateTransportDiv ε x y =
    (⨅ z ∈ Set.Icc (min x y) (max x y),
      (ENNReal.ofReal (ε * |z - x|) + bernoulliKL z y)).toReal := rfl
/-- Upper bound on the extended-real transport infimum attained at `z = y` for `y ∈ Set.Icc 0 1`. -/
theorem iInf_privateTransportObjective_le_mul_abs_sub (ε x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    (⨅ z ∈ Set.Icc (min x y) (max x y), (ENNReal.ofReal (ε * |z - x|) + bernoulliKL z y)) ≤
      ENNReal.ofReal (ε * |y - x|) :=
  (biInf_le (fun z ↦ ENNReal.ofReal (ε * |z - x|) + bernoulliKL z y)
    (show y ∈ Set.Icc (min x y) (max x y) from ⟨min_le_right x y, le_max_right x y⟩)).trans
    (by simp [bernoulliKL_self hy])
/-- Finiteness (`< ⊤`) of the extended-real transport infimum whenever `y ∈ Set.Icc 0 1`. -/
theorem iInf_privateTransportObjective_lt_top (ε x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    (⨅ z ∈ Set.Icc (min x y) (max x y), (ENNReal.ofReal (ε * |z - x|) + bernoulliKL z y)) < ⊤ :=
  (iInf_privateTransportObjective_le_mul_abs_sub ε x hy).trans_lt ENNReal.ofReal_lt_top
/-- Exact `ENNReal.ofReal` lift of `privateTransportDiv ε x y` for `y ∈ Set.Icc 0 1`. -/
theorem ofReal_privateTransportDiv (ε x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    ENNReal.ofReal (privateTransportDiv ε x y) =
      ⨅ z ∈ Set.Icc (min x y) (max x y), (ENNReal.ofReal (ε * |z - x|) + bernoulliKL z y) :=
  ENNReal.ofReal_toReal (iInf_privateTransportObjective_lt_top ε x hy).ne

private lemma mul_log_div_eq_sub {x y : ℝ} (hy : y ≠ 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0 <;> [simp [hx]; (rw [Real.log_div hx hy]; ring)]
private lemma binaryKLDiv_eq_neg_binEntropy_sub (z : ℝ) {y : ℝ} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    binaryKLDiv z y = -Real.binEntropy z - z * Real.log y - (1 - z) * Real.log (1 - y) := by
  rw [binaryKLDiv_def, mul_log_div_eq_sub hy0, mul_log_div_eq_sub (sub_ne_zero.mpr (Ne.symm hy1)),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring
/-- Continuity of `z ↦ binaryKLDiv z y` on `ℝ` for `y ∈ Set.Ioo 0 1`. -/
theorem continuous_binaryKLDiv_left {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    Continuous (fun z : ℝ ↦ binaryKLDiv z y) := by
  rw [funext fun z ↦ binaryKLDiv_eq_neg_binEntropy_sub z hy.1.ne' hy.2.ne]
  exact ((Real.binEntropy_continuous.neg.sub (continuous_id.mul continuous_const)).sub
    ((continuous_const.sub continuous_id).mul continuous_const))
/-- Continuity of `z ↦ ε * |z - x| + binaryKLDiv z y` on `ℝ` for `y ∈ Set.Ioo 0 1`. -/
theorem continuous_privateTransportObjective (ε x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    Continuous (fun z : ℝ ↦ ε * |z - x| + binaryKLDiv z y) :=
  (continuous_const.mul (continuous_id.sub continuous_const).abs).add
    (continuous_binaryKLDiv_left hy)
private lemma exists_isLeast_privateTransportObjective (ε x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    ∃ z ∈ Set.Icc (min x y) (max x y),
      IsLeast ((fun w : ℝ ↦ ε * |w - x| + binaryKLDiv w y) '' Set.Icc (min x y) (max x y))
        (ε * |z - x| + binaryKLDiv z y) := by
  obtain ⟨_, ⟨z, hz, rfl⟩, hleast⟩ :=
    (isCompact_Icc.image (continuous_privateTransportObjective ε x hy)).exists_isLeast
      ((Set.nonempty_Icc.mpr (min_le_max (a := x) (b := y))).image _)
  exact ⟨z, hz, Set.mem_image_of_mem _ hz, hleast⟩

/-- Finite `sInf` characterization of `privateTransportDiv ε x y` on `Set.Icc 0 1 × Set.Ioo 0 1`. -/
theorem privateTransportDiv_eq_sInf {ε x y : ℝ} (hε : 0 ≤ ε) (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Ioo 0 1) : privateTransportDiv ε x y =
      sInf ((fun z : ℝ ↦ ε * |z - x| + binaryKLDiv z y) '' Set.Icc (min x y) (max x y)) := by
  set S := Set.Icc (min x y) (max x y); set f : ℝ → ℝ := fun z ↦ ε * |z - x| + binaryKLDiv z y
  obtain ⟨zStar, hzStar, h_isLeast⟩ := exists_isLeast_privateTransportObjective ε x hy
  have hz01 (z : ℝ) (hz : z ∈ S) : z ∈ Set.Icc 0 1 :=
    ⟨(le_min hx.1 hy.1.le).trans hz.1, hz.2.trans (max_le hx.2 hy.2.le)⟩
  have hc : (⨅ z ∈ S, (ENNReal.ofReal (ε * |z - x|) + bernoulliKL z y)) =
      ⨅ z ∈ S, ENNReal.ofReal (f z) :=
    iInf_congr fun z ↦ iInf_congr fun hz ↦ by
      rw [bernoulliKL_of_mem_Ioo (hz01 z hz) hy,
        ← ENNReal.ofReal_add (mul_nonneg hε (abs_nonneg (z - x)))
          (binaryKLDiv_nonneg (hz01 z hz) hy)]
  have h_iInf : (⨅ z ∈ S, ENNReal.ofReal (f z)) = ENNReal.ofReal (f zStar) :=
    le_antisymm (biInf_le _ hzStar)
      (le_iInf₂ fun z hz ↦ ENNReal.ofReal_le_ofReal (h_isLeast.2 (Set.mem_image_of_mem f hz)))
  rw [privateTransportDiv_def, hc, h_iInf, ENNReal.toReal_ofReal (add_nonneg
    (mul_nonneg hε (abs_nonneg (zStar - x))) (binaryKLDiv_nonneg (hz01 zStar hzStar) hy)),
    h_isLeast.csInf_eq]
/-- Existence of a minimizer `z ∈ Set.Icc (min x y) (max x y)` attaining `privateTransportDiv`. -/
theorem exists_eq_privateTransportDiv {ε x y : ℝ} (hε : 0 ≤ ε) (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Ioo 0 1) : ∃ z ∈ Set.Icc (min x y) (max x y),
      privateTransportDiv ε x y = ε * |z - x| + binaryKLDiv z y := by
  obtain ⟨z, hz, h_isLeast⟩ := exists_isLeast_privateTransportObjective ε x hy
  exact ⟨z, hz, (privateTransportDiv_eq_sInf hε hx hy).trans h_isLeast.csInf_eq⟩
/-- One-sided `sInf` formula for `privateTransportDiv ε x y` when `0 ≤ x ≤ y` and `y ∈ Ioo 0 1`. -/
theorem privateTransportDiv_of_le {ε x y : ℝ} (hε : 0 ≤ ε) (hx₀ : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ∈ Set.Ioo 0 1) : privateTransportDiv ε x y =
      sInf ((fun z : ℝ ↦ ε * (z - x) + binaryKLDiv z y) '' Set.Icc x y) := by
  rw [privateTransportDiv_eq_sInf hε ⟨hx₀, hxy.trans hy.2.le⟩ hy,
    min_eq_left hxy, max_eq_right hxy]
  exact congrArg sInf (Set.image_congr fun z hz ↦ by rw [abs_of_nonneg (sub_nonneg.mpr hz.1)])
/-- One-sided `sInf` formula for `privateTransportDiv ε x y` when `y ≤ x ≤ 1` and `y ∈ Ioo 0 1`. -/
theorem privateTransportDiv_of_ge {ε x y : ℝ} (hε : 0 ≤ ε) (hyx : y ≤ x) (hx₁ : x ≤ 1)
    (hy : y ∈ Set.Ioo 0 1) : privateTransportDiv ε x y =
      sInf ((fun z : ℝ ↦ ε * (x - z) + binaryKLDiv z y) '' Set.Icc y x) := by
  rw [privateTransportDiv_eq_sInf hε ⟨hy.1.le.trans hyx, hx₁⟩ hy,
    min_eq_right hyx, max_eq_left hyx]
  exact congrArg sInf (Set.image_congr fun z hz ↦ by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz.2)])
/-- Upper bound on `privateTransportDiv ε x y` at any feasible `z ∈ Set.Icc (min x y) (max x y)`. -/
theorem privateTransportDiv_le_of_mem {ε x y z : ℝ} (hε : 0 ≤ ε) (hz01 : z ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Ioo 0 1) (hz : z ∈ Set.Icc (min x y) (max x y)) :
    privateTransportDiv ε x y ≤ ε * |z - x| + binaryKLDiv z y := by
  have h1 : 0 ≤ ε * |z - x| := mul_nonneg hε (abs_nonneg (z - x))
  have h2 : 0 ≤ binaryKLDiv z y := binaryKLDiv_nonneg hz01 hy
  rw [privateTransportDiv_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((biInf_le (fun w ↦ ENNReal.ofReal (ε * |w - x|) + bernoulliKL w y) hz).trans
      (by rw [bernoulliKL_of_mem_Ioo hz01 hy, ← ENNReal.ofReal_add h1 h2]))).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg h1 h2))

private lemma iInf_privateTransportObjective_one_sub_le (ε x y : ℝ) :
    (⨅ z ∈ Set.Icc (min (1 - x) (1 - y)) (max (1 - x) (1 - y)),
      (ENNReal.ofReal (ε * |z - (1 - x)|) + bernoulliKL z (1 - y))) ≤
      ⨅ z ∈ Set.Icc (min x y) (max x y), (ENNReal.ofReal (ε * |z - x|) + bernoulliKL z y) := by
  refine le_iInf₂ fun z hz ↦ ?_
  have hz' : 1 - z ∈ Set.Icc (min (1 - x) (1 - y)) (max (1 - x) (1 - y)) := by
    rcases le_total x y with h | h <;>
      [rw [min_eq_right (sub_le_sub_left h 1), max_eq_left (sub_le_sub_left h 1)];
       rw [min_eq_left (sub_le_sub_left h 1), max_eq_right (sub_le_sub_left h 1)]]
    · rw [min_eq_left h, max_eq_right h] at hz
      exact ⟨sub_le_sub_left hz.2 1, sub_le_sub_left hz.1 1⟩
    · rw [min_eq_right h, max_eq_left h] at hz
      exact ⟨sub_le_sub_left hz.2 1, sub_le_sub_left hz.1 1⟩
  refine (biInf_le _ hz').trans_eq ?_
  rw [show |1 - z - (1 - x)| = |z - x| by rw [← abs_neg]; ring_nf, bernoulliKL_one_sub]
/-- Complement symmetry `privateTransportDiv ε (1 - x) (1 - y) = privateTransportDiv ε x y`. -/
theorem privateTransportDiv_one_sub (ε x y : ℝ) :
    privateTransportDiv ε (1 - x) (1 - y) = privateTransportDiv ε x y := by
  rw [privateTransportDiv_def, privateTransportDiv_def]; congr 1
  exact le_antisymm (iInf_privateTransportObjective_one_sub_le ε x y)
    (by simpa only [sub_sub_cancel] using
      iInf_privateTransportObjective_one_sub_le ε (1 - x) (1 - y))
/-- Exact right-boundary formula `privateTransportDiv ε x 0 = ε * |x|` for `0 ≤ ε` and `x ∈ ℝ`. -/
theorem privateTransportDiv_zero_right {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    privateTransportDiv ε x 0 = ε * |x| := by
  have h_ub : (⨅ z ∈ Set.Icc (min x 0) (max x 0),
      (ENNReal.ofReal (ε * |z - x|) + bernoulliKL z 0)) ≤ ENNReal.ofReal (ε * |x|) := by
    simpa using iInf_privateTransportObjective_le_mul_abs_sub ε x ⟨le_rfl, zero_le_one⟩
  have h_lb : ENNReal.ofReal (ε * |x|) ≤
      ⨅ z ∈ Set.Icc (min x 0) (max x 0), (ENNReal.ofReal (ε * |z - x|) + bernoulliKL z 0) :=
    le_iInf₂ fun z _ ↦ by
      by_cases hz : z = 0 <;> [subst hz; skip] <;> simp [bernoulliKL_eq_top_of_zero_right, *]
  rw [privateTransportDiv_def, le_antisymm h_ub h_lb,
    ENNReal.toReal_ofReal (mul_nonneg hε (abs_nonneg x))]
/-- Exact right-boundary formula `privateTransportDiv ε x 1 = ε * |1 - x|` for `0 ≤ ε`. -/
theorem privateTransportDiv_one_right {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    privateTransportDiv ε x 1 = ε * |1 - x| := by
  rw [← privateTransportDiv_one_sub ε x 1, sub_self, privateTransportDiv_zero_right hε (1 - x)]
/-- Diagonal vanishing `privateTransportDiv ε y y = 0` on `Set.Icc 0 1`. -/
@[simp] theorem privateTransportDiv_self {ε y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    privateTransportDiv ε y y = 0 := by simp [privateTransportDiv_def, bernoulliKL_self hy]
/-- Nonnegativity `0 ≤ privateTransportDiv ε x y`. -/
theorem privateTransportDiv_nonneg (ε x y : ℝ) : 0 ≤ privateTransportDiv ε x y :=
  ENNReal.toReal_nonneg
/-- For `0 < ε` and `x, y ∈ Set.Icc 0 1`, `privateTransportDiv ε x y = 0` if and only if `x = y`. -/
theorem privateTransportDiv_eq_zero_iff {ε x y : ℝ} (hε : 0 < ε) (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) : privateTransportDiv ε x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ hxy ▸ privateTransportDiv_self hx⟩
  by_cases hy0 : y = 0
  · subst hy0; rw [privateTransportDiv_zero_right hε.le x] at h0
    exact abs_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hε.ne')
  · by_cases hy1 : y = 1
    · subst hy1; rw [privateTransportDiv_one_right hε.le x] at h0
      exact (sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hε.ne'))).symm
    · have hy_Ioo : y ∈ Set.Ioo 0 1 := ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), lt_of_le_of_ne hy.2 hy1⟩
      obtain ⟨z, hz, hmin⟩ := exists_eq_privateTransportDiv hε.le hx hy_Ioo
      have hz01 : z ∈ Set.Icc 0 1 := ⟨(le_min hx.1 hy.1).trans hz.1, hz.2.trans (max_le hx.2 hy.2)⟩
      have hsum : ε * |z - x| + binaryKLDiv z y = 0 := hmin.symm.trans h0
      have h1 : 0 ≤ ε * |z - x| := mul_nonneg hε.le (abs_nonneg (z - x))
      have h2 : 0 ≤ binaryKLDiv z y := binaryKLDiv_nonneg hz01 hy_Ioo
      have hzx : z = x := sub_eq_zero.mp (abs_eq_zero.mp
        ((mul_eq_zero.mp (by linarith : ε * |z - x| = 0)).resolve_left hε.ne'))
      exact hzx.symm.trans ((binaryKLDiv_eq_zero_iff hz01 hy_Ioo).mp (by linarith))
/-- For `0 < ε` and `x, y ∈ Set.Icc 0 1`, `0 < privateTransportDiv ε x y` if and only if `x ≠ y`. -/
theorem privateTransportDiv_pos_iff {ε x y : ℝ} (hε : 0 < ε) (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) : 0 < privateTransportDiv ε x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, and_iff_right (privateTransportDiv_nonneg ε x y), ne_comm]
  exact (privateTransportDiv_eq_zero_iff hε hx hy).not
/-- Upper bound `privateTransportDiv ε x y ≤ binaryKLDiv x y` attained at `z = x`. -/
theorem privateTransportDiv_le_binaryKLDiv (ε : ℝ) {x y : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Ioo 0 1) : privateTransportDiv ε x y ≤ binaryKLDiv x y := by
  rw [privateTransportDiv_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((biInf_le (fun z ↦ ENNReal.ofReal (ε * |z - x|) + bernoulliKL z y)
      (show x ∈ Set.Icc (min x y) (max x y) from ⟨min_le_left x y, le_max_left x y⟩)).trans
      (by simp [bernoulliKL_of_mem_Ioo hx hy]))).trans_eq
    (ENNReal.toReal_ofReal (binaryKLDiv_nonneg hx hy))
/-- Upper bound `privateTransportDiv ε x y ≤ ε * |y - x|` attained at `z = y`. -/
theorem privateTransportDiv_le_mul_abs_sub {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc 0 1) : privateTransportDiv ε x y ≤ ε * |y - x| := by
  rw [privateTransportDiv_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (iInf_privateTransportObjective_le_mul_abs_sub ε x hy)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hε (abs_nonneg (y - x))))
/-- Vanishing at zero privacy parameter `privateTransportDiv 0 x y = 0` for `y ∈ Set.Icc 0 1`. -/
@[simp] theorem privateTransportDiv_zero_left (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    privateTransportDiv 0 x y = 0 :=
  le_antisymm (by simpa using privateTransportDiv_le_mul_abs_sub le_rfl x hy)
    (privateTransportDiv_nonneg 0 x y)
/-- Pointwise minimum bound `privateTransportDiv ε x y ≤ min (binaryKLDiv x y) (ε * |y - x|)`. -/
theorem privateTransportDiv_le_min {ε x y : ℝ} (hε : 0 ≤ ε) (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Ioo 0 1) : privateTransportDiv ε x y ≤ min (binaryKLDiv x y) (ε * |y - x|) :=
  le_min (privateTransportDiv_le_binaryKLDiv ε hx hy)
    (privateTransportDiv_le_mul_abs_sub hε x ⟨hy.1.le, hy.2.le⟩)
/-- Comparison bound `privateTransportDiv ε x y ≤ min (binaryKLDiv x y) (6 * ε * |y - x|)`. -/
theorem privateTransportDiv_le_min_six {ε x y : ℝ} (hε : 0 ≤ ε) (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Ioo 0 1) : privateTransportDiv ε x y ≤ min (binaryKLDiv x y) (6 * ε * |y - x|) :=
  (privateTransportDiv_le_min hε hx hy).trans
    (min_le_min_left _ (by linarith [mul_nonneg hε (abs_nonneg (y - x))]))

/-- Distribution-class private KL–TV transport divergence $\mathrm{d}_\epsilon^{\mathcal{M}}(P, P')$
for a class `𝓜` of finite-mean probability measures on `ℝ`, using normalized `tvDist P Q / 2`. -/
noncomputable def classTransportDiv (𝓜 : Set (Measure ℝ)) (ε : ℝ) (P P' : Measure ℝ) : ℝ :=
  (⨅ Q ∈ {R ∈ 𝓜 | (∫ x : ℝ, x ∂P) ≤ (∫ x : ℝ, x ∂R) ∧ (∫ x : ℝ, x ∂R) ≤ (∫ x : ℝ, x ∂P')},
    (ENNReal.ofReal (ε * (tvDist P Q / 2)) + klDiv Q P')).toReal
/-- Definitional unfolding of `classTransportDiv`. -/
theorem classTransportDiv_def (𝓜 : Set (Measure ℝ)) (ε : ℝ) (P P' : Measure ℝ) :
    classTransportDiv 𝓜 ε P P' =
      (⨅ Q ∈ {R ∈ 𝓜 | (∫ x : ℝ, x ∂P) ≤ (∫ x : ℝ, x ∂R) ∧ (∫ x : ℝ, x ∂R) ≤ (∫ x : ℝ, x ∂P')},
        (ENNReal.ofReal (ε * (tvDist P Q / 2)) + klDiv Q P')).toReal := rfl
/-- Infimal distribution-class private transport divergence
$\mathrm{d}_{\mathrm{inf}}(P, \mu^\star, \mathcal{M}, \epsilon) =
\inf_{P' \in \mathcal{M}} \{\mathrm{d}_\epsilon^{\mathcal{M}}(P, P') : \mu(P') > \mu^\star\}$. -/
noncomputable def classInfTransportDiv (P : Measure ℝ) (μStar : ℝ) (𝓜 : Set (Measure ℝ))
    (ε : ℝ) : ℝ :=
  sInf ((fun P' : Measure ℝ ↦ classTransportDiv 𝓜 ε P P') ''
    {P' ∈ 𝓜 | μStar < ∫ x : ℝ, x ∂P'})
/-- Definitional unfolding of `classInfTransportDiv`. -/
theorem classInfTransportDiv_def (P : Measure ℝ) (μStar : ℝ) (𝓜 : Set (Measure ℝ)) (ε : ℝ) :
    classInfTransportDiv P μStar 𝓜 ε =
      sInf ((fun P' : Measure ℝ ↦ classTransportDiv 𝓜 ε P P') ''
        {P' ∈ 𝓜 | μStar < ∫ x : ℝ, x ∂P'}) := rfl
/-- Nonnegativity of `classTransportDiv`. -/
theorem classTransportDiv_nonneg (𝓜 : Set (Measure ℝ)) (ε : ℝ) (P P' : Measure ℝ) :
    0 ≤ classTransportDiv 𝓜 ε P P' := ENNReal.toReal_nonneg

/-! ### 3. Privacy Thresholds, Closed-Form Solution, Asymptotics and MGF Tilt Bridge -/

/-- Lower privacy threshold $\mu' / (\mu' + (1 - \mu') e^\epsilon)$. -/
noncomputable def lowPrivacyThreshold (μ' ε : ℝ) : ℝ := μ' / (μ' + (1 - μ') * Real.exp ε)
/-- Definitional unfolding of `lowPrivacyThreshold`. -/
theorem lowPrivacyThreshold_def (μ' ε : ℝ) :
    lowPrivacyThreshold μ' ε = μ' / (μ' + (1 - μ') * Real.exp ε) := rfl
/-- Upper privacy threshold $\mu' e^\epsilon / (\mu' e^\epsilon + (1 - \mu'))$. -/
noncomputable def highPrivacyThreshold (μ' ε : ℝ) : ℝ :=
  (μ' * Real.exp ε) / (μ' * Real.exp ε + (1 - μ'))
/-- Definitional unfolding of `highPrivacyThreshold`. -/
theorem highPrivacyThreshold_def (μ' ε : ℝ) :
    highPrivacyThreshold μ' ε = (μ' * Real.exp ε) / (μ' * Real.exp ε + (1 - μ')) := rfl
/-- Strict positivity of `μ' + (1 - μ') * Real.exp ε` for all `μ' ∈ Set.Icc 0 1`. -/
theorem lowPrivacyDenom_pos {μ' : ℝ} (hμ' : μ' ∈ Set.Icc 0 1) (ε : ℝ) :
    0 < μ' + (1 - μ') * Real.exp ε := by
  rcases eq_or_lt_of_le hμ'.1 with rfl | hpos
  · simp [Real.exp_pos ε]
  · exact add_pos_of_pos_of_nonneg hpos (mul_nonneg (sub_nonneg.mpr hμ'.2) (Real.exp_pos ε).le)
/-- Strict positivity of `μ' * Real.exp ε + (1 - μ')` for all `μ' ∈ Set.Icc 0 1`. -/
theorem highPrivacyDenom_pos {μ' : ℝ} (hμ' : μ' ∈ Set.Icc 0 1) (ε : ℝ) :
    0 < μ' * Real.exp ε + (1 - μ') := by
  simpa [sub_sub_cancel, add_comm] using
    lowPrivacyDenom_pos ⟨sub_nonneg.mpr hμ'.2, sub_le_self 1 hμ'.1⟩ ε
/-- Left-zero evaluation `lowPrivacyThreshold 0 ε = 0`. -/
@[simp] theorem lowPrivacyThreshold_zero_left (ε : ℝ) : lowPrivacyThreshold 0 ε = 0 := by
  simp [lowPrivacyThreshold_def]
/-- Left-one evaluation `lowPrivacyThreshold 1 ε = 1`. -/
@[simp] theorem lowPrivacyThreshold_one_left (ε : ℝ) : lowPrivacyThreshold 1 ε = 1 := by
  simp [lowPrivacyThreshold_def]
/-- Left-zero evaluation `highPrivacyThreshold 0 ε = 0`. -/
@[simp] theorem highPrivacyThreshold_zero_left (ε : ℝ) : highPrivacyThreshold 0 ε = 0 := by
  simp [highPrivacyThreshold_def]
/-- Left-one evaluation `highPrivacyThreshold 1 ε = 1`. -/
@[simp] theorem highPrivacyThreshold_one_left (ε : ℝ) : highPrivacyThreshold 1 ε = 1 := by
  simp [highPrivacyThreshold_def, (Real.exp_pos ε).ne']
/-- Zero-privacy evaluation `lowPrivacyThreshold μ' 0 = μ'`. -/
@[simp] theorem lowPrivacyThreshold_zero (μ' : ℝ) : lowPrivacyThreshold μ' 0 = μ' := by
  simp [lowPrivacyThreshold_def]
/-- Zero-privacy evaluation `highPrivacyThreshold μ' 0 = μ'`. -/
@[simp] theorem highPrivacyThreshold_zero (μ' : ℝ) : highPrivacyThreshold μ' 0 = μ' := by
  simp [highPrivacyThreshold_def]
/-- Complementary formula `1 - lowPrivacyThreshold μ' ε` for `μ' ∈ Set.Icc 0 1`. -/
theorem one_sub_lowPrivacyThreshold {μ' : ℝ} (hμ' : μ' ∈ Set.Icc 0 1) (ε : ℝ) :
    1 - lowPrivacyThreshold μ' ε = (1 - μ') * Real.exp ε / (μ' + (1 - μ') * Real.exp ε) := by
  rw [lowPrivacyThreshold_def, one_sub_div (lowPrivacyDenom_pos hμ' ε).ne']; ring
/-- Complementary formula `1 - highPrivacyThreshold μ' ε` for `μ' ∈ Set.Icc 0 1`. -/
theorem one_sub_highPrivacyThreshold {μ' : ℝ} (hμ' : μ' ∈ Set.Icc 0 1) (ε : ℝ) :
    1 - highPrivacyThreshold μ' ε = (1 - μ') / (μ' * Real.exp ε + (1 - μ')) := by
  rw [highPrivacyThreshold_def, one_sub_div (highPrivacyDenom_pos hμ' ε).ne']; ring
/-- Complement duality `lowPrivacyThreshold (1 - μ') ε = 1 - highPrivacyThreshold μ' ε`. -/
theorem lowPrivacyThreshold_one_sub {μ' : ℝ} (hμ' : μ' ∈ Set.Icc 0 1) (ε : ℝ) :
    lowPrivacyThreshold (1 - μ') ε = 1 - highPrivacyThreshold μ' ε := by
  rw [lowPrivacyThreshold_def, one_sub_highPrivacyThreshold hμ' ε]; ring
/-- Complement duality `highPrivacyThreshold (1 - μ') ε = 1 - lowPrivacyThreshold μ' ε`. -/
theorem highPrivacyThreshold_one_sub {μ' : ℝ} (hμ' : μ' ∈ Set.Icc 0 1) (ε : ℝ) :
    highPrivacyThreshold (1 - μ') ε = 1 - lowPrivacyThreshold μ' ε := by
  rw [highPrivacyThreshold_def, one_sub_lowPrivacyThreshold hμ' ε]; ring
/-- Strict positivity `0 < lowPrivacyThreshold μ' ε` for `μ' ∈ Set.Ioo 0 1`. -/
theorem lowPrivacyThreshold_pos {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (ε : ℝ) :
    0 < lowPrivacyThreshold μ' ε :=
  div_pos hμ'.1 (lowPrivacyDenom_pos ⟨hμ'.1.le, hμ'.2.le⟩ ε)
/-- Upper bound `lowPrivacyThreshold μ' ε < 1` for `μ' ∈ Set.Ioo 0 1`. -/
theorem lowPrivacyThreshold_lt_one {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (ε : ℝ) :
    lowPrivacyThreshold μ' ε < 1 := by
  rw [← sub_pos, one_sub_lowPrivacyThreshold ⟨hμ'.1.le, hμ'.2.le⟩ ε]
  exact div_pos (mul_pos (sub_pos.mpr hμ'.2) (Real.exp_pos ε))
    (lowPrivacyDenom_pos ⟨hμ'.1.le, hμ'.2.le⟩ ε)
/-- Membership `lowPrivacyThreshold μ' ε ∈ Set.Ioo 0 1` for `μ' ∈ Set.Ioo 0 1`. -/
theorem lowPrivacyThreshold_mem_Ioo {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (ε : ℝ) :
    lowPrivacyThreshold μ' ε ∈ Set.Ioo 0 1 :=
  ⟨lowPrivacyThreshold_pos hμ' ε, lowPrivacyThreshold_lt_one hμ' ε⟩
/-- Inequality `lowPrivacyThreshold μ' ε ≤ μ'` for `μ' ∈ Set.Icc 0 1` and `0 ≤ ε`. -/
theorem lowPrivacyThreshold_le_self {μ' ε : ℝ} (hμ' : μ' ∈ Set.Icc 0 1) (hε : 0 ≤ ε) :
    lowPrivacyThreshold μ' ε ≤ μ' := by
  rw [lowPrivacyThreshold_def, div_le_iff₀ (lowPrivacyDenom_pos hμ' ε)]
  linarith [mul_nonneg (mul_nonneg hμ'.1 (sub_nonneg.mpr hμ'.2))
    (sub_nonneg.mpr (Real.one_le_exp hε))]
/-- Strict inequality `lowPrivacyThreshold μ' ε < μ'` for `μ' ∈ Set.Ioo 0 1` and `0 < ε`. -/
theorem lowPrivacyThreshold_lt_self {μ' ε : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (hε : 0 < ε) :
    lowPrivacyThreshold μ' ε < μ' := by
  rw [lowPrivacyThreshold_def, div_lt_iff₀ (lowPrivacyDenom_pos ⟨hμ'.1.le, hμ'.2.le⟩ ε)]
  linarith [mul_pos (mul_pos hμ'.1 (sub_pos.mpr hμ'.2))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))]
/-- Strict positivity `0 < highPrivacyThreshold μ' ε` for `μ' ∈ Set.Ioo 0 1`. -/
theorem highPrivacyThreshold_pos {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (ε : ℝ) :
    0 < highPrivacyThreshold μ' ε :=
  div_pos (mul_pos hμ'.1 (Real.exp_pos ε)) (highPrivacyDenom_pos ⟨hμ'.1.le, hμ'.2.le⟩ ε)
/-- Upper bound `highPrivacyThreshold μ' ε < 1` for `μ' ∈ Set.Ioo 0 1`. -/
theorem highPrivacyThreshold_lt_one {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (ε : ℝ) :
    highPrivacyThreshold μ' ε < 1 := by
  have h := lowPrivacyThreshold_pos ⟨sub_pos.mpr hμ'.2, sub_lt_self 1 hμ'.1⟩ ε
  rw [lowPrivacyThreshold_one_sub ⟨hμ'.1.le, hμ'.2.le⟩ ε] at h; linarith
/-- Membership `highPrivacyThreshold μ' ε ∈ Set.Ioo 0 1` for `μ' ∈ Set.Ioo 0 1`. -/
theorem highPrivacyThreshold_mem_Ioo {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (ε : ℝ) :
    highPrivacyThreshold μ' ε ∈ Set.Ioo 0 1 :=
  ⟨highPrivacyThreshold_pos hμ' ε, highPrivacyThreshold_lt_one hμ' ε⟩
/-- Inequality `μ' ≤ highPrivacyThreshold μ' ε` for `μ' ∈ Set.Icc 0 1` and `0 ≤ ε`. -/
theorem self_le_highPrivacyThreshold {μ' ε : ℝ} (hμ' : μ' ∈ Set.Icc 0 1) (hε : 0 ≤ ε) :
    μ' ≤ highPrivacyThreshold μ' ε := by
  have h := lowPrivacyThreshold_le_self ⟨sub_nonneg.mpr hμ'.2, sub_le_self 1 hμ'.1⟩ hε
  rw [lowPrivacyThreshold_one_sub hμ' ε] at h; linarith
/-- Strict inequality `μ' < highPrivacyThreshold μ' ε` for `μ' ∈ Set.Ioo 0 1` and `0 < ε`. -/
theorem self_lt_highPrivacyThreshold {μ' ε : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (hε : 0 < ε) :
    μ' < highPrivacyThreshold μ' ε := by
  have h := lowPrivacyThreshold_lt_self ⟨sub_pos.mpr hμ'.2, sub_lt_self 1 hμ'.1⟩ hε
  rw [lowPrivacyThreshold_one_sub ⟨hμ'.1.le, hμ'.2.le⟩ ε] at h; linarith
/-- Odds-ratio identity at `lowPrivacyThreshold μ' ε` for `μ' ∈ Set.Ioo 0 1`. -/
theorem lowPrivacyThreshold_odds_ratio {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (ε : ℝ) :
    lowPrivacyThreshold μ' ε * (1 - μ') / (μ' * (1 - lowPrivacyThreshold μ' ε)) =
      Real.exp (-ε) := by
  have hD := (lowPrivacyDenom_pos ⟨hμ'.1.le, hμ'.2.le⟩ ε).ne'
  have hμ0 := hμ'.1.ne'; have hμ1 := (sub_pos.mpr hμ'.2).ne'; have hexp := (Real.exp_pos ε).ne'
  rw [one_sub_lowPrivacyThreshold ⟨hμ'.1.le, hμ'.2.le⟩ ε, lowPrivacyThreshold_def, Real.exp_neg]
  field_simp
/-- Log-odds identity at `lowPrivacyThreshold μ' ε` for `μ' ∈ Set.Ioo 0 1`. -/
theorem log_lowPrivacyThreshold_ratio {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (ε : ℝ) :
    Real.log (lowPrivacyThreshold μ' ε * (1 - μ') / (μ' * (1 - lowPrivacyThreshold μ' ε))) =
      -ε := by rw [lowPrivacyThreshold_odds_ratio hμ' ε, Real.log_exp]
/-- Odds-ratio identity at `highPrivacyThreshold μ' ε` for `μ' ∈ Set.Ioo 0 1`. -/
theorem highPrivacyThreshold_odds_ratio {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (ε : ℝ) :
    highPrivacyThreshold μ' ε * (1 - μ') / (μ' * (1 - highPrivacyThreshold μ' ε)) =
      Real.exp ε := by
  have hD := (highPrivacyDenom_pos ⟨hμ'.1.le, hμ'.2.le⟩ ε).ne'
  have hμ0 := hμ'.1.ne'; have hμ1 := (sub_pos.mpr hμ'.2).ne'
  rw [one_sub_highPrivacyThreshold ⟨hμ'.1.le, hμ'.2.le⟩ ε, highPrivacyThreshold_def]; field_simp
/-- Log-odds identity at `highPrivacyThreshold μ' ε` for `μ' ∈ Set.Ioo 0 1`. -/
theorem log_highPrivacyThreshold_ratio {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (ε : ℝ) :
    Real.log (highPrivacyThreshold μ' ε * (1 - μ') / (μ' * (1 - highPrivacyThreshold μ' ε))) =
      ε := by rw [highPrivacyThreshold_odds_ratio hμ' ε, Real.log_exp]

/-- Evaluation of `binaryKLDiv (lowPrivacyThreshold μ' ε) μ' + ε * lowPrivacyThreshold μ' ε`. -/
theorem binaryKLDiv_lowPrivacyThreshold_add {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (ε : ℝ) :
    binaryKLDiv (lowPrivacyThreshold μ' ε) μ' + ε * lowPrivacyThreshold μ' ε =
      ε - Real.log (μ' + (1 - μ') * Real.exp ε) := by
  have hD : 0 < μ' + (1 - μ') * Real.exp ε := lowPrivacyDenom_pos ⟨hμ'.1.le, hμ'.2.le⟩ ε
  have hμ0 := hμ'.1.ne'; have hμ1 := (sub_pos.mpr hμ'.2).ne'
  rw [binaryKLDiv_def, show lowPrivacyThreshold μ' ε / μ' = (μ' + (1 - μ') * Real.exp ε)⁻¹ by
      rw [lowPrivacyThreshold_def]; field_simp,
    show (1 - lowPrivacyThreshold μ' ε) / (1 - μ') =
      Real.exp ε / (μ' + (1 - μ') * Real.exp ε) by
      rw [one_sub_lowPrivacyThreshold ⟨hμ'.1.le, hμ'.2.le⟩ ε]; field_simp,
    Real.log_inv, Real.log_div (Real.exp_pos ε).ne' hD.ne', Real.log_exp]; ring
/-- Negative log-MGF form of `binaryKLDiv (lowPrivacyThreshold μ' ε) μ' + ε * z₀`. -/
theorem binaryKLDiv_lowPrivacyThreshold_add_eq_neg_log {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1)
    (ε : ℝ) : binaryKLDiv (lowPrivacyThreshold μ' ε) μ' + ε * lowPrivacyThreshold μ' ε =
      -Real.log (μ' * Real.exp (-ε) + (1 - μ')) := by
  have h1 : μ' + (1 - μ') * Real.exp ε = Real.exp ε * (μ' * Real.exp (-ε) + (1 - μ')) := by
    rw [Real.exp_neg]; have hexp := (Real.exp_pos ε).ne'; field_simp
  have h2 : 0 < μ' * Real.exp (-ε) + (1 - μ') :=
    add_pos (mul_pos hμ'.1 (Real.exp_pos (-ε))) (sub_pos.mpr hμ'.2)
  rw [binaryKLDiv_lowPrivacyThreshold_add hμ' ε, h1,
    Real.log_mul (Real.exp_pos ε).ne' h2.ne', Real.log_exp]; ring
/-- Evaluation of `binaryKLDiv (highPrivacyThreshold μ' ε) μ' - ε * highPrivacyThreshold μ' ε`. -/
theorem binaryKLDiv_highPrivacyThreshold_sub {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1) (ε : ℝ) :
    binaryKLDiv (highPrivacyThreshold μ' ε) μ' - ε * highPrivacyThreshold μ' ε =
      -Real.log (μ' * Real.exp ε + (1 - μ')) := by
  have h := binaryKLDiv_lowPrivacyThreshold_add ⟨sub_pos.mpr hμ'.2, sub_lt_self 1 hμ'.1⟩ ε
  rw [lowPrivacyThreshold_one_sub ⟨hμ'.1.le, hμ'.2.le⟩ ε, binaryKLDiv_one_sub,
    show 1 - μ' + (1 - (1 - μ')) * Real.exp ε = μ' * Real.exp ε + (1 - μ') by ring] at h
  linarith
/-- Lower-threshold tilt decomposition of `binaryKLDiv z μ' + ε * z` for `μ' ∈ Set.Ioo 0 1`. -/
theorem binaryKLDiv_add_mul_eq_lowPrivacyThreshold (z : ℝ) {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1)
    (ε : ℝ) : binaryKLDiv z μ' + ε * z =
      binaryKLDiv z (lowPrivacyThreshold μ' ε) +
        (binaryKLDiv (lowPrivacyThreshold μ' ε) μ' + ε * lowPrivacyThreshold μ' ε) := by
  have hz₀ : lowPrivacyThreshold μ' ε ∈ Set.Ioo 0 1 := lowPrivacyThreshold_mem_Ioo hμ' ε
  have hD : 0 < μ' + (1 - μ') * Real.exp ε := lowPrivacyDenom_pos ⟨hμ'.1.le, hμ'.2.le⟩ ε
  rw [binaryKLDiv_eq_neg_binEntropy_sub z hμ'.1.ne' hμ'.2.ne,
    binaryKLDiv_eq_neg_binEntropy_sub z hz₀.1.ne' hz₀.2.ne,
    binaryKLDiv_lowPrivacyThreshold_add hμ' ε,
    show Real.log (lowPrivacyThreshold μ' ε) =
      Real.log μ' - Real.log (μ' + (1 - μ') * Real.exp ε) by
      rw [lowPrivacyThreshold_def, Real.log_div hμ'.1.ne' hD.ne'],
    show Real.log (1 - lowPrivacyThreshold μ' ε) =
      Real.log (1 - μ') + ε - Real.log (μ' + (1 - μ') * Real.exp ε) by
      rw [one_sub_lowPrivacyThreshold ⟨hμ'.1.le, hμ'.2.le⟩ ε,
        Real.log_div (mul_pos (sub_pos.mpr hμ'.2) (Real.exp_pos ε)).ne' hD.ne',
        Real.log_mul (sub_pos.mpr hμ'.2).ne' (Real.exp_pos ε).ne', Real.log_exp]]; ring
/-- Upper-threshold tilt decomposition of `binaryKLDiv z μ' - ε * z` for `μ' ∈ Set.Ioo 0 1`. -/
theorem binaryKLDiv_sub_mul_eq_highPrivacyThreshold (z : ℝ) {μ' : ℝ} (hμ' : μ' ∈ Set.Ioo 0 1)
    (ε : ℝ) : binaryKLDiv z μ' - ε * z =
      binaryKLDiv z (highPrivacyThreshold μ' ε) +
        (binaryKLDiv (highPrivacyThreshold μ' ε) μ' - ε * highPrivacyThreshold μ' ε) := by
  have h := binaryKLDiv_add_mul_eq_lowPrivacyThreshold (1 - z)
    ⟨sub_pos.mpr hμ'.2, sub_lt_self 1 hμ'.1⟩ ε
  rw [lowPrivacyThreshold_one_sub ⟨hμ'.1.le, hμ'.2.le⟩ ε, binaryKLDiv_one_sub,
    binaryKLDiv_one_sub, binaryKLDiv_one_sub] at h; linarith

/-- Convexity of `p ↦ binaryKLDiv p q` on `Set.Icc 0 1` for `q ∈ Set.Ioo 0 1`. -/
theorem convexOn_binaryKLDiv_left {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ConvexOn ℝ (Set.Icc 0 1) (fun p : ℝ ↦ binaryKLDiv p q) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩; dsimp only
  have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
  rw [binaryKLDiv_eq_add_mul_klFun (a • x + b • y) hq, binaryKLDiv_eq_add_mul_klFun x hq,
    binaryKLDiv_eq_add_mul_klFun y hq]; simp only [smul_eq_mul]
  have h1 : klFun ((a * x + b * y) / q) ≤ a * klFun (x / q) + b * klFun (y / q) := by
    rw [show (a * x + b * y) / q = a • (x / q) + b • (y / q) by simp only [smul_eq_mul]; ring]
    exact convexOn_klFun.2 (div_nonneg hx.1 hq.1.le) (div_nonneg hy.1 hq.1.le) ha hb hab
  have hlin : (1 - (a * x + b * y)) / (1 - q) =
      a • ((1 - x) / (1 - q)) + b • ((1 - y) / (1 - q)) := by
    simp only [smul_eq_mul]
    calc (1 - (a * x + b * y)) / (1 - q) = ((a + b) - (a * x + b * y)) / (1 - q) := by rw [hab]
      _ = a * ((1 - x) / (1 - q)) + b * ((1 - y) / (1 - q)) := by ring
  have h2 : klFun ((1 - (a * x + b * y)) / (1 - q)) ≤
      a * klFun ((1 - x) / (1 - q)) + b * klFun ((1 - y) / (1 - q)) := by
    rw [hlin]; exact convexOn_klFun.2 (div_nonneg (sub_nonneg.mpr hx.2) hq1.le)
      (div_nonneg (sub_nonneg.mpr hy.2) hq1.le) ha hb hab
  linarith [mul_le_mul_of_nonneg_left h1 hq.1.le, mul_le_mul_of_nonneg_left h2 hq1.le]
/-- Monotonicity of `p ↦ binaryKLDiv p q` on `Set.Icc q 1` for `q ∈ Set.Ioo 0 1`. -/
theorem monotoneOn_binaryKLDiv_left_Icc {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    MonotoneOn (fun p : ℝ ↦ binaryKLDiv p q) (Set.Icc q 1) := by
  intro u hu v hv huv; dsimp only
  by_cases hqv : v = q
  · rw [le_antisymm (huv.trans_eq hqv) hu.1, hqv]
  · have hqv_pos : 0 < v - q := sub_pos.mpr (lt_of_le_of_ne (hu.1.trans huv) (Ne.symm hqv))
    set a := (v - u) / (v - q); set b := (u - q) / (v - q)
    have hab : a + b = 1 := by simp only [a, b, ← add_div, sub_add_sub_cancel, div_self hqv_pos.ne']
    have hv01 : v ∈ Set.Icc 0 1 := ⟨(hq.1.le.trans hu.1).trans huv, hv.2⟩
    have hconv := (convexOn_binaryKLDiv_left hq).2 ⟨hq.1.le, hq.2.le⟩ hv01
      (div_nonneg (sub_nonneg.mpr huv) hqv_pos.le) (div_nonneg (sub_nonneg.mpr hu.1) hqv_pos.le) hab
    dsimp only at hconv
    have hcomb : a • q + b • v = u := by
      simp only [a, b, smul_eq_mul]; have := hqv_pos.ne'; field_simp; ring
    rw [hcomb, binaryKLDiv_self, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hconv
    exact hconv.trans (mul_le_of_le_one_left (binaryKLDiv_nonneg hv01 hq)
      (by linarith [div_nonneg (sub_nonneg.mpr huv) hqv_pos.le]))
/-- Antitonicity of `p ↦ binaryKLDiv p q` on `Set.Icc 0 q` for `q ∈ Set.Ioo 0 1`. -/
theorem antitoneOn_binaryKLDiv_left_Icc {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    AntitoneOn (fun p : ℝ ↦ binaryKLDiv p q) (Set.Icc 0 q) := fun v hv u hu hvu ↦ by
  simpa only [binaryKLDiv_one_sub] using
    monotoneOn_binaryKLDiv_left_Icc ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
      ⟨sub_le_sub_left hu.2 1, sub_le_self 1 hu.1⟩
      ⟨sub_le_sub_left hv.2 1, sub_le_self 1 hv.1⟩ (sub_le_sub_left hvu 1)

/-- Minimizer characterization on `[μ, μ']` for `0 ≤ μ ≤ μ'`, `μ' ∈ Set.Ioo 0 1`, and `0 ≤ ε`. -/
theorem isLeast_privateTransportObjective_of_le {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ)
    (hμ : μ ≤ μ') (hμ' : μ' ∈ Set.Ioo 0 1) :
    IsLeast ((fun z : ℝ ↦ ε * (z - μ) + binaryKLDiv z μ') '' Set.Icc μ μ')
      (ε * (max μ (lowPrivacyThreshold μ' ε) - μ) +
        binaryKLDiv (max μ (lowPrivacyThreshold μ' ε)) μ') := by
  set z₀ := lowPrivacyThreshold μ' ε; set zStar := max μ z₀
  have hz₀_mem : z₀ ∈ Set.Ioo 0 1 := lowPrivacyThreshold_mem_Ioo hμ' ε
  refine ⟨Set.mem_image_of_mem _
    ⟨le_max_left μ z₀, max_le hμ (lowPrivacyThreshold_le_self ⟨hμ'.1.le, hμ'.2.le⟩ hε)⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; dsimp only
  have hdecomp (w : ℝ) : ε * (w - μ) + binaryKLDiv w μ' =
      binaryKLDiv w z₀ + (binaryKLDiv z₀ μ' + ε * z₀ - ε * μ) := by
    linarith [binaryKLDiv_add_mul_eq_lowPrivacyThreshold w hμ' ε]
  rw [hdecomp zStar, hdecomp z]; gcongr
  by_cases hcase : z₀ ≤ μ
  · rw [show zStar = μ from max_eq_left hcase]
    exact monotoneOn_binaryKLDiv_left_Icc hz₀_mem ⟨hcase, hμ.trans hμ'.2.le⟩
      ⟨hcase.trans hz.1, hz.2.trans hμ'.2.le⟩ hz.1
  · rw [show zStar = z₀ from max_eq_right (le_of_not_ge hcase), binaryKLDiv_self]
    exact binaryKLDiv_nonneg ⟨hμ₀.trans hz.1, hz.2.trans hμ'.2.le⟩ hz₀_mem
/-- Closed-form solution of `privateTransportDiv ε μ μ'` for `0 ≤ μ ≤ μ'` and `μ' ∈ Set.Icc 0 1`. -/
theorem privateTransportDiv_eq_of_le {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ₀ : 0 ≤ μ) (hμ : μ ≤ μ')
    (hμ' : μ' ∈ Set.Icc 0 1) : privateTransportDiv ε μ μ' =
      if lowPrivacyThreshold μ' ε ≤ μ then binaryKLDiv μ μ'
      else binaryKLDiv (lowPrivacyThreshold μ' ε) μ' + ε * (lowPrivacyThreshold μ' ε - μ) := by
  by_cases hμ'0 : μ' = 0
  · subst hμ'0; obtain rfl : μ = 0 := le_antisymm hμ hμ₀; simp
  · by_cases hμ'1 : μ' = 1
    · subst hμ'1; rw [privateTransportDiv_one_right hε μ, abs_of_nonneg (sub_nonneg.mpr hμ),
        lowPrivacyThreshold_one_left]
      split_ifs with h1 <;> [obtain rfl : μ = 1 := le_antisymm hμ h1; skip] <;> simp
    · have hμ'_Ioo : μ' ∈ Set.Ioo 0 1 :=
        ⟨lt_of_le_of_ne hμ'.1 (Ne.symm hμ'0), lt_of_le_of_ne hμ'.2 hμ'1⟩
      rw [privateTransportDiv_of_le hε hμ₀ hμ hμ'_Ioo,
        (isLeast_privateTransportObjective_of_le hε hμ₀ hμ hμ'_Ioo).csInf_eq]
      split_ifs with h <;> [rw [max_eq_left h]; rw [max_eq_right (le_of_not_ge h)]] <;> ring

private lemma min_highPrivacyThreshold_one_sub {μ : ℝ} (hμ : μ ∈ Set.Icc 0 1) (ε u : ℝ) :
    min (highPrivacyThreshold (1 - μ) ε) (1 - u) = 1 - max u (lowPrivacyThreshold μ ε) := by
  rw [highPrivacyThreshold_one_sub hμ ε]
  rcases le_total u (lowPrivacyThreshold μ ε) with h | h <;>
    [rw [max_eq_right h, min_eq_left (sub_le_sub_left h 1)];
     rw [max_eq_left h, min_eq_right (sub_le_sub_left h 1)]]
/-- Minimizer characterization on `[μ', μ]` for `μ' ≤ μ ≤ 1`, `μ' ∈ Set.Ioo 0 1`, and `0 ≤ ε`. -/
theorem isLeast_privateTransportObjective_of_ge {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ : μ' ≤ μ)
    (hμ₁ : μ ≤ 1) (hμ' : μ' ∈ Set.Ioo 0 1) :
    IsLeast ((fun z : ℝ ↦ ε * (μ - z) + binaryKLDiv z μ') '' Set.Icc μ' μ)
      (ε * (μ - min (highPrivacyThreshold μ' ε) μ) +
        binaryKLDiv (min (highPrivacyThreshold μ' ε) μ) μ') := by
  have hle := isLeast_privateTransportObjective_of_le hε (sub_nonneg.mpr hμ₁)
    (sub_le_sub_left hμ 1) ⟨sub_pos.mpr hμ'.2, sub_lt_self 1 hμ'.1⟩
  have hsub := min_highPrivacyThreshold_one_sub
    ⟨sub_nonneg.mpr hμ'.2.le, sub_le_self 1 hμ'.1.le⟩ ε (1 - μ)
  simp only [sub_sub_cancel] at hsub
  refine ⟨Set.mem_image_of_mem _
    ⟨le_min (self_le_highPrivacyThreshold ⟨hμ'.1.le, hμ'.2.le⟩ hε) hμ, min_le_right _ μ⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h := hle.2 (Set.mem_image_of_mem _ ⟨sub_le_sub_left hz.2 1, sub_le_sub_left hz.1 1⟩)
  rw [show max (1 - μ) (lowPrivacyThreshold (1 - μ') ε) = 1 - min (highPrivacyThreshold μ' ε) μ by
    linarith, binaryKLDiv_one_sub, binaryKLDiv_one_sub] at h; linarith
/-- Closed-form solution of `privateTransportDiv ε μ μ'` for `μ' ≤ μ ≤ 1` and `μ' ∈ Set.Icc 0 1`. -/
theorem privateTransportDiv_eq_of_ge {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ : μ' ≤ μ) (hμ₁ : μ ≤ 1)
    (hμ' : μ' ∈ Set.Icc 0 1) : privateTransportDiv ε μ μ' =
      if μ ≤ highPrivacyThreshold μ' ε then binaryKLDiv μ μ'
      else binaryKLDiv (highPrivacyThreshold μ' ε) μ' + ε * (μ - highPrivacyThreshold μ' ε) := by
  rw [← privateTransportDiv_one_sub ε μ μ',
    privateTransportDiv_eq_of_le hε (sub_nonneg.mpr hμ₁) (sub_le_sub_left hμ 1)
      ⟨sub_nonneg.mpr hμ'.2, sub_le_self 1 hμ'.1⟩,
    lowPrivacyThreshold_one_sub hμ' ε, binaryKLDiv_one_sub, binaryKLDiv_one_sub]
  simp only [show (1 - highPrivacyThreshold μ' ε ≤ 1 - μ) ↔ (μ ≤ highPrivacyThreshold μ' ε) from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  rw [show 1 - highPrivacyThreshold μ' ε - (1 - μ) = μ - highPrivacyThreshold μ' ε by ring]
/-- Unified three-regime closed form of `privateTransportDiv ε μ μ'` across `[0, 1] × [0, 1]`. -/
theorem privateTransportDiv_eq_piecewise {ε μ μ' : ℝ} (hε : 0 ≤ ε) (hμ : μ ∈ Set.Icc 0 1)
    (hμ' : μ' ∈ Set.Icc 0 1) : privateTransportDiv ε μ μ' =
      if μ ≤ lowPrivacyThreshold μ' ε then
        binaryKLDiv (lowPrivacyThreshold μ' ε) μ' + ε * (lowPrivacyThreshold μ' ε - μ)
      else if highPrivacyThreshold μ' ε ≤ μ then
        binaryKLDiv (highPrivacyThreshold μ' ε) μ' + ε * (μ - highPrivacyThreshold μ' ε)
      else binaryKLDiv μ μ' := by
  have hz₀ : lowPrivacyThreshold μ' ε ≤ μ' := lowPrivacyThreshold_le_self hμ' hε
  have hz₁ : μ' ≤ highPrivacyThreshold μ' ε := self_le_highPrivacyThreshold hμ' hε
  rcases le_total μ μ' with hle | hge
  · rw [privateTransportDiv_eq_of_le hε hμ.1 hle hμ']
    split_ifs with h1 h2 h3 <;> try first | rfl | linarith
    · rw [le_antisymm h2 h1]; ring
    · rw [le_antisymm (hle.trans hz₁) h3]; ring
  · rw [privateTransportDiv_eq_of_ge hε hge hμ.2 hμ']
    split_ifs with h1 h2 h3 <;> try first | rfl | linarith
    · rw [le_antisymm (h2.trans hz₀) hge, le_antisymm hz₀ (hge.trans h2)]; ring
    · rw [le_antisymm h1 h3]; ring
/-- Log-odds characterization of the low-privacy regime for `μ, μ' ∈ Set.Ioo 0 1`. -/
theorem lowPrivacyThreshold_le_iff_log_le {ε μ μ' : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hμ' : μ' ∈ Set.Ioo 0 1) : lowPrivacyThreshold μ' ε ≤ μ ↔
      Real.log (μ' / μ) + Real.log ((1 - μ) / (1 - μ')) ≤ ε := by
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2; have h1μ' : 0 < 1 - μ' := sub_pos.mpr hμ'.2
  rw [lowPrivacyThreshold_def, div_le_iff₀ (lowPrivacyDenom_pos ⟨hμ'.1.le, hμ'.2.le⟩ ε),
    show (μ' ≤ μ * (μ' + (1 - μ') * Real.exp ε)) ↔
      (μ' * (1 - μ)) / (μ * (1 - μ')) ≤ Real.exp ε by
      rw [div_le_iff₀ (mul_pos hμ.1 h1μ')]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
    ← Real.log_le_iff_le_exp (div_pos (mul_pos hμ'.1 h1μ) (mul_pos hμ.1 h1μ')),
    ← div_mul_div_comm, Real.log_mul (div_pos hμ'.1 hμ.1).ne' (div_pos h1μ h1μ').ne']
/-- High-privacy asymptotic slope $\lim_{\epsilon \to 0^+} \mathrm{d}_\epsilon(\mu, \mu') / \epsilon
= \mu' - \mu$ for `0 ≤ μ ≤ μ' ≤ 1`. -/
theorem tendsto_privateTransportDiv_div_nhdsWithin_zero {μ μ' : ℝ} (hμ₀ : 0 ≤ μ) (hμ : μ ≤ μ')
    (hμ'₁ : μ' ≤ 1) : Tendsto (fun ε : ℝ ↦ privateTransportDiv ε μ μ' / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (μ' - μ)) := by
  have hμ'_Icc : μ' ∈ Set.Icc 0 1 := ⟨hμ₀.trans hμ, hμ'₁⟩
  by_cases h_eq : μ = μ'
  · subst h_eq; simp [privateTransportDiv_self hμ'_Icc]
  · have hlt : μ < μ' := lt_of_le_of_ne hμ h_eq
    by_cases hμ'1 : μ' = 1
    · subst hμ'1; refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [privateTransportDiv_one_right hε.le μ, abs_of_nonneg (sub_nonneg.mpr hμ),
        mul_div_cancel_left₀ (1 - μ) hε.ne']
    · have hμ'_Ioo : μ' ∈ Set.Ioo 0 1 := ⟨hμ₀.trans_lt hlt, lt_of_le_of_ne hμ'₁ hμ'1⟩
      have hcont : Continuous (fun ε : ℝ ↦ lowPrivacyThreshold μ' ε) := by
        rw [funext (lowPrivacyThreshold_def μ')]
        exact continuous_const.div (continuous_const.add (continuous_const.mul Real.continuous_exp))
          fun ε ↦ (lowPrivacyDenom_pos hμ'_Icc ε).ne'
      have h_nhds := (hcont.tendsto 0).eventually (eventually_gt_nhds (by simpa using hlt))
      have h_ev : (fun ε : ℝ ↦ privateTransportDiv ε μ μ' / ε) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun ε : ℝ ↦ (1 - μ) - Real.log (μ' + (1 - μ') * Real.exp ε) / ε := by
        filter_upwards [self_mem_nhdsWithin,
          eventually_nhdsWithin_of_eventually_nhds h_nhds] with ε (hε : 0 < ε) hlt_ε
        rw [privateTransportDiv_eq_of_le hε.le hμ₀ hμ hμ'_Icc]
        split_ifs with hle_ε
        · exact False.elim ((not_le.mpr hlt_ε) hle_ε)
        · rw [show binaryKLDiv (lowPrivacyThreshold μ' ε) μ' +
            ε * (lowPrivacyThreshold μ' ε - μ) =
            ε * (1 - μ) - Real.log (μ' + (1 - μ') * Real.exp ε) by
              linarith [binaryKLDiv_lowPrivacyThreshold_add hμ'_Ioo ε],
            sub_div, mul_div_cancel_left₀ (1 - μ) hε.ne']
      have h1 : HasDerivAt (fun ε : ℝ ↦ μ' + (1 - μ') * Real.exp ε) (1 - μ') 0 := by
        simpa using ((Real.hasDerivAt_exp 0).const_mul (1 - μ')).const_add μ'
      have h_deriv := h1.log (lowPrivacyDenom_pos hμ'_Icc 0).ne'
      have h_log_div : Tendsto (fun ε : ℝ ↦ Real.log (μ' + (1 - μ') * Real.exp ε) / ε)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 - μ')) := by
        simpa [smul_eq_mul, inv_mul_eq_div] using h_deriv.tendsto_slope_zero_right
      rw [show μ' - μ = (1 - μ) - (1 - μ') by ring]
      exact (tendsto_const_nhds.sub h_log_div).congr' h_ev.symm
/-- Increment identity for the Bernoulli log-MGF along `highPrivacyThreshold`. -/
theorem log_mgf_sub_eq_highPrivacyThreshold {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (t₁ t₂ : ℝ) :
    Real.log (1 - μ + μ * Real.exp t₂) - Real.log (1 - μ + μ * Real.exp t₁) =
      (t₂ - t₁) * highPrivacyThreshold μ t₁ +
        binaryKLDiv (highPrivacyThreshold μ t₁) (highPrivacyThreshold μ t₂) := by
  have h1 := binaryKLDiv_sub_mul_eq_highPrivacyThreshold (highPrivacyThreshold μ t₁) hμ t₂
  have h2 := binaryKLDiv_highPrivacyThreshold_sub hμ t₁
  have h3 := binaryKLDiv_highPrivacyThreshold_sub hμ t₂
  rw [add_comm (1 - μ) (μ * Real.exp t₂), add_comm (1 - μ) (μ * Real.exp t₁)]; linarith
/-- Increment identity for the cumulant-generating function of `Ber((1 : ℝ), 0, p)`. -/
theorem cgf_bernoulliMeasure_sub_eq_highPrivacyThreshold {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo 0 1) (t₁ t₂ : ℝ) :
    cgf id Ber((1 : ℝ), 0, p) t₂ - cgf id Ber((1 : ℝ), 0, p) t₁ =
      (t₂ - t₁) * highPrivacyThreshold (p : ℝ) t₁ +
        binaryKLDiv (highPrivacyThreshold (p : ℝ) t₁) (highPrivacyThreshold (p : ℝ) t₂) := by
  rw [TauCeti.Probability.cgf_id_bernoulliMeasure, TauCeti.Probability.cgf_id_bernoulliMeasure]
  exact log_mgf_sub_eq_highPrivacyThreshold hp t₁ t₂
/-- Inversion of `highPrivacyThreshold` at the log-odds parameter for `z, μ ∈ Set.Ioo 0 1`. -/
theorem highPrivacyThreshold_log_odds {z μ : ℝ} (hz : z ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) :
    highPrivacyThreshold μ (Real.log (z * (1 - μ) / (μ * (1 - z)))) = z := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2; have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
  rw [highPrivacyThreshold_def, Real.exp_log (div_pos (mul_pos hz.1 h1μ) (mul_pos hμ.1 h1z))]
  have hμ0 := hμ.1.ne'; have h1z0 := h1z.ne'; have h1μ0 := h1μ.ne'; field_simp; ring
/-- Optimal Legendre / MGF tilt identity for upper-tail concentration (`u ∈ Set.Icc μ 1`). -/
theorem mgf_tilt_eq_privateTransportDiv_of_ge {ε μ u : ℝ} (hε : 0 ≤ ε) (hμ : μ ∈ Set.Ioo 0 1)
    (hu : u ∈ Set.Icc μ 1) :
    let zStar := min (highPrivacyThreshold μ ε) u
    let tStar := Real.log (zStar * (1 - μ) / (μ * (1 - zStar)))
    zStar ∈ Set.Ico μ 1 ∧ tStar ∈ Set.Icc 0 ε ∧
      tStar * u - Real.log (1 - μ + μ * Real.exp tStar) = privateTransportDiv ε u μ := by
  intro zStar tStar
  have hIcc : μ ∈ Set.Icc 0 1 := ⟨hμ.1.le, hμ.2.le⟩
  have hz₁_mem : highPrivacyThreshold μ ε ∈ Set.Ioo 0 1 := highPrivacyThreshold_mem_Ioo hμ ε
  have hzStar_ge : μ ≤ zStar := le_min (self_le_highPrivacyThreshold hIcc hε) hu.1
  have hzStar_lt : zStar < 1 := (min_le_left _ u).trans_lt hz₁_mem.2
  have hzStar_Ioo : zStar ∈ Set.Ioo 0 1 := ⟨hμ.1.trans_le hzStar_ge, hzStar_lt⟩
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2; have h1zStar : 0 < 1 - zStar := sub_pos.mpr hzStar_lt
  have h1z₁ : 0 < 1 - highPrivacyThreshold μ ε := sub_pos.mpr hz₁_mem.2
  have htStar_nn : 0 ≤ tStar := Real.log_nonneg
    ((one_le_div (mul_pos hμ.1 h1zStar)).mpr (by linarith [sub_nonneg.mpr hzStar_ge]))
  have htStar_le : tStar ≤ ε := by
    rw [← log_highPrivacyThreshold_ratio hμ ε]
    refine Real.log_le_log (div_pos (mul_pos hzStar_Ioo.1 h1μ) (mul_pos hμ.1 h1zStar)) ?_
    rw [div_le_div_iff₀ (mul_pos hμ.1 h1zStar) (mul_pos hμ.1 h1z₁)]
    linarith [mul_nonneg (mul_nonneg hμ.1.le h1μ.le)
      (sub_nonneg.mpr (min_le_left (highPrivacyThreshold μ ε) u))]
  refine ⟨⟨hzStar_ge, hzStar_lt⟩, ⟨htStar_nn, htStar_le⟩, ?_⟩
  have h_sub := binaryKLDiv_highPrivacyThreshold_sub hμ tStar
  rw [highPrivacyThreshold_log_odds hzStar_Ioo hμ, add_comm (μ * Real.exp tStar) (1 - μ)] at h_sub
  rw [show tStar * u - Real.log (1 - μ + μ * Real.exp tStar) =
    binaryKLDiv zStar μ + tStar * (u - zStar) by linarith,
    privateTransportDiv_eq_of_ge hε hu.1 hu.2 hIcc]
  split_ifs with hcase
  · rw [show zStar = u from min_eq_right hcase, sub_self, mul_zero, add_zero]
  · have h_eq : zStar = highPrivacyThreshold μ ε := min_eq_left (le_of_not_ge hcase)
    rw [h_eq, show tStar = ε by dsimp [tStar]; rw [h_eq, log_highPrivacyThreshold_ratio hμ ε]]
private lemma neg_mgf_tilt_eq_one_sub {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (u t : ℝ) :
    -t * u - Real.log (1 - μ + μ * Real.exp (-t)) =
      t * (1 - u) - Real.log (1 - (1 - μ) + (1 - μ) * Real.exp t) := by
  have hprod : 1 - μ + μ * Real.exp (-t) =
      Real.exp (-t) * (1 - (1 - μ) + (1 - μ) * Real.exp t) := by
    rw [Real.exp_neg]; have hexp := (Real.exp_pos t).ne'; field_simp; ring
  have hpos : 0 < 1 - (1 - μ) + (1 - μ) * Real.exp t := by
    linarith [mul_pos (sub_pos.mpr hμ.2) (Real.exp_pos t), hμ.1]
  rw [hprod, Real.log_mul (Real.exp_pos (-t)).ne' hpos.ne', Real.log_exp]; ring
/-- Optimal Legendre / MGF tilt identity for lower-tail concentration (`u ∈ Set.Icc 0 μ`). -/
theorem mgf_tilt_eq_privateTransportDiv_of_le {ε μ u : ℝ} (hε : 0 ≤ ε) (hμ : μ ∈ Set.Ioo 0 1)
    (hu : u ∈ Set.Icc 0 μ) :
    let zStar := max u (lowPrivacyThreshold μ ε)
    let tStar := Real.log (μ * (1 - zStar) / (zStar * (1 - μ)))
    zStar ∈ Set.Ioc 0 μ ∧ tStar ∈ Set.Icc 0 ε ∧
      -tStar * u - Real.log (1 - μ + μ * Real.exp (-tStar)) = privateTransportDiv ε u μ := by
  intro zStar tStar
  obtain ⟨hz_dual, ht_dual, h_opt⟩ := mgf_tilt_eq_privateTransportDiv_of_ge hε
    ⟨sub_pos.mpr hμ.2, sub_lt_self 1 hμ.1⟩ ⟨sub_le_sub_left hu.2 1, sub_le_self 1 hu.1⟩
  have hz_eq := min_highPrivacyThreshold_one_sub ⟨hμ.1.le, hμ.2.le⟩ ε u
  have ht_eq : Real.log (min (highPrivacyThreshold (1 - μ) ε) (1 - u) * (1 - (1 - μ)) /
      ((1 - μ) * (1 - min (highPrivacyThreshold (1 - μ) ε) (1 - u)))) = tStar := by
    rw [hz_eq]; dsimp [tStar]; congr 1; ring
  rw [hz_eq] at hz_dual; rw [ht_eq] at ht_dual; rw [ht_eq, privateTransportDiv_one_sub] at h_opt
  exact ⟨⟨by linarith [hz_dual.2], by linarith [hz_dual.1]⟩, ht_dual,
    (neg_mgf_tilt_eq_one_sub hμ u tStar).trans h_opt⟩
/-- Suboptimal Legendre / MGF tilt lower bound for upper-tail concentration (`t ∈ [0, t*]`). -/
theorem privateTransportDiv_sub_le_mgf_tilt_of_ge {ε μ u t : ℝ} (hε : 0 ≤ ε)
    (hμ : μ ∈ Set.Ioo 0 1) (hu : u ∈ Set.Icc μ 1) (ht0 : 0 ≤ t)
    (ht : t ≤ Real.log (min (highPrivacyThreshold μ ε) u * (1 - μ) /
      (μ * (1 - min (highPrivacyThreshold μ ε) u)))) :
    privateTransportDiv ε u μ - (u - μ) * (ε - t) ≤
      t * u - Real.log (1 - μ + μ * Real.exp t) := by
  set zStar := min (highPrivacyThreshold μ ε) u
  set tStar := Real.log (zStar * (1 - μ) / (μ * (1 - zStar)))
  obtain ⟨_, ⟨_, htStar_le⟩, h_opt⟩ := mgf_tilt_eq_privateTransportDiv_of_ge hε hμ hu
  have hkl_nn := binaryKLDiv_nonneg
    ⟨(highPrivacyThreshold_pos hμ t).le, (highPrivacyThreshold_lt_one hμ t).le⟩
    (highPrivacyThreshold_mem_Ioo hμ tStar)
  have h_log_ge : (tStar - t) * μ ≤
      Real.log (1 - μ + μ * Real.exp tStar) - Real.log (1 - μ + μ * Real.exp t) := by
    rw [log_mgf_sub_eq_highPrivacyThreshold hμ t tStar]
    linarith [mul_le_mul_of_nonneg_left
      (self_le_highPrivacyThreshold ⟨hμ.1.le, hμ.2.le⟩ ht0) (sub_nonneg.mpr ht)]
  have h_step : (tStar - t) * (u - μ) ≤ (u - μ) * (ε - t) := by
    rw [mul_comm (tStar - t) (u - μ)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right htStar_le t) (sub_nonneg.mpr hu.1)
  linarith
/-- Suboptimal Legendre / MGF tilt lower bound for lower-tail concentration (`u ∈ Set.Icc 0 μ`). -/
theorem privateTransportDiv_sub_le_mgf_tilt_of_le {ε μ u t : ℝ} (hε : 0 ≤ ε)
    (hμ : μ ∈ Set.Ioo 0 1) (hu : u ∈ Set.Icc 0 μ) (ht0 : 0 ≤ t)
    (ht : t ≤ Real.log (μ * (1 - max u (lowPrivacyThreshold μ ε)) /
      (max u (lowPrivacyThreshold μ ε) * (1 - μ)))) :
    privateTransportDiv ε u μ - (μ - u) * (ε - t) ≤
      -t * u - Real.log (1 - μ + μ * Real.exp (-t)) := by
  have ht_dual : t ≤ Real.log (min (highPrivacyThreshold (1 - μ) ε) (1 - u) * (1 - (1 - μ)) /
      ((1 - μ) * (1 - min (highPrivacyThreshold (1 - μ) ε) (1 - u)))) := by
    rw [min_highPrivacyThreshold_one_sub ⟨hμ.1.le, hμ.2.le⟩ ε u]; convert ht using 2; ring
  have h_ge := privateTransportDiv_sub_le_mgf_tilt_of_ge hε
    ⟨sub_pos.mpr hμ.2, sub_lt_self 1 hμ.1⟩ ⟨sub_le_sub_left hu.2 1, sub_le_self 1 hu.1⟩ ht0 ht_dual
  rw [privateTransportDiv_one_sub, show (1 - u) - (1 - μ) = μ - u by ring] at h_ge
  rwa [neg_mgf_tilt_eq_one_sub hμ u t]

/-! ### 6. Unit-Interval Clipping -/

/-- Projection $[x]_0^1 = \max(0, \min(x, 1))$ of a real estimate onto $[0, 1]$. -/
def unitClip (x : ℝ) : ℝ := max 0 (min x 1)
/-- Definitional unfolding of `unitClip`. -/
theorem unitClip_def (x : ℝ) : unitClip x = max 0 (min x 1) := rfl
/-- Nonnegativity `0 ≤ unitClip x`. -/
theorem unitClip_nonneg (x : ℝ) : 0 ≤ unitClip x := le_max_left 0 (min x 1)
/-- Upper bound `unitClip x ≤ 1`. -/
theorem unitClip_le_one (x : ℝ) : unitClip x ≤ 1 := max_le zero_le_one (min_le_right x 1)
/-- Membership `unitClip x ∈ Set.Icc 0 1` for all `x : ℝ`. -/
theorem unitClip_mem_Icc (x : ℝ) : unitClip x ∈ Set.Icc 0 1 :=
  ⟨unitClip_nonneg x, unitClip_le_one x⟩
/-- Identity `unitClip x = x` for `x ∈ Set.Icc 0 1`. -/
@[simp] theorem unitClip_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) : unitClip x = x := by
  rw [unitClip_def, min_eq_left hx.2, max_eq_right hx.1]
/-- Evaluation below `0`: `unitClip x = 0` for `x ≤ 0`. -/
theorem unitClip_of_nonpos {x : ℝ} (hx : x ≤ 0) : unitClip x = 0 := by
  rw [unitClip_def, min_eq_left (hx.trans zero_le_one), max_eq_left hx]
/-- Evaluation above `1`: `unitClip x = 1` for `1 ≤ x`. -/
theorem unitClip_of_one_le {x : ℝ} (hx : 1 ≤ x) : unitClip x = 1 := by
  rw [unitClip_def, min_eq_right hx, max_eq_right zero_le_one]
/-- Complement equivariance `unitClip (1 - x) = 1 - unitClip x`. -/
@[simp] theorem unitClip_one_sub (x : ℝ) : unitClip (1 - x) = 1 - unitClip x := by
  rcases le_total x 0 with hx0 | hx0
  · rw [unitClip_of_nonpos hx0, unitClip_of_one_le (by linarith)]; ring
  · rcases le_total x 1 with hx1 | hx1
    · rw [unitClip_of_mem_Icc ⟨hx0, hx1⟩,
        unitClip_of_mem_Icc ⟨sub_nonneg.mpr hx1, sub_le_self 1 hx0⟩]
    · rw [unitClip_of_one_le hx1, unitClip_of_nonpos (by linarith)]; ring
/-- Monotonicity of `unitClip` on `ℝ`. -/
theorem monotone_unitClip : Monotone unitClip :=
  fun _ _ h ↦ max_le_max_left 0 (min_le_min_right 1 h)
/-- Continuity of `unitClip` on `ℝ`. -/
theorem continuous_unitClip : Continuous unitClip :=
  continuous_const.max (continuous_id.min continuous_const)
/-- Borel measurability of `unitClip` on `ℝ`. -/
theorem measurable_unitClip : Measurable unitClip := continuous_unitClip.measurable
/-- If `c ≤ 1` and `unitClip x < c`, then `x < c`. -/
theorem lt_of_unitClip_lt {x c : ℝ} (hc : c ≤ 1) (h : unitClip x < c) : x < c := by
  rw [unitClip_def, max_lt_iff, min_lt_iff] at h; exact h.2.resolve_right hc.not_gt
/-- If `0 < c` and `c ≤ unitClip x`, then `c ≤ x`. -/
theorem le_of_le_unitClip {x c : ℝ} (hc : 0 < c) (h : c ≤ unitClip x) : c ≤ x := by
  rw [unitClip_def, le_max_iff] at h; exact (le_min_iff.mp (h.resolve_left hc.not_ge)).1
/-- Equivalence `unitClip x < c ↔ x < c` for `c ∈ Set.Ioc 0 1`. -/
theorem unitClip_lt_iff {x c : ℝ} (hc : c ∈ Set.Ioc 0 1) : unitClip x < c ↔ x < c :=
  ⟨lt_of_unitClip_lt hc.2, fun h ↦ max_lt hc.1 ((min_le_left x 1).trans_lt h)⟩
/-- Equivalence `c ≤ unitClip x ↔ c ≤ x` for `c ∈ Set.Ioc 0 1`. -/
theorem le_unitClip_iff {x c : ℝ} (hc : c ∈ Set.Ioc 0 1) : c ≤ unitClip x ↔ c ≤ x :=
  ⟨le_of_le_unitClip hc.1, fun h ↦ le_max_of_le_right (le_min h hc.2)⟩
/-- Equivalence `unitClip x ≤ c ↔ x ≤ c` for `c ∈ Set.Ico 0 1`. -/
theorem unitClip_le_iff {x c : ℝ} (hc : c ∈ Set.Ico 0 1) : unitClip x ≤ c ↔ x ≤ c := by
  rw [unitClip_def, max_le_iff, min_le_iff]
  exact ⟨fun h ↦ h.2.resolve_right hc.2.not_ge, fun h ↦ ⟨hc.1, Or.inl h⟩⟩
/-- Equivalence `c < unitClip x ↔ c < x` for `c ∈ Set.Ico 0 1`. -/
theorem lt_unitClip_iff {x c : ℝ} (hc : c ∈ Set.Ico 0 1) : c < unitClip x ↔ c < x := by
  rw [← not_le, ← not_le, unitClip_le_iff hc]

end Papers.arxiv_2505_05613
