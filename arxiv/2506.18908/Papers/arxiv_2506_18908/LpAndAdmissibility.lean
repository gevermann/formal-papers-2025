module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, "Proof of admissible weights",
   arXiv:2506.18908 (v1), https://arxiv.org/abs/2506.18908. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18908.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Counting-Measure $\ell^q$ Norm and $(p, r)$-Admissible Weights (`arXiv:2506.18908v1`)

Basic API, symmetry reductions, Banach-space `lp` bridges, and row/column $\ell^{p'}$ extraction
theorems (including tail `Memℓp` extraction `IsAdmissibleWeightWitness.memℓp_tail_row` and
`IsAdmissibleWeightWitness.memℓp_tail_col`) for the counting-measure $\ell^q$ norm `ellpNorm` and
$(p, r)$-admissible weights `IsAdmissibleWeight` in Section 3 (`\label{w1}`–`\label{w end}`) of
Hao Yu's *"Proof of admissible weights"* (`arXiv:2506.18908v1`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2506_18908

/-! ### Counting-Measure $\ell^q$ Norm API -/

section EllpNormAPI

private lemma aestronglyMeasurable_top {X : Type*} (f : X → ℝ) :
    @AEStronglyMeasurable X ℝ _ ⊤ ⊤ f (@Measure.count X ⊤) := by
  let _ : MeasurableSpace X := ⊤
  have : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  exact Measurable.of_discrete.aestronglyMeasurable

/-- Evaluation of `ellpNorm` at $q = 0$. -/
@[scoped simp, scoped grind =] lemma ellpNorm_zero {X : Type*} (f : X → ℝ) :
    ellpNorm 0 f = 0 := by
  let _ : MeasurableSpace X := ⊤
  exact eLpNorm_exponent_zero (aestronglyMeasurable_top f)

/-- Evaluation of `ellpNorm` at $q = \infty$. -/
@[scoped simp, scoped grind =] lemma ellpNorm_infty {X : Type*} (f : X → ℝ) :
    ellpNorm ∞ f = ⨆ x : X, ‖f x‖ₑ := by
  let _ : MeasurableSpace X := ⊤
  have : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  exact (eLpNorm_exponent_top (aestronglyMeasurable_top f)).trans (eLpNormEssSup_count f)

/-- Evaluation of `ellpNorm` for $0 < q < \infty$. -/
lemma ellpNorm_of_ne_zero_of_ne_top {X : Type*} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    (f : X → ℝ) : ellpNorm q f = (∑' x : X, ‖f x‖ₑ ^ q.toReal) ^ (1 / q.toReal) := by
  let _ : MeasurableSpace X := ⊤
  have : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop (aestronglyMeasurable_top f)).trans
    (by rw [lintegral_count])

/-- Power identity $\lVert f \rVert_q^q = \sum_{x \in X} |f(x)|^q$ in $\mathbb{R}_{\ge 0}^\infty$
for $0 < q < \infty$. -/
theorem ellpNorm_rpow_eq_tsum {X : Type*} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (f : X → ℝ) :
    ellpNorm q f ^ q.toReal = ∑' x : X, ‖f x‖ₑ ^ q.toReal := by
  have hpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  rw [ellpNorm_of_ne_zero_of_ne_top hq0 hqtop, ← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne',
    ENNReal.rpow_one]

/-- Pointwise dominance $|f(x)| \le |g(x)|$ implies $\lVert f \rVert_q \le \lVert g \rVert_q$. -/
theorem ellpNorm_mono {X : Type*} {q : ℝ≥0∞} {f g : X → ℝ} (hfg : ∀ x : X, |f x| ≤ |g x|) :
    ellpNorm q f ≤ ellpNorm q g := by
  let _ : MeasurableSpace X := ⊤
  refine eLpNorm_mono_eNorm (aestronglyMeasurable_top f) fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hfg x)

/-- The counting-measure $\ell^q$ norm of the zero function vanishes for all $q \in [0, \infty]$. -/
lemma ellpNorm_zero_fun {X : Type*} (q : ℝ≥0∞) :
    ellpNorm q (fun _ : X ↦ (0 : ℝ)) = 0 := by
  let _ : MeasurableSpace X := ⊤
  exact eLpNorm_fun_zero

/-- For $1 \le q$, `ellpNorm q f < ∞` holds if and only if `Memℓp f q`. -/
theorem ellpNorm_lt_top_iff {X : Type*} {q : ℝ≥0∞} (hq : 1 ≤ q) (f : X → ℝ) :
    ellpNorm q f < ∞ ↔ Memℓp f q := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [ellpNorm_infty, memℓp_infty_iff]
    refine ⟨fun hlt ↦ ⟨(⨆ x : X, ‖f x‖ₑ).toReal, ?_⟩, fun ⟨M, hM⟩ ↦ ?_⟩
    · rintro _ ⟨x, rfl⟩
      have hle : ‖f x‖ₑ ≤ ⨆ y : X, ‖f y‖ₑ := le_iSup (fun y : X ↦ ‖f y‖ₑ) x
      rw [Real.eNorm_eq_ofReal_abs] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hle
    · have hi : (⨆ x : X, ‖f x‖ₑ) ≤ ENNReal.ofReal (max M 0) := iSup_le fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((hM ⟨x, rfl⟩).trans (le_max_left _ _))
      exact hi.trans_lt ENNReal.ofReal_lt_top
  · have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [ellpNorm_of_ne_zero_of_ne_top hq0 hqtop, memℓp_gen_iff hqpos,
      ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hqpos), lt_top_iff_ne_top]
    let g : X → ℝ≥0 := fun x ↦ ⟨‖f x‖ ^ q.toReal, Real.rpow_nonneg (norm_nonneg _) _⟩
    have heq : (fun x : X ↦ ‖f x‖ₑ ^ q.toReal) = fun x : X ↦ (g x : ℝ≥0∞) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqpos.le,
        ENNReal.ofReal, Real.toNNReal_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      rfl
    rw [heq, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]; rfl

/-- Bridge between `ellpNorm q f` and the Mathlib Banach space norm on `lp` for $1 \le q$. -/
theorem ellpNorm_eq_ofReal_norm_lp {X : Type*} {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → ℝ}
    (hf : Memℓp f q) : ellpNorm q f = ENNReal.ofReal ‖(⟨f, hf⟩ : lp (fun _ : X ↦ ℝ) q)‖ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  let x₀ : lp (fun _ : X ↦ ℝ) q := ⟨f, hf⟩
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [ellpNorm_infty]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm ENNReal.top_ne_zero x₀ x)
    · refine ENNReal.ofReal_le_of_le_toReal ?_
      have hne_top : (⨆ x : X, ‖f x‖ₑ) ≠ ⊤ := by
        simpa [ellpNorm_infty] using ((ellpNorm_lt_top_iff le_top f).mpr hf).ne
      refine lp.norm_le_of_forall_le ENNReal.toReal_nonneg fun x ↦ ?_
      have hle : ‖f x‖ₑ ≤ ⨆ y : X, ‖f y‖ₑ := le_iSup (fun y : X ↦ ‖f y‖ₑ) x
      rw [Real.eNorm_eq_ofReal_abs] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle
  · have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    have hnorm : ‖x₀‖ = (∑' x : X, ‖f x‖ ^ q.toReal) ^ (1 / q.toReal) :=
      lp.norm_eq_tsum_rpow hqpos x₀
    rw [ellpNorm_of_ne_zero_of_ne_top hq0 hqtop, hnorm]
    have hsum : Summable (fun x : X ↦ ‖f x‖ ^ q.toReal) := hf.summable hqpos
    have htsum_nn : 0 ≤ ∑' x : X, ‖f x‖ ^ q.toReal :=
      tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [← ENNReal.ofReal_rpow_of_nonneg htsum_nn (one_div_pos.mpr hqpos).le]
    congr 1
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum]
    refine tsum_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqpos.le]

/-- Real-valued norm bridge `(ellpNorm q f).toReal = ‖(⟨f, hf⟩ : lp (fun _ : X ↦ ℝ) q)‖`
for $1 \le q$. -/
theorem toReal_ellpNorm_eq_norm_lp {X : Type*} {q : ℝ≥0∞} (hq : 1 ≤ q) {f : X → ℝ}
    (hf : Memℓp f q) : (ellpNorm q f).toReal = ‖(⟨f, hf⟩ : lp (fun _ : X ↦ ℝ) q)‖ := by
  rw [ellpNorm_eq_ofReal_norm_lp hq hf, ENNReal.toReal_ofReal (lp.norm_nonneg' _)]

/-- Indicator bound $\lVert \chi_S \rVert_q \le |S|^{1/q}$ for any finite set $S$ and $1 \le q$. -/
theorem ellpNorm_indicator_const_one_le {X : Type*} {q : ℝ≥0∞} (hq : 1 ≤ q) {S : Set X}
    (hS : S.Finite) :
    ellpNorm q (S.indicator fun _ ↦ (1 : ℝ)) ≤ (S.ncard : ℝ≥0∞) ^ (q⁻¹).toReal := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [ellpNorm_infty, ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero]
    exact iSup_le fun x ↦ by
      by_cases hx : x ∈ S <;> simp [hx]
  · have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [ellpNorm_of_ne_zero_of_ne_top hq0 hqtop, ENNReal.toReal_inv, ← one_div]
    refine ENNReal.rpow_le_rpow ?_ (one_div_pos.mpr hqpos).le
    classical
    have hfun : (fun x : X ↦ ‖S.indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ q.toReal) =
        fun x : X ↦ if x ∈ hS.toFinset then (1 : ℝ≥0∞) else 0 := by
      ext x; by_cases hx : x ∈ S
      · simp [Set.indicator_of_mem hx, hS.mem_toFinset.mpr hx]
      · simp [hx, ENNReal.zero_rpow_of_pos hqpos]
    rw [hfun, (hasSum_sum_of_ne_finset_zero (s := hS.toFinset) fun x hx ↦
      ite_eq_right hx).tsum_eq]
    have hsum : (∑ x ∈ hS.toFinset, if x ∈ hS.toFinset then (1 : ℝ≥0∞) else 0) =
        ∑ _ ∈ hS.toFinset, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun _ hx ↦ ite_eq_left hx
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card S hS]

end EllpNormAPI

/-! ### Symmetry Reductions and `lp` Extraction for $(p, r)$-Admissible Weights -/

section AdmissibleWeights

/-- Symmetry reduction $a_{r'}(\tau) = 2 \sup_x \lVert v(x, \cdot) \chi_{B(x, \tau)} \rVert_{r'}$
when $v(x, y) = v(y, x)$. -/
theorem admissibleBallTerm_of_symm {X : Type*} [PseudoMetricSpace X] (r' : ℝ≥0∞)
    {v : X → X → ℝ} (hsymm : ∀ x y : X, v x y = v y x) (τ : ℝ) :
    admissibleBallTerm r' v τ =
      2 * ⨆ x : X, ellpNorm r' ((Metric.ball x τ).indicator fun z ↦ v x z) := by
  have heq : (fun y ↦ ellpNorm r' ((Metric.ball y τ).indicator fun z ↦ v z y)) =
      fun x ↦ ellpNorm r' ((Metric.ball x τ).indicator fun z ↦ v x z) := by
    ext y; congr 2; ext z; simp [hsymm z y]
  rw [admissibleBallTerm_def, heq, ← two_mul]

/-- Symmetry reduction
$b_{p'}(\tau) = 2 \sup_x \lVert (v w^{-1})(x, \cdot) \chi_{X \setminus B(x, \tau)} \rVert_{p'}$
when both $v$ and $w$ are symmetric. -/
theorem admissibleTailTerm_of_symm {X : Type*} [PseudoMetricSpace X] (p' : ℝ≥0∞)
    {w v : X → X → ℝ} (hw : ∀ x y : X, w x y = w y x) (hv : ∀ x y : X, v x y = v y x) (τ : ℝ) :
    admissibleTailTerm p' w v τ =
      2 * ⨆ x : X, ellpNorm p' ((Metric.ball x τ)ᶜ.indicator fun z ↦ v x z * (w x z)⁻¹) := by
  have heq :
      (fun y ↦ ellpNorm p' ((Metric.ball y τ)ᶜ.indicator fun z ↦ v z y * (w z y)⁻¹)) =
        fun x ↦ ellpNorm p' ((Metric.ball x τ)ᶜ.indicator fun z ↦ v x z * (w x z)⁻¹) := by
    ext y; congr 2; ext z; simp [hv z y, hw z y]
  rw [admissibleTailTerm_def, heq, ← two_mul]

section AdmissibleWeightLPExtraction

variable {X : Type*} [PseudoMetricSpace X] {p r : ℝ≥0∞} {w v : X → X → ℝ} {D θ : ℝ}

private lemma one_le_conjExponent (p : ℝ≥0∞) : 1 ≤ ENNReal.conjExponent p := by
  rw [ENNReal.conjExponent]; exact le_self_add

/-- Row $\ell^{p'}$ summability extracted from `IsAdmissibleWeightWitness`. -/
theorem IsAdmissibleWeightWitness.memℓp_row (hw : IsAdmissibleWeightWitness p r w v D θ)
    (x : X) : Memℓp (fun z ↦ v x z * (w x z)⁻¹) (ENNReal.conjExponent p) := by
  rw [← ellpNorm_lt_top_iff (one_le_conjExponent p)]
  have hle : ellpNorm (ENNReal.conjExponent p) (fun z ↦ v x z * (w x z)⁻¹) ≤
      ⨆ x' : X, ellpNorm (ENNReal.conjExponent p) (fun z ↦ v x' z * (w x' z)⁻¹) :=
    le_iSup (fun x' : X ↦ ellpNorm (ENNReal.conjExponent p) (fun z ↦ v x' z * (w x' z)⁻¹)) x
  exact ((hle.trans le_self_add).trans hw.row_col_bound).trans_lt ENNReal.ofReal_lt_top

/-- Column $\ell^{p'}$ summability extracted from `IsAdmissibleWeightWitness`. -/
theorem IsAdmissibleWeightWitness.memℓp_col (hw : IsAdmissibleWeightWitness p r w v D θ)
    (y : X) : Memℓp (fun z ↦ v z y * (w z y)⁻¹) (ENNReal.conjExponent p) := by
  rw [← ellpNorm_lt_top_iff (one_le_conjExponent p)]
  have hle : ellpNorm (ENNReal.conjExponent p) (fun z ↦ v z y * (w z y)⁻¹) ≤
      ⨆ y' : X, ellpNorm (ENNReal.conjExponent p) (fun z ↦ v z y' * (w z y')⁻¹) :=
    le_iSup (fun y' : X ↦ ellpNorm (ENNReal.conjExponent p) (fun z ↦ v z y' * (w z y')⁻¹)) y
  exact ((hle.trans le_add_self).trans hw.row_col_bound).trans_lt ENNReal.ofReal_lt_top

/-- Tail row $\ell^{p'}$ summability extracted from `IsAdmissibleWeightWitness`. -/
theorem IsAdmissibleWeightWitness.memℓp_tail_row (hw : IsAdmissibleWeightWitness p r w v D θ)
    (x : X) (τ : ℝ) :
    Memℓp ((Metric.ball x τ)ᶜ.indicator fun z ↦ v x z * (w x z)⁻¹) (ENNReal.conjExponent p) := by
  rw [← ellpNorm_lt_top_iff (one_le_conjExponent p)]
  have hmono :
      ellpNorm (ENNReal.conjExponent p)
          ((Metric.ball x τ)ᶜ.indicator fun z ↦ v x z * (w x z)⁻¹) ≤
        ellpNorm (ENNReal.conjExponent p) (fun z ↦ v x z * (w x z)⁻¹) :=
    ellpNorm_mono fun z ↦ by
      by_cases hz : z ∈ (Metric.ball x τ)ᶜ
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, abs_zero]; exact abs_nonneg _
  exact hmono.trans_lt ((ellpNorm_lt_top_iff (one_le_conjExponent p) _).mpr (hw.memℓp_row x))

/-- Tail column $\ell^{p'}$ summability extracted from `IsAdmissibleWeightWitness`. -/
theorem IsAdmissibleWeightWitness.memℓp_tail_col (hw : IsAdmissibleWeightWitness p r w v D θ)
    (y : X) (τ : ℝ) :
    Memℓp ((Metric.ball y τ)ᶜ.indicator fun z ↦ v z y * (w z y)⁻¹) (ENNReal.conjExponent p) := by
  rw [← ellpNorm_lt_top_iff (one_le_conjExponent p)]
  have hmono :
      ellpNorm (ENNReal.conjExponent p)
          ((Metric.ball y τ)ᶜ.indicator fun z ↦ v z y * (w z y)⁻¹) ≤
        ellpNorm (ENNReal.conjExponent p) (fun z ↦ v z y * (w z y)⁻¹) :=
    ellpNorm_mono fun z ↦ by
      by_cases hz : z ∈ (Metric.ball y τ)ᶜ
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, abs_zero]; exact abs_nonneg _
  exact hmono.trans_lt ((ellpNorm_lt_top_iff (one_le_conjExponent p) _).mpr (hw.memℓp_col y))

/-- Banach-space `lp` norm bound for any row and column extracted from
`IsAdmissibleWeightWitness`. -/
theorem IsAdmissibleWeightWitness.norm_row_add_norm_col_le
    (hw : IsAdmissibleWeightWitness p r w v D θ) (x y : X) :
    ‖(⟨_, hw.memℓp_row x⟩ : lp (fun _ : X ↦ ℝ) _)‖ +
      ‖(⟨_, hw.memℓp_col y⟩ : lp (fun _ : X ↦ ℝ) _)‖ ≤ D := by
  have hrow_le : ellpNorm (ENNReal.conjExponent p) (fun z ↦ v x z * (w x z)⁻¹) ≤
      ⨆ x' : X, ellpNorm (ENNReal.conjExponent p) (fun z ↦ v x' z * (w x' z)⁻¹) :=
    le_iSup (fun x' : X ↦ ellpNorm (ENNReal.conjExponent p) (fun z ↦ v x' z * (w x' z)⁻¹)) x
  have hcol_le : ellpNorm (ENNReal.conjExponent p) (fun z ↦ v z y * (w z y)⁻¹) ≤
      ⨆ y' : X, ellpNorm (ENNReal.conjExponent p) (fun z ↦ v z y' * (w z y')⁻¹) :=
    le_iSup (fun y' : X ↦ ellpNorm (ENNReal.conjExponent p) (fun z ↦ v z y' * (w z y')⁻¹)) y
  have hsum : ellpNorm (ENNReal.conjExponent p) (fun z ↦ v x z * (w x z)⁻¹) +
      ellpNorm (ENNReal.conjExponent p) (fun z ↦ v z y * (w z y)⁻¹) ≤ ENNReal.ofReal D :=
    (add_le_add hrow_le hcol_le).trans hw.row_col_bound
  rw [ellpNorm_eq_ofReal_norm_lp (one_le_conjExponent p) (hw.memℓp_row x),
    ellpNorm_eq_ofReal_norm_lp (one_le_conjExponent p) (hw.memℓp_col y),
    ← ENNReal.ofReal_add (lp.norm_nonneg' _) (lp.norm_nonneg' _),
    ENNReal.ofReal_le_ofReal_iff hw.D_pos.le] at hsum
  exact hsum

end AdmissibleWeightLPExtraction

end AdmissibleWeights

end Papers.arxiv_2506_18908

end
