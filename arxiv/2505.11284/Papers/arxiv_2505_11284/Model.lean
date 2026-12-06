module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Paddeu, Alessandro Socionovo,
   "Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain",
   arXiv:2505.11284v1, https://arxiv.org/abs/2505.11284v1, DOI: https://doi.org/10.1137/25m1793997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11284.HamiltonianExtremal

/-!
# Parameterized Degenerate Martinet Model and `[Nontrivial]` Witnesses

This module instantiates the general rank-`2` cylinder sub-Riemannian framework from
`Papers.«arxiv-2505.11284».Defs`, `Papers.«arxiv-2505.11284».MetricHamiltonian`, and
`Papers.«arxiv-2505.11284».HamiltonianExtremal` on the concrete
parameterized model family `(M, 𝒟_b, g_{a,α})` and reference abnormal curve `γ(t) = (0, t, 0)` from
`arXiv:2505.11284`:

1. **Model domain, frame, and metric**: `Papers.«arxiv-2505.11284».modelBaseOpens`,
   `Papers.«arxiv-2505.11284».modelManifoldOpens`, `Papers.«arxiv-2505.11284».modelPsi`,
   `Papers.«arxiv-2505.11284».modelFrame`, `Papers.«arxiv-2505.11284».IsSmoothAlpha`,
   `Papers.«arxiv-2505.11284».modelPhi`, `Papers.«arxiv-2505.11284».modelMetric`.
2. **Abnormal line `γ`**: `Papers.«arxiv-2505.11284».modelGamma`, horizontality on compact
   subintervals and `(-1, 1)`, unit horizontal speed, and arc-length parameterization.
3. **`[Nontrivial]` positive and negative witnesses** for predicates in `Defs.lean`,
   `MetricHamiltonian.lean`, and `Model.lean`.

## Main declarations

- `Papers.«arxiv-2505.11284».modelBaseOpens`, `Papers.«arxiv-2505.11284».modelManifoldOpens`,
  `Papers.«arxiv-2505.11284».modelPsi`, `Papers.«arxiv-2505.11284».modelFrame`,
  `Papers.«arxiv-2505.11284».contDiff_modelPsi`,
  `Papers.«arxiv-2505.11284».isVerticalInvariantOn_modelPsi`.
- `Papers.«arxiv-2505.11284».IsSmoothAlpha`, `Papers.«arxiv-2505.11284».modelPhi`,
  `Papers.«arxiv-2505.11284».half_lt_modelPhi_and_lt_three_halves`,
  `Papers.«arxiv-2505.11284».modelMetric`,
  `Papers.«arxiv-2505.11284».isSmoothHorizMetricOn_modelMetric`,
  `Papers.«arxiv-2505.11284».isMetricVerticalInvariantOn_modelMetric`.
- `Papers.«arxiv-2505.11284».modelGamma`,
  `Papers.«arxiv-2505.11284».modelGamma_mem_modelManifoldOpens`,
  `Papers.«arxiv-2505.11284».deriv_modelGamma`,
  `Papers.«arxiv-2505.11284».isHorizontalACCurveOn_modelGamma`,
  `Papers.«arxiv-2505.11284».isHorizontalOnInterval_modelGamma_Ioo`,
  `Papers.«arxiv-2505.11284».horizSpeed_modelGamma`,
  `Papers.«arxiv-2505.11284».subRiemannianLengthOn_modelGamma`.
- `Papers.«arxiv-2505.11284».witnesses_verticalInvariant_and_mixedPartial`,
  `Papers.«arxiv-2505.11284».witnesses_curves_and_metrics`.

## Source correspondence

- `main.tex` Section 1 (Eq. (1.2), Eq. (1.3), Eq. (1.4), Eq. (1.5),
  Eq. (1.7)): `Papers.«arxiv-2505.11284».modelBaseOpens`,
  `Papers.«arxiv-2505.11284».modelManifoldOpens`, `Papers.«arxiv-2505.11284».modelPsi`,
  `Papers.«arxiv-2505.11284».modelFrame`, `Papers.«arxiv-2505.11284».IsSmoothAlpha`,
  `Papers.«arxiv-2505.11284».modelPhi`, `Papers.«arxiv-2505.11284».modelMetric`,
  `Papers.«arxiv-2505.11284».modelGamma`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff

namespace Papers.arxiv_2505_11284

/-- Planar base open rectangle `(-1/2, 1/2) × (-1, 1) ⊂ ℝ × ℝ`. -/
def modelBaseOpens : Opens (ℝ × ℝ) :=
  ⟨Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 : ℝ) 1, isOpen_Ioo.prod isOpen_Ioo⟩
theorem modelBaseOpens_def :
    (modelBaseOpens : Set (ℝ × ℝ)) = Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 : ℝ) 1 := by rfl
@[simp, grind =] theorem mem_modelBaseOpens_iff {q : ℝ × ℝ} :
    q ∈ modelBaseOpens ↔ q.1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧ q.2 ∈ Ioo (-1 : ℝ) 1 := by rfl

/-- Model cylinder manifold `M = (-1/2, 1/2) × (-1, 1) × ℝ ⊂ ℝ³`. -/
abbrev modelManifoldOpens : Opens (ℝ × ℝ × ℝ) := cylinderOpens modelBaseOpens

/-- Model twisting function `ψ_b(x) = x₁² x₂^b`. -/
def modelPsi (b : ℕ) (x : ℝ × ℝ × ℝ) : ℝ := x.1 ^ 2 * x.2.1 ^ b
theorem modelPsi_def (b : ℕ) : modelPsi b = fun x : ℝ × ℝ × ℝ ↦ x.1 ^ 2 * x.2.1 ^ b := by rfl
@[simp, grind =] theorem modelPsi_apply (b : ℕ) (x : ℝ × ℝ × ℝ) :
    modelPsi b x = x.1 ^ 2 * x.2.1 ^ b := by rfl

/-- Model rank-`2` horizontal frame `(X₁, X₂)` with `ψ = modelPsi b`. -/
abbrev modelFrame (b : ℕ) : Fin 2 → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := horizFrame (modelPsi b)

/-- `modelPsi b` is globally smooth (`C^∞`) on `ℝ × ℝ × ℝ`. -/
theorem contDiff_modelPsi (b : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (modelPsi b) :=
  (contDiff_fst.pow 2).mul ((contDiff_fst.comp contDiff_snd).pow b)

/-- `modelPsi b` is vertically invariant (`∂ψ/∂x₃ = 0`) on `modelManifoldOpens`. -/
theorem isVerticalInvariantOn_modelPsi (b : ℕ) :
    IsVerticalInvariantOn modelBaseOpens (modelPsi b) := by
  rw [isVerticalInvariantOn_iff]
  intro x _
  rw [partialX3_apply]; exact deriv_const x.2.2 (x.1 ^ 2 * x.2.1 ^ b)

/-- Predicate for admissible metric coefficient functions `α ∈ C^∞((-1, 1), [0, 1])`. -/
def IsSmoothAlpha (α : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ α (Ioo (-1 : ℝ) 1) ∧ ∀ t ∈ Ioo (-1 : ℝ) 1, α t ∈ Icc (0 : ℝ) 1
theorem isSmoothAlpha_def (α : ℝ → ℝ) :
    IsSmoothAlpha α =
      (ContDiffOn ℝ ∞ α (Ioo (-1 : ℝ) 1) ∧ ∀ t ∈ Ioo (-1 : ℝ) 1, α t ∈ Icc (0 : ℝ) 1) := by rfl
@[simp, grind =] theorem isSmoothAlpha_iff {α : ℝ → ℝ} :
    IsSmoothAlpha α ↔
      ContDiffOn ℝ ∞ α (Ioo (-1 : ℝ) 1) ∧ ∀ t ∈ Ioo (-1 : ℝ) 1, α t ∈ Icc (0 : ℝ) 1 := by rfl

/-- Metric coefficient `φ_{a,α}(x) = 1 - α(x₂) x₁ x₂^a`. -/
def modelPhi (a : ℕ) (α : ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ := 1 - α x.2.1 * x.1 * x.2.1 ^ a
theorem modelPhi_def (a : ℕ) (α : ℝ → ℝ) :
    modelPhi a α = fun x : ℝ × ℝ × ℝ ↦ 1 - α x.2.1 * x.1 * x.2.1 ^ a := by rfl
@[simp, grind =] theorem modelPhi_apply (a : ℕ) (α : ℝ → ℝ) (x : ℝ × ℝ × ℝ) :
    modelPhi a α x = 1 - α x.2.1 * x.1 * x.2.1 ^ a := by rfl

/-- Strict bounds `1 / 2 < modelPhi a α x < 3 / 2` throughout `modelManifoldOpens` whenever
`IsSmoothAlpha α`. -/
theorem half_lt_modelPhi_and_lt_three_halves {a : ℕ} {α : ℝ → ℝ} (hα : IsSmoothAlpha α)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ modelManifoldOpens) :
    (1 / 2 : ℝ) < modelPhi a α x ∧ modelPhi a α x < (3 / 2 : ℝ) := by
  obtain ⟨⟨hx1l, hx1u⟩, hx2⟩ := mem_modelBaseOpens_iff.mp (mem_cylinderOpens_iff.mp hx)
  have hα01 := hα.2 x.2.1 hx2
  have hx1_abs : |x.1| < 1 / 2 := abs_lt.mpr ⟨by linarith, hx1u⟩
  have hx2_abs : |x.2.1| < 1 := abs_lt.mpr hx2
  have hx2p : |x.2.1 ^ a| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx2_abs.le
  have hprod : |α x.2.1 * x.1 * x.2.1 ^ a| < 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hα01.1]
    have h1 : α x.2.1 * |x.1| < 1 / 2 := by
      calc α x.2.1 * |x.1| ≤ 1 * |x.1| := mul_le_mul_of_nonneg_right hα01.2 (abs_nonneg _)
        _ < 1 / 2 := by linarith
    calc α x.2.1 * |x.1| * |x.2.1 ^ a|
        ≤ α x.2.1 * |x.1| * 1 := mul_le_mul_of_nonneg_left hx2p (mul_nonneg hα01.1 (abs_nonneg _))
      _ < 1 / 2 := by linarith
  obtain ⟨hl, hu⟩ := abs_lt.mp hprod
  rw [modelPhi_apply]
  exact ⟨by linarith, by linarith⟩

/-- Model horizontal metric `g_{a,α}(u, v) = u₁ v₁ + φ_{a,α}(x) u₂ v₂`. -/
def modelMetric (a : ℕ) (α : ℝ → ℝ) (x : ℝ × ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    modelPhi a α x •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ))
theorem modelMetric_def (a : ℕ) (α : ℝ → ℝ) (x : ℝ × ℝ × ℝ) :
    modelMetric a α x =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        modelPhi a α x •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by rfl
@[simp, grind =] theorem modelMetric_apply (a : ℕ) (α : ℝ → ℝ) (x : ℝ × ℝ × ℝ) (u v : ℝ × ℝ) :
    modelMetric a α x u v = u.1 * v.1 + modelPhi a α x * (u.2 * v.2) := by
  simp [modelMetric, mul_comm, mul_assoc]

/-- When `IsSmoothAlpha α`, `modelMetric a α` is a smooth coercive horizontal metric on
`modelBaseOpens`. -/
theorem isSmoothHorizMetricOn_modelMetric (a : ℕ) {α : ℝ → ℝ} (hα : IsSmoothAlpha α) :
    IsSmoothHorizMetricOn modelBaseOpens (modelMetric a α) := by
  rw [isSmoothHorizMetricOn_iff]
  refine ⟨?_, fun x _ u v ↦ by simp [mul_comm], fun x hx ↦ ?_⟩
  · have hα_cd : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ ↦ α y.2.1) modelManifoldOpens :=
      hα.1.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun y hy ↦
        (mem_modelBaseOpens_iff.mp (mem_cylinderOpens_iff.mp hy)).2
    have hφ_cd : ContDiffOn ℝ ∞ (modelPhi a α) modelManifoldOpens :=
      contDiffOn_const.sub ((hα_cd.mul contDiffOn_fst).mul
        ((contDiff_fst.comp contDiff_snd).pow a).contDiffOn)
    exact contDiffOn_const.add (hφ_cd.smul contDiffOn_const)
  · obtain ⟨hhalf, _⟩ := half_lt_modelPhi_and_lt_three_halves (a := a) hα hx
    refine ⟨1 / 4, by norm_num, fun u ↦ ?_⟩
    have hnorm : ‖u‖ ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
      have h1 : ‖u‖ ^ 2 = max |u.1| |u.2| * max |u.1| |u.2| := by simp [Prod.norm_def, sq]
      have h2 : max |u.1| |u.2| ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
        rcases le_total |u.1| |u.2| with h | h
        · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg u.1]
        · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg u.2]
      linarith [show max |u.1| |u.2| * max |u.1| |u.2| = max |u.1| |u.2| ^ 2 from (sq _).symm]
    have hphi_ge : (1 / 2 : ℝ) * u.2 ^ 2 ≤ modelPhi a α x * u.2 ^ 2 :=
      mul_le_mul_of_nonneg_right hhalf.le (sq_nonneg _)
    have hdiag : modelMetric a α x u u = u.1 ^ 2 + modelPhi a α x * u.2 ^ 2 := by simp [sq]
    rw [hdiag]
    nlinarith [sq_nonneg u.1, sq_nonneg u.2]

/-- `modelMetric a α` is vertically invariant (`∂g(u, v)/∂x₃ = 0`) on `modelManifoldOpens`. -/
theorem isMetricVerticalInvariantOn_modelMetric (a : ℕ) (α : ℝ → ℝ) :
    IsMetricVerticalInvariantOn modelBaseOpens (modelMetric a α) := by
  rw [isMetricVerticalInvariantOn_iff]
  intro x _ u v
  rw [partialX3_apply]; exact deriv_const x.2.2 (u.1 * v.1 + modelPhi a α x * (u.2 * v.2))

/-- Model abnormal curve `γ(t) = (0, t, 0)`. -/
def modelGamma (t : ℝ) : ℝ × ℝ × ℝ := (0, t, 0)
theorem modelGamma_def : modelGamma = fun t : ℝ ↦ (0, t, 0) := by rfl
@[simp, grind =] theorem modelGamma_apply (t : ℝ) : modelGamma t = (0, t, 0) := by rfl

/-- `modelGamma t ∈ modelManifoldOpens` for every `t ∈ (-1, 1)`. -/
theorem modelGamma_mem_modelManifoldOpens {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    modelGamma t ∈ modelManifoldOpens := by
  rw [mem_cylinderOpens_iff, mem_modelBaseOpens_iff]
  exact ⟨⟨by norm_num, by norm_num⟩, ht⟩

/-- Derivative of `modelGamma` at any `t : ℝ` is `(0, 1, 0)`. -/
theorem deriv_modelGamma (t : ℝ) : deriv modelGamma t = (0, 1, 0) := by
  have hd : HasDerivAt modelGamma (0, 1, 0) t :=
    (hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
  exact hd.deriv

/-- `modelGamma` is horizontal on any compact interval `[t₁, t₂] ⊆ (-1, 1)`. -/
theorem isHorizontalACCurveOn_modelGamma (b : ℕ) {t₁ t₂ : ℝ} (ht₁ : -1 < t₁) (hle : t₁ ≤ t₂)
    (ht₂ : t₂ < 1) :
    IsHorizontalACCurveOn modelBaseOpens (modelPsi b) modelGamma t₁ t₂ := by
  rw [isHorizontalACCurveOn_iff]
  refine ⟨hle, fun t ht ↦
      modelGamma_mem_modelManifoldOpens ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    ?_, Eventually.of_forall fun t ↦ ?_⟩
  · have hlip : LipschitzWith 1 modelGamma := LipschitzWith.of_dist_le_mul fun s t ↦ by
      simp [Prod.dist_eq, Real.dist_eq]
    exact hlip.lipschitzOnWith.absolutelyContinuousOnInterval
  · rw [deriv_modelGamma, mem_frameDistribution_horizFrame_iff]; simp

/-- `modelGamma` is horizontal on `Ioo (-1) 1` for every `b : ℕ`. -/
theorem isHorizontalOnInterval_modelGamma_Ioo (b : ℕ) :
    IsHorizontalOnInterval modelBaseOpens (modelPsi b) modelGamma (Ioo (-1 : ℝ) 1) := by
  rw [isHorizontalOnInterval_iff]
  exact ⟨⟨0, by norm_num, by norm_num⟩, ordConnected_Ioo,
    fun _ ht ↦ modelGamma_mem_modelManifoldOpens ht,
    fun _ ht₁ _ ht₂ hle ↦ isHorizontalACCurveOn_modelGamma b ht₁.1 hle ht₂.2⟩

/-- Horizontal speed of `modelGamma` for `modelMetric a α` is identically `1`. -/
theorem horizSpeed_modelGamma (a : ℕ) (α : ℝ → ℝ) (t : ℝ) :
    horizSpeed (modelMetric a α) modelGamma t = 1 := by
  rw [horizSpeed_apply, horizMetricEval_apply, deriv_modelGamma, modelGamma_apply,
    modelMetric_apply]
  simp

/-- Sub-Riemannian length of `modelGamma|_{[t₁, t₂]}` for `modelMetric a α` equals `t₂ - t₁`. -/
theorem subRiemannianLengthOn_modelGamma (a : ℕ) (α : ℝ → ℝ) (t₁ t₂ : ℝ) :
    subRiemannianLengthOn (modelMetric a α) modelGamma t₁ t₂ = t₂ - t₁ := by
  rw [subRiemannianLengthOn_apply]; simp_rw [horizSpeed_modelGamma]; simp

/-! ### Positive and Negative `[Nontrivial]` Witnesses -/

/-- Positive and negative witnesses on `[Nontrivial]` carriers for `IsVerticalInvariantOn` and
`SatisfiesMixedPartialConditionOn`. -/
theorem witnesses_verticalInvariant_and_mixedPartial :
    (IsVerticalInvariantOn modelBaseOpens (modelPsi 2) ∧
      ¬ IsVerticalInvariantOn modelBaseOpens (fun x : ℝ × ℝ × ℝ ↦ x.2.2)) ∧
    (SatisfiesMixedPartialConditionOn modelBaseOpens (fun x : ℝ × ℝ × ℝ ↦ x.1) ∧
      ¬ SatisfiesMixedPartialConditionOn modelBaseOpens (fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ))) := by
  refine ⟨⟨isVerticalInvariantOn_modelPsi 2, fun h ↦ ?_⟩, ⟨?_, fun h ↦ ?_⟩⟩
  · rw [isVerticalInvariantOn_iff] at h
    have h0 := h (0, 0, 0) (modelGamma_mem_modelManifoldOpens ⟨by norm_num, by norm_num⟩)
    rw [partialX3_apply] at h0
    have hd : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), (0 : ℝ), s).2.2) 1 0 := hasDerivAt_id 0
    rw [hd.deriv] at h0
    norm_num at h0
  · rw [satisfiesMixedPartialConditionOn_iff]
    refine fun x _ ↦ ⟨1, 0, le_rfl, ?_⟩
    simp only [Function.iterate_zero, id_eq, Function.iterate_one, partialX1_apply]
    have hd : HasDerivAt (fun s : ℝ ↦ s) 1 x.1 := hasDerivAt_id x.1
    rw [hd.deriv]
    norm_num
  · rw [satisfiesMixedPartialConditionOn_iff] at h
    obtain ⟨n, m, hn, hnm⟩ :=
      h (0, 0, 0) (modelGamma_mem_modelManifoldOpens ⟨by norm_num, by norm_num⟩)
    have h01 : ∀ k (f : (ℝ × ℝ × ℝ) → ℝ), (∀ y, f y = 0) → ∀ y, (partialX1^[k] f) y = 0 := by
      intro k
      induction k with
      | zero => intro f hf y; exact hf y
      | succ k ih =>
        intro f hf y
        rw [Function.iterate_succ_apply', partialX1_apply]
        have hz : (fun s : ℝ ↦ (partialX1^[k] f) (s, y.2.1, y.2.2)) = fun _ ↦ 0 :=
          funext fun s ↦ ih f hf (s, y.2.1, y.2.2)
        rw [hz, deriv_const]
    have h02 : ∀ k (f : (ℝ × ℝ × ℝ) → ℝ), (∀ y, f y = 0) → ∀ y, (partialX2^[k] f) y = 0 := by
      intro k
      induction k with
      | zero => intro f hf y; exact hf y
      | succ k ih =>
        intro f hf y
        rw [Function.iterate_succ_apply', partialX2_apply]
        have hz : (fun s : ℝ ↦ (partialX2^[k] f) (y.1, s, y.2.2)) = fun _ ↦ 0 :=
          funext fun s ↦ ih f hf (y.1, s, y.2.2)
        rw [hz, deriv_const]
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨k, rfl⟩
    have hp1 : partialX1 (fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
      funext y; rw [partialX1_apply, deriv_const]
    rw [Function.iterate_succ_apply, hp1] at hnm
    exact hnm (h02 m _ (fun y ↦ h01 k _ (fun _ ↦ rfl) y) _)

/-- Positive and negative witnesses on `[Nontrivial]` carriers for horizontal curves, smooth
horizontal metrics, and `IsSmoothAlpha`. -/
theorem witnesses_curves_and_metrics :
    (IsHorizontalACCurveOn modelBaseOpens (modelPsi 2) modelGamma 0 (1 / 2) ∧
      ¬ IsHorizontalACCurveOn modelBaseOpens (modelPsi 2) (fun t ↦ (0, 0, t)) 0 (1 / 2)) ∧
    (IsSmoothHorizMetricOn modelBaseOpens (modelMetric 1 (fun _ ↦ 1)) ∧
      ¬ IsSmoothHorizMetricOn modelBaseOpens (fun _ ↦ (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ))) ∧
    (IsSmoothAlpha (fun _ ↦ (1 : ℝ)) ∧ ¬ IsSmoothAlpha (fun _ ↦ (2 : ℝ))) := by
  refine ⟨⟨isHorizontalACCurveOn_modelGamma 2 (by norm_num) (by norm_num) (by norm_num),
      fun h ↦ ?_⟩,
    ⟨isSmoothHorizMetricOn_modelMetric 1 ⟨contDiffOn_const, fun _ _ ↦ by norm_num⟩, fun h ↦ ?_⟩,
    ⟨⟨contDiffOn_const, fun _ _ ↦ by norm_num⟩, fun h ↦ ?_⟩⟩
  · rw [isHorizontalACCurveOn_iff] at h
    have hfalse : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (1 / 2)), False := by
      filter_upwards [h.2.2.2] with t ht
      have hd : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), (0 : ℝ), s)) (0, 0, 1) t :=
        (hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
      rw [hd.deriv, mem_frameDistribution_horizFrame_iff] at ht
      norm_num at ht
    have hzero : volume (Icc (0 : ℝ) (1 / 2)) = 0 := by simpa using (ae_iff.mp hfalse)
    rw [Real.volume_Icc] at hzero
    norm_num at hzero
  · have hx0 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ modelManifoldOpens :=
      modelGamma_mem_modelManifoldOpens ⟨by norm_num, by norm_num⟩
    obtain ⟨C, hC, hle⟩ := h.coercive hx0
    have h1 := hle (1, 0)
    simp only [zero_apply] at h1
    have hnorm : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [hnorm] at h1
    linarith
  · have h2 := h.2 0 ⟨by norm_num, by norm_num⟩
    norm_num at h2

end Papers.arxiv_2505_11284
