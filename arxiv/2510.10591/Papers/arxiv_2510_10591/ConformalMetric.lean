module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Selk, "Reweighting metric measure
   spaces and Onsager-Machlup", arXiv:2510.10591, https://arxiv.org/abs/2510.10591. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
public import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Conformal Metrics on Geodesic Metric Spaces

Given a geodesic metric space `(X, d₀)` and a potential `U : X → ℝ`, the conformally reweighted
distance `d = e^{-U} d₀` is the infimum of `∫₀¹ e^{-U(γ(t))} |γ'|(t) dt` over absolutely continuous
curves `γ : [0, 1] → X` joining `x` to `y`. This module develops local uniform continuity,
absolutely continuous joining curves with reversal and midpoint concatenation, and the metric and
topological theory of `d = e^{-U} d₀` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10591.IsLocallyUniformContinuous`: local uniform continuity on uniform
  spaces, with metric-ball and locally-compact characterizations and algebraic closure.
* `Papers.arxiv_2510_10591.IsACJoining`: absolutely continuous curves on `[0, 1]` joining two
  points of a pseudometric space.
* `Papers.arxiv_2510_10591.conformalPathLength`, `Papers.arxiv_2510_10591.conformalDist`,
  `Papers.arxiv_2510_10591.conformalBall`: conformal path length, distance `d = e^{-U} d₀`, and
  open balls.
* `Papers.arxiv_2510_10591.conformalBall_subset_and_subset`: small-ball sandwich comparing
  `conformalBall U x r` with ambient balls `B₀(x, r e^{U(x) ± δ})`.
* `Papers.arxiv_2510_10591.conformalMetricSpace`: `MetricSpace X` structure for `conformalDist U`
  sharing the ambient `TopologicalSpace X` definitionally.
* `Papers.arxiv_2510_10591.conformalDist_real_eq_abs_integral`: exact antiderivative formula
  `conformalDist U a b = |∫ t in a..b, exp (-U t)|` on `ℝ`.

## Source correspondence

* Local uniform continuity and equivalence with continuity on `ℝⁿ`: `main.tex`, lines 43, 47, 88,
  97, 168.
* Geodesic path-length formula for `d₀`, conformal distance `d = e^{-U} d₀` (Eq. (5)),
  topological equivalence, and bi-Lipschitz equivalence: `main.tex`, lines 69–76.
* Constant-potential rescaling and small-ball sandwich inclusions: `main.tex`, lines 80, 98–102.
-/

public section

namespace Papers.arxiv_2510_10591

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Local uniform continuity -/

section LocallyUniformContinuous

/-- A map `f : X → Y` between uniform spaces is *locally uniformly continuous* if every point of
`X` admits a neighborhood on which `f` is uniformly continuous. -/
@[expose, nolint defsWithUnderscore]
def IsLocallyUniformContinuous {X Y : Type*} [UniformSpace X] [UniformSpace Y] (f : X → Y) : Prop :=
  ∀ x : X, ∃ s ∈ 𝓝 x, UniformContinuousOn f s

/-- Unfolding characterization of `IsLocallyUniformContinuous`. -/
theorem isLocallyUniformContinuous_def {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    (f : X → Y) :
    IsLocallyUniformContinuous f ↔ ∀ x : X, ∃ s ∈ 𝓝 x, UniformContinuousOn f s :=
  Iff.rfl

/-- On a pseudometric domain, `f` is locally uniformly continuous if and only if it is uniformly
continuous on an open ball of positive radius around every point. -/
theorem isLocallyUniformContinuous_iff_exists_ball {X Y : Type*} [PseudoMetricSpace X]
    [UniformSpace Y] {f : X → Y} :
    IsLocallyUniformContinuous f ↔ ∀ x : X, ∃ r > 0, UniformContinuousOn f (Metric.ball x r) := by
  refine ⟨fun hf x ↦ ?_, fun hf x ↦ ?_⟩
  · obtain ⟨s, hs, huc⟩ := hf x
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hs
    exact ⟨r, hr, huc.mono hsub⟩
  · obtain ⟨r, hr, huc⟩ := hf x
    exact ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, huc⟩

section Basic

variable {X Y : Type*} [UniformSpace X] [UniformSpace Y] {f : X → Y}

/-- Every locally uniformly continuous map is continuous. -/
theorem IsLocallyUniformContinuous.continuous (hf : IsLocallyUniformContinuous f) : Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ let ⟨_, hs, huc⟩ := hf x; huc.continuousOn.continuousAt hs

/-- Every globally uniformly continuous map is locally uniformly continuous. -/
theorem IsLocallyUniformContinuous.of_uniformContinuous (hf : UniformContinuous f) :
    IsLocallyUniformContinuous f :=
  fun _ ↦ ⟨univ, univ_mem, hf.uniformContinuousOn⟩

/-- On a weakly locally compact uniform space, every continuous map is locally uniformly continuous
by the Heine–Cantor theorem on compact neighborhoods. -/
theorem IsLocallyUniformContinuous.of_continuous [WeaklyLocallyCompactSpace X] (hf : Continuous f) :
    IsLocallyUniformContinuous f := fun x ↦
  let ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
  ⟨K, hKx, hKc.uniformContinuousOn_of_continuous hf.continuousOn⟩

/-- On a weakly locally compact uniform space (including `ℝⁿ`), local uniform continuity is
equivalent to continuity. -/
theorem isLocallyUniformContinuous_iff_continuous [WeaklyLocallyCompactSpace X] :
    IsLocallyUniformContinuous f ↔ Continuous f :=
  ⟨IsLocallyUniformContinuous.continuous, IsLocallyUniformContinuous.of_continuous⟩

/-- Constant maps are locally uniformly continuous. -/
@[simp]
theorem isLocallyUniformContinuous_const {c : Y} : IsLocallyUniformContinuous (fun _ : X ↦ c) :=
  IsLocallyUniformContinuous.of_uniformContinuous uniformContinuous_const

end Basic

private lemma IsLocallyUniformContinuous.comp_uniformContinuous {X Y Z : Type*} [UniformSpace X]
    [UniformSpace Y] [UniformSpace Z] {g : Y → Z} {f : X → Y} (hg : UniformContinuous g)
    (hf : IsLocallyUniformContinuous f) : IsLocallyUniformContinuous (fun x ↦ g (f x)) :=
  fun x ↦ let ⟨s, hs, huc⟩ := hf x; ⟨s, hs, hg.comp_uniformContinuousOn huc⟩

private lemma IsLocallyUniformContinuous.prodMk {X Y₁ Y₂ : Type*} [UniformSpace X]
    [UniformSpace Y₁] [UniformSpace Y₂] {f : X → Y₁} {g : X → Y₂}
    (hf : IsLocallyUniformContinuous f) (hg : IsLocallyUniformContinuous g) :
    IsLocallyUniformContinuous (fun x ↦ (f x, g x)) := fun x ↦ by
  obtain ⟨s₁, hs₁, huc₁⟩ := hf x
  obtain ⟨s₂, hs₂, huc₂⟩ := hg x
  refine ⟨s₁ ∩ s₂, inter_mem hs₁ hs₂, uniformContinuousOn_iff_restrict.2 ?_⟩
  exact (uniformContinuousOn_iff_restrict.1 (huc₁.mono inter_subset_left)).prodMk
    (uniformContinuousOn_iff_restrict.1 (huc₂.mono inter_subset_right))

section Algebra

variable {X : Type*} [UniformSpace X]

/-- Pointwise sum of two locally uniformly continuous maps into a uniform additive group. -/
theorem IsLocallyUniformContinuous.add {Y : Type*} [AddGroup Y] [UniformSpace Y]
    [IsUniformAddGroup Y] {f g : X → Y} (hf : IsLocallyUniformContinuous f)
    (hg : IsLocallyUniformContinuous g) : IsLocallyUniformContinuous (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp_uniformContinuous uniformContinuous_add

/-- Pointwise negation of a locally uniformly continuous map into a uniform additive group. -/
theorem IsLocallyUniformContinuous.neg {Y : Type*} [AddGroup Y] [UniformSpace Y]
    [IsUniformAddGroup Y] {f : X → Y} (hf : IsLocallyUniformContinuous f) :
    IsLocallyUniformContinuous (fun x ↦ -f x) :=
  hf.comp_uniformContinuous uniformContinuous_neg

/-- Pointwise difference of two locally uniformly continuous maps into a uniform additive group. -/
theorem IsLocallyUniformContinuous.sub {Y : Type*} [AddGroup Y] [UniformSpace Y]
    [IsUniformAddGroup Y] {f g : X → Y} (hf : IsLocallyUniformContinuous f)
    (hg : IsLocallyUniformContinuous g) : IsLocallyUniformContinuous (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp_uniformContinuous uniformContinuous_sub

/-- Left scalar multiplication of a locally uniformly continuous map by a constant. -/
theorem IsLocallyUniformContinuous.const_smul {M Y : Type*} [SMul M Y] [UniformSpace Y]
    [UniformContinuousConstSMul M Y] {f : X → Y} (hf : IsLocallyUniformContinuous f) (c : M) :
    IsLocallyUniformContinuous (fun x ↦ c • f x) :=
  hf.comp_uniformContinuous (uniformContinuous_const_smul c)

/-- Left multiplication of a locally uniformly continuous ring-valued map by a constant. -/
theorem IsLocallyUniformContinuous.const_mul {R : Type*} [Ring R] [UniformSpace R]
    [UniformContinuousConstSMul R R] {f : X → R} (hf : IsLocallyUniformContinuous f) (c : R) :
    IsLocallyUniformContinuous (fun x ↦ c * f x) :=
  hf.comp_uniformContinuous (uniformContinuous_mul_left' c)

/-- Division of a locally uniformly continuous division-ring-valued map by a constant. -/
theorem IsLocallyUniformContinuous.div_const {R : Type*} [DivisionRing R] [UniformSpace R]
    [UniformContinuousConstSMul Rᵐᵒᵖ R] {f : X → R} (hf : IsLocallyUniformContinuous f) (c : R) :
    IsLocallyUniformContinuous (fun x ↦ f x / c) :=
  hf.comp_uniformContinuous (uniformContinuous_div_const' c)

end Algebra

end LocallyUniformContinuous

/-! ### Absolutely continuous joining curves -/

section ACJoining

section PseudoEMetric

variable {X : Type*} [PseudoEMetricSpace X]

private lemma metricDerivative_congr_nhds {f g : ℝ → X} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    TauCeti.metricDerivative f t = TauCeti.metricDerivative g t := by
  rw [TauCeti.metricDerivative_def, TauCeti.metricDerivative_def]
  refine Filter.limsup_congr ?_
  have ht : f t = g t := h.self_of_nhds
  filter_upwards [nhdsWithin_le_nhds h] with s hs
  rw [hs, ht]

private lemma metricDerivative_comp_affine_le (γ : ℝ → X) {c : ℝ} (hc : c ≠ 0) (d t : ℝ) :
    TauCeti.metricDerivative (fun s ↦ γ (c * s + d)) t ≤
      ENNReal.ofReal |c| * TauCeti.metricDerivative γ (c * t + d) := by
  let φ : ℝ → ℝ := fun s ↦ c * s + d
  have hφ_tendsto : Tendsto φ (𝓝[≠] t) (𝓝[≠] (φ t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs hEq
      exact hs (mul_left_cancel₀ hc (add_right_cancel hEq))
  have hA0 : ENNReal.ofReal |c| ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (abs_pos.2 hc)
  have hAtop : ENNReal.ofReal |c| ≠ ∞ := ENNReal.ofReal_ne_top
  have hcongr : (fun s ↦ edist (γ (φ s)) (γ (φ t)) / edist s t) =ᶠ[𝓝[≠] t]
      fun s ↦ ENNReal.ofReal |c| * (edist (γ (φ s)) (γ (φ t)) / edist (φ s) (φ t)) := by
    filter_upwards [self_mem_nhdsWithin] with s _
    have hφ_edist : edist (φ s) (φ t) = ENNReal.ofReal |c| * edist s t := by
      simp only [φ, edist_dist, Real.dist_eq]
      rw [show c * s + d - (c * t + d) = c * (s - t) by ring, abs_mul,
        ENNReal.ofReal_mul (abs_nonneg c)]
    rw [hφ_edist, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hA0) (Or.inl hAtop), ← mul_assoc, ← mul_assoc,
      ENNReal.mul_inv_cancel hA0 hAtop, one_mul]
  rw [TauCeti.metricDerivative_def, Filter.limsup_congr hcongr,
    ENNReal.limsup_const_mul_of_ne_top hAtop]
  gcongr
  rw [TauCeti.metricDerivative_def]
  exact hφ_tendsto.limsup_comp_le_limsup (u := fun y ↦ edist (γ y) (γ (φ t)) / edist y (φ t))

private lemma metricDerivative_comp_affine (γ : ℝ → X) {c : ℝ} (hc : c ≠ 0) (d t : ℝ) :
    TauCeti.metricDerivative (fun s ↦ γ (c * s + d)) t =
      ENNReal.ofReal |c| * TauCeti.metricDerivative γ (c * t + d) := by
  refine le_antisymm (metricDerivative_comp_affine_le γ hc d t) ?_
  have h2 := metricDerivative_comp_affine_le (fun s ↦ γ (c * s + d)) (inv_ne_zero hc)
    (-c⁻¹ * d) (c * t + d)
  have h_eq : (fun s ↦ γ (c * (c⁻¹ * s + -c⁻¹ * d) + d)) = γ := by
    ext s; congr 1
    calc c * (c⁻¹ * s + -c⁻¹ * d) + d = c * c⁻¹ * s - c * c⁻¹ * d + d := by ring
      _ = s := by rw [mul_inv_cancel₀ hc]; ring
  have h_pt : c⁻¹ * (c * t + d) + -c⁻¹ * d = t := by
    calc c⁻¹ * (c * t + d) + -c⁻¹ * d = c⁻¹ * c * t + c⁻¹ * d - c⁻¹ * d := by ring
      _ = t := by rw [inv_mul_cancel₀ hc]; ring
  rw [h_eq, h_pt] at h2
  calc
    ENNReal.ofReal |c| * TauCeti.metricDerivative γ (c * t + d)
      ≤ ENNReal.ofReal |c| * (ENNReal.ofReal |c⁻¹| *
          TauCeti.metricDerivative (fun s ↦ γ (c * s + d)) t) := by gcongr
    _ = (ENNReal.ofReal |c| * ENNReal.ofReal |c⁻¹|) *
          TauCeti.metricDerivative (fun s ↦ γ (c * s + d)) t := (mul_assoc _ _ _).symm
    _ = TauCeti.metricDerivative (fun s ↦ γ (c * s + d)) t := by
      rw [← ENNReal.ofReal_mul (abs_nonneg c), ← abs_mul, mul_inv_cancel₀ hc, abs_one,
        ENNReal.ofReal_one, one_mul]

end PseudoEMetric

/-- Midpoint concatenation of two curves on `[0, 1]`, traversing `γ₁` at double speed on
`[0, 1 / 2]` and `γ₂` at double speed on `[1 / 2, 1]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def concatCurve {X : Type*} (γ₁ γ₂ : ℝ → X) (t : ℝ) : X :=
  if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

private lemma absolutelyContinuousOnInterval_comp_affine {γ : ℝ → X} {a b c d : ℝ} (hc : c ≠ 0)
    (hγ : AbsolutelyContinuousOnInterval γ (c * a + d) (c * b + d)) :
    AbsolutelyContinuousOnInterval (fun t ↦ γ (c * t + d)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hγ ⊢
  intro ε hε
  obtain ⟨δ, hδ, hγδ⟩ := hγ ε hε
  have hc_pos : 0 < |c| := abs_pos.2 hc
  refine ⟨δ / |c|, div_pos hδ hc_pos, fun ⟨n, I⟩ hnI hsum ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ c * t + d
  have hmaps : ∀ x ∈ uIcc a b, φ x ∈ uIcc (φ a) (φ b) := fun x hx ↦ by
    simp only [uIcc, mem_Icc] at hx ⊢
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos'
    · have hanti : Antitone φ := fun u v huv ↦ by dsimp [φ]; nlinarith
      rw [← hanti.map_max, ← hanti.map_min]
      exact ⟨hanti hx.2, hanti hx.1⟩
    · have hmono : Monotone φ := fun u v huv ↦ by dsimp [φ]; nlinarith
      rw [← hmono.map_min, ← hmono.map_max]
      exact ⟨hmono hx.1, hmono hx.2⟩
  have hdisj : (n, fun i ↦ (φ (I i).1, φ (I i).2)) ∈
      AbsolutelyContinuousOnInterval.disjWithin (φ a) (φ b) := by
    refine ⟨fun i hi ↦ ⟨hmaps _ (hnI.1 i hi).1, hmaps _ (hnI.1 i hi).2⟩, fun i hi j hj hij ↦ ?_⟩
    change Disjoint (uIoc (φ (I i).1) (φ (I i).2)) (uIoc (φ (I j).1) (φ (I j).2))
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hdisj_ij := Set.disjoint_left.1 (hnI.2 hi hj hij)
    let w := (z - d) / c
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos'
    · have hanti : Antitone φ := fun u v huv ↦ by dsimp [φ]; nlinarith
      have hmem {p : ℝ × ℝ} (hz : z ∈ uIoc (φ p.1) (φ p.2)) :
          min p.1 p.2 ≤ w ∧ w < max p.1 p.2 := by
        simp only [uIoc, mem_Ioc, ← hanti.map_max, ← hanti.map_min, φ] at hz
        exact ⟨(le_div_iff_of_neg hc_neg).2 (by linarith [hz.2]),
          (div_lt_iff_of_neg hc_neg).2 (by linarith [hz.1])⟩
      let m := min (max (I i).1 (I i).2) (max (I j).1 (I j).2)
      have hwm : w < m := lt_min (hmem hzi).2 (hmem hzj).2
      exact hdisj_ij (a := (w + m) / 2)
        ⟨by linarith [(hmem hzi).1],
          by linarith [min_le_left (max (I i).1 (I i).2) (max (I j).1 (I j).2)]⟩
        ⟨by linarith [(hmem hzj).1],
          by linarith [min_le_right (max (I i).1 (I i).2) (max (I j).1 (I j).2)]⟩
    · have hmono : Monotone φ := fun u v huv ↦ by dsimp [φ]; nlinarith
      have hmem {p : ℝ × ℝ} (hz : z ∈ uIoc (φ p.1) (φ p.2)) : w ∈ uIoc p.1 p.2 := by
        simp only [uIoc, mem_Ioc, ← hmono.map_min, ← hmono.map_max, φ] at hz ⊢
        exact ⟨(lt_div_iff₀ hc_pos').2 (by linarith [hz.1]),
          (div_le_iff₀ hc_pos').2 (by linarith [hz.2])⟩
      exact hdisj_ij (hmem hzi) (hmem hzj)
  have hlen : ∑ i ∈ Finset.range n, dist (φ (I i).1) (φ (I i).2) < δ := by
    have heq : ∑ i ∈ Finset.range n, dist (φ (I i).1) (φ (I i).2) =
        |c| * ∑ i ∈ Finset.range n, dist (I i).1 (I i).2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [φ, Real.dist_eq]
      rw [show c * (I i).1 + d - (c * (I i).2 + d) = c * ((I i).1 - (I i).2) by ring, abs_mul]
    exact heq ▸ (lt_div_iff₀' hc_pos).1 hsum
  exact hγδ (n, fun i ↦ (φ (I i).1, φ (I i).2)) hdisj hlen

private lemma intervalIntegrable_metricDerivative_toReal {γ : ℝ → X} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IntervalIntegrable (fun t ↦ (TauCeti.metricDerivative γ t).toReal) volume a b := by
  rw [intervalIntegrable_iff]
  refine ⟨hγ.aemeasurable_metricDerivative.ennreal_toReal.aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hγ.lintegral_metricDerivative_lt_top
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

private lemma dist_le_integral_metricDerivative {γ : ℝ → X} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) {s u : ℝ} (hs : s ∈ uIcc a b)
    (hu : u ∈ uIcc a b) (hsu : s ≤ u) :
    dist (γ s) (γ u) ≤ ∫ t in s..u, (TauCeti.metricDerivative γ t).toReal := by
  have hγ_su : AbsolutelyContinuousOnInterval γ s u := hγ.mono (uIcc_subset_uIcc hs hu)
  have hint := intervalIntegrable_metricDerivative_toReal hγ_su
  have hae_lt : ∀ᵐ t ∂volume.restrict (uIoc s u), TauCeti.metricDerivative γ t < ∞ :=
    ae_lt_top' hγ_su.aemeasurable_metricDerivative hγ_su.lintegral_metricDerivative_lt_top.ne
  have h_eq : ENNReal.ofReal (∫ t in s..u, (TauCeti.metricDerivative γ t).toReal) =
      ∫⁻ t in uIoc s u, TauCeti.metricDerivative γ t := by
    rw [intervalIntegral.integral_of_le hsu, ← uIoc_of_le hsu,
      ofReal_integral_eq_lintegral_ofReal hint.def'
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_lt] with t ht using ENNReal.ofReal_toReal ht.ne
  have hed : ENNReal.ofReal (dist (γ s) (γ u)) ≤
      ENNReal.ofReal (∫ t in s..u, (TauCeti.metricDerivative γ t).toReal) := by
    rw [← edist_dist, h_eq]; exact hγ.edist_le_lintegral_metricDerivative hs hu
  exact (ENNReal.ofReal_le_ofReal_iff
    (intervalIntegral.integral_nonneg hsu fun _ _ ↦ ENNReal.toReal_nonneg)).1 hed

/-- A curve `γ : ℝ → X` is an *absolutely continuous joining curve* from `x` to `y` on `[0, 1]`
if it is absolutely continuous on `[0, 1]` and satisfies `γ 0 = x` and `γ 1 = y`. -/
@[expose, nolint defsWithUnderscore]
def IsACJoining (γ : ℝ → X) (x y : X) : Prop :=
  AbsolutelyContinuousOnInterval γ 0 1 ∧ γ 0 = x ∧ γ 1 = y

/-- Unfolding characterization of `IsACJoining`. -/
theorem isACJoining_def (γ : ℝ → X) (x y : X) :
    IsACJoining γ x y ↔ AbsolutelyContinuousOnInterval γ 0 1 ∧ γ 0 = x ∧ γ 1 = y := Iff.rfl

/-- An absolutely continuous joining curve is continuous on `[0, 1]`. -/
theorem IsACJoining.continuousOn {γ : ℝ → X} {x y : X} (hγ : IsACJoining γ x y) :
    ContinuousOn γ (Icc 0 1) := by
  simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hγ.1.continuousOn'

/-- An absolutely continuous joining curve is a continuous curve joining `x` to `y`. -/
theorem IsACJoining.isCurveJoining {γ : ℝ → X} {x y : X} (hγ : IsACJoining γ x y) :
    TauCeti.IsCurveJoining γ x y := ⟨hγ.continuousOn, hγ.2.1, hγ.2.2⟩

/-- The real-valued metric derivative `(metricDerivative γ ·).toReal` of an absolutely continuous
joining curve is interval-integrable on `[0, 1]`. -/
theorem IsACJoining.intervalIntegrable_metricDerivative {γ : ℝ → X} {x y : X}
    (hγ : IsACJoining γ x y) :
    IntervalIntegrable (fun t ↦ (TauCeti.metricDerivative γ t).toReal) volume 0 1 :=
  intervalIntegrable_metricDerivative_toReal hγ.1

/-- Every geodesic segment from `x` to `y` is an absolutely continuous joining curve. -/
theorem isACJoining_of_isGeodesicSegment {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) : IsACJoining γ x y := by
  refine ⟨?_, hγ.source, hγ.target⟩
  have hlip : LipschitzOnWith (dist x y).toNNReal γ (uIcc 0 1) := by
    simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hγ.lipschitzOnWith
  exact hlip.absolutelyContinuousOnInterval

/-- At every interior time `t ∈ (0, 1)`, the metric derivative of a geodesic segment from `x` to
`y` equals `ENNReal.ofReal (dist x y)`. -/
theorem metricDerivative_of_isGeodesicSegment {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    TauCeti.metricDerivative γ t = ENNReal.ofReal (dist x y) := by
  apply TauCeti.metricDerivative_eq_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds ht.1 ht.2), self_mem_nhdsWithin] with s hs hst
  have hA0 : edist s t ≠ 0 := (edist_pos.2 hst).ne'
  have hAtop : edist s t ≠ ∞ := edist_ne_top s t
  rw [edist_dist (γ s) (γ t), hγ.dist_eq s hs t ⟨ht.1.le, ht.2.le⟩,
    ENNReal.ofReal_mul (abs_nonneg _), ← Real.dist_eq, ← edist_dist s t,
    ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel hA0 hAtop, one_mul]

/-- In a geodesic space, any two points are joined by an absolutely continuous curve on `[0, 1]`. -/
theorem exists_isACJoining [TauCeti.IsGeodesicSpace X] (x y : X) : ∃ γ : ℝ → X, IsACJoining γ x y :=
  let ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  ⟨γ, isACJoining_of_isGeodesicSegment hγ⟩

/-- Time-reversal `t ↦ γ (1 - t)` of an absolutely continuous curve from `x` to `y` is an
absolutely continuous curve from `y` to `x`. -/
theorem IsACJoining.reverse {γ : ℝ → X} {x y : X} (hγ : IsACJoining γ x y) :
    IsACJoining (fun t ↦ γ (1 - t)) y x := by
  refine ⟨?_, by simpa using hγ.2.2, by simpa using hγ.2.1⟩
  have h := absolutelyContinuousOnInterval_comp_affine (c := -1) (d := 1) (a := 0) (b := 1)
    (by norm_num) (by simpa using hγ.1.symm)
  simpa [sub_eq_neg_add] using h

/-- Midpoint concatenation of absolutely continuous curves from `x` to `y` and from `y` to `z`
yields an absolutely continuous curve from `x` to `z`. -/
theorem IsACJoining.concat {γ₁ γ₂ : ℝ → X} {x y z : X} (h₁ : IsACJoining γ₁ x y)
    (h₂ : IsACJoining γ₂ y z) : IsACJoining (concatCurve γ₁ γ₂) x z := by
  have h_left : AbsolutelyContinuousOnInterval (concatCurve γ₁ γ₂) 0 (1 / 2) := by
    have hac := absolutelyContinuousOnInterval_comp_affine (c := 2) (d := 0) (a := 0) (b := 1 / 2)
      (by norm_num) (by norm_num; exact h₁.1)
    refine hac.congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    simpa only [concatCurve, add_zero] using (ite_eq_left_iff.2 fun h ↦ absurd ht.2 h).symm
  have h_right : AbsolutelyContinuousOnInterval (concatCurve γ₁ γ₂) (1 / 2) 1 := by
    have hac := absolutelyContinuousOnInterval_comp_affine (c := 2) (d := -1) (a := 1 / 2) (b := 1)
      (by norm_num) (by norm_num; exact h₂.1)
    refine hac.congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)] at ht
    simp only [concatCurve]
    split_ifs with hle
    · obtain rfl : t = 1 / 2 := le_antisymm hle ht.1; norm_num [h₁.2.2, h₂.2.1]
    · ring_nf
  refine ⟨h_left.trans h_right, by simp [concatCurve, h₁.2.1], by norm_num [concatCurve, h₂.2.2]⟩

end PseudoMetric
end ACJoining

/-! ### Conformal path length and conformal metric `d = e^{-U} d₀` -/

section ConformalMetric
section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The *conformal path length* of a curve `γ : ℝ → X` under a potential `U : X → ℝ`, given by
`∫₀¹ e^{-U(γ(t))} |γ'|(t) dt`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def conformalPathLength (U : X → ℝ) (γ : ℝ → X) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.exp (-U (γ t)) * (TauCeti.metricDerivative γ t).toReal

/-- Unfolding formula for `conformalPathLength`. -/
theorem conformalPathLength_def (U : X → ℝ) (γ : ℝ → X) :
    conformalPathLength U γ =
      ∫ t in (0 : ℝ)..1, Real.exp (-U (γ t)) * (TauCeti.metricDerivative γ t).toReal := rfl

private lemma intervalIntegrable_conformalIntegrand {U : X → ℝ} (hU : Continuous U) {γ : ℝ → X}
    {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IntervalIntegrable
      (fun t ↦ Real.exp (-U (γ t)) * (TauCeti.metricDerivative γ t).toReal) volume a b :=
  (intervalIntegrable_metricDerivative_toReal hγ).continuousOn_mul
    (Real.continuous_exp.comp_continuousOn (hU.continuousOn.comp hγ.continuousOn'
      (mapsTo_univ _ _)).neg)

/-- Conformal path length is always nonnegative. -/
theorem conformalPathLength_nonneg (U : X → ℝ) (γ : ℝ → X) : 0 ≤ conformalPathLength U γ :=
  intervalIntegral.integral_nonneg (zero_le_one : (0 : ℝ) ≤ 1) fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg

/-- Conformal path length is invariant under time reversal `t ↦ γ (1 - t)`. -/
theorem conformalPathLength_reverse (U : X → ℝ) (γ : ℝ → X) :
    conformalPathLength U (fun t ↦ γ (1 - t)) = conformalPathLength U γ := by
  have hmd : ∀ t : ℝ, TauCeti.metricDerivative (fun s ↦ γ (1 - s)) t =
      TauCeti.metricDerivative γ (1 - t) := fun t ↦ by
    simpa [sub_eq_neg_add] using metricDerivative_comp_affine γ (c := -1) (by norm_num) 1 t
  simp only [conformalPathLength, hmd]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun u ↦ Real.exp (-U (γ u)) * (TauCeti.metricDerivative γ u).toReal) 1 (a := 0) (b := 1)

/-- Conformal path length is additive under midpoint concatenation of absolutely continuous
joining curves when `U` is continuous. -/
theorem conformalPathLength_concat {U : X → ℝ} (hU : Continuous U) {γ₁ γ₂ : ℝ → X} {x y z : X}
    (h₁ : IsACJoining γ₁ x y) (h₂ : IsACJoining γ₂ y z) :
    conformalPathLength U (concatCurve γ₁ γ₂) =
      conformalPathLength U γ₁ + conformalPathLength U γ₂ := by
  have hint_all := intervalIntegrable_conformalIntegrand hU (h₁.concat h₂).1
  have hsub₁ : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 :=
    uIcc_subset_uIcc left_mem_uIcc ⟨by norm_num, by norm_num⟩
  have hsub₂ : uIcc ((1 : ℝ) / 2) 1 ⊆ uIcc 0 1 :=
    uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ right_mem_uIcc
  rw [conformalPathLength, ← intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set hsub₁) (hint_all.mono_set hsub₂)]
  let f₁ : ℝ → ℝ := fun u ↦ Real.exp (-U (γ₁ u)) * (TauCeti.metricDerivative γ₁ u).toReal
  let f₂ : ℝ → ℝ := fun u ↦ Real.exp (-U (γ₂ u)) * (TauCeti.metricDerivative γ₂ u).toReal
  congr 1
  · have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) (1 / 2) →
        Real.exp (-U (concatCurve γ₁ γ₂ t)) *
            (TauCeti.metricDerivative (concatCurve γ₁ γ₂) t).toReal = 2 * f₁ (2 * t) := by
      filter_upwards [volume.ae_ne (1 / 2)] with t ht_ne ht_mem
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht_mem
      have ht_lt : t < 1 / 2 := lt_of_le_of_ne ht_mem.2 ht_ne
      have hnhds : concatCurve γ₁ γ₂ =ᶠ[𝓝 t] fun s ↦ γ₁ (2 * s + 0) := by
        filter_upwards [Iio_mem_nhds ht_lt] with s hs
        simpa only [concatCurve, add_zero] using
          ite_eq_left_iff.2 fun h ↦ absurd (mem_Iio.1 hs).le h
      have hval : concatCurve γ₁ γ₂ t = γ₁ (2 * t) := ite_eq_left_iff.2 fun h ↦ absurd ht_lt.le h
      rw [hval, metricDerivative_congr_nhds hnhds,
        metricDerivative_comp_affine γ₁ (c := 2) (by norm_num) 0 t]
      simp only [add_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), f₁]; ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left f₁ (by norm_num : (2 : ℝ) ≠ 0)]
    simp [conformalPathLength, f₁]
  · have hae : ∀ᵐ t ∂volume, t ∈ uIoc ((1 : ℝ) / 2) 1 →
        Real.exp (-U (concatCurve γ₁ γ₂ t)) *
            (TauCeti.metricDerivative (concatCurve γ₁ γ₂) t).toReal = 2 * f₂ (2 * t - 1) := by
      filter_upwards [volume.ae_ne 1] with t _ ht_mem
      rw [uIoc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)] at ht_mem
      have hnhds : concatCurve γ₁ γ₂ =ᶠ[𝓝 t] fun s ↦ γ₂ (2 * s + -1) := by
        filter_upwards [Ioi_mem_nhds ht_mem.1] with s hs
        simpa only [concatCurve, sub_eq_add_neg] using
          ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 (mem_Ioi.1 hs))
      have hval : concatCurve γ₁ γ₂ t = γ₂ (2 * t - 1) :=
        ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 ht_mem.1)
      rw [hval, metricDerivative_congr_nhds hnhds,
        metricDerivative_comp_affine γ₂ (c := 2) (by norm_num) (-1) t]
      simp only [← sub_eq_add_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), f₂]; ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_sub f₂ (by norm_num : (2 : ℝ) ≠ 0) 1]
    norm_num [conformalPathLength, f₂]; ring

/-- The *conformal distance* `d = e^{-U} d₀` between `x` and `y`, defined as the infimum of the
weighted path lengths `conformalPathLength U γ` over all absolutely continuous curves `γ` on
`[0, 1]` joining `x` to `y`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def conformalDist (U : X → ℝ) (x y : X) : ℝ :=
  sInf {L : ℝ | ∃ γ, IsACJoining γ x y ∧ conformalPathLength U γ = L}

/-- Unfolding formula for `conformalDist`. -/
theorem conformalDist_def (U : X → ℝ) (x y : X) :
    conformalDist U x y = sInf {L : ℝ | ∃ γ, IsACJoining γ x y ∧ conformalPathLength U γ = L} :=
  rfl

/-- The open *conformal ball* of radius `r` centered at `x` for the conformal distance
`conformalDist U`, matching Mathlib's `Metric.ball` convention `{y | d(y, x) < r}`. -/
@[expose, nolint defsWithUnderscore]
def conformalBall (U : X → ℝ) (x : X) (r : ℝ) : Set X :=
  {y : X | conformalDist U y x < r}

/-- Membership characterization for `conformalBall`. -/
@[simp, grind =]
theorem mem_conformalBall {U : X → ℝ} {x y : X} {r : ℝ} :
    y ∈ conformalBall U x r ↔ conformalDist U y x < r :=
  Iff.rfl

/-- The set of conformal path lengths joining `x` to `y` is bounded below by `0`. -/
theorem bddBelow_conformalPathLength_set (U : X → ℝ) (x y : X) :
    BddBelow {L : ℝ | ∃ γ, IsACJoining γ x y ∧ conformalPathLength U γ = L} :=
  ⟨0, fun _ ⟨γ, _, hL⟩ ↦ hL ▸ conformalPathLength_nonneg U γ⟩

private lemma conformalDist_le_conformalPathLength (U : X → ℝ) {γ : ℝ → X} {x y : X}
    (hγ : IsACJoining γ x y) : conformalDist U x y ≤ conformalPathLength U γ :=
  csInf_le (bddBelow_conformalPathLength_set U x y) ⟨γ, hγ, rfl⟩

/-- Conformal distance is always nonnegative. -/
theorem conformalDist_nonneg (U : X → ℝ) (x y : X) : 0 ≤ conformalDist U x y :=
  Real.sInf_nonneg fun _ ⟨γ, _, hL⟩ ↦ hL ▸ conformalPathLength_nonneg U γ

/-- Conformal distance from any point to itself vanishes. -/
@[simp]
theorem conformalDist_self (U : X → ℝ) (x : X) : conformalDist U x x = 0 := by
  refine le_antisymm ?_ (conformalDist_nonneg U x x)
  have hconst := isACJoining_of_isGeodesicSegment (TauCeti.isGeodesicSegment_const x)
  refine (conformalDist_le_conformalPathLength U hconst).trans ?_
  have hmd : ∀ t : ℝ, TauCeti.metricDerivative (fun _ : ℝ ↦ x) t = 0 := fun _ ↦
    TauCeti.metricDerivative_eq_of_tendsto (by simp)
  simp [conformalPathLength, hmd]

/-- Conformal distance is symmetric. -/
theorem conformalDist_comm (U : X → ℝ) (x y : X) : conformalDist U x y = conformalDist U y x := by
  simp only [conformalDist]
  congr 1; ext L
  exact ⟨fun ⟨γ, hγ, hL⟩ ↦ ⟨fun t ↦ γ (1 - t), hγ.reverse, hL ▸ conformalPathLength_reverse U γ⟩,
    fun ⟨γ, hγ, hL⟩ ↦ ⟨fun t ↦ γ (1 - t), hγ.reverse, hL ▸ conformalPathLength_reverse U γ⟩⟩

private lemma exp_mul_dist_le_conformalPathLength {U : X → ℝ} (hU : Continuous U) {γ : ℝ → X}
    {x y : X} (hγ : IsACJoining γ x y) {t₀ B : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hB : ∀ t ∈ Icc 0 t₀, B ≤ -U (γ t)) :
    Real.exp B * dist (γ 0) (γ t₀) ≤ conformalPathLength U γ := by
  have hint_all := intervalIntegrable_conformalIntegrand hU hγ.1
  have ht₀_uIcc : t₀ ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hsub₁ : uIcc 0 t₀ ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc left_mem_uIcc ht₀_uIcc
  have hsub₂ : uIcc t₀ 1 ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc ht₀_uIcc right_mem_uIcc
  have h_on : ∀ t ∈ Icc 0 t₀, Real.exp B * (TauCeti.metricDerivative γ t).toReal ≤
      Real.exp (-U (γ t)) * (TauCeti.metricDerivative γ t).toReal := fun t ht ↦
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hB t ht)) ENNReal.toReal_nonneg
  have hsplit : conformalPathLength U γ =
      (∫ t in (0 : ℝ)..t₀, Real.exp (-U (γ t)) * (TauCeti.metricDerivative γ t).toReal) +
      (∫ t in t₀..1, Real.exp (-U (γ t)) * (TauCeti.metricDerivative γ t).toReal) := by
    rw [conformalPathLength, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set hsub₁) (hint_all.mono_set hsub₂)]
  have htail : 0 ≤ ∫ t in t₀..1, Real.exp (-U (γ t)) * (TauCeti.metricDerivative γ t).toReal :=
    intervalIntegral.integral_nonneg ht₀.2 fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  calc
    Real.exp B * dist (γ 0) (γ t₀)
      ≤ Real.exp B * ∫ t in (0 : ℝ)..t₀, (TauCeti.metricDerivative γ t).toReal :=
        mul_le_mul_of_nonneg_left
          (dist_le_integral_metricDerivative hγ.1 left_mem_uIcc ht₀_uIcc ht₀.1) (Real.exp_pos _).le
    _ = ∫ t in (0 : ℝ)..t₀, Real.exp B * (TauCeti.metricDerivative γ t).toReal :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ t in (0 : ℝ)..t₀, Real.exp (-U (γ t)) * (TauCeti.metricDerivative γ t).toReal :=
        intervalIntegral.integral_mono_on ht₀.1
          ((hγ.intervalIntegrable_metricDerivative.mono_set hsub₁).const_mul _)
          (hint_all.mono_set hsub₁) h_on
    _ ≤ conformalPathLength U γ := by linarith [hsplit, htail]

end PseudoMetric

section GeodesicPseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]

/-- In a geodesic space, the set of conformal path lengths joining `x` to `y` is nonempty. -/
theorem nonempty_conformalPathLength_set (U : X → ℝ) (x y : X) :
    {L : ℝ | ∃ γ, IsACJoining γ x y ∧ conformalPathLength U γ = L}.Nonempty :=
  let ⟨γ, hγ⟩ := exists_isACJoining x y; ⟨conformalPathLength U γ, γ, hγ, rfl⟩

/-- In a geodesic space, `c ≤ conformalDist U x y` holds if and only if `c` bounds the conformal
path length of every absolutely continuous curve from `x` to `y` from below. -/
theorem le_conformalDist_iff {U : X → ℝ} {x y : X} {c : ℝ} :
    c ≤ conformalDist U x y ↔ ∀ γ, IsACJoining γ x y → c ≤ conformalPathLength U γ := by
  rw [conformalDist, le_csInf_iff (bddBelow_conformalPathLength_set U x y)
    (nonempty_conformalPathLength_set U x y)]
  exact ⟨fun h γ hγ ↦ h _ ⟨γ, hγ, rfl⟩, fun h _ ⟨γ, hγ, hL⟩ ↦ hL ▸ h γ hγ⟩

/-- Triangle inequality for `conformalDist U` on a geodesic space when `U` is continuous. -/
theorem conformalDist_triangle {U : X → ℝ} (hU : Continuous U) (x y z : X) :
    conformalDist U x z ≤ conformalDist U x y + conformalDist U y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨γ₁, hγ₁, rfl⟩, hlt₁⟩ := (csInf_lt_iff (bddBelow_conformalPathLength_set U x y)
    (nonempty_conformalPathLength_set U x y)).1
      (lt_add_of_pos_right (conformalDist U x y) (half_pos hε))
  obtain ⟨_, ⟨γ₂, hγ₂, rfl⟩, hlt₂⟩ := (csInf_lt_iff (bddBelow_conformalPathLength_set U y z)
    (nonempty_conformalPathLength_set U y z)).1
      (lt_add_of_pos_right (conformalDist U y z) (half_pos hε))
  calc conformalDist U x z ≤ conformalPathLength U (concatCurve γ₁ γ₂) :=
        conformalDist_le_conformalPathLength U (hγ₁.concat hγ₂)
    _ = conformalPathLength U γ₁ + conformalPathLength U γ₂ :=
        conformalPathLength_concat hU hγ₁ hγ₂
    _ ≤ conformalDist U x y + conformalDist U y z + ε := by linarith

private lemma conformalDist_le_exp_mul_dist {U : X → ℝ} (hU : Continuous U) {x y : X} {B : ℝ}
    (hB : ∀ z ∈ Metric.closedBall x (dist x y), -U z ≤ B) :
    conformalDist U x y ≤ Real.exp B * dist x y := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  have hγ_ac := isACJoining_of_isGeodesicSegment hγ
  refine (conformalDist_le_conformalPathLength U hγ_ac).trans ?_
  have hae : (fun t ↦ Real.exp (-U (γ t)) * (TauCeti.metricDerivative γ t).toReal) ≤ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ Real.exp B * dist x y := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [volume.ae_ne 0, volume.ae_ne 1] with t ht0 ht1 ht
    have hmem : γ t ∈ Metric.closedBall x (dist x y) := by
      rw [Metric.mem_closedBall, dist_comm, hγ.dist_source_apply ht]
      exact (mul_le_mul_of_nonneg_right ht.2 dist_nonneg).trans_eq (one_mul _)
    rw [metricDerivative_of_isGeodesicSegment hγ ⟨lt_of_le_of_ne ht.1 ht0.symm,
      lt_of_le_of_ne ht.2 ht1⟩, ENNReal.toReal_ofReal dist_nonneg]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hB (γ t) hmem)) dist_nonneg
  calc conformalPathLength U γ ≤ ∫ _ in (0 : ℝ)..1, Real.exp B * dist x y :=
        intervalIntegral.integral_mono_ae_restrict zero_le_one
          (intervalIntegrable_conformalIntegrand hU hγ_ac.1) intervalIntegrable_const hae
    _ = Real.exp B * dist x y := by simp

/-- When `U` is constant with value `c`, the conformal distance scales the ambient distance by
`e^{-c}`. -/
theorem conformalDist_const (c : ℝ) (x y : X) :
    conformalDist (Function.const X c) x y = Real.exp (-c) * dist x y := by
  refine le_antisymm (conformalDist_le_exp_mul_dist continuous_const fun _ _ ↦ le_rfl) ?_
  rw [le_conformalDist_iff]
  intro γ hγ
  simpa only [hγ.2.1, hγ.2.2] using exp_mul_dist_le_conformalPathLength (U := Function.const X c)
    continuous_const hγ ⟨zero_le_one, le_rfl⟩ fun _ _ ↦ le_rfl

/-- In a geodesic pseudometric space, the ambient distance `dist x y` equals the infimum of
`∫₀¹ |γ'|(t) dt` over all absolutely continuous curves `γ` on `[0, 1]` joining `x` to `y`. -/
theorem dist_eq_sInf_ac_length (x y : X) :
    dist x y = sInf {L : ℝ | ∃ γ, IsACJoining γ x y ∧
      (∫ t in (0 : ℝ)..1, (TauCeti.metricDerivative γ t).toReal) = L} := by
  simpa [conformalDist, conformalPathLength] using (conformalDist_const (X := X) 0 x y).symm

/-- When `U` is constant with value `c`, the conformal ball of radius `r` around `x` equals the
ambient open ball of radius `r * e^c` around `x`. -/
theorem conformalBall_const (c : ℝ) (x : X) (r : ℝ) :
    conformalBall (Function.const X c) x r = Metric.ball x (r * Real.exp c) := by
  ext y
  simp only [mem_conformalBall, conformalDist_const, Metric.mem_ball, Real.exp_neg]
  rw [inv_mul_lt_iff₀ (Real.exp_pos c), mul_comm]

/-! ### Local exit-time bounds and small-ball sandwich -/

/-- Local upper bound on `conformalDist`: if `|U z - U x| ≤ δ` on the closed ball
`closedBall x r₀`, then `conformalDist U x y ≤ e^{-U x + δ} * dist x y` for every
`y ∈ closedBall x r₀`. -/
theorem conformalDist_le_of_closedBall {U : X → ℝ} (hU : Continuous U) {x y : X} {r₀ δ : ℝ}
    (hbound : ∀ z ∈ Metric.closedBall x r₀, |U z - U x| ≤ δ) (hy : y ∈ Metric.closedBall x r₀) :
    conformalDist U x y ≤ Real.exp (-U x + δ) * dist x y := by
  refine conformalDist_le_exp_mul_dist hU fun z hz ↦ ?_
  have hz' : z ∈ Metric.closedBall x r₀ :=
    Metric.closedBall_subset_closedBall (by rwa [Metric.mem_closedBall'] at hy) hz
  linarith [(abs_sub_le_iff.1 (hbound z hz')).2]

/-- Global exit-time lower bound on `conformalDist`: if `r₀ > 0` and `|U z - U x| ≤ δ` on
`closedBall x r₀`, then `e^{-U x - δ} * min (dist x y) r₀ ≤ conformalDist U x y` for *every*
`y : X` (whether inside or outside the ball). -/
theorem le_conformalDist_min_of_closedBall {U : X → ℝ} (hU : Continuous U) {x : X} (y : X)
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hbound : ∀ z ∈ Metric.closedBall x r₀, |U z - U x| ≤ δ) :
    Real.exp (-U x - δ) * min (dist x y) r₀ ≤ conformalDist U x y := by
  rw [le_conformalDist_iff]
  intro γ hγ
  let d : ℝ → ℝ := fun t ↦ dist (γ t) x
  have hd_cont : ContinuousOn d (Icc 0 1) :=
    continuous_dist.comp_continuousOn (hγ.continuousOn.prodMk continuousOn_const)
  have hd0 : d 0 = 0 := by simp [d, hγ.2.1]
  by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, d t ≤ r₀
  · calc
      Real.exp (-U x - δ) * min (dist x y) r₀
        ≤ Real.exp (-U x - δ) * dist (γ 0) (γ 1) := by
          rw [hγ.2.1, hγ.2.2]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
      _ ≤ conformalPathLength U γ :=
          exp_mul_dist_le_conformalPathLength hU hγ ⟨zero_le_one, le_rfl⟩ fun t ht ↦ by
            linarith [(abs_sub_le_iff.1 (hbound (γ t) (hall t ht))).1]
  · push Not at hall
    obtain ⟨t₁, ht₁_mem, ht₁_gt⟩ := hall
    let A : Set ℝ := Icc (0 : ℝ) 1 ∩ d ⁻¹' Ici r₀
    have hA_closed : IsClosed A :=
      hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hA_bdd : BddBelow A := ⟨0, fun t ht ↦ ht.1.1⟩
    let t_star := sInf A
    have ht_star_mem : t_star ∈ A := hA_closed.csInf_mem ⟨t₁, ht₁_mem, ht₁_gt.le⟩ hA_bdd
    have ht_star_Icc : t_star ∈ Icc (0 : ℝ) 1 := ht_star_mem.1
    have hd_star_eq : d t_star = r₀ := by
      refine le_antisymm ?_ ht_star_mem.2
      by_contra h_not_le
      have hgt : r₀ < d t_star := lt_of_not_ge h_not_le
      obtain ⟨s, hs_Icc, hds⟩ := intermediate_value_Icc ht_star_Icc.1
        (hd_cont.mono (Icc_subset_Icc_right ht_star_Icc.2)) ⟨by linarith [hd0], hgt.le⟩
      have hs_eq : s = t_star := le_antisymm hs_Icc.2
        (csInf_le hA_bdd ⟨⟨hs_Icc.1, hs_Icc.2.trans ht_star_Icc.2⟩, hds.symm.le⟩)
      subst hs_eq; exact hgt.ne hds.symm
    have hd_le_on : ∀ t ∈ Icc 0 t_star, d t ≤ r₀ := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hd_star_eq.le
      · by_contra h_not_le
        exact not_le_of_gt hlt (csInf_le hA_bdd
          ⟨⟨ht.1, hlt.le.trans ht_star_Icc.2⟩, (lt_of_not_ge h_not_le).le⟩)
    calc
      Real.exp (-U x - δ) * min (dist x y) r₀
        ≤ Real.exp (-U x - δ) * dist (γ 0) (γ t_star) := by
          rw [hγ.2.1, dist_comm x (γ t_star)]
          change Real.exp (-U x - δ) * min (dist x y) r₀ ≤ Real.exp (-U x - δ) * d t_star
          rw [hd_star_eq]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
      _ ≤ conformalPathLength U γ :=
          exp_mul_dist_le_conformalPathLength hU hγ ht_star_Icc fun t ht ↦ by
            linarith [(abs_sub_le_iff.1 (hbound (γ t) (hd_le_on t ht))).1]

/-- **Small-ball sandwich for conformal balls.** In a geodesic pseudometric space with continuous
potential `U`, for every center `x` and tolerance `δ > 0` there exists `R₀ > 0` such that for all
`0 < r < R₀`,
`Metric.ball x (r * e^{U x - δ}) ⊆ conformalBall U x r ⊆ Metric.ball x (r * e^{U x + δ})`. -/
theorem conformalBall_subset_and_subset {U : X → ℝ} (hU : Continuous U) (x : X) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ R₀ > 0, ∀ r, 0 < r → r < R₀ →
      Metric.ball x (r * Real.exp (U x - δ)) ⊆ conformalBall U x r ∧
        conformalBall U x r ⊆ Metric.ball x (r * Real.exp (U x + δ)) := by
  obtain ⟨r₁, hr₁, hball⟩ := Metric.continuousAt_iff.1 hU.continuousAt δ hδ
  let r₀ := r₁ / 2
  have hr₀ : 0 < r₀ := half_pos hr₁
  have hbound : ∀ z ∈ Metric.closedBall x r₀, |U z - U x| ≤ δ := fun z hz ↦
    (Real.dist_eq (U z) (U x) ▸ hball (lt_of_le_of_lt hz (half_lt_self hr₁))).le
  refine ⟨r₀ * Real.exp (-U x - δ), mul_pos hr₀ (Real.exp_pos _), fun r hr hrR₀ ↦ ?_⟩
  have hr_lt_r₀ : r * Real.exp (U x + δ) < r₀ := by
    calc r * Real.exp (U x + δ) < (r₀ * Real.exp (-U x - δ)) * Real.exp (U x + δ) :=
          mul_lt_mul_of_pos_right hrR₀ (Real.exp_pos _)
      _ = r₀ * Real.exp ((-U x - δ) + (U x + δ)) := by rw [mul_assoc, ← Real.exp_add]
      _ = r₀ := by ring_nf; simp
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [Metric.mem_ball] at hy
    have hr_exp : r * Real.exp (U x - δ) < r₀ :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hr.le).trans_lt hr_lt_r₀
    rw [mem_conformalBall, conformalDist_comm]
    calc conformalDist U x y ≤ Real.exp (-U x + δ) * dist x y :=
          conformalDist_le_of_closedBall hU hbound (hy.trans hr_exp).le
      _ = Real.exp (-U x + δ) * dist y x := by rw [dist_comm]
      _ < Real.exp (-U x + δ) * (r * Real.exp (U x - δ)) :=
          mul_lt_mul_of_pos_left hy (Real.exp_pos _)
      _ = r * (Real.exp (-U x + δ) * Real.exp (U x - δ)) := by ring
      _ = r := by rw [← Real.exp_add]; ring_nf; simp
  · rw [mem_conformalBall, conformalDist_comm] at hy
    have hlow := le_conformalDist_min_of_closedBall hU y hr₀ hbound
    have hmin_lt : min (dist x y) r₀ < r * Real.exp (U x + δ) := by
      have hmul := mul_lt_mul_of_pos_right (hlow.trans_lt hy) (Real.exp_pos (U x + δ))
      calc min (dist x y) r₀
          = min (dist x y) r₀ * Real.exp ((-U x - δ) + (U x + δ)) := by ring_nf; simp
        _ = (Real.exp (-U x - δ) * min (dist x y) r₀) * Real.exp (U x + δ) := by
            rw [Real.exp_add]; ring
        _ < r * Real.exp (U x + δ) := hmul
    have hdist_lt_r₀ : dist x y < r₀ := by
      by_contra h_ge; linarith [min_eq_right (not_lt.1 h_ge)]
    rw [min_eq_left hdist_lt_r₀.le] at hmin_lt
    rwa [Metric.mem_ball, dist_comm]

/-- Open sets in `(X, d₀)` coincide with open sets defined by `conformalDist U` balls when `U`
is continuous and `(X, d₀)` is a geodesic space. -/
theorem isOpen_iff_conformalDist {U : X → ℝ} (hU : Continuous U) (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, conformalDist U x y < ε → y ∈ s := by
  rw [Metric.isOpen_iff]
  refine ⟨fun hs x hx ↦ ?_, fun hs x hx ↦ ?_⟩
  · obtain ⟨r₁, hr₁, hsub⟩ := hs x hx
    obtain ⟨R₀, hR₀, hsand⟩ := conformalBall_subset_and_subset hU x zero_lt_one
    let ε := min (R₀ / 2) (r₁ * Real.exp (-U x - 1))
    have hε : 0 < ε := lt_min (half_pos hR₀) (mul_pos hr₁ (Real.exp_pos _))
    have hε_lt : ε < R₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR₀)
    refine ⟨ε, hε, fun y hy ↦ hsub ?_⟩
    refine Metric.ball_subset_ball ?_
      ((hsand ε hε hε_lt).2 (by rwa [mem_conformalBall, conformalDist_comm]))
    calc ε * Real.exp (U x + 1)
        ≤ (r₁ * Real.exp (-U x - 1)) * Real.exp (U x + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ = r₁ * Real.exp ((-U x - 1) + (U x + 1)) := by rw [mul_assoc, ← Real.exp_add]
      _ = r₁ := by ring_nf; simp
  · obtain ⟨ε, hε, hsub⟩ := hs x hx
    obtain ⟨R₀, hR₀, hsand⟩ := conformalBall_subset_and_subset hU x zero_lt_one
    let ε' := min ε (R₀ / 2)
    have hε' : 0 < ε' := lt_min hε (half_pos hR₀)
    have hε'_lt : ε' < R₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR₀)
    refine ⟨ε' * Real.exp (U x - 1), mul_pos hε' (Real.exp_pos _), fun y hy ↦ ?_⟩
    have hy_cball : y ∈ conformalBall U x ε' := (hsand ε' hε' hε'_lt).1 hy
    rw [mem_conformalBall, conformalDist_comm] at hy_cball
    exact hsub y (hy_cball.trans_le (min_le_left _ _))

/-- Explicit global bi-Lipschitz bounds on `conformalDist U` when `|U z| ≤ M` everywhere:
`e^{-M} * dist x y ≤ conformalDist U x y ≤ e^M * dist x y`. -/
theorem conformalDist_le_and_le_of_abs_le {U : X → ℝ} (hU : Continuous U) {M : ℝ}
    (hM : ∀ z : X, |U z| ≤ M) (x y : X) :
    Real.exp (-M) * dist x y ≤ conformalDist U x y ∧
      conformalDist U x y ≤ Real.exp M * dist x y := by
  refine ⟨le_conformalDist_iff.2 fun γ hγ ↦ ?_,
    conformalDist_le_exp_mul_dist hU fun z _ ↦ by linarith [(abs_le.1 (hM z)).1]⟩
  simpa only [hγ.2.1, hγ.2.2] using exp_mul_dist_le_conformalPathLength hU hγ ⟨zero_le_one, le_rfl⟩
    fun t _ ↦ neg_le_neg (abs_le.1 (hM (γ t))).2

/-- Global bi-Lipschitz equivalence between `conformalDist U` and `dist` when `U` is globally
bounded (`∃ M, ∀ x, |U x| ≤ M`). -/
theorem exists_biLipschitz_conformalDist_of_bdd {U : X → ℝ} (hU : Continuous U)
    (hM : ∃ M, ∀ x : X, |U x| ≤ M) :
    ∃ C > 0, ∀ x y : X,
      C⁻¹ * dist x y ≤ conformalDist U x y ∧ conformalDist U x y ≤ C * dist x y := by
  obtain ⟨M, hM⟩ := hM
  refine ⟨Real.exp |M|, Real.exp_pos |M|, fun x y ↦ ?_⟩
  rw [← Real.exp_neg]
  exact conformalDist_le_and_le_of_abs_le hU (fun z ↦ (hM z).trans (le_abs_self M)) x y

/-- Global bi-Lipschitz equivalence between `conformalDist U` and `dist` when `Set.range U` is
bounded in the bornology of `ℝ`. -/
theorem exists_biLipschitz_conformalDist_of_isBounded_range {U : X → ℝ} (hU : Continuous U)
    (hU_bdd : Bornology.IsBounded (Set.range U)) :
    ∃ C > 0, ∀ x y : X,
      C⁻¹ * dist x y ≤ conformalDist U x y ∧ conformalDist U x y ≤ C * dist x y := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hU_bdd
  exact exists_biLipschitz_conformalDist_of_bdd hU
    ⟨M, fun x ↦ Real.norm_eq_abs (U x) ▸ hM (U x) ⟨x, rfl⟩⟩

end GeodesicPseudoMetric

/-! ### Compatible `MetricSpace` structure -/

section GeodesicMetric

variable {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]

/-- On a geodesic metric space with continuous potential `U`, `conformalDist U` separates
distinct points. -/
theorem eq_of_conformalDist_eq_zero {U : X → ℝ} (hU : Continuous U) {x y : X}
    (hxy : conformalDist U x y = 0) : x = y := by
  obtain ⟨r₁, hr₁, hball⟩ := Metric.continuousAt_iff.1 hU.continuousAt 1 zero_lt_one
  let r₀ := r₁ / 2
  have hr₀ : 0 < r₀ := half_pos hr₁
  have hbound : ∀ z ∈ Metric.closedBall x r₀, |U z - U x| ≤ 1 := fun z hz ↦
    (Real.dist_eq (U z) (U x) ▸ hball (lt_of_le_of_lt hz (half_lt_self hr₁))).le
  have hlow := le_conformalDist_min_of_closedBall hU y hr₀ hbound
  rw [hxy] at hlow
  have hmin_eq : min (dist x y) r₀ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hlow (Real.exp_pos _)) (le_min dist_nonneg hr₀.le)
  rcases min_choice (dist x y) r₀ with h_eq | h_eq
  · exact dist_eq_zero.1 (h_eq ▸ hmin_eq)
  · linarith [h_eq ▸ hmin_eq]

/-- The conformally reweighted `MetricSpace X` structure associated with `U : X → ℝ` on a geodesic
metric space, constructed via `MetricSpace.ofDistTopology` so that its underlying
`TopologicalSpace X` coincides definitionally with the ambient topology. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
noncomputable def conformalMetricSpace {U : X → ℝ} (hU : Continuous U) : MetricSpace X :=
  MetricSpace.ofDistTopology (conformalDist U) (conformalDist_self U) (conformalDist_comm U)
    (conformalDist_triangle hU) (isOpen_iff_conformalDist hU)
    (fun _ _ ↦ eq_of_conformalDist_eq_zero hU)

/-- The topology of `conformalMetricSpace hU` is definitionally equal to the ambient topology. -/
theorem conformalMetricSpace_toTopologicalSpace {U : X → ℝ} (hU : Continuous U) :
    (conformalMetricSpace hU).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace X) := rfl

/-- The distance of `conformalMetricSpace hU` is definitionally `conformalDist U`. -/
@[simp]
theorem conformalMetricSpace_dist {U : X → ℝ} (hU : Continuous U) :
    @dist X (conformalMetricSpace hU).toDist = conformalDist U := rfl

/-- Open balls in `conformalMetricSpace hU` coincide definitionally with `conformalBall U`. -/
@[simp]
theorem conformalMetricSpace_ball {U : X → ℝ} (hU : Continuous U) (x : X) (r : ℝ) :
    @Metric.ball X (conformalMetricSpace hU).toPseudoMetricSpace x r = conformalBall U x r := rfl

end GeodesicMetric

/-! ### Exact one-dimensional formula on `ℝ` -/

/-- On `ℝ`, the conformal distance `conformalDist U a b` equals the absolute value of the definite
integral `|∫ t in a..b, exp (-U t)|`. -/
theorem conformalDist_real_eq_abs_integral {U : ℝ → ℝ} (hU : Continuous U) (a b : ℝ) :
    conformalDist U a b = |∫ t in a..b, Real.exp (-U t)| := by
  wlog hab : a ≤ b generalizing a b
  · rw [conformalDist_comm, this b a (le_of_not_ge hab), intervalIntegral.integral_symm b a,
      abs_neg]
  let g : ℝ → ℝ := fun u ↦ Real.exp (-U u)
  have hg : Continuous g := Real.continuous_exp.comp hU.neg
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · let γ : ℝ → ℝ := AffineMap.lineMap a b
      have hγ_geo : TauCeti.IsGeodesicSegment γ a b := TauCeti.isGeodesicSegment_lineMap a b
      refine (conformalDist_le_conformalPathLength U
        (isACJoining_of_isGeodesicSegment hγ_geo)).trans_eq ?_
      have hba : 0 < b - a := sub_pos.2 hlt
      have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
          Real.exp (-U (γ t)) * (TauCeti.metricDerivative γ t).toReal =
            (b - a) * g ((b - a) * t + a) := by
        filter_upwards [volume.ae_ne 1] with t ht1 ht
        rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
        rw [metricDerivative_of_isGeodesicSegment hγ_geo ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩,
          ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq, abs_sub_comm, abs_of_pos hba]
        simp only [γ, g, AffineMap.lineMap_apply_module']; ring_nf
      rw [conformalPathLength, intervalIntegral.integral_congr_ae hae,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add g hba.ne' a]
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul,
        mul_inv_cancel_left₀ hba.ne']
      exact (abs_of_nonneg (intervalIntegral.integral_nonneg hab
        fun _ _ ↦ (Real.exp_pos _).le)).symm
  · rw [le_conformalDist_iff]
    intro γ hγ
    let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, g u
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (g x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
        (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt
    have hF_sub : |∫ t in a..b, g t| = dist (F (γ 0)) (F (γ 1)) := by
      rw [hγ.2.1, hγ.2.2, Real.dist_eq, abs_sub_comm]; congr 1
      exact (intervalIntegral.integral_interval_sub_left
        (hg.intervalIntegrable 0 b) (hg.intervalIntegrable 0 a)).symm
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
      (isCompact_uIcc.image_of_continuousOn hγ.1.continuousOn').isBounded
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℝ) R).exists_bound_of_continuousOn hg.continuousOn
    have hF_lip : LipschitzOnWith (Real.toNNReal K) F (Metric.closedBall 0 R) :=
      (convex_closedBall (0 : ℝ) R).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun x _ ↦ (hF_deriv x).hasDerivWithinAt) fun x hx ↦
        NNReal.coe_le_coe.1 ((coe_nnNorm (g x)).trans_le
          ((hK x hx).trans (Real.le_coe_toNNReal K)))
    have hmaps : MapsTo γ (uIcc 0 1) (Metric.closedBall 0 R) := fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hR (γ t) ⟨t, ht, rfl⟩
    have hFγ_ac : AbsolutelyContinuousOnInterval (F ∘ γ) 0 1 :=
      hF_lip.comp_absolutelyContinuousOnInterval hmaps hγ.1
    have hae_eq : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
        (TauCeti.metricDerivative (F ∘ γ) t).toReal =
          Real.exp (-U (γ t)) * (TauCeti.metricDerivative γ t).toReal := by
      filter_upwards [hγ.1.ae_differentiableAt] with t ht_diff ht_mem
      have hd := ht_diff (uIoc_subset_uIcc ht_mem)
      rw [((hF_deriv (γ t)).comp t hd.hasDerivAt).metricDerivative_eq,
        hd.hasDerivAt.metricDerivative_eq, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _),
        abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |∫ t in a..b, Real.exp (-U t)| = dist ((F ∘ γ) 0) ((F ∘ γ) 1) := hF_sub
      _ ≤ ∫ t in (0 : ℝ)..1, (TauCeti.metricDerivative (F ∘ γ) t).toReal :=
          dist_le_integral_metricDerivative hFγ_ac left_mem_uIcc right_mem_uIcc zero_le_one
      _ = conformalPathLength U γ := intervalIntegral.integral_congr_ae hae_eq

end ConformalMetric
end Papers.arxiv_2510_10591
end
