module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Luschgy, Gilles Pagès, "Locally
   Optimal Functional Quantization", arXiv:2504.08681, https://arxiv.org/abs/2504.08681.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08681.VoronoiAndDistortion
public import PaperLib.MeasureTheory.Integral.GelfandIntegral

import PaperLib.Analysis.NormedSpace.Smoothness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gâteaux Differentiability of the $L^r$-Distortion Function and $L^r$-Stationary Quantizers

This module formalizes Proposition 1.3 and Definition 1.4 of Harald Luschgy and Gilles Pagès,
*Locally Optimal Functional Quantization* (`arXiv:2504.08681`, compiled `main.tex` lines
188–207), expressing the Gâteaux gradient of the $L^r$-distortion function $G_{r,n}^P$ via
Gelfand integrals in `WeakDual ℝ E` and defining $L^r$-stationary $n$-quantizers.

## Main declarations

- `Papers.arxiv_2504_08681.normDerivIntegrand`,
  `Papers.arxiv_2504_08681.normDerivIntegrand_isWeakStarScalarlyIntegrable`:
  the `WeakDual ℝ E`-valued integrand
  $x \mapsto \lVert x - a \rVert^{r - 1} \nabla \lVert \cdot \rVert(a - x)$ and its weak-$*$ scalar
  integrability under almost-everywhere Gâteaux differentiability of the norm.
- `Papers.arxiv_2504_08681.distortionGradComponent`,
  `Papers.arxiv_2504_08681.distortionGrad`:
  the Gelfand-integral gradient components and the induced dual functional on $E^n$ via the duality
  $(E^n)^* = (E^*)^n$.
- `Papers.arxiv_2504_08681.hasGateauxDerivAt_distortion`,
  `Papers.arxiv_2504_08681.hasGateauxDerivAt_distortion_of_one_lt`,
  `Papers.arxiv_2504_08681.hasGateauxDerivAt_distortion_one`,
  `Papers.arxiv_2504_08681.hasGateauxDerivAt_distortion_one_point`:
  Gâteaux differentiability of $G_{r,n}^P$ at admissible $n$-tuples for $r > 1$ and $r = 1$ (and for
  $n = 1$ at any point).
- `Papers.arxiv_2504_08681.IsStationaryQuantizer`:
  Definition 1.4 of an $L^r$-stationary $n$-quantizer for $P$.

## Source correspondence

- `main.tex` (`arXiv:2504.08681`, compiled lines 188–207):
  - Proposition 1.3 (`r > 1`, `r = 1`, and `(E^n)^* = (E^*)^n` pairing):
    `normDerivIntegrand`, `normDerivIntegrand_isWeakStarScalarlyIntegrable`,
    `distortionGradComponent`, `distortionGradComponent_eq_openVoronoiCell`, `distortionGrad`,
    `hasGateauxDerivAt_distortion`, `hasGateauxDerivAt_distortion_of_one_lt`,
    `hasGateauxDerivAt_distortion_one`, `hasGateauxDerivAt_distortion_one_point`.
  - Definition 1.4: `IsStationaryQuantizer`,
    `isStationaryQuantizer_def`, `isStationaryQuantizer_iff`,
    `isStationaryQuantizer_iff_forall_integral_eq_zero`,
    `isStationaryQuantizer_of_isLocalMin_of_isAdmissible`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_08681

/-! ### Weak-$*$ Integrand and Gelfand Integrability -/

section Integrand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `WeakDual ℝ E`-valued integrand
$x \mapsto \lVert x - a \rVert^{r - 1} \nabla \lVert \cdot \rVert(a - x)$ appearing in the Gelfand
integral formula for $\nabla G_{r,n}^P$. -/
noncomputable def normDerivIntegrand (r : ℝ) (a x : E) : WeakDual ℝ E :=
  ‖x - a‖ ^ (r - 1) • StrongDual.toWeakDual (gateauxDeriv ℝ (norm : E → ℝ) (a - x))

/-- Definitional unfolding of `normDerivIntegrand`. -/
lemma normDerivIntegrand_def (r : ℝ) (a x : E) :
    normDerivIntegrand r a x =
      ‖x - a‖ ^ (r - 1) • StrongDual.toWeakDual (gateauxDeriv ℝ (norm : E → ℝ) (a - x)) := by
  rfl

/-- Pointwise evaluation of `normDerivIntegrand r a x` at $v \in E$. -/
@[simp, grind =]
lemma normDerivIntegrand_apply (r : ℝ) (a x v : E) :
    normDerivIntegrand r a x v = ‖x - a‖ ^ (r - 1) * gateauxDeriv ℝ (norm : E → ℝ) (a - x) v := by
  rfl

private lemma gateauxDeriv_norm_eq_normTangentPos {u v : E}
    (hu : GateauxDifferentiableAt ℝ (norm : E → ℝ) u) :
    gateauxDeriv ℝ (norm : E → ℝ) u v = NormedSpace.normTangentPos u v := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ ‖u + t • v‖)
      (gateauxDeriv ℝ (norm : E → ℝ) u v) 0 := hu.hasGateauxDerivAt v
  have hslope_right :
      Tendsto (fun t : ℝ ↦ (‖u + t • v‖ - ‖u‖) / t) (𝓝[>] 0)
        (𝓝 (gateauxDeriv ℝ (norm : E → ℝ) u v)) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
    have hs := (hasDerivAt_iff_tendsto_slope_zero.1 hderiv).mono_left (nhdsWithin_mono 0 hsub)
    refine hs.congr fun t ↦ ?_
    simp [div_eq_inv_mul]
  exact tendsto_nhds_unique hslope_right (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero u v)

private lemma measurable_normTangentPos_sub [MeasurableSpace E] [OpensMeasurableSpace E]
    (a v : E) :
    Measurable (fun x : E ↦ NormedSpace.normTangentPos (a - x) v) := by
  let g : ℕ → E → ℝ := fun k x ↦
    (‖(a - x) + (((k : ℝ) + 1)⁻¹) • v‖ - ‖a - x‖) * ((k : ℝ) + 1)
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ by
    refine Continuous.measurable ?_
    exact (((continuous_const.sub continuous_id).add continuous_const).norm.sub
      (continuous_const.sub continuous_id).norm).mul continuous_const
  have hlim : ∀ x : E, Tendsto (fun k : ℕ ↦ g k x) atTop
      (𝓝 (NormedSpace.normTangentPos (a - x) v)) := by
    intro x
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun k ↦ by simp),
        Eventually.of_forall fun k ↦ inv_pos.2 (by positivity)⟩
    refine ((NormedSpace.tendsto_norm_sub_div_nhdsGT_zero (a - x) v).comp hinv).congr
      fun k ↦ ?_
    simp [g, div_eq_mul_inv]
  exact measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.2 hlim)

private lemma rpow_sub_one_le_one_add_rpow {s r : ℝ} (hs : 0 ≤ s) (hr : 1 ≤ r) :
    s ^ (r - 1) ≤ 1 + s ^ r := by
  rcases le_total s 1 with hs1 | hs1
  · have hle1 : s ^ (r - 1) ≤ 1 := by
      have hr1 : 0 ≤ r - 1 := sub_nonneg.2 hr
      simpa [Real.one_rpow] using Real.rpow_le_rpow hs hs1 hr1
    linarith [Real.rpow_nonneg hs r]
  · have hle : s ^ (r - 1) ≤ s ^ r := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    linarith

/-- Under $r \ge 1$, $\int \lVert x \rVert^r \, dP(x) < \infty$, and $P$-a.e. Gâteaux
differentiability of the norm at $a - x$ on $E \setminus \{a\}$, `normDerivIntegrand r a` is
weak-$*$ scalarly integrable over $C \setminus \{a\}$ for every $C \subseteq E$. -/
theorem normDerivIntegrand_isWeakStarScalarlyIntegrable [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure E} [IsFiniteMeasure P] {r : ℝ} (hr : 1 ≤ r) {a : E}
    (hsmooth : ∀ᵐ x ∂(P.restrict {a}ᶜ), GateauxDifferentiableAt ℝ (norm : E → ℝ) (a - x))
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) (C : Set E) :
    IsWeakStarScalarlyIntegrable (normDerivIntegrand r a) (P.restrict (C \ {a})) := by
  intro v
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hae_sub : ∀ᵐ x ∂(P.restrict (C \ {a})), GateauxDifferentiableAt ℝ (norm : E → ℝ) (a - x) :=
    ae_mono (Measure.restrict_mono (Set.sdiff_subset_compl C {a}) le_rfl) hsmooth
  have hae_eq :
      (fun x : E ↦ normDerivIntegrand r a x v) =ᵐ[P.restrict (C \ {a})]
        fun x : E ↦ ‖x - a‖ ^ (r - 1) * NormedSpace.normTangentPos (a - x) v := by
    filter_upwards [hae_sub] with x hx
    rw [normDerivIntegrand_apply, gateauxDeriv_norm_eq_normTangentPos hx]
  have hmeas_rhs : Measurable (fun x : E ↦
      ‖x - a‖ ^ (r - 1) * NormedSpace.normTangentPos (a - x) v) :=
    (((continuous_id.sub continuous_const).norm).measurable.pow_const (r - 1)).mul
      (measurable_normTangentPos_sub a v)
  have hmeas : AEStronglyMeasurable (fun x : E ↦ normDerivIntegrand r a x v)
      (P.restrict (C \ {a})) :=
    hmeas_rhs.aestronglyMeasurable.congr hae_eq.symm
  have hdom_P : Integrable (fun x : E ↦ (1 + ‖x - a‖ ^ r) * ‖v‖) P :=
    ((integrable_const (1 : ℝ)).add
      (integrable_norm_sub_rpow_of_integrable hr_pos hInt a)).mul_const ‖v‖
  refine hdom_P.integrableOn.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, normDerivIntegrand_apply, abs_mul]
  have hnorm_gd : |gateauxDeriv ℝ (norm : E → ℝ) (a - x) v| ≤ ‖v‖ := by
    calc |gateauxDeriv ℝ (norm : E → ℝ) (a - x) v|
      _ = ‖gateauxDeriv ℝ (norm : E → ℝ) (a - x) v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖gateauxDeriv ℝ (norm : E → ℝ) (a - x)‖ * ‖v‖ :=
          (gateauxDeriv ℝ (norm : E → ℝ) (a - x)).le_opNorm v
      _ ≤ 1 * ‖v‖ :=
          mul_le_mul_of_nonneg_right (norm_gateauxDeriv_norm_le_one (a - x)) (norm_nonneg v)
      _ = ‖v‖ := one_mul ‖v‖
  calc |‖x - a‖ ^ (r - 1)| * |gateauxDeriv ℝ (norm : E → ℝ) (a - x) v|
    _ = ‖x - a‖ ^ (r - 1) * |gateauxDeriv ℝ (norm : E → ℝ) (a - x) v| := by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    _ ≤ ‖x - a‖ ^ (r - 1) * ‖v‖ :=
        mul_le_mul_of_nonneg_left hnorm_gd (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ (1 + ‖x - a‖ ^ r) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (rpow_sub_one_le_one_add_rpow (norm_nonneg _) hr)
          (norm_nonneg v)

end Integrand

/-! ### Distortion Gradient via Gelfand Integrals -/

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]

/-- The $i$-th component of the Gâteaux gradient of $G_{r,n}^P$ in `WeakDual ℝ E`:
$r \int_{C_{a} \setminus \{a\}} \lVert x - a \rVert^{r - 1}
\nabla \lVert \cdot \rVert(a - x) \, dP(x)$. -/
noncomputable def distortionGradComponent (P : Measure E) (r : ℝ) (C : E → Set E) (a : E) :
    WeakDual ℝ E :=
  r • setGelfandIntegral P (normDerivIntegrand r a) (C a \ {a})

/-- Definitional unfolding of `distortionGradComponent`. -/
lemma distortionGradComponent_def (P : Measure E) (r : ℝ) (C : E → Set E) (a : E) :
    distortionGradComponent P r C a =
      r • setGelfandIntegral P (normDerivIntegrand r a) (C a \ {a}) := by
  rfl

/-- Pointwise evaluation of `distortionGradComponent`. -/
@[simp, grind =]
lemma distortionGradComponent_apply (P : Measure E) (r : ℝ) (C : E → Set E) (a v : E) :
    distortionGradComponent P r C a v =
      r * setGelfandIntegral P (normDerivIntegrand r a) (C a \ {a}) v := by
  rfl

/-- The full Gâteaux gradient of $G_{r,n}^P$ at $a \in E^n$ as an element of
$(E^n)^* \cong (E^*)^n$, pairing with $v \in E^n$ by summing the componentwise Gelfand integrals
evaluated at $v_i$. -/
noncomputable def distortionGrad (P : Measure E) (r : ℝ) (n : ℕ) (C : E → Set E)
    (a : Fin n → E) : StrongDual ℝ (Fin n → E) :=
  ∑ i : Fin n,
    (WeakDual.toStrongDual (distortionGradComponent P r C (a i))).comp
      (ContinuousLinearMap.proj i)

/-- Definitional unfolding of `distortionGrad`. -/
lemma distortionGrad_def (P : Measure E) (r : ℝ) (n : ℕ) (C : E → Set E) (a : Fin n → E) :
    distortionGrad P r n C a =
      ∑ i : Fin n,
        (WeakDual.toStrongDual (distortionGradComponent P r C (a i))).comp
          (ContinuousLinearMap.proj i) := by
  rfl

/-- Pointwise evaluation of `distortionGrad` on a direction $v \in E^n$. -/
@[simp, grind =]
lemma distortionGrad_apply (P : Measure E) (r : ℝ) (n : ℕ) (C : E → Set E) (a v : Fin n → E) :
    distortionGrad P r n C a v = ∑ i : Fin n, distortionGradComponent P r C (a i) (v i) := by
  rw [distortionGrad_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-- For a $P$-admissible $n$-tuple $a \in E^n$, `distortionGradComponent` does not depend on the
choice of Voronoi partition $\{C_b : b \in \mathrm{range}(a)\}$ and coincides with integrating over
the open Voronoi cell $W_{a_i}(\mathrm{range}(a)) \setminus \{a_i\}$. -/
theorem distortionGradComponent_eq_openVoronoiCell [OpensMeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {n : ℕ} {a : Fin n → E} (ha : IsAdmissibleTuple P a)
    {C : E → Set E} (hC : IsVoronoiPartition (Set.range a) C) (r : ℝ) (i : Fin n) :
    distortionGradComponent P r C (a i) =
      distortionGradComponent P r (Metric.openVoronoiCell (Set.range a)) (a i) := by
  rw [distortionGradComponent_def, distortionGradComponent_def]
  congr 1
  let W : Set E := Metric.openVoronoiCell (Set.range a) (a i)
  have hW_sub : W ⊆ C (a i) := hC.openVoronoiCell_subset (Set.mem_range_self i)
  have hdiff_null : P (C (a i) \ W) = 0 := ha.measure_openVoronoiCell_diff hC i
  have hsub_null : P ((C (a i) \ {a i}) \ (W \ {a i})) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hdiff_null
    exact ⟨hx.1.1, fun hxW ↦ hx.2 ⟨hxW, hx.1.2⟩⟩
  have hW_sub' : W \ {a i} ⊆ C (a i) \ {a i} := Set.sdiff_subset_sdiff_left hW_sub
  have hae_set : (C (a i) \ {a i} : Set E) =ᵐ[P] (W \ {a i} : Set E) := by
    rw [ae_eq_set]
    refine ⟨hsub_null, measure_mono_null (fun x hx ↦ False.elim (hx.2 (hW_sub' hx.1)))
      measure_empty⟩
  rw [setGelfandIntegral_def, setGelfandIntegral_def, Measure.restrict_congr_set hae_set]

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
private lemma abs_rpow_sub_rpow_le {u w r : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (hr : 1 ≤ r) :
    |w ^ r - u ^ r| ≤ r * (max u w) ^ (r - 1) * |w - u| := by
  wlog huw : u ≤ w generalizing u w
  · have hwu : w ≤ u := le_of_not_ge huw
    simpa [abs_sub_comm, max_comm] using this hw hu hwu
  rcases eq_or_lt_of_le huw with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (Icc u w) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans_le hr).le
  have hderiv : ∀ c ∈ Ioo u w, HasDerivAt (fun t : ℝ ↦ t ^ r) (r * c ^ (r - 1)) c :=
    fun c _ ↦ Real.hasDerivAt_rpow_const (Or.inr hr)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ r) _ hlt hcont hderiv
  have hc_nonneg : 0 ≤ c := hu.trans hc.1.le
  have hmax : max u w = w := max_eq_right huw
  have hc_le : c ^ (r - 1) ≤ (max u w) ^ (r - 1) := by
    rw [hmax]
    exact Real.rpow_le_rpow hc_nonneg hc.2.le (sub_nonneg.2 hr)
  have hdiff_pos : 0 < w - u := sub_pos.2 hlt
  have h_eq : w ^ r - u ^ r = r * c ^ (r - 1) * (w - u) :=
    ((eq_div_iff hdiff_pos.ne').1 hslope).symm
  rw [h_eq, abs_mul, abs_of_nonneg (mul_nonneg (zero_lt_one.trans_le hr).le
    (Real.rpow_nonneg hc_nonneg _)), abs_of_pos hdiff_pos]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le
    (zero_lt_one.trans_le hr).le) hdiff_pos.le

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
private lemma abs_infDist_range_sub_le {n : ℕ} (hn : 0 < n) (b c : Fin n → E) (x : E) :
    |Metric.infDist x (Set.range b) - Metric.infDist x (Set.range c)| ≤ dist b c := by
  have one_side : ∀ p q : Fin n → E,
      Metric.infDist x (Set.range p) ≤ Metric.infDist x (Set.range q) + dist p q := by
    intro p q
    have hne : (Set.range q).Nonempty := ⟨q ⟨0, hn⟩, Set.mem_range_self _⟩
    obtain ⟨y, hy, hmin⟩ := (Set.finite_range q).isCompact.exists_infDist_eq_dist hne x
    obtain ⟨i, rfl⟩ := hy
    calc Metric.infDist x (Set.range p) ≤ dist x (p i) :=
          Metric.infDist_le_dist_of_mem (Set.mem_range_self i)
      _ ≤ dist x (q i) + dist (q i) (p i) := dist_triangle x (q i) (p i)
      _ ≤ Metric.infDist x (Set.range q) + dist p q := by
        rw [hmin, dist_comm (q i) (p i)]
        gcongr
        exact dist_le_pi_dist p q i
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [one_side b c]
  · rw [dist_comm]
    linarith [one_side c b]

/-- **Proposition 1.3** (unified $r \ge 1$ statement): if
$\int \lVert x \rVert^r \, dP(x) < \infty$, the norm is Gâteaux-differentiable at $a_i - x$
$P(dx)$-a.e. on $E \setminus \{a_i\}$ for every $i$, and $P(\{a_1, \dots, a_n\}) = 0$ when
$r = 1$, then $G_{r,n}^P$ is Gâteaux-differentiable at every admissible $n$-tuple
$a = (a_1, \dots, a_n)$ with Gâteaux derivative `distortionGrad` for any Voronoi partition
$\{C_{a_i} : 1 \le i \le n\}$ induced by $\mathrm{range}(a)$. -/
theorem hasGateauxDerivAt_distortion [OpensMeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {r : ℝ} (hr : 1 ≤ r) {n : ℕ}
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) {a : Fin n → E} (ha : IsAdmissibleTuple P a)
    (hsmooth : ∀ i : Fin n, ∀ᵐ x ∂(P.restrict {a i}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x))
    (hr1 : r = 1 → P (Set.range a) = 0) {C : E → Set E}
    (hC : IsVoronoiPartition (Set.range a) C) :
    HasGateauxDerivAt (distortion P r n) (distortionGrad P r n C a) a := by
  classical
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have ha_inj : Function.Injective a := (isAdmissibleTuple_iff.1 ha).1
  have ha_adm : IsAdmissible P (Set.range a) := (isAdmissibleTuple_iff.1 ha).2
  have hn : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    have h1 : P (⋃ b ∈ Set.range a, Metric.openVoronoiCell (Set.range a) b) = 1 :=
      isAdmissible_iff.1 ha_adm
    have hrange0 : Set.range a = ∅ := Set.range_eq_empty a
    simp [hrange0] at h1
  let i₀ : Fin n := ⟨0, hn⟩
  intro v
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero]
  let F : ℝ → E → ℝ := fun t x ↦
    t⁻¹ * ((Metric.infDist x (Set.range (a + t • v))) ^ r - (Metric.infDist x (Set.range a)) ^ r)
  let f : E → ℝ := fun x ↦
    r * ∑ i : Fin n, (C (a i) \ {a i}).indicator (fun y ↦ normDerivIntegrand r (a i) y (v i)) x
  let bound : E → ℝ := fun x ↦ r * (‖x‖ + ‖a i₀‖ + ‖v‖) ^ (r - 1) * ‖v‖
  have hslope_eq : ∀ t : ℝ,
      t⁻¹ • (distortion P r n (a + (0 + t) • v) - distortion P r n (a + (0 : ℝ) • v)) =
        ∫ x, F t x ∂P := by
    intro t
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, distortion_def, distortion_def]
    let Γt : Finset E := Finset.image (a + t • v) Finset.univ
    let Γ₀ : Finset E := Finset.image a Finset.univ
    have hΓt_ne : Γt.Nonempty := ⟨(a + t • v) i₀, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hΓ₀_ne : Γ₀.Nonempty := ⟨a i₀, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hcoe_t : (Γt : Set E) = Set.range (a + t • v) := by
      ext y; simp [Γt]
    have hcoe_0 : (Γ₀ : Set E) = Set.range a := by
      ext y; simp [Γ₀]
    have hInt_t : Integrable (fun x : E ↦ (Metric.infDist x (Set.range (a + t • v))) ^ r) P := by
      rw [← hcoe_t]
      exact integrable_infDist_rpow_of_integrable hr_pos hΓt_ne hInt
    have hInt_0 : Integrable (fun x : E ↦ (Metric.infDist x (Set.range a)) ^ r) P := by
      rw [← hcoe_0]
      exact integrable_infDist_rpow_of_integrable hr_pos hΓ₀_ne hInt
    rw [← integral_sub hInt_t hInt_0, ← integral_const_mul]
  have hf_eq : ∫ x, f x ∂P = distortionGrad P r n C a v := by
    have hC_meas : ∀ i : Fin n, MeasurableSet (C (a i) \ {a i}) := fun i ↦
      (hC.measurableSet (Set.mem_range_self i)).diff (measurableSet_singleton (a i))
    have hTerm_int : ∀ i : Fin n,
        Integrable ((C (a i) \ {a i}).indicator
          (fun y ↦ normDerivIntegrand r (a i) y (v i))) P := fun i ↦ by
      rw [integrable_indicator_iff (hC_meas i)]
      exact (normDerivIntegrand_isWeakStarScalarlyIntegrable hr (hsmooth i) hInt (C (a i))) (v i)
    rw [show f = fun x ↦ r * ∑ i : Fin n,
        (C (a i) \ {a i}).indicator (fun y ↦ normDerivIntegrand r (a i) y (v i)) x from rfl]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hTerm_int i]
    rw [distortionGrad_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [distortionGradComponent_apply, integral_indicator (hC_meas i)]
    have hsc := normDerivIntegrand_isWeakStarScalarlyIntegrable hr (hsmooth i) hInt (C (a i))
    rw [setGelfandIntegral_apply hsc (v i)]
  have hF_meas : ∀ᶠ t in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (F t) P := by
    refine Eventually.of_forall fun t ↦ ?_
    exact (measurable_const.mul ((((Metric.continuous_infDist_pt _).measurable.pow_const r).sub
      ((Metric.continuous_infDist_pt _).measurable.pow_const r)))).aestronglyMeasurable
  have h_bound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂P, ‖F t x‖ ≤ bound x := by
    have hmem : Metric.ball (0 : ℝ) 1 ∩ {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)) self_mem_nhdsWithin
    filter_upwards [hmem] with t ht
    have ht0 : t ≠ 0 := ht.2
    have htabs : |t| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 ht.1
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp [F, bound]
    rw [abs_mul, abs_inv]
    let u : ℝ := Metric.infDist x (Set.range a)
    let w : ℝ := Metric.infDist x (Set.range (a + t • v))
    have hu : 0 ≤ u := Metric.infDist_nonneg
    have hw : 0 ≤ w := Metric.infDist_nonneg
    have hwu_diff : |w - u| ≤ |t| * ‖v‖ := by
      have hd := abs_infDist_range_sub_le hn (a + t • v) a x
      have hdist : dist (a + t • v) a = |t| * ‖v‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact hd.trans_eq hdist
    have hu_le : u ≤ ‖x‖ + ‖a i₀‖ := by
      calc u ≤ dist x (a i₀) := Metric.infDist_le_dist_of_mem (Set.mem_range_self i₀)
        _ = ‖x - a i₀‖ := dist_eq_norm x (a i₀)
        _ ≤ ‖x‖ + ‖a i₀‖ := norm_sub_le x (a i₀)
    have hmax_le : max u w ≤ ‖x‖ + ‖a i₀‖ + ‖v‖ := by
      have hw_le : w ≤ u + ‖v‖ := by
        have h1 : w - u ≤ |w - u| := le_abs_self (w - u)
        have h2 : |t| * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right htabs.le (norm_nonneg v)
        linarith
      exact max_le (by linarith [norm_nonneg v]) (by linarith)
    have hpow_le : (max u w) ^ (r - 1) ≤ (‖x‖ + ‖a i₀‖ + ‖v‖) ^ (r - 1) :=
      Real.rpow_le_rpow (le_max_of_le_left hu) hmax_le (sub_nonneg.2 hr)
    have h_abs := abs_rpow_sub_rpow_le hu hw hr
    calc |t|⁻¹ * |w ^ r - u ^ r|
      _ ≤ |t|⁻¹ * (r * (max u w) ^ (r - 1) * |w - u|) :=
          mul_le_mul_of_nonneg_left h_abs (inv_nonneg.2 (abs_nonneg t))
      _ ≤ |t|⁻¹ * (r * (‖x‖ + ‖a i₀‖ + ‖v‖) ^ (r - 1) * (|t| * ‖v‖)) := by
          gcongr
      _ = r * (‖x‖ + ‖a i₀‖ + ‖v‖) ^ (r - 1) * ‖v‖ := by
          have ht_abs_pos : 0 < |t| := abs_pos.2 ht0
          field_simp [ht_abs_pos.ne']
  have hbound_int : Integrable bound P := by
    have hsum_int : Integrable (fun x : E ↦ (‖x‖ + (‖a i₀‖ + ‖v‖)) ^ r) P := by
      have hmeas : AEStronglyMeasurable (fun x : E ↦ (‖x‖ + (‖a i₀‖ + ‖v‖)) ^ r) P :=
        ((continuous_norm.add continuous_const).measurable.pow_const r).aestronglyMeasurable
      have hdom : Integrable (fun x : E ↦ (2 : ℝ) ^ r * (‖x‖ ^ r + (‖a i₀‖ + ‖v‖) ^ r)) P :=
        (hInt.add (integrable_const ((‖a i₀‖ + ‖v‖) ^ r))).const_mul ((2 : ℝ) ^ r)
      refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) r)]
      have hmax : ‖x‖ + (‖a i₀‖ + ‖v‖) ≤ 2 * max ‖x‖ (‖a i₀‖ + ‖v‖) := by
        linarith [le_max_left ‖x‖ (‖a i₀‖ + ‖v‖), le_max_right ‖x‖ (‖a i₀‖ + ‖v‖)]
      calc (‖x‖ + (‖a i₀‖ + ‖v‖)) ^ r
        _ ≤ (2 * max ‖x‖ (‖a i₀‖ + ‖v‖)) ^ r :=
            Real.rpow_le_rpow (by positivity) hmax hr_pos.le
        _ = (2 : ℝ) ^ r * (max ‖x‖ (‖a i₀‖ + ‖v‖)) ^ r :=
            Real.mul_rpow (by positivity) (le_max_of_le_left (norm_nonneg x))
        _ ≤ (2 : ℝ) ^ r * (‖x‖ ^ r + (‖a i₀‖ + ‖v‖) ^ r) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) r)
            rcases le_total ‖x‖ (‖a i₀‖ + ‖v‖) with h1 | h2
            · rw [max_eq_right h1]
              exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg x) r)
            · rw [max_eq_left h2]
              exact le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) r)
    have hdom_bound : Integrable (fun x : E ↦ r * (1 + (‖x‖ + (‖a i₀‖ + ‖v‖)) ^ r) * ‖v‖) P :=
      (((integrable_const (1 : ℝ)).add hsum_int).const_mul r).mul_const ‖v‖
    have hbound_meas : AEStronglyMeasurable bound P := by
      have hcont : Continuous bound :=
        (continuous_const.mul
          (((continuous_norm.add continuous_const).add continuous_const).rpow_const
            (fun _ ↦ Or.inr (sub_nonneg.2 hr)))).mul continuous_const
      exact hcont.aestronglyMeasurable
    refine hdom_bound.mono' hbound_meas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hr_pos.le (Real.rpow_nonneg (by positivity) _))
      (norm_nonneg v))]
    change r * (‖x‖ + ‖a i₀‖ + ‖v‖) ^ (r - 1) * ‖v‖ ≤
      r * (1 + (‖x‖ + (‖a i₀‖ + ‖v‖)) ^ r) * ‖v‖
    rw [add_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_sub_one_le_one_add_rpow (by positivity) hr) hr_pos.le)
      (norm_nonneg v)
  have h_lim : ∀ᵐ x ∂P, Tendsto (fun t ↦ F t x) (𝓝[≠] 0) (𝓝 (f x)) := by
    let U : Set E := ⋃ b ∈ Set.range a, Metric.openVoronoiCell (Set.range a) b
    have hU : ∀ᵐ x ∂P, x ∈ U := by
      have hUc : P Uᶜ = 0 := by
        have hopen : IsOpen U :=
          isOpen_biUnion fun b _ ↦ Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range a) b
        rw [measure_compl hopen.measurableSet (measure_ne_top P _), measure_univ,
          isAdmissible_iff.1 ha_adm, tsub_self]
      rw [ae_iff]
      exact hUc
    have hS : ∀ᵐ x ∂P, ∀ i : Fin n, x ≠ a i →
        GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x) := by
      rw [ae_all_iff]
      intro i
      have hsi := hsmooth i
      rw [ae_restrict_iff' (measurableSet_singleton (a i)).compl] at hsi
      filter_upwards [hsi] with x hx hxne
      exact hx hxne
    have hr1_ae : ∀ᵐ x ∂P, r = 1 → x ∉ Set.range a := by
      rcases eq_or_lt_of_le hr with rfl | hgt
      · have hnull : P (Set.range a) = 0 := hr1 rfl
        have hae : ∀ᵐ x ∂P, x ∉ Set.range a := by
          rw [ae_iff]
          convert hnull using 2
          ext y
          simp
        filter_upwards [hae] with x hx _ using hx
      · exact Eventually.of_forall fun _ heq ↦ absurd heq hgt.ne'
    filter_upwards [hU, hS, hr1_ae] with x hxU hxS hxr1
    obtain ⟨b, ⟨i, rfl⟩, hxW⟩ := Set.mem_iUnion₂.1 hxU
    have hlt_all : ∀ j : Fin n, j ≠ i → ‖x - a i‖ < ‖x - a j‖ := fun j hji ↦ by
      have hne : a j ≠ a i := ha_inj.ne hji
      simpa only [dist_eq_norm] using (Metric.mem_openVoronoiCell_iff.1 hxW) (a j)
        (Set.mem_range_self j) hne
    have hev_lt : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j : Fin n, j ≠ i →
        ‖x - (a i + t • v i)‖ < ‖x - (a j + t • v j)‖ := by
      rw [eventually_all]
      intro j
      by_cases hji : j = i
      · exact Eventually.of_forall fun _ hj ↦ absurd hji hj
      · have hcont : ContinuousAt
            (fun t : ℝ ↦ ‖x - (a j + t • v j)‖ - ‖x - (a i + t • v i)‖) 0 :=
          ((continuous_const.sub (continuous_const.add (continuous_id.smul continuous_const))).norm
            |>.sub
            (continuous_const.sub (continuous_const.add
              (continuous_id.smul continuous_const))).norm).continuousAt
        have h0 : 0 < ‖x - (a j + (0 : ℝ) • v j)‖ - ‖x - (a i + (0 : ℝ) • v i)‖ := by
          simpa using sub_pos.2 (hlt_all j hji)
        have hlim_pos := hcont.tendsto.eventually (Ioi_mem_nhds h0)
        filter_upwards [hlim_pos] with t ht _
        linarith
    have hev_eq : (fun t : ℝ ↦ F t x) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ t⁻¹ * (‖x - (a i + t • v i)‖ ^ r - ‖x - a i‖ ^ r) := by
      filter_upwards [nhdsWithin_le_nhds hev_lt] with t ht
      have hinf_t : Metric.infDist x (Set.range (a + t • v)) = ‖x - (a i + t • v i)‖ := by
        refine le_antisymm ?_ ?_
        · rw [← dist_eq_norm]
          exact Metric.infDist_le_dist_of_mem (Set.mem_range_self i)
        · rw [Metric.le_infDist ⟨(a + t • v) i, Set.mem_range_self i⟩]
          rintro _ ⟨j, rfl⟩
          rw [dist_eq_norm]
          rcases eq_or_ne j i with rfl | hji
          · exact le_rfl
          · exact (ht j hji).le
      have hinf_0 : Metric.infDist x (Set.range a) = ‖x - a i‖ := by
        rw [← dist_eq_norm]
        exact (Metric.dist_eq_infDist_of_mem_voronoiCell (Set.mem_range_self i)
          (Metric.openVoronoiCell_subset_voronoiCell _ _ hxW)).symm
      dsimp [F]
      rw [hinf_t, hinf_0]
    have hxCi : x ∈ C (a i) := hC.openVoronoiCell_subset (Set.mem_range_self i) hxW
    have hf_x : f x =
        r * (C (a i) \ {a i}).indicator (fun y ↦ normDerivIntegrand r (a i) y (v i)) x := by
      dsimp [f]
      congr 1
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        have hxnot : x ∉ C (a j) := fun hxCj ↦
          Set.disjoint_left.1 (hC.pairwiseDisjoint (Set.mem_range_self i) (Set.mem_range_self j)
            (ha_inj.ne hji.symm)) hxCi hxCj
        exact Set.indicator_of_notMem (fun (hx_mem : x ∈ C (a j) \ {a j}) ↦ hxnot hx_mem.1) _
      · intro hi_mem
        exact absurd (Finset.mem_univ i) hi_mem
    have hderiv_at : HasDerivAt (fun t : ℝ ↦ ‖x - (a i + t • v i)‖ ^ r) (f x) 0 := by
      by_cases hxai : x = a i
      · have hr_gt : 1 < r := by
          rcases eq_or_lt_of_le hr with rfl | hgt
          · exact absurd ⟨i, hxai.symm⟩ (hxr1 rfl)
          · exact hgt
        have hf0 : f x = 0 := by
          have hnot : x ∉ C (a i) \ {a i} := fun (h : x ∈ C (a i) \ {a i}) ↦ h.2 hxai
          rw [hf_x, Set.indicator_of_notMem hnot, mul_zero]
        rw [hf0]
        have heq_fn : (fun t : ℝ ↦ ‖x - (a i + t • v i)‖ ^ r) = fun t : ℝ ↦ ‖t • (-v i)‖ ^ r := by
          ext t
          rw [hxai]
          congr 2
          module
        rw [heq_fn]
        exact hasDerivAt_norm_zero_rpow hr_gt (-v i)
      · have hxmem : x ∈ C (a i) \ {a i} := ⟨hxCi, hxai⟩
        have hfx_val : f x =
            r * ‖x - a i‖ ^ (r - 1) * gateauxDeriv ℝ (norm : E → ℝ) (a i - x) (v i) := by
          rw [hf_x, Set.indicator_of_mem hxmem, normDerivIntegrand_apply, mul_assoc]
        rw [hfx_val]
        exact hasDerivAt_norm_sub_rpow_of_gateauxDifferentiableAt hxai (hxS i hxai)
    have htend := hasDerivAt_iff_tendsto_slope_zero.1 hderiv_at
    have htend' : Tendsto (fun t : ℝ ↦ t⁻¹ * (‖x - (a i + t • v i)‖ ^ r - ‖x - a i‖ ^ r))
        (𝓝[≠] 0) (𝓝 (f x)) := by
      refine htend.congr fun t ↦ ?_
      simp [zero_add]
    exact htend'.congr' hev_eq.symm
  have htend_int := tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
    hbound_int h_lim
  rw [hf_eq] at htend_int
  exact htend_int.congr fun t ↦ (hslope_eq t).symm

/-- **Proposition 1.3** ($r > 1$): if $\int \lVert x \rVert^r \, dP(x) < \infty$ and the norm is
Gâteaux-differentiable at $a_i - x$ $P(dx)$-a.e. on $E \setminus \{a_i\}$ for every $i$, then
$G_{r,n}^P$ is Gâteaux-differentiable at every admissible $n$-tuple $a = (a_1, \dots, a_n)$ with
Gâteaux derivative `distortionGrad`. -/
theorem hasGateauxDerivAt_distortion_of_one_lt [OpensMeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {r : ℝ} (hr : 1 < r) {n : ℕ}
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) {a : Fin n → E} (ha : IsAdmissibleTuple P a)
    (hsmooth : ∀ i : Fin n, ∀ᵐ x ∂(P.restrict {a i}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x))
    {C : E → Set E} (hC : IsVoronoiPartition (Set.range a) C) :
    HasGateauxDerivAt (distortion P r n) (distortionGrad P r n C a) a :=
  hasGateauxDerivAt_distortion hr.le hInt ha hsmooth (fun h ↦ absurd h hr.ne') hC

/-- **Proposition 1.3** ($r = 1$): if $\int \lVert x \rVert \, dP(x) < \infty$, the norm is
Gâteaux-differentiable at $a_i - x$ $P(dx)$-a.e. on $E \setminus \{a_i\}$ for every $i$, and
$P(\{a_1, \dots, a_n\}) = 0$, then $G_{1,n}^P$ is Gâteaux-differentiable at every admissible
$n$-tuple $a = (a_1, \dots, a_n)$ with Gâteaux derivative `distortionGrad`. -/
theorem hasGateauxDerivAt_distortion_one [OpensMeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] (hInt : Integrable (fun x : E ↦ ‖x‖ ^ (1 : ℝ)) P) {n : ℕ}
    {a : Fin n → E} (ha : IsAdmissibleTuple P a)
    (hsmooth : ∀ i : Fin n, ∀ᵐ x ∂(P.restrict {a i}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x))
    (hr1 : P (Set.range a) = 0) {C : E → Set E} (hC : IsVoronoiPartition (Set.range a) C) :
    HasGateauxDerivAt (distortion P 1 n) (distortionGrad P 1 n C a) a :=
  hasGateauxDerivAt_distortion le_rfl hInt ha hsmooth (fun _ ↦ hr1) hC

/-- Every $1$-tuple in $E^1$ is $P$-admissible for a probability measure $P$, so $G_{r,1}^P$ is
Gâteaux-differentiable at every $a \in E^1$ when $r \ge 1$ and $P(\{a_0\}) = 0$ for $r = 1$. -/
theorem hasGateauxDerivAt_distortion_one_point [OpensMeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {r : ℝ} (hr : 1 ≤ r)
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) (a : Fin 1 → E)
    (hsmooth : ∀ᵐ x ∂(P.restrict {a 0}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a 0 - x))
    (hr1 : r = 1 → P {a 0} = 0) :
    HasGateauxDerivAt (distortion P r 1)
      (distortionGrad P r 1 (fun _ ↦ Set.univ) a) a := by
  have ha_inj : Function.Injective a := fun i j _ ↦ Subsingleton.elim i j
  have hrange : Set.range a = {a 0} := by
    ext y
    simp [Unique.exists_iff, eq_comm]
  have ha_adm : IsAdmissibleTuple P a := by
    refine isAdmissibleTuple_iff.2 ⟨ha_inj, ?_⟩
    rw [isAdmissible_iff, hrange]
    simp
  have hC : IsVoronoiPartition (Set.range a) (fun _ ↦ Set.univ) := by
    refine isVoronoiPartition_iff.2 ⟨fun _ _ ↦ MeasurableSet.univ, fun b hb ↦ ?_, ?_, ?_⟩
    · rw [hrange, Set.mem_singleton_iff] at hb
      subst hb
      rw [hrange, Metric.voronoiCell_singleton_self]
    · intro b hb c hc hbc
      rw [hrange, Set.mem_singleton_iff] at hb hc
      exact absurd (hb.trans hc.symm) hbc
    · ext x
      simp [hrange]
  have hsmooth' : ∀ i : Fin 1, ∀ᵐ x ∂(P.restrict {a i}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x) := fun i ↦ by
    rw [Subsingleton.elim i 0]
    exact hsmooth
  have hr1' : r = 1 → P (Set.range a) = 0 := fun h ↦ by
    rw [hrange]
    exact hr1 h
  exact hasGateauxDerivAt_distortion hr hInt ha_adm hsmooth' hr1' hC

end Gradient

/-! ### Stationary Quantizers -/

section Stationary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]

/-- **Definition 1.4** ($L^r$-stationary $n$-quantizer): for a probability measure $P$ on $E$ and
$r \ge 1$, a finite quantizer $\Gamma \subseteq E$ with $\mathrm{card}(\Gamma) = n$ (and
$P(\Gamma) = 0$ when $r = 1$) is $L^r$-stationary if there exists a Voronoi partition
$\{C_a(\Gamma) : a \in \Gamma\}$ induced by $\Gamma$ such that $P(C_a(\Gamma)) > 0$, the norm is
Gâteaux-differentiable at $a - x$ $P$-a.e. on $C_a(\Gamma) \setminus \{a\}$, the integrand is
weak-$*$ scalarly integrable over $C_a(\Gamma) \setminus \{a\}$, and the Gelfand integral
$\int_{C_a(\Gamma) \setminus \{a\}} \lVert x - a \rVert^{r - 1}
\nabla \lVert \cdot \rVert(a - x) \, dP(x) = 0$ in $E^*$ for every $a \in \Gamma$. -/
def IsStationaryQuantizer (P : Measure E) (r : ℝ) (n : ℕ) (Γ : Finset E) : Prop :=
  1 ≤ r ∧ Γ.Nonempty ∧ Γ.card = n ∧ (r = 1 → P (Γ : Set E) = 0) ∧
    ∃ C : E → Set E, IsVoronoiPartition (Γ : Set E) C ∧
      ∀ a ∈ Γ, 0 < P (C a) ∧
        (∀ᵐ x ∂(P.restrict (C a \ {a})), GateauxDifferentiableAt ℝ (norm : E → ℝ) (a - x)) ∧
        IsWeakStarScalarlyIntegrable (normDerivIntegrand r a) (P.restrict (C a \ {a})) ∧
        setGelfandIntegral P (normDerivIntegrand r a) (C a \ {a}) = 0

/-- Definitional unfolding of `IsStationaryQuantizer`. -/
lemma isStationaryQuantizer_def (P : Measure E) (r : ℝ) (n : ℕ) (Γ : Finset E) :
    IsStationaryQuantizer P r n Γ =
      (1 ≤ r ∧ Γ.Nonempty ∧ Γ.card = n ∧ (r = 1 → P (Γ : Set E) = 0) ∧
        ∃ C : E → Set E, IsVoronoiPartition (Γ : Set E) C ∧
          ∀ a ∈ Γ, 0 < P (C a) ∧
            (∀ᵐ x ∂(P.restrict (C a \ {a})), GateauxDifferentiableAt ℝ (norm : E → ℝ) (a - x)) ∧
            IsWeakStarScalarlyIntegrable (normDerivIntegrand r a) (P.restrict (C a \ {a})) ∧
            setGelfandIntegral P (normDerivIntegrand r a) (C a \ {a}) = 0) := by
  rfl

/-- Characterization of `IsStationaryQuantizer`. -/
@[simp, grind =]
lemma isStationaryQuantizer_iff {P : Measure E} {r : ℝ} {n : ℕ} {Γ : Finset E} :
    IsStationaryQuantizer P r n Γ ↔
      1 ≤ r ∧ Γ.Nonempty ∧ Γ.card = n ∧ (r = 1 → P (Γ : Set E) = 0) ∧
        ∃ C : E → Set E, IsVoronoiPartition (Γ : Set E) C ∧
          ∀ a ∈ Γ, 0 < P (C a) ∧
            (∀ᵐ x ∂(P.restrict (C a \ {a})), GateauxDifferentiableAt ℝ (norm : E → ℝ) (a - x)) ∧
            IsWeakStarScalarlyIntegrable (normDerivIntegrand r a) (P.restrict (C a \ {a})) ∧
            setGelfandIntegral P (normDerivIntegrand r a) (C a \ {a}) = 0 := by
  exact Iff.rfl

/-- Scalar Bochner-integral characterization of `IsStationaryQuantizer` under the standing
integrability and $P$-a.e. norm differentiability assumptions. -/
theorem isStationaryQuantizer_iff_forall_integral_eq_zero [OpensMeasurableSpace E]
    {P : Measure E} [IsFiniteMeasure P] {r : ℝ} (hr : 1 ≤ r) (n : ℕ) {Γ : Finset E}
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P)
    (hsmooth : ∀ a ∈ Γ, ∀ᵐ x ∂(P.restrict {a}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a - x)) :
    IsStationaryQuantizer P r n Γ ↔
      Γ.Nonempty ∧ Γ.card = n ∧ (r = 1 → P (Γ : Set E) = 0) ∧
        ∃ C : E → Set E, IsVoronoiPartition (Γ : Set E) C ∧
          ∀ a ∈ Γ, 0 < P (C a) ∧ ∀ v : E,
            ∫ x in C a \ {a},
              ‖x - a‖ ^ (r - 1) * gateauxDeriv ℝ (norm : E → ℝ) (a - x) v ∂P = 0 := by
  rw [isStationaryQuantizer_iff, and_iff_right hr]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun a ha ↦ and_congr_right fun _ ↦ ?_
  have hae_diff : ∀ᵐ x ∂(P.restrict (C a \ {a})),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a - x) :=
    ae_mono (Measure.restrict_mono (Set.sdiff_subset_compl (C a) {a}) le_rfl) (hsmooth a ha)
  have hsc := normDerivIntegrand_isWeakStarScalarlyIntegrable hr (hsmooth a ha) hInt (C a)
  rw [and_iff_right hae_diff, and_iff_right hsc, WeakDual.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [setGelfandIntegral_apply hsc v, WeakDual.zero_apply']
  simp_rw [normDerivIntegrand_apply]

/-- An admissible local minimum of $G_{r,n}^P$ whose Voronoi cells have positive $P$-measure
yields an $L^r$-stationary $n$-quantizer $\Gamma = \mathrm{range}(a)$ (under the hypotheses of
Proposition 1.3). -/
theorem isStationaryQuantizer_of_isLocalMin_of_isAdmissible [OpensMeasurableSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {r : ℝ} (hr : 1 ≤ r) {n : ℕ}
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) {a : Fin n → E} {Γ : Finset E}
    (hΓ : (Γ : Set E) = Set.range a) (hmin : IsLocalMin (distortion P r n) a)
    (ha : IsAdmissibleTuple P a)
    (hsmooth : ∀ i : Fin n, ∀ᵐ x ∂(P.restrict {a i}ᶜ),
      GateauxDifferentiableAt ℝ (norm : E → ℝ) (a i - x))
    (hr1 : r = 1 → P (Set.range a) = 0)
    (hpos : ∀ i : Fin n, 0 < P (Metric.openVoronoiCell (Set.range a) (a i))) :
    IsStationaryQuantizer P r n Γ := by
  classical
  have ha_inj : Function.Injective a := (isAdmissibleTuple_iff.1 ha).1
  have ha_adm : IsAdmissible P (Set.range a) := (isAdmissibleTuple_iff.1 ha).2
  have hn : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    have h1 : P (⋃ b ∈ Set.range a, Metric.openVoronoiCell (Set.range a) b) = 1 :=
      isAdmissible_iff.1 ha_adm
    have hrange0 : Set.range a = ∅ := Set.range_eq_empty a
    simp [hrange0] at h1
  have hΓ_ne : Γ.Nonempty := by
    refine ⟨a ⟨0, hn⟩, ?_⟩
    rw [← Finset.mem_coe, hΓ]
    exact Set.mem_range_self _
  have hΓ_card : Γ.card = n := by
    have hΓ_eq : Γ = Finset.image a Finset.univ := by
      rw [← Finset.coe_inj, hΓ, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [hΓ_eq, Finset.card_image_of_injective _ ha_inj, Finset.card_fin]
  obtain ⟨C, hC⟩ := exists_isVoronoiPartition Γ hΓ_ne
  rw [hΓ] at hC
  have hderiv := hasGateauxDerivAt_distortion hr hInt ha hsmooth hr1 hC
  have hgrad0 : distortionGrad P r n C a = 0 := hmin.hasGateauxDerivAt_eq_zero hderiv
  refine isStationaryQuantizer_iff.2
    ⟨hr, hΓ_ne, hΓ_card, fun h ↦ by simpa [hΓ] using hr1 h, C, hΓ ▸ hC, ?_⟩
  intro b hb
  have hb_range : b ∈ Set.range a := by rwa [← hΓ, Finset.mem_coe]
  obtain ⟨i, rfl⟩ := hb_range
  refine ⟨lt_of_lt_of_le (hpos i) (measure_mono (hC.openVoronoiCell_subset (Set.mem_range_self i))),
    ae_mono (Measure.restrict_mono (Set.sdiff_subset_compl (C (a i)) {a i}) le_rfl) (hsmooth i),
    normDerivIntegrand_isWeakStarScalarlyIntegrable hr (hsmooth i) hInt (C (a i)), ?_⟩
  ext v
  rw [WeakDual.zero_apply']
  let w : Fin n → E := fun j ↦ if j = i then v else 0
  have h0 := DFunLike.congr_fun hgrad0 w
  rw [zero_apply, distortionGrad_apply] at h0
  have hsum : ∑ j : Fin n, distortionGradComponent P r C (a j) (w j) =
      distortionGradComponent P r C (a i) v := by
    rw [Finset.sum_eq_single i]
    · simp [w]
    · intro j _ hji
      simp [w, hji]
    · intro hi_mem
      exact absurd (Finset.mem_univ i) hi_mem
  rw [hsum, distortionGradComponent_apply] at h0
  exact (mul_eq_zero.1 h0).resolve_left (zero_lt_one.trans_le hr).ne'

end Stationary

end Papers.arxiv_2504_08681
