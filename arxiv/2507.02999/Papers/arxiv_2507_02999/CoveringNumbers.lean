module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krisanu Sarkar, "Learning Beyond Euclid:
   Curvature-Adaptive Generalization for Neural Networks on Manifolds", arXiv:2507.02999 (v1),
   https://arxiv.org/abs/2507.02999. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02999.Defs

import PaperLib.Probability.EmpiricalProcess.LipschitzCovering
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Curvature-Dependent Manifold and Function-Class Covering Numbers (`arXiv:2507.02999v1`, §3.2)

Formalizes the geodesic ball volume lower bounds, the intrinsic manifold covering number bound,
and the uniform-norm covering bounds for bounded $L$-Lipschitz classes from Krisanu Sarkar,
*Learning Beyond Euclid: Curvature-Adaptive Generalization for Neural Networks on Manifolds*
(`arXiv:2507.02999v1`, Section 3.2 and Appendix Proofs of Theorems 1 and 2).

## Main declarations (in `Papers.«arxiv-2507.02999»`)

- `geodesicBallVolume_ge_modelBallVolume`, `minGeodesicBallVolume_ge_modelBallVolume`,
  `geodesicBallVolume_ge_of_nonpos_curvature`, `minGeodesicBallVolume_ge_of_nonpos_curvature`,
  `minGeodesicBallVolume_ge_of_pos_curvature`, `minGeodesicBallVolume_ge_exp`,
  `minGeodesicBallVolume_ge_div_dim_exp`, `minGeodesicBallVolume_pos`: Günther ball volume bounds.
- `coveringNumber_manifold_le_vol_div_minBall`, `log_coveringNumber_manifold_le_eq_one`,
  `log_coveringNumber_manifold_le`, `coveringNumber_manifold_le_curvature_explicit`,
  `log_coveringNumber_manifold_le_curvature_explicit`,
  `log_coveringNumber_manifold_le_of_zero_curvature`: manifold geodesic covering number bounds.
- `supCoveringNumber_lipschitz_le_pow_manifold_coveringNumber`,
  `log_supCoveringNumber_lipschitz_le`, `log_supCoveringNumber_lipschitz_curvature_explicit_le`,
  `log_supCoveringNumber_lipschitz_curvaturePenalty_le`,
  `supCoveringNumber_lipschitz_curvature_explicit_le`: uniform bounded-Lipschitz covering bounds.

## Source correspondence & errata

- `main.tex` (`arXiv:2507.02999v1`): lines 92–118
  (`\label{thm:manifold_covering}`, `\label{thm:function_covering}`), lines 301–480 (Appendix
  Proofs of Theorems 1 and 2), and line 504 (Appendix Step 2 combined covering bound).
- Errata: `log_supCoveringNumber_lipschitz_le` includes $\varepsilon \le 4 B$ so
  $\log(4 B / \varepsilon) \ge 0$; `log_supCoveringNumber_lipschitz_curvature_explicit_le`
  formalizes the unlogged manifold factor of `main.tex:504` repairing `main.tex:117` (see
  `README.md#formalization-notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2507_02999

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module
  ProbabilityTheory Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace
  TauCeti Topology

/-! ### Private Numeric and `ℕ∞` Helpers -/
section Helpers
private lemma enat_ne_top_of_toENNReal_le_ofReal {N : ℕ∞} {X : ℝ}
    (hle : (N : ℝ≥0∞) ≤ ENNReal.ofReal X) : N ≠ ⊤ :=
  (ENat.toENNReal_lt_top.mp (hle.trans_lt ENNReal.ofReal_lt_top)).ne
private lemma toNat_le_of_toENNReal_le_ofReal {N : ℕ∞} {X : ℝ} (hX : 0 ≤ X)
    (hle : (N : ℝ≥0∞) ≤ ENNReal.ofReal X) : (N.toNat : ℝ) ≤ X := by
  have htop : N ≠ ⊤ := enat_ne_top_of_toENNReal_le_ofReal hle
  have hcoe : ENNReal.ofReal (N.toNat : ℝ) ≤ ENNReal.ofReal X := by
    rw [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe, ENat.natCast_toNat htop]; exact hle
  exact (ENNReal.ofReal_le_ofReal_iff hX).mp hcoe
private lemma toNat_pos_of_pos_of_ne_top {N : ℕ∞} (hpos : 0 < N) (htop : N ≠ ⊤) :
    0 < (N.toNat : ℝ) := by
  refine Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ hpos.ne' ?_)
  rw [← ENat.natCast_toNat htop, h0, Nat.cast_zero]
private lemma self_le_modelSine_of_nonpos {K t : ℝ} (hK : K ≤ 0) (ht : 0 ≤ t) :
    t ≤ modelSine K t := by
  rcases hK.eq_or_lt with rfl | hKn
  · rw [modelSine_zero_left]
  · have hs : 0 < √(-K) := Real.sqrt_pos.mpr (neg_pos.mpr hKn)
    rw [modelSine_of_neg hKn, le_div_iff₀ hs, mul_comm]
    exact Real.self_le_sinh_iff.mpr (mul_nonneg hs.le ht)
private lemma euclideanUnitBallVolume_mul_pow_eq_modelBallVolume_zero {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 ≤ r) : euclideanUnitBallVolume d * r ^ d = modelBallVolume d 0 r := by
  rw [modelBallVolume_def, modelBallRadius_of_nonpos le_rfl hr,
    euclideanUnitBallVolume_eq_unitSphereVolume_div hd]
  simp_rw [modelSine_zero_left]
  rw [integral_pow, Nat.sub_add_cancel hd, zero_pow (by omega), sub_zero,
    show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by exact_mod_cast Nat.sub_add_cancel hd]; ring
private lemma modelBallVolume_zero_le_of_nonpos {d : ℕ} {K r : ℝ} (hK : K ≤ 0) (hr : 0 ≤ r) :
    modelBallVolume d 0 r ≤ modelBallVolume d K r := by
  rw [modelBallVolume_def, modelBallVolume_def, modelBallRadius_of_nonpos le_rfl hr,
    modelBallRadius_of_nonpos hK hr]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hr
    (((continuous_modelSine 0).pow (d - 1)).intervalIntegrable 0 r)
    (((continuous_modelSine K).pow (d - 1)).intervalIntegrable 0 r) fun t ht ↦ ?_)
    (unitSphereVolume_nonneg d)
  rw [modelSine_zero_left]
  exact pow_le_pow_left₀ ht.1 (self_le_modelSine_of_nonpos hK ht.1) (d - 1)
private lemma coveringNumber_univ_ne_top {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    {δ : ℝ≥0} (hδ : 0 < (δ : ℝ)) : Metric.coveringNumber δ (univ : Set M) ≠ ⊤ := by
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := M)).totallyBounded (δ : ℝ) hδ
  have hcov : Metric.IsCover δ (univ : Set M) t := Metric.isCover_iff_subset_iUnion_closedBall.mpr
    (ht_cov.trans (iUnion₂_mono fun _ _ ↦ Metric.ball_subset_closedBall))
  exact ((hcov.coveringNumber_le_encard (subset_univ t)).trans_lt
    (Set.encard_lt_top_iff.mpr ht_fin)).ne
end Helpers

/-! ### 1. Compact Metric Function-Class Covering Bounds -/
section MetricLipschitzCovering

/-- Uniform $\varepsilon$-covering bound $N_\infty(\varepsilon, \mathcal{F}) \le
(4 B / \varepsilon)^{N(M, \varepsilon / (2 L), d)}$ in $\mathbb{R}_{\ge 0}^\infty$ on a compact
metric space `M` for $L, B > 0$, $0 < \varepsilon \le 4 B$, and
$\mathcal{F} \subseteq \mathrm{Lip}_L^B(M)$. -/
theorem supCoveringNumber_lipschitz_le_pow_manifold_coveringNumber
    {M : Type*} [MetricSpace M] [CompactSpace M]
    {L B ε : ℝ} (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε) (hεB : ε ≤ 4 * B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    (supCoveringNumber univ ε ℱ : ℝ≥0∞) ≤ ENNReal.ofReal ((4 * B / ε) ^
      (Metric.coveringNumber (Real.toNNReal (ε / (2 * L))) (univ : Set M)).toNat) := by
  let δ : ℝ≥0 := Real.toNNReal (ε / (2 * L))
  have hδ_pos : 0 < (δ : ℝ) := by rw [Real.coe_toNNReal _ (by positivity)]; positivity
  obtain ⟨C₀, -, hC₀_fin, hC₀_cov, hC₀_encard⟩ :=
    Metric.exists_set_encard_eq_coveringNumber (coveringNumber_univ_ne_top (M := M) hδ_pos)
  let C : Finset M := hC₀_fin.toFinset
  have hC_cov : Metric.IsCover δ (univ : Set M) (C : Set M) := by rwa [hC₀_fin.coe_toFinset]
  have hC_card : C.card = (Metric.coveringNumber δ (univ : Set M)).toNat := by
    rw [← hC₀_encard, ← hC₀_fin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
  exact (ENat.toENNReal_mono (supCoveringNumber_mono_set univ ε hℱ)).trans
    ((ProbabilityTheory.supCoveringNumber_lipschitzBoundedBySet_le hL hB hε hεB hC_cov).trans_eq
      (by rw [hC_card]))

/-- Logarithmic uniform covering bound $\log N_\infty(\varepsilon, \mathcal{F}) \le
N(M, \varepsilon / (2 L), d) \log(4 B / \varepsilon)$ on a compact metric space `M` for
$L, B > 0$, $0 < \varepsilon \le 4 B$, and $\mathcal{F} \subseteq \mathrm{Lip}_L^B(M)$. -/
theorem log_supCoveringNumber_lipschitz_le {M : Type*} [MetricSpace M] [CompactSpace M]
    {L B ε : ℝ} (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε) (hεB : ε ≤ 4 * B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ) ≤
      ((Metric.coveringNumber (Real.toNNReal (ε / (2 * L))) (univ : Set M)).toNat : ℝ) *
        Real.log (4 * B / ε) := by
  rcases eq_empty_or_nonempty ℱ with rfl | hne
  · simp only [supCoveringNumber_empty, ENat.toNat_zero, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div hε).mpr hεB))
  · let k := (Metric.coveringNumber (Real.toNNReal (ε / (2 * L))) (univ : Set M)).toNat
    have hcov := supCoveringNumber_lipschitz_le_pow_manifold_coveringNumber hL hB hε hεB hℱ
    have hpos : 0 < ((supCoveringNumber univ ε ℱ).toNat : ℝ) :=
      toNat_pos_of_pos_of_ne_top (supCoveringNumber_pos_iff.mpr hne)
        (enat_ne_top_of_toENNReal_le_ofReal hcov)
    exact (Real.log_le_log hpos (toNat_le_of_toENNReal_le_ofReal (by positivity) hcov)).trans_eq
      (Real.log_pow _ k)

end MetricLipschitzCovering

/-! ### 2. Günther Geodesic Ball Volume Lower Bounds and Manifold Covering Numbers -/
section RiemannianCovering

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [MeasurableSpace M] [BorelSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Under `HasSectionalCurvatureBounds I M κ_min κ_max` on a compact smooth boundaryless
Riemannian manifold `(M, g)` of dimension $d \ge 1$, every geodesic ball $B(x, r)$ with
$0 \le r \le \mathrm{inj}(M)$ has volume at least `modelBallVolume d κ_max r`. -/
theorem geodesicBallVolume_ge_modelBallVolume (hdim : 1 ≤ Module.finrank ℝ E) {κ_min κ_max : ℝ}
    (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    (x : M) {r : ℝ} (hr : 0 ≤ r) (hinj : ENNReal.ofReal r ≤ injectivityRadius I M) :
    modelBallVolume (Module.finrank ℝ E) κ_max r ≤
      (TauCeti.riemannianVolume I M).real (Metric.ball x r) :=
  Manifold.modelBallVolume_le_riemannianVolume_ball_of_le_injectivityRadius
    hdim hcurv.le_max x hr hinj

/-- Pointwise nonpositive-curvature geodesic half-ball volume lower bound when
$\kappa_{\max} \le 0$, $0 \le \varepsilon$, $\varepsilon / 2 \le \mathrm{inj}(M)$, and $c \ge 0$. -/
theorem geodesicBallVolume_ge_of_nonpos_curvature (hdim : 1 ≤ Module.finrank ℝ E) {κ_min κ_max : ℝ}
    (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max) (hκ : κ_max ≤ 0) (x : M)
    {ε : ℝ} (hε : 0 ≤ ε) (hinj : ENNReal.ofReal (ε / 2) ≤ injectivityRadius I M)
    {c : ℝ} (hc : 0 ≤ c) :
    euclideanUnitBallVolume (Module.finrank ℝ E) * (ε / 2) ^ Module.finrank ℝ E *
        Real.exp (-c * √|κ_max| * ε) ≤
      (TauCeti.riemannianVolume I M).real (Metric.ball x (ε / 2)) := by
  let d := Module.finrank ℝ E
  have hε2 : 0 ≤ ε / 2 := div_nonneg hε zero_le_two
  have hexp_le : Real.exp (-c * √|κ_max| * ε) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (by linarith [mul_nonneg (mul_nonneg hc (Real.sqrt_nonneg |κ_max|)) hε])
  have hbase : 0 ≤ euclideanUnitBallVolume d * (ε / 2) ^ d :=
    mul_nonneg (euclideanUnitBallVolume_nonneg d) (pow_nonneg hε2 d)
  refine (mul_le_mul_of_nonneg_left hexp_le hbase).trans ?_
  rw [mul_one, euclideanUnitBallVolume_mul_pow_eq_modelBallVolume_zero hdim hε2]
  exact (modelBallVolume_zero_le_of_nonpos hκ hε2).trans
    (geodesicBallVolume_ge_modelBallVolume hdim hcurv x hε2 hinj)

section NonemptyManifold
variable [Nonempty M]

/-- Infimal geodesic ball volume comparison
`modelBallVolume d κ_max r ≤ minGeodesicBallVolume I M r` for $0 \le r \le \mathrm{inj}(M)$. -/
theorem minGeodesicBallVolume_ge_modelBallVolume (hdim : 1 ≤ Module.finrank ℝ E) {κ_min κ_max : ℝ}
    (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    {r : ℝ} (hr : 0 ≤ r) (hinj : ENNReal.ofReal r ≤ injectivityRadius I M) :
    modelBallVolume (Module.finrank ℝ E) κ_max r ≤ minGeodesicBallVolume I M r :=
  le_minGeodesicBallVolume fun x ↦ geodesicBallVolume_ge_modelBallVolume hdim hcurv x hr hinj

/-- Infimal nonpositive-curvature geodesic half-ball volume lower bound when $\kappa_{\max} \le 0$,
$0 \le \varepsilon$, $\varepsilon / 2 \le \mathrm{inj}(M)$, and $c \ge 0$. -/
theorem minGeodesicBallVolume_ge_of_nonpos_curvature (hdim : 1 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max) (hκ : κ_max ≤ 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hinj : ENNReal.ofReal (ε / 2) ≤ injectivityRadius I M)
    {c : ℝ} (hc : 0 ≤ c) :
    euclideanUnitBallVolume (Module.finrank ℝ E) * (ε / 2) ^ Module.finrank ℝ E *
        Real.exp (-c * √|κ_max| * ε) ≤ minGeodesicBallVolume I M (ε / 2) :=
  le_minGeodesicBallVolume fun x ↦
    geodesicBallVolume_ge_of_nonpos_curvature hdim hcurv hκ x hε hinj hc

/-- Positive-curvature geodesic half-ball volume lower bound via $\sin u \ge (2 / \pi) u$ on
$[0, \pi / 2]$ when $\kappa_{\max} > 0$, $0 \le \varepsilon$,
$\varepsilon / 2 \le \pi / (2 \sqrt{\kappa_{\max}})$, and $\varepsilon / 2 \le \mathrm{inj}(M)$. -/
theorem minGeodesicBallVolume_ge_of_pos_curvature (hdim : 1 ≤ Module.finrank ℝ E) {κ_min κ_max : ℝ}
    (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max) (hκ : 0 < κ_max) {ε : ℝ} (hε : 0 ≤ ε)
    (hpi : ε / 2 ≤ Real.pi / (2 * √κ_max))
    (hinj : ENNReal.ofReal (ε / 2) ≤ injectivityRadius I M) :
    euclideanUnitBallVolume (Module.finrank ℝ E) *
        ((ε / 2) ^ Module.finrank ℝ E / (Module.finrank ℝ E : ℝ)) *
        (2 / Real.pi) ^ (Module.finrank ℝ E - 1) ≤ minGeodesicBallVolume I M (ε / 2) := by
  let d := Module.finrank ℝ E
  have hε2 : 0 ≤ ε / 2 := div_nonneg hε zero_le_two
  have hs : 0 < √κ_max := Real.sqrt_pos.mpr hκ
  have hrad : modelBallRadius κ_max (ε / 2) = ε / 2 := by
    rw [modelBallRadius_of_pos hκ hε2, min_eq_left]
    exact hpi.trans (div_le_div_of_nonneg_left Real.pi_pos.le hs (by linarith))
  have hint : ∫ t in (0 : ℝ)..(ε / 2), ((2 / Real.pi) * t) ^ (d - 1) ≤
      ∫ t in (0 : ℝ)..(ε / 2), (modelSine κ_max t) ^ (d - 1) := by
    refine intervalIntegral.integral_mono_on hε2
      (((continuous_const.mul continuous_id).pow (d - 1)).intervalIntegrable 0 (ε / 2))
      (((continuous_modelSine κ_max).pow (d - 1)).intervalIntegrable 0 (ε / 2)) fun t ht ↦ ?_
    have hu_le : √κ_max * t ≤ Real.pi / 2 := by
      have h1 := mul_le_mul_of_nonneg_left (ht.2.trans hpi) hs.le
      have h2 : √κ_max * (Real.pi / (2 * √κ_max)) = Real.pi / 2 := by field_simp [hs.ne']
      linarith
    have hsin : (2 / Real.pi) * t ≤ modelSine κ_max t := by
      rw [modelSine_of_pos hκ, le_div_iff₀ hs]
      linarith [Real.mul_le_sin (mul_nonneg hs.le ht.1) hu_le]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) ht.1) hsin (d - 1)
  have heval : unitSphereVolume d * ∫ t in (0 : ℝ)..(ε / 2), ((2 / Real.pi) * t) ^ (d - 1) =
      euclideanUnitBallVolume d * (ε / 2) ^ d * (2 / Real.pi) ^ (d - 1) := by
    rw [show (fun t : ℝ ↦ ((2 / Real.pi) * t) ^ (d - 1)) =
        fun t : ℝ ↦ (2 / Real.pi) ^ (d - 1) * t ^ (d - 1) from funext fun _ ↦ mul_pow ..,
      intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hdim,
      zero_pow (by omega), sub_zero,
      show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by exact_mod_cast Nat.sub_add_cancel hdim,
      euclideanUnitBallVolume_eq_unitSphereVolume_div hdim]; ring
  have hvol : unitSphereVolume d * ∫ t in (0 : ℝ)..(ε / 2), (modelSine κ_max t) ^ (d - 1) =
      modelBallVolume d κ_max (ε / 2) := by rw [modelBallVolume_def, hrad]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_self (pow_nonneg hε2 d) (by exact_mod_cast hdim))
    (euclideanUnitBallVolume_nonneg d)) (by positivity)).trans ?_
  rw [← heval]
  exact ((mul_le_mul_of_nonneg_left hint (unitSphereVolume_nonneg d)).trans_eq hvol).trans
    (minGeodesicBallVolume_ge_modelBallVolume hdim hcurv hε2 hinj)

/-- Unified exponential lower bound on `minGeodesicBallVolume` across all $\kappa_{\max} \in
\mathbb{R}$ for $d \ge 1$, $0 \le \varepsilon$, and $\varepsilon / 2 \le \mathrm{inj}(M)$. -/
theorem minGeodesicBallVolume_ge_exp (hdim : 1 ≤ Module.finrank ℝ E) {κ_min κ_max : ℝ}
    (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    {ε : ℝ} (hε : 0 ≤ ε) (hinj : ENNReal.ofReal (ε / 2) ≤ injectivityRadius I M) :
    euclideanUnitBallVolume (Module.finrank ℝ E) * (ε / 2) ^ Module.finrank ℝ E *
        Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * √|κ_max| * ε) ≤
      minGeodesicBallVolume I M (ε / 2) := by
  refine le_minGeodesicBallVolume fun x ↦ ?_
  have hgun := Manifold.volume_ball_mul_pow_exp_le_riemannianVolume_ball hdim hcurv.le_max x
    (div_nonneg hε zero_le_two) (hinj.trans (injectivityRadius_le_injectivityRadiusAt x))
  rwa [← euclideanUnitBallVolume_def, show -(Module.finrank ℝ E : ℝ) * √|κ_max| * (ε / 2) =
    -((Module.finrank ℝ E : ℝ) / 2) * √|κ_max| * ε by ring] at hgun

/-- Dimension-divided unified exponential lower bound on `minGeodesicBallVolume` for $d \ge 1$,
$0 \le \varepsilon$, and $\varepsilon / 2 \le \mathrm{inj}(M)$. -/
theorem minGeodesicBallVolume_ge_div_dim_exp (hdim : 1 ≤ Module.finrank ℝ E) {κ_min κ_max : ℝ}
    (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    {ε : ℝ} (hε : 0 ≤ ε) (hinj : ENNReal.ofReal (ε / 2) ≤ injectivityRadius I M) :
    euclideanUnitBallVolume (Module.finrank ℝ E) *
        ((ε / 2) ^ Module.finrank ℝ E / (Module.finrank ℝ E : ℝ)) *
        Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * √|κ_max| * ε) ≤
      minGeodesicBallVolume I M (ε / 2) := by
  let d := Module.finrank ℝ E
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_self (pow_nonneg (div_nonneg hε zero_le_two) d) (by exact_mod_cast hdim))
    (euclideanUnitBallVolume_nonneg d)) (Real.exp_pos _).le).trans
    (minGeodesicBallVolume_ge_exp hdim hcurv hε hinj)

/-- Strict positivity `0 < minGeodesicBallVolume I M r` for every radius `0 < r ≤ inj(M)`. -/
theorem minGeodesicBallVolume_pos (hdim : 1 ≤ Module.finrank ℝ E) {κ_min κ_max : ℝ}
    (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    {r : ℝ} (hr : 0 < r) (hinj : ENNReal.ofReal r ≤ injectivityRadius I M) :
    0 < minGeodesicBallVolume I M r :=
  (modelBallVolume_pos hdim hr).trans_le
    (minGeodesicBallVolume_ge_modelBallVolume hdim hcurv hr.le hinj)

/-- Volumetric upper bound on `Metric.coveringNumber` of `(M, g)` in $\mathbb{R}_{\ge 0}^\infty$
for $d \ge 1$, $0 < \varepsilon$, and $\varepsilon / 2 \le \mathrm{inj}(M)$. -/
theorem coveringNumber_manifold_le_vol_div_minBall (hdim : 1 ≤ Module.finrank ℝ E) {κ_min κ_max : ℝ}
    (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    {ε : ℝ} (hε : 0 < ε) (hinj : ENNReal.ofReal (ε / 2) ≤ injectivityRadius I M) :
    (Metric.coveringNumber (Real.toNNReal ε) (univ : Set M) : ℝ≥0∞) ≤
      ENNReal.ofReal (TauCeti.riemannianTotalVolume I M / minGeodesicBallVolume I M (ε / 2)) := by
  let _ : IsFiniteMeasure (TauCeti.riemannianVolume I M) :=
    ⟨by rw [← TauCeti.ofReal_riemannianTotalVolume (I := I) (M := M)]; exact ENNReal.ofReal_lt_top⟩
  rw [TauCeti.riemannianTotalVolume_def]
  refine Metric.coveringNumber_le_of_le_measure_closedBall hε
    (minGeodesicBallVolume_pos hdim hcurv (half_pos hε) hinj) fun x ↦ ?_
  exact (ENNReal.ofReal_le_ofReal (minGeodesicBallVolume_le x (ε / 2))).trans
    ((ENNReal.ofReal_toReal (measure_ne_top _ _)).trans_le
      (measure_mono Metric.ball_subset_closedBall))

/-- Pure volumetric logarithmic covering bound for $0 < \varepsilon$ and
$\varepsilon / 2 \le \mathrm{inj}(M)$. -/
theorem log_coveringNumber_manifold_le_eq_one (hdim : 1 ≤ Module.finrank ℝ E) {κ_min κ_max : ℝ}
    (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    {ε : ℝ} (hε : 0 < ε) (hinj : ENNReal.ofReal (ε / 2) ≤ injectivityRadius I M) :
    Real.log ((Metric.coveringNumber (Real.toNNReal ε) (univ : Set M)).toNat : ℝ) ≤
      Real.log (TauCeti.riemannianTotalVolume I M / minGeodesicBallVolume I M (ε / 2)) := by
  have hcov := coveringNumber_manifold_le_vol_div_minBall hdim hcurv hε hinj
  have hratio_nn : 0 ≤ TauCeti.riemannianTotalVolume I M / minGeodesicBallVolume I M (ε / 2) :=
    div_nonneg (TauCeti.riemannianTotalVolume_pos (I := I) (M := M)).le
      (minGeodesicBallVolume_pos hdim hcurv (half_pos hε) hinj).le
  exact Real.log_le_log (toNat_pos_of_pos_of_ne_top
    (Metric.coveringNumber_pos_iff.mpr univ_nonempty)
    (enat_ne_top_of_toENNReal_le_ofReal hcov)) (toNat_le_of_toENNReal_le_ofReal hratio_nn hcov)

/-- Intrinsic manifold covering number bound with additive curvature slack for $d \ge 1$,
$0 < \varepsilon$, $\varepsilon < \frac{1}{2} \mathrm{inj}(M)$, and $C \ge 0$. -/
theorem log_coveringNumber_manifold_le (hdim : 1 ≤ Module.finrank ℝ E) {κ_min κ_max : ℝ}
    (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    {ε : ℝ} (hε : 0 < ε) (hinj : ENNReal.ofReal ε < (1 / 2 : ℝ≥0∞) * injectivityRadius I M)
    {C : ℝ} (hC : 0 ≤ C) :
    Real.log ((Metric.coveringNumber (Real.toNNReal ε) (univ : Set M)).toNat : ℝ) ≤
      Real.log (TauCeti.riemannianTotalVolume I M / minGeodesicBallVolume I M (ε / 2)) +
        C * √|κ_max| * ε := by
  have hhalf : (1 / 2 : ℝ≥0∞) * injectivityRadius I M ≤ 1 * injectivityRadius I M :=
    mul_le_mul_left (by norm_num) (injectivityRadius I M)
  have hinj_half : ENNReal.ofReal (ε / 2) ≤ injectivityRadius I M :=
    (ENNReal.ofReal_le_ofReal (half_le_self hε.le)).trans
      (hinj.le.trans (by simpa only [one_mul] using hhalf))
  linarith [log_coveringNumber_manifold_le_eq_one hdim hcurv hε hinj_half,
    mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg |κ_max|)) hε.le]

/-- Explicit curvature-aware upper bound on the manifold covering number for $d \ge 1$,
$0 < \varepsilon$, and $\varepsilon / 2 \le \mathrm{inj}(M)$. -/
theorem coveringNumber_manifold_le_curvature_explicit (hdim : 1 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    {ε : ℝ} (hε : 0 < ε) (hinj : ENNReal.ofReal (ε / 2) ≤ injectivityRadius I M) :
    ((Metric.coveringNumber (Real.toNNReal ε) (univ : Set M)).toNat : ℝ) ≤
      (TauCeti.riemannianTotalVolume I M / euclideanUnitBallVolume (Module.finrank ℝ E)) *
        (2 / ε) ^ Module.finrank ℝ E *
        Real.exp (((Module.finrank ℝ E : ℝ) / 2) * √|κ_max| * ε) := by
  let d := Module.finrank ℝ E
  let A : ℝ := ((d : ℝ) / 2) * √|κ_max| * ε
  have hcov := coveringNumber_manifold_le_vol_div_minBall hdim hcurv hε hinj
  have hlow := minGeodesicBallVolume_ge_exp hdim hcurv hε.le hinj
  have hω_pos : 0 < euclideanUnitBallVolume d := euclideanUnitBallVolume_pos hdim
  have hden_pos : 0 < euclideanUnitBallVolume d * (ε / 2) ^ d * Real.exp (-A) := by
    simpa only [A, neg_mul] using mul_pos (mul_pos hω_pos (pow_pos (half_pos hε) d))
      (Real.exp_pos (-((d : ℝ) / 2) * √|κ_max| * ε))
  rw [show -((d : ℝ) / 2) * √|κ_max| * ε = -A by dsimp [A]; ring] at hlow
  have hvol_nn : 0 ≤ TauCeti.riemannianTotalVolume I M :=
    (TauCeti.riemannianTotalVolume_pos (I := I) (M := M)).le
  refine (toNat_le_of_toENNReal_le_ofReal (div_nonneg hvol_nn (hden_pos.trans_le hlow).le)
    hcov).trans ((div_le_div_of_nonneg_left hvol_nn hden_pos hlow).trans_eq ?_)
  rw [div_eq_iff hden_pos.ne']
  have hpow : (2 / ε) ^ d * (ε / 2) ^ d = 1 := by
    rw [← mul_pow, show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], one_pow]
  have hexp : Real.exp A * Real.exp (-A) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change TauCeti.riemannianTotalVolume I M =
    (TauCeti.riemannianTotalVolume I M / euclideanUnitBallVolume d) * (2 / ε) ^ d * Real.exp A *
      (euclideanUnitBallVolume d * (ε / 2) ^ d * Real.exp (-A))
  rw [show (TauCeti.riemannianTotalVolume I M / euclideanUnitBallVolume d) * (2 / ε) ^ d *
        Real.exp A * (euclideanUnitBallVolume d * (ε / 2) ^ d * Real.exp (-A)) =
      ((TauCeti.riemannianTotalVolume I M / euclideanUnitBallVolume d) *
        euclideanUnitBallVolume d) * ((2 / ε) ^ d * (ε / 2) ^ d) * (Real.exp A * Real.exp (-A))
      by ring, div_mul_cancel₀ _ hω_pos.ne', hpow, hexp, mul_one, mul_one]

/-- Explicit logarithmic manifold covering bound $\log N(M, \varepsilon, d_g) \le
d \log(2 / \varepsilon) + \frac{d}{2} \sqrt{|\kappa_{\max}|}\,\varepsilon +
\log(\mathrm{Vol}_g(M) / \omega_d)$ for $d \ge 1$, $0 < \varepsilon$, and
$\varepsilon / 2 \le \mathrm{inj}(M)$. -/
theorem log_coveringNumber_manifold_le_curvature_explicit (hdim : 1 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    {ε : ℝ} (hε : 0 < ε) (hinj : ENNReal.ofReal (ε / 2) ≤ injectivityRadius I M) :
    Real.log ((Metric.coveringNumber (Real.toNNReal ε) (univ : Set M)).toNat : ℝ) ≤
      (Module.finrank ℝ E : ℝ) * Real.log (2 / ε) +
        ((Module.finrank ℝ E : ℝ) / 2) * √|κ_max| * ε +
        Real.log (TauCeti.riemannianTotalVolume I M /
          euclideanUnitBallVolume (Module.finrank ℝ E)) := by
  let d := Module.finrank ℝ E
  have hcov := coveringNumber_manifold_le_vol_div_minBall hdim hcurv hε hinj
  have hpos : 0 < ((Metric.coveringNumber (Real.toNNReal ε) (univ : Set M)).toNat : ℝ) :=
    toNat_pos_of_pos_of_ne_top (Metric.coveringNumber_pos_iff.mpr univ_nonempty)
      (enat_ne_top_of_toENNReal_le_ofReal hcov)
  have hvol_div_pos : 0 < TauCeti.riemannianTotalVolume I M / euclideanUnitBallVolume d :=
    div_pos (TauCeti.riemannianTotalVolume_pos (I := I) (M := M)) (euclideanUnitBallVolume_pos hdim)
  have hpow_pos : 0 < (2 / ε) ^ d := pow_pos (div_pos zero_lt_two hε) d
  have hlog := Real.log_le_log hpos (coveringNumber_manifold_le_curvature_explicit hdim hcurv hε
    hinj)
  rw [Real.log_mul (mul_pos hvol_div_pos hpow_pos).ne' (Real.exp_pos _).ne',
    Real.log_mul hvol_div_pos.ne' hpow_pos.ne', Real.log_pow, Real.log_exp] at hlog
  linarith

/-- Euclidean-rate recovery when $\kappa_{\max} = 0$: $\log N(M, \varepsilon, d_g) \le
d \log(2 / \varepsilon) + \log(\mathrm{Vol}_g(M) / \omega_d)$. -/
theorem log_coveringNumber_manifold_le_of_zero_curvature (hdim : 1 ≤ Module.finrank ℝ E)
    {κ_min : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min 0)
    {ε : ℝ} (hε : 0 < ε) (hinj : ENNReal.ofReal (ε / 2) ≤ injectivityRadius I M) :
    Real.log ((Metric.coveringNumber (Real.toNNReal ε) (univ : Set M)).toNat : ℝ) ≤
      (Module.finrank ℝ E : ℝ) * Real.log (2 / ε) +
        Real.log (TauCeti.riemannianTotalVolume I M /
          euclideanUnitBallVolume (Module.finrank ℝ E)) := by
  simpa using log_coveringNumber_manifold_le_curvature_explicit hdim hcurv hε hinj

/-- Combined curvature-explicit logarithmic uniform covering bound on `(M, g)` for $d \ge 1$,
$L, B > 0$, $0 < \varepsilon \le 4 B$, $\varepsilon / (4 L) \le \mathrm{inj}(M)$, and
$\mathcal{F} \subseteq \mathrm{Lip}_L^B(M)$. -/
theorem log_supCoveringNumber_lipschitz_curvature_explicit_le (hdim : 1 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    {L B ε : ℝ} (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε) (hεB : ε ≤ 4 * B)
    (hinj : ENNReal.ofReal (ε / (4 * L)) ≤ injectivityRadius I M)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ) ≤
      ((TauCeti.riemannianTotalVolume I M / euclideanUnitBallVolume (Module.finrank ℝ E)) *
        (4 * L / ε) ^ Module.finrank ℝ E *
        Real.exp (((Module.finrank ℝ E : ℝ) / 4) * (√|κ_max| / L) * ε)) *
        Real.log (4 * B / ε) := by
  let δ : ℝ := ε / (2 * L)
  have hinj_δ : ENNReal.ofReal (δ / 2) ≤ injectivityRadius I M :=
    (show δ / 2 = ε / (4 * L) by dsimp [δ]; ring) ▸ hinj
  have hman := coveringNumber_manifold_le_curvature_explicit hdim hcurv
    (div_pos hε (mul_pos zero_lt_two hL)) hinj_δ
  rw [show 2 / δ = 4 * L / ε by dsimp [δ]; field_simp [hε.ne', hL.ne']; ring,
    show ((Module.finrank ℝ E : ℝ) / 2) * √|κ_max| * δ =
      ((Module.finrank ℝ E : ℝ) / 4) * (√|κ_max| / L) * ε by
      dsimp [δ]; field_simp [hL.ne']; ring] at hman
  exact (log_supCoveringNumber_lipschitz_le hL hB hε hεB hℱ).trans
    (mul_le_mul_of_nonneg_right hman (Real.log_nonneg ((one_le_div hε).mpr hεB)))

/-- Combined curvature-explicit logarithmic uniform covering bound expressed via
`curvaturePenalty κ_max L = √|κ_max| / L`. -/
theorem log_supCoveringNumber_lipschitz_curvaturePenalty_le (hdim : 1 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    {L B ε : ℝ} (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε) (hεB : ε ≤ 4 * B)
    (hinj : ENNReal.ofReal (ε / (4 * L)) ≤ injectivityRadius I M)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ) ≤
      ((TauCeti.riemannianTotalVolume I M / euclideanUnitBallVolume (Module.finrank ℝ E)) *
        (4 * L / ε) ^ Module.finrank ℝ E *
        Real.exp (((Module.finrank ℝ E : ℝ) / 4) * curvaturePenalty κ_max L * ε)) *
        Real.log (4 * B / ε) := by
  rw [curvaturePenalty_def]
  exact log_supCoveringNumber_lipschitz_curvature_explicit_le hdim hcurv hL hB hε hεB hinj hℱ

/-- Exponential `ℝ≥0∞` form of `log_supCoveringNumber_lipschitz_curvaturePenalty_le` bounding
`supCoveringNumber univ ε ℱ` directly by `ENNReal.ofReal (Real.exp (...))`. -/
theorem supCoveringNumber_lipschitz_curvature_explicit_le (hdim : 1 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    {L B ε : ℝ} (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε) (hεB : ε ≤ 4 * B)
    (hinj : ENNReal.ofReal (ε / (4 * L)) ≤ injectivityRadius I M)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    (supCoveringNumber univ ε ℱ : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (((TauCeti.riemannianTotalVolume I M /
          euclideanUnitBallVolume (Module.finrank ℝ E)) * (4 * L / ε) ^ Module.finrank ℝ E *
        Real.exp (((Module.finrank ℝ E : ℝ) / 4) * curvaturePenalty κ_max L * ε)) *
        Real.log (4 * B / ε))) := by
  rcases eq_empty_or_nonempty ℱ with rfl | hne
  · simp
  · have hcov := supCoveringNumber_lipschitz_le_pow_manifold_coveringNumber hL hB hε hεB hℱ
    have htop : supCoveringNumber univ ε ℱ ≠ ⊤ := enat_ne_top_of_toENNReal_le_ofReal hcov
    have hpos : 0 < ((supCoveringNumber univ ε ℱ).toNat : ℝ) :=
      toNat_pos_of_pos_of_ne_top (supCoveringNumber_pos_iff.mpr hne) htop
    have hexp := Real.exp_le_exp.mpr
      (log_supCoveringNumber_lipschitz_curvaturePenalty_le hdim hcurv hL hB hε hεB hinj hℱ)
    rw [Real.exp_log hpos] at hexp
    rw [← ENat.natCast_toNat htop, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hexp

end NonemptyManifold
end RiemannianCovering
end Papers.arxiv_2507_02999
end
