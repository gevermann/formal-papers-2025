module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Fanto, Yuval Rosenblum, Ori Harel,
   Matan Yah Ben Zion, Naomi Oppenheimer, "Dynamical Spreading and Memory Retention of Particle
   Suspensions under Power Law Potential", arXiv:2502.06256 (v3),
   https://arxiv.org/abs/2502.06256, DOI: https://doi.org/10.1103/v1nk-pfzj. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PaperLib.Analysis.NonlinearParabolicRegularity.IntrinsicScaling.Barenblatt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Short-Range Compacton ODE and Long-Range Density Profile Regimes

Formalization of the short-range ($k > d$) gradient-expansion integrals, porous-medium ODE,
and Barenblatt–Pattle compacton profile $f(\eta) = (1 - \eta^2)^{d/k}$, together with the
long-range ($k < d$) and critical Coulomb/log-gas ($k = d - 2$) linear-velocity profiles and
three-regime phase diagram from `arXiv:2502.06256v3`.

## Main declarations

* `Papers.arxiv_2502_06256.unitSphereArea`, `integral_sphere_coord_mul_coord`:
  spherical surface area $\Omega_d$ and exact spherical second-moment tensor identity
  $\int_{S^{d-1}} \hat{s}_i \hat{s}_j\,d\sigma = \frac{\Omega_d}{d}\delta_{ij}$
  (End Matter, *Density for short-range interactions*).
* `Papers.arxiv_2502_06256.radialExclusionIntegral`, `radialExclusionIntegral_cutoff`,
  `shortRangePrefactor_eq`, `shortRangePrefactor_printed_eq`: short-distance exclusion cutoff
  integral $\int_{r_{\mathrm{exc}}}^\infty s^{d-1-k}\,ds = \frac{\alpha^{d-k}}{k-d} f^{k/d - 1}$
  and normalization constant $B^{k+2-d}$ (End Matter, *Density for short-range interactions*).
* `Papers.arxiv_2502_06256.shortRangeProfile`, `shortRangeProfile_satisfies_ode`,
  `shortRangeProfile_rpow_eq`, `porousMedium_exponents_eq`: compactly supported short-range
  solution $f(\eta) = (1 - \eta^2)^{d/k}$ solving
  $\eta = -\frac{k}{2d} f^{k/d - 1} f'(\eta)$ (Eq. (4) and End Matter)
  and identification with `TauCeti.PDE` porous-medium exponents.
* `Papers.arxiv_2502_06256.constantDensityVelocityExponent`,
  `constDensityVelocity1D_eq_linear`, `constDensityVelocity2D_eq_linear`:
  critical condition $k = d - 2$ for constant-density self-similarity (End Matter,
  *Density for long-range interactions*), verified explicitly in 1D ($k = -1$) and 2D
  ($k = 0$ logarithmic gas via the 2D shell integral).
* `Papers.arxiv_2502_06256.longRangeProfile`, `ProfileRegime`, `classifyProfileRegime`,
  `longRangeProfile_strictAntiOn_of_gt`, `longRangeProfile_eq_one_of_eq`,
  `longRangeProfile_strictMonoOn_and_tendsto_top_of_lt`:
  generalized profile $f(\eta) = (1 - \eta^2)^{(k+2-d)/2}$ (Eq. (4), long-range branch
  $-2 < k < d$) and its three morphological regimes: origin-centered ($k > d - 2$),
  spatially constant ($k = d - 2$), and boundary-centered with perimeter accumulation
  ($k < d - 2$, Continuum model).

## Source correspondence

* `Main_arxiv.tex` (`arXiv:2502.06256v3`): three profile regimes (Continuum model), short-range
  expansion and compacton (End Matter, *Density for short-range interactions*, and Eq. (4)),
  long-range constant-density scaling (End Matter, *Density for long-range interactions*), and
  generalized long-range profile (Eq. (4)).
-/

public section

namespace Papers.arxiv_2502_06256

open Filter MeasureTheory Pointwise Set Topology

/-- Surface area $\Omega_d$ of the unit sphere $S^{d-1}$ in $\mathbb{R}^d$, defined via
Mathlib's spherical measure `MeasureTheory.Measure.toSphere` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def unitSphereArea (d : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ

/-- $\Omega_d = d \cdot \mathrm{Vol}(B_1^d)$ (`MeasureTheory.Measure.toSphere_real_apply_univ`). -/
theorem unitSphereArea_eq (d : ℕ) :
    unitSphereArea d =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [unitSphereArea, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]

private noncomputable def coordFlipIsometry {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun m ↦ if m = i then -x.ofLp m else x.ofLp m)
  invFun x := WithLp.toLp 2 (fun m ↦ if m = i then -x.ofLp m else x.ofLp m)
  left_inv x := by
    ext m
    by_cases hm : m = i <;> simp [hm]
  right_inv x := by
    ext m
    by_cases hm : m = i <;> simp [hm]
  map_add' x y := by
    ext m
    by_cases hm : m = i <;> simp [hm, add_comm]
  map_smul' c x := by
    ext m
    by_cases hm : m = i <;> simp [hm]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m = i <;> simp [hm]

private noncomputable def coordSwapIsometry {d : ℕ} (i j : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun m ↦ x.ofLp (Equiv.swap i j m))
  invFun x := WithLp.toLp 2 (fun m ↦ x.ofLp (Equiv.swap i j m))
  left_inv x := by ext m; simp
  right_inv x := by ext m; simp
  map_add' x y := by ext m; simp
  map_smul' c x := by ext m; simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp (Equiv.swap i j) (fun m ↦ ‖x.ofLp m‖ ^ 2)

private noncomputable def sphereIsometryMeasurableEquiv {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 where
  toFun s := ⟨L s.1, by simp [L.norm_map, mem_sphere_zero_iff_norm.mp s.2]⟩
  invFun s := ⟨L.symm s.1, by simp [L.symm.norm_map, mem_sphere_zero_iff_norm.mp s.2]⟩
  left_inv s := Subtype.ext (L.symm_apply_apply s.1)
  right_inv s := Subtype.ext (L.apply_symm_apply s.1)
  measurable_toFun := ((L.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  measurable_invFun := ((L.symm.continuous.comp continuous_subtype_val).subtype_mk _).measurable

private lemma sphereMap_measurePreserving {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (sphereIsometryMeasurableEquiv L)
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  let E := EuclideanSpace ℝ (Fin d)
  let Φ := sphereIsometryMeasurableEquiv L
  refine ⟨Φ.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply Φ.measurable hs,
    Measure.toSphere_apply' (volume : Measure E) (Φ.measurable hs),
    Measure.toSphere_apply' (volume : Measure E) hs]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' (Φ ⁻¹' s)) =
      L ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨t, ht, _, ⟨⟨y, hy_sph⟩, hy_s, rfl⟩, rfl⟩
      refine ⟨t, ht, L y, ⟨⟨L y, by simp [L.norm_map, mem_sphere_zero_iff_norm.mp hy_sph]⟩,
        hy_s, rfl⟩, ?_⟩
      exact (L.map_smul t y).symm
    · rintro ⟨t, ht, _, ⟨⟨z, hz_sph⟩, hz_s, rfl⟩, htz⟩
      have hz' : L.symm z ∈ Metric.sphere 0 1 := by
        simp [L.symm.norm_map, mem_sphere_zero_iff_norm.mp hz_sph]
      refine ⟨t, ht, L.symm z, ⟨⟨L.symm z, hz'⟩, ?_, rfl⟩, ?_⟩
      · simpa [Φ, sphereIsometryMeasurableEquiv, L.apply_symm_apply] using hz_s
      · have h1 : L (t • L.symm z) = t • L (L.symm z) := L.map_smul t (L.symm z)
        have htz' : t • z = L x := htz
        rw [L.apply_symm_apply, htz'] at h1
        exact L.injective h1
  rw [hset]
  exact (L.toMeasurableEquiv.map_apply (Ioo (0 : ℝ) 1 • (Subtype.val '' s))).symm.trans
    (congrFun (congrArg DFunLike.coe L.measurePreserving.map_eq) _)

/-- Exact spherical second-moment tensor identity on $S^{d-1} \subset \mathbb{R}^d$:
$\int_{S^{d-1}} \hat{s}_i \hat{s}_j \,d\sigma(\hat{s}) = \frac{\Omega_d}{d} \delta_{ij}$
(End Matter, *Density for short-range interactions*). -/
theorem integral_sphere_coord_mul_coord {d : ℕ} (hd : 1 ≤ d) (i j : Fin d) :
    (∫ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      s.1.ofLp i * s.1.ofLp j ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) =
      if i = j then unitSphereArea d / (d : ℝ) else 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure E := volume
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hswap : ∀ m : Fin d,
        (∫ s : Metric.sphere (0 : E) 1, (s.1.ofLp m) ^ 2 ∂σ.toSphere) =
          ∫ s : Metric.sphere (0 : E) 1, (s.1.ofLp i) ^ 2 ∂σ.toSphere := by
      intro m
      let L := coordSwapIsometry m i
      have hmp := sphereMap_measurePreserving L
      have hint := hmp.integral_comp' (fun s : Metric.sphere (0 : E) 1 ↦ (s.1.ofLp i) ^ 2)
      refine (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)).symm.trans hint
      simp [L, sphereIsometryMeasurableEquiv, coordSwapIsometry]
    have hcont : ∀ m : Fin d,
        Integrable (fun s : Metric.sphere (0 : E) 1 ↦ (s.1.ofLp m) ^ 2) σ.toSphere := by
      intro m
      have hc : Continuous (fun s : Metric.sphere (0 : E) 1 ↦ (s.1.ofLp m) ^ 2) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m).comp continuous_subtype_val).pow 2
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum_int :
        Integrable (fun s : Metric.sphere (0 : E) 1 ↦ ∑ m : Fin d, (s.1.ofLp m) ^ 2) σ.toSphere ∧
          (∑ m : Fin d, ∫ s : Metric.sphere (0 : E) 1, (s.1.ofLp m) ^ 2 ∂σ.toSphere) =
            ∫ s : Metric.sphere (0 : E) 1, ∑ m : Fin d, (s.1.ofLp m) ^ 2 ∂σ.toSphere := by
      classical
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        refine ⟨?_, ?_⟩
        · have h_eq : (fun s : Metric.sphere (0 : E) 1 ↦ ∑ m ∈ insert a S, (s.1.ofLp m) ^ 2) =
              fun s ↦ (s.1.ofLp a) ^ 2 + ∑ m ∈ S, (s.1.ofLp m) ^ 2 := by
            ext s; exact Finset.sum_insert ha
          rw [h_eq]; exact (hcont a).add ih.1
        · rw [Finset.sum_insert ha, ih.2, ← integral_add (hcont a) ih.1]
          refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [Finset.sum_insert ha]
    have hsum_eq := hsum_int.2
    have hnorm_one : ∀ s : Metric.sphere (0 : E) 1,
        (∑ m : Fin d, (s.1.ofLp m) ^ 2) = 1 := by
      intro s
      have h1 : ‖s.1‖ ^ 2 = ∑ m : Fin d, ‖s.1.ofLp m‖ ^ 2 := EuclideanSpace.norm_sq_eq s.1
      rw [mem_sphere_zero_iff_norm.mp s.2, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    simp_rw [hswap] at hsum_eq
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_eq
    simp_rw [hnorm_one] at hsum_eq
    rw [integral_const, smul_eq_mul, mul_one] at hsum_eq
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [unitSphereArea]
    field_simp [hd_ne]
    linarith
  · simp only [hij, ↓reduceIte]
    let L := coordFlipIsometry i
    have hmp := sphereMap_measurePreserving L
    have hint := hmp.integral_comp'
      (fun s : Metric.sphere (0 : E) 1 ↦ s.1.ofLp i * s.1.ofLp j)
    have hneg :
        (∫ s : Metric.sphere (0 : E) 1, s.1.ofLp i * s.1.ofLp j ∂σ.toSphere) =
          -(∫ s : Metric.sphere (0 : E) 1, s.1.ofLp i * s.1.ofLp j ∂σ.toSphere) := by
      rw [← integral_neg]
      refine hint.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_))
      have hji : j ≠ i := Ne.symm hij
      simp [L, sphereIsometryMeasurableEquiv, coordFlipIsometry, hji]
    linarith

/-- Radial short-distance exclusion integral $\int_{r_{\mathrm{exc}}}^\infty s^{d-1-k}\,ds$
for short-range interactions $k > d$ (End Matter, *Density for short-range interactions*). -/
noncomputable def radialExclusionIntegral (d : ℕ) (k rExc : ℝ) : ℝ :=
  ∫ s in Ioi rExc, s ^ ((d : ℝ) - 1 - k)

/-- For $k > d$ and $r_{\mathrm{exc}} > 0$,
$\int_{r_{\mathrm{exc}}}^\infty s^{d-1-k}\,ds = \frac{r_{\mathrm{exc}}^{d-k}}{k-d}$. -/
theorem radialExclusionIntegral_eq (d : ℕ) {k rExc : ℝ} (hk : (d : ℝ) < k) (hr : 0 < rExc) :
    radialExclusionIntegral d k rExc = rExc ^ ((d : ℝ) - k) / (k - (d : ℝ)) := by
  rw [radialExclusionIntegral, integral_Ioi_rpow_of_lt (by linarith) hr]
  have hexp : (d : ℝ) - 1 - k + 1 = (d : ℝ) - k := by ring
  rw [hexp, neg_div, ← div_neg, neg_sub]

/-- Substituting the interparticle exclusion cutoff $r_{\mathrm{exc}} = \alpha f^{-1/d}$
($\alpha > 0, f > 0, d \ge 1$) yields $\frac{\alpha^{d-k}}{k-d} f^{k/d - 1}$
(End Matter, *Density for short-range interactions*). -/
theorem radialExclusionIntegral_cutoff {d : ℕ} (hd : 1 ≤ d) {k α f : ℝ}
    (hk : (d : ℝ) < k) (hα : 0 < α) (hf : 0 < f) :
    radialExclusionIntegral d k (α * f ^ (-(1 / (d : ℝ)))) =
      (α ^ ((d : ℝ) - k) / (k - (d : ℝ))) * f ^ (k / (d : ℝ) - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hr : 0 < α * f ^ (-(1 / (d : ℝ))) := by positivity
  rw [radialExclusionIntegral_eq d hk hr,
    Real.mul_rpow hα.le (Real.rpow_nonneg hf.le _), ← Real.rpow_mul hf.le]
  have hexp : -(1 / (d : ℝ)) * ((d : ℝ) - k) = k / (d : ℝ) - 1 := by
    field_simp [hd_ne]
    ring
  rw [hexp, div_mul_eq_mul_div]

/-- With $\Gamma = B^{k+2-d} A (k+2)$ and $B^{k+2-d} = \frac{k(k-d)}{2 (k+2) \Omega_d A
\alpha^{d-k}}$, the prefactor in the gradient expansion equals $\frac{k}{2d}$, yielding the
porous-medium ODE $\eta = -\frac{k}{2d} f^{k/d - 1} f'(\eta)$ (End Matter,
*Density for short-range interactions*). -/
theorem shortRangePrefactor_eq {d : ℕ} (hd : 1 ≤ d) {k A B Ωd α : ℝ}
    (hk : (d : ℝ) < k) (hA : A ≠ 0) (hΩ : Ωd ≠ 0) (hα : 0 < α)
    (hB : B ^ (k + 2 - (d : ℝ)) =
      (k * (k - (d : ℝ))) / (2 * (k + 2) * Ωd * A * α ^ ((d : ℝ) - k))) :
    (B ^ (k + 2 - (d : ℝ)) * A * (k + 2)) * (Ωd / (d : ℝ)) *
      (α ^ ((d : ℝ) - k) / (k - (d : ℝ))) = k / (2 * (d : ℝ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkd_ne : k - (d : ℝ) ≠ 0 := sub_ne_zero.mpr hk.ne'
  have hk2_ne : k + 2 ≠ 0 := by
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hα_ne : α ^ ((d : ℝ) - k) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  rw [hB]
  field_simp [hd_ne, hkd_ne, hk2_ne, hA, hΩ, hα_ne]

/-- With the formula $B^{k+2-d} = \frac{k(k-d)}{2 d (k+2) \Omega_d A \alpha^{d-k}}$ printed
in End Matter (*Density for short-range interactions*), the prefactor evaluates to
$\frac{k}{2d^2}$ (agreeing with $\frac{k}{2d}$ when $d = 1$). -/
theorem shortRangePrefactor_printed_eq {d : ℕ} (hd : 1 ≤ d) {k A B Ωd α : ℝ}
    (hk : (d : ℝ) < k) (hA : A ≠ 0) (hΩ : Ωd ≠ 0) (hα : 0 < α)
    (hB : B ^ (k + 2 - (d : ℝ)) =
      (k * (k - (d : ℝ))) / (2 * (d : ℝ) * (k + 2) * Ωd * A * α ^ ((d : ℝ) - k))) :
    (B ^ (k + 2 - (d : ℝ)) * A * (k + 2)) * (Ωd / (d : ℝ)) *
      (α ^ ((d : ℝ) - k) / (k - (d : ℝ))) = k / (2 * (d : ℝ) ^ 2) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkd_ne : k - (d : ℝ) ≠ 0 := sub_ne_zero.mpr hk.ne'
  have hk2_ne : k + 2 ≠ 0 := by
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hα_ne : α ^ ((d : ℝ) - k) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  rw [hB]
  field_simp [hd_ne, hkd_ne, hk2_ne, hA, hΩ, hα_ne]

/-- Compactly supported short-range self-similar density profile
$f(\eta) = (1 - \eta^2)^{d/k}$ for $\eta \le 1$ and $0$ for $\eta > 1$
(Eq. (4), short-range branch $k > d$). -/
noncomputable def shortRangeProfile (d : ℕ) (k η : ℝ) : ℝ :=
  if η ≤ 1 then (1 - η ^ 2) ^ ((d : ℝ) / k) else 0

/-- Unfolding lemma for `shortRangeProfile` on `η ≤ 1`. -/
theorem shortRangeProfile_of_le_one (d : ℕ) (k : ℝ) {η : ℝ} (hη : η ≤ 1) :
    shortRangeProfile d k η = (1 - η ^ 2) ^ ((d : ℝ) / k) := by
  unfold shortRangeProfile
  simp [hη]

/-- Vanishing of `shortRangeProfile` outside the compact support (`1 ≤ η`, for `d ≥ 1, k > 0`). -/
theorem shortRangeProfile_eq_zero_of_ge_one {d : ℕ} (hd : 1 ≤ d) {k η : ℝ}
    (hk : 0 < k) (hη : 1 ≤ η) :
    shortRangeProfile d k η = 0 := by
  rcases eq_or_lt_of_le hη with rfl | hgt
  · rw [shortRangeProfile_of_le_one d k le_rfl]
    norm_num
    have hpos : (0 : ℝ) < (d : ℝ) / k := div_pos (Nat.cast_pos.mpr (by omega)) hk
    exact Real.zero_rpow hpos.ne'
  · unfold shortRangeProfile
    simp [not_le.mpr hgt]

/-- Derivative of `shortRangeProfile d k` at any interior point `0 < η < 1`. -/
theorem hasDerivAt_shortRangeProfile (d : ℕ) (k : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    HasDerivAt (shortRangeProfile d k)
      (((d : ℝ) / k) * (1 - η ^ 2) ^ ((d : ℝ) / k - 1) * (-2 * η)) η := by
  have h1m : 0 < 1 - η ^ 2 := by nlinarith
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * η) η := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℝ) * η ^ 1) η := by
      simpa using (hasDerivAt_id η).fun_pow 2
    convert (hasDerivAt_const η 1).sub hsq using 1
    ring
  have hrpow : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ ((d : ℝ) / k))
      ((-2 * η) * ((d : ℝ) / k) * (1 - η ^ 2) ^ ((d : ℝ) / k - 1)) η :=
    hbase.rpow_const (p := (d : ℝ) / k) (Or.inl h1m.ne')
  have hval : (-2 * η) * ((d : ℝ) / k) * (1 - η ^ 2) ^ ((d : ℝ) / k - 1) =
      ((d : ℝ) / k) * (1 - η ^ 2) ^ ((d : ℝ) / k - 1) * (-2 * η) := by ring
  rw [hval] at hrpow
  refine hrpow.congr_of_eventuallyEq ?_
  filter_upwards [eventually_le_nhds hη1] with x hx
  exact shortRangeProfile_of_le_one d k hx

/-- The short-range compacton $f(\eta) = (1 - \eta^2)^{d/k}$ satisfies the porous-medium ODE
$-\frac{k}{2d} f(\eta)^{k/d - 1} f'(\eta) = \eta$ for all $0 < \eta < 1$
(End Matter, *Density for short-range interactions*, and Eq. (4)). -/
theorem shortRangeProfile_satisfies_ode {d : ℕ} (hd : 1 ≤ d) {k η : ℝ}
    (hk : 0 < k) (hη0 : 0 < η) (hη1 : η < 1) :
    -(k / (2 * (d : ℝ))) * (shortRangeProfile d k η) ^ (k / (d : ℝ) - 1) *
      deriv (shortRangeProfile d k) η = η := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hk_ne : k ≠ 0 := hk.ne'
  have h1m : 0 < 1 - η ^ 2 := by nlinarith
  rw [(hasDerivAt_shortRangeProfile d k hη0 hη1).deriv,
    shortRangeProfile_of_le_one d k hη1.le, ← Real.rpow_mul h1m.le]
  have hcombine :
      (1 - η ^ 2) ^ (((d : ℝ) / k) * (k / (d : ℝ) - 1)) *
        (1 - η ^ 2) ^ ((d : ℝ) / k - 1) = 1 := by
    rw [← Real.rpow_add h1m]
    have hexp : ((d : ℝ) / k) * (k / (d : ℝ) - 1) + ((d : ℝ) / k - 1) = 0 := by
      field_simp [hd_ne, hk_ne]
      ring
    rw [hexp, Real.rpow_zero]
  calc
    -(k / (2 * (d : ℝ))) * (1 - η ^ 2) ^ (((d : ℝ) / k) * (k / (d : ℝ) - 1)) *
        (((d : ℝ) / k) * (1 - η ^ 2) ^ ((d : ℝ) / k - 1) * (-2 * η))
      = (-(k / (2 * (d : ℝ))) * ((d : ℝ) / k) * (-2 * η)) *
          ((1 - η ^ 2) ^ (((d : ℝ) / k) * (k / (d : ℝ) - 1)) *
            (1 - η ^ 2) ^ ((d : ℝ) / k - 1)) := by ring
    _ = (-(k / (2 * (d : ℝ))) * ((d : ℝ) / k) * (-2 * η)) * 1 := by rw [hcombine]
    _ = η := by
          field_simp [hd_ne, hk_ne]

/-- Raising `shortRangeProfile d k η` to the power $k/d$ yields the linear-in-$\eta^2$ law
$f(\eta)^{k/d} = 1 - \eta^2$ on $0 \le \eta \le 1$ (Eq. (4), short-range branch $k > d$). -/
theorem shortRangeProfile_rpow_eq {d : ℕ} (hd : 1 ≤ d) {k η : ℝ}
    (hk : 0 < k) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (shortRangeProfile d k η) ^ (k / (d : ℝ)) = 1 - η ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : k ≠ 0 := hk.ne'
  have h1m : 0 ≤ 1 - η ^ 2 := by nlinarith
  rw [shortRangeProfile_of_le_one d k hη1, ← Real.rpow_mul h1m]
  have hexp : ((d : ℝ) / k) * (k / (d : ℝ)) = 1 := by field_simp [hd_ne, hk_ne]
  rw [hexp, Real.rpow_one]

/-- Under the porous-medium correspondence $m = 1 + k / d$ (End Matter,
*Density for short-range interactions*), `TauCeti.PDE.porousMediumBeta d m` and
`TauCeti.PDE.porousMediumAlpha d m` match the paper's spreading exponent $\beta = 1 / (k + 2)$
and density decay exponent $-\gamma = d / (k + 2)$. -/
theorem porousMedium_exponents_eq {d : ℕ} (hd : 1 ≤ d) {k : ℝ} (hk : 0 < k) :
    TauCeti.PDE.porousMediumBeta d (1 + k / (d : ℝ)) = 1 / (k + 2) ∧
      TauCeti.PDE.porousMediumAlpha d (1 + k / (d : ℝ)) = (d : ℝ) / (k + 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hk2_ne : k + 2 ≠ 0 := by linarith
  have hdenom : (d : ℝ) * ((1 + k / (d : ℝ)) - 1) + 2 = k + 2 := by
    field_simp [hd_ne]
    ring
  rw [TauCeti.PDE.porousMediumBeta_of_ne_zero (by rw [hdenom]; exact hk2_ne),
    TauCeti.PDE.porousMediumAlpha_of_ne_zero (by rw [hdenom]; exact hk2_ne), hdenom]
  exact ⟨rfl, rfl⟩

/-- Radial scaling exponent $d - k - 1$ of the continuum velocity integral for a spatially
constant density in $d$ dimensions (End Matter, *Density for long-range interactions*). -/
def constantDensityVelocityExponent (d : ℕ) (k : ℝ) : ℝ := (d : ℝ) - k - 1

/-- Linear velocity scaling $v(r) \propto r^1$ under a spatially constant density forces the
Coulomb / log-gas exponent $k = d - 2$ (End Matter, *Density for long-range interactions*). -/
theorem constantDensityVelocityExponent_eq_one_iff (d : ℕ) (k : ℝ) :
    constantDensityVelocityExponent d k = 1 ↔ k = (d : ℝ) - 2 := by
  unfold constantDensityVelocityExponent
  constructor <;> intro h <;> linarith

/-- In $d = 1$ with critical exponent $k = d - 2 = -1$, a constant density $\rho_0$ on $[-R, R]$
produces an exact linear velocity $v(r) = 2 \rho_0 r$ for all $r \in [-R, R]$
(End Matter, *Density for long-range interactions* and *1D simulation results*). -/
theorem constDensityVelocity1D_eq_linear {R r : ℝ} (ρ₀ : ℝ)
    (hlo : -R ≤ r) (hhi : r ≤ R) :
    (∫ x' in (-R)..R, if x' < r then ρ₀ else if r < x' then -ρ₀ else 0) = 2 * ρ₀ * r := by
  have hae_ne : ∀ᵐ x : ℝ, x ≠ r := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
  have hleft : (∫ x' in (-R)..r, if x' < r then ρ₀ else if r < x' then -ρ₀ else 0) =
      ∫ _ in (-R)..r, ρ₀ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ne] with x hne hx
    rw [uIoc_of_le hlo] at hx
    have hlt : x < r := lt_of_le_of_ne hx.2 hne
    simp [hlt]
  have hright : (∫ x' in r..R, if x' < r then ρ₀ else if r < x' then -ρ₀ else 0) =
      ∫ _ in r..R, -ρ₀ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [uIoc_of_le hhi] at hx
    have hgt : r < x := hx.1
    simp [not_lt.mpr hgt.le, hgt]
  have hint1 : IntervalIntegrable
      (fun x' ↦ if x' < r then ρ₀ else if r < x' then -ρ₀ else 0) volume (-R) r := by
    refine (intervalIntegrable_const (c := ρ₀)).congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae_ne, ae_restrict_mem measurableSet_uIoc] with x hne hx
    rw [uIoc_of_le hlo] at hx
    have hlt : x < r := lt_of_le_of_ne hx.2 hne
    simp [hlt]
  have hint2 : IntervalIntegrable
      (fun x' ↦ if x' < r then ρ₀ else if r < x' then -ρ₀ else 0) volume r R := by
    refine (intervalIntegrable_const (c := -ρ₀)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le hhi] at hx
    have hgt : r < x := hx.1
    simp [not_lt.mpr hgt.le, hgt]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    hleft, hright, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul]
  ring

private lemma poissonAngularIntegral_inner {r s : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s) (hsr : s < r) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2)) = 2 * Real.pi / r := by
  let F : ℝ → ℝ := fun θ ↦ θ / r + r⁻¹ * Real.arctan (s * Real.sin θ / (r - s * Real.cos θ))
  have hden2_pos : ∀ θ : ℝ, 0 < r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2 := by
    intro θ
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hden1 : 0 < r - s * Real.cos θ := by nlinarith
    have hpyth : r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2 =
        (r - s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2 := by
      linear_combination -s ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [hpyth]
    positivity
  have hF : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F ((r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2)) θ := by
    intro θ _
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hden1 : 0 < r - s * Real.cos θ := by nlinarith
    have hden2 : 0 < r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2 := hden2_pos θ
    have hnum : HasDerivAt (fun x ↦ s * Real.sin x) (s * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul s
    have hden : HasDerivAt (fun x ↦ r - s * Real.cos x) (0 - s * (-Real.sin θ)) θ :=
      (hasDerivAt_const θ r).sub ((Real.hasDerivAt_cos θ).const_mul s)
    have hu_raw := hnum.div hden hden1.ne'
    have hu_val :
        ((s * Real.cos θ) * (r - s * Real.cos θ) -
          (s * Real.sin θ) * (0 - s * (-Real.sin θ))) / (r - s * Real.cos θ) ^ 2 =
        (r * s * Real.cos θ - s ^ 2) / (r - s * Real.cos θ) ^ 2 := by
      congr 1
      linear_combination -s ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [hu_val] at hu_raw
    have harctan := (Real.hasDerivAt_arctan _).comp θ hu_raw
    have hlin : HasDerivAt (fun x ↦ x / r) r⁻¹ θ := by
      simpa using (hasDerivAt_id θ).div_const r
    have htot := hlin.add (harctan.const_mul r⁻¹)
    have hpyth : (r - s * Real.cos θ) ^ 2 + s ^ 2 * Real.sin θ ^ 2 =
        r * (r - s * Real.cos θ * 2) + s ^ 2 := by
      linear_combination s ^ 2 * Real.sin_sq_add_cos_sq θ
    have htot_val :
        r⁻¹ + r⁻¹ * (1 / (1 + (s * Real.sin θ / (r - s * Real.cos θ)) ^ 2) *
          ((r * s * Real.cos θ - s ^ 2) / (r - s * Real.cos θ) ^ 2)) =
        (r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2) := by
      have h1plus : 1 + (s * Real.sin θ / (r - s * Real.cos θ)) ^ 2 =
          (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2) / (r - s * Real.cos θ) ^ 2 := by
        field_simp [hden1.ne']
        exact hpyth
      have hsub_ne : (r - s * Real.cos θ) ^ 2 ≠ 0 := pow_ne_zero 2 hden1.ne'
      have hden2' : -(s * r * Real.cos θ * 2) + s ^ 2 + r ^ 2 ≠ 0 := by linarith
      rw [h1plus, one_div_div, div_mul_div_comm, mul_comm ((r - s * Real.cos θ) ^ 2),
        mul_div_mul_right _ _ hsub_ne]
      field_simp [hr.ne', hden2']
      rw [← mul_inv_cancel₀ hden2']
      ring
    have hF_eq :
        F = (fun x ↦ x / r) +
          fun y ↦ r⁻¹ * (Real.arctan ∘ ((fun x ↦ s * Real.sin x) / fun x ↦ r - s * Real.cos x)) y :=
      rfl
    rw [hF_eq, ← htot_val]
    exact htot
  have hint_cont : ContinuousOn
      (fun θ ↦ (r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2))
      (uIcc 0 (2 * Real.pi)) := by
    refine Continuous.continuousOn ?_
    refine Continuous.div (continuous_const.sub (continuous_const.mul Real.continuous_cos))
      ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const) ?_
    intro θ
    exact (hden2_pos θ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_cont.intervalIntegrable]
  simp only [F, Real.sin_two_pi, Real.sin_zero, zero_div, Real.arctan_zero, mul_zero,
    add_zero, sub_zero]

private lemma poissonAngularIntegral_outer {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2)) = 0 := by
  let F : ℝ → ℝ := fun θ ↦ -(r⁻¹ * Real.arctan (r * Real.sin θ / (s - r * Real.cos θ)))
  have hden2_pos : ∀ θ : ℝ, 0 < r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2 := by
    intro θ
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hden1 : 0 < s - r * Real.cos θ := by nlinarith
    have hpyth : r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2 =
        (s - r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
      linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [hpyth]
    positivity
  have hF : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F ((r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2)) θ := by
    intro θ _
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hden1 : 0 < s - r * Real.cos θ := by nlinarith
    have hden2 : 0 < r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2 := hden2_pos θ
    have hnum : HasDerivAt (fun x ↦ r * Real.sin x) (r * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul r
    have hden : HasDerivAt (fun x ↦ s - r * Real.cos x) (0 - r * (-Real.sin θ)) θ :=
      (hasDerivAt_const θ s).sub ((Real.hasDerivAt_cos θ).const_mul r)
    have hu_raw := hnum.div hden hden1.ne'
    have hu_val :
        ((r * Real.cos θ) * (s - r * Real.cos θ) -
          (r * Real.sin θ) * (0 - r * (-Real.sin θ))) / (s - r * Real.cos θ) ^ 2 =
        (r * s * Real.cos θ - r ^ 2) / (s - r * Real.cos θ) ^ 2 := by
      congr 1
      linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [hu_val] at hu_raw
    have harctan := (Real.hasDerivAt_arctan _).comp θ hu_raw
    have htot := (harctan.const_mul r⁻¹).neg
    have hpyth : (s - r * Real.cos θ) ^ 2 + r ^ 2 * Real.sin θ ^ 2 =
        r * (r - s * Real.cos θ * 2) + s ^ 2 := by
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
    have htot_val :
        -(r⁻¹ * (1 / (1 + (r * Real.sin θ / (s - r * Real.cos θ)) ^ 2) *
          ((r * s * Real.cos θ - r ^ 2) / (s - r * Real.cos θ) ^ 2))) =
        (r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2) := by
      have h1plus : 1 + (r * Real.sin θ / (s - r * Real.cos θ)) ^ 2 =
          (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2) / (s - r * Real.cos θ) ^ 2 := by
        field_simp [hden1.ne']
        exact hpyth
      have hsub_ne : (s - r * Real.cos θ) ^ 2 ≠ 0 := pow_ne_zero 2 hden1.ne'
      rw [h1plus, one_div_div, div_mul_div_comm, mul_comm ((s - r * Real.cos θ) ^ 2),
        mul_div_mul_right _ _ hsub_ne]
      field_simp [hr.ne', hden2.ne']
      ring
    have hF_eq :
        F = -fun y ↦
          r⁻¹ * (Real.arctan ∘ ((fun x ↦ r * Real.sin x) / fun x ↦ s - r * Real.cos x)) y :=
      rfl
    rw [hF_eq, ← htot_val]
    exact htot
  have hint_cont : ContinuousOn
      (fun θ ↦ (r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2))
      (uIcc 0 (2 * Real.pi)) := by
    refine Continuous.continuousOn ?_
    refine Continuous.div (continuous_const.sub (continuous_const.mul Real.continuous_cos))
      ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const) ?_
    intro θ
    exact (hden2_pos θ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_cont.intervalIntegrable]
  simp only [F, Real.sin_two_pi, Real.sin_zero, mul_zero, zero_div, Real.arctan_zero, neg_zero,
    sub_self]

/-- In $d = 2$ with critical logarithmic potential $k = d - 2 = 0$, a spatially constant density
$\rho_0$ on the disk of radius $R$ generates an exact linear radial velocity $v(r) = \pi \rho_0 r$
for every interior radius $0 < r < R$ (End Matter, *Density for long-range interactions*). -/
theorem constDensityVelocity2D_eq_linear {R r : ℝ} (ρ₀ : ℝ) (hr : 0 < r) (hrR : r < R) :
    (∫ s in (0 : ℝ)..R,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2)) * (ρ₀ * s)) =
      Real.pi * ρ₀ * r := by
  have hae_ne : ∀ᵐ s : ℝ, s ≠ r := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
  have hinner : (∫ s in (0 : ℝ)..r,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2)) * (ρ₀ * s)) =
      ∫ s in (0 : ℝ)..r, (2 * Real.pi * ρ₀ / r) * s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ne] with s hne hs
    rw [uIoc_of_le hr.le] at hs
    have hsr : s < r := lt_of_le_of_ne hs.2 hne
    rw [poissonAngularIntegral_inner hr hs.1.le hsr]
    ring
  have houter : (∫ s in r..R,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2)) * (ρ₀ * s)) = 0 := by
    have hzero : (∫ s in r..R,
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2)) * (ρ₀ * s)) =
        ∫ _ in r..R, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [uIoc_of_le hrR.le] at hs
      rw [poissonAngularIntegral_outer hr hs.1, zero_mul]
    rw [hzero, intervalIntegral.integral_zero]
  have hint_in : IntervalIntegrable
      (fun s ↦ (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2)) * (ρ₀ * s))
      volume 0 r := by
    refine (((continuous_const (y := 2 * Real.pi * ρ₀ / r)).mul continuous_id).intervalIntegrable
      0 r).congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae_ne, ae_restrict_mem measurableSet_uIoc] with s hne hs
    rw [uIoc_of_le hr.le] at hs
    have hsr : s < r := lt_of_le_of_ne hs.2 hne
    rw [poissonAngularIntegral_inner hr hs.1.le hsr]
    dsimp only [Pi.mul_apply, id_eq]
    ring
  have hint_out : IntervalIntegrable
      (fun s ↦ (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r - s * Real.cos θ) / (r ^ 2 - 2 * r * s * Real.cos θ + s ^ 2)) * (ρ₀ * s))
      volume r R := by
    refine (intervalIntegrable_const (c := 0)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le hrR.le] at hs
    rw [poissonAngularIntegral_outer hr hs.1, zero_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_in hint_out, hinner, houter,
    add_zero, intervalIntegral.integral_const_mul, integral_id]
  field_simp [hr.ne']
  ring

/-- Generalized self-similar density profile $f(\eta) = (1 - \eta^2)^{(k + 2 - d)/2}$
(Eq. (4), long-range branch $-2 < k < d$). -/
noncomputable def longRangeProfile (d : ℕ) (k η : ℝ) : ℝ :=
  (1 - η ^ 2) ^ ((k + 2 - (d : ℝ)) / 2)

/-- Unfolding lemma for `longRangeProfile`. -/
theorem longRangeProfile_def (d : ℕ) (k η : ℝ) :
    longRangeProfile d k η = (1 - η ^ 2) ^ ((k + 2 - (d : ℝ)) / 2) := by
  unfold longRangeProfile
  rfl

/-- Three qualitative regimes of the rescaled density profile controlled by $k$ relative to
$d - 2$ (Continuum model). -/
inductive ProfileRegime
  | originCentered
  | constantDensity
  | boundaryCentered
  deriving DecidableEq, Repr

/-- Classify the density profile morphology from the power-law exponent $k$ and spatial
dimension $d$ (Continuum model). -/
noncomputable def classifyProfileRegime (d : ℕ) (k : ℝ) : ProfileRegime :=
  if (d : ℝ) - 2 < k then ProfileRegime.originCentered
  else if k = (d : ℝ) - 2 then ProfileRegime.constantDensity
  else ProfileRegime.boundaryCentered

/-- Regime (i) (`k > d - 2`): `longRangeProfile d k` is origin-centered — it attains `1` at
$\eta = 0$, vanishes at $\eta = 1$, and is strictly decreasing on $[0, 1]$
(Continuum model). -/
theorem longRangeProfile_strictAntiOn_of_gt (d : ℕ) {k : ℝ} (hk : (d : ℝ) - 2 < k) :
    StrictAntiOn (longRangeProfile d k) (Icc 0 1) ∧
      longRangeProfile d k 0 = 1 ∧ longRangeProfile d k 1 = 0 := by
  have hexp : 0 < (k + 2 - (d : ℝ)) / 2 := by linarith
  refine ⟨fun x hx y hy hxy ↦ ?_, ?_, ?_⟩
  · rw [longRangeProfile_def, longRangeProfile_def]
    have hy_nonneg : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hlt : 1 - y ^ 2 < 1 - x ^ 2 := by nlinarith [hx.1, hy.1]
    exact Real.rpow_lt_rpow hy_nonneg hlt hexp
  · simp [longRangeProfile_def]
  · rw [longRangeProfile_def]
    norm_num
    exact Real.zero_rpow hexp.ne'

/-- Regime (ii) (`k = d - 2`): `longRangeProfile d (d - 2)` is spatially constant (`= 1`)
(Continuum model and End Matter). -/
theorem longRangeProfile_eq_one_of_eq (d : ℕ) (η : ℝ) :
    longRangeProfile d ((d : ℝ) - 2) η = 1 := by
  rw [longRangeProfile_def]
  have hexp : ((d : ℝ) - 2 + 2 - (d : ℝ)) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero]

/-- Regime (iii) (`k < d - 2`): `longRangeProfile d k` is boundary-centered — it is strictly
increasing on $[0, 1)$ from $f(0) = 1$ and diverges to $+\infty$ at the perimeter $\eta \to 1^-$
(Continuum model). -/
theorem longRangeProfile_strictMonoOn_and_tendsto_top_of_lt (d : ℕ) {k : ℝ}
    (hk : k < (d : ℝ) - 2) :
    StrictMonoOn (longRangeProfile d k) (Ico 0 1) ∧
      longRangeProfile d k 0 = 1 ∧
      Tendsto (longRangeProfile d k) (nhdsWithin 1 (Iio 1)) atTop := by
  have hexp : (k + 2 - (d : ℝ)) / 2 < 0 := by linarith
  refine ⟨fun x hx y hy hxy ↦ ?_, ?_, ?_⟩
  · rw [longRangeProfile_def, longRangeProfile_def]
    have hy_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hlt : 1 - y ^ 2 < 1 - x ^ 2 := by nlinarith [hx.1, hy.1]
    exact Real.rpow_lt_rpow_of_neg hy_pos hlt hexp
  · simp [longRangeProfile_def]
  · have hbase : Tendsto (fun η : ℝ ↦ 1 - η ^ 2) (nhdsWithin 1 (Iio 1)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun η : ℝ ↦ 1 - η ^ 2) :=
          continuous_const.sub (continuous_id.pow 2)
        simpa using hc.tendsto 1 |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num))] with η hη1 hηm1
        simp only [mem_Iio] at hη1
        simp only [mem_Ioi] at hηm1 ⊢
        nlinarith
    set p : ℝ := -((k + 2 - (d : ℝ)) / 2)
    have hp : 0 < p := by dsimp [p]; linarith
    have hpow : Tendsto (fun u : ℝ ↦ u ^ p) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun u : ℝ ↦ u ^ p) :=
          continuous_id.rpow_const (fun _ ↦ Or.inr hp.le)
        simpa [Real.zero_rpow hp.ne'] using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact Real.rpow_pos_of_pos hu p
    have hinv : Tendsto (fun u : ℝ ↦ u ^ (-p)) (nhdsWithin 0 (Ioi 0)) atTop := by
      have h1 : Tendsto (fun u : ℝ ↦ (u ^ p)⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
        tendsto_inv_nhdsGT_zero.comp hpow
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (Real.rpow_neg hu.le p).symm
    have hinv' : Tendsto (fun u : ℝ ↦ u ^ ((k + 2 - (d : ℝ)) / 2))
        (nhdsWithin 0 (Ioi 0)) atTop := by
      convert hinv using 2
      dsimp [p]
      ring
    exact hinv'.comp hbase

end Papers.arxiv_2502_06256
