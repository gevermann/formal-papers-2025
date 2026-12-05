module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "New
   duality in choices of feature spaces via kernel analysis", arXiv:2501.11206,
   https://arxiv.org/abs/2501.11206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Analysis.Distribution.SmoothMap
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2501_11206.FeatureSpaces

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Distribution.ComplexPairing

/-!
# Distributional Feature Spaces and Smooth Reproducing Kernel Hilbert Spaces

Hilbert spaces of compactly supported Schwartz distributions associated to smooth positive-definite
kernels on open subsets of Euclidean space, Laurent Schwartz's smooth reproducing kernel embedding
theorem, distributional orthonormal-basis feature realizations, and one-dimensional power-series
and Szegő-type Dirac-derivative realizations from `arXiv:2501.11206`, proved in Lean with standard
axioms.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ComplexOrder ContDiff Distributions ENNReal InnerProductSpace
  NNReal Topology lp

namespace Papers.arxiv_2501_11206

/-! ### 1. Smooth positive-definite kernels and Laurent Schwartz's smooth-RKHS embedding -/

section SmoothKernel

/-- Canonical zero-extension of a kernel `K : Ω → Ω → ℂ` defined on an open subset
`Ω ⊆ EuclideanSpace ℝ (Fin d)` to the ambient product space. -/
def extendOpenKernel {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (K : Ω → Ω → ℂ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℂ := by
  classical
  exact if hx : p.1 ∈ Ω then if hy : p.2 ∈ Ω then K ⟨p.1, hx⟩ ⟨p.2, hy⟩ else 0 else 0

/-- Definitional unfolding of `extendOpenKernel`. -/
theorem extendOpenKernel_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (K : Ω → Ω → ℂ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    extendOpenKernel K p =
      let _ := Classical.propDecidable
      if hx : p.1 ∈ Ω then if hy : p.2 ∈ Ω then K ⟨p.1, hx⟩ ⟨p.2, hy⟩ else 0 else 0 := by
  classical
  rfl

/-- Evaluation of `extendOpenKernel` at points inside `Ω`. -/
@[simp, grind =]
theorem extendOpenKernel_apply_of_mem {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (K : Ω → Ω → ℂ) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    extendOpenKernel K (x, y) = K ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  simp [extendOpenKernel, hx, hy]

/-- Evaluation of `extendOpenKernel` on coerced elements of `Ω`. -/
@[grind =]
theorem extendOpenKernel_coe {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (K : Ω → Ω → ℂ) (x y : Ω) :
    extendOpenKernel K (x.1, y.1) = K x y :=
  extendOpenKernel_apply_of_mem K x.2 y.2

/-- `extendOpenKernel` vanishes when its first argument lies outside `Ω`. -/
theorem extendOpenKernel_apply_of_notMem_left {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (K : Ω → Ω → ℂ) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Ω) :
    extendOpenKernel K (x, y) = 0 := by
  classical
  simp [extendOpenKernel, hx]

/-- `extendOpenKernel` vanishes when its second argument lies outside `Ω`. -/
theorem extendOpenKernel_apply_of_notMem_right {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (K : Ω → Ω → ℂ) {x y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ Ω) :
    extendOpenKernel K (x, y) = 0 := by
  classical
  by_cases hx : x ∈ Ω <;> simp [extendOpenKernel, hx, hy]

/-- A kernel `K : Ω → Ω → ℂ` on an open set `Ω ⊆ EuclideanSpace ℝ (Fin d)` is smooth (`C^∞`) if
its ambient zero-extension is jointly `C^∞` on `Ω ×ˢ Ω`. -/
def IsSmoothKernel {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (K : Ω → Ω → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (extendOpenKernel K) ((Ω : Set _) ×ˢ (Ω : Set _))

/-- Definitional unfolding of `IsSmoothKernel`. -/
theorem isSmoothKernel_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (K : Ω → Ω → ℂ) :
    IsSmoothKernel K = ContDiffOn ℝ ∞ (extendOpenKernel K) ((Ω : Set _) ×ˢ (Ω : Set _)) := by
  rfl

/-- Unfolding equivalence for `IsSmoothKernel`. -/
@[simp, grind =]
theorem isSmoothKernel_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ} :
    IsSmoothKernel K ↔ ContDiffOn ℝ ∞ (extendOpenKernel K) ((Ω : Set _) ×ˢ (Ω : Set _)) := by
  rfl

/-- Any kernel `K : Ω → Ω → ℂ` agreeing on `Ω × Ω` with a jointly `C^∞` ambient function on
`Ω ×ˢ Ω` is smooth. -/
theorem isSmoothKernel_of_contDiffOn {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Ω → Ω → ℂ} {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ}
    (hG : ContDiffOn ℝ ∞ G ((Ω : Set _) ×ˢ (Ω : Set _)))
    (hKG : ∀ x y : Ω, K x y = G (x.1, y.1)) :
    IsSmoothKernel K :=
  hG.congr fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by rw [extendOpenKernel_apply_of_mem K hx hy, hKG ⟨x, hx⟩ ⟨y, hy⟩]

end SmoothKernel

section LaurentSchwartzSmoothRKHS

private theorem norm_sub_sq_eq_re_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) :
    ‖u - v‖ ^ 2 = (⟪u, u⟫_ℂ - ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ + ⟪v, v⟫_ℂ).re := by
  have h : ⟪u - v, u - v⟫_ℂ = ⟪u, u⟫_ℂ - ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ + ⟪v, v⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, h]

private theorem continuousAt_of_contDiffOn_inner {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : EuclideanSpace ℝ (Fin d) → H}
    (hG : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪Φ p.1, Φ p.2⟫_ℂ) ((Ω : Set _) ×ˢ (Ω : Set _)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ContinuousAt Φ x := by
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦ ⟪Φ p.1, Φ p.2⟫_ℂ
  have hopen :
      IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin d))) ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    Ω.isOpen.prod Ω.isOpen
  have hcont : ContinuousAt G (x, x) := hG.continuousOn.continuousAt (hopen.mem_nhds ⟨hx, hx⟩)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hyy : Tendsto (fun y ↦ G (y, y)) (𝓝 x) (𝓝 (G (x, x))) :=
    hcont.tendsto.comp (continuous_id.prodMk continuous_id).continuousAt
  have hyx : Tendsto (fun y ↦ G (y, x)) (𝓝 x) (𝓝 (G (x, x))) :=
    hcont.tendsto.comp (continuous_id.prodMk continuous_const).continuousAt
  have hxy : Tendsto (fun y ↦ G (x, y)) (𝓝 x) (𝓝 (G (x, x))) :=
    hcont.tendsto.comp (continuous_const.prodMk continuous_id).continuousAt
  have hsq : Tendsto (fun y ↦ ‖Φ y - Φ x‖ ^ 2) (𝓝 x) (𝓝 0) := by
    have hre : Tendsto (fun y ↦ (G (y, y) - G (y, x) - G (x, y) + G (x, x)).re) (𝓝 x) (𝓝 0) := by
      have hc : Tendsto (fun y ↦ G (y, y) - G (y, x) - G (x, y) + G (x, x)) (𝓝 x)
          (𝓝 (G (x, x) - G (x, x) - G (x, x) + G (x, x))) :=
        ((hyy.sub hyx).sub hxy).add tendsto_const_nhds
      rw [show G (x, x) - G (x, x) - G (x, x) + G (x, x) = 0 by ring] at hc
      have hrc : Tendsto (fun y ↦ (G (y, y) - G (y, x) - G (x, y) + G (x, x)).re)
          (𝓝 x) (𝓝 (0 : ℂ).re) := Complex.continuous_re.continuousAt.tendsto.comp hc
      simpa using hrc
    exact hre.congr fun y ↦ (norm_sub_sq_eq_re_gram (Φ y) (Φ x)).symm
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

private theorem rect_second_diff_bound {g : ℝ × ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ContDiffOn ℝ ∞ g (Ioo (-δ) δ ×ˢ Ioo (-δ) δ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 δ, ∀ {s t : ℝ}, |s| < r → |t| < r → s ≠ 0 → t ≠ 0 →
      ‖(s⁻¹ : ℂ) * (t⁻¹ : ℂ) * (g (s, t) - g (s, 0) - g (0, t) + g (0, 0)) -
        fderiv ℝ (fun p ↦ fderiv ℝ g p (1, 0)) (0, 0) (0, 1)‖ ≤ ε := by
  let U : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ U := ⟨⟨by linarith, hδ⟩, ⟨by linarith, hδ⟩⟩
  let k₁ : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ g p (1, 0)
  have hk₁_smooth : ContDiffOn ℝ ∞ k₁ U :=
    (hg.fderiv_of_isOpen (m := (∞ : WithTop ℕ∞)) hU_open le_rfl).clm_apply contDiffOn_const
  let k₂₁ : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ k₁ p (0, 1)
  have hk₂₁_cont : ContinuousAt k₂₁ (0, 0) :=
    ((hk₁_smooth.fderiv_of_isOpen (m := (∞ : WithTop ℕ∞)) hU_open le_rfl).clm_apply
      contDiffOn_const).continuousOn.continuousAt (hU_open.mem_nhds h00)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hk₂₁_cont ε hε
  let r : ℝ := min r₀ (δ / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (half_pos hδ)
  have hr_lt_δ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  refine ⟨r, ⟨hr_pos, hr_lt_δ⟩, fun {s t} hs ht hs0 ht0 ↦ ?_⟩
  have hseg_abs : ∀ {a x : ℝ}, x ∈ segment ℝ (0 : ℝ) a → |x| ≤ |a| := by
    rintro a x ⟨u, v, hu, hv, huv, rfl⟩
    simp only [smul_eq_mul, mul_zero, zero_add]
    rw [abs_mul, abs_of_nonneg hv]
    exact mul_le_of_le_one_left (abs_nonneg a) (by linarith)
  let M : ℂ := k₂₁ (0, 0)
  let ψ : ℝ → ℂ := fun u ↦ g (u, t) - g (u, 0) - ((u * t : ℝ) : ℂ) * M
  let ψ' : ℝ → ℂ := fun u ↦ k₁ (u, t) - k₁ (u, 0) - (t : ℂ) * M
  have hψ_deriv : ∀ u ∈ segment ℝ (0 : ℝ) s, HasDerivWithinAt ψ (ψ' u) (segment ℝ 0 s) u := by
    intro u hu
    have hu_lt : |u| < δ := (hseg_abs hu).trans_lt (hs.trans hr_lt_δ)
    have ht_lt : |t| < δ := ht.trans hr_lt_δ
    have hut : (u, t) ∈ U := ⟨abs_lt.mp hu_lt, abs_lt.mp ht_lt⟩
    have hu0 : (u, (0 : ℝ)) ∈ U := ⟨abs_lt.mp hu_lt, ⟨by linarith, hδ⟩⟩
    have hd1 : HasDerivAt (fun x : ℝ ↦ g (x, t)) (k₁ (u, t)) u := by
      have hfd := ((hg.contDiffAt (hU_open.mem_nhds hut)).differentiableAt (by simp)).hasFDerivAt
      exact hfd.comp_hasDerivAt u (HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u t))
    have hd2 : HasDerivAt (fun x : ℝ ↦ g (x, 0)) (k₁ (u, 0)) u := by
      have hfd := ((hg.contDiffAt (hU_open.mem_nhds hu0)).differentiableAt (by simp)).hasFDerivAt
      exact hfd.comp_hasDerivAt u
        (HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u (0 : ℝ)))
    have hd3 : HasDerivAt (fun x : ℝ ↦ ((x * t : ℝ) : ℂ) * M) ((t : ℂ) * M) u := by
      have hlin : (fun x : ℝ ↦ ((x * t : ℝ) : ℂ) * M) = fun x : ℝ ↦ x • ((t : ℂ) * M) := by
        ext x; simp [Complex.real_smul, mul_assoc]
      rw [hlin]
      simpa using (hasDerivAt_id u).smul_const ((t : ℂ) * M)
    exact ((hd1.sub hd2).sub hd3).hasDerivWithinAt
  have hψ'_bound : ∀ u ∈ segment ℝ (0 : ℝ) s, ‖ψ' u‖ ≤ ε * |t| := by
    intro u hu
    have hu_r : |u| < r := (hseg_abs hu).trans_lt hs
    let θ : ℝ → ℂ := fun w ↦ k₁ (u, w) - (w : ℂ) * M
    let θ' : ℝ → ℂ := fun w ↦ k₂₁ (u, w) - M
    have hθ_deriv : ∀ w ∈ segment ℝ (0 : ℝ) t,
        HasDerivWithinAt θ (θ' w) (segment ℝ 0 t) w := by
      intro w hw
      have hw_lt : |w| < δ := (hseg_abs hw).trans_lt (ht.trans hr_lt_δ)
      have hu_lt : |u| < δ := hu_r.trans hr_lt_δ
      have huw : (u, w) ∈ U := ⟨abs_lt.mp hu_lt, abs_lt.mp hw_lt⟩
      have hd1 : HasDerivAt (fun y : ℝ ↦ k₁ (u, y)) (k₂₁ (u, w)) w := by
        have hfd :=
          ((hk₁_smooth.contDiffAt (hU_open.mem_nhds huw)).differentiableAt (by simp)).hasFDerivAt
        exact hfd.comp_hasDerivAt w (HasDerivAt.prodMk (hasDerivAt_const w u) (hasDerivAt_id w))
      have hd2 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * M) M w := by
        have hlin : (fun y : ℝ ↦ (y : ℂ) * M) = fun y : ℝ ↦ y • M := by
          ext y; simp [Complex.real_smul]
        rw [hlin]
        simpa using (hasDerivAt_id w).smul_const M
      exact (hd1.sub hd2).hasDerivWithinAt
    have hθ'_bound : ∀ w ∈ segment ℝ (0 : ℝ) t, ‖θ' w‖ ≤ ε := by
      intro w hw
      have hw_r : |w| < r := (hseg_abs hw).trans_lt ht
      have hdist : dist (u, w) (0, 0) < r₀ := by
        rw [Prod.dist_eq]
        have hu_dist : dist u 0 < r₀ := by
          simpa [Real.dist_eq] using hu_r.trans_le (min_le_left _ _)
        have hw_dist : dist w 0 < r₀ := by
          simpa [Real.dist_eq] using hw_r.trans_le (min_le_left _ _)
        exact max_lt hu_dist hw_dist
      exact (dist_eq_norm (k₂₁ (u, w)) M ▸ (hr₀ hdist).le)
    have hmvt := (convex_segment (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hθ_deriv hθ'_bound (left_mem_segment ℝ 0 t) (right_mem_segment ℝ 0 t)
    have hθ_diff : θ t - θ 0 = ψ' u := by simp [θ, ψ']; ring
    simpa [hθ_diff, Real.norm_eq_abs] using hmvt
  have hmvt_s := (convex_segment (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    hψ_deriv hψ'_bound (left_mem_segment ℝ 0 s) (right_mem_segment ℝ 0 s)
  have hψ_diff : ψ s - ψ 0 =
      (g (s, t) - g (s, 0) - g (0, t) + g (0, 0)) - (s : ℂ) * (t : ℂ) * M := by
    simp [ψ]; ring
  rw [hψ_diff, sub_zero, Real.norm_eq_abs] at hmvt_s
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have hident : (s⁻¹ : ℂ) * (t⁻¹ : ℂ) * (g (s, t) - g (s, 0) - g (0, t) + g (0, 0)) - M =
      (s⁻¹ : ℂ) * (t⁻¹ : ℂ) *
        ((g (s, t) - g (s, 0) - g (0, t) + g (0, 0)) - (s : ℂ) * (t : ℂ) * M) := by
    rw [mul_sub]
    congr 1
    calc M = ((s⁻¹ : ℂ) * (s : ℂ)) * ((t⁻¹ : ℂ) * (t : ℂ)) * M := by
          rw [inv_mul_cancel₀ hsc, inv_mul_cancel₀ htc, one_mul, one_mul]
      _ = (s⁻¹ : ℂ) * (t⁻¹ : ℂ) * ((s : ℂ) * (t : ℂ) * M) := by ring
  rw [hident, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have habs_pos : 0 < |s| * |t| := mul_pos (abs_pos.mpr hs0) (abs_pos.mpr ht0)
  calc |s|⁻¹ * |t|⁻¹ * ‖(g (s, t) - g (s, 0) - g (0, t) + g (0, 0)) - (s : ℂ) * (t : ℂ) * M‖
      ≤ |s|⁻¹ * |t|⁻¹ * (ε * |t| * |s|) := by gcongr
    _ = ε * ((|s| * |t|)⁻¹ * (|s| * |t|)) := by rw [mul_inv]; ring
    _ = ε := by rw [inv_mul_cancel₀ habs_pos.ne', mul_one]

private theorem exists_hasDerivAt_line_of_contDiffOn_inner {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Φ : EuclideanSpace ℝ (Fin d) → H}
    (hG : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪Φ p.1, Φ p.2⟫_ℂ) ((Ω : Set _) ×ˢ (Ω : Set _)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ w : H, HasDerivAt (fun t : ℝ ↦ Φ (x + t • v)) w 0 := by
  have hline_cont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem0 : (0 : ℝ) ∈ (fun t : ℝ ↦ x + t • v) ⁻¹' (Ω : Set _) := by simp [hx]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (Ω.isOpen.preimage hline_cont) 0 hmem0
  let g : ℝ × ℝ → ℂ := fun p ↦ ⟪Φ (x + p.1 • v), Φ (x + p.2 • v)⟫_ℂ
  have hg : ContDiffOn ℝ ∞ g (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) := by
    have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (x + p.1 • v, x + p.2 • v)) :=
      (contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk
        (contDiff_const.add (contDiff_snd.smul contDiff_const))
    refine hG.comp hmap.contDiffOn ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    exact ⟨hball (by simpa [Real.dist_eq, abs_lt] using hs),
      hball (by simpa [Real.dist_eq, abs_lt] using ht)⟩
  let Δ : ℝ → H := fun t ↦ t⁻¹ • (Φ (x + t • v) - Φ x)
  have hcauchy : Cauchy (Filter.map Δ (𝓝[≠] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε₀ hε₀ ↦ ?_⟩
    have hε : 0 < (ε₀ / 2) ^ 2 / 4 := by positivity
    obtain ⟨r, ⟨hr_pos, _⟩, hr_est⟩ := rect_second_diff_bound hδ hg hε
    let S : Set ℝ := Metric.ball 0 r \ {0}
    have hS : S ∈ 𝓝[≠] (0 : ℝ) :=
      sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr_pos) {0}
    refine ⟨Δ '' S, Filter.image_mem_map hS, ?_⟩
    rintro _ ⟨s, ⟨hs_ball, hs_ne⟩, rfl⟩ _ ⟨t, ⟨ht_ball, ht_ne⟩, rfl⟩
    have hs_abs : |s| < r := by simpa [Real.dist_eq] using hs_ball
    have ht_abs : |t| < r := by simpa [Real.dist_eq] using ht_ball
    have hinner_Δ : ∀ a b : ℝ,
        ⟪Δ a, Δ b⟫_ℂ = (a⁻¹ : ℂ) * (b⁻¹ : ℂ) * (g (a, b) - g (a, 0) - g (0, b) + g (0, 0)) := by
      intro a b
      have ha : Δ a = ((a⁻¹ : ℝ) : ℂ) • (Φ (x + a • v) - Φ x) :=
        (Complex.coe_smul a⁻¹ (Φ (x + a • v) - Φ x)).symm
      have hb : Δ b = ((b⁻¹ : ℝ) : ℂ) • (Φ (x + b • v) - Φ x) :=
        (Complex.coe_smul b⁻¹ (Φ (x + b • v) - Φ x)).symm
      rw [ha, hb, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_inv,
        inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [g, zero_smul, add_zero]
      rw [Complex.ofReal_inv]
      ring
    let M : ℂ := fderiv ℝ (fun p ↦ fderiv ℝ g p (1, 0)) (0, 0) (0, 1)
    have hss := hr_est hs_abs hs_abs hs_ne hs_ne
    have hst := hr_est hs_abs ht_abs hs_ne ht_ne
    have hts := hr_est ht_abs hs_abs ht_ne hs_ne
    have htt := hr_est ht_abs ht_abs ht_ne ht_ne
    rw [← hinner_Δ s s] at hss
    rw [← hinner_Δ s t] at hst
    rw [← hinner_Δ t s] at hts
    rw [← hinner_Δ t t] at htt
    have hsq_le : ‖Δ s - Δ t‖ ^ 2 ≤ (ε₀ / 2) ^ 2 := by
      rw [norm_sub_sq_eq_re_gram]
      have hcomb : ⟪Δ s, Δ s⟫_ℂ - ⟪Δ s, Δ t⟫_ℂ - ⟪Δ t, Δ s⟫_ℂ + ⟪Δ t, Δ t⟫_ℂ =
          (⟪Δ s, Δ s⟫_ℂ - M) - (⟪Δ s, Δ t⟫_ℂ - M) - (⟪Δ t, Δ s⟫_ℂ - M) + (⟪Δ t, Δ t⟫_ℂ - M) := by
        ring
      rw [hcomb]
      calc ((⟪Δ s, Δ s⟫_ℂ - M) - (⟪Δ s, Δ t⟫_ℂ - M) -
              (⟪Δ t, Δ s⟫_ℂ - M) + (⟪Δ t, Δ t⟫_ℂ - M)).re
          ≤ ‖(⟪Δ s, Δ s⟫_ℂ - M) - (⟪Δ s, Δ t⟫_ℂ - M) -
              (⟪Δ t, Δ s⟫_ℂ - M) + (⟪Δ t, Δ t⟫_ℂ - M)‖ := Complex.re_le_norm _
        _ ≤ ‖⟪Δ s, Δ s⟫_ℂ - M‖ + ‖⟪Δ s, Δ t⟫_ℂ - M‖ +
              ‖⟪Δ t, Δ s⟫_ℂ - M‖ + ‖⟪Δ t, Δ t⟫_ℂ - M‖ := by
            calc ‖(⟪Δ s, Δ s⟫_ℂ - M) - (⟪Δ s, Δ t⟫_ℂ - M) -
                    (⟪Δ t, Δ s⟫_ℂ - M) + (⟪Δ t, Δ t⟫_ℂ - M)‖
                ≤ ‖(⟪Δ s, Δ s⟫_ℂ - M) - (⟪Δ s, Δ t⟫_ℂ - M) - (⟪Δ t, Δ s⟫_ℂ - M)‖ +
                    ‖⟪Δ t, Δ t⟫_ℂ - M‖ := norm_add_le _ _
              _ ≤ ‖(⟪Δ s, Δ s⟫_ℂ - M) - (⟪Δ s, Δ t⟫_ℂ - M)‖ + ‖⟪Δ t, Δ s⟫_ℂ - M‖ +
                    ‖⟪Δ t, Δ t⟫_ℂ - M‖ := by gcongr; exact norm_sub_le _ _
              _ ≤ ‖⟪Δ s, Δ s⟫_ℂ - M‖ + ‖⟪Δ s, Δ t⟫_ℂ - M‖ + ‖⟪Δ t, Δ s⟫_ℂ - M‖ +
                    ‖⟪Δ t, Δ t⟫_ℂ - M‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ (ε₀ / 2) ^ 2 / 4 + (ε₀ / 2) ^ 2 / 4 + (ε₀ / 2) ^ 2 / 4 + (ε₀ / 2) ^ 2 / 4 := by
            gcongr
        _ = (ε₀ / 2) ^ 2 := by ring
    have hnorm_le : ‖Δ s - Δ t‖ ≤ ε₀ / 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
    rw [dist_eq_norm]
    linarith
  obtain ⟨w, hw⟩ := CompleteSpace.complete hcauchy
  refine ⟨w, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  exact Filter.Tendsto.congr (fun t ↦ by simp [Δ]) hw

private def hilbertPartial {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : EuclideanSpace ℝ (Fin d) → H) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : H :=
  deriv (fun t : ℝ ↦ Φ (x + t • EuclideanSpace.single j 1)) 0

private theorem hasDerivAt_hilbertPartial {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Φ : EuclideanSpace ℝ (Fin d) → H}
    (hG : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪Φ p.1, Φ p.2⟫_ℂ) ((Ω : Set _) ×ˢ (Ω : Set _)))
    (j : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    HasDerivAt (fun t : ℝ ↦ Φ (x + t • EuclideanSpace.single j 1)) (hilbertPartial Φ j x) 0 := by
  obtain ⟨w, hw⟩ := exists_hasDerivAt_line_of_contDiffOn_inner hG hx (EuclideanSpace.single j 1)
  rwa [hilbertPartial, hw.deriv]

private theorem inner_hilbertPartial_eq_mixed_fderiv {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Φ : EuclideanSpace ℝ (Fin d) → H}
    (hG : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪Φ p.1, Φ p.2⟫_ℂ) ((Ω : Set _) ×ˢ (Ω : Set _)))
    (j k : Fin d) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ⟪hilbertPartial Φ j x, hilbertPartial Φ k y⟫_ℂ =
      fderiv ℝ (fun p ↦ fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ⟪Φ q.1, Φ q.2⟫_ℂ) p (EuclideanSpace.single j 1, 0)) (x, y)
        (0, EuclideanSpace.single k 1) := by
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ := fun q ↦ ⟪Φ q.1, Φ q.2⟫_ℂ
  have hopen :
      IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin d))) ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    Ω.isOpen.prod Ω.isOpen
  have hstep1 : ∀ {z w : EuclideanSpace ℝ (Fin d)}, z ∈ Ω → w ∈ Ω →
      ⟪hilbertPartial Φ j z, Φ w⟫_ℂ = fderiv ℝ G (z, w) (EuclideanSpace.single j 1, 0) := by
    intro z w hz hw
    let Lleft : H →L[ℝ] ℂ :=
      Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ (Φ w)).restrictScalars ℝ)
    have hLleft_apply : ∀ u : H, Lleft u = ⟪u, Φ w⟫_ℂ := fun u ↦ by
      change conj ⟪Φ w, u⟫_ℂ = ⟪u, Φ w⟫_ℂ
      exact inner_conj_symm u (Φ w)
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ ⟪Φ (z + t • EuclideanSpace.single j 1), Φ w⟫_ℂ)
        ⟪hilbertPartial Φ j z, Φ w⟫_ℂ 0 := by
      simpa [Function.comp_def, hLleft_apply] using
        Lleft.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_hilbertPartial hG j hz)
    have hd_rhs : HasDerivAt (fun t : ℝ ↦ G (z + t • EuclideanSpace.single j 1, w))
        (fderiv ℝ G (z, w) (EuclideanSpace.single j 1, 0)) 0 := by
      have hG_diff : DifferentiableAt ℝ G (z, w) :=
        (hG.contDiffAt (hopen.mem_nhds ⟨hz, hw⟩)).differentiableAt (by simp)
      have hcurve : HasDerivAt (fun t : ℝ ↦ (z + t • EuclideanSpace.single j 1, w))
          (EuclideanSpace.single j 1, 0) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ z + t • EuclideanSpace.single j 1)
            (EuclideanSpace.single j 1) 0 := by
          simpa using
            ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add z
        exact h1.prodMk (hasDerivAt_const 0 w)
      have hcomp := (show HasFDerivAt G (fderiv ℝ G (z, w))
        (z + (0 : ℝ) • EuclideanSpace.single j 1, w) from by
          simpa using hG_diff.hasFDerivAt).comp_hasDerivAt 0 hcurve
      exact hcomp.congr_deriv (by simp)
    exact hd_lhs.unique hd_rhs
  let G₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ :=
    fun p ↦ fderiv ℝ G p (EuclideanSpace.single j 1, 0)
  have hG₁_smooth : ContDiffOn ℝ ∞ G₁ ((Ω : Set _) ×ˢ (Ω : Set _)) :=
    (hG.fderiv_of_isOpen (m := (∞ : WithTop ℕ∞)) hopen le_rfl).clm_apply contDiffOn_const
  let Lright : H →L[ℝ] ℂ := (innerSL ℂ (hilbertPartial Φ j x)).restrictScalars ℝ
  have hd_lhs2 : HasDerivAt (fun t : ℝ ↦ ⟪hilbertPartial Φ j x,
      Φ (y + t • EuclideanSpace.single k 1)⟫_ℂ)
      ⟪hilbertPartial Φ j x, hilbertPartial Φ k y⟫_ℂ 0 := by
    simpa [Lright, Function.comp_def] using
      Lright.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_hilbertPartial hG k hy)
  have hev : (fun t : ℝ ↦ ⟪hilbertPartial Φ j x, Φ (y + t • EuclideanSpace.single k 1)⟫_ℂ)
      =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ ↦ G₁ (x, y + t • EuclideanSpace.single k 1)) := by
    have hcont : Continuous (fun t : ℝ ↦ y + t • EuclideanSpace.single k 1) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (by simpa using Ω.isOpen.mem_nhds hy)]
      with t ht
    exact hstep1 hx ht
  have hd_rhs2 : HasDerivAt (fun t : ℝ ↦ G₁ (x, y + t • EuclideanSpace.single k 1))
      (fderiv ℝ G₁ (x, y) (0, EuclideanSpace.single k 1)) 0 := by
    have hG₁_diff : DifferentiableAt ℝ G₁ (x, y) :=
      (hG₁_smooth.contDiffAt (hopen.mem_nhds ⟨hx, hy⟩)).differentiableAt (by simp)
    have hcurve : HasDerivAt (fun t : ℝ ↦ (x, y + t • EuclideanSpace.single k 1))
        (0, EuclideanSpace.single k 1) 0 := by
      have h2 : HasDerivAt (fun t : ℝ ↦ y + t • EuclideanSpace.single k 1)
          (EuclideanSpace.single k 1) 0 := by
        simpa using
          ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add y
      exact (hasDerivAt_const (0 : ℝ) x).prodMk h2
    have hcomp := (show HasFDerivAt G₁ (fderiv ℝ G₁ (x, y))
      (x, y + (0 : ℝ) • EuclideanSpace.single k 1) from by
        simpa using hG₁_diff.hasFDerivAt).comp_hasDerivAt 0 hcurve
    exact hcomp.congr_deriv (by simp)
  exact (hd_lhs2.congr_of_eventuallyEq hev.symm).unique hd_rhs2

private theorem contDiffOn_inner_hilbertPartial {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Φ : EuclideanSpace ℝ (Fin d) → H}
    (hG : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪Φ p.1, Φ p.2⟫_ℂ) ((Ω : Set _) ×ˢ (Ω : Set _)))
    (j : Fin d) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪hilbertPartial Φ j p.1, hilbertPartial Φ j p.2⟫_ℂ) ((Ω : Set _) ×ˢ (Ω : Set _)) := by
  have hopen :
      IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin d))) ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    Ω.isOpen.prod Ω.isOpen
  have h1 : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ (fun q : _ × _ ↦ ⟪Φ q.1, Φ q.2⟫_ℂ) p
      (EuclideanSpace.single j 1, 0)) ((Ω : Set _) ×ˢ (Ω : Set _)) :=
    (hG.fderiv_of_isOpen (m := (∞ : WithTop ℕ∞)) hopen le_rfl).clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ
      (fun r : _ × _ ↦ ⟪Φ r.1, Φ r.2⟫_ℂ) q (EuclideanSpace.single j 1, 0)) p
      (0, EuclideanSpace.single j 1)) ((Ω : Set _) ×ˢ (Ω : Set _)) :=
    (h1.fderiv_of_isOpen (m := (∞ : WithTop ℕ∞)) hopen le_rfl).clm_apply contDiffOn_const
  exact h2.congr fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ inner_hilbertPartial_eq_mixed_fderiv hG j j hx hy

private theorem hasFDerivAt_of_continuousAt_partials {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Φ : EuclideanSpace ℝ (Fin d) → H} {Φ' : Fin d → EuclideanSpace ℝ (Fin d) → H}
    (hpart : ∀ j : Fin d, ∀ y ∈ Ω,
      HasDerivAt (fun t : ℝ ↦ Φ (y + t • EuclideanSpace.single j 1)) (Φ' j y) 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (hcont : ∀ j : Fin d, ContinuousAt (Φ' j) x) :
    HasFDerivAt Φ (∑ j : Fin d,
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight (Φ' j x)) x := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] H :=
    ∑ j : Fin d, (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight (Φ' j x)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  let ε : ℝ := c / (d + 1 : ℝ)
  have hε : 0 < ε := div_pos hc (by positivity)
  have hS_nhds : ((Ω : Set _) ∩ ⋂ j : Fin d, {y | ‖Φ' j y - Φ' j x‖ ≤ ε}) ∈ 𝓝 x :=
    Filter.inter_mem (Ω.isOpen.mem_nhds hx) <| Filter.iInter_mem.mpr fun j ↦ by
      have hcb := (hcont j).preimage_mem_nhds (Metric.closedBall_mem_nhds (Φ' j x) hε)
      filter_upwards [hcb] with y hy
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hS_nhds
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hr] with h hh
  have hh_norm : ‖h‖ < r := by simpa using hh
  let s : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦
    x + ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < m), h j • EuclideanSpace.single j 1
  have hs_zero : s 0 = x := by simp [s]
  have hs_d : s d = x + h := by
    have hfilt : Finset.univ.filter (fun j : Fin d ↦ j.1 < d) = Finset.univ :=
      Finset.filter_eq_self.mpr fun j _ ↦ j.2
    have hsum : ∑ j : Fin d, h j • EuclideanSpace.single j (1 : ℝ) = h := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr h
    simp [s, hsum]
  have hs_succ : ∀ k : Fin d, s (k.1 + 1) = s k.1 + h k • EuclideanSpace.single k 1 := fun k ↦ by
    have hfilt : Finset.univ.filter (fun j : Fin d ↦ j.1 < k.1 + 1) =
        insert k (Finset.univ.filter (fun j : Fin d ↦ j.1 < k.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim Or.inr (fun heq ↦ Or.inl (Fin.ext heq)),
        fun hj ↦ hj.elim (fun hjk ↦ by subst hjk; omega) (fun hjlt ↦ by omega)⟩
    have hnotmem : k ∉ Finset.univ.filter (fun j : Fin d ↦ j.1 < k.1) := by simp
    simp only [s, hfilt, Finset.sum_insert hnotmem]
    abel
  have htele : Φ (x + h) - Φ x - L h =
      ∑ k : Fin d, (Φ (s k.1 + h k • EuclideanSpace.single k 1) - Φ (s k.1) - h k • Φ' k x) := by
    have hrange : ∑ m ∈ Finset.range d, (Φ (s (m + 1)) - Φ (s m)) = Φ (x + h) - Φ x := by
      rw [Finset.sum_range_sub (fun m ↦ Φ (s m)) d, hs_d, hs_zero]
    have hfin : ∑ k : Fin d, (Φ (s k.1 + h k • EuclideanSpace.single k 1) - Φ (s k.1)) =
        Φ (x + h) - Φ x := by
      rw [← hrange, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hs_succ k]
    have hL : L h = ∑ k : Fin d, h k • Φ' k x := by
      simp [L]
    rw [← hfin, hL, ← Finset.sum_sub_distrib]
  have hseg_abs : ∀ {a u : ℝ}, u ∈ segment ℝ (0 : ℝ) a → |u| ≤ |a| := by
    rintro a u ⟨p, q, hp, hq, hpq, rfl⟩
    simp only [smul_eq_mul, mul_zero, zero_add]
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_of_le_one_left (abs_nonneg a) (by linarith)
  have hterm_le : ∀ k : Fin d,
      ‖Φ (s k.1 + h k • EuclideanSpace.single k 1) - Φ (s k.1) - h k • Φ' k x‖ ≤ ε * ‖h‖ := by
    intro k
    have hmem_seg : ∀ t ∈ segment ℝ (0 : ℝ) (h k),
        s k.1 + t • EuclideanSpace.single k 1 ∈ (Ω : Set _) ∧
          ‖Φ' k (s k.1 + t • EuclideanSpace.single k 1) - Φ' k x‖ ≤ ε := by
      intro t ht
      let z : EuclideanSpace ℝ (Fin d) := (s k.1 + t • EuclideanSpace.single k 1) - x
      have hz_coord : ∀ i : Fin d, ‖z i‖ ^ 2 ≤ ‖h i‖ ^ 2 := fun i ↦ by
        have hzi : z i =
            (if i.1 < k.1 then h i else 0) + (if i = k then t else 0) := by
          dsimp only [z, s]
          rw [add_assoc, add_sub_cancel_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          congr 1
          · change (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k.1),
                h j • EuclideanSpace.single j (1 : ℝ)) i = _
            have hof : ∀ (S : Finset (Fin d)) (g : Fin d → EuclideanSpace ℝ (Fin d)),
                (∑ j ∈ S, g j) i = ∑ j ∈ S, g j i := fun S g ↦ by
              induction S using Finset.cons_induction with
              | empty => rfl
              | cons a S ha ih =>
                rw [Finset.sum_cons, PiLp.add_apply, ih, Finset.sum_cons]
            rw [hof]
            by_cases hik : i.1 < k.1
            · rw [Finset.sum_eq_single i]
              · simp [hik]
              · intro j _ hji; simp [hji]
              · intro hi_not
                exfalso
                exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩)
            · rw [Finset.sum_eq_zero]
              · simp [hik]
              · intro j hj
                have hji : i ≠ j := fun heq ↦ hik (heq ▸ (Finset.mem_filter.mp hj).2)
                simp [hji]
          · simp [PiLp.single_apply]
        rw [hzi]
        by_cases hik : i = k
        · subst hik
          simp only [lt_irrefl, ↓reduceIte, zero_add, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg t) (hseg_abs ht) 2
        · simp only [hik, ↓reduceIte, add_zero]
          split_ifs
          · exact le_rfl
          · simp [sq_nonneg]
      have hz_norm : ‖z‖ ≤ ‖h‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hz_coord i)
      have hdist_lt : dist (s k.1 + t • EuclideanSpace.single k 1) x < r := by
        rw [dist_eq_norm]
        exact hz_norm.trans_lt hh_norm
      have hS_mem := hball hdist_lt
      exact ⟨hS_mem.1, Set.mem_iInter.mp hS_mem.2 k⟩
    let γ : ℝ → H := fun t ↦ Φ (s k.1 + t • EuclideanSpace.single k 1) - t • Φ' k x
    let γ' : ℝ → H := fun t ↦ Φ' k (s k.1 + t • EuclideanSpace.single k 1) - Φ' k x
    have hγ_deriv : ∀ t ∈ segment ℝ (0 : ℝ) (h k),
        HasDerivWithinAt γ (γ' t) (segment ℝ 0 (h k)) t := by
      intro t ht
      have hyt_Ω : s k.1 + t • EuclideanSpace.single k 1 ∈ Ω := (hmem_seg t ht).1
      have hd0 := hpart k (s k.1 + t • EuclideanSpace.single k 1) hyt_Ω
      have hshift : HasDerivAt (fun u : ℝ ↦ u - t) 1 t :=
        (hasDerivAt_id t).sub_const t
      have hd_comp : HasDerivAt (fun u : ℝ ↦ Φ (s k.1 + u • EuclideanSpace.single k 1))
          (Φ' k (s k.1 + t • EuclideanSpace.single k 1)) t := by
        have hsub0 : t - t = 0 := sub_self t
        have hc := HasDerivAt.scomp (𝕜 := ℝ) t
          (g₁ := fun u : ℝ ↦ Φ (s k.1 + t • EuclideanSpace.single k 1 +
            u • EuclideanSpace.single k 1))
          (h := fun u : ℝ ↦ u - t)
          (by simpa only [hsub0] using hd0) hshift
        simp only [one_smul] at hc
        refine hc.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
        dsimp only [Function.comp_def]
        exact congrArg Φ (by rw [sub_smul]; abel)
      exact ((hd_comp.sub ((hasDerivAt_id t).smul_const (Φ' k x))).congr_deriv
        (by simp [γ'])).hasDerivWithinAt
    have hγ'_bound : ∀ t ∈ segment ℝ (0 : ℝ) (h k), ‖γ' t‖ ≤ ε :=
      fun t ht ↦ (hmem_seg t ht).2
    have hmvt := (convex_segment (0 : ℝ) (h k)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hγ_deriv hγ'_bound (left_mem_segment ℝ 0 (h k)) (right_mem_segment ℝ 0 (h k))
    have hγ_diff : γ (h k) - γ 0 =
        Φ (s k.1 + h k • EuclideanSpace.single k 1) - Φ (s k.1) - h k • Φ' k x := by
      simp only [γ, zero_smul, add_zero, sub_zero]
      abel
    rw [hγ_diff, sub_zero, Real.norm_eq_abs] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le h k) hε.le)
  rw [htele]
  calc ‖∑ k : Fin d, (Φ (s k.1 + h k • EuclideanSpace.single k 1) - Φ (s k.1) - h k • Φ' k x)‖
      ≤ ∑ k : Fin d, ‖Φ (s k.1 + h k • EuclideanSpace.single k 1) - Φ (s k.1) - h k • Φ' k x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin d, ε * ‖h‖ := Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = (d : ℝ) * ε * ‖h‖ := by simp [mul_assoc]
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        have hd_lt : (d : ℝ) ≤ d + 1 := by linarith
        calc (d : ℝ) * (c / (d + 1 : ℝ)) = c * ((d : ℝ) / (d + 1 : ℝ)) := by ring
          _ ≤ c * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by positivity)).mpr hd_lt) hc.le
          _ = c := mul_one c

private theorem contDiffOn_nat_of_contDiffOn_inner {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (m : ℕ) :
    ∀ {Φ : EuclideanSpace ℝ (Fin d) → H},
      ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ⟪Φ p.1, Φ p.2⟫_ℂ) ((Ω : Set _) ×ˢ (Ω : Set _)) →
      ContDiffOn ℝ m Φ Ω := by
  induction m with
  | zero =>
    intro Φ hG
    exact contDiffOn_zero.mpr fun x hx ↦ (continuousAt_of_contDiffOn_inner hG hx).continuousWithinAt
  | succ m ih =>
    intro Φ hG
    have hpart_inner : ∀ j : Fin d,
        ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ⟪hilbertPartial Φ j p.1, hilbertPartial Φ j p.2⟫_ℂ) ((Ω : Set _) ×ˢ (Ω : Set _)) :=
      fun j ↦ contDiffOn_inner_hilbertPartial hG j
    have hfd_at : ∀ x ∈ Ω,
        HasFDerivAt Φ (∑ j : Fin d, (EuclideanSpace.proj j :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight (hilbertPartial Φ j x)) x :=
      fun x hx ↦ hasFDerivAt_of_continuousAt_partials
        (fun j y hy ↦ hasDerivAt_hilbertPartial hG j hy) hx
        (fun j ↦ continuousAt_of_contDiffOn_inner (hpart_inner j) hx)
    have hdiffOn : DifferentiableOn ℝ Φ Ω :=
      fun x hx ↦ (hfd_at x hx).differentiableAt.differentiableWithinAt
    let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] H :=
      fun x ↦ ∑ j : Fin d,
        ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) H
          (EuclideanSpace.proj j) (hilbertPartial Φ j x)
    have hF'_smooth : ContDiffOn ℝ m F' Ω := by
      refine ContDiffOn.sum fun j _ ↦ ?_
      exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) H
        (EuclideanSpace.proj j)).contDiff.comp_contDiffOn (ih (hpart_inner j))
    have hfderiv_smooth : ContDiffOn ℝ m (fderiv ℝ Φ) Ω :=
      hF'_smooth.congr fun x hx ↦ (hfd_at x hx).fderiv
    exact (contDiffOn_succ_iff_fderiv_of_isOpen Ω.isOpen).mpr
      ⟨hdiffOn, fun hω ↦ by simp at hω, hfderiv_smooth⟩

/-- **Laurent Schwartz's smooth-Gram theorem**: for any Hilbert-valued map
`Φ : EuclideanSpace ℝ (Fin d) → H` into a complete complex inner product space `H`, if the scalar
Gram kernel `(x, y) ↦ ⟪Φ x, Φ y⟫_ℂ` is `C^∞` on `Ω ×ˢ Ω`, then `Φ` itself is `C^∞` on `Ω`. -/
theorem contDiffOn_of_contDiffOn_inner {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Φ : EuclideanSpace ℝ (Fin d) → H}
    (hG : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪Φ p.1, Φ p.2⟫_ℂ) ((Ω : Set _) ×ˢ (Ω : Set _))) : ContDiffOn ℝ ∞ Φ Ω :=
  contDiffOn_infty.mpr fun m ↦ contDiffOn_nat_of_contDiffOn_inner m hG

/-- Canonical zero-extension of `x ↦ scalarKerFun H x` from `Ω` to `EuclideanSpace ℝ (Fin d)`. -/
def extendScalarKerFun (H : Type*) {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (x : EuclideanSpace ℝ (Fin d)) : H := by
  classical
  exact if hx : x ∈ Ω then scalarKerFun H ⟨x, hx⟩ else 0

/-- Definitional unfolding of `extendScalarKerFun`. -/
theorem extendScalarKerFun_def (H : Type*) {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (x : EuclideanSpace ℝ (Fin d)) :
    extendScalarKerFun H x =
      let _ := Classical.propDecidable
      if hx : x ∈ Ω then scalarKerFun H ⟨x, hx⟩ else 0 := by classical rfl

/-- Evaluation of `extendScalarKerFun` inside `Ω`. -/
@[simp, grind =]
theorem extendScalarKerFun_apply_of_mem (H : Type*) {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    extendScalarKerFun H x = scalarKerFun H ⟨x, hx⟩ := by
  classical simp [extendScalarKerFun, hx]

/-- Evaluation of `extendScalarKerFun` outside `Ω`. -/
@[simp, grind =]
theorem extendScalarKerFun_apply_of_notMem (H : Type*) {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Ω) :
    extendScalarKerFun H x = 0 := by
  classical simp [extendScalarKerFun, hx]

/-- When `scalarKernel H` is smooth on `Ω`, `extendScalarKerFun H` is `C^∞` on `Ω`. -/
theorem contDiffOn_extendScalarKerFun {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hKsmooth : IsSmoothKernel (scalarKernel H)) : ContDiffOn ℝ ∞ (extendScalarKerFun H) Ω := by
  refine contDiffOn_of_contDiffOn_inner (hKsmooth.congr fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_)
  rw [extendScalarKerFun_apply_of_mem H hx, extendScalarKerFun_apply_of_mem H hy,
    extendOpenKernel_apply_of_mem (scalarKernel H) hx hy, inner_scalarKerFun_scalarKerFun]

/-- Real-linear left-pairing functional `u ↦ ⟪u, f⟫_ℂ` on a complex inner product space. -/
@[expose]
def innerLeftRealCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H) : H →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ f).restrictScalars ℝ)

private theorem innerLeftRealCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f u : H) : innerLeftRealCLM f u = ⟪u, f⟫_ℂ := inner_conj_symm u f

private theorem norm_innerLeftRealCLM_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H) : ‖innerLeftRealCLM f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun u ↦ by
    rw [innerLeftRealCLM_apply, mul_comm]; exact norm_inner_le_norm u f

/-- Bundled smooth function `SmoothMap Ω ℂ` associated to `f : H` when `scalarKernel H` is
smooth. -/
@[expose]
def rkhsToSmoothMap {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hKsmooth : IsSmoothKernel (scalarKernel H)) (f : H) : SmoothMap Ω ℂ :=
  SmoothMap.ofContDiffOn (innerLeftRealCLM f ∘ extendScalarKerFun H)
    ((innerLeftRealCLM f).contDiff.comp_contDiffOn (contDiffOn_extendScalarKerFun hKsmooth))

/-- Pointwise evaluation of `rkhsToSmoothMap hKsmooth f` recovers `f x`. -/
@[simp, grind =]
theorem rkhsToSmoothMap_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hKsmooth : IsSmoothKernel (scalarKernel H)) (f : H) (x : Ω) :
    rkhsToSmoothMap hKsmooth f x = f x := by
  change (innerLeftRealCLM f) (extendScalarKerFun H x.1) = f x
  rw [extendScalarKerFun_apply_of_mem H x.2, innerLeftRealCLM_apply, inner_scalarKerFun]

/-- Ambient zero-extension of `rkhsToSmoothMap hKsmooth f`. -/
theorem extend_rkhsToSmoothMap {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hKsmooth : IsSmoothKernel (scalarKernel H)) (f : H) :
    (rkhsToSmoothMap hKsmooth f).extend = fun x ↦ ⟪extendScalarKerFun H x, f⟫_ℂ := by
  ext x
  by_cases hx : x ∈ Ω
  · rw [SmoothMap.extend_apply_of_mem _ hx, rkhsToSmoothMap_apply,
      extendScalarKerFun_apply_of_mem H hx, inner_scalarKerFun]
  · rw [SmoothMap.extend_apply_of_notMem _ hx, extendScalarKerFun_apply_of_notMem H hx,
      inner_zero_left]

/-- **Laurent Schwartz's smooth-RKHS embedding**: when `scalarKernel H` is smooth on `Ω`,
evaluation embeds `H` continuously and `ℂ`-linearly into the Fréchet space `SmoothMap Ω ℂ`. -/
@[expose]
def rkhsToSmoothMapCLM {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hKsmooth : IsSmoothKernel (scalarKernel H)) : H →L[ℂ] SmoothMap Ω ℂ :=
  let L : H →ₗ[ℂ] SmoothMap Ω ℂ :=
    { toFun := rkhsToSmoothMap hKsmooth
      map_add' := fun f g ↦ SmoothMap.ext fun x ↦ by simp
      map_smul' := fun c f ↦ SmoothMap.ext fun x ↦ by simp }
  { toLinearMap := L
    cont := by
      refine SmoothMap.continuous_of_seminorm_bound ℂ (norm_withSeminorms ℂ H) L fun K m ↦ ?_
      have hΦ : ContDiffOn ℝ ∞ (extendScalarKerFun H) Ω := contDiffOn_extendScalarKerFun hKsmooth
      have : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
      have hcont : Continuous (fun x : K ↦ ‖iteratedFDeriv ℝ m (extendScalarKerFun H) x.1.1‖) := by
        have hwithin : Continuous (fun x : K ↦
            ‖iteratedFDerivWithin ℝ m (extendScalarKerFun H) Ω x.1.1‖) :=
          ((hΦ.continuousOn_iteratedFDerivWithin (mod_cast le_top) Ω.isOpen.uniqueDiffOn).norm
            ).comp_continuous (continuous_subtype_val.comp continuous_subtype_val) (fun x ↦ x.1.2)
        exact hwithin.congr fun x ↦ congrArg norm (iteratedFDerivWithin_of_isOpen m Ω.isOpen x.1.2)
      obtain ⟨B, hB⟩ := (isCompact_univ.image hcont).bddAbove
      let C : ℝ := max 0 B
      refine ⟨{()}, C, le_max_left 0 B, fun f x hx ↦ ?_⟩
      simp only [Finset.sup_singleton, coe_normSeminorm]
      change ‖iteratedFDerivWithin ℝ m (rkhsToSmoothMap hKsmooth f).extend Ω x.1‖ ≤ C * ‖f‖
      rw [iteratedFDerivWithin_of_isOpen m Ω.isOpen x.2, extend_rkhsToSmoothMap hKsmooth f]
      have hΦ_at : ContDiffAt ℝ ∞ (extendScalarKerFun H) x.1 :=
        hΦ.contDiffAt (Ω.isOpen.mem_nhds x.2)
      have hxC : ‖iteratedFDeriv ℝ m (extendScalarKerFun H) x.1‖ ≤ C :=
        (hB ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩).trans (le_max_right 0 B)
      have heq_clm : (fun z ↦ ⟪extendScalarKerFun H z, f⟫_ℂ) =
          innerLeftRealCLM f ∘ extendScalarKerFun H :=
        funext fun z ↦ (innerLeftRealCLM_apply f (extendScalarKerFun H z)).symm
      rw [heq_clm]
      calc ‖iteratedFDeriv ℝ m (innerLeftRealCLM f ∘ extendScalarKerFun H) x.1‖
          ≤ ‖innerLeftRealCLM f‖ * ‖iteratedFDeriv ℝ m (extendScalarKerFun H) x.1‖ :=
            (innerLeftRealCLM f).norm_iteratedFDeriv_comp_left hΦ_at (mod_cast le_top)
        _ ≤ ‖f‖ * C := mul_le_mul (norm_innerLeftRealCLM_le f) hxC (norm_nonneg _) (norm_nonneg f)
        _ = C * ‖f‖ := mul_comm _ _ }

/-- Pointwise evaluation of `rkhsToSmoothMapCLM`. -/
@[simp, grind =]
theorem rkhsToSmoothMapCLM_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hKsmooth : IsSmoothKernel (scalarKernel H)) (f : H) (x : Ω) :
    rkhsToSmoothMapCLM hKsmooth f x = f x := rkhsToSmoothMap_apply hKsmooth f x

/-- `rkhsToSmoothMapCLM` is injective since elements of `H` are determined by pointwise values. -/
theorem rkhsToSmoothMapCLM_injective {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (hKsmooth : IsSmoothKernel (scalarKernel H)) :
    Function.Injective (rkhsToSmoothMapCLM hKsmooth) :=
  fun f g hfg ↦ RKHS.ext fun x ↦ by simpa using congrArg (fun φ : SmoothMap Ω ℂ ↦ φ x) hfg

/-- Smoothness of `scalarKernel (KernelRKHS K hK)` from `IsSmoothKernel K`. -/
theorem isSmoothKernel_scalarKernel_kernelRKHS {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) :
    IsSmoothKernel (scalarKernel (KernelRKHS K hK)) := by
  have heq : scalarKernel (KernelRKHS K hK) = K :=
    funext fun x ↦ funext fun y ↦ scalarKernel_kernelRKHS K hK x y
  rwa [heq]

/-- Continuous linear smooth-function embedding for `KernelRKHS K hK`. -/
@[expose]
def kernelRKHSToSmoothMapCLM {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) :
    KernelRKHS K hK →L[ℂ] SmoothMap Ω ℂ :=
  rkhsToSmoothMapCLM (isSmoothKernel_scalarKernel_kernelRKHS hK hKsmooth)

/-- Pointwise evaluation of `kernelRKHSToSmoothMapCLM`. -/
@[simp, grind =]
theorem kernelRKHSToSmoothMapCLM_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (f : KernelRKHS K hK) (x : Ω) : kernelRKHSToSmoothMapCLM hK hKsmooth f x = f x :=
  rkhsToSmoothMapCLM_apply (isSmoothKernel_scalarKernel_kernelRKHS hK hKsmooth) f x

end LaurentSchwartzSmoothRKHS

/-! ### 2. Compactly supported distributions, pairing `ξ K η`, and `H_K^{\mathrm{dist}}(Ω)` -/

section CompactlySupportedDistributions

/-- Space `\mathscr{E}'(Ω)` of compactly supported Schwartz distributions on `Ω`, realized as
the continuous `ℂ`-linear dual of `SmoothMap Ω ℂ`. -/
abbrev CompactlySupportedDist {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type _ :=
  SmoothMap Ω ℂ →L[ℂ] ℂ

/-- Definitional unfolding of `CompactlySupportedDist`. -/
theorem compactlySupportedDist_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    CompactlySupportedDist Ω = (SmoothMap Ω ℂ →L[ℂ] ℂ) := rfl

/-- Pointwise complex conjugation of a smooth map `φ : SmoothMap Ω ℂ`. -/
@[expose]
def conjSmoothMap {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (φ : SmoothMap Ω ℂ) :
    SmoothMap Ω ℂ :=
  SmoothMap.ofContDiffOn (Complex.conjCLE ∘ φ.extend)
    (Complex.conjCLE.contDiff.comp_contDiffOn φ.contDiffOn_extend)

/-- Definitional unfolding of `conjSmoothMap`. -/
theorem conjSmoothMap_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (φ : SmoothMap Ω ℂ) :
    conjSmoothMap φ = SmoothMap.ofContDiffOn (Complex.conjCLE ∘ φ.extend)
      (Complex.conjCLE.contDiff.comp_contDiffOn φ.contDiffOn_extend) := rfl

/-- Pointwise evaluation of `conjSmoothMap`. -/
@[simp, grind =]
theorem conjSmoothMap_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : SmoothMap Ω ℂ) (x : Ω) : conjSmoothMap φ x = conj (φ x) := by
  change conj (φ.extend x.1) = conj (φ x); rw [φ.extend_coe]

/-- Ambient zero-extension of `conjSmoothMap φ`. -/
theorem extend_conjSmoothMap {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : SmoothMap Ω ℂ) : (conjSmoothMap φ).extend = Complex.conjCLE ∘ φ.extend := by
  ext x
  by_cases hx : x ∈ Ω
  · rw [SmoothMap.extend_apply_of_mem _ hx, conjSmoothMap_apply, Function.comp_apply,
      φ.extend_apply_of_mem hx]; rfl
  · rw [SmoothMap.extend_apply_of_notMem _ hx, Function.comp_apply,
      φ.extend_apply_of_notMem hx, map_zero]

/-- `conjSmoothMap` is an involution. -/
@[simp]
theorem conjSmoothMap_conjSmoothMap {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : SmoothMap Ω ℂ) : conjSmoothMap (conjSmoothMap φ) = φ := SmoothMap.ext fun x ↦ by simp

/-- Additivity of `conjSmoothMap`. -/
@[simp]
theorem conjSmoothMap_add {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ ψ : SmoothMap Ω ℂ) : conjSmoothMap (φ + ψ) = conjSmoothMap φ + conjSmoothMap ψ :=
  SmoothMap.ext fun x ↦ by simp

/-- Conjugate-linearity of `conjSmoothMap` under `ℂ`-scalar multiplication. -/
@[simp]
theorem conjSmoothMap_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℂ) (φ : SmoothMap Ω ℂ) : conjSmoothMap (c • φ) = conj c • conjSmoothMap φ :=
  SmoothMap.ext fun x ↦ by simp

/-- Continuity of `conjSmoothMap` in the Fréchet topology of `SmoothMap Ω ℂ`. -/
@[continuity, fun_prop]
theorem continuous_conjSmoothMap {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    Continuous (conjSmoothMap (Ω := Ω)) := by
  let L : SmoothMap Ω ℂ →ₗ[ℝ] SmoothMap Ω ℂ :=
    { toFun := conjSmoothMap, map_add' := conjSmoothMap_add
      map_smul' := fun r φ ↦ SmoothMap.ext fun x ↦ by simp [Complex.real_smul] }
  change Continuous L
  refine SmoothMap.continuous_linearMap_of_seminorm_bound ℝ L fun K n ↦ ?_
  refine ⟨{(K, n)}, 1, zero_le_one, fun φ x hx ↦ ?_⟩
  simp only [Finset.sup_singleton, SmoothMap.seminormFamily_apply, one_mul]
  change ‖iteratedFDerivWithin ℝ n (conjSmoothMap φ).extend Ω x.1‖ ≤ SmoothMap.seminorm ℝ K n φ
  rw [iteratedFDerivWithin_of_isOpen n Ω.isOpen x.2, extend_conjSmoothMap,
    show (Complex.conjCLE ∘ φ.extend : EuclideanSpace ℝ (Fin d) → ℂ) =
      Complex.conjLIE ∘ φ.extend from rfl,
    Complex.conjLIE.norm_iteratedFDeriv_comp_left (f := φ.extend) x.1 n,
    ← iteratedFDerivWithin_of_isOpen n Ω.isOpen x.2]
  exact SmoothMap.le_seminorm ℝ K n φ hx

/-- Complex conjugate `ξ̄` of `ξ : CompactlySupportedDist Ω`. -/
@[expose]
def conjCompactDist {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ξ : CompactlySupportedDist Ω) : CompactlySupportedDist Ω where
  toFun φ := conj (ξ (conjSmoothMap φ))
  map_add' φ ψ := by simp
  map_smul' c φ := by simp
  cont := Complex.continuous_conj.comp (ξ.continuous.comp continuous_conjSmoothMap)

/-- Definitional unfolding of `conjCompactDist`. -/
theorem conjCompactDist_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ξ : CompactlySupportedDist Ω) (φ : SmoothMap Ω ℂ) :
    conjCompactDist ξ φ = conj (ξ (conjSmoothMap φ)) := rfl

/-- Evaluation formula for `conjCompactDist`. -/
@[simp, grind =]
theorem conjCompactDist_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ξ : CompactlySupportedDist Ω) (φ : SmoothMap Ω ℂ) :
    conjCompactDist ξ φ = conj (ξ (conjSmoothMap φ)) := rfl

/-- `conjCompactDist` is an involution. -/
@[simp] theorem conjCompactDist_conjCompactDist {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ξ : CompactlySupportedDist Ω) : conjCompactDist (conjCompactDist ξ) = ξ := by ext φ; simp

/-- Additivity of `conjCompactDist`. -/
@[simp] theorem conjCompactDist_add {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ξ η : CompactlySupportedDist Ω) :
    conjCompactDist (ξ + η) = conjCompactDist ξ + conjCompactDist η := by ext φ; simp

/-- Conjugate-linearity of `conjCompactDist` in the distribution argument. -/
@[simp] theorem conjCompactDist_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℂ) (ξ : CompactlySupportedDist Ω) :
    conjCompactDist (c • ξ) = conj c • conjCompactDist ξ := by ext φ; simp

/-- `@[simp]` zero law for `conjCompactDist`. -/
@[simp] theorem conjCompactDist_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    conjCompactDist (0 : CompactlySupportedDist Ω) = 0 := by ext φ; simp

/-- Dirac point-evaluation distribution `δ_x ∈ CompactlySupportedDist Ω` sending `φ ↦ φ x`. -/
@[expose]
def smoothDirac {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (x : Ω) :
    CompactlySupportedDist Ω :=
  let L : SmoothMap Ω ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ φ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := L
    cont := by
      refine (SmoothMap.withSeminorms_seminormFamily (Ω := Ω) (F := ℂ) ℂ).continuous_normedSpace_rng
        ℂ L ⟨{({x}, 0)}, 1, Seminorm.le_def.mpr fun φ ↦ ?_⟩
      simp only [Seminorm.comp_apply, coe_normSeminorm, one_smul,
        Finset.sup_singleton, SmoothMap.seminormFamily_apply]
      exact SmoothMap.norm_apply_le_seminorm ℂ {x} φ (by simp) }

/-- Definitional unfolding of `smoothDirac`. -/
theorem smoothDirac_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (x : Ω) (φ : SmoothMap Ω ℂ) : smoothDirac x φ = φ x := rfl

/-- Evaluation of `smoothDirac x` at `φ : SmoothMap Ω ℂ`. -/
@[simp, grind =] theorem smoothDirac_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (x : Ω) (φ : SmoothMap Ω ℂ) : smoothDirac x φ = φ x := rfl

/-- Every Dirac evaluation `smoothDirac x` is invariant under `conjCompactDist`. -/
@[simp] theorem conjCompactDist_smoothDirac {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (x : Ω) : conjCompactDist (smoothDirac x) = smoothDirac x := by ext φ; simp

/-- Smooth right kernel slice `y ↦ K x y` associated to a smooth kernel `K` on `Ω` and `x : Ω`. -/
@[expose]
def smoothKernelSlice {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hKsmooth : IsSmoothKernel K) (x : Ω) : SmoothMap Ω ℂ :=
  SmoothMap.ofContDiffOn (fun y ↦ extendOpenKernel K (x.1, y))
    (ContDiffOn.comp (isSmoothKernel_iff.mp hKsmooth) (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hy ↦ ⟨x.2, hy⟩)

/-- Definitional unfolding of `smoothKernelSlice`. -/
theorem smoothKernelSlice_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hKsmooth : IsSmoothKernel K) (x : Ω) :
    smoothKernelSlice hKsmooth x =
      SmoothMap.ofContDiffOn (fun y ↦ extendOpenKernel K (x.1, y))
        (ContDiffOn.comp (isSmoothKernel_iff.mp hKsmooth)
          (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy ↦ ⟨x.2, hy⟩) := rfl

/-- Pointwise evaluation of `smoothKernelSlice`: `smoothKernelSlice hKsmooth x y = K x y`. -/
@[simp, grind =] theorem smoothKernelSlice_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Ω → Ω → ℂ} (hKsmooth : IsSmoothKernel K) (x y : Ω) :
    smoothKernelSlice hKsmooth x y = K x y := extendOpenKernel_coe K x y

/-- Canonical `ℂ`-linear Riesz embedding `CompactlySupportedDist Ω →ₗ[ℂ] KernelRKHS K hK`. -/
@[expose]
def distToRKHS {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) :
    CompactlySupportedDist Ω →ₗ[ℂ] KernelRKHS K hK where
  toFun η :=
    (InnerProductSpace.toDual ℂ (KernelRKHS K hK)).symm
      ((conjCompactDist η).comp (kernelRKHSToSmoothMapCLM hK hKsmooth))
  map_add' ξ η := by
    have hcomp : ((conjCompactDist (ξ + η)).comp (kernelRKHSToSmoothMapCLM hK hKsmooth)) =
        (conjCompactDist ξ).comp (kernelRKHSToSmoothMapCLM hK hKsmooth) +
          (conjCompactDist η).comp (kernelRKHSToSmoothMapCLM hK hKsmooth) := by ext f; simp
    rw [hcomp, map_add]
  map_smul' c η := by
    have hcomp : ((conjCompactDist (c • η)).comp (kernelRKHSToSmoothMapCLM hK hKsmooth)) =
        conj c • ((conjCompactDist η).comp (kernelRKHSToSmoothMapCLM hK hKsmooth)) := by ext f; simp
    rw [hcomp, LinearIsometryEquiv.map_smulₛₗ, RingHom.id_apply, Complex.conj_conj]

/-- Defining Riesz inner-product identity for `distToRKHS` in the first slot. -/
theorem inner_distToRKHS_left {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (ξ : CompactlySupportedDist Ω) (f : KernelRKHS K hK) :
    ⟪distToRKHS hK hKsmooth ξ, f⟫_ℂ =
      conjCompactDist ξ (kernelRKHSToSmoothMapCLM hK hKsmooth f) := by
  change ⟪(InnerProductSpace.toDual ℂ (KernelRKHS K hK)).symm
    ((conjCompactDist ξ).comp (kernelRKHSToSmoothMapCLM hK hKsmooth)), f⟫_ℂ = _
  rw [InnerProductSpace.toDual_symm_apply]; rfl

/-- Defining Riesz inner-product identity for `distToRKHS` in the second slot. -/
theorem inner_distToRKHS_right {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (f : KernelRKHS K hK) (η : CompactlySupportedDist Ω) :
    ⟪f, distToRKHS hK hKsmooth η⟫_ℂ =
      η (conjSmoothMap (kernelRKHSToSmoothMapCLM hK hKsmooth f)) := by
  rw [← inner_conj_symm, inner_distToRKHS_left, conjCompactDist_apply, Complex.conj_conj]

/-- Pointwise evaluation of `distToRKHS hK hKsmooth η` equals `η (smoothKernelSlice hKsmooth x)`. -/
@[simp, grind =] theorem distToRKHS_apply_eval {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (η : CompactlySupportedDist Ω) (x : Ω) :
    distToRKHS hK hKsmooth η x = η (smoothKernelSlice hKsmooth x) := by
  rw [← inner_reproducingVec K hK x, inner_distToRKHS_right]
  congr 1; ext y
  rw [conjSmoothMap_apply, kernelRKHSToSmoothMapCLM_apply, reproducingVec_apply, hK.conj_eq,
    smoothKernelSlice_apply]

/-- `distToRKHS` sends `smoothDirac x` to `reproducingVec K hK x`. -/
@[simp] theorem distToRKHS_smoothDirac {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) (x : Ω) :
    distToRKHS hK hKsmooth (smoothDirac x) = reproducingVec K hK x :=
  ext_inner_right ℂ fun f ↦ by
    rw [inner_distToRKHS_left, conjCompactDist_smoothDirac, smoothDirac_apply,
      kernelRKHSToSmoothMapCLM_apply, inner_reproducingVec]

/-- Smooth right action `(K η)(x) = η (K(x, ·))` bundled in `SmoothMap Ω ℂ`. -/
@[expose]
def distActionRight {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (η : CompactlySupportedDist Ω) : SmoothMap Ω ℂ :=
  kernelRKHSToSmoothMapCLM hK hKsmooth (distToRKHS hK hKsmooth η)

/-- Definitional unfolding of `distActionRight`. -/
theorem distActionRight_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) (η : CompactlySupportedDist Ω) :
    distActionRight hK hKsmooth η =
      kernelRKHSToSmoothMapCLM hK hKsmooth (distToRKHS hK hKsmooth η) := rfl

/-- Pointwise evaluation of `distActionRight`. -/
@[simp, grind =] theorem distActionRight_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (η : CompactlySupportedDist Ω) (x : Ω) :
    distActionRight hK hKsmooth η x = η (smoothKernelSlice hKsmooth x) := by
  rw [distActionRight_def, kernelRKHSToSmoothMapCLM_apply, distToRKHS_apply_eval]

/-- Additivity of `distActionRight` in `η`. -/
@[simp] theorem distActionRight_add {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) (ξ η : CompactlySupportedDist Ω) :
    distActionRight hK hKsmooth (ξ + η) =
      distActionRight hK hKsmooth ξ + distActionRight hK hKsmooth η := by
  simp [distActionRight_def]

/-- `ℂ`-linearity of `distActionRight` in `η`. -/
@[simp] theorem distActionRight_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) (c : ℂ) (η : CompactlySupportedDist Ω) :
    distActionRight hK hKsmooth (c • η) = c • distActionRight hK hKsmooth η := by
  simp [distActionRight_def]

/-- Sesquilinear kernel pairing `ξ K η = conjCompactDist ξ (distActionRight hK hKsmooth η)`. -/
@[expose]
def distKernelPairing {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (ξ η : CompactlySupportedDist Ω) : ℂ :=
  conjCompactDist ξ (distActionRight hK hKsmooth η)

/-- Definitional unfolding of `distKernelPairing`. -/
theorem distKernelPairing_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) (ξ η : CompactlySupportedDist Ω) :
    distKernelPairing hK hKsmooth ξ η = conjCompactDist ξ (distActionRight hK hKsmooth η) := rfl

/-- Fundamental identity `ξ K η = ⟪distToRKHS hK hKsmooth ξ, distToRKHS hK hKsmooth η⟫_ℂ`. -/
theorem distKernelPairing_eq_inner_distToRKHS {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (ξ η : CompactlySupportedDist Ω) :
    distKernelPairing hK hKsmooth ξ η = ⟪distToRKHS hK hKsmooth ξ, distToRKHS hK hKsmooth η⟫_ℂ := by
  rw [distKernelPairing_def, distActionRight_def, inner_distToRKHS_left]

/-- Additivity of `distKernelPairing` in the left argument. -/
theorem distKernelPairing_add_left {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (ξ₁ ξ₂ η : CompactlySupportedDist Ω) :
    distKernelPairing hK hKsmooth (ξ₁ + ξ₂) η =
      distKernelPairing hK hKsmooth ξ₁ η + distKernelPairing hK hKsmooth ξ₂ η := by
  simp only [distKernelPairing_eq_inner_distToRKHS, map_add, inner_add_left]

/-- Conjugate-linearity of `distKernelPairing` in the left argument. -/
theorem distKernelPairing_smul_left {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (c : ℂ) (ξ η : CompactlySupportedDist Ω) :
    distKernelPairing hK hKsmooth (c • ξ) η = conj c * distKernelPairing hK hKsmooth ξ η := by
  simp only [distKernelPairing_eq_inner_distToRKHS, map_smul, inner_smul_left]

/-- Additivity of `distKernelPairing` in the right argument. -/
theorem distKernelPairing_add_right {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (ξ η₁ η₂ : CompactlySupportedDist Ω) :
    distKernelPairing hK hKsmooth ξ (η₁ + η₂) =
      distKernelPairing hK hKsmooth ξ η₁ + distKernelPairing hK hKsmooth ξ η₂ := by
  simp only [distKernelPairing_eq_inner_distToRKHS, map_add, inner_add_right]

/-- `ℂ`-linearity of `distKernelPairing` in the right argument. -/
theorem distKernelPairing_smul_right {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (c : ℂ) (ξ η : CompactlySupportedDist Ω) :
    distKernelPairing hK hKsmooth ξ (c • η) = c * distKernelPairing hK hKsmooth ξ η := by
  simp only [distKernelPairing_eq_inner_distToRKHS, map_smul, inner_smul_right]

/-- Hermitian symmetry of `distKernelPairing`. -/
theorem distKernelPairing_conj_symm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) (ξ η : CompactlySupportedDist Ω) :
    conj (distKernelPairing hK hKsmooth ξ η) = distKernelPairing hK hKsmooth η ξ := by
  simp only [distKernelPairing_eq_inner_distToRKHS, inner_conj_symm]

/-- Diagonal quadratic-form identity `ξ K ξ = ‖distToRKHS hK hKsmooth ξ‖ ^ 2`. -/
theorem distKernelPairing_self_eq_norm_sq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (ξ : CompactlySupportedDist Ω) :
    distKernelPairing hK hKsmooth ξ ξ = ((‖distToRKHS hK hKsmooth ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [distKernelPairing_eq_inner_distToRKHS, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

/-- Positivity of the quadratic form `(0 : ℂ) ≤ distKernelPairing hK hKsmooth ξ ξ`. -/
theorem distKernelPairing_self_nonneg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (ξ : CompactlySupportedDist Ω) : (0 : ℂ) ≤ distKernelPairing hK hKsmooth ξ ξ := by
  rw [distKernelPairing_self_eq_norm_sq]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- On Dirac point-evaluation distributions, `distKernelPairing` recovers `K x y`. -/
@[simp, grind =] theorem distKernelPairing_smoothDirac {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K)
    (hKsmooth : IsSmoothKernel K) (x y : Ω) :
    distKernelPairing hK hKsmooth (smoothDirac x) (smoothDirac y) = K x y := by
  rw [distKernelPairing_eq_inner_distToRKHS, distToRKHS_smoothDirac, distToRKHS_smoothDirac,
    inner_reproducingVec_self]

end CompactlySupportedDistributions

section DistKernelHilbertCompletion

/-- Pre-Hilbert wrapper of `CompactlySupportedDist Ω` equipped with `distKernelPairing`. -/
@[ext]
structure DistPreHilbert {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (K : Ω → Ω → ℂ) (_hK : IsPosDefKernel K) (_hKsmooth : IsSmoothKernel K) where
  /-- Underlying compactly supported distribution. -/
  raw : CompactlySupportedDist Ω

namespace DistPreHilbert

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
  {hK : IsPosDefKernel K} {hKsmooth : IsSmoothKernel K}

instance : Zero (DistPreHilbert K hK hKsmooth) := ⟨⟨0⟩⟩
instance : Add (DistPreHilbert K hK hKsmooth) := ⟨fun u v ↦ ⟨u.raw + v.raw⟩⟩
instance : Neg (DistPreHilbert K hK hKsmooth) := ⟨fun u ↦ ⟨-u.raw⟩⟩
instance : Sub (DistPreHilbert K hK hKsmooth) := ⟨fun u v ↦ ⟨u.raw - v.raw⟩⟩
instance {R : Type*} [SMul R (CompactlySupportedDist Ω)] :
    SMul R (DistPreHilbert K hK hKsmooth) := ⟨fun r u ↦ ⟨r • u.raw⟩⟩

instance : AddCommGroup (DistPreHilbert K hK hKsmooth) :=
  Function.Injective.addCommGroup raw (fun _ _ ↦ DistPreHilbert.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (DistPreHilbert K hK hKsmooth) :=
  Function.Injective.module ℂ ⟨⟨raw, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ DistPreHilbert.ext) (fun _ _ ↦ rfl)

instance : PreInnerProductSpace.Core ℂ (DistPreHilbert K hK hKsmooth) where
  inner u v := distKernelPairing hK hKsmooth u.raw v.raw
  conj_inner_symm u v := distKernelPairing_conj_symm hK hKsmooth v.raw u.raw
  re_inner_nonneg u := by
    rw [distKernelPairing_self_eq_norm_sq, RCLike.re_to_complex, Complex.ofReal_re]
    exact sq_nonneg _
  add_left u v w := distKernelPairing_add_left hK hKsmooth u.raw v.raw w.raw
  smul_left u v c := distKernelPairing_smul_left hK hKsmooth c u.raw v.raw

@[reducible]
instance : SeminormedAddCommGroup (DistPreHilbert K hK hKsmooth) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ (DistPreHilbert K hK hKsmooth) :=
  InnerProductSpace.ofCore _

end DistPreHilbert

private theorem norm_distPreHilbert {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (K : Ω → Ω → ℂ) (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (u : DistPreHilbert K hK hKsmooth) : ‖u‖ = ‖distToRKHS hK hKsmooth u.raw‖ := by
  have hsq : ‖u‖ ^ 2 = ‖distToRKHS hK hKsmooth u.raw‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change RCLike.re (distKernelPairing hK hKsmooth u.raw u.raw) = _
    rw [distKernelPairing_self_eq_norm_sq, RCLike.re_to_complex, Complex.ofReal_re]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def distPreHilbertToRKHS {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (K : Ω → Ω → ℂ) (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) :
    DistPreHilbert K hK hKsmooth →ₗᵢ[ℂ] KernelRKHS K hK where
  toFun u := distToRKHS hK hKsmooth u.raw
  map_add' _ _ := map_add (distToRKHS hK hKsmooth) _ _
  map_smul' _ _ := map_smul (distToRKHS hK hKsmooth) _ _
  norm_map' u := (norm_distPreHilbert K hK hKsmooth u).symm

/-- Separated Hilbert space completion `H_K^{\mathrm{dist}}(Ω)` of `CompactlySupportedDist Ω`
with respect to `distKernelPairing hK hKsmooth`. -/
abbrev DistKernelHilbert {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (K : Ω → Ω → ℂ) (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) : Type _ :=
  UniformSpace.Completion (DistPreHilbert K hK hKsmooth)

/-- Canonical `ℂ`-linear map from `CompactlySupportedDist Ω` to `DistKernelHilbert K hK hKsmooth`.
-/
@[expose]
def toDistKernelHilbert {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) :
    CompactlySupportedDist Ω →ₗ[ℂ] DistKernelHilbert K hK hKsmooth where
  toFun ξ := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (⟨ξ⟩ : DistPreHilbert K hK hKsmooth)
  map_add' _ _ := LinearIsometry.map_add (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)) _ _
  map_smul' c _ := LinearIsometry.map_smul (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)) c _

/-- Inner product of two embedded distributions in `DistKernelHilbert` is `distKernelPairing`. -/
@[simp, grind =]
theorem inner_toDistKernelHilbert {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) (ξ η : CompactlySupportedDist Ω) :
    ⟪toDistKernelHilbert hK hKsmooth ξ, toDistKernelHilbert hK hKsmooth η⟫_ℂ =
      distKernelPairing hK hKsmooth ξ η :=
  UniformSpace.Completion.inner_coe (𝕜 := ℂ) (⟨ξ⟩ : DistPreHilbert K hK hKsmooth) ⟨η⟩

/-- Norm of `toDistKernelHilbert hK hKsmooth ξ` equals `‖distToRKHS hK hKsmooth ξ‖`. -/
theorem norm_toDistKernelHilbert {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) (ξ : CompactlySupportedDist Ω) :
    ‖toDistKernelHilbert hK hKsmooth ξ‖ = ‖distToRKHS hK hKsmooth ξ‖ := by
  change ‖UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (⟨ξ⟩ : DistPreHilbert K hK hKsmooth)‖ = _
  rw [LinearIsometry.norm_map, norm_distPreHilbert]

/-- `toDistKernelHilbert hK hKsmooth` has dense range in `DistKernelHilbert K hK hKsmooth`. -/
theorem denseRange_toDistKernelHilbert {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {K : Ω → Ω → ℂ} (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) :
    DenseRange (toDistKernelHilbert hK hKsmooth) := by
  let e : CompactlySupportedDist Ω → DistPreHilbert K hK hKsmooth := DistPreHilbert.mk
  have he : Function.Surjective e := fun ⟨ξ⟩ ↦ ⟨ξ, rfl⟩
  have hcomp : ⇑(toDistKernelHilbert hK hKsmooth) =
      ((↑) : DistPreHilbert K hK hKsmooth →
        UniformSpace.Completion (DistPreHilbert K hK hKsmooth)) ∘ e := rfl
  rw [hcomp]
  exact UniformSpace.Completion.denseRange_coe.comp he.denseRange
    (UniformSpace.Completion.continuous_coe (α := DistPreHilbert K hK hKsmooth))

private def distKernelHilbertIsometry {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (K : Ω → Ω → ℂ) (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) :
    DistKernelHilbert K hK hKsmooth →ₗᵢ[ℂ] KernelRKHS K hK :=
  (distPreHilbertToRKHS K hK hKsmooth).fromCompletion

/-- Canonical unitary equivalence `DistKernelHilbert K hK hKsmooth ≃ₗᵢ[ℂ] KernelRKHS K hK`. -/
def distKernelHilbertEquivKernelRKHS {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (K : Ω → Ω → ℂ) (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) :
    DistKernelHilbert K hK hKsmooth ≃ₗᵢ[ℂ] KernelRKHS K hK :=
  LinearIsometryEquiv.ofSurjective (distKernelHilbertIsometry K hK hKsmooth) <| by
    let I := distKernelHilbertIsometry K hK hKsmooth
    have hclosed : IsClosed (Set.range I) := by
      have himg : I '' (Set.univ : Set (DistKernelHilbert K hK hKsmooth)) = Set.range I :=
        Set.image_univ
      exact (himg ▸ (LinearIsometry.isComplete_image_iff I
        (s := (Set.univ : Set (DistKernelHilbert K hK hKsmooth)))).mpr
        (completeSpace_iff_isComplete_univ.mp inferInstance)).isClosed
    have hspan_sub : (Submodule.span ℂ (Set.range (reproducingVec K hK)) : Set (KernelRKHS K hK)) ⊆
        Set.range I := by
      change Submodule.span ℂ (Set.range (reproducingVec K hK)) ≤ LinearMap.range I.toLinearMap
      refine Submodule.span_le.mpr ?_; rintro _ ⟨x, rfl⟩
      refine ⟨toDistKernelHilbert hK hKsmooth (smoothDirac x), ?_⟩
      change (distPreHilbertToRKHS K hK hKsmooth).fromCompletion
        (⟨smoothDirac x⟩ : DistPreHilbert K hK hKsmooth) = reproducingVec K hK x
      rw [LinearIsometry.fromCompletion_apply_coe]; exact distToRKHS_smoothDirac hK hKsmooth x
    have htop := dense_span_reproducingVec K hK
    intro f
    have hf_mem : f ∈ closure (Submodule.span ℂ (Set.range (reproducingVec K hK)) :
        Set (KernelRKHS K hK)) := by
      change f ∈ (Submodule.span ℂ (Set.range (reproducingVec K hK))).topologicalClosure
      rw [htop]; trivial
    exact hclosed.closure_subset_iff.mpr hspan_sub hf_mem

/-- Action of `distKernelHilbertEquivKernelRKHS` on `toDistKernelHilbert hK hKsmooth ξ`. -/
@[simp, grind =]
theorem distKernelHilbertEquivKernelRKHS_toDistKernelHilbert {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) (ξ : CompactlySupportedDist Ω) :
    distKernelHilbertEquivKernelRKHS K hK hKsmooth (toDistKernelHilbert hK hKsmooth ξ) =
      distToRKHS hK hKsmooth ξ := by
  change (distPreHilbertToRKHS K hK hKsmooth).fromCompletion
    ((⟨ξ⟩ : DistPreHilbert K hK hKsmooth) : DistKernelHilbert K hK hKsmooth) =
    distToRKHS hK hKsmooth ξ
  exact LinearIsometry.fromCompletion_apply_coe (distPreHilbertToRKHS K hK hKsmooth)
    (⟨ξ⟩ : DistPreHilbert K hK hKsmooth)

/-- `distKernelHilbertEquivKernelRKHS` maps `toDistKernelHilbert _ _ (smoothDirac x)` to
`reproducingVec K hK x`. -/
theorem distKernelHilbertEquivKernelRKHS_smoothDirac {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : Ω → Ω → ℂ}
    (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) (x : Ω) :
    distKernelHilbertEquivKernelRKHS K hK hKsmooth
        (toDistKernelHilbert hK hKsmooth (smoothDirac x)) = reproducingVec K hK x := by
  rw [distKernelHilbertEquivKernelRKHS_toDistKernelHilbert, distToRKHS_smoothDirac]

/-- Canonical unitary equivalence `DistKernelHilbert K hK hKsmooth ≃ₗᵢ[ℂ] H` with any RKHS `H`
having kernel `K`. -/
def distKernelHilbertEquivRKHS {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (K : Ω → Ω → ℂ) (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (hker : ∀ x y : Ω, scalarKernel H x y = K x y) :
    DistKernelHilbert K hK hKsmooth ≃ₗᵢ[ℂ] H :=
  (distKernelHilbertEquivKernelRKHS K hK hKsmooth).trans (rkhsEquivKernelRKHS K hK hker).symm

/-- `distKernelHilbertEquivRKHS` sends `toDistKernelHilbert _ _ (smoothDirac x)` to
`scalarKerFun H x`. -/
@[simp, grind =]
theorem distKernelHilbertEquivRKHS_smoothDirac {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (K : Ω → Ω → ℂ) (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (hker : ∀ x y : Ω, scalarKernel H x y = K x y) (x : Ω) :
    distKernelHilbertEquivRKHS K hK hKsmooth hker
        (toDistKernelHilbert hK hKsmooth (smoothDirac x)) = scalarKerFun H x := by
  rw [distKernelHilbertEquivRKHS, LinearIsometryEquiv.trans_apply,
    distKernelHilbertEquivKernelRKHS_smoothDirac]
  exact (rkhsEquivKernelRKHS K hK hker).symm_apply_eq.mpr
    (rkhsEquivKernelRKHS_scalarKerFun K hK hker x).symm

/-- Action of `distKernelHilbertEquivRKHS.symm` on `scalarKerFun H x`. -/
@[simp]
theorem distKernelHilbertEquivRKHS_symm_scalarKerFun {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]
    (K : Ω → Ω → ℂ) (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K)
    (hker : ∀ x y : Ω, scalarKernel H x y = K x y) (x : Ω) :
    (distKernelHilbertEquivRKHS K hK hKsmooth hker).symm (scalarKerFun H x) =
      toDistKernelHilbert hK hKsmooth (smoothDirac x) :=
  (distKernelHilbertEquivRKHS K hK hKsmooth hker).symm_apply_eq.mpr
    (distKernelHilbertEquivRKHS_smoothDirac K hK hKsmooth hker x).symm

end DistKernelHilbertCompletion

section DistributionalFeatureRealization

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ι H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H Ω ℂ]

/-- Every element of an orthonormal basis `f : HilbertBasis ι ℂ H` defines a bundled `C^∞`
function in `SmoothMap Ω ℂ` agreeing with `f i` on `Ω`. -/
theorem exists_smoothMap_eq_hilbertBasis_eval {K : Ω → Ω → ℂ} (hKsmooth : IsSmoothKernel K)
    (hker : scalarKernel H = K) (f : HilbertBasis ι ℂ H) (i : ι) :
    ∃ φ : SmoothMap Ω ℂ, ∀ x : Ω, φ x = f i x :=
  ⟨rkhsToSmoothMap (hker.symm ▸ hKsmooth) (f i),
    fun x ↦ rkhsToSmoothMap_apply (hker.symm ▸ hKsmooth) (f i) x⟩

/-- Distributional orthonormal-basis feature map `x ↦ ∑' n, conj (f n x) • D n` from `Ω` into
`DistKernelHilbert K hK hKsmooth`. -/
@[expose]
def distFeatureMap {K : Ω → Ω → ℂ} {hK : IsPosDefKernel K} {hKsmooth : IsSmoothKernel K}
    (f : HilbertBasis ι ℂ H) (D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth))
    (x : Ω) : DistKernelHilbert K hK hKsmooth := ∑' n : ι, conj (f n x) • D n

omit [CompleteSpace H] in
/-- Definitional unfolding of `distFeatureMap`. -/
theorem distFeatureMap_def {K : Ω → Ω → ℂ} {hK : IsPosDefKernel K} {hKsmooth : IsSmoothKernel K}
    (f : HilbertBasis ι ℂ H) (D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth)) (x : Ω) :
    distFeatureMap f D x = ∑' n : ι, conj (f n x) • D n := rfl

/-- `distFeatureMap f D` coincides with `onbFeatureMap f D`. -/
theorem distFeatureMap_eq_onbFeatureMap {K : Ω → Ω → ℂ} {hK : IsPosDefKernel K}
    {hKsmooth : IsSmoothKernel K} (f : HilbertBasis ι ℂ H)
    (D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth)) (x : Ω) :
    distFeatureMap f D x = onbFeatureMap f D x := (onbFeatureMap_eq_tsum f D x).symm

/-- Unconditional Hilbert-space convergence of `distFeatureMap f D x`. -/
theorem hasSum_distFeatureMap {K : Ω → Ω → ℂ} {hK : IsPosDefKernel K}
    {hKsmooth : IsSmoothKernel K} (f : HilbertBasis ι ℂ H)
    (D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth)) (x : Ω) :
    HasSum (fun n : ι ↦ conj (f n x) • D n) (distFeatureMap f D x) := by
  rw [distFeatureMap_eq_onbFeatureMap]; exact hasSum_onbFeatureMap f D x

/-- **Distributional feature-space realization theorem**: for any smooth positive-definite kernel
`K` on `Ω`, orthonormal basis `f` of `H` (`scalarKernel H = K`), and orthonormal basis `D` of
`DistKernelHilbert K hK hKsmooth`, `distFeatureMap f D` realizes `K`. -/
theorem isFeatureMap_distFeatureMap {K : Ω → Ω → ℂ} {hK : IsPosDefKernel K}
    {hKsmooth : IsSmoothKernel K} (hker : scalarKernel H = K)
    (f : HilbertBasis ι ℂ H) (D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth)) :
    IsFeatureMap K (distFeatureMap f D) := by
  rw [isFeatureMap_iff]
  intro x y
  have h := (isFeatureMap_iff.mp (isFeatureMap_onbFeatureMap f D)) x y
  rw [hker] at h
  rwa [distFeatureMap_eq_onbFeatureMap, distFeatureMap_eq_onbFeatureMap]

/-- `DistKernelHilbert K hK hKsmooth` is always a feature space for `K` (realized canonically by
`x ↦ toDistKernelHilbert hK hKsmooth (smoothDirac x)`). -/
theorem isFeatureSpace_distKernelHilbert {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (K : Ω → Ω → ℂ) (hK : IsPosDefKernel K) (hKsmooth : IsSmoothKernel K) :
    IsFeatureSpace K (DistKernelHilbert K hK hKsmooth) := by
  rw [isFeatureSpace_iff]
  refine ⟨fun x ↦ toDistKernelHilbert hK hKsmooth (smoothDirac x),
    isFeatureMap_iff.mpr fun x y ↦ ?_⟩
  rw [inner_toDistKernelHilbert, distKernelPairing_smoothDirac]

/-- Raw un-conjugated distributional series `x ↦ ∑' n, f n x • D n` in
`DistKernelHilbert K hK hKsmooth`. -/
@[expose]
def rawDistFeatureMap {K : Ω → Ω → ℂ} {hK : IsPosDefKernel K} {hKsmooth : IsSmoothKernel K}
    (f : HilbertBasis ι ℂ H) (D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth))
    (x : Ω) : DistKernelHilbert K hK hKsmooth :=
  ∑' n : ι, f n x • D n

omit [CompleteSpace H] in
/-- Definitional unfolding of `rawDistFeatureMap`. -/
theorem rawDistFeatureMap_def {K : Ω → Ω → ℂ} {hK : IsPosDefKernel K}
    {hKsmooth : IsSmoothKernel K} (f : HilbertBasis ι ℂ H)
    (D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth)) (x : Ω) :
    rawDistFeatureMap f D x = ∑' n : ι, f n x • D n := rfl

/-- `rawDistFeatureMap f D` coincides with `rawOnbFeatureMap f D`. -/
theorem rawDistFeatureMap_eq_rawOnbFeatureMap {K : Ω → Ω → ℂ} {hK : IsPosDefKernel K}
    {hKsmooth : IsSmoothKernel K} (f : HilbertBasis ι ℂ H)
    (D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth)) (x : Ω) :
    rawDistFeatureMap f D x = rawOnbFeatureMap f D x :=
  (rawOnbFeatureMap_eq_tsum f D x).symm

/-- Unconditional Hilbert-space convergence of `rawDistFeatureMap f D x`. -/
theorem hasSum_rawDistFeatureMap {K : Ω → Ω → ℂ} {hK : IsPosDefKernel K}
    {hKsmooth : IsSmoothKernel K} (f : HilbertBasis ι ℂ H)
    (D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth)) (x : Ω) :
    HasSum (fun n : ι ↦ f n x • D n) (rawDistFeatureMap f D x) := by
  rw [rawDistFeatureMap_eq_rawOnbFeatureMap]; exact hasSum_rawOnbFeatureMap f D x

/-- Inner product of two `rawDistFeatureMap` vectors equals `conj (K x y)`. -/
theorem inner_rawDistFeatureMap {K : Ω → Ω → ℂ} {hK : IsPosDefKernel K}
    {hKsmooth : IsSmoothKernel K} (hker : scalarKernel H = K)
    (f : HilbertBasis ι ℂ H) (D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth))
    (x y : Ω) :
    ⟪rawDistFeatureMap f D x, rawDistFeatureMap f D y⟫_ℂ = conj (K x y) := by
  rw [rawDistFeatureMap_eq_rawOnbFeatureMap, rawDistFeatureMap_eq_rawOnbFeatureMap,
    inner_rawOnbFeatureMap f D x y, hker]

/-- When `K` is real-valued (`∀ x y, (K x y).im = 0`), the un-conjugated series
`rawDistFeatureMap f D` realizes `K`. -/
theorem isFeatureMap_rawDistFeatureMap_of_im_eq_zero {K : Ω → Ω → ℂ} {hK : IsPosDefKernel K}
    {hKsmooth : IsSmoothKernel K} (hker : scalarKernel H = K)
    (f : HilbertBasis ι ℂ H) (D : HilbertBasis ι ℂ (DistKernelHilbert K hK hKsmooth))
    (hreal : ∀ x y : Ω, (K x y).im = 0) :
    IsFeatureMap K (rawDistFeatureMap f D) := by
  rw [isFeatureMap_iff]; intro x y
  rw [inner_rawDistFeatureMap hker f D x y, Complex.conj_eq_iff_im.mpr (hreal x y)]

end DistributionalFeatureRealization
end Papers.arxiv_2501_11206
end
