module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Di Marco, Gianluca Somma, Davide
   Vittone, "A note on the diameter of small sub-Riemannian balls", arXiv:2505.02790,
   https://arxiv.org/abs/2505.02790, DOI: https://doi.org/10.1515/agms-2025-0037. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02790.C11OrthonormalFrame
public import Papers.arxiv_2505_02790.NormalExtremalErrata

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix A Regularity Counterexamples (`README.md#formalization-notes` Witnesses 3 and 4)

This module supplies two compiling genuine-carrier counterexamples on `ℝ × ℝ` establishing the
`Appendix A` regularity gaps in `QUINQUIES.tex:276-319` documented in
`README.md#formalization-notes`:

1. `counterexample_appendix_straightening_loses_c1`: constructs a global `C^{1,1}` sub-Riemannian
   manifold `(ℝ × ℝ, ⊤, straightMetric)` with orthonormal `C^{1,1}` frame
   `(X₀(x₁, x₂) = ∂₁ + x₂|x₂| ∂₂, X₁ = ∂₂)` whose canonical flow-straightening chart
   `straightPhi (t, y) = (t, y / (1 - t |y|))` is a `C^1` diffeomorphism on
   `(-1/2, 1/2) × (-1, 1)` mapping `(1, 0)` to `X₀` while pulling `X₁` back to
   `(0, (1 - t |y|)²)`, which is not even differentiable at `(t, 0)` for any `t ≠ 0`.
2. `counterexample_appendix_ham_flow_not_c1`: constructs a global `C^{1,1}` sub-Riemannian
   manifold `(ℝ × ℝ, ⊤, hamSplineMetric)` with orthonormal `C^{1,1}` frame
   `(X₀(x₁, x₂) = √(splineB x₂) ∂₁, X₁ = ∂₂)` satisfying `X₀(0, 0) = ∂₁`, `X₁(0, 0) = ∂₂`, and a
   `C^{1,1}` initial covector field `ξ(y) = (splineOmega y) dx₁` with `H((0, y), ξ(y)) = 1/2`,
   proves unique existence of the normal Hamiltonian flow on `[-r, r] × (-1/8, 1/8)`
   (`0 < r ≤ 1/4`), and shows `y ↦ (γ_y t).proj.2` fails to be differentiable at `y = 0` for
   every `t ∈ (-r, r) \ {0}`.

## Main declarations

- `Papers.arxiv_2505_02790.straightFrame`, `Papers.arxiv_2505_02790.straightMetric`,
  `Papers.arxiv_2505_02790.straightPhi`, `Papers.arxiv_2505_02790.straightPsi`.
- `Papers.arxiv_2505_02790.counterexample_appendix_straightening_loses_c1`.
- `Papers.arxiv_2505_02790.hamSplineFrame`, `Papers.arxiv_2505_02790.hamSplineMetric`,
  `Papers.arxiv_2505_02790.hamExtremal`,
  `Papers.arxiv_2505_02790.counterexample_appendix_ham_flow_not_c1`.

## Source correspondence

- `QUINQUIES.tex:276` (`X_1 \equiv \pp_1` flow straightening)
- `QUINQUIES.tex:280-282, 315-319` (`C^{1,1}` regularity of the Hamiltonian flow `Q`)
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter InnerProductSpace Manifold MeasureTheory Metric
open Set TauCeti TauCeti.Manifold
open scoped ContDiff NNReal Real Topology

namespace Papers.arxiv_2505_02790

/-! ### 1. Shared Planar `C^{1,1}` Helpers -/

section PlanarHelpers

private theorem isC11On_of_global_hasDerivAt_lip {f f' : ℝ → ℝ} {K : ℝ≥0}
    (hf' : ∀ x : ℝ, HasDerivAt f (f' x) x) (hlip : LipschitzWith K f') :
    IsC11On f Set.univ := by
  have hdiff : Differentiable ℝ f := fun x ↦ (hf' x).differentiableAt
  have hderiv : deriv f = f' := funext fun x ↦ (hf' x).deriv
  have hcont : Continuous (deriv f) := by rw [hderiv]; exact hlip.continuous
  have hcd : ContDiffOn ℝ 1 f Set.univ := (contDiff_one_iff_deriv.mpr ⟨hdiff, hcont⟩).contDiffOn
  refine isC11On_iff.mpr ⟨hcd, fun x _ ↦ ⟨K, Set.univ, Filter.univ_mem, ?_⟩⟩
  refine LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ ?_
  have hfa : fderiv ℝ f a = (f' a) • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro v
    rw [(hf' a).hasFDerivAt.fderiv]
    simp [smul_apply, smul_eq_mul, mul_comm]
  have hfb : fderiv ℝ f b = (f' b) • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro v
    rw [(hf' b).hasFDerivAt.fderiv]
    simp [smul_apply, smul_eq_mul, mul_comm]
  have hid_norm : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  rw [hfa, hfb, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  calc |f' a - f' b| * ‖ContinuousLinearMap.id ℝ ℝ‖
      ≤ |f' a - f' b| * 1 := mul_le_mul_of_nonneg_left hid_norm (abs_nonneg _)
    _ = dist (f' a) (f' b) := by rw [mul_one, Real.dist_eq]
    _ ≤ (K : ℝ) * dist a b := hlip.dist_le_mul a b

private theorem isC11On_prodMk {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f₁ : E → F} {f₂ : E → G} {s : Set E} (hs : IsOpen s) (hf₁ : IsC11On f₁ s)
    (hf₂ : IsC11On f₂ s) : IsC11On (fun x ↦ (f₁ x, f₂ x)) s := by
  rw [isC11On_iff] at hf₁ hf₂ ⊢
  refine ⟨hf₁.1.prodMk hf₂.1, fun x hx ↦ ?_⟩
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := hf₁.2 hx
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := hf₂.2 hx
  refine ⟨max K₁ K₂, t₁ ∩ t₂ ∩ s,
    inter_mem (inter_mem ht₁ ht₂) (nhdsWithin_le_nhds (hs.mem_nhds hx)), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  have ha₁ := ((hf₁.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds ha.2)).hasFDerivAt
  have ha₂ := ((hf₂.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds ha.2)).hasFDerivAt
  have hb₁ := ((hf₁.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hb.2)).hasFDerivAt
  have hb₂ := ((hf₂.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hb.2)).hasFDerivAt
  rw [(ha₁.prodMk ha₂).fderiv, (hb₁.prodMk hb₂).fderiv, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖((fderiv ℝ f₁ a - fderiv ℝ f₁ b) v, (fderiv ℝ f₂ a - fderiv ℝ f₂ b) v)‖ ≤ _
  rw [Prod.norm_def]
  have hd₁ : ‖(fderiv ℝ f₁ a - fderiv ℝ f₁ b) v‖ ≤ (K₁ : ℝ) * dist a b * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [dist_eq_norm] using hL₁.dist_le_mul a ha.1.1 b hb.1.1) (norm_nonneg _))
  have hd₂ : ‖(fderiv ℝ f₂ a - fderiv ℝ f₂ b) v‖ ≤ (K₂ : ℝ) * dist a b * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [dist_eq_norm] using hL₂.dist_le_mul a ha.1.2 b hb.1.2) (norm_nonneg _))
  have hmax : max ((K₁ : ℝ) * dist a b * ‖v‖) ((K₂ : ℝ) * dist a b * ‖v‖) =
      ((max K₁ K₂ : ℝ≥0) : ℝ) * dist a b * ‖v‖ := by
    push_cast [NNReal.coe_max]
    rw [← max_mul_of_nonneg _ _ (norm_nonneg v), ← max_mul_of_nonneg _ _ dist_nonneg]
  exact (max_le_max hd₁ hd₂).trans_eq hmax

private theorem isC11VectorFieldOn_planar_of_isC11On
    {X : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p} (hX : IsC11On X Set.univ) :
    IsC11VectorFieldOn 𝓘(ℝ, ℝ × ℝ) X Set.univ := by
  refine isC11VectorFieldOn_iff.mpr
    ⟨contMDiffOn_vectorSpace_iff_contDiffOn.mpr (isC11On_iff.mp hX).1, fun e he ↦ ?_⟩
  obtain rfl : e = OpenPartialHomeomorph.refl (ℝ × ℝ) := by simpa using he
  have hcp : chartPullbackVF 𝓘(ℝ, ℝ × ℝ) (OpenPartialHomeomorph.refl (ℝ × ℝ)) X = X := by
    funext z; exact chartPullbackVF_refl X z
  rw [hcp]
  exact (isC11On_iff.mp hX).2.mono fun _ _ ↦ Set.mem_univ _

private theorem isC11SubRiemannian_planar_of_frame
    (X : Fin 2 → (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
    (g : (p : ℝ × ℝ) → (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) →ₗ[ℝ]
      (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) →ₗ[ℝ] ℝ)
    (hg_symm : ∀ (p : ℝ × ℝ) (u v : (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p))),
      g p u v = g p v u)
    (hg_pos : ∀ (p : ℝ × ℝ) (v : (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p))),
      v ≠ 0 → 0 < g p v v)
    (hX_c11 : ∀ i : Fin 2, IsC11On (X i) Set.univ)
    (hX_li : ∀ p : ℝ × ℝ, LinearIndependent ℝ (fun i : Fin 2 ↦ X i p))
    (hX_span : ∀ p : ℝ × ℝ, Submodule.span ℝ (Set.range (fun i : Fin 2 ↦ X i p)) = ⊤)
    (hX_orth : ∀ (p : ℝ × ℝ) (i j : Fin 2) (hi : X i p ∈ ⊤) (hj : X j p ∈ ⊤),
      g p ⟨X i p, hi⟩ ⟨X j p, hj⟩ = if i = j then 1 else 0) :
    IsC11SubRiemannian 𝓘(ℝ, ℝ × ℝ) 2 (fun _ ↦ ⊤) g := by
  refine ⟨hg_symm, hg_pos, fun p ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ p, X, ?_, ?_, ?_⟩⟩
  · refine ⟨fun i ↦ contMDiffOn_vectorSpace_iff_contDiffOn.mpr (isC11On_iff.mp (hX_c11 i)).1,
      fun {x} _ ↦ hX_li x, fun {x} _ ↦ hX_span x⟩
  · exact fun i ↦ isC11VectorFieldOn_planar_of_isC11On (hX_c11 i)
  · intro i j
    refine ⟨fun _ ↦ if i = j then 1 else 0, isC11FunOn_const 𝓘(ℝ, ℝ × ℝ) _ Set.univ,
      fun y _ hi hj ↦ (hX_orth y i j hi hj).symm⟩

private theorem eq_const_of_deriv_eq_zero_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b : ℝ} (_hab : a ≤ b)
    (hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hderiv : ∀ t ∈ Icc a b, deriv f t = 0) :
    ∀ t ∈ Icc a b, f t = f a := by
  intro t ht
  have hf_cont : ContinuousOn (fun τ ↦ f τ - f a) (Icc a b) :=
    fun τ hτ ↦ (hdiff τ hτ).continuousAt.sub continuousAt_const |>.continuousWithinAt
  have hf_hd : ∀ τ ∈ Ico a b, HasDerivWithinAt (fun τ ↦ f τ - f a) 0 (Ici τ) τ := fun τ hτ ↦ by
    have hτ' : τ ∈ Icc a b := Ico_subset_Icc_self hτ
    have hd := ((hdiff τ hτ').hasDerivAt.sub_const (f a)).hasDerivWithinAt (s := Ici τ)
    rwa [hderiv τ hτ'] at hd
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0) hf_cont hf_hd
    (sub_self (f a)) (fun τ _ ↦ by simp) t ht
  exact sub_eq_zero.mp hzero

end PlanarHelpers

/-! ### 2. Witness 3: Flow Straightening Loses `C¹` Regularity (`QUINQUIES.tex:276`) -/

section StraighteningCounterexample

/-- Signed square `r ↦ r * |r|`, which is globally `C^{1,1}` with derivative `2 * |r|`. -/
def sabs (r : ℝ) : ℝ := r * |r|

private theorem hasDerivAt_sabs (r : ℝ) : HasDerivAt sabs (2 * |r|) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : sabs =ᶠ[𝓝 r] fun x ↦ -(x * x) := by
      filter_upwards [Iio_mem_nhds hr] with x hx
      simp [sabs, abs_of_neg hx]
    have h1 := ((hasDerivAt_id' r).mul (hasDerivAt_id' r)).neg
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hr]; simp; ring
  · simp only [abs_zero, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
    simp only [sabs, zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_abs]
    calc |h| * |h| ≤ c * |h| := by gcongr
      _ = c * |h| := rfl
  · have hev : sabs =ᶠ[𝓝 r] fun x ↦ x * x := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      simp [sabs, abs_of_pos hx]
    have h1 := (hasDerivAt_id' r).mul (hasDerivAt_id' r)
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hr]; simp; ring

private theorem isC11On_sabs : IsC11On sabs Set.univ := by
  refine isC11On_of_global_hasDerivAt_lip (K := 2) hasDerivAt_sabs ?_
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (by norm_num)

/-- Global `C^{1,1}` frame on `ℝ × ℝ`: `X₀(x₁, x₂) = (1, x₂|x₂|)` and `X₁ = (0, 1)`. -/
def straightFrame : Fin 2 → (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p
  | 0 => fun p ↦ (1, sabs p.2)
  | 1 => fun _ ↦ (0, 1)

/-- Planar metric on `ℝ × ℝ` making `straightFrame` globally orthonormal. -/
def straightMetric (p : ℝ × ℝ) :
    (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) →ₗ[ℝ]
    (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        u.1.1 * v.1.1 + (u.1.2 - sabs p.2 * u.1.1) * (v.1.2 - sabs p.2 * v.1.1)
      map_add' := fun v₁ v₂ ↦ by
        change u.1.1 * (v₁.1.1 + v₂.1.1) +
            (u.1.2 - sabs p.2 * u.1.1) * (v₁.1.2 + v₂.1.2 - sabs p.2 * (v₁.1.1 + v₂.1.1)) = _
        ring
      map_smul' := fun c v ↦ by
        change u.1.1 * (c * v.1.1) +
            (u.1.2 - sabs p.2 * u.1.1) * (c * v.1.2 - sabs p.2 * (c * v.1.1)) =
          c * (u.1.1 * v.1.1 + (u.1.2 - sabs p.2 * u.1.1) * (v.1.2 - sabs p.2 * v.1.1))
        ring }
  map_add' u₁ u₂ := by
    ext v
    change (u₁.1.1 + u₂.1.1) * v.1.1 +
        (u₁.1.2 + u₂.1.2 - sabs p.2 * (u₁.1.1 + u₂.1.1)) * (v.1.2 - sabs p.2 * v.1.1) =
      (u₁.1.1 * v.1.1 + (u₁.1.2 - sabs p.2 * u₁.1.1) * (v.1.2 - sabs p.2 * v.1.1)) +
      (u₂.1.1 * v.1.1 + (u₂.1.2 - sabs p.2 * u₂.1.1) * (v.1.2 - sabs p.2 * v.1.1))
    ring
  map_smul' c u := by
    ext v
    change (c * u.1.1) * v.1.1 +
        (c * u.1.2 - sabs p.2 * (c * u.1.1)) * (v.1.2 - sabs p.2 * v.1.1) =
      c * (u.1.1 * v.1.1 + (u.1.2 - sabs p.2 * u.1.1) * (v.1.2 - sabs p.2 * v.1.1))
    ring

private theorem isC11SubRiemannian_straightMetric :
    IsC11SubRiemannian 𝓘(ℝ, ℝ × ℝ) 2 (fun _ ↦ ⊤) straightMetric ∧
    (∀ i : Fin 2, IsC11VectorFieldOn 𝓘(ℝ, ℝ × ℝ) (straightFrame i) Set.univ) ∧
    (∀ (p : ℝ × ℝ) (i j : Fin 2) (hi : straightFrame i p ∈ ⊤) (hj : straightFrame j p ∈ ⊤),
      straightMetric p ⟨straightFrame i p, hi⟩ ⟨straightFrame j p, hj⟩ =
        if i = j then 1 else 0) := by
  have hsabs_snd : IsC11On (fun p : ℝ × ℝ ↦ sabs p.2) Set.univ :=
    isC11On_sabs.comp_clm isOpen_univ isOpen_univ (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun _ _ ↦ Set.mem_univ _)
  have hX_c11 : ∀ i : Fin 2, IsC11On (straightFrame i) Set.univ := fun i ↦ by
    fin_cases i
    · exact isC11On_prodMk isOpen_univ (isC11On_const (1 : ℝ) Set.univ) hsabs_snd
    · exact isC11On_const ((0 : ℝ), (1 : ℝ)) Set.univ
  have h_orth : ∀ (p : ℝ × ℝ) (i j : Fin 2) (hi : straightFrame i p ∈ ⊤)
      (hj : straightFrame j p ∈ ⊤),
      straightMetric p ⟨straightFrame i p, hi⟩ ⟨straightFrame j p, hj⟩ =
        if i = j then 1 else 0 := fun p i j hi hj ↦ by
    fin_cases i <;> fin_cases j <;> simp [straightMetric, straightFrame]
  have hsr : IsC11SubRiemannian 𝓘(ℝ, ℝ × ℝ) 2 (fun _ ↦ ⊤) straightMetric := by
    refine isC11SubRiemannian_planar_of_frame straightFrame straightMetric ?_ ?_ hX_c11 ?_ ?_ h_orth
    · intro p u v; dsimp only [straightMetric, LinearMap.coe_mk, AddHom.coe_mk]; ring
    · intro p v hv
      change 0 < v.1.1 * v.1.1 + (v.1.2 - sabs p.2 * v.1.1) * (v.1.2 - sabs p.2 * v.1.1)
      have hne : v.1.1 ≠ 0 ∨ v.1.2 - sabs p.2 * v.1.1 ≠ 0 := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨h1, h2⟩
        rw [h1, mul_zero, sub_zero] at h2
        apply hv; apply Subtype.ext; exact Prod.ext h1 h2
      rcases hne with h1 | h2
      · linarith [mul_self_pos.mpr h1, mul_self_nonneg (v.1.2 - sabs p.2 * v.1.1)]
      · linarith [mul_self_nonneg v.1.1, mul_self_pos.mpr h2]
    · intro p
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      rw [Fin.sum_univ_two] at hc
      have hp1 : c 0 = 0 := by
        have h := congrArg Prod.fst hc
        change c 0 * 1 + c 1 * 0 = 0 at h
        linarith
      have hp2 : c 1 = 0 := by
        have h := congrArg Prod.snd hc
        change c 0 * sabs p.2 + c 1 * 1 = 0 at h
        rw [hp1, zero_mul, zero_add, mul_one] at h
        exact h
      fin_cases i <;> assumption
    · intro p
      rw [eq_top_iff]
      rintro v _
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![v.1, v.2 - v.1 * sabs p.2], ?_⟩
      rw [Fin.sum_univ_two]
      apply Prod.ext
      · change v.1 * 1 + (v.2 - v.1 * sabs p.2) * 0 = v.1; ring
      · change v.1 * sabs p.2 + (v.2 - v.1 * sabs p.2) * 1 = v.2; ring
  exact ⟨hsr, fun i ↦ isC11VectorFieldOn_planar_of_isC11On (hX_c11 i), h_orth⟩

/-- Canonical flow-straightening diffeomorphism `Φ(t, y) = (t, y / (1 - t|y|))` for
`straightFrame 0` on `(-1/2, 1/2) × (-1, 1)`. -/
def straightPhi (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, z.2 / (1 - z.1 * |z.2|))

/-- Explicit inverse `Ψ(x, w) = (x, w / (1 + x|w|))` of `straightPhi`. -/
def straightPsi (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1, w.2 / (1 + w.1 * |w.2|))

private def dStraightPhi (t y : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((y * |y| / (1 - t * |y|) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((1 - t * |y|) ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)

private def dStraightPhiInv (t y : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-y * |y|) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((1 - t * |y|) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem straight_denom_pos {t y : ℝ} (ht : t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2))
    (hy : y ∈ Ioo (-(1 : ℝ)) 1) : 1 / 2 < 1 - t * |y| := by
  have ht_abs : |t| < 1 / 2 := abs_lt.mpr ht
  have hy_abs : |y| < 1 := abs_lt.mpr hy
  have hmul : |t * (|y|)| < 1 / 2 := by
    rw [abs_mul, abs_abs]
    calc |t| * |y| ≤ |t| * 1 := mul_le_mul_of_nonneg_left hy_abs.le (abs_nonneg _)
      _ < 1 / 2 := by linarith
  linarith [(abs_lt.mp hmul).2]

private theorem hasFDerivAt_straightPhi {z : ℝ × ℝ}
    (hz : z ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioo (-(1 : ℝ)) 1) :
    HasFDerivAt straightPhi (dStraightPhi z.1 z.2) z := by
  rcases hz with ⟨ht, hy⟩
  have hd_pos : 0 < 1 - z.1 * |z.2| := by linarith [straight_denom_pos ht hy]
  refine (hasFDerivAt_fst).prodMk ?_
  rcases lt_trichotomy z.2 0 with hy_neg | hy_zero | hy_pos
  · have hopen : IsOpen (Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Iio (0 : ℝ)) :=
      isOpen_Ioo.prod isOpen_Iio
    have hev : (fun w : ℝ × ℝ ↦ w.2 / (1 - w.1 * |w.2|)) =ᶠ[𝓝 z]
        fun w : ℝ × ℝ ↦ w.2 * (1 + w.1 * w.2)⁻¹ := by
      filter_upwards [hopen.mem_nhds ⟨ht, hy_neg⟩] with w hw
      rw [abs_of_neg hw.2, mul_neg, sub_neg_eq_add, div_eq_mul_inv]
    have hd_add : 1 + z.1 * z.2 ≠ 0 := ne_of_gt (by
      rwa [abs_of_neg hy_neg, mul_neg, sub_neg_eq_add] at hd_pos)
    have hden : HasFDerivAt (fun w : ℝ × ℝ ↦ 1 + w.1 * w.2) _ z :=
      (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z).add
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).mul
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)))
    have hinv := (hasDerivAt_inv hd_add).comp_hasFDerivAt z hden
    have hmul : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 * (1 + w.1 * w.2)⁻¹) _ z :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).mul hinv
    refine (hmul.congr_of_eventuallyEq hev).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩
    simp [abs_of_neg hy_neg, smul_eq_mul]
    field_simp [hd_add]
    ring
  · have hz2 : z.2 = 0 := hy_zero
    have hgoal : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 / (1 - w.1 * |w.2|))
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (z.1, 0) := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      let δ : ℝ := min ((1 / 2 - |z.1|) / 2) (min (1 / 2) c)
      have hδ_pos : 0 < δ := lt_min (by linarith [abs_lt.mpr ht]) (lt_min (by norm_num) hc)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ_pos] with h hh
      rw [mem_ball_zero_iff] at hh
      have hh2_abs : |h.2| < δ := by
        rw [← Real.norm_eq_abs]; exact (norm_snd_le h).trans_lt hh
      have hzh1 : |z.1 + h.1| ≤ 1 / 2 := by
        have hh1_abs : |h.1| < δ := by
          rw [← Real.norm_eq_abs]; exact (norm_fst_le h).trans_lt hh
        have hδ1 : δ ≤ (1 / 2 - |z.1|) / 2 := min_le_left _ _
        calc |z.1 + h.1| ≤ |z.1| + |h.1| := abs_add_le _ _
          _ ≤ |z.1| + (1 / 2 - |z.1|) / 2 := by linarith
          _ ≤ 1 / 2 := by linarith [abs_nonneg z.1]
      have hden_ge : 1 / 2 ≤ 1 - (z.1 + h.1) * |h.2| := by
        have hδ2 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hm : |(z.1 + h.1) * (|h.2|)| ≤ 1 / 2 := by
          rw [abs_mul, abs_abs]
          calc |z.1 + h.1| * |h.2| ≤ (1 / 2) * (1 / 2) :=
              mul_le_mul hzh1 (by linarith) (abs_nonneg _) (by norm_num)
            _ ≤ 1 / 2 := by norm_num
        linarith [(abs_le.mp hm).2]
      have hdiff_eq : ((z.1, (0 : ℝ)) + h).2 / (1 - ((z.1, (0 : ℝ)) + h).1 *
            |((z.1, (0 : ℝ)) + h).2|) -
          (0 : ℝ) / (1 - z.1 * |(0 : ℝ)|) - ContinuousLinearMap.snd ℝ ℝ ℝ h =
          ((z.1 + h.1) * h.2 * |h.2|) / (1 - (z.1 + h.1) * |h.2|) := by
        simp only [Prod.fst_add, Prod.snd_add, zero_add, abs_zero, mul_zero, sub_zero, zero_div]
        change h.2 / (1 - (z.1 + h.1) * |h.2|) - h.2 = _
        have hne : 1 - (z.1 + h.1) * |h.2| ≠ 0 := by linarith
        field_simp [hne]
        ring
      rw [hdiff_eq, Real.norm_eq_abs, abs_div,
        abs_of_pos (by linarith : 0 < 1 - (z.1 + h.1) * |h.2|), abs_mul, abs_mul, abs_abs]
      have hh2_norm : |h.2| ≤ ‖h‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le h
      have hδ3 : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
      calc |z.1 + h.1| * |h.2| * |h.2| / (1 - (z.1 + h.1) * |h.2|)
          ≤ ((1 / 2) * |h.2| * |h.2|) / (1 / 2) :=
            div_le_div₀ (by positivity) (by gcongr) (by norm_num) hden_ge
        _ = |h.2| * |h.2| := by ring
        _ ≤ δ * ‖h‖ := mul_le_mul hh2_abs.le hh2_norm (abs_nonneg _) (by positivity)
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hδ3 (norm_nonneg h)
    have hz_eq : (z.1, (0 : ℝ)) = z := Prod.ext rfl hz2.symm
    rw [hz_eq] at hgoal
    refine hgoal.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩
    simp [hz2]
  · have hopen : IsOpen (Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioi (0 : ℝ)) :=
      isOpen_Ioo.prod isOpen_Ioi
    have hev : (fun w : ℝ × ℝ ↦ w.2 / (1 - w.1 * |w.2|)) =ᶠ[𝓝 z]
        fun w : ℝ × ℝ ↦ w.2 * (1 - w.1 * w.2)⁻¹ := by
      filter_upwards [hopen.mem_nhds ⟨ht, hy_pos⟩] with w hw
      rw [abs_of_pos hw.2, div_eq_mul_inv]
    have hd_sub : 1 - z.1 * z.2 ≠ 0 := ne_of_gt (by rwa [abs_of_pos hy_pos] at hd_pos)
    have hden : HasFDerivAt (fun w : ℝ × ℝ ↦ 1 - w.1 * w.2) _ z :=
      (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z).sub
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).mul
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)))
    have hinv := (hasDerivAt_inv hd_sub).comp_hasFDerivAt z hden
    have hmul : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 * (1 - w.1 * w.2)⁻¹) _ z :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).mul hinv
    refine (hmul.congr_of_eventuallyEq hev).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩
    simp [abs_of_pos hy_pos, smul_eq_mul]
    field_simp [hd_sub]
    ring

/-- **Erratum witness 3 (`QUINQUIES.tex:276`)**: `(straightFrame, straightMetric)` is a genuine
rank-2 `C^{1,1}` sub-Riemannian structure on `ℝ × ℝ` with globally orthonormal `C^{1,1}` frame
`X₀ = ∂₁ + x₂|x₂| ∂₂`, `X₁ = ∂₂`. The canonical flow-straightening map
`straightPhi(t, y) = (t, y / (1 - t|y|))` on `U = (-1/2, 1/2) × (-1, 1)` is a `C^1` diffeomorphism
with explicit inverse `straightPsi`, invertible differential everywhere on `U`, and straightens
`X₀` to `∂₁`, yet pulls `X₁` back to `(0, (1 - t|y|)²)`, which fails to be differentiable at
`(t, 0)` for every `t ∈ (-1/2, 1/2) \ {0}`. -/
theorem counterexample_appendix_straightening_loses_c1 :
    IsC11SubRiemannian 𝓘(ℝ, ℝ × ℝ) 2 (fun _ ↦ ⊤) straightMetric ∧
    (∀ i : Fin 2, IsC11VectorFieldOn 𝓘(ℝ, ℝ × ℝ) (straightFrame i) Set.univ) ∧
    (∀ (p : ℝ × ℝ) (i j : Fin 2) (hi : straightFrame i p ∈ ⊤) (hj : straightFrame j p ∈ ⊤),
      straightMetric p ⟨straightFrame i p, hi⟩ ⟨straightFrame j p, hj⟩ =
        if i = j then 1 else 0) ∧
    let U : Set (ℝ × ℝ) := Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioo (-(1 : ℝ)) 1
    IsOpen U ∧ ((0 : ℝ), (0 : ℝ)) ∈ U ∧
    ContDiffOn ℝ 1 straightPhi U ∧
    InjOn straightPhi U ∧
    (∀ z ∈ U, straightPsi (straightPhi z) = z) ∧
    (∀ z ∈ U, ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      L.toContinuousLinearMap = fderiv ℝ straightPhi z ∧
      L (1, 0) = straightFrame 0 (straightPhi z) ∧
      L.symm (straightFrame 1 (straightPhi z)) = (0, (1 - z.1 * |z.2|) ^ 2)) ∧
    (∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2), t ≠ 0 →
      ¬ DifferentiableAt ℝ (fun y : ℝ ↦ ((0 : ℝ), (1 - t * |y|) ^ 2)) 0) := by
  rcases isC11SubRiemannian_straightMetric with ⟨hsr, hXc11, horth⟩
  refine ⟨hsr, hXc11, horth, ?_⟩
  intro U
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have h0_U : ((0 : ℝ), (0 : ℝ)) ∈ U := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hpsi : ∀ z ∈ U, straightPsi (straightPhi z) = z := fun z hz ↦ by
    have hd_pos : 0 < 1 - z.1 * |z.2| := by linarith [straight_denom_pos hz.1 hz.2]
    have h_abs : |z.2 / (1 - z.1 * |z.2|)| = |z.2| / (1 - z.1 * |z.2|) := by
      rw [abs_div, abs_of_pos hd_pos]
    have hden2 : 1 + z.1 * (|z.2| / (1 - z.1 * |z.2|)) = (1 - z.1 * |z.2|)⁻¹ := by
      field_simp [hd_pos.ne']; ring
    apply Prod.ext
    · rfl
    · change (z.2 / (1 - z.1 * |z.2|)) / (1 + z.1 * |z.2 / (1 - z.1 * |z.2|)|) = z.2
      rw [h_abs, hden2]
      field_simp [hd_pos.ne']
  have hinj : InjOn straightPhi U := fun a ha b hb hab ↦ by
    have := congrArg straightPsi hab
    rwa [hpsi a ha, hpsi b hb] at this
  have hcd : ContDiffOn ℝ 1 straightPhi U := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
      contDiffOn_succ_iff_fderivWithin hU_open.uniqueDiffOn]
    refine ⟨fun z hz ↦ (hasFDerivAt_straightPhi hz).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    have hcont_d : ContinuousOn (fun z : ℝ × ℝ ↦ dStraightPhi z.1 z.2) U := by
      have hden_ne : ∀ z ∈ U, (1 - z.1 * |z.2|) ^ 2 ≠ 0 := fun z hz ↦
        pow_ne_zero 2 (by linarith [straight_denom_pos hz.1 hz.2])
      have hden_cont : ContinuousOn (fun z : ℝ × ℝ ↦ (1 - z.1 * |z.2|) ^ 2) U := by fun_prop
      have hc1 : ContinuousOn (fun z : ℝ × ℝ ↦ z.2 * |z.2| / (1 - z.1 * |z.2|) ^ 2) U :=
        (continuous_snd.mul continuous_snd.abs).continuousOn.div hden_cont hden_ne
      have hc2 : ContinuousOn (fun z : ℝ × ℝ ↦ ((1 - z.1 * |z.2|) ^ 2)⁻¹) U :=
        hden_cont.inv₀ hden_ne
      exact (ContinuousLinearMap.prodₗᵢ (E := ℝ × ℝ) (F := ℝ) (G := ℝ)
        ℝ).continuous.comp_continuousOn
        (continuousOn_const.prodMk ((hc1.smul continuousOn_const).add
          (hc2.smul continuousOn_const)))
    refine hcont_d.congr fun z hz ↦ ?_
    rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt hz)
      (hasFDerivAt_straightPhi hz).differentiableAt, (hasFDerivAt_straightPhi hz).fderiv]
  refine ⟨hU_open, h0_U, hcd, hinj, hpsi, fun z hz ↦ ?_, fun t _ ht0 hdiff ↦ ?_⟩
  · have hfd := (hasFDerivAt_straightPhi hz).fderiv
    have hd_pos : 0 < 1 - z.1 * |z.2| := by linarith [straight_denom_pos hz.1 hz.2]
    have hd_ne : (1 - z.1 * |z.2|) ^ 2 ≠ 0 := pow_ne_zero 2 hd_pos.ne'
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := dStraightPhi z.1 z.2
        invFun := dStraightPhiInv z.1 z.2
        map_add' := fun u v ↦ map_add _ u v
        map_smul' := fun c u ↦ map_smul _ c u
        left_inv := fun ⟨u₁, u₂⟩ ↦ by
          apply Prod.ext
          · rfl
          · change (-z.2 * |z.2|) * u₁ + (1 - z.1 * |z.2|) ^ 2 *
              ((z.2 * |z.2| / (1 - z.1 * |z.2|) ^ 2) * u₁ +
                ((1 - z.1 * |z.2|) ^ 2)⁻¹ * u₂) = u₂
            rw [mul_add, ← mul_assoc, mul_comm ((1 - z.1 * |z.2|) ^ 2) (_ / _),
              div_mul_cancel₀ _ hd_ne, mul_inv_cancel_left₀ hd_ne]
            ring
        right_inv := fun ⟨v₁, v₂⟩ ↦ by
          apply Prod.ext
          · rfl
          · change (z.2 * |z.2| / (1 - z.1 * |z.2|) ^ 2) * v₁ + ((1 - z.1 * |z.2|) ^ 2)⁻¹ *
              ((-z.2 * |z.2|) * v₁ + (1 - z.1 * |z.2|) ^ 2 * v₂) = v₂
            rw [mul_add, inv_mul_cancel_left₀ hd_ne, div_eq_mul_inv]
            ring
        continuous_toFun := (dStraightPhi z.1 z.2).continuous
        continuous_invFun := (dStraightPhiInv z.1 z.2).continuous }
    refine ⟨L, hfd.symm, ?_, ?_⟩
    · apply Prod.ext
      · rfl
      · change (z.2 * |z.2| / (1 - z.1 * |z.2|) ^ 2) * 1 +
            ((1 - z.1 * |z.2|) ^ 2)⁻¹ * 0 = sabs (z.2 / (1 - z.1 * |z.2|))
        rw [sabs, abs_div, abs_of_pos hd_pos, mul_one, mul_zero, add_zero]
        field_simp [hd_pos.ne']
    · change dStraightPhiInv z.1 z.2 (0, 1) = (0, (1 - z.1 * |z.2|) ^ 2)
      apply Prod.ext
      · rfl
      · change (-z.2 * |z.2|) * 0 + (1 - z.1 * |z.2|) ^ 2 * 1 = (1 - z.1 * |z.2|) ^ 2; ring
  · have h2 : DifferentiableAt ℝ (fun y : ℝ ↦ (1 - t * |y|) ^ 2) 0 := hdiff.snd
    have hpoly : DifferentiableAt ℝ (fun y : ℝ ↦ (1 + t ^ 2 * y ^ 2 - (1 - t * |y|) ^ 2) /
        (2 * t)) 0 := by
      have h1 : DifferentiableAt ℝ (fun y : ℝ ↦ 1 + t ^ 2 * y ^ 2) 0 := by
        refine (differentiableAt_const _).add ((differentiableAt_const _).mul ?_)
        change DifferentiableAt ℝ (fun y : ℝ ↦ y ^ 2) 0
        exact differentiableAt_id.pow 2
      exact (h1.sub h2).div_const (2 * t)
    have heq : (fun y : ℝ ↦ |y|) = fun y : ℝ ↦ (1 + t ^ 2 * y ^ 2 - (1 - t * |y|) ^ 2) /
        (2 * t) := by
      funext y
      have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
      field_simp [ht0]
      nlinarith [hsq]
    rw [← heq] at hpoly
    exact not_differentiableAt_abs_zero hpoly

end StraighteningCounterexample

/-! ### 3. Witness 4: Hamiltonian Flow Fails to Be `C^1` (`QUINQUIES.tex:280-282, 315-319`) -/

section HamiltonianFlowCounterexample

private def qplus (s : ℝ) : ℝ := (max 0 s) ^ 2

private theorem hasDerivAt_qplus (s : ℝ) : HasDerivAt qplus (2 * max 0 s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : qplus =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with x hx
      simp [qplus, max_eq_left hx.le]
    have h0 := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    simpa [max_eq_left hs.le] using h0
  · simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
    simp only [qplus, zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs, abs_pow]
    have hmax : |max 0 h| ≤ |h| := by
      rcases le_total 0 h with h0 | h0
      · rw [max_eq_right h0]
      · rw [max_eq_left h0, abs_zero]; exact abs_nonneg h
    calc |max 0 h| ^ 2 = |max 0 h| * |max 0 h| := sq _
      _ ≤ |h| * |h| := mul_le_mul hmax hmax (abs_nonneg _) (abs_nonneg _)
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)
  · have hev : qplus =ᶠ[𝓝 s] fun x ↦ x * x := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      simp [qplus, max_eq_right hx.le, sq]
    have hd := ((hasDerivAt_id' s).mul (hasDerivAt_id' s)).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    rw [max_eq_right hs.le]; simp; ring

/-- Globally `C^{1,1}` positive spline agreeing with `1 + s²` on `[0, 1/2]` and `1 - s²` on
`[-1/2, 0]`, bounded below by `1/2` everywhere on `ℝ`. -/
def splineB (s : ℝ) : ℝ :=
  1 + qplus s - qplus (-s) + 2 * qplus (-s - 1 / 2) - qplus (-s - 1)

/-- Derivative `splineB'` of `splineB`, globally `10`-Lipschitz on `ℝ`. -/
def splineB' (s : ℝ) : ℝ :=
  2 * max 0 s + 2 * max 0 (-s) - 4 * max 0 (-s - 1 / 2) + 2 * max 0 (-s - 1)

private theorem hasDerivAt_splineB (s : ℝ) : HasDerivAt splineB (splineB' s) s := by
  have h1 := hasDerivAt_qplus s
  have h2 := (hasDerivAt_qplus (-s)).comp s (hasDerivAt_neg s)
  have h3 := (((hasDerivAt_qplus (-s - 1 / 2)).comp s
    ((hasDerivAt_neg s).sub_const (1 / 2)))).const_mul 2
  have h4 := (hasDerivAt_qplus (-s - 1)).comp s ((hasDerivAt_neg s).sub_const 1)
  have hcomb := ((((hasDerivAt_const s (1 : ℝ)).add h1).sub h2).add h3).sub h4
  refine hcomb.congr_deriv ?_
  dsimp only [splineB']
  ring

private theorem lipschitzWith_splineB' : LipschitzWith 10 splineB' := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  have hmax : ∀ x y : ℝ, |max 0 x - max 0 y| ≤ |x - y| := fun x y ↦ by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  have hm1 := hmax a b
  have hm2 := hmax (-a) (-b)
  have hm3 := hmax (-a - 1 / 2) (-b - 1 / 2)
  have hm4 := hmax (-a - 1) (-b - 1)
  rw [show (-a) - (-b) = -(a - b) by ring, abs_neg] at hm2
  rw [show (-a - 1 / 2) - (-b - 1 / 2) = -(a - b) by ring, abs_neg] at hm3
  rw [show (-a - 1) - (-b - 1) = -(a - b) by ring, abs_neg] at hm4
  rw [Real.dist_eq, Real.dist_eq]
  have hsplit : splineB' a - splineB' b =
      2 * (max 0 a - max 0 b) + 2 * (max 0 (-a) - max 0 (-b)) -
        4 * (max 0 (-a - 1 / 2) - max 0 (-b - 1 / 2)) +
        2 * (max 0 (-a - 1) - max 0 (-b - 1)) := by
    dsimp only [splineB']; ring
  rw [hsplit]
  calc |2 * (max 0 a - max 0 b) + 2 * (max 0 (-a) - max 0 (-b)) -
          4 * (max 0 (-a - 1 / 2) - max 0 (-b - 1 / 2)) +
          2 * (max 0 (-a - 1) - max 0 (-b - 1))|
      ≤ |2 * (max 0 a - max 0 b) + 2 * (max 0 (-a) - max 0 (-b)) -
          4 * (max 0 (-a - 1 / 2) - max 0 (-b - 1 / 2))| +
          |2 * (max 0 (-a - 1) - max 0 (-b - 1))| := abs_add_le _ _
    _ ≤ (|2 * (max 0 a - max 0 b) + 2 * (max 0 (-a) - max 0 (-b))| +
          |4 * (max 0 (-a - 1 / 2) - max 0 (-b - 1 / 2))|) +
          |2 * (max 0 (-a - 1) - max 0 (-b - 1))| := by gcongr; exact abs_sub _ _
    _ ≤ ((|2 * (max 0 a - max 0 b)| + |2 * (max 0 (-a) - max 0 (-b))|) +
          |4 * (max 0 (-a - 1 / 2) - max 0 (-b - 1 / 2))|) +
          |2 * (max 0 (-a - 1) - max 0 (-b - 1))| := by
        gcongr; exact abs_add_le _ _
    _ = 2 * |max 0 a - max 0 b| + 2 * |max 0 (-a) - max 0 (-b)| +
          4 * |max 0 (-a - 1 / 2) - max 0 (-b - 1 / 2)| +
          2 * |max 0 (-a - 1) - max 0 (-b - 1)| := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    _ ≤ 2 * |a - b| + 2 * |a - b| + 4 * |a - b| + 2 * |a - b| := by gcongr
    _ = ((10 : ℝ≥0) : ℝ) * |a - b| := by norm_num; ring

private theorem splineB_ge_half (s : ℝ) : (1 / 2 : ℝ) ≤ splineB s := by
  dsimp only [splineB, qplus]
  rcases le_total 0 s with hs0 | hs0
  · rw [max_eq_right hs0, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]
    nlinarith [sq_nonneg s]
  · rw [max_eq_left hs0, max_eq_right (by linarith : 0 ≤ -s)]
    rcases le_total (-s) (1 / 2) with hs1 | hs1
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; nlinarith
    · rw [max_eq_right (by linarith : 0 ≤ -s - 1 / 2)]
      rcases le_total (-s) 1 with hs2 | hs2
      · rw [max_eq_left (by linarith)]; nlinarith [sq_nonneg (-s - 1)]
      · rw [max_eq_right (by linarith : 0 ≤ -s - 1)]; linarith

private theorem splineB_eq_of_nonneg {s : ℝ} (hs : 0 ≤ s) : splineB s = 1 + s ^ 2 := by
  dsimp only [splineB, qplus]
  rw [max_eq_right hs, max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith)]
  ring

private theorem splineB'_eq_of_nonneg {s : ℝ} (hs : 0 ≤ s) : splineB' s = 2 * s := by
  dsimp only [splineB']
  rw [max_eq_right hs, max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith)]
  ring

private theorem splineB'_eq_of_Icc_nonpos {s : ℝ} (h1 : -(1 / 2 : ℝ) ≤ s) (h2 : s ≤ 0) :
    splineB' s = -(2 * s) := by
  dsimp only [splineB']
  rw [max_eq_left h2, max_eq_right (by linarith : 0 ≤ -s), max_eq_left (by linarith),
    max_eq_left (by linarith)]
  ring

/-- Global `C^{1,1}` frame on `ℝ × ℝ` with `X₀(0, 0) = ∂₁` and `X₁(0, 0) = ∂₂`. -/
def hamSplineFrame : Fin 2 → (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p
  | 0 => fun p ↦ (Real.sqrt (splineB p.2), 0)
  | 1 => fun _ ↦ (0, 1)

/-- Planar metric on `ℝ × ℝ` making `hamSplineFrame` globally orthonormal. -/
def hamSplineMetric (p : ℝ × ℝ) :
    (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) →ₗ[ℝ]
    (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ (u.1.1 * v.1.1) / splineB p.2 + u.1.2 * v.1.2
      map_add' := fun v₁ v₂ ↦ by
        change (u.1.1 * (v₁.1.1 + v₂.1.1)) / splineB p.2 + u.1.2 * (v₁.1.2 + v₂.1.2) = _
        ring
      map_smul' := fun c v ↦ by
        change (u.1.1 * (c * v.1.1)) / splineB p.2 + u.1.2 * (c * v.1.2) =
          c * ((u.1.1 * v.1.1) / splineB p.2 + u.1.2 * v.1.2)
        ring }
  map_add' u₁ u₂ := by
    ext v
    change ((u₁.1.1 + u₂.1.1) * v.1.1) / splineB p.2 + (u₁.1.2 + u₂.1.2) * v.1.2 =
      ((u₁.1.1 * v.1.1) / splineB p.2 + u₁.1.2 * v.1.2) +
      ((u₂.1.1 * v.1.1) / splineB p.2 + u₂.1.2 * v.1.2)
    ring
  map_smul' c u := by
    ext v
    change ((c * u.1.1) * v.1.1) / splineB p.2 + (c * u.1.2) * v.1.2 =
      c * ((u.1.1 * v.1.1) / splineB p.2 + u.1.2 * v.1.2)
    ring

/-- Initial covector amplitude `ω(y) = (√(splineB y))⁻¹` normalizing `H((0, y), ω(y) dx₁) = 1/2`. -/
def splineOmega (y : ℝ) : ℝ := (Real.sqrt (splineB y))⁻¹

private theorem isC11On_splineB : IsC11On splineB Set.univ :=
  isC11On_of_global_hasDerivAt_lip hasDerivAt_splineB lipschitzWith_splineB'

private theorem isC11On_sqrt_splineB : IsC11On (fun s : ℝ ↦ Real.sqrt (splineB s)) Set.univ :=
  isC11On_splineB.sqrt isOpen_univ fun s _ ↦ by linarith [splineB_ge_half s]

private theorem isC11On_splineOmega : IsC11On splineOmega Set.univ :=
  isC11On_sqrt_splineB.inv isOpen_univ fun s _ ↦
    ne_of_gt (Real.sqrt_pos.mpr (by linarith [splineB_ge_half s]))

private theorem hasDerivAt_sqrt_splineB (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.sqrt (splineB r))
      (splineB' s / (2 * Real.sqrt (splineB s))) s := by
  have hpos : splineB s ≠ 0 := by linarith [splineB_ge_half s]
  refine ((hasDerivAt_splineB s).sqrt hpos).congr_deriv ?_
  ring

private theorem isC11SubRiemannian_hamSplineMetric :
    IsC11SubRiemannian 𝓘(ℝ, ℝ × ℝ) 2 (fun _ ↦ ⊤) hamSplineMetric ∧
    (∀ i : Fin 2, IsC11VectorFieldOn 𝓘(ℝ, ℝ × ℝ) (hamSplineFrame i) Set.univ) ∧
    (∀ (p : ℝ × ℝ) (i j : Fin 2) (hi : hamSplineFrame i p ∈ ⊤)
      (hj : hamSplineFrame j p ∈ ⊤),
      hamSplineMetric p ⟨hamSplineFrame i p, hi⟩ ⟨hamSplineFrame j p, hj⟩ =
        if i = j then 1 else 0) := by
  have hsqrt_snd : IsC11On (fun p : ℝ × ℝ ↦ Real.sqrt (splineB p.2)) Set.univ :=
    isC11On_sqrt_splineB.comp_clm isOpen_univ isOpen_univ (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun _ _ ↦ Set.mem_univ _)
  have hX_c11 : ∀ i : Fin 2, IsC11On (hamSplineFrame i) Set.univ := fun i ↦ by
    fin_cases i
    · exact isC11On_prodMk isOpen_univ hsqrt_snd (isC11On_const (0 : ℝ) Set.univ)
    · exact isC11On_const ((0 : ℝ), (1 : ℝ)) Set.univ
  have h_orth : ∀ (p : ℝ × ℝ) (i j : Fin 2) (hi : hamSplineFrame i p ∈ ⊤)
      (hj : hamSplineFrame j p ∈ ⊤),
      hamSplineMetric p ⟨hamSplineFrame i p, hi⟩ ⟨hamSplineFrame j p, hj⟩ =
        if i = j then 1 else 0 := fun p i j hi hj ↦ by
    have hb_pos : 0 < splineB p.2 := by linarith [splineB_ge_half p.2]
    fin_cases i <;> fin_cases j
    · change (Real.sqrt (splineB p.2) * Real.sqrt (splineB p.2)) / splineB p.2 + 0 * 0 = 1
      rw [mul_zero, add_zero, Real.mul_self_sqrt hb_pos.le, div_self hb_pos.ne']
    · change (Real.sqrt (splineB p.2) * 0) / splineB p.2 + 0 * 1 = 0; ring
    · change (0 * Real.sqrt (splineB p.2)) / splineB p.2 + 1 * 0 = 0; ring
    · change (0 * 0) / splineB p.2 + 1 * 1 = 1; ring
  have hsr : IsC11SubRiemannian 𝓘(ℝ, ℝ × ℝ) 2 (fun _ ↦ ⊤) hamSplineMetric := by
    refine isC11SubRiemannian_planar_of_frame hamSplineFrame hamSplineMetric
      ?_ ?_ hX_c11 ?_ ?_ h_orth
    · intro p u v; dsimp only [hamSplineMetric, LinearMap.coe_mk, AddHom.coe_mk]; ring
    · intro p v hv
      have hb_pos : 0 < splineB p.2 := by linarith [splineB_ge_half p.2]
      change 0 < (v.1.1 * v.1.1) / splineB p.2 + v.1.2 * v.1.2
      have hne : v.1.1 ≠ 0 ∨ v.1.2 ≠ 0 := by
        by_contra hnot; push Not at hnot
        apply hv; apply Subtype.ext; apply Prod.ext <;> [exact hnot.1; exact hnot.2]
      rcases hne with h1 | h2
      · exact add_pos_of_pos_of_nonneg (div_pos (mul_self_pos.mpr h1) hb_pos) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (div_nonneg (mul_self_nonneg _) hb_pos.le)
          (mul_self_pos.mpr h2)
    · intro p
      have hs_pos : 0 < Real.sqrt (splineB p.2) :=
        Real.sqrt_pos.mpr (by linarith [splineB_ge_half p.2])
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      rw [Fin.sum_univ_two] at hc
      have h1 : c 0 = 0 := by
        have hp1 := congrArg Prod.fst hc
        change c 0 * Real.sqrt (splineB p.2) + c 1 * 0 = 0 at hp1
        rw [mul_zero, add_zero] at hp1
        exact (mul_eq_zero.mp hp1).resolve_right hs_pos.ne'
      have h2 : c 1 = 0 := by
        have hp2 := congrArg Prod.snd hc
        change c 0 * 0 + c 1 * 1 = 0 at hp2
        linarith
      fin_cases i <;> assumption
    · intro p
      have hs_pos : 0 < Real.sqrt (splineB p.2) :=
        Real.sqrt_pos.mpr (by linarith [splineB_ge_half p.2])
      rw [eq_top_iff]; rintro v _; rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![v.1 / Real.sqrt (splineB p.2), v.2], ?_⟩
      rw [Fin.sum_univ_two]
      apply Prod.ext
      · change (v.1 / Real.sqrt (splineB p.2)) * Real.sqrt (splineB p.2) + v.2 * 0 = v.1
        rw [mul_zero, add_zero, div_mul_cancel₀ _ hs_pos.ne']
      · change (v.1 / Real.sqrt (splineB p.2)) * 0 + v.2 * 1 = v.2; ring
  exact ⟨hsr, fun i ↦ isC11VectorFieldOn_planar_of_isC11On (hX_c11 i), h_orth⟩

/-- Explicit second coordinate `q₂(y, t)` of the normal Hamiltonian trajectory for `hamSplineFrame`
starting from `((0, y), ω(y) dx₁)`. -/
def q₂Exact (y t : ℝ) : ℝ :=
  if 0 ≤ y then y * Real.cos (splineOmega y * t) else y * Real.cosh (splineOmega y * t)

/-- Explicit second momentum coordinate `λ₂(y, t)` of the normal Hamiltonian extremal for
`hamSplineFrame` starting from `((0, y), ω(y) dx₁)`. -/
def lam₂Exact (y t : ℝ) : ℝ :=
  if 0 ≤ y then -y * splineOmega y * Real.sin (splineOmega y * t)
  else y * splineOmega y * Real.sinh (splineOmega y * t)

/-- Explicit first coordinate `q₁(y, t) = ∫₀ᵗ ω(y) B(q₂(y, τ)) dτ` of the normal Hamiltonian
trajectory for `hamSplineFrame` starting from `((0, y), ω(y) dx₁)`. -/
def q₁Exact (y t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, splineOmega y * splineB (q₂Exact y τ)

/-- Exact normal Hamiltonian extremal curve `t ↦ ((q₁(y, t), q₂(y, t)), ω(y) dx₁ + λ₂(y, t) dx₂)`
on `T^*(ℝ × ℝ)` for `hamSplineFrame`. -/
def hamExtremal (y t : ℝ) : CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) (q₁Exact y t, q₂Exact y t)
    (splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ +
      lam₂Exact y t • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem splineOmega_pos (y : ℝ) : 0 < splineOmega y :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [splineB_ge_half y]))

private theorem splineOmega_le_two (y : ℝ) : splineOmega y ≤ 2 := by
  have hb : (1 / 2 : ℝ) ≤ splineB y := splineB_ge_half y
  have hsqrt : 1 / 2 ≤ Real.sqrt (splineB y) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  calc splineOmega y = (Real.sqrt (splineB y))⁻¹ := rfl
    _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsqrt
    _ = 2 := by norm_num

private theorem cosh_le_two_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : Real.cosh x ≤ 2 := by
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have h3 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_three (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have h1 : Real.exp x ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (abs_le.mp hx).2
  have h2 : Real.exp (-x) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx).1])
  rw [Real.cosh_eq]
  linarith

private theorem q₂Exact_bounds {y t : ℝ} (hy : y ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8))
    (ht : t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    (0 ≤ y → q₂Exact y t ∈ Icc (0 : ℝ) (1 / 2)) ∧
    (y < 0 → q₂Exact y t ∈ Icc (-(1 / 2 : ℝ)) 0) := by
  have hω_nonneg : 0 ≤ splineOmega y := (splineOmega_pos y).le
  have hωt_abs : |splineOmega y * t| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hω_nonneg]
    calc splineOmega y * |t| ≤ 2 * (1 / 4) :=
        mul_le_mul (splineOmega_le_two y) (abs_le.mpr ht) (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  constructor
  · intro hy0
    have hcos_nn : 0 ≤ Real.cos (splineOmega y * t) := Real.cos_nonneg_of_mem_Icc
      ⟨(abs_le.mp hωt_abs).1.trans' (by linarith [Real.two_le_pi]),
        (abs_le.mp hωt_abs).2.trans (by linarith [Real.two_le_pi])⟩
    have hcos_le : Real.cos (splineOmega y * t) ≤ 1 := Real.cos_le_one _
    simp only [q₂Exact, hy0, ↓reduceIte]
    exact ⟨mul_nonneg hy0 hcos_nn, by nlinarith [hy.2]⟩
  · intro hy0
    have hcosh_ge : 1 ≤ Real.cosh (splineOmega y * t) := Real.one_le_cosh _
    have hcosh_le : Real.cosh (splineOmega y * t) ≤ 2 := cosh_le_two_of_abs_le_half hωt_abs
    simp only [q₂Exact, not_le.mpr hy0, ↓reduceIte]
    exact ⟨by nlinarith [hy.1], by nlinarith [hy.1]⟩

private theorem hasDerivAt_q₂Exact_lam₂Exact {y t : ℝ}
    (hy : y ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8)) (ht : t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    HasDerivAt (fun τ ↦ (q₂Exact y τ, lam₂Exact y τ))
      (lam₂Exact y t, -(1 / 2 : ℝ) * splineOmega y ^ 2 * splineB' (q₂Exact y t)) t := by
  by_cases hy0 : 0 ≤ y
  · have hq : q₂Exact y = fun τ ↦ y * Real.cos (splineOmega y * τ) := by
      funext τ; simp [q₂Exact, hy0]
    have hl : lam₂Exact y = fun τ ↦ -y * splineOmega y * Real.sin (splineOmega y * τ) := by
      funext τ; simp [lam₂Exact, hy0]
    have hqd : HasDerivAt (q₂Exact y) (lam₂Exact y t) t := by
      rw [hq, hl]
      have harg : HasDerivAt (fun τ ↦ splineOmega y * τ) (splineOmega y) t := by
        simpa using (hasDerivAt_id t).const_mul (splineOmega y)
      refine ((harg.cos).const_mul y).congr_deriv ?_; ring
    have hld : HasDerivAt (lam₂Exact y) (-(splineOmega y ^ 2) * q₂Exact y t) t := by
      rw [hl, hq]
      have harg : HasDerivAt (fun τ ↦ splineOmega y * τ) (splineOmega y) t := by
        simpa using (hasDerivAt_id t).const_mul (splineOmega y)
      refine ((harg.sin).const_mul (-y * splineOmega y)).congr_deriv ?_; ring
    have hmem := (q₂Exact_bounds hy ht).1 hy0
    have hB' : splineB' (q₂Exact y t) = 2 * q₂Exact y t := splineB'_eq_of_nonneg hmem.1
    refine hqd.prodMk (hld.congr_deriv ?_); rw [hB']; ring
  · have hy_neg : y < 0 := not_le.mp hy0
    have hq : q₂Exact y = fun τ ↦ y * Real.cosh (splineOmega y * τ) := by
      funext τ; simp [q₂Exact, hy0]
    have hl : lam₂Exact y = fun τ ↦ y * splineOmega y * Real.sinh (splineOmega y * τ) := by
      funext τ; simp [lam₂Exact, hy0]
    have hqd : HasDerivAt (q₂Exact y) (lam₂Exact y t) t := by
      rw [hq, hl]
      have harg : HasDerivAt (fun τ ↦ splineOmega y * τ) (splineOmega y) t := by
        simpa using (hasDerivAt_id t).const_mul (splineOmega y)
      refine (((Real.hasDerivAt_cosh _).comp t harg).const_mul y).congr_deriv ?_; ring
    have hld : HasDerivAt (lam₂Exact y) (splineOmega y ^ 2 * q₂Exact y t) t := by
      rw [hl, hq]
      have harg : HasDerivAt (fun τ ↦ splineOmega y * τ) (splineOmega y) t := by
        simpa using (hasDerivAt_id t).const_mul (splineOmega y)
      refine (((Real.hasDerivAt_sinh _).comp t harg).const_mul (y * splineOmega y)).congr_deriv ?_
      ring
    have hmem := (q₂Exact_bounds hy ht).2 hy_neg
    have hB' : splineB' (q₂Exact y t) = -(2 * q₂Exact y t) :=
      splineB'_eq_of_Icc_nonpos hmem.1 hmem.2
    refine hqd.prodMk (hld.congr_deriv ?_); rw [hB']; ring

private theorem fderiv_hamSplineFrame_zero (p w : ℝ × ℝ) :
    fderiv ℝ (hamSplineFrame 0) p w =
      (w.2 * (splineB' p.2 / (2 * Real.sqrt (splineB p.2))), 0) := by
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.sqrt (splineB z.2))
      ((splineB' p.2 / (2 * Real.sqrt (splineB p.2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((hasDerivAt_sqrt_splineB p.2).hasFDerivAt.comp p hasFDerivAt_snd).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [smul_apply, smul_eq_mul, mul_comm]
  have hf : HasFDerivAt (hamSplineFrame 0)
      (((splineB' p.2 / (2 * Real.sqrt (splineB p.2))) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
      p := hsnd.prodMk (hasFDerivAt_const (0 : ℝ) p)
  rw [hf.fderiv]
  apply Prod.ext
  · simp [smul_apply, smul_eq_mul, mul_comm]
  · simp

private theorem hamExtremal_isNormal {r : ℝ} (hr0 : 0 < r) (hr4 : r ≤ 1 / 4)
    {y : ℝ} (hy : y ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8)) :
    IsNormalExtremalOn 𝓘(ℝ, ℝ × ℝ) hamSplineFrame (hamExtremal y) (-r) r ∧
    hamExtremal y 0 = TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) ((0 : ℝ), y)
      (splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  have hcont_q2 : Continuous (q₂Exact y) := by
    by_cases hy0 : 0 ≤ y
    · have heq : q₂Exact y = fun τ ↦ y * Real.cos (splineOmega y * τ) := by
        funext τ; simp [q₂Exact, hy0]
      rw [heq]; fun_prop
    · have heq : q₂Exact y = fun τ ↦ y * Real.cosh (splineOmega y * τ) := by
        funext τ; simp [q₂Exact, hy0]
      rw [heq]; fun_prop
  have hcont_int : Continuous (fun τ ↦ splineOmega y * splineB (q₂Exact y τ)) :=
    continuous_const.mul
      ((continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_splineB s).continuousAt).comp hcont_q2)
  have hq1_d : ∀ t : ℝ, HasDerivAt (q₁Exact y) (splineOmega y * splineB (q₂Exact y t)) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hcont_int.intervalIntegrable 0 t)
      (hcont_int.stronglyMeasurableAtFilter _ _) hcont_int.continuousAt
  refine ⟨?_, ?_⟩
  · rw [isNormalExtremalOn_iff]
    refine ⟨by linarith, fun e he c d hcd hsub _ t ht ↦ ?_⟩
    obtain rfl : e = OpenPartialHomeomorph.refl (ℝ × ℝ) := by simpa using he
    have ht_r : t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) :=
      Icc_subset_Icc (by linarith) (by linarith) (hsub ht)
    have hq2l2 := hasDerivAt_q₂Exact_lam₂Exact hy ht_r
    have hq2_d : HasDerivAt (q₂Exact y) (lam₂Exact y t) t := hq2l2.fst
    have hl2_d : HasDerivAt (lam₂Exact y)
        (-(1 / 2 : ℝ) * splineOmega y ^ 2 * splineB' (q₂Exact y t)) t := hq2l2.snd
    have hx_eq : (cotangentChartCurve 𝓘(ℝ, ℝ × ℝ) (OpenPartialHomeomorph.refl (ℝ × ℝ))
        (hamExtremal y)).1 = fun τ ↦ (q₁Exact y τ, q₂Exact y τ) := by
      funext τ; rw [cotangentChartCurve_fst]; rfl
    have hp_eq : (cotangentChartCurve 𝓘(ℝ, ℝ × ℝ) (OpenPartialHomeomorph.refl (ℝ × ℝ))
        (hamExtremal y)).2 = fun τ ↦
          splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ +
            lam₂Exact y τ • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      funext τ; apply ContinuousLinearMap.ext; intro v
      rw [cotangentChartCurve_snd]
      change (hamExtremal y τ).2 (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) id _ v) = _
      rw [mfderiv_id]; rfl
    have hcp : ∀ i : Fin 2,
        chartPullbackVF 𝓘(ℝ, ℝ × ℝ) (OpenPartialHomeomorph.refl (ℝ × ℝ)) (hamSplineFrame i) =
          hamSplineFrame i := fun i ↦ funext fun z ↦ chartPullbackVF_refl (hamSplineFrame i) z
    have hx_deriv : HasDerivAt (fun τ ↦ (q₁Exact y τ, q₂Exact y τ))
        (splineOmega y * splineB (q₂Exact y t), lam₂Exact y t) t :=
      (hq1_d t).prodMk hq2_d
    have hp_deriv : HasDerivAt
        (fun τ ↦ splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ +
          lam₂Exact y τ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((-(1 / 2 : ℝ) * splineOmega y ^ 2 * splineB' (q₂Exact y t)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) t := by
      have hc := hasDerivAt_const t (splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ)
      exact (hc.add (hl2_d.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).congr_deriv (zero_add _)
    have hb_pos : 0 < splineB (q₂Exact y t) := by linarith [splineB_ge_half (q₂Exact y t)]
    have hdiff_X0 : DifferentiableAt ℝ (hamSplineFrame 0) (q₁Exact y t, q₂Exact y t) := by
      have hsnd : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ Real.sqrt (splineB z.2))
          (q₁Exact y t, q₂Exact y t) :=
        DifferentiableAt.comp (g := fun r : ℝ ↦ Real.sqrt (splineB r)) (f := Prod.snd)
          (q₁Exact y t, q₂Exact y t)
          (hasDerivAt_sqrt_splineB (q₂Exact y t)).differentiableAt differentiableAt_snd
      exact hsnd.prodMk (differentiableAt_const (0 : ℝ))
    have hdiff_X : ∀ i : Fin 2,
        DifferentiableAt ℝ (hamSplineFrame i) (q₁Exact y t, q₂Exact y t) := fun i ↦ by
      fin_cases i
      · exact hdiff_X0
      · exact differentiableAt_const ((0 : ℝ), (1 : ℝ))
    refine ⟨by rw [hx_eq]; exact hx_deriv.differentiableAt,
      by rw [hp_eq]; exact hp_deriv.differentiableAt,
      fun i ↦ by dsimp only; rw [hcp i, hx_eq]; exact hdiff_X i, ?_, ?_⟩
    · rw [hx_eq, hx_deriv.deriv, hp_eq, Fin.sum_univ_two]
      dsimp only
      rw [hcp 0, hcp 1]
      apply Prod.ext
      · dsimp only [hamSplineFrame]
        change splineOmega y * splineB (q₂Exact y t) =
          (splineOmega y * Real.sqrt (splineB (q₂Exact y t)) + lam₂Exact y t * 0) *
            Real.sqrt (splineB (q₂Exact y t)) +
          (splineOmega y * 0 + lam₂Exact y t * 1) * 0
        linear_combination -splineOmega y * Real.mul_self_sqrt hb_pos.le
      · simp [hamSplineFrame]
    · intro w
      rw [hp_eq, hx_eq, hp_deriv.deriv, Fin.sum_univ_two]
      dsimp only
      rw [hcp 0, hcp 1]
      have hf1 : fderiv ℝ (hamSplineFrame 1) (q₁Exact y t, q₂Exact y t) = 0 :=
        (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) _).fderiv
      rw [hf1, zero_apply, map_zero, mul_zero, add_zero, fderiv_hamSplineFrame_zero]
      dsimp only [hamSplineFrame]
      change -(1 / 2 : ℝ) * splineOmega y ^ 2 * splineB' (q₂Exact y t) * w.2 =
        -((splineOmega y * Real.sqrt (splineB (q₂Exact y t)) + lam₂Exact y t * 0) *
          (splineOmega y *
            (w.2 * (splineB' (q₂Exact y t) / (2 * Real.sqrt (splineB (q₂Exact y t))))) +
            lam₂Exact y t * 0))
      have hsqrt_ne : Real.sqrt (splineB (q₂Exact y t)) ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
      field_simp [hsqrt_ne]
      ring
  · have hq10 : q₁Exact y 0 = 0 := by simp [q₁Exact]
    have hq20 : q₂Exact y 0 = y := by by_cases hy0 : 0 ≤ y <;> simp [q₂Exact, hy0]
    have hl0 : lam₂Exact y 0 = 0 := by by_cases hy0 : 0 ≤ y <;> simp [lam₂Exact, hy0]
    simp only [hamExtremal, hl0, zero_smul, add_zero]
    exact (show ∀ p : ℝ × ℝ, p = ((0 : ℝ), y) →
      (TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) p (splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ) :
        CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) ((0 : ℝ), y)
        (splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ) from
      fun _ hp ↦ by subst hp; rfl) _ (Prod.ext hq10 hq20)

private theorem ode_uniqueness_hamSpline {r : ℝ} (hr0 : 0 < r) (hr4 : r ≤ 1 / 4)
    {y : ℝ} (hy : y ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8))
    {γ : ℝ → CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
    (hExt : IsNormalExtremalOn 𝓘(ℝ, ℝ × ℝ) hamSplineFrame γ (-r) r)
    (hγ0 : γ 0 = TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) ((0 : ℝ), y)
      (splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ)) :
    ∀ t ∈ Icc (-r) r, (γ t).proj.2 = q₂Exact y t := by
  rw [isNormalExtremalOn_iff] at hExt
  have hnorm := hExt.2 (OpenPartialHomeomorph.refl (ℝ × ℝ))
    (chart_mem_atlas (ℝ × ℝ) (0, 0)) (-r) r (by linarith) Subset.rfl (fun _ _ ↦ trivial)
  have hx_eq : (cotangentChartCurve 𝓘(ℝ, ℝ × ℝ) (OpenPartialHomeomorph.refl (ℝ × ℝ)) γ).1 =
      fun t ↦ (γ t).proj := funext fun t ↦ cotangentChartCurve_fst _ _ _ t
  have hp_eq : (cotangentChartCurve 𝓘(ℝ, ℝ × ℝ) (OpenPartialHomeomorph.refl (ℝ × ℝ)) γ).2 =
      fun t ↦ (γ t).2 := by
    funext t; apply ContinuousLinearMap.ext; intro v
    rw [cotangentChartCurve_snd]
    change (γ t).2 (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) id _ v) = _; rw [mfderiv_id]; rfl
  let p : ℝ → (ℝ × ℝ) →L[ℝ] ℝ :=
    (cotangentChartCurve 𝓘(ℝ, ℝ × ℝ) (OpenPartialHomeomorph.refl (ℝ × ℝ)) γ).2
  have hp_val : ∀ τ, p τ = (γ τ).2 := fun τ ↦ congrFun hp_eq τ
  have hcp : ∀ i : Fin 2,
      chartPullbackVF 𝓘(ℝ, ℝ × ℝ) (OpenPartialHomeomorph.refl (ℝ × ℝ)) (hamSplineFrame i) =
        hamSplineFrame i := fun i ↦ funext fun z ↦ chartPullbackVF_refl (hamSplineFrame i) z
  have hlam1_const : ∀ t ∈ Icc (-r) r, p t ((1 : ℝ), (0 : ℝ)) = splineOmega y := by
    have hdiff_l1 : ∀ t ∈ Icc (-r) r,
        DifferentiableAt ℝ (fun τ ↦ p τ ((1 : ℝ), (0 : ℝ))) t := fun t ht ↦ by
      have hp_t : DifferentiableAt ℝ p t := (hnorm t ht).2.1
      exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiableAt).comp t hp_t
    have hderiv_l1 : ∀ t ∈ Icc (-r) r,
        deriv (fun τ ↦ p τ ((1 : ℝ), (0 : ℝ))) t = 0 := fun t ht ↦ by
      have hp_t : DifferentiableAt ℝ p t := (hnorm t ht).2.1
      have hd1 : HasDerivAt (fun τ ↦ p τ ((1 : ℝ), (0 : ℝ)))
          ((deriv p t) ((1 : ℝ), (0 : ℝ))) t :=
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
          hp_t.hasDerivAt)
      rw [hd1.deriv]
      have hdp := (hnorm t ht).2.2.2.2 ((1 : ℝ), (0 : ℝ))
      rw [hx_eq, Fin.sum_univ_two] at hdp
      dsimp only at hdp
      rw [hcp 0, hcp 1] at hdp
      have hf1 : fderiv ℝ (hamSplineFrame 1) (γ t).proj = 0 :=
        (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) _).fderiv
      rw [hdp, hf1, zero_apply, map_zero, mul_zero, add_zero, fderiv_hamSplineFrame_zero]
      change -(p t (hamSplineFrame 0 (γ t).proj) *
        p t ((0 : ℝ) * (splineB' (γ t).proj.2 / (2 * Real.sqrt (splineB (γ t).proj.2))), 0)) = 0
      rw [zero_mul]
      change -(p t (hamSplineFrame 0 (γ t).proj) * p t 0) = 0
      rw [map_zero, mul_zero, neg_zero]
    intro t ht
    have h0_mem : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr0.le⟩
    have hta := eq_const_of_deriv_eq_zero_Icc (by linarith) hdiff_l1 hderiv_l1 t ht
    have h0a := eq_const_of_deriv_eq_zero_Icc (by linarith) hdiff_l1 hderiv_l1 0 h0_mem
    rw [hta, ← h0a, hp_val 0, hγ0]
    change (splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) = splineOmega y
    simp
  let om := splineOmega y
  let v : ℝ × ℝ → ℝ × ℝ := fun u ↦ (u.2, -(1 / 2 : ℝ) * om ^ 2 * splineB' u.1)
  let K : ℝ≥0 := ⟨max 1 (5 * om ^ 2), by positivity⟩
  have hv_lip : LipschitzWith K v := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
    have h1 : |a.2 - b.2| ≤ max 1 (5 * om ^ 2) * max |a.1 - b.1| |a.2 - b.2| :=
      (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    have h2 : |-(1 / 2 : ℝ) * om ^ 2 * splineB' a.1 - -(1 / 2 : ℝ) * om ^ 2 * splineB' b.1| ≤
        max 1 (5 * om ^ 2) * max |a.1 - b.1| |a.2 - b.2| := by
      rw [show -(1 / 2 : ℝ) * om ^ 2 * splineB' a.1 - -(1 / 2 : ℝ) * om ^ 2 * splineB' b.1 =
          (-((1 / 2 : ℝ) * om ^ 2)) * (splineB' a.1 - splineB' b.1) by ring, abs_mul,
        abs_neg, abs_of_nonneg (by positivity)]
      have hB := lipschitzWith_splineB'.dist_le_mul a.1 b.1
      rw [Real.dist_eq, Real.dist_eq] at hB
      push_cast at hB
      calc (1 / 2 : ℝ) * om ^ 2 * |splineB' a.1 - splineB' b.1|
          ≤ (1 / 2 : ℝ) * om ^ 2 * (10 * |a.1 - b.1|) := by gcongr
        _ = (5 * om ^ 2) * |a.1 - b.1| := by ring
        _ ≤ max 1 (5 * om ^ 2) * max |a.1 - b.1| |a.2 - b.2| :=
          mul_le_mul (le_max_right _ _) (le_max_left _ _) (abs_nonneg _) (by positivity)
    exact max_le h1 h2
  let z : ℝ → ℝ × ℝ := fun t ↦ ((γ t).proj.2, p t ((0 : ℝ), (1 : ℝ)))
  let zE : ℝ → ℝ × ℝ := fun t ↦ (q₂Exact y t, lam₂Exact y t)
  have hz_deriv : ∀ t ∈ Icc (-r) r, HasDerivAt z (v (z t)) t := fun t ht ↦ by
    have hq_t := (hnorm t ht).1
    have hp_t : DifferentiableAt ℝ p t := (hnorm t ht).2.1
    rw [hx_eq] at hq_t
    have hd_q2 : HasDerivAt (fun τ ↦ (γ τ).proj.2) (deriv (fun τ ↦ (γ τ).proj.2) t) t :=
      (differentiableAt_snd.comp t hq_t).hasDerivAt
    have hq_val : deriv (fun τ ↦ (γ τ).proj.2) t = p t ((0 : ℝ), (1 : ℝ)) := by
      have hd' : HasDerivAt (fun τ ↦ (γ τ).proj.2) (deriv (fun τ ↦ (γ τ).proj) t).2 t :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hq_t.hasDerivAt)
      rw [hd'.deriv]
      have hdx := (hnorm t ht).2.2.2.1
      rw [hx_eq, Fin.sum_univ_two] at hdx
      dsimp only at hdx
      rw [hcp 0, hcp 1] at hdx
      rw [hdx]
      dsimp only [hamSplineFrame]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, mul_one]; rfl
    have hd_l2 : HasDerivAt (fun τ ↦ p τ ((0 : ℝ), (1 : ℝ)))
        (deriv p t ((0 : ℝ), (1 : ℝ))) t :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t
        hp_t.hasDerivAt)
    have hl_val : deriv p t ((0 : ℝ), (1 : ℝ)) =
        -(1 / 2 : ℝ) * om ^ 2 * splineB' (γ t).proj.2 := by
      have hdp := (hnorm t ht).2.2.2.2 ((0 : ℝ), (1 : ℝ))
      rw [hx_eq, Fin.sum_univ_two] at hdp
      dsimp only at hdp
      rw [hcp 0, hcp 1] at hdp
      have hf1 : fderiv ℝ (hamSplineFrame 1) (γ t).proj = 0 :=
        (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) _).fderiv
      rw [hdp, hf1, zero_apply, map_zero, mul_zero, add_zero, fderiv_hamSplineFrame_zero]
      dsimp only [hamSplineFrame]
      rw [one_mul]
      have hX0 : p t (Real.sqrt (splineB (γ t).proj.2), (0 : ℝ)) =
          Real.sqrt (splineB (γ t).proj.2) * p t ((1 : ℝ), (0 : ℝ)) := by
        have hv_eq : (Real.sqrt (splineB (γ t).proj.2), (0 : ℝ)) =
            Real.sqrt (splineB (γ t).proj.2) • ((1 : ℝ), (0 : ℝ)) := by
          apply Prod.ext <;> simp
        rw [hv_eq, (p t).map_smul, smul_eq_mul]
      have hD0 : p t (splineB' (γ t).proj.2 / (2 * Real.sqrt (splineB (γ t).proj.2)), (0 : ℝ)) =
          (splineB' (γ t).proj.2 / (2 * Real.sqrt (splineB (γ t).proj.2))) *
            p t ((1 : ℝ), (0 : ℝ)) := by
        have hv_eq : (splineB' (γ t).proj.2 / (2 * Real.sqrt (splineB (γ t).proj.2)), (0 : ℝ)) =
            (splineB' (γ t).proj.2 / (2 * Real.sqrt (splineB (γ t).proj.2))) •
              ((1 : ℝ), (0 : ℝ)) := by
          apply Prod.ext <;> simp
        rw [hv_eq, (p t).map_smul, smul_eq_mul]
      rw [hX0, hD0, hlam1_const t ht]
      have hsqrt_ne : Real.sqrt (splineB (γ t).proj.2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by linarith [splineB_ge_half (γ t).proj.2])).ne'
      change -(Real.sqrt (splineB (γ t).proj.2) * om *
        (splineB' (γ t).proj.2 / (2 * Real.sqrt (splineB (γ t).proj.2)) * om)) =
        -(1 / 2 : ℝ) * om ^ 2 * splineB' (γ t).proj.2
      field_simp [hsqrt_ne]
    exact (hq_val ▸ hd_q2).prodMk (hl_val ▸ hd_l2)
  have hzE_deriv : ∀ t ∈ Icc (-r) r, HasDerivAt zE (v (zE t)) t := fun t ht ↦
    hasDerivAt_q₂Exact_lam₂Exact hy (Icc_subset_Icc (by linarith) (by linarith) ht)
  have hz0 : z 0 = zE 0 := by
    apply Prod.ext
    · change (γ 0).proj.2 = q₂Exact y 0
      rw [hγ0]; by_cases hy0 : 0 ≤ y <;> simp [q₂Exact, hy0]
    · change p 0 ((0 : ℝ), (1 : ℝ)) = lam₂Exact y 0
      rw [hp_val 0, hγ0]; by_cases hy0 : 0 ≤ y <;> simp [lam₂Exact, hy0]
  have hfwd : ∀ t ∈ Icc 0 r, dist (z t) (zE t) ≤ 0 := by
    have hgr := dist_le_of_trajectories_ODE (a := (0 : ℝ)) (b := r) (δ := 0) (fun _ ↦ hv_lip)
      (fun t ht ↦ (hz_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hz_deriv t ⟨by linarith [ht.1], ht.2.le⟩).hasDerivWithinAt)
      (fun t ht ↦ (hzE_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hzE_deriv t ⟨by linarith [ht.1], ht.2.le⟩).hasDerivWithinAt)
      (by simp [hz0])
    intro t ht
    simpa only [zero_mul] using hgr t ht
  have hrev_lip : LipschitzWith K (fun u ↦ -v u) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [dist_neg_neg]; exact hv_lip.dist_le_mul a b
  have hbwd : ∀ s ∈ Icc 0 r, dist (z (-s)) (zE (-s)) ≤ 0 := by
    have hgr := dist_le_of_trajectories_ODE (a := (0 : ℝ)) (b := r) (δ := 0)
      (f := fun s ↦ z (-s)) (g := fun s ↦ zE (-s)) (fun _ ↦ hrev_lip)
      (fun s hs ↦ (((hz_deriv (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).scomp s
        (hasDerivAt_neg s)).congr_deriv (neg_one_smul ℝ _)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (((hz_deriv (-s) ⟨by linarith [hs.2.le], by linarith [hs.1]⟩).scomp s
        (hasDerivAt_neg s)).congr_deriv (neg_one_smul ℝ _)).hasDerivWithinAt)
      (fun s hs ↦ (((hzE_deriv (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).scomp s
        (hasDerivAt_neg s)).congr_deriv (neg_one_smul ℝ _)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (((hzE_deriv (-s) ⟨by linarith [hs.2.le], by linarith [hs.1]⟩).scomp s
        (hasDerivAt_neg s)).congr_deriv (neg_one_smul ℝ _)).hasDerivWithinAt)
      (by simp [hz0])
    intro s hs
    simpa only [zero_mul] using hgr s hs
  intro t ht
  rcases le_total 0 t with ht0 | ht0
  · exact congrArg Prod.fst (dist_le_zero.mp (hfwd t ⟨ht0, ht.2⟩))
  · have hns : -t ∈ Icc 0 r := ⟨by linarith, by linarith [ht.1]⟩
    have heq := dist_le_zero.mp (hbwd (-t) hns)
    rw [neg_neg] at heq
    exact congrArg Prod.fst heq

/-- **Erratum witness 4 (`QUINQUIES.tex:280-282, 315-319`)**: `(hamSplineFrame, hamSplineMetric)`
is a genuine rank-2 `C^{1,1}` sub-Riemannian structure on `ℝ × ℝ` with `X₀(0, 0) = (1, 0)`,
`X₁(0, 0) = (0, 1)`, and `C^{1,1}` initial covector field `ξ(y) = ω(y) dx₁` satisfying
`H((0, y), ξ(y)) = 1/2`. The normal Hamiltonian extremals `hamExtremal y` exist on `[-r, r]` for
`0 < r ≤ 1/4` and `|y| < 1/8`; every normal extremal family solving this initial value problem
equals `q₂Exact y t` in its second coordinate and fails to be differentiable with respect to `y` at
`y = 0` for every `t ∈ (-r, r) \ {0}`, so the flow map `(t, y) ↦ Q(t, y)` is neither `C^{1,1}` nor
even `C¹` on any neighborhood of `(0, 0)`. -/
theorem counterexample_appendix_ham_flow_not_c1 :
    IsC11SubRiemannian 𝓘(ℝ, ℝ × ℝ) 2 (fun _ ↦ ⊤) hamSplineMetric ∧
    (∀ i : Fin 2, IsC11VectorFieldOn 𝓘(ℝ, ℝ × ℝ) (hamSplineFrame i) Set.univ) ∧
    (∀ (p : ℝ × ℝ) (i j : Fin 2) (hi : hamSplineFrame i p ∈ ⊤)
      (hj : hamSplineFrame j p ∈ ⊤),
      hamSplineMetric p ⟨hamSplineFrame i p, hi⟩ ⟨hamSplineFrame j p, hj⟩ =
        if i = j then 1 else 0) ∧
    hamSplineFrame 0 (0, 0) = (1, 0) ∧
    hamSplineFrame 1 (0, 0) = (0, 1) ∧
    IsC11On splineOmega Set.univ ∧ splineOmega 0 = 1 ∧
    (∀ y : ℝ, srHamiltonian 𝓘(ℝ, ℝ × ℝ) hamSplineFrame
      (TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) ((0 : ℝ), y)
        (splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ)) = 1 / 2) ∧
    (∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
      (∀ y ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8),
        IsNormalExtremalOn 𝓘(ℝ, ℝ × ℝ) hamSplineFrame (hamExtremal y) (-r) r ∧
        hamExtremal y 0 = TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) ((0 : ℝ), y)
          (splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ)) ∧
      (∀ γ : ℝ → ℝ → CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
        (∀ y ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8),
          IsNormalExtremalOn 𝓘(ℝ, ℝ × ℝ) hamSplineFrame (γ y) (-r) r ∧
          γ y 0 = TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) ((0 : ℝ), y)
            (splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ)) →
        (∀ t ∈ Ioo (-r) r, t ≠ 0 →
          ¬ DifferentiableAt ℝ (fun y : ℝ ↦ (γ y t).proj.2) 0) ∧
        (∀ δ : ℝ, 0 < δ →
          ¬ DifferentiableOn ℝ (fun u : ℝ × ℝ ↦ (γ u.2 u.1).proj)
            (Ioo (-r) r ×ˢ Ioo (-δ) δ)))) := by
  rcases isC11SubRiemannian_hamSplineMetric with ⟨hsr, hXc11, horth⟩
  have hX0 : hamSplineFrame 0 (0, 0) = (1, 0) := by
    apply Prod.ext <;> simp [hamSplineFrame, splineB_eq_of_nonneg le_rfl]
  have hX1 : hamSplineFrame 1 (0, 0) = (0, 1) := rfl
  have hω0 : splineOmega 0 = 1 := by
    simp [splineOmega, splineB_eq_of_nonneg le_rfl]
  have hHam : ∀ y : ℝ, srHamiltonian 𝓘(ℝ, ℝ × ℝ) hamSplineFrame
      (TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) ((0 : ℝ), y)
        (splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ)) = 1 / 2 := fun y ↦ by
    have hb_pos : 0 < splineB y := by linarith [splineB_ge_half y]
    let lam : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0 : ℝ), y) →L[ℝ] ℝ :=
      splineOmega y • ContinuousLinearMap.fst ℝ ℝ ℝ
    change srHamiltonian 𝓘(ℝ, ℝ × ℝ) hamSplineFrame
      (TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) ((0 : ℝ), y) lam) = 1 / 2
    rw [srHamiltonian_apply, Fin.sum_univ_two]
    dsimp only [hamSplineFrame]
    change (1 / 2 : ℝ) * ((splineOmega y * Real.sqrt (splineB y)) ^ 2 +
      (splineOmega y * 0) ^ 2) = 1 / 2
    rw [mul_zero, zero_pow two_ne_zero, add_zero, splineOmega,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hb_pos).ne', one_pow, mul_one]
  refine ⟨hsr, hXc11, horth, hX0, hX1, isC11On_splineOmega, hω0, hHam, fun r hr0 hr4 ↦ ?_⟩
  refine ⟨fun y hy ↦ hamExtremal_isNormal hr0 hr4 hy, fun γ hγ ↦ ?_⟩
  have hq2_eq : ∀ y ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8), ∀ t ∈ Icc (-r) r,
      (γ y t).proj.2 = q₂Exact y t := fun y hy ↦
    ode_uniqueness_hamSpline hr0 hr4 hy (hγ y hy).1 (hγ y hy).2
  have hnd : ∀ t ∈ Ioo (-r) r, t ≠ 0 →
      ¬ DifferentiableAt ℝ (fun y : ℝ ↦ (γ y t).proj.2) 0 := by
    intro t ht ht0 hdiff
    have ht_cc : t ∈ Icc (-r) r := Ioo_subset_Icc_self ht
    have h0_mem : (0 : ℝ) ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8) := ⟨by norm_num, by norm_num⟩
    have hγ0_val : (γ 0 t).proj.2 = 0 := by
      rw [hq2_eq 0 h0_mem t ht_cc]
      simp [q₂Exact]
    have hω_cont : Continuous splineOmega :=
      continuousOn_univ.mp (isC11On_iff.mp isC11On_splineOmega).1.continuousOn
    have hright : Tendsto (fun y : ℝ ↦ y⁻¹ • ((γ y t).proj.2 - (γ 0 t).proj.2))
        (𝓝[>] 0) (𝓝 (Real.cos t)) := by
      have htend : Tendsto (fun y : ℝ ↦ Real.cos (splineOmega y * t))
          (𝓝[>] 0) (𝓝 (Real.cos t)) := by
        have hcont : Continuous (fun y : ℝ ↦ Real.cos (splineOmega y * t)) :=
          Real.continuous_cos.comp (hω_cont.mul continuous_const)
        simpa only [hω0, one_mul] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      refine htend.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with y hy
      have hy_mem : y ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8) := ⟨by linarith [hy.1], hy.2⟩
      rw [hq2_eq y hy_mem t ht_cc, hγ0_val, sub_zero]
      simp only [q₂Exact, hy.1.le, ↓reduceIte, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hy.1.ne', one_mul]
    have hleft : Tendsto (fun y : ℝ ↦ y⁻¹ • ((γ y t).proj.2 - (γ 0 t).proj.2))
        (𝓝[<] 0) (𝓝 (Real.cosh t)) := by
      have htend : Tendsto (fun y : ℝ ↦ Real.cosh (splineOmega y * t))
          (𝓝[<] 0) (𝓝 (Real.cosh t)) := by
        have hcont : Continuous (fun y : ℝ ↦ Real.cosh (splineOmega y * t)) :=
          Real.continuous_cosh.comp (hω_cont.mul continuous_const)
        simpa only [hω0, one_mul] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      refine htend.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : -(1 / 8 : ℝ) < 0)] with y hy
      have hy_mem : y ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8) := ⟨hy.1, by linarith [hy.2]⟩
      rw [hq2_eq y hy_mem t ht_cc, hγ0_val, sub_zero]
      simp only [q₂Exact, not_le.mpr hy.2, ↓reduceIte, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hy.2.ne, one_mul]
    have htr : Tendsto (fun y : ℝ ↦ y⁻¹ • ((γ y t).proj.2 - (γ 0 t).proj.2))
        (𝓝[>] 0) (𝓝 (deriv (fun y : ℝ ↦ (γ y t).proj.2) 0)) := by
      simpa only [zero_add] using hdiff.hasDerivAt.tendsto_slope_zero_right
    have htl : Tendsto (fun y : ℝ ↦ y⁻¹ • ((γ y t).proj.2 - (γ 0 t).proj.2))
        (𝓝[<] 0) (𝓝 (deriv (fun y : ℝ ↦ (γ y t).proj.2) 0)) := by
      simpa only [zero_add] using hdiff.hasDerivAt.tendsto_slope_zero_left
    have heq_cs : Real.cos t = Real.cosh t :=
      (tendsto_nhds_unique htr hright).symm.trans (tendsto_nhds_unique htl hleft)
    have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
    have hcosh_gt : 1 < Real.cosh t := by
      have hexp_ne : Real.exp t ≠ 1 := by simpa using Real.exp_injective.ne ht0
      have hpos : 0 < Real.exp (-t) * (Real.exp t - 1) ^ 2 :=
        mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_ne))
      have h_id : 2 * (Real.cosh t - 1) = Real.exp (-t) * (Real.exp t - 1) ^ 2 := by
        rw [Real.cosh_eq, Real.exp_neg]
        have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
        field_simp [he]; ring
      linarith
    linarith
  refine ⟨hnd, fun δ hδ hdiffOn ↦ ?_⟩
  have ht_mem : r / 2 ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have hopen : IsOpen (Ioo (-r) r ×ˢ Ioo (-δ) δ) := isOpen_Ioo.prod isOpen_Ioo
  have hpt : (r / 2, (0 : ℝ)) ∈ Ioo (-r) r ×ˢ Ioo (-δ) δ := ⟨ht_mem, ⟨by linarith, hδ⟩⟩
  have hdiffAt : DifferentiableAt ℝ (fun u : ℝ × ℝ ↦ (γ u.2 u.1).proj) (r / 2, 0) :=
    (hdiffOn (r / 2, 0) hpt).differentiableAt (hopen.mem_nhds hpt)
  have hy_diff : DifferentiableAt ℝ (fun y : ℝ ↦ (γ y (r / 2)).proj.2) 0 :=
    (hdiffAt.comp (0 : ℝ) ((differentiableAt_const (r / 2)).prodMk differentiableAt_id)).snd
  exact hnd (r / 2) ht_mem (by linarith) hy_diff

end HamiltonianFlowCounterexample

end Papers.arxiv_2505_02790
