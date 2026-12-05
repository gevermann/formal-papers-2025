module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis J. Alias, Josue Melendez, Matias
   Navarro, Didier A. Solis, "Codimension two spacelike submanifolds into null hypersurfaces of
   generalized Robertson-Walker spacetimes", arXiv:2508.13852, https://arxiv.org/abs/2508.13852v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13852.DeSitterNullcones

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Sphere.Connected

/-!
# Full-Dimension Compact Conformal Corollary (`arXiv:2508.13852`, §6.2, Corollary 6.7)

While Proposition 6.6 (`prop:luisA6`), Theorem 6.11 (`thm:luisA7`), and Theorem 6.12 require
`2 ≤ n` (as disproved at `n = 1` in `DeSitterNullconesErrata`), the compiled statement of
Corollary 6.7 (`L1420–1423`) — that a compact connected codimension-two spacelike submanifold
factoring through `Λ_α⁺ ⊂ 𝕊_1^{n+2}` (`Λ_{α,-}⁺` or `Λ_{α,+}⁺` when `0 < α < 1`) is conformally
diffeomorphic to the round sphere `𝕊ⁿ` — holds for every dimension `1 ≤ n`, including `n = 1`.
At `n = 1`, the spherical projection `Ψ : S → 𝕊¹` of Theorem 6.5 (`thm:GCone`) is a finite-degree
covering map of degree `k ≥ 1`; lifting the universal circle parametrization and rescaling the
angle by `k⁻¹` yields a global `C^∞` conformal diffeomorphism `Φ : S ≃ₘ^∞ 𝕊¹` with smooth
positive conformal factor `(k |R(ψ₁)|)⁻¹`.

We also provide `thm_6_5_localDiffeomorph_sphere` as an alias for `thm_6_4_localDiffeomorph_sphere`
matching the compiled environment number (Theorem 6.5, following Definition 6.4).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module RiemannianGeometry Set TauCeti
  TauCeti.Manifold TopologicalSpace
open scoped ContDiff EuclideanSpace InnerProductSpace Manifold TauCeti Topology

namespace Papers.arxiv_2508_13852

/-- Compiled-numbering alias for `thm_6_4_localDiffeomorph_sphere` (`\label{thm:GCone}`, Theorem
6.5 in `arXiv:2508.13852v1`, immediately following Definition 6.4). -/
alias thm_6_5_localDiffeomorph_sphere := thm_6_4_localDiffeomorph_sphere

section CompactConformalAllDim

private def circleBasis0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private def circleBasis1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

private def unitCircleRaw (r t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos (t / r) • circleBasis0 + Real.sin (t / r) • circleBasis1

private lemma unitCircleRaw_apply_zero (r t : ℝ) :
    unitCircleRaw r t 0 = Real.cos (t / r) := by
  simp [unitCircleRaw, circleBasis0, circleBasis1]

private lemma unitCircleRaw_apply_one (r t : ℝ) :
    unitCircleRaw r t 1 = Real.sin (t / r) := by
  simp [unitCircleRaw, circleBasis0, circleBasis1]

private lemma unitCircleRaw_mem_sphere (r t : ℝ) :
    unitCircleRaw r t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖unitCircleRaw r t‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, unitCircleRaw_apply_zero,
      unitCircleRaw_apply_one]
    simp [Real.cos_sq_add_sin_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private def unitCircleMap (r t : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨unitCircleRaw r t, unitCircleRaw_mem_sphere r t⟩

private lemma unitCircleMap_contMDiff (r : ℝ) :
    ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (unitCircleMap r) := by
  have hraw : ContDiff ℝ ∞ (unitCircleRaw r) :=
    ((Real.contDiff_cos.comp (contDiff_id.div_const r)).smul contDiff_const).add
      ((Real.contDiff_sin.comp (contDiff_id.div_const r)).smul contDiff_const)
  exact hraw.contMDiff.codRestrict_sphere (unitCircleRaw_mem_sphere r)

private lemma unitCircleMap_pullback {r : ℝ} (t : ℝ) (v w : TangentSpace 𝓘(ℝ) t) :
    inner ℝ (mfderiv 𝓘(ℝ) (𝓡 1) (unitCircleMap r) t v)
      (mfderiv 𝓘(ℝ) (𝓡 1) (unitCircleMap r) t w) = r⁻¹ ^ 2 * inner ℝ v w := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let vel : E₂ := (-Real.sin (t / r) * r⁻¹) • circleBasis0 +
    (Real.cos (t / r) * r⁻¹) • circleBasis1
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / r) r⁻¹ t := by
    simpa using (hasDerivAt_id t).div_const r
  have hraw_deriv : HasDerivAt (unitCircleRaw r) vel t :=
    (hdiv.cos.smul_const circleBasis0).add (hdiv.sin.smul_const circleBasis1)
  have hc_d : MDifferentiableAt 𝓘(ℝ) (𝓡 1) (unitCircleMap r) t :=
    ((unitCircleMap_contMDiff r) t).mdifferentiableAt (by simp)
  have hcoe_d : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E₂)
      ((↑) : Metric.sphere (0 : E₂) 1 → E₂) (unitCircleMap r t) :=
    (contMDiff_coe_sphere (n := 1) (m := 1) (unitCircleMap r t)).mdifferentiableAt one_ne_zero
  have hmf : ∀ ξ : TangentSpace 𝓘(ℝ) t,
      mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : E₂) 1 → E₂) (unitCircleMap r t)
        (mfderiv 𝓘(ℝ) (𝓡 1) (unitCircleMap r) t ξ) =
      NormedSpace.fromTangentSpace t ξ • vel := fun ξ ↦ by
    have hc := mfderiv_comp_apply t hcoe_d hc_d ξ
    have hcomp : (((↑) : Metric.sphere (0 : E₂) 1 → E₂) ∘ unitCircleMap r) = unitCircleRaw r :=
      rfl
    rw [mvfderiv_apply_eq_mfderiv_apply, ← hc, hcomp, ← mvfderiv_apply_eq_mfderiv_apply,
      TauCeti.mvfderiv_eq_fderiv_apply, hraw_deriv.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply ℝ vel (NormedSpace.fromTangentSpace t ξ)
  rw [TauCeti.inner_tangentSpace_sphere, hmf v, hmf w, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have hvel : inner ℝ vel vel = r⁻¹ ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [vel, circleBasis0, circleBasis1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    have hsc := Real.sin_sq_add_cos_sq (t / r)
    calc ((-Real.sin (t / r) * r⁻¹) * 1 + (Real.cos (t / r) * r⁻¹) * 0) *
            ((-Real.sin (t / r) * r⁻¹) * 1 + (Real.cos (t / r) * r⁻¹) * 0) +
          ((-Real.sin (t / r) * r⁻¹) * 0 + (Real.cos (t / r) * r⁻¹) * 1) *
            ((-Real.sin (t / r) * r⁻¹) * 0 + (Real.cos (t / r) * r⁻¹) * 1)
        = (Real.sin (t / r) ^ 2 + Real.cos (t / r) ^ 2) * r⁻¹ ^ 2 := by ring
      _ = r⁻¹ ^ 2 := by rw [hsc, one_mul]
  have hreal_vw : inner ℝ v w =
      NormedSpace.fromTangentSpace t v * NormedSpace.fromTangentSpace t w :=
    Real.inner_apply (NormedSpace.fromTangentSpace t v) (NormedSpace.fromTangentSpace t w)
  rw [hvel, hreal_vw]
  ring

private lemma unitCircleMap_eq_iff {r : ℝ} (hr : r ≠ 0) (s t : ℝ) :
    unitCircleMap r s = unitCircleMap r t ↔ ∃ m : ℤ, s - t = m * (r * (2 * Real.pi)) := by
  constructor
  · intro h
    have h0 : Real.cos (s / r) = Real.cos (t / r) := by
      have hc := congrArg (fun q : Metric.sphere
        (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (q : EuclideanSpace ℝ (Fin 2)) 0) h
      simpa only [unitCircleMap, unitCircleRaw_apply_zero] using hc
    have h1 : Real.sin (s / r) = Real.sin (t / r) := by
      have hs := congrArg (fun q : Metric.sphere
        (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (q : EuclideanSpace ℝ (Fin 2)) 1) h
      simpa only [unitCircleMap, unitCircleRaw_apply_one] using hs
    have hexp : Complex.exp (((s / r : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((t / r : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, h0, h1]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.add_im] at him
    have him' : s / r = t / r + m * (2 * Real.pi) := by simpa [mul_assoc] using him
    refine ⟨m, ?_⟩
    have hsub : (s - t) / r = m * (2 * Real.pi) := by rw [sub_div, him']; ring
    rw [div_eq_iff hr] at hsub
    linarith
  · rintro ⟨m, hm⟩
    have hdiv : s / r = t / r + m * (2 * Real.pi) := by
      have hs : s = t + m * (r * (2 * Real.pi)) := by linarith
      rw [hs, add_div]
      congr 1
      field_simp [hr]
    apply Subtype.ext
    ext i
    fin_cases i
    · change unitCircleRaw r s 0 = unitCircleRaw r t 0
      rw [unitCircleRaw_apply_zero, unitCircleRaw_apply_zero, hdiv, Real.cos_add_int_mul_two_pi]
    · change unitCircleRaw r s 1 = unitCircleRaw r t 1
      rw [unitCircleRaw_apply_one, unitCircleRaw_apply_one, hdiv, Real.sin_add_int_mul_two_pi]

private lemma unitCircleMap_surjective {r : ℝ} (hr : r ≠ 0) :
    Function.Surjective (unitCircleMap r) := by
  intro q
  let z : ℂ := ⟨(q : EuclideanSpace ℝ (Fin 2)) 0, (q : EuclideanSpace ℝ (Fin 2)) 1⟩
  have hnorm_q : (q : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
      (q : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
    have h := Metric.mem_sphere.mp q.2
    rw [dist_zero_right] at h
    have hsq := congrArg (· ^ 2) h
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa using hsq
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have hsq : (q : EuclideanSpace ℝ (Fin 2)) 0 * (q : EuclideanSpace ℝ (Fin 2)) 0 +
        (q : EuclideanSpace ℝ (Fin 2)) 1 * (q : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by
      nlinarith [hnorm_q]
    rw [hsq, Real.sqrt_one]
  refine ⟨Complex.arg z * r, Subtype.ext ?_⟩
  ext i
  fin_cases i
  · change unitCircleRaw r (Complex.arg z * r) 0 = (q : EuclideanSpace ℝ (Fin 2)) 0
    rw [unitCircleRaw_apply_zero, mul_div_cancel_right₀ _ hr]
    have hc := Complex.norm_mul_cos_arg z
    rwa [hz_norm, one_mul] at hc
  · change unitCircleRaw r (Complex.arg z * r) 1 = (q : EuclideanSpace ℝ (Fin 2)) 1
    rw [unitCircleRaw_apply_one, mul_div_cancel_right₀ _ hr]
    have hs := Complex.norm_mul_sin_arg z
    rwa [hz_norm, one_mul] at hs

private lemma compact_discrete_finite {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [DiscreteTopology α] : Finite α := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : α ↦ ({x} : Set α))
    (fun x ↦ isOpen_discrete {x}) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, rfl⟩)
  refine Finite.of_surjective (fun x : s ↦ x.1) fun y ↦ ?_
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact ⟨⟨x, hx⟩, (Set.mem_singleton_iff.mp hy).symm⟩

private lemma inner_eq_of_finrank_one {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (hdim : Module.finrank ℝ V = 1) (L : V →L[ℝ] W)
    {u : V} (hu : inner ℝ u u = 1) {c : ℝ} (hc : inner ℝ (L u) (L u) = c)
    (v w : V) : inner ℝ (L v) (L w) = c * inner ℝ v w := by
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = (1 : ℝ) ^ 2 := by rw [← real_inner_self_eq_norm_sq, hu, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  have htop : Submodule.span ℝ ({u} : Set V) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hdim, finrank_span_singleton hu_ne]
  have hex : ∀ z : V, ∃ a : ℝ, z = a • u := fun z ↦ by
    have hz : z ∈ Submodule.span ℝ ({u} : Set V) := htop ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨a, ha.symm⟩
  obtain ⟨a, rfl⟩ := hex v
  obtain ⟨b, rfl⟩ := hex w
  simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hc, hu]
  ring

private lemma conformal_sphere_dim_one_of_localIsometry
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H_S M] [IsManifold I_S ∞ M]
    [RiemannianBundle (fun p : M ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S M] [ConnectedSpace M] [CompactSpace M]
    (hdim : Module.finrank ℝ E_S = 1)
    {Ψ : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hΨ_sm : ContMDiff I_S (𝓡 1) ∞ Ψ)
    (hΨ_iso : ∀ (x : M) (v w : TangentSpace I_S x),
      inner ℝ (mfderiv I_S (𝓡 1) Ψ x v) (mfderiv I_S (𝓡 1) Ψ x w) = inner ℝ v w) :
    ∃ (Φ : M ≃ₘ^∞⟮I_S, 𝓡 1⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (k : ℕ),
      0 < k ∧
      ∀ (x : M) (v w : TangentSpace I_S x),
        inner ℝ (mfderiv I_S (𝓡 1) Φ x v) (mfderiv I_S (𝓡 1) Φ x w) =
          (k : ℝ)⁻¹ ^ 2 * inner ℝ v w := by
  have _ : CompleteSpace M := inferInstance
  have _ : NeZero 1 := ⟨one_ne_zero⟩
  have _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.connectedSpace_sphere 1
  have hdim_eq : Module.finrank ℝ E_S = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) :=
    hdim.trans finrank_euclideanSpace_fin.symm
  have hnorm : ∀ (x : M) (v : TangentSpace I_S x), ‖v‖ ≤ ‖mfderiv I_S (𝓡 1) Ψ x v‖ :=
    fun x v ↦ by rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hΨ_iso]
  have hcov : IsCoveringMap Ψ :=
    RiemannianGeometry.isCoveringMap_of_norm_le_norm_mfderiv hdim_eq hΨ_sm hnorm
  have hsurj_Ψ : Function.Surjective Ψ :=
    RiemannianGeometry.surjective_of_norm_le_norm_mfderiv hdim_eq hΨ_sm hnorm
  have hloc_Ψ : IsLocalDiffeomorph I_S (𝓡 1) ∞ Ψ :=
    isLocalDiffeomorph_iff.mpr fun x ↦ by
      have hinj : Function.Injective (mfderiv I_S (𝓡 1) Ψ x) := fun v w hvw ↦ by
        have h0 : mfderiv I_S (𝓡 1) Ψ x (v - w) = 0 := by rw [map_sub, hvw, sub_self]
        have hi := hΨ_iso x (v - w) (v - w)
        rw [h0, inner_zero_left] at hi
        exact sub_eq_zero.mp (inner_self_eq_zero.mp hi.symm)
      exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hΨ_sm.contMDiffOn isOpen_univ
        (mem_univ x) BoundarylessManifold.isInteriorPoint (by simp) hinj hdim_eq
  let c := unitCircleMap 1
  obtain ⟨x₀, hx₀⟩ := hsurj_Ψ (c 0)
  let H : C(unitInterval × ℝ, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun st ↦ c ((st.1 : ℝ) * st.2),
      (unitCircleMap_contMDiff 1).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)⟩
  have hH0 : ∀ t : ℝ, H (0, t) = Ψ x₀ := fun t ↦ by
    change c (0 * t) = Ψ x₀
    rw [zero_mul, hx₀]
  let Γ := hcov.liftHomotopy H (ContinuousMap.const ℝ x₀) hH0
  let γ : ℝ → M := fun t ↦ Γ (1, t)
  have hγ_cont : Continuous γ := Γ.continuous.comp (continuous_const.prodMk continuous_id)
  have hγ_proj : ∀ t : ℝ, Ψ (γ t) = c t := fun t ↦ by
    have hl := congrFun (hcov.liftHomotopy_lifts H (ContinuousMap.const ℝ x₀) hH0) (1, t)
    simpa [γ, H] using hl
  have hcomp_c : Ψ ∘ γ = c := funext hγ_proj
  have hγ_zero : γ 0 = x₀ := by
    let path0 : unitInterval → M := fun s ↦ Γ (s, 0)
    have hp_cont : Continuous path0 := Γ.continuous.comp (continuous_id.prodMk continuous_const)
    have hp_comp : Ψ ∘ path0 = Ψ ∘ fun _ : unitInterval ↦ x₀ := funext fun s ↦ by
      have hl := congrFun (hcov.liftHomotopy_lifts H (ContinuousMap.const ℝ x₀) hH0) (s, 0)
      simpa [path0, H, hx₀] using hl
    have hp0 : path0 0 = x₀ := hcov.liftHomotopy_zero H (ContinuousMap.const ℝ x₀) hH0 0
    have heq := hcov.eq_of_comp_eq hp_cont continuous_const hp_comp 0 hp0
    exact congrFun heq 1
  have hΨγ_sm : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (Ψ ∘ γ) := by
    rw [hcomp_c]; exact unitCircleMap_contMDiff 1
  have hγ_sm : ContMDiff 𝓘(ℝ) I_S ∞ γ :=
    ContMDiff.of_comp_isLocalDiffeomorph hloc_Ψ hγ_cont hΨγ_sm
  have hloc_γ : IsLocalDiffeomorph 𝓘(ℝ) I_S ∞ γ :=
    isLocalDiffeomorph_iff.mpr fun t ↦ by
      have hinj : Function.Injective (mfderiv 𝓘(ℝ) I_S γ t) := fun v w hvw ↦ by
        have hcomp_vw : mfderiv 𝓘(ℝ) (𝓡 1) (Ψ ∘ γ) t (v - w) = 0 := by
          rw [mfderiv_comp_apply t ((hΨ_sm (γ t)).mdifferentiableAt (by simp))
            ((hγ_sm t).mdifferentiableAt (by simp)), map_sub, hvw, sub_self, map_zero]
        have hi0 : inner ℝ (mfderiv 𝓘(ℝ) (𝓡 1) (Ψ ∘ γ) t (v - w))
            (mfderiv 𝓘(ℝ) (𝓡 1) (Ψ ∘ γ) t (v - w)) = 0 := by
          rw [hcomp_vw, inner_zero_left]
        have hi1 : inner ℝ (mfderiv 𝓘(ℝ) (𝓡 1) c t (v - w))
            (mfderiv 𝓘(ℝ) (𝓡 1) c t (v - w)) = 0 := by
          have hd := congrArg (fun f : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            inner ℝ (mfderiv 𝓘(ℝ) (𝓡 1) f t (v - w)) (mfderiv 𝓘(ℝ) (𝓡 1) f t (v - w))) hcomp_c
          exact hd.symm.trans hi0
        have hi := (unitCircleMap_pullback (r := 1) t (v - w) (v - w)).symm.trans hi1
        rw [inv_one, one_pow, one_mul] at hi
        exact sub_eq_zero.mp (inner_self_eq_zero.mp hi)
      exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hγ_sm.contMDiffOn isOpen_univ
        (mem_univ t) BoundarylessManifold.isInteriorPoint (by simp) hinj
        (Module.finrank_self ℝ |>.trans hdim.symm)
  have hshift : ∀ (s : ℝ) (m : ℤ),
      γ s = γ (s + m * (2 * Real.pi)) → ∀ t : ℝ, γ t = γ (t + m * (2 * Real.pi)) :=
    fun s m hsm t ↦ by
      have hcomp : Ψ ∘ γ = Ψ ∘ fun x : ℝ ↦ γ (x + m * (2 * Real.pi)) := funext fun x ↦ by
        simp only [Function.comp_apply, hγ_proj]
        exact (unitCircleMap_eq_iff one_ne_zero x (x + m * (2 * Real.pi))).mpr
          ⟨-m, by push_cast; ring⟩
      exact congrFun (hcov.eq_of_comp_eq hγ_cont
        (hγ_cont.comp (continuous_id.add continuous_const)) hcomp s hsm) t
  have hex_period : ∃ k : ℕ, 0 < k ∧ γ ((k : ℝ) * (2 * Real.pi)) = x₀ := by
    let F : Set M := Ψ ⁻¹' {c 0}
    have hF_closed : IsClosed F := isClosed_singleton.preimage hΨ_sm.continuous
    have _ : CompactSpace F := isCompact_iff_compactSpace.mp hF_closed.isCompact
    have _ : DiscreteTopology F := discreteTopology_iff_isOpen_singleton.mpr fun ⟨x, hx⟩ ↦ by
      obtain ⟨U, hUo, hxU, hinjU⟩ := hloc_Ψ.isLocalHomeomorph.isLocallyInjective x
      exact isOpen_induced_iff.mpr ⟨U, hUo, Set.ext fun ⟨y, hy⟩ ↦
        ⟨fun hyU ↦ Subtype.ext (hinjU hyU hxU (hy.trans hx.symm)),
          fun hyeq ↦ by
            rw [Set.mem_preimage, congrArg Subtype.val (Set.mem_singleton_iff.mp hyeq)]
            exact hxU⟩⟩
    have _ : Finite F := compact_discrete_finite
    let seq : ℕ → F := fun n ↦ ⟨γ ((n : ℝ) * (2 * Real.pi)), by
      rw [Set.mem_preimage, Set.mem_singleton_iff, hγ_proj]
      exact (unitCircleMap_eq_iff one_ne_zero ((n : ℝ) * (2 * Real.pi)) 0).mpr
        ⟨n, by push_cast; ring⟩⟩
    obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    wlog hab : a < b generalizing a b
    · exact this b a hab_ne.symm hab_eq.symm (lt_of_le_of_ne (le_of_not_gt hab) hab_ne.symm)
    refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
    have hval : γ ((a : ℝ) * (2 * Real.pi)) =
        γ ((a : ℝ) * (2 * Real.pi) + ((b - a : ℕ) : ℤ) * (2 * Real.pi)) := by
      have hb : (a : ℝ) * (2 * Real.pi) + ((b - a : ℕ) : ℤ) * (2 * Real.pi) =
          (b : ℝ) * (2 * Real.pi) := by
        push_cast [Nat.cast_sub hab.le]; ring
      rw [hb]
      exact congrArg Subtype.val hab_eq
    have h0 := hshift ((a : ℝ) * (2 * Real.pi)) ((b - a : ℕ) : ℤ) hval 0
    rw [hγ_zero, zero_add] at h0
    simpa using h0.symm
  classical
  let k : ℕ := Nat.find hex_period
  have hk_spec := Nat.find_spec hex_period
  have hk_pos : 0 < k := hk_spec.1
  have hk_posR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hk_neR : (k : ℝ) ≠ 0 := hk_posR.ne'
  have hk_min : ∀ j < k, 0 < j → γ ((j : ℝ) * (2 * Real.pi)) ≠ x₀ :=
    fun j hj hj_pos heq ↦ Nat.find_min hex_period hj ⟨hj_pos, heq⟩
  have hperiod_one : ∀ t : ℝ, γ (t + (k : ℝ) * (2 * Real.pi)) = γ t := fun t ↦ by
    have h0 : γ 0 = γ (0 + (k : ℤ) * (2 * Real.pi)) := by
      rw [hγ_zero, zero_add]; simpa using hk_spec.2.symm
    simpa using (hshift 0 (k : ℤ) h0 t).symm
  have hperiod_nat : ∀ (m : ℕ) (t : ℝ), γ (t + (m : ℝ) * ((k : ℝ) * (2 * Real.pi))) = γ t := by
    intro m
    induction m with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      have heq : t + ((m + 1 : ℕ) : ℝ) * ((k : ℝ) * (2 * Real.pi)) =
          (t + (m : ℝ) * ((k : ℝ) * (2 * Real.pi))) + (k : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [heq, hperiod_one, ih]
  have hperiod_int : ∀ (q : ℤ) (t : ℝ), γ (t + q * ((k : ℝ) * (2 * Real.pi))) = γ t := by
    intro q t
    rcases Int.eq_nat_or_neg q with ⟨m, rfl | rfl⟩
    · simpa using hperiod_nat m t
    · have h := hperiod_nat m (t + (-(m : ℤ) : ℤ) * ((k : ℝ) * (2 * Real.pi)))
      have hcancel : (t + (-(m : ℤ) : ℤ) * ((k : ℝ) * (2 * Real.pi))) +
          (m : ℝ) * ((k : ℝ) * (2 * Real.pi)) = t := by push_cast; ring
      rw [hcancel] at h
      exact h.symm
  have hγ_eq_iff : ∀ t₁ t₂ : ℝ, γ t₁ = γ t₂ ↔ unitCircleMap k t₁ = unitCircleMap k t₂ := by
    intro t₁ t₂
    rw [unitCircleMap_eq_iff hk_neR]
    constructor
    · intro hγ12
      have hc12 : c t₁ = c t₂ := by rw [← hγ_proj t₁, ← hγ_proj t₂, hγ12]
      obtain ⟨m, hm⟩ := (unitCircleMap_eq_iff one_ne_zero t₁ t₂).mp hc12
      rw [one_mul] at hm
      have ht_sum : t₂ + m * (2 * Real.pi) = t₁ := by linarith
      have hsh := hshift t₂ m (by rw [ht_sum]; exact hγ12.symm) 0
      rw [hγ_zero, zero_add] at hsh
      let q : ℤ := m / (k : ℤ)
      let r_int : ℤ := m % (k : ℤ)
      have hkZ_pos : (0 : ℤ) < k := Nat.cast_pos.mpr hk_pos
      have hr_nn : 0 ≤ r_int := Int.emod_nonneg m hkZ_pos.ne'
      have hr_lt : r_int < k := Int.emod_lt_of_pos m hkZ_pos
      let r : ℕ := r_int.toNat
      have hr_coe : (r : ℤ) = r_int := Int.toNat_of_nonneg hr_nn
      have hm_div : m = (k : ℤ) * q + (r : ℤ) := by
        rw [hr_coe]
        exact (EuclideanDomain.div_add_mod m (k : ℤ)).symm
      have hr_eq : γ ((r : ℝ) * (2 * Real.pi)) = x₀ := by
        have hsplit : (m : ℝ) * (2 * Real.pi) =
            (r : ℝ) * (2 * Real.pi) + q * ((k : ℝ) * (2 * Real.pi)) := by
          have hmR : (m : ℝ) = (k : ℝ) * q + (r : ℝ) := by exact_mod_cast hm_div
          rw [hmR]; ring
        rw [hsplit, hperiod_int] at hsh
        exact hsh.symm
      have hr0 : r = 0 := by
        by_contra hr_ne
        have hr_lt_nat : r < k := by omega
        exact hk_min r hr_lt_nat (Nat.pos_of_ne_zero hr_ne) hr_eq
      refine ⟨q, ?_⟩
      have hmR : (m : ℝ) = q * (k : ℝ) := by
        rw [hr0, Nat.cast_zero, add_zero] at hm_div
        have h1 : (m : ℝ) = (k : ℝ) * q := by exact_mod_cast hm_div
        linarith
      rw [hm, hmR]; ring
    · rintro ⟨q, hq⟩
      have ht1 : t₁ = t₂ + q * ((k : ℝ) * (2 * Real.pi)) := by linarith
      rw [ht1, hperiod_int]
  have hsurj_γ : Function.Surjective γ := by
    have hrange_eq : Set.range γ = γ '' Set.Icc 0 ((k : ℝ) * (2 * Real.pi)) := by
      ext x; constructor
      · rintro ⟨t, rfl⟩
        let P : ℝ := (k : ℝ) * (2 * Real.pi)
        have hP : 0 < P := mul_pos hk_posR (mul_pos two_pos Real.pi_pos)
        let q : ℤ := ⌊t / P⌋
        refine ⟨t - q * P, ⟨?_, ?_⟩, ?_⟩
        · have hle := Int.floor_le (t / P)
          rw [le_div_iff₀ hP] at hle; linarith
        · have hlt := Int.lt_floor_add_one (t / P)
          rw [div_lt_iff₀ hP] at hlt; linarith
        · simpa [P, sub_eq_add_neg] using hperiod_int (-q) t
      · rintro ⟨t, _, rfl⟩; exact Set.mem_range_self t
    have hclosed : IsClosed (Set.range γ) := by
      rw [hrange_eq]; exact (isCompact_Icc.image hγ_cont).isClosed
    have hopen : IsOpen (Set.range γ) := hloc_γ.isLocalHomeomorph.isOpenMap.isOpen_range
    exact Set.range_eq_univ.mp
      ((isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left
        (Set.Nonempty.ne_empty ⟨γ 0, Set.mem_range_self 0⟩))
  let Φ_fun : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun x ↦ unitCircleMap k (Function.surjInv hsurj_γ x)
  have hΦ_comp : Φ_fun ∘ γ = unitCircleMap k := funext fun t ↦ by
    dsimp only [Function.comp_apply, Φ_fun]
    exact (hγ_eq_iff _ _).mp (Function.surjInv_eq hsurj_γ (γ t))
  have hΦ_sm : ContMDiff I_S (𝓡 1) ∞ Φ_fun :=
    (hloc_γ.contMDiff_comp_iff hsurj_γ le_rfl).mp (hΦ_comp ▸ unitCircleMap_contMDiff k)
  have hΦ_pb : ∀ (x : M) (v w : TangentSpace I_S x),
      inner ℝ (mfderiv I_S (𝓡 1) Φ_fun x v) (mfderiv I_S (𝓡 1) Φ_fun x w) =
        (k : ℝ)⁻¹ ^ 2 * inner ℝ v w := fun x v w ↦ by
    obtain ⟨t, rfl⟩ := hsurj_γ x
    let e1 : TangentSpace 𝓘(ℝ) t := 1
    let u₀ : TangentSpace I_S (γ t) := mfderiv 𝓘(ℝ) I_S γ t e1
    have hγ_d : MDifferentiableAt 𝓘(ℝ) I_S γ t := (hγ_sm t).mdifferentiableAt (by simp)
    have hΨ_d : MDifferentiableAt I_S (𝓡 1) Ψ (γ t) := (hΨ_sm (γ t)).mdifferentiableAt (by simp)
    have hΦ_d : MDifferentiableAt I_S (𝓡 1) Φ_fun (γ t) := (hΦ_sm (γ t)).mdifferentiableAt (by simp)
    have he1 : inner ℝ e1 e1 = 1 :=
      (Real.inner_apply (NormedSpace.fromTangentSpace t e1)
        (NormedSpace.fromTangentSpace t e1)).trans (mul_one (1 : ℝ))
    have hu_norm : inner ℝ u₀ u₀ = 1 := by
      rw [← hΨ_iso (γ t) u₀ u₀, ← mfderiv_comp_apply t hΨ_d hγ_d e1]
      have hd := congrArg (fun f : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        inner ℝ (mfderiv 𝓘(ℝ) (𝓡 1) f t e1) (mfderiv 𝓘(ℝ) (𝓡 1) f t e1)) hcomp_c
      refine hd.trans ?_
      rw [unitCircleMap_pullback (r := 1) t e1 e1, he1]
      norm_num
    have hLu : inner ℝ (mfderiv I_S (𝓡 1) Φ_fun (γ t) u₀)
        (mfderiv I_S (𝓡 1) Φ_fun (γ t) u₀) = (k : ℝ)⁻¹ ^ 2 := by
      rw [← mfderiv_comp_apply t hΦ_d hγ_d e1]
      have hd := congrArg (fun f : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        inner ℝ (mfderiv 𝓘(ℝ) (𝓡 1) f t e1) (mfderiv 𝓘(ℝ) (𝓡 1) f t e1)) hΦ_comp
      refine hd.trans ?_
      rw [unitCircleMap_pullback (r := k) t e1 e1, he1, mul_one]
    have hdim_T : Module.finrank ℝ (TangentSpace I_S (γ t)) = 1 := by
      rw [finrank_tangentSpace]; exact hdim
    exact inner_eq_of_finrank_one hdim_T (mfderiv I_S (𝓡 1) Φ_fun (γ t)) hu_norm hLu v w
  have hloc_Φ : IsLocalDiffeomorph I_S (𝓡 1) ∞ Φ_fun :=
    isLocalDiffeomorph_iff.mpr fun x ↦ by
      have hinj : Function.Injective (mfderiv I_S (𝓡 1) Φ_fun x) := fun v w hvw ↦ by
        have h0 : mfderiv I_S (𝓡 1) Φ_fun x (v - w) = 0 := by rw [map_sub, hvw, sub_self]
        have hi := hΦ_pb x (v - w) (v - w)
        rw [h0, inner_zero_left] at hi
        have hcoeff : ((k : ℝ)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hk_neR)
        exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_left hcoeff))
      exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hΦ_sm.contMDiffOn isOpen_univ
        (mem_univ x) BoundarylessManifold.isInteriorPoint (by simp) hinj hdim_eq
  have hbij_Φ : Function.Bijective Φ_fun := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨t₁, rfl⟩ := hsurj_γ x₁
      obtain ⟨t₂, rfl⟩ := hsurj_γ x₂
      have ht1 := congrFun hΦ_comp t₁
      have ht2 := congrFun hΦ_comp t₂
      dsimp only [Function.comp_apply] at ht1 ht2
      exact (hγ_eq_iff t₁ t₂).mpr (ht1.symm.trans (hx.trans ht2))
    · obtain ⟨t, ht⟩ := unitCircleMap_surjective hk_neR q
      refine ⟨γ t, ?_⟩
      have h1 := congrFun hΦ_comp t
      dsimp only [Function.comp_apply] at h1
      exact h1.trans ht
  let Φ : M ≃ₘ^∞⟮I_S, 𝓡 1⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hloc_Φ.diffeomorphOfBijective hbij_Φ
  have hΦ_coe : ⇑Φ = Φ_fun := hloc_Φ.coe_diffeomorphOfBijective hbij_Φ
  refine ⟨Φ, k, hk_pos, fun x v w ↦ ?_⟩
  have hd := congrArg (fun f : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
    inner ℝ (mfderiv I_S (𝓡 1) f x v) (mfderiv I_S (𝓡 1) f x w)) hΦ_coe
  exact hd.trans (hΦ_pb x v w)

private lemma exists_pos_smooth_conformalFactor_deSitter
    {n : ℕ} {α : ℝ}
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ_sm : ContMDiff I_S 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 2))) ∞ ψ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n α)
    (hloc : 0 < α → α < 1 →
      (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) ∨
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α)) :
    ∃ ρ₀ : S → ℝ,
      ContMDiff I_S 𝓘(ℝ) ∞ ρ₀ ∧
      (∀ p : S, 0 < ρ₀ p) ∧
      ∀ p : S, ρ₀ p ^ 2 = (deSitterR α (ψ p).1)⁻¹ ^ 2 := by
  have hu_sm : ContMDiff I_S 𝓘(ℝ) ∞ (fun p : S ↦ (ψ p).1) :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n + 2)))).contDiff.contMDiff.comp hψ_sm
  have hR_sm : ContMDiff I_S 𝓘(ℝ) ∞ (fun p : S ↦ deSitterR α (ψ p).1) := by
    have heq : (fun p : S ↦ deSitterR α (ψ p).1) =
        (fun s : ℝ ↦ α * s - Real.sqrt (1 - α ^ 2)) ∘ fun p : S ↦ (ψ p).1 :=
      funext fun p ↦ deSitterR_def α (ψ p).1
    rw [heq]
    exact ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp hu_sm
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · exact ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ one_pos, fun p ↦ by simp [deSitterR_zero]⟩
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · have hu_pos : ∀ p : S, 0 < (ψ p).1 := fun p ↦ (mem_deSitterLightConeAlpha.mp (hcone p)).2.2
      exact ⟨fun p ↦ ((ψ p).1)⁻¹, hu_sm.inv₀ (fun p ↦ (hu_pos p).ne'),
        fun p ↦ inv_pos.mpr (hu_pos p), fun p ↦ by simp [deSitterR_one]⟩
    · rcases hloc hα0 hα1 with hneg | hpos
      · have hR_neg : ∀ p : S, deSitterR α (ψ p).1 < 0 :=
          fun p ↦ deSitterR_neg_of_mem_alphaNeg hα0 (hneg p)
        exact ⟨fun p ↦ -(deSitterR α (ψ p).1)⁻¹, (hR_sm.inv₀ fun p ↦ (hR_neg p).ne).neg,
          fun p ↦ neg_pos.mpr (inv_lt_zero.mpr (hR_neg p)), fun p ↦ by ring⟩
      · have hR_pos : ∀ p : S, 0 < deSitterR α (ψ p).1 :=
          fun p ↦ deSitterR_pos_of_mem_alphaPos hα0 (hpos p)
        exact ⟨fun p ↦ (deSitterR α (ψ p).1)⁻¹, hR_sm.inv₀ fun p ↦ (hR_pos p).ne',
          fun p ↦ inv_pos.mpr (hR_pos p), fun _ ↦ rfl⟩

/-- **Corollary 6.7 (L1420–1423, all dimensions `1 ≤ n`)**: Every compact connected
codimension-two spacelike `n`-submanifold (`1 ≤ n`, including `n = 1`) factoring through
`Λ_α⁺ ⊂ 𝕊_1^{n+2}` (`Λ_{α,-}⁺` or `Λ_{α,+}⁺` when `0 < α < 1`) is conformally diffeomorphic
to the round sphere `𝕊ⁿ` via a smooth positive conformal factor `ρ : S → (0, ∞)`. -/
theorem cor_6_7_compact_conformal_of_one_le
    (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun p : S ↦ TangentSpace I_S p)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun p : S ↦ TangentSpace I_S p)]
    [IsRiemannianManifold I_S S] [ConnectedSpace S] [CompactSpace S]
    (hdim : Module.finrank ℝ E_S = n)
    {ψ : S → ℝ × EuclideanSpace ℝ (Fin (n + 2))}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (minkowskiMetric (EuclideanSpace ℝ (Fin (n + 2)))) ψ)
    (hcone : ∀ p : S, ψ p ∈ deSitterLightConeAlpha n α)
    (hloc : 0 < α → α < 1 →
      (∀ p : S, ψ p ∈ deSitterLightConeAlphaNeg n α) ∨
        (∀ p : S, ψ p ∈ deSitterLightConeAlphaPos n α)) :
    ∃ (Φ : S ≃ₘ^∞⟮I_S, 𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      (ρ : S → ℝ),
      ContMDiff I_S 𝓘(ℝ) ∞ ρ ∧
      (∀ p : S, 0 < ρ p) ∧
      ∀ (p : S) (v w : TangentSpace I_S p),
        inner ℝ (mfderiv I_S (𝓡 n) Φ p v) (mfderiv I_S (𝓡 n) Φ p w) =
          ρ p ^ 2 * inner ℝ v w := by
  obtain ⟨ρ₀, hρ₀_sm, hρ₀_pos, hρ₀_sq⟩ :=
    exists_pos_smooth_conformalFactor_deSitter hψ.contMDiff hα hcone hloc
  rcases eq_or_lt_of_le hn with h1 | hn2
  · subst h1
    have hloc_sph := thm_6_4_localDiffeomorph_sphere 1 α hdim hψ hα hcone hloc
    let Ψ := deSitterNullconeSphereMap 1 α ψ hα hcone hloc
    have hΨ_sm : ContMDiff I_S (𝓡 1) ∞ Ψ := hloc_sph.2.contMDiff
    let g_base := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I_S) (n := ∞) (F := E_S) (V := fun x : S ↦ TangentSpace I_S x)
    let g_conf := g_base.rescale (fun x ↦ ρ₀ x ^ 2) (hρ₀_sm.pow 2)
      (fun x ↦ sq_pos_of_pos (hρ₀_pos x))
    let _ : MetricSpace (WithMetric g_conf) :=
      RiemannianGeometry.withMetricMetricSpace (I := I_S) g_conf
    have _ : IsRiemannianManifold I_S (WithMetric g_conf) := ⟨fun _ _ ↦ rfl⟩
    have _ : CompactSpace (WithMetric g_conf) := (WithMetric.homeomorph g_conf).symm.compactSpace
    have _ : ConnectedSpace (WithMetric g_conf) :=
      { isPreconnected_univ := (WithMetric.homeomorph g_conf).symm.surjective.range_eq ▸
          isPreconnected_range (WithMetric.homeomorph g_conf).symm.continuous
        toNonempty := ⟨WithMetric.toWithMetric g_conf (Classical.arbitrary S)⟩ }
    let Ψ' : WithMetric g_conf → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Ψ ∘ WithMetric.ofWithMetric
    have hΨ'_sm : ContMDiff I_S (𝓡 1) ∞ Ψ' := hΨ_sm.comp WithMetric.contMDiff_ofWithMetric
    have hΨ'_iso : ∀ (x : WithMetric g_conf) (v w : TangentSpace I_S x),
        inner ℝ (mfderiv I_S (𝓡 1) Ψ' x v) (mfderiv I_S (𝓡 1) Ψ' x w) = inner ℝ v w :=
      fun x v w ↦ by
        rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, hloc_sph.1 x.ofWithMetric,
          ← hρ₀_sq x.ofWithMetric, WithMetric.inner_rescale (g := g_base),
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
        rfl
    obtain ⟨Φ_M, k, hk_pos, hΦ_M_pb⟩ :=
      conformal_sphere_dim_one_of_localIsometry hdim hΨ'_sm hΨ'_iso
    let Φ : S ≃ₘ^∞⟮I_S, 𝓡 1⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (WithMetric.diffeomorph g_conf ∞).symm.trans Φ_M
    have hk_posR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    refine ⟨Φ, fun p ↦ (k : ℝ)⁻¹ * ρ₀ p, contMDiff_const.mul hρ₀_sm,
      fun p ↦ mul_pos (inv_pos.mpr hk_posR) (hρ₀_pos p), fun p v w ↦ ?_⟩
    have hΦ_fun : (Φ : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Φ_M ∘ WithMetric.toWithMetric g_conf := funext fun q ↦ by simp [Φ]
    have hd := congrArg (fun f : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      inner ℝ (mfderiv I_S (𝓡 1) f p v) (mfderiv I_S (𝓡 1) f p w)) hΦ_fun
    refine hd.trans ?_
    have hto_d : MDifferentiableAt I_S I_S (WithMetric.toWithMetric g_conf) p :=
      (WithMetric.hasMFDerivAt_toWithMetric p).mdifferentiableAt
    have hΦM_d : MDifferentiableAt I_S (𝓡 1) Φ_M (WithMetric.toWithMetric g_conf p) :=
      (Φ_M.contMDiff (WithMetric.toWithMetric g_conf p)).mdifferentiableAt (by simp)
    rw [mfderiv_comp_apply p hΦM_d hto_d v, mfderiv_comp_apply p hΦM_d hto_d w,
      hΦ_M_pb (WithMetric.toWithMetric g_conf p), WithMetric.inner_def,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      WithMetric.ofWithMetric_toWithMetric, ContMDiffRiemannianMetric.rescale_inner,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
    change (k : ℝ)⁻¹ ^ 2 * (ρ₀ p ^ 2 * inner ℝ v w) = ((k : ℝ)⁻¹ * ρ₀ p) ^ 2 * inner ℝ v w
    ring
  · obtain ⟨Φ, hΦ⟩ := cor_6_7_compact_conformal n hn2 α hα hdim hψ hcone hloc
    exact ⟨Φ, ρ₀, hρ₀_sm, hρ₀_pos, fun p v w ↦ (hΦ p v w).trans (by rw [hρ₀_sq p])⟩

end CompactConformalAllDim

end Papers.arxiv_2508_13852

end
