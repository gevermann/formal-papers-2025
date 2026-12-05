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

public import Papers.arxiv_2505_02790.C0Diameter
public import Papers.arxiv_2505_02790.C11OrthonormalFrame
public import Papers.arxiv_2505_02790.MollificationFlow

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Existence of Local Calibrations on `C^{1,1}` Sub-Riemannian Manifolds

This module formalizes `Lemma \ref{lem_esistenzacalibrazione}` (`QUINQUIES.tex:160-166`) for
positive-rank (`0 < m`) `C^{1,1}` sub-Riemannian manifolds under standard Lean axioms, together
with local integral-curve existence for continuous tangent vector fields via Peano's theorem:

1. Affine-translation and continuous-linear-postcomposition closure of `IsC11On`.
2. Chart-transfer construction yielding `exists_local_calibration`: around every `p ∈ M`, an open
   neighborhood `W ∋ p`, a `C¹` function `f : M → ℝ`, and a continuous horizontal vector field
   `Y` on `W` with `⟨df_q, v⟩ ≤ |v|_q` for all `v ∈ Δ_q` and `⟨df_q, Y q⟩ = |Y q|_q = 1`.
3. `continuousOn_mvfderiv_extChartAt_of_continuousOn` and `exists_integral_curve_on_open` for
   constructing `C¹` horizontal integral curves of `Y` starting at any `q ∈ V ⊆ W`.

## Main declarations

- `Papers.arxiv_2505_02790.exists_local_calibration`
- `Papers.arxiv_2505_02790.continuousOn_mvfderiv_extChartAt_of_continuousOn`
- `Papers.arxiv_2505_02790.exists_integral_curve_on_open`

## Source correspondence

- `QUINQUIES.tex:160-166`
- `QUINQUIES.tex:275-320` (repaired Appendix A calibration construction via `MollificationFlow`)
-/

public section

noncomputable section

open Bundle Filter InnerProductSpace Manifold MeasureTheory Metric Module Set TauCeti
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace Papers.arxiv_2505_02790

/-! ### 1. Affine-Coordinate Closure Helpers for `IsC11On` -/

section CoordinateHelpers

private theorem IsC11On.comp_add_left {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : IsC11On f s) (c : E) : IsC11On (fun z ↦ f (c + z)) {z : E | c + z ∈ s} := by
  rw [isC11On_iff] at hf ⊢
  refine ⟨hf.1.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hz ↦ hz, fun x hx ↦ ?_⟩
  obtain ⟨K, t, ht, hlip⟩ := hf.2 hx
  rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at ht
  have hs₀ : IsOpen {z : E | c + z ∈ s} := hs.preimage (continuous_const_add c)
  refine ⟨K, {z : E | c + z ∈ s} ∩ (c + ·) ⁻¹' t,
    inter_mem (nhdsWithin_le_nhds (hs₀.mem_nhds hx))
      (nhdsWithin_le_nhds ((continuous_const_add c).continuousAt.preimage_mem_nhds ht)), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  have hfy := ((hf.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hy.1)).hasFDerivAt
  have hfz := ((hf.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hz.1)).hasFDerivAt
  have hadd : ∀ w : E, HasFDerivAt (fun u : E ↦ c + u) (ContinuousLinearMap.id ℝ E) w := fun w ↦
    ((hasFDerivAt_id w).const_add c : HasFDerivAt (fun u : E ↦ c + u) _ w)
  have hcy : fderiv ℝ (fun u ↦ f (c + u)) y = fderiv ℝ f (c + y) := by
    have hc : HasFDerivAt (fun u ↦ f (c + u)) (fderiv ℝ f (c + y)) y := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hfy.comp y (hadd y)
    exact hc.fderiv
  have hcz : fderiv ℝ (fun u ↦ f (c + u)) z = fderiv ℝ f (c + z) := by
    have hc : HasFDerivAt (fun u ↦ f (c + u)) (fderiv ℝ f (c + z)) z := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hfz.comp z (hadd z)
    exact hc.fderiv
  rw [hcy, hcz]
  simpa only [dist_eq_norm, add_sub_add_left_eq_sub] using
    hlip.dist_le_mul (c + y) hy.2 (c + z) hz.2

private theorem IsC11On.clm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : IsC11On f s) (L : F →L[ℝ] G) :
    IsC11On (fun z ↦ L (f z)) s := by
  rw [isC11On_iff] at hf ⊢
  refine ⟨L.contDiff.contDiffOn.comp hf.1 fun _ _ ↦ Set.mem_univ _, fun x hx ↦ ?_⟩
  obtain ⟨K, t, ht, hlip⟩ := hf.2 hx
  refine ⟨‖L‖₊ * K, t ∩ s, inter_mem ht (nhdsWithin_le_nhds (hs.mem_nhds hx)), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  have hfy := ((hf.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hy.2)).hasFDerivAt
  have hfz := ((hf.1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hz.2)).hasFDerivAt
  have hcy : fderiv ℝ (fun u ↦ L (f u)) y = L.comp (fderiv ℝ f y) :=
    (L.hasFDerivAt.comp y hfy).fderiv
  have hcz : fderiv ℝ (fun u ↦ L (f u)) z = L.comp (fderiv ℝ f z) :=
    (L.hasFDerivAt.comp z hfz).fderiv
  rw [hcy, hcz, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
  calc ‖L.comp (fderiv ℝ f y - fderiv ℝ f z)‖
      ≤ ‖L‖ * ‖fderiv ℝ f y - fderiv ℝ f z‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L‖ * ((K : ℝ) * dist y z) := by
        gcongr; simpa only [dist_eq_norm] using hlip.dist_le_mul y hy.1 z hz.1
    _ = ((‖L‖₊ * K : ℝ≥0) : ℝ) * dist y z := by
        push_cast; ring

end CoordinateHelpers

/-! ### 2. Local Calibrations (`Lemma \ref{lem_esistenzacalibrazione}`) -/

section LocalCalibration

private theorem abs_fin_sum_mul_le_norm {m : ℕ} (c h : Fin m → ℝ)
    (hh : ∑ i : Fin m, h i ^ 2 = 1) :
    ∑ i : Fin m, c i * h i ≤ Real.sqrt (∑ i : Fin m, c i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) c h
  have hsq : (∑ i : Fin m, c i * h i) ^ 2 ≤ ∑ i : Fin m, c i ^ 2 := by
    simpa only [hh, mul_one] using hcs
  calc ∑ i : Fin m, c i * h i
      ≤ |∑ i : Fin m, c i * h i| := le_abs_self _
    _ = Real.sqrt ((∑ i : Fin m, c i * h i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (∑ i : Fin m, c i ^ 2) := Real.sqrt_le_sqrt hsq

/-- **Lemma 2.3** on a `C^{1,1}` sub-Riemannian manifold of
positive rank `0 < m`: around every `p ∈ M`, there exist an open neighborhood `W ∋ p`, a `C¹`
function `f : M → ℝ` (exact 1-form `Λ = df`), and a continuous horizontal vector field `Y` on `W`
such that `⟨df_q, v⟩ ≤ |v|_q` for every `q ∈ W`, `v ∈ Δ_q`, and
`⟨df_q, Y(q)⟩ = |Y(q)|_q = 1` for every `q ∈ W`. -/
theorem exists_local_calibration
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} (hm : 0 < m)
    {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ}
    (hg : IsC11SubRiemannian I m Δ g) (p : M) :
    ∃ (W : Set M) (f : M → ℝ) (Y : (q : M) → TangentSpace I q),
      IsOpen W ∧ p ∈ W ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) 1 f W ∧
      ContinuousOn (fun q ↦ (TotalSpace.mk' E q (Y q) : TangentBundle I M)) W ∧
      (∀ q ∈ W, Y q ∈ Δ q) ∧
      (∀ q ∈ W, ∀ (v : TangentSpace I q) (hv : v ∈ Δ q),
        mvfderiv I f q v ≤ subRiemNorm g q ⟨v, hv⟩) ∧
      (∀ q ∈ W, ∀ (hYq : Y q ∈ Δ q),
        mvfderiv I f q (Y q) = 1 ∧ subRiemNorm g q ⟨Y q, hYq⟩ = 1) := by
  obtain ⟨W₀, hW₀_open, hpW₀, Xtilde, hFrame, hXt_c11, hXt_orth⟩ :=
    exists_local_orthonormal_c11_frame hg p
  let φ := extChartAt I p
  let i₀ : Fin m := ⟨0, hm⟩
  let v : Fin m → E := fun i ↦ Xtilde i p
  have hv_li : LinearIndependent ℝ v := hFrame.linearIndependent hpW₀
  let b := Module.Basis.span hv_li
  let ψ_span : Submodule.span ℝ (Set.range v) →ₗ[ℝ] ℝ :=
    b.constr ℝ (fun i ↦ if i = i₀ then (1 : ℝ) else 0)
  obtain ⟨α₀_lin, hα₀_ext⟩ := LinearMap.exists_extend ψ_span
  let α₀ : E →L[ℝ] ℝ := α₀_lin.toContinuousLinearMap
  have hα₀_v : ∀ i : Fin m, α₀ (v i) = if i = i₀ then 1 else 0 := fun i ↦ by
    change α₀_lin (v i) = _
    have hb_i : (b i : E) = v i := by rw [Module.Basis.span_apply]
    have h1 := LinearMap.congr_fun hα₀_ext (b i)
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, hb_i] at h1
    rw [h1]
    exact Module.Basis.constr_basis b ℝ _ i
  let E' := LinearMap.ker (α₀ : E →ₗ[ℝ] ℝ)
  let v₀ : E := v i₀
  have hα₀_v₀ : α₀ v₀ = 1 := by simpa [v₀] using hα₀_v i₀
  let Φ_lin : (ℝ × E') ≃ₗ[ℝ] E :=
    { toFun := fun u ↦ u.1 • v₀ + u.2.1
      map_add' := fun u₁ u₂ ↦ by
        change (u₁.1 + u₂.1) • v₀ + (u₁.2.1 + u₂.2.1) =
          (u₁.1 • v₀ + u₁.2.1) + (u₂.1 • v₀ + u₂.2.1)
        rw [add_smul]; abel
      map_smul' := fun c u ↦ by
        change (c * u.1) • v₀ + c • u.2.1 = c • (u.1 • v₀ + u.2.1)
        rw [mul_smul, smul_add]
      invFun := fun z ↦ (α₀ z, ⟨z - α₀ z • v₀, by
        rw [LinearMap.mem_ker]; change α₀ (z - α₀ z • v₀) = 0
        rw [map_sub, map_smul, hα₀_v₀, smul_eq_mul, mul_one, sub_self]⟩)
      left_inv := fun ⟨t, w⟩ ↦ by
        have hw0 : α₀ w.1 = 0 := w.2
        have ht : α₀ (t • v₀ + w.1) = t := by
          rw [map_add, map_smul, hα₀_v₀, hw0, smul_eq_mul, mul_one, add_zero]
        ext
        · exact ht
        · dsimp only; rw [ht]; abel
      right_inv := fun z ↦ by dsimp only; abel }
  let Φ : (ℝ × E') ≃L[ℝ] E := Φ_lin.toContinuousLinearEquiv
  let e_chart := chartAt H p
  have he_atlas : e_chart ∈ atlas H M := chart_mem_atlas H p
  have hφ_eq : φ = e_chart.extend I := rfl
  let S_chart : Set E := φ.target ∩ φ.symm ⁻¹' W₀
  have hS_open : IsOpen S_chart := by
    have htarg : IsOpen φ.target := isOpen_extChartAt_target p
    have hcont : ContinuousOn φ.symm φ.target :=
      (contMDiffOn_extChartAt_symm (n := ∞) p).continuousOn
    exact hcont.isOpen_inter_preimage htarg hW₀_open
  have hp_S : φ p ∈ S_chart :=
    ⟨φ.map_source (mem_extChartAt_source p), by
      change φ.symm (φ p) ∈ W₀; rwa [φ.left_inv (mem_extChartAt_source p)]⟩
  let S_trans : Set E := {w : E | φ p + w ∈ S_chart}
  have hS_trans_open : IsOpen S_trans := hS_open.preimage (continuous_const_add (φ p))
  have h0_trans : (0 : E) ∈ S_trans := by simpa [S_trans] using hp_S
  obtain ⟨R₁, hR₁, hball_R₁⟩ := Metric.isOpen_iff.mp hS_trans_open 0 h0_trans
  let LΦ : (ℝ × E') →L[ℝ] E := Φ.toContinuousLinearMap
  let R₀ : ℝ := R₁ / (‖LΦ‖ + 1)
  have hR₀ : 0 < R₀ := by positivity
  have hLΦ_maps : MapsTo LΦ (ball (0 : ℝ × E') R₀) (ball (0 : E) R₁) := fun u hu ↦ by
    rw [mem_ball_zero_iff] at hu ⊢
    calc ‖LΦ u‖ ≤ ‖LΦ‖ * ‖u‖ := LΦ.le_opNorm u
      _ ≤ ‖LΦ‖ * R₀ := mul_le_mul_of_nonneg_left hu.le (norm_nonneg _)
      _ < (‖LΦ‖ + 1) * (R₁ / (‖LΦ‖ + 1)) := by
          have hpos : 0 < R₀ := hR₀; nlinarith
      _ = R₁ := mul_div_cancel₀ R₁ (by positivity)
  let X_chart : Fin m → (ℝ × E') → (ℝ × E') :=
    fun i u ↦ Φ.symm (chartPullbackVF I e_chart (Xtilde i) (φ p + Φ u))
  have hXc_c11 : ∀ i, IsC11On (X_chart i) (ball 0 R₀) := fun i ↦ by
    have h1 := ((hXt_c11 i).isC11On_chartPullbackVF he_atlas).comp_add_left hS_open (φ p)
    have h2 : IsC11On (fun w ↦ chartPullbackVF I e_chart (Xtilde i) (φ p + w)) (ball 0 R₁) :=
      h1.mono hball_R₁
    have h3 : IsC11On (fun u ↦ chartPullbackVF I e_chart (Xtilde i) (φ p + Φ u)) (ball 0 R₀) :=
      h2.comp_clm isOpen_ball isOpen_ball LΦ hLΦ_maps
    exact h3.clm_comp isOpen_ball Φ.symm.toContinuousLinearMap
  have hXc_zero : ∀ i : Fin m, X_chart i 0 = Φ.symm (v i) := fun i ↦ by
    have heq : chartPullbackVF I e_chart (Xtilde i) (φ p) = v i := by
      rw [chartPullbackVF_apply, ← hφ_eq, φ.left_inv (mem_extChartAt_source p),
        mfderiv_extChartAt_eq_id]
      rfl
    simp only [X_chart, map_zero, add_zero, heq]
  have hXc0 : X_chart i₀ 0 = (1, 0) := by
    rw [hXc_zero i₀]
    change Φ_lin.symm v₀ = (1, 0)
    ext
    · exact hα₀_v₀
    · change (v₀ - α₀ v₀ • v₀ : E) = 0; rw [hα₀_v₀, one_smul, sub_self]
  have hXc_fst : ∀ i : Fin m, i ≠ i₀ → (X_chart i 0).1 = 0 := fun i hi ↦ by
    rw [hXc_zero i]
    change α₀ (v i) = 0
    rw [hα₀_v i]; simp [hi]
  obtain ⟨r, hr, f_e, Y_e, Λ_e, hr_sub, hf_cd, hYe_lip, _, hΛ_cont, hΛ_fd, hYe_spec⟩ :=
    exists_c1_calibration_chart hm hR₀ hXc_c11 hXc0 hXc_fst
  let ψ : M → ℝ × E' := fun q ↦ Φ.symm (φ q - φ p)
  let W : Set M := φ.source ∩ ψ ⁻¹' ball (0 : ℝ × E') r
  have hφ_cont : ContinuousOn φ φ.source := (continuousOn_extChartAt (I := I) (x := p))
  have hψ_cont : ContinuousOn ψ φ.source :=
    Φ.symm.continuous.comp_continuousOn (hφ_cont.sub continuousOn_const)
  have hW_open : IsOpen W :=
    hψ_cont.isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
  have hp_W : p ∈ W := ⟨mem_extChartAt_source p, by simp [ψ, hr]⟩
  have hW_sub_S : ∀ q ∈ W, φ q ∈ S_chart := fun q hq ↦ by
    have hψ_ball : ψ q ∈ ball (0 : ℝ × E') R₀ := hr_sub hq.2
    have hΦ_ball : LΦ (ψ q) ∈ ball (0 : E) R₁ := hLΦ_maps hψ_ball
    have htrans : φ q - φ p ∈ S_trans := hball_R₁ (by simpa [LΦ, ψ] using hΦ_ball)
    simpa [S_trans] using htrans
  have hW_W₀ : W ⊆ W₀ := fun q hq ↦ by
    have hmem : φ.symm (φ q) ∈ W₀ := (hW_sub_S q hq).2
    rwa [φ.left_inv hq.1] at hmem
  let f : M → ℝ := fun q ↦ f_e (ψ q)
  let Y : (q : M) → TangentSpace I q :=
    fun q ↦ mfderiv 𝓘(ℝ, E) I φ.symm (φ q) (Φ (Y_e (ψ q)))
  have hφ_cd : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source := by
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  have hψ_cd : ContMDiffOn I 𝓘(ℝ, ℝ × E') ∞ ψ φ.source :=
    ((Φ.symm.toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const)).contMDiff).comp_contMDiffOn hφ_cd
  have hf_cd_W : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f W :=
    (contMDiffOn_iff_contDiffOn.mpr hf_cd).comp ((hψ_cd.of_le (by norm_num)).mono inter_subset_left)
      fun _ hq ↦ hq.2
  have hY_cont : ContinuousOn (fun q ↦ (TotalSpace.mk' E q (Y q) : TangentBundle I M)) W := by
    have hYe_cont : ContinuousOn Y_e (ball (0 : ℝ × E') r) := hYe_lip.continuousOn
    let V_E : M → E := fun q ↦ Φ (Y_e (ψ q))
    have hVE_cont : ContinuousOn V_E W :=
      Φ.continuous.comp_continuousOn
        (hYe_cont.comp (hψ_cont.mono inter_subset_left) fun _ hq ↦ hq.2)
    have hlift_cont : ContinuousOn
        (fun q ↦ (TotalSpace.mk' E (φ q) (V_E q) : TangentBundle 𝓘(ℝ, E) E)) W := by
      have hpair : ContinuousOn (fun q : M ↦ (φ q, V_E q)) W :=
        (hφ_cont.mono inter_subset_left).prodMk hVE_cont
      have hhomeo : ContinuousOn
          (fun q ↦ (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm (φ q, V_E q)) W :=
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp_continuousOn hpair
      exact hhomeo.congr fun q _ ↦ by
        change (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm (φ q, V_E q) =
          TotalSpace.mk' E (φ q) (V_E q)
        apply (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).injective
        rw [Homeomorph.apply_symm_apply, tangentBundleModelSpaceHomeomorph_coe]
        rfl
    have htm_symm : ContinuousOn (tangentMapWithin 𝓘(ℝ, E) I φ.symm φ.target)
        (Bundle.TotalSpace.proj ⁻¹' φ.target) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffOn_tangentMapWithin (m := 0) (by norm_num)
        (isOpen_extChartAt_target p).uniqueMDiffOn).continuousOn
    have hcomp := htm_symm.comp hlift_cont fun q hq ↦ by
      rw [mem_preimage]; exact φ.map_source hq.1
    refine hcomp.congr fun q hq ↦ ?_
    have hz_t : φ q ∈ φ.target := φ.map_source hq.1
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (φ q) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) p).mdifferentiableOn (by norm_num)).mdifferentiableAt
        ((isOpen_extChartAt_target p).mem_nhds hz_t)
    refine TotalSpace.ext (φ.left_inv hq.1).symm (heq_iff_eq.mpr ?_)
    change mfderiv 𝓘(ℝ, E) I φ.symm (φ q) (V_E q) =
      mfderivWithin 𝓘(ℝ, E) I φ.symm φ.target (φ q) (V_E q)
    exact DFunLike.congr_fun (mfderivWithin_eq_mfderiv
      ((isOpen_extChartAt_target p).uniqueMDiffOn _ hz_t) hmd_symm).symm (V_E q)
  have hY_repr : ∀ q ∈ W, ∃ h : Fin m → ℝ, (∑ i : Fin m, h i ^ 2 = 1) ∧
      Y q = ∑ i : Fin m, h i • Xtilde i q ∧
      ∀ i : Fin m, h i = mvfderiv I f q (Xtilde i q) := fun q hq ↦ by
    obtain ⟨h, hh_sq, hYe_eq, hh_eq⟩ := hYe_spec (ψ q) hq.2
    have hφ_sub : φ p + Φ (ψ q) = φ q := by
      have : Φ (ψ q) = φ q - φ p := Φ.apply_symm_apply _
      rw [this]; abel
    have hXc_q : ∀ i : Fin m,
        X_chart i (ψ q) = Φ.symm (mfderiv I 𝓘(ℝ, E) φ q (Xtilde i q)) := fun i ↦ by
      dsimp only [X_chart]
      rw [hφ_sub, chartPullbackVF_apply, ← hφ_eq, φ.left_inv hq.1]
    let L_q : (ℝ × E') →L[ℝ] TangentSpace I q :=
      (ContinuousLinearMap.id ℝ (TangentSpace I q)).comp
        ((mfderiv 𝓘(ℝ, E) I φ.symm (φ q)).comp Φ.toContinuousLinearMap)
    have hL_Xc : ∀ i : Fin m, L_q (X_chart i (ψ q)) = Xtilde i q := fun i ↦ by
      let ui : E := mfderiv I 𝓘(ℝ, E) φ q (Xtilde i q)
      have h1 : Φ (X_chart i (ψ q)) = ui := by
        rw [hXc_q i]
        exact Φ.apply_symm_apply ui
      change mfderiv 𝓘(ℝ, E) I φ.symm (φ q) (Φ (X_chart i (ψ q))) = Xtilde i q
      rw [h1]
      exact DFunLike.congr_fun (mfderiv_extChartAt_symm_comp_mfderiv_extChartAt p hq.1)
        (Xtilde i q)
    have hYq : Y q = ∑ i : Fin m, h i • Xtilde i q := by
      change L_q (Y_e (ψ q)) = _
      rw [hYe_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hL_Xc i]
    have hf_mfd : mvfderiv I f q =
        (Λ_e (ψ q)).comp (Φ.symm.toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, E) φ q)) := by
      have hψ_md : MDifferentiableAt I 𝓘(ℝ, ℝ × E') ψ q :=
        (hψ_cd.mdifferentiableOn (by norm_num)).mdifferentiableAt
          ((isOpen_extChartAt_source p).mem_nhds hq.1)
      have hψ_mfd : mfderiv I 𝓘(ℝ, ℝ × E') ψ q =
          Φ.symm.toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, E) φ q) := by
        have hφ_md : MDifferentiableAt I 𝓘(ℝ, E) φ q :=
          (hφ_cd.mdifferentiableOn (by norm_num)).mdifferentiableAt
            ((isOpen_extChartAt_source p).mem_nhds hq.1)
        have hlin_fd : HasFDerivAt (fun z : E ↦ Φ.symm (z - φ p))
            Φ.symm.toContinuousLinearMap (φ q) := by
          have hc := Φ.symm.toContinuousLinearMap.hasFDerivAt.comp (φ q)
            ((hasFDerivAt_id (φ q)).sub_const (φ p))
          rwa [ContinuousLinearMap.comp_id] at hc
        exact (hlin_fd.hasMFDerivAt.comp q hφ_md.hasMFDerivAt).mfderiv
      have hf_comp : HasMFDerivAt I 𝓘(ℝ, ℝ) f q
          ((Λ_e (ψ q)).comp (mfderiv I 𝓘(ℝ, ℝ × E') ψ q)) :=
        (hΛ_fd (ψ q) hq.2).hasMFDerivAt.comp q hψ_md.hasMFDerivAt
      change mfderiv I 𝓘(ℝ, ℝ) f q = _
      rw [hf_comp.mfderiv, hψ_mfd]
    refine ⟨h, hh_sq, hYq, fun i ↦ ?_⟩
    rw [hh_eq i, hXc_q i, hf_mfd]
    rfl
  have hX_mem : ∀ q ∈ W, ∀ i : Fin m, Xtilde i q ∈ Δ q := fun q hq i ↦ by
    rw [← hFrame.span_eq (hW_W₀ hq)]; exact Submodule.subset_span ⟨i, rfl⟩
  have hY_mem : ∀ q ∈ W, Y q ∈ Δ q := fun q hq ↦ by
    obtain ⟨h, _, hYq, _⟩ := hY_repr q hq
    rw [hYq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hX_mem q hq i)
  have hnorm_sum : ∀ q (hq : q ∈ W) (c : Fin m → ℝ)
      (hc_mem : ∑ i : Fin m, c i • Xtilde i q ∈ Δ q),
      g q ⟨∑ i : Fin m, c i • Xtilde i q, hc_mem⟩
        ⟨∑ i : Fin m, c i • Xtilde i q, hc_mem⟩ = ∑ i : Fin m, c i ^ 2 := by
    intro q hq c hc_mem
    have hsub : (⟨∑ i : Fin m, c i • Xtilde i q, hc_mem⟩ : Δ q) =
        ∑ i : Fin m, c i • ⟨Xtilde i q, hX_mem q hq i⟩ := by
      apply Subtype.ext; simp
    rw [hsub]
    simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∑ j : Fin m, c j * (c i * g q ⟨Xtilde i q, hX_mem q hq i⟩
        ⟨Xtilde j q, hX_mem q hq j⟩) = c i * c i := by
      have hterm : ∀ j : Fin m, c j * (c i * g q ⟨Xtilde i q, hX_mem q hq i⟩
          ⟨Xtilde j q, hX_mem q hq j⟩) = if j = i then c i * c i else 0 := fun j ↦ by
        rw [hXt_orth i j q (hW_W₀ hq) (hX_mem q hq i) (hX_mem q hq j)]
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
      simp [hterm]
    rw [hinner, sq]
  refine ⟨W, f, Y, hW_open, hp_W, hf_cd_W, hY_cont, hY_mem, ?_, ?_⟩
  · intro q hq v hv
    have hv_span : v ∈ Submodule.span ℝ (Set.range (fun i ↦ Xtilde i q)) := by
      rwa [hFrame.span_eq (hW_W₀ hq)]
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
    obtain ⟨c, rfl⟩ := hv_span
    obtain ⟨h, hh_sq, _, hh_mfd⟩ := hY_repr q hq
    have hmfd : mvfderiv I f q (∑ i : Fin m, c i • Xtilde i q) = ∑ i : Fin m, c i * h i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, hh_mfd i]
    have hnorm : subRiemNorm g q ⟨∑ i : Fin m, c i • Xtilde i q, hv⟩ =
        Real.sqrt (∑ i : Fin m, c i ^ 2) := by
      rw [subRiemNorm_apply, hnorm_sum q hq c hv]
    rw [hmfd, hnorm]
    exact abs_fin_sum_mul_le_norm c h hh_sq
  · intro q hq hYq_mem
    obtain ⟨h, hh_sq, hYq_eq, hh_mfd⟩ := hY_repr q hq
    have h1 : mvfderiv I f q (Y q) = 1 := by
      rw [hYq_eq, map_sum]
      have hterm : ∀ i : Fin m, mvfderiv I f q (h i • Xtilde i q) = h i ^ 2 := fun i ↦ by
        rw [map_smul, smul_eq_mul, ← hh_mfd i, sq]
      simp only [hterm, hh_sq]
    have h2 : subRiemNorm g q ⟨Y q, hYq_mem⟩ = 1 := by
      rw [subRiemNorm_apply]
      have hg1 : g q ⟨Y q, hYq_mem⟩ ⟨Y q, hYq_mem⟩ = 1 := by
        have hmem_sum : ∑ i : Fin m, h i • Xtilde i q ∈ Δ q := hYq_eq ▸ hYq_mem
        have heq_sub : (⟨Y q, hYq_mem⟩ : Δ q) = ⟨∑ i : Fin m, h i • Xtilde i q, hmem_sum⟩ :=
          Subtype.ext hYq_eq
        rw [heq_sub, hnorm_sum q hq h hmem_sum, hh_sq]
      rw [hg1, Real.sqrt_one]
    exact ⟨h1, h2⟩

end LocalCalibration

/-! ### 3. Integral Curves of Continuous Vector Fields on Open Sets -/

section IntegralCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Open-set version of `continuousOn_mvfderiv_extChartAt`: for any vector field `V` continuous on
an open set `U ⊆ M`, `q ↦ mvfderiv I (extChartAt I p) q (V q)` is continuous on
`U ∩ (extChartAt I p).source`. -/
theorem continuousOn_mvfderiv_extChartAt_of_continuousOn [IsManifold I ∞ M]
    (p : M) {U : Set M} (_hU : IsOpen U) {V : (q : M) → TangentSpace I q}
    (hV : ContinuousOn (fun q : M ↦ (TotalSpace.mk' E q (V q) : TangentBundle I M)) U) :
    ContinuousOn (fun q ↦ mvfderiv I (extChartAt I p) q (V q)) (U ∩ (extChartAt I p).source) := by
  have hopen : IsOpen (extChartAt I p).source := isOpen_extChartAt_source p
  have hcd : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I p) (extChartAt I p).source := by
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  have htm : ContinuousOn
      (tangentMapWithin I 𝓘(ℝ, E) (extChartAt I p) (extChartAt I p).source)
      (Bundle.TotalSpace.proj ⁻¹' (extChartAt I p).source) :=
    (hcd.contMDiffOn_tangentMapWithin (m := 0) (by norm_num) hopen.uniqueMDiffOn).continuousOn
  have hcomp : ContinuousOn
      (fun q ↦ tangentMapWithin I 𝓘(ℝ, E) (extChartAt I p) (extChartAt I p).source
        (TotalSpace.mk' E q (V q))) (U ∩ (extChartAt I p).source) :=
    htm.comp (hV.mono inter_subset_left) fun q hq ↦ by simpa [mem_preimage] using hq.2
  have hsnd : Continuous (fun z : TangentBundle 𝓘(ℝ, E) E ↦ z.2) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous
  refine (hsnd.comp_continuousOn hcomp).congr fun q hq ↦ ?_
  change mvfderiv I (extChartAt I p) q (V q) =
    mfderivWithin I 𝓘(ℝ, E) (extChartAt I p) (extChartAt I p).source q (V q)
  rw [mfderivWithin_eq_mfderiv (hopen.uniqueMDiffOn _ hq.2)
    ((hcd.mdifferentiableOn (by norm_num)).mdifferentiableAt (hopen.mem_nhds hq.2))]
  rfl

/-- Local Peano existence of `C¹` integral curves on an open neighborhood `V ∋ p` (`V ⊆ W`) for
any continuous vector field `Y` on an open set `W ∋ p`. -/
theorem exists_integral_curve_on_open [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M]
    (p : M) {W : Set M} (hW : IsOpen W) (hpW : p ∈ W)
    {Y : (q : M) → TangentSpace I q}
    (hY : ContinuousOn (fun q ↦ (TotalSpace.mk' E q (Y q) : TangentBundle I M)) W) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧ ∃ r₀ > 0,
      ∀ q ∈ V, ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ γ : ℝ → M, γ 0 = q ∧ MapsTo γ (Icc (-r) r) W ∧
          IsAbsContCurveOn I γ (-r) r ∧
          ∀ t ∈ Ioo (-r) r, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ curveVelocity I γ t = Y (γ t) := by
  let φ := extChartAt I p
  obtain ⟨ρ, hρ_targ, hρ_W⟩ := exists_contDiffBump_extChartAt_subset (I := I) hW hpW
  let z₀ : E := φ p
  let R₀ : ℝ := ρ.rOut
  have hR₀ : 0 < R₀ := ρ.rOut_pos
  let F_chart : E → E := fun z ↦ mvfderiv I φ (φ.symm z) (Y (φ.symm z))
  have hF_cont : ContinuousOn F_chart (closedBall z₀ R₀) := by
    have hmaps : MapsTo φ.symm (closedBall z₀ R₀) (W ∩ φ.source) := fun z hz ↦
      ⟨hρ_W ⟨z, hz, rfl⟩, φ.map_target (hρ_targ hz)⟩
    have hsymm_cont : ContinuousOn φ.symm (closedBall z₀ R₀) :=
      (contMDiffOn_extChartAt_symm (n := ∞) p).continuousOn.mono hρ_targ
    exact (continuousOn_mvfderiv_extChartAt_of_continuousOn p hW hY).comp hsymm_cont hmaps
  obtain ⟨M_F, hMF⟩ := (isCompact_closedBall z₀ R₀).exists_bound_of_continuousOn hF_cont
  let L_F : ℝ := max M_F 0 + 1
  have hLF_pos : 0 < L_F := by positivity
  let V : Set M := φ.source ∩ φ ⁻¹' ball z₀ (R₀ / 2)
  have hV_open : IsOpen V :=
    (continuousOn_extChartAt (I := I) (x := p)).isOpen_inter_preimage
      (isOpen_extChartAt_source p) isOpen_ball
  have hp_V : p ∈ V := ⟨mem_extChartAt_source p, mem_ball_self (by positivity)⟩
  have hV_W : V ⊆ W := fun q hq ↦ by
    have hmem : φ q ∈ closedBall z₀ R₀ :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hq.2)
    have hq_mem : φ.symm (φ q) ∈ W := hρ_W ⟨φ q, hmem, rfl⟩
    rwa [φ.left_inv hq.1] at hq_mem
  let r₀ : ℝ := R₀ / (4 * L_F)
  have hr₀_pos : 0 < r₀ := by positivity
  refine ⟨V, hV_open, hp_V, hV_W, r₀, hr₀_pos, fun q hq r hr0 hrr ↦ ?_⟩
  have hsub_cb : closedBall (φ q) (R₀ / 2) ⊆ closedBall z₀ R₀ := fun z hz ↦ by
    have h1 : dist (φ q) z₀ < R₀ / 2 := hq.2
    have h2 : dist z (φ q) ≤ R₀ / 2 := hz
    exact mem_closedBall.mpr ((dist_triangle z (φ q) z₀).trans (by linarith))
  have hmul : L_F * max (r - 0) (0 - (-r)) ≤ R₀ / 2 := by
    rw [sub_zero, zero_sub, neg_neg, max_self]
    calc L_F * r ≤ L_F * (R₀ / (4 * L_F)) := mul_le_mul_of_nonneg_left hrr.le hLF_pos.le
      _ = R₀ / 4 := by field_simp [hLF_pos.ne']
      _ ≤ R₀ / 2 := by linarith
  have hpeano := ODE.exists_eq_forall_mem_Ioo_hasDerivAt_of_continuousOn
    (f := fun (_ : ℝ) z ↦ F_chart z) (tmin := -r) (tmax := r) (t₀ := 0) (a := R₀ / 2)
    (L := L_F) (x₀ := φ q) ⟨by linarith, hr0.le⟩ (by positivity) hLF_pos.le hmul
    (hF_cont.comp continuousOn_snd fun _ hp ↦ hsub_cb hp.2)
    (fun _ _ z hz ↦ (hMF z (hsub_cb hz)).trans (by dsimp only [L_F]; linarith [le_max_left M_F 0]))
  obtain ⟨α, hα_cont, hα0, hα_ball, hα_deriv⟩ := hpeano
  let γ : ℝ → M := fun t ↦ φ.symm (α t)
  have hγ_0 : γ 0 = q := by dsimp only [γ]; rw [hα0]; exact φ.left_inv hq.1
  have hα_targ : ∀ t ∈ Icc (-r) r, α t ∈ φ.target := fun t ht ↦
    hρ_targ (hsub_cb (hα_ball t ht))
  have hγ_W : MapsTo γ (Icc (-r) r) W := fun t ht ↦
    hρ_W ⟨α t, hsub_cb (hα_ball t ht), rfl⟩
  have hγ_src : MapsTo γ (Icc (-r) r) (chartAt H p).source := fun t ht ↦ by
    have hs := φ.map_target (hα_targ t ht)
    simpa only [φ, extChartAt_source] using hs
  have hφγ : ∀ t ∈ Icc (-r) r, φ (γ t) = α t := fun t ht ↦ φ.right_inv (hα_targ t ht)
  have hγ_ac : IsAbsContCurveOn I γ (-r) r := by
    refine isAbsContCurveOn_of_chart_hasDerivAt (v := fun t ↦ F_chart (α t))
      (by linarith) (chart_mem_atlas H p) hγ_src ?_ ?_ ?_
    · exact hα_cont.continuousOn.congr fun t ht ↦ by
        change φ (γ t) = α t; exact hφγ t ht
    · intro t ht
      have hev : (chartAt H p).extend I ∘ γ =ᶠ[𝓝 t] α := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        change φ (γ τ) = α τ
        exact hφγ τ (Ioo_subset_Icc_self hτ)
      exact (hα_deriv t ht).congr_of_eventuallyEq hev
    · have hc : ContinuousOn (fun t ↦ F_chart (α t)) (Icc (-r) r) :=
        hF_cont.comp hα_cont.continuousOn fun t ht ↦ hsub_cb (hα_ball t ht)
      rw [← uIcc_of_le (by linarith : -r ≤ r)] at hc
      exact hc.intervalIntegrable
  refine ⟨γ, hγ_0, hγ_W, hγ_ac, fun t ht ↦ ?_⟩
  have hα_t : α t ∈ φ.target := hα_targ t (Ioo_subset_Icc_self ht)
  have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (α t) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).mdifferentiableOn (by norm_num)).mdifferentiableAt
      ((isOpen_extChartAt_target p).mem_nhds hα_t)
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    hsymm_md.comp t (hα_deriv t ht).differentiableAt.mdifferentiableAt
  refine ⟨hmd, ?_⟩
  have hcv := hsymm_md.curveVelocity_comp_mfderiv (hα_deriv t ht)
  change curveVelocity I γ t = mfderiv 𝓘(ℝ, E) I φ.symm (α t) (F_chart (α t)) at hcv
  rw [hcv]
  have hsrc_t : γ t ∈ φ.source := φ.map_target hα_t
  have hinv := mfderiv_extChartAt_symm_comp_mfderiv_extChartAt p hsrc_t
  rw [hφγ t (Ioo_subset_Icc_self ht)] at hinv
  exact DFunLike.congr_fun hinv (Y (γ t))

end IntegralCurves

end Papers.arxiv_2505_02790
