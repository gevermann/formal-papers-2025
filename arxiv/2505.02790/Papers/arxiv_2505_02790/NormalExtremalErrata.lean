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

public import Papers.arxiv_2505_02790.CurveCalculus

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Normal Extremal Characterization (`Theorem \ref{norm ext}`) and Source Discrepancy Witnesses

This module formalizes `Theorem \ref{norm ext}` (`QUINQUIES.tex:265-271`) and supplies compiling
genuine-carrier counterexamples and sharp repairs for the `Theorem \ref{norm ext}` errors
documented in `README.md#formalization-notes` (with the `Appendix A` regularity errata
formalized in `Papers/arxiv_2505_02790/AppendixErrata.lean`):

1. `norm_ext_forward` & `norm_ext_iff_repaired`: forward characterization of normal extremals,
   repaired kinetic energy `(1 / 2) * |q'(t)|_{q(t)}^2 = H(q(t), λ(t))`, constancy of speed,
   arclength iff `H = 1 / 2`, and the repaired equivalence including the adjoint ODE `λ' = -∂_q H`.
2. `counterexample_norm_ext_converse`: genuine-carrier `(ℝ × ℝ)` counterexample showing that
   `q'(t) = ∑ ⟨λ(t), X_i(q(t))⟩ X_i(q(t))` alone does not imply `IsNormalExtremalOn`.
3. `counterexample_norm_ext_missing_sq`: counterexample to `(1 / 2) * |q'(t)|_{q(t)} = H(q, λ)`
   (missing square at `QUINQUIES.tex:268`).

## Main declarations

- `Papers.arxiv_2505_02790.norm_ext_forward`
- `Papers.arxiv_2505_02790.norm_ext_iff_repaired`
- `Papers.arxiv_2505_02790.counterexample_norm_ext_converse`
- `Papers.arxiv_2505_02790.counterexample_norm_ext_missing_sq`

## Source correspondence

- `QUINQUIES.tex:265-271`
-/

public section

noncomputable section

open Bundle Filter InnerProductSpace Manifold MeasureTheory Metric Module Set TauCeti
open TauCeti.Manifold
open scoped ContDiff Manifold NNReal Real Topology

namespace Papers.arxiv_2505_02790

/-! ### 1. Forward Characterization and Repaired Equivalence for `Theorem \ref{norm ext}` -/

section NormalExtremalTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem mfderiv_extend_symm_comp_mfderiv_extend [I.Boundaryless] [IsManifold I ∞ M]
    {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) {y : M}
    (hy : y ∈ (e.extend I).source) :
    (mfderiv 𝓘(ℝ, E) I (e.extend I).symm ((e.extend I) y)).comp
      (mfderiv I 𝓘(ℝ, E) (e.extend I) y) = ContinuousLinearMap.id ℝ (TangentSpace I y) := by
  let z : E := (e.extend I) y
  have hz : z ∈ (e.extend I).target := (e.extend I).map_source hy
  have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (e.extend I) (e.extend I).source := by
    rw [e.extend_source]; exact e.contMDiffOn_extend (IsManifold.subset_maximalAtlas (n := ∞) he)
  have h2 : ContMDiffOn 𝓘(ℝ, E) I ∞ (e.extend I).symm (e.extend I).target := by
    rw [e.extend_target, ← I.image_eq]
    exact contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas (n := ∞) he)
  have hopen_src : IsOpen (e.extend I).source := by rw [e.extend_source]; exact e.open_source
  have hopen_trg : IsOpen (e.extend I).target := by
    rw [e.extend_target, I.range_eq_univ, inter_univ]
    exact e.open_target.preimage I.continuous_symm
  have hm1 : MDifferentiableAt I 𝓘(ℝ, E) (e.extend I) y :=
    (h1.mdifferentiableOn (by norm_num)).mdifferentiableAt (hopen_src.mem_nhds hy)
  have hm2 : MDifferentiableAt 𝓘(ℝ, E) I (e.extend I).symm z :=
    (h2.mdifferentiableOn (by norm_num)).mdifferentiableAt (hopen_trg.mem_nhds hz)
  have hcomp : HasMFDerivAt I I ((e.extend I).symm ∘ (e.extend I)) y
      ((mfderiv 𝓘(ℝ, E) I (e.extend I).symm z).comp (mfderiv I 𝓘(ℝ, E) (e.extend I) y)) :=
    hm2.hasMFDerivAt.comp y hm1.hasMFDerivAt
  have heq : (e.extend I).symm ∘ (e.extend I) =ᶠ[𝓝 y] id := by
    filter_upwards [hopen_src.mem_nhds hy] with w hw
    exact (e.extend I).left_inv hw
  have hid : HasMFDerivAt I I ((e.extend I).symm ∘ (e.extend I)) y
      (ContinuousLinearMap.id ℝ (TangentSpace I y)) :=
    (hasMFDerivAt_id (I := I) y).congr_of_eventuallyEq heq
  exact hcomp.mfderiv.symm.trans hid.mfderiv

private theorem continuousOn_mvfderiv_extend [IsManifold I ∞ M]
    {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) {V : (q : M) → TangentSpace I q}
    (hV : Continuous (fun q : M ↦ (TotalSpace.mk' E q (V q) : TangentBundle I M))) :
    ContinuousOn (fun q ↦ mvfderiv I (e.extend I) q (V q)) e.source := by
  have hopen : IsOpen (e.extend I).source := by rw [e.extend_source]; exact e.open_source
  have hcd : ContMDiffOn I 𝓘(ℝ, E) ∞ (e.extend I) (e.extend I).source := by
    rw [e.extend_source]; exact e.contMDiffOn_extend (IsManifold.subset_maximalAtlas (n := ∞) he)
  have htm : ContinuousOn
      (tangentMapWithin I 𝓘(ℝ, E) (e.extend I) (e.extend I).source)
      (Bundle.TotalSpace.proj ⁻¹' (e.extend I).source) :=
    (hcd.contMDiffOn_tangentMapWithin (m := 0) (by norm_num) hopen.uniqueMDiffOn).continuousOn
  have hcomp : ContinuousOn
      (fun q ↦ tangentMapWithin I 𝓘(ℝ, E) (e.extend I) (e.extend I).source
        (TotalSpace.mk' E q (V q))) e.source :=
    htm.comp hV.continuousOn fun q hq ↦ by simpa [mem_preimage, e.extend_source] using hq
  have hsnd : Continuous (fun z : TangentBundle 𝓘(ℝ, E) E ↦ z.2) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous
  refine (hsnd.comp_continuousOn hcomp).congr fun q hq ↦ ?_
  have hq' : q ∈ (e.extend I).source := by rw [e.extend_source]; exact hq
  change mvfderiv I (e.extend I) q (V q) =
    mfderivWithin I 𝓘(ℝ, E) (e.extend I) (e.extend I).source q (V q)
  rw [mfderivWithin_eq_mfderiv (hopen.uniqueMDiffOn _ hq')
    ((hcd.mdifferentiableOn (by norm_num)).mdifferentiableAt (hopen.mem_nhds hq'))]
  rfl

private theorem continuousOn_fin_sum_local {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] {m : ℕ} {f : Fin m → α → β}
    {s : Set α} (hf : ∀ j, ContinuousOn (f j) s) :
    ContinuousOn (fun x ↦ ∑ j : Fin m, f j x) s := by
  classical
  have hsum : ∀ F : Finset (Fin m), ContinuousOn (fun x ↦ ∑ j ∈ F, f j x) s := fun F ↦
    Finset.induction_on F (by simp [continuousOn_const]) fun a F ha ih ↦ by
      simp only [Finset.sum_insert ha]
      exact show ContinuousOn (fun x ↦ f a x + ∑ j ∈ F, f j x) s from (hf a).add ih
  exact hsum Finset.univ

private theorem normSq_orthonormal_sum {m : ℕ} {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ}
    {X : Fin m → (p : M) → TangentSpace I p}
    (hX_mem : ∀ i p, X i p ∈ Δ p)
    (hX_orth : ∀ (p : M) (i j : Fin m) (hi : X i p ∈ Δ p) (hj : X j p ∈ Δ p),
      g p ⟨X i p, hi⟩ ⟨X j p, hj⟩ = if i = j then 1 else 0)
    (p : M) (c : Fin m → ℝ) (hc_mem : ∑ i : Fin m, c i • X i p ∈ Δ p) :
    g p ⟨∑ i : Fin m, c i • X i p, hc_mem⟩ ⟨∑ i : Fin m, c i • X i p, hc_mem⟩ =
      ∑ i : Fin m, c i ^ 2 := by
  have hsub : (⟨∑ i : Fin m, c i • X i p, hc_mem⟩ : Δ p) =
      ∑ i : Fin m, c i • ⟨X i p, hX_mem i p⟩ := by
    apply Subtype.ext; simp
  rw [hsub]
  simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∑ j : Fin m, c j * (c i * g p ⟨X i p, hX_mem i p⟩ ⟨X j p, hX_mem j p⟩) =
      c i * c i := by
    have hterm : ∀ j : Fin m, c j * (c i * g p ⟨X i p, hX_mem i p⟩ ⟨X j p, hX_mem j p⟩) =
        if j = i then c i * c i else 0 := fun j ↦ by
      rw [hX_orth p i j (hX_mem i p) (hX_mem j p)]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
    simp [hterm]
  rw [hinner, sq]

private theorem subinterval_hamiltonian_eq [I.Boundaryless] [IsManifold I ∞ M]
    {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {γ : ℝ → CotangentBundle I M} {e : OpenPartialHomeomorph M H} {c d : ℝ}
    (he : e ∈ atlas H M) (hmaps : MapsTo (fun t ↦ (γ t).proj) (Icc c d) e.source)
    (hExt : TauCeti.IsNormalSubRiemannianExtremalOn (fun i ↦ chartPullbackVF I e (X i))
      (cotangentChartCurve I e γ).1 (cotangentChartCurve I e γ).2 (Icc c d))
    {s t : ℝ} (hs : s ∈ Icc c d) (ht : t ∈ Icc c d) :
    srHamiltonian I X (γ s) = srHamiltonian I X (γ t) := by
  have heq : ∀ τ ∈ Icc c d,
      srHamiltonian I X (γ τ) =
        TauCeti.subRiemannianHamiltonian (fun i ↦ chartPullbackVF I e (X i))
          ((cotangentChartCurve I e γ).1 τ) ((cotangentChartCurve I e γ).2 τ) := fun τ hτ ↦ by
    rw [srHamiltonian_def, TauCeti.subRiemannianHamiltonian_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsrc : (γ τ).proj ∈ (e.extend I).source := by rw [e.extend_source]; exact hmaps hτ
    have hid := mfderiv_extend_symm_comp_mfderiv_extend he hsrc
    have hp_val : (cotangentChartCurve I e γ).2 τ
        (chartPullbackVF I e (X i) ((cotangentChartCurve I e γ).1 τ)) =
        (γ τ).2 (X i (γ τ).proj) := by
      rw [cotangentChartCurve_fst, cotangentChartCurve_snd, chartPullbackVF_apply,
        (e.extend I).left_inv hsrc]
      change (γ τ).2 (mfderiv 𝓘(ℝ, E) I (e.extend I).symm ((e.extend I) (γ τ).proj)
        (mfderiv I 𝓘(ℝ, E) (e.extend I) (γ τ).proj (X i (γ τ).proj))) = _
      congr 1
      exact DFunLike.congr_fun hid (X i (γ τ).proj)
    rw [hp_val]
  rw [heq s hs, heq t ht]
  exact hExt.subRiemannianHamiltonian_eq_of_convex (convex_Icc c d) hs ht

/-- **Forward characterization and repaired energy identity for `Theorem \ref{norm ext}`**
(`QUINQUIES.tex:265-271`): along any normal extremal `γ = (q, λ) : [a, b] → T^* M` with
continuous base curve `q` for an orthonormal frame `X`:
1. `q` is `C^{1,1}`-admissible on `[a, b]`;
2. `q'(t) = ∑ i, ⟨λ(t), X_i(q(t))⟩ X_i(q(t))` on `(a, b)`;
3. `H(q(t), λ(t))` is constant on `[a, b]`;
4. `(1 / 2) * |q'(t)|_{q(t)}^2 = H(q(t), λ(t))` on `(a, b)` (fixing the missing square at
   `QUINQUIES.tex:268`);
5. for `a < b`, `q` is arclength-parametrized iff `H ≡ 1 / 2` on `[a, b]`. -/
theorem norm_ext_forward [I.Boundaryless] [IsManifold I ∞ M]
    {m : ℕ} {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} (hg : IsC11SubRiemannian I m Δ g)
    {X : Fin m → (p : M) → TangentSpace I p}
    (hX_cont : ∀ i, Continuous (fun p : M ↦ (TotalSpace.mk' E p (X i p) : TangentBundle I M)))
    (hX_mem : ∀ i p, X i p ∈ Δ p)
    (hX_orth : ∀ (p : M) (i j : Fin m) (hi : X i p ∈ Δ p) (hj : X j p ∈ Δ p),
      g p ⟨X i p, hi⟩ ⟨X j p, hj⟩ = if i = j then 1 else 0)
    {γ : ℝ → CotangentBundle I M} {a b : ℝ}
    (hExt : IsNormalExtremalOn I X γ a b)
    (hq_cont : ContinuousOn (fun t ↦ (γ t).proj) (Icc a b)) :
    let q : ℝ → M := fun t ↦ (γ t).proj
    IsC11AdmissibleCurveOn I Δ q a b ∧
    (∀ t ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ, ℝ) I q t ∧
      curveVelocity I q t = ∑ i : Fin m, (γ t).2 (X i (q t)) • X i (q t)) ∧
    (∀ s t : ℝ, s ∈ Icc a b → t ∈ Icc a b →
      srHamiltonian I X (γ s) = srHamiltonian I X (γ t)) ∧
    (∀ t ∈ Ioo a b, ∀ (hv : curveVelocity I q t ∈ Δ (q t)),
      (1 / 2 : ℝ) * (subRiemNorm g (q t) ⟨curveVelocity I q t, hv⟩) ^ 2 =
        srHamiltonian I X (γ t)) ∧
    (a < b →
      ((∀ t ∈ Ioo a b, ∀ (hv : curveVelocity I q t ∈ Δ (q t)),
        subRiemNorm g (q t) ⟨curveVelocity I q t, hv⟩ = 1) ↔
      (∀ t ∈ Icc a b, srHamiltonian I X (γ t) = 1 / 2))) := by
  intro q
  rw [isNormalExtremalOn_iff] at hExt
  have hvel : ∀ t ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ, ℝ) I q t ∧
      curveVelocity I q t = ∑ i : Fin m, (γ t).2 (X i (q t)) • X i (q t) := by
    intro t ht
    let e := chartAt H (q t)
    have he : e ∈ atlas H M := chart_mem_atlas H (q t)
    have hqt_src : q t ∈ e.source := mem_chart_source H (q t)
    have hq_nhds : q ⁻¹' e.source ∈ 𝓝 t :=
      (hq_cont.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds ht)
        Ioo_subset_Icc_self)).preimage_mem_nhds (e.open_source.mem_nhds hqt_src)
    have hcc : Icc t t ⊆ Icc a b := by
      intro τ hτ; rw [mem_Icc] at hτ; have hte : τ = t := le_antisymm hτ.2 hτ.1
      subst hte; exact Ioo_subset_Icc_self ht
    have hmaps_tt : MapsTo q (Icc t t) e.source := fun τ hτ ↦ by
      rw [mem_Icc] at hτ; have hte : τ = t := le_antisymm hτ.2 hτ.1
      subst hte; exact hqt_src
    have hloc_ext := hExt.2 e he t t le_rfl hcc hmaps_tt t ⟨le_rfl, le_rfl⟩
    obtain ⟨hx_diff, _, _, hdx, _⟩ := hloc_ext
    have hsrc_ext : q t ∈ (e.extend I).source := by rw [e.extend_source]; exact hqt_src
    have hsymm_cd : ContMDiffOn 𝓘(ℝ, E) I ∞ (e.extend I).symm (e.extend I).target := by
      rw [e.extend_target, ← I.image_eq]
      exact contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas (n := ∞) he)
    have hopen_trg : IsOpen (e.extend I).target := by
      rw [e.extend_target, I.range_eq_univ, inter_univ]
      exact e.open_target.preimage I.continuous_symm
    have hxt_eq : (cotangentChartCurve I e γ).1 t = (e.extend I) (q t) :=
      cotangentChartCurve_fst I e γ t
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I (e.extend I).symm
        ((cotangentChartCurve I e γ).1 t) := by
      rw [hxt_eq]
      exact (hsymm_cd.mdifferentiableOn (by norm_num)).mdifferentiableAt
        (hopen_trg.mem_nhds ((e.extend I).map_source hsrc_ext))
    have heq_q : (e.extend I).symm ∘ (cotangentChartCurve I e γ).1 =ᶠ[𝓝 t] q := by
      filter_upwards [hq_nhds] with τ hτ
      change (e.extend I).symm ((cotangentChartCurve I e γ).1 τ) = q τ
      rw [cotangentChartCurve_fst]
      exact (e.extend I).left_inv (by rw [e.extend_source]; exact hτ)
    have hmd_q : MDifferentiableAt 𝓘(ℝ, ℝ) I q t :=
      (hsymm_md.comp t hx_diff.mdifferentiableAt).congr_of_eventuallyEq heq_q.symm
    refine ⟨hmd_q, ?_⟩
    have hcv1 : curveVelocity I q t =
        curveVelocity I ((e.extend I).symm ∘ (cotangentChartCurve I e γ).1) t :=
      heq_q.symm.curveVelocity_eq
    have hcv2 := hsymm_md.curveVelocity_comp_mfderiv hx_diff.hasDerivAt
    let L_t : E →L[ℝ] TangentSpace I (q t) :=
      (ContinuousLinearMap.id ℝ (TangentSpace I (q t))).comp
        (mfderiv 𝓘(ℝ, E) I (e.extend I).symm ((cotangentChartCurve I e γ).1 t))
    have hcv3 : curveVelocity I ((e.extend I).symm ∘ (cotangentChartCurve I e γ).1) t =
        L_t (deriv (cotangentChartCurve I e γ).1 t) := hcv2
    rw [hcv1, hcv3, hdx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hid := mfderiv_extend_symm_comp_mfderiv_extend he hsrc_ext
    have hp_val : (cotangentChartCurve I e γ).2 t
        (chartPullbackVF I e (X i) ((cotangentChartCurve I e γ).1 t)) = (γ t).2 (X i (q t)) := by
      rw [cotangentChartCurve_fst, cotangentChartCurve_snd, chartPullbackVF_apply,
        (e.extend I).left_inv hsrc_ext]
      change (γ t).2 (mfderiv 𝓘(ℝ, E) I (e.extend I).symm ((e.extend I) (q t))
        (mfderiv I 𝓘(ℝ, E) (e.extend I) (q t) (X i (q t)))) = _
      congr 1
      exact DFunLike.congr_fun hid (X i (q t))
    rw [hp_val, map_smul]
    congr 1
    have h_eq : ∀ z : E, z = (e.extend I) (q t) →
        ∀ L : E →L[ℝ] TangentSpace I (q t),
          (∀ w : E, L w = mfderiv 𝓘(ℝ, E) I (e.extend I).symm z w) →
          L (chartPullbackVF I e (X i) z) = X i (q t) := by
      rintro z rfl L hL
      rw [hL, chartPullbackVF_apply, (e.extend I).left_inv hsrc_ext]
      exact DFunLike.congr_fun hid (X i (q t))
    exact h_eq _ hxt_eq L_t fun _ ↦ rfl
  have hAC : IsAbsContCurveOn I q a b := by
    refine ⟨hExt.1, hq_cont, fun e he c d hcd hsub hmaps ↦ ?_⟩
    have hext_cd := hExt.2 e he c d hcd hsub hmaps
    let x := (cotangentChartCurve I e γ).1
    let p := (cotangentChartCurve I e γ).2
    have hx_cont : ContinuousOn ((e.extend I) ∘ q) (Icc c d) := by
      have he_cont : ContinuousOn (e.extend I) (e.extend I).source := by
        rw [e.extend_source]
        exact (e.contMDiffOn_extend (IsManifold.subset_maximalAtlas (n := ∞) he)).continuousOn
      exact he_cont.comp (hq_cont.mono hsub) fun t ht ↦ by rw [e.extend_source]; exact hmaps ht
    have hp_cont : ContinuousOn p (Icc c d) := fun t ht ↦
      (hext_cd t ht).2.1.continuousAt.continuousWithinAt
    let v : ℝ → E := fun t ↦ ∑ i : Fin m, p t (mvfderiv I (e.extend I) (q t) (X i (q t))) •
      mvfderiv I (e.extend I) (q t) (X i (q t))
    have hv_cont : ContinuousOn v (Icc c d) := continuousOn_fin_sum_local fun i ↦ by
      have hvf : ContinuousOn (fun t ↦ mvfderiv I (e.extend I) (q t) (X i (q t))) (Icc c d) :=
        (continuousOn_mvfderiv_extend he (hX_cont i)).comp (hq_cont.mono hsub) hmaps
      exact (hp_cont.clm_apply hvf).smul hvf
    have hint : IntervalIntegrable v volume c d := by
      rw [← uIcc_of_le hcd] at hv_cont; exact hv_cont.intervalIntegrable
    have hdt_deriv : ∀ t ∈ Ioo c d, HasDerivAt ((e.extend I) ∘ q) (v t) t := fun t ht ↦ by
      have hmem := Ioo_subset_Icc_self ht
      have hdt := (hext_cd t hmem).1.hasDerivAt
      rw [(hext_cd t hmem).2.2.2.1] at hdt
      have hveq : (∑ i : Fin m, p t (chartPullbackVF I e (X i) (x t)) •
          chartPullbackVF I e (X i) (x t)) = v t := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsrc : (γ t).proj ∈ (e.extend I).source := by
          rw [e.extend_source]; exact hmaps hmem
        simp only [x, cotangentChartCurve_fst, chartPullbackVF_apply]
        rw [(e.extend I).left_inv hsrc]
        rfl
      have hxeq : x = (e.extend I) ∘ q := by funext τ; exact cotangentChartCurve_fst I e γ τ
      exact hxeq ▸ (hveq ▸ hdt)
    exact (isAbsContCurveOn_of_chart_hasDerivAt (v := v) hcd he hmaps hx_cont
      hdt_deriv hint).chart_absCont e he c d hcd Subset.rfl hmaps
  have hadm : IsC11AdmissibleCurveOn I Δ q a b := by
    refine ⟨hAC, ?_⟩
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨hmd, hcv⟩ := hvel t ht
    refine ⟨hmd, ?_⟩
    rw [hcv]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hX_mem i (q t))
  have hH_const : ∀ s t : ℝ, s ∈ Icc a b → t ∈ Icc a b →
      srHamiltonian I X (γ s) = srHamiltonian I X (γ t) := by
    obtain ⟨N, s, hs0, hslast, hsmono, hcov⟩ := exists_chart_subdivision I hExt.1 hq_cont
    have hseg : ∀ k : Fin N, ∀ u v : ℝ,
        u ∈ Icc (s k.castSucc) (s k.succ) → v ∈ Icc (s k.castSucc) (s k.succ) →
        srHamiltonian I X (γ u) = srHamiltonian I X (γ v) := fun k u v hu hv ↦ by
      obtain ⟨e, he, hsub_ab, hmaps⟩ := hcov k
      exact subinterval_hamiltonian_eq he hmaps
        (hExt.2 e he (s k.castSucc) (s k.succ) (hsmono (Fin.castSucc_le_succ k)) hsub_ab hmaps)
        hu hv
    have hprefix : ∀ k : ℕ, (hk : k ≤ N) →
        srHamiltonian I X (γ (s ⟨k, Nat.lt_succ_of_le hk⟩)) = srHamiltonian I X (γ a) := by
      intro k
      induction k with
      | zero =>
          intro _
          rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 from rfl, hs0]
      | succ k ih =>
          intro hk
          let kFin : Fin N := ⟨k, hk⟩
          have hstep := hseg kFin (s kFin.succ) (s kFin.castSucc)
            ⟨hsmono (Fin.castSucc_le_succ kFin), le_rfl⟩
            ⟨le_rfl, hsmono (Fin.castSucc_le_succ kFin)⟩
          exact hstep.trans (ih (Nat.le_of_succ_le hk))
    have hto_a : ∀ t ∈ Icc a b, srHamiltonian I X (γ t) = srHamiltonian I X (γ a) := fun t ht ↦ by
      by_cases hN0 : N = 0
      · subst hN0
        have hba : b = a := hslast.symm.trans hs0
        have hta : t = a := le_antisymm (ht.2.trans hba.le) ht.1
        subst hta; rfl
      · have hunion : Icc a b = ⋃ k : Fin N, Icc (s k.castSucc) (s k.succ) := by
          rw [← hs0, ← hslast]; exact (iUnion_subdivision_Icc hsmono (Nat.pos_of_ne_zero hN0)).symm
        rw [hunion, mem_iUnion] at ht
        obtain ⟨k, hk_mem⟩ := ht
        exact (hseg k t (s k.castSucc) hk_mem ⟨le_rfl, hsmono (Fin.castSucc_le_succ k)⟩).trans
          (hprefix k.1 k.2.le)
    intro u v hu hv
    exact (hto_a u hu).trans (hto_a v hv).symm
  have henergy : ∀ t ∈ Ioo a b, ∀ (hv : curveVelocity I q t ∈ Δ (q t)),
      (1 / 2 : ℝ) * (subRiemNorm g (q t) ⟨curveVelocity I q t, hv⟩) ^ 2 =
        srHamiltonian I X (γ t) := fun t ht hv ↦ by
    obtain ⟨_, hcv⟩ := hvel t ht
    rw [subRiemNorm_sq hg]
    have hmem : ∑ i : Fin m, (γ t).2 (X i (q t)) • X i (q t) ∈ Δ (q t) := hcv ▸ hv
    have heq_sub : (⟨curveVelocity I q t, hv⟩ : Δ (q t)) =
        ⟨∑ i : Fin m, (γ t).2 (X i (q t)) • X i (q t), hmem⟩ := Subtype.ext hcv
    rw [heq_sub, normSq_orthonormal_sum hX_mem hX_orth (q t)]
    exact (srHamiltonian_apply I X (q t) (γ t).2).symm
  refine ⟨hadm, hvel, hH_const, henergy, fun hab ↦ ?_⟩
  constructor
  · intro harc t ht
    let t₀ : ℝ := (a + b) / 2
    have ht₀_oo : t₀ ∈ Ioo a b := by dsimp only [t₀]; exact ⟨by linarith [hab], by linarith [hab]⟩
    have hv₀ : curveVelocity I q t₀ ∈ Δ (q t₀) := by
      rw [(hvel t₀ ht₀_oo).2]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hX_mem i (q t₀))
    rw [hH_const t t₀ ht (Ioo_subset_Icc_self ht₀_oo), ← henergy t₀ ht₀_oo hv₀, harc t₀ ht₀_oo hv₀]
    norm_num
  · intro hhalf t ht hv
    have hsq : (subRiemNorm g (q t) ⟨curveVelocity I q t, hv⟩) ^ 2 = 1 := by
      have he := henergy t ht hv
      rw [hhalf t (Ioo_subset_Icc_self ht)] at he
      linarith
    have hnonneg : 0 ≤ subRiemNorm g (q t) ⟨curveVelocity I q t, hv⟩ :=
      subRiemNorm_nonneg g (q t) ⟨curveVelocity I q t, hv⟩
    nlinarith

/-- **Repaired equivalence for `Theorem \ref{norm ext}`**: a curve `γ = (q, λ) : [a, b] → T^* M`
with `ContinuousOn q (Icc a b)` is a normal extremal on `[a, b]` if and only if in every chart
subinterval mapped into `e.source`, `(x, p)` is differentiable with smooth pullback fields,
satisfies `x'(t) = ∑ ⟨λ(t), X_i(q(t))⟩ dφ(X_i(q(t)))`, **and** satisfies the adjoint equation
`p'(t)(w) = -∑ ⟨λ(t), X_i(q(t))⟩ p(t)(D(φ_* X_i)(x(t)) w)`. -/
theorem norm_ext_iff_repaired [I.Boundaryless] [IsManifold I ∞ M]
    {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {γ : ℝ → CotangentBundle I M} {a b : ℝ} :
    IsNormalExtremalOn I X γ a b ↔
      a ≤ b ∧ ∀ e ∈ atlas H M, ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc a b →
        MapsTo (fun t ↦ (γ t).proj) (Icc c d) e.source →
        let xp := cotangentChartCurve I e γ
        ∀ t ∈ Icc c d,
          DifferentiableAt ℝ xp.1 t ∧ DifferentiableAt ℝ xp.2 t ∧
          (∀ i, DifferentiableAt ℝ (chartPullbackVF I e (X i)) (xp.1 t)) ∧
          deriv xp.1 t = ∑ i : Fin m, (γ t).2 (X i (γ t).proj) •
            chartPullbackVF I e (X i) (xp.1 t) ∧
          ∀ w : E, deriv xp.2 t w = -∑ i : Fin m, (γ t).2 (X i (γ t).proj) *
            xp.2 t (fderiv ℝ (chartPullbackVF I e (X i)) (xp.1 t) w) := by
  rw [isNormalExtremalOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun e he ↦
    forall₄_congr fun c d _ _ ↦ forall_congr' fun hmaps ↦ ?_
  rw [TauCeti.isNormalSubRiemannianExtremalOn_iff]
  refine forall₂_congr fun t ht ↦ ?_
  have hsrc : (γ t).proj ∈ (e.extend I).source := by rw [e.extend_source]; exact hmaps ht
  have hid := mfderiv_extend_symm_comp_mfderiv_extend he hsrc
  have hpair : ∀ i : Fin m, (cotangentChartCurve I e γ).2 t
      (chartPullbackVF I e (X i) ((cotangentChartCurve I e γ).1 t)) =
      (γ t).2 (X i (γ t).proj) := fun i ↦ by
    rw [cotangentChartCurve_fst, cotangentChartCurve_snd, chartPullbackVF_apply,
      (e.extend I).left_inv hsrc]
    change (γ t).2 (mfderiv 𝓘(ℝ, E) I (e.extend I).symm ((e.extend I) (γ t).proj)
      (mfderiv I 𝓘(ℝ, E) (e.extend I) (γ t).proj (X i (γ t).proj))) = _
    congr 1
    exact DFunLike.congr_fun hid (X i (γ t).proj)
  simp only [hpair]

end NormalExtremalTheorem

/-! ### 2. Compiling Counterexamples for `README.md#formalization-notes` on `ℝ × ℝ` -/

section ErrataCounterexamples

/-- Standard constant orthonormal frame `∂₁, ∂₂` on `ℝ × ℝ`. -/
def stdPlanarFrame : Fin 2 → (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p
  | 0 => fun _ ↦ (1, 0)
  | 1 => fun _ ↦ (0, 1)

/-- Standard Euclidean metric on `T(ℝ × ℝ) = ⊤`. -/
def stdPlanarMetric (p : ℝ × ℝ) :
    (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) →ₗ[ℝ]
    (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ u.1.1 * v.1.1 + u.1.2 * v.1.2
      map_add' := fun v₁ v₂ ↦ by
        change u.1.1 * (v₁.1.1 + v₂.1.1) + u.1.2 * (v₁.1.2 + v₂.1.2) = _
        ring
      map_smul' := fun c v ↦ by
        change u.1.1 * (c * v.1.1) + u.1.2 * (c * v.1.2) =
          c * (u.1.1 * v.1.1 + u.1.2 * v.1.2)
        ring }
  map_add' u₁ u₂ := by
    ext v
    change (u₁.1.1 + u₂.1.1) * v.1.1 + (u₁.1.2 + u₂.1.2) * v.1.2 =
      (u₁.1.1 * v.1.1 + u₁.1.2 * v.1.2) + (u₂.1.1 * v.1.1 + u₂.1.2 * v.1.2)
    ring
  map_smul' c u := by
    ext v
    change (c * u.1.1) * v.1.1 + (c * u.1.2) * v.1.2 =
      c * (u.1.1 * v.1.1 + u.1.2 * v.1.2)
    ring

/-- **Erratum witness 1 (`QUINQUIES.tex:265-267`)**: on `ℝ × ℝ` with constant orthonormal frame
`X₀ = ∂₁, X₁ = ∂₂`, `(q(t), λ(t)) = ((t, t²), dx₁ + 2t dx₂)` satisfies
`q'(t) = ∑ ⟨λ(t), X_i(q(t))⟩ X_i(q(t))` with bounded controls, yet is **not** a normal extremal
because the adjoint equation `λ' = -∂_q H = 0` fails. -/
theorem counterexample_norm_ext_converse :
    let γ : ℝ → CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := fun t ↦
      TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) (t, t ^ 2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * t) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s ↦ (γ s).proj) t ∧
      curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun s ↦ (γ s).proj) t =
        ∑ i : Fin 2, (γ t).2 (stdPlanarFrame i (γ t).proj) • stdPlanarFrame i (γ t).proj) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2, |(γ t).2 (stdPlanarFrame i (γ t).proj)| ≤ 2) ∧
    ¬ IsNormalExtremalOn 𝓘(ℝ, ℝ × ℝ) stdPlanarFrame γ 0 1 := by
  intro γ
  refine ⟨fun t ↦ ?_, fun t ht i ↦ ?_, fun hExt ↦ ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ (s, s ^ 2)) (1, 2 * t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
        (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by change s ^ 2 = s * s; ring)).congr_deriv (by ring)
      exact (hasDerivAt_id' t).prodMk hsq
    refine ⟨hd.differentiableAt.mdifferentiableAt, ?_⟩
    rw [curveVelocity_eq_deriv]
    change deriv (fun s : ℝ ↦ (s, s ^ 2)) t = _
    rw [hd.deriv, Fin.sum_univ_two]
    dsimp only [γ, stdPlanarFrame]
    ext
    · change (1 : ℝ) = (1 + (2 * t) * 0) * 1 + (0 + (2 * t) * 1) * 0; ring
    · change 2 * t = (1 + (2 * t) * 0) * 0 + (0 + (2 * t) * 1) * 1; ring
  · fin_cases i
    · change |1 + (2 * t) * 0| ≤ 2; norm_num
    · change |0 + (2 * t) * 1| ≤ 2
      simp only [zero_add, mul_one]
      rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
  · rw [isNormalExtremalOn_iff] at hExt
    let e := chartAt (ℝ × ℝ) ((0 : ℝ), (0 : ℝ))
    have he_refl : e = OpenPartialHomeomorph.refl (ℝ × ℝ) := rfl
    have h0 := hExt.2 e (chart_mem_atlas (ℝ × ℝ) (0, 0)) 0 1 zero_le_one Subset.rfl
      (fun _ _ ↦ trivial) 0 ⟨le_rfl, zero_le_one⟩
    have hp_deriv : HasDerivAt (cotangentChartCurve 𝓘(ℝ, ℝ × ℝ) e γ).2
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
      have heq : (cotangentChartCurve 𝓘(ℝ, ℝ × ℝ) e γ).2 =
          fun t : ℝ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * t) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        funext t
        apply ContinuousLinearMap.ext; intro v
        rw [cotangentChartCurve_snd]
        have hsymm : ⇑(e.extend 𝓘(ℝ, ℝ × ℝ)).symm = id := by rw [he_refl]; rfl
        change (ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * t) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (e.extend 𝓘(ℝ, ℝ × ℝ)).symm _ v) = _
        rw [hsymm, mfderiv_id]
        rfl
      rw [heq]
      have hconst := hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      have hlin : HasDerivAt (fun t : ℝ ↦ (2 * t) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
        have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
        simpa using h2.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)
      exact (hconst.add hlin).congr_deriv (zero_add _)
    have hdp := h0.2.2.2.2 (0, 1)
    rw [hp_deriv.deriv] at hdp
    have hzero : ∀ i : Fin 2, fderiv ℝ (chartPullbackVF 𝓘(ℝ, ℝ × ℝ) e (stdPlanarFrame i))
        ((cotangentChartCurve 𝓘(ℝ, ℝ × ℝ) e γ).1 0) = 0 := fun i ↦ by
      have heq : chartPullbackVF 𝓘(ℝ, ℝ × ℝ) e (stdPlanarFrame i) =
          fun _ : ℝ × ℝ ↦ stdPlanarFrame i (0, 0) := by
        funext z
        rw [he_refl, chartPullbackVF_refl]
        fin_cases i <;> rfl
      rw [heq]
      exact (hasFDerivAt_const _ _).fderiv
    rw [Fin.sum_univ_two] at hdp
    dsimp only at hdp
    simp only [hzero, zero_apply, map_zero, mul_zero, add_zero, neg_zero] at hdp
    have h2 : ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), (1 : ℝ)) = 2 := by simp
    rw [h2] at hdp
    norm_num at hdp

/-- **Erratum witness 2 (`QUINQUIES.tex:268`)**: for `q(t) = (2t, 0)` and `λ(t) = 2 dx₁`,
`(q, λ)` is a genuine normal extremal on `ℝ × ℝ` with `(1/2) |q'(t)| = 1 ≠ 2 = H(q(t), λ(t))`,
refuting the missing-square identity in `Theorem \ref{norm ext}`. -/
theorem counterexample_norm_ext_missing_sq :
    let γ : ℝ → CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := fun t ↦
      TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) (2 * t, 0) ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
    IsNormalExtremalOn 𝓘(ℝ, ℝ × ℝ) stdPlanarFrame γ 0 1 ∧
    (1 / 2 : ℝ) * subRiemNorm stdPlanarMetric (γ 0).proj
      ⟨curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun t ↦ (γ t).proj) 0, Submodule.mem_top⟩ ≠
      srHamiltonian 𝓘(ℝ, ℝ × ℝ) stdPlanarFrame (γ 0) := by
  intro γ
  refine ⟨?_, ?_⟩
  · rw [isNormalExtremalOn_iff]
    refine ⟨zero_le_one, fun e he c d _ _ _ t _ ↦ ?_⟩
    obtain rfl : e = OpenPartialHomeomorph.refl (ℝ × ℝ) := by simpa using he
    have hq_deriv : HasDerivAt (fun s : ℝ ↦ ((2 * s : ℝ), (0 : ℝ))) (2, 0) t :=
      (((hasDerivAt_id t).const_mul 2).congr_deriv (by ring)).prodMk (hasDerivAt_const t 0)
    have hx_eq : (cotangentChartCurve 𝓘(ℝ, ℝ × ℝ) (OpenPartialHomeomorph.refl (ℝ × ℝ)) γ).1 =
        fun s : ℝ ↦ ((2 * s : ℝ), (0 : ℝ)) := by
      funext s; rw [cotangentChartCurve_fst]; rfl
    have hp_eq : (cotangentChartCurve 𝓘(ℝ, ℝ × ℝ) (OpenPartialHomeomorph.refl (ℝ × ℝ)) γ).2 =
        fun _ : ℝ ↦ ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
      funext s
      apply ContinuousLinearMap.ext; intro v
      rw [cotangentChartCurve_snd]
      change ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) id ((2 * s : ℝ), (0 : ℝ)) v) = _
      rw [mfderiv_id]; rfl
    have hcp : ∀ i : Fin 2,
        chartPullbackVF 𝓘(ℝ, ℝ × ℝ) (OpenPartialHomeomorph.refl (ℝ × ℝ)) (stdPlanarFrame i) =
          stdPlanarFrame i := fun i ↦ by
      funext z; exact chartPullbackVF_refl (stdPlanarFrame i) z
    refine ⟨by rw [hx_eq]; exact hq_deriv.differentiableAt,
      by rw [hp_eq]; exact differentiableAt_const _,
      fun i ↦ by
        dsimp only
        rw [hcp i]
        fin_cases i <;> exact differentiableAt_const _,
      ?_, ?_⟩
    · rw [hx_eq, hq_deriv.deriv, hp_eq, Fin.sum_univ_two]
      dsimp only
      rw [hcp 0, hcp 1]
      dsimp only [stdPlanarFrame]
      simp
    · intro w
      rw [hp_eq, deriv_const']
      simp only [zero_apply]
      have hf : ∀ i : Fin 2, fderiv ℝ (stdPlanarFrame i) (2 * t, (0 : ℝ)) = 0 := fun i ↦ by
        fin_cases i
        · exact (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) _).fderiv
        · exact (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) _).fderiv
      simp only [hcp, hx_eq, hf, zero_apply, map_zero, mul_zero, Finset.sum_const_zero, neg_zero]
  · have hq0 : HasDerivAt (fun s : ℝ ↦ (2 * s, (0 : ℝ))) (2, 0) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).congr_deriv (by ring)).prodMk (hasDerivAt_const 0 0)
    have hvel0 : curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun t ↦ (γ t).proj) 0 = (2, 0) := by
      rw [curveVelocity_eq_deriv]
      change deriv (fun s : ℝ ↦ (2 * s, (0 : ℝ))) 0 = (2, 0)
      rw [hq0.deriv]
    have hnorm : subRiemNorm stdPlanarMetric (γ 0).proj
        ⟨curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun t ↦ (γ t).proj) 0, Submodule.mem_top⟩ = 2 := by
      rw [subRiemNorm_apply]
      have hst : (⟨curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun t ↦ (γ t).proj) 0, Submodule.mem_top⟩ :
          (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) (γ 0).proj))) =
          ⟨(2, 0), Submodule.mem_top⟩ :=
        Subtype.ext hvel0
      rw [hst]
      change Real.sqrt ((2 : ℝ) * 2 + 0 * 0) = 2
      rw [show (2 * 2 + 0 * 0 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hH : srHamiltonian 𝓘(ℝ, ℝ × ℝ) stdPlanarFrame (γ 0) = 2 := by
      rw [srHamiltonian_def, Fin.sum_univ_two]
      dsimp only [γ, stdPlanarFrame]
      change (1 / 2 : ℝ) * (((2 : ℝ) * 1) ^ 2 + ((2 : ℝ) * 0) ^ 2) = 2
      norm_num
    rw [hnorm, hH]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2505_02790
