module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Olga Maleva, "Extreme non-differentiability of typical Lipschitz mappings",
arXiv:2504.04117, https://arxiv.org/abs/2504.04117 (published in Forum of Mathematics, Sigma 14
(2026) e93, DOI: 10.1017/fms.2026.10236). Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_2504_04117.Appendix
import Papers.arxiv_2504_04117.PrescribedDerivMap
import Papers.arxiv_2504_04117.SmoothApprox
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Prescribed-Derivative Lipschitz Mappings on Purely Unrectifiable Sets

This file formalizes Lemmas 4.5 and 4.6 of Section 4 of Michael Dymond and Olga Maleva, *Extreme
non-differentiability of typical Lipschitz mappings* (`arXiv:2504.04117v1`), building on Lemma 4.4
in `Papers/arxiv_2504_04117/PrescribedDerivMap.lean`.

## Main declarations

- `exists_c1_lipschitzOnWith_fderiv_sub_le`: `C¹`-smoothing of a Lipschitz mapping on a
  closed set `Q` whose derivative is within continuous `ξ` of `ψ • T` almost everywhere on an open
  subset `V ⊆ Q`, keeping `f = g` off `{y ∈ V | 0 < ξ y}`, `‖f x - g x‖ ≤ θ`, and
  `‖fderiv ℝ f x - ψ x • T‖ ≤ ξ x * (1 + θ)` everywhere on `V`.
- `exists_lipschitz_psi_c1_fderiv_sub_le`: cutoff-weighted prescribed-derivative
  construction for a compact purely `1`-unrectifiable set `E` and continuous weight
  `φ : X → [0, 1]`.

## Source correspondence

- `td25.tex` (`arXiv:2504.04117v1`):
  - `\label{lemma:C1_der_close_to_psiT}`:
    `exists_c1_lipschitzOnWith_fderiv_sub_le` (generalized by dropping the unused
    boundedness hypotheses on `ψ` and `ξ` over `V`).
  - `\label{lemma:psi}`: `exists_lipschitz_psi_c1_fderiv_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_04117

section PrescribedDerivHelpers

private lemma hasFDerivAt_zero_of_notMem_tsupport {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {x : X} (hx : x ∉ tsupport g) : HasFDerivAt g (0 : X →L[ℝ] Y) x :=
  (hasFDerivAt_const (0 : Y) x).congr_of_eventuallyEq <|
    Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun _ hz ↦
      image_eq_zero_of_notMem_tsupport hz

private lemma summable_half_pow_add (m : ℕ) :
    Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + m)) :=
  ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp_injective
    (add_left_injective m)).congr fun k ↦ by simp [Function.comp_apply]

private lemma tsum_half_pow_add (m : ℕ) :
    ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + m) = (2 : ℝ)⁻¹ ^ m * 2 := by
  have h0 : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k = 2 := by
    rw [tsum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)]; norm_num
  rw [show (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + m)) = fun k ↦ (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ k from
    funext fun k ↦ by rw [add_comm k m, pow_add], tsum_mul_left, h0]

private lemma ae_differentiableAt_of_lipschitzWith_mem_submodule {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : Submodule ℝ Y} [FiniteDimensional ℝ W]
    {g : X → Y} {K : ℝ≥0} (hg_lip : LipschitzWith K g) (hg_mem : ∀ x, g x ∈ W) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ g x := by
  let gW : X → W := fun x ↦ ⟨g x, hg_mem x⟩
  have hgW_lip : LipschitzWith K gW := LipschitzWith.of_dist_le_mul fun x y ↦ hg_lip.dist_le_mul x y
  filter_upwards [hgW_lip.ae_differentiableAt (μ := μ)] with x hx
  exact W.subtypeL.differentiableAt.comp x hx

end PrescribedDerivHelpers

section SmoothPrescribedDeriv

private lemma opNorm_subtypeL_comp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : Submodule ℝ Y} (L : X →L[ℝ] W) : ‖W.subtypeL.comp L‖ = ‖L‖ :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v ↦ by
    simpa using L.le_opNorm v)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (W.subtypeL.comp L)) fun v ↦ by
      simpa using (W.subtypeL.comp L).le_opNorm v)

private lemma exists_lipschitz_extension_to_submodule {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : Set X} {W : Submodule ℝ Y} [FiniteDimensional ℝ W]
    {g : X → Y} {Kg : ℝ≥0} (hg_lip : LipschitzOnWith Kg g Q) (hg_mem : ∀ x ∈ Q, g x ∈ W) :
    ∃ (gExt : X → W) (Kext : ℝ≥0),
      LipschitzWith Kext gExt ∧ ∀ x ∈ Q, W.subtypeL (gExt x) = g x := by
  classical
  let l := Module.finrank ℝ W
  let bW := Module.finBasis ℝ W
  let coord : Fin l → StrongDual ℝ W := fun i ↦ (bW.coord i).toContinuousLinearMap
  have hgiQ_lip : ∀ i : Fin l, LipschitzOnWith (‖coord i‖₊ * Kg)
      (fun x ↦ if hx : x ∈ Q then coord i ⟨g x, hg_mem x hx⟩ else 0) Q := fun i ↦
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simp only [hx, hy, dite_true, Real.dist_eq]
      rw [show coord i ⟨g x, hg_mem x hx⟩ - coord i ⟨g y, hg_mem y hy⟩ =
        coord i ⟨g x - g y, W.sub_mem (hg_mem x hx) (hg_mem y hy)⟩ by rw [← map_sub]; rfl]
      have hd := hg_lip.dist_le_mul x hx y hy; rw [dist_eq_norm] at hd
      exact ((coord i).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_eq (by push_cast; ring))
  choose gi hgi_lip hgi_eq using fun i ↦ (hgiQ_lip i).extend_real
  let gExt : X → W := fun x ↦ ∑ i : Fin l, gi i x • bW i
  let Kext : ℝ≥0 := ∑ i : Fin l, (‖coord i‖₊ * Kg) * ‖bW i‖₊
  refine ⟨gExt, Kext, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · rw [dist_eq_norm, show gExt x - gExt y = ∑ i : Fin l, (gi i x - gi i y) • bW i by
      simp only [gExt, ← Finset.sum_sub_distrib, sub_smul]]
    calc
      ‖∑ i : Fin l, (gi i x - gi i y) • bW i‖
          ≤ ∑ i : Fin l, ‖(gi i x - gi i y) • bW i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin l, ((‖coord i‖₊ * Kg : ℝ≥0) * dist x y) * ‖bW i‖ :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (by
              simpa [Real.dist_eq] using (hgi_lip i).dist_le_mul x y) (norm_nonneg _)
      _ = (Kext : ℝ) * dist x y := by
          simp only [Kext]; push_cast; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  · have hcoord : ∀ i : Fin l, gi i x = bW.coord i ⟨g x, hg_mem x hx⟩ := fun i ↦ by
      have h := hgi_eq i hx; simp only [hx, dite_true] at h; exact h.symm
    change W.subtypeL (gExt x) = g x
    rw [show gExt x = ⟨g x, hg_mem x hx⟩ from by
      dsimp [gExt]; simp_rw [hcoord]; exact bW.sum_repr ⟨g x, hg_mem x hx⟩]
    rfl

private lemma ae_fderiv_eq_of_eqOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q V : Set X} (hQ_closed : IsClosed Q) (hVQ : V ⊆ Q) (hV_open : IsOpen V)
    {W : Submodule ℝ Y} [FiniteDimensional ℝ W]
    {f g : X → Y} {Kf Kg : ℝ≥0} (hf_lip : LipschitzOnWith Kf f Q) (hg_lip : LipschitzOnWith Kg g Q)
    (hf_mem : ∀ x ∈ Q, f x ∈ W) (hg_mem : ∀ x ∈ Q, g x ∈ W) :
    ∀ᵐ x ∂(μ.restrict V), f x = g x → DifferentiableAt ℝ f x ∧
      DifferentiableAt ℝ g x ∧ fderiv ℝ f x = fderiv ℝ g x := by
  classical
  let fW : X → W := fun x ↦ if hx : x ∈ V then ⟨f x, hf_mem x (hVQ hx)⟩ else 0
  let gW : X → W := fun x ↦ if hx : x ∈ V then ⟨g x, hg_mem x (hVQ hx)⟩ else 0
  have hae_fg := ae_differentiableAt_and_fderiv_eq_of_locallyLipschitzOn (μ := μ)
    (f := fW) (g := gW) hV_open
    (fun _ _ ↦ ⟨Kf, V, self_mem_nhdsWithin, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      have hfa : fW a = ⟨f a, hf_mem a (hVQ ha)⟩ := by simp [fW, ha]
      have hfb : fW b = ⟨f b, hf_mem b (hVQ hb)⟩ := by simp [fW, hb]
      rw [hfa, hfb, Subtype.dist_eq, dist_eq_norm]
      simpa [dist_eq_norm] using hf_lip.dist_le_mul a (hVQ ha) b (hVQ hb)⟩)
    (fun _ _ ↦ ⟨Kg, V, self_mem_nhdsWithin, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      have hga : gW a = ⟨g a, hg_mem a (hVQ ha)⟩ := by simp [gW, ha]
      have hgb : gW b = ⟨g b, hg_mem b (hVQ hb)⟩ := by simp [gW, hb]
      rw [hga, hgb, Subtype.dist_eq, dist_eq_norm]
      simpa [dist_eq_norm] using hg_lip.dist_le_mul a (hVQ ha) b (hVQ hb)⟩)
  have hV_eq_meas : MeasurableSet {z ∈ V | fW z = gW z} := by
    rw [show {z ∈ V | fW z = gW z} = V ∩ {z ∈ Q | (f z, g z) ∈ {p : Y × Y | p.1 = p.2}} from by
      ext z; constructor
      · rintro ⟨hzV, hfg⟩
        exact ⟨hzV, hVQ hzV, by simpa [fW, gW, hzV, Subtype.ext_iff] using hfg⟩
      · rintro ⟨hzV, _, hz_eq⟩
        have hfg : f z = g z := hz_eq; exact ⟨hzV, by simp [fW, gW, hzV, hfg]⟩]
    exact hV_open.measurableSet.inter ((hf_lip.continuousOn.prodMk
      hg_lip.continuousOn).preimage_isClosed_of_isClosed hQ_closed isClosed_diagonal).measurableSet
  rw [ae_restrict_iff' hV_eq_meas] at hae_fg
  rw [ae_restrict_iff' hV_open.measurableSet]
  filter_upwards [hae_fg] with x hx_fg hxV hfgx
  obtain ⟨hfW_d, hgW_d, hfgW_fd⟩ := hx_fg ⟨hxV, by simp [fW, gW, hxV, hfgx]⟩
  have hf_eq : (fun z ↦ W.subtypeL (fW z)) =ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem (hV_open.mem_nhds hxV) fun z hz ↦ by simp [fW, hz]
  have hf_has : HasFDerivAt f (W.subtypeL.comp (fderiv ℝ fW x)) x :=
    (W.subtypeL.hasFDerivAt.comp x hfW_d.hasFDerivAt).congr_of_eventuallyEq hf_eq.symm
  have hg_eq : (fun z ↦ W.subtypeL (gW z)) =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (hV_open.mem_nhds hxV) fun z hz ↦ by simp [gW, hz]
  have hg_has : HasFDerivAt g (W.subtypeL.comp (fderiv ℝ gW x)) x :=
    (W.subtypeL.hasFDerivAt.comp x hgW_d.hasFDerivAt).congr_of_eventuallyEq hg_eq.symm
  exact ⟨hf_has.differentiableAt, hg_has.differentiableAt, by
    rw [hf_has.fderiv, hg_has.fderiv, hfgW_fd]⟩

/-- Given a Lipschitz mapping `g : X → W ⊆ Y` on a closed set `Q` whose derivative on an open
subset `V ⊆ Q` lies almost everywhere within a continuous nonnegative `ξ : V → [0, ∞)` of `ψ • T`,
and `θ > 0`, there exists a mapping `f : X → Y` Lipschitz on `Q` with values in `W` such that
`f = g` on `Q \ {y ∈ V | 0 < ξ y}`, `‖f x - g x‖ ≤ θ` on `Q`, `f` is `C¹` on `V`, and
`‖fderiv ℝ f x - ψ x • T‖ ≤ ξ x * (1 + θ)` everywhere on `V`. -/
theorem exists_c1_lipschitzOnWith_fderiv_sub_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q V : Set X} (hQ_closed : IsClosed Q) (hVQ : V ⊆ Q) (hV_open : IsOpen V)
    (T : X →L[ℝ] Y) {W : Submodule ℝ Y} [FiniteDimensional ℝ W]
    (hTW : LinearMap.range T.toLinearMap ≤ W)
    {g : X → Y} {Kg : ℝ≥0} (hg_lip : LipschitzOnWith Kg g Q) (hg_mem : ∀ x ∈ Q, g x ∈ W)
    {ψ ξ : X → ℝ} (hψ_cont : ContinuousOn ψ V)
    (hξ_cont : ContinuousOn ξ V) (hξ_nonneg : ∀ x ∈ V, 0 ≤ ξ x)
    {θ : ℝ} (hθ : 0 < θ)
    (hDg : ∀ᵐ x ∂(μ.restrict V), ‖fderiv ℝ g x - ψ x • T‖ ≤ ξ x) :
    ∃ (f : X → Y) (Kf : ℝ≥0),
      LipschitzOnWith Kf f Q ∧ (∀ x ∈ Q, f x ∈ W) ∧
      (∀ x ∈ Q \ {y ∈ V | 0 < ξ y}, f x = g x) ∧ (∀ x ∈ Q, ‖f x - g x‖ ≤ θ) ∧
      ContDiffOn ℝ 1 f V ∧ ∀ x ∈ V, ‖fderiv ℝ f x - ψ x • T‖ ≤ ξ x * (1 + θ) := by
  classical
  let U : Set X := {y ∈ V | 0 < ξ y}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx ↦ Filter.inter_mem
    (hV_open.mem_nhds hx.1) (((continuousWithinAt_iff_continuousAt (hV_open.mem_nhds hx.1)).mp
      (hξ_cont x hx.1)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hx.2))
  have hUV : U ⊆ V := fun _ hx ↦ hx.1; have hUQ : U ⊆ Q := hUV.trans hVQ
  obtain ⟨gExt, Kext, hgExt_lip, hgExt_eq⟩ := exists_lipschitz_extension_to_submodule hg_lip hg_mem
  let TW : X →L[ℝ] W := T.codRestrict W fun x ↦ hTW ⟨x, rfl⟩
  have hTW_comp : W.subtypeL.comp TW = T := by ext x; rfl
  have hneg_inv : μ.IsNegInvariant := ⟨by ext s _; rw [Measure.neg_apply]; simp⟩
  have hmp_sub : ∀ x : X, MeasurePreserving (fun t : X ↦ x - t) μ μ := fun x ↦ by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (MeasureTheory.measurePreserving_add_left μ x).comp ⟨measurable_neg, hneg_inv.neg_eq_self⟩
  have hgExt_weak : TauCeti.HasWeakFDerivOn μ ⊤ gExt (fderiv ℝ gExt) :=
    (hgExt_lip.locallyLipschitz.locallyLipschitzOn :
      LocallyLipschitzOn (⊤ : TopologicalSpace.Opens X) gExt).hasWeakFDerivOn_fderiv
  have hgExt_locInt : LocallyIntegrable gExt μ := hgExt_lip.continuous.locallyIntegrable
  have hDu_locInt : LocallyIntegrable (fderiv ℝ gExt) μ :=
    locallyIntegrableOn_univ.mp hgExt_weak.locallyIntegrableOn_deriv
  have hae_V_bound : ∀ᵐ y ∂μ, y ∈ V →
      DifferentiableAt ℝ gExt y ∧ ‖fderiv ℝ gExt y - ψ y • TW‖ ≤ ξ y := by
    rw [ae_restrict_iff' hV_open.measurableSet] at hDg
    filter_upwards [hgExt_lip.ae_differentiableAt (μ := μ), hDg] with y hy_diff hy_Dg hyV
    refine ⟨hy_diff, ?_⟩
    have hcomp_eq : W.subtypeL ∘ gExt =ᶠ[𝓝 y] g :=
      Filter.eventually_of_mem (hV_open.mem_nhds hyV) fun z hzV ↦ hgExt_eq z (hVQ hzV)
    have hfd_eq : W.subtypeL.comp (fderiv ℝ gExt y) = fderiv ℝ g y := by
      rw [← (W.subtypeL.hasFDerivAt.comp y hy_diff.hasFDerivAt).fderiv]; exact hcomp_eq.fderiv_eq
    rw [← opNorm_subtypeL_comp, show W.subtypeL.comp (fderiv ℝ gExt y - ψ y • TW) =
      fderiv ℝ g y - ψ y • T by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul, hfd_eq, hTW_comp]]
    exact hy_Dg hyV
  obtain ⟨φ, Lφ, hφ_smooth, hφ_lip, hφ_nn, hφ_supp, hφ_lf, hφ_sum⟩ :=
    exists_countable_smooth_lipschitz_partitionOfUnity hU_open
      (fun _ : PUnit ↦ hU_open) (fun _ hx ↦ mem_iUnion.mpr ⟨(), hx⟩)
  have hstep : ∀ k : ℕ, ∃ (Ak : Set X) (hk : X → Y) (θk : ℝ),
      IsOpen Ak ∧ tsupport (φ k) ⊆ Ak ∧ 0 < θk ∧ (1 + (Lφ k : ℝ)) * θk ≤ θ / 2 ^ (k + 2) ∧
      (∀ x ∈ tsupport (φ k), (Lφ k : ℝ) * θk ≤ (θ / 2) * ξ x * (2 : ℝ)⁻¹ ^ (k + 1)) ∧
      hk ∈ smoothLipschitzApprox g Ak θk ∧ LipschitzOnWith (max Kg Kext) hk Ak ∧
      (∀ x ∈ Ak, hk x ∈ W) ∧ ∀ x ∈ Ak, ‖fderiv ℝ hk x - ψ x • T‖ ≤ ξ x * (1 + θ / 2) := by
    intro k
    by_cases hne : (tsupport (φ k)).Nonempty
    · obtain ⟨δ₀, _, hδ₀_sub⟩ :=
        (hφ_supp k).1.exists_cthickening_subset_open hU_open (hφ_supp k).2.1
      let rk : ℝ := δ₀ / 3; have hrk_pos : 0 < rk := by positivity
      let Ck : Set X := Metric.cthickening (2 * rk) (tsupport (φ k))
      have hCk_sub : Ck ⊆ U :=
        (Metric.cthickening_mono (by dsimp [rk]; linarith) (tsupport (φ k))).trans hδ₀_sub
      have hCk_comp : IsCompact Ck := (hφ_supp k).1.cthickening
      obtain ⟨zmin, hzmin_mem, hzmin_le⟩ := hCk_comp.exists_isMinOn
        (hne.mono (Metric.self_subset_cthickening (tsupport (φ k))))
        (hξ_cont.mono (hCk_sub.trans hUV))
      let mk : ℝ := ξ zmin; have hmk_pos : 0 < mk := (hCk_sub hzmin_mem).2
      obtain ⟨δ₁, hδ₁_pos, hδ₁_bd⟩ := Metric.uniformContinuousOn_iff.mp
        (hCk_comp.uniformContinuousOn_of_continuous (hξ_cont.mono (hCk_sub.trans hUV)))
        ((θ / 4) * mk) (by positivity)
      obtain ⟨δ₂, hδ₂_pos, hδ₂_bd⟩ := Metric.uniformContinuousOn_iff.mp
        (hCk_comp.uniformContinuousOn_of_continuous (hψ_cont.mono (hCk_sub.trans hUV)))
        (((θ / 4) * mk) / (‖T‖ + 1)) (by positivity)
      let θk : ℝ := θ * min mk 1 / (2 ^ (k + 2) * (1 + (Lφ k : ℝ)))
      have hθk_pos : 0 < θk := by positivity
      let εk : ℝ := min (rk / 2) (min (min δ₁ δ₂) (θk / ((Kg : ℝ) + 1)))
      have hεk_pos : 0 < εk := by positivity
      let ρ : ContDiffBump (0 : X) := ⟨εk / 2, εk, half_pos hεk_pos, half_lt_self hεk_pos⟩
      let hk_raw : X → W := MeasureTheory.convolution (ρ.normed μ) gExt
        (ContinuousLinearMap.lsmul ℝ ℝ) μ
      let hk : X → Y := W.subtypeL ∘ hk_raw
      let Ak : Set X := Metric.thickening rk (tsupport (φ k))
      have hKk_Ak : tsupport (φ k) ⊆ Ak := Metric.self_subset_thickening hrk_pos _
      have hball_Ck : ∀ x ∈ Ak, Metric.ball x εk ⊆ Ck := fun x hx y hy ↦ by
        obtain ⟨z, hz_supp, hxz⟩ := Metric.mem_thickening_iff.mp hx
        have h1 := (Metric.mem_ball.mp hy).trans_le (min_le_left _ _ : εk ≤ rk / 2)
        exact Metric.thickening_subset_cthickening (2 * rk) (tsupport (φ k))
          (Metric.mem_thickening_iff.mpr ⟨z, hz_supp, (dist_triangle y x z).trans_lt (by linarith)⟩)
      have hx_Ck : ∀ x ∈ Ak, x ∈ Ck := fun x hx ↦ hball_Ck x hx (Metric.mem_ball_self hεk_pos)
      have hhk_lip_global : LipschitzWith Kext hk := LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [hk, dist_eq_norm] using (hgExt_lip.normed_convolution ρ).dist_le_mul x y
      have hhk_approx : ∀ x ∈ Ak, ‖hk x - g x‖ ≤ θk := fun x hx ↦ by
        have hxQ : x ∈ Q := hUQ (hCk_sub (hx_Ck x hx))
        have hdist_ball : ∀ y ∈ Metric.ball x ρ.rOut, dist (gExt y) (gExt x) ≤ θk := fun y hy ↦ by
          have hyQ : y ∈ Q := hUQ (hCk_sub (hball_Ck x hx (by simpa [ρ] using hy)))
          rw [show dist (gExt y) (gExt x) = dist (g y) (g x) by
            rw [dist_eq_norm, dist_eq_norm, ← hgExt_eq y hyQ, ← hgExt_eq x hxQ]; rfl]
          have hyx : dist y x < εk := by simpa [ρ, Metric.mem_ball] using hy
          exact ((hg_lip.dist_le_mul y hyQ x hxQ).trans (mul_le_mul_of_nonneg_left
            (hyx.le.trans ((min_le_right _ _).trans (min_le_right _ _))) Kg.coe_nonneg)).trans
            (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [Kg.coe_nonneg])
        simpa [hk, hk_raw, dist_eq_norm, ← hgExt_eq x hxQ] using
          ContDiffBump.dist_normed_convolution_le (μ := μ)
            hgExt_lip.continuous.aestronglyMeasurable hdist_ball
      have hhk_fderiv : ∀ x ∈ Ak, ‖fderiv ℝ hk x - ψ x • T‖ ≤ ξ x * (1 + θ / 2) := fun x hx ↦ by
        have hxCk : x ∈ Ck := hx_Ck x hx
        have hfd_raw : fderiv ℝ hk_raw x = MeasureTheory.convolution (ρ.normed μ)
            (fderiv ℝ gExt) (ContinuousLinearMap.lsmul ℝ ℝ) μ x := by
          have h1 := hgExt_weak.fderiv_convolution_right hgExt_locInt hDu_locInt
            (ρ.normed μ) ρ.contDiff_normed ρ.hasCompactSupport_normed x fun _ _ ↦ trivial
          rw [MeasureTheory.convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ),
            MeasureTheory.convolution_flip] at h1; exact h1
        have hfd_hk : fderiv ℝ hk x = W.subtypeL.comp (fderiv ℝ hk_raw x) :=
          (W.subtypeL.hasFDerivAt.comp x
            ((ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
              ρ.contDiff_normed hgExt_locInt (n := 1)).differentiable
              one_ne_zero x).hasFDerivAt).fderiv
        rw [hfd_hk, ← hTW_comp, ← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_sub,
          opNorm_subtypeL_comp, hfd_raw, MeasureTheory.convolution_def]
        simp_rw [ContinuousLinearMap.lsmul_apply]
        have hint_conv : Integrable (fun t ↦ ρ.normed μ t • fderiv ℝ gExt (x - t)) μ := by
          simpa [ContinuousLinearMap.lsmul_apply] using
            (ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
              ρ.continuous_normed hDu_locInt x).integrable
        have hint_const : Integrable (fun t ↦ ρ.normed μ t • (ψ x • TW)) μ :=
          (ρ.integrable_normed (μ := μ)).smul_const (ψ x • TW)
        rw [← show ∫ t, ρ.normed μ t • (ψ x • TW) ∂μ = ψ x • TW by
          rw [integral_smul_const, ρ.integral_normed (μ := μ), one_smul],
          ← integral_sub hint_conv hint_const]
        simp_rw [← smul_sub]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hae_integrand : ∀ᵐ t ∂μ, ‖ρ.normed μ t • (fderiv ℝ gExt (x - t) - ψ x • TW)‖ ≤
            ρ.normed μ t * (ξ x * (1 + θ / 2)) := by
          filter_upwards [(hmp_sub x).quasiMeasurePreserving.ae hae_V_bound] with t ht
          by_cases ht_ball : t ∈ Metric.ball (0 : X) εk
          · have hxt_ball : x - t ∈ Metric.ball x εk := by
              simpa [Metric.mem_ball, dist_eq_norm] using ht_ball
            have hxt_Ck : x - t ∈ Ck := hball_Ck x hx hxt_ball
            have hξ_osc : |ξ (x - t) - ξ x| ≤ (θ / 4) * mk := by
              simpa [Real.dist_eq] using (hδ₁_bd (x - t) hxt_Ck x hxCk
                ((Metric.mem_ball.mp hxt_ball).trans_le
                  ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))).le
            have hψ_osc : |ψ (x - t) - ψ x| * ‖T‖ ≤ (θ / 4) * mk :=
              (mul_le_mul (by simpa [Real.dist_eq] using (hδ₂_bd (x - t) hxt_Ck x hxCk
                ((Metric.mem_ball.mp hxt_ball).trans_le ((min_le_right _ _).trans
                  ((min_le_left _ _).trans (min_le_right _ _))))).le)
                (by linarith : ‖T‖ ≤ ‖T‖ + 1) (norm_nonneg T) (by positivity)).trans_eq
                (by field_simp)
            have htri : ‖fderiv ℝ gExt (x - t) - ψ x • TW‖ ≤ ξ x * (1 + θ / 2) := by
              have h1 := norm_add_le (fderiv ℝ gExt (x - t) - ψ (x - t) • TW)
                ((ψ (x - t) - ψ x) • TW)
              rw [show (fderiv ℝ gExt (x - t) - ψ (x - t) • TW) + (ψ (x - t) - ψ x) • TW =
                fderiv ℝ gExt (x - t) - ψ x • TW by rw [sub_smul]; abel,
                norm_smul, Real.norm_eq_abs, show ‖TW‖ = ‖T‖ by
                  rw [← hTW_comp, opNorm_subtypeL_comp]] at h1
              have hfd_bd := (ht (hUV (hCk_sub hxt_Ck))).2
              have h3 : ξ (x - t) ≤ ξ x + |ξ (x - t) - ξ x| := by
                linarith [le_abs_self (ξ (x - t) - ξ x)]
              have hmk_x : mk ≤ ξ x := hzmin_le hxCk
              nlinarith
            rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed (x := t))]
            exact mul_le_mul_of_nonneg_left htri (ρ.nonneg_normed (x := t))
          · have hρ0 : ρ.normed μ t = 0 := by
              by_contra hne; have ht_supp : t ∈ Function.support (ρ.normed μ) := hne
              rw [ρ.support_normed_eq] at ht_supp; exact ht_ball (by simpa [ρ] using ht_supp)
            simp [hρ0]
        exact (integral_mono_ae (hint_conv.sub hint_const |>.congr (Eventually.of_forall fun t ↦ by
          simp [smul_sub])).norm ((ρ.integrable_normed (μ := μ)).mul_const _)
          hae_integrand).trans_eq (by rw [integral_mul_const, ρ.integral_normed (μ := μ), one_mul])
      have hden : 0 < 1 + (Lφ k : ℝ) := by positivity
      have hsum_bd : (1 + (Lφ k : ℝ)) * θk ≤ θ / 2 ^ (k + 2) := by
        have heq : (1 + (Lφ k : ℝ)) * θk = θ * min mk 1 / 2 ^ (k + 2) := by dsimp [θk]; field_simp
        rw [heq]
        exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (min_le_right mk 1)
          hθ.le).trans_eq (mul_one θ)) (by positivity)
      refine ⟨Ak, hk, θk, Metric.isOpen_thickening, hKk_Ak, hθk_pos, hsum_bd,
        fun x hx_supp ↦ ?_, ⟨⟨Kext, hhk_lip_global.lipschitzOnWith⟩, (W.subtypeL.contDiff.comp
          (ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
            ρ.contDiff_normed hgExt_locInt (n := 1))).contDiffOn, hhk_approx⟩,
        hhk_lip_global.lipschitzOnWith.weaken (le_max_right _ _), fun x _ ↦ (hk_raw x).2,
        hhk_fderiv⟩
      have hmk_x : mk ≤ ξ x := hzmin_le (hx_Ck x (hKk_Ak hx_supp))
      calc
        (Lφ k : ℝ) * θk ≤ (1 + (Lφ k : ℝ)) * θk :=
          mul_le_mul_of_nonneg_right (by linarith [(Lφ k).coe_nonneg]) hθk_pos.le
        _ = θ * min mk 1 / 2 ^ (k + 2) := by dsimp [θk]; field_simp
        _ ≤ θ * ξ x / 2 ^ (k + 2) := by gcongr; exact (min_le_left _ _).trans hmk_x
        _ = (θ / 2) * ξ x * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ, inv_pow]; field_simp
    · rw [not_nonempty_iff_eq_empty] at hne
      let θk : ℝ := θ / (2 ^ (k + 2) * (1 + (Lφ k : ℝ)))
      have hden : 0 < 1 + (Lφ k : ℝ) := by positivity
      refine ⟨∅, g, θk, isOpen_empty, hne.subset, by positivity, by dsimp [θk]; field_simp; rfl,
        fun x hx ↦ by simp [hne] at hx, ⟨⟨Kg, hg_lip.mono (empty_subset _)⟩,
        fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩,
        (hg_lip.mono (empty_subset _)).weaken (le_max_left _ _), fun _ h ↦ h.elim,
        fun _ h ↦ h.elim⟩
  choose A hk θk hA_open hφA hθk_pos hθk_sum hθk_xi hhk_sla hhk_lip hhk_mem hhk_fderiv using hstep
  have hsumm_θk : Summable fun k ↦ (1 + (Lφ k : ℝ)) * θk k :=
    ((summable_half_pow_add 2).mul_left θ).of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (hθk_pos k).le)
      fun k ↦ (hθk_sum k).trans_eq (by rw [div_eq_mul_inv, inv_pow])
  have hsum_θk_le : ∑' k, (1 + (Lφ k : ℝ)) * θk k ≤ θ :=
    (hsumm_θk.tsum_le_tsum (fun k ↦ (hθk_sum k).trans_eq (by rw [div_eq_mul_inv, inv_pow]))
      ((summable_half_pow_add 2).mul_left θ)).trans
      (by rw [tsum_mul_left, tsum_half_pow_add 2]; norm_num; linarith)
  let f : X → Y := partitionOfUnityApprox g U φ hk
  have hφ_cd1 : ∀ k, ContDiffOn ℝ 1 (φ k) U := fun k ↦ ((hφ_smooth k).of_le (by simp)).contDiffOn
  have hφ_lipU : ∀ k, LipschitzOnWith (Lφ k) (φ k) U := fun k ↦ (hφ_lip k).lipschitzOnWith
  have hφ_nnU : ∀ k x, x ∈ U → 0 ≤ φ k x := fun k x _ ↦ hφ_nn k x
  have hφ_tsU : ∀ k, tsupport (φ k) ⊆ U := fun k ↦ (hφ_supp k).2.1
  obtain ⟨_, hf_C1_U, hf_distQ, hf_lip_gen⟩ :=
    contDiffOn_and_lipschitzOnWith_partitionOfUnityApprox hQ_closed hUQ hU_open hg_lip
      hφ_cd1 hφ_lipU hφ_nnU hφ_tsU hφ_lf hφ_sum hθ hθk_pos hsumm_θk hsum_θk_le hA_open hφA hhk_sla
  let Kf : ℝ≥0 := max Kg (⟨θ, hθ.le⟩ + max Kg Kext)
  have hf_lipQ : LipschitzOnWith Kf f Q := hf_lip_gen (max Kg Kext) hhk_lip
  have hf_memQ : ∀ x ∈ Q, f x ∈ W := fun x hxQ ↦ by
    dsimp [f]; by_cases hxU : x ∈ U
    · rw [partitionOfUnityApprox_of_mem hxU]
      obtain ⟨N, hN, hN_fin⟩ := hφ_lf x hxU
      rw [tsum_eq_sum (f := fun k ↦ φ k x • hk k x) fun k hk_not ↦ by
        have h0 : φ k x = 0 := by
          by_contra hne
          exact hk_not (hN_fin.mem_toFinset.mpr ⟨x, subset_closure hne, mem_of_mem_nhds hN⟩)
        simp [h0]]
      refine Submodule.sum_mem W fun k _ ↦ ?_
      by_cases hφ0 : φ k x = 0; · simp [hφ0]
      · exact W.smul_mem _ (hhk_mem k x (hφA k (subset_closure hφ0)))
    · rw [partitionOfUnityApprox_of_notMem hxU]; exact hg_mem x hxQ
  have hf_eq_off : ∀ x ∈ Q \ U, f x = g x := fun x hx ↦ partitionOfUnityApprox_of_notMem hx.2
  have hf_fderiv_U : ∀ x ∈ U, ‖fderiv ℝ f x - ψ x • T‖ ≤ ξ x * (1 + θ) := fun x hxU ↦ by
    have hbd := norm_fderiv_partitionOfUnityApprox_sub_le hU_open hφ_cd1 hφ_lipU hφ_nnU hφ_lf
      hφ_sum hθk_pos hA_open hφA hhk_sla (P := fun z ↦ ψ z • T) (η := fun z ↦ ξ z * (1 + θ / 2))
      hhk_fderiv x hxU
    have hgeom1 := (summable_half_pow_add 1).mul_left ((θ / 2) * ξ x)
    have hterm_le : ∀ k : ℕ, (if x ∈ tsupport (φ k) then (Lφ k : ℝ) * θk k else 0) ≤
        (θ / 2) * ξ x * (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by
      split_ifs with hx_supp
      · exact hθk_xi k x hx_supp
      · exact mul_nonneg (mul_nonneg (by positivity) (hξ_nonneg x (hUV hxU))) (by positivity)
    have hsumm_lhs := hgeom1.of_nonneg_of_le (fun k ↦ by
      split_ifs; exacts [mul_nonneg (Lφ k).coe_nonneg (hθk_pos k).le, le_rfl]) hterm_le
    have hts1 : ∑' k : ℕ, (θ / 2) * ξ x * (2 : ℝ)⁻¹ ^ (k + 1) = (θ / 2) * ξ x := by
      rw [tsum_mul_left, tsum_half_pow_add 1]; norm_num
    exact hbd.trans (by linarith [(hsumm_lhs.tsum_le_tsum hterm_le hgeom1).trans_eq hts1])
  let Φ : X → (X →L[ℝ] Y) := fun x ↦ if x ∈ U then fderiv ℝ f x else ψ x • T
  have hΦ_bd_V : ∀ x ∈ V, ‖Φ x - ψ x • T‖ ≤ ξ x * (1 + θ) := fun x hxV ↦ by
    dsimp [Φ]; split_ifs with hxU
    · exact hf_fderiv_U x hxU
    · simpa using mul_nonneg (hξ_nonneg x hxV) (by linarith)
  have hΦ_cont : ContinuousOn Φ V := by
    have hfderiv_cont_U : ContinuousOn (fderiv ℝ f) U :=
      (hf_C1_U.continuousOn_fderivWithin hU_open.uniqueDiffOn le_rfl).congr fun z hz ↦
        (((hf_C1_U.differentiableOn one_ne_zero z hz).differentiableAt
          (hU_open.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (hU_open.uniqueDiffOn z hz)).symm
    intro x₀ hx₀V
    by_cases hx₀U : x₀ ∈ U
    · exact ((hfderiv_cont_U.continuousAt
          (hU_open.mem_nhds hx₀U)).continuousWithinAt).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hx₀U)] with y hyU; simp [Φ, hyU])
        (by simp [Φ, hx₀U])
    · have hξ0 : ξ x₀ = 0 := le_antisymm (not_lt.mp fun hlt ↦ hx₀U ⟨hx₀V, hlt⟩) (hξ_nonneg x₀ hx₀V)
      rw [ContinuousWithinAt, show Φ x₀ = ψ x₀ • T by simp [Φ, hx₀U],
        Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hξ_cont x₀ hx₀V)
        (ε / (2 * (1 + θ))) (by positivity)
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hψ_cont x₀ hx₀V)
        (ε / (2 * (‖T‖ + 1))) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hxV hdist ↦ ?_⟩
      have hξ_lt : ξ x < ε / (2 * (1 + θ)) := by
        have h1 := hδ₁ hxV (hdist.trans_le (min_le_left _ _))
        rwa [Real.dist_eq, hξ0, sub_zero, abs_of_nonneg (hξ_nonneg x hxV)] at h1
      have hψ_lt : |ψ x - ψ x₀| < ε / (2 * (‖T‖ + 1)) := by
        simpa [Real.dist_eq] using hδ₂ hxV (hdist.trans_le (min_le_right _ _))
      have hterm1 : ‖Φ x - ψ x • T‖ < ε / 2 := (hΦ_bd_V x hxV).trans_lt
        ((mul_lt_mul_of_pos_right hξ_lt (by linarith)).trans_eq (by field_simp))
      have hterm2 : ‖ψ x • T - ψ x₀ • T‖ < ε / 2 := by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        exact ((mul_le_mul_of_nonneg_left (by linarith : ‖T‖ ≤ ‖T‖ + 1) (abs_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right hψ_lt (by positivity))).trans_eq (by field_simp)
      rw [dist_eq_norm, show Φ x - ψ x₀ • T = (Φ x - ψ x • T) + (ψ x • T - ψ x₀ • T) by abel]
      exact (norm_add_le _ _).trans_lt (by linarith)
  have hae_Φ : ∀ᵐ x ∂(μ.restrict V), HasFDerivAt f (Φ x) x := by
    have hae_fg := ae_fderiv_eq_of_eqOn (μ := μ) hQ_closed hVQ hV_open hf_lipQ hg_lip hf_memQ hg_mem
    rw [ae_restrict_iff' hV_open.measurableSet] at hae_fg hDg ⊢
    filter_upwards [hae_fg, hDg] with x hx_fg hx_Dg hxV
    by_cases hxU : x ∈ U
    · simpa [Φ, hxU] using ((hf_C1_U.differentiableOn one_ne_zero x hxU).differentiableAt
        (hU_open.mem_nhds hxU)).hasFDerivAt
    · have hξ0 : ξ x = 0 := le_antisymm (not_lt.mp fun hlt ↦ hxU ⟨hxV, hlt⟩) (hξ_nonneg x hxV)
      have hDg_x : fderiv ℝ g x = ψ x • T := sub_eq_zero.mp (norm_le_zero_iff.mp
        ((hx_Dg hxV).trans_eq hξ0))
      have h_eq := hx_fg hxV (hf_eq_off x ⟨hVQ hxV, hxU⟩)
      rw [show Φ x = ψ x • T by simp [Φ, hxU], ← hDg_x, ← h_eq.2.2]
      exact h_eq.1.hasFDerivAt
  obtain ⟨hf_C1_V, hf_hasV⟩ :=
    contDiffOn_one_and_hasFDerivAt_of_ae_hasFDerivAt (μ := μ) hV_open hΦ_cont
      (hf_lipQ.mono hVQ) hae_Φ
  exact ⟨f, Kf, hf_lipQ, hf_memQ, hf_eq_off, hf_distQ, hf_C1_V, fun x hxV ↦ by
    rw [(hf_hasV x hxV).fderiv]; exact hΦ_bd_V x hxV⟩

end SmoothPrescribedDeriv

section CutoffPrescribedDeriv

private lemma exists_psi_chain {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} (hE_comp : IsCompact E) (hE_pu : MeasureTheory.PurelyUnrectifiable 1 E)
    {φ : X → ℝ} (hφ_cont : Continuous φ) (T : X →L[ℝ] Y)
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) {k : ℕ} (hk : 5 ≤ k) :
    ∀ n, 1 ≤ n → n ≤ k - 1 → ∃ (H G : ℕ → Set X) (g : ℕ → X → Y),
      H 1 = (⋃ x ∈ E, Metric.ball x η) ∧ G 1 = H 1 ∧
      (∀ i, 1 ≤ i → i ≤ n → IsOpen (H i) ∧ IsOpen (G i) ∧
        E ∩ {x | (i : ℝ) / (k : ℝ) ≤ φ x} ⊆ H i) ∧
      (∀ i, 2 ≤ i → i ≤ n →
        G i = H (i - 1) ∩ {x | ((i : ℝ) - 1) / (k : ℝ) < φ x} ∧ closure (H i) ⊆ G i ∧
        (∀ x, g i x ∈ LinearMap.range T.toLinearMap) ∧
        LipschitzWith ⟨cylConstant T + θ, add_nonneg (cylConstant_nonneg T) hθ.le⟩ (g i) ∧
        tsupport (g i) ⊆ G i ∧ (∀ x ∉ G i, fderiv ℝ (g i) x = 0) ∧ (∀ x, ‖g i x‖ ≤ θ) ∧
        ∀ᵐ x ∂(μ.restrict (H i)), ‖fderiv ℝ (g i) x - T‖ ≤ θ) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm1 hm2
    let H₀ : Set X := ⋃ x ∈ E, Metric.ball x η
    have hH₀_open : IsOpen H₀ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨fun _ ↦ H₀, fun _ ↦ H₀, fun _ _ ↦ 0, rfl, rfl, fun i hi1 hi2 ↦ ?_,
        fun i hi1 hi2 ↦ by omega⟩
      obtain rfl : i = 1 := by omega
      exact ⟨hH₀_open, hH₀_open, fun x hx ↦ mem_biUnion hx.1 (Metric.mem_ball_self hη)⟩
    · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      obtain ⟨H, G, g, hH1, hG1, hHG, hstep⟩ := ih hm_pos (by omega)
      let i : ℕ := m + 1
      let Gi : Set X := H m ∩ {x | ((i : ℝ) - 1) / (k : ℝ) < φ x}
      have hGi_open : IsOpen Gi :=
        (hHG m hm_pos le_rfl).1.inter (isOpen_lt continuous_const hφ_cont)
      have hEi_Gi : E ∩ {x | (i : ℝ) / (k : ℝ) ≤ φ x} ⊆ Gi := fun x ⟨hxE, hxφ⟩ ↦ by
        have hk_pos : (0 : ℝ) < k := by positivity
        have hle_m : (m : ℝ) / (k : ℝ) ≤ (i : ℝ) / (k : ℝ) := by
          gcongr; exact_mod_cast Nat.le_succ m
        have hlt_m : ((i : ℝ) - 1) / (k : ℝ) < (i : ℝ) / (k : ℝ) := by
          rw [show (i : ℝ) - 1 = (m : ℝ) by dsimp [i]; push_cast; ring]
          gcongr; exact_mod_cast Nat.lt_succ_self m
        exact ⟨(hHG m hm_pos le_rfl).2.2 ⟨hxE, hle_m.trans hxφ⟩, hlt_m.trans_le hxφ⟩
      obtain ⟨gi, Hi, hgi_mem, hgi_lip, hgi_supp, hgi_fd0, hgi_bd, hHi_open, hEi_Hi,
        hcl_Hi, hHi_ae⟩ := exists_pu_mapping_with_prescribed_derivative (μ := μ) hEi_Gi
          (hE_comp.inter_right (isClosed_le continuous_const hφ_cont))
          (hE_pu.mono inter_subset_left) hGi_open hθ T
      classical
      have hne1 : (1 : ℕ) ≠ i := by dsimp [i]; omega
      refine ⟨Function.update H i Hi, Function.update G i Gi, Function.update g i gi,
        by rw [Function.update_of_ne hne1]; exact hH1,
        by rw [Function.update_of_ne hne1, Function.update_of_ne hne1]; exact hG1,
        fun r hr1 hr2 ↦ ?_, fun r hr2 hr_le ↦ ?_⟩
      · rcases lt_or_eq_of_le hr2 with hlt | rfl
        · simp only [i, Function.update_of_ne (Nat.ne_of_lt hlt)]
          exact hHG r hr1 (Nat.lt_succ_iff.mp hlt)
        · simp only [i, Function.update_self]; exact ⟨hHi_open, hGi_open, hEi_Hi⟩
      · rcases lt_or_eq_of_le hr_le with hlt | rfl
        · simp only [i, Function.update_of_ne (Nat.ne_of_lt hlt),
            Function.update_of_ne (by dsimp [i]; omega : r - 1 ≠ m + 1)]
          exact hstep r hr2 (Nat.lt_succ_iff.mp hlt)
        · simp only [i, Function.update_self, Function.update_of_ne (by omega : i - 1 ≠ i)]
          rw [show m + 1 - 1 = m by omega]
          exact ⟨rfl, hcl_Hi, hgi_mem, hgi_lip, hgi_supp, fun x hx ↦ (hgi_fd0 x hx).fderiv,
            hgi_bd, hHi_ae.mono fun _ hx ↦ hx.2⟩

/-- Given a compact purely `1`-unrectifiable set `E ⊆ X`, continuous `φ : X → [0, 1]`, operator
`T : X →L[ℝ] Y`, and `η > 0`, there exist a Lipschitz mapping `f : X → T(X)`, `ψ : X → [0, 1]`,
and an open set `H` with `E ⊆ H ⊆ ⋃ x ∈ E, Metric.ball x η` such that `f` is `C¹` on `H`,
`‖f x‖ ≤ η`, `tsupport f ⊆ tsupport φ`, `f x = 0` whenever `φ x = 0`, `f` is Fréchet
differentiable with `‖fderiv ℝ f x - ψ x • T‖ ≤ η` almost everywhere,
`H.indicator φ x ≤ ψ x ≤ (⋃ y ∈ E, Metric.ball y η).indicator φ x`, and `ψ = φ` on `H`. -/
theorem exists_lipschitz_psi_c1_fderiv_sub_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} (hE_comp : IsCompact E)
    (hE_pu : MeasureTheory.PurelyUnrectifiable 1 E)
    {φ : X → ℝ} (hφ_cont : Continuous φ) (hφ_ran : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (T : X →L[ℝ] Y) {η : ℝ} (hη : 0 < η) :
    ∃ (f : X → Y) (Kf : ℝ≥0) (ψ : X → ℝ) (H : Set X),
      (∀ x, f x ∈ LinearMap.range T.toLinearMap) ∧ LipschitzWith Kf f ∧
      ContDiffOn ℝ 1 f H ∧ (∀ x, ‖f x‖ ≤ η) ∧ tsupport f ⊆ tsupport φ ∧
      (∀ᵐ x ∂μ, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x - ψ x • T‖ ≤ η) ∧ IsOpen H ∧ E ⊆ H ∧
      H ⊆ ⋃ x ∈ E, Metric.ball x η ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, H.indicator φ x ≤ ψ x ∧ ψ x ≤ (⋃ y ∈ E, Metric.ball y η).indicator φ x) ∧
      (∀ x ∈ H, ψ x = φ x) ∧ ContinuousOn ψ H ∧ ∀ x, φ x = 0 → f x = 0 := by
  classical
  let C : ℝ := cylConstant T + 4 * ‖T‖ + 5
  have hC5 : 5 ≤ C := by linarith [cylConstant_nonneg T, norm_nonneg T]
  let θ : ℝ := min 1 (η / 5)
  have hθ_pos : 0 < θ := lt_min one_pos (by positivity)
  have h5θ : 5 * θ ≤ η := by linarith [min_le_right (1 : ℝ) (η / 5)]
  let k : ℕ := Nat.ceil (C / θ)
  have h5_div : (5 : ℝ) ≤ C / θ :=
    (le_div_iff₀ hθ_pos).mpr (by nlinarith [min_le_left (1 : ℝ) (η / 5)])
  have hk_ge5 : 5 ≤ k := by exact_mod_cast h5_div.trans (Nat.le_ceil _)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hCk_le : C / k ≤ θ := (div_le_iff₀ hk_pos).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ hθ_pos).mp (Nat.le_ceil _))
  have hθ_le_2Ck : θ ≤ 2 * C / k := by
    have hlt2 : (k : ℝ) < 2 * (C / θ) := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ C / θ), h5_div]
    exact (le_div_iff₀ hk_pos).mpr (by
      rw [mul_comm]; exact ((mul_lt_mul_of_pos_right hlt2 hθ_pos).trans_eq (by field_simp)).le)
  obtain ⟨Hseq, Gseq, gseq, hH1, hG1, hHG, hstep⟩ :=
    exists_psi_chain (μ := μ) hE_comp hE_pu hφ_cont T hη hθ_pos hk_ge5 (k - 1) (by omega) le_rfl
  have hH_sub : ∀ a b, 1 ≤ a → a ≤ b → b ≤ k - 1 → Hseq b ⊆ Hseq a := fun a b ha hab hbk ↦ by
    revert hbk; induction hab with
    | refl => intro _; exact Subset.rfl
    | @step m hm ih =>
      intro hbk; have hm1 := Nat.succ_le_succ (ha.trans hm)
      exact ((subset_closure.trans (hstep (m + 1) hm1 hbk).2.1).trans
        (by rw [(hstep (m + 1) hm1 hbk).1]; exact inter_subset_left)).trans
        (ih (Nat.le_of_succ_le hbk))
  have hG_sub : ∀ a b, 1 ≤ a → a ≤ b → b ≤ k - 1 → Gseq b ⊆ Gseq a := fun a b ha hab hbk ↦ by
    revert hbk; induction hab with
    | refl => intro _; exact Subset.rfl
    | @step m hm ih =>
      intro hbk; have hm1 := Nat.succ_le_succ (ha.trans hm)
      have hsub1 : Gseq (m + 1) ⊆ Gseq m := by
        rw [(hstep (m + 1) hm1 hbk).1]
        rcases eq_or_lt_of_le (ha.trans hm) with rfl | hm2
        · rw [hG1]; exact inter_subset_left
        · exact inter_subset_left.trans
            (subset_closure.trans (hstep m hm2 (Nat.le_of_succ_le hbk)).2.1)
      exact hsub1.trans (ih (Nat.le_of_succ_le hbk))
  have hGH_sub : ∀ a b, 1 ≤ a → a < b → b ≤ k - 1 → Gseq b ⊆ Hseq a := fun a b ha hab hbk ↦ by
    rw [(hstep b (by omega) hbk).1]
    exact inter_subset_left.trans (hH_sub a (b - 1) ha (by omega) (by omega))
  let Z := LinearMap.range T.toLinearMap
  let I : Finset ℕ := Finset.Icc 2 (k - 1)
  have hI_card : (I.card : ℝ) ≤ k := by
    dsimp [I]; rw [Nat.card_Icc]; exact_mod_cast (by omega : k - 1 + 1 - 2 ≤ k)
  let g : X → Y := fun x ↦ (k : ℝ)⁻¹ • ∑ i ∈ I, gseq i x
  have hg_mem : ∀ x, g x ∈ Z := fun x ↦
    Z.smul_mem _ (Submodule.sum_mem Z fun i hi ↦
      (hstep i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2.2.1 x)
  have hgi_lipC : ∀ i ∈ I, LipschitzWith ⟨C, by positivity⟩ (gseq i) := fun i hi ↦
    (hstep i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2.2.2.1.weaken
      (by change cylConstant T + θ ≤ C; linarith [min_le_left (1 : ℝ) (η / 5), norm_nonneg T])
  have hg_lip : LipschitzWith ⟨C, by positivity⟩ g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, show g x - g y = (k : ℝ)⁻¹ • ∑ i ∈ I, (gseq i x - gseq i y) by
      dsimp [g]; rw [← smul_sub, ← Finset.sum_sub_distrib], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    calc
      (k : ℝ)⁻¹ * ‖∑ i ∈ I, (gseq i x - gseq i y)‖ ≤ (k : ℝ)⁻¹ * ∑ i ∈ I, ‖gseq i x - gseq i y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (k : ℝ)⁻¹ * ∑ _ ∈ I, C * dist x y := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i hi ↦ by
            have hdi := (hgi_lipC i hi).dist_le_mul x y; rw [dist_eq_norm] at hdi; exact hdi)
          (by positivity)
      _ = ((I.card : ℝ) / (k : ℝ)) * (C * dist x y) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring
      _ ≤ 1 * (C * dist x y) := by gcongr; exact (div_le_one hk_pos).mpr hI_card
      _ = C * dist x y := one_mul _
  have hg_norm : ∀ x, ‖g x‖ ≤ θ := fun x ↦ by
    rw [show g x = (k : ℝ)⁻¹ • ∑ i ∈ I, gseq i x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    calc
      (k : ℝ)⁻¹ * ‖∑ i ∈ I, gseq i x‖ ≤ (k : ℝ)⁻¹ * ∑ i ∈ I, ‖gseq i x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (k : ℝ)⁻¹ * ∑ _ ∈ I, θ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦
          (hstep i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2.2.2.2.2.2.1 x)
          (by positivity)
      _ = ((I.card : ℝ) / (k : ℝ)) * θ := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring
      _ ≤ 1 * θ := by gcongr; exact (div_le_one hk_pos).mpr hI_card
      _ = θ := one_mul _
  have hg_supp_G2 : tsupport g ⊆ Gseq 2 :=
    (closure_minimal (fun x hx ↦ by
      by_contra hnot; apply hx
      simp [g, Finset.sum_eq_zero fun i hi ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
        hnot (mem_biUnion hi hm)])
        (I.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)).trans <|
      iUnion₂_subset fun i hi ↦
        ((hstep i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2.2.2.2.1).trans
          (hG_sub 2 i (by norm_num) (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have hG2_phi : Gseq 2 ⊆ {x | (1 : ℝ) / (k : ℝ) < φ x} := fun _ h ↦ by
    rw [(hstep 2 le_rfl (by omega)).1] at h
    rw [show (1 : ℝ) = ((2 : ℕ) : ℝ) - 1 by norm_num]; exact h.2
  let j : X → ℕ := fun x ↦ if hx : x ∈ Gseq 1 then
    ((Finset.Icc 1 (k - 1)).filter (x ∈ Gseq ·)).max' ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hx⟩⟩ else 0
  have hj_prop : ∀ x ∈ Gseq 1, 1 ≤ j x ∧ j x ≤ k - 1 ∧ x ∈ Gseq (j x) ∧
      ∀ i, j x < i → i ≤ k - 1 → x ∉ Gseq i := fun x hx ↦ by
    let Sx := (Finset.Icc 1 (k - 1)).filter (x ∈ Gseq ·)
    have hne_Sx : Sx.Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hx⟩⟩
    rw [show j x = Sx.max' hne_Sx from by dsimp only [j]; split_ifs; rfl]
    have hmem := Finset.max'_mem Sx hne_Sx; rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    exact ⟨hmem.1.1, hmem.1.2, hmem.2, fun i hlt hi_le hiG ↦
      not_lt.mpr (Finset.le_max' Sx i
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi_le⟩, hiG⟩)) hlt⟩
  let ψ : X → ℝ := fun x ↦ if x ∈ Gseq 1 then min (((j x : ℝ) + 2) / (k : ℝ)) (φ x) else 0
  let H : Set X := ⋃ i ∈ Finset.Icc 1 (k - 1), {x ∈ Hseq i | φ x < ((i : ℝ) + 2) / (k : ℝ)}
  have hH_open : IsOpen H := isOpen_biUnion fun i hi ↦
    (hHG i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).1.inter
      (isOpen_lt hφ_cont continuous_const)
  have hEH : E ⊆ H := fun x hxE ↦ by
    let m : ℕ := min (k - 1) (Nat.floor ((k : ℝ) * φ x))
    have hm_le : m ≤ k - 1 := min_le_left _ _
    have hm_le_mul : (m : ℝ) / (k : ℝ) ≤ φ x := by
      rw [div_le_iff₀ hk_pos, mul_comm]
      exact (Nat.cast_le.mpr (min_le_right _ _)).trans
        (Nat.floor_le (mul_nonneg hk_pos.le (hφ_ran x).1))
    have hphi_lt : φ x < ((m : ℝ) + 2) / (k : ℝ) := by
      by_cases hfl : Nat.floor ((k : ℝ) * φ x) ≤ k - 1
      · have hlt_fl : (k : ℝ) * φ x < (m : ℝ) + 1 := by
          rw [show m = Nat.floor ((k : ℝ) * φ x) from min_eq_right hfl]
          exact Nat.lt_floor_add_one _
        rw [lt_div_iff₀ hk_pos]; linarith
      · have h2 : (1 : ℝ) < (((k - 1 : ℕ) : ℝ) + 2) / (k : ℝ) := by
          rw [lt_div_iff₀ hk_pos, Nat.cast_sub (by omega), Nat.cast_one]; linarith
        simpa [show m = k - 1 from min_eq_left (by omega)] using (hφ_ran x).2.trans_lt h2
    by_cases hm2 : 2 ≤ m
    · exact mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, hm_le⟩)
        ⟨(hHG m (by omega) hm_le).2.2 ⟨hxE, hm_le_mul⟩, hphi_lt⟩
    · have hm_le1 : m ≤ 1 := by omega
      exact mem_biUnion (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        ⟨hH1 ▸ mem_biUnion hxE (Metric.mem_ball_self hη), hphi_lt.trans_le (by gcongr)⟩
  have hHG1 : H ⊆ Gseq 1 := iUnion₂_subset fun i hi x hx ↦
    hG1 ▸ hH_sub 1 i le_rfl (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 hx.1
  have hψ_ran : ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp [ψ]; split_ifs
    · exact ⟨le_min (by positivity) (hφ_ran x).1, (min_le_right _ _).trans (hφ_ran x).2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hψ_eq_H : ∀ x ∈ H, ψ x = φ x := fun x hxH ↦ by
    obtain ⟨i, hi, hxHi, hphi⟩ := mem_iUnion₂.mp hxH
    have hxG1 : x ∈ Gseq 1 := hHG1 hxH
    have hi_le_j : i ≤ j x := by
      have hle_j : i ≤ k - 1 := (Finset.mem_Icc.mp hi).2
      by_contra hlt; push Not at hlt
      exact (hj_prop x hxG1).2.2.2 i hlt hle_j (by
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).1 with rfl | hi2
        · exact hxG1
        · exact (subset_closure.trans (hstep i hi2 hle_j).2.1) hxHi)
    dsimp only [ψ]; split_ifs; exact min_eq_right (hphi.le.trans (by gcongr))
  have hψ_ind : ∀ x, H.indicator φ x ≤ ψ x ∧ ψ x ≤ (⋃ y ∈ E, Metric.ball y η).indicator φ x :=
    fun x ↦ by
      rw [← hH1, ← hG1]; refine ⟨?_, ?_⟩
      · by_cases hxH : x ∈ H
        · rw [Set.indicator_of_mem hxH, hψ_eq_H x hxH]
        · rw [Set.indicator_of_notMem hxH]; exact (hψ_ran x).1
      · by_cases hxG : x ∈ Gseq 1
        · rw [Set.indicator_of_mem hxG]; dsimp only [ψ]; split_ifs; exact min_le_right _ _
        · rw [Set.indicator_of_notMem hxG]; dsimp only [ψ]; split_ifs; exact le_rfl
  let ξ : X → ℝ := fun x ↦ 4 * C * min (φ x) ((k : ℝ)⁻¹)
  have hae_g : ∀ᵐ x ∂μ, ‖fderiv ℝ g x - ψ x • T‖ ≤ ξ x := by
    have hae_all_diff : ∀ᵐ x ∂μ, ∀ i ∈ I, DifferentiableAt ℝ (gseq i) x :=
      (ae_ball_iff I.finite_toSet.countable).mpr fun i hi ↦
        ae_differentiableAt_of_lipschitzWith_mem_submodule
          (hstep i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2.2.2.1
          (hstep i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2.2.1
    have hae_all_H : ∀ᵐ x ∂μ, ∀ i ∈ I, x ∈ Hseq i → ‖fderiv ℝ (gseq i) x - T‖ ≤ θ :=
      (ae_ball_iff I.finite_toSet.countable).mpr fun i hi ↦
        (ae_restrict_iff' (hHG i (by have := (Finset.mem_Icc.mp hi).1; omega)
          (Finset.mem_Icc.mp hi).2).1.measurableSet).mp
          (hstep i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2.2.2.2.2.2.2
    filter_upwards [hae_all_diff, hae_all_H] with x hx_diff hx_H
    by_cases hxG2 : x ∈ Gseq 2
    · have hxG1 : x ∈ Gseq 1 := hG_sub 1 2 le_rfl (by norm_num) (by omega) hxG2
      obtain ⟨_, hj_le, hxGj, hj_max⟩ := hj_prop x hxG1
      have hj2 : 2 ≤ j x := by
        by_contra hlt; push Not at hlt; exact hj_max 2 (by omega) (by omega) hxG2
      have hfd_sum : fderiv ℝ g x = (k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 2 (j x), fderiv ℝ (gseq i) x := by
        have h1 := fderiv_const_smul (DifferentiableAt.fun_sum fun i hi ↦ hx_diff i hi) (k : ℝ)⁻¹
        change fderiv ℝ g x = (k : ℝ)⁻¹ • fderiv ℝ (fun y ↦ ∑ i ∈ I, gseq i y) x at h1
        rw [h1, fderiv_fun_sum fun i hi ↦ hx_diff i hi]; congr 1
        refine (Finset.sum_subset (fun i hi ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hj_le⟩)
          fun i hi hi_not ↦ ?_).symm
        have hi_gt : j x < i := by
          have := Finset.mem_Icc.mp hi
          have : ¬ (2 ≤ i ∧ i ≤ j x) := fun h ↦ hi_not (Finset.mem_Icc.mpr h); omega
        exact (hasFDerivAt_zero_of_notMem_tsupport fun hm ↦ hj_max i hi_gt (Finset.mem_Icc.mp hi).2
          ((hstep i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2.2.2.2.1 hm)).fderiv
      have hj_split : ∑ i ∈ Finset.Icc 2 (j x), fderiv ℝ (gseq i) x =
          (∑ i ∈ Finset.Icc 2 (j x - 1), fderiv ℝ (gseq i) x) + fderiv ℝ (gseq (j x)) x := by
        rw [show Finset.Icc 2 (j x) = insert (j x) (Finset.Icc 2 (j x - 1)) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp; omega), add_comm]
      have hcard_Icc : (Finset.Icc 2 (j x - 1)).card = j x - 2 := by rw [Nat.card_Icc]; omega
      have hsub_eq : fderiv ℝ g x - ψ x • T =
          (k : ℝ)⁻¹ • (∑ i ∈ Finset.Icc 2 (j x - 1), (fderiv ℝ (gseq i) x - T)) +
            (k : ℝ)⁻¹ • fderiv ℝ (gseq (j x)) x + ((((j x : ℝ) - 2) / (k : ℝ)) - ψ x) • T := by
        have hsumT : ∑ _ ∈ Finset.Icc 2 (j x - 1), T = ((j x : ℝ) - 2) • T := by
          rw [Finset.sum_const, hcard_Icc, ← Nat.cast_smul_eq_nsmul ℝ (j x - 2) T,
            Nat.cast_sub hj2, Nat.cast_ofNat]
        rw [hfd_sum, hj_split, smul_add, Finset.sum_sub_distrib, hsumT, smul_sub, smul_smul,
          show ((k : ℝ)⁻¹ * ((j x : ℝ) - 2)) • T = (((j x : ℝ) - 2) / (k : ℝ)) • T by
            rw [div_eq_mul_inv, mul_comm], sub_smul]
        abel
      have hterm1 : ‖(k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 2 (j x - 1), (fderiv ℝ (gseq i) x - T)‖ ≤ θ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hk_pos.le)]
        calc
          (k : ℝ)⁻¹ * ‖∑ i ∈ Finset.Icc 2 (j x - 1), (fderiv ℝ (gseq i) x - T)‖
              ≤ (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 2 (j x - 1), ‖fderiv ℝ (gseq i) x - T‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (k : ℝ)⁻¹ * ∑ _ ∈ Finset.Icc 2 (j x - 1), θ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ by
              have hi_ge : 2 ≤ i := (Finset.mem_Icc.mp hi).1
              have hi_lt : i < j x := by have := (Finset.mem_Icc.mp hi).2; omega
              exact hx_H i (Finset.mem_Icc.mpr ⟨hi_ge, hi_lt.le.trans hj_le⟩)
                (hGH_sub i (j x) (by omega) hi_lt hj_le hxGj)) (by positivity)
          _ = (((j x - 2 : ℕ) : ℝ) / (k : ℝ)) * θ := by
            rw [Finset.sum_const, hcard_Icc, nsmul_eq_mul, div_eq_mul_inv]; ring
          _ ≤ 1 * θ := by
            gcongr; exact (div_le_one hk_pos).mpr
              (by exact_mod_cast (Nat.sub_le (j x) 2).trans (hj_le.trans (Nat.sub_le k 1)))
          _ = θ := one_mul _
      have hterm2 : ‖(k : ℝ)⁻¹ • fderiv ℝ (gseq (j x)) x‖ ≤ C * (k : ℝ)⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hk_pos.le), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (norm_fderiv_le_of_lipschitz ℝ (hgi_lipC (j x) (Finset.mem_Icc.mpr ⟨hj2, hj_le⟩)))
          (by positivity)
      have hterm3 : ‖((((j x : ℝ) - 2) / (k : ℝ)) - ψ x) • T‖ ≤ (4 * ‖T‖) * (k : ℝ)⁻¹ := by
        have hphi_gt : ((j x : ℝ) - 1) / (k : ℝ) < φ x := by
          have hmem := hxGj; rw [(hstep (j x) hj2 hj_le).1] at hmem; exact hmem.2
        have hψ_lo : ((j x : ℝ) - 1) / (k : ℝ) ≤ ψ x := by
          dsimp only [ψ]; split_ifs; exact le_min (by gcongr; linarith) hphi_gt.le
        have hψ_hi : ψ x ≤ ((j x : ℝ) + 2) / (k : ℝ) := by
          dsimp only [ψ]; split_ifs; exact min_le_left _ _
        have habs : |((j x : ℝ) - 2) / (k : ℝ) - ψ x| ≤ 4 / (k : ℝ) := abs_le.mpr
          ⟨(by ring : -(4 / (k : ℝ)) = ((j x : ℝ) - 2) / (k : ℝ) - ((j x : ℝ) + 2) / (k : ℝ)) ▸
            sub_le_sub_left hψ_hi _,
          (sub_le_sub_left hψ_lo _).trans (by rw [div_sub_div_same]; gcongr; linarith)⟩
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right habs (norm_nonneg T)).trans_eq
          (by rw [div_eq_mul_inv]; ring)
      have hmin_eq : min (φ x) ((k : ℝ)⁻¹) = (k : ℝ)⁻¹ :=
        min_eq_right (one_div (k : ℝ) ▸ (hG2_phi hxG2).le)
      have hθ_inv : θ ≤ 2 * C * (k : ℝ)⁻¹ := by simpa [div_eq_mul_inv] using hθ_le_2Ck
      have h4TC : (4 * ‖T‖) * (k : ℝ)⁻¹ ≤ C * (k : ℝ)⁻¹ := by
        gcongr; linarith [cylConstant_nonneg T]
      rw [hsub_eq]
      calc
        ‖(k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 2 (j x - 1), (fderiv ℝ (gseq i) x - T) +
            (k : ℝ)⁻¹ • fderiv ℝ (gseq (j x)) x + (((j x : ℝ) - 2) / (k : ℝ) - ψ x) • T‖
            ≤ ‖(k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 2 (j x - 1), (fderiv ℝ (gseq i) x - T)‖ +
              ‖(k : ℝ)⁻¹ • fderiv ℝ (gseq (j x)) x‖ +
              ‖(((j x : ℝ) - 2) / (k : ℝ) - ψ x) • T‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ θ + C * (k : ℝ)⁻¹ + (4 * ‖T‖) * (k : ℝ)⁻¹ :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
        _ ≤ 4 * C * (k : ℝ)⁻¹ := by linarith
        _ = ξ x := by simp [ξ, hmin_eq]
    · have hfd0 : fderiv ℝ g x = 0 :=
        (hasFDerivAt_zero_of_notMem_tsupport fun hm ↦ hxG2 (hg_supp_G2 hm)).fderiv
      have hψ_le_min : ψ x ≤ min (φ x) ((k : ℝ)⁻¹) := by
        by_cases hxG1 : x ∈ Gseq 1
        · have hphi_le : φ x ≤ (k : ℝ)⁻¹ := by
            by_contra hlt; push Not at hlt; apply hxG2
            rw [(hstep 2 le_rfl (by omega)).1]
            exact ⟨hG1 ▸ hxG1, by rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, one_div]; exact hlt⟩
          have hψ_le_phi : ψ x ≤ φ x := by dsimp only [ψ]; split_ifs; exact min_le_right _ _
          exact le_min hψ_le_phi (hψ_le_phi.trans hphi_le)
        · rw [show ψ x = 0 by simp [ψ, hxG1]]
          exact le_min (hφ_ran x).1 (inv_nonneg.mpr hk_pos.le)
      rw [hfd0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_ran x).1]
      have hTC : ‖T‖ ≤ 4 * C := by linarith [cylConstant_nonneg T, norm_nonneg T]
      change _ ≤ (4 * C) * min (φ x) ((k : ℝ)⁻¹)
      exact (mul_le_mul hψ_le_min hTC (norm_nonneg T)
        (le_min (hφ_ran x).1 (inv_nonneg.mpr hk_pos.le))).trans_eq (mul_comm _ _)
  obtain ⟨f, Kf, hf_lipQ, hf_memQ, hf_eq_off, hf_distQ, hf_C1, hf_fderiv_H⟩ :=
    exists_c1_lipschitzOnWith_fderiv_sub_le (μ := μ) isClosed_univ (subset_univ H) hH_open T
      le_rfl hg_lip.lipschitzOnWith (fun x _ ↦ hg_mem x) (hφ_cont.continuousOn.congr hψ_eq_H)
      ((continuous_const.mul (hφ_cont.min continuous_const)).continuousOn)
      (fun x _ ↦ mul_nonneg (by positivity) (le_min (hφ_ran x).1 (inv_nonneg.mpr hk_pos.le)))
      (show 0 < θ / (4 * C) by positivity) (ae_restrict_of_ae hae_g)
  have hf_lip : LipschitzWith Kf f := lipschitzOnWith_univ.mp hf_lipQ
  have hf_norm : ∀ x, ‖f x‖ ≤ η := fun x ↦ by
    have h3 : θ / (4 * C) ≤ θ := div_le_self hθ_pos.le (by linarith)
    exact ((norm_add_le (f x - g x) (g x)).trans_eq' (by rw [sub_add_cancel])).trans
      ((add_le_add (hf_distQ x trivial) (hg_norm x)).trans (by linarith))
  have hf_zero_of_phi_zero : ∀ x, φ x = 0 → f x = 0 := fun x hφ0 ↦ by
    have hξ0 : ξ x = 0 := by simp [ξ, hφ0, hk_pos.le]
    have hf_eq : f x = g x := hf_eq_off x ⟨trivial, fun hx ↦ by
      have hlt : 0 < ξ x := hx.2; linarith⟩
    have hx_notG2 : x ∉ Gseq 2 := fun hG2 ↦ by
      have h1k : 0 < (1 : ℝ) / (k : ℝ) := one_div_pos.mpr hk_pos
      have hlt : (1 : ℝ) / (k : ℝ) < φ x := hG2_phi hG2
      linarith
    exact hf_eq.trans (image_eq_zero_of_notMem_tsupport fun hm ↦ hx_notG2 (hg_supp_G2 hm))
  have hf_supp : tsupport f ⊆ tsupport φ :=
    closure_mono fun x hx hφ0 ↦ hx (hf_zero_of_phi_zero x hφ0)
  have hae_f_diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x - ψ x • T‖ ≤ η := by
    have hae_df : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x :=
      ae_differentiableAt_of_lipschitzWith_mem_submodule hf_lip fun x ↦ hf_memQ x trivial
    have hae_fg := ae_fderiv_eq_of_eqOn (μ := μ) isClosed_univ (subset_univ univ) isOpen_univ
      hf_lipQ hg_lip.lipschitzOnWith (fun x _ ↦ hf_memQ x trivial) (fun x _ ↦ hg_mem x)
    rw [Measure.restrict_univ] at hae_fg
    filter_upwards [hae_df, hae_fg, hae_g] with x hx_df hx_fg hx_g
    refine ⟨hx_df, ?_⟩
    have hξ_le : ξ x ≤ 4 * (C / (k : ℝ)) := by
      dsimp [ξ]; rw [← mul_div_assoc, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    by_cases hxH : x ∈ H
    · calc
        ‖fderiv ℝ f x - ψ x • T‖ ≤ ξ x * (1 + θ / (4 * C)) := hf_fderiv_H x hxH
        _ = ξ x + (θ / (4 * C)) * ξ x := by ring
        _ ≤ 4 * (C / (k : ℝ)) + (θ / (4 * C)) * (4 * (C / (k : ℝ))) := by gcongr
        _ = 4 * (C / (k : ℝ)) + θ / (k : ℝ) := by field_simp
        _ ≤ 4 * θ + θ := by
            gcongr; exact div_le_self hθ_pos.le (by exact_mod_cast (by omega : 1 ≤ k))
        _ ≤ η := by linarith
    · rw [(hx_fg (hf_eq_off x ⟨trivial, fun h ↦ hxH h.1⟩)).2.2]
      exact hx_g.trans (hξ_le.trans (by linarith [hCk_le]))
  exact ⟨f, Kf, ψ, H, fun x ↦ hf_memQ x trivial, hf_lip, hf_C1, hf_norm, hf_supp, hae_f_diff,
    hH_open, hEH, hHG1.trans (by rw [hG1, hH1]), hψ_ran, hψ_ind, hψ_eq_H,
    hφ_cont.continuousOn.congr hψ_eq_H, hf_zero_of_phi_zero⟩

end CutoffPrescribedDeriv

end Papers.arxiv_2504_04117
