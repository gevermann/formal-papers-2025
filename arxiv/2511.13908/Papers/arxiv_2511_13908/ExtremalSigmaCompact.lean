module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mita D. Ramabulana, "Delsarte-type extremal
   problems and convolution roots on homogeneous spaces", arXiv:2511.13908 (v1),
   https://arxiv.org/abs/2511.13908, DOI: https://doi.org/10.1007/s00041-026-10251-5. Original
   paper copyright (c) 2025 Mita D. Ramabulana, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13908.Correspondence
public import TauCeti.Analysis.LocallyConvex.Mazur

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import PaperLib.RepresentationTheory.PositiveDefinite.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Existence of Extremal Functions for Delsarte-Type Problems

This module formalizes the existence theory of Section 4.2–4.3 (`main.tex:490-713`) of
Ramabulana's paper *"Delsarte-type extremal problems and convolution roots on homogeneous spaces"*
(`arXiv:2511.13908v1`):

* `IsBiInvariantSet` and **Lemma 9 (`Ksymmetrisation`, `main.tex:502-540`)**: `K`-averaging
  preserves sign-part supports in `K`-bi-invariant sets, positive definiteness, and Haar integrals
  on `C_c(G, ℝ)`.
* Non-emptiness of `F_GK K U V` and `F_quot K U V` (`main.tex:490-492`), positivity `0 < C_GK` and
  upper bound `C_GK ≤ μ.real U`, and `L¹`/`L²` bounds along positive-integral admissible functions.
* **Lemma 10 (`mazur`, `main.tex:542-547`)**: Mazur's lemma for weakly convergent sequences in
  Banach spaces.
* **Theorem 11 (`Ksigmacompactcase`, `main.tex:550-613`)**: existence of an extremal function in
  `F_GK K U V` on `σ`-compact locally compact Hausdorff groups when `U` and `V` are closed
  (`IsClosed V` is explicitly used at `main.tex:569` and proved necessary in
  `ExtremalCounterexamples.lean`; moreover, using positivity `0 < C_GK` along maximizing sequences
  avoids Pier Theorem 8.9(ii'), so the theorem holds without amenability or unimodularity).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped CompactlySupported ComplexOrder ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2511_13908

/-! ### 1. `K`-Bi-Invariant Sets and Lemma 9 -/

theorem IsBiInvariantSet.preimage_subgroup {G : Type*} [Group G] {K : Subgroup G}
    (H : Subgroup G) {U : Set G} (hU : IsBiInvariantSet K U) :
    IsBiInvariantSet (K.subgroupOf H) (((↑) : H → G) ⁻¹' U) := by
  rw [isBiInvariantSet_def]
  intro x hx k₁ k₂
  have hk₁ : ((k₁ : H) : G) ∈ K := Subgroup.mem_subgroupOf.mp k₁.2
  have hk₂ : ((k₂ : H) : G) ∈ K := Subgroup.mem_subgroupOf.mp k₂.2
  exact (isBiInvariantSet_def K U ▸ hU) x hx ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩

private lemma isClosed_subgroup_mul_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) [CompactSpace K] {C : Set G} (hC : IsClosed C) :
    IsClosed ((K : Set G) * C) := by
  let S : Set (K × G) := {p | (p.1 : G)⁻¹ * p.2 ∈ C}
  have hS : IsClosed S :=
    hC.preimage ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd)
  have himg : Prod.snd '' S = (K : Set G) * C := by
    ext x
    simp only [S, mem_image, Prod.exists, mem_ofPred_eq, Set.mem_mul, SetLike.mem_coe]
    constructor
    · rintro ⟨k, x', hx, rfl⟩
      exact ⟨k, k.2, (k : G)⁻¹ * x', hx, by group⟩
    · rintro ⟨k, hk, c, hc, rfl⟩
      exact ⟨⟨k, hk⟩, (k : G) * c, by simpa [mul_assoc] using hc, rfl⟩
  rw [← himg]
  exact isClosedMap_snd_of_compactSpace S hS

private lemma isClosed_mul_subgroup_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) [CompactSpace K] {C : Set G} (hC : IsClosed C) :
    IsClosed (C * (K : Set G)) := by
  let S : Set (K × G) := {p | p.2 * (p.1 : G)⁻¹ ∈ C}
  have hS : IsClosed S :=
    hC.preimage (continuous_snd.mul (continuous_subtype_val.comp continuous_fst).inv)
  have himg : Prod.snd '' S = C * (K : Set G) := by
    ext x
    simp only [S, mem_image, Prod.exists, mem_ofPred_eq, Set.mem_mul, SetLike.mem_coe]
    constructor
    · rintro ⟨k, x', hx, rfl⟩
      exact ⟨x' * (k : G)⁻¹, hx, k, k.2, by group⟩
    · rintro ⟨c, hc, k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, c * (k : G), by simpa [mul_assoc] using hc, rfl⟩
  rw [← himg]
  exact isClosedMap_snd_of_compactSpace S hS

/-- **Lemma 9(i), positive part (`Ksymmetrisation_tsupport_posPart`, `main.tex:504`)**: if `U` is
`K`-bi-invariant and `tsupport f_+ ⊆ U`, then `tsupport (f^K)_+ ⊆ U`. -/
theorem Ksymmetrisation_tsupport_posPart {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (K : Subgroup G) [CompactSpace K]
    {U : Set G} (hU : IsBiInvariantSet K U) {f : G → ℝ} (hf : tsupport (posPartFun f) ⊆ U) :
    tsupport (posPartFun (kAverage K f)) ⊆ U := by
  let C := tsupport (posPartFun f)
  let C' : Set G := (K : Set G) * C * (K : Set G)
  have hC'_closed : IsClosed C' :=
    isClosed_mul_subgroup_left K (isClosed_subgroup_mul_right K (isClosed_tsupport _))
  have hC'_sub : C' ⊆ U := by
    rintro _ ⟨_, ⟨k₁, hk₁, c, hc, rfl⟩, k₂, hk₂, rfl⟩
    exact (isBiInvariantSet_def K U ▸ hU) c (hf hc) ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
  have hsupp : Function.support (posPartFun (kAverage K f)) ⊆ C' := fun g hg ↦ by
    by_contra hg_not
    apply hg
    rw [posPartFun_apply, max_eq_right_iff, kAverage_apply]
    refine integral_nonpos fun k₁ ↦ integral_nonpos fun k₂ ↦ ?_
    have hnot : (k₁ : G) * g * (k₂ : G) ∉ C := fun hmem ↦
      hg_not ⟨(k₁⁻¹ : G) * ((k₁ : G) * g * (k₂ : G)),
        ⟨(k₁⁻¹ : G), K.inv_mem k₁.2, _, hmem, rfl⟩,
        (k₂⁻¹ : G), K.inv_mem k₂.2, by group⟩
    have h0 : posPartFun f ((k₁ : G) * g * (k₂ : G)) = 0 := image_eq_zero_of_notMem_tsupport hnot
    rw [posPartFun_apply, max_eq_right_iff] at h0
    exact h0
  exact (closure_minimal hsupp hC'_closed).trans hC'_sub

/-- **Lemma 9(i), negative part (`Ksymmetrisation_tsupport_negPart`, `main.tex:504`)**: if `U` is
`K`-bi-invariant and `tsupport f_- ⊆ U`, then `tsupport (f^K)_- ⊆ U`. -/
theorem Ksymmetrisation_tsupport_negPart {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (K : Subgroup G) [CompactSpace K]
    {U : Set G} (hU : IsBiInvariantSet K U) {f : G → ℝ} (hf : tsupport (negPartFun f) ⊆ U) :
    tsupport (negPartFun (kAverage K f)) ⊆ U := by
  have hneg_eq : ∀ h : G → ℝ, negPartFun h = posPartFun (-h) := fun h ↦ by
    ext x
    simp [negPartFun_apply, posPartFun_apply]
  have hk_neg : kAverage K (-f) = -kAverage K f := by
    ext x
    simp [kAverage_apply, integral_neg]
  rw [hneg_eq, ← hk_neg]
  rw [hneg_eq] at hf
  exact Ksymmetrisation_tsupport_posPart K hU hf

private lemma continuous_gnsOrbit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {φ : G → ℂ} (hφ_cont : Continuous φ) (hφ : Group.IsPositiveType φ)
    (h1 : φ 1 = 1) :
    Continuous fun g : G ↦ (hφ.gnsTriple h1).π g (hφ.gnsTriple h1).ξ := by
  let T := hφ.gnsTriple h1
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : ∀ g : G, ‖T.π g T.ξ - T.π g₀ T.ξ‖ =
      Real.sqrt (2 - 2 * (φ (g₀⁻¹ * g)).re) := fun g ↦ by
    have hsq : ‖T.π g T.ξ - T.π g₀ T.ξ‖ ^ 2 = 2 - 2 * (φ (g₀⁻¹ * g)).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      have h11 : ⟪T.π g T.ξ, T.π g T.ξ⟫_ℂ = 1 := by
        rw [T.inner_π_ξ_π_ξ, inv_mul_cancel, h1]
      have h22 : ⟪T.π g₀ T.ξ, T.π g₀ T.ξ⟫_ℂ = 1 := by
        rw [T.inner_π_ξ_π_ξ, inv_mul_cancel, h1]
      have h21 : ⟪T.π g₀ T.ξ, T.π g T.ξ⟫_ℂ = φ (g₀⁻¹ * g) := T.inner_π_ξ_π_ξ g₀ g
      have h12 : ⟪T.π g T.ξ, T.π g₀ T.ξ⟫_ℂ = (starRingEnd ℂ) (φ (g₀⁻¹ * g)) := by
        rw [← inner_conj_symm, h21]
      simp only [inner_sub_left, inner_sub_right, h11, h22, h12, h21, map_sub,
        RCLike.one_re, RCLike.conj_re, RCLike.re_to_complex]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hcongr : (fun g : G ↦ ‖T.π g T.ξ - T.π g₀ T.ξ‖) =
      fun g : G ↦ Real.sqrt (2 - 2 * (φ (g₀⁻¹ * g)).re) := funext hnorm_sq
  rw [hcongr]
  have hcont_re : Continuous fun g : G ↦ 2 - 2 * (φ (g₀⁻¹ * g)).re :=
    continuous_const.sub (continuous_const.mul
      (Complex.continuous_re.comp (hφ_cont.comp (continuous_const_mul g₀⁻¹))))
  have h0 : 2 - 2 * (φ (g₀⁻¹ * g₀)).re = 0 := by
    rw [inv_mul_cancel, h1, Complex.one_re]
    ring
  have hlim := (Real.continuous_sqrt.comp hcont_re).tendsto g₀
  rwa [Function.comp_apply, h0, Real.sqrt_zero] at hlim

/-- **Lemma 9(ii) (`Ksymmetrisation_isRealPositiveDefinite`, `main.tex:505, 521-528`)**: if `f` is
continuous and real positive definite on `G`, then `f^K = kAverage K f` is real positive definite.
-/
theorem Ksymmetrisation_isRealPositiveDefinite {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (K : Subgroup G) [CompactSpace K]
    {f : G → ℝ} (hf_cont : Continuous f) (hf_pd : IsRealPositiveDefinite f) :
    IsRealPositiveDefinite (kAverage K f) := by
  by_cases hf1 : f 1 = 0
  · have hzero : f = 0 := hf_pd.eq_zero_of_apply_one_eq_zero hf1
    have hk0 : kAverage K f = 0 := by
      ext g
      simp [kAverage_apply, hzero]
    rw [hk0]
    exact isRealPositiveDefinite_iff.mpr Group.IsPositiveType.zero
  · have hr_pos : 0 < f 1 := lt_of_le_of_ne hf_pd.nonneg_one (Ne.symm hf1)
    set r := f 1
    let φ : G → ℂ := fun g ↦ (r⁻¹ * f g : ℝ)
    have hφ1 : φ 1 = 1 := by
      dsimp only [φ]
      rw [inv_mul_cancel₀ hf1, Complex.ofReal_one]
    have hφ_cont : Continuous φ :=
      Complex.continuous_ofReal.comp (continuous_const.mul hf_cont)
    have hφ_pd : Group.IsPositiveType φ := by
      have heq : φ = r⁻¹ • fun g : G ↦ (f g : ℂ) := by
        ext g
        simp [φ, Complex.real_smul]
      rw [heq]
      exact (isRealPositiveDefinite_iff.mp hf_pd).smul_of_nonneg (inv_nonneg.mpr hr_pos.le)
    let T := hφ_pd.gnsTriple hφ1
    let orbit : K → hφ_pd.gnsSpace := fun k ↦ T.π (k : G) T.ξ
    have horbit_cont : Continuous orbit :=
      (continuous_gnsOrbit hφ_cont hφ_pd hφ1).comp continuous_subtype_val
    have horbit_int : Integrable orbit (haarProb K) :=
      horbit_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let η : hφ_pd.gnsSpace := ∫ k : K, orbit k ∂haarProb K
    have havg_eq : ∀ g : G, Complex.ofReal (r⁻¹ * kAverage K f g) = ⟪η, T.π g η⟫_ℂ := fun g ↦ by
      have hπ_η : T.π g η = ∫ k₂ : K, T.π (g * (k₂ : G)) T.ξ ∂haarProb K := by
        rw [← (T.π g).integral_comp_comm horbit_int]
        refine integral_congr_ae (.of_forall fun k₂ ↦ ?_)
        dsimp only [Function.comp_def, orbit]
        rw [← T.π_mul_apply]
      let Lη : hφ_pd.gnsSpace →L[ℝ] ℂ := (innerSL ℂ η).restrictScalars ℝ
      have hLη_int : Integrable (fun k₂ : K ↦ T.π (g * (k₂ : G)) T.ξ) (haarProb K) :=
        ((continuous_gnsOrbit hφ_cont hφ_pd hφ1).comp
          (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hstep1 : ⟪η, T.π g η⟫_ℂ = ∫ k₂ : K, ⟪η, T.π (g * (k₂ : G)) T.ξ⟫_ℂ ∂haarProb K := by
        change Lη (T.π g η) = _
        rw [hπ_η, ← Lη.integral_comp_comm hLη_int]
        rfl
      have hstep2 : ∀ k₂ : K,
          ⟪η, T.π (g * (k₂ : G)) T.ξ⟫_ℂ =
            ∫ k₁ : K, φ ((k₁ : G) * g * (k₂ : G)) ∂haarProb K := fun k₂ ↦ by
        let w := T.π (g * (k₂ : G)) T.ξ
        let Rw : hφ_pd.gnsSpace →L[ℝ] ℂ :=
          (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp ((innerSL ℂ w).restrictScalars ℝ)
        have hRw_apply (u : hφ_pd.gnsSpace) : Rw u = ⟪u, w⟫_ℂ := by
          change star ⟪w, u⟫_ℂ = ⟪u, w⟫_ℂ
          exact inner_conj_symm u w
        rw [← hRw_apply η, ← Rw.integral_comp_comm horbit_int]
        have hinv_eq :
            (∫ k₁ : K, Rw (orbit k₁) ∂haarProb K) =
              ∫ k₁ : K, φ (((k₁⁻¹ : K) : G) * g * (k₂ : G)) ∂haarProb K := by
          refine integral_congr_ae (.of_forall fun k₁ ↦ ?_)
          dsimp only [Function.comp_def, orbit]
          rw [hRw_apply, T.inner_π_ξ_π_ξ]
          congr 1
          simp [mul_assoc]
        rw [hinv_eq]
        exact integral_inv_eq_self (fun k₁ : K ↦ φ ((k₁ : G) * g * (k₂ : G))) (haarProb K)
      rw [hstep1]
      simp_rw [hstep2]
      let F : K → K → ℂ := fun k₂ k₁ ↦ φ ((k₁ : G) * g * (k₂ : G))
      have hF_cont : Continuous F.uncurry :=
        hφ_cont.comp (((continuous_subtype_val.comp continuous_snd).mul continuous_const).mul
          (continuous_subtype_val.comp continuous_fst))
      have hswap := integral_integral_swap_of_hasCompactSupport (f := F) (μ := haarProb K)
        (ν := haarProb K) hF_cont (HasCompactSupport.of_compactSpace _)
      change _ = ∫ k₂ : K, (∫ k₁ : K, F k₂ k₁ ∂haarProb K) ∂haarProb K
      rw [hswap]
      dsimp only [F, φ]
      rw [kAverage_apply, ← integral_const_mul]
      have houter :
          Integrable (fun k₁ : K ↦ r⁻¹ * ∫ k₂ : K, f ((k₁ : G) * g * (k₂ : G)) ∂haarProb K)
            (haarProb K) := by
        have hc : Continuous fun k₁ : K ↦ ∫ k₂ : K, f ((k₁ : G) * g * (k₂ : G)) ∂haarProb K := by
          rw [← continuousOn_univ]
          exact continuousOn_integral_of_compact_support (μ := haarProb K) isCompact_univ
            (hf_cont.comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
              (continuous_subtype_val.comp continuous_snd))).continuousOn
            fun _ _ _ hx ↦ (hx (mem_univ _)).elim
        exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
      change (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)
          (∫ k₁ : K, r⁻¹ * ∫ k₂ : K, f ((k₁ : G) * g * (k₂ : G)) ∂haarProb K ∂haarProb K) = _
      rw [← (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).integral_comp_comm houter]
      refine integral_congr_ae (.of_forall fun k₁ ↦ ?_)
      dsimp only [Function.comp_def]
      have hinner_int : Integrable (fun k₂ : K ↦ f ((k₁ : G) * g * (k₂ : G))) (haarProb K) :=
        (hf_cont.comp
          (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_const_mul,
        ← (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).integral_comp_comm (hinner_int.const_mul r⁻¹)]
      rfl
    have hpd_scaled : Group.IsPositiveType (fun g : G ↦ Complex.ofReal (r⁻¹ * kAverage K f g)) := by
      have heq := funext havg_eq
      rw [heq]
      exact T.isUnitary.isPositiveType_inner η
    rw [isRealPositiveDefinite_iff]
    have hrecover : (fun g : G ↦ Complex.ofReal (kAverage K f g)) =
        r • fun g : G ↦ Complex.ofReal (r⁻¹ * kAverage K f g) := by
      ext g
      rw [Pi.smul_apply, Complex.real_smul, ← Complex.ofReal_mul, ← mul_assoc,
        mul_inv_cancel₀ hf1, one_mul]
    rw [hrecover]
    exact hpd_scaled.smul_of_nonneg hr_pos.le

/-- **Lemma 9(iii) (`Ksymmetrisation_integral_eq`, `main.tex:506-509, 530-540`)**: for any
`f ∈ C_c(G, ℝ)`, `∫_G f^K(g) dμ(g) = ∫_G f(g) dμ(g)`. -/
theorem Ksymmetrisation_integral_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G) [CompactSpace K]
    {f : G → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ∫ g, kAverage K f g ∂μ = ∫ g, f g ∂μ := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  let F₁ : G → K → ℝ := fun g k₁ ↦ ∫ k₂ : K, f ((k₁ : G) * g * (k₂ : G)) ∂haarProb K
  have hF₁_cont : Continuous F₁.uncurry := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support (μ := haarProb K) isCompact_univ
      (hf_cont.comp (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
        (continuous_fst.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd))).continuousOn
      fun _ _ _ hx ↦ (hx (mem_univ _)).elim
  have hF₁_supp : HasCompactSupport F₁.uncurry := by
    refine HasCompactSupport.of_support_subset_isCompact
      (((hK.mul hf_supp).mul hK).prod isCompact_univ)
      fun ⟨g, k₁⟩ hne ↦ ⟨?_, mem_univ _⟩
    by_contra hg_not
    apply hne
    refine integral_eq_zero_of_ae (.of_forall fun k₂ ↦ ?_)
    have hnot : (k₁ : G) * g * (k₂ : G) ∉ tsupport f := fun hmem ↦
      hg_not ⟨(k₁⁻¹ : G) * ((k₁ : G) * g * (k₂ : G)),
        ⟨(k₁⁻¹ : G), K.inv_mem k₁.2, _, hmem, rfl⟩,
        (k₂⁻¹ : G), K.inv_mem k₂.2, by group⟩
    exact image_eq_zero_of_notMem_tsupport hnot
  have hswap₁ := integral_integral_swap_of_hasCompactSupport (f := F₁) (μ := μ) (ν := haarProb K)
    hF₁_cont hF₁_supp
  have hlhs : (∫ g, kAverage K f g ∂μ) = ∫ g, (∫ k₁ : K, F₁ g k₁ ∂haarProb K) ∂μ :=
    integral_congr_ae (.of_forall fun g ↦ kAverage_apply K f g)
  rw [hlhs, hswap₁]
  have hinner : ∀ k₁ : K, (∫ g, F₁ g k₁ ∂μ) = ∫ g, f g ∂μ := fun k₁ ↦ by
    let F₂ : G → K → ℝ := fun g k₂ ↦ f ((k₁ : G) * g * (k₂ : G))
    have hF₂_cont : Continuous F₂.uncurry :=
      hf_cont.comp ((continuous_const.mul continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))
    have hF₂_supp : HasCompactSupport F₂.uncurry :=
      HasCompactSupport.of_support_subset_isCompact (((hK.mul hf_supp).mul hK).prod isCompact_univ)
        fun ⟨g, k₂⟩ hne ↦ ⟨⟨(k₁⁻¹ : G) * ((k₁ : G) * g * (k₂ : G)),
          ⟨(k₁⁻¹ : G), K.inv_mem k₁.2, _, subset_tsupport _ hne, rfl⟩,
          (k₂⁻¹ : G), K.inv_mem k₂.2, by group⟩, mem_univ _⟩
    have hswap₂ := integral_integral_swap_of_hasCompactSupport (f := F₂) (μ := μ)
      (ν := haarProb K) hF₂_cont hF₂_supp
    change (∫ g, (∫ k₂ : K, F₂ g k₂ ∂haarProb K) ∂μ) = _
    rw [hswap₂]
    have hconst : ∀ k₂ : K, (∫ g, F₂ g k₂ ∂μ) = ∫ g, f g ∂μ := fun k₂ ↦ by
      dsimp only [F₂]
      have hleft : (∫ g, f ((k₁ : G) * g * (k₂ : G)) ∂μ) = ∫ g, f (g * (k₂ : G)) ∂μ := by
        simpa [mul_assoc] using integral_mul_left_eq_self (fun g ↦ f (g * (k₂ : G))) (k₁ : G)
      rw [hleft, integral_mul_right_mem_isCompact μ hK k₂.2 hf_cont hf_supp]
    simp_rw [hconst]
    rw [integral_const, probReal_univ, one_smul]
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul]

/-- **Lemma 9 (`Ksymmetrisation`, `main.tex:502-511`)**: combined `K`-symmetrisation properties
(support preservation for `f_+` and `f_-`, positive definiteness, and Haar integral invariance) for
`f ∈ C_c(G, ℝ)`. -/
theorem Ksymmetrisation {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G) [CompactSpace K]
    {U : Set G} (hU : IsBiInvariantSet K U) (f : C_c(G, ℝ)) :
    (tsupport (posPartFun f) ⊆ U → tsupport (posPartFun (kAverage K f)) ⊆ U) ∧
      (tsupport (negPartFun f) ⊆ U → tsupport (negPartFun (kAverage K f)) ⊆ U) ∧
      (IsRealPositiveDefinite f → IsRealPositiveDefinite (kAverage K f)) ∧
      ∫ g, kAverage K f g ∂μ = ∫ g, f g ∂μ :=
  ⟨Ksymmetrisation_tsupport_posPart K hU, Ksymmetrisation_tsupport_negPart K hU,
    Ksymmetrisation_isRealPositiveDefinite K f.continuous,
    Ksymmetrisation_integral_eq μ K f.continuous f.hasCompactSupport⟩

/-! ### 2. Non-Emptiness of `F_GK`/`F_quot`, Positivity of `C_GK`, and `L¹`/`L²` Estimates -/

private lemma tsupport_const_smul_subset {G : Type*} [TopologicalSpace G] (c : ℝ) (g : G → ℝ) :
    tsupport (c • g) ⊆ tsupport g :=
  closure_minimal (fun _ hx ↦ subset_tsupport g (right_ne_zero_of_mul hx)) (isClosed_tsupport g)

/-- Construction of a nonnegative compactly supported witness `φ₀ ∈ F_GK K U V` with strictly
positive Haar integral (`main.tex:491`). -/
theorem exists_nonneg_hasCompactSupport_mem_F_GK {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G) [CompactSpace K]
    {U : Set G} (hU_nhds : U ∈ 𝓝 (1 : G)) (hU_bi : IsBiInvariantSet K U) (V : Set G) :
    ∃ φ₀ ∈ F_GK K U V, (∀ g : G, 0 ≤ φ₀ g) ∧ HasCompactSupport φ₀ ∧ 0 < ∫ g, φ₀ g ∂μ := by
  have hmul_nhds : (fun p : G × G ↦ p.1 * p.2) ⁻¹' U ∈ 𝓝 ((1 : G), (1 : G)) :=
    continuous_mul.continuousAt (by simpa using hU_nhds)
  obtain ⟨A₁, hA₁, A₂, hA₂, hprod⟩ := mem_nhds_prod_iff.mp hmul_nhds
  let W₀ : Set G := (A₁ ∩ A₂) ∩ (A₁ ∩ A₂)⁻¹
  have hW₀_nhds : W₀ ∈ 𝓝 (1 : G) :=
    inter_mem (inter_mem hA₁ hA₂) (inv_mem_nhds_one G (inter_mem hA₁ hA₂))
  obtain ⟨C₁, hC₁_nhds, hC₁_sub, hC₁_comp⟩ := local_compact_nhds hW₀_nhds
  let W : Set G := C₁ ∩ C₁⁻¹
  have hW_nhds : W ∈ 𝓝 (1 : G) := inter_mem hC₁_nhds (inv_mem_nhds_one G hC₁_nhds)
  have hW_comp : IsCompact W := hC₁_comp.inter_right hC₁_comp.inv.isClosed
  have hW_symm : ∀ x : G, x⁻¹ ∈ W ↔ x ∈ W := fun x ↦ by
    simp [W, and_comm]
  have hWW_sub : W * W ⊆ U := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hxW₀ : x ∈ W₀ := hC₁_sub hx.1
    have hyW₀ : y ∈ W₀ := hC₁_sub hy.1
    exact hprod (Set.mk_mem_prod hxW₀.1.1 hyW₀.1.2)
  obtain ⟨u₀, hu₀1, hu₀c, hu₀W, hu₀01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton isOpen_interior
      (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hW_nhds))
  let u : G → ℝ := fun x ↦ u₀ x + u₀ x⁻¹
  have hu_cont : Continuous u := u₀.continuous.add (u₀.continuous.comp continuous_inv)
  have hu_nonneg : ∀ x : G, 0 ≤ u x := fun x ↦ add_nonneg (hu₀01 x).1 (hu₀01 x⁻¹).1
  have hu_symm : ∀ x : G, u x⁻¹ = u x := fun x ↦ by
    dsimp only [u]
    rw [inv_inv, add_comm]
  have hu1 : u 1 = 2 := by
    dsimp only [u]
    rw [inv_one, hu₀1 (mem_singleton 1)]
    norm_num
  have hu_supp_W : Function.support u ⊆ W := fun x hx ↦ by
    by_contra hxW
    have hxW' : x⁻¹ ∉ W := fun h ↦ hxW ((hW_symm x).mp h)
    have h0a : u₀ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hxW (interior_subset (hu₀W hm))
    have h0b : u₀ x⁻¹ = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hxW' (interior_subset (hu₀W hm))
    exact hx (by simp [u, h0a, h0b])
  have hu_supp : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact hW_comp hu_supp_W
  let ψ : G → ℝ := groupConvReal μ u u
  have hψ_cont : Continuous ψ := by
    let F : G → G → ℝ := fun x y ↦ u y * u (y⁻¹ * x)
    have hFc : Continuous F.uncurry :=
      (hu_cont.comp continuous_snd).mul (hu_cont.comp (continuous_snd.inv.mul continuous_fst))
    have hψ_eq : ψ = fun x ↦ ∫ y, F x y ∂μ := funext fun x ↦ groupConvReal_apply μ u u x
    rw [hψ_eq]
    exact TauCeti.continuous_integral_of_compact_support μ hW_comp hFc
      fun _ y hne ↦ hu_supp_W (left_ne_zero_of_mul hne)
  have hψ_pd : IsRealPositiveDefinite ψ := by
    have hu_L2 : MemLp u 2 μ :=
      (memLp_two_iff_integrable_sq (hu_cont.aestronglyMeasurable (μ := μ))).mpr
        ((hu_cont.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hW_comp fun x hx ↦
            hu_supp_W fun h0 ↦ hx (by simp [h0])))
    let uℂ : G → ℂ := fun x ↦ (u x : ℂ)
    have huℂ_L2 : MemLp uℂ 2 μ := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp_memLp' hu_L2
    have hconv_eq : (fun x : G ↦ (ψ x : ℂ)) = groupConv μ uℂ (groupSharp uℂ) := by
      ext x
      dsimp only [ψ]
      rw [groupConvReal_apply, groupConv_apply]
      have hint : Integrable (fun y : G ↦ u y * u (y⁻¹ * x)) μ :=
        (hu_cont.mul
          (hu_cont.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hW_comp fun y hy ↦
            hu_supp_W (left_ne_zero_of_mul hy))
      change (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (∫ y, u y * u (y⁻¹ * x) ∂μ) = _
      rw [← (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).integral_comp_comm hint]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [Function.comp_def, Complex.ofRealCLM_apply, uℂ]
      rw [groupSharp_apply, mul_inv_rev, inv_inv, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      congr 2
      rw [← hu_symm (x⁻¹ * y), show (x⁻¹ * y)⁻¹ = y⁻¹ * x by group]
    rw [isRealPositiveDefinite_iff, hconv_eq, funext (groupConv_groupSharp_eq_inner μ huℂ_L2)]
    exact Lp.isPositiveType_inner_leftTranslation (huℂ_L2.toLp uℂ)
  have hψ_nonneg : ∀ x : G, 0 ≤ ψ x := fun x ↦ by
    dsimp only [ψ]
    rw [groupConvReal_apply]
    exact integral_nonneg fun y ↦ mul_nonneg (hu_nonneg y) (hu_nonneg (y⁻¹ * x))
  have hψ1_pos : 0 < ψ 1 := by
    dsimp only [ψ]
    rw [groupConvReal_apply]
    exact (hu_cont.mul
      (hu_cont.comp (continuous_inv.mul
        continuous_const))).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_support_subset_isCompact hW_comp fun y hy ↦
        hu_supp_W (left_ne_zero_of_mul hy))
      (fun y ↦ mul_nonneg (hu_nonneg y) (hu_nonneg (y⁻¹ * 1)))
      (x := 1) (by simp [hu1])
  have hsupp_WW : Function.support ψ ⊆ W * W := fun x hx ↦ by
    by_contra hx_not
    apply hx
    dsimp only [ψ]
    rw [groupConvReal_apply]
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    simp only [Pi.zero_apply]
    by_cases hy : y ∈ W
    · have hyx : y⁻¹ * x ∉ W := fun hm ↦ hx_not ⟨y, hy, y⁻¹ * x, hm, by group⟩
      have h0 : u (y⁻¹ * x) = 0 := Function.notMem_support.mp fun hm ↦ hyx (hu_supp_W hm)
      rw [h0, mul_zero]
    · have h0 : u y = 0 := Function.notMem_support.mp fun hm ↦ hy (hu_supp_W hm)
      rw [h0, zero_mul]
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (hW_comp.mul hW_comp) hsupp_WW
  have hψ_tsupp_U : tsupport (posPartFun ψ) ⊆ U := by
    have hpos_eq : posPartFun ψ = ψ :=
      funext fun x ↦ (posPartFun_apply ψ x).trans (max_eq_left (hψ_nonneg x))
    rw [hpos_eq]
    exact (closure_minimal hsupp_WW (hW_comp.mul hW_comp).isClosed).trans hWW_sub
  let ψK : G → ℝ := kAverage K ψ
  have hψK_cont : Continuous ψK := continuous_kAverage K hψ_cont
  have hψK_supp : HasCompactSupport ψK := hasCompactSupport_kAverage K hψ_supp
  have hψK_pd : IsRealPositiveDefinite ψK :=
    Ksymmetrisation_isRealPositiveDefinite K hψ_cont hψ_pd
  have hψK_bi : TauCeti.IsBiInvariant K ψK := isBiInvariant_kAverage K ψ
  have hψK_nonneg : ∀ x : G, 0 ≤ ψK x := fun x ↦ by
    dsimp only [ψK]
    rw [kAverage_apply]
    exact integral_nonneg fun k₁ ↦ integral_nonneg fun k₂ ↦ hψ_nonneg _
  have hψ_int_pos : 0 < ∫ g, ψ g ∂μ :=
    hψ_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hψ_supp hψ_nonneg hψ1_pos.ne'
  have hψK_int_pos : 0 < ∫ g, ψK g ∂μ := by
    rwa [Ksymmetrisation_integral_eq μ K hψ_cont hψ_supp]
  have hψK1_ne : ψK 1 ≠ 0 := by
    intro h0
    have hzero : ψK = 0 := hψK_pd.eq_zero_of_apply_one_eq_zero h0
    simp [hzero] at hψK_int_pos
  have hψK1_pos : 0 < ψK 1 := lt_of_le_of_ne hψK_pd.nonneg_one (Ne.symm hψK1_ne)
  let φ₀ : G → ℝ := (ψK 1)⁻¹ • ψK
  have hφ₀_nonneg : ∀ g : G, 0 ≤ φ₀ g := fun g ↦
    mul_nonneg (inv_nonneg.mpr hψK1_pos.le) (hψK_nonneg g)
  have hφ₀_supp : HasCompactSupport φ₀ := hψK_supp.smul_left
  have hφ₀_mem : φ₀ ∈ F_GK K U V := by
    rw [mem_F_GK_iff, mem_P1_GK_iff, mem_P_GK_iff]
    refine ⟨⟨⟨continuous_const.mul hψK_cont, hψK_pd.smul_of_nonneg (inv_nonneg.mpr hψK1_pos.le),
      hψK_bi.smul _⟩, inv_mul_cancel₀ hψK1_ne⟩, ?_, ?_⟩
    · have hpos_eq : posPartFun φ₀ = (ψK 1)⁻¹ • posPartFun ψK := by
        ext g
        simp [φ₀, posPartFun_apply, max_eq_left (hψK_nonneg g),
          max_eq_left (mul_nonneg (inv_nonneg.mpr hψK1_pos.le) (hψK_nonneg g))]
      rw [hpos_eq]
      exact (tsupport_const_smul_subset _ _).trans
        (Ksymmetrisation_tsupport_posPart K hU_bi hψ_tsupp_U)
    · have hneg_zero : negPartFun φ₀ = 0 := by
        ext g
        rw [Pi.zero_apply, negPartFun_apply, max_eq_right_iff, neg_nonpos]
        exact hφ₀_nonneg g
      rw [hneg_zero]
      exact (closure_minimal (fun _ hx ↦ (hx rfl).elim) isClosed_empty).trans (Set.empty_subset V)
  refine ⟨φ₀, hφ₀_mem, hφ₀_nonneg, hφ₀_supp, ?_⟩
  change 0 < ∫ g, (ψK 1)⁻¹ * ψK g ∂μ
  rw [integral_const_mul]
  exact mul_pos (inv_pos.mpr hψK1_pos) hψK_int_pos

/-- Non-emptiness of `F_GK K U V` and `F_quot K U V` (`main.tex:490-492`). -/
theorem nonempty_F_GK_and_F_quot {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K : Subgroup G) [CompactSpace K] {U : Set G} (hU_nhds : U ∈ 𝓝 (1 : G))
    (hU_bi : IsBiInvariantSet K U) (V : Set G) :
    (F_GK K U V).Nonempty ∧ (F_quot K U V).Nonempty := by
  obtain ⟨φ₀, hφ₀, _, _, _⟩ :=
    exists_nonneg_hasCompactSupport_mem_F_GK (Measure.haar : Measure G) K hU_nhds hU_bi V
  exact ⟨⟨φ₀, hφ₀⟩, ⟨(correspondence_F_GK_equiv_F_quot K U V ⟨φ₀, hφ₀⟩).1,
    (correspondence_F_GK_equiv_F_quot K U V ⟨φ₀, hφ₀⟩).2⟩⟩

private lemma integrable_posPartFun_and_le {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) {K : Subgroup G} {U V : Set G}
    (hU_meas : MeasurableSet U) (hU_fin : μ U ≠ ⊤) {f : G → ℝ} (hf : f ∈ F_GK K U V) :
    Integrable (posPartFun f) μ ∧ ∫ g, posPartFun f g ∂μ ≤ μ.real U ∧ ∫ g, f g ∂μ ≤ μ.real U := by
  obtain ⟨hP1, hU_supp, _⟩ := mem_F_GK_iff.mp hf
  obtain ⟨hP, h1⟩ := mem_P1_GK_iff.mp hP1
  obtain ⟨hf_cont, hf_pd, _⟩ := mem_P_GK_iff.mp hP
  have hf_bdd : ∀ g : G, |f g| ≤ 1 := fun g ↦ hf_pd.abs_le_one h1 g
  have hpos_cont : Continuous (posPartFun f) := continuous_posPartFun hf_cont
  have hpos_le : ∀ g : G, posPartFun f g ≤ U.indicator 1 g := fun g ↦ by
    by_cases hgU : g ∈ U
    · simp only [hgU, indicator_of_mem, Pi.one_apply, posPartFun_apply]
      exact max_le ((le_abs_self _).trans (hf_bdd g)) zero_le_one
    · have hnot : g ∉ tsupport (posPartFun f) := fun hm ↦ hgU (hU_supp hm)
      rw [image_eq_zero_of_notMem_tsupport hnot]
      simp [hgU]
  have hind_int : Integrable (U.indicator (1 : G → ℝ)) μ :=
    integrable_indicator_iff hU_meas |>.mpr (integrableOn_const hU_fin)
  have hpos_int : Integrable (posPartFun f) μ :=
    hind_int.mono' hpos_cont.aestronglyMeasurable
      (.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (posPartFun_nonneg f g)]
        exact hpos_le g)
  have hpos_int_le : ∫ g, posPartFun f g ∂μ ≤ μ.real U := by
    calc ∫ g, posPartFun f g ∂μ ≤ ∫ g, U.indicator (1 : G → ℝ) g ∂μ :=
          integral_mono hpos_int hind_int hpos_le
      _ = μ.real U := by
          change ∫ g, U.indicator (fun _ : G ↦ (1 : ℝ)) g ∂μ = μ.real U
          rw [integral_indicator_const _ hU_meas, smul_eq_mul, mul_one]
  refine ⟨hpos_int, hpos_int_le, ?_⟩
  by_cases hf_int : Integrable f μ
  · have hneg_int : Integrable (negPartFun f) μ := by
      have heq : negPartFun f = posPartFun f - f :=
        funext fun x ↦ by rw [Pi.sub_apply]; linarith [posPartFun_sub_negPartFun f x]
      rw [heq]
      exact hpos_int.sub hf_int
    have hint_eq : ∫ g, f g ∂μ = ∫ g, posPartFun f g ∂μ - ∫ g, negPartFun f g ∂μ := by
      have hcongr : (∫ g, f g ∂μ) = ∫ g, (posPartFun f g - negPartFun f g) ∂μ :=
        integral_congr_ae (.of_forall fun g ↦ (posPartFun_sub_negPartFun f g).symm)
      rw [hcongr]
      exact integral_sub hpos_int hneg_int
    have hneg_nonneg : 0 ≤ ∫ g, negPartFun f g ∂μ := integral_nonneg (negPartFun_nonneg f)
    linarith
  · rw [integral_undef hf_int]
    exact ENNReal.toReal_nonneg

/-- Strict positivity and finite upper bound `0 < C_GK μ K U V ≤ μ.real U` (`main.tex:491, 554`).
-/
theorem C_GK_pos_and_le {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G) [CompactSpace K]
    {U : Set G} (hU_meas : MeasurableSet U) (hU_nhds : U ∈ 𝓝 (1 : G))
    (hU_bi : IsBiInvariantSet K U) (hU_fin : μ U ≠ ⊤) (V : Set G) :
    BddAbove ((fun φ ↦ ∫ g, φ g ∂μ) '' F_GK K U V) ∧
      0 < C_GK μ K U V ∧ C_GK μ K U V ≤ μ.real U := by
  have hbdd : BddAbove ((fun φ ↦ ∫ g, φ g ∂μ) '' F_GK K U V) := by
    refine ⟨μ.real U, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact (integrable_posPartFun_and_le μ hU_meas hU_fin hf).2.2
  obtain ⟨φ₀, hφ₀_mem, _, _, hφ₀_pos⟩ :=
    exists_nonneg_hasCompactSupport_mem_F_GK μ K hU_nhds hU_bi V
  have hpos : 0 < C_GK μ K U V := by
    rw [C_GK_def]
    exact hφ₀_pos.trans_le (le_csSup hbdd ⟨φ₀, hφ₀_mem, rfl⟩)
  have hle : C_GK μ K U V ≤ μ.real U := by
    rw [C_GK_def]
    refine csSup_le ⟨∫ g, φ₀ g ∂μ, φ₀, hφ₀_mem, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact (integrable_posPartFun_and_le μ hU_meas hU_fin hf).2.2
  exact ⟨hbdd, hpos, hle⟩

private lemma integrable_and_memLp_of_integral_pos {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) {K : Subgroup G} {U V : Set G}
    (hU_meas : MeasurableSet U) (hU_fin : μ U ≠ ⊤) {f : G → ℝ} (hf : f ∈ F_GK K U V)
    (hpos : 0 < ∫ g, f g ∂μ) :
    Integrable f μ ∧ ∫ g, |f g| ∂μ ≤ 2 * μ.real U ∧
      ∃ hf2 : MemLp f 2 μ, ‖hf2.toLp f‖ ≤ Real.sqrt (2 * μ.real U) := by
  have hf_int : Integrable f μ := by
    by_contra hnot
    rw [integral_undef hnot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨hpos_int, hpos_le, _⟩ := integrable_posPartFun_and_le μ hU_meas hU_fin hf
  have hneg_eq : negPartFun f = posPartFun f - f :=
    funext fun x ↦ by rw [Pi.sub_apply]; linarith [posPartFun_sub_negPartFun f x]
  have hneg_int : Integrable (negPartFun f) μ := hneg_eq ▸ hpos_int.sub hf_int
  have hneg_le : ∫ g, negPartFun f g ∂μ ≤ μ.real U := by
    have h1 : ∫ g, negPartFun f g ∂μ = ∫ g, posPartFun f g ∂μ - ∫ g, f g ∂μ := by
      have hcongr : (∫ g, negPartFun f g ∂μ) = ∫ g, (posPartFun f g - f g) ∂μ :=
        integral_congr_ae (.of_forall fun g ↦ by linarith [posPartFun_sub_negPartFun f g])
      rw [hcongr]
      exact integral_sub hpos_int hf_int
    linarith
  have habs_le : ∫ g, |f g| ∂μ ≤ 2 * μ.real U := by
    have hcongr : (∫ g, |f g| ∂μ) = ∫ g, (posPartFun f g + negPartFun f g) ∂μ :=
      integral_congr_ae (.of_forall fun g ↦ (posPartFun_add_negPartFun f g).symm)
    rw [hcongr, integral_add hpos_int hneg_int]
    linarith
  obtain ⟨hP1, _, _⟩ := mem_F_GK_iff.mp hf
  obtain ⟨hP, h1⟩ := mem_P1_GK_iff.mp hP1
  obtain ⟨hf_cont, hf_pd, _⟩ := mem_P_GK_iff.mp hP
  have hf_bdd : ∀ g : G, |f g| ≤ 1 := fun g ↦ hf_pd.abs_le_one h1 g
  have hsq_le : ∀ g : G, |f g| ^ 2 ≤ |f g| := fun g ↦ by
    nlinarith [abs_nonneg (f g), hf_bdd g]
  have hf2 : MemLp f 2 μ := by
    refine (memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable).mpr ?_
    refine hf_int.norm.mono' (hf_cont.pow 2).aestronglyMeasurable (.of_forall fun g ↦ ?_)
    have h0 : 0 ≤ f g ^ 2 := sq_nonneg (f g)
    rw [Real.norm_of_nonneg h0, ← sq_abs]
    exact hsq_le g
  refine ⟨hf_int, habs_le, hf2, ?_⟩
  have hnorm_sq : ‖hf2.toLp f‖ ^ 2 ≤ 2 * μ.real U := by
    rw [← real_inner_self_eq_norm_sq (hf2.toLp f), L2.inner_def]
    have hsq_ae : (fun g ↦ inner ℝ (hf2.toLp f g) (hf2.toLp f g)) =ᵐ[μ]
        fun g ↦ f g ^ 2 := by
      filter_upwards [hf2.coeFn_toLp] with g hg
      simp [hg, sq]
    rw [integral_congr_ae hsq_ae]
    have hsq_int : Integrable (fun g ↦ f g ^ 2) μ :=
      (memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable).mp hf2
    calc ∫ g, f g ^ 2 ∂μ ≤ ∫ g, |f g| ∂μ :=
          integral_mono hsq_int hf_int.norm fun g ↦ by simpa [sq_abs] using hsq_le g
      _ ≤ 2 * μ.real U := habs_le
  exact Real.le_sqrt_of_sq_le hnorm_sq

/-! ### 3. Lemma 10 (`mazur`) and Theorem 11 (`Ksigmacompactcase`) -/

/-- **Lemma 10 (`mazur`, `main.tex:542-547`, Mazur's Lemma)**: if `(x_n)` converges weakly to `x`
in a real normed space `E`, there exists a sequence `(y_n)` with `y_n ∈ conv(⋃_{i ≥ n} {x_i})`
converging strongly (in norm) to `x`. -/
theorem mazur {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x_seq : ℕ → E} {x : E}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ E (x_seq n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    ∃ y_seq : ℕ → E,
      (∀ n : ℕ, y_seq n ∈ convexHull ℝ (⋃ i ≥ n, ({x_seq i} : Set E))) ∧
      Tendsto y_seq atTop (𝓝 x) := by
  obtain ⟨s, w, hw_nonneg, hw_sum, hlim⟩ := TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hw
  refine ⟨fun n ↦ ∑ i ∈ s n, w n i • x_seq (n + i), fun n ↦ ?_, hlim⟩
  exact (convex_convexHull ℝ _).sum_mem (fun i hi ↦ hw_nonneg n i hi) (hw_sum n) fun i _ ↦
    subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨n + i, Nat.le_add_right n i, rfl⟩)

private lemma intPosType_of_continuous_realPD {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → ℝ} (hf_cont : Continuous f) (hf_pd : IsRealPositiveDefinite f) (φ : C_c(G, ℂ)) :
    (∫ y, ∫ x, star (φ y) * φ x * (f (y⁻¹ * x) : ℂ) ∂μ ∂μ).im = 0 ∧
      0 ≤ (∫ y, ∫ x, star (φ y) * φ x * (f (y⁻¹ * x) : ℂ) ∂μ ∂μ).re := by
  by_cases hf1 : f 1 = 0
  · have hzero : f = 0 := hf_pd.eq_zero_of_apply_one_eq_zero hf1
    simp [hzero]
  · have hr_pos : 0 < f 1 := lt_of_le_of_ne hf_pd.nonneg_one (Ne.symm hf1)
    set r := f 1
    let ψ : G → ℂ := fun g ↦ (r⁻¹ * f g : ℝ)
    have hψ1 : ψ 1 = 1 := by
      dsimp only [ψ]
      rw [inv_mul_cancel₀ hf1, Complex.ofReal_one]
    have hψ_cont : Continuous ψ :=
      Complex.continuous_ofReal.comp (continuous_const.mul hf_cont)
    have hψ_pd : Group.IsPositiveType ψ := by
      have heq : ψ = r⁻¹ • fun g : G ↦ (f g : ℂ) := by
        ext g
        simp [ψ, Complex.real_smul]
      rw [heq]
      exact (isRealPositiveDefinite_iff.mp hf_pd).smul_of_nonneg (inv_nonneg.mpr hr_pos.le)
    let T := hψ_pd.gnsTriple hψ1
    let F : G → hψ_pd.gnsSpace := fun x ↦ φ x • T.π x T.ξ
    have hF_cont : Continuous F :=
      φ.continuous.smul (continuous_gnsOrbit hψ_cont hψ_pd hψ1)
    have hF_supp : HasCompactSupport F :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ by
        by_contra hnot
        exact hx (by simp [F, image_eq_zero_of_notMem_tsupport hnot])
    have hF_int : Integrable F μ := hF_cont.integrable_of_hasCompactSupport hF_supp
    let v : hψ_pd.gnsSpace := ∫ x, F x ∂μ
    have hv_inner : ∫ y, ∫ x, star (φ y) * φ x * ψ (y⁻¹ * x) ∂μ ∂μ = ⟪v, v⟫_ℂ := by
      let R : hψ_pd.gnsSpace →L[ℝ] ℂ :=
        (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp ((innerSL ℂ v).restrictScalars ℝ)
      have hR_apply (u : hψ_pd.gnsSpace) : R u = ⟪u, v⟫_ℂ := inner_conj_symm u v
      have h1 : ⟪v, v⟫_ℂ = ∫ y, ⟪F y, v⟫_ℂ ∂μ := by
        rw [← hR_apply v, ← R.integral_comp_comm hF_int]
        exact integral_congr_ae (.of_forall fun y ↦ hR_apply (F y))
      rw [h1]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      let Ly : hψ_pd.gnsSpace →L[ℝ] ℂ := (innerSL ℂ (F y)).restrictScalars ℝ
      have h2 : ⟪F y, v⟫_ℂ = ∫ x, ⟪F y, F x⟫_ℂ ∂μ := by
        change Ly v = _
        rw [← Ly.integral_comp_comm hF_int]
        rfl
      rw [h2]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [F]
      rw [inner_smul_left, inner_smul_right, T.inner_π_ξ_π_ξ, RCLike.star_def]
      ring
    have hv_norm : ∫ y, ∫ x, star (φ y) * φ x * ψ (y⁻¹ * x) ∂μ ∂μ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [hv_inner, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      norm_cast
    have hf_eq : ∀ y x : G, star (φ y) * φ x * (f (y⁻¹ * x) : ℂ) =
        (r : ℂ) * (star (φ y) * φ x * ψ (y⁻¹ * x)) := fun y x ↦ by
      dsimp only [ψ]
      rw [Complex.ofReal_mul, Complex.ofReal_inv]
      calc star (φ y) * φ x * (f (y⁻¹ * x) : ℂ)
          = ((r : ℂ) * (r : ℂ)⁻¹) * (star (φ y) * φ x * (f (y⁻¹ * x) : ℂ)) := by
            rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hf1), one_mul]
        _ = (r : ℂ) * (star (φ y) * φ x * ((r : ℂ)⁻¹ * (f (y⁻¹ * x) : ℂ))) := by ring
    simp_rw [hf_eq, integral_const_mul, hv_norm, ← Complex.ofReal_mul]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩

private lemma continuous_finset_sum_aux {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t hat ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integrable_finset_sum_aux {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_aux {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a t))
        (integrable_finset_sum_aux μ t fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma ae_comp_mul_right_of_ae_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {f₁ f₂ : G → ℝ} (hae : f₁ =ᵐ[μ] f₂) (g : G) :
    (fun x ↦ f₁ (x * g)) =ᵐ[μ] fun x ↦ f₂ (x * g) := by
  have h0 : eLpNorm (fun x ↦ f₁ x - f₂ x) 1 μ = 0 :=
    (eLpNorm_eq_zero_iff one_ne_zero).mpr (hae.mono fun x hx ↦ sub_eq_zero.mpr hx)
  have hg0 : eLpNorm (fun x ↦ f₁ (x * g) - f₂ (x * g)) 1 μ = 0 := by
    rw [MeasureTheory.eLpNorm_comp_mul_right_of_regular (fun x ↦ f₁ x - f₂ x) g 1, h0, mul_zero]
  filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).mp hg0] with x hx
  exact sub_eq_zero.mp hx

private lemma eq_of_ae_eq_of_continuous {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) [μ.IsOpenPosMeasure] {f₁ f₂ : G → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hae : f₁ =ᵐ[μ] f₂) (x : G) :
    f₁ x = f₂ x := by
  by_contra hne
  let W : Set G := {y : G | f₁ y = f₂ y}ᶜ
  have hW_open : IsOpen W := isOpen_compl_iff.mpr (isClosed_eq hf₁ hf₂)
  have hpos : 0 < μ W := hW_open.measure_pos μ ⟨x, hne⟩
  exact hpos.ne' (measure_mono_null (fun _ hy ↦ hy) (ae_iff.mp hae))

private lemma rightTranslation_L2_ae_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G} [CompactSpace K]
    (u : Lp ℝ 2 μ) (k : K) :
    Lp.rightTranslation μ 2 ℝ (k : G) u =ᵐ[μ] fun x ↦ u (x * (k : G)) := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hmod : Measure.modularCharacter (k : G)⁻¹ = 1 :=
    Measure.modularCharacter_eq_one_of_mem_isCompact hK (K.inv_mem k.2)
  filter_upwards [Lp.coeFn_rightTranslation (𝕜 := ℝ) (p := 2) (k : G) u] with x hx
  rw [hx, hmod]
  simp

/-- **Theorem 11 (`Ksigmacompactcase`, `main.tex:550-613`, repaired with `IsClosed V`)**: on any
`σ`-compact locally compact Hausdorff group `G` with compact subgroup `K`, closed `K`-bi-invariant
identity neighborhood `U` of finite Haar measure, and closed subset `V ⊆ G`, there exists an
extremal function `φ ∈ F_GK K U V` attaining `C_GK μ K U V` (`∫_G φ dμ = C_GK μ K U V`).

Note: `IsClosed V` is used explicitly in `main.tex:569` and proved necessary in
`ExtremalCounterexamples.lean`; positivity `0 < C_GK μ K U V` along maximizing sequences avoids
Pier Theorem 8.9(ii'), so neither amenability nor unimodularity of `G` is required. -/
theorem Ksigmacompactcase {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    {U V : Set G} (hU_closed : IsClosed U) (hU_bi : IsBiInvariantSet K U)
    (hU_nhds : U ∈ 𝓝 (1 : G)) (hU_fin : μ U ≠ ⊤) (hV_closed : IsClosed V) :
    ∃ φ ∈ F_GK K U V, ∫ g, φ g ∂μ = C_GK μ K U V := by
  set C := C_GK μ K U V
  obtain ⟨hbdd, hC_pos, _⟩ := C_GK_pos_and_le μ K hU_closed.measurableSet hU_nhds hU_bi hU_fin V
  have hex_seq : ∀ n : ℕ, ∃ fn ∈ F_GK K U V,
      max (C - 1 / ((n : ℝ) + 1)) (C / 2) < ∫ g, fn g ∂μ := fun n ↦ by
    have hlt : max (C - 1 / ((n : ℝ) + 1)) (C / 2) < C_GK μ K U V :=
      max_lt (sub_lt_self C (by positivity)) (half_lt_self hC_pos)
    rw [C_GK_def] at hlt
    obtain ⟨_, ⟨fn, hfn, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup
      (by obtain ⟨φ₀, hφ₀, _, _, _⟩ := exists_nonneg_hasCompactSupport_mem_F_GK μ K hU_nhds hU_bi V
          exact ⟨∫ g, φ₀ g ∂μ, φ₀, hφ₀, rfl⟩) hlt
    exact ⟨fn, hfn, hgt⟩
  choose f hf_mem hf_gt using hex_seq
  have hf_half : ∀ n : ℕ, C / 2 ≤ ∫ g, f n g ∂μ := fun n ↦
    (le_max_right _ _).trans (hf_gt n).le
  have hf_pos : ∀ n : ℕ, 0 < ∫ g, f n g ∂μ := fun n ↦ (half_pos hC_pos).trans_le (hf_half n)
  have hf_le_C : ∀ n : ℕ, ∫ g, f n g ∂μ ≤ C := fun n ↦ by
    dsimp only [C]
    rw [C_GK_def]
    exact le_csSup hbdd ⟨f n, hf_mem n, rfl⟩
  have hf_lim : Tendsto (fun n ↦ ∫ g, f n g ∂μ) atTop (𝓝 C) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := C)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
      tendsto_const_nhds
      (fun n ↦ (le_max_left _ _).trans (hf_gt n).le)
      hf_le_C
  set r := Real.sqrt (2 * μ.real U)
  have hf_est := fun n ↦
    integrable_and_memLp_of_integral_pos μ hU_closed.measurableSet hU_fin (hf_mem n) (hf_pos n)
  let u_seq : ℕ → Lp ℝ 2 μ := fun n ↦ (hf_est n).2.2.choose.toLp (f n)
  have hu_mem_ball : ∀ n : ℕ, u_seq n ∈ Metric.closedBall (0 : Lp ℝ 2 μ) r := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hf_est n).2.2.choose_spec
  have hw_seq : IsSeqCompact (toWeakSpace ℝ (Lp ℝ 2 μ) '' Metric.closedBall 0 r) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (InnerProductSpace.isCompact_toWeakSpace_closedBall (0 : Lp ℝ 2 μ) r)
  obtain ⟨_, ⟨u, _, rfl⟩, σ₁, hσ₁_mono, hu_weak⟩ := hw_seq
    (x := fun n ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (u_seq n))
    (fun n ↦ mem_image_of_mem _ (hu_mem_ball n))
  obtain ⟨s, w, hw_nonneg, hw_sum, hv_strong⟩ :=
    TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hu_weak
  let h : ℕ → G → ℝ := fun n x ↦ ∑ i ∈ s n, w n i * f (σ₁ (n + i)) x
  have hh_mem : ∀ n : ℕ, h n ∈ F_GK K U V := fun n ↦ by
    rw [mem_F_GK_iff, mem_P1_GK_iff, mem_P_GK_iff]
    have hi_mem (i : ℕ) := hf_mem (σ₁ (n + i))
    refine ⟨⟨⟨continuous_finset_sum_aux (s n) fun i _ ↦ continuous_const.mul
        (mem_P_GK_iff.mp (mem_P1_GK_iff.mp (mem_F_GK_iff.mp (hi_mem i)).1).1).1,
      ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [isRealPositiveDefinite_iff]
      have hsum_eq : (fun x : G ↦ (h n x : ℂ)) =
          ∑ i ∈ s n, w n i • fun x : G ↦ (f (σ₁ (n + i)) x : ℂ) := by
        ext x
        simp [h, Complex.real_smul]
      rw [hsum_eq]
      exact Group.IsPositiveType.sum (s n) fun i hi ↦
        (isRealPositiveDefinite_iff.mp
          (mem_P_GK_iff.mp (mem_P1_GK_iff.mp (mem_F_GK_iff.mp (hi_mem i)).1).1).2.1).smul_of_nonneg
          (hw_nonneg n i hi)
    · rw [TauCeti.isBiInvariant_iff]
      intro x k₁ k₂
      simp only [h]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (w n i * ·) ?_
      exact (mem_P_GK_iff.mp (mem_P1_GK_iff.mp (mem_F_GK_iff.mp (hi_mem i)).1).1).2.2.apply
        x k₁ k₂
    · simp only [h]
      have h1_i : ∀ i ∈ s n, f (σ₁ (n + i)) 1 = 1 := fun i _ ↦
        (mem_P1_GK_iff.mp (mem_F_GK_iff.mp (hi_mem i)).1).2
      calc ∑ i ∈ s n, w n i * f (σ₁ (n + i)) 1
          = ∑ i ∈ s n, w n i * 1 := Finset.sum_congr rfl fun i hi ↦ by rw [h1_i i hi]
        _ = 1 := by simp [hw_sum n]
    · refine closure_minimal (fun x hx ↦ ?_) hU_closed
      by_contra hxU
      apply hx
      rw [posPartFun_apply, max_eq_right_iff]
      refine Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nonneg n i hi) ?_
      have hnot : x ∉ tsupport (posPartFun (f (σ₁ (n + i)))) := fun hm ↦
        hxU ((mem_F_GK_iff.mp (hi_mem i)).2.1 hm)
      have h0 := image_eq_zero_of_notMem_tsupport hnot
      rwa [posPartFun_apply, max_eq_right_iff] at h0
    · refine closure_minimal (fun x hx ↦ ?_) hV_closed
      by_contra hxV
      apply hx
      rw [negPartFun_apply, max_eq_right_iff, neg_nonpos]
      refine Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nonneg n i hi) ?_
      have hnot : x ∉ tsupport (negPartFun (f (σ₁ (n + i)))) := fun hm ↦
        hxV ((mem_F_GK_iff.mp (hi_mem i)).2.2 hm)
      have h0 := image_eq_zero_of_notMem_tsupport hnot
      rwa [negPartFun_apply, max_eq_right_iff, neg_nonpos] at h0
  have hh_int_eq : ∀ n : ℕ, ∫ x, h n x ∂μ =
      ∑ i ∈ s n, w n i * ∫ x, f (σ₁ (n + i)) x ∂μ := fun n ↦ by
    simp only [h]
    rw [integral_finset_sum_aux μ (s n) fun i _ ↦ ((hf_est (σ₁ (n + i))).1).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hh_half : ∀ n : ℕ, C / 2 ≤ ∫ x, h n x ∂μ := fun n ↦ by
    rw [hh_int_eq n, ← mul_one (C / 2), ← hw_sum n, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [mul_comm (C / 2)]
    exact mul_le_mul_of_nonneg_left (hf_half _) (hw_nonneg n i hi)
  have hh_lim : Tendsto (fun n ↦ ∫ x, h n x ∂μ) atTop (𝓝 C) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf_lim ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, Real.norm_eq_abs, hh_int_eq n]
    have hsum_sub : (∑ i ∈ s n, w n i * ∫ x, f (σ₁ (n + i)) x ∂μ) - C =
        ∑ i ∈ s n, w n i * ((∫ x, f (σ₁ (n + i)) x ∂μ) - C) := by
      calc (∑ i ∈ s n, w n i * ∫ x, f (σ₁ (n + i)) x ∂μ) - C
          = (∑ i ∈ s n, w n i * ∫ x, f (σ₁ (n + i)) x ∂μ) - (∑ i ∈ s n, w n i) * C := by
              rw [hw_sum n, one_mul]
        _ = ∑ i ∈ s n, w n i * ((∫ x, f (σ₁ (n + i)) x ∂μ) - C) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ (mul_sub (w n i) _ C).symm
    rw [hsum_sub]
    by_cases hsn : (s n).Nonempty
    · calc |∑ i ∈ s n, w n i * ((∫ x, f (σ₁ (n + i)) x ∂μ) - C)|
          ≤ ∑ i ∈ s n, |w n i * ((∫ x, f (σ₁ (n + i)) x ∂μ) - C)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ s n, w n i * |(∫ x, f (σ₁ (n + i)) x ∂μ) - C| :=
          Finset.sum_congr rfl fun i hi ↦ by rw [abs_mul, abs_of_nonneg (hw_nonneg n i hi)]
        _ < ∑ i ∈ s n, w n i * ε := by
          obtain ⟨i₀, hi₀, hw_pos⟩ : ∃ i₀ ∈ s n, 0 < w n i₀ := by
            by_contra! hall0
            have h0 : ∑ i ∈ s n, w n i = 0 :=
              Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall0 i hi) (hw_nonneg n i hi)
            linarith [hw_sum n]
          refine Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw_nonneg n i hi))
            ⟨i₀, hi₀, mul_lt_mul_of_pos_left ?_ hw_pos⟩
          · have hge : N ≤ σ₁ (n + i) :=
              hn.trans ((Nat.le_add_right n i).trans (hσ₁_mono.id_le (n + i)))
            simpa [dist_eq_norm, Real.norm_eq_abs] using (hN _ hge).le
          · have hge : N ≤ σ₁ (n + i₀) :=
              hn.trans ((Nat.le_add_right n i₀).trans (hσ₁_mono.id_le (n + i₀)))
            simpa [dist_eq_norm, Real.norm_eq_abs] using hN _ hge
        _ = ε := by rw [← Finset.sum_mul, hw_sum n, one_mul]
    · rw [Finset.not_nonempty_iff_eq_empty] at hsn
      have h0 := hw_sum n
      simp [hsn] at h0
  let v_seq : ℕ → Lp ℝ 2 μ := fun n ↦ ∑ i ∈ s n, w n i • u_seq (σ₁ (n + i))
  have hv_ae_h : ∀ n : ℕ, (v_seq n : G → ℝ) =ᵐ[μ] h n := fun n ↦ by
    dsimp only [v_seq, h]
    induction (s n) using Finset.cons_induction with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      exact hx.trans (by simp)
    | cons a t hat ih =>
      simp_rw [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (w n a • u_seq (σ₁ (n + a)))
        (∑ i ∈ t, w n i • u_seq (σ₁ (n + i))),
        Lp.coeFn_smul (w n a) (u_seq (σ₁ (n + a))),
        (hf_est (σ₁ (n + a))).2.2.choose.coeFn_toLp, ih] with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
  obtain ⟨σ₂, hσ₂_mono, hv_ae_lim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hv_strong).exists_seq_tendsto_ae
  let g_seq : ℕ → G → ℝ := fun k ↦ h (σ₂ k)
  have hg_mem : ∀ k : ℕ, g_seq k ∈ F_GK K U V := fun k ↦ hh_mem (σ₂ k)
  have hg_half : ∀ k : ℕ, C / 2 ≤ ∫ x, g_seq k x ∂μ := fun k ↦ hh_half (σ₂ k)
  have hg_lim : Tendsto (fun k ↦ ∫ x, g_seq k x ∂μ) atTop (𝓝 C) :=
    hh_lim.comp hσ₂_mono.tendsto_atTop
  have hg_ae_lim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ g_seq k x) atTop (𝓝 (u x)) := by
    have hall_eq : ∀ᵐ x ∂μ, ∀ k : ℕ, (v_seq (σ₂ k) : G → ℝ) x = g_seq k x :=
      ae_all_iff.mpr fun k ↦ hv_ae_h (σ₂ k)
    filter_upwards [hv_ae_lim, hall_eq] with x hx1 hx2
    exact hx1.congr fun k ↦ hx2 k
  have hg_L2_lim : Tendsto (fun k ↦ v_seq (σ₂ k)) atTop (𝓝 u) :=
    hv_strong.comp hσ₂_mono.tendsto_atTop
  have hg_abs_le : ∀ (k : ℕ) (x : G), |g_seq k x| ≤ 1 := fun k x ↦ by
    obtain ⟨hP1, _, _⟩ := mem_F_GK_iff.mp (hg_mem k)
    obtain ⟨hP, h1⟩ := mem_P1_GK_iff.mp hP1
    exact (mem_P_GK_iff.mp hP).2.1.abs_le_one h1 x
  have hu_bdd : ∀ᵐ x ∂μ, |u x| ≤ 1 := by
    filter_upwards [hg_ae_lim] with x hx
    exact le_of_tendsto (continuous_abs.tendsto (u x) |>.comp hx) (.of_forall fun k ↦ hg_abs_le k x)
  have hu_intPD : IsIntegrallyPositiveType μ (fun x ↦ (u x : ℂ)) := by
    rw [isIntegrallyPositiveType_iff]
    refine ⟨(Complex.ofRealCLM : ℝ →L[ℝ] ℂ).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u),
      ⟨1, hu_bdd.mono fun x hx ↦ by simpa [Complex.norm_real] using hx⟩, fun ψ ↦ ?_⟩
    have hψ_int : Integrable (fun x ↦ ‖ψ x‖) μ :=
      (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm
    have hinner_lim : ∀ y : G,
        Tendsto (fun k ↦ ∫ x, star (ψ y) * ψ x * (g_seq k (y⁻¹ * x) : ℂ) ∂μ) atTop
          (𝓝 (∫ x, star (ψ y) * ψ x * (u (y⁻¹ * x) : ℂ) ∂μ)) := fun y ↦ by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖ψ y‖ * ‖ψ x‖)
        (fun k ↦ ((ψ.continuous.const_mul (star (ψ y))).mul
          (Complex.continuous_ofReal.comp
            ((mem_P_GK_iff.mp (mem_P1_GK_iff.mp (mem_F_GK_iff.mp (hg_mem k)).1).1).1.comp
              (continuous_const_mul y⁻¹)))).aestronglyMeasurable)
        (hψ_int.const_mul ‖ψ y‖)
        (fun k ↦ .of_forall fun x ↦ by
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real]
          exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (hg_abs_le k (y⁻¹ * x)))
        ((measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae hg_ae_lim |>.mono
          fun x hx ↦ ((Complex.continuous_ofReal.tendsto _).comp hx).const_mul _)
    let M₁ : ℝ := ∫ x, ‖ψ x‖ ∂μ
    have houter_lim :
        Tendsto (fun k ↦ ∫ y, ∫ x, star (ψ y) * ψ x * (g_seq k (y⁻¹ * x) : ℂ) ∂μ ∂μ) atTop
          (𝓝 (∫ y, ∫ x, star (ψ y) * ψ x * (u (y⁻¹ * x) : ℂ) ∂μ ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖ψ y‖ * M₁)
        (fun k ↦ ?_)
        (hψ_int.mul_const M₁)
        (fun k ↦ .of_forall fun y ↦ ?_)
        (.of_forall hinner_lim)
      · have hc : Continuous fun y : G ↦
            ∫ x, star (ψ y) * ψ x * (g_seq k (y⁻¹ * x) : ℂ) ∂μ := by
          have hgk_c := (mem_P_GK_iff.mp (mem_P1_GK_iff.mp (mem_F_GK_iff.mp (hg_mem k)).1).1).1
          exact TauCeti.continuous_integral_of_compact_support μ ψ.hasCompactSupport
            (((ψ.continuous.comp continuous_fst).star.mul (ψ.continuous.comp continuous_snd)).mul
              (Complex.continuous_ofReal.comp
                (hgk_c.comp (continuous_fst.inv.mul continuous_snd))))
            fun _ x hne ↦ subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
        exact hc.aestronglyMeasurable
      · calc ‖∫ x, star (ψ y) * ψ x * (g_seq k (y⁻¹ * x) : ℂ) ∂μ‖
            ≤ ∫ x, ‖ψ y‖ * ‖ψ x‖ ∂μ :=
              norm_integral_le_of_norm_le (hψ_int.const_mul ‖ψ y‖) (.of_forall fun x ↦ by
                rw [norm_mul, norm_mul, norm_star, Complex.norm_real]
                exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (hg_abs_le k (y⁻¹ * x)))
          _ = ‖ψ y‖ * M₁ := integral_const_mul ‖ψ y‖ _
    have hk_pd : ∀ k : ℕ,
        (∫ y, ∫ x, star (ψ y) * ψ x * (g_seq k (y⁻¹ * x) : ℂ) ∂μ ∂μ).im = 0 ∧
          0 ≤ (∫ y, ∫ x, star (ψ y) * ψ x * (g_seq k (y⁻¹ * x) : ℂ) ∂μ ∂μ).re := fun k ↦
      intPosType_of_continuous_realPD μ
        (mem_P_GK_iff.mp (mem_P1_GK_iff.mp (mem_F_GK_iff.mp (hg_mem k)).1).1).1
        (mem_P_GK_iff.mp (mem_P1_GK_iff.mp (mem_F_GK_iff.mp (hg_mem k)).1).1).2.1 ψ
    exact ⟨tendsto_nhds_unique
        (((Complex.continuous_im.tendsto _).comp houter_lim).congr fun k ↦ (hk_pd k).1)
        tendsto_const_nhds,
      ge_of_tendsto ((Complex.continuous_re.tendsto _).comp houter_lim)
        (.of_forall fun k ↦ (hk_pd k).2)⟩
  obtain ⟨φ, hφ_cont, hφ_pdℂ, hφ_bdd_fn, hu_ae_φ⟩ :=
    hu_intPD.exists_continuous_real_isPositiveType_ae_eq
  have hφ_pd : IsRealPositiveDefinite φ := isRealPositiveDefinite_iff.mpr hφ_pdℂ
  have hφ_bdd : ∀ x : G, |φ x| ≤ 1 := by
    simpa using hφ_bdd_fn 1 hu_bdd
  have hg_ae_φ : ∀ᵐ x ∂μ, Tendsto (fun k ↦ g_seq k x) atTop (𝓝 (φ x)) := by
    filter_upwards [hg_ae_lim, hu_ae_φ] with x hx1 hx2
    rwa [← hx2]
  have hφ_bi : TauCeti.IsBiInvariant K φ := by
    have hv_bi : ∀ (k_idx : ℕ) (k : K),
        Lp.leftTranslation μ 2 ℝ (k : G) (v_seq (σ₂ k_idx)) = v_seq (σ₂ k_idx) ∧
          Lp.rightTranslation μ 2 ℝ (k : G) (v_seq (σ₂ k_idx)) = v_seq (σ₂ k_idx) :=
      fun k_idx k ↦ by
        have hbi_k :=
          (mem_P_GK_iff.mp (mem_P1_GK_iff.mp (mem_F_GK_iff.mp (hg_mem k_idx)).1).1).2.2
        have hae_k : (v_seq (σ₂ k_idx) : G → ℝ) =ᵐ[μ] g_seq k_idx := hv_ae_h (σ₂ k_idx)
        refine ⟨Lp.ext ?_, Lp.ext ?_⟩
        · filter_upwards [Lp.coeFn_leftTranslation (𝕜 := ℝ) (p := 2) (k : G) (v_seq (σ₂ k_idx)),
            (measurePreserving_mul_left μ (k : G)⁻¹).quasiMeasurePreserving.ae hae_k, hae_k]
            with x h1 h2 h3
          rw [h1, h2, h3]
          simpa using hbi_k.mul_left x k⁻¹
        · filter_upwards [rightTranslation_L2_ae_eq μ (v_seq (σ₂ k_idx)) k,
            ae_comp_mul_right_of_ae_eq μ hae_k (k : G), hae_k] with x h1 h2 h3
          rw [h1, h2, h3, hbi_k.mul_right x k]
    have hu_bi : ∀ k : K, Lp.leftTranslation μ 2 ℝ (k : G) u = u ∧
        Lp.rightTranslation μ 2 ℝ (k : G) u = u := fun k ↦
      ⟨tendsto_nhds_unique
          (((Lp.leftTranslation μ 2 ℝ (k : G)).continuous.tendsto u |>.comp hg_L2_lim).congr
            fun m ↦ (hv_bi m k).1) hg_L2_lim,
        tendsto_nhds_unique
          (((Lp.rightTranslation μ 2 ℝ (k : G)).continuous.tendsto u |>.comp hg_L2_lim).congr
            fun m ↦ (hv_bi m k).2) hg_L2_lim⟩
    have hφ_left : ∀ (x : G) (k : K), φ ((k : G) * x) = φ x := fun x k ↦ by
      have hae : (fun y ↦ φ ((k : G) * y)) =ᵐ[μ] φ := by
        filter_upwards [Lp.coeFn_leftTranslation (𝕜 := ℝ) (p := 2) (k⁻¹ : G) u,
          (measurePreserving_mul_left μ (k : G)).quasiMeasurePreserving.ae hu_ae_φ,
          hu_ae_φ] with y h1 h2 h3
        have hlu : Lp.leftTranslation μ 2 ℝ (k⁻¹ : G) u = u := (hu_bi k⁻¹).1
        rw [hlu, inv_inv] at h1
        exact h2.symm.trans (h1.symm.trans h3)
      exact eq_of_ae_eq_of_continuous μ (hφ_cont.comp (continuous_const_mul (k : G)))
        hφ_cont hae x
    have hφ_right : ∀ (x : G) (k : K), φ (x * (k : G)) = φ x := fun x k ↦ by
      have hae : (fun y ↦ φ (y * (k : G))) =ᵐ[μ] φ := by
        filter_upwards [rightTranslation_L2_ae_eq μ u k,
          ae_comp_mul_right_of_ae_eq μ hu_ae_φ (k : G), hu_ae_φ] with y h1 h2 h3
        have hru : Lp.rightTranslation μ 2 ℝ (k : G) u = u := (hu_bi k).2
        rw [hru] at h1
        exact h2.symm.trans (h1.symm.trans h3)
      exact eq_of_ae_eq_of_continuous μ (hφ_cont.comp (continuous_mul_const (k : G)))
        hφ_cont hae x
    rw [TauCeti.isBiInvariant_iff]
    intro x k₁ k₂
    rw [mul_assoc, hφ_left (x * (k₂ : G)) k₁, hφ_right x k₂]
  have hφ_supp_U : tsupport (posPartFun φ) ⊆ U := by
    refine closure_minimal (fun x₀ hx₀ ↦ ?_) hU_closed
    by_contra hx₀_not
    rw [Function.mem_support, posPartFun_apply, ne_eq, max_eq_right_iff, not_le] at hx₀
    let W₀ : Set G := Uᶜ ∩ {x : G | 0 < φ x}
    have hW₀_open : IsOpen W₀ := hU_closed.isOpen_compl.inter (isOpen_lt continuous_const hφ_cont)
    have hW₀_pos : 0 < μ W₀ := hW₀_open.measure_pos μ ⟨x₀, hx₀_not, hx₀⟩
    have hnull : W₀ ⊆ {x : G | ¬ Tendsto (fun k ↦ g_seq k x) atTop (𝓝 (φ x))} := by
      intro x ⟨hxU, hx_pos⟩ hlim_x
      have hgk_nonpos : ∀ k : ℕ, g_seq k x ≤ 0 := fun k ↦ by
        have hnot : x ∉ tsupport (posPartFun (g_seq k)) := fun hm ↦
          hxU ((mem_F_GK_iff.mp (hg_mem k)).2.1 hm)
        have h0 := image_eq_zero_of_notMem_tsupport hnot
        rwa [posPartFun_apply, max_eq_right_iff] at h0
      exact not_le_of_gt hx_pos (le_of_tendsto hlim_x (.of_forall hgk_nonpos))
    exact hW₀_pos.ne' (measure_mono_null hnull (ae_iff.mp hg_ae_φ))
  have hφ_supp_V : tsupport (negPartFun φ) ⊆ V := by
    refine closure_minimal (fun x₀ hx₀ ↦ ?_) hV_closed
    by_contra hx₀_not
    rw [Function.mem_support, negPartFun_apply, ne_eq, max_eq_right_iff, neg_nonpos, not_le] at hx₀
    let W₀ : Set G := Vᶜ ∩ {x : G | φ x < 0}
    have hW₀_open : IsOpen W₀ := hV_closed.isOpen_compl.inter (isOpen_lt hφ_cont continuous_const)
    have hW₀_pos : 0 < μ W₀ := hW₀_open.measure_pos μ ⟨x₀, hx₀_not, hx₀⟩
    have hnull : W₀ ⊆ {x : G | ¬ Tendsto (fun k ↦ g_seq k x) atTop (𝓝 (φ x))} := by
      intro x ⟨hxV, hx_neg⟩ hlim_x
      have hgk_nonneg : ∀ k : ℕ, 0 ≤ g_seq k x := fun k ↦ by
        have hnot : x ∉ tsupport (negPartFun (g_seq k)) := fun hm ↦
          hxV ((mem_F_GK_iff.mp (hg_mem k)).2.2 hm)
        have h0 := image_eq_zero_of_notMem_tsupport hnot
        rwa [negPartFun_apply, max_eq_right_iff, neg_nonpos] at h0
      exact not_le_of_gt hx_neg (ge_of_tendsto hlim_x (.of_forall hgk_nonneg))
    exact hW₀_pos.ne' (measure_mono_null hnull (ae_iff.mp hg_ae_φ))
  have hind_int : Integrable (U.indicator (1 : G → ℝ)) μ :=
    integrable_indicator_iff hU_closed.measurableSet |>.mpr (integrableOn_const hU_fin)
  have hφ_pos_le : ∀ x : G, posPartFun φ x ≤ U.indicator 1 x := fun x ↦ by
    by_cases hxU : x ∈ U
    · simp only [hxU, indicator_of_mem, Pi.one_apply, posPartFun_apply]
      exact max_le ((le_abs_self _).trans (hφ_bdd x)) zero_le_one
    · rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hxU (hφ_supp_U hm))]
      simp [hxU]
  have hφ_pos_int : Integrable (posPartFun φ) μ :=
    hind_int.mono' (continuous_posPartFun hφ_cont).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (posPartFun_nonneg φ x)]
        exact hφ_pos_le x)
  have hgk_pos_lim :
      Tendsto (fun k ↦ ∫ x, posPartFun (g_seq k) x ∂μ) atTop (𝓝 (∫ x, posPartFun φ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (U.indicator 1)
      (fun k ↦ (continuous_posPartFun
        (mem_P_GK_iff.mp
          (mem_P1_GK_iff.mp (mem_F_GK_iff.mp (hg_mem k)).1).1).1).aestronglyMeasurable)
      hind_int
      (fun k ↦ .of_forall fun x ↦ ?_)
      (hg_ae_φ.mono fun x hx ↦ by
        simpa only [posPartFun_apply] using hx.max (tendsto_const_nhds (x := (0 : ℝ))))
    rw [Real.norm_of_nonneg (posPartFun_nonneg _ x)]
    by_cases hxU : x ∈ U
    · simp only [hxU, indicator_of_mem, Pi.one_apply, posPartFun_apply]
      exact max_le ((le_abs_self _).trans (hg_abs_le k x)) zero_le_one
    · rw [image_eq_zero_of_notMem_tsupport
        (fun hm ↦ hxU ((mem_F_GK_iff.mp (hg_mem k)).2.1 hm))]
      simp [hxU]
  have hgk_int : ∀ k : ℕ, Integrable (g_seq k) μ := fun k ↦
    (integrable_and_memLp_of_integral_pos μ hU_closed.measurableSet hU_fin (hg_mem k)
      ((half_pos hC_pos).trans_le (hg_half k))).1
  have hgk_pos_int : ∀ k : ℕ, Integrable (posPartFun (g_seq k)) μ := fun k ↦
    (integrable_posPartFun_and_le μ hU_closed.measurableSet hU_fin (hg_mem k)).1
  have hgk_neg_int : ∀ k : ℕ, Integrable (negPartFun (g_seq k)) μ := fun k ↦ by
    have heq : negPartFun (g_seq k) = posPartFun (g_seq k) - g_seq k :=
      funext fun x ↦ by rw [Pi.sub_apply]; linarith [posPartFun_sub_negPartFun (g_seq k) x]
    exact heq ▸ (hgk_pos_int k).sub (hgk_int k)
  have hgk_neg_eq : ∀ k : ℕ,
      ∫ x, negPartFun (g_seq k) x ∂μ =
        ∫ x, posPartFun (g_seq k) x ∂μ - ∫ x, g_seq k x ∂μ := fun k ↦ by
    have hcongr : (∫ x, negPartFun (g_seq k) x ∂μ) =
        ∫ x, (posPartFun (g_seq k) x - g_seq k x) ∂μ :=
      integral_congr_ae (.of_forall fun x ↦ by linarith [posPartFun_sub_negPartFun (g_seq k) x])
    rw [hcongr]
    exact integral_sub (hgk_pos_int k) (hgk_int k)
  have hgk_neg_lim :
      Tendsto (fun k ↦ ∫ x, negPartFun (g_seq k) x ∂μ) atTop
        (𝓝 (∫ x, posPartFun φ x ∂μ - C)) := by
    simp_rw [hgk_neg_eq]
    exact hgk_pos_lim.sub hg_lim
  have hdiff_nonneg : 0 ≤ ∫ x, posPartFun φ x ∂μ - C :=
    ge_of_tendsto hgk_neg_lim (.of_forall fun k ↦ integral_nonneg (negPartFun_nonneg (g_seq k)))
  have hfatou :
      (∫⁻ x, ENNReal.ofReal (negPartFun φ x) ∂μ) ≤
        ENNReal.ofReal (∫ x, posPartFun φ x ∂μ - C) := by
    have hae_liminf :
        (fun x ↦ ENNReal.ofReal (negPartFun φ x)) =ᵐ[μ]
          fun x ↦ liminf (fun k ↦ ENNReal.ofReal (negPartFun (g_seq k) x)) atTop := by
      filter_upwards [hg_ae_φ] with x hx
      have hneg_x : Tendsto (fun k ↦ negPartFun (g_seq k) x) atTop (𝓝 (negPartFun φ x)) := by
        simpa only [negPartFun_apply] using hx.neg.max (tendsto_const_nhds (x := (0 : ℝ)))
      have hnc : Tendsto (fun k ↦ ENNReal.ofReal (negPartFun (g_seq k) x)) atTop
          (𝓝 (ENNReal.ofReal (negPartFun φ x))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp hneg_x
      exact hnc.liminf_eq.symm
    calc ∫⁻ x, ENNReal.ofReal (negPartFun φ x) ∂μ
        = ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (negPartFun (g_seq k) x)) atTop ∂μ :=
          lintegral_congr_ae hae_liminf
      _ ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (negPartFun (g_seq k) x) ∂μ) atTop :=
          lintegral_liminf_le fun k ↦
            ENNReal.measurable_ofReal.comp
              (continuous_negPartFun
                (mem_P_GK_iff.mp (mem_P1_GK_iff.mp (mem_F_GK_iff.mp (hg_mem k)).1).1).1).measurable
      _ = ENNReal.ofReal (∫ x, posPartFun φ x ∂μ - C) := by
          have hl_eq : ∀ k : ℕ,
              (∫⁻ x, ENNReal.ofReal (negPartFun (g_seq k) x) ∂μ) =
                ENNReal.ofReal (∫ x, negPartFun (g_seq k) x ∂μ) := fun k ↦
            (ofReal_integral_eq_lintegral_ofReal (hgk_neg_int k)
              (.of_forall (negPartFun_nonneg (g_seq k)))).symm
          simp_rw [hl_eq]
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hgk_neg_lim).liminf_eq
  have hφ_neg_int : Integrable (negPartFun φ) μ := by
    refine ⟨(continuous_negPartFun hφ_cont).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall (negPartFun_nonneg φ))]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hφ_neg_le : ∫ x, negPartFun φ x ∂μ ≤ ∫ x, posPartFun φ x ∂μ - C := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_neg_int (.of_forall (negPartFun_nonneg φ)),
      ENNReal.toReal_ofReal (integral_nonneg (negPartFun_nonneg φ)),
      ENNReal.toReal_ofReal hdiff_nonneg] at h1
    exact h1
  have hφ_int_ge : C ≤ ∫ x, φ x ∂μ := by
    have hint_sub : ∫ x, φ x ∂μ = ∫ x, posPartFun φ x ∂μ - ∫ x, negPartFun φ x ∂μ := by
      have hcongr : (∫ x, φ x ∂μ) = ∫ x, (posPartFun φ x - negPartFun φ x) ∂μ :=
        integral_congr_ae (.of_forall fun x ↦ (posPartFun_sub_negPartFun φ x).symm)
      rw [hcongr]
      exact integral_sub hφ_pos_int hφ_neg_int
    linarith
  have hφ1_ne : φ 1 ≠ 0 := by
    intro h0
    have hzero : φ = 0 := hφ_pd.eq_zero_of_apply_one_eq_zero h0
    simp [hzero] at hφ_int_ge
    linarith
  have hφ1_pos : 0 < φ 1 := lt_of_le_of_ne hφ_pd.nonneg_one (Ne.symm hφ1_ne)
  have hφ1_le : φ 1 ≤ 1 := (le_abs_self _).trans (hφ_bdd 1)
  have hφ1_eq : φ 1 = 1 := by
    by_contra hne
    have hlt : φ 1 < 1 := lt_of_le_of_ne hφ1_le hne
    let ψ_norm : G → ℝ := (φ 1)⁻¹ • φ
    have hψ_mem : ψ_norm ∈ F_GK K U V := by
      rw [mem_F_GK_iff, mem_P1_GK_iff, mem_P_GK_iff]
      refine ⟨⟨⟨continuous_const.mul hφ_cont, hφ_pd.smul_of_nonneg (inv_nonneg.mpr hφ1_pos.le),
        hφ_bi.smul _⟩, inv_mul_cancel₀ hφ1_ne⟩, ?_, ?_⟩
      · have hp : posPartFun ψ_norm = (φ 1)⁻¹ • posPartFun φ := by
          ext x
          simp only [ψ_norm, Pi.smul_apply, smul_eq_mul, posPartFun_apply]
          rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hφ1_pos.le), mul_zero]
        rw [hp]
        exact (tsupport_const_smul_subset _ _).trans hφ_supp_U
      · have hn : negPartFun ψ_norm = (φ 1)⁻¹ • negPartFun φ := by
          ext x
          simp only [ψ_norm, Pi.smul_apply, smul_eq_mul, negPartFun_apply, ← mul_neg]
          rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hφ1_pos.le), mul_zero]
        rw [hn]
        exact (tsupport_const_smul_subset _ _).trans hφ_supp_V
    have hψ_le_C : ∫ x, ψ_norm x ∂μ ≤ C := by
      dsimp only [C]
      rw [C_GK_def]
      exact le_csSup hbdd ⟨ψ_norm, hψ_mem, rfl⟩
    have hψ_gt_C : C < ∫ x, ψ_norm x ∂μ := by
      change C < ∫ x, (φ 1)⁻¹ * φ x ∂μ
      rw [integral_const_mul]
      have hinv_gt : 1 < (φ 1)⁻¹ := one_lt_inv₀ hφ1_pos |>.mpr hlt
      calc C = 1 * C := (one_mul C).symm
        _ < (φ 1)⁻¹ * C := mul_lt_mul_of_pos_right hinv_gt hC_pos
        _ ≤ (φ 1)⁻¹ * ∫ x, φ x ∂μ := mul_le_mul_of_nonneg_left hφ_int_ge (inv_nonneg.mpr hφ1_pos.le)
    linarith
  have hφ_mem : φ ∈ F_GK K U V := by
    rw [mem_F_GK_iff, mem_P1_GK_iff, mem_P_GK_iff]
    exact ⟨⟨⟨hφ_cont, hφ_pd, hφ_bi⟩, hφ1_eq⟩, hφ_supp_U, hφ_supp_V⟩
  have hφ_le_C : ∫ x, φ x ∂μ ≤ C := by
    dsimp only [C]
    rw [C_GK_def]
    exact le_csSup hbdd ⟨φ, hφ_mem, rfl⟩
  exact ⟨φ, hφ_mem, le_antisymm hφ_le_C hφ_int_ge⟩

end Papers.arxiv_2511_13908
