module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bauer, Alice Le Brigant, Cy Maor,
   "A Riemannian viewpoint on the Amari-Cencov α-connections and Proudman-Johnson equations",
   arXiv:2508.00371 (v1), https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.FisherRao
public import PaperLib.Geometry.Manifold.PositiveDensity
public import Papers.arxiv_2508_00371.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import all Papers.arxiv_2508_00371.Calculus

/-!
# Smooth Calculus Helpers on Positive and Probability Densities

Supporting smooth-calculus, parametric integration, directional-derivative closure, and
commutation lemmas on $\mathrm{Dens}_+(M)$ and $\mathrm{Prob}(M)$ for `arXiv:2508.00371v1`,
Section 4.1 (`alpha_v2.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section SmoothCalculusBase

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_apply (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (SmoothForm.funSMulₗ f μ).1 x v = f x * μ.1 x v := by
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

/-- Normalizing `densRay` along a probability-tangent direction recovers `probRay`. -/
theorem normalize_densRay_prob [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (t : ℝ) :
    (densRay o μ.toPositiveDensity a t).normalize = probRay o μ a ha t := by
  rw [← toPositiveDensity_probRay o μ a ha t, ProbabilityDensity.normalize_toPositiveDensity]

/-- Normalizing `densPlane` along probability-tangent directions recovers `probPlane`. -/
theorem normalize_densPlane_prob [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (a b : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (hb : IsProbTangent o b) (s t : ℝ) :
    (densPlane o μ.toPositiveDensity a b s t).normalize = probPlane o μ a b ha hb s t := by
  rw [← toPositiveDensity_probPlane o μ a b ha hb s t,
    ProbabilityDensity.normalize_toPositiveDensity]

/-- Characterization of `HasProbDirDerivAt` via the normalized extension to `PositiveDensity o`. -/
theorem hasProbDirDerivAt_iff_hasDensDirDerivAt_normalize [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : ProbabilityDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (w : SmoothForm I M ℝ k) :
    HasProbDirDerivAt o b μ a ha w ↔
      HasDensDirDerivAt o (fun ν ↦ b ν.normalize) μ.toPositiveDensity a w := by
  rw [hasProbDirDerivAt_def, hasDensDirDerivAt_def]
  simp_rw [normalize_densRay_prob o μ a ha]

/-- Representation of `probDirDeriv` via `densDirDeriv` of the normalized extension. -/
theorem probDirDeriv_eq_densDirDeriv_normalize [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (b : ProbabilityDensity o → SmoothForm I M ℝ k) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) :
    probDirDeriv o b μ a ha =
      densDirDeriv o (fun ν ↦ b ν.normalize) μ.toPositiveDensity a := by
  rw [probDirDeriv_def, densDirDeriv_def]
  simp_rw [normalize_densRay_prob o μ a ha]

theorem IsSmoothProbVecField.hasProbDirDerivAt [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : ProbabilityDensity o → SmoothForm I M ℝ k} (hb : IsSmoothProbVecField o b)
    (μ : ProbabilityDensity o) (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) :
    HasProbDirDerivAt o b μ a ha (probDirDeriv o b μ a ha) := by
  rw [hasProbDirDerivAt_iff_hasDensDirDerivAt_normalize, probDirDeriv_eq_densDirDeriv_normalize]
  exact hb.smooth_normalize.hasDensDirDerivAt μ.toPositiveDensity a

/-- Every constant top-degree form defines a smooth vector field on `PositiveDensity o`. -/
theorem isSmoothDensVecField_const [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (a₀ : SmoothForm I M ℝ k) : IsSmoothDensVecField o (fun _ ↦ a₀) where
  smooth_comp := fun {_} _ _ μ p₀ _ ↦ isSmoothFormFamilyAt_const o (μ p₀) a₀ p₀
  deriv_linear μ := ⟨fun _ _ ↦ by
      rw [densDirDeriv_const o a₀ μ, densDirDeriv_const o a₀ μ,
        densDirDeriv_const o a₀ μ, add_zero],
    fun _ _ ↦ by
      rw [densDirDeriv_const o a₀ μ, densDirDeriv_const o a₀ μ, smul_zero]⟩
  chain_rule μ _ t₀ _ _ := by
    rw [densDirDeriv_const o a₀ (μ t₀),
      hasSmoothFormDerivAt_iff_smoothTopFormRatio o (μ t₀)]
    intro x
    simpa [smoothTopFormRatio_zero] using hasDerivAt_const t₀ (smoothTopFormRatio o a₀ (μ t₀) x)

/-- Every constant zero-integral top form defines a smooth tangent vector field on
`ProbabilityDensity o`. -/
theorem isSmoothProbVecField_const [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (a₀ : SmoothForm I M ℝ k)
    (ha₀ : IsProbTangent o a₀) : IsSmoothProbVecField o (fun _ ↦ a₀) where
  isProbTangent _ := ha₀
  smooth_normalize := isSmoothDensVecField_const o a₀

omit [FiniteDimensional ℝ E] in
private lemma exists_isOpen_prod_univ_subset {P : Type*} [TopologicalSpace P] [CompactSpace M]
    {Ω : Set (P × M)} (hΩ : IsOpen Ω) {p₀ : P} (hsub : ({p₀} ×ˢ (univ : Set M)) ⊆ Ω) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ U ×ˢ (univ : Set M) ⊆ Ω := by
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ (univ : Set M), (p, x) ∈ Ω :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦
      hΩ.mem_nhds (hsub ⟨mem_singleton p₀, trivial⟩)
  obtain ⟨U, hU_sub, hU_open, hp₀⟩ := _root_.eventually_nhds_iff.mp hev
  exact ⟨U, hU_open, hp₀, fun ⟨p, x⟩ ⟨hp, hx⟩ ↦ hU_sub p hp x hx⟩

omit [FiniteDimensional ℝ E] in
private lemma contMDiffAt_deriv_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {f : (P × M) → ℝ → ℝ} {g : P × M → ℝ} {qx₀ : P × M}
    (hf : ContMDiffAt ((𝓘(ℝ, P).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (n + 1 : ℕ)
      (Function.uncurry f) (qx₀, g qx₀))
    (hg : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n g qx₀) :
    ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n (fun qx ↦ deriv (f qx) (g qx)) qx₀ := by
  have : IsManifold (𝓘(ℝ, P).prod I) 1 (P × M) :=
    IsManifold.prod (M := P) (M' := M) (I := 𝓘(ℝ, P)) (I' := I)
  have h1 := ContMDiffAt.mfderiv_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (J := 𝓘(ℝ, P).prod I) (J' := 𝓘(ℝ, P).prod I)
    f g id (fun _ ↦ (1 : ℝ)) hf hg contMDiffAt_id contMDiffAt_const (by norm_cast)
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun qx ↦ ?_)
  dsimp only [id_eq]
  rw [← one_smul ℝ (deriv (f qx) (g qx)), ← fderiv_eq_smul_deriv]
  erw [inTangentCoordinates_eq _ _ _ (mem_univ _) (mem_univ _), _root_.mfderiv_eq_fderiv,
    tangentBundleCore_coordChange_model_space, tangentBundleCore_coordChange_model_space]
  rfl

private lemma isSmoothForm_zero_fun_smul {g : M → ℝ} (hg : Continuous g)
    (μ : SmoothForm I M ℝ k) :
    IsSmoothForm I 0 (fun x ↦ g x • μ.1 x) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x B
  have hμ := (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
    (μ.isSmoothForm.of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞))) x B
  have hg' : ContMDiffAt I 𝓘(ℝ, ℝ) 0 g x := (contMDiff_zero_iff.mpr hg).contMDiffAt
  exact (hg'.mul hμ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simp only [Pi.mul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul])

private lemma integralTopForm_rough_add [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {g₁ g₂ : M → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (μ : SmoothForm I M ℝ k) :
    integralTopForm o (fun x ↦ (g₁ x + g₂ x) • μ.1 x) =
      integralTopForm o (fun x ↦ g₁ x • μ.1 x) +
        integralTopForm o (fun x ↦ g₂ x • μ.1 x) := by
  have heq : (fun x ↦ (g₁ x + g₂ x) • μ.1 x) =
      (fun x ↦ g₁ x • μ.1 x) + (fun x ↦ g₂ x • μ.1 x) := by
    ext x v; simp [add_mul]
  rw [heq]
  exact integralTopForm_add_of_compactSpace o (isSmoothForm_zero_fun_smul hg₁ μ)
    (isSmoothForm_zero_fun_smul hg₂ μ)

private lemma integralTopForm_rough_sub [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {g₁ g₂ : M → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (μ : SmoothForm I M ℝ k) :
    integralTopForm o (fun x ↦ (g₁ x - g₂ x) • μ.1 x) =
      integralTopForm o (fun x ↦ g₁ x • μ.1 x) -
        integralTopForm o (fun x ↦ g₂ x • μ.1 x) := by
  have heq : (fun x ↦ (g₁ x - g₂ x) • μ.1 x) =
      fun x ↦ (g₁ x + (-1 * g₂ x)) • μ.1 x := by
    ext x v; simp [sub_eq_add_neg]
  have hsmul : (fun x ↦ (-1 * g₂ x) • μ.1 x) =
      (-1 : ℝ) • (fun x ↦ g₂ x • μ.1 x) := by
    ext x v; simp
  rw [heq, integralTopForm_rough_add o hg₁ (g₂ := fun x ↦ -1 * g₂ x)
    (continuous_const.mul hg₂) μ, hsmul, integralTopForm_smul]
  ring

private lemma abs_integralTopForm_rough_le [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o)
    {g : M → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    |integralTopForm o (fun x ↦ g x • lam.toSmoothForm.1 x)| ≤
      C * integralTopForm o lam.toSmoothForm.1 := by
  have hpos := (isPositiveTopForm_iff o lam.toSmoothForm).mp lam.isPositive
  have hcInt : integralTopForm o (fun x ↦ C • lam.toSmoothForm.1 x) =
      C * integralTopForm o lam.toSmoothForm.1 :=
    integralTopForm_smul o C lam.toSmoothForm.1
  have h1 : 0 ≤ integralTopForm o (fun x ↦ (C + g x) • lam.toSmoothForm.1 x) :=
    integralTopForm_nonneg o fun x b hb ↦ by
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      exact mul_nonneg (by linarith [(abs_le.mp (hC x)).1]) (hpos x b hb).le
  have h2 : 0 ≤ integralTopForm o (fun x ↦ (C - g x) • lam.toSmoothForm.1 x) :=
    integralTopForm_nonneg o fun x b hb ↦ by
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      exact mul_nonneg (by linarith [(abs_le.mp (hC x)).2]) (hpos x b hb).le
  rw [integralTopForm_rough_add o (g₁ := fun _ ↦ C) (g₂ := g)
    continuous_const hg lam.toSmoothForm, hcInt] at h1
  rw [integralTopForm_rough_sub o (g₁ := fun _ ↦ C) (g₂ := g)
    continuous_const hg lam.toSmoothForm, hcInt] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma fderiv_slice_contMDiffOn {P W : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set P} (hU : IsOpen U) {n : ℕ} {F : P × M → W}
    (hF : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, W) (n + 1 : ℕ) F (U ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, P →L[ℝ] W) n
      (fun qx : P × M ↦ fderiv ℝ (fun q : P ↦ F (q, qx.2)) qx.1) (U ×ˢ univ) := by
  intro qx₀ hqx₀
  have hF_at : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, W) (n + 1 : ℕ) F qx₀ :=
    hF.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hqx₀)
  let e := extChartAt I qx₀.2
  have hcd : ContDiffWithinAt ℝ (n + 1 : ℕ) (fun z : P × E ↦ F (z.1, e.symm z.2))
      (univ ×ˢ range I) (qx₀.1, e qx₀.2) := by
    have h1 := (contMDiffWithinAt_iff.mp hF_at).2
    simpa only [extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.prod_coe_symm,
      PartialEquiv.refl_coe, PartialEquiv.refl_symm, PartialEquiv.prod_coe,
      ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id, preimage_univ,
      univ_inter, Function.comp_def, id_eq] using h1
  let L_swap : (P × E) × P →L[ℝ] P × E :=
    ContinuousLinearMap.snd ℝ (P × E) P |>.prod
      (ContinuousLinearMap.snd ℝ P E |>.comp (ContinuousLinearMap.fst ℝ (P × E) P))
  have hf : ContDiffWithinAt ℝ (n + 1 : ℕ)
      (Function.uncurry (fun z : P × E ↦ fun q : P ↦ F (q, e.symm z.2)))
      ((univ ×ˢ range I) ×ˢ (univ : Set P)) ((qx₀.1, e qx₀.2), qx₀.1) := by
    have hcomp := hcd.comp ((qx₀.1, e qx₀.2), qx₀.1) L_swap.contDiff.contDiffWithinAt
      (fun (z : (P × E) × P) (hz : z ∈ (univ ×ˢ range I) ×ˢ (univ : Set P)) ↦ ⟨trivial, hz.1.2⟩)
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) rfl
  have hg : ContDiffWithinAt ℝ n (Prod.fst : P × E → P) (univ ×ˢ range I) (qx₀.1, e qx₀.2) :=
    contDiff_fst.contDiffWithinAt
  have hfd : ContDiffWithinAt ℝ n
      (fun z : P × E ↦ fderiv ℝ (fun q : P ↦ F (q, e.symm z.2)) z.1)
      (univ ×ˢ range I) (qx₀.1, e qx₀.2) := by
    have h0 := ContDiffWithinAt.fderivWithin hf hg uniqueDiffOn_univ (by norm_cast)
      ⟨trivial, mem_range_self _⟩ (fun _ _ ↦ trivial)
    simpa only [fderivWithin_univ] using h0
  have hcont : ContinuousAt
      (fun qx : P × M ↦ fderiv ℝ (fun q : P ↦ F (q, qx.2)) qx.1) qx₀ := by
    have hcomp : ContinuousAt
        (fun qx : P × M ↦ fderiv ℝ (fun q ↦ F (q, e.symm (e qx.2))) qx.1) qx₀ := by
      have hmap : ContinuousAt (fun qx : P × M ↦ (qx.1, e qx.2)) qx₀ :=
        continuousAt_fst.prodMk ((continuousAt_extChartAt qx₀.2).comp continuousAt_snd)
      have hm : MapsTo (fun qx : P × M ↦ (qx.1, e qx.2)) univ (univ ×ˢ range I) :=
        fun _ _ ↦ ⟨trivial, mem_range_self _⟩
      exact (ContinuousWithinAt.comp (f := fun qx : P × M ↦ (qx.1, e qx.2))
        hfd.continuousWithinAt hmap.continuousWithinAt hm).continuousAt Filter.univ_mem
    refine hcomp.congr ?_
    have hev : ∀ᶠ x in 𝓝 qx₀.2, x ∈ e.source := extChartAt_source_mem_nhds qx₀.2
    exact (continuousAt_snd.eventually hev).mono fun qx hqx ↦ by
      simp only [e.left_inv hqx]
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_iff]
  refine ⟨hcont, ?_⟩
  simpa only [extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.prod_coe_symm,
    PartialEquiv.refl_coe, PartialEquiv.refl_symm, PartialEquiv.prod_coe,
    ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id, preimage_univ,
    univ_inter, Function.comp_def, id_eq] using hfd

omit [FiniteDimensional ℝ E] in
private noncomputable def sliceDeriv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (G : P × M → ℝ) : (m : ℕ) → P × M → P [×m]→L[ℝ] ℝ
  | 0 => fun qx ↦ (continuousMultilinearCurryFin0 ℝ P ℝ).symm (G qx)
  | m + 1 => fun qx ↦
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ P) ℝ).symm
        (fderiv ℝ (fun q : P ↦ sliceDeriv G m (q, qx.2)) qx.1)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma sliceDeriv_contMDiffOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} (hU : IsOpen U) {G : P × M → ℝ} :
    ∀ (m n : ℕ), m ≤ n →
      ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G (U ×ˢ univ) →
      ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, P [×m]→L[ℝ] ℝ) (n - m : ℕ)
        (sliceDeriv G m) (U ×ˢ univ)
  | 0, n, _, hG => by
      have he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, P [×0]→L[ℝ] ℝ) (n : WithTop ℕ∞)
          ((continuousMultilinearCurryFin0 ℝ P ℝ).symm.toLinearIsometry.toContinuousLinearMap) :=
        ContinuousLinearMap.contMDiff _
      rw [Nat.sub_zero]
      convert he.comp_contMDiffOn hG
      rfl
  | m + 1, n, hmn, hG => by
      have hm : m ≤ n := Nat.le_of_succ_le hmn
      have ih := sliceDeriv_contMDiffOn hU m n hm hG
      have hsucc : n - m = (n - (m + 1)) + 1 := by omega
      rw [hsucc, Nat.cast_add, Nat.cast_one] at ih
      have hfd := fderiv_slice_contMDiffOn hU ih
      have he : ContMDiff 𝓘(ℝ, P →L[ℝ] P [×m]→L[ℝ] ℝ) 𝓘(ℝ, P [×(m + 1)]→L[ℝ] ℝ)
          ((n - (m + 1) : ℕ) : WithTop ℕ∞)
          ((continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (m + 1) ↦ P) ℝ).symm.toLinearIsometry.toContinuousLinearMap) :=
        ContinuousLinearMap.contMDiff _
      convert he.comp_contMDiffOn hfd
      rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma sliceDeriv_hasFDerivAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} (hU : IsOpen U) {G : P × M → ℝ} {m n : ℕ} (hmn : m < n)
    (hG : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G (U ×ˢ univ))
    {p : P} (hp : p ∈ U) (x : M) :
    HasFDerivAt (fun q : P ↦ sliceDeriv G m (q, x))
      ((sliceDeriv G (m + 1) (p, x)).curryLeft) p := by
  have hcm := sliceDeriv_contMDiffOn hU m n hmn.le hG
  have hge : (1 : ℕ) ≤ n - m := by omega
  have hline : ContMDiff 𝓘(ℝ, P) (𝓘(ℝ, P).prod I) ∞ (fun q : P ↦ (q, x)) :=
    contMDiff_id.prodMk contMDiff_const
  have hcd : ContDiffAt ℝ (1 : ℕ) (fun q : P ↦ sliceDeriv G m (q, x)) p := by
    have hm1 : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, P [×m]→L[ℝ] ℝ) (n - m : ℕ)
        (fun q : P ↦ sliceDeriv G m (q, x)) p :=
      (hcm.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).comp p
        ((hline.of_le (by simp)).contMDiffAt)
    have hle : ((1 : ℕ) : WithTop ℕ∞) ≤ ↑(n - m) := by exact_mod_cast hge
    have hm2 : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, P [×m]→L[ℝ] ℝ) (1 : ℕ)
        (fun q : P ↦ sliceDeriv G m (q, x)) p :=
      hm1.of_le hle
    exact hm2.contDiffAt
  have hd := (hcd.differentiableAt (by simp)).hasFDerivAt
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ContinuousMultilinearMap.ext fun v ↦ ?_)
  change (fderiv ℝ (fun q : P ↦ sliceDeriv G m (q, x)) p u) v =
    (((sliceDeriv G (m + 1) (p, x)).curryLeft) u) v
  rw [ContinuousMultilinearMap.curryLeft_apply]
  simp only [sliceDeriv, continuousMultilinearCurryLeftEquiv_symm_apply,
    Fin.cons_zero, Fin.tail_cons]

private noncomputable def intMultilinear {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) {m : ℕ} (L : M → P [×m]→L[ℝ] ℝ)
    (hL : Continuous L) : P [×m]→L[ℝ] ℝ :=
  let V := integralTopForm o lam.toSmoothForm.1
  let B : ℝ := max 0 (sSup ((fun x ↦ ‖L x‖) '' univ))
  have hV : 0 ≤ V := by
    have hpos := (isPositiveTopForm_iff o lam.toSmoothForm).mp lam.isPositive
    exact integralTopForm_nonneg o fun x c hc ↦ (hpos x c hc).le
  have hB : ∀ x : M, ‖L x‖ ≤ B := fun x ↦
    (le_csSup (isCompact_univ.image hL.norm).bddAbove ⟨x, mem_univ x, rfl⟩).trans (le_max_right _ _)
  have hB_nonneg : 0 ≤ B := le_max_left _ _
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ integralTopForm o (fun x ↦ (L x v) • lam.toSmoothForm.1 x)
      map_update_add' := fun v i a b ↦ by
        classical
        have hcont (w : Fin m → P) : Continuous (fun x ↦ L x w) :=
          (continuous_eval_const w).comp hL
        have heq : (fun x ↦ (L x (Function.update v i (a + b))) • lam.toSmoothForm.1 x) =
            fun x ↦ (L x (Function.update v i a) + L x (Function.update v i b)) •
              lam.toSmoothForm.1 x := by
          ext x α; simp [ContinuousMultilinearMap.map_update_add]
        rw [heq, integralTopForm_rough_add o (hcont _) (hcont _) lam.toSmoothForm]
      map_update_smul' := fun v i c a ↦ by
        classical
        have heq : (fun x ↦ (L x (Function.update v i (c • a))) • lam.toSmoothForm.1 x) =
            c • fun x ↦ (L x (Function.update v i a)) • lam.toSmoothForm.1 x := by
          ext x α; simp [ContinuousMultilinearMap.map_update_smul, mul_assoc]
        rw [heq, integralTopForm_smul]; rfl }
    (B * V)
    (fun v ↦ by
      have hcont : Continuous (fun x ↦ L x v) := (continuous_eval_const v).comp hL
      rw [Real.norm_eq_abs, mul_assoc]
      refine (abs_integralTopForm_rough_le o lam hcont (C := B * ∏ i, ‖v i‖) fun x ↦ ?_).trans
        (le_of_eq (by ring))
      rw [← Real.norm_eq_abs]
      exact (L x).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hB x) (by positivity)))

private lemma intMultilinear_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) {m : ℕ} (L : M → P [×m]→L[ℝ] ℝ)
    (hL : Continuous L) (v : Fin m → P) :
    intMultilinear o lam L hL v = integralTopForm o (fun x ↦ (L x v) • lam.toSmoothForm.1 x) :=
  rfl

private lemma norm_intMultilinear_le {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) {m : ℕ} (L : M → P [×m]→L[ℝ] ℝ)
    (hL : Continuous L) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x : M, ‖L x‖ ≤ C) :
    ‖intMultilinear o lam L hL‖ ≤ C * integralTopForm o lam.toSmoothForm.1 := by
  have hpos := (isPositiveTopForm_iff o lam.toSmoothForm).mp lam.isPositive
  have hV : 0 ≤ integralTopForm o lam.toSmoothForm.1 :=
    integralTopForm_nonneg o fun x c hc ↦ (hpos x c hc).le
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC hV) fun v ↦ ?_
  rw [intMultilinear_apply, Real.norm_eq_abs, mul_assoc]
  refine (abs_integralTopForm_rough_le o lam ((continuous_eval_const v).comp hL)
    (C := C * ∏ i, ‖v i‖) fun x ↦ ?_).trans (le_of_eq (by ring))
  rw [← Real.norm_eq_abs]
  exact (L x).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hbound x) (by positivity))

private lemma hasFTaylorSeriesUpToOn_integralTopForm_rough
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o)
    (n : ℕ) {U : Set P} (hU : IsOpen U) {G : P × M → ℝ}
    (hG : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G (U ×ˢ univ)) :
    let series : P → FormalMultilinearSeries ℝ P ℝ := fun p m ↦
      by
        classical
        exact if hp : p ∈ U then
          if hm : m ≤ n then
            intMultilinear o lam (fun x ↦ sliceDeriv G m (p, x))
              ((sliceDeriv_contMDiffOn hU m n hm hG).continuousOn.comp_continuous
                (continuous_const.prodMk continuous_id) fun x ↦ ⟨hp, trivial⟩)
          else 0
        else 0
    HasFTaylorSeriesUpToOn n
      (fun p ↦ integralTopForm o (fun x ↦ G (p, x) • lam.toSmoothForm.1 x)) series U := by
  classical
  intro series
  have hpos := (isPositiveTopForm_iff o lam.toSmoothForm).mp lam.isPositive
  set V := integralTopForm o lam.toSmoothForm.1
  have hV : 0 ≤ V := integralTopForm_nonneg o fun x c hc ↦ (hpos x c hc).le
  have hD_cont (m : ℕ) (hm : m ≤ n) : ContinuousOn (sliceDeriv G m) (U ×ˢ univ) :=
    (sliceDeriv_contMDiffOn hU m n hm hG).continuousOn
  have hseries_eq (m : ℕ) (hm : m ≤ n) {p : P} (hp : p ∈ U) (v : Fin m → P) :
      series p m v =
        integralTopForm o (fun x ↦ (sliceDeriv G m (p, x) v) • lam.toSmoothForm.1 x) := by
    dsimp only [series]
    rw [dite_eq_left hp, dite_eq_left hm, intMultilinear_apply]
  refine ⟨fun p hp ↦ ?_, fun m hm p₀ hp₀ ↦ ?_, fun m hm p₀ hp₀ ↦ ?_⟩
  · have h0 : (0 : ℕ) ≤ n := Nat.zero_le n
    rw [ContinuousMultilinearMap.curry0_apply, hseries_eq 0 h0 hp]
    congr 1
  · have hmn : m < n := by exact_mod_cast hm
    have hm_le : m ≤ n := hmn.le
    have hm1_le : m + 1 ≤ n := hmn
    refine HasFDerivAt.hasFDerivWithinAt ?_
    refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
    set η : ℝ := c / (2 * (V + 1))
    have hη : 0 < η := div_pos hc (by positivity)
    have hunif : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ (univ : Set M),
        ‖sliceDeriv G (m + 1) (p, x) - sliceDeriv G (m + 1) (p₀, x)‖ ≤ η := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ ?_
      have hc1 : ContinuousAt (sliceDeriv G (m + 1)) (p₀, x) :=
        (hD_cont (m + 1) hm1_le).continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hp₀, trivial⟩)
      have hc2 : ContinuousAt (fun qx : P × M ↦ sliceDeriv G (m + 1) (p₀, qx.2)) (p₀, x) :=
        ContinuousAt.comp (g := sliceDeriv G (m + 1)) hc1
          ((continuousAt_const : ContinuousAt (fun _ : P × M ↦ p₀) (p₀, x)).prodMk
            continuousAt_snd)
      have hsub := hc1.sub hc2
      have hnhds : closedBall (0 : P [×(m + 1)]→L[ℝ] ℝ) η ∈
          𝓝 (sliceDeriv G (m + 1) (p₀, x) - sliceDeriv G (m + 1) (p₀, x)) := by
        simpa [sub_self] using closedBall_mem_nhds (0 : P [×(m + 1)]→L[ℝ] ℝ) hη
      exact (hsub.eventually hnhds).mono fun z hz ↦ by simpa [dist_zero_right] using hz
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (Filter.Eventually.and (hU.mem_nhds hp₀) hunif)
    filter_upwards [Metric.ball_mem_nhds p₀ hδ] with p hp
    have hpU : p ∈ U := (hball (mem_ball.mp hp)).1
    have hrem_le (x : M) :
        ‖sliceDeriv G m (p, x) - sliceDeriv G m (p₀, x) -
          (sliceDeriv G (m + 1) (p₀, x)).curryLeft (p - p₀)‖ ≤ η * ‖p - p₀‖ := by
      let L₀ := (sliceDeriv G (m + 1) (p₀, x)).curryLeft
      have hd (q : P) (hq : q ∈ ball p₀ δ) :
          HasFDerivWithinAt (fun r : P ↦ sliceDeriv G m (r, x) - L₀ r)
            ((sliceDeriv G (m + 1) (q, x)).curryLeft - L₀) (ball p₀ δ) q :=
        ((sliceDeriv_hasFDerivAt hU hmn hG (hball (mem_ball.mp hq)).1 x).sub
          L₀.hasFDerivAt).hasFDerivWithinAt
      have hnorm (q : P) (hq : q ∈ ball p₀ δ) :
          ‖(sliceDeriv G (m + 1) (q, x)).curryLeft - L₀‖ ≤ η := by
        have heq : (sliceDeriv G (m + 1) (q, x)).curryLeft - L₀ =
            (sliceDeriv G (m + 1) (q, x) - sliceDeriv G (m + 1) (p₀, x)).curryLeft := by
          ext u v; simp [L₀]
        rw [heq]
        refine ContinuousLinearMap.opNorm_le_bound _ hη.le fun u ↦ ?_
        refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hη.le (norm_nonneg u))
          fun v ↦ ?_
        have hprod : ∏ i, ‖Fin.cons (α := fun _ ↦ P) u v i‖ = ‖u‖ * ∏ i, ‖v i‖ := by
          simp [Fin.prod_univ_succ]
        have hle := ((sliceDeriv G (m + 1) (q, x) - sliceDeriv G (m + 1) (p₀, x))).le_opNorm
          (Fin.cons (α := fun _ ↦ P) u v)
        rw [hprod] at hle
        rw [ContinuousMultilinearMap.curryLeft_apply]
        calc ‖(sliceDeriv G (m + 1) (q, x) - sliceDeriv G (m + 1) (p₀, x))
              (Fin.cons (α := fun _ ↦ P) u v)‖
            ≤ ‖sliceDeriv G (m + 1) (q, x) - sliceDeriv G (m + 1) (p₀, x)‖ *
              (‖u‖ * ∏ i, ‖v i‖) := hle
          _ ≤ η * (‖u‖ * ∏ i, ‖v i‖) := mul_le_mul_of_nonneg_right
              ((hball (mem_ball.mp hq)).2 x (mem_univ x)) (by positivity)
          _ = η * ‖u‖ * ∏ i, ‖v i‖ := by ring
      have hmvt := (convex_ball p₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hnorm
        (mem_ball_self hδ) hp
      have halg : (sliceDeriv G m (p, x) - L₀ p) - (sliceDeriv G m (p₀, x) - L₀ p₀) =
          sliceDeriv G m (p, x) - sliceDeriv G m (p₀, x) - L₀ (p - p₀) := by
        rw [map_sub]; abel
      rwa [halg] at hmvt
    let R : M → P [×m]→L[ℝ] ℝ := fun x ↦
      sliceDeriv G m (p, x) - sliceDeriv G m (p₀, x) -
        (sliceDeriv G (m + 1) (p₀, x)).curryLeft (p - p₀)
    have hR_cont : Continuous R := by
      have h1 := (hD_cont m hm_le).comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨hpU, trivial⟩
      have h2 := (hD_cont m hm_le).comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨hp₀, trivial⟩
      have h3 : Continuous (fun x ↦ (sliceDeriv G (m + 1) (p₀, x)).curryLeft (p - p₀)) := by
        have hc3 := (hD_cont (m + 1) hm1_le).comp_continuous
          (continuous_const.prodMk continuous_id) fun x ↦ ⟨hp₀, trivial⟩
        exact (ContinuousLinearMap.apply ℝ (P [×m]→L[ℝ] ℝ) (p - p₀)).continuous.comp
          ((continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (m + 1) ↦ P) ℝ).continuous.comp hc3)
      exact (h1.sub h2).sub h3
    have hdiff_eq : series p m - series p₀ m - (series p₀ m.succ).curryLeft (p - p₀) =
        intMultilinear o lam R hR_cont := by
      refine ContinuousMultilinearMap.ext fun v ↦ ?_
      simp only [sub_apply, ContinuousMultilinearMap.curryLeft_apply]
      rw [hseries_eq m hm_le hpU v, hseries_eq m hm_le hp₀ v,
        hseries_eq (m + 1) hm1_le hp₀ (Fin.cons (α := fun _ ↦ P) (p - p₀) v),
        intMultilinear_apply]
      have hc1 : Continuous (fun x ↦ sliceDeriv G m (p, x) v) :=
        (continuous_eval_const v).comp ((hD_cont m hm_le).comp_continuous
          (continuous_const.prodMk continuous_id) fun x ↦ ⟨hpU, trivial⟩)
      have hc2 : Continuous (fun x ↦ sliceDeriv G m (p₀, x) v) :=
        (continuous_eval_const v).comp ((hD_cont m hm_le).comp_continuous
          (continuous_const.prodMk continuous_id) fun x ↦ ⟨hp₀, trivial⟩)
      have hc3 : Continuous (fun x ↦ sliceDeriv G (m + 1) (p₀, x)
          (Fin.cons (α := fun _ ↦ P) (p - p₀) v)) :=
        (continuous_eval_const (Fin.cons (α := fun _ ↦ P) (p - p₀) v)).comp
          ((hD_cont (m + 1) hm1_le).comp_continuous
            (continuous_const.prodMk continuous_id) fun x ↦ ⟨hp₀, trivial⟩)
      calc (integralTopForm o (fun x ↦ (sliceDeriv G m (p, x) v) • lam.toSmoothForm.1 x) -
              integralTopForm o (fun x ↦ (sliceDeriv G m (p₀, x) v) • lam.toSmoothForm.1 x)) -
              integralTopForm o (fun x ↦ (sliceDeriv G (m + 1) (p₀, x)
                (Fin.cons (α := fun _ ↦ P) (p - p₀) v)) • lam.toSmoothForm.1 x)
          = integralTopForm o (fun x ↦ (sliceDeriv G m (p, x) v - sliceDeriv G m (p₀, x) v) •
              lam.toSmoothForm.1 x) -
              integralTopForm o (fun x ↦ (sliceDeriv G (m + 1) (p₀, x)
                (Fin.cons (α := fun _ ↦ P) (p - p₀) v)) • lam.toSmoothForm.1 x) := by
            rw [integralTopForm_rough_sub o hc1 hc2 lam.toSmoothForm]
        _ = integralTopForm o (fun x ↦ (R x v) • lam.toSmoothForm.1 x) := by
            rw [← integralTopForm_rough_sub o
              (g₁ := fun x ↦ sliceDeriv G m (p, x) v - sliceDeriv G m (p₀, x) v)
              (g₂ := fun x ↦ sliceDeriv G (m + 1) (p₀, x)
                (Fin.cons (α := fun _ ↦ P) (p - p₀) v))
              (hc1.sub hc2) hc3 lam.toSmoothForm]
            congr 1
    rw [hdiff_eq]
    have hV1 : V + 1 ≠ 0 := by linarith
    calc ‖intMultilinear o lam R hR_cont‖
        ≤ (η * ‖p - p₀‖) * V := norm_intMultilinear_le o lam R hR_cont (by positivity) hrem_le
      _ = (c / 2) * (V / (V + 1)) * ‖p - p₀‖ := by dsimp only [η]; field_simp [hV1]
      _ ≤ (c / 2) * 1 * ‖p - p₀‖ := by gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
      _ ≤ c * ‖p - p₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have hm_le : m ≤ n := by exact_mod_cast hm
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    set η : ℝ := ε / (2 * (V + 1))
    have hη : 0 < η := div_pos hε (by positivity)
    have hunif : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ (univ : Set M),
        ‖sliceDeriv G m (p, x) - sliceDeriv G m (p₀, x)‖ ≤ η := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ ?_
      have hc1 : ContinuousAt (sliceDeriv G m) (p₀, x) :=
        (hD_cont m hm_le).continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hp₀, trivial⟩)
      have hc2 : ContinuousAt (fun qx : P × M ↦ sliceDeriv G m (p₀, qx.2)) (p₀, x) :=
        ContinuousAt.comp (g := sliceDeriv G m) hc1
          ((continuousAt_const : ContinuousAt (fun _ : P × M ↦ p₀) (p₀, x)).prodMk
            continuousAt_snd)
      have hsub := hc1.sub hc2
      have hnhds : closedBall (0 : P [×m]→L[ℝ] ℝ) η ∈
          𝓝 (sliceDeriv G m (p₀, x) - sliceDeriv G m (p₀, x)) := by
        simpa [sub_self] using closedBall_mem_nhds (0 : P [×m]→L[ℝ] ℝ) hη
      exact (hsub.eventually hnhds).mono fun z hz ↦ by simpa [dist_zero_right] using hz
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (Filter.Eventually.and (hU.mem_nhds hp₀) hunif)
    refine ⟨δ, hδ, fun p hp ↦ ?_⟩
    have hpU : p ∈ U := (hball hp).1
    let R : M → P [×m]→L[ℝ] ℝ := fun x ↦ sliceDeriv G m (p, x) - sliceDeriv G m (p₀, x)
    have hR_cont : Continuous R :=
      ((hD_cont m hm_le).comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨hpU, trivial⟩).sub
      ((hD_cont m hm_le).comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨hp₀, trivial⟩)
    have hdiff_eq : series p m - series p₀ m = intMultilinear o lam R hR_cont := by
      refine ContinuousMultilinearMap.ext fun v ↦ ?_
      simp only [sub_apply]
      rw [hseries_eq m hm_le hpU v, hseries_eq m hm_le hp₀ v, intMultilinear_apply]
      have hc1 : Continuous (fun x ↦ sliceDeriv G m (p, x) v) :=
        (continuous_eval_const v).comp ((hD_cont m hm_le).comp_continuous
          (continuous_const.prodMk continuous_id) fun x ↦ ⟨hpU, trivial⟩)
      have hc2 : Continuous (fun x ↦ sliceDeriv G m (p₀, x) v) :=
        (continuous_eval_const v).comp ((hD_cont m hm_le).comp_continuous
          (continuous_const.prodMk continuous_id) fun x ↦ ⟨hp₀, trivial⟩)
      rw [← integralTopForm_rough_sub o hc1 hc2 lam.toSmoothForm]
      congr 1
    rw [dist_eq_norm, hdiff_eq]
    have hV1 : V + 1 ≠ 0 := by linarith
    calc ‖intMultilinear o lam R hR_cont‖
        ≤ η * V := norm_intMultilinear_le o lam R hR_cont hη.le fun x ↦ (hball hp).2 x (mem_univ x)
      _ = (ε / 2) * (V / (V + 1)) := by dsimp only [η]; field_simp [hV1]
      _ ≤ (ε / 2) * 1 := by gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
      _ < ε := by linarith

/-- Smoothness at `p₀` of a parametric top-form integral `p ↦ ∫_M F p` whenever `F` is a
smooth family of top forms at `p₀`. -/
theorem IsSmoothFormFamilyAt.contDiffAt_integralTopForm
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {F : P → SmoothForm I M ℝ k}
    {p₀ : P} (hF : IsSmoothFormFamilyAt o F p₀) :
    ContDiffAt ℝ ∞ (fun p ↦ integralTopForm o (F p).1) p₀ := by
  rw [contDiffAt_infty]
  intro n
  obtain ⟨lam, Ω, G, hΩ, hsub, hG, heq⟩ := (isSmoothFormFamilyAt_def o F p₀).mp hF n
  obtain ⟨U, hU_open, hp₀, hU_sub⟩ := exists_isOpen_prod_univ_subset hΩ hsub
  have hcd := (hasFTaylorSeriesUpToOn_integralTopForm_rough o lam n hU_open
    (hG.mono hU_sub)).contDiffOn.contDiffAt (hU_open.mem_nhds hp₀)
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hp₀] with p hp
  congr 1; ext x v
  have ha := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o (F p) lam x) v
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, heq p x (hU_sub ⟨hp, trivial⟩)]
    at ha ⊢
  exact ha.symm

/-- Any one-parameter smooth family of top forms `F : ℝ → SmoothForm I M ℝ k` at `t₀` admits a
pointwise smooth-form time derivative `w` at `t₀`, whose top-form integral is the derivative of
`t ↦ ∫_M F t`. -/
theorem IsSmoothFormFamilyAt.exists_hasSmoothFormDerivAt [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {F : ℝ → SmoothForm I M ℝ k}
    {t₀ : ℝ} (hF : IsSmoothFormFamilyAt o F t₀) (lam : PositiveDensity o) :
    ∃ w : SmoothForm I M ℝ k,
      HasSmoothFormDerivAt F w t₀ ∧
      HasDerivAt (fun t ↦ integralTopForm o (F t).1) (integralTopForm o w.1) t₀ := by
  classical
  let d : M → ℝ := fun x ↦ deriv (fun t ↦ smoothTopFormRatio o (F t) lam x) t₀
  have hd_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ d := by
    rw [contMDiff_infty]
    intro n x₀
    obtain ⟨Ω, G, hΩ, hsub, hG, heq⟩ := isSmoothFormFamilyAt_of_lam hF lam (n + 1)
    have hf : ContMDiffAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (n + 1 : ℕ)
        (Function.uncurry (fun qx : ℝ × M ↦ fun t : ℝ ↦ G (t, qx.2)))
        (((0 : ℝ), x₀), t₀) := by
      have hswap : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) (n + 1 : ℕ)
          (fun z : (ℝ × M) × ℝ ↦ (z.2, z.1.2)) :=
        contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)
      exact (hG.contMDiffAt (hΩ.mem_nhds (hsub ⟨mem_singleton t₀, trivial⟩))).comp _
        hswap.contMDiffAt
    have hslice := (contMDiffAt_deriv_slice hf contMDiffAt_const).comp x₀
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    refine hslice.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    have hev : (fun t ↦ smoothTopFormRatio o (F t) lam x) =ᶠ[𝓝 t₀] fun t ↦ G (t, x) := by
      have hmem : ∀ᶠ t in 𝓝 t₀, (t, x) ∈ Ω :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          (hΩ.mem_nhds (hsub ⟨mem_singleton t₀, trivial⟩))
      exact hmem.mono fun t ht ↦ heq t x ht
    exact hev.deriv_eq
  let dMap : C^∞⟮I, M; ℝ⟯ := ⟨d, hd_smooth⟩
  let w : SmoothForm I M ℝ k := SmoothForm.funSMulₗ dMap lam.toSmoothForm
  obtain ⟨Ω, G, hΩ, hsub, hG, heq⟩ := isSmoothFormFamilyAt_of_lam hF lam 2
  obtain ⟨U, hU_open, ht₀, hU_sub⟩ := exists_isOpen_prod_univ_subset hΩ hsub
  have hw_deriv : HasSmoothFormDerivAt F w t₀ := by
    rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam]
    intro x
    rw [smoothTopFormRatio_funSMulₗ]
    have hcd : ContDiffAt ℝ (2 : ℕ) (fun t ↦ G (t, x)) t₀ := by
      have hm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (2 : ℕ) (fun t ↦ G (t, x)) t₀ :=
        (hG.contMDiffAt (hΩ.mem_nhds (hU_sub ⟨ht₀, trivial⟩))).comp t₀
          (contMDiff_id.prodMk contMDiff_const).contMDiffAt
      exact hm.contDiffAt
    have hdG : HasDerivAt (fun t ↦ G (t, x)) (deriv (fun t ↦ G (t, x)) t₀) t₀ :=
      (hcd.differentiableAt (by simp)).hasDerivAt
    have hev : (fun t ↦ smoothTopFormRatio o (F t) lam x) =ᶠ[𝓝 t₀] fun t ↦ G (t, x) :=
      Filter.Eventually.mono (hU_open.mem_nhds ht₀) fun t ht ↦ heq t x (hU_sub ⟨ht, trivial⟩)
    change HasDerivAt (fun t ↦ smoothTopFormRatio o (F t) lam x) (d x) t₀
    dsimp only [d]
    rw [hev.deriv_eq]
    exact hdG.congr_of_eventuallyEq hev
  refine ⟨w, hw_deriv, ?_⟩
  have hts := hasFTaylorSeriesUpToOn_integralTopForm_rough o lam 2 hU_open (hG.mono hU_sub)
  have hfd_s := hts.fderivWithin 0 (by simp) t₀ ht₀
  let hL0 := (continuousMultilinearCurryFin0 ℝ ℝ ℝ).toLinearIsometry.toContinuousLinearMap
  have hfd_0 := (hL0.hasFDerivAt.comp_hasFDerivWithinAt
    t₀ hfd_s).hasFDerivAt (hU_open.mem_nhds ht₀)
  have h1d := hfd_0.hasDerivAt
  have hev_int : (fun t ↦ integralTopForm o (F t).1) =ᶠ[𝓝 t₀]
      fun t ↦ integralTopForm o (fun x ↦ G (t, x) • lam.toSmoothForm.1 x) := by
    filter_upwards [hU_open.mem_nhds ht₀] with t ht
    congr 1; ext x v
    have ha := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o (F t) lam x) v
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      heq t x (hU_sub ⟨ht, trivial⟩)] at ha ⊢
    exact ha.symm
  have hD_cont (m : ℕ) (hm : m ≤ 2) : ContinuousOn (sliceDeriv G m) (U ×ˢ univ) :=
    (sliceDeriv_contMDiffOn hU_open m 2 hm (hG.mono hU_sub)).continuousOn
  have hc0 (t : ℝ) (ht : t ∈ U) : Continuous (fun x ↦ sliceDeriv G 0 (t, x)) :=
    (hD_cont 0 (Nat.zero_le 2)).comp_continuous (continuous_const.prodMk continuous_id)
      fun x ↦ ⟨ht, trivial⟩
  have hc1 : Continuous (fun x ↦ sliceDeriv G 1 (t₀, x)) :=
    (hD_cont 1 (by decide)).comp_continuous (continuous_const.prodMk continuous_id)
      fun x ↦ ⟨ht₀, trivial⟩
  have hcomp_eq : (fun t ↦ hL0
      (if ht : t ∈ U then
        if hm : (0 : ℕ) ≤ 2 then
          intMultilinear o lam (fun x ↦ sliceDeriv G 0 (t, x)) (hc0 t ht)
        else 0
      else 0)) =ᶠ[𝓝 t₀]
      fun t ↦ integralTopForm o (fun x ↦ G (t, x) • lam.toSmoothForm.1 x) := by
    filter_upwards [hU_open.mem_nhds ht₀] with t ht
    rw [dite_eq_left ht, dite_eq_left (Nat.zero_le 2)]
    change integralTopForm o (fun x ↦ (sliceDeriv G 0 (t, x) 0) • lam.toSmoothForm.1 x) = _
    congr 1
  have hval_eq : (hL0.comp
      ((if ht : t₀ ∈ U then
        if hm : (1 : ℕ) ≤ 2 then
          intMultilinear o lam (fun x ↦ sliceDeriv G 1 (t₀, x)) hc1
        else 0
      else 0).curryLeft)) 1 = integralTopForm o w.1 := by
    rw [dite_eq_left ht₀, dite_eq_left (by decide : (1 : ℕ) ≤ 2)]
    change integralTopForm o (fun x ↦ (sliceDeriv G 1 (t₀, x) (Fin.cons 1 0)) •
      lam.toSmoothForm.1 x) = integralTopForm o w.1
    congr 1; ext x v
    have hev : (fun t ↦ smoothTopFormRatio o (F t) lam x) =ᶠ[𝓝 t₀] fun t ↦ G (t, x) :=
      Filter.Eventually.mono (hU_open.mem_nhds ht₀) fun t ht ↦ heq t x (hU_sub ⟨ht, trivial⟩)
    have hw_eq : dMap x = d x := rfl
    have hd_eq : d x = deriv (fun t ↦ G (t, x)) t₀ := hev.deriv_eq
    have hds : sliceDeriv G 1 (t₀, x) (Fin.cons 1 0) = deriv (fun t ↦ G (t, x)) t₀ := by
      simp only [sliceDeriv, continuousMultilinearCurryLeftEquiv_symm_apply,
        Fin.cons_zero, Fin.tail_cons]
      have hcd : ContDiffAt ℝ (2 : ℕ) (fun t ↦ G (t, x)) t₀ := by
        have hm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (2 : ℕ) (fun t ↦ G (t, x)) t₀ :=
          (hG.contMDiffAt (hΩ.mem_nhds (hU_sub ⟨ht₀, trivial⟩))).comp t₀
            (contMDiff_id.prodMk contMDiff_const).contMDiffAt
        exact hm.contDiffAt
      have hd1 : HasDerivAt (fun t ↦ G (t, x)) (deriv (fun t ↦ G (t, x)) t₀) t₀ :=
        (hcd.differentiableAt (by simp)).hasDerivAt
      let c0 := (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm.toLinearIsometry.toContinuousLinearMap
      have hf1 := (c0.hasFDerivAt.comp_hasDerivAt t₀ hd1).hasFDerivAt.fderiv
      change ((fderiv ℝ (⇑c0 ∘ fun t ↦ G (t, x)) t₀) 1) 0 = _
      rw [hf1]
      simp [c0]
    rw [funSMulₗ_apply]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [hds, hw_eq, hd_eq]
  rw [hval_eq] at h1d
  exact h1d.congr_of_eventuallyEq (hev_int.trans hcomp_eq.symm)

/-- Positive-density integrals are strictly positive on a compact nonempty manifold. -/
theorem integralTopForm_positiveDensity_pos [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o) :
    0 < integralTopForm o μ.toSmoothForm.1 := by
  have h := integralTopForm_funSMulₗ_pos μ.isPositive (f := 1)
    (fun _ ↦ zero_le_one) (x₀ := Classical.arbitrary M) zero_lt_one
  have heq : (SmoothForm.funSMulₗ (1 : C^∞⟮I, M; ℝ⟯) μ.toSmoothForm).1 = μ.toSmoothForm.1 := by
    ext x v
    rw [funSMulₗ_apply, ContMDiffMap.coe_one, Pi.one_apply, one_mul]
  rwa [heq] at h

/-- Local equality preserves smoothness of form families. -/
theorem IsSmoothFormFamilyAt.congr_of_eventuallyEq {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F₁ F₂ : P → SmoothForm I M ℝ k} {p₀ : P}
    (hF₁ : IsSmoothFormFamilyAt o F₁ p₀) (heq : F₁ =ᶠ[𝓝 p₀] F₂) :
    IsSmoothFormFamilyAt o F₂ p₀ := by
  rw [isSmoothFormFamilyAt_def]
  intro n
  obtain ⟨lam, Ω, G, hΩ, hsub, hG, hGeq⟩ := (isSmoothFormFamilyAt_def o F₁ p₀).mp hF₁ n
  obtain ⟨U, hU_eq, hU_open, hp₀⟩ := _root_.eventually_nhds_iff.mp heq
  refine ⟨lam, Ω ∩ (U ×ˢ univ), G, hΩ.inter (hU_open.prod isOpen_univ),
    fun qx hqx ↦ ⟨hsub hqx, (mem_singleton_iff.mp hqx.1) ▸ hp₀, trivial⟩,
    hG.mono inter_subset_left, fun p x hp ↦ ?_⟩
  rw [← hU_eq p hp.2.1, hGeq p x hp.1]

/-- Local equality preserves smoothness of positive-density families. -/
theorem IsSmoothDensFamilyAt.congr_of_eventuallyEq {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {μ₁ μ₂ : P → PositiveDensity o} {p₀ : P}
    (hμ₁ : IsSmoothDensFamilyAt o μ₁ p₀) (heq : μ₁ =ᶠ[𝓝 p₀] μ₂) :
    IsSmoothDensFamilyAt o μ₂ p₀ := by
  rw [isSmoothDensFamilyAt_def] at hμ₁ ⊢
  exact hμ₁.congr_of_eventuallyEq (heq.mono fun p hp ↦ congrArg PositiveDensity.toSmoothForm hp)

/-- Scalar multiplication of a smooth form family by a smooth real-valued function is smooth. -/
theorem IsSmoothFormFamilyAt.smul_contDiff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {f : P → ℝ} {F : P → SmoothForm I M ℝ k} {p₀ : P}
    (hf : ContDiffAt ℝ ∞ f p₀) (hF : IsSmoothFormFamilyAt o F p₀) :
    IsSmoothFormFamilyAt o (fun p ↦ f p • F p) p₀ := by
  rw [isSmoothFormFamilyAt_def]
  intro n
  obtain ⟨lam, Ω, G, hΩ, hsub, hG, heq⟩ := (isSmoothFormFamilyAt_def o F p₀).mp hF n
  obtain ⟨u, hu_nhds, hcd⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U, hU_sub, hU_open, hp₀⟩ := _root_.mem_nhds_iff.mp hu_nhds
  refine ⟨lam, Ω ∩ (U ×ˢ univ), fun qx ↦ f qx.1 * G qx,
    hΩ.inter (hU_open.prod isOpen_univ),
    fun qx hqx ↦ ⟨hsub hqx, (mem_singleton_iff.mp hqx.1) ▸ hp₀, trivial⟩, ?_, fun p x hp ↦ ?_⟩
  · have hf_cm : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n
        (fun qx : P × M ↦ f qx.1) (Ω ∩ (U ×ˢ univ)) :=
      ((hcd.mono hU_sub).contMDiffOn.comp contMDiff_fst.contMDiffOn fun _ hqx ↦ hqx.2.1)
    exact hf_cm.mul (hG.mono inter_subset_left)
  · rw [smoothTopFormRatio_smul]
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, heq p x hp.1]

/-- Smoothness of `p ↦ (A p / μ p) • B p` for smooth form and positive-density families. -/
theorem IsSmoothFormFamilyAt.funSMulₗ_ratio_mul {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {A B : P → SmoothForm I M ℝ k} {μ : P → PositiveDensity o} {p₀ : P}
    (hA : IsSmoothFormFamilyAt o A p₀) (hB : IsSmoothFormFamilyAt o B p₀)
    (hμ : IsSmoothDensFamilyAt o μ p₀) :
    IsSmoothFormFamilyAt o
      (fun p ↦ SmoothForm.funSMulₗ (smoothTopFormRatio o (A p) (μ p)) (B p)) p₀ := by
  rw [isSmoothFormFamilyAt_def]
  intro n
  let lam := μ p₀
  obtain ⟨Ω₁, G₁, hΩ₁, hsub₁, hG₁, heq₁⟩ := isSmoothFormFamilyAt_of_lam hA lam n
  obtain ⟨Ω₂, G₂, hΩ₂, hsub₂, hG₂, heq₂⟩ := isSmoothFormFamilyAt_of_lam hB lam n
  obtain ⟨Ω₃, G₃, hΩ₃, hsub₃, hG₃, heq₃⟩ :=
    isSmoothFormFamilyAt_of_lam ((isSmoothDensFamilyAt_def o μ p₀).mp hμ) lam n
  let Ω₀ := (Ω₁ ∩ Ω₂) ∩ Ω₃
  have hΩ₀ : IsOpen Ω₀ := (hΩ₁.inter hΩ₂).inter hΩ₃
  have hsub₀ : ({p₀} ×ˢ (univ : Set M)) ⊆ Ω₀ :=
    fun qx hqx ↦ ⟨⟨hsub₁ hqx, hsub₂ hqx⟩, hsub₃ hqx⟩
  have hG₃_on : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G₃ Ω₀ :=
    hG₃.mono inter_subset_right
  let Ω := Ω₀ ∩ {qx | 0 < G₃ qx}
  have hΩ : IsOpen Ω := hG₃_on.continuousOn.isOpen_inter_preimage hΩ₀ isOpen_Ioi
  have hsub : ({p₀} ×ˢ (univ : Set M)) ⊆ Ω := by
    rintro ⟨p, x⟩ ⟨hp, _⟩
    have hpp : p = p₀ := mem_singleton_iff.mp hp
    subst hpp
    refine ⟨hsub₀ ⟨mem_singleton p, trivial⟩, ?_⟩
    change 0 < G₃ (p, x)
    rw [← heq₃ p x (hsub₃ ⟨mem_singleton p, trivial⟩)]
    simp [lam, smoothTopFormRatio_self]
  refine ⟨lam, Ω, fun qx ↦ G₁ qx * G₂ qx * (G₃ qx)⁻¹, hΩ, hsub, ?_, fun p x hp ↦ ?_⟩
  · have h1 : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G₁ Ω :=
      hG₁.mono (fun _ h ↦ h.1.1.1)
    have h2 : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G₂ Ω :=
      hG₂.mono (fun _ h ↦ h.1.1.2)
    have h3 : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G₃ Ω :=
      hG₃.mono (fun _ h ↦ h.1.2)
    exact (h1.mul h2).mul (h3.inv₀ fun _ h ↦ h.2.ne')
  · rw [smoothTopFormRatio_funSMulₗ_left]
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply]
    rw [smoothTopFormRatio_eq_div o (A p) (μ p) lam x,
      heq₁ p x hp.1.1.1, heq₂ p x hp.1.1.2, heq₃ p x hp.1.2, div_eq_mul_inv]
    ring

/-- Smoothness of `p ↦ (g (μ p / lam)) • A p` when `g` is smooth on `(0, ∞)`. -/
theorem IsSmoothDensFamilyAt.funSMulₗ_comp_ratio {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {μ : P → PositiveDensity o} {A : P → SmoothForm I M ℝ k} {p₀ : P}
    (hμ : IsSmoothDensFamilyAt o μ p₀) (hA : IsSmoothFormFamilyAt o A p₀)
    (lam : PositiveDensity o) (g : C^∞⟮I, M; ℝ⟯ → C^∞⟮I, M; ℝ⟯)
    {φ : ℝ → ℝ} (hφ_cd : ∀ y : ℝ, 0 < y → ContDiffAt ℝ ∞ φ y)
    (hg_eq : ∀ (ν : PositiveDensity o) (x : M),
      g (smoothTopFormRatio o ν.toSmoothForm lam) x =
        φ (smoothTopFormRatio o ν.toSmoothForm lam x)) :
    IsSmoothFormFamilyAt o (fun p ↦ SmoothForm.funSMulₗ
      (g (smoothTopFormRatio o (μ p).toSmoothForm lam)) (A p)) p₀ := by
  rw [isSmoothFormFamilyAt_def]
  intro n
  obtain ⟨Ω₁, G₁, hΩ₁, hsub₁, hG₁, heq₁⟩ :=
    isSmoothFormFamilyAt_of_lam ((isSmoothDensFamilyAt_def o μ p₀).mp hμ) lam n
  obtain ⟨Ω₂, G₂, hΩ₂, hsub₂, hG₂, heq₂⟩ := isSmoothFormFamilyAt_of_lam hA lam n
  let Ω₀ := Ω₁ ∩ Ω₂
  have hΩ₀ : IsOpen Ω₀ := hΩ₁.inter hΩ₂
  have hG₁_on : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G₁ Ω₀ :=
    hG₁.mono inter_subset_left
  let Ω := Ω₀ ∩ {qx | 0 < G₁ qx}
  have hΩ : IsOpen Ω := hG₁_on.continuousOn.isOpen_inter_preimage hΩ₀ isOpen_Ioi
  have hsub : ({p₀} ×ˢ (univ : Set M)) ⊆ Ω := by
    rintro ⟨p, x⟩ ⟨hp, _⟩
    have hpp : p = p₀ := mem_singleton_iff.mp hp
    subst hpp
    refine ⟨⟨hsub₁ ⟨mem_singleton p, trivial⟩, hsub₂ ⟨mem_singleton p, trivial⟩⟩, ?_⟩
    change 0 < G₁ (p, x)
    rw [← heq₁ p x (hsub₁ ⟨mem_singleton p, trivial⟩)]
    exact smoothTopFormRatio_pos o (μ p) lam x
  refine ⟨lam, Ω, fun qx ↦ φ (G₁ qx) * G₂ qx, hΩ, hsub, ?_, fun p x hp ↦ ?_⟩
  · have h1 : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G₁ Ω :=
      hG₁.mono (fun _ h ↦ h.1.1)
    have h2 : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G₂ Ω :=
      hG₂.mono (fun _ h ↦ h.1.2)
    have hcomp : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n (fun qx ↦ φ (G₁ qx)) Ω :=
      fun qx hqx ↦ ((hφ_cd (G₁ qx) hqx.2).of_le (by simp)).contMDiffAt.comp_contMDiffWithinAt
        qx (h1 qx hqx)
    exact hcomp.mul h2
  · rw [smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul, Pi.mul_apply,
      hg_eq (μ p) x, heq₁ p x hp.1.1, heq₂ p x hp.1.2]

/-- Smoothness of `p ↦ (μ p / lam)^r • A p` for fixed `lam` and exponent `r : ℝ`. -/
theorem IsSmoothDensFamilyAt.funSMulₗ_rpow_ratio {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {μ : P → PositiveDensity o} {A : P → SmoothForm I M ℝ k} {p₀ : P}
    (hμ : IsSmoothDensFamilyAt o μ p₀) (hA : IsSmoothFormFamilyAt o A p₀)
    (lam : PositiveDensity o) (r : ℝ) :
    IsSmoothFormFamilyAt o (fun p ↦ SmoothForm.funSMulₗ
      (smoothRpow (smoothTopFormRatio o (μ p).toSmoothForm lam)
        (fun x ↦ smoothTopFormRatio_pos o (μ p) lam x) r) (A p)) p₀ := by
  classical
  let g : C^∞⟮I, M; ℝ⟯ → C^∞⟮I, M; ℝ⟯ := fun f ↦
    if hf : ∀ x, 0 < f x then smoothRpow f hf r else 0
  have hg : IsSmoothFormFamilyAt o (fun p ↦
      SmoothForm.funSMulₗ (g (smoothTopFormRatio o (μ p).toSmoothForm lam)) (A p)) p₀ :=
    hμ.funSMulₗ_comp_ratio hA lam g (φ := fun y ↦ y ^ r)
      (fun y hy ↦ Real.contDiffAt_rpow_const_of_ne hy.ne')
      (fun ν x ↦ by
        simp only [g, dite_eq_left (fun y ↦ smoothTopFormRatio_pos o ν lam y), smoothRpow_apply])
  refine hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [g, dite_eq_left (fun y ↦ smoothTopFormRatio_pos o (μ p) lam y)]

/-- Smoothness of `p ↦ log(μ p / lam) • A p` for fixed `lam`. -/
theorem IsSmoothDensFamilyAt.funSMulₗ_log_ratio {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {μ : P → PositiveDensity o} {A : P → SmoothForm I M ℝ k} {p₀ : P}
    (hμ : IsSmoothDensFamilyAt o μ p₀) (hA : IsSmoothFormFamilyAt o A p₀)
    (lam : PositiveDensity o) :
    IsSmoothFormFamilyAt o (fun p ↦ SmoothForm.funSMulₗ
      (smoothLog (smoothTopFormRatio o (μ p).toSmoothForm lam)
        (fun x ↦ smoothTopFormRatio_pos o (μ p) lam x)) (A p)) p₀ := by
  classical
  let g : C^∞⟮I, M; ℝ⟯ → C^∞⟮I, M; ℝ⟯ := fun f ↦
    if hf : ∀ x, 0 < f x then smoothLog f hf else 0
  have hg : IsSmoothFormFamilyAt o (fun p ↦
      SmoothForm.funSMulₗ (g (smoothTopFormRatio o (μ p).toSmoothForm lam)) (A p)) p₀ :=
    hμ.funSMulₗ_comp_ratio hA lam g (φ := Real.log)
      (fun y hy ↦ Real.contDiffAt_log.mpr hy.ne')
      (fun ν x ↦ by
        simp only [g, dite_eq_left (fun y ↦ smoothTopFormRatio_pos o ν lam y), smoothLog_apply])
  refine hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [g, dite_eq_left (fun y ↦ smoothTopFormRatio_pos o (μ p) lam y)]

/-- Normalizing a smooth family of positive densities produces a smooth family of densities. -/
theorem IsSmoothDensFamilyAt.normalize {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] [CompactSpace M] [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {μ : P → PositiveDensity o} {p₀ : P}
    (hμ : IsSmoothDensFamilyAt o μ p₀) :
    IsSmoothDensFamilyAt o (fun p ↦ (μ p).normalize.toPositiveDensity) p₀ := by
  rw [isSmoothDensFamilyAt_def] at hμ ⊢
  have hint_pos : integralTopForm o (μ p₀).toSmoothForm.1 ≠ 0 :=
    (integralTopForm_positiveDensity_pos o (μ p₀)).ne'
  have hinv : ContDiffAt ℝ ∞ (fun p ↦ (integralTopForm o (μ p).toSmoothForm.1)⁻¹) p₀ :=
    hμ.contDiffAt_integralTopForm.inv hint_pos
  have heq : (fun p ↦ (μ p).normalize.toPositiveDensity.toSmoothForm) =
      fun p ↦ (integralTopForm o (μ p).toSmoothForm.1)⁻¹ • (μ p).toSmoothForm := by
    ext p x v
    change (μ p).normalize.toSmoothForm.1 x v = _
    rw [PositiveDensity.toSmoothForm_normalize]
  rw [heq]
  exact hμ.smul_contDiff hinv

/-- Parametric `densRay` over a smooth density family and smooth direction family is itself a
smooth density family near `(p₀, 0)`. -/
theorem isSmoothDensFamilyAt_densRay_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] [CompactSpace M] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {μ : P → PositiveDensity o} {V : P → SmoothForm I M ℝ k} {p₀ : P}
    (hμ : IsSmoothDensFamilyAt o μ p₀) (hV : IsSmoothFormFamilyAt o V p₀) :
    IsSmoothDensFamilyAt o (fun q : P × ℝ ↦ densRay o (μ q.1) (V q.1) q.2) (p₀, 0) := by
  rw [isSmoothDensFamilyAt_def, isSmoothFormFamilyAt_def]
  intro n
  let lam := μ p₀
  obtain ⟨Ω₁, G₁, hΩ₁, hsub₁, hG₁, heq₁⟩ :=
    isSmoothFormFamilyAt_of_lam ((isSmoothDensFamilyAt_def o μ p₀).mp hμ) lam n
  obtain ⟨Ω₂, G₂, hΩ₂, hsub₂, hG₂, heq₂⟩ := isSmoothFormFamilyAt_of_lam hV lam n
  obtain ⟨U₁, hU₁_open, hp₀₁, hU₁_sub⟩ := exists_isOpen_prod_univ_subset hΩ₁ hsub₁
  obtain ⟨U₂, hU₂_open, hp₀₂, hU₂_sub⟩ := exists_isOpen_prod_univ_subset hΩ₂ hsub₂
  let U := U₁ ∩ U₂
  have hU_open : IsOpen U := hU₁_open.inter hU₂_open
  have hp₀ : p₀ ∈ U := ⟨hp₀₁, hp₀₂⟩
  let H : (P × ℝ) × M → ℝ := fun qx ↦ G₁ (qx.1.1, qx.2) + qx.1.2 * G₂ (qx.1.1, qx.2)
  have hH_cm : ContMDiffOn (𝓘(ℝ, P × ℝ).prod I) 𝓘(ℝ, ℝ) n H ((U ×ˢ univ) ×ˢ univ) := by
    have hpr : ContMDiff (𝓘(ℝ, P × ℝ).prod I) (𝓘(ℝ, P).prod I) n
        (fun qx : (P × ℝ) × M ↦ (qx.1.1, qx.2)) :=
      (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have hr : ContMDiff (𝓘(ℝ, P × ℝ).prod I) 𝓘(ℝ, ℝ) n
        (fun qx : (P × ℝ) × M ↦ qx.1.2) :=
      contDiff_snd.contMDiff.comp contMDiff_fst
    have hG₁c : ContMDiffOn (𝓘(ℝ, P × ℝ).prod I) 𝓘(ℝ, ℝ) n
        (fun qx : (P × ℝ) × M ↦ G₁ (qx.1.1, qx.2)) ((U ×ˢ univ) ×ˢ univ) :=
      hG₁.comp hpr.contMDiffOn fun qx hqx ↦ hU₁_sub ⟨hqx.1.1.1, hqx.2⟩
    have hG₂c : ContMDiffOn (𝓘(ℝ, P × ℝ).prod I) 𝓘(ℝ, ℝ) n
        (fun qx : (P × ℝ) × M ↦ G₂ (qx.1.1, qx.2)) ((U ×ˢ univ) ×ˢ univ) :=
      hG₂.comp hpr.contMDiffOn fun qx hqx ↦ hU₂_sub ⟨hqx.1.1.2, hqx.2⟩
    exact hG₁c.add (hr.contMDiffOn.mul hG₂c)
  let Ωpos : Set ((P × ℝ) × M) := ((U ×ˢ univ) ×ˢ univ) ∩ {qx | 0 < H qx}
  have hΩpos_open : IsOpen Ωpos :=
    hH_cm.continuousOn.isOpen_inter_preimage ((hU_open.prod isOpen_univ).prod isOpen_univ)
      isOpen_Ioi
  have hΩpos_sub : ({(p₀, (0 : ℝ))} ×ˢ (univ : Set M)) ⊆ Ωpos := by
    rintro ⟨q, x⟩ ⟨hq, _⟩
    rw [mem_singleton_iff] at hq; subst hq
    refine ⟨⟨⟨hp₀, trivial⟩, trivial⟩, ?_⟩
    change 0 < G₁ (p₀, x) + 0 * G₂ (p₀, x)
    rw [zero_mul, add_zero, ← heq₁ p₀ x (hU₁_sub ⟨hp₀₁, trivial⟩)]
    simp [lam, smoothTopFormRatio_self]
  obtain ⟨W, hW_open, hW_mem, hW_sub⟩ := exists_isOpen_prod_univ_subset hΩpos_open hΩpos_sub
  refine ⟨lam, W ×ˢ univ, H, hW_open.prod isOpen_univ,
    fun ⟨q, x⟩ ⟨hq, _⟩ ↦ ⟨(mem_singleton_iff.mp hq) ▸ hW_mem, trivial⟩,
    hH_cm.mono fun qx hqx ↦ (hW_sub hqx).1, fun q x hmem ↦ ?_⟩
  have hqU : q.1 ∈ U := (hW_sub hmem).1.1.1
  have hpos_form : IsPositiveTopForm o ((μ q.1).toSmoothForm + q.2 • V q.1) := by
    rw [isPositiveTopForm_iff_smoothTopFormRatio_pos o _ lam]
    intro y
    rw [smoothTopFormRatio_add, smoothTopFormRatio_smul]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, heq₁ q.1 y (hU₁_sub ⟨hqU.1, trivial⟩),
      heq₂ q.1 y (hU₂_sub ⟨hqU.2, trivial⟩)]
    have hsub_y : ((q, y) : (P × ℝ) × M) ∈ Ωpos := hW_sub ⟨hmem.1, trivial⟩
    exact hsub_y.2
  rw [densRay_of_isPositiveTopForm o (μ q.1) (V q.1) q.2 hpos_form,
    smoothTopFormRatio_add, smoothTopFormRatio_smul]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, heq₁ q.1 x (hU₁_sub ⟨hqU.1, trivial⟩),
    heq₂ q.1 x (hU₂_sub ⟨hqU.2, trivial⟩), H]

/-- Smoothness of `probRay` as a positive-density family at `0`. -/
theorem isSmoothDensFamilyAt_probRay [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) :
    IsSmoothDensFamilyAt o (fun t ↦ (probRay o μ a ha t).toPositiveDensity) 0 := by
  rw [isSmoothDensFamilyAt_def]
  simp only [toPositiveDensity_probRay]
  exact isSmoothFormFamilyAt_densRay o μ.toPositiveDensity a

/-- Smoothness of `probPlane` as a positive-density family at `(0, 0)`. -/
theorem isSmoothDensFamilyAt_probPlane [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : ProbabilityDensity o)
    (a b : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (hb : IsProbTangent o b) :
    IsSmoothDensFamilyAt o (fun p : ℝ × ℝ ↦ (probPlane o μ a b ha hb p.1 p.2).toPositiveDensity)
      (0, 0) := by
  rw [isSmoothDensFamilyAt_def]
  simp only [toPositiveDensity_probPlane]
  exact isSmoothFormFamilyAt_densPlane o μ.toPositiveDensity a b

/-- Smoothness of the Fisher–Rao metric along smooth density and tangent-form families. -/
theorem IsSmoothDensFamilyAt.contDiffAt_fisherRaoMetric {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {μ : P → PositiveDensity o} {A B : P → SmoothForm I M ℝ k} {p₀ : P}
    (hμ : IsSmoothDensFamilyAt o μ p₀)
    (hA : IsSmoothFormFamilyAt o A p₀) (hB : IsSmoothFormFamilyAt o B p₀) :
    ContDiffAt ℝ ∞ (fun p ↦ fisherRaoMetric o (μ p) (A p) (B p)) p₀ := by
  have heq : (fun p ↦ fisherRaoMetric o (μ p) (A p) (B p)) =
      fun p ↦ integralTopForm o
        (SmoothForm.funSMulₗ (smoothTopFormRatio o (A p) (μ p)) (B p)).1 := by
    ext p
    rw [fisherRaoMetric_def]
    congr 1; ext x v
    rw [funSMulₗ_apply, funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, mul_assoc]
    have hbv : smoothTopFormRatio o (B p) (μ p) x * (μ p).toSmoothForm.1 x v = (B p).1 x v := by
      have ha := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o (B p) (μ p) x) v
      simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using ha
    rw [hbv]
  rw [heq]
  exact (hA.funSMulₗ_ratio_mul hB hμ).contDiffAt_integralTopForm

/-- Smoothness of the $\alpha$-Fisher–Rao metric along smooth density and form families. -/
theorem IsSmoothDensFamilyAt.contDiffAt_alphaFisherRaoMetric {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (α : ℝ) (lam : PositiveDensity o)
    {μ : P → PositiveDensity o} {A B : P → SmoothForm I M ℝ k} {p₀ : P}
    (hμ : IsSmoothDensFamilyAt o μ p₀)
    (hA : IsSmoothFormFamilyAt o A p₀) (hB : IsSmoothFormFamilyAt o B p₀) :
    ContDiffAt ℝ ∞ (fun p ↦ alphaFisherRaoMetric o α lam (μ p) (A p) (B p)) p₀ := by
  have h1 : IsSmoothFormFamilyAt o
      (fun p ↦ SmoothForm.funSMulₗ (smoothTopFormRatio o (A p) lam) (B p)) p₀ :=
    hA.funSMulₗ_ratio_mul hB ((isSmoothDensFamilyAt_def o _ p₀).mpr
      (isSmoothFormFamilyAt_const o lam lam.toSmoothForm p₀))
  have h2 := hμ.funSMulₗ_rpow_ratio h1 lam (-α - 1)
  have heq : (fun p ↦ alphaFisherRaoMetric o α lam (μ p) (A p) (B p)) =
      fun p ↦ integralTopForm o (SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o (μ p).toSmoothForm lam)
          (fun x ↦ smoothTopFormRatio_pos o (μ p) lam x) (-α - 1))
        (SmoothForm.funSMulₗ (smoothTopFormRatio o (A p) lam) (B p))).1 := by
    ext p
    rw [alphaFisherRaoMetric_def]
    congr 1; ext x v
    simp only [funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply, mul_assoc]
    have hbv : smoothTopFormRatio o (B p) lam x * lam.toSmoothForm.1 x v = (B p).1 x v := by
      have ha := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o (B p) lam x) v
      simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using ha
    rw [hbv]
  rw [heq]
  exact h2.contDiffAt_integralTopForm

/-- Directional derivatives of a smooth density vector field along smooth density and direction
families form a smooth family of top forms. -/
theorem IsSmoothDensVecField.isSmoothFormFamilyAt_densDirDeriv
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NeZero k] [CompactSpace M] {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {C : PositiveDensity o → SmoothForm I M ℝ k} (hC : IsSmoothDensVecField o C)
    {μ : P → PositiveDensity o} {V : P → SmoothForm I M ℝ k} {p₀ : P}
    (hμ : IsSmoothDensFamilyAt o μ p₀) (hV : IsSmoothFormFamilyAt o V p₀) :
    IsSmoothFormFamilyAt o (fun p ↦ densDirDeriv o C (μ p) (V p)) p₀ := by
  have hΨ := isSmoothDensFamilyAt_densRay_family hμ hV
  have hCΨ := hC.smooth_comp (fun q : P × ℝ ↦ densRay o (μ q.1) (V q.1) q.2) (p₀, 0) hΨ
  rw [isSmoothFormFamilyAt_def]
  intro n
  obtain ⟨lam, Ω, G, hΩ, hsub, hG, heq⟩ := (isSmoothFormFamilyAt_def o _ (p₀, 0)).mp hCΨ (n + 1)
  let emb : P × M → (P × ℝ) × M := fun qx ↦ ((qx.1, 0), qx.2)
  have hemb_cont : Continuous emb :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  let Ω₀ : Set (P × M) := emb ⁻¹' Ω
  have hΩ₀_open : IsOpen Ω₀ := hΩ.preimage hemb_cont
  have hΩ₀_sub : ({p₀} ×ˢ (univ : Set M)) ⊆ Ω₀ := fun ⟨p, x⟩ ⟨hp, _⟩ ↦
    hsub ⟨mem_singleton_iff.mpr (congrArg (fun z ↦ (z, (0 : ℝ))) (mem_singleton_iff.mp hp)),
      trivial⟩
  let G' : P × M → ℝ := fun qx ↦ deriv (fun r ↦ G ((qx.1, r), qx.2)) 0
  have hG'_cm : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) n G' Ω₀ := by
    intro qx₀ hqx₀
    have hf : ContMDiffAt ((𝓘(ℝ, P).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (n + 1 : ℕ)
        (Function.uncurry (fun qx : P × M ↦ fun r : ℝ ↦ G ((qx.1, r), qx.2)))
        (qx₀, 0) := by
      have hp1 : ContMDiff ((𝓘(ℝ, P).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, P × ℝ) (n + 1 : ℕ)
          (fun z : (P × M) × ℝ ↦ (z.1.1, (0 : ℝ))) :=
        ((contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun p : P ↦ (p, (0 : ℝ))).contMDiff
          |>.of_le (by simp)).comp (contMDiff_fst.comp contMDiff_fst)
      have hp2 : ContMDiff ((𝓘(ℝ, P).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, P × ℝ) (n + 1 : ℕ)
          (fun z : (P × M) × ℝ ↦ ((0 : P), z.2)) :=
        ((contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun r : ℝ ↦ ((0 : P), r)).contMDiff
          |>.of_le (by simp)).comp contMDiff_snd
      have hpair : ContMDiff ((𝓘(ℝ, P).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, P × ℝ) (n + 1 : ℕ)
          (fun z : (P × M) × ℝ ↦ (z.1.1, z.2)) := by
        have heq_p : ((fun z : (P × M) × ℝ ↦ (z.1.1, (0 : ℝ))) +
            fun z ↦ ((0 : P), z.2)) = fun z ↦ (z.1.1, z.2) := by
          ext z <;> simp
        exact heq_p ▸ hp1.add hp2
      have hswap : ContMDiff ((𝓘(ℝ, P).prod I).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, P × ℝ).prod I) (n + 1 : ℕ)
          (fun z : (P × M) × ℝ ↦ ((z.1.1, z.2), z.1.2)) :=
        hpair.prodMk (contMDiff_snd.comp contMDiff_fst)
      have hm : ContMDiffAt (𝓘(ℝ, P × ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1 : ℕ) G (emb qx₀) :=
        hG.contMDiffAt (hΩ.mem_nhds hqx₀)
      exact hm.comp (qx₀, (0 : ℝ)) hswap.contMDiffAt
    exact (contMDiffAt_deriv_slice hf contMDiffAt_const).contMDiffWithinAt
  refine ⟨lam, Ω₀, G', hΩ₀_open, hΩ₀_sub, hG'_cm, fun p x hmem ↦ ?_⟩
  have hdC := (hasDensDirDerivAt_iff_smoothTopFormRatio o lam C (μ p) (V p)
    (densDirDeriv o C (μ p) (V p))).mp (hC.hasDensDirDerivAt (μ p) (V p)) x
  have hev : (fun r ↦ G ((p, r), x)) =ᶠ[𝓝 0]
      fun r ↦ smoothTopFormRatio o (C (densRay o (μ p) (V p) r)) lam x := by
    have hnhds : ∀ᶠ r : ℝ in 𝓝 0, ((p, r), x) ∈ Ω :=
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousAt.eventually
        (hΩ.mem_nhds hmem)
    exact hnhds.mono fun r hr ↦ (heq (p, r) x hr).symm
  exact (hdC.congr_of_eventuallyEq hev).deriv.symm

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation derivative extracted from `HasSmoothFormDerivAt`. -/
theorem hasSmoothFormDerivAt_eval_deriv
    {γ : ℝ → SmoothForm I M ℝ k} {w : SmoothForm I M ℝ k} {t₀ : ℝ}
    (h : HasSmoothFormDerivAt γ w t₀) (x : M) (v : Fin k → TangentSpace I x) :
    HasDerivAt (fun t ↦ (γ t).1 x v) (w.1 x v) t₀ :=
  h x v

/-- Recovering `HasDensDirDerivAt` from `HasSmoothFormDerivAt` along `densRay`. -/
theorem hasDensDirDerivAt_of_hasSmoothFormDerivAt
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : PositiveDensity o → SmoothForm I M ℝ k} {μ : PositiveDensity o}
    {a w : SmoothForm I M ℝ k}
    (h : HasSmoothFormDerivAt (fun t ↦ b (densRay o μ a t)) w 0) :
    HasDensDirDerivAt o b μ a w := by
  rw [hasDensDirDerivAt_def]
  exact fun x v ↦ hasSmoothFormDerivAt_eval_deriv h x v

omit [FiniteDimensional ℝ E] in
/-- Congruence of `HasSmoothFormDerivAt` under local equality near `t₀`. -/
theorem HasSmoothFormDerivAt.congr_of_eventuallyEq
    {γ₁ γ₂ : ℝ → SmoothForm I M ℝ k} {w : SmoothForm I M ℝ k} {t₀ : ℝ}
    (h : HasSmoothFormDerivAt γ₁ w t₀) (heq : γ₁ =ᶠ[𝓝 t₀] γ₂) :
    HasSmoothFormDerivAt γ₂ w t₀ :=
  fun x v ↦ (h x v).congr_of_eventuallyEq (heq.symm.mono fun _ ht ↦ congrArg (fun γ ↦ γ.1 x v) ht)

omit [FiniteDimensional ℝ E] in
/-- Product rule for `HasSmoothFormDerivAt` under a differentiable scalar curve. -/
theorem HasSmoothFormDerivAt.smul_scalar
    {f : ℝ → ℝ} {f' : ℝ} {γ : ℝ → SmoothForm I M ℝ k} {γ' : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hγ : HasSmoothFormDerivAt γ γ' t₀) :
    HasSmoothFormDerivAt (fun t ↦ f t • γ t) (f' • γ t₀ + f t₀ • γ') t₀ :=
  hγ.smul_fn hf

/-- Differentiation under the integral sign for a one-parameter smooth family with known smooth
time derivative. -/
theorem hasDerivAt_integralTopForm_of_hasSmoothFormDerivAt [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {F : ℝ → SmoothForm I M ℝ k} {w : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hF : IsSmoothFormFamilyAt o F t₀) (hw : HasSmoothFormDerivAt F w t₀) :
    HasDerivAt (fun t ↦ integralTopForm o (F t).1) (integralTopForm o w.1) t₀ := by
  obtain ⟨lam, _⟩ := (isSmoothFormFamilyAt_def o F t₀).mp hF 0
  obtain ⟨w', hw', hderiv⟩ := hF.exists_hasSmoothFormDerivAt lam
  rwa [hw.unique hw']

/-- Time derivative of `t ↦ (A t / μ t) • B t` along differentiable density and form curves. -/
theorem hasSmoothFormDerivAt_funSMulₗ_ratio [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {μ : ℝ → PositiveDensity o} {A B : ℝ → SmoothForm I M ℝ k}
    {μ' A' B' : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hμ : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) μ' t₀)
    (hA : HasSmoothFormDerivAt A A' t₀) (hB : HasSmoothFormDerivAt B B' t₀) :
    HasSmoothFormDerivAt
      (fun t ↦ SmoothForm.funSMulₗ (smoothTopFormRatio o (A t) (μ t)) (B t))
      (SmoothForm.funSMulₗ (smoothTopFormRatio o A' (μ t₀)) (B t₀) +
        SmoothForm.funSMulₗ (smoothTopFormRatio o (A t₀) (μ t₀)) B' -
        SmoothForm.funSMulₗ
          (smoothTopFormRatio o (A t₀) (μ t₀) * smoothTopFormRatio o (B t₀) (μ t₀)) μ')
      t₀ := by
  let μ₀ := μ t₀
  rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀] at hμ hA hB ⊢
  intro x
  have h_eq (t : ℝ) :
      smoothTopFormRatio o (SmoothForm.funSMulₗ (smoothTopFormRatio o (A t) (μ t)) (B t)) μ₀ x =
        (smoothTopFormRatio o (A t) μ₀ x / smoothTopFormRatio o (μ t).toSmoothForm μ₀ x) *
          smoothTopFormRatio o (B t) μ₀ x := by
    rw [smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul, Pi.mul_apply,
      smoothTopFormRatio_eq_div o (A t) (μ t) μ₀ x]
  simp_rw [h_eq]
  have hm₀ : smoothTopFormRatio o (μ t₀).toSmoothForm μ₀ x = 1 := by
    simp [μ₀, smoothTopFormRatio_self]
  have hd := ((hA x).div (hμ x) (by simp [hm₀])).mul (hB x)
  refine hd.congr_deriv ?_
  rw [smoothTopFormRatio_sub, smoothTopFormRatio_add,
    smoothTopFormRatio_funSMulₗ_left, smoothTopFormRatio_funSMulₗ_left,
    smoothTopFormRatio_funSMulₗ_left]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, hm₀, div_one]
  dsimp only [μ₀]
  ring

/-- Time derivative of the Fisher–Rao metric along smooth density and form curves. -/
theorem hasDerivAt_fisherRaoMetric [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {μ : ℝ → PositiveDensity o} {A B : ℝ → SmoothForm I M ℝ k}
    {μ' A' B' : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hμ_fam : IsSmoothDensFamilyAt o μ t₀)
    (hA_fam : IsSmoothFormFamilyAt o A t₀) (hB_fam : IsSmoothFormFamilyAt o B t₀)
    (hμ : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) μ' t₀)
    (hA : HasSmoothFormDerivAt A A' t₀) (hB : HasSmoothFormDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ fisherRaoMetric o (μ t) (A t) (B t))
      (fisherRaoMetric o (μ t₀) A' (B t₀) + fisherRaoMetric o (μ t₀) (A t₀) B' -
        integralTopForm o (SmoothForm.funSMulₗ
          (smoothTopFormRatio o (A t₀) (μ t₀) * smoothTopFormRatio o (B t₀) (μ t₀)) μ').1)
      t₀ := by
  have heq : (fun t ↦ fisherRaoMetric o (μ t) (A t) (B t)) =
      fun t ↦ integralTopForm o
        (SmoothForm.funSMulₗ (smoothTopFormRatio o (A t) (μ t)) (B t)).1 := by
    ext t
    rw [fisherRaoMetric_def]
    congr 1; ext x v
    rw [funSMulₗ_apply, funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, mul_assoc]
    have hbv : smoothTopFormRatio o (B t) (μ t) x * (μ t).toSmoothForm.1 x v = (B t).1 x v := by
      have ha := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o (B t) (μ t) x) v
      simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using ha
    rw [hbv]
  rw [heq]
  have hd := hasDerivAt_integralTopForm_of_hasSmoothFormDerivAt
    (hA_fam.funSMulₗ_ratio_mul hB_fam hμ_fam) (hasSmoothFormDerivAt_funSMulₗ_ratio o hμ hA hB)
  refine hd.congr_deriv ?_
  have hs (X Y : SmoothForm I M ℝ k) :
      integralTopForm o (SmoothForm.funSMulₗ (smoothTopFormRatio o X (μ t₀)) Y).1 =
        fisherRaoMetric o (μ t₀) X Y := by
    rw [fisherRaoMetric_def]
    congr 1; ext x v
    rw [funSMulₗ_apply, funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, mul_assoc]
    have hyv : smoothTopFormRatio o Y (μ t₀) x * (μ t₀).toSmoothForm.1 x v = Y.1 x v := by
      have ha := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o Y (μ t₀) x) v
      simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using ha
    rw [hyv]
  let h1 := SmoothForm.funSMulₗ (smoothTopFormRatio o A' (μ t₀)) (B t₀)
  let h2 := SmoothForm.funSMulₗ (smoothTopFormRatio o (A t₀) (μ t₀)) B'
  let h3 := SmoothForm.funSMulₗ
    (smoothTopFormRatio o (A t₀) (μ t₀) * smoothTopFormRatio o (B t₀) (μ t₀)) μ'
  change integralTopForm o (h1 + h2 - h3).1 = _
  rw [sub_eq_add_neg, ← neg_one_smul ℝ h3, SmoothForm.add_toRoughForm,
    integralTopForm_add_of_compactSpace o ((h1 + h2).isSmoothForm.of_le (by simp))
      (((-1 : ℝ) • h3).isSmoothForm.of_le (by simp)),
    SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm,
    integralTopForm_add_of_compactSpace o (h1.isSmoothForm.of_le (by simp))
      (h2.isSmoothForm.of_le (by simp)),
    integralTopForm_smul, hs A' (B t₀), hs (A t₀) B']
  ring

/-- Time derivative of `t ↦ (μ t / lam)^r • A t`. -/
theorem hasSmoothFormDerivAt_rpow_ratio [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o) (r : ℝ)
    {μ : ℝ → PositiveDensity o} {A : ℝ → SmoothForm I M ℝ k}
    {μ' A' : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hμ : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) μ' t₀)
    (hA : HasSmoothFormDerivAt A A' t₀) :
    HasSmoothFormDerivAt
      (fun t ↦ SmoothForm.funSMulₗ (smoothRpow (smoothTopFormRatio o (μ t).toSmoothForm lam)
        (fun x ↦ smoothTopFormRatio_pos o (μ t) lam x) r) (A t))
      (SmoothForm.funSMulₗ (smoothRpow (smoothTopFormRatio o (μ t₀).toSmoothForm lam)
        (fun x ↦ smoothTopFormRatio_pos o (μ t₀) lam x) r)
        (r • SmoothForm.funSMulₗ (smoothTopFormRatio o μ' (μ t₀)) (A t₀) + A'))
      t₀ := by
  rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam] at hμ hA ⊢
  intro x
  have h_eq (t : ℝ) :
      smoothTopFormRatio o (SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o (μ t).toSmoothForm lam)
          (fun y ↦ smoothTopFormRatio_pos o (μ t) lam y) r) (A t)) lam x =
        smoothTopFormRatio o (μ t).toSmoothForm lam x ^ r * smoothTopFormRatio o (A t) lam x := by
    rw [smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply]
  simp_rw [h_eq]
  have hpos := smoothTopFormRatio_pos o (μ t₀) lam x
  have hd := ((hμ x).rpow_const (p := r) (Or.inl hpos.ne')).mul (hA x)
  refine hd.congr_deriv ?_
  rw [smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply,
    smoothTopFormRatio_add, smoothTopFormRatio_smul, smoothTopFormRatio_funSMulₗ_left]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul,
    Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  have hmul : smoothTopFormRatio o μ' (μ t₀) x * smoothTopFormRatio o (μ t₀).toSmoothForm lam x =
      smoothTopFormRatio o μ' lam x := by
    have hr := congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x) (smoothTopFormRatio_mul_ratio o μ' (μ t₀) lam)
    simpa only [ContMDiffMap.coe_mul, Pi.mul_apply] using hr
  rw [Real.rpow_sub_one hpos.ne']
  have hmul' : smoothTopFormRatio o μ' lam x / smoothTopFormRatio o (μ t₀).toSmoothForm lam x =
      smoothTopFormRatio o μ' (μ t₀) x := by
    rw [← hmul, mul_div_cancel_right₀ _ hpos.ne']
  calc (smoothTopFormRatio o μ' lam x * r *
        (smoothTopFormRatio o (μ t₀).toSmoothForm lam x ^ r /
          smoothTopFormRatio o (μ t₀).toSmoothForm lam x)) *
          smoothTopFormRatio o (A t₀) lam x +
        smoothTopFormRatio o (μ t₀).toSmoothForm lam x ^ r * smoothTopFormRatio o A' lam x
      = smoothTopFormRatio o (μ t₀).toSmoothForm lam x ^ r *
          (r * ((smoothTopFormRatio o μ' lam x / smoothTopFormRatio o (μ t₀).toSmoothForm lam x) *
            smoothTopFormRatio o (A t₀) lam x) + smoothTopFormRatio o A' lam x) := by ring
    _ = _ := by rw [hmul']

/-- Time derivative of a normalized positive-density curve. -/
theorem hasSmoothFormDerivAt_normalize [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {μ : ℝ → PositiveDensity o} {μ' : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hμ_fam : IsSmoothDensFamilyAt o μ t₀)
    (hμ : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) μ' t₀) :
    HasSmoothFormDerivAt (fun t ↦ (μ t).normalize.toPositiveDensity.toSmoothForm)
      ((integralTopForm o (μ t₀).toSmoothForm.1)⁻¹ • μ' -
        ((integralTopForm o μ'.1) / (integralTopForm o (μ t₀).toSmoothForm.1) ^ 2) •
          (μ t₀).toSmoothForm) t₀ := by
  have hint_pos : integralTopForm o (μ t₀).toSmoothForm.1 ≠ 0 :=
    (integralTopForm_positiveDensity_pos o (μ t₀)).ne'
  have hint_d : HasDerivAt (fun t ↦ integralTopForm o (μ t).toSmoothForm.1)
      (integralTopForm o μ'.1) t₀ :=
    hasDerivAt_integralTopForm_of_hasSmoothFormDerivAt
      ((isSmoothDensFamilyAt_def o μ t₀).mp hμ_fam) hμ
  have hinv : HasDerivAt (fun t ↦ (integralTopForm o (μ t).toSmoothForm.1)⁻¹)
      (-(integralTopForm o μ'.1) / (integralTopForm o (μ t₀).toSmoothForm.1) ^ 2) t₀ :=
    hint_d.inv hint_pos
  have heq : (fun t ↦ (μ t).normalize.toPositiveDensity.toSmoothForm) =
      fun t ↦ (integralTopForm o (μ t).toSmoothForm.1)⁻¹ • (μ t).toSmoothForm := by
    ext t x v
    change (μ t).normalize.toSmoothForm.1 x v = _
    rw [PositiveDensity.toSmoothForm_normalize]
  rw [heq]
  have hs := hμ.smul_scalar hinv
  have halg : (-(integralTopForm o μ'.1) / (integralTopForm o (μ t₀).toSmoothForm.1) ^ 2) •
        (μ t₀).toSmoothForm +
        (integralTopForm o (μ t₀).toSmoothForm.1)⁻¹ • μ' =
      (integralTopForm o (μ t₀).toSmoothForm.1)⁻¹ • μ' -
        ((integralTopForm o μ'.1) / (integralTopForm o (μ t₀).toSmoothForm.1) ^ 2) •
          (μ t₀).toSmoothForm := by
    rw [sub_eq_add_neg, add_comm, neg_div, neg_smul]
  rwa [halg] at hs

end SmoothCalculusBase

end Papers.arxiv_2508_00371
