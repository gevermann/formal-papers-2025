module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Papers.arxiv_2511_23257.QuadraticForm
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# Even Symmetry, Spectral Gap Lower Bound, and Trigonometric Approximation (Section 6)

Formalizes the first two steps of the proof of Theorem 6.1 (Section 6, lines 1365–1392)
of Alain Connes and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the
Spectral Action* (`arXiv:2511.23257v1`, `Araki-final-oct25.tex`).

## Main declarations

- **Even symmetry and eigenspaces**: `evenReflectFun`, `evenReflectLp`, `IsEvenOnInterval`,
  `evenReflectLp_basisULp`, `quadFormMatrix_neg_neg`, `quadFormTrig_evenReflect`,
  `eigenspaceLinearPMap`.
- **Spectral gap and trigonometric approximation**: `lower_bound_of_spectrum_ge`,
  `orthogonal_energy_ge`, `evenReflectLp_comm_of_quadForm`, `exists_even_trig_approx`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate Distributions ENNReal InnerProductSpace Real

namespace Papers.arxiv_2511_23257

/-! ### Part 1: Even Reflection Symmetry on `L²([0, L])` and Unbounded Eigenspaces -/

section EvenSymmetry

/-- Pointwise reflection `x ↦ f (L - x)` of a function on `[0, L]`. -/
@[expose] def evenReflectFun (L : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := f (L - x)

theorem evenReflectFun_def (L : ℝ) (f : ℝ → ℂ) :
    evenReflectFun L f = fun x ↦ f (L - x) := rfl

@[simp, grind =]
theorem evenReflectFun_apply (L : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    evenReflectFun L f x = f (L - x) := rfl

theorem measurePreserving_evenReflect (L : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ L - x)
      ((volume : Measure ℝ).restrict (Set.Icc 0 L))
      ((volume : Measure ℝ).restrict (Set.Icc 0 L)) := by
  have hpre : (fun x : ℝ ↦ L - x) ⁻¹' Set.Icc 0 L = Set.Icc 0 L := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := ((volume : Measure ℝ).measurePreserving_sub_left L).restrict_preimage_emb
    (MeasurableEquiv.subLeft L).measurableEmbedding (Set.Icc 0 L)
  rwa [hpre] at hmp

/-- Unitary reflection involution `ξ ↦ (x ↦ ξ(L - x))` on `L²([0, L]; ℂ)`. -/
@[expose] def evenReflectLp (L : ℝ) :
    Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ L - x)
    (measurePreserving_evenReflect L)).toContinuousLinearMap

theorem evenReflectLp_def (L : ℝ) :
    evenReflectLp L =
      (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ L - x)
        (measurePreserving_evenReflect L)).toContinuousLinearMap := rfl

theorem evenReflectLp_ae_eq (L : ℝ) (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    (evenReflectLp L ξ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 L)] fun x ↦ ξ (L - x) := by
  simpa [evenReflectLp_def, Function.comp_def] using
    Lp.coeFn_compMeasurePreserving ξ (measurePreserving_evenReflect L)

@[simp]
theorem evenReflectLp_evenReflectLp (L : ℝ)
    (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    evenReflectLp L (evenReflectLp L ξ) = ξ := by
  refine Lp.ext ?_
  have h1 := evenReflectLp_ae_eq L (evenReflectLp L ξ)
  have h2 := (measurePreserving_evenReflect L).quasiMeasurePreserving.ae_eq_comp
    (evenReflectLp_ae_eq L ξ)
  filter_upwards [h1, h2] with x hx1 hx2
  have hx2' : (evenReflectLp L ξ : ℝ → ℂ) (L - x) = ξ (L - (L - x)) := hx2
  rw [hx1, hx2', sub_sub_cancel]

@[simp]
theorem norm_evenReflectLp (L : ℝ) (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    ‖evenReflectLp L ξ‖ = ‖ξ‖ := by
  simp [evenReflectLp_def]

@[simp]
theorem inner_evenReflectLp_map (L : ℝ)
    (ξ η : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    ⟪evenReflectLp L ξ, evenReflectLp L η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  simp [evenReflectLp_def]

theorem inner_evenReflectLp_left (L : ℝ)
    (ξ η : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    ⟪evenReflectLp L ξ, η⟫_ℂ = ⟪ξ, evenReflectLp L η⟫_ℂ := by
  conv_lhs => rw [← evenReflectLp_evenReflectLp L η, inner_evenReflectLp_map]

@[simp]
theorem evenReflectLp_basisULp {L : ℝ} (hL : 0 < L) (n : ℤ) :
    evenReflectLp L (basisULp L n) = basisULp L (-n) := by
  refine Lp.ext ?_
  have h2 := (measurePreserving_evenReflect L).quasiMeasurePreserving.ae_eq_comp
    (coeFn_basisULp L n)
  filter_upwards [evenReflectLp_ae_eq L (basisULp L n), h2, coeFn_basisULp L (-n),
    ae_restrict_mem measurableSet_Icc] with x hx1 hx2 hx3 hxm
  have hx2' : (basisULp L n : ℝ → ℂ) (L - x) = basisU L n (L - x) := hx2
  have hx_refl : L - x ∈ Set.Icc 0 L := ⟨by linarith [hxm.2], by linarith [hxm.1]⟩
  rw [hx1, hx2', hx3, basisU_eq_sqrt_of_mem hL n hx_refl, basisU_eq_sqrt_of_mem hL (-n) hxm]
  congr 1
  have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hexp : 2 * Real.pi * Complex.I * (n : ℂ) * ((L - x : ℝ) : ℂ) / (L : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / (L : ℂ) := by
    push_cast; field_simp; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- An element `ξ ∈ L²([0, L]; ℂ)` is even on `[0, L]` if it is invariant under `x ↦ L - x`. -/
@[expose] def IsEvenOnInterval (L : ℝ) (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) : Prop :=
  evenReflectLp L ξ = ξ

theorem isEvenOnInterval_def (L : ℝ) (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    IsEvenOnInterval L ξ = (evenReflectLp L ξ = ξ) := rfl

@[simp, grind =]
theorem isEvenOnInterval_iff (L : ℝ) (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    IsEvenOnInterval L ξ ↔ evenReflectLp L ξ = ξ := Iff.rfl

theorem isEvenOnInterval_iff_ae (L : ℝ) (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    IsEvenOnInterval L ξ ↔
      (fun x ↦ ξ (L - x)) =ᵐ[volume.restrict (Set.Icc 0 L)] (ξ : ℝ → ℂ) := by
  rw [isEvenOnInterval_iff, Lp.ext_iff]
  exact ⟨fun h ↦ (evenReflectLp_ae_eq L ξ).symm.trans h,
    fun h ↦ (evenReflectLp_ae_eq L ξ).trans h⟩

theorem isClosed_isEvenOnInterval (L : ℝ) :
    _root_.IsClosed {ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) | IsEvenOnInterval L ξ} := by
  have hset : {ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) | IsEvenOnInterval L ξ} =
      {ξ | evenReflectLp L ξ = id ξ} := rfl
  rw [hset]
  exact isClosed_eq (evenReflectLp L).continuous continuous_id

theorem kernelMN_neg_neg (L : ℝ) (m n : ℤ) (y : ℝ) :
    kernelMN L (-m) (-n) y = kernelMN L m n y := by
  by_cases hmn : m = n
  · subst hmn
    rw [kernelMN_self, kernelMN_self, Int.cast_neg,
      show 2 * Real.pi * -(m : ℝ) * y / L = -(2 * Real.pi * m * y / L) by ring, Real.cos_neg]
  · have hmn' : -m ≠ -n := fun h ↦ hmn (neg_inj.mp h)
    rw [kernelMN_of_ne L hmn', kernelMN_of_ne L hmn]
    have hneg : ∀ k : ℤ, Real.sin (2 * Real.pi * ((-k : ℤ) : ℝ) * y / L) =
        -Real.sin (2 * Real.pi * k * y / L) := fun k ↦ by
      rw [show 2 * Real.pi * ((-k : ℤ) : ℝ) * y / L = -(2 * Real.pi * k * y / L) by
        push_cast; ring, Real.sin_neg]
    rw [hneg m, hneg n, Int.cast_neg, Int.cast_neg]
    have hnm : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (mod_cast Ne.symm hmn)
    have hnm' : -(n : ℝ) - -(m : ℝ) ≠ 0 := fun h ↦ hnm (by linarith)
    field_simp [Real.pi_ne_zero, hnm, hnm']; ring

theorem quadFormMatrix_neg_neg (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (m n : ℤ) :
    quadFormMatrix T L (-m) (-n) = quadFormMatrix T L m n := by
  simp only [quadFormMatrix_def]; congr 1; exact funext (kernelMN_neg_neg L m n)

theorem evenReflectLp_mem_trigSubmodule {L : ℝ} (hL : 0 < L)
    {u : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))} (hu : u ∈ trigSubmodule L) :
    evenReflectLp L u ∈ trigSubmodule L := by
  change u ∈ Submodule.span ℂ (Set.range (basisULp L)) at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩
    rw [evenReflectLp_basisULp hL n]
    exact Submodule.subset_span ⟨-n, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- Expansion of a trigonometric polynomial `f ∈ trigSubmodule L` in `basisULp L`. -/
theorem coe_trigSubmodule_eq_sum {L : ℝ} (hL : 0 < L) (f : trigSubmodule L) :
    (f : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) =
      ∑ k ∈ ((trigBasis hL).repr f).support, (trigBasis hL).repr f k • basisULp L k := by
  have hlin := congrArg (Subtype.val : trigSubmodule L → Lp ℂ 2 _)
    ((trigBasis hL).linearCombination_repr f)
  have hsp (k : ℤ) : ((trigBasis hL k : trigSubmodule L) : Lp ℂ 2 _) = basisULp L k := by
    change ((Module.Basis.span (orthonormal_basisULp hL).linearIndependent k :
      trigSubmodule L) : Lp ℂ 2 _) = basisULp L k
    rw [Module.Basis.span_apply]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hlin
  simp_rw [SetLike.val_smul, hsp] at hlin
  exact hlin.symm

/-- The `m`-th coordinate of `f ∈ trigSubmodule L` in `trigBasis hL` equals
`⟪basisULp L m, f⟫_ℂ`. -/
theorem repr_trigBasis_eq_inner {L : ℝ} (hL : 0 < L) (f : trigSubmodule L) (m : ℤ) :
    (trigBasis hL).repr f m =
      ⟪basisULp L m, (f : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))⟫_ℂ := by
  conv_rhs => rw [coe_trigSubmodule_eq_sum hL f]
  rw [inner_sum]; simp_rw [inner_smul_right]
  have hite : ∀ k ∈ ((trigBasis hL).repr f).support,
      (trigBasis hL).repr f k * ⟪basisULp L m, basisULp L k⟫_ℂ =
        if k = m then (trigBasis hL).repr f m else 0 := fun k _ ↦ by
    have horth := orthonormal_iff_ite.mp (orthonormal_basisULp hL) m k
    by_cases hkm : k = m
    · subst hkm; rw [ite_eq_left rfl] at horth; rw [horth, mul_one, ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm hkm)] at horth; rw [horth, mul_zero, ite_eq_right hkm]
  rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · exact Finsupp.notMem_support_iff.mp hm

/-- Finite-sum expansion of `quadFormTrig T hL f g` in the basis `trigBasis hL`. -/
theorem quadFormTrig_eq_sum (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (f g : trigSubmodule L) :
    quadFormTrig T hL f g =
      ((trigBasis hL).repr f).sum fun m a ↦
        ((trigBasis hL).repr g).sum fun n c ↦ star a * c * (quadFormMatrix T L m n : ℂ) := by
  conv_lhs =>
    rw [← (trigBasis hL).linearCombination_repr f, ← (trigBasis hL).linearCombination_repr g]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [map_sum (quadFormTrig T hL), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, quadFormTrig_basis]
  simp only [smul_eq_mul, starRingEnd_apply]
  ring

theorem quadFormTrig_evenReflect (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (u v : trigSubmodule L) :
    quadFormTrig T hL
        ⟨evenReflectLp L (u : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))),
          evenReflectLp_mem_trigSubmodule hL u.2⟩
        ⟨evenReflectLp L (v : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))),
          evenReflectLp_mem_trigSubmodule hL v.2⟩ =
      quadFormTrig T hL u v := by
  let reflectSub (w : trigSubmodule L) : trigSubmodule L :=
    ⟨evenReflectLp L (w : Lp ℂ 2 _), evenReflectLp_mem_trigSubmodule hL w.2⟩
  have hrepr (w : trigSubmodule L) :
      (trigBasis hL).repr (reflectSub w) =
        ((trigBasis hL).repr w).embDomain (Equiv.neg ℤ).toEmbedding := by
    ext m
    rw [repr_trigBasis_eq_inner hL (reflectSub w) m,
      show (reflectSub w : Lp ℂ 2 _) = evenReflectLp L (w : Lp ℂ 2 _) by rfl,
      ← inner_evenReflectLp_left, evenReflectLp_basisULp hL m,
      ← repr_trigBasis_eq_inner hL w (-m)]
    symm
    simpa [Equiv.neg_apply] using
      Finsupp.embDomain_apply_self (Equiv.neg ℤ).toEmbedding ((trigBasis hL).repr w) (-m)
  change quadFormTrig T hL (reflectSub u) (reflectSub v) = quadFormTrig T hL u v
  rw [quadFormTrig_eq_sum, quadFormTrig_eq_sum, hrepr u, hrepr v, Finsupp.sum_embDomain]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [Finsupp.sum_embDomain]
  exact Finsupp.sum_congr fun n _ ↦ by simp [quadFormMatrix_neg_neg]

/-- Eigenspace `ker (μ I - A)` of an unbounded partial linear map `A : H →ₗ.[ℂ] H` as a
submodule of `H`. -/
@[expose] def eigenspaceLinearPMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (μ : ℂ) : Submodule ℂ H :=
  Submodule.map A.domain.subtype (LinearMap.ker (μ • A.domain.subtype - A.toFun))

theorem eigenspaceLinearPMap_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (μ : ℂ) :
    eigenspaceLinearPMap A μ =
      Submodule.map A.domain.subtype (LinearMap.ker (μ • A.domain.subtype - A.toFun)) := rfl

@[simp, grind =]
theorem mem_eigenspaceLinearPMap_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (μ : ℂ) (ξ : H) :
    ξ ∈ eigenspaceLinearPMap A μ ↔ ∃ hξ : ξ ∈ A.domain, A ⟨ξ, hξ⟩ = μ • ξ := by
  simp only [eigenspaceLinearPMap_def, Submodule.mem_map, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype, LinearPMap.toFun_eq_coe,
    sub_eq_zero]
  exact ⟨fun ⟨⟨_, hx⟩, h, rfl⟩ ↦ ⟨hx, h.symm⟩, fun ⟨hξ, h⟩ ↦ ⟨⟨ξ, hξ⟩, h.symm, rfl⟩⟩

end EvenSymmetry

/-! ### Part 2: Spectral Complement Lower Bound and Even Trigonometric Approximation -/

section SpectralAndApprox

private lemma integrable_id_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsq : Integrable (fun t : ℝ ↦ t ^ 2) μ) : Integrable (fun t : ℝ ↦ t) μ :=
  ((integrable_const (1 : ℝ)).add hsq).mono' (by fun_prop)
    (Eventually.of_forall fun t ↦ by
      rw [Pi.add_apply, Real.norm_eq_abs]; nlinarith [abs_nonneg t, sq_abs t])

private lemma inner_self_re_eq_integral_diag {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (α : A.domain) :
    (⟪(α : H), A α⟫_ℂ).re = ∫ t : ℝ, t ∂((A.realSpectralPVM hA).diag (α : H)) := by
  set P := A.realSpectralPVM hA
  have hsq : Integrable (fun t : ℝ ↦ t ^ 2) (P.diag (α : H)) :=
    (A.mem_domain_iff_integrable_sq_realSpectralPVM hA (α : H)).mp α.2
  have hid := integrable_id_of_integrable_sq hsq
  have hinner := A.inner_self_apply_eq_integral_realSpectralPVM hA α
  have hcoe : (∫ t : ℝ, (t : ℂ) ∂(P.diag (α : H))) =
      ((∫ t : ℝ, t ∂(P.diag (α : H)) : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hid
  rw [hcoe] at hinner
  simpa using congrArg Complex.re hinner

private lemma proj_singleton_eq_self_of_eig {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {lam : ℝ} {x : H} (hx : x ∈ A.domain) (hx_eig : A ⟨x, hx⟩ = (lam : ℂ) • x) :
    (A.realSpectralPVM hA).proj {lam} (measurableSet_singleton lam) x = x := by
  set P := A.realSpectralPVM hA
  have hB : MeasurableSet ({lam} : Set ℝ) := measurableSet_singleton lam
  have hsq : Integrable (fun t : ℝ ↦ t ^ 2) (P.diag x) :=
    (A.mem_domain_iff_integrable_sq_realSpectralPVM hA x).mp hx
  have hid := integrable_id_of_integrable_sq hsq
  have hsq_val : ∫ t : ℝ, t ^ 2 ∂(P.diag x) = lam ^ 2 * ‖x‖ ^ 2 := by
    rw [← A.norm_sq_apply_eq_integral_realSpectralPVM hA ⟨x, hx⟩, hx_eig, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hid_val : ∫ t : ℝ, t ∂(P.diag x) = lam * ‖x‖ ^ 2 := by
    have hre := inner_self_re_eq_integral_diag hA ⟨x, hx⟩
    rw [hx_eig, inner_smul_right, inner_self_eq_norm_sq_to_K] at hre
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hre
    exact hre.symm
  have hexpand : (fun t : ℝ ↦ (t - lam) ^ 2) =
      fun t ↦ t ^ 2 - (2 * lam) * t + lam ^ 2 := by ext t; ring
  have hsub : Integrable (fun t : ℝ ↦ t ^ 2 - (2 * lam) * t) (P.diag x) :=
    hsq.sub (hid.const_mul (2 * lam))
  have hint_diff : Integrable (fun t : ℝ ↦ (t - lam) ^ 2) (P.diag x) := by
    rw [hexpand]; exact hsub.add (integrable_const (lam ^ 2))
  have hdiff_sq : ∫ t : ℝ, (t - lam) ^ 2 ∂(P.diag x) = 0 := by
    rw [hexpand, integral_add hsub (integrable_const (lam ^ 2)),
      integral_sub hsq (hid.const_mul (2 * lam)), integral_const_mul, integral_const,
      smul_eq_mul, P.diag_real_univ, hsq_val, hid_val]
    ring
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun t ↦ sq_nonneg (t - lam))
    hint_diff).mp hdiff_sq
  have hnull : P.diag x ({lam}ᶜ) = 0 := by
    have hset : ({lam}ᶜ : Set ℝ) = {t : ℝ | (t - lam) ^ 2 ≠ 0} := by ext t; simp [sub_eq_zero]
    rw [hset]; exact ae_iff.mp hae
  have hnorm_sub : ‖x - P.proj {lam} hB x‖ ^ 2 = 0 := by
    have hcompl : x - P.proj {lam} hB x = P.proj ({lam}ᶜ) hB.compl x := by
      rw [P.proj_compl {lam} hB, sub_apply, ContinuousLinearMap.id_apply]
    rw [hcompl, P.norm_sq_proj_apply ({lam}ᶜ) hB.compl x, hnull, ENNReal.toReal_zero]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub))).symm

private lemma proj_singleton_mem_eigenspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (lam : ℝ) (y : H) :
    (A.realSpectralPVM hA).proj {lam} (measurableSet_singleton lam) y ∈
      eigenspaceLinearPMap A (lam : ℂ) := by
  set P := A.realSpectralPVM hA
  have hB : MeasurableSet ({lam} : Set ℝ) := measurableSet_singleton lam
  set u : H := P.proj {lam} hB y
  have hproj_compl : P.proj ({lam}ᶜ) hB.compl u = 0 := by
    change (P.proj ({lam}ᶜ) hB.compl * P.proj {lam} hB) y = 0
    rw [P.proj_mul_eq_zero_of_disjoint hB.compl hB disjoint_compl_left, zero_apply]
  have hdiag_compl : P.diag u ({lam}ᶜ) = 0 := by
    have h1 := P.norm_sq_proj_apply ({lam}ᶜ) hB.compl u
    rw [hproj_compl, norm_zero, zero_pow two_ne_zero] at h1
    exact ((ENNReal.toReal_eq_zero_iff _).mp h1.symm).resolve_right (measure_ne_top _ _)
  have hae_eq : (fun t : ℝ ↦ t) =ᵐ[P.diag u] fun _ ↦ lam := by
    refine ae_iff.mpr ?_
    have hset : {a : ℝ | ¬a = lam} = ({lam}ᶜ : Set ℝ) := rfl
    rwa [hset]
  have hae_sq : (fun t : ℝ ↦ t ^ 2) =ᵐ[P.diag u] fun _ ↦ lam ^ 2 :=
    hae_eq.mono fun _ ht ↦ congrArg (· ^ 2) ht
  have hu_mem : u ∈ A.domain :=
    (A.mem_domain_iff_integrable_sq_realSpectralPVM hA u).mpr
      ((integrable_const (lam ^ 2)).congr hae_sq.symm)
  have hsq_val : ‖A ⟨u, hu_mem⟩‖ ^ 2 = lam ^ 2 * ‖u‖ ^ 2 := by
    rw [A.norm_sq_apply_eq_integral_realSpectralPVM hA ⟨u, hu_mem⟩,
      integral_congr_ae hae_sq, integral_const, smul_eq_mul, P.diag_real_univ]; ring
  have hre_val : (⟪u, A ⟨u, hu_mem⟩⟫_ℂ).re = lam * ‖u‖ ^ 2 := by
    rw [inner_self_re_eq_integral_diag hA ⟨u, hu_mem⟩,
      integral_congr_ae hae_eq, integral_const, smul_eq_mul, P.diag_real_univ, mul_comm]
  have hnorm_diff : ‖A ⟨u, hu_mem⟩ - (lam : ℂ) • u‖ ^ 2 = 0 := by
    have hre : RCLike.re ⟪A ⟨u, hu_mem⟩, (lam : ℂ) • u⟫_ℂ = lam ^ 2 * ‖u‖ ^ 2 := by
      have h1 : ⟪A ⟨u, hu_mem⟩, (lam : ℂ) • u⟫_ℂ =
          (lam : ℂ) * starRingEnd ℂ ⟪u, A ⟨u, hu_mem⟩⟫_ℂ := by
        rw [inner_smul_right, inner_conj_symm]
      change (⟪A ⟨u, hu_mem⟩, (lam : ℂ) • u⟫_ℂ).re = lam ^ 2 * ‖u‖ ^ 2
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        hre_val, zero_mul, sub_zero]; ring
    rw [norm_sub_sq (𝕜 := ℂ) (A ⟨u, hu_mem⟩) ((lam : ℂ) • u), hsq_val, hre, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  exact (mem_eigenspaceLinearPMap_iff A (lam : ℂ) u).mpr
    ⟨hu_mem, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_diff))⟩

private lemma diag_ge_ae_of_spectrum_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : ∀ μ ∈ A.spectrum, c ≤ μ.re) (x : H) :
    ∀ᵐ t ∂((A.realSpectralPVM hA).diag x), c ≤ t := by
  set P := A.realSpectralPVM hA
  have hdisj : Disjoint (Set.Iio c) (Complex.ofReal ⁻¹' A.spectrum) := by
    rw [Set.disjoint_left]; intro t ht hspec
    have hle := hc (t : ℂ) hspec
    rw [Complex.ofReal_re] at hle
    exact not_lt_of_ge hle ht
  have hproj0 : P.proj (Set.Iio c) measurableSet_Iio = 0 :=
    A.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA measurableSet_Iio hdisj
  have hnull : P.diag x (Set.Iio c) = 0 := by
    have h1 := P.norm_sq_proj_apply (Set.Iio c) measurableSet_Iio x
    rw [hproj0, zero_apply, norm_zero, zero_pow two_ne_zero] at h1
    exact ((ENNReal.toReal_eq_zero_iff _).mp h1.symm).resolve_right (measure_ne_top _ _)
  refine ae_iff.mpr ?_
  simpa [Set.Iio] using hnull

theorem lower_bound_of_spectrum_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {lam : ℝ} (hlam : ∀ μ ∈ A.spectrum, lam ≤ μ.re) (α : A.domain) :
    lam * ‖(α : H)‖ ^ 2 ≤ (⟪(α : H), A α⟫_ℂ).re := by
  set P := A.realSpectralPVM hA
  have hid := integrable_id_of_integrable_sq
    ((A.mem_domain_iff_integrable_sq_realSpectralPVM hA (α : H)).mp α.2)
  rw [inner_self_re_eq_integral_diag hA α]
  calc lam * ‖(α : H)‖ ^ 2 = ∫ _ : ℝ, lam ∂(P.diag (α : H)) := by
        rw [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm]
    _ ≤ ∫ t : ℝ, t ∂(P.diag (α : H)) :=
        integral_mono_ae (integrable_const lam) hid (diag_ge_ae_of_spectrum_ge hA hlam (α : H))

/-- **Step 1 (`orthogonal_energy_ge`)**: on the orthogonal complement of a simple isolated bottom
eigenvector `ξ` of `A.closure`, the quadratic form is bounded below by `(lam + δ) ‖α‖²`. -/
theorem orthogonal_energy_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {lam δ : ℝ} (hδ : 0 < δ)
    (hlam_iso : ∀ μ ∈ A.spectrum, μ ≠ (lam : ℂ) → lam + δ ≤ μ.re)
    (hsimple : Module.finrank ℂ (eigenspaceLinearPMap A (lam : ℂ)) = 1)
    {ξ : H} (hξ_ne : ξ ≠ 0) (hξ_eig : ∃ hξ : ξ ∈ A.domain, A ⟨ξ, hξ⟩ = (lam : ℂ) • ξ)
    (α : A.domain) (hα_orth : ⟪ξ, (α : H)⟫_ℂ = 0) :
    (lam + δ) * ‖(α : H)‖ ^ 2 ≤ (⟪(α : H), A α⟫_ℂ).re := by
  set P := A.realSpectralPVM hA
  have hB : MeasurableSet ({lam} : Set ℝ) := measurableSet_singleton lam
  obtain ⟨hξ_dom, hξ_eq⟩ := hξ_eig
  have hPξ : P.proj {lam} hB ξ = ξ := proj_singleton_eq_self_of_eig hA hξ_dom hξ_eq
  have hspan : eigenspaceLinearPMap A (lam : ℂ) = Submodule.span ℂ {ξ} := by
    have hmem : ξ ∈ eigenspaceLinearPMap A (lam : ℂ) :=
      (mem_eigenspaceLinearPMap_iff A (lam : ℂ) ξ).mpr ⟨hξ_dom, hξ_eq⟩
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
    intro y hy
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨ξ, hmem⟩
      (fun h0 ↦ hξ_ne (congrArg Subtype.val h0))).mp hsimple ⟨y, hy⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ proj_singleton_mem_eigenspace hA lam (α : H))
  have hc0 : c = 0 := by
    have hinner_c : c * ((‖ξ‖ : ℂ) ^ 2) = 0 := by
      calc c * ((‖ξ‖ : ℂ) ^ 2) = ⟪ξ, c • ξ⟫_ℂ := by
            rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
            simp only [Complex.coe_algebraMap]
        _ = ⟪ξ, P.proj {lam} hB (α : H)⟫_ℂ := by rw [hc]
        _ = ⟪P.proj {lam} hB ξ, (α : H)⟫_ℂ :=
            ((P.isSelfAdjoint_proj {lam} hB).isSymmetric ξ (α : H)).symm
        _ = 0 := by rw [hPξ, hα_orth]
    exact (mul_eq_zero.mp hinner_c).resolve_right
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ_ne)))
  have hPα_zero : P.proj {lam} hB (α : H) = 0 := by rw [← hc, hc0, zero_smul]
  have hdisj : Disjoint (Set.Iio (lam + δ) \ {lam}) (Complex.ofReal ⁻¹' A.spectrum) := by
    rw [Set.disjoint_left]; rintro t ⟨ht1, ht2⟩ hspec
    have hle := hlam_iso (t : ℂ) hspec (fun heq ↦ ht2 (Complex.ofReal_injective heq))
    rw [Complex.ofReal_re] at hle
    exact not_lt_of_ge hle ht1
  have hdiff_zero := A.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA
    (measurableSet_Iio.diff hB) hdisj
  have hunion : Set.Iio (lam + δ) = {lam} ∪ (Set.Iio (lam + δ) \ {lam}) := by
    ext t; simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
    exact ⟨fun ht ↦ if htl : t = lam then Or.inl htl else Or.inr ⟨ht, htl⟩,
      fun h ↦ h.elim (fun h ↦ by linarith) And.left⟩
  have hIio_zero : P.proj (Set.Iio (lam + δ)) measurableSet_Iio (α : H) = 0 := by
    rw [P.proj_congr hunion measurableSet_Iio (hB.union (measurableSet_Iio.diff hB)),
      P.proj_union hB (measurableSet_Iio.diff hB) disjoint_sdiff_self_right,
      add_apply, hPα_zero, hdiff_zero, zero_apply, add_zero]
  have hnull : P.diag (α : H) (Set.Iio (lam + δ)) = 0 := by
    have h1 := P.norm_sq_proj_apply (Set.Iio (lam + δ)) measurableSet_Iio (α : H)
    rw [hIio_zero, norm_zero, zero_pow two_ne_zero] at h1
    exact ((ENNReal.toReal_eq_zero_iff _).mp h1.symm).resolve_right (measure_ne_top _ _)
  have hae_ge : ∀ᵐ t ∂(P.diag (α : H)), lam + δ ≤ t := by
    refine ae_iff.mpr ?_; simpa [Set.Iio] using hnull
  have hid := integrable_id_of_integrable_sq
    ((A.mem_domain_iff_integrable_sq_realSpectralPVM hA (α : H)).mp α.2)
  rw [inner_self_re_eq_integral_diag hA α]
  calc (lam + δ) * ‖(α : H)‖ ^ 2 = ∫ _ : ℝ, (lam + δ) ∂(P.diag (α : H)) := by
        rw [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm]
    _ ≤ ∫ t : ℝ, t ∂(P.diag (α : H)) :=
        integral_mono_ae (integrable_const (lam + δ)) hid hae_ge

theorem evenReflectLp_comm_of_quadForm {T : 𝓓'((⊤ : Opens ℝ), ℝ)} {L : ℝ} (hL : 0 < L)
    {A : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) →ₗ.[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc 0 L))}
    (hA_dom : A.domain = trigSubmodule L)
    (hA_eq : ∀ α β : A.domain,
      ⟪(α : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))), A β⟫_ℂ =
        quadFormTrig T hL ⟨α, hA_dom ▸ α.2⟩ ⟨β, hA_dom ▸ β.2⟩)
    (hA_dense : Dense (A.domain : Set (Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))))
    (β : A.domain) :
    A ⟨evenReflectLp L (β : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))),
        (le_of_eq hA_dom.symm)
          (evenReflectLp_mem_trigSubmodule hL ((le_of_eq hA_dom) β.2))⟩ =
      evenReflectLp L (A β) := by
  let H := Lp ℂ 2 (volume.restrict (Set.Icc 0 L))
  let β' : A.domain :=
    ⟨evenReflectLp L (β : H),
      (le_of_eq hA_dom.symm) (evenReflectLp_mem_trigSubmodule hL ((le_of_eq hA_dom) β.2))⟩
  set z : H := A β' - evenReflectLp L (A β)
  have horth : ∀ α : A.domain, ⟪(α : H), z⟫_ℂ = 0 := fun α ↦ by
    let α' : A.domain :=
      ⟨evenReflectLp L (α : H),
        (le_of_eq hA_dom.symm) (evenReflectLp_mem_trigSubmodule hL ((le_of_eq hA_dom) α.2))⟩
    have h1 : ⟪(α : H), A β'⟫_ℂ = ⟪(α' : H), A β⟫_ℂ := by
      rw [hA_eq α β', hA_eq α' β,
        ← quadFormTrig_evenReflect T hL ⟨(α' : H), (le_of_eq hA_dom) α'.2⟩
          ⟨(β : H), (le_of_eq hA_dom) β.2⟩]
      have hα_eq : (⟨(α : H), hA_dom ▸ α.2⟩ : trigSubmodule L) =
          ⟨evenReflectLp L (α' : H),
            evenReflectLp_mem_trigSubmodule hL ((le_of_eq hA_dom) α'.2)⟩ :=
        Subtype.ext (evenReflectLp_evenReflectLp L (α : H)).symm
      rw [hα_eq]
    have h2 : ⟪(α : H), evenReflectLp L (A β)⟫_ℂ = ⟪(α' : H), A β⟫_ℂ :=
      (inner_evenReflectLp_left L (α : H) (A β)).symm
    rw [show z = A β' - evenReflectLp L (A β) by rfl, inner_sub_right, h1, h2, sub_self]
  have hclosed : _root_.IsClosed {y : H | ⟪y, z⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have htop : ∀ y : H, ⟪y, z⟫_ℂ = 0 := fun y ↦
    (closure_minimal (fun y hy ↦ horth ⟨y, hy⟩) hclosed) (hA_dense.closure_eq ▸ Set.mem_univ y)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (htop z))

/-- **Step 2 (`exists_even_trig_approx`)**: for any normalized even eigenvector `ξ` of `A.closure`
with eigenvalue `lam` and any `ε > 0`, there is a normalized even trigonometric polynomial
`η ∈ trigSubmodule L` satisfying Eq. (25). -/
theorem exists_even_trig_approx {T : 𝓓'((⊤ : Opens ℝ), ℝ)} {L : ℝ} (hL : 0 < L)
    {A : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) →ₗ.[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc 0 L))}
    (hA_dom : A.domain = trigSubmodule L)
    (hA_eq : ∀ α β : A.domain,
      ⟪(α : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))), A β⟫_ℂ =
        quadFormTrig T hL ⟨α, hA_dom ▸ α.2⟩ ⟨β, hA_dom ▸ β.2⟩)
    (hA_ess : A.IsEssentiallySelfAdjoint)
    {lam : ℝ} {ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))} (hξ_norm : ‖ξ‖ = 1)
    (hξ_eig : ∃ hξ : ξ ∈ A.closure.domain, A.closure ⟨ξ, hξ⟩ = (lam : ℂ) • ξ)
    (hξ_even : IsEvenOnInterval L ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : trigSubmodule L,
      IsEvenOnInterval L (η : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) ∧
        ‖(η : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))‖ = 1 ∧
        ‖ξ - (η : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))‖ < ε ∧
        (quadFormTrig T hL η η).re < lam + ε := by
  let H := Lp ℂ 2 (volume.restrict (Set.Icc 0 L))
  obtain ⟨hξ_dom, hξ_eq⟩ := hξ_eig
  set r : ℝ := min (1 / 2) (ε / (3 * (|lam| + 1)))
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hε (by positivity))
  have hgraph_mem : (ξ, (lam : ℂ) • ξ) ∈ _root_.closure (A.graph : Set (H × H)) := by
    rw [← Submodule.topologicalClosure_coe, hA_ess.isClosable.graph_closure_eq_closure_graph,
      SetLike.mem_coe, A.closure.mem_graph_iff]
    exact ⟨⟨ξ, hξ_dom⟩, rfl, hξ_eq⟩
  obtain ⟨⟨u_val, Au_val⟩, hu_mem, hdist⟩ := Metric.mem_closure_iff.mp hgraph_mem r hr_pos
  obtain ⟨u, rfl, rfl⟩ := A.mem_graph_iff.mp hu_mem
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hdist
  obtain ⟨hu_dist, hAu_dist⟩ := hdist
  let u' : A.domain :=
    ⟨evenReflectLp L (u : H),
      (le_of_eq hA_dom.symm) (evenReflectLp_mem_trigSubmodule hL ((le_of_eq hA_dom) u.2))⟩
  let w : A.domain := (1 / 2 : ℂ) • (u + u')
  have hAu' : A u' = evenReflectLp L (A u) :=
    evenReflectLp_comm_of_quadForm hL hA_dom hA_eq hA_ess.dense_domain u
  have hξe : evenReflectLp L ξ = ξ := (isEvenOnInterval_iff L ξ).mp hξ_even
  have hw_even : IsEvenOnInterval L (w : H) := by
    rw [isEvenOnInterval_iff]
    change evenReflectLp L ((1 / 2 : ℂ) • ((u : H) + evenReflectLp L (u : H))) =
      (1 / 2 : ℂ) • ((u : H) + evenReflectLp L (u : H))
    rw [map_smul, map_add, evenReflectLp_evenReflectLp, add_comm]
  have hw_dist : ‖ξ - (w : H)‖ < r := by
    have hsplit : ξ - (w : H) =
        (1 / 2 : ℂ) • ((ξ - (u : H)) + evenReflectLp L (ξ - (u : H))) := by
      change ξ - (1 / 2 : ℂ) • ((u : H) + evenReflectLp L (u : H)) = _
      rw [map_sub, hξe, smul_add]; module
    rw [hsplit, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    calc (1 / 2 : ℝ) * ‖(ξ - (u : H)) + evenReflectLp L (ξ - (u : H))‖
        ≤ (1 / 2 : ℝ) * (‖ξ - (u : H)‖ + ‖evenReflectLp L (ξ - (u : H))‖) := by
          gcongr; exact norm_add_le _ _
      _ = ‖ξ - (u : H)‖ := by rw [norm_evenReflectLp]; ring
      _ < r := hu_dist
  have hAw_dist : ‖(lam : ℂ) • ξ - A w‖ < r := by
    have hsplit : (lam : ℂ) • ξ - A w =
        (1 / 2 : ℂ) • (((lam : ℂ) • ξ - A u) + evenReflectLp L ((lam : ℂ) • ξ - A u)) := by
      have hAw : A w = (1 / 2 : ℂ) • (A u + evenReflectLp L (A u)) := by
        dsimp only [w]; rw [LinearPMap.map_smul, LinearPMap.map_add, hAu']
      rw [hAw, map_sub, map_smul, hξe, smul_add]; module
    rw [hsplit, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    calc (1 / 2 : ℝ) * ‖((lam : ℂ) • ξ - A u) + evenReflectLp L ((lam : ℂ) • ξ - A u)‖
        ≤ (1 / 2 : ℝ) *
            (‖(lam : ℂ) • ξ - A u‖ + ‖evenReflectLp L ((lam : ℂ) • ξ - A u)‖) := by
          gcongr; exact norm_add_le _ _
      _ = ‖(lam : ℂ) • ξ - A u‖ := by rw [norm_evenReflectLp]; ring
      _ < r := hAu_dist
  have hw_norm_lb : 1 / 2 ≤ ‖(w : H)‖ := by
    have htri : ‖ξ‖ ≤ ‖(w : H)‖ + ‖ξ - (w : H)‖ := norm_le_insert' ξ (w : H)
    have hr_half : r ≤ 1 / 2 := min_le_left _ _
    rw [hξ_norm] at htri; linarith
  have hw_pos : 0 < ‖(w : H)‖ := by linarith
  let ηA : A.domain := ((‖(w : H)‖⁻¹ : ℝ) : ℂ) • w
  let η : trigSubmodule L := ⟨(ηA : H), (le_of_eq hA_dom) ηA.2⟩
  have hη_norm : ‖(η : H)‖ = 1 := by
    change ‖((‖(w : H)‖⁻¹ : ℝ) : ℂ) • (w : H)‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']
  have hη_even : IsEvenOnInterval L (η : H) := by
    rw [isEvenOnInterval_iff]
    change evenReflectLp L (((‖(w : H)‖⁻¹ : ℝ) : ℂ) • (w : H)) =
      ((‖(w : H)‖⁻¹ : ℝ) : ℂ) • (w : H)
    rw [map_smul, (isEvenOnInterval_iff L (w : H)).mp hw_even]
  have hη_w_norm : ‖(η : H) - (w : H)‖ < r := by
    have hdiff : (η : H) - (w : H) = (((1 - ‖(w : H)‖ : ℝ) : ℂ)) • (η : H) := by
      have h1 : (w : H) = (‖(w : H)‖ : ℂ) • (η : H) := by
        change (w : H) = (‖(w : H)‖ : ℂ) • (((‖(w : H)‖⁻¹ : ℝ) : ℂ) • (w : H))
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hw_pos.ne', Complex.ofReal_one,
          one_smul]
      conv_lhs => rhs; rw [h1]
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [hdiff, norm_smul, hη_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    calc |‖(w : H)‖ - 1| = |‖(w : H)‖ - ‖ξ‖| := by rw [hξ_norm]
      _ ≤ ‖(w : H) - ξ‖ := abs_norm_sub_norm_le (w : H) ξ
      _ < r := by rwa [norm_sub_rev]
  have hη_dist : ‖ξ - (η : H)‖ < ε := by
    have hr_le : r ≤ ε / (3 * (|lam| + 1)) := min_le_right _ _
    have hden : (1 : ℝ) ≤ |lam| + 1 := le_add_of_nonneg_left (abs_nonneg lam)
    have hr3 : 2 * r < ε :=
      (mul_le_mul_of_nonneg_left hr_le zero_le_two).trans_lt
        ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε.le (by positivity)
          (mul_le_mul_of_nonneg_left hden (by positivity))) zero_le_two).trans_lt (by linarith))
    calc ‖ξ - (η : H)‖
        ≤ ‖ξ - (w : H)‖ + ‖(w : H) - (η : H)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖ξ - (w : H)‖ + ‖(η : H) - (w : H)‖ := by rw [norm_sub_rev (w : H) (η : H)]
      _ < r + r := add_lt_add hw_dist hη_w_norm
      _ < ε := by linarith
  have hAw_eig : ‖A w - (lam : ℂ) • (w : H)‖ < (|lam| + 1) * r := by
    have hsplit : A w - (lam : ℂ) • (w : H) =
        (A w - (lam : ℂ) • ξ) + (lam : ℂ) • (ξ - (w : H)) := by module
    calc ‖A w - (lam : ℂ) • (w : H)‖
        ≤ ‖A w - (lam : ℂ) • ξ‖ + ‖(lam : ℂ) • (ξ - (w : H))‖ := hsplit ▸ norm_add_le _ _
      _ = ‖(lam : ℂ) • ξ - A w‖ + |lam| * ‖ξ - (w : H)‖ := by
          rw [norm_sub_rev, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ < r + |lam| * r := by
          linarith [mul_le_mul_of_nonneg_left hw_dist.le (abs_nonneg lam)]
      _ = (|lam| + 1) * r := by ring
  have hAη_eig : ‖A ηA - (lam : ℂ) • (η : H)‖ < ε := by
    have hsplit : A ηA - (lam : ℂ) • (η : H) =
        ((‖(w : H)‖⁻¹ : ℝ) : ℂ) • (A w - (lam : ℂ) • (w : H)) := by
      change A (((‖(w : H)‖⁻¹ : ℝ) : ℂ) • w) -
        (lam : ℂ) • (((‖(w : H)‖⁻¹ : ℝ) : ℂ) • (w : H)) = _
      rw [LinearPMap.map_smul, smul_sub, smul_comm (lam : ℂ)]
    rw [hsplit, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
    have hinv_le : ‖(w : H)‖⁻¹ ≤ 2 := (inv_le_comm₀ hw_pos zero_lt_two).mpr (by linarith)
    have hr_le : r ≤ ε / (3 * (|lam| + 1)) := min_le_right _ _
    have hpos : 0 < |lam| + 1 := by positivity
    have hr3 : 2 * ((|lam| + 1) * r) < ε := by
      calc 2 * ((|lam| + 1) * r)
          ≤ 2 * ((|lam| + 1) * (ε / (3 * (|lam| + 1)))) := by gcongr
        _ = 2 / 3 * ε := by field_simp [hpos.ne']
        _ < ε := by linarith
    calc ‖(w : H)‖⁻¹ * ‖A w - (lam : ℂ) • (w : H)‖
        < ‖(w : H)‖⁻¹ * ((|lam| + 1) * r) :=
          mul_lt_mul_of_pos_left hAw_eig (inv_pos.mpr hw_pos)
      _ ≤ 2 * ((|lam| + 1) * r) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ < ε := hr3
  have hQ_lt : (quadFormTrig T hL η η).re < lam + ε := by
    rw [(hA_eq ηA ηA).symm]
    have hdiff : ⟪(ηA : H), A ηA⟫_ℂ =
        (lam : ℂ) * ((‖(η : H)‖ : ℂ) ^ 2) + ⟪(η : H), A ηA - (lam : ℂ) • (η : H)⟫_ℂ := by
      change ⟪(η : H), A ηA⟫_ℂ = _
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp only [Complex.coe_algebraMap]
      ring
    rw [hdiff, hη_norm, Complex.ofReal_one, one_pow, mul_one, Complex.add_re, Complex.ofReal_re]
    have hle : (⟪(η : H), A ηA - (lam : ℂ) • (η : H)⟫_ℂ).re ≤
        ‖A ηA - (lam : ℂ) • (η : H)‖ := by
      calc (⟪(η : H), A ηA - (lam : ℂ) • (η : H)⟫_ℂ).re
          ≤ ‖⟪(η : H), A ηA - (lam : ℂ) • (η : H)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖(η : H)‖ * ‖A ηA - (lam : ℂ) • (η : H)‖ := norm_inner_le_norm _ _
        _ = ‖A ηA - (lam : ℂ) • (η : H)‖ := by rw [hη_norm, one_mul]
    linarith
  exact ⟨η, hη_even, hη_norm, hη_dist, hQ_lt⟩

end SpectralAndApprox

end Papers.arxiv_2511_23257
