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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2511_23257.MainTheorem

import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# Positive and Sharpness Witnesses for the Infinite-Dimensional Real-Zeros Theorem

Formalizes concrete witnesses for Theorem 6.1 (`Papers.arxiv_2511_23257.MainTheorem`)
from Alain Connes and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the
Spectral Action* (`arXiv:2511.23257v1`, `Araki-final-oct25.tex`).

## Main declarations

- `constantNegOne_thm_main_witness`: rank-1 negative projection `A = -|U₀⟩⟨U₀|` on `[0, 1]`
  satisfying every hypothesis of `thm_main` with `lam = -1`, `δ = 1`, and `ξ = U₀`.
- `zeroOp_not_thm_main_witness`: sharpness witness showing `A = 0` on `trigSubmodule 1` fails
  simplicity of the isolated bottom eigenvalue and admits the even eigenfunction
  `ξ = U₀ - (U₁ + U_{-1})` with non-real Fourier zero `2π i`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate Distributions ENNReal InnerProductSpace Real

namespace Papers.arxiv_2511_23257

/-! ### Concrete Witnesses -/

section Witnesses

private lemma intervalIntegral_basisU_one (k : ℤ) :
    ∫ y in (0 : ℝ)..1, basisU 1 k y = if k = 0 then (1 : ℂ) else 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hinner : ∫ y in Set.Icc (0 : ℝ) 1, basisU 1 k y = ⟪basisULp 1 0, basisULp 1 k⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_basisULp 1 0, coeFn_basisULp 1 k,
      ae_restrict_mem measurableSet_Icc] with y hy0 hyk hym
    have h0 : basisU 1 0 y = 1 := by rw [basisU_eq_sqrt_of_mem zero_lt_one 0 hym]; simp
    rw [hy0, hyk, h0, RCLike.inner_apply', map_one, one_mul]
  rw [hinner, orthonormal_iff_ite.mp (orthonormal_basisULp zero_lt_one) 0 k]
  simp [eq_comm]

private lemma quadFormMatrix_constantNegOne (m n : ℤ) :
    quadFormMatrix (intervalFunDist 1 (fun _ ↦ (-1 : ℝ))) 1 m n =
      if m = 0 ∧ n = 0 then -1 else 0 := by
  rw [quadFormMatrix_def,
    pairInterval_intervalFunDist zero_le_one continuousOn_const (contDiff_kernelMN 1 m n)]
  have hint_real : IntervalIntegrable (fun y : ℝ ↦ (-1 : ℝ) * kernelMN 1 m n y) volume 0 1 :=
    Continuous.intervalIntegrable (continuous_const.mul (contDiff_kernelMN 1 m n).continuous) 0 1
  have hcmplx : ((∫ y in (0 : ℝ)..1, (-1 : ℝ) * kernelMN 1 m n y : ℝ) : ℂ) =
      -(if m = 0 ∧ n = 0 then (1 : ℂ) else 0) := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.intervalIntegral_comp_comm hint_real]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_neg, neg_one_mul,
      intervalIntegral.integral_neg]
    congr 1
    have hker : ∫ y in (0 : ℝ)..1, (kernelMN 1 m n y : ℂ) =
        ∫ y in (0 : ℝ)..1,
          (realConv (convStar (basisU 1 m)) (basisU 1 n) y +
            realConv (convStar (basisU 1 m)) (basisU 1 n) (-y)) * ((1 : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      rw [kernelMN_eq_symreal zero_lt_one m n (Set.Ioc_subset_Icc_self hy), Complex.ofReal_one,
        mul_one]
    rw [hker, integral_symmetrized_convStar_mul zero_le_one (h := fun _ ↦ (1 : ℝ))
      continuousOn_const (continuousOn_basisU 1 m) (fun x hx ↦ basisU_of_notMem m hx)
      (continuousOn_basisU 1 n) (fun x hx ↦ basisU_of_notMem n hx)]
    have hfact : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        star (basisU 1 m x) * ((1 : ℝ) : ℂ) * basisU 1 n y =
        star (∫ x in (0 : ℝ)..1, basisU 1 m x) * (∫ y in (0 : ℝ)..1, basisU 1 n y) := by
      simp_rw [Complex.ofReal_one, mul_one, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const, Complex.star_def,
        intervalIntegral.intervalIntegral_conj]
    rw [hfact, intervalIntegral_basisU_one m, intervalIntegral_basisU_one n]
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]
  have hre := congrArg Complex.re hcmplx
  rw [Complex.ofReal_re] at hre
  rw [hre]; by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

private lemma closure_toPMap_trigSubmodule {B : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℂ]
    Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))} (hB_sa : IsSelfAdjoint B) :
    let A : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ.[ℂ]
        Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      B.toLinearMap.toPMap (trigSubmodule 1)
    A.IsEssentiallySelfAdjoint ∧ A.closure = B.toLinearMap.toPMap ⊤ := by
  intro A
  let H := Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
  let Btop : H →ₗ.[ℂ] H := B.toLinearMap.toPMap ⊤
  have hBtop_sa : IsSelfAdjoint Btop := LinearPMap.isSelfAdjoint_toPMap_top hB_sa
  have hle : A ≤ Btop := ⟨le_top, fun x y hxy ↦ by
    change B (x : H) = B (y : H); rw [hxy]⟩
  have hclos : A.IsClosable := hBtop_sa.isClosed.isClosable.leIsClosable hle
  have hcl_le : A.closure ≤ Btop := by
    simpa only [hBtop_sa.isClosed.closure_eq] using hBtop_sa.isClosed.isClosable.closure_mono hle
  have hdense : Dense (trigSubmodule 1 : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (span_basisULp_closure_eq_top zero_lt_one)
  have htop_le : Btop ≤ A.closure := by
    have hgraph_sub : (Btop.graph : Set (H × H)) ⊆ (A.closure.graph : Set (H × H)) := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨⟨x', _⟩, rfl, rfl⟩ := Btop.mem_graph_iff.mp hxy
      have hcont : Continuous fun u : H ↦ (u, B u) := continuous_id.prodMk B.continuous
      have himg : (fun u : H ↦ (u, B u)) '' (trigSubmodule 1 : Set H) ⊆
          (A.closure.graph : Set (H × H)) := by
        rintro _ ⟨u, hu, rfl⟩
        rw [SetLike.mem_coe, A.closure.mem_graph_iff]
        exact ⟨⟨u, A.le_closure.1 hu⟩, rfl,
          (A.le_closure.2 (x := ⟨u, hu⟩) (y := ⟨u, A.le_closure.1 hu⟩) rfl).symm⟩
      have hmem : (x', B x') ∈
          _root_.closure ((fun u : H ↦ (u, B u)) '' (trigSubmodule 1 : Set H)) :=
        image_closure_subset_closure_image hcont ⟨x', hdense.closure_eq ▸ Set.mem_univ x', rfl⟩
      have hcl_eq : _root_.closure (A.closure.graph : Set (H × H)) =
          (A.closure.graph : Set (H × H)) :=
        _root_.IsClosed.closure_eq hclos.closure_isClosed
      exact hcl_eq ▸ (closure_mono himg hmem)
    refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
    · obtain ⟨y, hy1, _⟩ := A.closure.mem_graph_iff.mp (hgraph_sub (Btop.mem_graph ⟨x, hx⟩))
      dsimp only at hy1; rw [← hy1]; exact y.2
    · obtain ⟨y', hy1, hy2⟩ := A.closure.mem_graph_iff.mp (hgraph_sub (Btop.mem_graph x))
      dsimp only at hy1 hy2; rw [← hy2]; exact congrArg A.closure (Subtype.ext (hy1.trans hxy))
  have hcl_eq : A.closure = Btop := le_antisymm hcl_le htop_le
  exact ⟨⟨hdense, hclos, hcl_eq ▸ hBtop_sa⟩, hcl_eq⟩

/-- **Positive witness (`L = 1`, `h ≡ -1`, `lam = -1`)**: the constant distribution `h(y) = -1`
on `[0, 1]` induces the rank-1 operator `A = -|U₀⟩⟨U₀|` on `trigSubmodule 1`, satisfying every
hypothesis of `thm_main` with `lam = -1`, `δ = 1`, and even ground eigenfunction `ξ = U₀`. -/
theorem constantNegOne_thm_main_witness :
    let T : 𝓓'((⊤ : Opens ℝ), ℝ) := intervalFunDist 1 (fun _ ↦ (-1 : ℝ))
    let H := Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
    let B : H →L[ℂ] H := -InnerProductSpace.rankOne ℂ (basisULp 1 0) (basisULp 1 0)
    let A : H →ₗ.[ℂ] H := B.toLinearMap.toPMap (trigSubmodule 1)
    let ξ : H := basisULp 1 0
    Distribution.dsupport T ⊆ Set.Icc 0 1 ∧
      A.domain = trigSubmodule 1 ∧
      (∀ α β : A.domain, ⟪(α : H), A β⟫_ℂ = quadFormTrig T zero_lt_one α β) ∧
      A.IsEssentiallySelfAdjoint ∧
      (∃ γ : ℝ, A.HasLowerBound γ) ∧
      ((-1 : ℝ) : ℂ) ∈ A.closure.spectrum ∧
      (∀ μ ∈ A.closure.spectrum, (-1 : ℝ) ≤ μ.re) ∧
      (∀ μ ∈ A.closure.spectrum, μ ≠ ((-1 : ℝ) : ℂ) → (-1 : ℝ) + 1 ≤ μ.re) ∧
      Module.finrank ℂ (eigenspaceLinearPMap A.closure ((-1 : ℝ) : ℂ)) = 1 ∧
      ξ ≠ 0 ∧ (∃ hξ : ξ ∈ A.closure.domain, A.closure ⟨ξ, hξ⟩ = ((-1 : ℝ) : ℂ) • ξ) ∧
      IsEvenOnInterval 1 ξ ∧
      ∀ z : ℂ, fourierIcc 1 ξ z = 0 → z.im = 0 := by
  intro T H B A ξ
  have hξ_norm : ‖ξ‖ = 1 := (orthonormal_basisULp zero_lt_one).norm_eq_one 0
  have hξ_ne : ξ ≠ 0 := (orthonormal_basisULp zero_lt_one).ne_zero 0
  have hB_apply (u : H) : B u = -⟪ξ, u⟫_ℂ • ξ := by simp [B, ξ, InnerProductSpace.rankOne_apply]
  have hB_sa : IsSelfAdjoint B := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    apply ContinuousLinearMap.eq_of_diagonal; intro u
    rw [ContinuousLinearMap.adjoint_inner_right, hB_apply, inner_smul_left, inner_smul_right,
      ← inner_conj_symm u ξ]
    simp [mul_comm]
  obtain ⟨hA_ess, hcl_eq⟩ := closure_toPMap_trigSubmodule hB_sa
  have hA_eq : ∀ α β : A.domain, ⟪(α : H), A β⟫_ℂ = quadFormTrig T zero_lt_one α β := by
    intro α β
    let α' : trigSubmodule 1 := ⟨(α : H), (le_of_eq (LinearMap.toPMap_domain _ _)) α.2⟩
    let β' : trigSubmodule 1 := ⟨(β : H), (le_of_eq (LinearMap.toPMap_domain _ _)) β.2⟩
    change ⟪(α : H), A β⟫_ℂ = quadFormTrig T zero_lt_one α' β'
    have hinner : ⟪(α : H), A β⟫_ℂ = -star ⟪ξ, (α : H)⟫_ℂ * ⟪ξ, (β : H)⟫_ℂ := by
      change ⟪(α : H), B (β : H)⟫_ℂ = _
      rw [hB_apply, neg_smul, inner_neg_right, inner_smul_right, ← inner_conj_symm ξ (α : H)]
      simp [mul_comm]
    have hQ : quadFormTrig T zero_lt_one α' β' = -star ⟪ξ, (α : H)⟫_ℂ * ⟪ξ, (β : H)⟫_ℂ := by
      rw [quadFormTrig_eq_sum]
      simp only [T, quadFormMatrix_constantNegOne, Finsupp.sum]
      rw [Finset.sum_eq_single 0
          (fun m _ hm ↦ Finset.sum_eq_zero fun n _ ↦ by simp [hm])
          (fun h ↦ by simp [Finsupp.notMem_support_iff.mp h]),
        Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [hn])
          (fun h ↦ by simp [Finsupp.notMem_support_iff.mp h])]
      simp [repr_trigBasis_eq_inner zero_lt_one _ 0, ξ, α', β']
    rw [hinner, hQ]
  have hA_lb : ∃ γ : ℝ, A.HasLowerBound γ := by
    refine ⟨-1, fun α ↦ ?_⟩
    change (-1 : ℝ) * ‖(α : H)‖ ^ 2 ≤ (⟪(α : H), B (α : H)⟫_ℂ).re
    rw [hB_apply, neg_smul, inner_neg_right, inner_smul_right, ← inner_conj_symm ξ (α : H),
      Complex.conj_mul']
    have hsq : ‖⟪(α : H), ξ⟫_ℂ‖ ^ 2 ≤ ‖(α : H)‖ ^ 2 := by
      gcongr; simpa [hξ_norm] using norm_inner_le_norm (α : H) ξ
    simp only [Complex.neg_re, ← Complex.ofReal_pow, Complex.ofReal_re]; linarith
  have hspec_eq : A.closure.spectrum = spectrum ℂ B := by
    rw [hcl_eq]; exact ContinuousLinearMap.spectrum_toPMap_top B
  have hspec_sub : ∀ μ ∈ spectrum ℂ B, μ = -1 ∨ μ = 0 := by
    intro μ hμ; by_contra hne; push Not at hne; obtain ⟨hne1, hne0⟩ := hne
    have hμ1 : μ + 1 ≠ 0 := fun h ↦ hne1 (by linear_combination h)
    let R : H →L[ℂ] H := μ⁻¹ • (1 : H →L[ℂ] H) + (μ * (μ + 1))⁻¹ • B
    have hBB : ∀ u : H, B (B u) = -B u := fun u ↦ by
      rw [hB_apply u, map_smul, hB_apply ξ, inner_self_eq_norm_sq_to_K, hξ_norm]
      simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, neg_smul, one_smul,
        smul_neg, neg_neg]
    have hcoeff : μ * (μ * (μ + 1))⁻¹ = μ⁻¹ - (μ * (μ + 1))⁻¹ := by
      field_simp [hne0, hμ1]; ring
    have hLR : (algebraMap ℂ (H →L[ℂ] H) μ - B) * R = 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      apply ContinuousLinearMap.ext; intro u
      change μ • (μ⁻¹ • u + (μ * (μ + 1))⁻¹ • B u) -
        B (μ⁻¹ • u + (μ * (μ + 1))⁻¹ • B u) = u
      rw [map_add, map_smul, map_smul, hBB, smul_add, smul_smul, smul_smul,
        mul_inv_cancel₀ hne0, one_smul, hcoeff]
      module
    have hRL : R * (algebraMap ℂ (H →L[ℂ] H) μ - B) = 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      apply ContinuousLinearMap.ext; intro u
      change μ⁻¹ • (μ • u - B u) + (μ * (μ + 1))⁻¹ • B (μ • u - B u) = u
      rw [map_sub, map_smul, hBB, smul_sub, smul_sub, smul_smul, smul_smul,
        inv_mul_cancel₀ hne0, one_smul, show (μ * (μ + 1))⁻¹ * μ = μ⁻¹ - (μ * (μ + 1))⁻¹ by
          linear_combination hcoeff]
      module
    exact (spectrum.mem_iff.mp hμ) (isUnit_iff_exists.mpr ⟨R, hLR, hRL⟩)
  have hBξ : B ξ = ((-1 : ℝ) : ℂ) • ξ := by
    rw [hB_apply, inner_self_eq_norm_sq_to_K, hξ_norm]; simp
  have hm1_mem : ((-1 : ℝ) : ℂ) ∈ A.closure.spectrum := by
    rw [hspec_eq, spectrum.mem_iff]
    rintro ⟨U, hU⟩
    have h0 : (U.val : H →L[ℂ] H) ξ = 0 := by
      have h1 : (U.val : H →L[ℂ] H) ξ = ((-1 : ℝ) : ℂ) • ξ - B ξ := by
        rw [hU, Algebra.algebraMap_eq_smul_one]; rfl
      rw [h1, hBξ, sub_self]
    have hinv : (U.inv : H →L[ℂ] H) ((U.val : H →L[ℂ] H) ξ) = ξ :=
      congrArg (fun S : H →L[ℂ] H ↦ S ξ) U.inv_mul
    rw [h0, map_zero] at hinv
    exact hξ_ne hinv.symm
  have hm1_min : ∀ μ ∈ A.closure.spectrum, (-1 : ℝ) ≤ μ.re := by
    intro μ hμ; rw [hspec_eq] at hμ; rcases hspec_sub μ hμ with rfl | rfl <;> simp
  have hm1_iso : ∀ μ ∈ A.closure.spectrum, μ ≠ ((-1 : ℝ) : ℂ) → (-1 : ℝ) + 1 ≤ μ.re := by
    intro μ hμ hne; rw [hspec_eq] at hμ
    rcases hspec_sub μ hμ with rfl | rfl
    · exact absurd (by simp) hne
    · simp
  have hcl_dom (u : H) : u ∈ A.closure.domain := hcl_eq.symm ▸ trivial
  have hcl_apply : ∀ (u : H) (hu : u ∈ A.closure.domain), A.closure ⟨u, hu⟩ = B u := by
    intro u hu
    have haux : ∀ {S₁ S₂ : H →ₗ.[ℂ] H} (heq : S₁ = S₂) (hu' : u ∈ S₁.domain),
        S₁ ⟨u, hu'⟩ = S₂ ⟨u, heq ▸ hu'⟩ := by rintro S₁ _ rfl _; rfl
    exact haux hcl_eq hu
  have hξ_eig : ∃ hξ : ξ ∈ A.closure.domain, A.closure ⟨ξ, hξ⟩ = ((-1 : ℝ) : ℂ) • ξ := by
    refine ⟨hcl_dom ξ, ?_⟩
    rw [hcl_apply ξ (hcl_dom ξ), hBξ]
  have hsimple : Module.finrank ℂ (eigenspaceLinearPMap A.closure ((-1 : ℝ) : ℂ)) = 1 := by
    have heq : eigenspaceLinearPMap A.closure ((-1 : ℝ) : ℂ) = Submodule.span ℂ {ξ} := by
      apply le_antisymm
      · intro u hu
        obtain ⟨hu_dom, hu_eq⟩ := (mem_eigenspaceLinearPMap_iff _ _ _).mp hu
        have hBu : B u = (-1 : ℂ) • u := by
          simpa [hcl_apply u hu_dom] using hu_eq
        rw [hB_apply, neg_smul, show (-1 : ℂ) • u = -u by simp, neg_inj] at hBu
        exact Submodule.mem_span_singleton.mpr ⟨⟪ξ, u⟫_ℂ, hBu⟩
      · rw [Submodule.span_singleton_le_iff_mem, mem_eigenspaceLinearPMap_iff]; exact hξ_eig
    rw [heq, finrank_span_singleton hξ_ne]
  have hξ_even : IsEvenOnInterval 1 ξ := by
    rw [isEvenOnInterval_iff]; simp [ξ]
  refine ⟨dsupport_intervalFunDist_subset 1 _, rfl, hA_eq, hA_ess, hA_lb, hm1_mem, hm1_min,
    hm1_iso, hsimple, hξ_ne, hξ_eig, hξ_even, ?_⟩
  exact thm_main zero_lt_one (dsupport_intervalFunDist_subset 1 _)
    (intervalCutoff_eventuallyEq_one 1) rfl
    (fun α β ↦ (hA_eq α β).trans (quadFormTrigCutoff_intervalCutoff T zero_lt_one _ _).symm)
    hA_ess hm1_min ⟨1, zero_lt_one, hm1_iso⟩ hsimple hξ_ne hξ_eig hξ_even

/-- **Sharpness witness (`L = 1`, `T = 0`, `A = 0`)**: dropping simplicity of the isolated
minimum eigenvalue breaks `thm_main`: `A = 0` on `trigSubmodule 1` is essentially self-adjoint
with isolated minimum spectrum `{0}`, and `ξ = U₀ - (U₁ + U_{-1})` is a nonzero even
eigenfunction (`IsEvenOnInterval 1 ξ`), yet `fourierIcc 1 ξ (2π i) = 0` with
`(2π i).im = 2π ≠ 0`. -/
theorem zeroOp_not_thm_main_witness :
    let T : 𝓓'((⊤ : Opens ℝ), ℝ) := 0
    let H := Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
    let A : H →ₗ.[ℂ] H := (0 : H →ₗ[ℂ] H).toPMap (trigSubmodule 1)
    let ξ : H := basisULp 1 0 - (basisULp 1 1 + basisULp 1 (-1))
    let z₀ : ℂ := 2 * Real.pi * Complex.I
    Distribution.dsupport T ⊆ Set.Icc 0 1 ∧
      A.domain = trigSubmodule 1 ∧
      (∀ α β : A.domain, ⟪(α : H), A β⟫_ℂ = quadFormTrig T zero_lt_one α β) ∧
      A.IsEssentiallySelfAdjoint ∧
      (∃ γ : ℝ, A.HasLowerBound γ) ∧
      ((0 : ℝ) : ℂ) ∈ A.closure.spectrum ∧
      (∀ μ ∈ A.closure.spectrum, (0 : ℝ) ≤ μ.re) ∧
      (∀ μ ∈ A.closure.spectrum, μ ≠ ((0 : ℝ) : ℂ) → (0 : ℝ) + 1 ≤ μ.re) ∧
      Module.finrank ℂ (eigenspaceLinearPMap A.closure ((0 : ℝ) : ℂ)) ≠ 1 ∧
      ξ ≠ 0 ∧ (∃ hξ : ξ ∈ A.closure.domain, A.closure ⟨ξ, hξ⟩ = ((0 : ℝ) : ℂ) • ξ) ∧
      IsEvenOnInterval 1 ξ ∧
      fourierIcc 1 ξ z₀ = 0 ∧ z₀.im ≠ 0 := by
  intro T H A ξ z₀
  have hT_supp : Distribution.dsupport T ⊆ Set.Icc 0 1 := by
    have h0 : Distribution.dsupport (0 : 𝓓'((⊤ : Opens ℝ), ℝ)) = ∅ :=
      (Distribution.dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens ℝ), ℝ))).mpr rfl
    change Distribution.dsupport (0 : 𝓓'((⊤ : Opens ℝ), ℝ)) ⊆ Set.Icc 0 1
    rw [h0]; exact Set.empty_subset _
  have hA_eq : ∀ α β : A.domain, ⟪(α : H), A β⟫_ℂ = quadFormTrig T zero_lt_one α β := by
    intro α β
    let α' : trigSubmodule 1 := ⟨(α : H), (le_of_eq (LinearMap.toPMap_domain _ _)) α.2⟩
    let β' : trigSubmodule 1 := ⟨(β : H), (le_of_eq (LinearMap.toPMap_domain _ _)) β.2⟩
    change ⟪(α : H), A β⟫_ℂ = quadFormTrig T zero_lt_one α' β'
    have hlhs : ⟪(α : H), A β⟫_ℂ = 0 := by change ⟪(α : H), (0 : H)⟫_ℂ = 0; simp
    have hrhs : quadFormTrig T zero_lt_one α' β' = 0 := by
      rw [quadFormTrig_eq_sum]; simp [T, quadFormMatrix_def]
    rw [hlhs, hrhs]
  obtain ⟨hA_ess0, hcl_eq0⟩ :=
    closure_toPMap_trigSubmodule (B := (0 : H →L[ℂ] H)) (IsSelfAdjoint.zero _)
  have hA_ess : A.IsEssentiallySelfAdjoint := hA_ess0
  have hcl_eq : A.closure = (0 : H →L[ℂ] H).toLinearMap.toPMap ⊤ := hcl_eq0
  have hcl_dom (u : H) : u ∈ A.closure.domain := hcl_eq.symm ▸ trivial
  have hcl_apply : ∀ (u : H) (hu : u ∈ A.closure.domain),
      A.closure ⟨u, hu⟩ = (0 : H →L[ℂ] H) u := by
    intro u hu
    have haux : ∀ {S₁ S₂ : H →ₗ.[ℂ] H} (heq : S₁ = S₂) (hu' : u ∈ S₁.domain),
        S₁ ⟨u, hu'⟩ = S₂ ⟨u, heq ▸ hu'⟩ := by rintro S₁ _ rfl _; rfl
    exact haux hcl_eq hu
  have hA_lb : ∃ γ : ℝ, A.HasLowerBound γ := ⟨0, fun α ↦ by
    change 0 * ‖(α : H)‖ ^ 2 ≤ (⟪(α : H), (0 : H)⟫_ℂ).re; simp⟩
  have hspec_eq : A.closure.spectrum = {(0 : ℂ)} := by
    rw [hcl_eq, ContinuousLinearMap.spectrum_toPMap_top (0 : H →L[ℂ] H)]
    have : Nontrivial H := ⟨⟨basisULp 1 0, 0, (orthonormal_basisULp zero_lt_one).ne_zero 0⟩⟩
    exact spectrum.zero_eq
  have h0_mem : ((0 : ℝ) : ℂ) ∈ A.closure.spectrum := by rw [hspec_eq]; simp
  have h0_min : ∀ μ ∈ A.closure.spectrum, (0 : ℝ) ≤ μ.re := by
    intro μ hμ; rw [hspec_eq, Set.mem_singleton_iff] at hμ; subst hμ; simp
  have h0_iso : ∀ μ ∈ A.closure.spectrum, μ ≠ ((0 : ℝ) : ℂ) → (0 : ℝ) + 1 ≤ μ.re := by
    intro μ hμ hne; rw [hspec_eq, Set.mem_singleton_iff] at hμ
    exact absurd hμ (by simpa using hne)
  have hnot_simple : Module.finrank ℂ (eigenspaceLinearPMap A.closure ((0 : ℝ) : ℂ)) ≠ 1 := by
    have heig_top : eigenspaceLinearPMap A.closure ((0 : ℝ) : ℂ) = ⊤ := by
      rw [eq_top_iff]; intro u _; rw [mem_eigenspaceLinearPMap_iff]
      refine ⟨hcl_dom u, ?_⟩
      rw [hcl_apply u (hcl_dom u)]; simp
    intro hfin1; rw [heig_top, finrank_top] at hfin1
    have : Module.Finite ℂ H := Module.finite_of_finrank_pos (by omega)
    have hli := (orthonormal_basisULp zero_lt_one).linearIndependent.comp
      (fun i : Fin 2 ↦ (i : ℤ)) (fun a b h ↦ Fin.ext (by dsimp only at h; omega))
    have hle2 : 2 ≤ Module.finrank ℂ H := by simpa using hli.fintype_card_le_finrank
    omega
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have horth := orthonormal_iff_ite.mp (orthonormal_basisULp zero_lt_one)
    have hinner0 : ⟪basisULp 1 0, ξ⟫_ℂ = 1 := by
      dsimp only [ξ]
      rw [inner_sub_right, inner_add_right, horth 0 0, horth 0 1, horth 0 (-1)]
      simp
    rw [h0, inner_zero_right] at hinner0; exact one_ne_zero hinner0.symm
  have hξ_eig : ∃ hξ : ξ ∈ A.closure.domain, A.closure ⟨ξ, hξ⟩ = ((0 : ℝ) : ℂ) • ξ := by
    refine ⟨hcl_dom ξ, ?_⟩
    rw [hcl_apply ξ (hcl_dom ξ)]; simp
  have hξ_even : IsEvenOnInterval 1 ξ := by
    rw [isEvenOnInterval_iff]; dsimp only [ξ]
    rw [map_sub, map_add, evenReflectLp_basisULp zero_lt_one 0,
      evenReflectLp_basisULp zero_lt_one 1, evenReflectLp_basisULp zero_lt_one (-1)]
    simp only [neg_zero, neg_neg, add_comm]
  have hz₀_im : z₀.im ≠ 0 := by simp [z₀, Real.pi_ne_zero]
  have hgrid_ne : ∀ n : ℤ, z₀ ≠ 2 * Real.pi * n := fun n heq ↦ hz₀_im (by rw [heq]; simp)
  have hf0 : fourierIcc 1 ξ z₀ = 0 := by
    have hξ_ae : (ξ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        fun x ↦ basisU 1 0 x - (basisU 1 1 x + basisU 1 (-1) x) := by
      filter_upwards [Lp.coeFn_sub (basisULp 1 0) (basisULp 1 1 + basisULp 1 (-1)),
        Lp.coeFn_add (basisULp 1 1) (basisULp 1 (-1)), coeFn_basisULp 1 0, coeFn_basisULp 1 1,
        coeFn_basisULp 1 (-1)] with x hs ha h0 h1 hm1
      rw [hs, Pi.sub_apply, ha, Pi.add_apply, h0, h1, hm1]
    rw [fourierIcc_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ x in (0 : ℝ)..1, (ξ : ℝ → ℂ) x * Complex.exp (-Complex.I * z₀ * x) =
        ∫ x in (0 : ℝ)..1, (Complex.exp (2 * Real.pi * Complex.I * (0 : ℤ) * x / 1) -
          (Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * x / 1) +
            Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * x / 1))) *
          Complex.exp (-Complex.I * z₀ * x) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_imp_of_ae_restrict hξ_ae] with x hbx hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      rw [hbx (Set.Ioc_subset_Icc_self hx), basisU_of_mem 0 (Set.Ioc_subset_Icc_self hx),
        basisU_of_mem 1 (Set.Ioc_subset_Icc_self hx),
        basisU_of_mem (-1) (Set.Ioc_subset_Icc_self hx)]
      simp
    have he (k : ℤ) : IntervalIntegrable (fun x : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * k * x / 1) * Complex.exp (-Complex.I * z₀ * x))
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [hcongr]
    simp_rw [sub_mul, add_mul]
    rw [intervalIntegral.integral_sub (he 0) ((he 1).add (he (-1))),
      intervalIntegral.integral_add (he 1) (he (-1)),
      show ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (0 : ℤ) * x / 1) *
          Complex.exp (-Complex.I * z₀ * x) =
        2 * Complex.exp (-Complex.I * z₀ / 2) * Complex.sin (z₀ / 2) / z₀ by
        simpa using intervalIntegral_exp_fourier_ne zero_lt_one 0 (by simpa using hgrid_ne 0),
      show ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * x / 1) *
          Complex.exp (-Complex.I * z₀ * x) =
        2 * Complex.exp (-Complex.I * z₀ / 2) * Complex.sin (z₀ / 2) / (z₀ - 2 * Real.pi) by
        simpa using intervalIntegral_exp_fourier_ne zero_lt_one 1 (by simpa using hgrid_ne 1),
      show ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * x / 1) *
          Complex.exp (-Complex.I * z₀ * x) =
        2 * Complex.exp (-Complex.I * z₀ / 2) * Complex.sin (z₀ / 2) / (z₀ + 2 * Real.pi) by
        simpa [sub_neg_eq_add] using
          intervalIntegral_exp_fourier_ne zero_lt_one (-1) (by simpa using hgrid_ne (-1))]
    have hz0 : z₀ ≠ 0 := by simp [z₀, Real.pi_ne_zero, Complex.I_ne_zero]
    have hz1 : z₀ - 2 * Real.pi ≠ 0 := sub_ne_zero.mpr (by simpa using hgrid_ne 1)
    have hz_1 : z₀ + 2 * Real.pi ≠ 0 := by
      rw [← sub_neg_eq_add]
      exact sub_ne_zero.mpr (by simpa using hgrid_ne (-1))
    have hnum : (z₀ - 2 * Real.pi) * (z₀ + 2 * Real.pi) - z₀ * ((z₀ + 2 * Real.pi) +
        (z₀ - 2 * Real.pi)) = 0 := by
      have hz2 : z₀ ^ 2 = -4 * Real.pi ^ 2 := by
        dsimp only [z₀]; calc (2 * (Real.pi : ℂ) * Complex.I) ^ 2
            = 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 := by ring
          _ = -4 * (Real.pi : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      linear_combination -hz2
    calc 2 * Complex.exp (-Complex.I * z₀ / 2) * Complex.sin (z₀ / 2) / z₀ -
          (2 * Complex.exp (-Complex.I * z₀ / 2) * Complex.sin (z₀ / 2) / (z₀ - 2 * Real.pi) +
            2 * Complex.exp (-Complex.I * z₀ / 2) * Complex.sin (z₀ / 2) / (z₀ + 2 * Real.pi))
        = (2 * Complex.exp (-Complex.I * z₀ / 2) * Complex.sin (z₀ / 2)) *
            (((z₀ - 2 * Real.pi) * (z₀ + 2 * Real.pi) - z₀ * ((z₀ + 2 * Real.pi) +
              (z₀ - 2 * Real.pi))) / (z₀ * (z₀ - 2 * Real.pi) * (z₀ + 2 * Real.pi))) := by
          field_simp [hz0, hz1, hz_1]
      _ = 0 := by rw [hnum, zero_div, mul_zero]
  exact ⟨hT_supp, rfl, hA_eq, hA_ess, hA_lb, h0_mem, h0_min, h0_iso, hnot_simple,
    hξ_ne, hξ_eig, hξ_even, hf0, hz₀_im⟩

end Witnesses

end Papers.arxiv_2511_23257
