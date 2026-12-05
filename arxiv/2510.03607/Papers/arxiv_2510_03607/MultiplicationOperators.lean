module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobi David Olabiyi, "Multiplication
   Operator Semigroups on Banach lattice valued continuous function spaces", arXiv:2510.03607,
   https://arxiv.org/abs/2510.03607. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Cocompact.Density
public import Papers.arxiv_2510_03607.Defs

import PaperLib.Topology.ContinuousMap.Cocompact.Order
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Spectral, Boundedness, and Closedness Properties of Multiplication Operators

This module formalizes Proposition `\ref{prop:mop1}` (i)–(iv) of Olabiyi (2025), *Multiplication
Operator Semigroups on Banach lattice valued continuous function spaces* (`arXiv:2510.03607`):

1. **Bump tensors and compactly supported cutoffs**: `bumpTensor`,
   `bumpTensor_mem_multOpDomain_of_eq_zero_outside_compact`, `exists_bump_apply_eq_one_of_isOpen`,
   and `exists_bump_apply_eq_one`.
2. **Closedness and dense domain**: `compactlySupported_mem_multOpDomain`, `dense_multOpDomain`,
   `topologicalClosure_multOpDomain`, and `isClosed_multOp`.
3. **Boundedness and operator norm**: `multOp_bounded_iff`, `multOp_domain_eq_top_iff`,
   `multOp_eq_toPMap_top_iff`, `multOp_eq_multOpCLM_iff`, `norm_multOpCLM_eq`, and
   `norm_multOpCLM_eq_iSup`.
4. **Bounded inverse characterization**: `HasBoundedInverse`, `hasBoundedInverse_multOp_iff`, and
   `eq_multOpCLM_of_hasBoundedInverse`.
5. **Resolvent set and spectrum**: `mem_resolventSet_multOp_iff`,
   `mem_resolventSet_multOp_iff_centre`, `resolventSet_multOp_eq`, `spectrum_multOp_eq`,
   `spectrum_multOp_eq_centre`, `pointwiseResolvent`, `resolvent_multOp_eq_multOpCLM`, and
   `resolvent_multOp_apply`.

## Main declarations

- `Papers.arxiv_2510_03607.bumpTensor`
- `Papers.arxiv_2510_03607.compactlySupported_mem_multOpDomain`,
  `Papers.arxiv_2510_03607.dense_multOpDomain`,
  `Papers.arxiv_2510_03607.topologicalClosure_multOpDomain`,
  `Papers.arxiv_2510_03607.isClosed_multOp`
- `Papers.arxiv_2510_03607.multOp_bounded_iff`,
  `Papers.arxiv_2510_03607.multOp_domain_eq_top_iff`,
  `Papers.arxiv_2510_03607.multOp_eq_toPMap_top_iff`,
  `Papers.arxiv_2510_03607.multOp_eq_multOpCLM_iff`,
  `Papers.arxiv_2510_03607.norm_multOpCLM_eq`,
  `Papers.arxiv_2510_03607.norm_multOpCLM_eq_iSup`
- `Papers.arxiv_2510_03607.HasBoundedInverse`,
  `Papers.arxiv_2510_03607.hasBoundedInverse_multOp_iff`,
  `Papers.arxiv_2510_03607.eq_multOpCLM_of_hasBoundedInverse`
- `Papers.arxiv_2510_03607.mem_resolventSet_multOp_iff`,
  `Papers.arxiv_2510_03607.mem_resolventSet_multOp_iff_centre`,
  `Papers.arxiv_2510_03607.resolventSet_multOp_eq`,
  `Papers.arxiv_2510_03607.spectrum_multOp_eq`,
  `Papers.arxiv_2510_03607.spectrum_multOp_eq_centre`,
  `Papers.arxiv_2510_03607.pointwiseResolvent`,
  `Papers.arxiv_2510_03607.resolvent_multOp_eq_multOpCLM`,
  `Papers.arxiv_2510_03607.resolvent_multOp_apply`

## Source correspondence

- `main.tex`:
  - Proposition `\ref{prop:mop1}` (i) (`main.tex:263, 281-288`):
    `compactlySupported_mem_multOpDomain`, `dense_multOpDomain`,
    `topologicalClosure_multOpDomain`, `isClosed_multOp`.
  - Proposition `\ref{prop:mop1}` (ii) (`main.tex:265-266, 289-301`): `multOp_bounded_iff`,
    `multOp_domain_eq_top_iff`, `multOp_eq_toPMap_top_iff`, `multOp_eq_multOpCLM_iff`,
    `norm_multOpCLM_eq`, `norm_multOpCLM_eq_iSup`.
  - Proposition `\ref{prop:mop1}` (iii) (`main.tex:268-270, 305-319`): `HasBoundedInverse`,
    `hasBoundedInverse_multOp_iff`, `eq_multOpCLM_of_hasBoundedInverse`.
  - Proposition `\ref{prop:mop1}` (iv) (`main.tex:271-274, 321-327`):
    `mem_resolventSet_multOp_iff`, `mem_resolventSet_multOp_iff_centre`,
    `resolventSet_multOp_eq`, `spectrum_multOp_eq`, `spectrum_multOp_eq_centre`,
    `pointwiseResolvent`, `resolvent_multOp_eq_multOpCLM`, `resolvent_multOp_apply`.

## Formalization Notes

None for Proposition `\ref{prop:mop1}`.
-/

public section

noncomputable section

open ComplexBanachLattice Filter Set Topology
open scoped CompactlySupported ZeroAtInfty

universe u v

namespace Papers.arxiv_2510_03607

/-! ### Elementary Tensors and Bump Functions -/

section BumpTensor

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Elementary tensor $f \otimes z \in C_0(\Omega, E)$ defined by $(f \otimes z)(x) := f(x) z$. -/
def bumpTensor (f : C₀(Ω, ℂ)) (z : E) : C₀(Ω, E) where
  toFun x := f x • z
  continuous_toFun := (map_continuous f).smul continuous_const
  zero_at_infty' := by
    simpa only [zero_smul] using (zero_at_infty f).smul_const z

/-- Definitional unfolding of `bumpTensor`. -/
lemma bumpTensor_def (f : C₀(Ω, ℂ)) (z : E) :
    (bumpTensor f z : Ω → E) = fun x ↦ f x • z := (rfl)

@[simp]
theorem bumpTensor_apply (f : C₀(Ω, ℂ)) (z : E) (x : Ω) :
    bumpTensor f z x = f x • z := (rfl)

/-- Norm bound `‖bumpTensor f z‖ ≤ ‖f‖ * ‖z‖`. -/
theorem norm_bumpTensor_le (f : C₀(Ω, ℂ)) (z : E) :
    ‖bumpTensor f z‖ ≤ ‖f‖ * ‖z‖ := by
  refine (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg z))).mpr
    fun x ↦ ?_
  rw [bumpTensor_apply, norm_smul]
  exact mul_le_mul_of_nonneg_right (ZeroAtInftyContinuousMap.norm_coe_le_norm f x)
    (norm_nonneg z)

end BumpTensor

section BumpDomain

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- An elementary tensor `bumpTensor f z` whose scalar factor vanishes outside a compact set
belongs to `multOpDomain φ`. -/
theorem bumpTensor_mem_multOpDomain_of_eq_zero_outside_compact
    (φ : C(Ω, CentreSOT E)) {f : C₀(Ω, ℂ)} (z : E)
    (hf : ∃ K : Set Ω, IsCompact K ∧ ∀ x ∉ K, f x = 0) :
    bumpTensor f z ∈ multOpDomain φ := by
  obtain ⟨K, hK_comp, hK_zero⟩ := hf
  rw [mem_multOpDomain_iff]
  refine (tendsto_const_nhds (x := (0 : E))).congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
  exact ⟨Kᶜ, mem_cocompact.mpr ⟨K, hK_comp, Subset.rfl⟩, fun x hx ↦ by
    simp only [bumpTensor_apply, hK_zero x hx, zero_smul, map_zero]⟩

end BumpDomain

section BumpNorm

variable {Ω : Type v} [TopologicalSpace Ω]

private lemma norm_ofRealLI_le_one_of_Icc {u : C₀(Ω, ℝ)} (hu : ∀ y : Ω, u y ∈ Icc (0 : ℝ) 1) :
    ‖ZeroAtInftyContinuousMap.ofRealLI Ω ℂ u‖ ≤ 1 := by
  rw [(ZeroAtInftyContinuousMap.ofRealLI Ω ℂ).norm_map]
  refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hu y).1]
  exact (hu y).2

end BumpNorm

section BumpExistence

variable {Ω : Type v} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [T2Space Ω]

/-- Given an open neighborhood `V` of `x` in a locally compact Hausdorff space `Ω`, there exists
a real function `u ∈ C₀(Ω, ℝ)` taking values in `[0, 1]` with `u x = 1`, vanishing outside `V`,
and vanishing outside some compact set. -/
theorem exists_bump_apply_eq_one_of_isOpen {x : Ω} {V : Set Ω}
    (hV : IsOpen V) (hx : x ∈ V) :
    ∃ u : C₀(Ω, ℝ), u x = 1 ∧ (∀ y : Ω, u y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∉ V, u y = 0) ∧ ∃ K : Set Ω, IsCompact K ∧ ∀ y ∉ K, u y = 0 := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x
  obtain ⟨W, hWK, hW_open, hxW⟩ := mem_nhds_iff.mp hK_nhds
  obtain ⟨u, hux, hu_out, hu_Icc⟩ :=
    ZeroAtInftyContinuousMap.exists_apply_eq_one_of_isOpen (hV.inter hW_open) ⟨hx, hxW⟩
  exact ⟨u, hux, hu_Icc, fun y hyV ↦ hu_out y fun hy ↦ hyV hy.1,
    K, hK_comp, fun y hyK ↦ hu_out y fun hy ↦ hyK (hWK hy.2)⟩

/-- At every point `x` of a locally compact Hausdorff space `Ω`, there exists `u ∈ C₀(Ω, ℝ)`
taking values in `[0, 1]` with `u x = 1` and vanishing outside a compact set. -/
theorem exists_bump_apply_eq_one (x : Ω) :
    ∃ u : C₀(Ω, ℝ), u x = 1 ∧ (∀ y : Ω, u y ∈ Icc (0 : ℝ) 1) ∧
      ∃ K : Set Ω, IsCompact K ∧ ∀ y ∉ K, u y = 0 := by
  obtain ⟨u, hux, hu_Icc, -, K, hK_comp, hu_K⟩ :=
    exists_bump_apply_eq_one_of_isOpen isOpen_univ (mem_univ x)
  exact ⟨u, hux, hu_Icc, K, hK_comp, hu_K⟩

end BumpExistence

/-! ### Closedness and Dense Domain (`prop:mop1` (i)) -/

section ClosedAndCompactDomain

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- Every compactly supported continuous function `g : C_c(Ω, E)` lies in `(multOp φ).domain`. -/
theorem compactlySupported_mem_multOpDomain (φ : C(Ω, CentreSOT E)) (g : C_c(Ω, E)) :
    g.toZeroAtInfty ∈ (multOp φ).domain := by
  rw [multOp_domain, mem_multOpDomain_iff]
  refine (tendsto_const_nhds (x := (0 : E))).congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
  refine ⟨(tsupport (g : Ω → E))ᶜ,
    mem_cocompact.mpr ⟨tsupport (g : Ω → E), g.hasCompactSupport, Subset.rfl⟩,
    fun x hx ↦ ?_⟩
  have hgx : g x = 0 := Function.notMem_support.mp fun h ↦ hx (subset_tsupport (g : Ω → E) h)
  simp only [CompactlySupportedContinuousMap.toZeroAtInfty_apply, hgx, map_zero]

/-- The multiplication operator `multOp φ` is a closed unbounded linear operator on
`C₀(Ω, E)`. -/
theorem isClosed_multOp (φ : C(Ω, CentreSOT E)) : (multOp φ).IsClosed := by
  rw [LinearPMap.IsClosed, ← isSeqClosed_iff_isClosed]
  intro u ⟨s, s₀⟩ hu hlim
  have h1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 s) :=
    (continuous_fst.continuousAt.tendsto).comp hlim
  have h2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 s₀) :=
    (continuous_snd.continuousAt.tendsto).comp hlim
  have hpt : ∀ x : Ω, ((φ x).toCentre : E →L[ℂ] E) (s x) = s₀ x := fun x ↦ by
    have h1x : Tendsto (fun n ↦ (u n).1 x) atTop (𝓝 (s x)) := by
      simpa only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply] using
        ((ZeroAtInftyContinuousMap.evalCLM ℂ x).continuous.tendsto s).comp h1
    have h2x : Tendsto (fun n ↦ (u n).2 x) atTop (𝓝 (s₀ x)) := by
      simpa only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply] using
        ((ZeroAtInftyContinuousMap.evalCLM ℂ x).continuous.tendsto s₀).comp h2
    have hφx : Tendsto (fun n ↦ ((φ x).toCentre : E →L[ℂ] E) ((u n).1 x)) atTop
        (𝓝 (((φ x).toCentre : E →L[ℂ] E) (s x))) :=
      (((φ x).toCentre : E →L[ℂ] E).continuous.tendsto (s x)).comp h1x
    have heq : (fun n ↦ ((φ x).toCentre : E →L[ℂ] E) ((u n).1 x)) = fun n ↦ (u n).2 x := by
      ext n
      obtain ⟨v, hv1, hv2⟩ := (LinearPMap.mem_graph_iff _).mp (hu n)
      calc ((φ x).toCentre : E →L[ℂ] E) ((u n).1 x)
          = ((φ x).toCentre : E →L[ℂ] E) ((v : C₀(Ω, E)) x) := by rw [hv1]
        _ = (multOp φ v) x := (multOp_apply φ v x).symm
        _ = (u n).2 x := by rw [hv2]
    rw [heq] at hφx
    exact tendsto_nhds_unique hφx h2x
  have hs_dom : s ∈ (multOp φ).domain := by
    rw [multOp_domain, mem_multOpDomain_iff]
    simpa only [hpt] using zero_at_infty s₀
  refine (LinearPMap.mem_graph_iff _).mpr ⟨⟨s, hs_dom⟩, rfl, ?_⟩
  ext x
  rw [multOp_apply]
  exact hpt x

end ClosedAndCompactDomain

section DenseDomain

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [T2Space Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- When `Ω` is locally compact and Hausdorff, `multOp φ` is densely defined on `C₀(Ω, E)`. -/
theorem dense_multOpDomain (φ : C(Ω, CentreSOT E)) :
    Dense ((multOp φ).domain : Set C₀(Ω, E)) := by
  have hsub :
      Set.range (CompactlySupportedContinuousMap.toZeroAtInfty : C_c(Ω, E) → C₀(Ω, E)) ⊆
        ((multOp φ).domain : Set C₀(Ω, E)) := by
    rintro _ ⟨g, rfl⟩
    exact compactlySupported_mem_multOpDomain φ g
  exact (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := Ω) (E := E)).mono hsub

/-- The topological closure of `(multOp φ).domain` in `C₀(Ω, E)` is the whole space `⊤`. -/
theorem topologicalClosure_multOpDomain (φ : C(Ω, CentreSOT E)) :
    (multOp φ).domain.topologicalClosure = ⊤ :=
  SetLike.coe_injective (by
    simp only [Submodule.topologicalClosure_coe, (dense_multOpDomain φ).closure_eq,
      Submodule.top_coe])

end DenseDomain

/-! ### Boundedness Characterization and Operator Norm (`prop:mop1` (ii)) -/

section Boundedness

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [T2Space Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- `multOp φ` is bounded on its domain if and only if `φ` is uniformly operator-norm bounded on
`Ω`. -/
theorem multOp_bounded_iff (φ : C(Ω, CentreSOT E)) :
    (∃ C : ℝ, ∀ s : (multOp φ).domain, ‖multOp φ s‖ ≤ C * ‖(s : C₀(Ω, E))‖) ↔
      ∃ C : ℝ, ∀ x : Ω, ‖((φ x).toCentre : E →L[ℂ] E)‖ ≤ C := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, fun x ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right C 0) fun z ↦ ?_
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [map_zero, norm_zero, mul_zero, le_rfl]
    · obtain ⟨u, hux, hu_Icc, K, hK_comp, hu_K⟩ := exists_bump_apply_eq_one x
      let f : C₀(Ω, ℂ) := ZeroAtInftyContinuousMap.ofRealLI Ω ℂ u
      have hfK : ∀ y ∉ K, f y = 0 := fun y hy ↦ by
        simp [f, ZeroAtInftyContinuousMap.ofRealLI_apply, hu_K y hy]
      have hs_dom : bumpTensor f z ∈ (multOp φ).domain := by
        rw [multOp_domain]
        exact bumpTensor_mem_multOpDomain_of_eq_zero_outside_compact φ z ⟨K, hK_comp, hfK⟩
      have hfx : f x = 1 := by simp [f, ZeroAtInftyContinuousMap.ofRealLI_apply, hux]
      have hf_norm : ‖f‖ ≤ 1 := norm_ofRealLI_le_one_of_Icc hu_Icc
      have hs_norm_le : ‖bumpTensor f z‖ ≤ ‖z‖ :=
        (norm_bumpTensor_le f z).trans (mul_le_of_le_one_left (norm_nonneg z) hf_norm)
      have hz_le_s : ‖z‖ ≤ ‖bumpTensor f z‖ := by
        have hval : bumpTensor f z x = z := by simp [bumpTensor_apply, hfx]
        simpa only [hval] using ZeroAtInftyContinuousMap.norm_coe_le_norm (bumpTensor f z) x
      have hs_pos : 0 < ‖bumpTensor f z‖ := lt_of_lt_of_le (norm_pos_iff.mpr hz) hz_le_s
      have hmult := hC ⟨bumpTensor f z, hs_dom⟩
      have hC_nonneg : 0 ≤ C := by
        have h0 : 0 ≤ C * ‖bumpTensor f z‖ := (norm_nonneg _).trans hmult
        exact nonneg_of_mul_nonneg_left h0 hs_pos
      calc ‖((φ x).toCentre : E →L[ℂ] E) z‖
          = ‖(multOp φ ⟨bumpTensor f z, hs_dom⟩) x‖ := by
            simp [multOp_apply, bumpTensor_apply, hfx]
        _ ≤ ‖multOp φ ⟨bumpTensor f z, hs_dom⟩‖ :=
            ZeroAtInftyContinuousMap.norm_coe_le_norm _ x
        _ ≤ C * ‖bumpTensor f z‖ := hmult
        _ ≤ (max C 0) * ‖z‖ := mul_le_mul (le_max_left C 0) hs_norm_le (norm_nonneg _)
            (le_max_right C 0)
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, fun s ↦ ?_⟩
    refine (ZeroAtInftyContinuousMap.norm_le
      (mul_nonneg (le_max_right C 0) (norm_nonneg (s : C₀(Ω, E))))).mpr fun x ↦ ?_
    calc ‖(multOp φ s) x‖
        = ‖((φ x).toCentre : E →L[ℂ] E) ((s : C₀(Ω, E)) x)‖ := by rw [multOp_apply]
      _ ≤ ‖((φ x).toCentre : E →L[ℂ] E)‖ * ‖(s : C₀(Ω, E)) x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (max C 0) * ‖(s : C₀(Ω, E))‖ :=
          mul_le_mul ((hC x).trans (le_max_left C 0))
            (ZeroAtInftyContinuousMap.norm_coe_le_norm (s : C₀(Ω, E)) x)
            (norm_nonneg _) (le_max_right C 0)

/-- `multOp φ` extends to a bounded linear operator on all of `C₀(Ω, E)` if and only if `φ` is
uniformly operator-norm bounded on `Ω`. -/
theorem multOp_eq_toPMap_top_iff (φ : C(Ω, CentreSOT E)) :
    (∃ T : C₀(Ω, E) →L[ℂ] C₀(Ω, E),
        (T : C₀(Ω, E) →ₗ[ℂ] C₀(Ω, E)).toPMap ⊤ = multOp φ) ↔
      ∃ C : ℝ, ∀ x : Ω, ‖((φ x).toCentre : E →L[ℂ] E)‖ ≤ C := by
  constructor
  · rintro ⟨T, hT⟩
    refine (multOp_bounded_iff φ).mp ⟨‖T‖, fun s ↦ ?_⟩
    have heq : T (s : C₀(Ω, E)) = multOp φ s := by
      have hd : (T : C₀(Ω, E) →ₗ[ℂ] C₀(Ω, E)).toPMap ⊤ ⟨(s : C₀(Ω, E)), Submodule.mem_top⟩ =
          multOp φ s :=
        (LinearPMap.dExt_iff.mp hT).2 rfl
      exact (LinearMap.toPMap_apply (T : C₀(Ω, E) →ₗ[ℂ] C₀(Ω, E)) ⊤
        ⟨(s : C₀(Ω, E)), Submodule.mem_top⟩).symm.trans hd
    rw [← heq]
    exact T.le_opNorm (s : C₀(Ω, E))
  · intro hbdd
    let ψ : CbCentreSOT Ω E := ⟨φ, hbdd⟩
    exact ⟨multOpCLM ψ, multOpCLM_eq_toPMap ψ⟩

/-- By the closed graph theorem, `(multOp φ).domain = ⊤` if and only if `φ` is uniformly
operator-norm bounded on `Ω`. -/
theorem multOp_domain_eq_top_iff (φ : C(Ω, CentreSOT E)) :
    (multOp φ).domain = ⊤ ↔ ∃ C : ℝ, ∀ x : Ω, ‖((φ x).toCentre : E →L[ℂ] E)‖ ≤ C := by
  constructor
  · intro hdom
    let : CompleteSpace E := ComplexBanachLattice.completeSpace E
    let L : C₀(Ω, E) →ₗ[ℂ] C₀(Ω, E) :=
      { toFun s := multOp φ ⟨s, hdom.symm ▸ Submodule.mem_top⟩
        map_add' s₁ s₂ := by
          have h1 : (⟨s₁ + s₂, hdom.symm ▸ Submodule.mem_top⟩ : (multOp φ).domain) =
              ⟨s₁, hdom.symm ▸ Submodule.mem_top⟩ + ⟨s₂, hdom.symm ▸ Submodule.mem_top⟩ := rfl
          rw [h1, LinearPMap.map_add]
        map_smul' c s := by
          have h1 : (⟨c • s, hdom.symm ▸ Submodule.mem_top⟩ : (multOp φ).domain) =
              c • ⟨s, hdom.symm ▸ Submodule.mem_top⟩ := rfl
          rw [h1, LinearPMap.map_smul, RingHom.id_apply] }
    have hgraph : (L.graph : Set (C₀(Ω, E) × C₀(Ω, E))) =
        ((multOp φ).graph : Set (C₀(Ω, E) × C₀(Ω, E))) := by
      ext ⟨s, y⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearPMap.mem_graph_iff]
      constructor
      · intro hy
        exact ⟨⟨s, hdom.symm ▸ Submodule.mem_top⟩, rfl, hy.symm⟩
      · rintro ⟨⟨s', hs'⟩, hss', hy⟩
        subst hss'
        simpa only [L, LinearMap.coe_mk, AddHom.coe_mk] using hy.symm
    have hL_closed : IsClosed (L.graph : Set (C₀(Ω, E) × C₀(Ω, E))) := by
      rw [hgraph]
      exact isClosed_multOp φ
    let T : C₀(Ω, E) →L[ℂ] C₀(Ω, E) := ContinuousLinearMap.ofIsClosedGraph hL_closed
    refine (multOp_eq_toPMap_top_iff φ).mp ⟨T, ?_⟩
    refine LinearPMap.dExt (by simp only [LinearMap.toPMap_domain, hdom]) ?_
    rintro ⟨s, hs⟩ ⟨s', hs'⟩ hss'
    dsimp only at hss'
    subst hss'
    refine (LinearMap.toPMap_apply (T : C₀(Ω, E) →ₗ[ℂ] C₀(Ω, E)) ⊤
      ⟨s, Submodule.mem_top⟩).trans ?_
    change T s = multOp φ ⟨s, hs'⟩
    rw [ContinuousLinearMap.coeFn_ofIsClosedGraph]
    rfl
  · intro hbdd
    obtain ⟨T, hT⟩ := (multOp_eq_toPMap_top_iff φ).mpr hbdd
    simpa only [LinearMap.toPMap_domain] using (congrArg LinearPMap.domain hT).symm

/-- The operator norm of `multOpCLM φ` equals `‖φ‖` in `CbCentreSOT Ω E`. -/
theorem norm_multOpCLM_eq (φ : CbCentreSOT Ω E) : ‖multOpCLM φ‖ = ‖φ‖ := by
  refine le_antisymm (multOpCLM_norm_le φ) ?_
  refine (CbCentreSOT.norm_le (norm_nonneg (multOpCLM φ))).mpr fun x ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  obtain ⟨f, hfx, hf_norm⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one (𝕜 := ℂ) x
  let s : C₀(Ω, E) := bumpTensor f z
  have hs_norm : ‖s‖ ≤ ‖z‖ :=
    (norm_bumpTensor_le f z).trans (mul_le_of_le_one_left (norm_nonneg z) hf_norm)
  calc ‖(φ x : E →L[ℂ] E) z‖
      = ‖multOpCLM φ s x‖ := by simp [s, multOpCLM_apply, bumpTensor_apply, hfx]
    _ ≤ ‖multOpCLM φ s‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm _ x
    _ ≤ ‖multOpCLM φ‖ * ‖s‖ := (multOpCLM φ).le_opNorm s
    _ ≤ ‖multOpCLM φ‖ * ‖z‖ := mul_le_mul_of_nonneg_left hs_norm (norm_nonneg _)

/-- Supremum formula `‖multOpCLM φ‖ = ⨆ x : Ω, ‖(φ x : E →L[ℂ] E)‖`. -/
theorem norm_multOpCLM_eq_iSup (φ : CbCentreSOT Ω E) :
    ‖multOpCLM φ‖ = ⨆ x : Ω, ‖(φ x : E →L[ℂ] E)‖ := by
  rw [norm_multOpCLM_eq, CbCentreSOT.norm_eq_iSup]

end Boundedness

section BoundednessCLM

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- `multOp φ` is induced by a `ψ : CbCentreSOT Ω E` via `multOpCLM ψ` if and only if `φ` is
uniformly operator-norm bounded on `Ω`. -/
theorem multOp_eq_multOpCLM_iff (φ : C(Ω, CentreSOT E)) :
    (∃ ψ : CbCentreSOT Ω E, ψ.toContinuousMap = φ ∧
        ((multOpCLM ψ : C₀(Ω, E) →L[ℂ] C₀(Ω, E)) : C₀(Ω, E) →ₗ[ℂ] C₀(Ω, E)).toPMap ⊤ =
          multOp φ) ↔
      ∃ C : ℝ, ∀ x : Ω, ‖((φ x).toCentre : E →L[ℂ] E)‖ ≤ C := by
  constructor
  · rintro ⟨ψ, hψ, _⟩
    obtain ⟨C, _, hC⟩ := ψ.bounded
    refine ⟨C, fun x ↦ ?_⟩
    simpa only [← hψ, CbCentreSOT.coe_toContinuousMap] using hC x
  · intro hbdd
    let ψ : CbCentreSOT Ω E := ⟨φ, hbdd⟩
    exact ⟨ψ, rfl, multOpCLM_eq_toPMap ψ⟩

end BoundednessCLM

/-! ### Bounded Inverse Characterization (`prop:mop1` (iii)) -/

section BoundedInverseDef

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Predicate expressing that a bounded linear operator `T : C₀(Ω, E) →L[ℂ] C₀(Ω, E)` is a
two-sided bounded inverse of an unbounded operator `A : C₀(Ω, E) →ₗ.[ℂ] C₀(Ω, E)`. -/
def HasBoundedInverse (A : C₀(Ω, E) →ₗ.[ℂ] C₀(Ω, E)) (T : C₀(Ω, E) →L[ℂ] C₀(Ω, E)) : Prop :=
  (∀ g : C₀(Ω, E), ∃ hg : T g ∈ A.domain, A ⟨T g, hg⟩ = g) ∧ ∀ s : A.domain, T (A s) = s

/-- Definitional unfolding of `HasBoundedInverse`. -/
lemma hasBoundedInverse_def (A : C₀(Ω, E) →ₗ.[ℂ] C₀(Ω, E)) (T : C₀(Ω, E) →L[ℂ] C₀(Ω, E)) :
    HasBoundedInverse A T ↔
      (∀ g : C₀(Ω, E), ∃ hg : T g ∈ A.domain, A ⟨T g, hg⟩ = g) ∧
        ∀ s : A.domain, T (A s) = s :=
  Iff.rfl

@[simp]
theorem hasBoundedInverse_iff (A : C₀(Ω, E) →ₗ.[ℂ] C₀(Ω, E)) (T : C₀(Ω, E) →L[ℂ] C₀(Ω, E)) :
    HasBoundedInverse A T ↔
      (∀ g : C₀(Ω, E), ∃ hg : T g ∈ A.domain, A ⟨T g, hg⟩ = g) ∧
        ∀ s : A.domain, T (A s) = s :=
  Iff.rfl

/-- Any two bounded inverses of an unbounded operator `A` coincide. -/
theorem hasBoundedInverse_unique {A : C₀(Ω, E) →ₗ.[ℂ] C₀(Ω, E)}
    {T₁ T₂ : C₀(Ω, E) →L[ℂ] C₀(Ω, E)}
    (h₁ : HasBoundedInverse A T₁) (h₂ : HasBoundedInverse A T₂) : T₁ = T₂ := by
  ext1 g
  obtain ⟨hg, hAg⟩ := h₁.1 g
  calc T₁ g = T₂ (A ⟨T₁ g, hg⟩) := (h₂.2 ⟨T₁ g, hg⟩).symm
    _ = T₂ g := by rw [hAg]

end BoundedInverseDef

section BoundedInverseAux

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

private lemma continuous_sot_inv_of_bdd (Φ : C(Ω, CentreSOT E))
    (R : Ω → E →L[ℂ] E) (C : ℝ) (hC : 0 < C)
    (hinv : ∀ x : Ω,
      ((Φ x).toCentre : E →L[ℂ] E).comp (R x) = ContinuousLinearMap.id ℂ E ∧
        (R x).comp ((Φ x).toCentre : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E)
    (hbdd : ∀ x : Ω, ‖R x‖ ≤ C) :
    Continuous fun x ↦ CentreSOT.ofCentre
      ⟨R x, inv_mem_centre_of_isUnit (Φ x).toCentre.property (hinv x).1 (hinv x).2⟩ := by
  rw [CentreSOT.continuous_iff]
  intro z
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let w : E := R x₀ z
  have hΦ₀ : ((Φ x₀).toCentre : E →L[ℂ] E) w = z := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun (hinv x₀).1 z
  have hcont : ∀ᶠ x in 𝓝 x₀,
      ‖((Φ x₀).toCentre : E →L[ℂ] E) w - ((Φ x).toCentre : E →L[ℂ] E) w‖ < ε / C := by
    have hlim := Metric.tendsto_nhds.mp
      ((CentreSOT.continuous_apply Φ.continuous w).tendsto x₀) (ε / C) (div_pos hε hC)
    exact hlim.mono fun x hx ↦ by simpa [dist_eq_norm, norm_sub_rev] using hx
  refine hcont.mono fun x hx ↦ ?_
  change dist (R x z) (R x₀ z) < ε
  rw [dist_eq_norm]
  have hΦx : R x (((Φ x).toCentre : E →L[ℂ] E) w) = w := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun (hinv x).2 w
  have hdiff : R x z - R x₀ z =
      R x (((Φ x₀).toCentre : E →L[ℂ] E) w - ((Φ x).toCentre : E →L[ℂ] E) w) := by
    rw [map_sub, hΦ₀, hΦx]
  rw [hdiff]
  calc ‖R x (((Φ x₀).toCentre : E →L[ℂ] E) w - ((Φ x).toCentre : E →L[ℂ] E) w)‖
      ≤ ‖R x‖ * ‖((Φ x₀).toCentre : E →L[ℂ] E) w - ((Φ x).toCentre : E →L[ℂ] E) w‖ :=
        (R x).le_opNorm _
    _ ≤ C * ‖((Φ x₀).toCentre : E →L[ℂ] E) w - ((Φ x).toCentre : E →L[ℂ] E) w‖ :=
        mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hx hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

end BoundedInverseAux

section BoundedInverseUniqueness

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

private lemma hasBoundedInverse_multOp_of_pointwise {φ : C(Ω, CentreSOT E)}
    {ψ : CbCentreSOT Ω E}
    (hinv : ∀ x : Ω,
      ((φ x).toCentre : E →L[ℂ] E).comp (ψ x : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E ∧
        ((ψ x : E →L[ℂ] E)).comp ((φ x).toCentre : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E) :
    HasBoundedInverse (multOp φ) (multOpCLM ψ) := by
  refine ⟨fun g ↦ ?_, fun s ↦ ?_⟩
  · have hmem : multOpCLM ψ g ∈ (multOp φ).domain := by
      rw [multOp_domain, mem_multOpDomain_iff]
      have heq : (fun x ↦ ((φ x).toCentre : E →L[ℂ] E) (multOpCLM ψ g x)) = fun x ↦ g x := by
        ext x
        simpa only [multOpCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
          using DFunLike.congr_fun (hinv x).1 (g x)
      rw [heq]
      exact zero_at_infty g
    refine ⟨hmem, ?_⟩
    ext x
    simpa only [multOp_apply, multOpCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun (hinv x).1 (g x)
  · ext x
    simpa only [multOpCLM_apply, multOp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun (hinv x).2 ((s : C₀(Ω, E)) x)

/-- If `T` is a bounded inverse of `multOp φ` and `ψ : CbCentreSOT Ω E` is the pointwise inverse
of `φ`, then `T = multOpCLM ψ`. -/
theorem eq_multOpCLM_of_hasBoundedInverse {φ : C(Ω, CentreSOT E)}
    {T : C₀(Ω, E) →L[ℂ] C₀(Ω, E)} {ψ : CbCentreSOT Ω E}
    (hT : HasBoundedInverse (multOp φ) T)
    (hinv : ∀ x : Ω,
      ((φ x).toCentre : E →L[ℂ] E).comp (ψ x : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E ∧
        ((ψ x : E →L[ℂ] E)).comp ((φ x).toCentre : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E) :
    T = multOpCLM ψ :=
  hasBoundedInverse_unique hT (hasBoundedInverse_multOp_of_pointwise hinv)

end BoundedInverseUniqueness

section BoundedInverseCharacterization

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [T2Space Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- `multOp φ` has a bounded inverse on `C₀(Ω, E)` if and only if `φ` has a bounded
SOT-continuous pointwise inverse `ψ ∈ CbCentreSOT Ω E`. -/
theorem hasBoundedInverse_multOp_iff (φ : C(Ω, CentreSOT E)) :
    (∃ T : C₀(Ω, E) →L[ℂ] C₀(Ω, E), HasBoundedInverse (multOp φ) T) ↔
      ∃ ψ : CbCentreSOT Ω E, ∀ x : Ω,
        ((φ x).toCentre : E →L[ℂ] E).comp (ψ x : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E ∧
          ((ψ x : E →L[ℂ] E)).comp ((φ x).toCentre : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E := by
  constructor
  · rintro ⟨T, hT⟩
    by_cases hT0 : T = 0
    · refine ⟨0, fun x ↦ ?_⟩
      obtain ⟨u, hux, -⟩ := exists_bump_apply_eq_one x
      let f : C₀(Ω, ℂ) := ZeroAtInftyContinuousMap.ofRealLI Ω ℂ u
      have hfx : f x = 1 := by simp [f, ZeroAtInftyContinuousMap.ofRealLI_apply, hux]
      have hsub : ∀ z : E, z = 0 := fun z ↦ by
        obtain ⟨hg, hAg⟩ := hT.1 (bumpTensor f z)
        have hzero : T (bumpTensor f z) = 0 := by simp [hT0]
        have heq : (0 : C₀(Ω, E)) = bumpTensor f z := by
          have hs0 : (⟨T (bumpTensor f z), hg⟩ : (multOp φ).domain) = 0 :=
            Subtype.ext hzero
          simpa only [hs0, LinearPMap.map_zero] using hAg
        have hx0 := congrArg (fun s : C₀(Ω, E) ↦ s x) heq
        simpa only [zero_apply, bumpTensor_apply, hfx, one_smul] using hx0.symm
      constructor <;> ext1 z <;> simp [hsub z]
    · have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
      have hsurj : ∀ x : Ω, Function.Surjective ((φ x).toCentre : E →L[ℂ] E) := fun x w ↦ by
        obtain ⟨u, hux, -⟩ := exists_bump_apply_eq_one x
        let f : C₀(Ω, ℂ) := ZeroAtInftyContinuousMap.ofRealLI Ω ℂ u
        have hfx : f x = 1 := by simp [f, ZeroAtInftyContinuousMap.ofRealLI_apply, hux]
        obtain ⟨hg, hAg⟩ := hT.1 (bumpTensor f w)
        refine ⟨(T (bumpTensor f w)) x, ?_⟩
        have hm := multOp_apply φ ⟨T (bumpTensor f w), hg⟩ x
        dsimp only at hm
        rw [← hm, hAg]
        simp [bumpTensor_apply, hfx]
      have hlow : ∀ (x : Ω) (z : E), ‖z‖ ≤ ‖T‖ * ‖((φ x).toCentre : E →L[ℂ] E) z‖ := fun x z ↦ by
        by_contra! hlt
        let r : ℝ := (‖((φ x).toCentre : E →L[ℂ] E) z‖ + ‖z‖ / ‖T‖) / 2
        have hlt_div : ‖((φ x).toCentre : E →L[ℂ] E) z‖ < ‖z‖ / ‖T‖ :=
          (lt_div_iff₀' hT_pos).mpr hlt
        have hxr : ‖((φ x).toCentre : E →L[ℂ] E) z‖ < r := by
          dsimp [r]; linarith
        have hr_lt : r < ‖z‖ / ‖T‖ := by
          dsimp [r]; linarith
        have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hxr
        have hTr_lt : ‖T‖ * r < ‖z‖ := (lt_div_iff₀' hT_pos).mp hr_lt
        let V : Set Ω := {y : Ω | ‖((φ y).toCentre : E →L[ℂ] E) z‖ < r}
        have hV_open : IsOpen V :=
          isOpen_lt (CentreSOT.continuous_apply φ.continuous z).norm continuous_const
        obtain ⟨u, hux, hu_Icc, hu_V, K, hK_comp, hu_K⟩ :=
          exists_bump_apply_eq_one_of_isOpen hV_open hxr
        let f : C₀(Ω, ℂ) := ZeroAtInftyContinuousMap.ofRealLI Ω ℂ u
        let s : C₀(Ω, E) := bumpTensor f z
        have hfK : ∀ y ∉ K, f y = 0 := fun y hy ↦ by
          simp [f, ZeroAtInftyContinuousMap.ofRealLI_apply, hu_K y hy]
        have hs_dom : s ∈ (multOp φ).domain := by
          rw [multOp_domain]
          exact bumpTensor_mem_multOpDomain_of_eq_zero_outside_compact φ z ⟨K, hK_comp, hfK⟩
        have hfx : f x = 1 := by simp [f, ZeroAtInftyContinuousMap.ofRealLI_apply, hux]
        have hz_le_s : ‖z‖ ≤ ‖s‖ := by
          have hsx : s x = z := by simp [s, bumpTensor_apply, hfx]
          simpa only [hsx] using ZeroAtInftyContinuousMap.norm_coe_le_norm s x
        have hmult_le : ‖multOp φ ⟨s, hs_dom⟩‖ ≤ r := by
          refine (ZeroAtInftyContinuousMap.norm_le hr_pos.le).mpr fun y ↦ ?_
          rw [multOp_apply]
          change ‖((φ y).toCentre : E →L[ℂ] E) (f y • z)‖ ≤ r
          rw [map_smul, norm_smul]
          by_cases hyV : y ∈ V
          · have hfy_le : ‖f y‖ ≤ 1 :=
              (ZeroAtInftyContinuousMap.norm_coe_le_norm f y).trans
                (norm_ofRealLI_le_one_of_Icc hu_Icc)
            calc ‖f y‖ * ‖((φ y).toCentre : E →L[ℂ] E) z‖
                ≤ 1 * r := mul_le_mul hfy_le (le_of_lt hyV) (norm_nonneg _) zero_le_one
              _ = r := one_mul r
          · have hfy0 : f y = 0 := by
              simp [f, ZeroAtInftyContinuousMap.ofRealLI_apply, hu_V y hyV]
            rw [hfy0, norm_zero, zero_mul]
            exact hr_pos.le
        have hs_le : ‖s‖ ≤ ‖T‖ * r := by
          calc ‖s‖ = ‖T (multOp φ ⟨s, hs_dom⟩)‖ := by rw [hT.2 ⟨s, hs_dom⟩]
            _ ≤ ‖T‖ * ‖multOp φ ⟨s, hs_dom⟩‖ := T.le_opNorm _
            _ ≤ ‖T‖ * r := mul_le_mul_of_nonneg_left hmult_le (norm_nonneg T)
        linarith
      have hinj : ∀ x : Ω, Function.Injective ((φ x).toCentre : E →L[ℂ] E) := by
        intro x z₁ z₂ hz
        rw [← sub_eq_zero]
        have h0 := hlow x (z₁ - z₂)
        rw [map_sub, sub_eq_zero.mpr hz, norm_zero, mul_zero] at h0
        exact norm_le_zero_iff.mp h0
      let R : Ω → E →L[ℂ] E := fun x ↦
        let e : E ≃ₗ[ℂ] E :=
          LinearEquiv.ofBijective ((φ x).toCentre : E →L[ℂ] E).toLinearMap
            ⟨hinj x, hsurj x⟩
        e.symm.mkContinuous ‖T‖ fun w ↦ by
          have hbound := hlow x (e.symm w)
          have hew : ((φ x).toCentre : E →L[ℂ] E) (e.symm w) = w := e.apply_symm_apply w
          rwa [hew] at hbound
      have hR_inv : ∀ x : Ω,
          ((φ x).toCentre : E →L[ℂ] E).comp (R x) = ContinuousLinearMap.id ℂ E ∧
            (R x).comp ((φ x).toCentre : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E := fun x ↦ by
        let e : E ≃ₗ[ℂ] E :=
          LinearEquiv.ofBijective ((φ x).toCentre : E →L[ℂ] E).toLinearMap
            ⟨hinj x, hsurj x⟩
        constructor
        · ext w; exact e.apply_symm_apply w
        · ext z; exact e.symm_apply_apply z
      have hR_norm : ∀ x : Ω, ‖R x‖ ≤ ‖T‖ := fun x ↦
        LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _
      have hR_cont := continuous_sot_inv_of_bdd φ R ‖T‖ hT_pos hR_inv hR_norm
      let ψ : CbCentreSOT Ω E :=
        ⟨⟨fun x ↦ CentreSOT.ofCentre ⟨R x, inv_mem_centre_of_isUnit
          (φ x).toCentre.property (hR_inv x).1 (hR_inv x).2⟩, hR_cont⟩, ⟨‖T‖, hR_norm⟩⟩
      have hψx : ∀ x : Ω, (ψ x : E →L[ℂ] E) = R x := fun x ↦ by
        rw [← CbCentreSOT.coe_toContinuousMap]
        rfl
      exact ⟨ψ, fun x ↦ by simpa only [hψx x] using hR_inv x⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨multOpCLM ψ, hasBoundedInverse_multOp_of_pointwise hψ⟩

end BoundedInverseCharacterization

/-! ### Resolvent Set and Spectrum (`prop:mop1` (iv)) -/

section ShiftedMap

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

private def shiftedMap (φ : C(Ω, CentreSOT E)) (μ : ℂ) : C(Ω, CentreSOT E) :=
  ⟨fun x ↦ algebraMap ℂ (CentreSOT E) μ - φ x, continuous_const.sub φ.continuous⟩

private lemma shiftedMap_apply (φ : C(Ω, CentreSOT E)) (μ : ℂ) (x : Ω) :
    ((shiftedMap φ μ x).toCentre : E →L[ℂ] E) =
      algebraMap ℂ (E →L[ℂ] E) μ - ((φ x).toCentre : E →L[ℂ] E) := by
  simp only [shiftedMap, ContinuousMap.coe_mk, CentreSOT.toCentre_sub,
    CentreSOT.toCentre_algebraMap, Centre.coe_sub, Centre.coe_algebraMap]

end ShiftedMap

section ShiftedMultOp

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

private lemma multOp_shiftedMap_domain (φ : C(Ω, CentreSOT E)) (μ : ℂ) :
    (multOp (shiftedMap φ μ)).domain = (multOp φ).domain := by
  ext s
  simp only [multOp_domain, mem_multOpDomain_iff, shiftedMap_apply, sub_apply,
    Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  have hμ : Tendsto (fun x ↦ μ • s x) (cocompact Ω) (𝓝 0) := by
    simpa only [smul_zero] using (zero_at_infty s).const_smul μ
  constructor
  · intro h
    have hsub := hμ.sub h
    simpa only [sub_sub_cancel, sub_zero] using hsub
  · intro h
    simpa only [sub_zero] using hμ.sub h

private lemma isResolventAt_multOp_iff (φ : C(Ω, CentreSOT E)) (μ : ℂ)
    (R : C₀(Ω, E) →L[ℂ] C₀(Ω, E)) :
    (multOp φ).IsResolventAt μ R ↔ HasBoundedInverse (multOp (shiftedMap φ μ)) R := by
  have hdom : (multOp (shiftedMap φ μ)).domain = (multOp φ).domain :=
    multOp_shiftedMap_domain φ μ
  have happ : ∀ (s : C₀(Ω, E)) (hs : s ∈ (multOp φ).domain)
      (hs' : s ∈ (multOp (shiftedMap φ μ)).domain),
      multOp (shiftedMap φ μ) ⟨s, hs'⟩ = μ • s - multOp φ ⟨s, hs⟩ := fun s hs hs' ↦ by
    ext x
    simp [multOp_apply, shiftedMap_apply, Algebra.algebraMap_eq_smul_one]
  rw [hasBoundedInverse_iff]
  constructor
  · intro hR
    refine ⟨fun g ↦ ?_, fun s ↦ ?_⟩
    · refine ⟨hdom.symm ▸ hR.mem_domain g, ?_⟩
      rw [happ (R g) (hR.mem_domain g) (hdom.symm ▸ hR.mem_domain g)]
      exact hR.smul_sub_apply g
    · have hs : (s : C₀(Ω, E)) ∈ (multOp φ).domain := hdom ▸ s.2
      rw [happ (s : C₀(Ω, E)) hs s.2]
      exact hR.apply_smul_sub ⟨(s : C₀(Ω, E)), hs⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun g ↦ hdom ▸ (h1 g).1, fun g ↦ ?_, fun s ↦ ?_⟩
    · obtain ⟨hg', hAg⟩ := h1 g
      rw [← happ (R g) (hdom ▸ hg') hg']
      exact hAg
    · have hs' : (s : C₀(Ω, E)) ∈ (multOp (shiftedMap φ μ)).domain := hdom.symm ▸ s.2
      rw [← happ (s : C₀(Ω, E)) s.2 hs']
      exact h2 ⟨(s : C₀(Ω, E)), hs'⟩

end ShiftedMultOp

section ResolventCentreNorm

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

private lemma norm_resolvent_coe_centre (T : Centre E) (μ : ℂ) :
    ‖_root_.resolvent T μ‖ = ‖_root_.resolvent (T : E →L[ℂ] E) μ‖ := by
  by_cases hμ : μ ∈ _root_.resolventSet ℂ T
  · have hμ' : μ ∈ _root_.resolventSet ℂ (T : E →L[ℂ] E) := by
      rw [spectrum.mem_resolventSet_iff] at hμ ⊢
      exact (isUnit_coe_centre_iff (T := algebraMap ℂ (Centre E) μ - T)).mpr hμ
    have hcoe : ((_root_.resolvent T μ : Centre E) : E →L[ℂ] E) =
        _root_.resolvent (T : E →L[ℂ] E) μ := by
      rw [spectrum.resolvent_eq hμ, spectrum.resolvent_eq hμ']
      apply Units.eq_inv_of_mul_eq_one_left
      rw [hμ'.unit_spec]
      have hmul := congrArg (fun S : Centre E ↦ (S : E →L[ℂ] E)) hμ.unit.mul_inv
      simpa only [Centre.coe_mul, Centre.coe_one, hμ.unit_spec, Centre.coe_sub,
        Centre.coe_algebraMap] using hmul
    rw [Centre.norm_def, hcoe]
  · have hμ' : μ ∉ _root_.resolventSet ℂ (T : E →L[ℂ] E) := by
      rw [spectrum.mem_resolventSet_iff] at hμ ⊢
      exact fun h ↦ hμ ((isUnit_coe_centre_iff (T := algebraMap ℂ (Centre E) μ - T)).mp h)
    have h1 : μ ∈ _root_.spectrum ℂ T := hμ
    have h2 : μ ∈ _root_.spectrum ℂ (T : E →L[ℂ] E) := hμ'
    rw [spectrum.resolvent_zero_of_mem_spectrum h1, spectrum.resolvent_zero_of_mem_spectrum h2,
      norm_zero, norm_zero]

end ResolventCentreNorm

section ResolventAndSpectrum

variable {Ω : Type v} {E : Type u} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [T2Space Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]

/-- Characterization of the resolvent set of `multOp φ` in terms of pointwise resolvent sets and
uniform boundedness of the pointwise resolvents in `E →L[ℂ] E`. -/
theorem mem_resolventSet_multOp_iff (φ : C(Ω, CentreSOT E)) (μ : ℂ) :
    μ ∈ (multOp φ).resolventSet ↔
      (∀ x : Ω, μ ∈ _root_.resolventSet ℂ ((φ x).toCentre : E →L[ℂ] E)) ∧
        BddAbove (Set.range fun x : Ω ↦ ‖_root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ‖) := by
  constructor
  · intro hμ
    obtain ⟨R, hR⟩ := LinearPMap.mem_resolventSet_iff.mp hμ
    rw [isResolventAt_multOp_iff] at hR
    obtain ⟨ψ, hψ⟩ := (hasBoundedInverse_multOp_iff (shiftedMap φ μ)).mp ⟨R, hR⟩
    have hres : ∀ x : Ω, μ ∈ _root_.resolventSet ℂ ((φ x).toCentre : E →L[ℂ] E) := fun x ↦ by
      refine spectrum.mem_resolventSet_of_left_right_inverse (b := (ψ x : E →L[ℂ] E))
        (c := (ψ x : E →L[ℂ] E)) ?_ ?_
      · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
        simpa only [shiftedMap_apply] using (hψ x).1
      · rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
        simpa only [shiftedMap_apply] using (hψ x).2
    refine ⟨hres, ?_⟩
    have hpsi_eq : ∀ x : Ω,
        _root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ = (ψ x : E →L[ℂ] E) := fun x ↦ by
      rw [spectrum.resolvent_eq (hres x)]
      symm
      apply Units.eq_inv_of_mul_eq_one_right
      rw [(hres x).unit_spec, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
      simpa only [shiftedMap_apply] using (hψ x).2
    simpa only [hpsi_eq] using ψ.bddAbove_norm
  · rintro ⟨hres, C, hC⟩
    let C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hbdd : ∀ x : Ω, ‖_root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ‖ ≤ C' := fun x ↦
      (hC (Set.mem_range_self x)).trans (le_max_left C 1)
    have hinv : ∀ x : Ω,
        ((shiftedMap φ μ x).toCentre : E →L[ℂ] E).comp
            (_root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ) =
          ContinuousLinearMap.id ℂ E ∧
          (_root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ).comp
            ((shiftedMap φ μ x).toCentre : E →L[ℂ] E) =
          ContinuousLinearMap.id ℂ E := fun x ↦ by
      rw [shiftedMap_apply, spectrum.resolvent_eq (hres x),
        ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.one_def]
      exact ⟨(hres x).unit.mul_inv, (hres x).unit.inv_mul⟩
    have hcont := continuous_sot_inv_of_bdd (shiftedMap φ μ)
      (fun x ↦ _root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ) C' hC'_pos hinv hbdd
    let ψ : CbCentreSOT Ω E :=
      ⟨⟨fun x ↦ CentreSOT.ofCentre ⟨_root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ,
        inv_mem_centre_of_isUnit ((shiftedMap φ μ x).toCentre).property
          (hinv x).1 (hinv x).2⟩, hcont⟩, ⟨C', hbdd⟩⟩
    have hψx : ∀ x : Ω,
        (ψ x : E →L[ℂ] E) = _root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ := fun x ↦ by
      rw [← CbCentreSOT.coe_toContinuousMap]
      rfl
    have hψ_inv : ∀ x : Ω,
        ((shiftedMap φ μ x).toCentre : E →L[ℂ] E).comp (ψ x : E →L[ℂ] E) =
          ContinuousLinearMap.id ℂ E ∧
          ((ψ x : E →L[ℂ] E)).comp ((shiftedMap φ μ x).toCentre : E →L[ℂ] E) =
          ContinuousLinearMap.id ℂ E := fun x ↦ by
      simpa only [hψx x] using hinv x
    refine LinearPMap.mem_resolventSet_iff.mpr ⟨multOpCLM ψ, ?_⟩
    rw [isResolventAt_multOp_iff]
    exact hasBoundedInverse_multOp_of_pointwise hψ_inv

/-- Characterization of the resolvent set of `multOp φ` in terms of pointwise resolvent sets in
the centre algebra `Centre E`. -/
theorem mem_resolventSet_multOp_iff_centre (φ : C(Ω, CentreSOT E)) (μ : ℂ) :
    μ ∈ (multOp φ).resolventSet ↔
      (∀ x : Ω, μ ∈ _root_.resolventSet ℂ (φ x).toCentre) ∧
        BddAbove (Set.range fun x : Ω ↦ ‖_root_.resolvent (φ x).toCentre μ‖) := by
  rw [mem_resolventSet_multOp_iff]
  simp only [norm_resolvent_coe_centre]
  refine and_congr (forall_congr' fun x ↦ ?_) Iff.rfl
  rw [spectrum.mem_resolventSet_iff, spectrum.mem_resolventSet_iff,
    ← Centre.coe_algebraMap, ← Centre.coe_sub]
  exact isUnit_coe_centre_iff

/-- Explicit set characterization of `(multOp φ).resolventSet`. -/
theorem resolventSet_multOp_eq (φ : C(Ω, CentreSOT E)) :
    (multOp φ).resolventSet =
      {μ : ℂ | (∀ x : Ω, μ ∈ _root_.resolventSet ℂ ((φ x).toCentre : E →L[ℂ] E)) ∧
        BddAbove (Set.range fun x : Ω ↦ ‖_root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ‖)} := by
  ext μ
  exact mem_resolventSet_multOp_iff φ μ

/-- Explicit set characterization of `(multOp φ).spectrum`. -/
theorem spectrum_multOp_eq (φ : C(Ω, CentreSOT E)) :
    (multOp φ).spectrum =
      {μ : ℂ | (∃ x : Ω, μ ∈ _root_.spectrum ℂ ((φ x).toCentre : E →L[ℂ] E)) ∨
        ¬ BddAbove (Set.range fun x : Ω ↦ ‖_root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ‖)} := by
  ext μ
  rw [LinearPMap.mem_spectrum_iff, mem_resolventSet_multOp_iff]
  simp only [Set.mem_ofPred_eq, not_and_or, not_forall]
  rfl

/-- Characterization of `(multOp φ).spectrum` using pointwise spectra in `Centre E`. -/
theorem spectrum_multOp_eq_centre (φ : C(Ω, CentreSOT E)) :
    (multOp φ).spectrum =
      {μ : ℂ | (∃ x : Ω, μ ∈ _root_.spectrum ℂ (φ x).toCentre) ∨
        ¬ BddAbove (Set.range fun x : Ω ↦ ‖_root_.resolvent (φ x).toCentre μ‖)} := by
  rw [spectrum_multOp_eq]
  simp_rw [ComplexBanachLattice.spectrum_coe_centre, norm_resolvent_coe_centre]

/-- For `μ ∈ (multOp φ).resolventSet`, the bounded SOT-continuous map
`x ↦ (μ - φ(x))⁻¹` in `CbCentreSOT Ω E`. -/
def pointwiseResolvent (φ : C(Ω, CentreSOT E)) {μ : ℂ}
    (hμ : μ ∈ (multOp φ).resolventSet) : CbCentreSOT Ω E :=
  have hres := (mem_resolventSet_multOp_iff φ μ).mp hμ
  have hC : ∃ C : ℝ, ∀ x : Ω, ‖_root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ‖ ≤ C := by
    obtain ⟨C, hC⟩ := hres.2
    exact ⟨C, fun x ↦ hC (Set.mem_range_self x)⟩
  let C' : ℝ := max hC.choose 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hbdd : ∀ x : Ω, ‖_root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ‖ ≤ C' := fun x ↦
    (hC.choose_spec x).trans (le_max_left _ 1)
  have hinv : ∀ x : Ω,
      ((shiftedMap φ μ x).toCentre : E →L[ℂ] E).comp
          (_root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ) =
        ContinuousLinearMap.id ℂ E ∧
        (_root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ).comp
          ((shiftedMap φ μ x).toCentre : E →L[ℂ] E) =
        ContinuousLinearMap.id ℂ E := fun x ↦ by
    rw [shiftedMap_apply, spectrum.resolvent_eq (hres.1 x),
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.one_def]
    exact ⟨(hres.1 x).unit.mul_inv, (hres.1 x).unit.inv_mul⟩
  have hcont := continuous_sot_inv_of_bdd (shiftedMap φ μ)
    (fun x ↦ _root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ) C' hC'_pos hinv hbdd
  ⟨⟨fun x ↦ CentreSOT.ofCentre ⟨_root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ,
    inv_mem_centre_of_isUnit ((shiftedMap φ μ x).toCentre).property
      (hinv x).1 (hinv x).2⟩, hcont⟩, ⟨C', hbdd⟩⟩

/-- Definitional unfolding of `pointwiseResolvent` at `x`. -/
lemma pointwiseResolvent_def (φ : C(Ω, CentreSOT E)) {μ : ℂ}
    (hμ : μ ∈ (multOp φ).resolventSet) (x : Ω) :
    (pointwiseResolvent φ hμ x : E →L[ℂ] E) =
      _root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ := by
  rw [← CbCentreSOT.coe_toContinuousMap]
  rfl

@[simp]
theorem pointwiseResolvent_apply (φ : C(Ω, CentreSOT E)) {μ : ℂ}
    (hμ : μ ∈ (multOp φ).resolventSet) (x : Ω) :
    (pointwiseResolvent φ hμ x : E →L[ℂ] E) =
      _root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ := by
  rw [← CbCentreSOT.coe_toContinuousMap]
  rfl

/-- On `(multOp φ).resolventSet`, the resolvent operator `(multOp φ).resolvent μ` equals
`multOpCLM (pointwiseResolvent φ hμ)`. -/
theorem resolvent_multOp_eq_multOpCLM (φ : C(Ω, CentreSOT E)) {μ : ℂ}
    (hμ : μ ∈ (multOp φ).resolventSet) :
    (multOp φ).resolvent μ = multOpCLM (pointwiseResolvent φ hμ) := by
  have hres := (mem_resolventSet_multOp_iff φ μ).mp hμ
  have hinv : ∀ x : Ω,
      ((shiftedMap φ μ x).toCentre : E →L[ℂ] E).comp
          (pointwiseResolvent φ hμ x : E →L[ℂ] E) =
        ContinuousLinearMap.id ℂ E ∧
        ((pointwiseResolvent φ hμ x : E →L[ℂ] E)).comp
          ((shiftedMap φ μ x).toCentre : E →L[ℂ] E) =
        ContinuousLinearMap.id ℂ E := fun x ↦ by
    rw [pointwiseResolvent_apply, shiftedMap_apply, spectrum.resolvent_eq (hres.1 x),
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.one_def]
    exact ⟨(hres.1 x).unit.mul_inv, (hres.1 x).unit.inv_mul⟩
  have h1 : (multOp φ).IsResolventAt μ ((multOp φ).resolvent μ) :=
    LinearPMap.isResolventAt_resolvent hμ
  have h2 : (multOp φ).IsResolventAt μ (multOpCLM (pointwiseResolvent φ hμ)) := by
    rw [isResolventAt_multOp_iff]
    exact hasBoundedInverse_multOp_of_pointwise hinv
  exact h1.unique h2

/-- Pointwise evaluation of `(multOp φ).resolvent μ s` on `(multOp φ).resolventSet`. -/
@[simp]
theorem resolvent_multOp_apply (φ : C(Ω, CentreSOT E)) {μ : ℂ}
    (hμ : μ ∈ (multOp φ).resolventSet) (s : C₀(Ω, E)) (x : Ω) :
    (multOp φ).resolvent μ s x =
      _root_.resolvent ((φ x).toCentre : E →L[ℂ] E) μ (s x) := by
  rw [resolvent_multOp_eq_multOpCLM φ hμ, multOpCLM_apply, pointwiseResolvent_apply]

end ResolventAndSpectrum

end Papers.arxiv_2510_03607
