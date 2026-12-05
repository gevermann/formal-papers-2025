module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Nang Thieu and
   Nguyen Dong Yen, "The Hartman-Stampacchia Theorem and the Maximum
   Displacements of Nonvanishing Continuous Vector-Valued Functions",
   arXiv:2502.00746, https://arxiv.org/abs/2502.00746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2502_00746.Defs

import PaperLib.Topology.FixedPoint.InfiniteDimensionalBall
import Papers.arxiv_2502_00746.CompactConvex
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Infinite Maximum and Generalized Maximum Displacements Relative to Finite-Dimensional Subspaces

This module formalizes sufficient conditions for continuous vector-valued and dual-valued mappings
on infinite-dimensional inner-product and normed spaces to have infinite global maximum displacement
or infinite global generalized maximum displacement when they satisfy a nonvanishing condition with
respect to a finite-dimensional subspace:

1. **Inner-product spaces and orthogonal projection onto finite-dimensional subspaces**: no
   continuous self-map `φ : F → F` of a finite-dimensional real inner-product subspace `F` can
   simultaneously have finite global maximum displacement and satisfy `∃ y : F, ⟪φ x, y⟫ ≠ 0` for
   all `x : F`. Compressing an ambient continuous map `φ : H → H` via `F.starProjection` yields
   `NormedSpace.globalMaxDisplacement φ = ⊤` whenever `∀ x : H, ∃ y ∈ F, ⟪φ x, y⟫ ≠ 0`, answering
   the inner-product subspace displacement question in the negative.
2. **Normed spaces and dual-valued generalized maximum displacements**: for a finite-dimensional
   subspace `F` of a real normed space `E` and a continuous linear operator
   `φ : E →L[ℝ] StrongDual ℝ E` separating `F \ {0}`, restricting functionals to `F` defines a
   surjective operator `E → StrongDual ℝ F`. Choosing a continuous linear right inverse and pulling
   back a continuous map `ψ : E → StrongDual ℝ E` that never vanishes identically on `F` reduces
   the problem to a finite-dimensional Euclidean space and establishes
   `NormedSpace.globalGenMaxDisplacement φ ψ = ⊤`.
3. **Concrete infinite-dimensional sequence-space witnesses**: explicit two-dimensional coordinate
   planes and nonlinear maps on the Hilbert space `ℓ²(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) 2`) and on the
   non-Hilbert Banach space `ℓ^∞(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) ⊤`) instantiating all hypotheses
   jointly.

## Main declarations

* `InnerProductSpace.not_exists_continuous_globalMaxDisplacement_lt_top_inner_ne_zero`: on any
  finite-dimensional subspace `F` of a real inner-product space, no continuous `φ : F → F` satisfies
  both `NormedSpace.globalMaxDisplacement φ < ⊤` and `∀ x : F, ∃ y : F, inner ℝ (φ x) y ≠ 0`.
* `InnerProductSpace.globalMaxDisplacement_starProjection_le_maxDisplacement`: orthogonal-projection
  contraction estimate bounding the global maximum displacement of `x ↦ F.starProjection (φ x)` on
  `F` by `NormedSpace.maxDisplacement (F : Set H) (fun x ↦ φ x)`.
* `InnerProductSpace.globalMaxDisplacement_eq_top_of_forall_exists_mem_inner_ne_zero`: if `F ⊆ H`
  is finite-dimensional and `φ : H → H` is continuous with `∀ x : H, ∃ y ∈ F, inner ℝ (φ x) y ≠ 0`,
  then `NormedSpace.globalMaxDisplacement φ = ⊤`.
* `InnerProductSpace.not_exists_finiteDimensional_globalMaxDisplacement_lt_top`: negated-existence
  formulation ruling out a finite-dimensional subspace `F ⊆ H` and continuous `φ : H → H` with
  finite global maximum displacement and nonvanishing inner product against `F`.
* `NormedSpace.iSup_nnnorm_comp_subtypeL_sub_le_globalGenMaxDisplacement`: restricting dual-valued
  maps from `E` to a subspace `F ⊆ E` does not increase `NormedSpace.globalGenMaxDisplacement`.
* `NormedSpace.surjective_comp_subtypeL_of_forall_ne_zero_exists`: surjectivity of the restriction
  map `y ↦ (φ y).comp F.subtypeL` onto `StrongDual ℝ F` when `F` is finite-dimensional and `φ`
  separates nonzero vectors of `F`.
* `NormedSpace.globalGenMaxDisplacement_eq_top_of_finiteDimensional` and
  `NormedSpace.not_exists_finiteDimensional_globalGenMaxDisplacement_lt_top`: affirmative answer to
  the dual-valued generalized maximum displacement question relative to a finite-dimensional
  subspace `F ⊆ E`.
* `InnerProductSpace.lp_two_plane_subspace_displacement_witness` and
  `NormedSpace.lp_top_plane_genMaxDisplacement_witness`: concrete infinite-dimensional witnesses on
  `lp (fun _ : ℕ ↦ ℝ) 2` and `lp (fun _ : ℕ ↦ ℝ) ⊤`.

## Source correspondence

* `main.tex` (`arXiv:2502.00746`):
  * Section 4.2: Question 3
    (`InnerProductSpace.not_exists_finiteDimensional_globalMaxDisplacement_lt_top`), `\label{lem_1}`
    (`InnerProductSpace.not_exists_continuous_globalMaxDisplacement_lt_top_inner_ne_zero`),
    `\eqref{estimates}`
    (`InnerProductSpace.globalMaxDisplacement_starProjection_le_maxDisplacement`), and
    `\label{thm_8}` plus Remark 4.1
    (`InnerProductSpace.globalMaxDisplacement_eq_top_of_forall_exists_mem_inner_ne_zero`).
  * Section 4.4: Question 5 and `\eqref{supremum}`
    (`NormedSpace.not_exists_finiteDimensional_globalGenMaxDisplacement_lt_top`), Claim 1 on lines
    692–695 (`NormedSpace.surjective_comp_subtypeL_of_forall_ne_zero_exists`),
    `\eqref{transformations}`
    (`NormedSpace.iSup_nnnorm_comp_subtypeL_sub_le_globalGenMaxDisplacement`), and `\label{thm_4.4}`
    (`NormedSpace.globalGenMaxDisplacement_eq_top_of_finiteDimensional`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_00746

open scoped ENNReal NNReal

private lemma finrank_span_lp_single_zero_one (p : ℝ≥0∞) :
    Module.finrank ℝ
      (Submodule.span ℝ {lp.single p 0 (1 : ℝ), lp.single p 1 (1 : ℝ)} :
        Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) p)) = 2 := by
  let v : Fin 2 → lp (fun _ : ℕ ↦ ℝ) p :=
    fun i ↦ lp.single p (i : ℕ) (1 : ℝ)
  have hv_li : LinearIndependent ℝ v :=
    (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := p)).comp Fin.val Fin.val_injective
  have hv_range : Set.range v = {lp.single p 0 (1 : ℝ), lp.single p 1 (1 : ℝ)} := by
    ext x
    simp [v, Fin.exists_fin_two, eq_comm]
  rw [← hv_range, finrank_span_eq_card hv_li, Fintype.card_fin]

namespace InnerProductSpace

section SubspaceDisplacement

/-- On a finite-dimensional linear subspace `F` of a real inner-product space `H`, there is no
continuous self-map `φ : F → F` with finite global maximum displacement such that for every
`x : F` there exists `y : F` satisfying `⟪φ x, y⟫ ≠ 0`. -/
theorem not_exists_continuous_globalMaxDisplacement_lt_top_inner_ne_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : Submodule ℝ H) [FiniteDimensional ℝ F] :
    ¬ ∃ φ : F → F, Continuous φ ∧
      NormedSpace.globalMaxDisplacement φ < ⊤ ∧
      ∀ x : F, ∃ y : F, inner ℝ (φ x) y ≠ 0 := by
  rintro ⟨φ, hφ_cont, hφ_disp, hφ_inner⟩
  have hφ_ne : ∀ x : F, φ x ≠ 0 := by
    intro x hx0
    obtain ⟨y, hy⟩ := hφ_inner x
    rw [hx0, inner_zero_left] at hy
    exact hy rfl
  obtain ⟨C, hC0, hC⟩ := NormedSpace.globalMaxDisplacement_lt_top_iff.mp hφ_disp
  obtain ⟨ν, hν_pos, hν⟩ :=
    NormedSpace.exists_pos_forall_pos_exists_compact_convex_of_finiteDimensional F
  set r : ℝ := (C + 1) / ν
  have hr_pos : 0 < r := div_pos (by linarith) hν_pos
  obtain ⟨K, hK_ne, -, -, -, -, hK_est⟩ := hν hr_pos
  have hf_cont : Continuous (fun x : K ↦ φ x) := hφ_cont.comp continuous_subtype_val
  have hf_ne : ∀ x : K, φ x ≠ 0 := fun x ↦ hφ_ne x.1
  have hest := hK_est (fun x : K ↦ φ x) hf_cont hf_ne
  have hinf_nonneg : 0 ≤ sInf (Set.range fun x : K ↦ ‖φ x‖) :=
    Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)
  obtain ⟨x₀, hx₀⟩ := hK_ne
  let k₀ : K := ⟨x₀, hx₀⟩
  have hsup_le : sSup (Set.range fun x : K ↦ ‖φ x - (x : F)‖) ≤ C := by
    refine csSup_le ⟨‖φ k₀ - (k₀ : F)‖, k₀, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact hC x
  have hνr : C + 1 ≤ ν * (r + sInf (Set.range fun x : K ↦ ‖φ x‖)) := by
    calc
      C + 1 = ν * r := (mul_div_cancel₀ (C + 1) hν_pos.ne').symm
      _ ≤ ν * (r + sInf (Set.range fun x : K ↦ ‖φ x‖)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hinf_nonneg) hν_pos.le
  linarith

/-- For a subspace `F` of a real inner-product space `H` admitting an orthogonal projection and any
map `φ : H → H`, the global maximum displacement on `F` of the projected restriction
`x ↦ F.starProjection (φ x)` does not exceed
`NormedSpace.maxDisplacement (F : Set H) (fun x ↦ φ x)`. -/
theorem globalMaxDisplacement_starProjection_le_maxDisplacement
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : Submodule ℝ H) [F.HasOrthogonalProjection] (φ : H → H) :
    NormedSpace.globalMaxDisplacement
      (fun x : F ↦ (⟨F.starProjection (φ x.1), F.starProjection_apply_mem (φ x.1)⟩ : F)) ≤
      NormedSpace.maxDisplacement (F : Set H) (fun x ↦ φ x.1) := by
  rw [NormedSpace.globalMaxDisplacement_le_iff]
  intro x
  refine le_trans ?_ (NormedSpace.le_maxDisplacement (F : Set H) (fun y ↦ φ y.1) x)
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
  calc
    ‖(⟨F.starProjection (φ x.1), F.starProjection_apply_mem (φ x.1)⟩ : F) - x‖
      = ‖F.starProjection (φ x.1) - (x : H)‖ := rfl
    _ = ‖F.starProjection (φ x.1) - F.starProjection (x : H)‖ := by
      rw [F.starProjection_mem_subspace_eq_self x]
    _ = ‖F.starProjection (φ x.1 - (x : H))‖ := by rw [← map_sub]
    _ ≤ ‖φ x.1 - (x : H)‖ := F.norm_starProjection_apply_le _

/-- If `F` is a finite-dimensional subspace of a real inner-product space `H` and `φ : H → H` is a
continuous map such that for every `x : H` there exists `y ∈ F` with `⟪φ x, y⟫ ≠ 0`, then `φ` has
infinite global maximum displacement (`NormedSpace.globalMaxDisplacement φ = ⊤`). -/
theorem globalMaxDisplacement_eq_top_of_forall_exists_mem_inner_ne_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : Submodule ℝ H} [FiniteDimensional ℝ F] {φ : H → H}
    (hφ : Continuous φ) (hnonvan : ∀ x : H, ∃ y ∈ F, inner ℝ (φ x) y ≠ 0) :
    NormedSpace.globalMaxDisplacement φ = ⊤ := by
  by_contra hne_top
  have hlt_top : NormedSpace.globalMaxDisplacement φ < ⊤ := lt_top_iff_ne_top.mpr hne_top
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let ψ : F → F := fun x ↦ ⟨F.starProjection (φ x.1), F.starProjection_apply_mem (φ x.1)⟩
  have hψ_cont : Continuous ψ :=
    (F.starProjection.continuous.comp (hφ.comp continuous_subtype_val)).subtype_mk _
  have hψ_disp : NormedSpace.globalMaxDisplacement ψ < ⊤ :=
    ((globalMaxDisplacement_starProjection_le_maxDisplacement F φ).trans
      (NormedSpace.maxDisplacement_le_globalMaxDisplacement (F : Set H) φ)).trans_lt hlt_top
  have hψ_inner : ∀ x : F, ∃ y : F, inner ℝ (ψ x) y ≠ 0 := by
    intro x
    obtain ⟨y, hyF, hy_ne⟩ := hnonvan x.1
    refine ⟨⟨y, hyF⟩, ?_⟩
    have hinner : inner ℝ (ψ x) (⟨y, hyF⟩ : F) = inner ℝ (φ x.1) y := by
      calc
        inner ℝ (ψ x) (⟨y, hyF⟩ : F) = inner ℝ (F.starProjection (φ x.1)) y := F.coe_inner _ _
        _ = inner ℝ (φ x.1) (F.starProjection y) := F.inner_starProjection_left_eq_right _ _
        _ = inner ℝ (φ x.1) y := by rw [F.starProjection_eq_self_iff.mpr hyF]
    rwa [hinner]
  exact not_exists_continuous_globalMaxDisplacement_lt_top_inner_ne_zero F
    ⟨ψ, hψ_cont, hψ_disp, hψ_inner⟩

/-- In any real inner-product space `H`, there do not exist a finite-dimensional subspace `F ⊆ H`
and a continuous map `φ : H → H` with finite global maximum displacement such that for every
`x : H` there exists `y ∈ F` with `⟪φ x, y⟫ ≠ 0`. -/
theorem not_exists_finiteDimensional_globalMaxDisplacement_lt_top
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ¬ ∃ (F : Submodule ℝ H) (_ : FiniteDimensional ℝ F) (φ : H → H),
      Continuous φ ∧ NormedSpace.globalMaxDisplacement φ < ⊤ ∧
        ∀ x : H, ∃ y ∈ F, inner ℝ (φ x) y ≠ 0 := by
  rintro ⟨F, hF, φ, hφ_cont, hφ_lt, hnonvan⟩
  exact hφ_lt.ne (globalMaxDisplacement_eq_top_of_forall_exists_mem_inner_ne_zero hφ_cont hnonvan)

end SubspaceDisplacement

section ConcreteHilbertWitness

/-- Concrete infinite-dimensional Hilbert-space witness on `ℓ²(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) 2`)
with the two-dimensional coordinate subspace `F = span {e₀, e₁}` and nonlinear continuous map
`φ x = x + (‖x‖ + 1) • e₀ - (x 0) • e₀`, jointly certifying infinite dimensionality of the ambient
space, `dim F = 2`, continuity and `F`-nonvanishing of `φ`, and
`NormedSpace.globalMaxDisplacement φ = ⊤`. -/
theorem lp_two_plane_subspace_displacement_witness :
    let F : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      Submodule.span ℝ {lp.single 2 0 (1 : ℝ), lp.single 2 1 (1 : ℝ)}
    let φ : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun x ↦ x + (‖x‖ + 1) • lp.single 2 0 (1 : ℝ) - (x 0) • lp.single 2 0 (1 : ℝ)
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      FiniteDimensional ℝ F ∧
      Module.finrank ℝ F = 2 ∧
      Continuous φ ∧
      (∀ x : lp (fun _ : ℕ ↦ ℝ) 2, ∃ y ∈ F, inner ℝ (φ x) y ≠ 0) ∧
      NormedSpace.globalMaxDisplacement φ = ⊤ := by
  intro F φ
  have hnot_fd : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun hfin ↦
    Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite
  have hF_fd : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  have hF_dim : Module.finrank ℝ F = 2 := finrank_span_lp_single_zero_one 2
  have heval0_cont : Continuous (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0) :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).continuous
  have hφ_cont : Continuous φ :=
    (continuous_id.add ((continuous_norm.add continuous_const).smul continuous_const)).sub
      (heval0_cont.smul continuous_const)
  have hφ_nonvan : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, ∃ y ∈ F, inner ℝ (φ x) y ≠ 0 := by
    intro x
    refine ⟨lp.single 2 0 (1 : ℝ), Submodule.subset_span (Set.mem_insert _ _), ?_⟩
    rw [lp.inner_single_right]
    have hcoord : (φ x) 0 = ‖x‖ + 1 := by
      simp only [φ, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_single, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      ring
    rw [hcoord]
    simp only [RCLike.inner_apply, conj_trivial, one_mul]
    positivity
  have hφ_disp : NormedSpace.globalMaxDisplacement φ = ⊤ :=
    globalMaxDisplacement_eq_top_of_forall_exists_mem_inner_ne_zero hφ_cont hφ_nonvan
  exact ⟨hnot_fd, hF_fd, hF_dim, hφ_cont, hφ_nonvan, hφ_disp⟩

end ConcreteHilbertWitness

end InnerProductSpace

namespace NormedSpace

section DualSubspaceDisplacement

private lemma norm_comp_subtypeL_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Submodule ℝ E) (g : StrongDual ℝ E) :
    ‖g.comp F.subtypeL‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun x ↦ g.le_opNorm (x : E)

private noncomputable def restrictToSubmoduleCLM {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Submodule ℝ E) : (E →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ F E ℝ).flip F.subtypeL

@[simp]
private lemma restrictToSubmoduleCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Submodule ℝ E) (g : StrongDual ℝ E) :
    restrictToSubmoduleCLM F g = g.comp F.subtypeL :=
  rfl

/-- Restricting dual-valued maps `φ, ψ : E → StrongDual ℝ E` to a linear subspace `F ⊆ E` does not
increase the supremum of their dual-norm differences over `E`. -/
theorem iSup_nnnorm_comp_subtypeL_sub_le_globalGenMaxDisplacement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Submodule ℝ E) (φ ψ : E → StrongDual ℝ E) :
    (⨆ y : E, (‖(φ y).comp F.subtypeL - (ψ y).comp F.subtypeL‖₊ : ℝ≥0∞)) ≤
      globalGenMaxDisplacement φ ψ := by
  refine iSup_le fun y ↦ le_trans ?_ (le_globalGenMaxDisplacement φ ψ y)
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
  have hsub : (φ y).comp F.subtypeL - (ψ y).comp F.subtypeL = (φ y - ψ y).comp F.subtypeL := by
    ext x
    simp
  rw [hsub]
  exact norm_comp_subtypeL_le F (φ y - ψ y)

private noncomputable def strongDualFinLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    StrongDual ℝ F ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) where
  toFun f := WithLp.toLp 2 (fun i ↦ f (Module.finBasis ℝ F i))
  invFun v := (∑ i, v i • (Module.finBasis ℝ F).coord i).toContinuousLinearMap
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp
  left_inv f := by
    ext x
    let b := Module.finBasis ℝ F
    change (∑ i, f (b i) • b.coord i) x = f x
    calc
      (∑ i, f (b i) • b.coord i) x = ∑ i, f (b i) * b.repr x i := by
        simp [LinearMap.sum_apply, smul_eq_mul]
      _ = ∑ i, f (b.repr x i • b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      _ = f (∑ i, b.repr x i • b i) := (map_sum f _ _).symm
      _ = f x := by rw [b.sum_repr x]
  right_inv v := by
    ext j
    let b := Module.finBasis ℝ F
    change (∑ i, v i • b.coord i) (b j) = v j
    simp [LinearMap.sum_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]

private noncomputable def strongDualFinCLE (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    StrongDual ℝ F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
  (strongDualFinLinearEquiv (F := F)).symm.toContinuousLinearEquiv.symm

@[simp]
private lemma strongDualFinCLE_apply_coord {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f : StrongDual ℝ F)
    (i : Fin (Module.finrank ℝ F)) :
    strongDualFinCLE F f i = f (Module.finBasis ℝ F i) :=
  rfl

private lemma inner_strongDualFinCLE_eq_apply_sum {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f : StrongDual ℝ F)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) :
    inner ℝ (strongDualFinCLE F f) v = f (∑ i, v i • Module.finBasis ℝ F i) := by
  rw [PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [strongDualFinCLE_apply_coord, map_smul, RCLike.inner_apply, conj_trivial, smul_eq_mul]

/-- If `F` is a finite-dimensional subspace of a real normed space `E` and
`φ : E →L[ℝ] StrongDual ℝ E` satisfies `∀ x ∈ F, x ≠ 0 → ∃ y : E, φ y x ≠ 0`, then the restriction
operator `y ↦ (φ y).comp F.subtypeL` is surjective onto `StrongDual ℝ F`. -/
theorem surjective_comp_subtypeL_of_forall_ne_zero_exists
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Submodule ℝ E} [FiniteDimensional ℝ F]
    (φ : E →L[ℝ] StrongDual ℝ E)
    (hb2 : ∀ x ∈ F, x ≠ 0 → ∃ y : E, φ y x ≠ 0) :
    Function.Surjective (fun y : E ↦ (φ y).comp F.subtypeL) := by
  let eDual := strongDualFinCLE F
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    eDual.toContinuousLinearMap.comp ((restrictToSubmoduleCLM F).comp φ)
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) := LinearMap.range A.toLinearMap
  have : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  have hL_orth : Lᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
    by_contra hv_ne
    let b := Module.finBasis ℝ F
    let x : F := ∑ i, v i • b i
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hcoord := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ v i) hx0
      exact hv_ne (by ext i; exact hcoord i)
    have hxE_ne : (x : E) ≠ 0 := Submodule.coe_eq_zero.not.mpr hx_ne
    obtain ⟨y, hy⟩ := hb2 (x : E) x.2 hxE_ne
    have horth : inner ℝ (A y) v = 0 := by
      rw [inner_eq_zero_symm]
      exact (L.mem_orthogonal' v).mp hv (A y) (LinearMap.mem_range_self A.toLinearMap y)
    have heval : inner ℝ (A y) v = φ y (x : E) := by
      change inner ℝ (eDual ((φ y).comp F.subtypeL)) v = φ y (x : E)
      rw [inner_strongDualFinCLE_eq_apply_sum]
      rfl
    exact hy (heval ▸ horth)
  have hL_top : L = ⊤ := by
    have hsup := L.isCompl_orthogonal.sup_eq_top
    rwa [hL_orth, sup_bot_eq] at hsup
  have hA_surj : Function.Surjective A := LinearMap.range_eq_top.mp hL_top
  intro f
  obtain ⟨y, hy⟩ := hA_surj (eDual f)
  exact ⟨y, eDual.injective hy⟩

/-- If `F` is a finite-dimensional subspace of a real normed space `E`, `ψ : E → StrongDual ℝ E` is
continuous with `∀ y : E, ∃ x ∈ F, ψ y x ≠ 0`, and `φ : E →L[ℝ] StrongDual ℝ E` is a continuous
linear operator with `∀ x ∈ F, x ≠ 0 → ∃ y : E, φ y x ≠ 0`, then
`NormedSpace.globalGenMaxDisplacement φ ψ = ⊤`. -/
theorem globalGenMaxDisplacement_eq_top_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Submodule ℝ E} [FiniteDimensional ℝ F]
    {ψ : E → StrongDual ℝ E} (hψ : Continuous ψ)
    (φ : E →L[ℝ] StrongDual ℝ E)
    (ha2 : ∀ y : E, ∃ x ∈ F, ψ y x ≠ 0)
    (hb2 : ∀ x ∈ F, x ≠ 0 → ∃ y : E, φ y x ≠ 0) :
    globalGenMaxDisplacement φ ψ = ⊤ := by
  let m := Module.finrank ℝ F
  let b := Module.finBasis ℝ F
  let eDual := strongDualFinCLE F
  let res := restrictToSubmoduleCLM F
  have hres_surj : Function.Surjective (res.comp φ) :=
    surjective_comp_subtypeL_of_forall_ne_zero_exists φ hb2
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin m) := eDual.toContinuousLinearMap.comp (res.comp φ)
  have hA_surj : Function.Surjective A.toLinearMap := eDual.surjective.comp hres_surj
  obtain ⟨R₀, hR₀⟩ :=
    LinearMap.exists_rightInverse_of_surjective A.toLinearMap (LinearMap.range_eq_top.mpr hA_surj)
  let R : EuclideanSpace ℝ (Fin m) →L[ℝ] E := R₀.toContinuousLinearMap
  have hAR : ∀ u : EuclideanSpace ℝ (Fin m), eDual ((φ (R u)).comp F.subtypeL) = u := fun u ↦
    congr($hR₀ u)
  let g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun u ↦ eDual ((ψ (R u)).comp F.subtypeL)
  have hg_cont : Continuous g :=
    eDual.continuous.comp (res.continuous.comp (hψ.comp R.continuous))
  have hg_nonvan : ∀ u : EuclideanSpace ℝ (Fin m),
      ∃ v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin m))), inner ℝ (g u) v ≠ 0 := by
    intro u
    obtain ⟨x, hxF, hx_ne⟩ := ha2 (R u)
    let x' : F := ⟨x, hxF⟩
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ b.repr x' i)
    refine ⟨v, trivial, ?_⟩
    have hsum : (∑ i, v i • b i) = x' := b.sum_repr x'
    have hinner : inner ℝ (g u) v = ψ (R u) x := by
      change inner ℝ (eDual ((ψ (R u)).comp F.subtypeL)) v = ψ (R u) x
      rw [inner_strongDualFinCLE_eq_apply_sum, hsum]
      rfl
    rwa [hinner]
  have hg_top : globalMaxDisplacement g = ⊤ :=
    InnerProductSpace.globalMaxDisplacement_eq_top_of_forall_exists_mem_inner_ne_zero
      hg_cont hg_nonvan
  by_contra hne_top
  have hlt_top : globalGenMaxDisplacement φ ψ < ⊤ := lt_top_iff_ne_top.mpr hne_top
  have hiSup_lt : (⨆ y : E, (‖(φ y).comp F.subtypeL - (ψ y).comp F.subtypeL‖₊ : ℝ≥0∞)) < ⊤ :=
    (iSup_nnnorm_comp_subtypeL_sub_le_globalGenMaxDisplacement F φ ψ).trans_lt hlt_top
  set C : ℝ := (⨆ y : E, (‖(φ y).comp F.subtypeL - (ψ y).comp F.subtypeL‖₊ : ℝ≥0∞)).toReal
  have hres_bound : ∀ y : E, ‖(φ y).comp F.subtypeL - (ψ y).comp F.subtypeL‖ ≤ C := by
    intro y
    have hy := le_iSup (fun z : E ↦ (‖(φ z).comp F.subtypeL - (ψ z).comp F.subtypeL‖₊ : ℝ≥0∞)) y
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hy
    exact (ENNReal.ofReal_le_iff_le_toReal hiSup_lt.ne).mp hy
  have hg_lt : globalMaxDisplacement g < ⊤ := by
    refine globalMaxDisplacement_lt_top_iff_exists_bound.mpr
      ⟨‖eDual.toContinuousLinearMap‖ * C, fun u ↦ ?_⟩
    have hdiff : u - g u =
        eDual.toContinuousLinearMap ((φ (R u)).comp F.subtypeL - (ψ (R u)).comp F.subtypeL) := by
      rw [map_sub]
      change u - g u = eDual ((φ (R u)).comp F.subtypeL) - g u
      rw [hAR u]
    calc
      ‖g u - u‖ = ‖u - g u‖ := norm_sub_rev _ _
      _ = ‖eDual.toContinuousLinearMap
            ((φ (R u)).comp F.subtypeL - (ψ (R u)).comp F.subtypeL)‖ := by
        rw [hdiff]
      _ ≤ ‖eDual.toContinuousLinearMap‖ *
            ‖(φ (R u)).comp F.subtypeL - (ψ (R u)).comp F.subtypeL‖ :=
        eDual.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖eDual.toContinuousLinearMap‖ * C :=
        mul_le_mul_of_nonneg_left (hres_bound (R u))
          (ContinuousLinearMap.opNorm_nonneg eDual.toContinuousLinearMap)
  exact hg_lt.ne hg_top

/-- Negated-finiteness formulation for dual-valued generalized maximum displacements: in any real
normed space `E`, there do not exist a finite-dimensional subspace `F ⊆ E`, a continuous map
`ψ : E → StrongDual ℝ E`, and a continuous linear operator `φ : E →L[ℝ] StrongDual ℝ E` satisfying
`∀ y : E, ∃ x ∈ F, ψ y x ≠ 0`, `∀ x ∈ F, x ≠ 0 → ∃ y : E, φ y x ≠ 0`, and
`NormedSpace.globalGenMaxDisplacement φ ψ < ⊤`. -/
theorem not_exists_finiteDimensional_globalGenMaxDisplacement_lt_top
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ¬ ∃ (F : Submodule ℝ E) (_ : FiniteDimensional ℝ F)
      (ψ : E → StrongDual ℝ E) (φ : E →L[ℝ] StrongDual ℝ E),
      Continuous ψ ∧
        (∀ y : E, ∃ x ∈ F, ψ y x ≠ 0) ∧
        (∀ x ∈ F, x ≠ 0 → ∃ y : E, φ y x ≠ 0) ∧
        globalGenMaxDisplacement φ ψ < ⊤ := by
  rintro ⟨F, hF, ψ, φ, hψ, ha2, hb2, hlt⟩
  exact hlt.ne (globalGenMaxDisplacement_eq_top_of_finiteDimensional hψ φ ha2 hb2)

end DualSubspaceDisplacement

section ConcreteBanachWitness

/-- Concrete infinite-dimensional non-Hilbert Banach-space witness on `ℓ^∞(ℕ, ℝ)`
(`lp (fun _ : ℕ ↦ ℝ) ⊤`) with the two-dimensional coordinate plane `F = span {e₀, e₁}`, continuous
linear operator `φ y x = y 0 * x 0 + y 1 * x 1`, and continuous nonlinear dual-valued map
`ψ y x = ((y 0) ^ 2 + 1) * x 0 + y 1 * x 1`, jointly certifying infinite dimensionality and failure
of the parallelogram law on `ℓ^∞(ℕ, ℝ)`, `dim F = 2`, both subspace separation hypotheses, and
`NormedSpace.globalGenMaxDisplacement φ ψ = ⊤`. -/
theorem lp_top_plane_genMaxDisplacement_witness :
    let F : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
      Submodule.span ℝ {lp.single ⊤ 0 (1 : ℝ), lp.single ⊤ 1 (1 : ℝ)}
    let e₀ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ⊤ 0
    let e₁ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ⊤ 1
    let φ : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
      e₀.smulRight e₀ + e₁.smulRight e₁
    let ψ : lp (fun _ : ℕ ↦ ℝ) ⊤ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
      fun y ↦ ((y 0) ^ 2 + 1) • e₀ + (y 1) • e₁
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) ∧
      (∃ u v : lp (fun _ : ℕ ↦ ℝ) ⊤, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 ≠ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) ∧
      FiniteDimensional ℝ F ∧
      Module.finrank ℝ F = 2 ∧
      (∀ y x : lp (fun _ : ℕ ↦ ℝ) ⊤, φ y x = y 0 * x 0 + y 1 * x 1) ∧
      (∀ y x : lp (fun _ : ℕ ↦ ℝ) ⊤, ψ y x = ((y 0) ^ 2 + 1) * x 0 + y 1 * x 1) ∧
      Continuous ψ ∧
      (∀ y : lp (fun _ : ℕ ↦ ℝ) ⊤, ∃ x ∈ F, ψ y x ≠ 0) ∧
      (∀ x ∈ F, x ≠ 0 → ∃ y : lp (fun _ : ℕ ↦ ℝ) ⊤, φ y x ≠ 0) ∧
      globalGenMaxDisplacement φ ψ = ⊤ := by
  intro F e₀ e₁ φ ψ
  have hnot_fd : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
    Metric.not_finiteDimensional_lp_nat_top
  have hnot_hilb : ∃ u v : lp (fun _ : ℕ ↦ ℝ) ⊤,
      ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 ≠ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    let u : lp (fun _ : ℕ ↦ ℝ) ⊤ := lp.single ⊤ 0 (1 : ℝ)
    let v : lp (fun _ : ℕ ↦ ℝ) ⊤ := lp.single ⊤ 1 (1 : ℝ)
    refine ⟨u, v, ?_⟩
    have hu : ‖u‖ = 1 := by simp [u, lp.norm_single ENNReal.zero_lt_top]
    have hv : ‖v‖ = 1 := by simp [v, lp.norm_single ENNReal.zero_lt_top]
    have huv_add : ‖u + v‖ = 1 := by
      refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_) ?_
      · rcases eq_or_ne n 0 with rfl | hn0
        · simp [u, v]
        · rcases eq_or_ne n 1 with rfl | hn1
          · simp [u, v]
          · simp [u, v, Pi.single_eq_of_ne hn0, Pi.single_eq_of_ne hn1]
      · simpa [u, v] using lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) (u + v) 0
    have huv_sub : ‖u - v‖ = 1 := by
      refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_) ?_
      · rcases eq_or_ne n 0 with rfl | hn0
        · simp [u, v]
        · rcases eq_or_ne n 1 with rfl | hn1
          · simp [u, v]
          · simp [u, v, Pi.single_eq_of_ne hn0, Pi.single_eq_of_ne hn1]
      · simpa [u, v] using lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) (u - v) 0
    rw [hu, hv, huv_add, huv_sub]
    norm_num
  have hF_fd : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  have hF_dim : Module.finrank ℝ F = 2 := finrank_span_lp_single_zero_one ⊤
  have hφ_apply : ∀ y x : lp (fun _ : ℕ ↦ ℝ) ⊤, φ y x = y 0 * x 0 + y 1 * x 1 := by
    intro y x
    simp [φ, e₀, e₁]
  have hψ_apply : ∀ y x : lp (fun _ : ℕ ↦ ℝ) ⊤, ψ y x = ((y 0) ^ 2 + 1) * x 0 + y 1 * x 1 := by
    intro y x
    simp [ψ, e₀, e₁]
  have hψ_cont : Continuous ψ :=
    (((e₀.continuous.pow 2).add continuous_const).smul continuous_const).add
      (e₁.continuous.smul continuous_const)
  have ha2 : ∀ y : lp (fun _ : ℕ ↦ ℝ) ⊤, ∃ x ∈ F, ψ y x ≠ 0 := by
    intro y
    refine ⟨lp.single ⊤ 0 (1 : ℝ), Submodule.subset_span (Set.mem_insert _ _), ?_⟩
    rw [hψ_apply]
    have h00 : (lp.single ⊤ 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) ⊤) 0 = 1 := by simp
    have h10 : (lp.single ⊤ 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) ⊤) 1 = 0 := by simp
    rw [h00, h10, mul_one, mul_zero, add_zero]
    positivity
  have hb2 : ∀ x ∈ F, x ≠ 0 → ∃ y : lp (fun _ : ℕ ↦ ℝ) ⊤, φ y x ≠ 0 := by
    intro x hxF hx_ne
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hxF
    have hx0 : x 0 = a := by
      have h := congrArg e₀ hab.symm
      rw [map_add, map_smul, map_smul] at h
      simpa [e₀] using h
    have hx1 : x 1 = b := by
      have h := congrArg e₁ hab.symm
      rw [map_add, map_smul, map_smul] at h
      simpa [e₁] using h
    refine ⟨x, ?_⟩
    rw [hφ_apply]
    intro hzero
    have ha0 : a = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hb0 : b = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    apply hx_ne
    rw [← hab, ha0, hb0, zero_smul, zero_smul, add_zero]
  have hdisp : globalGenMaxDisplacement φ ψ = ⊤ :=
    globalGenMaxDisplacement_eq_top_of_finiteDimensional hψ_cont φ ha2 hb2
  exact ⟨hnot_fd, hnot_hilb, hF_fd, hF_dim, hφ_apply, hψ_apply, hψ_cont, ha2, hb2, hdisp⟩

end ConcreteBanachWitness

end NormedSpace

end Papers.arxiv_2502_00746
