module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Olga Maleva, "Extreme non-differentiability of typical Lipschitz mappings",
arXiv:2504.04117, https://arxiv.org/abs/2504.04117 (published in Forum of Mathematics, Sigma 14
(2026) e93, DOI: 10.1017/fms.2026.10236). Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Calculus.Gateaux
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2504_04117.Appendix

/-!
# Smooth Approximation of Lipschitz Mappings

This file formalizes the partition-of-unity gluing and uniform Gâteaux differentiability results
from Section 5 of Michael Dymond and Olga Maleva, "Extreme non-differentiability of typical
Lipschitz mappings" (`arXiv:2504.04117v1`).

## Main declarations

- `smoothLipschitzApprox`: smooth Lipschitz approximations on a set.
- `partitionOfUnityApprox`: glued smooth approximation via a partition of unity.
- `contDiffOn_and_lipschitzOnWith_partitionOfUnityApprox`: regularity, uniform error,
  and Lipschitz constant bound for `partitionOfUnityApprox`.
- `norm_fderiv_partitionOfUnityApprox_sub_le`: Fréchet derivative approximation bound
  for `partitionOfUnityApprox`.
- `IsUniformlyGateauxDiffOn`: uniform Gâteaux differentiability on a set.
- `continuousOn_gateauxDeriv_apply_of_isUniformlyGateauxDiffOn`: strong-operator
  continuity of the Gâteaux derivative of a continuous uniformly Gâteaux differentiable mapping.
- `contDiffOn_and_hasFDerivAt_of_isUniformlyGateauxDiffOn`: finite-dimensional `C¹`
  upgrade for uniformly Gâteaux differentiable mappings.
- `uniformGateauxEllOneCounterexample`, `uniformGateauxEllOneDeriv`,
  `lipschitzWith_one_uniformGateauxEllOneCounterexample`,
  `isUniformlyGateauxDiffOn_uniformGateauxEllOneCounterexample`,
  `not_differentiableAt_uniformGateauxEllOneCounterexample_zero`,
  `not_contDiffOn_one_uniformGateauxEllOneCounterexample`: globally `1`-Lipschitz
  uniformly Gâteaux differentiable functional on `ℓ¹` that is not Fréchet differentiable at `0`.

## Source correspondence

- `\label{def:sla}`: `smoothLipschitzApprox`, `smoothLipschitzApprox_def`,
  `mem_smoothLipschitzApprox_iff`.
- `\label{lemma:SLA}`: `partitionOfUnityApprox`, `partitionOfUnityApprox_def`,
  `partitionOfUnityApprox_of_mem`, `partitionOfUnityApprox_of_notMem`,
  `contDiffOn_and_lipschitzOnWith_partitionOfUnityApprox`,
  `norm_fderiv_partitionOfUnityApprox_sub_le`.
- `\label{def:unif-gat}`: `IsUniformlyGateauxDiffOn`, `isUniformlyGateauxDiffOn_def`,
  `isUniformlyGateauxDiffOn_iff`.
- `\label{lemma:uni_gat_implies_smooth}`:
  `continuousOn_gateauxDeriv_apply_of_isUniformlyGateauxDiffOn`,
  `contDiffOn_and_hasFDerivAt_of_isUniformlyGateauxDiffOn`, and the `ℓ¹` counterexample
  (`uniformGateauxEllOneCounterexample`, `not_contDiffOn_one_uniformGateauxEllOneCounterexample`).

## Formalization Notes

- Statement discrepancy in `\label{lemma:uni_gat_implies_smooth}`: the proof in `td25.tex`
  selects $\delta = \min(\delta(\mathbf{u}, \varepsilon / 4), r / 2)$ depending on the unit
  direction $\mathbf{u}$ (and implicitly uses local Lipschitz continuity of $f$), which proves
  strong-operator continuity of $D_G f$
  (`continuousOn_gateauxDeriv_apply_of_isUniformlyGateauxDiffOn`) rather than operator-norm
  continuity on general Banach spaces. On $\ell^1$, `uniformGateauxEllOneCounterexample` is
  globally $1$-Lipschitz and uniformly Gâteaux differentiable on all of $\ell^1$, yet fails to be
  Fréchet differentiable at $0$ and is therefore not $C^1$. Under the additional
  finite-dimensionality assumption `[FiniteDimensional ℝ X]`, operator-norm continuity holds
  automatically and yields `ContDiffOn ℝ 1`
  (`contDiffOn_and_hasFDerivAt_of_isUniformlyGateauxDiffOn`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2504_04117

/-! ### Definition 5.1 and Lemma 5.2: Smooth Lipschitz approximations and partitions of unity -/

section PartitionOfUnityApproxDef

variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Glued smooth approximation `htilde` assembled from local approximations `hk k` weighted by a
partition of unity `φ k` on `U`, equal to `h` outside `U`. -/
noncomputable def partitionOfUnityApprox (h : X → Y) (U : Set X) (φ : ℕ → X → ℝ)
    (hk : ℕ → X → Y) (x : X) : Y := by
  classical exact if x ∈ U then ∑' k, φ k x • hk k x else h x

theorem partitionOfUnityApprox_def (h : X → Y) (U : Set X) (φ : ℕ → X → ℝ) (hk : ℕ → X → Y)
    (x : X) :
    partitionOfUnityApprox h U φ hk x =
      by classical exact if x ∈ U then ∑' k, φ k x • hk k x else h x :=
  rfl

@[simp, grind =]
theorem partitionOfUnityApprox_of_mem {h : X → Y} {U : Set X} {φ : ℕ → X → ℝ} {hk : ℕ → X → Y}
    {x : X} (hx : x ∈ U) :
    partitionOfUnityApprox h U φ hk x = ∑' k, φ k x • hk k x := by
  simp [partitionOfUnityApprox, hx]

@[simp, grind =]
theorem partitionOfUnityApprox_of_notMem {h : X → Y} {U : Set X} {φ : ℕ → X → ℝ} {hk : ℕ → X → Y}
    {x : X} (hx : x ∉ U) :
    partitionOfUnityApprox h U φ hk x = h x := by
  simp [partitionOfUnityApprox, hx]

end PartitionOfUnityApproxDef

section SmoothLipschitzApprox

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Smooth Lipschitz approximations of `h : X → Y` on `U ⊆ X` within uniform error `θ`:
mappings `g : X → Y` that are Lipschitz on `U`, `C¹`-smooth on `U`, and satisfy
`‖g x - h x‖ ≤ θ` for every `x ∈ U`. -/
def smoothLipschitzApprox (h : X → Y) (U : Set X) (θ : ℝ) : Set (X → Y) :=
  {g : X → Y | (∃ K : ℝ≥0, LipschitzOnWith K g U) ∧ ContDiffOn ℝ 1 g U ∧
    ∀ x ∈ U, ‖g x - h x‖ ≤ θ}

theorem smoothLipschitzApprox_def (h : X → Y) (U : Set X) (θ : ℝ) :
    smoothLipschitzApprox h U θ =
      {g : X → Y | (∃ K : ℝ≥0, LipschitzOnWith K g U) ∧ ContDiffOn ℝ 1 g U ∧
        ∀ x ∈ U, ‖g x - h x‖ ≤ θ} :=
  rfl

@[simp, grind =]
theorem mem_smoothLipschitzApprox_iff {h g : X → Y} {U : Set X} {θ : ℝ} :
    g ∈ smoothLipschitzApprox h U θ ↔
      (∃ K : ℝ≥0, LipschitzOnWith K g U) ∧ ContDiffOn ℝ 1 g U ∧ ∀ x ∈ U, ‖g x - h x‖ ≤ θ :=
  Iff.rfl

/-- Helper computing a locally finite open neighborhood in `U` on which `partitionOfUnityApprox`
reduces to a finite sum of `C¹` terms, and identifying its Fréchet derivative. -/
private lemma exists_local_finset_sum_and_hasFDerivAt
    (h : X → Y) {U : Set X} (hU_open : IsOpen U)
    {φ : ℕ → X → ℝ} (hφ_smooth : ∀ k, ContDiffOn ℝ 1 (φ k) U)
    (hφ_lf : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {k | (tsupport (φ k) ∩ V).Nonempty}.Finite)
    (hφ_sum : ∀ x ∈ U, ∑' k, φ k x = 1)
    {A : ℕ → Set X} (hA_open : ∀ k, IsOpen (A k)) (hφA : ∀ k, tsupport (φ k) ⊆ A k)
    {hk : ℕ → X → Y} (hhk_smooth : ∀ k, ContDiffOn ℝ 1 (hk k) (A k))
    {x : X} (hx : x ∈ U) :
    ∃ (I : Finset ℕ) (W : Set X), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      (∀ k ∉ I, ∀ y ∈ W, φ k y = 0) ∧
      (∀ y ∈ W, partitionOfUnityApprox h U φ hk y = ∑ k ∈ I, φ k y • hk k y) ∧
      ContDiffOn ℝ 1 (partitionOfUnityApprox h U φ hk) W ∧
      HasFDerivAt (partitionOfUnityApprox h U φ hk)
        (∑ k ∈ I, (φ k x • fderiv ℝ (hk k) x +
          (fderiv ℝ (φ k) x).smulRight (hk k x - h x))) x := by
  obtain ⟨V₀, hV₀_nhds, hV₀_fin⟩ := hφ_lf x hx
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hU_open.mem_nhds hx) hV₀_nhds)
  let W : Set X := Metric.ball x r
  have hxW : x ∈ W := Metric.mem_ball_self hr_pos
  have hWU : W ⊆ U := fun y hy ↦ (hr_sub hy).1
  have hW_fin : {k | (tsupport (φ k) ∩ W).Nonempty}.Finite :=
    hV₀_fin.subset fun k ⟨z, hz1, hz2⟩ ↦ ⟨z, hz1, (hr_sub hz2).2⟩
  let I : Finset ℕ := hW_fin.toFinset
  have hφ_zero_W : ∀ k ∉ I, ∀ y ∈ W, φ k y = 0 := fun k hk y hy ↦ by
    by_contra hne; exact hk (hW_fin.mem_toFinset.mpr ⟨y, subset_closure hne, hy⟩)
  have heq_W : ∀ y ∈ W, partitionOfUnityApprox h U φ hk y = ∑ k ∈ I, φ k y • hk k y := fun y hy ↦ by
    rw [partitionOfUnityApprox_of_mem (hWU hy)]
    exact tsum_eq_sum fun k hk ↦ by simp [hφ_zero_W k hk y hy]
  have hterm_cd : ∀ k ∈ I, ContDiffOn ℝ 1 (fun y ↦ φ k y • hk k y) W := by
    intro k _ y hy
    by_cases hy_supp : y ∈ tsupport (φ k)
    · exact (((hφ_smooth k).contDiffAt (hU_open.mem_nhds (hWU hy))).smul
        ((hhk_smooth k).contDiffAt ((hA_open k).mem_nhds (hφA k hy_supp)))).contDiffWithinAt
    · refine (contDiffAt_const (c := (0 : Y)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy_supp] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  have hterm_fd : ∀ k ∈ I, HasFDerivAt (fun y ↦ φ k y • hk k y)
      (φ k x • fderiv ℝ (hk k) x + (fderiv ℝ (φ k) x).smulRight (hk k x)) x := by
    intro k _
    by_cases hx_supp : x ∈ tsupport (φ k)
    · exact (((hφ_smooth k).differentiableOn one_ne_zero x hx).differentiableAt
        (hU_open.mem_nhds hx)).hasFDerivAt.smul
        (((hhk_smooth k).differentiableOn one_ne_zero x (hφA k hx_supp)).differentiableAt
          ((hA_open k).mem_nhds (hφA k hx_supp))).hasFDerivAt
    · have hzero_φ : φ k =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx_supp] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      have hzero_prod : (fun z ↦ φ k z • hk k z) =ᶠ[𝓝 x] 0 :=
        hzero_φ.mono fun z hz ↦ by simp [hz]
      have hdφx : fderiv ℝ (φ k) x = 0 :=
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hzero_φ).fderiv
      simpa [hzero_φ.eq_of_nhds, hdφx] using
        (hasFDerivAt_const (0 : Y) x).congr_of_eventuallyEq hzero_prod
  have hsum_fd : HasFDerivAt (fun y ↦ ∑ k ∈ I, φ k y • hk k y)
      (∑ k ∈ I, (φ k x • fderiv ℝ (hk k) x + (fderiv ℝ (φ k) x).smulRight (hk k x))) x := by
    rw [show (fun y ↦ ∑ k ∈ I, φ k y • hk k y) = ∑ k ∈ I, fun y ↦ φ k y • hk k y by
      ext y; simp [Finset.sum_apply]]
    exact HasFDerivAt.sum hterm_fd
  have hφ_sum_W : (fun y ↦ ∑ k ∈ I, φ k y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds hxW] with y hy
    rw [← hφ_sum y (hWU hy)]
    exact (tsum_eq_sum fun k hk ↦ hφ_zero_W k hk y hy).symm
  have hdφ_sum_zero : ∑ k ∈ I, fderiv ℝ (φ k) x = 0 := by
    have h1 : HasFDerivAt (fun y ↦ ∑ k ∈ I, φ k y) (∑ k ∈ I, fderiv ℝ (φ k) x) x := by
      rw [show (fun y ↦ ∑ k ∈ I, φ k y) = ∑ k ∈ I, φ k by ext y; simp [Finset.sum_apply]]
      exact HasFDerivAt.sum fun k _ ↦
        (((hφ_smooth k).differentiableOn one_ne_zero x hx).differentiableAt
          (hU_open.mem_nhds hx)).hasFDerivAt
    exact h1.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hφ_sum_W)
  have hcancel : ∑ k ∈ I, (fderiv ℝ (φ k) x).smulRight (h x) = 0 := by
    ext v
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, zero_apply, ← Finset.sum_smul]
    rw [show ∑ k ∈ I, fderiv ℝ (φ k) x v = 0 by
      simpa using congrArg (fun L : X →L[ℝ] ℝ ↦ L v) hdφ_sum_zero, zero_smul]
  have hderiv_eq : ∑ k ∈ I, (φ k x • fderiv ℝ (hk k) x + (fderiv ℝ (φ k) x).smulRight (hk k x)) =
      ∑ k ∈ I, (φ k x • fderiv ℝ (hk k) x + (fderiv ℝ (φ k) x).smulRight (hk k x - h x)) := by
    calc ∑ k ∈ I, (φ k x • fderiv ℝ (hk k) x + (fderiv ℝ (φ k) x).smulRight (hk k x))
        = ∑ k ∈ I, (φ k x • fderiv ℝ (hk k) x + (fderiv ℝ (φ k) x).smulRight (hk k x)) -
            ∑ k ∈ I, (fderiv ℝ (φ k) x).smulRight (h x) := by rw [hcancel, sub_zero]
      _ = ∑ k ∈ I, (φ k x • fderiv ℝ (hk k) x +
            (fderiv ℝ (φ k) x).smulRight (hk k x - h x)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ext v; simp [smul_sub]; abel
  refine ⟨I, W, isOpen_ball, hxW, hWU, hφ_zero_W, heq_W, (ContDiffOn.sum hterm_cd).congr heq_W, ?_⟩
  rw [← hderiv_eq]
  exact hsum_fd.congr_of_eventuallyEq
    (Filter.mem_of_superset (isOpen_ball.mem_nhds hxW) heq_W)

/-- Bound on `‖(fderiv ℝ (φ k) x).smulRight (hk k x - h x)‖` using the indicator of `tsupport`. -/
private lemma norm_smulRight_fderiv_le_indicator
    {U : Set X} (hU_open : IsOpen U) {h : X → Y} {φ : ℕ → X → ℝ} {Lφ : ℕ → ℝ≥0}
    (hφ_lip : ∀ k, LipschitzOnWith (Lφ k) (φ k) U) {θk : ℕ → ℝ}
    {A : ℕ → Set X} (hφA : ∀ k, tsupport (φ k) ⊆ A k)
    {hk : ℕ → X → Y} (hhk : ∀ k, hk k ∈ smoothLipschitzApprox h (A k) (θk k))
    (k : ℕ) {x : X} (hxU : x ∈ U) :
    ‖(fderiv ℝ (φ k) x).smulRight (hk k x - h x)‖ ≤
      by classical exact if x ∈ tsupport (φ k) then (Lφ k : ℝ) * θk k else 0 := by
  classical
  split_ifs with hx_supp
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (norm_fderiv_le_of_lipschitzOn ℝ (hU_open.mem_nhds hxU) (hφ_lip k))
      ((mem_smoothLipschitzApprox_iff.mp (hhk k)).2.2 x (hφA k hx_supp))
      (norm_nonneg _) (Lφ k).coe_nonneg
  · have hzero_φ : φ k =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx_supp] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    rw [((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hzero_φ).fderiv]
    simp

/-- Assembling local smooth Lipschitz approximations `(hk k)` via a locally finite `C¹` Lipschitz
partition of unity `(φ k)` on `U ⊆ Q`: the glued mapping `partitionOfUnityApprox h U φ hk` is
continuous on `Q`, `C¹` on `U`, uniformly within `θ` of `h` on `Q`, and Lipschitz on `Q` whenever
the local approximations have a common Lipschitz bound `M` on `(A k)`. -/
theorem contDiffOn_and_lipschitzOnWith_partitionOfUnityApprox
    {Q U : Set X} (hQ_closed : IsClosed Q) (hUQ : U ⊆ Q) (hU_open : IsOpen U)
    {h : X → Y} {Lh : ℝ≥0} (hh_lip : LipschitzOnWith Lh h Q)
    {φ : ℕ → X → ℝ} {Lφ : ℕ → ℝ≥0}
    (hφ_smooth : ∀ k, ContDiffOn ℝ 1 (φ k) U)
    (hφ_lip : ∀ k, LipschitzOnWith (Lφ k) (φ k) U)
    (hφ_nonneg : ∀ k x, x ∈ U → 0 ≤ φ k x)
    (hφ_supp : ∀ k, tsupport (φ k) ⊆ U)
    (hφ_lf : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {k | (tsupport (φ k) ∩ V).Nonempty}.Finite)
    (hφ_sum : ∀ x ∈ U, ∑' k, φ k x = 1)
    {θ : ℝ} (hθ : 0 < θ) {θk : ℕ → ℝ} (hθk_pos : ∀ k, 0 < θk k)
    (hsumm : Summable (fun k ↦ (1 + (Lφ k : ℝ)) * θk k))
    (hsum_le : ∑' k, (1 + (Lφ k : ℝ)) * θk k ≤ θ)
    {A : ℕ → Set X} (hA_open : ∀ k, IsOpen (A k))
    (hφA : ∀ k, tsupport (φ k) ⊆ A k)
    {hk : ℕ → X → Y} (hhk : ∀ k, hk k ∈ smoothLipschitzApprox h (A k) (θk k)) :
    ContinuousOn (partitionOfUnityApprox h U φ hk) Q ∧
      ContDiffOn ℝ 1 (partitionOfUnityApprox h U φ hk) U ∧
      (∀ x ∈ Q, ‖partitionOfUnityApprox h U φ hk x - h x‖ ≤ θ) ∧
      ∀ M : ℝ≥0, (∀ k, LipschitzOnWith M (hk k) (A k)) →
        LipschitzOnWith (max Lh (⟨θ, hθ.le⟩ + M)) (partitionOfUnityApprox h U φ hk) Q := by
  let htilde := partitionOfUnityApprox h U φ hk
  have hθk_le_prod : ∀ k, θk k ≤ (1 + (Lφ k : ℝ)) * θk k := fun k ↦ by
    simpa using mul_le_mul_of_nonneg_right (by linarith [(Lφ k).coe_nonneg] : (1 : ℝ) ≤ 1 + Lφ k)
      (hθk_pos k).le
  have hLφθk_le_prod : ∀ k, (Lφ k : ℝ) * θk k ≤ (1 + (Lφ k : ℝ)) * θk k := fun k ↦
    mul_le_mul_of_nonneg_right (by linarith) (hθk_pos k).le
  have hθk_summ : Summable θk := hsumm.of_nonneg_of_le (fun k ↦ (hθk_pos k).le) hθk_le_prod
  have hLφθk_summ : Summable (fun k ↦ (Lφ k : ℝ) * θk k) :=
    hsumm.of_nonneg_of_le (fun k ↦ mul_nonneg (Lφ k).coe_nonneg (hθk_pos k).le) hLφθk_le_prod
  have hθk_sum_le : ∑' k, θk k ≤ θ :=
    (Summable.tsum_le_tsum hθk_le_prod hθk_summ hsumm).trans hsum_le
  have hLφθk_sum_le : ∑' k, (Lφ k : ℝ) * θk k ≤ θ :=
    (Summable.tsum_le_tsum hLφθk_le_prod hLφθk_summ hsumm).trans hsum_le
  have hφ_le_one : ∀ k, ∀ x ∈ U, φ k x ≤ 1 := by
    intro k x hx
    obtain ⟨V, hV, hV_fin⟩ := hφ_lf x hx
    have hsupp_fin : (Function.support fun j ↦ φ j x).Finite :=
      hV_fin.subset fun j hj ↦ ⟨x, subset_closure hj, mem_of_mem_nhds hV⟩
    have hsumm_x : Summable fun j ↦ φ j x :=
      summable_of_ne_finset_zero (s := hsupp_fin.toFinset) fun j hj ↦ by
        by_contra hne; exact hj (hsupp_fin.mem_toFinset.mpr hne)
    rw [← hφ_sum x hx]
    exact Summable.le_tsum hsumm_x k fun j _ ↦ hφ_nonneg j x hx
  have hterm_err : ∀ k, ∀ x ∈ U, ‖φ k x • (hk k x - h x)‖ ≤ θk k := by
    intro k x hx
    by_cases hzero : φ k x = 0
    · simp [hzero, (hθk_pos k).le]
    · rw [norm_smul, Real.norm_of_nonneg (hφ_nonneg k x hx)]
      exact (mul_le_mul (hφ_le_one k x hx)
        ((mem_smoothLipschitzApprox_iff.mp (hhk k)).2.2 x (hφA k (subset_closure hzero)))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hhtilde_smooth : ContDiffOn ℝ 1 htilde U := by
    intro x hx
    obtain ⟨_, W, hW_open, hxW, _, _, _, hcdW, _⟩ :=
      exists_local_finset_sum_and_hasFDerivAt h hU_open hφ_smooth hφ_lf hφ_sum hA_open hφA
        (fun k ↦ (mem_smoothLipschitzApprox_iff.mp (hhk k)).2.1) hx
    exact (hcdW.contDiffAt (hW_open.mem_nhds hxW)).contDiffWithinAt
  have hdiff_U : ∀ x ∈ U, ∃ I : Finset ℕ, (∀ k ∉ I, φ k x = 0) ∧
      htilde x - h x = ∑ k ∈ I, φ k x • (hk k x - h x) := by
    intro x hxU
    obtain ⟨I, _, _, hxW, _, hφ_zero_W, heq_W, _, _⟩ :=
      exists_local_finset_sum_and_hasFDerivAt h hU_open hφ_smooth hφ_lf hφ_sum hA_open hφA
        (fun k ↦ (mem_smoothLipschitzApprox_iff.mp (hhk k)).2.1) hxU
    have hsum1 : ∑ k ∈ I, φ k x = 1 := by
      rw [← hφ_sum x hxU]; exact (tsum_eq_sum fun k hk ↦ hφ_zero_W k hk x hxW).symm
    refine ⟨I, fun k hk ↦ hφ_zero_W k hk x hxW, ?_⟩
    dsimp only [htilde]
    rw [heq_W x hxW]
    calc (∑ k ∈ I, φ k x • hk k x) - h x
        = (∑ k ∈ I, φ k x • hk k x) - (∑ k ∈ I, φ k x) • h x := by rw [hsum1, one_smul]
      _ = ∑ k ∈ I, φ k x • (hk k x - h x) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  have hhtilde_err : ∀ x ∈ Q, ‖htilde x - h x‖ ≤ θ := by
    intro x _
    by_cases hxU : x ∈ U
    · obtain ⟨I, _, hdiff⟩ := hdiff_U x hxU
      rw [hdiff]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hterm_err k x hxU).trans
        ((hθk_summ.sum_le_tsum I fun k _ ↦ (hθk_pos k).le).trans hθk_sum_le))
    · simp [htilde, hxU, hθ.le]
  have hhtilde_cont : ContinuousOn htilde Q := by
    intro x₀ hx₀Q
    by_cases hx₀U : x₀ ∈ U
    · exact (hhtilde_smooth.continuousOn.continuousAt (hU_open.mem_nhds hx₀U)).continuousWithinAt
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨N, hN_tail⟩ :=
        ((tendsto_sum_nat_add θk).eventually (gt_mem_nhds (half_pos hε))).exists
      have hevade_fin : (⋂ i ∈ Finset.range N, (tsupport (φ i))ᶜ) ∈ 𝓝 x₀ :=
        (Filter.biInter_finset_mem (Finset.range N)).mpr fun i _ ↦
          isClosed_closure.isOpen_compl.mem_nhds fun hmem ↦ hx₀U (hφ_supp i hmem)
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp hevade_fin
      set η : ℝ := min r₀ (ε / (2 * ((Lh : ℝ) + 1)))
      refine ⟨η, lt_min hr₀_pos (div_pos hε (by positivity)), fun x hxQ hdist ↦ ?_⟩
      have hh_diff : ‖h x - h x₀‖ < ε / 2 := by
        calc ‖h x - h x₀‖ ≤ ((Lh : ℝ) + 1) * dist x x₀ := by
              rw [dist_eq_norm]
              exact (hh_lip.norm_sub_le hxQ hx₀Q).trans
                (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
          _ < ((Lh : ℝ) + 1) * (ε / (2 * ((Lh : ℝ) + 1))) :=
              mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) (by positivity)
          _ = ε / 2 := by field_simp
      rw [dist_eq_norm, show htilde x₀ = h x₀ from partitionOfUnityApprox_of_notMem hx₀U]
      by_cases hxU : x ∈ U
      · have hφ_vanish : ∀ i < N, φ i x = 0 := fun i hi ↦
          image_eq_zero_of_notMem_tsupport
            (mem_iInter₂.mp (hr₀ (hdist.trans_le (min_le_left _ _))) i (Finset.mem_range.mpr hi))
        obtain ⟨I, _, hdiff⟩ := hdiff_U x hxU
        let I' : Finset ℕ := I.filter (N ≤ ·)
        have hsum_I' : ∑ k ∈ I, φ k x • (hk k x - h x) = ∑ k ∈ I', φ k x • (hk k x - h x) := by
          rw [← Finset.sum_filter_add_sum_filter_not I (N ≤ ·)]
          suffices ∑ k ∈ I.filter (fun k ↦ ¬ N ≤ k), φ k x • (hk k x - h x) = 0 by
            rw [this, add_zero]
          exact Finset.sum_eq_zero fun k hk ↦ by
            simp [hφ_vanish k (not_le.mp (Finset.mem_filter.mp hk).2)]
        have hsum_shift : ∑ k ∈ I', θk k ≤ ∑' j, θk (j + N) := by
          rw [show ∑ k ∈ I', θk k = ∑ j ∈ I'.image (· - N), θk (j + N) from
            Finset.sum_bij (fun k _ ↦ k - N) (fun k hk ↦ Finset.mem_image_of_mem _ hk)
              (fun k₁ hk₁ k₂ hk₂ heq ↦ by
                have := (Finset.mem_filter.mp hk₁).2
                have := (Finset.mem_filter.mp hk₂).2
                omega)
              (fun j hj ↦ by obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj; exact ⟨k, hk, rfl⟩)
              (fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_filter.mp hk).2])]
          exact (hθk_summ.comp_injective (add_left_injective N)).sum_le_tsum _
            fun j _ ↦ (hθk_pos (j + N)).le
        have herr_I : ‖htilde x - h x‖ < ε / 2 := by
          rw [hdiff, hsum_I']
          exact ((norm_sum_le _ _).trans
            ((Finset.sum_le_sum fun k _ ↦ hterm_err k x hxU).trans hsum_shift)).trans_lt hN_tail
        exact (norm_sub_le_norm_sub_add_norm_sub (htilde x) (h x) (h x₀)).trans_lt
          ((add_lt_add herr_I hh_diff).trans_eq (add_halves ε))
      · simp only [htilde, partitionOfUnityApprox_of_notMem hxU]
        exact hh_diff.trans (by linarith)
  refine ⟨hhtilde_cont, hhtilde_smooth, hhtilde_err, fun M hhk_M ↦ ?_⟩
  have hfderiv_le : ∀ x ∈ U, ‖fderiv ℝ htilde x‖ ≤ ((⟨θ, hθ.le⟩ + M : ℝ≥0) : ℝ) := by
    intro x hxU
    obtain ⟨I, W, _, hxW, _, hφ_zero_W, _, _, hfd_x⟩ :=
      exists_local_finset_sum_and_hasFDerivAt h hU_open hφ_smooth hφ_lf hφ_sum hA_open hφA
        (fun k ↦ (mem_smoothLipschitzApprox_iff.mp (hhk k)).2.1) hxU
    dsimp only [htilde]
    rw [hfd_x.fderiv]
    have hsum1 : ∑ k ∈ I, φ k x = 1 := by
      rw [← hφ_sum x hxU]; exact (tsum_eq_sum fun k hk ↦ hφ_zero_W k hk x hxW).symm
    have hterm1 : ∀ k ∈ I, ‖φ k x • fderiv ℝ (hk k) x‖ ≤ φ k x * (M : ℝ) := by
      intro k _
      by_cases hzero : φ k x = 0
      · simp [hzero]
      · rw [norm_smul, Real.norm_of_nonneg (hφ_nonneg k x hxU)]
        exact mul_le_mul_of_nonneg_left
          (norm_fderiv_le_of_lipschitzOn ℝ
            ((hA_open k).mem_nhds (hφA k (subset_closure hzero))) (hhk_M k))
          (hφ_nonneg k x hxU)
    have hterm2 : ∀ k ∈ I,
        ‖(fderiv ℝ (φ k) x).smulRight (hk k x - h x)‖ ≤ (Lφ k : ℝ) * θk k := fun k _ ↦ by
      classical
      refine (norm_smulRight_fderiv_le_indicator hU_open hφ_lip hφA hhk k hxU).trans ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Lφ k).coe_nonneg (hθk_pos k).le
    calc ‖∑ k ∈ I, (φ k x • fderiv ℝ (hk k) x + (fderiv ℝ (φ k) x).smulRight (hk k x - h x))‖
        ≤ (∑ k ∈ I, φ k x * (M : ℝ)) + ∑ k ∈ I, (Lφ k : ℝ) * θk k := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ norm_add_le _ _).trans ?_)
          rw [Finset.sum_add_distrib]
          exact add_le_add (Finset.sum_le_sum hterm1) (Finset.sum_le_sum hterm2)
      _ ≤ θ + (M : ℝ) := by
          have h1 : ∑ k ∈ I, φ k x * (M : ℝ) = (M : ℝ) := by rw [← Finset.sum_mul, hsum1, one_mul]
          have h2 := (hLφθk_summ.sum_le_tsum I
            fun k _ ↦ mul_nonneg (Lφ k).coe_nonneg (hθk_pos k).le).trans hLφθk_sum_le
          linarith
      _ = ((⟨θ, hθ.le⟩ + M : ℝ≥0) : ℝ) := rfl
  have hloc_U : ∀ x ∈ U, ∃ s ∈ 𝓝 x, LipschitzOnWith (⟨θ, hθ.le⟩ + M) htilde s := by
    intro x hxU
    obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU_open x hxU
    refine ⟨Metric.ball x r, isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos), ?_⟩
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro y₁ hy₁ y₂ hy₂
    exact (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (((hhtilde_smooth.differentiableOn one_ne_zero z (hrU hz)).differentiableAt
        (hU_open.mem_nhds (hrU hz))).hasFDerivAt).hasFDerivWithinAt)
      (fun z hz ↦ hfderiv_le z (hrU hz)) hy₂ hy₁
  have hdiff_lip : LipschitzOnWith Lh htilde (Q \ U) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x₁ hx₁ x₂ hx₂
    rw [show htilde x₁ = h x₁ from partitionOfUnityApprox_of_notMem hx₁.2,
      show htilde x₂ = h x₂ from partitionOfUnityApprox_of_notMem hx₂.2]
    exact hh_lip.norm_sub_le hx₁.1 hx₂.1
  rw [max_comm]
  exact lipschitzOnWith_of_continuousOn_of_locallyLipschitzOn_open
    hUQ hU_open hQ_closed hhtilde_cont hloc_U hdiff_lip

/-- Fréchet derivative approximation bound for `partitionOfUnityApprox`: if each local piece `hk k`
has derivative within `η x` of `P x` on `A k`, then the glued map has derivative within
`η x + ∑' k, if x ∈ tsupport (φ k) then (Lφ k : ℝ) * θk k else 0` of `P x` at every `x ∈ U`. -/
theorem norm_fderiv_partitionOfUnityApprox_sub_le
    {U : Set X} (hU_open : IsOpen U) {h : X → Y}
    {φ : ℕ → X → ℝ} {Lφ : ℕ → ℝ≥0}
    (hφ_smooth : ∀ k, ContDiffOn ℝ 1 (φ k) U)
    (hφ_lip : ∀ k, LipschitzOnWith (Lφ k) (φ k) U)
    (hφ_nonneg : ∀ k x, x ∈ U → 0 ≤ φ k x)
    (hφ_lf : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {k | (tsupport (φ k) ∩ V).Nonempty}.Finite)
    (hφ_sum : ∀ x ∈ U, ∑' k, φ k x = 1)
    {θk : ℕ → ℝ} (hθk_pos : ∀ k, 0 < θk k)
    {A : ℕ → Set X} (hA_open : ∀ k, IsOpen (A k)) (hφA : ∀ k, tsupport (φ k) ⊆ A k)
    {hk : ℕ → X → Y} (hhk : ∀ k, hk k ∈ smoothLipschitzApprox h (A k) (θk k))
    {P : X → (X →L[ℝ] Y)} {η : X → ℝ}
    (hP_approx : ∀ k, ∀ x ∈ A k, ‖fderiv ℝ (hk k) x - P x‖ ≤ η x) :
    ∀ x ∈ U,
      ‖fderiv ℝ (partitionOfUnityApprox h U φ hk) x - P x‖ ≤
        η x + ∑' k, (by classical exact if x ∈ tsupport (φ k) then (Lφ k : ℝ) * θk k else 0) := by
  classical
  intro x hxU
  obtain ⟨I, _, _, hxW, _, hφ_zero_W, _, _, hfd_x⟩ :=
    exists_local_finset_sum_and_hasFDerivAt h hU_open hφ_smooth hφ_lf hφ_sum hA_open hφA
      (fun k ↦ (mem_smoothLipschitzApprox_iff.mp (hhk k)).2.1) hxU
  rw [hfd_x.fderiv]
  have hsum1 : ∑ k ∈ I, φ k x = 1 := by
    rw [← hφ_sum x hxU]; exact (tsum_eq_sum fun k hk ↦ hφ_zero_W k hk x hxW).symm
  have hdiff : (∑ k ∈ I, (φ k x • fderiv ℝ (hk k) x +
      (fderiv ℝ (φ k) x).smulRight (hk k x - h x))) - P x =
      (∑ k ∈ I, φ k x • (fderiv ℝ (hk k) x - P x)) +
        ∑ k ∈ I, (fderiv ℝ (φ k) x).smulRight (hk k x - h x) := by
    conv_lhs => rw [show P x = ∑ k ∈ I, φ k x • P x by rw [← Finset.sum_smul, hsum1, one_smul]]
    rw [Finset.sum_add_distrib, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  have hterm1 : ∀ k ∈ I, ‖φ k x • (fderiv ℝ (hk k) x - P x)‖ ≤ φ k x * η x := by
    intro k _
    by_cases hzero : φ k x = 0
    · simp [hzero]
    · rw [norm_smul, Real.norm_of_nonneg (hφ_nonneg k x hxU)]
      exact mul_le_mul_of_nonneg_left
        (hP_approx k x (hφA k (subset_closure hzero))) (hφ_nonneg k x hxU)
  obtain ⟨V, hV, hV_fin⟩ := hφ_lf x hxU
  have hind_fin : (Function.support fun k ↦
      if x ∈ tsupport (φ k) then (Lφ k : ℝ) * θk k else 0).Finite :=
    hV_fin.subset fun k hk ↦ by
      by_cases hx_supp : x ∈ tsupport (φ k)
      · exact ⟨x, hx_supp, mem_of_mem_nhds hV⟩
      · simp [hx_supp] at hk
  have hind_summ : Summable (fun k ↦ if x ∈ tsupport (φ k) then (Lφ k : ℝ) * θk k else 0) :=
    summable_of_ne_finset_zero (s := hind_fin.toFinset) fun k hk ↦ by
      by_contra hne; exact hk (hind_fin.mem_toFinset.mpr hne)
  rw [hdiff]
  calc ‖(∑ k ∈ I, φ k x • (fderiv ℝ (hk k) x - P x)) +
          ∑ k ∈ I, (fderiv ℝ (φ k) x).smulRight (hk k x - h x)‖
      ≤ (∑ k ∈ I, φ k x * η x) +
          ∑ k ∈ I, (if x ∈ tsupport (φ k) then (Lφ k : ℝ) * θk k else 0) :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm1))
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
            norm_smulRight_fderiv_le_indicator hU_open hφ_lip hφA hhk k hxU)))
    _ ≤ η x + ∑' k, (if x ∈ tsupport (φ k) then (Lφ k : ℝ) * θk k else 0) := by
        rw [← Finset.sum_mul, hsum1, one_mul]
        refine add_le_add le_rfl (hind_summ.sum_le_tsum I fun k _ ↦ ?_)
        split_ifs
        · exact mul_nonneg (Lφ k).coe_nonneg (hθk_pos k).le
        · exact le_rfl

end SmoothLipschitzApprox

/-! ### Definition 5.3 and Lemma 5.4: Uniform Gâteaux differentiability and smoothness -/

section UniformGateauxDiff

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]



/-- `f : X → Y` is uniformly Gâteaux differentiable on `U ⊆ X` with Gâteaux derivative `D` if `f`
has Gâteaux derivative `D x` at every `x ∈ U` and for every unit vector `h ∈ S_X` and `ε > 0`
there exists `δ > 0` such that `‖f (x + t • h) - f x - t • D x h‖ ≤ ε * |t|` whenever `x ∈ U`
and `ENNReal.ofReal |t| ≤ min (Metric.infEDist x Uᶜ) (ENNReal.ofReal δ)`. -/
def IsUniformlyGateauxDiffOn (f : X → Y) (D : X → (X →L[ℝ] Y)) (U : Set X) : Prop :=
  (∀ x ∈ U, HasGateauxDerivAt f (D x) x) ∧
    ∀ h ∈ Metric.sphere (0 : X) 1, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ U, ∀ t : ℝ,
      ENNReal.ofReal |t| ≤ min (Metric.infEDist x Uᶜ) (ENNReal.ofReal δ) →
        ‖f (x + t • h) - f x - t • D x h‖ ≤ ε * |t|

theorem isUniformlyGateauxDiffOn_def (f : X → Y) (D : X → (X →L[ℝ] Y)) (U : Set X) :
    IsUniformlyGateauxDiffOn f D U =
      ((∀ x ∈ U, HasGateauxDerivAt f (D x) x) ∧
        ∀ h ∈ Metric.sphere (0 : X) 1, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ U, ∀ t : ℝ,
          ENNReal.ofReal |t| ≤ min (Metric.infEDist x Uᶜ) (ENNReal.ofReal δ) →
            ‖f (x + t • h) - f x - t • D x h‖ ≤ ε * |t|) :=
  rfl

@[simp, grind =]
theorem isUniformlyGateauxDiffOn_iff {f : X → Y} {D : X → (X →L[ℝ] Y)} {U : Set X} :
    IsUniformlyGateauxDiffOn f D U ↔
      (∀ x ∈ U, HasGateauxDerivAt f (D x) x) ∧
        ∀ h ∈ Metric.sphere (0 : X) 1, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ U, ∀ t : ℝ,
          ENNReal.ofReal |t| ≤ min (Metric.infEDist x Uᶜ) (ENNReal.ofReal δ) →
            ‖f (x + t • h) - f x - t • D x h‖ ≤ ε * |t| :=
  Iff.rfl

/-- Strong-operator continuity of the Gâteaux derivative of a continuous uniformly Gâteaux
differentiable mapping on an open subset `U`: for every fixed vector `u : X`, the directional
derivative `x ↦ D x u` is continuous on `U`. -/
theorem continuousOn_gateauxDeriv_apply_of_isUniformlyGateauxDiffOn
    {U : Set X} (hU_open : IsOpen U) {f : X → Y} (hf_cont : ContinuousOn f U)
    {D : X → (X →L[ℝ] Y)} (hf_ug : IsUniformlyGateauxDiffOn f D U) (u : X) :
    ContinuousOn (fun x ↦ D x u) U := by
  rcases eq_or_ne u 0 with rfl | hu_ne
  · simpa using continuousOn_const
  · set c : ℝ := ‖u‖
    have hc_pos : 0 < c := norm_pos_iff.mpr hu_ne
    let h : X := c⁻¹ • u
    have hh_sph : h ∈ Metric.sphere (0 : X) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      exact inv_mul_cancel₀ hc_pos.ne'
    suffices hcont_h : ContinuousOn (fun x ↦ D x h) U by
      have heq : (fun x ↦ D x u) = fun x ↦ c • D x h := by
        ext x; simp [h, map_smul, smul_smul, mul_inv_cancel₀ hc_pos.ne']
      rw [heq]
      exact continuousOn_const.smul hcont_h
    intro x₀ hx₀
    apply ContinuousAt.continuousWithinAt
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hf_ug.2 h hh_sph (ε / 4) (by positivity)
    set δ : ℝ := min δ₀ (r / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
    have hrem : ∀ x ∈ Metric.ball x₀ (r / 2),
        ‖f (x + δ • h) - f x - δ • D x h‖ ≤ (ε / 4) * δ := by
      intro x hx
      have hxU : x ∈ U := hrU (Metric.ball_subset_ball (by linarith) hx)
      have hinf : ENNReal.ofReal (r / 2) ≤ Metric.infEDist x Uᶜ := by
        rw [Metric.le_infEDist]
        intro z hz
        by_contra hlt; push Not at hlt
        have hdist : dist x z < r / 2 := by
          rw [edist_dist] at hlt
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
        have hz_ball : z ∈ Metric.ball x₀ r := by
          rw [Metric.mem_ball] at hx ⊢
          calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle z x x₀
            _ = dist x z + dist x x₀ := by rw [dist_comm z x]
            _ < r / 2 + r / 2 := add_lt_add hdist hx
            _ = r := add_halves r
        exact hz (hrU hz_ball)
      have hmin : ENNReal.ofReal |δ| ≤ min (Metric.infEDist x Uᶜ) (ENNReal.ofReal δ₀) := by
        rw [abs_of_pos hδ_pos]
        exact le_min ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hinf)
          (ENNReal.ofReal_le_ofReal (min_le_left _ _))
      simpa [abs_of_pos hδ_pos] using hδ₀ x hxU δ hmin
    have hx₀δ_U : x₀ + δ • h ∈ U := by
      apply hrU
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ_pos.le, mem_sphere_zero_iff_norm.mp hh_sph, mul_one]
      linarith [min_le_right δ₀ (r / 2)]
    have hcont_x₀ : ContinuousAt f x₀ := hf_cont.continuousAt (hU_open.mem_nhds hx₀)
    have hcont_shift : ContinuousAt (fun x ↦ f (x + δ • h)) x₀ :=
      ContinuousAt.comp (g := f) (f := fun x ↦ x + δ • h)
        (hf_cont.continuousAt (hU_open.mem_nhds hx₀δ_U))
        (continuous_id.add continuous_const).continuousAt
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp hcont_x₀ (ε * δ / 4) (by positivity)
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.mp hcont_shift (ε * δ / 4) (by positivity)
    set η : ℝ := min (r / 2) (min η₁ η₂)
    have hη_pos : 0 < η := lt_min (by positivity) (lt_min hη₁_pos hη₂_pos)
    refine ⟨η, hη_pos, fun x hx ↦ ?_⟩
    have hx_r2 : x ∈ Metric.ball x₀ (r / 2) := Metric.ball_subset_ball (min_le_left _ _) hx
    have hx_η₁ : dist x x₀ < η₁ := (hx.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hx_η₂ : dist x x₀ < η₂ := (hx.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have h1 := hrem x hx_r2
    have h2 : ‖f (x + δ • h) - f (x₀ + δ • h)‖ < ε * δ / 4 := by
      simpa [dist_eq_norm] using hη₂ hx_η₂
    have h3 : ‖f x₀ - f x‖ < ε * δ / 4 := by
      rw [norm_sub_rev]; simpa [dist_eq_norm] using hη₁ hx_η₁
    have h4 := hrem x₀ (Metric.mem_ball_self (by positivity))
    have hdecomp : δ • (D x h - D x₀ h) =
        (-(f (x + δ • h) - f x - δ • D x h) + (f (x + δ • h) - f (x₀ + δ • h))) +
          ((f x₀ - f x) + (f (x₀ + δ • h) - f x₀ - δ • D x₀ h)) := by
      rw [smul_sub]; abel
    have htri : ‖δ • (D x h - D x₀ h)‖ < ε * δ := by
      rw [hdecomp]
      calc ‖(-(f (x + δ • h) - f x - δ • D x h) + (f (x + δ • h) - f (x₀ + δ • h))) +
              ((f x₀ - f x) + (f (x₀ + δ • h) - f x₀ - δ • D x₀ h))‖
          ≤ (‖-(f (x + δ • h) - f x - δ • D x h)‖ + ‖f (x + δ • h) - f (x₀ + δ • h)‖) +
              (‖f x₀ - f x‖ + ‖f (x₀ + δ • h) - f x₀ - δ • D x₀ h‖) :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
        _ < ((ε / 4) * δ + ε * δ / 4) + (ε * δ / 4 + (ε / 4) * δ) := by
            rw [norm_neg]; linarith
        _ = ε * δ := by ring
    rw [norm_smul, Real.norm_of_nonneg hδ_pos.le] at htri
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left (by linarith : δ * ‖D x h - D x₀ h‖ < δ * ε) hδ_pos.le

omit [NormedSpace ℝ X] in
private lemma infEDist_compl_ge_of_mem_ball_half
    {U : Set X} {x₀ : X} {r : ℝ} (hr : 0 < r) (hrU : Metric.ball x₀ r ⊆ U)
    {z : X} (hz : z ∈ Metric.ball x₀ (r / 2)) :
    z ∈ U ∧ ENNReal.ofReal (r / 2) ≤ Metric.infEDist z Uᶜ := by
  refine ⟨hrU (Metric.ball_subset_ball (by linarith) hz), Metric.le_infEDist.mpr fun w hw ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hdist : dist z w < r / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (edist_dist z w ▸ hlt)
  refine hw (hrU ?_)
  rw [Metric.mem_ball] at hz ⊢
  calc dist w x₀ ≤ dist w z + dist z x₀ := dist_triangle w z x₀
    _ = dist z w + dist z x₀ := by rw [dist_comm w z]
    _ < r / 2 + r / 2 := add_lt_add hdist hz
    _ = r := add_halves r

private lemma norm_gateauxDeriv_pos_shift_sphere_sub_le
    {U : Set X} {f : X → Y} {D : X → (X →L[ℝ] Y)} (hf_ug : IsUniformlyGateauxDiffOn f D U)
    {x₀ : X} {r : ℝ} (hr : 0 < r) (hrU : Metric.ball x₀ r ⊆ U)
    {u v : X} (hu : u ∈ Metric.sphere (0 : X) 1) (hv : v ∈ Metric.sphere (0 : X) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ Metric.ball x₀ (r / 4), ∀ t : ℝ, 0 < t → t < δ →
      ‖D (y + t • u) v - D y v‖ ≤ ε := by
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  by_cases huv : u + v = 0
  · have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv
    have hnu : -u ∈ Metric.sphere (0 : X) 1 := by simpa using hu
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hf_ug.2 u hu (ε / 2) (by positivity)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hf_ug.2 (-u) hnu (ε / 2) (by positivity)
    refine ⟨min (r / 4) (min δ₁ δ₂), lt_min (by positivity) (lt_min hδ₁_pos hδ₂_pos),
      fun y hy t ht_pos ht_lt ↦ ?_⟩
    have ht_r4 : t < r / 4 := ht_lt.trans_le (min_le_left _ _)
    have hy_r2 : y ∈ Metric.ball x₀ (r / 2) := Metric.ball_subset_ball (by linarith) hy
    have hyt_r2 : y + t • u ∈ Metric.ball x₀ (r / 2) := by
      rw [Metric.mem_ball] at hy ⊢
      calc dist (y + t • u) x₀ ≤ dist (y + t • u) y + dist y x₀ := dist_triangle _ y x₀
        _ = t + dist y x₀ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
              hu_norm, mul_one]
        _ < r / 4 + r / 4 := add_lt_add ht_r4 hy
        _ = r / 2 := by ring
    obtain ⟨hyU, hy_inf⟩ := infEDist_compl_ge_of_mem_ball_half hr hrU hy_r2
    obtain ⟨hytU, hyt_inf⟩ := infEDist_compl_ge_of_mem_ball_half hr hrU hyt_r2
    have h1 : ‖f (y + t • u) - f y - t • D y u‖ ≤ (ε / 2) * t := by
      simpa [abs_of_pos ht_pos] using hδ₁ y hyU t (by
        rw [abs_of_pos ht_pos]
        exact le_min ((ENNReal.ofReal_le_ofReal (by linarith)).trans hy_inf)
          (ENNReal.ofReal_le_ofReal ((ht_lt.trans_le (min_le_right _ _)).trans_le
            (min_le_left _ _)).le))
    have h2 : ‖f y - f (y + t • u) - t • D (y + t • u) (-u)‖ ≤ (ε / 2) * t := by
      have hraw := hδ₂ (y + t • u) hytU t (by
        rw [abs_of_pos ht_pos]
        exact le_min ((ENNReal.ofReal_le_ofReal (by linarith)).trans hyt_inf)
          (ENNReal.ofReal_le_ofReal ((ht_lt.trans_le (min_le_right _ _)).trans_le
            (min_le_right _ _)).le))
      simpa [abs_of_pos ht_pos, smul_neg] using hraw
    have hid : t • (D (y + t • u) v - D y v) =
        -(f y - f (y + t • u) - t • D (y + t • u) (-u)) -
          (f (y + t • u) - f y - t • D y u) := by
      rw [hv_eq, map_neg, map_neg, smul_sub, smul_neg, smul_neg]; abel
    have htri : ‖t • (D (y + t • u) v - D y v)‖ ≤ ε * t := by
      rw [hid]
      calc ‖-(f y - f (y + t • u) - t • D (y + t • u) (-u)) -
              (f (y + t • u) - f y - t • D y u)‖
          ≤ ‖-(f y - f (y + t • u) - t • D (y + t • u) (-u))‖ +
              ‖f (y + t • u) - f y - t • D y u‖ := norm_sub_le _ _
        _ = ‖f y - f (y + t • u) - t • D (y + t • u) (-u)‖ +
              ‖f (y + t • u) - f y - t • D y u‖ := by rw [norm_neg]
        _ ≤ (ε / 2) * t + (ε / 2) * t := add_le_add h2 h1
        _ = ε * t := by ring
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
    exact le_of_mul_le_mul_left (by linarith) ht_pos
  · set s : ℝ := ‖u + v‖
    have hs_pos : 0 < s := norm_pos_iff.mpr huv
    have hs_le2 : s ≤ 2 := by
      calc s = ‖u + v‖ := rfl
        _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
        _ = 2 := by rw [hu_norm, hv_norm]; norm_num
    let w : X := s⁻¹ • (u + v)
    have hw : w ∈ Metric.sphere (0 : X) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      exact inv_mul_cancel₀ hs_pos.ne'
    have hsw : s • w = u + v := by simp [w, smul_smul, mul_inv_cancel₀ hs_pos.ne']
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hf_ug.2 u hu (ε / 4) (by positivity)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hf_ug.2 v hv (ε / 4) (by positivity)
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := hf_ug.2 w hw (ε / 4) (by positivity)
    refine ⟨min (r / 4) (min (min δ₁ δ₂) (δ₃ / 2)),
      lt_min (by positivity) (lt_min (lt_min hδ₁_pos hδ₂_pos) (by positivity)),
      fun y hy t ht_pos ht_lt ↦ ?_⟩
    have ht_r4 : t < r / 4 := ht_lt.trans_le (min_le_left _ _)
    have ht_δ₁ : t ≤ δ₁ :=
      ((ht_lt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).le.trans (min_le_left _ _)
    have ht_δ₂ : t ≤ δ₂ :=
      ((ht_lt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).le.trans (min_le_right _ _)
    have ht_δ₃ : t * s ≤ δ₃ := by
      have ht_half : t < δ₃ / 2 :=
        (ht_lt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
      nlinarith
    have hy_r2 : y ∈ Metric.ball x₀ (r / 2) := Metric.ball_subset_ball (by linarith) hy
    have hyt_r2 : y + t • u ∈ Metric.ball x₀ (r / 2) := by
      rw [Metric.mem_ball] at hy ⊢
      calc dist (y + t • u) x₀ ≤ dist (y + t • u) y + dist y x₀ := dist_triangle _ y x₀
        _ = t + dist y x₀ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
              hu_norm, mul_one]
        _ < r / 4 + r / 4 := add_lt_add ht_r4 hy
        _ = r / 2 := by ring
    obtain ⟨hyU, hy_inf⟩ := infEDist_compl_ge_of_mem_ball_half hr hrU hy_r2
    obtain ⟨hytU, hyt_inf⟩ := infEDist_compl_ge_of_mem_ball_half hr hrU hyt_r2
    have h1 : ‖f (y + t • u) - f y - t • D y u‖ ≤ (ε / 4) * t := by
      simpa [abs_of_pos ht_pos] using hδ₁ y hyU t (by
        rw [abs_of_pos ht_pos]
        exact le_min ((ENNReal.ofReal_le_ofReal (by linarith)).trans hy_inf)
          (ENNReal.ofReal_le_ofReal ht_δ₁))
    have h2 : ‖f (y + t • u + t • v) - f (y + t • u) - t • D (y + t • u) v‖ ≤ (ε / 4) * t := by
      simpa [abs_of_pos ht_pos] using hδ₂ (y + t • u) hytU t (by
        rw [abs_of_pos ht_pos]
        exact le_min ((ENNReal.ofReal_le_ofReal (by linarith)).trans hyt_inf)
          (ENNReal.ofReal_le_ofReal ht_δ₂))
    have hts_pos : 0 < t * s := mul_pos ht_pos hs_pos
    have h3 : ‖f (y + t • u + t • v) - f y - (t • D y u + t • D y v)‖ ≤ (ε / 2) * t := by
      have hraw := hδ₃ y hyU (t * s) (by
        rw [abs_of_pos hts_pos]
        exact le_min ((ENNReal.ofReal_le_ofReal (by nlinarith)).trans hy_inf)
          (ENNReal.ofReal_le_ofReal ht_δ₃))
      rw [abs_of_pos hts_pos, mul_smul, hsw, smul_add, ← add_assoc,
        mul_smul, ← map_smul, hsw, map_add, smul_add] at hraw
      exact hraw.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hs_le2 ht_pos.le) (by positivity)).trans_eq (by ring))
    have hid : t • (D (y + t • u) v - D y v) =
        (f (y + t • u + t • v) - f y - (t • D y u + t • D y v)) -
          (f (y + t • u) - f y - t • D y u) -
          (f (y + t • u + t • v) - f (y + t • u) - t • D (y + t • u) v) := by
      rw [smul_sub]; abel
    have htri : ‖t • (D (y + t • u) v - D y v)‖ ≤ ε * t := by
      rw [hid]
      calc ‖(f (y + t • u + t • v) - f y - (t • D y u + t • D y v)) -
              (f (y + t • u) - f y - t • D y u) -
              (f (y + t • u + t • v) - f (y + t • u) - t • D (y + t • u) v)‖
          ≤ ‖f (y + t • u + t • v) - f y - (t • D y u + t • D y v)‖ +
              ‖f (y + t • u) - f y - t • D y u‖ +
              ‖f (y + t • u + t • v) - f (y + t • u) - t • D (y + t • u) v‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ (ε / 2) * t + (ε / 4) * t + (ε / 4) * t := add_le_add (add_le_add h3 h1) h2
        _ = ε * t := by ring
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
    exact le_of_mul_le_mul_left (by linarith) ht_pos

private lemma norm_gateauxDeriv_shift_sub_le
    {U : Set X} {f : X → Y} {D : X → (X →L[ℝ] Y)} (hf_ug : IsUniformlyGateauxDiffOn f D U)
    {x₀ : X} {r : ℝ} (hr : 0 < r) (hrU : Metric.ball x₀ r ⊆ U)
    {u : X} (hu : u ∈ Metric.sphere (0 : X) 1) (v : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ Metric.ball x₀ (r / 4), ∀ t : ℝ, |t| < δ →
      ‖D (y + t • u) v - D y v‖ ≤ ε := by
  rcases eq_or_ne v 0 with rfl | hv_ne
  · exact ⟨1, one_pos, fun _ _ _ _ ↦ by simp [hε.le]⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let v₀ : X := ‖v‖⁻¹ • v
  have hv₀ : v₀ ∈ Metric.sphere (0 : X) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
    exact inv_mul_cancel₀ hv_pos.ne'
  obtain ⟨δ1, hδ1_pos, hδ1⟩ :=
    norm_gateauxDeriv_pos_shift_sphere_sub_le hf_ug hr hrU hu hv₀ (div_pos hε hv_pos)
  obtain ⟨δ2, hδ2_pos, hδ2⟩ :=
    norm_gateauxDeriv_pos_shift_sphere_sub_le hf_ug hr hrU (u := -u) (by simpa using hu) hv₀
      (div_pos hε hv_pos)
  refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, fun y hy t ht ↦ ?_⟩
  have hv₀_le : ‖D (y + t • u) v₀ - D y v₀‖ ≤ ε / ‖v‖ := by
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hnt_pos : 0 < -t := neg_pos.mpr ht_neg
      have hnt_lt : -t < δ2 := by
        rw [abs_of_neg ht_neg] at ht; exact ht.trans_le (min_le_right _ _)
      simpa [neg_smul_neg] using hδ2 y hy (-t) hnt_pos hnt_lt
    · simp [(div_pos hε hv_pos).le]
    · rw [abs_of_pos ht_pos] at ht
      exact hδ1 y hy t ht_pos (ht.trans_le (min_le_left _ _))
  have hscale : D (y + t • u) v - D y v = ‖v‖ • (D (y + t • u) v₀ - D y v₀) := by
    simp [v₀, smul_sub, smul_smul, mul_inv_cancel₀ hv_pos.ne']
  rw [hscale, norm_smul, Real.norm_of_nonneg hv_pos.le]
  exact (mul_le_mul_of_nonneg_left hv₀_le hv_pos.le).trans_eq (mul_div_cancel₀ ε hv_pos.ne')

private lemma norm_gateauxDeriv_fin_sum_sub_le
    {U : Set X} {f : X → Y} {D : X → (X →L[ℝ] Y)} (hf_ug : IsUniformlyGateauxDiffOn f D U)
    {x₀ : X} {r : ℝ} (hr : 0 < r) (hrU : Metric.ball x₀ r ⊆ U) (v : X) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ (n : ℕ) (e : Fin n → X), (∀ i, e i ∈ Metric.sphere (0 : X) 1) →
      ∃ η > 0, ∀ c : Fin n → ℝ, (∀ i, |c i| < η) → (∑ i, |c i|) < r / 4 →
        ‖D (x₀ + ∑ i, c i • e i) v - D x₀ v‖ ≤ n * ε₀ := by
  intro n
  induction n with
  | zero =>
    intro _ _; exact ⟨1, one_pos, fun _ _ _ ↦ by simp⟩
  | succ m ih =>
    intro e he
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := ih (fun i ↦ e i.castSucc) (fun i ↦ he i.castSucc)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      norm_gateauxDeriv_shift_sub_le hf_ug hr hrU (he (Fin.last m)) v hε₀
    refine ⟨min η₀ δ, lt_min hη₀_pos hδ_pos, fun c hc hsum ↦ ?_⟩
    rw [Fin.sum_univ_castSucc] at hsum ⊢
    set y : X := x₀ + ∑ i : Fin m, c i.castSucc • e i.castSucc
    have hsum_m : (∑ i : Fin m, |c i.castSucc|) < r / 4 :=
      lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hsum
    have hy_ball : y ∈ Metric.ball x₀ (r / 4) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ ?_) hsum_m)
      rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp (he i.castSucc), mul_one]
    have hstep1 : ‖D (y + c (Fin.last m) • e (Fin.last m)) v - D y v‖ ≤ ε₀ :=
      hδ y hy_ball (c (Fin.last m)) ((hc (Fin.last m)).trans_le (min_le_right _ _))
    have hstep2 : ‖D y v - D x₀ v‖ ≤ m * ε₀ :=
      hη₀ (fun i ↦ c i.castSucc)
        (fun i ↦ (hc i.castSucc).trans_le (min_le_left _ _)) hsum_m
    rw [← add_assoc]
    calc ‖D (y + c (Fin.last m) • e (Fin.last m)) v - D x₀ v‖
        ≤ ‖D (y + c (Fin.last m) • e (Fin.last m)) v - D y v‖ + ‖D y v - D x₀ v‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε₀ + m * ε₀ := add_le_add hstep1 hstep2
      _ = ((m + 1 : ℕ) : ℝ) * ε₀ := by push_cast; ring

/-- Finite-dimensional `C¹` upgrade for uniformly Gâteaux differentiable mappings: if `X` is
finite-dimensional and `f : X → Y` is uniformly Gâteaux differentiable on an open set `U ⊆ X`
with Gâteaux derivative `D`, then `f` is `C¹` on `U` and `HasFDerivAt f (D x) x` holds for every
`x ∈ U`. -/
theorem contDiffOn_and_hasFDerivAt_of_isUniformlyGateauxDiffOn
    [FiniteDimensional ℝ X] {U : Set X} (hU_open : IsOpen U)
    {f : X → Y} {D : X → (X →L[ℝ] Y)} (hf_ug : IsUniformlyGateauxDiffOn f D U) :
    ContDiffOn ℝ 1 f U ∧ ∀ x ∈ U, HasFDerivAt f (D x) x := by
  let d := Module.finrank ℝ X
  let b := Module.finBasis ℝ X
  obtain ⟨C, hC_pos, hC_bound⟩ := b.exists_opNorm_le (F := Y)
  let e : Fin d → X := fun i ↦ ‖b i‖⁻¹ • b i
  have he_sph : ∀ i, e i ∈ Metric.sphere (0 : X) 1 := fun i ↦ by
    have hbi : 0 < ‖b i‖ := norm_pos_iff.mpr (b.ne_zero i)
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbi.le)]
    exact inv_mul_cancel₀ hbi.ne'
  have hcoord_cont : ∀ (x₀ : X), x₀ ∈ U → ∀ j : Fin d, ContinuousAt (fun x ↦ D x (b j)) x₀ := by
    intro x₀ hx₀ j
    rw [Metric.continuousAt_iff]
    intro ε' hε'
    obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
    obtain ⟨η, hη_pos, hη⟩ := norm_gateauxDeriv_fin_sum_sub_le hf_ug hr_pos hrU (b j)
      (show 0 < ε' / (d + 1) by positivity) d e he_sph
    let c : X → Fin d → ℝ := fun x i ↦ (b.coord i).toContinuousLinearMap (x - x₀) * ‖b i‖
    have hc_cont : ∀ i : Fin d, Continuous (fun x ↦ |c x i|) := fun i ↦
      (((b.coord i).toContinuousLinearMap.continuous.comp
        (continuous_id.sub continuous_const)).mul continuous_const).abs
    set τ : ℝ := min η (r / (4 * ((d : ℝ) + 1)))
    have hτ_pos : 0 < τ := lt_min hη_pos (by positivity)
    have hall : ∀ᶠ x in 𝓝 x₀, ∀ i : Fin d, |c x i| < τ := by
      rw [Filter.eventually_all]
      intro i
      exact (hc_cont i).continuousAt.eventually (Iio_mem_nhds (by simpa [c] using hτ_pos))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hall
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    have hcx_η : ∀ i, |c x i| < η := fun i ↦ (hδ hx i).trans_le (min_le_left _ _)
    have hcx_sum : (∑ i : Fin d, |c x i|) < r / 4 := by
      have hle : ∑ i : Fin d, |c x i| ≤ ∑ _ : Fin d, r / (4 * ((d : ℝ) + 1)) :=
        Finset.sum_le_sum fun i _ ↦ ((hδ hx i).trans_le (min_le_right _ _)).le
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hlt : (d : ℝ) * (r / (4 * ((d : ℝ) + 1))) < r / 4 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact hle.trans_lt hlt
    have hx_decomp : x₀ + ∑ i : Fin d, c x i • e i = x := by
      have hsum_eq : (∑ i : Fin d, c x i • e i) = ∑ i : Fin d, b.repr (x - x₀) i • b i :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hbi : ‖b i‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero i)
          simp [c, e, smul_smul, mul_assoc, mul_inv_cancel₀ hbi]
      rw [hsum_eq, b.sum_repr (x - x₀), add_sub_cancel]
    have hbd := hη (c x) hcx_η hcx_sum
    rw [hx_decomp] at hbd
    rw [dist_eq_norm]
    have hlt_ε' : (d : ℝ) * (ε' / ((d : ℝ) + 1)) < ε' := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    exact hbd.trans_lt hlt_ε'
  have hD_cont : ContinuousOn D U := by
    intro x₀ hx₀
    apply ContinuousAt.continuousWithinAt
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hall : ∀ᶠ x in 𝓝 x₀, ∀ i, ‖(D x - D x₀) (b i)‖ ≤ ε / (2 * C) := by
      rw [Filter.eventually_all]
      intro i
      filter_upwards [Metric.tendsto_nhds.mp (hcoord_cont x₀ hx₀ i) (ε / (2 * C)) (by positivity)]
        with x hx
      rw [sub_apply, ← dist_eq_norm]
      exact hx.le
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hall
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖D x - D x₀‖ ≤ C * (ε / (2 * C)) := hC_bound (by positivity) (hδ hx)
    have hlt : C * (ε / (2 * C)) < ε := by
      have : C * (ε / (2 * C)) = ε / 2 := by field_simp
      linarith
    exact hle.trans_lt hlt
  have hderiv : ∀ x₀ ∈ U, HasFDerivAt f (D x₀) x₀ := fun x₀ hx₀ ↦
    hasFDerivAt_of_hasGateauxDerivAt_of_continuousAt
      (Filter.mem_of_superset (hU_open.mem_nhds hx₀) hf_ug.1)
      (hD_cont.continuousAt (hU_open.mem_nhds hx₀))
  refine ⟨?_, hderiv⟩
  refine contDiffOn_succ_of_fderivWithin (n := 0)
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt) (by simp) ?_
  rw [contDiffOn_zero]
  exact hD_cont.congr fun x hx ↦
    (hderiv x hx).hasFDerivWithinAt.fderivWithin (hU_open.uniqueDiffOn x hx)

end UniformGateauxDiff

/-! ### Counterexample to Lemma 5.4 on `ℓ¹` (`lp (fun _ : ℕ ↦ ℝ) 1`) -/

section UniformGateauxCounterexample

/-- Infinite-dimensional counterexample on `ℓ¹ = lp (fun _ : ℕ ↦ ℝ) 1`:
`uniformGateauxEllOneCounterexample x = ∑' n : ℕ, 2⁻¹ ^ n * Real.sin (2 ^ n * x n) ^ 2`.
It is globally `1`-Lipschitz and uniformly Gâteaux differentiable on `Set.univ`, yet fails to be
Fréchet differentiable at `0` (and hence is not `C¹` on `Set.univ`). -/
noncomputable def uniformGateauxEllOneCounterexample (x : lp (fun _ : ℕ ↦ ℝ) 1) : ℝ :=
  ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * Real.sin ((2 : ℝ) ^ n * x n) ^ 2

theorem uniformGateauxEllOneCounterexample_def (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    uniformGateauxEllOneCounterexample x =
      ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * Real.sin ((2 : ℝ) ^ n * x n) ^ 2 :=
  rfl

private lemma summable_sin_mul_ellOne (x v : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun n : ℕ ↦ Real.sin (2 * (2 : ℝ) ^ n * x n) * v n) :=
  Summable.of_norm_bounded (g := fun n ↦ ‖v n‖)
    (by simpa using (lp.memℓp v).summable one_pos) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Candidate Gâteaux derivative of `uniformGateauxEllOneCounterexample` at `x ∈ ℓ¹`:
`v ↦ ∑' n : ℕ, Real.sin (2 * 2 ^ n * x n) * v n`. -/
noncomputable def uniformGateauxEllOneDeriv (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun v := ∑' n : ℕ, Real.sin (2 * (2 : ℝ) ^ n * x n) * v n
      map_add' u v := by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_sin_mul_ellOne x u).tsum_add (summable_sin_mul_ellOne x v)
      map_smul' c v := by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hrew : (fun n : ℕ ↦ Real.sin (2 * (2 : ℝ) ^ n * x n) * (c * v n)) =
            fun n : ℕ ↦ c * (Real.sin (2 * (2 : ℝ) ^ n * x n) * v n) := by ext n; ring
        rw [hrew, (summable_sin_mul_ellOne x v).tsum_mul_left] }
    1
    (fun v ↦ by
      have hv_summ : Summable (fun n : ℕ ↦ ‖v n‖) := by
        simpa using (lp.memℓp v).summable one_pos
      have hterm_summ := summable_sin_mul_ellOne x v
      have hnorm_eq : ‖v‖ = ∑' n : ℕ, ‖v n‖ := by
        simpa using lp.norm_eq_tsum_rpow (p := 1) one_pos v
      calc ‖∑' n : ℕ, Real.sin (2 * (2 : ℝ) ^ n * x n) * v n‖
          ≤ ∑' n : ℕ, ‖Real.sin (2 * (2 : ℝ) ^ n * x n) * v n‖ :=
            norm_tsum_le_tsum_norm hterm_summ.norm
        _ ≤ ∑' n : ℕ, ‖v n‖ := Summable.tsum_le_tsum (fun n ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
            hterm_summ.norm hv_summ
        _ = 1 * ‖v‖ := by rw [hnorm_eq, one_mul])

@[simp, grind =]
theorem uniformGateauxEllOneDeriv_apply (x v : lp (fun _ : ℕ ↦ ℝ) 1) :
    uniformGateauxEllOneDeriv x v = ∑' n : ℕ, Real.sin (2 * (2 : ℝ) ^ n * x n) * v n :=
  rfl

private lemma sin_sq_taylor_remainder_bound (a δ : ℝ) :
    |Real.sin (a + δ) ^ 2 - Real.sin a ^ 2 - δ * Real.sin (2 * a)| ≤ 2 * δ ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ Real.sin (a + s) ^ 2 - Real.sin a ^ 2 - s * Real.sin (2 * a)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (Real.sin (2 * (a + s)) - Real.sin (2 * a)) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.sin (a + u)) (Real.cos (a + s)) s :=
      (((Real.hasDerivAt_sin (a + s)).comp s
        ((hasDerivAt_id s).const_add a)).congr_deriv (mul_one _)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (a + u) ^ 2) (Real.sin (2 * (a + s))) s := by
      have hp := h1.pow 2
      have hd : 2 * Real.sin (a + s) ^ (2 - 1) * Real.cos (a + s) = Real.sin (2 * (a + s)) := by
        simp [Real.sin_two_mul, mul_assoc]
      exact (hp.congr_deriv hd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have h3 : HasDerivAt (fun u : ℝ ↦ u * Real.sin (2 * a)) (Real.sin (2 * a)) s := by
      simpa using (hasDerivAt_id s).mul_const (Real.sin (2 * a))
    exact (h2.sub_const (Real.sin a ^ 2)).sub h3
  have hderiv_bound : ∀ s ∈ Metric.closedBall (0 : ℝ) |δ|,
      ‖Real.sin (2 * (a + s)) - Real.sin (2 * a)‖ ≤ 2 * |δ| := by
    intro s hs
    have hs_abs : |s| ≤ |δ| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hs
    have hl := Real.lipschitzWith_sin.dist_le_mul (2 * (a + s)) (2 * a)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hl
    have harg : 2 * (a + s) - 2 * a = 2 * s := by ring
    rw [harg, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hl
    rw [Real.norm_eq_abs]; linarith
  have hm := (convex_closedBall (0 : ℝ) |δ|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hφ_deriv s).hasDerivWithinAt) hderiv_bound
    (Metric.mem_closedBall_self (abs_nonneg δ))
    (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm
  calc |φ δ| ≤ 2 * |δ| * |δ| := hm
    _ = 2 * δ ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]

private lemma summable_counterexample_term (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * Real.sin ((2 : ℝ) ^ n * x n) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  have hle : Real.sin ((2 : ℝ) ^ n * x n) ^ 2 ≤ 1 := by
    nlinarith [abs_le.mp (Real.abs_sin_le_one ((2 : ℝ) ^ n * x n))]
  exact mul_le_of_le_one_right (by positivity) hle

private lemma abs_sin_sq_sub_sin_sq_le_one (a b : ℝ) :
    |Real.sin a ^ 2 - Real.sin b ^ 2| ≤ |a - b| := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Real.sin u ^ 2) (Real.sin (2 * s)) s := fun s ↦
    (((Real.hasDerivAt_sin s).pow 2).congr_deriv
      (by simp [Real.sin_two_mul, mul_assoc])).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hm := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hd s).hasDerivWithinAt)
    (fun s _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one (2 * s))
    (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using hm

/-- `uniformGateauxEllOneCounterexample` is globally `1`-Lipschitz on `ℓ¹`. -/
theorem lipschitzWith_one_uniformGateauxEllOneCounterexample :
    LipschitzWith 1 uniformGateauxEllOneCounterexample := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, uniformGateauxEllOneCounterexample_def]
  rw [← (summable_counterexample_term x).tsum_sub (summable_counterexample_term y)]
  have hdiff_summ : Summable (fun n : ℕ ↦ ‖(x - y) n‖) := by
    simpa using (lp.memℓp (x - y)).summable one_pos
  have hterm_le : ∀ n : ℕ,
      ‖(2 : ℝ)⁻¹ ^ n * Real.sin ((2 : ℝ) ^ n * x n) ^ 2 -
        (2 : ℝ)⁻¹ ^ n * Real.sin ((2 : ℝ) ^ n * y n) ^ 2‖ ≤ ‖(x - y) n‖ := by
    intro n
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (2 : ℝ)⁻¹ ^ n * |Real.sin ((2 : ℝ) ^ n * x n) ^ 2 - Real.sin ((2 : ℝ) ^ n * y n) ^ 2|
        ≤ (2 : ℝ)⁻¹ ^ n * |(2 : ℝ) ^ n * x n - (2 : ℝ) ^ n * y n| :=
          mul_le_mul_of_nonneg_left (abs_sin_sq_sub_sin_sq_le_one _ _) (by positivity)
      _ = ((2 : ℝ)⁻¹ * 2) ^ n * |x n - y n| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← mul_assoc, ← mul_pow]
      _ = ‖(x - y) n‖ := by norm_num [lp.coeFn_sub, Real.norm_eq_abs]
  have hsub_summ := Summable.of_norm_bounded hdiff_summ hterm_le
  have hnorm_eq : ‖x - y‖ = ∑' n : ℕ, ‖(x - y) n‖ := by
    simpa using lp.norm_eq_tsum_rpow (p := 1) one_pos (x - y)
  exact (norm_tsum_le_tsum_norm hsub_summ.norm).trans
    ((Summable.tsum_le_tsum hterm_le hsub_summ.norm hdiff_summ).trans_eq hnorm_eq.symm)

private lemma norm_uniformGateauxEllOne_remainder_le
    (v : lp (fun _ : ℕ ↦ ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x : lp (fun _ : ℕ ↦ ℝ) 1) (t : ℝ), |t| ≤ δ →
      |uniformGateauxEllOneCounterexample (x + t • v) -
        uniformGateauxEllOneCounterexample x -
        t * uniformGateauxEllOneDeriv x v| ≤ ε * |t| := by
  have hv_summ : Summable (fun n : ℕ ↦ ‖v n‖) := by
    simpa using (lp.memℓp v).summable one_pos
  obtain ⟨N, hN⟩ := ((tendsto_sum_nat_add (fun n ↦ ‖v n‖)).eventually
    (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  let S_N : ℝ := ∑ n ∈ Finset.range N, (2 : ℝ) * (2 : ℝ) ^ n * v n ^ 2
  have hS_N_nonneg : 0 ≤ S_N := Finset.sum_nonneg fun n _ ↦ by positivity
  set δ : ℝ := ε / (2 * (S_N + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ, hδ_pos, fun x t ht ↦ ?_⟩
  let r : ℕ → ℝ := fun n ↦
    (2 : ℝ)⁻¹ ^ n * Real.sin ((2 : ℝ) ^ n * (x + t • v) n) ^ 2 -
      (2 : ℝ)⁻¹ ^ n * Real.sin ((2 : ℝ) ^ n * x n) ^ 2 -
      t * (Real.sin (2 * (2 : ℝ) ^ n * x n) * v n)
  have hcoord : ∀ n : ℕ, (x + t • v) n = x n + t * v n := fun _ ↦ rfl
  have hr_coarse : ∀ n : ℕ, ‖r n‖ ≤ 2 * |t| * ‖v n‖ := by
    intro n
    have hdiff_sin : |(2 : ℝ)⁻¹ ^ n * Real.sin ((2 : ℝ) ^ n * (x + t • v) n) ^ 2 -
        (2 : ℝ)⁻¹ ^ n * Real.sin ((2 : ℝ) ^ n * x n) ^ 2| ≤ |t| * ‖v n‖ := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      calc (2 : ℝ)⁻¹ ^ n *
            |Real.sin ((2 : ℝ) ^ n * (x + t • v) n) ^ 2 - Real.sin ((2 : ℝ) ^ n * x n) ^ 2|
          ≤ (2 : ℝ)⁻¹ ^ n * |(2 : ℝ) ^ n * (x + t • v) n - (2 : ℝ) ^ n * x n| :=
            mul_le_mul_of_nonneg_left (abs_sin_sq_sub_sin_sq_le_one _ _) (by positivity)
        _ = (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * |t * v n|) := by
            rw [hcoord n, show (2 : ℝ) ^ n * (x n + t * v n) - (2 : ℝ) ^ n * x n =
              (2 : ℝ) ^ n * (t * v n) by ring, abs_mul, abs_of_nonneg (by positivity)]
        _ = ((2 : ℝ)⁻¹ * 2) ^ n * (|t| * ‖v n‖) := by
            rw [← mul_assoc, ← mul_pow, abs_mul, Real.norm_eq_abs]
        _ = |t| * ‖v n‖ := by norm_num
    have hlin_bd : |t * (Real.sin (2 * (2 : ℝ) ^ n * x n) * v n)| ≤ |t| * ‖v n‖ := by
      rw [abs_mul, abs_mul, Real.norm_eq_abs, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg t))
        (abs_nonneg _)).trans_eq (by ring)
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add hdiff_sin hlin_bd).trans_eq (by ring))
  have hr_quad : ∀ n : ℕ, ‖r n‖ ≤ t ^ 2 * ((2 : ℝ) * (2 : ℝ) ^ n * v n ^ 2) := by
    intro n
    have hcancel : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hrew : r n = (2 : ℝ)⁻¹ ^ n *
        (Real.sin ((2 : ℝ) ^ n * x n + (2 : ℝ) ^ n * t * v n) ^ 2 -
          Real.sin ((2 : ℝ) ^ n * x n) ^ 2 -
          ((2 : ℝ) ^ n * t * v n) * Real.sin (2 * ((2 : ℝ) ^ n * x n))) := by
      dsimp only [r]
      rw [hcoord n, show (2 : ℝ) ^ n * (x n + t * v n) =
        (2 : ℝ) ^ n * x n + (2 : ℝ) ^ n * t * v n by ring]
      have hlin : (2 : ℝ)⁻¹ ^ n *
          (((2 : ℝ) ^ n * t * v n) * Real.sin (2 * ((2 : ℝ) ^ n * x n))) =
          t * (Real.sin (2 * (2 : ℝ) ^ n * x n) * v n) := by
        calc (2 : ℝ)⁻¹ ^ n * (((2 : ℝ) ^ n * t * v n) * Real.sin (2 * ((2 : ℝ) ^ n * x n)))
            = ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) *
                (t * (Real.sin (2 * ((2 : ℝ) ^ n * x n)) * v n)) := by ring
          _ = t * (Real.sin (2 * (2 : ℝ) ^ n * x n) * v n) := by rw [hcancel, one_mul, mul_assoc]
      linarith
    rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_nonneg (by positivity)]
    have hq := sin_sq_taylor_remainder_bound ((2 : ℝ) ^ n * x n) ((2 : ℝ) ^ n * t * v n)
    calc (2 : ℝ)⁻¹ ^ n *
          |Real.sin ((2 : ℝ) ^ n * x n + (2 : ℝ) ^ n * t * v n) ^ 2 -
            Real.sin ((2 : ℝ) ^ n * x n) ^ 2 -
            (2 : ℝ) ^ n * t * v n * Real.sin (2 * ((2 : ℝ) ^ n * x n))|
        ≤ (2 : ℝ)⁻¹ ^ n * (2 * ((2 : ℝ) ^ n * t * v n) ^ 2) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) * (t ^ 2 * ((2 : ℝ) * (2 : ℝ) ^ n * v n ^ 2)) := by ring
      _ = t ^ 2 * ((2 : ℝ) * (2 : ℝ) ^ n * v n ^ 2) := by rw [hcancel, one_mul]
  have hx_summ := summable_counterexample_term x
  have hxtv_summ := summable_counterexample_term (x + t • v)
  have hlin_summ := summable_sin_mul_ellOne x v
  have hr_eq : uniformGateauxEllOneCounterexample (x + t • v) -
      uniformGateauxEllOneCounterexample x - t * uniformGateauxEllOneDeriv x v = ∑' n, r n := by
    rw [uniformGateauxEllOneCounterexample_def, uniformGateauxEllOneCounterexample_def,
      uniformGateauxEllOneDeriv_apply, ← hxtv_summ.tsum_sub hx_summ, ← hlin_summ.tsum_mul_left,
      ← (hxtv_summ.sub hx_summ).tsum_sub (hlin_summ.mul_left t)]
  have hr_summ : Summable r :=
    Summable.of_norm_bounded (hv_summ.mul_left (2 * |t|)) fun n ↦ by
      simpa [mul_assoc] using hr_coarse n
  rw [hr_eq, ← hr_summ.sum_add_tsum_nat_add N]
  have hhead : ‖∑ n ∈ Finset.range N, r n‖ ≤ (ε / 2) * |t| := by
    calc ‖∑ n ∈ Finset.range N, r n‖
        ≤ ∑ n ∈ Finset.range N, ‖r n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, t ^ 2 * ((2 : ℝ) * (2 : ℝ) ^ n * v n ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ hr_quad n
      _ = (|t| * S_N) * |t| := by rw [← Finset.mul_sum, ← sq_abs]; ring
      _ ≤ (δ * (S_N + 1)) * |t| :=
          mul_le_mul_of_nonneg_right (mul_le_mul ht (by linarith) hS_N_nonneg hδ_pos.le)
            (abs_nonneg t)
      _ = (ε / 2) * |t| := by
          have : δ * (S_N + 1) = ε / 2 := by dsimp [δ]; field_simp
          rw [this]
  have htail : ‖∑' k, r (k + N)‖ ≤ (ε / 2) * |t| := by
    have hr_shift : Summable (fun k ↦ ‖r (k + N)‖) :=
      hr_summ.norm.comp_injective (add_left_injective N)
    have hv_shift : Summable (fun k ↦ 2 * |t| * ‖v (k + N)‖) :=
      (hv_summ.comp_injective (add_left_injective N)).mul_left (2 * |t|)
    calc ‖∑' k, r (k + N)‖
        ≤ ∑' k, ‖r (k + N)‖ := norm_tsum_le_tsum_norm hr_shift
      _ ≤ ∑' k, 2 * |t| * ‖v (k + N)‖ :=
          Summable.tsum_le_tsum (fun k ↦ by simpa [mul_assoc] using hr_coarse (k + N))
            hr_shift hv_shift
      _ = 2 * |t| * ∑' k, ‖v (k + N)‖ := tsum_mul_left
      _ ≤ 2 * |t| * (ε / 4) := mul_le_mul_of_nonneg_left hN.le (by positivity)
      _ = (ε / 2) * |t| := by ring
  rw [← Real.norm_eq_abs]
  exact (norm_add_le _ _).trans ((add_le_add hhead htail).trans_eq (by ring))

/-- `uniformGateauxEllOneCounterexample` is uniformly Gâteaux differentiable on `Set.univ` with
Gâteaux derivative `uniformGateauxEllOneDeriv`. -/
theorem isUniformlyGateauxDiffOn_uniformGateauxEllOneCounterexample :
    IsUniformlyGateauxDiffOn uniformGateauxEllOneCounterexample
      uniformGateauxEllOneDeriv Set.univ := by
  refine ⟨fun x _ v ↦ ?_, fun h _ ε hε ↦ ?_⟩
  · rw [HasLineDerivAt, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := norm_uniformGateauxEllOne_remainder_le v hε
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    have ht_le : |t| ≤ δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using (Metric.mem_ball.mp ht).le
    change ‖uniformGateauxEllOneCounterexample (x + (0 + t) • v) -
      uniformGateauxEllOneCounterexample (x + (0 : ℝ) • v) -
      t • uniformGateauxEllOneDeriv x v‖ ≤ ε * ‖t‖
    simpa [Real.norm_eq_abs] using hδ x t ht_le
  · obtain ⟨δ, hδ_pos, hδ⟩ := norm_uniformGateauxEllOne_remainder_le h hε
    refine ⟨δ, hδ_pos, fun x _ t hmin ↦ ?_⟩
    have hinf_top : Metric.infEDist x (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) 1))ᶜ = ⊤ := by simp
    rw [hinf_top, min_top_left] at hmin
    have ht_le : |t| ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp hmin
    simpa [Real.norm_eq_abs] using hδ x t ht_le

/-- `uniformGateauxEllOneCounterexample` is NOT Fréchet differentiable at `0 ∈ ℓ¹`. -/
theorem not_differentiableAt_uniformGateauxEllOneCounterexample_zero :
    ¬ DifferentiableAt ℝ uniformGateauxEllOneCounterexample 0 := by
  intro hdiff
  have hg := isUniformlyGateauxDiffOn_uniformGateauxEllOneCounterexample.1 0 (mem_univ 0)
  have heq : fderiv ℝ uniformGateauxEllOneCounterexample 0 = uniformGateauxEllOneDeriv 0 :=
    hdiff.hasFDerivAt.hasGateauxDerivAt.unique hg
  have hfd : HasFDerivAt uniformGateauxEllOneCounterexample (uniformGateauxEllOneDeriv 0) 0 :=
    heq ▸ hdiff.hasFDerivAt
  have hD0 : uniformGateauxEllOneDeriv 0 = 0 := by
    ext v; simp [uniformGateauxEllOneDeriv_apply]
  have hf0 : uniformGateauxEllOneCounterexample 0 = 0 := by
    simp [uniformGateauxEllOneCounterexample_def]
  have hsin1_pos : 0 < Real.sin 1 ^ 2 := sq_pos_of_ne_zero
    (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'
  rw [hD0, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hfd
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (hfd (half_pos hsin1_pos))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr_pos (by norm_num : (2 : ℝ)⁻¹ < 1)
  let y : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single (E := fun _ : ℕ ↦ ℝ) 1 n ((2 : ℝ)⁻¹ ^ n)
  have hy_norm : ‖y‖ = (2 : ℝ)⁻¹ ^ n := by
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) zero_lt_one n ((2 : ℝ)⁻¹ ^ n),
      Real.norm_of_nonneg (by positivity)]
  have hy_ball : y ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 1) r := by
    rw [mem_ball_zero_iff, hy_norm]; exact hn
  have hbound : ‖uniformGateauxEllOneCounterexample (0 + y) -
      uniformGateauxEllOneCounterexample 0 - (0 : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] ℝ) y‖ ≤
      (Real.sin 1 ^ 2 / 2) * ‖y‖ := hr hy_ball
  simp only [zero_add, hf0, sub_zero, zero_apply, Real.norm_eq_abs, hy_norm] at hbound
  have hfy : uniformGateauxEllOneCounterexample y = (2 : ℝ)⁻¹ ^ n * Real.sin 1 ^ 2 := by
    rw [uniformGateauxEllOneCounterexample_def, tsum_eq_single n]
    · have hyn : y n = (2 : ℝ)⁻¹ ^ n :=
        lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 1 n ((2 : ℝ)⁻¹ ^ n)
      have hprod : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by rw [← mul_pow]; norm_num
      rw [hyn, hprod]
    · intro m hmn
      have hym : y m = 0 := lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 n ((2 : ℝ)⁻¹ ^ n) hmn
      simp [hym]
  rw [hfy, abs_of_nonneg (by positivity)] at hbound
  have hpos_pow : 0 < (2 : ℝ)⁻¹ ^ n := by positivity
  nlinarith

/-- Consequently, `uniformGateauxEllOneCounterexample` is not `C¹` on `Set.univ`, showing that
uniform Gâteaux differentiability does not imply `C¹` regularity on general Banach spaces. -/
theorem not_contDiffOn_one_uniformGateauxEllOneCounterexample :
    ¬ ContDiffOn ℝ 1 uniformGateauxEllOneCounterexample Set.univ := fun hcd ↦
  not_differentiableAt_uniformGateauxEllOneCounterexample_zero
    ((hcd.differentiableOn one_ne_zero 0 (mem_univ 0)).differentiableAt Filter.univ_mem)

end UniformGateauxCounterexample

end Papers.arxiv_2504_04117

