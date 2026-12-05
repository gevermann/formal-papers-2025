module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.ProjIcc

/-!
# Function Spaces and Integral Operators for Second-Kind Volterra–Fredholm Equations

This module formalizes the complex analytic-continuous Banach space $\mathbf{HC}(\mathscr{D})$,
the endpoint-Hölder subspace $\mathbf{M}_\alpha(\mathscr{D})$, uniform bivariate kernel regularity
predicates, real-interval Volterra and Fredholm integral operators on $C([a, b], \mathbb{C})$, and
admissible strip-image domain geometry together with complex segment and midpoint-split Volterra
line integrals.

## Main declarations

* `Papers.arxiv_2503_11569.IsMemHC`, `Papers.arxiv_2503_11569.HCSpace`,
  `Papers.arxiv_2503_11569.hcEval`, `Papers.arxiv_2503_11569.mkHCSpace`,
  `Papers.arxiv_2503_11569.completeSpace_hcSpace`,
  `Papers.arxiv_2503_11569.norm_hcSpace_eq_sSup`,
  `Papers.arxiv_2503_11569.exists_mem_closure_norm_hcEval_eq`.
* `Papers.arxiv_2503_11569.IsMemMAlpha`, `Papers.arxiv_2503_11569.isMemMAlpha_iff_closure`,
  `Papers.arxiv_2503_11569.HCSpace.MemMAlpha`, `Papers.arxiv_2503_11569.IsUniformKernelHC`,
  `Papers.arxiv_2503_11569.IsUniformLeftMAlpha`.
* `Papers.arxiv_2503_11569.volterraOpIcc`, `Papers.arxiv_2503_11569.fredholmOpIcc`,
  `Papers.arxiv_2503_11569.IsVFIESolutionIcc`.
* `Papers.arxiv_2503_11569.IsAdmissibleStripImageDomain`,
  `Papers.arxiv_2503_11569.isAdmissibleStripImageDomain_ball`,
  `Papers.arxiv_2503_11569.segIntegral`,
  `Papers.arxiv_2503_11569.complexVolterraIntegral`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* `\label{eq:VFIE}` (Section 1, lines 160–168) and Section 4.1 (`\Vol`, `\Fred`, lines 966–970):
  `volterraOpIcc`, `fredholmOpIcc`, `IsVFIESolutionIcc`.
* Section 2.1, first function-space definition (`\HC(\domD)`, lines 394–401): `IsMemHC`,
  `hcSubmodule`, `HCSpace`, `completeSpace_hcSpace`, `norm_hcSpace_eq_sSup`,
  `exists_mem_closure_norm_hcEval_eq`.
* Section 2.1, second function-space definition (`\MC_\alpha(\domD)`, lines 403–414) and uniform
  kernel assumptions in Section 4: `IsMemMAlpha`, `isMemMAlpha_iff_closure`,
  `HCSpace.MemMAlpha`, `IsUniformKernelHC`, `IsUniformLeftMAlpha`.
* Section 2.1 strip-image domains (lines 416–430) and Section 6.2 complex Volterra integral
  (lines 1257–1329): `IsAdmissibleStripImageDomain`, `segIntegral`, `complexVolterraIntegral`.

-/

public section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2503_11569

/-! ### 1. The Analytic-Continuous Banach Space `HCSpace D` -/

/-- Membership in $\mathbf{HC}(D)$: `f : ℂ → ℂ` is holomorphic on `D` and continuous on
`closure D`. -/
def IsMemHC (D : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f D ∧ ContinuousOn f (closure D)

/-- Definitional expansion of `IsMemHC`. -/
theorem isMemHC_def (D : Set ℂ) (f : ℂ → ℂ) :
    IsMemHC D f = (DifferentiableOn ℂ f D ∧ ContinuousOn f (closure D)) := by rfl

@[simp, grind =] theorem isMemHC_iff {D : Set ℂ} {f : ℂ → ℂ} :
    IsMemHC D f ↔ DifferentiableOn ℂ f D ∧ ContinuousOn f (closure D) := by rfl

theorem IsMemHC.differentiableOn {D : Set ℂ} {f : ℂ → ℂ} (hf : IsMemHC D f) :
    DifferentiableOn ℂ f D := by exact hf.1

theorem IsMemHC.continuousOn {D : Set ℂ} {f : ℂ → ℂ} (hf : IsMemHC D f) :
    ContinuousOn f (closure D) := by exact hf.2

/-- Constant functions belong to `IsMemHC D`. -/
theorem IsMemHC.const (D : Set ℂ) (c : ℂ) : IsMemHC D (fun _ ↦ c) :=
  ⟨differentiableOn_const c, continuousOn_const⟩

/-- Sum closure of `IsMemHC D`. -/
theorem IsMemHC.add {D : Set ℂ} {f g : ℂ → ℂ} (hf : IsMemHC D f) (hg : IsMemHC D g) :
    IsMemHC D (fun z ↦ f z + g z) := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- Difference closure of `IsMemHC D`. -/
theorem IsMemHC.sub {D : Set ℂ} {f g : ℂ → ℂ} (hf : IsMemHC D f) (hg : IsMemHC D g) :
    IsMemHC D (fun z ↦ f z - g z) := ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

/-- Scalar-multiple closure of `IsMemHC D`. -/
theorem IsMemHC.smul {D : Set ℂ} {f : ℂ → ℂ} (c : ℂ) (hf : IsMemHC D f) :
    IsMemHC D (fun z ↦ c * f z) := ⟨hf.1.const_mul c, continuousOn_const.mul hf.2⟩

/-- Pointwise-product closure of `IsMemHC D`. -/
theorem IsMemHC.mul {D : Set ℂ} {f g : ℂ → ℂ} (hf : IsMemHC D f) (hg : IsMemHC D g) :
    IsMemHC D (fun z ↦ f z * g z) := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

/-- Zero-outside-closure extension of `f : closure D →ᵇ ℂ` to a total function `ℂ → ℂ`. -/
noncomputable def hcExt (D : Set ℂ) (f : closure D →ᵇ ℂ) (z : ℂ) : ℂ := by
  classical exact if hz : z ∈ closure D then f ⟨z, hz⟩ else 0

/-- Definitional characterization of `hcExt`. -/
theorem hcExt_def (D : Set ℂ) (f : closure D →ᵇ ℂ) (z : ℂ) :
    hcExt D f z = @dite ℂ (z ∈ closure D) (Classical.propDecidable _)
      (fun hz ↦ f ⟨z, hz⟩) (fun _ ↦ 0) := by rfl

@[simp, grind =] theorem hcExt_coe {D : Set ℂ} (f : closure D →ᵇ ℂ) (x : closure D) :
    hcExt D f (x : ℂ) = f x := by unfold hcExt; simp [x.2]

/-- On `closure D`, `hcExt D f` evaluates `f` at the corresponding subtype element. -/
theorem hcExt_of_mem {D : Set ℂ} (f : closure D →ᵇ ℂ) {z : ℂ} (hz : z ∈ closure D) :
    hcExt D f z = f ⟨z, hz⟩ := by unfold hcExt; simp [hz]

@[simp, grind =] theorem hcExt_of_notMem {D : Set ℂ} (f : closure D →ᵇ ℂ) {z : ℂ}
    (hz : z ∉ closure D) : hcExt D f z = 0 := by unfold hcExt; simp [hz]

@[simp, grind =] theorem hcExt_zero (D : Set ℂ) (z : ℂ) :
    hcExt D (0 : closure D →ᵇ ℂ) z = 0 := by by_cases hz : z ∈ closure D <;> simp [hcExt_of_mem, hz]

@[simp, grind =] theorem hcExt_add {D : Set ℂ} (f g : closure D →ᵇ ℂ) (z : ℂ) :
    hcExt D (f + g) z = hcExt D f z + hcExt D g z := by
  by_cases hz : z ∈ closure D <;> simp [hcExt_of_mem, hz]

@[simp, grind =] theorem hcExt_sub {D : Set ℂ} (f g : closure D →ᵇ ℂ) (z : ℂ) :
    hcExt D (f - g) z = hcExt D f z - hcExt D g z := by
  by_cases hz : z ∈ closure D <;> simp [hcExt_of_mem, hz]

@[simp, grind =] theorem hcExt_neg {D : Set ℂ} (f : closure D →ᵇ ℂ) (z : ℂ) :
    hcExt D (-f) z = -hcExt D f z := by by_cases hz : z ∈ closure D <;> simp [hcExt_of_mem, hz]

@[simp, grind =] theorem hcExt_smul {D : Set ℂ} (c : ℂ) (f : closure D →ᵇ ℂ) (z : ℂ) :
    hcExt D (c • f) z = c * hcExt D f z := by
  by_cases hz : z ∈ closure D <;> simp [hcExt_of_mem, hz]

/-- Every extended function `hcExt D f` is continuous on `closure D`. -/
theorem continuousOn_hcExt {D : Set ℂ} (f : closure D →ᵇ ℂ) :
    ContinuousOn (hcExt D f) (closure D) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hfun : (closure D).domRestrict (hcExt D f) = ⇑f := by ext x; simp
  rw [hfun]; exact f.continuous

/-- Pointwise bound `‖hcExt D f z‖ ≤ ‖f‖` valid for all `z : ℂ`. -/
theorem norm_hcExt_le {D : Set ℂ} (f : closure D →ᵇ ℂ) (z : ℂ) : ‖hcExt D f z‖ ≤ ‖f‖ := by
  by_cases hz : z ∈ closure D
  · rw [hcExt_of_mem f hz]; exact f.norm_coe_le_norm ⟨z, hz⟩
  · simp [hz]

/-- The `ℂ`-linear subspace of `closure D →ᵇ ℂ` whose extension `hcExt D f` is holomorphic on
`D`. -/
noncomputable def hcSubmodule (D : Set ℂ) : Submodule ℂ (closure D →ᵇ ℂ) where
  carrier := {f : closure D →ᵇ ℂ | DifferentiableOn ℂ (hcExt D f) D}
  zero_mem' := by
    change DifferentiableOn ℂ (hcExt D 0) D
    have h0 : hcExt D (0 : closure D →ᵇ ℂ) = 0 := by ext z; simp
    rw [h0]; exact differentiableOn_const 0
  add_mem' {f g} hf hg := by
    change DifferentiableOn ℂ (hcExt D (f + g)) D
    have hadd : hcExt D (f + g) = fun z ↦ hcExt D f z + hcExt D g z := by ext z; simp
    rw [hadd]; exact hf.add hg
  smul_mem' c {f} hf := by
    change DifferentiableOn ℂ (hcExt D (c • f)) D
    have hsmul : hcExt D (c • f) = fun z ↦ c * hcExt D f z := by ext z; simp
    rw [hsmul]; exact hf.const_mul c

/-- Definitional characterization of `hcSubmodule`. -/
theorem hcSubmodule_def (D : Set ℂ) :
    (hcSubmodule D : Set (closure D →ᵇ ℂ)) =
      {f : closure D →ᵇ ℂ | DifferentiableOn ℂ (hcExt D f) D} := by rfl

@[simp, grind =] theorem mem_hcSubmodule_iff {D : Set ℂ} {f : closure D →ᵇ ℂ} :
    f ∈ hcSubmodule D ↔ DifferentiableOn ℂ (hcExt D f) D := by rfl

/-- When `D` is open in `ℂ`, `hcSubmodule D` is closed in `closure D →ᵇ ℂ` by Weierstrass's locally
uniform convergence theorem for holomorphic functions. -/
theorem isClosed_hcSubmodule {D : Set ℂ} (hD : IsOpen D) :
    IsClosed (hcSubmodule D : Set (closure D →ᵇ ℂ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro F f hF hf
  rw [SetLike.mem_coe, mem_hcSubmodule_iff]
  have hunif : TendstoUniformlyOn (fun n z ↦ hcExt D (F n) z) (hcExt D f) atTop D := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hf) ε hε] with n hn z hzD
    let x : closure D := ⟨z, subset_closure hzD⟩
    rw [hcExt_of_mem f x.2, hcExt_of_mem (F n) x.2]
    exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (by simpa [dist_comm] using hn)
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n ↦ mem_hcSubmodule_iff.mp (hF n)) hD

/-- The Banach space $\mathbf{HC}(D)$ of functions holomorphic on `D` and bounded continuous on
`closure D`, equipped with the uniform supremum norm from `closure D →ᵇ ℂ`. -/
abbrev HCSpace (D : Set ℂ) : Type := ↥(hcSubmodule D)

/-- Completeness of `HCSpace D` for every open subset `D : Set ℂ`. -/
theorem completeSpace_hcSpace {D : Set ℂ} (hD : IsOpen D) : CompleteSpace (HCSpace D) :=
  (isClosed_hcSubmodule hD).completeSpace_coe

/-- Instance providing `CompleteSpace (HCSpace D)` whenever `[Fact (IsOpen D)]` is available. -/
instance instCompleteSpaceHCSpace (D : Set ℂ) [Fact (IsOpen D)] : CompleteSpace (HCSpace D) :=
  completeSpace_hcSpace Fact.out

/-- Pointwise evaluation of `u : HCSpace D` at `z : ℂ` (returning `0` outside `closure D`). -/
noncomputable def hcEval {D : Set ℂ} (u : HCSpace D) (z : ℂ) : ℂ :=
  hcExt D (u : closure D →ᵇ ℂ) z

/-- Definitional expansion of `hcEval`. -/
theorem hcEval_def {D : Set ℂ} (u : HCSpace D) (z : ℂ) :
    hcEval u z = hcExt D (u : closure D →ᵇ ℂ) z := by rfl

@[simp, grind =] theorem hcEval_coe_closure {D : Set ℂ} (u : HCSpace D) (x : closure D) :
    hcEval u (x : ℂ) = (u : closure D →ᵇ ℂ) x := by simp [hcEval_def]

/-- Evaluation of `hcEval u` at any point `z ∈ closure D`. -/
theorem hcEval_of_mem_closure {D : Set ℂ} (u : HCSpace D) {z : ℂ} (hz : z ∈ closure D) :
    hcEval u z = (u : closure D →ᵇ ℂ) ⟨z, hz⟩ := hcExt_of_mem (u : closure D →ᵇ ℂ) hz

/-- Evaluation of `hcEval u` at any point `z ∈ D`. -/
theorem hcEval_of_mem {D : Set ℂ} (u : HCSpace D) {z : ℂ} (hz : z ∈ D) :
    hcEval u z = (u : closure D →ᵇ ℂ) ⟨z, subset_closure hz⟩ :=
  hcEval_of_mem_closure u (subset_closure hz)

@[simp, grind =] theorem hcEval_of_notMem_closure {D : Set ℂ} (u : HCSpace D) {z : ℂ}
    (hz : z ∉ closure D) : hcEval u z = 0 := by simp [hcEval_def, hz]

@[simp, grind =] theorem hcEval_zero {D : Set ℂ} (z : ℂ) : hcEval (0 : HCSpace D) z = 0 := by
  simp [hcEval_def]

@[simp, grind =] theorem hcEval_add {D : Set ℂ} (u v : HCSpace D) (z : ℂ) :
    hcEval (u + v) z = hcEval u z + hcEval v z := by simp [hcEval_def]

@[simp, grind =] theorem hcEval_sub {D : Set ℂ} (u v : HCSpace D) (z : ℂ) :
    hcEval (u - v) z = hcEval u z - hcEval v z := by simp [hcEval_def]

@[simp, grind =] theorem hcEval_neg {D : Set ℂ} (u : HCSpace D) (z : ℂ) :
    hcEval (-u) z = -hcEval u z := by simp [hcEval_def]

@[simp, grind =] theorem hcEval_smul {D : Set ℂ} (c : ℂ) (u : HCSpace D) (z : ℂ) :
    hcEval (c • u) z = c * hcEval u z := by simp [hcEval_def]

/-- Every `u : HCSpace D` is complex differentiable on `D`. -/
theorem differentiableOn_hcEval {D : Set ℂ} (u : HCSpace D) :
    DifferentiableOn ℂ (hcEval u) D := by exact u.2

/-- Every `u : HCSpace D` is continuous on `closure D`. -/
theorem continuousOn_hcEval {D : Set ℂ} (u : HCSpace D) :
    ContinuousOn (hcEval u) (closure D) := continuousOn_hcExt (u : closure D →ᵇ ℂ)

/-- Every `u : HCSpace D` satisfies `IsMemHC D (hcEval u)`. -/
theorem isMemHC_hcEval {D : Set ℂ} (u : HCSpace D) : IsMemHC D (hcEval u) :=
  ⟨differentiableOn_hcEval u, continuousOn_hcEval u⟩

/-- Extensionality of `HCSpace D` by pointwise values on `closure D`. -/
theorem hcSpace_ext_closure {D : Set ℂ} {u v : HCSpace D}
    (h : ∀ z ∈ closure D, hcEval u z = hcEval v z) : u = v := by
  apply Subtype.ext; ext ⟨z, hz⟩; simpa [hcEval_of_mem_closure _ hz] using h z hz

/-- Extensionality of `HCSpace D` by pointwise values on `D`. -/
theorem hcSpace_ext_dom {D : Set ℂ} {u v : HCSpace D}
    (h : ∀ z ∈ D, hcEval u z = hcEval v z) : u = v := by
  refine hcSpace_ext_closure fun z hz ↦ ?_
  have hsub : D ⊆ {w : ℂ | w ∈ closure D ∧ hcEval u w = hcEval v w} :=
    fun w hw ↦ ⟨subset_closure hw, h w hw⟩
  have hcl := Metric.mem_closure_iff.mp (closure_mono hsub hz)
  by_contra hne
  let ε : ℝ := ‖hcEval u z - hcEval v z‖ / 2
  have hε : 0 < ε := half_pos (norm_sub_pos_iff.mpr hne)
  obtain ⟨δ₁, hδ₁, hu⟩ := Metric.continuousWithinAt_iff.mp (continuousOn_hcEval u z hz) ε hε
  obtain ⟨δ₂, hδ₂, hv⟩ := Metric.continuousWithinAt_iff.mp (continuousOn_hcEval v z hz) ε hε
  obtain ⟨w, ⟨hwcl, hw_eq⟩, hw_dist⟩ := hcl (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have h1 := hu hwcl (by simpa [dist_comm] using hw_dist.trans_le (min_le_left _ _))
  have h2 := hv hwcl (by simpa [dist_comm] using hw_dist.trans_le (min_le_right _ _))
  have htri : ‖hcEval u z - hcEval v z‖ < 2 * ε := by
    rw [← dist_eq_norm]
    calc dist (hcEval u z) (hcEval v z)
        ≤ dist (hcEval u w) (hcEval u z) + dist (hcEval v w) (hcEval v z) := by
          simpa [dist_comm (hcEval u z), hw_eq] using dist_triangle (hcEval u z) (hcEval u w) _
      _ < ε + ε := add_lt_add h1 h2
      _ = 2 * ε := (two_mul ε).symm
  dsimp [ε] at htri; linarith

/-- Pointwise norm bound `‖hcEval u z‖ ≤ ‖u‖` valid for all `z : ℂ`. -/
theorem norm_hcEval_le {D : Set ℂ} (u : HCSpace D) (z : ℂ) : ‖hcEval u z‖ ≤ ‖u‖ :=
  norm_hcExt_le (u : closure D →ᵇ ℂ) z

/-- Norm upper-bound criterion on `HCSpace D` for `0 ≤ M`. -/
theorem norm_hcSpace_le_iff {D : Set ℂ} {u : HCSpace D} {M : ℝ} (hM : 0 ≤ M) :
    ‖u‖ ≤ M ↔ ∀ z ∈ closure D, ‖hcEval u z‖ ≤ M := by
  change ‖(u : closure D →ᵇ ℂ)‖ ≤ M ↔ _
  rw [BoundedContinuousFunction.norm_le hM]
  exact ⟨fun h z hz ↦ by simpa [hcEval_of_mem_closure u hz] using h ⟨z, hz⟩,
    fun h ⟨z, hz⟩ ↦ by simpa [hcEval_of_mem_closure u hz] using h z hz⟩

/-- On any nonempty domain `D`, `‖u‖ = sSup ((fun z ↦ ‖hcEval u z‖) '' closure D)`. -/
theorem norm_hcSpace_eq_sSup {D : Set ℂ} (hD : D.Nonempty) (u : HCSpace D) :
    ‖u‖ = sSup ((fun z ↦ ‖hcEval u z‖) '' closure D) := by
  obtain ⟨z₀, hz₀⟩ := hD
  have hbdd : BddAbove ((fun z ↦ ‖hcEval u z‖) '' closure D) :=
    ⟨‖u‖, by rintro _ ⟨z, -, rfl⟩; exact norm_hcEval_le u z⟩
  refine le_antisymm ((norm_hcSpace_le_iff (le_trans (norm_nonneg (hcEval u z₀))
    (le_csSup hbdd ⟨z₀, subset_closure hz₀, rfl⟩))).mpr fun z hz ↦ le_csSup hbdd ⟨z, hz, rfl⟩) ?_
  exact csSup_le ⟨‖hcEval u z₀‖, z₀, subset_closure hz₀, rfl⟩
    (by rintro _ ⟨z, -, rfl⟩; exact norm_hcEval_le u z)

/-- On a nonempty bounded domain `D`, `‖u‖` is attained as `max_{z ∈ closure D} ‖hcEval u z‖`. -/
theorem exists_mem_closure_norm_hcEval_eq {D : Set ℂ} (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D) (u : HCSpace D) :
    ∃ z ∈ closure D, ‖hcEval u z‖ = ‖u‖ := by
  obtain ⟨z, hz, hmax⟩ := hD_bdd.isCompact_closure.exists_isMaxOn (hD_ne.mono subset_closure)
    (continuous_norm.comp_continuousOn (continuousOn_hcEval u))
  exact ⟨z, hz, le_antisymm (norm_hcEval_le u z)
    ((norm_hcSpace_le_iff (norm_nonneg _)).mpr fun w hw ↦ isMaxOn_iff.mp hmax w hw)⟩

/-- Construct `u : HCSpace D` on bounded `D` from `f : ℂ → ℂ` satisfying `IsMemHC D f`. -/
noncomputable def mkHCSpace {D : Set ℂ} (hD_bdd : Bornology.IsBounded D) {f : ℂ → ℂ}
    (hf : IsMemHC D f) : HCSpace D :=
  let _ : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hD_bdd.isCompact_closure
  let g : C(closure D, ℂ) :=
    ⟨(closure D).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf.continuousOn⟩
  ⟨BoundedContinuousFunction.mkOfCompact g, by
    rw [mem_hcSubmodule_iff]
    exact hf.differentiableOn.congr fun z hz ↦ by simp [hcExt_of_mem, subset_closure hz, g]⟩

/-- Definitional characterization of `mkHCSpace`. -/
theorem mkHCSpace_def {D : Set ℂ} (hD_bdd : Bornology.IsBounded D) {f : ℂ → ℂ}
    (hf : IsMemHC D f) :
    (mkHCSpace hD_bdd hf : closure D →ᵇ ℂ) =
      @BoundedContinuousFunction.mkOfCompact (closure D) ℂ _ _
        (isCompact_iff_compactSpace.mp hD_bdd.isCompact_closure)
        ⟨(closure D).domRestrict f,
          continuousOn_iff_continuous_domRestrict.mp hf.continuousOn⟩ := by rfl

@[simp, grind =] theorem hcEval_mkHCSpace_of_mem_closure {D : Set ℂ}
    (hD_bdd : Bornology.IsBounded D) {f : ℂ → ℂ} (hf : IsMemHC D f) {z : ℂ}
    (hz : z ∈ closure D) : hcEval (mkHCSpace hD_bdd hf) z = f z := by
  rw [hcEval_of_mem_closure _ hz, mkHCSpace_def]; rfl

/-- Evaluating `mkHCSpace hD_bdd hf` at `z ∈ D` recovers `f z`. -/
theorem hcEval_mkHCSpace_of_mem {D : Set ℂ} (hD_bdd : Bornology.IsBounded D) {f : ℂ → ℂ}
    (hf : IsMemHC D f) {z : ℂ} (hz : z ∈ D) : hcEval (mkHCSpace hD_bdd hf) z = f z :=
  hcEval_mkHCSpace_of_mem_closure hD_bdd hf (subset_closure hz)

/-- Norm bound for `mkHCSpace hD_bdd hf` from a pointwise bound on `closure D`. -/
theorem norm_mkHCSpace_le {D : Set ℂ} (hD_bdd : Bornology.IsBounded D) {f : ℂ → ℂ}
    (hf : IsMemHC D f) {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ closure D, ‖f z‖ ≤ M) :
    ‖mkHCSpace hD_bdd hf‖ ≤ M := by
  rw [norm_hcSpace_le_iff hM]; intro z hz; rw [hcEval_mkHCSpace_of_mem_closure hD_bdd hf hz]
  exact h z hz

/-! ### 2. Endpoint-Hölder Space `M_α(D)` and Uniform Kernel Predicates -/

/-- Membership in $\mathbf{M}_\alpha(D)$: `f ∈ HC(D)` with endpoint-Hölder exponent `α` at `a`
and `b` across `z ∈ D`. -/
def IsMemMAlpha (a b α : ℝ) (D : Set ℂ) (f : ℂ → ℂ) : Prop :=
  IsMemHC D f ∧ ∃ C : ℝ, ∀ z ∈ D,
    ‖f z - f a‖ ≤ C * ‖z - a‖ ^ α ∧ ‖f b - f z‖ ≤ C * ‖(b : ℂ) - z‖ ^ α

/-- Definitional expansion of `IsMemMAlpha`. -/
theorem isMemMAlpha_def (a b α : ℝ) (D : Set ℂ) (f : ℂ → ℂ) :
    IsMemMAlpha a b α D f = (IsMemHC D f ∧ ∃ C : ℝ, ∀ z ∈ D,
      ‖f z - f a‖ ≤ C * ‖z - a‖ ^ α ∧ ‖f b - f z‖ ≤ C * ‖(b : ℂ) - z‖ ^ α) := by rfl

@[simp, grind =] theorem isMemMAlpha_iff {a b α : ℝ} {D : Set ℂ} {f : ℂ → ℂ} :
    IsMemMAlpha a b α D f ↔ IsMemHC D f ∧ ∃ C : ℝ, ∀ z ∈ D,
      ‖f z - f a‖ ≤ C * ‖z - a‖ ^ α ∧ ‖f b - f z‖ ≤ C * ‖(b : ℂ) - z‖ ^ α := by rfl

theorem IsMemMAlpha.isMemHC {a b α : ℝ} {D : Set ℂ} {f : ℂ → ℂ}
    (hf : IsMemMAlpha a b α D f) : IsMemHC D f := by exact hf.1

private lemma closure_le_of_dom {D : Set ℂ} {φ ψ : ℂ → ℝ} (hφ : ContinuousOn φ (closure D))
    (hψ : ContinuousOn ψ (closure D)) (hdom : ∀ z ∈ D, φ z ≤ ψ z) :
    ∀ z ∈ closure D, φ z ≤ ψ z := by
  intro z hz; by_contra hlt; push Not at hlt
  let ε : ℝ := (φ z - ψ z) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  obtain ⟨δ₁, hδ₁, hl⟩ := Metric.continuousWithinAt_iff.mp (hφ z hz) ε hε
  obtain ⟨δ₂, hδ₂, hr⟩ := Metric.continuousWithinAt_iff.mp (hψ z hz) ε hε
  obtain ⟨w, hwD, hw_dist⟩ := Metric.mem_closure_iff.mp hz (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have h1 := hl (subset_closure hwD) (by simpa [dist_comm] using hw_dist.trans_le (min_le_left _ _))
  have h2 := hr (subset_closure hwD)
    (by simpa [dist_comm] using hw_dist.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h1 h2; dsimp [ε] at h1 h2
  linarith [hdom w hwD, (abs_lt.mp h1).1, (abs_lt.mp h2).2]

private lemma closure_holder_of_dom {a b α C : ℝ} (hα : 0 ≤ α) {D : Set ℂ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (closure D))
    (hD : ∀ z ∈ D, ‖f z - f a‖ ≤ C * ‖z - a‖ ^ α ∧ ‖f b - f z‖ ≤ C * ‖(b : ℂ) - z‖ ^ α) :
    ∀ z ∈ closure D,
      ‖f z - f a‖ ≤ max C 0 * ‖z - a‖ ^ α ∧ ‖f b - f z‖ ≤ max C 0 * ‖(b : ℂ) - z‖ ^ α := by
  intro z hz
  refine ⟨closure_le_of_dom (continuous_norm.comp_continuousOn (hf.sub continuousOn_const))
    (continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ ↦ Or.inr hα)).continuousOn
    (fun w hw ↦ (hD w hw).1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.rpow_nonneg (norm_nonneg _) α))) z hz,
    closure_le_of_dom (continuous_norm.comp_continuousOn (continuousOn_const.sub hf))
    (continuous_const.mul ((continuous_norm.comp (continuous_const.sub continuous_id)).rpow_const
      fun _ ↦ Or.inr hα)).continuousOn
    (fun w hw ↦ (hD w hw).2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.rpow_nonneg (norm_nonneg _) α))) z hz⟩

/-- For `0 ≤ α`, endpoint-Hölder bounds on `D` extend with a nonnegative constant to `closure D`. -/
theorem isMemMAlpha_iff_closure {a b α : ℝ} (hα : 0 ≤ α) {D : Set ℂ} {f : ℂ → ℂ} :
    IsMemMAlpha a b α D f ↔ IsMemHC D f ∧ ∃ C ≥ 0, ∀ z ∈ closure D,
      ‖f z - f a‖ ≤ C * ‖z - a‖ ^ α ∧ ‖f b - f z‖ ≤ C * ‖(b : ℂ) - z‖ ^ α :=
  ⟨fun ⟨hf, C, hC⟩ ↦ ⟨hf, max C 0, le_max_right C 0, closure_holder_of_dom hα hf.continuousOn hC⟩,
   fun ⟨hf, C, _, hC⟩ ↦ ⟨hf, C, fun z hz ↦ hC z (subset_closure hz)⟩⟩

/-- Endpoint-Hölder predicate on `u : HCSpace D`. -/
def HCSpace.MemMAlpha (a b α : ℝ) {D : Set ℂ} (u : HCSpace D) : Prop :=
  ∃ C : ℝ, ∀ z ∈ D,
    ‖hcEval u z - hcEval u a‖ ≤ C * ‖z - a‖ ^ α ∧
      ‖hcEval u b - hcEval u z‖ ≤ C * ‖(b : ℂ) - z‖ ^ α

/-- Definitional expansion of `HCSpace.MemMAlpha`. -/
theorem HCSpace.memMAlpha_def (a b α : ℝ) {D : Set ℂ} (u : HCSpace D) :
    u.MemMAlpha a b α = (∃ C : ℝ, ∀ z ∈ D,
      ‖hcEval u z - hcEval u a‖ ≤ C * ‖z - a‖ ^ α ∧
        ‖hcEval u b - hcEval u z‖ ≤ C * ‖(b : ℂ) - z‖ ^ α) := by rfl

@[simp, grind =] theorem HCSpace.memMAlpha_iff {a b α : ℝ} {D : Set ℂ} {u : HCSpace D} :
    u.MemMAlpha a b α ↔ ∃ C : ℝ, ∀ z ∈ D,
      ‖hcEval u z - hcEval u a‖ ≤ C * ‖z - a‖ ^ α ∧
        ‖hcEval u b - hcEval u z‖ ≤ C * ‖(b : ℂ) - z‖ ^ α := by rfl

/-- `u.MemMAlpha a b α` is equivalent to `IsMemMAlpha a b α D (hcEval u)`. -/
theorem HCSpace.memMAlpha_iff_isMemMAlpha_hcEval {a b α : ℝ} {D : Set ℂ} (u : HCSpace D) :
    u.MemMAlpha a b α ↔ IsMemMAlpha a b α D (hcEval u) :=
  ⟨fun h ↦ ⟨isMemHC_hcEval u, h⟩, fun h ↦ h.2⟩

/-- When `(a : ℂ), (b : ℂ) ∈ closure D`, `(mkHCSpace hD_bdd hf).MemMAlpha a b α` is equivalent to
`IsMemMAlpha a b α D f`. -/
theorem mkHCSpace_memMAlpha_iff {a b α : ℝ} {D : Set ℂ} (hD_bdd : Bornology.IsBounded D)
    (ha : (a : ℂ) ∈ closure D) (hb : (b : ℂ) ∈ closure D) {f : ℂ → ℂ} (hf : IsMemHC D f) :
    (mkHCSpace hD_bdd hf).MemMAlpha a b α ↔ IsMemMAlpha a b α D f := by
  rw [HCSpace.memMAlpha_iff, isMemMAlpha_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨hf, C, fun z hz ↦ ?_⟩, fun ⟨_, C, hC⟩ ↦ ⟨C, fun z hz ↦ ?_⟩⟩ <;>
    simpa [hcEval_mkHCSpace_of_mem hD_bdd hf hz, hcEval_mkHCSpace_of_mem_closure hD_bdd hf ha,
      hcEval_mkHCSpace_of_mem_closure hD_bdd hf hb] using hC z hz

/-- Uniform bivariate $\mathbf{HC}(D)$ regularity of `k : ℂ → ℂ → ℂ`: joint continuity on
`closure D ×ˢ closure D` and separate `IsMemHC D` regularity in both variables on `closure D`. -/
def IsUniformKernelHC (D : Set ℂ) (k : ℂ → ℂ → ℂ) : Prop :=
  ContinuousOn (Function.uncurry k) (closure D ×ˢ closure D) ∧
    (∀ z ∈ closure D, IsMemHC D (fun w ↦ k z w)) ∧
    (∀ w ∈ closure D, IsMemHC D (fun z ↦ k z w))

/-- Definitional expansion of `IsUniformKernelHC`. -/
theorem isUniformKernelHC_def (D : Set ℂ) (k : ℂ → ℂ → ℂ) :
    IsUniformKernelHC D k = (ContinuousOn (Function.uncurry k) (closure D ×ˢ closure D) ∧
      (∀ z ∈ closure D, IsMemHC D (fun w ↦ k z w)) ∧
      (∀ w ∈ closure D, IsMemHC D (fun z ↦ k z w))) := by rfl

@[simp, grind =] theorem isUniformKernelHC_iff {D : Set ℂ} {k : ℂ → ℂ → ℂ} :
    IsUniformKernelHC D k ↔ ContinuousOn (Function.uncurry k) (closure D ×ˢ closure D) ∧
      (∀ z ∈ closure D, IsMemHC D (fun w ↦ k z w)) ∧
      (∀ w ∈ closure D, IsMemHC D (fun z ↦ k z w)) := by rfl

theorem IsUniformKernelHC.continuousOn_uncurry {D : Set ℂ} {k : ℂ → ℂ → ℂ}
    (hk : IsUniformKernelHC D k) :
    ContinuousOn (Function.uncurry k) (closure D ×ˢ closure D) := hk.1

theorem IsUniformKernelHC.isMemHC_right {D : Set ℂ} {k : ℂ → ℂ → ℂ}
    (hk : IsUniformKernelHC D k) {z : ℂ} (hz : z ∈ closure D) :
    IsMemHC D (fun w ↦ k z w) := hk.2.1 z hz

theorem IsUniformKernelHC.isMemHC_left {D : Set ℂ} {k : ℂ → ℂ → ℂ}
    (hk : IsUniformKernelHC D k) {w : ℂ} (hw : w ∈ closure D) :
    IsMemHC D (fun z ↦ k z w) := hk.2.2 w hw

/-- On bounded `D`, any `IsUniformKernelHC D k` kernel is uniformly bounded on
`closure D ×ˢ closure D`. -/
theorem IsUniformKernelHC.exists_norm_le {D : Set ℂ} (hD_bdd : Bornology.IsBounded D)
    {k : ℂ → ℂ → ℂ} (hk : IsUniformKernelHC D k) :
    ∃ K ≥ 0, ∀ z ∈ closure D, ∀ w ∈ closure D, ‖k z w‖ ≤ K := by
  have hK := hD_bdd.isCompact_closure.prod hD_bdd.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hk.1
  exact ⟨max C 0, le_max_right C 0, fun z hz w hw ↦ (hC (z, w) ⟨hz, hw⟩).trans (le_max_left C 0)⟩

/-- Uniform left-variable endpoint-Hölder regularity `k(·, w) ∈ M_α(D)` across `w ∈ closure D`. -/
def IsUniformLeftMAlpha (a b α : ℝ) (D : Set ℂ) (k : ℂ → ℂ → ℂ) : Prop :=
  (∀ w ∈ closure D, IsMemHC D (fun z ↦ k z w)) ∧
    ∃ C : ℝ, ∀ w ∈ closure D, ∀ z ∈ D,
      ‖k z w - k a w‖ ≤ C * ‖z - a‖ ^ α ∧ ‖k b w - k z w‖ ≤ C * ‖(b : ℂ) - z‖ ^ α

/-- Definitional expansion of `IsUniformLeftMAlpha`. -/
theorem isUniformLeftMAlpha_def (a b α : ℝ) (D : Set ℂ) (k : ℂ → ℂ → ℂ) :
    IsUniformLeftMAlpha a b α D k = ((∀ w ∈ closure D, IsMemHC D (fun z ↦ k z w)) ∧
      ∃ C : ℝ, ∀ w ∈ closure D, ∀ z ∈ D,
        ‖k z w - k a w‖ ≤ C * ‖z - a‖ ^ α ∧ ‖k b w - k z w‖ ≤ C * ‖(b : ℂ) - z‖ ^ α) := by rfl

@[simp, grind =] theorem isUniformLeftMAlpha_iff {a b α : ℝ} {D : Set ℂ} {k : ℂ → ℂ → ℂ} :
    IsUniformLeftMAlpha a b α D k ↔ (∀ w ∈ closure D, IsMemHC D (fun z ↦ k z w)) ∧
      ∃ C : ℝ, ∀ w ∈ closure D, ∀ z ∈ D,
        ‖k z w - k a w‖ ≤ C * ‖z - a‖ ^ α ∧ ‖k b w - k z w‖ ≤ C * ‖(b : ℂ) - z‖ ^ α := by rfl

/-- For `0 ≤ α`, `IsUniformLeftMAlpha` yields a nonnegative constant valid on `closure D`. -/
theorem IsUniformLeftMAlpha.exists_nonneg_closure_bound {a b α : ℝ} (hα : 0 ≤ α) {D : Set ℂ}
    {k : ℂ → ℂ → ℂ} (hk : IsUniformLeftMAlpha a b α D k) :
    ∃ C ≥ 0, ∀ w ∈ closure D, ∀ z ∈ closure D,
      ‖k z w - k a w‖ ≤ C * ‖z - a‖ ^ α ∧ ‖k b w - k z w‖ ≤ C * ‖(b : ℂ) - z‖ ^ α := by
  obtain ⟨hHC, C, hC⟩ := hk
  exact ⟨max C 0, le_max_right C 0,
    fun w hw ↦ closure_holder_of_dom hα (hHC w hw).continuousOn (hC w hw)⟩

/-! ### 3. Real-Interval Volterra and Fredholm Operators on `C(Set.Icc a b, ℂ)` -/

private lemma continuous_kernel_on_Icc_prod {a b : ℝ} {k : ℂ → ℂ → ℂ}
    (hk : ContinuousOn (Function.uncurry k)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))) :
    Continuous (fun p : Set.Icc a b × Set.Icc a b ↦ k (p.1 : ℝ) (p.2 : ℝ)) :=
  hk.comp_continuous
    ((Complex.continuous_ofReal.comp continuous_subtype_val).prodMap
      (Complex.continuous_ofReal.comp continuous_subtype_val))
    fun p ↦ ⟨⟨p.1, p.1.2, rfl⟩, ⟨p.2, p.2.2, rfl⟩⟩

private lemma exists_bound_kernel_Icc {a b : ℝ} (hab : a ≤ b) {k : ℂ → ℂ → ℂ}
    (hk : ContinuousOn (Function.uncurry k)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))) :
    ∃ K ≥ 0, ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k t s‖ ≤ K := by
  let _ : Nonempty (Set.Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_kernel_on_Icc_prod hk).continuousOn
  exact ⟨max C 0, le_max_right C 0, fun t ht s hs ↦
    (hC (⟨t, ht⟩, ⟨s, hs⟩) trivial).trans (le_max_left C 0)⟩

private lemma continuousOn_integrand_Icc {a b : ℝ} (hab : a ≤ b) {k : ℂ → ℂ → ℂ}
    (hk : ContinuousOn (Function.uncurry k)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (f : C(Set.Icc a b, ℂ)) (t : Set.Icc a b) :
    ContinuousOn (fun s : ℝ ↦ k (t : ℝ) s * f (Set.projIcc a b hab s)) (Set.Icc a b) :=
  (hk.comp (continuousOn_const.prodMk Complex.continuous_ofReal.continuousOn)
    fun s hs ↦ ⟨⟨t, t.2, rfl⟩, ⟨s, hs, rfl⟩⟩).mul
    (f.continuous.comp continuous_projIcc).continuousOn

/-- Difference bound for real-interval Volterra integrals at `t₁, t₂ : Set.Icc a b`. -/
theorem norm_volterra_sub_le_Icc {a b : ℝ} (hab : a ≤ b) {k₁ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    {K M : ℝ} (hK : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₁ t s‖ ≤ K) (hM : 0 ≤ M)
    (f : C(Set.Icc a b, ℂ)) (t₁ t₂ : Set.Icc a b)
    (hdiff : ∀ s ∈ Set.Icc a b, ‖k₁ (t₁ : ℝ) s - k₁ (t₂ : ℝ) s‖ ≤ M) :
    ‖(∫ s in a..(t₁ : ℝ), k₁ (t₁ : ℝ) s * f (Set.projIcc a b hab s)) -
        (∫ s in a..(t₂ : ℝ), k₁ (t₂ : ℝ) s * f (Set.projIcc a b hab s))‖ ≤
      M * ‖f‖ * (b - a) + max K 0 * ‖f‖ * |(t₁ : ℝ) - (t₂ : ℝ)| := by
  have hc1 := continuousOn_integrand_Icc hab hk₁ f t₁
  have hc2 := continuousOn_integrand_Icc hab hk₁ f t₂
  have hi11 := (hc1.mono (uIcc_of_le t₁.2.1 ▸ Icc_subset_Icc_right t₁.2.2)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hi21 := (hc2.mono (uIcc_of_le t₁.2.1 ▸ Icc_subset_Icc_right t₁.2.2)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hi22 := (hc2.mono (uIcc_of_le t₂.2.1 ▸ Icc_subset_Icc_right t₂.2.2)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hi12 := (hc2.mono (uIcc_subset_Icc t₂.2 t₁.2)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hsplit : (∫ s in a..(t₁ : ℝ), k₁ (t₁ : ℝ) s * f (Set.projIcc a b hab s)) -
      (∫ s in a..(t₂ : ℝ), k₁ (t₂ : ℝ) s * f (Set.projIcc a b hab s)) =
      (∫ s in a..(t₁ : ℝ), (k₁ (t₁ : ℝ) s - k₁ (t₂ : ℝ) s) * f (Set.projIcc a b hab s)) +
      (∫ s in (t₂ : ℝ)..(t₁ : ℝ), k₁ (t₂ : ℝ) s * f (Set.projIcc a b hab s)) := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub hi11 hi21,
      ← intervalIntegral.integral_add_adjacent_intervals hi22 hi12]; abel
  rw [hsplit]
  have hb1 : ‖∫ s in a..(t₁ : ℝ), (k₁ (t₁ : ℝ) s - k₁ (t₂ : ℝ) s) * f (Set.projIcc a b hab s)‖ ≤
      M * ‖f‖ * |(t₁ : ℝ) - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      have hsIcc : s ∈ Set.Icc a b :=
        (uIoc_subset_uIcc hs |> (uIcc_of_le t₁.2.1 ▸ ·) |> Icc_subset_Icc_right t₁.2.2)
      rw [norm_mul]
      exact mul_le_mul (hdiff s hsIcc) (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _) hM
  have hb2 : ‖∫ s in (t₂ : ℝ)..(t₁ : ℝ), k₁ (t₂ : ℝ) s * f (Set.projIcc a b hab s)‖ ≤
      max K 0 * ‖f‖ * |(t₁ : ℝ) - (t₂ : ℝ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      have hsIcc : s ∈ Set.Icc a b := uIcc_subset_Icc t₂.2 t₁.2 (uIoc_subset_uIcc hs)
      rw [norm_mul]
      exact mul_le_mul ((hK t₂ t₂.2 s hsIcc).trans (le_max_left K 0))
        (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _) (le_max_right K 0)
  have hlen : |(t₁ : ℝ) - a| ≤ b - a := by
    rw [abs_of_nonneg (sub_nonneg.mpr t₁.2.1)]; linarith [t₁.2.2]
  exact ((norm_add_le _ _).trans (add_le_add hb1 hb2)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hlen (mul_nonneg hM (norm_nonneg f))) _)

/-- Difference bound for real-interval Fredholm integrals at `t₁, t₂ : Set.Icc a b`. -/
theorem norm_fredholm_sub_le_Icc {a b : ℝ} (hab : a ≤ b) {k₂ : ℂ → ℂ → ℂ}
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    {M : ℝ} (hM : 0 ≤ M) (f : C(Set.Icc a b, ℂ)) (t₁ t₂ : Set.Icc a b)
    (hdiff : ∀ s ∈ Set.Icc a b, ‖k₂ (t₁ : ℝ) s - k₂ (t₂ : ℝ) s‖ ≤ M) :
    ‖(∫ s in a..b, k₂ (t₁ : ℝ) s * f (Set.projIcc a b hab s)) -
        (∫ s in a..b, k₂ (t₂ : ℝ) s * f (Set.projIcc a b hab s))‖ ≤ M * ‖f‖ * (b - a) := by
  have hi1 := ((continuousOn_integrand_Icc hab hk₂ f t₁).mono
    (by rw [uIcc_of_le hab])).intervalIntegrable (μ := MeasureTheory.volume)
  have hi2 := ((continuousOn_integrand_Icc hab hk₂ f t₂).mono
    (by rw [uIcc_of_le hab])).intervalIntegrable (μ := MeasureTheory.volume)
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have hb : ‖∫ s in a..b, (k₂ (t₁ : ℝ) s * f (Set.projIcc a b hab s) -
      k₂ (t₂ : ℝ) s * f (Set.projIcc a b hab s))‖ ≤ M * ‖f‖ * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      have hsIcc : s ∈ Set.Icc a b := by rw [← uIcc_of_le hab]; exact uIoc_subset_uIcc hs
      rw [← sub_mul, norm_mul]
      exact mul_le_mul (hdiff s hsIcc) (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _) hM
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hb

private lemma continuous_volterraRaw {a b : ℝ} (hab : a ≤ b) {k₁ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (f : C(Set.Icc a b, ℂ)) :
    Continuous (fun t : Set.Icc a b ↦
      ∫ s in a..(t : ℝ), k₁ (t : ℝ) s * f (Set.projIcc a b hab s)) := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨K, _, hK⟩ := exists_bound_kernel_Icc hab hk₁
  have huc := CompactSpace.uniformContinuous_of_continuous (continuous_kernel_on_Icc_prod hk₁)
  let R : ℝ := ‖f‖ * (b - a) + 1
  have hR : 0 < R := by positivity
  obtain ⟨δ₁, hδ₁, huc_δ⟩ := Metric.uniformContinuous_iff.mp huc
    (ε / (2 * R)) (div_pos hε (mul_pos zero_lt_two hR))
  let δ₂ : ℝ := ε / (2 * (max K 0 * ‖f‖ + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (div_pos hε (by positivity)), fun t ht ↦ ?_⟩
  have hdiff : ∀ s ∈ Set.Icc a b, ‖k₁ (t : ℝ) s - k₁ (t₀ : ℝ) s‖ ≤ ε / (2 * R) := fun s hs ↦ by
    have hd : dist (t, (⟨s, hs⟩ : Set.Icc a b)) (t₀, ⟨s, hs⟩) < δ₁ := by
      simpa [Prod.dist_eq] using ht.trans_le (min_le_left _ _)
    rw [← dist_eq_norm]
    exact (huc_δ hd).le
  have h1 := norm_volterra_sub_le_Icc hab hk₁ hK
    (div_pos hε (mul_pos zero_lt_two hR)).le f t t₀ hdiff
  have ht_lt : |(t : ℝ) - (t₀ : ℝ)| < δ₂ := by
    simpa [Subtype.dist_eq, Real.dist_eq] using ht.trans_le (min_le_right _ _)
  have hp1 : ε / (2 * R) * ‖f‖ * (b - a) < ε / 2 := by
    calc ε / (2 * R) * ‖f‖ * (b - a) = (ε / 2) * ((‖f‖ * (b - a)) / R) := by ring
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left
          ((div_lt_one hR).mpr (by dsimp [R]; linarith)) (half_pos hε)
      _ = ε / 2 := mul_one _
  have hp2 : max K 0 * ‖f‖ * |(t : ℝ) - (t₀ : ℝ)| < ε / 2 := by
    calc max K 0 * ‖f‖ * |(t : ℝ) - (t₀ : ℝ)|
        ≤ (max K 0 * ‖f‖ + 1) * |(t : ℝ) - (t₀ : ℝ)| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (max K 0 * ‖f‖ + 1) * δ₂ := mul_lt_mul_of_pos_left ht_lt (by positivity)
      _ = ε / 2 := by
          have hne : max K 0 * ‖f‖ + 1 ≠ 0 := by positivity
          dsimp [δ₂]; field_simp
  rw [dist_eq_norm]; linarith

private lemma exists_bound_volterraRaw {a b : ℝ} (hab : a ≤ b) {k₁ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))) :
    ∃ C : ℝ, ∀ f : C(Set.Icc a b, ℂ),
      ‖(⟨fun t ↦ ∫ s in a..(t : ℝ), k₁ (t : ℝ) s * f (Set.projIcc a b hab s),
        continuous_volterraRaw hab hk₁ f⟩ : C(Set.Icc a b, ℂ))‖ ≤ C * ‖f‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_kernel_Icc hab hk₁
  refine ⟨K * (b - a), fun f ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_⟩
  have hb : ‖∫ s in a..(t : ℝ), k₁ (t : ℝ) s * f (Set.projIcc a b hab s)‖ ≤
      K * ‖f‖ * |(t : ℝ) - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      have hsIcc : s ∈ Set.Icc a b :=
        (uIoc_subset_uIcc hs |> (uIcc_of_le t.2.1 ▸ ·) |> Icc_subset_Icc_right t.2.2)
      rw [norm_mul]
      exact mul_le_mul (hK t t.2 s hsIcc) (ContinuousMap.norm_coe_le_norm f _)
        (norm_nonneg _) hK0
  have hlen : |(t : ℝ) - a| ≤ b - a := by
    rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]; linarith [t.2.2]
  exact hb.trans ((mul_le_mul_of_nonneg_left hlen (mul_nonneg hK0 (norm_nonneg f))).trans_eq
    (by ring))

/-- Continuous linear Volterra integral operator
$(\mathcal{V} f)(t) = \int_a^t k_1(t, s) f(s)\,\mathrm{d}s$ on `C(Set.Icc a b, ℂ)`. -/
noncomputable def volterraOpIcc (a b : ℝ) (hab : a ≤ b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))) :
    C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f ↦ ⟨fun t ↦ ∫ s in a..(t : ℝ), k₁ (t : ℝ) s * f (Set.projIcc a b hab s),
        continuous_volterraRaw hab hk₁ f⟩
      map_add' := fun f g ↦ by
        ext t; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
        exact intervalIntegral.integral_add
          (((continuousOn_integrand_Icc hab hk₁ f t).mono
            (uIcc_of_le t.2.1 ▸ Icc_subset_Icc_right t.2.2)).intervalIntegrable)
          (((continuousOn_integrand_Icc hab hk₁ g t).mono
            (uIcc_of_le t.2.1 ▸ Icc_subset_Icc_right t.2.2)).intervalIntegrable)
      map_smul' := fun c f ↦ by
        ext t; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_left_comm (k₁ _ _) c, intervalIntegral.integral_const_mul] }
    (exists_bound_volterraRaw hab hk₁)

/-- Pointwise definitional expansion of `volterraOpIcc`. -/
theorem volterraOpIcc_def (a b : ℝ) (hab : a ≤ b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (f : C(Set.Icc a b, ℂ)) (t : Set.Icc a b) :
    volterraOpIcc a b hab k₁ hk₁ f t =
      ∫ s in a..(t : ℝ), k₁ (t : ℝ) s * f (Set.projIcc a b hab s) := by rfl

@[simp, grind =] theorem volterraOpIcc_apply (a b : ℝ) (hab : a ≤ b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (f : C(Set.Icc a b, ℂ)) (t : Set.Icc a b) :
    volterraOpIcc a b hab k₁ hk₁ f t =
      ∫ s in a..(t : ℝ), k₁ (t : ℝ) s * f (Set.projIcc a b hab s) := by rfl

/-- Evaluation of `volterraOpIcc` when `f` agrees on `[a, b]` with `g : ℂ → ℂ`. -/
theorem volterraOpIcc_apply_of_eqOn {a b : ℝ} (hab : a ≤ b) {k₁ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    {f : C(Set.Icc a b, ℂ)} {g : ℂ → ℂ} (hfg : ∀ s : Set.Icc a b, f s = g (s : ℝ))
    (t : Set.Icc a b) :
    volterraOpIcc a b hab k₁ hk₁ f t = ∫ s in a..(t : ℝ), k₁ (t : ℝ) s * g s := by
  rw [volterraOpIcc_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hsIcc : s ∈ Set.Icc a b := (uIcc_of_le t.2.1 ▸ hs) |> Icc_subset_Icc_right t.2.2
  rw [Set.projIcc_of_mem hab hsIcc, hfg ⟨s, hsIcc⟩]

private lemma continuous_fredholmRaw {a b : ℝ} (hab : a ≤ b) {k₂ : ℂ → ℂ → ℂ}
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (f : C(Set.Icc a b, ℂ)) :
    Continuous (fun t : Set.Icc a b ↦
      ∫ s in a..b, k₂ (t : ℝ) s * f (Set.projIcc a b hab s)) := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  have huc := CompactSpace.uniformContinuous_of_continuous (continuous_kernel_on_Icc_prod hk₂)
  let R : ℝ := ‖f‖ * (b - a) + 1
  have hR : 0 < R := by positivity
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuous_iff.mp huc (ε / R) (div_pos hε hR)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hdiff : ∀ s ∈ Set.Icc a b, ‖k₂ (t : ℝ) s - k₂ (t₀ : ℝ) s‖ ≤ ε / R := fun s hs ↦ by
    have hd : dist (t, (⟨s, hs⟩ : Set.Icc a b)) (t₀, ⟨s, hs⟩) < δ := by
      simpa [Prod.dist_eq] using ht
    rw [← dist_eq_norm]
    exact (huc_δ hd).le
  have h1 := norm_fredholm_sub_le_Icc hab hk₂ (div_pos hε hR).le f t t₀ hdiff
  have hp : ε / R * ‖f‖ * (b - a) < ε := by
    calc ε / R * ‖f‖ * (b - a) = ε * ((‖f‖ * (b - a)) / R) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hR).mpr (by dsimp [R]; linarith)) hε
      _ = ε := mul_one _
  rw [dist_eq_norm]; linarith

private lemma exists_bound_fredholmRaw {a b : ℝ} (hab : a ≤ b) {k₂ : ℂ → ℂ → ℂ}
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))) :
    ∃ C : ℝ, ∀ f : C(Set.Icc a b, ℂ),
      ‖(⟨fun t ↦ ∫ s in a..b, k₂ (t : ℝ) s * f (Set.projIcc a b hab s),
        continuous_fredholmRaw hab hk₂ f⟩ : C(Set.Icc a b, ℂ))‖ ≤ C * ‖f‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_kernel_Icc hab hk₂
  refine ⟨K * (b - a), fun f ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_⟩
  have hb : ‖∫ s in a..b, k₂ (t : ℝ) s * f (Set.projIcc a b hab s)‖ ≤ K * ‖f‖ * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      have hsIcc : s ∈ Set.Icc a b := by rw [← uIcc_of_le hab]; exact uIoc_subset_uIcc hs
      rw [norm_mul]
      exact mul_le_mul (hK t t.2 s hsIcc) (ContinuousMap.norm_coe_le_norm f _)
        (norm_nonneg _) hK0
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hb
  exact hb.trans_eq (by ring)

/-- Continuous linear Fredholm integral operator
$(\mathcal{K} f)(t) = \int_a^b k_2(t, s) f(s)\,\mathrm{d}s$ on `C(Set.Icc a b, ℂ)`. -/
noncomputable def fredholmOpIcc (a b : ℝ) (hab : a ≤ b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))) :
    C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f ↦ ⟨fun t ↦ ∫ s in a..b, k₂ (t : ℝ) s * f (Set.projIcc a b hab s),
        continuous_fredholmRaw hab hk₂ f⟩
      map_add' := fun f g ↦ by
        ext t; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
        exact intervalIntegral.integral_add
          (((continuousOn_integrand_Icc hab hk₂ f t).mono
            (by rw [uIcc_of_le hab])).intervalIntegrable)
          (((continuousOn_integrand_Icc hab hk₂ g t).mono
            (by rw [uIcc_of_le hab])).intervalIntegrable)
      map_smul' := fun c f ↦ by
        ext t; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_left_comm (k₂ _ _) c, intervalIntegral.integral_const_mul] }
    (exists_bound_fredholmRaw hab hk₂)

/-- Pointwise definitional expansion of `fredholmOpIcc`. -/
theorem fredholmOpIcc_def (a b : ℝ) (hab : a ≤ b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (f : C(Set.Icc a b, ℂ)) (t : Set.Icc a b) :
    fredholmOpIcc a b hab k₂ hk₂ f t =
      ∫ s in a..b, k₂ (t : ℝ) s * f (Set.projIcc a b hab s) := by rfl

@[simp, grind =] theorem fredholmOpIcc_apply (a b : ℝ) (hab : a ≤ b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (f : C(Set.Icc a b, ℂ)) (t : Set.Icc a b) :
    fredholmOpIcc a b hab k₂ hk₂ f t =
      ∫ s in a..b, k₂ (t : ℝ) s * f (Set.projIcc a b hab s) := by rfl

/-- Evaluation of `fredholmOpIcc` when `f` agrees on `[a, b]` with `g : ℂ → ℂ`. -/
theorem fredholmOpIcc_apply_of_eqOn {a b : ℝ} (hab : a ≤ b) {k₂ : ℂ → ℂ → ℂ}
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    {f : C(Set.Icc a b, ℂ)} {g : ℂ → ℂ} (hfg : ∀ s : Set.Icc a b, f s = g (s : ℝ))
    (t : Set.Icc a b) :
    fredholmOpIcc a b hab k₂ hk₂ f t = ∫ s in a..b, k₂ (t : ℝ) s * g s := by
  rw [fredholmOpIcc_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hsIcc : s ∈ Set.Icc a b := by rw [← uIcc_of_le hab]; exact hs
  rw [Set.projIcc_of_mem hab hsIcc, hfg ⟨s, hsIcc⟩]

/-- Solution predicate on `C(Set.Icc a b, ℂ)` for
$u(t) - \int_a^t k_1(t, s) u(s)\,\mathrm{d}s - \int_a^b k_2(t, s) u(s)\,\mathrm{d}s = g(t)$. -/
def IsVFIESolutionIcc (a b : ℝ) (hab : a ≤ b) (k₁ k₂ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (g u : C(Set.Icc a b, ℂ)) : Prop :=
  u - volterraOpIcc a b hab k₁ hk₁ u - fredholmOpIcc a b hab k₂ hk₂ u = g

/-- Definitional expansion of `IsVFIESolutionIcc`. -/
theorem isVFIESolutionIcc_def (a b : ℝ) (hab : a ≤ b) (k₁ k₂ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (g u : C(Set.Icc a b, ℂ)) :
    IsVFIESolutionIcc a b hab k₁ k₂ hk₁ hk₂ g u =
      (u - volterraOpIcc a b hab k₁ hk₁ u - fredholmOpIcc a b hab k₂ hk₂ u = g) := by rfl

@[simp, grind =] theorem isVFIESolutionIcc_iff {a b : ℝ} {hab : a ≤ b} {k₁ k₂ : ℂ → ℂ → ℂ}
    {hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))}
    {hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))}
    {g u : C(Set.Icc a b, ℂ)} :
    IsVFIESolutionIcc a b hab k₁ k₂ hk₁ hk₂ g u ↔
      u - (volterraOpIcc a b hab k₁ hk₁ + fredholmOpIcc a b hab k₂ hk₂) u = g := by
  rw [isVFIESolutionIcc_def, add_apply, sub_sub]

/-- Pointwise integral formulation of `IsVFIESolutionIcc` over `t : Set.Icc a b`. -/
theorem isVFIESolutionIcc_iff_forall {a b : ℝ} {hab : a ≤ b} {k₁ k₂ : ℂ → ℂ → ℂ}
    {hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))}
    {hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))}
    {g u : C(Set.Icc a b, ℂ)} :
    IsVFIESolutionIcc a b hab k₁ k₂ hk₁ hk₂ g u ↔
      ∀ t : Set.Icc a b,
        u t - (∫ s in a..(t : ℝ), k₁ (t : ℝ) s * u (Set.projIcc a b hab s)) -
          (∫ s in a..b, k₂ (t : ℝ) s * u (Set.projIcc a b hab s)) = g t := by
  rw [isVFIESolutionIcc_def, ContinuousMap.ext_iff]; simp

/-! ### 4. Admissible Strip-Image Domains and Complex Segment/Volterra Integrals -/

/-- Geometric admissibility predicate for bounded open connected domains `D ⊆ ℂ` containing
`(a, b)` with left/right half-plane radial star-shapedness toward `a` and `b` and vertical
midpoint star-shapedness along `z.re = (a + b) / 2`. -/
def IsAdmissibleStripImageDomain (a b : ℝ) (D : Set ℂ) : Prop :=
  a < b ∧ IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
    (((↑) : ℝ → ℂ) '' Set.Ioo a b ⊆ D) ∧
    (∀ z ∈ closure D, z ≠ a → z.re ≤ (a + b) / 2 → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ((1 - s : ℝ) : ℂ) * a + s * z ∈ D) ∧
    (∀ z ∈ closure D, z ≠ b → (a + b) / 2 ≤ z.re → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ((1 - s : ℝ) : ℂ) * b + s * z ∈ D) ∧
    (∀ z ∈ closure D, z.re = (a + b) / 2 → ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (((a + b) / 2 : ℝ) : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I ∈ D)

/-- Definitional expansion of `IsAdmissibleStripImageDomain`. -/
theorem isAdmissibleStripImageDomain_def (a b : ℝ) (D : Set ℂ) :
    IsAdmissibleStripImageDomain a b D =
      (a < b ∧ IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
        (((↑) : ℝ → ℂ) '' Set.Ioo a b ⊆ D) ∧
        (∀ z ∈ closure D, z ≠ a → z.re ≤ (a + b) / 2 → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          ((1 - s : ℝ) : ℂ) * a + s * z ∈ D) ∧
        (∀ z ∈ closure D, z ≠ b → (a + b) / 2 ≤ z.re → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          ((1 - s : ℝ) : ℂ) * b + s * z ∈ D) ∧
        (∀ z ∈ closure D, z.re = (a + b) / 2 → ∀ t ∈ Set.Ico (0 : ℝ) 1,
          (((a + b) / 2 : ℝ) : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I ∈ D)) := by rfl

@[simp, grind =] theorem isAdmissibleStripImageDomain_iff {a b : ℝ} {D : Set ℂ} :
    IsAdmissibleStripImageDomain a b D ↔
      a < b ∧ IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
        (((↑) : ℝ → ℂ) '' Set.Ioo a b ⊆ D) ∧
        (∀ z ∈ closure D, z ≠ a → z.re ≤ (a + b) / 2 → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          ((1 - s : ℝ) : ℂ) * a + s * z ∈ D) ∧
        (∀ z ∈ closure D, z ≠ b → (a + b) / 2 ≤ z.re → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          ((1 - s : ℝ) : ℂ) * b + s * z ∈ D) ∧
        (∀ z ∈ closure D, z.re = (a + b) / 2 → ∀ t ∈ Set.Ico (0 : ℝ) 1,
          (((a + b) / 2 : ℝ) : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I ∈ D) := by rfl

namespace IsAdmissibleStripImageDomain

variable {a b : ℝ} {D : Set ℂ}

theorem lt (hD : IsAdmissibleStripImageDomain a b D) : a < b := hD.1
theorem le (hD : IsAdmissibleStripImageDomain a b D) : a ≤ b := hD.1.le
theorem isOpen (hD : IsAdmissibleStripImageDomain a b D) : IsOpen D := hD.2.1
theorem isConnected (hD : IsAdmissibleStripImageDomain a b D) : IsConnected D := hD.2.2.1
theorem nonempty (hD : IsAdmissibleStripImageDomain a b D) : D.Nonempty := hD.isConnected.nonempty
theorem isPreconnected (hD : IsAdmissibleStripImageDomain a b D) : IsPreconnected D :=
  hD.isConnected.isPreconnected
theorem isBounded (hD : IsAdmissibleStripImageDomain a b D) : Bornology.IsBounded D := hD.2.2.2.1
theorem isCompact_closure (hD : IsAdmissibleStripImageDomain a b D) : IsCompact (closure D) :=
  hD.isBounded.isCompact_closure
theorem Ioo_subset (hD : IsAdmissibleStripImageDomain a b D) :
    ((↑) : ℝ → ℂ) '' Set.Ioo a b ⊆ D := hD.2.2.2.2.1
theorem mem_of_mem_Ioo (hD : IsAdmissibleStripImageDomain a b D) {t : ℝ}
    (ht : t ∈ Set.Ioo a b) : (t : ℂ) ∈ D := hD.Ioo_subset ⟨t, ht, rfl⟩
theorem midpoint_mem (hD : IsAdmissibleStripImageDomain a b D) : (((a + b) / 2 : ℝ) : ℂ) ∈ D :=
  hD.mem_of_mem_Ioo ⟨by linarith [hD.lt], by linarith [hD.lt]⟩

theorem segment_left_closure (hD : IsAdmissibleStripImageDomain a b D) {z : ℂ}
    (hz : z ∈ closure D) (hne : z ≠ a) (hre : z.re ≤ (a + b) / 2) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : ((1 - s : ℝ) : ℂ) * a + s * z ∈ D :=
  hD.2.2.2.2.2.1 z hz hne hre s hs

theorem segment_right_closure (hD : IsAdmissibleStripImageDomain a b D) {z : ℂ}
    (hz : z ∈ closure D) (hne : z ≠ b) (hre : (a + b) / 2 ≤ z.re) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : ((1 - s : ℝ) : ℂ) * b + s * z ∈ D :=
  hD.2.2.2.2.2.2.1 z hz hne hre s hs

theorem vertical_midpoint_closure (hD : IsAdmissibleStripImageDomain a b D) {z : ℂ}
    (hz : z ∈ closure D) (hre : z.re = (a + b) / 2) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (((a + b) / 2 : ℝ) : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I ∈ D :=
  hD.2.2.2.2.2.2.2 z hz hre t ht

/-- Half-open segment `(0, 1]` from `a` to any `z ∈ D` with `z.re ≤ (a + b) / 2` stays in `D`. -/
theorem segment_left (hD : IsAdmissibleStripImageDomain a b D) {z : ℂ} (hz : z ∈ D)
    (hre : z.re ≤ (a + b) / 2) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * a + s * z ∈ D := by
  rcases eq_or_lt_of_le hs.2 with rfl | hslt
  · simpa using hz
  · by_cases hza : z = a
    · subst hza; convert hz using 1; push_cast; ring
    · exact hD.segment_left_closure (subset_closure hz) hza hre ⟨hs.1, hslt⟩

/-- Half-open segment `(0, 1]` from `b` to any `z ∈ D` with `(a + b) / 2 ≤ z.re` stays in `D`. -/
theorem segment_right (hD : IsAdmissibleStripImageDomain a b D) {z : ℂ} (hz : z ∈ D)
    (hre : (a + b) / 2 ≤ z.re) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * b + s * z ∈ D := by
  rcases eq_or_lt_of_le hs.2 with rfl | hslt
  · simpa using hz
  · by_cases hzb : z = b
    · subst hzb; convert hz using 1; push_cast; ring
    · exact hD.segment_right_closure (subset_closure hz) hzb hre ⟨hs.1, hslt⟩

/-- Vertical segment `[0, 1]` from `(a + b) / 2` to any `z ∈ D` with `z.re = (a + b) / 2` stays
in `D`. -/
theorem vertical_midpoint (hD : IsAdmissibleStripImageDomain a b D) {z : ℂ} (hz : z ∈ D)
    (hre : z.re = (a + b) / 2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (((a + b) / 2 : ℝ) : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I ∈ D := by
  rcases eq_or_lt_of_le ht.2 with rfl | htlt
  · convert hz using 1; rw [one_mul, ← hre]; exact Complex.re_add_im z
  · exact hD.vertical_midpoint_closure (subset_closure hz) hre ⟨ht.1, htlt⟩

/-- The closed real interval `[a, b]` lies in `closure D`. -/
theorem Icc_subset_closure (hD : IsAdmissibleStripImageDomain a b D) :
    ((↑) : ℝ → ℂ) '' Set.Icc a b ⊆ closure D := by
  calc ((↑) : ℝ → ℂ) '' Set.Icc a b
      = ((↑) : ℝ → ℂ) '' closure (Set.Ioo a b) := by rw [closure_Ioo hD.lt.ne]
    _ ⊆ closure (((↑) : ℝ → ℂ) '' Set.Ioo a b) :=
        image_closure_subset_closure_image Complex.continuous_ofReal
    _ ⊆ closure D := closure_mono hD.Ioo_subset

theorem mem_closure_of_mem_Icc (hD : IsAdmissibleStripImageDomain a b D) {t : ℝ}
    (ht : t ∈ Set.Icc a b) : (t : ℂ) ∈ closure D := hD.Icc_subset_closure ⟨t, ht, rfl⟩

theorem left_mem_closure (hD : IsAdmissibleStripImageDomain a b D) : (a : ℂ) ∈ closure D :=
  hD.mem_closure_of_mem_Icc (left_mem_Icc.mpr hD.le)

theorem right_mem_closure (hD : IsAdmissibleStripImageDomain a b D) : (b : ℂ) ∈ closure D :=
  hD.mem_closure_of_mem_Icc (right_mem_Icc.mpr hD.le)

/-- Full closed segment `[0, 1]` from `a` to `z ∈ closure D` (`z.re ≤ (a + b) / 2`) stays in
`closure D`. -/
theorem segment_left_mem_closure (hD : IsAdmissibleStripImageDomain a b D) {z : ℂ}
    (hz : z ∈ closure D) (hre : z.re ≤ (a + b) / 2) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * a + s * z ∈ closure D := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simpa using hD.left_mem_closure
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · simpa using hz
    · by_cases hza : z = a
      · subst hza; convert hD.left_mem_closure using 1; push_cast; ring
      · exact subset_closure (hD.segment_left_closure hz hza hre ⟨hs0, hs1⟩)

/-- Full closed segment `[0, 1]` from `b` to `z ∈ closure D` (`(a + b) / 2 ≤ z.re`) stays in
`closure D`. -/
theorem segment_right_mem_closure (hD : IsAdmissibleStripImageDomain a b D) {z : ℂ}
    (hz : z ∈ closure D) (hre : (a + b) / 2 ≤ z.re) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * b + s * z ∈ closure D := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simpa using hD.right_mem_closure
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · simpa using hz
    · by_cases hzb : z = b
      · subst hzb; convert hD.right_mem_closure using 1; push_cast; ring
      · exact subset_closure (hD.segment_right_closure hz hzb hre ⟨hs0, hs1⟩)

end IsAdmissibleStripImageDomain

/-- Concrete non-vacuity witness: for `a < b`, the open disk on diameter `(a, b)` satisfies
`IsAdmissibleStripImageDomain a b`. -/
theorem isAdmissibleStripImageDomain_ball {a b : ℝ} (hab : a < b) :
    IsAdmissibleStripImageDomain a b
      (Metric.ball (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2)) := by
  set m : ℝ := (a + b) / 2
  set R : ℝ := (b - a) / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hcl : closure (Metric.ball (m : ℂ) R) = Metric.closedBall (m : ℂ) R :=
    closure_ball (m : ℂ) hR.ne'
  refine ⟨hab, Metric.isOpen_ball, (convex_ball (m : ℂ) R).isConnected
    (Metric.nonempty_ball.mpr hR), Metric.isBounded_ball, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> dsimp [m, R] <;> linarith [ht.1, ht.2]
  · intro z hz hza _ s hs
    rw [hcl, Metric.mem_closedBall, Complex.dist_eq] at hz; rw [Metric.mem_ball, Complex.dist_eq]
    have hnsq : (z.re - m) ^ 2 + z.im ^ 2 ≤ R ^ 2 := by
      have hsq : Complex.normSq (z - m) ≤ R ^ 2 :=
        Complex.normSq_eq_norm_sq _ ▸ pow_le_pow_left₀ (norm_nonneg _) hz 2
      simpa [Complex.normSq_apply, sq] using hsq
    have hx_gt : -R < z.re - m := by
      by_contra hle; push Not at hle
      have hy0 : z.im = 0 := by nlinarith [sq_nonneg z.im]
      have hx_eq : z.re - m = -R := by nlinarith [sq_nonneg z.im]
      exact hza (Complex.ext (by simp [m, R] at hx_eq ⊢; linarith) (by simp [hy0]))
    have hgoal_sq : Complex.normSq (((1 - s : ℝ) : ℂ) * a + s * z - m) < R ^ 2 := by
      have hre_p : (((1 - s : ℝ) : ℂ) * a + s * z - m).re = -(1 - s) * R + s * (z.re - m) := by
        simp [m, R]; ring
      have him_p : (((1 - s : ℝ) : ℂ) * a + s * z - m).im = s * z.im := by simp
      rw [Complex.normSq_apply, hre_p, him_p]
      have hprod : 0 < 2 * s * (1 - s) * R :=
        mul_pos (mul_pos (mul_pos zero_lt_two hs.1) (sub_pos.mpr hs.2)) hR
      have hmul := mul_lt_mul_of_pos_left hx_gt hprod
      have hnsq_s : s ^ 2 * ((z.re - m) ^ 2 + z.im ^ 2) ≤ s ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left hnsq (sq_nonneg s)
      linarith
    rw [Complex.normSq_eq_norm_sq] at hgoal_sq
    nlinarith [norm_nonneg (((1 - s : ℝ) : ℂ) * a + s * z - m)]
  · intro z hz hzb _ s hs
    rw [hcl, Metric.mem_closedBall, Complex.dist_eq] at hz; rw [Metric.mem_ball, Complex.dist_eq]
    have hnsq : (z.re - m) ^ 2 + z.im ^ 2 ≤ R ^ 2 := by
      have hsq : Complex.normSq (z - m) ≤ R ^ 2 :=
        Complex.normSq_eq_norm_sq _ ▸ pow_le_pow_left₀ (norm_nonneg _) hz 2
      simpa [Complex.normSq_apply, sq] using hsq
    have hx_lt : z.re - m < R := by
      by_contra hge; push Not at hge
      have hy0 : z.im = 0 := by nlinarith [sq_nonneg z.im]
      have hx_eq : z.re - m = R := by nlinarith [sq_nonneg z.im]
      exact hzb (Complex.ext (by simp [m, R] at hx_eq ⊢; linarith) (by simp [hy0]))
    have hgoal_sq : Complex.normSq (((1 - s : ℝ) : ℂ) * b + s * z - m) < R ^ 2 := by
      have hre_p : (((1 - s : ℝ) : ℂ) * b + s * z - m).re = (1 - s) * R + s * (z.re - m) := by
        simp [m, R]; ring
      have him_p : (((1 - s : ℝ) : ℂ) * b + s * z - m).im = s * z.im := by simp
      rw [Complex.normSq_apply, hre_p, him_p]
      have hprod : 0 < 2 * s * (1 - s) * R :=
        mul_pos (mul_pos (mul_pos zero_lt_two hs.1) (sub_pos.mpr hs.2)) hR
      have hmul := mul_lt_mul_of_pos_left hx_lt hprod
      have hnsq_s : s ^ 2 * ((z.re - m) ^ 2 + z.im ^ 2) ≤ s ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left hnsq (sq_nonneg s)
      linarith
    rw [Complex.normSq_eq_norm_sq] at hgoal_sq
    nlinarith [norm_nonneg (((1 - s : ℝ) : ℂ) * b + s * z - m)]
  · intro z hz _ t ht
    rw [hcl, Metric.mem_closedBall, Complex.dist_eq] at hz; rw [Metric.mem_ball, Complex.dist_eq]
    have him_le : |z.im| ≤ R := by
      have h := Complex.abs_im_le_norm (z - (m : ℂ))
      simpa using h.trans hz
    have hsub : ((m : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I) - (m : ℂ) =
        ((t * z.im : ℝ) : ℂ) * Complex.I := by ring
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left him_le ht.1).trans_lt
      (by simpa using mul_lt_mul_of_pos_right ht.2 hR)

/-- Complex straight-segment line integral $\int_{[z_1, z_2]} g(w)\,\mathrm{d}w$ on `[0, 1]`. -/
noncomputable def segIntegral (z₁ z₂ : ℂ) (g : ℂ → ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, g (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂) * (z₂ - z₁)

/-- Definitional expansion of `segIntegral`. -/
theorem segIntegral_def (z₁ z₂ : ℂ) (g : ℂ → ℂ) :
    segIntegral z₁ z₂ g =
      ∫ s in (0 : ℝ)..1, g (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂) * (z₂ - z₁) := by rfl

@[simp, grind =] theorem segIntegral_self (z : ℂ) (g : ℂ → ℂ) : segIntegral z z g = 0 := by
  simp [segIntegral_def]

@[simp, grind =] theorem segIntegral_zero (z₁ z₂ : ℂ) : segIntegral z₁ z₂ (fun _ ↦ 0) = 0 := by
  simp [segIntegral_def]

/-- Scalar linearity of `segIntegral` in the integrand. -/
theorem segIntegral_const_mul (z₁ z₂ c : ℂ) (g : ℂ → ℂ) :
    segIntegral z₁ z₂ (fun w ↦ c * g w) = c * segIntegral z₁ z₂ g := by
  simp only [segIntegral_def, mul_assoc, intervalIntegral.integral_const_mul]

/-- Additivity of `segIntegral` for continuous integrands along `[z₁, z₂]`. -/
theorem segIntegral_add {z₁ z₂ : ℂ} {g₁ g₂ : ℂ → ℂ}
    (hg₁ : ContinuousOn (fun s : ℝ ↦ g₁ (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂)) (Set.Icc 0 1))
    (hg₂ : ContinuousOn (fun s : ℝ ↦ g₂ (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂)) (Set.Icc 0 1)) :
    segIntegral z₁ z₂ (fun w ↦ g₁ w + g₂ w) = segIntegral z₁ z₂ g₁ + segIntegral z₁ z₂ g₂ := by
  have hi₁ : IntervalIntegrable
      (fun s : ℝ ↦ g₁ (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂) * (z₂ - z₁))
      MeasureTheory.volume 0 1 :=
    ((hg₁.mul continuousOn_const).mono
      (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])).intervalIntegrable
  have hi₂ : IntervalIntegrable
      (fun s : ℝ ↦ g₂ (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂) * (z₂ - z₁))
      MeasureTheory.volume 0 1 :=
    ((hg₂.mul continuousOn_const).mono
      (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])).intervalIntegrable
  simp only [segIntegral_def, add_mul]
  exact intervalIntegral.integral_add hi₁ hi₂

/-- Subtraction linearity of `segIntegral` for continuous integrands along `[z₁, z₂]`. -/
theorem segIntegral_sub {z₁ z₂ : ℂ} {g₁ g₂ : ℂ → ℂ}
    (hg₁ : ContinuousOn (fun s : ℝ ↦ g₁ (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂)) (Set.Icc 0 1))
    (hg₂ : ContinuousOn (fun s : ℝ ↦ g₂ (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂)) (Set.Icc 0 1)) :
    segIntegral z₁ z₂ (fun w ↦ g₁ w - g₂ w) = segIntegral z₁ z₂ g₁ - segIntegral z₁ z₂ g₂ := by
  have hi₁ : IntervalIntegrable
      (fun s : ℝ ↦ g₁ (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂) * (z₂ - z₁))
      MeasureTheory.volume 0 1 :=
    ((hg₁.mul continuousOn_const).mono
      (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])).intervalIntegrable
  have hi₂ : IntervalIntegrable
      (fun s : ℝ ↦ g₂ (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂) * (z₂ - z₁))
      MeasureTheory.volume 0 1 :=
    ((hg₂.mul continuousOn_const).mono
      (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])).intervalIntegrable
  simp only [segIntegral_def, sub_mul]
  exact intervalIntegral.integral_sub hi₁ hi₂

/-- Norm bound `‖segIntegral z₁ z₂ g‖ ≤ M * ‖z₂ - z₁‖` when `‖g‖ ≤ M` along `[z₁, z₂]`. -/
theorem norm_segIntegral_le {z₁ z₂ : ℂ} {g : ℂ → ℂ} {M : ℝ}
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂)‖ ≤ M) :
    ‖segIntegral z₁ z₂ g‖ ≤ M * ‖z₂ - z₁‖ := by
  rw [segIntegral_def]
  have hb : ‖∫ s in (0 : ℝ)..1, g (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂) * (z₂ - z₁)‖ ≤
      (M * ‖z₂ - z₁‖) * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact uIoc_subset_uIcc hs
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg s hsIcc) (norm_nonneg _)
  simpa using hb

/-- Between real endpoints `x₁, x₂ : ℝ`, `segIntegral` agrees with `∫ t in x₁..x₂, g t`. -/
theorem segIntegral_ofReal_eq_intervalIntegral (x₁ x₂ : ℝ) (g : ℂ → ℂ) :
    segIntegral (x₁ : ℂ) (x₂ : ℂ) g = ∫ t in x₁..x₂, g (t : ℂ) := by
  rw [segIntegral_def]
  have hfun : (fun s : ℝ ↦ g (((1 - s : ℝ) : ℂ) * x₁ + (s : ℂ) * x₂) * ((x₂ : ℂ) - x₁)) =
      fun s : ℝ ↦ ((x₂ - x₁ : ℝ) : ℂ) * g (((x₂ - x₁) * s + x₁ : ℝ) : ℂ) := by
    ext s
    have harg : ((1 - s : ℝ) : ℂ) * (x₁ : ℂ) + (s : ℂ) * (x₂ : ℂ) =
        (((x₂ - x₁) * s + x₁ : ℝ) : ℂ) := by push_cast; ring
    rw [harg]; push_cast; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hsmul := intervalIntegral.smul_integral_comp_mul_add
    (f := fun t : ℝ ↦ g (t : ℂ)) (a := (0 : ℝ)) (b := 1) (x₂ - x₁) x₁
  rw [Complex.real_smul] at hsmul
  simpa [mul_zero, zero_add, mul_one, sub_add_cancel] using hsmul

/-- Midpoint-split complex Volterra integral from `a` to `z`: integrates along `[a, z]` when
`z.re ≤ (a + b) / 2` and along `[a, b]` followed by `[b, z]` when `(a + b) / 2 < z.re`. -/
noncomputable def complexVolterraIntegral (a b : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z.re ≤ (a + b) / 2 then segIntegral a z g else segIntegral a b g + segIntegral b z g

/-- Definitional expansion of `complexVolterraIntegral`. -/
theorem complexVolterraIntegral_def (a b : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    complexVolterraIntegral a b g z =
      if z.re ≤ (a + b) / 2 then segIntegral a z g
      else segIntegral a b g + segIntegral b z g := by rfl

/-- Left half-plane evaluation of `complexVolterraIntegral` when `z.re ≤ (a + b) / 2`. -/
theorem complexVolterraIntegral_of_re_le {a b : ℝ} (g : ℂ → ℂ) {z : ℂ}
    (hz : z.re ≤ (a + b) / 2) : complexVolterraIntegral a b g z = segIntegral a z g := by
  rw [complexVolterraIntegral_def]; simp [hz]

/-- Strict right half-plane evaluation of `complexVolterraIntegral` when `(a + b) / 2 < z.re`. -/
theorem complexVolterraIntegral_of_re_gt {a b : ℝ} (g : ℂ → ℂ) {z : ℂ}
    (hz : (a + b) / 2 < z.re) :
    complexVolterraIntegral a b g z = segIntegral a b g + segIntegral b z g := by
  rw [complexVolterraIntegral_def]; simp [not_le.mpr hz]

@[simp, grind =] theorem complexVolterraIntegral_zero (a b : ℝ) (z : ℂ) :
    complexVolterraIntegral a b (fun _ ↦ 0) z = 0 := by
  simp [complexVolterraIntegral_def]

/-- Scalar linearity of `complexVolterraIntegral` in the integrand. -/
theorem complexVolterraIntegral_const_mul (a b : ℝ) (c : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    complexVolterraIntegral a b (fun w ↦ c * g w) z = c * complexVolterraIntegral a b g z := by
  by_cases hz : z.re ≤ (a + b) / 2
  · simp [complexVolterraIntegral_of_re_le, hz, segIntegral_const_mul]
  · rw [not_le] at hz
    simp [complexVolterraIntegral_of_re_gt, hz, segIntegral_const_mul, mul_add]

@[simp, grind =] theorem complexVolterraIntegral_left {a b : ℝ} (hab : a ≤ b) (g : ℂ → ℂ) :
    complexVolterraIntegral a b g a = 0 := by
  have ha : (a : ℂ).re ≤ (a + b) / 2 := by simp; linarith
  rw [complexVolterraIntegral_of_re_le g ha, segIntegral_self]

/-- At the right endpoint `b` (`a < b`), `complexVolterraIntegral a b g b = segIntegral a b g`. -/
theorem complexVolterraIntegral_right {a b : ℝ} (hab : a < b) (g : ℂ → ℂ) :
    complexVolterraIntegral a b g b = segIntegral a b g := by
  have hb : (a + b) / 2 < (b : ℂ).re := by simp; linarith
  rw [complexVolterraIntegral_of_re_gt g hb, segIntegral_self, add_zero]

end Papers.arxiv_2503_11569
