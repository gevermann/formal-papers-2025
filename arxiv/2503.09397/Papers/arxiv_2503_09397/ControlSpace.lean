module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09397.BoundaryTriple
public import Papers.arxiv_2503_09397.SobolevIsomorphism
public import Papers.arxiv_2503_09397.TelegraphSpatialDeriv

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Zero Extension, Smooth Control Density, and Locally Summable $L^2$ Control Operator

Finite-horizon $L^2$ control-space infrastructure and extension of the control operator
$W_{\mathrm{v}}^T$ to arbitrary locally summable potentials $q \in L_{1,\mathrm{loc}}([0,\infty);
\mathbb{M}^n_{\mathbb{C}})$ (`arXiv:2503.09397`, Sections 1–2 and Section 4 Corollary 1):

* Isometric zero-extension `zeroExtIntervalL2 : IntervalL2 n T →ₗᵢ[ℂ] HalfLineL2 n`, closed cutoff
  subspace `halfLineCutoffSubmodule n T`, and isometric equivalence `zeroExtIntervalL2Equiv`.
* Smooth finite-horizon control submodules `smoothControlsSubmodule`
  ($\dot{\mathcal{F}}^T_{\mathrm{v}}$) and `smoothOuterControlsSubmodule` ($\dot{\mathcal{F}}^T$),
  with Hilbert-space density (`dense_smoothControlsSubmodule`,
  `dense_smoothOuterControlsSubmodule`).
* Locally summable Volterra kernel `kernelASqLoc`, operators `AL2Loc`, `oneAddAL2LocCLE`, and
  `WT_vL2CLE_loc` requiring only `IsLocallySummablePotential q` (without `IsL2PotentialOn T q`),
  compatibility with `WT_vL2CLE` (`WT_vL2CLE_loc_eq_WT_vL2CLE`), and the direct bridge
  `zeroExtIntervalL2_WT_vL2CLE_loc_eq_uBeta` to `uBeta q fv · T`.

## Main declarations

* `Papers.arxiv_2503_09397.zeroExtIntervalL2`,
  `Papers.arxiv_2503_09397.halfLineCutoffSubmodule`,
  `Papers.arxiv_2503_09397.isClosed_halfLineCutoffSubmodule`,
  `Papers.arxiv_2503_09397.mem_halfLineCutoffSubmodule_iff`,
  `Papers.arxiv_2503_09397.zeroExtIntervalL2Equiv`.
* `Papers.arxiv_2503_09397.smoothControlsSubmodule`,
  `Papers.arxiv_2503_09397.mem_smoothControlsSubmodule_of_isSmoothControlOn`,
  `Papers.arxiv_2503_09397.smoothControlOn_of_mem_smoothControlsSubmodule`,
  `Papers.arxiv_2503_09397.dense_smoothControlsSubmodule`,
  `Papers.arxiv_2503_09397.IsSmoothOuterControlOn`,
  `Papers.arxiv_2503_09397.smoothOuterControlsSubmodule`,
  `Papers.arxiv_2503_09397.mem_smoothOuterControlsSubmodule_iff`,
  `Papers.arxiv_2503_09397.dense_smoothOuterControlsSubmodule`.
* `Papers.arxiv_2503_09397.kernelASqLoc`, `Papers.arxiv_2503_09397.continuousOn_kernelASqLoc`,
  `Papers.arxiv_2503_09397.AL2Loc`, `Papers.arxiv_2503_09397.oneAddAL2LocCLE`,
  `Papers.arxiv_2503_09397.WT_vL2CLE_loc`, `Papers.arxiv_2503_09397.coeFn_WT_vL2CLE_loc`,
  `Papers.arxiv_2503_09397.WT_vL2CLE_loc_eq_WT_vL2CLE`,
  `Papers.arxiv_2503_09397.zeroExtIntervalL2_WT_vL2CLE_loc_eq_uBeta`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`): Sections 1–2
  (`\label{section 2}`, lines 120–217) and Section 4 Corollary 1 (lines 677–682).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Topology

/-! ### 1. Zero-Extension Isometry and Cutoff Subspace -/

private lemma restrict_Ioi_restrict_Ioo (T : ℝ) :
    (volume.restrict (Ioi (0 : ℝ))).restrict (Ioo (0 : ℝ) T) =
      volume.restrict (Ioo (0 : ℝ) T) := by
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]

theorem memLp_indicator_Ioo_iff {n : ℕ} (T : ℝ) (f : ℝ → Vec n) :
    MemLp ((Ioo (0 : ℝ) T).indicator f) 2 (volume.restrict (Ioi (0 : ℝ))) ↔
      MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet, restrict_Ioi_restrict_Ioo]

private lemma indicator_Ioo_ae_eq_of_ae_eq {E : Type*} [Zero E] (T : ℝ) {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] g) :
    (Ioo (0 : ℝ) T).indicator f =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (Ioo (0 : ℝ) T).indicator g := by
  have h' : f =ᵐ[(volume.restrict (Ioi (0 : ℝ))).restrict (Ioo (0 : ℝ) T)] g := by
    rwa [restrict_Ioi_restrict_Ioo]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h'] with x hx
  by_cases hmem : x ∈ Ioo (0 : ℝ) T
  · simp [hmem, hx hmem]
  · simp [hmem]

private def zeroExtIntervalL2Fun {n : ℕ} (T : ℝ) (f : IntervalL2 n T) : HalfLineL2 n :=
  ((memLp_indicator_Ioo_iff T f).mpr (Lp.memLp f)).toLp ((Ioo (0 : ℝ) T).indicator f)

/-- Isometric zero-extension operator $L^2((0, T); \mathbb{C}^n) \hookrightarrow
L^2((0, \infty); \mathbb{C}^n)$, extending each function by zero on $(T, \infty)$. -/
def zeroExtIntervalL2 {n : ℕ} (T : ℝ) : IntervalL2 n T →ₗᵢ[ℂ] HalfLineL2 n where
  toFun := zeroExtIntervalL2Fun T
  map_add' f g := by
    apply Lp.ext
    have hf := ((memLp_indicator_Ioo_iff T f).mpr (Lp.memLp f)).coeFn_toLp
    have hg := ((memLp_indicator_Ioo_iff T g).mpr (Lp.memLp g)).coeFn_toLp
    have hfg := ((memLp_indicator_Ioo_iff T (f + g : IntervalL2 n T)).mpr
      (Lp.memLp (f + g))).coeFn_toLp
    have hadd := Lp.coeFn_add (zeroExtIntervalL2Fun T f) (zeroExtIntervalL2Fun T g)
    have hind := indicator_Ioo_ae_eq_of_ae_eq T (Lp.coeFn_add f g)
    filter_upwards [hf, hg, hfg, hadd, hind] with x hxf hxg hxfg hxadd hxind
    change (((memLp_indicator_Ioo_iff T (f + g : IntervalL2 n T)).mpr (Lp.memLp (f + g))).toLp
      ((Ioo (0 : ℝ) T).indicator (f + g : IntervalL2 n T)) : ℝ → Vec n) x =
      ((zeroExtIntervalL2Fun T f + zeroExtIntervalL2Fun T g : HalfLineL2 n) : ℝ → Vec n) x
    rw [hxfg, hxind, hxadd, Pi.add_apply]
    change (Ioo (0 : ℝ) T).indicator (f + g : ℝ → Vec n) x =
      (zeroExtIntervalL2Fun T f : ℝ → Vec n) x + (zeroExtIntervalL2Fun T g : ℝ → Vec n) x
    change _ = (((memLp_indicator_Ioo_iff T f).mpr (Lp.memLp f)).toLp
      ((Ioo (0 : ℝ) T).indicator f) : ℝ → Vec n) x +
      (((memLp_indicator_Ioo_iff T g).mpr (Lp.memLp g)).toLp
        ((Ioo (0 : ℝ) T).indicator g) : ℝ → Vec n) x
    rw [hxf, hxg]
    by_cases hmem : x ∈ Ioo (0 : ℝ) T <;> simp [hmem]
  map_smul' c f := by
    apply Lp.ext
    have hf := ((memLp_indicator_Ioo_iff T f).mpr (Lp.memLp f)).coeFn_toLp
    have hcf := ((memLp_indicator_Ioo_iff T (c • f : IntervalL2 n T)).mpr
      (Lp.memLp (c • f))).coeFn_toLp
    have hsm := Lp.coeFn_smul c (zeroExtIntervalL2Fun T f)
    have hind := indicator_Ioo_ae_eq_of_ae_eq T (Lp.coeFn_smul c f)
    filter_upwards [hf, hcf, hsm, hind] with x hxf hxcf hxsm hxind
    change (((memLp_indicator_Ioo_iff T (c • f : IntervalL2 n T)).mpr
      (Lp.memLp (c • f))).toLp
      ((Ioo (0 : ℝ) T).indicator (c • f : IntervalL2 n T)) : ℝ → Vec n) x =
      ((c • zeroExtIntervalL2Fun T f : HalfLineL2 n) : ℝ → Vec n) x
    rw [hxcf, hxind, hxsm, Pi.smul_apply]
    change (Ioo (0 : ℝ) T).indicator (c • (f : ℝ → Vec n)) x =
      c • (((memLp_indicator_Ioo_iff T f).mpr (Lp.memLp f)).toLp
        ((Ioo (0 : ℝ) T).indicator f) : ℝ → Vec n) x
    rw [hxf]
    by_cases hmem : x ∈ Ioo (0 : ℝ) T <;> simp [hmem]
  norm_map' f := by
    change ‖((memLp_indicator_Ioo_iff T f).mpr (Lp.memLp f)).toLp
      ((Ioo (0 : ℝ) T).indicator f)‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      restrict_Ioi_restrict_Ioo, ← Lp.norm_def]

theorem zeroExtIntervalL2_def {n : ℕ} (T : ℝ) (f : IntervalL2 n T) :
    zeroExtIntervalL2 T f =
      ((memLp_indicator_Ioo_iff T f).mpr (Lp.memLp f)).toLp ((Ioo (0 : ℝ) T).indicator f) := by
  rfl

theorem coeFn_zeroExtIntervalL2_eq_indicator {n : ℕ} (T : ℝ) (f : IntervalL2 n T) :
    (zeroExtIntervalL2 T f : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (Ioo (0 : ℝ) T).indicator (f : ℝ → Vec n) := by
  rw [zeroExtIntervalL2_def]
  exact ((memLp_indicator_Ioo_iff T f).mpr (Lp.memLp f)).coeFn_toLp

theorem coeFn_zeroExtIntervalL2_eq_ite {n : ℕ} (T : ℝ) (f : IntervalL2 n T) :
    (zeroExtIntervalL2 T f : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x ↦ if x ∈ Ioo (0 : ℝ) T then (f : ℝ → Vec n) x else 0 :=
  (coeFn_zeroExtIntervalL2_eq_indicator T f).mono fun x hx ↦
    hx.trans (Set.indicator_apply _ _ x)

theorem coeFn_zeroExtIntervalL2_Ioo {n : ℕ} (T : ℝ) (f : IntervalL2 n T) :
    (zeroExtIntervalL2 T f : ℝ → Vec n) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      (f : ℝ → Vec n) := by
  have hsub : (zeroExtIntervalL2 T f : ℝ → Vec n) =ᵐ[
      (volume.restrict (Ioi (0 : ℝ))).restrict (Ioo (0 : ℝ) T)]
      (Ioo (0 : ℝ) T).indicator (f : ℝ → Vec n) :=
    ae_restrict_of_ae (coeFn_zeroExtIntervalL2_eq_indicator T f)
  rw [restrict_Ioi_restrict_Ioo] at hsub
  filter_upwards [hsub, ae_restrict_mem measurableSet_Ioo] with x hx hmem
  rwa [Set.indicator_of_mem hmem] at hx

theorem coeFn_zeroExtIntervalL2_Ioi_T {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (f : IntervalL2 n T) :
    (zeroExtIntervalL2 T f : ℝ → Vec n) =ᵐ[volume.restrict (Ioi T)] 0 := by
  have hsub : Ioi T ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hT.trans_lt hx
  have hae := ae_restrict_of_ae_restrict_of_subset hsub (coeFn_zeroExtIntervalL2_eq_indicator T f)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with x hx hmem
  have hnot : x ∉ Ioo (0 : ℝ) T := fun h ↦ not_lt.mpr h.2.le hmem
  rwa [Set.indicator_of_notMem hnot] at hx

theorem zeroExtIntervalL2_toLp {n : ℕ} (T : ℝ) {f : ℝ → Vec n}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    zeroExtIntervalL2 T (hf.toLp f) =
      ((memLp_indicator_Ioo_iff T f).mpr hf).toLp ((Ioo (0 : ℝ) T).indicator f) := by
  apply Lp.ext
  have h1 := coeFn_zeroExtIntervalL2_eq_indicator T (hf.toLp f)
  have h2 := ((memLp_indicator_Ioo_iff T f).mpr hf).coeFn_toLp
  have h3 := indicator_Ioo_ae_eq_of_ae_eq T hf.coeFn_toLp
  exact h1.trans (h3.trans h2.symm)

/-- Closed subspace of `HalfLineL2 n` consisting of functions supported in $[0, T]$ (vanishing
a.e. on $(T, \infty)$). -/
def halfLineCutoffSubmodule (n : ℕ) (T : ℝ) : Submodule ℂ (HalfLineL2 n) :=
  LinearMap.range (zeroExtIntervalL2 T).toLinearMap

theorem halfLineCutoffSubmodule_def (n : ℕ) (T : ℝ) :
    halfLineCutoffSubmodule n T = LinearMap.range (zeroExtIntervalL2 T).toLinearMap := by
  rfl

/-- The cutoff subspace `halfLineCutoffSubmodule n T` is closed in `HalfLineL2 n`. -/
theorem isClosed_halfLineCutoffSubmodule (n : ℕ) (T : ℝ) :
    IsClosed (halfLineCutoffSubmodule n T : Set (HalfLineL2 n)) := by
  rw [halfLineCutoffSubmodule_def]
  change IsClosed (Set.range (zeroExtIntervalL2 T))
  exact (zeroExtIntervalL2 T).isometry.isClosedEmbedding.isClosed_range

instance instCompleteSpaceHalfLineCutoffSubmodule (n : ℕ) (T : ℝ) :
    CompleteSpace (halfLineCutoffSubmodule n T) :=
  (isClosed_halfLineCutoffSubmodule n T).completeSpace_coe

@[simp]
theorem zeroExtIntervalL2_mem_halfLineCutoffSubmodule {n : ℕ} (T : ℝ) (f : IntervalL2 n T) :
    zeroExtIntervalL2 T f ∈ halfLineCutoffSubmodule n T := by
  rw [halfLineCutoffSubmodule_def]
  exact ⟨f, rfl⟩

/-- Membership characterization of `halfLineCutoffSubmodule n T` for $T \ge 0$: a half-line
$L^2$ function lies in `halfLineCutoffSubmodule n T` iff it vanishes a.e. on $(T, \infty)$. -/
theorem mem_halfLineCutoffSubmodule_iff {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : HalfLineL2 n) :
    u ∈ halfLineCutoffSubmodule n T ↔ (u : ℝ → Vec n) =ᵐ[volume.restrict (Ioi T)] 0 := by
  rw [halfLineCutoffSubmodule_def]
  constructor
  · rintro ⟨f, rfl⟩
    exact coeFn_zeroExtIntervalL2_Ioi_T hT f
  · intro hu_zero
    have hf_mem : MemLp (u : ℝ → Vec n) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
      (Lp.memLp u).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    refine ⟨hf_mem.toLp u, Lp.ext ?_⟩
    have h1 := coeFn_zeroExtIntervalL2_eq_indicator T (hf_mem.toLp u)
    have h2 := indicator_Ioo_ae_eq_of_ae_eq T hf_mem.coeFn_toLp
    have hneT : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ≠ T :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hsub : Ioi T ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hT.trans_lt hx
    have hu_zero' : (u : ℝ → Vec n) =ᵐ[(volume.restrict (Ioi (0 : ℝ))).restrict (Ioi T)] 0 := by
      rwa [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr hsub]
    have hu_IoiT : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ∈ Ioi T → (u : ℝ → Vec n) x = 0 :=
      (ae_restrict_iff' measurableSet_Ioi).mp hu_zero'
    filter_upwards [h1, h2, hneT, hu_IoiT, ae_restrict_mem measurableSet_Ioi] with
      x hx1 hx2 hxne hxzero hxpos
    change (zeroExtIntervalL2 T (hf_mem.toLp u) : ℝ → Vec n) x = (u : ℝ → Vec n) x
    rw [hx1, hx2]
    rcases lt_trichotomy x T with hlt | rfl | hgt
    · exact Set.indicator_of_mem (⟨hxpos, hlt⟩ : x ∈ Ioo (0 : ℝ) T) _
    · exact False.elim (hxne rfl)
    · rw [Set.indicator_of_notMem (fun h : x ∈ Ioo (0 : ℝ) T ↦ not_lt.mpr h.2.le hgt),
        hxzero hgt]

/-- Linear isometric equivalence between `IntervalL2 n T` and `halfLineCutoffSubmodule n T`. -/
def zeroExtIntervalL2Equiv {n : ℕ} (T : ℝ) :
    IntervalL2 n T ≃ₗᵢ[ℂ] halfLineCutoffSubmodule n T :=
  (zeroExtIntervalL2 T).equivRange.trans
    (LinearIsometryEquiv.ofEq _ _ (halfLineCutoffSubmodule_def n T).symm)

theorem zeroExtIntervalL2Equiv_def {n : ℕ} (T : ℝ) :
    zeroExtIntervalL2Equiv T =
      (zeroExtIntervalL2 T).equivRange.trans
        (LinearIsometryEquiv.ofEq _ _ (halfLineCutoffSubmodule_def n T).symm) := by
  rfl

@[simp, grind =]
theorem coe_zeroExtIntervalL2Equiv_apply {n : ℕ} (T : ℝ) (f : IntervalL2 n T) :
    ((zeroExtIntervalL2Equiv T f : halfLineCutoffSubmodule n T) : HalfLineL2 n) =
      zeroExtIntervalL2 T f := by
  rw [zeroExtIntervalL2Equiv_def]
  rfl

@[simp, grind =]
theorem zeroExtIntervalL2_zeroExtIntervalL2Equiv_symm {n : ℕ} (T : ℝ)
    (u : halfLineCutoffSubmodule n T) :
    zeroExtIntervalL2 T ((zeroExtIntervalL2Equiv T).symm u) = (u : HalfLineL2 n) := by
  rw [← coe_zeroExtIntervalL2Equiv_apply, (zeroExtIntervalL2Equiv T).apply_symm_apply u]

/-! ### 2. Smooth Control Subspaces and Density in $\mathcal{F}^T_{\mathrm{v}}$ and
$\mathcal{F}^T$ -/

/-- Subspace of `IntervalL2 n T` represented a.e. on `(0, T)` by smooth controls
`IsSmoothControlOn T fv` ($\dot{\mathcal{F}}^T_{\mathrm{v}}$). -/
def smoothControlsSubmodule (n : ℕ) (T : ℝ) : Submodule ℂ (IntervalL2 n T) where
  carrier := {g : IntervalL2 n T |
    ∃ fv : ℝ → Vec n, IsSmoothControlOn T fv ∧ (g : ℝ → Vec n) =ᵐ[volume.restrict (Ioo 0 T)] fv}
  zero_mem' := by
    refine ⟨0, ⟨contDiffOn_const, 1, one_pos, fun _ _ ↦ rfl⟩, ?_⟩
    exact Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioo (0 : ℝ) T))
  add_mem' := by
    rintro g₁ g₂ ⟨fv₁, ⟨hc₁, δ₁, hδ₁, hz₁⟩, hae₁⟩ ⟨fv₂, ⟨hc₂, δ₂, hδ₂, hz₂⟩, hae₂⟩
    refine ⟨fv₁ + fv₂, ⟨hc₁.add hc₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩, ?_⟩
    · simp only [Pi.add_apply, hz₁ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩,
        hz₂ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩, add_zero]
    · filter_upwards [Lp.coeFn_add g₁ g₂, hae₁, hae₂] with t hadd h1 h2
      rw [hadd, Pi.add_apply, Pi.add_apply, h1, h2]
  smul_mem' := by
    rintro c g ⟨fv, ⟨hc, δ, hδ, hz⟩, hae⟩
    let L : Vec n →L[ℝ] Vec n := (c • ContinuousLinearMap.id ℂ (Vec n)).restrictScalars ℝ
    refine ⟨c • fv, ⟨L.contDiff.comp_contDiffOn hc, δ, hδ, fun t ht ↦ ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, hz t ht, smul_zero]
    · filter_upwards [Lp.coeFn_smul c g, hae] with t hsm h1
      rw [hsm, Pi.smul_apply, Pi.smul_apply, h1]

@[simp]
theorem mem_smoothControlsSubmodule_iff {n : ℕ} {T : ℝ} (g : IntervalL2 n T) :
    g ∈ smoothControlsSubmodule n T ↔
      ∃ fv : ℝ → Vec n,
        IsSmoothControlOn T fv ∧ (g : ℝ → Vec n) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fv :=
  Iff.rfl

/-- Every smooth control `IsSmoothControlOn T fv` belongs to $L^2((0, T); \mathbb{C}^n)$. -/
theorem memLp_of_isSmoothControlOn {n : ℕ} (T : ℝ) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) :
    MemLp fv 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfv.1.continuousOn
  have hmeas : AEStronglyMeasurable fv (volume.restrict (Ioo (0 : ℝ) T)) :=
    (hfv.1.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  exact MemLp.of_bound hmeas M
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hM x (Ioo_subset_Icc_self hx))

theorem mem_smoothControlsSubmodule_of_isSmoothControlOn {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) (hmem : MemLp fv 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    hmem.toLp fv ∈ smoothControlsSubmodule n T :=
  ⟨fv, hfv, hmem.coeFn_toLp⟩

/-- Any continuous function on $[0, T]$ whose $L^2$ class lies in `smoothControlsSubmodule n T`
is itself a smooth control `IsSmoothControlOn T fv` (uniqueness of continuous representatives on
$[0, T]$ for $T > 0$). -/
theorem smoothControlOn_of_mem_smoothControlsSubmodule {n : ℕ} {T : ℝ} (hT : 0 < T)
    {g : IntervalL2 n T} (hg : g ∈ smoothControlsSubmodule n T) {fv : ℝ → Vec n}
    (hfv : ContinuousOn fv (Icc 0 T))
    (hae : (g : ℝ → Vec n) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fv) :
    IsSmoothControlOn T fv := by
  obtain ⟨fv₀, hfv₀, hae₀⟩ := (mem_smoothControlsSubmodule_iff g).mp hg
  have hae_Icc : fv =ᵐ[volume.restrict (Icc 0 T)] fv₀ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hae.symm.trans hae₀
  have heq : EqOn fv fv₀ (Icc 0 T) :=
    Measure.eqOn_Icc_of_ae_eq (μ := volume) hT.ne hae_Icc hfv hfv₀.1.continuousOn
  obtain ⟨hc₀, δ₀, hδ₀, hz₀⟩ := hfv₀
  refine ⟨hc₀.congr heq, min δ₀ T, lt_min hδ₀ hT, fun t ht ↦ ?_⟩
  rw [heq ⟨ht.1, ht.2.trans (min_le_right _ _)⟩]
  exact hz₀ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩

private def smoothWindow (a b : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) * (k + 1 : ℝ)) *
    Real.smoothTransition ((b - t) * (k + 1 : ℝ))

private lemma isSmoothControlOn_smoothWindow_smul {n : ℕ} (T a b : ℝ) (ha : 0 < a) (k : ℕ)
    (v : Vec n) :
    IsSmoothControlOn T (fun t ↦ (smoothWindow a b k t : ℂ) • v) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.smoothTransition ((t - a) * (k + 1 : ℝ))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.smoothTransition ((b - t) * (k + 1 : ℝ))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)
  have hwin : ContDiff ℝ (⊤ : ℕ∞) (smoothWindow a b k) := h1.mul h2
  have hvec : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ (smoothWindow a b k t : ℂ) • v) :=
    (Complex.ofRealCLM.contDiff.comp hwin).smul contDiff_const
  refine ⟨hvec.contDiffOn, a, ha, fun t ht ↦ ?_⟩
  have hle : (t - a) * (k + 1 : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) (by positivity)
  simp [smoothWindow, Real.smoothTransition.zero_of_nonpos hle]

private lemma norm_smoothWindow_le_one (a b : ℝ) (k : ℕ) (t : ℝ) :
    ‖(smoothWindow a b k t : ℂ)‖ ≤ 1 := by
  dsimp only [smoothWindow]
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _))]
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _)).trans
    ((one_mul _).trans_le (Real.smoothTransition.le_one _))

private lemma tendsto_smoothWindow (a b t : ℝ) (hne_a : t ≠ a) (hne_b : t ≠ b) :
    Tendsto (fun k : ℕ ↦ (smoothWindow a b k t : ℂ)) atTop
      (𝓝 ((Ioo a b).indicator (fun _ ↦ (1 : ℂ)) t)) := by
  by_cases ht : t ∈ Ioo a b
  · rw [Set.indicator_of_mem ht]
    obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt (sub_pos.mpr ht.1)
    obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (sub_pos.mpr ht.2)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max K₁ K₂, fun k hk ↦ ?_⟩)
    have h1 : 1 ≤ (t - a) * (k + 1 : ℝ) := by
      have hk1 : (K₁ : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ (le_of_max_le_left hk)
      have hpos : (0 : ℝ) < (K₁ : ℝ) + 1 := by positivity
      calc (1 : ℝ) = (1 / ((K₁ : ℝ) + 1)) * ((K₁ : ℝ) + 1) := (one_div_mul_cancel hpos.ne').symm
        _ ≤ (t - a) * (k + 1 : ℝ) := mul_le_mul hK₁.le hk1 hpos.le (sub_pos.mpr ht.1).le
    have h2 : 1 ≤ (b - t) * (k + 1 : ℝ) := by
      have hk2 : (K₂ : ℝ) + 1 ≤ k + 1 := by
        exact_mod_cast Nat.succ_le_succ (le_of_max_le_right hk)
      have hpos : (0 : ℝ) < (K₂ : ℝ) + 1 := by positivity
      calc (1 : ℝ) = (1 / ((K₂ : ℝ) + 1)) * ((K₂ : ℝ) + 1) := (one_div_mul_cancel hpos.ne').symm
        _ ≤ (b - t) * (k + 1 : ℝ) := mul_le_mul hK₂.le hk2 hpos.le (sub_pos.mpr ht.2).le
    simp [smoothWindow, Real.smoothTransition.one_of_one_le h1,
      Real.smoothTransition.one_of_one_le h2]
  · rw [Set.indicator_of_notMem ht]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
    have hor : t < a ∨ b < t := by
      rcases lt_or_gt_of_ne hne_a with h | h
      · exact Or.inl h
      · rcases lt_or_gt_of_ne hne_b with h' | h'
        · exact absurd ⟨h, h'⟩ ht
        · exact Or.inr h'
    rcases hor with ha | hb
    · have hle : (t - a) * (k + 1 : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.le) (by positivity)
      simp [smoothWindow, Real.smoothTransition.zero_of_nonpos hle]
    · have hle : (b - t) * (k + 1 : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.le) (by positivity)
      simp [smoothWindow, Real.smoothTransition.zero_of_nonpos hle]

private lemma inner_intervalIntegral_eq_zero_of_orthogonal {n : ℕ} {T : ℝ}
    {w : IntervalL2 n T} (hw : w ∈ (smoothControlsSubmodule n T)ᗮ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T) :
    ∫ t in a..b, (w : ℝ → Vec n) t = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hw_int : Integrable (w : ℝ → Vec n) μ := (Lp.memLp w).integrable one_le_two
  have hint_sub : ∀ v : Vec n, ∫ t in Ioo a b, ⟪v, (w : ℝ → Vec n) t⟫_ℂ = 0 := by
    intro v
    let φ : ℕ → ℝ → Vec n := fun k t ↦ (smoothWindow a b k t : ℂ) • v
    have hsm : ∀ k : ℕ, IsSmoothControlOn T (φ k) :=
      fun k ↦ isSmoothControlOn_smoothWindow_smul T a b ha k v
    have hmem : ∀ k : ℕ, MemLp (φ k) 2 μ := fun k ↦ memLp_of_isSmoothControlOn T (hsm k)
    let F : ℕ → ℝ → ℂ := fun k t ↦ ⟪φ k t, (w : ℝ → Vec n) t⟫_ℂ
    have hF_int_zero : ∀ k : ℕ, ∫ t in Ioo (0 : ℝ) T, F k t = 0 := fun k ↦ by
      have horth : ⟪(hmem k).toLp (φ k), w⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ _).mp hw _
          (mem_smoothControlsSubmodule_of_isSmoothControlOn (hsm k) (hmem k)))
      rw [MeasureTheory.L2.inner_def] at horth
      rw [← horth]
      refine integral_congr_ae ?_
      filter_upwards [(hmem k).coeFn_toLp] with t ht
      rw [ht]
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ := fun k ↦ by
      have hφ_cont : Continuous (φ k) :=
        ((Complex.continuous_ofReal.comp ((Real.smoothTransition.continuous.comp
          (by fun_prop)).mul (Real.smoothTransition.continuous.comp (by fun_prop)))).smul
          continuous_const)
      exact (continuous_inner (𝕜 := ℂ)).comp_aestronglyMeasurable
        (hφ_cont.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable w))
    have hF_bound : ∀ k : ℕ, ∀ᵐ t ∂μ, ‖F k t‖ ≤ ‖v‖ * ‖(w : ℝ → Vec n) t‖ := fun k ↦ by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      calc ‖F k t‖ ≤ ‖φ k t‖ * ‖(w : ℝ → Vec n) t‖ := norm_inner_le_norm _ _
        _ = (‖(smoothWindow a b k t : ℂ)‖ * ‖v‖) * ‖(w : ℝ → Vec n) t‖ := by rw [norm_smul]
        _ ≤ (1 * ‖v‖) * ‖(w : ℝ → Vec n) t‖ := by
          gcongr; exact norm_smoothWindow_le_one a b k t
        _ = ‖v‖ * ‖(w : ℝ → Vec n) t‖ := by rw [one_mul]
    have hlim : ∀ᵐ t ∂μ, Tendsto (fun k : ℕ ↦ F k t) atTop
        (𝓝 ((Ioo a b).indicator (fun s ↦ ⟪v, (w : ℝ → Vec n) s⟫_ℂ) t)) := by
      have hne_a : ∀ᵐ t ∂μ, t ≠ a := ae_restrict_of_ae (ae_iff.mpr (by simp))
      have hne_b : ∀ᵐ t ∂μ, t ≠ b := ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [hne_a, hne_b] with t hta htb
      have htw : Tendsto (fun k : ℕ ↦ ⟪(smoothWindow a b k t : ℂ) • v,
          (w : ℝ → Vec n) t⟫_ℂ) atTop (𝓝 ⟪(Ioo a b).indicator (fun _ ↦ (1 : ℂ)) t • v,
          (w : ℝ → Vec n) t⟫_ℂ) :=
        Filter.Tendsto.inner (𝕜 := ℂ)
          ((tendsto_smoothWindow a b t hta htb).smul_const v) tendsto_const_nhds
      refine htw.trans_eq ?_
      by_cases ht : t ∈ Ioo a b
      · simp [ht]
      · simp [ht]
    have htend := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t ↦ ‖v‖ * ‖(w : ℝ → Vec n) t‖) hF_meas (hw_int.norm.const_mul _) hF_bound hlim
    have htend0 : Tendsto (fun k : ℕ ↦ ∫ t in Ioo (0 : ℝ) T, F k t) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ (hF_int_zero k).symm
    have heq0 : ∫ t in Ioo (0 : ℝ) T,
        (Ioo a b).indicator (fun s ↦ ⟪v, (w : ℝ → Vec n) s⟫_ℂ) t = 0 :=
      tendsto_nhds_unique htend htend0
    rwa [MeasureTheory.integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo ha.le hb.le)] at heq0
  have hint_ab : IntegrableOn (w : ℝ → Vec n) (Ioo a b) volume := by
    have h1 : IntegrableOn (w : ℝ → Vec n) (Ioo a b) μ := hw_int.integrableOn
    rwa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo ha.le hb.le)] at h1
  have hinner0 :
      ⟪∫ t in Ioo a b, (w : ℝ → Vec n) t, ∫ t in Ioo a b, (w : ℝ → Vec n) t⟫_ℂ = 0 := by
    have h := hint_sub (∫ t in Ioo a b, (w : ℝ → Vec n) t)
    rwa [← integral_inner hint_ab]
  have hIoo0 : ∫ t in Ioo a b, (w : ℝ → Vec n) t = 0 := inner_self_eq_zero.mp hinner0
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, hIoo0]

/-- **Density of smooth controls**: $\dot{\mathcal{F}}^T_{\mathrm{v}}$ is dense in
$\mathcal{F}^T_{\mathrm{v}} = L^2((0, T); \mathbb{C}^n)$ for every $T > 0$. -/
theorem dense_smoothControlsSubmodule {n : ℕ} {T : ℝ} (hT : 0 < T) :
    Dense (smoothControlsSubmodule n T : Set (IntervalL2 n T)) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  suffices htop : (smoothControlsSubmodule n T).topologicalClosure = ⊤ by
    rw [htop, Submodule.top_coe]
  rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro w hw
  rw [Submodule.mem_bot]
  have hw_Ioo : IntegrableOn (w : ℝ → Vec n) (Ioo (0 : ℝ) T) volume :=
    (Lp.memLp w).integrable one_le_two
  have hw_ii : IntervalIntegrable (w : ℝ → Vec n) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hw_Ioo
  let G : ℝ → Vec n := fun x ↦ ∫ t in (0 : ℝ)..x, (w : ℝ → Vec n) t
  have hG_cont : ContinuousOn G (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hw_ii left_mem_uIcc
    rwa [uIcc_of_le hT.le] at h
  have hG_zero : ∀ x ∈ Ioo (0 : ℝ) T, G x = 0 := fun x hx ↦ by
    have hseq_mem : ∀ m : ℕ, x / ((m : ℝ) + 2) ∈ Ioo (0 : ℝ) x := fun m ↦
      ⟨div_pos hx.1 (by positivity), div_lt_self hx.1 (by linarith)⟩
    have hseq_const : ∀ m : ℕ, G (x / ((m : ℝ) + 2)) = G x := fun m ↦ by
      have ha := hseq_mem m
      have hi1 : IntervalIntegrable (w : ℝ → Vec n) volume 0 (x / ((m : ℝ) + 2)) :=
        hw_ii.mono_set (by
          rw [uIcc_of_le ha.1.le, uIcc_of_le hT.le]
          exact Icc_subset_Icc_right (ha.2.le.trans hx.2.le))
      have hi2 : IntervalIntegrable (w : ℝ → Vec n) volume (x / ((m : ℝ) + 2)) x :=
        hw_ii.mono_set (by
          rw [uIcc_of_le ha.2.le, uIcc_of_le hT.le]
          exact Icc_subset_Icc ha.1.le hx.2.le)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      rw [inner_intervalIntegral_eq_zero_of_orthogonal hw ha.1 ha.2 hx.2, add_zero] at hadd
      exact hadd
    have htend0 : Tendsto (fun m : ℕ ↦ x / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htendG : Tendsto (fun m : ℕ ↦ G (x / ((m : ℝ) + 2))) atTop (𝓝 (G 0)) :=
      (hG_cont 0 (left_mem_Icc.mpr hT.le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend0
          (Eventually.of_forall fun m ↦ ⟨(hseq_mem m).1.le, (hseq_mem m).2.le.trans hx.2.le⟩))
    have htendGx : Tendsto (fun m : ℕ ↦ G (x / ((m : ℝ) + 2))) atTop (𝓝 (G x)) :=
      tendsto_const_nhds.congr fun m ↦ (hseq_const m).symm
    have hEq0 : G x = G 0 := tendsto_nhds_unique htendGx htendG
    simpa [G] using hEq0
  have hderiv := hw_ii.ae_hasDerivAt_integral
  have hae_w : (w : ℝ → Vec n) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hderiv] with x hx hd
    have hdG : HasDerivAt G ((w : ℝ → Vec n) x) x :=
      hd (uIcc_of_le hT.le ▸ Ioo_subset_Icc_self hx) 0 left_mem_uIcc
    have hev : G =ᶠ[𝓝 x] fun _ ↦ (0 : Vec n) :=
      Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hG_zero y hy
    exact hdG.unique ((hasDerivAt_const x (0 : Vec n)).congr_of_eventuallyEq hev)
  exact Lp.ext (hae_w.trans (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioo (0 : ℝ) T))).symm)

/-- Smooth finite-horizon outer boundary control $f \in C^\infty([0, T]; \mathcal{K})$
vanishing on $[0, \delta]$ for some $\delta > 0$ ($\dot{\mathcal{F}}^T$ in `main.tex:125`). -/
def IsSmoothOuterControlOn {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (T : ℝ) (f : ℝ → kerLMax hq) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 T) ∧ ∃ δ > 0, ∀ t ∈ Icc 0 δ, f t = 0

theorem isSmoothOuterControlOn_def {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (T : ℝ) (f : ℝ → kerLMax hq) :
    IsSmoothOuterControlOn hq T f =
      (ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 T) ∧ ∃ δ > 0, ∀ t ∈ Icc 0 δ, f t = 0) := by
  rfl

@[simp, grind =]
theorem isSmoothOuterControlOn_iff {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (T : ℝ) (f : ℝ → kerLMax hq) :
    IsSmoothOuterControlOn hq T f ↔
      ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 T) ∧ ∃ δ > 0, ∀ t ∈ Icc 0 δ, f t = 0 := by
  rw [isSmoothOuterControlOn_def]

theorem IsSmoothOuterControl.isSmoothOuterControlOn {n : ℕ} {q : ℝ → Mat n}
    {hq : IsLocallySummablePotential q} {f : ℝ → kerLMax hq}
    (hf : IsSmoothOuterControl hq f) (T : ℝ) : IsSmoothOuterControlOn hq T f := by
  rw [isSmoothOuterControl_iff] at hf
  exact (isSmoothOuterControlOn_iff hq T f).mpr ⟨hf.1.mono Icc_subset_Ici_self, hf.2⟩

theorem IsSmoothOuterControlOn.mono {n : ℕ} {q : ℝ → Mat n}
    {hq : IsLocallySummablePotential q} {T₁ T₂ : ℝ} {f : ℝ → kerLMax hq}
    (hf : IsSmoothOuterControlOn hq T₂ f) (hT : T₁ ≤ T₂) : IsSmoothOuterControlOn hq T₁ f := by
  rw [isSmoothOuterControlOn_iff] at hf ⊢
  exact ⟨hf.1.mono (Icc_subset_Icc_right hT), hf.2⟩

theorem isSmoothOuterControlOn_comp_lambdaCLE_iff {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (T : ℝ) (fv : ℝ → Vec n) :
    IsSmoothOuterControlOn hq T (fun t ↦ lambdaCLE hq hherm hpos (fv t)) ↔
      IsSmoothControlOn T fv := by
  rw [isSmoothOuterControlOn_iff, isSmoothControlOn_iff]
  let L₁ : Vec n →L[ℝ] kerLMax hq :=
    (lambdaCLE hq hherm hpos).toContinuousLinearMap.restrictScalars ℝ
  let L₂ : kerLMax hq →L[ℝ] Vec n :=
    (lambdaCLE hq hherm hpos).symm.toContinuousLinearMap.restrictScalars ℝ
  constructor
  · rintro ⟨hc, δ, hδ, hz⟩
    refine ⟨(L₂.contDiff.comp_contDiffOn hc).congr fun t _ ↦
        ((lambdaCLE hq hherm hpos).symm_apply_apply (fv t)).symm,
      δ, hδ, fun t ht ↦ ?_⟩
    exact (lambdaCLE hq hherm hpos).injective (by simpa using hz t ht)
  · rintro ⟨hc, δ, hδ, hz⟩
    exact ⟨L₁.contDiff.comp_contDiffOn hc, δ, hδ,
      fun t ht ↦ by rw [hz t ht, map_zero]⟩

/-- Subspace of `OuterSpaceL2 hq T` corresponding to smooth controls $\dot{\mathcal{F}}^T$ via
$\Lambda^T$. -/
def smoothOuterControlsSubmodule {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq) (T : ℝ) :
    Submodule ℂ (OuterSpaceL2 hq T) :=
  (smoothControlsSubmodule n T).map (LambdaTCLE hq hherm hpos T).toLinearEquiv.toLinearMap

theorem smoothOuterControlsSubmodule_def {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) (T : ℝ) :
    smoothOuterControlsSubmodule hq hherm hpos T =
      (smoothControlsSubmodule n T).map
        (LambdaTCLE hq hherm hpos T).toLinearEquiv.toLinearMap := by
  rfl

theorem mem_smoothOuterControlsSubmodule_iff {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {T : ℝ} (f : OuterSpaceL2 hq T) :
    f ∈ smoothOuterControlsSubmodule hq hherm hpos T ↔
      ∃ f₀ : ℝ → kerLMax hq,
        IsSmoothOuterControlOn hq T f₀ ∧
        (f : ℝ → kerLMax hq) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] f₀ := by
  rw [smoothOuterControlsSubmodule_def]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨fv, hfv, hae⟩ := (mem_smoothControlsSubmodule_iff g).mp hg
    refine ⟨fun t ↦ lambdaCLE hq hherm hpos (fv t),
      (isSmoothOuterControlOn_comp_lambdaCLE_iff hq hherm hpos T fv).mpr hfv, ?_⟩
    filter_upwards [coeFn_LambdaTCLE hq hherm hpos T g, hae] with t ht hgt
    change ((LambdaTCLE hq hherm hpos T g : OuterSpaceL2 hq T) : ℝ → kerLMax hq) t =
      lambdaCLE hq hherm hpos (fv t)
    rw [ht, hgt]
  · rintro ⟨f₀, hf₀, hae⟩
    let fv : ℝ → Vec n := fun t ↦ (lambdaCLE hq hherm hpos).symm (f₀ t)
    have hfv : IsSmoothControlOn T fv := by
      refine (isSmoothOuterControlOn_comp_lambdaCLE_iff hq hherm hpos T fv).mp ?_
      have heq : (fun t ↦ lambdaCLE hq hherm hpos (fv t)) = f₀ :=
        funext fun t ↦ (lambdaCLE hq hherm hpos).apply_symm_apply (f₀ t)
      rwa [heq]
    let g : IntervalL2 n T := (LambdaTCLE hq hherm hpos T).symm f
    have hg : g ∈ smoothControlsSubmodule n T := by
      refine ⟨fv, hfv, ?_⟩
      filter_upwards [coeFn_LambdaTCLE_symm hq hherm hpos T f, hae] with t ht hft
      rw [ht, hft]
    refine ⟨g, hg, ?_⟩
    exact (LambdaTCLE hq hherm hpos T).apply_symm_apply f

/-- **Density of outer smooth controls**: $\dot{\mathcal{F}}^T$ is dense in the outer space
$\mathcal{F}^T = L^2((0, T); \mathcal{K})$ for every $T > 0$. -/
theorem dense_smoothOuterControlsSubmodule {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {T : ℝ} (hT : 0 < T) :
    Dense (smoothOuterControlsSubmodule hq hherm hpos T : Set (OuterSpaceL2 hq T)) := by
  let e : IntervalL2 n T ≃ₜ OuterSpaceL2 hq T := (LambdaTCLE hq hherm hpos T).toHomeomorph
  have himg : (smoothOuterControlsSubmodule hq hherm hpos T : Set (OuterSpaceL2 hq T)) =
      e '' (smoothControlsSubmodule n T : Set (IntervalL2 n T)) := by
    rw [smoothOuterControlsSubmodule_def]
    ext f
    simp [e]
  have hcl : closure (e '' (smoothControlsSubmodule n T : Set (IntervalL2 n T))) = Set.univ := by
    rw [← e.image_closure, (dense_smoothControlsSubmodule hT).closure_eq, Set.image_univ,
      e.surjective.range_eq]
  rw [himg]
  exact dense_iff_closure_eq.mpr hcl

/-! ### 3. Locally Summable $L^2$ Control Operator $W_{\mathrm{v}}^T$ and `uBeta` Bridge -/

/-- Square extension `(x, s) ↦ wOp q (min x s) s` of the Goursat kernel $w(x, s)$ on
$[0, T] \times [0, T]$ for an arbitrary locally summable potential $q$. -/
def kernelASqLoc {n : ℕ} (q : ℝ → Mat n) (x s : ℝ) : OpMat n :=
  wOp q (min x s) s

theorem kernelASqLoc_def {n : ℕ} (q : ℝ → Mat n) (x s : ℝ) :
    kernelASqLoc q x s = wOp q (min x s) s := by
  rfl

@[simp, grind =]
theorem kernelASqLoc_apply {n : ℕ} (q : ℝ → Mat n) (x s : ℝ) :
    kernelASqLoc q x s = wOp q (min x s) s := by
  rfl

theorem kernelASqLoc_of_le {n : ℕ} (q : ℝ → Mat n) {x s : ℝ} (hxs : x ≤ s) :
    kernelASqLoc q x s = wOp q x s := by
  rw [kernelASqLoc_apply, min_eq_left hxs]

/-- Joint continuity of `kernelASqLoc q` on $[0, T] \times [0, T]$ under
`IsLocallySummablePotential q` alone. -/
theorem continuousOn_kernelASqLoc {n : ℕ} (T : ℝ) {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) :
    ContinuousOn (Function.uncurry (kernelASqLoc q)) (Icc 0 T ×ˢ Icc 0 T) := by
  have hcont := continuousOn_wOp hq T
  have hmap : Continuous (fun p : ℝ × ℝ ↦ (min p.1 p.2, p.2)) :=
    (continuous_fst.min continuous_snd).prodMk continuous_snd
  refine (hcont.comp hmap.continuousOn fun p hp ↦ ?_).congr fun p _ ↦ ?_
  · exact ⟨le_min hp.1.1 hp.2.1, min_le_right p.1 p.2, hp.2.2⟩
  · exact (kernelASqLoc_apply q p.1 p.2).symm

/-- Backward Volterra $L^2$ integral operator $A^T_{\mathcal{L}}$ on `IntervalL2 n T` for any
locally summable potential `q`. -/
def AL2Loc {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    IntervalL2 n T →L[ℂ] IntervalL2 n T :=
  volterraUpperL2L (kernelASqLoc q) hT.le (continuousOn_kernelASqLoc T hq)

theorem AL2Loc_def {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) :
    AL2Loc hT hq = volterraUpperL2L (kernelASqLoc q) hT.le (continuousOn_kernelASqLoc T hq) := by
  rfl

theorem coeFn_AL2Loc {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (f : IntervalL2 n T) :
    (AL2Loc hT hq f : ℝ → Vec n) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun x ↦ ∫ s in x..T, wOp q x s ((f : ℝ → Vec n) s) := by
  filter_upwards [coeFn_volterraUpperL2L hT.le (continuousOn_kernelASqLoc T hq) f,
    ae_restrict_mem measurableSet_Ioo] with x hx hmem
  rw [AL2Loc_def, hx, volterraUpperFun_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hmem.2.le] at hs
  rw [kernelASqLoc_of_le q hs.1]

/-- Continuous linear automorphism $I + A^T_{\mathcal{L}}$ on `IntervalL2 n T` for any locally
summable potential `q`. -/
def oneAddAL2LocCLE {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) : IntervalL2 n T ≃L[ℂ] IntervalL2 n T :=
  oneAddVolterraUpperL2CLE (kernelASqLoc q) hT.le (continuousOn_kernelASqLoc T hq)

theorem oneAddAL2LocCLE_def {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) :
    oneAddAL2LocCLE hT hq =
      oneAddVolterraUpperL2CLE (kernelASqLoc q) hT.le (continuousOn_kernelASqLoc T hq) := by
  rfl

@[simp, grind =]
theorem oneAddAL2LocCLE_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (f : IntervalL2 n T) :
    oneAddAL2LocCLE hT hq f = f + AL2Loc hT hq f :=
  oneAddVolterraUpperL2CLE_apply (kernelASqLoc q) hT.le (continuousOn_kernelASqLoc T hq) f

theorem coe_oneAddAL2LocCLE {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) :
    (oneAddAL2LocCLE hT hq : IntervalL2 n T →L[ℂ] IntervalL2 n T) = 1 + AL2Loc hT hq :=
  coe_oneAddVolterraUpperL2CLE (kernelASqLoc q) hT.le (continuousOn_kernelASqLoc T hq)

theorem coe_oneAddAL2LocCLE_symm {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) :
    ((oneAddAL2LocCLE hT hq).symm : IntervalL2 n T →L[ℂ] IntervalL2 n T) =
      Ring.inverse (1 + AL2Loc hT hq) :=
  coe_oneAddVolterraUpperL2CLE_symm (kernelASqLoc q) hT.le (continuousOn_kernelASqLoc T hq)

/-- Control operator $W_{\mathrm{v}}^T = (I + A^T_{\mathcal{L}}) Y^T$ as a continuous linear
equivalence on `IntervalL2 n T` under `IsLocallySummablePotential q` alone. -/
def WT_vL2CLE_loc {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) : IntervalL2 n T ≃L[ℂ] IntervalL2 n T :=
  (reflectL2LIE n T).toContinuousLinearEquiv.trans (oneAddAL2LocCLE hT hq)

theorem WT_vL2CLE_loc_def {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) :
    WT_vL2CLE_loc hT hq =
      (reflectL2LIE n T).toContinuousLinearEquiv.trans (oneAddAL2LocCLE hT hq) := by
  rfl

@[simp, grind =]
theorem WT_vL2CLE_loc_apply {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (f : IntervalL2 n T) :
    WT_vL2CLE_loc hT hq f = reflectL2LIE n T f + AL2Loc hT hq (reflectL2LIE n T f) := by
  rw [WT_vL2CLE_loc_def, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, oneAddAL2LocCLE_apply]

theorem coeFn_WT_vL2CLE_loc {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (f : IntervalL2 n T) :
    (WT_vL2CLE_loc hT hq f : ℝ → Vec n) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun x ↦ (f : ℝ → Vec n) (T - x) +
        ∫ s in x..T, wOp q x s ((f : ℝ → Vec n) (T - s)) := by
  have hAL2 := coeFn_AL2Loc hT hq (reflectL2LIE n T f)
  have href := coeFn_reflectL2LIE f
  have hadd := Lp.coeFn_add (reflectL2LIE n T f) (AL2Loc hT hq (reflectL2LIE n T f))
  filter_upwards [hadd, href, hAL2, ae_restrict_mem measurableSet_Ioo] with
    x hxadd hxref hxA hmem
  have hx_le : x ≤ T := hmem.2.le
  have hneT : ∀ᵐ s : ℝ, s ≠ T := ae_iff.mpr (by simp)
  have hae_s : ∀ᵐ s ∂volume, s ∈ Ι x T →
      ((reflectL2LIE n T f : ℝ → Vec n) s) = (f : ℝ → Vec n) (T - s) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp href, hneT] with s hs hne hs_mem
    rw [uIoc_of_le hx_le] at hs_mem
    exact hs ⟨hmem.1.trans hs_mem.1, lt_of_le_of_ne hs_mem.2 hne⟩
  have hint : ∫ s in x..T, wOp q x s ((reflectL2LIE n T f : ℝ → Vec n) s) =
      ∫ s in x..T, wOp q x s ((f : ℝ → Vec n) (T - s)) :=
    intervalIntegral.integral_congr_ae (hae_s.mono fun s hs hs_mem ↦ by rw [hs hs_mem])
  rw [WT_vL2CLE_loc_apply, hxadd, Pi.add_apply, hxref, hxA, hint]

/-- When $q \in L^2([0, T]; \mathbb{M}^n_{\mathbb{C}})$ also holds, `WT_vL2CLE_loc` coincides
with `WT_vL2CLE`. -/
theorem WT_vL2CLE_loc_eq_WT_vL2CLE {n : ℕ} {T : ℝ} (hT : 0 < T) {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hq2 : IsL2PotentialOn T q) :
    WT_vL2CLE_loc hT hq = WT_vL2CLE hT hq2 := by
  apply ContinuousLinearEquiv.ext
  funext f
  apply Lp.ext
  filter_upwards [coeFn_WT_vL2CLE_loc hT hq f, coeFn_WT_vL2CLE hT hq2 f,
    ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
  rw [hx1, hx2]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hmem.2.le] at hs
  rw [wOp_cutoffPotential T q ⟨hmem.1.le, hs.1, hs.2⟩]

/-- Direct $L^2((0, \infty); \mathbb{C}^n)$ identification between the zero-extended control
operator `zeroExtIntervalL2 T (WT_vL2CLE_loc hT hq fvLp)` and the Duhamel/Goursat solution
`fun x ↦ uBeta q fv x T` a.e. on $(0, \infty)$. -/
theorem zeroExtIntervalL2_WT_vL2CLE_loc_eq_uBeta {n : ℕ} {T : ℝ} (hT : 0 < T)
    {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) {fv : ℝ → Vec n}
    (fvLp : IntervalL2 n T) (hae : (fvLp : ℝ → Vec n) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fv) :
    (zeroExtIntervalL2 T (WT_vL2CLE_loc hT hq fvLp) : ℝ → Vec n) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] fun x ↦ uBeta q fv x T := by
  have hae_comp : (fun x : ℝ ↦ (fvLp : ℝ → Vec n) (T - x)) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) T)] fun x : ℝ ↦ fv (T - x) :=
    (measurePreserving_sub_left_Ioo T).quasiMeasurePreserving.ae_eq_comp hae
  have hIoo : (zeroExtIntervalL2 T (WT_vL2CLE_loc hT hq fvLp) : ℝ → Vec n) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) T)] fun x ↦ uBeta q fv x T := by
    have hneT : ∀ᵐ s : ℝ, s ≠ T := ae_iff.mpr (by simp)
    filter_upwards [coeFn_zeroExtIntervalL2_Ioo T (WT_vL2CLE_loc hT hq fvLp),
      coeFn_WT_vL2CLE_loc hT hq fvLp, hae_comp, ae_restrict_mem measurableSet_Ioo] with
      x hxext hxW hxcomp hmem
    rw [hxext, hxW, hxcomp, uBeta_of_le q fv hmem.2.le,
      zeroExtendHalfLine_of_nonneg fv (sub_nonneg.mpr hmem.2.le)]
    congr 1
    have hae_s : ∀ᵐ s ∂volume, s ∈ Ι x T →
        (fvLp : ℝ → Vec n) (T - s) = zeroExtendHalfLine fv (T - s) := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_comp, hneT] with
        s hs hne hs_mem
      rw [uIoc_of_le hmem.2.le] at hs_mem
      have hsIoo : s ∈ Ioo (0 : ℝ) T := ⟨hmem.1.trans hs_mem.1, lt_of_le_of_ne hs_mem.2 hne⟩
      rw [hs hsIoo, zeroExtendHalfLine_of_nonneg fv (sub_nonneg.mpr hs_mem.2)]
    exact intervalIntegral.integral_congr_ae (hae_s.mono fun s hs hs_mem ↦ by rw [hs hs_mem])
  have hIoiT : (zeroExtIntervalL2 T (WT_vL2CLE_loc hT hq fvLp) : ℝ → Vec n) =ᵐ[
      volume.restrict (Ioi T)] fun x ↦ uBeta q fv x T := by
    filter_upwards [coeFn_zeroExtIntervalL2_Ioi_T hT.le (WT_vL2CLE_loc hT hq fvLp),
      ae_restrict_mem measurableSet_Ioi] with x hx hmem
    rw [hx, Pi.zero_apply, uBeta_of_gt q fv hmem]
  have hneT : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ≠ T :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have hIoo_imp : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ∈ Ioo (0 : ℝ) T →
      (zeroExtIntervalL2 T (WT_vL2CLE_loc hT hq fvLp) : ℝ → Vec n) x = uBeta q fv x T := by
    have h1 : (zeroExtIntervalL2 T (WT_vL2CLE_loc hT hq fvLp) : ℝ → Vec n) =ᵐ[
        (volume.restrict (Ioi (0 : ℝ))).restrict (Ioo (0 : ℝ) T)] fun x ↦ uBeta q fv x T := by
      rwa [restrict_Ioi_restrict_Ioo]
    exact (ae_restrict_iff' measurableSet_Ioo).mp h1
  have hIoiT_imp : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ∈ Ioi T →
      (zeroExtIntervalL2 T (WT_vL2CLE_loc hT hq fvLp) : ℝ → Vec n) x = uBeta q fv x T := by
    have hsub : Ioi T ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hT.le.trans_lt hx
    have h1 : (zeroExtIntervalL2 T (WT_vL2CLE_loc hT hq fvLp) : ℝ → Vec n) =ᵐ[
        (volume.restrict (Ioi (0 : ℝ))).restrict (Ioi T)] fun x ↦ uBeta q fv x T := by
      rwa [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr hsub]
    exact (ae_restrict_iff' measurableSet_Ioi).mp h1
  filter_upwards [hneT, hIoo_imp, hIoiT_imp, ae_restrict_mem measurableSet_Ioi] with
    x hxne h1 h2 hxpos
  rcases lt_trichotomy x T with hlt | rfl | hgt
  · exact h1 ⟨hxpos, hlt⟩
  · exact False.elim (hxne rfl)
  · exact h2 hgt

theorem zeroExtIntervalL2_WT_vL2CLE_loc_toLp_eq_uBeta {n : ℕ} {T : ℝ} (hT : 0 < T)
    {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) {fv : ℝ → Vec n}
    (hfv : MemLp fv 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    (zeroExtIntervalL2 T (WT_vL2CLE_loc hT hq (hfv.toLp fv)) : ℝ → Vec n) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] fun x ↦ uBeta q fv x T :=
  zeroExtIntervalL2_WT_vL2CLE_loc_eq_uBeta hT hq (hfv.toLp fv) hfv.coeFn_toLp

end Papers.arxiv_2503_09397
