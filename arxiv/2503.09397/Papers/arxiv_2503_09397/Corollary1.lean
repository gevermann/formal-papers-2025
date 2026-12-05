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

public import Papers.arxiv_2503_09397.ControlSpace
public import Papers.arxiv_2503_09397.SmoothWaves

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Control Operators $W_{\mathrm{v}}^T$ and $W^T$, Reachable Subspace, and Corollary 1

Unbounded and closed extensions of the boundary control operators $W_{\mathrm{v}}^T$ and
$W^T$, the identity $W_{\mathrm{v}}^T = W^T \Lambda^T$ (`\eqref{relation btw W}`), the
reachable subspace $\mathcal{U}^T = L^2((0,T); \mathbb{C}^n)$, Corollary 1 (`main.tex:679-681`),
and an explicit intended-domain joint non-vacuity witness for Theorems 1, 2, 3, Lemma 3, and
Corollary 1:

* Continuous extensions `WT_vExtCLM` and `WTExtCLM` mapping finite-horizon controls into
  `HalfLineL2 n`, and unbounded operators `WOp_v` on `smoothControlsSubmodule` and `WOp` on
  `smoothOuterControlsSubmodule`.
* Exact identification of `WOp_v` and `WOp` on smooth controls with `uBetaVec q fv T` and unique
  solutions of $\alpha^T_{\mathrm{v}}$ and $\alpha^T$ (`WOp_v_apply_eq_uBetaVec`,
  `WOp_apply_eq_uBetaVec`), together with `\eqref{relation btw W}` (`relation_btw_W`).
* Reachable set `reachableSet` ($\dot{\mathcal{U}}^T$) and closed reachable subspace
  `reachableSubspace` ($\mathcal{U}^T$), proof that `reachableSubspace = halfLineCutoffSubmodule`
  (`reachableSubspace_eq_halfLineCutoffSubmodule`), closability and explicit closure of `WOp`
  (`WOp_isClosable`, `WOp_closure_eq`), topological isomorphism `WTClosureCLE`, and `corollary_1`.
* Constructive joint non-vacuity witness `joint_nonvacuity_witness` for every `0 < n`.

## Main declarations

* `Papers.arxiv_2503_09397.WT_vExtCLM`, `Papers.arxiv_2503_09397.WTExtCLM`,
  `Papers.arxiv_2503_09397.WOp_v`, `Papers.arxiv_2503_09397.WOp`.
* `Papers.arxiv_2503_09397.WOp_v_apply_eq_uBetaVec`,
  `Papers.arxiv_2503_09397.WOp_apply_eq_uBetaVec`,
  `Papers.arxiv_2503_09397.relation_btw_W`.
* `Papers.arxiv_2503_09397.reachableSet`,
  `Papers.arxiv_2503_09397.reachableSubspace`,
  `Papers.arxiv_2503_09397.reachableSubspace_eq_halfLineCutoffSubmodule`,
  `Papers.arxiv_2503_09397.WOp_isClosable`,
  `Papers.arxiv_2503_09397.WOp_closure_eq`,
  `Papers.arxiv_2503_09397.WTClosureCLE`,
  `Papers.arxiv_2503_09397.corollary_1`.
* `Papers.arxiv_2503_09397.joint_nonvacuity_witness`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`):
  Sections 1–2 (`\label{section 2}`, lines 123–128, 152, 213–216, `\eqref{relation btw W}`)
  and Section 4 Corollary 1 (lines 677–682).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval LinearPMap Topology

/-! ### 1. Unbounded Control Operators $W_{\mathrm{v}}^T$, $W^T$, and `\eqref{relation btw W}` -/

/-- Bounded extension of $W_{\mathrm{v}}^T$ from $L^2((0,T); \mathbb{C}^n)$ into
`HalfLineL2 n` obtained by composing `WT_vL2CLE_loc` with zero extension on $(T, \infty)$. -/
def WT_vExtCLM {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} (hT : 0 < T) : IntervalL2 n T →L[ℂ] HalfLineL2 n :=
  (zeroExtIntervalL2 T).toContinuousLinearMap.comp
    (WT_vL2CLE_loc hT hq : IntervalL2 n T →L[ℂ] IntervalL2 n T)

theorem WT_vExtCLM_def {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} (hT : 0 < T) :
    WT_vExtCLM hq hT =
      (zeroExtIntervalL2 T).toContinuousLinearMap.comp
        (WT_vL2CLE_loc hT hq : IntervalL2 n T →L[ℂ] IntervalL2 n T) := by
  rfl

@[simp, grind =]
theorem WT_vExtCLM_apply {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} (hT : 0 < T) (g : IntervalL2 n T) :
    WT_vExtCLM hq hT g = zeroExtIntervalL2 T (WT_vL2CLE_loc hT hq g) := by
  rfl

/-- Bounded extension of $W^T$ from $\mathcal{F}^T = L^2((0,T); \mathcal{K})$ into
`HalfLineL2 n` defined via $(\Lambda^T)^{-1}$ followed by `WT_vExtCLM`. -/
def WTExtCLM {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) : OuterSpaceL2 hq T →L[ℂ] HalfLineL2 n :=
  (WT_vExtCLM hq hT).comp
    ((LambdaTCLE hq hherm hpos T).symm : OuterSpaceL2 hq T →L[ℂ] IntervalL2 n T)

theorem WTExtCLM_def {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    WTExtCLM hq hherm hpos hT =
      (WT_vExtCLM hq hT).comp
        ((LambdaTCLE hq hherm hpos T).symm : OuterSpaceL2 hq T →L[ℂ] IntervalL2 n T) := by
  rfl

@[simp, grind =]
theorem WTExtCLM_apply {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) (f : OuterSpaceL2 hq T) :
    WTExtCLM hq hherm hpos hT f = WT_vExtCLM hq hT ((LambdaTCLE hq hherm hpos T).symm f) := by
  rfl

theorem WTExtCLM_LambdaTCLE {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) (g : IntervalL2 n T) :
    WTExtCLM hq hherm hpos hT (LambdaTCLE hq hherm hpos T g) = WT_vExtCLM hq hT g := by
  rw [WTExtCLM_apply, (LambdaTCLE hq hherm hpos T).symm_apply_apply]

/-- Unbounded concrete control operator $W_{\mathrm{v}}^T : \mathcal{F}^T_{\mathrm{v}} \to
\mathcal{H}$ with dense domain $\dot{\mathcal{F}}^T_{\mathrm{v}}$ (`smoothControlsSubmodule`). -/
def WOp_v {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} (hT : 0 < T) : IntervalL2 n T →ₗ.[ℂ] HalfLineL2 n :=
  (WT_vExtCLM hq hT).toLinearMap.toPMap (smoothControlsSubmodule n T)

theorem WOp_v_def {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} (hT : 0 < T) :
    WOp_v hq hT = (WT_vExtCLM hq hT).toLinearMap.toPMap (smoothControlsSubmodule n T) := by
  rfl

@[simp]
theorem WOp_v_domain {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} (hT : 0 < T) :
    (WOp_v hq hT).domain = smoothControlsSubmodule n T := by
  rfl

theorem mem_WOp_v_domain_iff {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} (hT : 0 < T) (g : IntervalL2 n T) :
    g ∈ (WOp_v hq hT).domain ↔ g ∈ smoothControlsSubmodule n T := by
  simp only [WOp_v_domain]

@[simp, grind =]
theorem WOp_v_apply {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} (hT : 0 < T) (g : (WOp_v hq hT).domain) :
    WOp_v hq hT g = WT_vExtCLM hq hT (g : IntervalL2 n T) := by
  rfl

/-- Unbounded abstract control operator $W^T : \mathcal{F}^T \to \mathcal{H}$ with dense domain
$\dot{\mathcal{F}}^T$ (`smoothOuterControlsSubmodule`). -/
def WOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) : OuterSpaceL2 hq T →ₗ.[ℂ] HalfLineL2 n :=
  (WTExtCLM hq hherm hpos hT).toLinearMap.toPMap (smoothOuterControlsSubmodule hq hherm hpos T)

theorem WOp_def {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    WOp hq hherm hpos hT =
      (WTExtCLM hq hherm hpos hT).toLinearMap.toPMap
        (smoothOuterControlsSubmodule hq hherm hpos T) := by
  rfl

@[simp]
theorem WOp_domain {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    (WOp hq hherm hpos hT).domain = smoothOuterControlsSubmodule hq hherm hpos T := by
  rfl

@[simp, grind =]
theorem WOp_apply {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) (f : (WOp hq hherm hpos hT).domain) :
    WOp hq hherm hpos hT f = WTExtCLM hq hherm hpos hT (f : OuterSpaceL2 hq T) := by
  rfl

/-- `WOp_v` agrees with `uBetaVec q fv T` for any representative of a smooth control `fv`. -/
theorem WOp_v_apply_eq_uBetaVec_of_ae {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} (hT : 0 < T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) (g : (WOp_v hq hT).domain)
    (hae : ((g : IntervalL2 n T) : ℝ → Vec n) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fv) :
    WOp_v hq hT g = uBetaVec q fv T := by
  rw [WOp_v_apply, WT_vExtCLM_apply]
  apply Lp.ext
  refine (zeroExtIntervalL2_WT_vL2CLE_loc_eq_uBeta hT hq (g : IntervalL2 n T) hae).trans ?_
  exact (coeFn_uBetaVec_of_isSmoothControlOn hq hfv le_rfl).symm

/-- On the $L^2$ class of a smooth control `IsSmoothControlOn T fv`, `WOp_v` produces
`uBetaVec q fv T`. -/
theorem WOp_v_apply_eq_uBetaVec {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} (hT : 0 < T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) :
    let hmem := memLp_of_isSmoothControlOn T hfv
    WOp_v hq hT ⟨hmem.toLp fv, (mem_WOp_v_domain_iff hq hT _).mpr
      (mem_smoothControlsSubmodule_of_isSmoothControlOn hfv hmem)⟩ = uBetaVec q fv T := by
  intro hmem
  exact WOp_v_apply_eq_uBetaVec_of_ae hq hT hfv _ hmem.coeFn_toLp

/-- Connection between `WOp_v` and the unique solution of `IsAlphaVSolutionOn hq T fv`. -/
theorem WOp_v_apply_eq_isAlphaVSolutionOn {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {T : ℝ} (hT : 0 < T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {u : ℝ → HalfLineL2 n}
    (hu : IsAlphaVSolutionOn hq T fv u) :
    let hmem := memLp_of_isSmoothControlOn T hfv
    WOp_v hq hT ⟨hmem.toLp fv, (mem_WOp_v_domain_iff hq hT _).mpr
      (mem_smoothControlsSubmodule_of_isSmoothControlOn hfv hmem)⟩ = u T := by
  intro hmem
  have huniq := (theorem_2_on hq hherm hpos hT hfv).2 u hu T (right_mem_Icc.mpr hT.le)
  exact (WOp_v_apply_eq_uBetaVec hq hT hfv).trans huniq.symm

/-- `WOp` agrees with `uBetaVec q fv T` on any outer control representative of `lambdaCLE ∘ fv`. -/
theorem WOp_apply_eq_uBetaVec_of_ae {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {T : ℝ} (hT : 0 < T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) (f : (WOp hq hherm hpos hT).domain)
    (hae : ((f : OuterSpaceL2 hq T) : ℝ → kerLMax hq) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ lambdaCLE hq hherm hpos (fv t)) :
    WOp hq hherm hpos hT f = uBetaVec q fv T := by
  rw [WOp_apply, WTExtCLM_apply]
  let g : IntervalL2 n T := (LambdaTCLE hq hherm hpos T).symm (f : OuterSpaceL2 hq T)
  have hg_ae : (g : ℝ → Vec n) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fv := by
    filter_upwards [coeFn_LambdaTCLE_symm hq hherm hpos T (f : OuterSpaceL2 hq T), hae] with
      t ht hft
    rw [ht, hft, (lambdaCLE hq hherm hpos).symm_apply_apply]
  have hg_mem : g ∈ (WOp_v hq hT).domain := by
    simp only [WOp_v_domain]
    exact (mem_smoothControlsSubmodule_iff g).mpr ⟨fv, hfv, hg_ae⟩
  exact WOp_v_apply_eq_uBetaVec_of_ae hq hT hfv ⟨g, hg_mem⟩ hg_ae

/-- On $f = \Lambda^T f_{\mathrm{v}}$ for `IsSmoothControlOn T fv`, `WOp` equals `uBetaVec q fv T`
(and coincides with `u T` for the unique solution `u` of `IsAlphaSolutionOn`). -/
theorem WOp_apply_eq_uBetaVec {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {T : ℝ} (hT : 0 < T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) :
    let hmem := memLp_of_isSmoothControlOn T hfv
    let fLp := LambdaTCLE hq hherm hpos T (hmem.toLp fv)
    ∃ hf : fLp ∈ (WOp hq hherm hpos hT).domain,
      WOp hq hherm hpos hT ⟨fLp, hf⟩ = uBetaVec q fv T ∧
      ∀ u : ℝ → HalfLineL2 n,
        IsAlphaSolutionOn hq hherm hpos T (fun t ↦ lambdaCLE hq hherm hpos (fv t)) u →
        WOp hq hherm hpos hT ⟨fLp, hf⟩ = u T := by
  intro hmem fLp
  have hf_mem : fLp ∈ (WOp hq hherm hpos hT).domain := by
    rw [WOp_domain, smoothOuterControlsSubmodule_def]
    exact Submodule.mem_map_of_mem (mem_smoothControlsSubmodule_of_isSmoothControlOn hfv hmem)
  refine ⟨hf_mem, ?_, ?_⟩
  · rw [WOp_apply]
    change WTExtCLM hq hherm hpos hT (LambdaTCLE hq hherm hpos T (hmem.toLp fv)) = uBetaVec q fv T
    rw [WTExtCLM_LambdaTCLE]
    exact WOp_v_apply_eq_uBetaVec hq hT hfv
  · intro u hu
    have huniq := (isAlphaSolutionOn_uBetaVec_on hq hherm hpos hT hfv
      (fun _ _ ↦ rfl)).2 u hu T (right_mem_Icc.mpr hT.le)
    rw [WOp_apply]
    change WTExtCLM hq hherm hpos hT (LambdaTCLE hq hherm hpos T (hmem.toLp fv)) = u T
    rw [WTExtCLM_LambdaTCLE]
    exact (WOp_v_apply_eq_uBetaVec hq hT hfv).trans huniq.symm

theorem LambdaTCLE_mem_WOp_domain_iff {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {T : ℝ} (hT : 0 < T) (g : IntervalL2 n T) :
    LambdaTCLE hq hherm hpos T g ∈ (WOp hq hherm hpos hT).domain ↔ g ∈ (WOp_v hq hT).domain := by
  simp only [WOp_domain, WOp_v_domain, smoothOuterControlsSubmodule_def, Submodule.mem_map]
  constructor
  · rintro ⟨g', hg', heq⟩
    have heq' : LambdaTCLE hq hherm hpos T g' = LambdaTCLE hq hherm hpos T g := heq
    exact ((LambdaTCLE hq hherm hpos T).injective heq') ▸ hg'
  · intro hg
    exact ⟨g, hg, rfl⟩

/-- **Equation `\eqref{relation btw W}` ($W_{\mathrm{v}}^T = W^T \Lambda^T$)**:
$\Lambda^T$ maps `(WOp_v hq hT).domain` into `(WOp hq hherm hpos hT).domain`, and
$W^T(\Lambda^T g) = W_{\mathrm{v}}^T g$ for every $g \in \mathrm{Dom}\,W_{\mathrm{v}}^T$. -/
theorem relation_btw_W {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) (g : (WOp_v hq hT).domain) :
    ∃ hg : LambdaTCLE hq hherm hpos T (g : IntervalL2 n T) ∈ (WOp hq hherm hpos hT).domain,
      WOp hq hherm hpos hT ⟨LambdaTCLE hq hherm hpos T g, hg⟩ = WOp_v hq hT g := by
  have hg : LambdaTCLE hq hherm hpos T (g : IntervalL2 n T) ∈ (WOp hq hherm hpos hT).domain :=
    (LambdaTCLE_mem_WOp_domain_iff hq hherm hpos hT (g : IntervalL2 n T)).mpr g.2
  refine ⟨hg, ?_⟩
  rw [WOp_apply, WTExtCLM_LambdaTCLE, WOp_v_apply]

/-! ### 2. Reachable Set $\dot{\mathcal{U}}^T$, Reachable Subspace $\mathcal{U}^T$, Closability, and
Corollary 1 -/

/-- Reachable set $\dot{\mathcal{U}}^T = \mathrm{Ran}\,W^T$ of smooth waves in `HalfLineL2 n`
at time $T > 0$ (`main.tex:124`). -/
def reachableSet {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) : Submodule ℂ (HalfLineL2 n) :=
  LinearMap.range (WOp hq hherm hpos hT).toFun

theorem reachableSet_def {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    reachableSet hq hherm hpos hT = LinearMap.range (WOp hq hherm hpos hT).toFun := by
  rfl

@[simp]
theorem mem_reachableSet_iff {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) (y : HalfLineL2 n) :
    y ∈ reachableSet hq hherm hpos hT ↔
      ∃ f : (WOp hq hherm hpos hT).domain, WOp hq hherm hpos hT f = y := by
  rfl

/-- Reachable subspace $\mathcal{U}^T = \overline{\dot{\mathcal{U}}^T}$ in `HalfLineL2 n`
(`main.tex:124`). -/
def reachableSubspace {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) : Submodule ℂ (HalfLineL2 n) :=
  (reachableSet hq hherm hpos hT).topologicalClosure

theorem reachableSubspace_def {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    reachableSubspace hq hherm hpos hT = (reachableSet hq hherm hpos hT).topologicalClosure := by
  rfl

theorem isClosed_reachableSubspace {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    IsClosed (reachableSubspace hq hherm hpos hT : Set (HalfLineL2 n)) := by
  rw [reachableSubspace_def, Submodule.topologicalClosure_coe]
  exact isClosed_closure

instance instCompleteSpaceReachableSubspace {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {T : ℝ} (hT : 0 < T) :
    CompleteSpace (reachableSubspace hq hherm hpos hT) :=
  (isClosed_reachableSubspace hq hherm hpos hT).completeSpace_coe

theorem reachableSet_le_halfLineCutoffSubmodule {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {T : ℝ} (hT : 0 < T) :
    reachableSet hq hherm hpos hT ≤ halfLineCutoffSubmodule n T := by
  intro y hy
  obtain ⟨f, rfl⟩ := (mem_reachableSet_iff hq hherm hpos hT y).mp hy
  rw [WOp_apply, WTExtCLM_apply, WT_vExtCLM_apply]
  exact zeroExtIntervalL2_mem_halfLineCutoffSubmodule T _

/-- Exact characterization of the reachable subspace: $\mathcal{U}^T = L^2((0, T); \mathbb{C}^n)$
embedded by zero extension in `HalfLineL2 n` (`main.tex:680-681`). -/
theorem reachableSubspace_eq_halfLineCutoffSubmodule {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {T : ℝ} (hT : 0 < T) :
    reachableSubspace hq hherm hpos hT = halfLineCutoffSubmodule n T := by
  refine le_antisymm ?_ ?_
  · rw [reachableSubspace_def]
    exact (reachableSet hq hherm hpos hT).topologicalClosure_minimal
      (reachableSet_le_halfLineCutoffSubmodule hq hherm hpos hT)
      (isClosed_halfLineCutoffSubmodule n T)
  · intro y hy
    let x₀ : OuterSpaceL2 hq T :=
      (LambdaTCLE hq hherm hpos T)
        ((WT_vL2CLE_loc hT hq).symm ((zeroExtIntervalL2Equiv T).symm ⟨y, hy⟩))
    have hy_eq : WTExtCLM hq hherm hpos hT x₀ = y := by
      rw [WTExtCLM_LambdaTCLE, WT_vExtCLM_apply,
        (WT_vL2CLE_loc hT hq).apply_symm_apply, zeroExtIntervalL2_zeroExtIntervalL2Equiv_symm]
    have hx₀_cl : x₀ ∈ closure (smoothOuterControlsSubmodule hq hherm hpos T :
        Set (OuterSpaceL2 hq T)) := by
      rw [(dense_smoothOuterControlsSubmodule hq hherm hpos hT).closure_eq]
      exact mem_univ x₀
    have hy_cl : y ∈ closure (WTExtCLM hq hherm hpos hT ''
        (smoothOuterControlsSubmodule hq hherm hpos T : Set (OuterSpaceL2 hq T))) := by
      rw [← hy_eq]
      exact image_closure_subset_closure_image (WTExtCLM hq hherm hpos hT).continuous
        ⟨x₀, hx₀_cl, rfl⟩
    have himg_sub : WTExtCLM hq hherm hpos hT ''
        (smoothOuterControlsSubmodule hq hherm hpos T : Set (OuterSpaceL2 hq T)) ⊆
        (reachableSet hq hherm hpos hT : Set (HalfLineL2 n)) := by
      rintro z ⟨f, hf, rfl⟩
      exact ⟨⟨f, hf⟩, rfl⟩
    rw [reachableSubspace_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact closure_mono himg_sub hy_cl

theorem WOp_le_WTExtCLM {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    WOp hq hherm hpos hT ≤ (WTExtCLM hq hherm hpos hT).toLinearMap.toPMap ⊤ := by
  refine ⟨le_top, fun x y hxy ↦ ?_⟩
  rw [WOp_apply, hxy]
  rfl

theorem WTExtCLM_toPMap_isClosed {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    ((WTExtCLM hq hherm hpos hT).toLinearMap.toPMap ⊤).IsClosed := by
  rw [LinearPMap.IsClosed]
  have hgraph :
      (((WTExtCLM hq hherm hpos hT).toLinearMap.toPMap ⊤).graph :
        Set (OuterSpaceL2 hq T × HalfLineL2 n)) =
        Function.graph (WTExtCLM hq hherm hpos hT) := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, LinearMap.toPMap_domain,
      Submodule.mem_top, Subtype.exists, exists_and_left, exists_true_left, exists_eq_left]
    rfl
  rw [hgraph]
  exact (WTExtCLM hq hherm hpos hT).continuous.isClosed_graph

/-- The unbounded control operator `WOp` ($W^T$ on $\dot{\mathcal{F}}^T$) is closable. -/
theorem WOp_isClosable {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    (WOp hq hherm hpos hT).IsClosable :=
  LinearPMap.isClosable_iff_exists_closed_extension.mpr
    ⟨_, WTExtCLM_toPMap_isClosed hq hherm hpos hT, WOp_le_WTExtCLM hq hherm hpos hT⟩

/-- The closure of `WOp` coincides with `WTExtCLM` on all of `OuterSpaceL2 hq T`. -/
theorem WOp_closure_eq {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    (WOp hq hherm hpos hT).closure = (WTExtCLM hq hherm hpos hT).toLinearMap.toPMap ⊤ := by
  apply LinearPMap.eq_of_eq_graph
  rw [← (WOp_isClosable hq hherm hpos hT).graph_closure_eq_closure_graph]
  apply SetLike.ext'
  rw [Submodule.topologicalClosure_coe]
  refine subset_antisymm ?_ ?_
  · exact closure_minimal
      (LinearPMap.le_graph_of_le (WOp_le_WTExtCLM hq hherm hpos hT))
      (WTExtCLM_toPMap_isClosed hq hherm hpos hT)
  · intro p hp
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hp
    rcases hp with ⟨z, hz1, hz2⟩
    have hp_eq : p =
        ((z : OuterSpaceL2 hq T), WTExtCLM hq hherm hpos hT (z : OuterSpaceL2 hq T)) :=
      Prod.ext hz1.symm hz2.symm
    let g : OuterSpaceL2 hq T → OuterSpaceL2 hq T × HalfLineL2 n :=
      fun x ↦ (x, WTExtCLM hq hherm hpos hT x)
    have hg_cont : Continuous g := continuous_id.prodMk (WTExtCLM hq hherm hpos hT).continuous
    have hz_cl : (z : OuterSpaceL2 hq T) ∈
        closure (smoothOuterControlsSubmodule hq hherm hpos T : Set (OuterSpaceL2 hq T)) := by
      simp only [(dense_smoothOuterControlsSubmodule hq hherm hpos hT).closure_eq, mem_univ]
    have hp_cl : p ∈ closure (g ''
        (smoothOuterControlsSubmodule hq hherm hpos T : Set (OuterSpaceL2 hq T))) := by
      rw [hp_eq]
      exact image_closure_subset_closure_image hg_cont ⟨(z : OuterSpaceL2 hq T), hz_cl, rfl⟩
    have himg : g '' (smoothOuterControlsSubmodule hq hherm hpos T : Set (OuterSpaceL2 hq T)) ⊆
        ((WOp hq hherm hpos hT).graph : Set (OuterSpaceL2 hq T × HalfLineL2 n)) := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff]
      exact ⟨⟨x, hx⟩, rfl, rfl⟩
    exact closure_mono himg hp_cl

@[simp]
theorem WOp_closure_domain {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    (WOp hq hherm hpos hT).closure.domain = ⊤ := by
  rw [WOp_closure_eq hq hherm hpos hT, LinearMap.toPMap_domain]

@[simp]
theorem WOp_closure_apply {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) (f : (WOp hq hherm hpos hT).closure.domain) :
    (WOp hq hherm hpos hT).closure f = WTExtCLM hq hherm hpos hT (f : OuterSpaceL2 hq T) := by
  let f' : ((WTExtCLM hq hherm hpos hT).toLinearMap.toPMap ⊤).domain := ⟨f.1, trivial⟩
  exact (le_of_eq (WOp_closure_eq hq hherm hpos hT)).2 (x := f) (y := f') rfl

/-- Continuous linear isomorphism $\overline{W^T} : \mathcal{F}^T \xrightarrow{\sim}
\mathcal{U}^T$ induced by the closure of $W^T$ onto the reachable subspace. -/
def WTClosureCLE {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    OuterSpaceL2 hq T ≃L[ℂ] reachableSubspace hq hherm hpos hT :=
  ((LambdaTCLE hq hherm hpos T).symm.trans (WT_vL2CLE_loc hT hq)).trans
    ((zeroExtIntervalL2Equiv T).toContinuousLinearEquiv.trans
      (LinearIsometryEquiv.ofEq (halfLineCutoffSubmodule n T) (reachableSubspace hq hherm hpos hT)
        (reachableSubspace_eq_halfLineCutoffSubmodule hq hherm hpos hT).symm
          ).toContinuousLinearEquiv)

theorem WTClosureCLE_def {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    WTClosureCLE hq hherm hpos hT =
      ((LambdaTCLE hq hherm hpos T).symm.trans (WT_vL2CLE_loc hT hq)).trans
        ((zeroExtIntervalL2Equiv T).toContinuousLinearEquiv.trans
          (LinearIsometryEquiv.ofEq (halfLineCutoffSubmodule n T)
            (reachableSubspace hq hherm hpos hT)
            (reachableSubspace_eq_halfLineCutoffSubmodule hq hherm hpos hT).symm
              ).toContinuousLinearEquiv) := by
  rfl

@[simp, grind =]
theorem coe_WTClosureCLE_apply {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) (f : OuterSpaceL2 hq T) :
    ((WTClosureCLE hq hherm hpos hT f : reachableSubspace hq hherm hpos hT) : HalfLineL2 n) =
      WTExtCLM hq hherm hpos hT f := by
  rw [WTClosureCLE_def]
  simp only [ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_ofEq_apply, coe_zeroExtIntervalL2Equiv_apply, WTExtCLM_apply,
    WT_vExtCLM_apply]

theorem coe_WTClosureCLE_LambdaTCLE {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) (g : IntervalL2 n T) :
    ((WTClosureCLE hq hherm hpos hT (LambdaTCLE hq hherm hpos T g) :
        reachableSubspace hq hherm hpos hT) : HalfLineL2 n) =
      zeroExtIntervalL2 T (WT_vL2CLE_loc hT hq g) := by
  rw [coe_WTClosureCLE_apply, WTExtCLM_LambdaTCLE, WT_vExtCLM_apply]

/-- **Corollary 1** (`main.tex:679-681`):
1. For every finite-horizon smooth control `IsSmoothControlOn T fv`, setting
   $f = \Lambda^T f_{\mathrm{v}}$ makes `uBetaVec q fv` the unique solution of the abstract
   system $\alpha^T$ (`IsAlphaSolutionOn`), and `WOp` maps $f$ to `uBetaVec q fv T`.
2. The unbounded control operator `WOp` is closable with everywhere-defined closure matching
   the continuous linear isomorphism `WTClosureCLE : OuterSpaceL2 hq T ≃L[ℂ] reachableSubspace`.
3. `WTClosureCLE` intertwines $\Lambda^T$ with zero-extended `WT_vL2CLE_loc`.
4. The reachable subspace $\mathcal{U}^T$ equals `halfLineCutoffSubmodule n T`
   ($L^2((0,T); \mathbb{C}^n)$ inside `HalfLineL2 n`), and whenever `q` is also in
   $L^2([0,T]; \mathbb{M}^n_{\mathbb{C}})$, `WT_vL2CLE_loc` coincides with `WT_vL2CLE`. -/
theorem corollary_1 {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
    {T : ℝ} (hT : 0 < T) :
    (∀ (fv : ℝ → Vec n) (hfv : IsSmoothControlOn T fv),
      let f : ℝ → kerLMax hq := fun t ↦ lambdaCLE hq hherm hpos (fv t)
      IsAlphaSolutionOn hq hherm hpos T f (uBetaVec q fv) ∧
      (∀ u : ℝ → HalfLineL2 n, IsAlphaSolutionOn hq hherm hpos T f u →
        ∀ t ∈ Icc 0 T, u t = uBetaVec q fv t) ∧
      ∃ hf : LambdaTCLE hq hherm hpos T ((memLp_of_isSmoothControlOn T hfv).toLp fv) ∈
          (WOp hq hherm hpos hT).domain,
        WOp hq hherm hpos hT
          ⟨LambdaTCLE hq hherm hpos T ((memLp_of_isSmoothControlOn T hfv).toLp fv), hf⟩ =
          uBetaVec q fv T) ∧
    ((WOp hq hherm hpos hT).IsClosable ∧
      (WOp hq hherm hpos hT).closure.domain = ⊤ ∧
      ∀ (f : OuterSpaceL2 hq T) (hf : f ∈ (WOp hq hherm hpos hT).closure.domain),
        (WOp hq hherm hpos hT).closure ⟨f, hf⟩ =
          (WTClosureCLE hq hherm hpos hT f : HalfLineL2 n)) ∧
    (∀ g : IntervalL2 n T,
      (WTClosureCLE hq hherm hpos hT (LambdaTCLE hq hherm hpos T g) : HalfLineL2 n) =
        zeroExtIntervalL2 T (WT_vL2CLE_loc hT hq g)) ∧
    reachableSubspace hq hherm hpos hT = halfLineCutoffSubmodule n T ∧
    (∀ hq2 : IsL2PotentialOn T q, WT_vL2CLE_loc hT hq = WT_vL2CLE hT hq2) := by
  refine ⟨fun fv hfv ↦ ?_, ?_, fun g ↦ coe_WTClosureCLE_LambdaTCLE hq hherm hpos hT g,
    reachableSubspace_eq_halfLineCutoffSubmodule hq hherm hpos hT,
    fun hq2 ↦ WT_vL2CLE_loc_eq_WT_vL2CLE hT hq hq2⟩
  · refine ⟨(isAlphaSolutionOn_uBetaVec_on hq hherm hpos hT hfv (fun _ _ ↦ rfl)).1,
      (isAlphaSolutionOn_uBetaVec_on hq hherm hpos hT hfv (fun _ _ ↦ rfl)).2,
      (WOp_apply_eq_uBetaVec hq hherm hpos hT hfv).imp fun hf h ↦ h.1⟩
  · refine ⟨WOp_isClosable hq hherm hpos hT, WOp_closure_domain hq hherm hpos hT, fun f hf ↦ ?_⟩
    simp only [WOp_closure_apply, coe_WTClosureCLE_apply]

/-- Specialization of `corollary_1` to globally smooth controls `IsSmoothControl fv`. -/
theorem corollary_1_isSmoothControl {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (hpos : IsPositiveDefiniteL0 hq) {T : ℝ} (hT : 0 < T)
    {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) :
    let f : ℝ → kerLMax hq := fun t ↦ lambdaCLE hq hherm hpos (fv t)
    IsAlphaSolutionOn hq hherm hpos T f (uBetaVec q fv) ∧
    (∀ u : ℝ → HalfLineL2 n, IsAlphaSolutionOn hq hherm hpos T f u →
      ∀ t ∈ Icc 0 T, u t = uBetaVec q fv t) :=
  isAlphaSolutionOn_uBetaVec hq hherm hpos hT hfv

/-! ### 3. Intended-Domain Joint Non-Vacuity Witness -/

private lemma e0_ne_zero {n : ℕ} (hn : 0 < n) :
    (EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ) : Vec n) ≠ 0 :=
  fun hz ↦ by simpa using congrArg norm hz

private lemma isPositiveDefiniteL0_of_ge_one {n : ℕ} {q : ℝ → Mat n} {φ : ℝ → ℝ}
    (hq : IsLocallySummablePotential q) (hφ : ∀ x ≥ 0, (1 : ℝ) ≤ φ x)
    (hq_eq : ∀ x, q x = ((φ x : ℝ) : ℂ) • (1 : Mat n)) : IsPositiveDefiniteL0 hq := by
  rw [isPositiveDefiniteL0_iff_LMinOp]
  refine ⟨1, zero_lt_one, ?_⟩
  rw [LinearPMap.hasLowerBound_def]
  intro u
  rcases (by simpa only [LMinOp_domain] using u.2 : (u : HalfLineL2 n) ∈ minDomain hq) with
    ⟨hu, a, b, ha, hab, hv⟩
  have hb := ha.le.trans hab.le
  let uMax : (LMaxOp hq).domain := ⟨(u : HalfLineL2 n), hu⟩
  let y := maxRep uMax
  let y' := maxRepDeriv uMax
  let g : ℝ → Vec n := LMaxOp hq uMax
  have hioi : ∀ f : ℝ → Vec n, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      x ∉ Ioo 0 b → y x = 0 ∨ f x = 0 := fun _ ↦ (ae_restrict_mem measurableSet_Ioi).mono
    fun x hx hnot ↦ Or.inl (hv x hx.le fun h ↦ hnot ⟨ha.trans h.1, h.2⟩)
  have hw21 := (isCarathODESolHalfLine_maxRep uMax b hb).hasClassicalW21DerivsOn hq le_rfl
    ((integrableOn_Icc_of_halfLineL2 (LMaxOp hq uMax) le_rfl).mono_set Ioo_subset_Icc_self)
  have henergy := energy_identity_Icc_re hq le_rfl hw21 (hv 0 le_rfl fun h ↦ not_lt.mpr ha.le h.1)
    (hv b hb fun h ↦ not_lt.mpr le_rfl h.2)
  simp only [neg_sub, sub_add_cancel] at henergy
  have hinner_L : ⟪(u : HalfLineL2 n), LMinOp hq u⟫_ℂ = ∫ x in (0 : ℝ)..b, ⟪y x, g x⟫_ℂ := by
    rw [LMinOp_apply]
    exact inner_halfLineL2_eq_intervalIntegral le_rfl hb (ae_eq_maxRep uMax)
      EventuallyEq.rfl (hioi g)
  have hnorm_eq : ‖(u : HalfLineL2 n)‖ ^ 2 = ∫ x in (0 : ℝ)..b, ‖y x‖ ^ 2 := by
    rw [show ‖(u : HalfLineL2 n)‖ ^ 2 = (⟪(u : HalfLineL2 n), (u : HalfLineL2 n)⟫_ℂ).re by
        simpa only [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm,
      inner_halfLineL2_eq_intervalIntegral le_rfl hb (ae_eq_maxRep uMax)
        (ae_eq_maxRep uMax) (hioi y),
      show ∫ x in (0 : ℝ)..b, ⟪y x, y x⟫_ℂ = ∫ x in (0 : ℝ)..b, ((‖y x‖ ^ 2 : ℝ) : ℂ) from
        intervalIntegral.integral_congr fun x _ ↦ Complex.ext (by simp) (by simp),
      intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hq_y := integrableOn_qCLM_maxRep uMax le_rfl hb
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw21.2.1
  have hq_int : IntegrableOn (fun x ↦ ⟪y x, qCLM q x (y x)⟫_ℂ) (Icc 0 b) volume :=
    (hq_y.norm.const_mul (max M 0)).mono' (continuous_inner.comp_aestronglyMeasurable
      ((hw21.2.1.aestronglyMeasurable measurableSet_Icc).prodMk hq_y.aestronglyMeasurable))
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _)))
  have h2 : IntervalIntegrable (fun x ↦ (⟪y x, qCLM q x (y x)⟫_ℂ).re) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr (by simpa using hq_int.re)
  have hmono : ∫ x in (0 : ℝ)..b, ‖y x‖ ^ 2 ≤
      ∫ x in (0 : ℝ)..b, ‖y' x‖ ^ 2 + (⟪y x, qCLM q x (y x)⟫_ℂ).re :=
    intervalIntegral.integral_mono_on hb ((hw21.2.1.norm.pow 2).intervalIntegrable_of_Icc hb)
      (((hw21.2.2.1.norm.pow 2).intervalIntegrable_of_Icc hb).add h2) fun x hx ↦ by
        have hqxy : qCLM q x (y x) = ((φ x : ℝ) : ℂ) • y x := by
          rw [qCLM_apply, hq_eq x, map_smul, map_one]
          rfl
        have hre : (⟪y x, y x⟫_ℂ).re = ‖y x‖ ^ 2 := by
          simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (y x)
        simp only [hqxy, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hre]
        nlinarith [sq_nonneg ‖y' x‖, sq_nonneg ‖y x‖, hφ x hx.1]
  simpa only [RCLike.re_to_complex, one_mul, hnorm_eq, hinner_L, henergy, y, y', g] using hmono

private def nonvacuityPotential (n : ℕ) (x : ℝ) : Mat n :=
  ((1 + max x 0 : ℝ) : ℂ) • (1 : Mat n)

private def nonvacuityBump (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * (t - 1 / 4)) * Real.smoothTransition (4 * (7 / 4 - t))

private def nonvacuityControl {n : ℕ} (hn : 0 < n) (t : ℝ) : Vec n :=
  (nonvacuityBump t : ℂ) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)

private lemma contDiff_nonvacuityBump : ContDiff ℝ (⊤ : ℕ∞) nonvacuityBump := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.smoothTransition (4 * (t - 1 / 4))) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.smoothTransition (4 * (7 / 4 - t))) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))
  exact h1.mul h2

private lemma contDiff_nonvacuityControl {n : ℕ} (hn : 0 < n) :
    ContDiff ℝ (⊤ : ℕ∞) (nonvacuityControl hn) :=
  (Complex.ofRealCLM.contDiff.comp contDiff_nonvacuityBump).smul contDiff_const

/-- **Intended-domain joint non-vacuity witness** (`n ≥ 1`):
constructs a non-constant Hermitian potential $q(x) = (1 + \max(x, 0)) I$, horizon $T = 2$,
nonzero smooth control $f_{\mathrm{v}}$ supported in $[1/4, 7/4]$, and $\mathcal{H}^2([0, 2];
\mathbb{C}^n)$ witness `uH2`, jointly inhabiting all standing hypotheses and producing nontrivial
nonzero objects across Theorem 1 (`theorem_solution`), Lemma 3 (`lemma_3`), Theorem 2
(`theorem_2`), Theorem 3 (`theorem_isomorphism`), and Corollary 1 (`corollary_1`). -/
theorem joint_nonvacuity_witness {n : ℕ} (hn : 0 < n) :
    ∃ (q : ℝ → Mat n) (hq : IsLocallySummablePotential q) (hq2 : IsL2PotentialOn 2 q)
      (hherm : IsHermitianPotential q) (hpos : IsPositiveDefiniteL0 hq)
      (fv : ℝ → Vec n) (hfv : IsSmoothControl fv) (uH2 : IntervalH2 n 2),
      let hT : (0 : ℝ) < 2 := by norm_num
      q 1 ≠ q 0 ∧
      fv 1 ≠ 0 ∧
      uBeta q fv 0 1 = fv 1 ∧
      uBetaVec q fv 2 ≠ 0 ∧
      HasDerivAt (uBetaVec q fv) (uBetaVec q (deriv (zeroExtendHalfLine fv)) 1) 1 ∧
      IsAlphaVSolutionOn hq 2 fv (uBetaVec q fv) ∧
      IsAlphaSolutionOn hq hherm hpos 2 (fun t ↦ lambdaCLE hq hherm hpos (fv t))
        (uBetaVec q fv) ∧
      IntervalH2.valL n 2 uH2 ≠ 0 ∧
      WT_vH2CLE hT hq2 uH2 ≠ 0 ∧
      ((WTClosureCLE hq hherm hpos hT
        (LambdaTCLE hq hherm hpos 2
          ((memLp_of_isSmoothControlOn 2 (hfv.isSmoothControlOn 2)).toLp fv)) :
        reachableSubspace hq hherm hpos hT) : HalfLineL2 n) = uBetaVec q fv 2 := by
  have hT : (0 : ℝ) < 2 := by norm_num
  let q : ℝ → Mat n := nonvacuityPotential n
  have hq_clm : ∀ x : ℝ, qCLM q x = ((1 + max x 0 : ℝ) : ℂ) • (1 : OpMat n) := fun x ↦ by
    ext v
    simp [q, nonvacuityPotential]
  have hq_cont : Continuous (qCLM q) := by
    rw [show qCLM q = fun x : ℝ ↦ ((1 + max x 0 : ℝ) : ℂ) • (1 : OpMat n) from funext hq_clm]
    exact (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_id.max continuous_const))).smul continuous_const
  have hq : IsLocallySummablePotential q := fun _ _ ↦ hq_cont.continuousOn.integrableOn_Icc
  have hq2 : IsL2PotentialOn 2 q := (isL2PotentialOn_iff 2 q).mpr <| by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 2)) := ⟨by simp⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont.continuousOn
    exact MemLp.of_bound hq_cont.aestronglyMeasurable M
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hM x (Ioo_subset_Icc_self hx))
  have hherm : IsHermitianPotential q :=
    Eventually.of_forall fun x ↦ by simp [q, nonvacuityPotential, Matrix.IsHermitian]
  have hpos : IsPositiveDefiniteL0 hq :=
    isPositiveDefiniteL0_of_ge_one hq (fun x _ ↦ by linarith [le_max_right x 0]) fun _ ↦ rfl
  have hq_nonconst : q 1 ≠ q 0 := by
    intro heq
    have h00 := congrArg (fun M : Mat n ↦ (M ⟨0, hn⟩ ⟨0, hn⟩).re) heq
    simp [q, nonvacuityPotential] at h00
  let fv : ℝ → Vec n := nonvacuityControl hn
  have hfv_cd : ContDiff ℝ (⊤ : ℕ∞) fv := contDiff_nonvacuityControl hn
  have hfv : IsSmoothControl fv := by
    refine ⟨hfv_cd.contDiffOn, 1 / 4, by norm_num, fun t ht ↦ ?_⟩
    have hle : 4 * (t - 1 / 4) ≤ 0 := by linarith [ht.2]
    dsimp only [fv, nonvacuityControl, nonvacuityBump]
    rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul, Complex.ofReal_zero, zero_smul]
  have hfv_1 : fv 1 = EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ) := by
    have ha : (1 : ℝ) ≤ 4 * ((1 : ℝ) - 1 / 4) := by norm_num
    have hb : (1 : ℝ) ≤ 4 * (7 / 4 - (1 : ℝ)) := by norm_num
    dsimp only [fv, nonvacuityControl, nonvacuityBump]
    rw [Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.one_of_one_le hb,
      mul_one, Complex.ofReal_one, one_smul]
  have hfv_1_ne : fv 1 ≠ 0 := by
    rw [hfv_1]
    exact e0_ne_zero hn
  have hfv_cont : Continuous fv := hfv_cd.continuous
  have hfv'_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv fv) := (contDiff_infty_iff_deriv.mp hfv_cd).2
  have hfv'_cont : Continuous (deriv fv) := hfv'_cd.continuous
  have hfv''_cont : Continuous (deriv (deriv fv)) :=
    (contDiff_infty_iff_deriv.mp hfv'_cd).2.continuous
  have hmem_fv : MemLp fv 2 (volume.restrict (Ioo (0 : ℝ) 2)) :=
    memLp_of_isSmoothControlOn 2 (hfv.isSmoothControlOn 2)
  have hmem_fv'' : MemLp (deriv (deriv fv)) 2 (volume.restrict (Ioo (0 : ℝ) 2)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 2)) := ⟨by simp⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfv''_cont.continuousOn
    exact MemLp.of_bound hfv''_cont.aestronglyMeasurable M
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hM x (Ioo_subset_Icc_self hx))
  let g₀ : C(Icc (0 : ℝ) 2, Vec n) := ⟨fun s : Icc (0 : ℝ) 2 ↦ fv s.1,
    hfv_cont.comp continuous_subtype_val⟩
  let g₁ : C(Icc (0 : ℝ) 2, Vec n) := ⟨fun s : Icc (0 : ℝ) 2 ↦ deriv fv s.1,
    hfv'_cont.comp continuous_subtype_val⟩
  let uH2 : IntervalH2 n 2 := IntervalH2.ofContinuousFTC_projIcc hT.le g₀ g₁
    (hmem_fv''.toLp (deriv (deriv fv)))
    (fun x hx ↦ by
      have hcongr : ∫ s in (0 : ℝ)..x, g₁ (Set.projIcc 0 2 hT.le s) =
          ∫ s in (0 : ℝ)..x, deriv fv s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hx.1] at hs
          have hsIcc : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans hx.2⟩
          change deriv fv (Set.projIcc 0 2 hT.le s : ℝ) = deriv fv s
          rw [Set.projIcc_of_mem hT.le hsIcc]
      rw [hcongr]
      have hd : ∀ s ∈ uIcc (0 : ℝ) x, HasDerivAt fv (deriv fv s) s :=
        fun s _ ↦ (hfv_cd.differentiable (by simp) s).hasDerivAt
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hfv'_cont.intervalIntegrable 0 x)).symm)
    (fun x hx ↦ by
      have hneT : ∀ᵐ s : ℝ, s ≠ 2 := ae_iff.mpr (by simp)
      have hae_ii : ∀ᵐ s : ℝ, s ∈ Ι (0 : ℝ) x →
          (hmem_fv''.toLp (deriv (deriv fv)) : ℝ → Vec n) s = deriv (deriv fv) s := by
        have hIoo := (ae_restrict_iff' measurableSet_Ioo).mp hmem_fv''.coeFn_toLp
        filter_upwards [hIoo, hneT] with s hs hsT hmem
        rw [uIoc_of_le hx.1] at hmem
        exact hs ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans hx.2) hsT⟩
      rw [intervalIntegral.integral_congr_ae hae_ii]
      have hd : ∀ s ∈ uIcc (0 : ℝ) x, HasDerivAt (deriv fv) (deriv (deriv fv) s) s :=
        fun s _ ↦ (hfv'_cd.differentiable (by simp) s).hasDerivAt
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hfv''_cont.intervalIntegrable 0 x)).symm)
  have huH2_val : IntervalH2.valL n 2 uH2 = hmem_fv.toLp fv := by
    rw [IntervalH2.valL_ofContinuousFTC_projIcc]
    apply Lp.ext
    filter_upwards [MeasureTheory.coeFn_continuousMapIccToLpL (𝕜 := ℂ) hT.le g₀,
      hmem_fv.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
    rw [hx1, hx2]
    change fv (Set.projIcc 0 2 hT.le x : ℝ) = fv x
    rw [Set.projIcc_of_mem hT.le (Ioo_subset_Icc_self hmem)]
  have hfvLp_ne : hmem_fv.toLp fv ≠ 0 := by
    intro h0
    have hae0 : fv =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] 0 := by
      filter_upwards [hmem_fv.coeFn_toLp,
        Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioo (0 : ℝ) 2))] with x h1 h2
      rw [← h1, h0, h2]
    have hae_Icc : fv =ᵐ[volume.restrict (Icc (0 : ℝ) 2)] 0 := by
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have heq_on : EqOn fv 0 (Icc (0 : ℝ) 2) :=
      Measure.eqOn_Icc_of_ae_eq (μ := volume) hT.ne hae_Icc hfv_cont.continuousOn continuousOn_const
    exact hfv_1_ne (heq_on ⟨by norm_num, by norm_num⟩)
  have huH2_val_ne : IntervalH2.valL n 2 uH2 ≠ 0 := by
    rwa [huH2_val]
  have hWT_H2_ne : WT_vH2CLE hT hq2 uH2 ≠ 0 := by
    intro h0
    have hval0 : IntervalH2.valL n 2 (WT_vH2CLE hT hq2 uH2) = 0 := by rw [h0, map_zero]
    rw [(theorem_isomorphism hT hq2).1 uH2] at hval0
    exact huH2_val_ne ((WT_vL2CLE hT hq2).injective (hval0.trans (map_zero _).symm))
  have hsol_alpha : IsAlphaSolutionOn hq hherm hpos 2
      (fun t ↦ lambdaCLE hq hherm hpos (fv t)) (uBetaVec q fv) :=
    (isAlphaSolutionOn_uBetaVec hq hherm hpos hT hfv).1
  have huBeta_ne : uBetaVec q fv 2 ≠ 0 := by
    have hW := WOp_v_apply_eq_uBetaVec hq hT (hfv.isSmoothControlOn 2)
    dsimp only at hW
    rw [WOp_v_apply, WT_vExtCLM_apply] at hW
    rw [← hW]
    intro h0
    have h1 : WT_vL2CLE_loc hT hq (hmem_fv.toLp fv) = 0 :=
      (zeroExtIntervalL2 2).injective (h0.trans (map_zero _).symm)
    have h2 : hmem_fv.toLp fv = 0 :=
      (WT_vL2CLE_loc hT hq).injective (h1.trans (map_zero _).symm)
    exact hfvLp_ne h2
  have hWT_cl_eq :
      ((WTClosureCLE hq hherm hpos hT (LambdaTCLE hq hherm hpos 2 (hmem_fv.toLp fv)) :
        reachableSubspace hq hherm hpos hT) : HalfLineL2 n) = uBetaVec q fv 2 := by
    rw [coe_WTClosureCLE_LambdaTCLE, ← WT_vExtCLM_apply]
    have h1 := WOp_v_apply_eq_uBetaVec hq hT (hfv.isSmoothControlOn 2)
    dsimp only at h1
    rwa [WOp_v_apply] at h1
  exact ⟨q, hq, hq2, hherm, hpos, fv, hfv, uH2, hq_nonconst, hfv_1_ne,
    (theorem_solution hq hfv).2.2.1 (by norm_num), huBeta_ne, lemma_3 hq hfv 1,
    (theorem_2 hq hherm hpos hT hfv).1, hsol_alpha, huH2_val_ne, hWT_H2_ne, hWT_cl_eq⟩

end Papers.arxiv_2503_09397
