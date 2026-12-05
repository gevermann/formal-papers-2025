module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Olga Maleva, "Extreme non-differentiability of typical Lipschitz mappings",
arXiv:2504.04117, https://arxiv.org/abs/2504.04117 (published in Forum of Mathematics, Sigma 14
(2026) e93, DOI: 10.1017/fms.2026.10236). Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2504_04117.TypicalPoint

import PaperLib.Topology.Baire.BanachMazurGame
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Papers.arxiv_2504_04117.LocalJohanis
import Papers.arxiv_2504_04117.PrescribedDerivSeq
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Everywhere Extreme Non-Differentiability on $F_\sigma$ Purely Unrectifiable Sets

This file completes Section 4 of Michael Dymond and Olga Maleva, *Extreme non-differentiability of
typical Lipschitz mappings* (`arXiv:2504.04117`), establishing the second main theorem: in any
finite-dimensional real normed Borel space `X`, for any real Banach space `Y`, any separable
subspace `W ⊆ X →L[ℝ] Y`, any bounded subset `Q ⊆ X`, and any $F_\sigma$ (`IsGδ Eᶜ`) purely
`1`-unrectifiable subset `E ⊆ interior Q`, a typical mapping `f ∈ LipOneMap Q Y` satisfies
`(W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆ approxDerivSetOn Q f x` simultaneously at **every**
point `x ∈ E`.

## Main declarations

- `LipOneMap.restrictClosure`, `LipOneMap.restrictClosureEquiv`,
  `LipOneMap.approxDerivSetOn_restrictClosureEquiv`: surjective isometric restriction
  `LipOneMap (closure Q) Y ≃ᵢ LipOneMap Q Y` and invariance of `approxDerivSetOn` on `interior Q`.
- `mem_residual_single_op_approxDerivSetOn_of_isCompact_purelyUnrectifiable`: single-operator
  (`‖L‖ < 1`) Banach–Mazur residuality at every point of a compact purely `1`-unrectifiable set
  `E ⊆ interior Q` when `Q` is closed and bounded.
- `mem_residual_typical_nondiff_of_isCompact`: everywhere extreme non-differentiability on a
  compact purely `1`-unrectifiable subset `E ⊆ interior Q` of an arbitrary bounded set `Q`.
- `mem_residual_typical_nondiff`, `mem_residual_typical_nondiff_of_iUnion_isClosed`: everywhere
  extreme non-differentiability on an $F_\sigma$ (`IsGδ Eᶜ` or countable union of closed sets)
  purely `1`-unrectifiable subset `E ⊆ interior Q`.
- `planarEllTwoWitnessSet`, `exists_lipOneMap_planarEllTwo_extreme_nondiff`: concrete
  intended-domain joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` into the
  infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` over an infinite non-closed $F_\sigma$
  purely `1`-unrectifiable set.

## Source correspondence

- `td25.tex` (`arXiv:2504.04117v1`):
  - `\label{thm:typical_nondiff-dash}` (`td25.tex`, lines 230–233 and proof lines 1511–1550):
    `LipOneMap.restrictClosure`, `LipOneMap.restrictClosureEquiv`,
    `LipOneMap.approxDerivSetOn_restrictClosureEquiv`,
    `mem_residual_single_op_approxDerivSetOn_of_isCompact_purelyUnrectifiable`,
    `mem_residual_typical_nondiff_of_isCompact`, `mem_residual_typical_nondiff`,
    `mem_residual_typical_nondiff_of_iUnion_isClosed`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2504_04117

/-! ### 1. Isometric Restriction $\mathrm{Lip}_1(\overline{Q}, Y) \simeq_i \mathrm{Lip}_1(Q, Y)$ -/

namespace LipOneMap

section RestrictClosure

variable {X : Type*} [NormedAddCommGroup X]

/-- Restriction of a `1`-Lipschitz bounded continuous mapping on `closure Q` to `Q`. -/
noncomputable def restrictClosure (Q : Set X) (Y : Type*) [NormedAddCommGroup Y]
    (f : LipOneMap (closure Q) Y) : LipOneMap Q Y :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Q ↦ f ⟨x.1, subset_closure x.2⟩)
      (f.1.continuous.comp (continuous_inclusion subset_closure))
      ‖f.1‖
      (fun x ↦ BoundedContinuousFunction.norm_coe_le_norm f.1 ⟨x.1, subset_closure x.2⟩),
    LipschitzWith.mk_one fun x y ↦ f.dist_le ⟨x.1, subset_closure x.2⟩ ⟨y.1, subset_closure y.2⟩⟩

/-- Definitional unfolding of `LipOneMap.restrictClosure`. -/
theorem restrictClosure_def (Q : Set X) (Y : Type*) [NormedAddCommGroup Y]
    (f : LipOneMap (closure Q) Y) :
    restrictClosure Q Y f =
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x : Q ↦ f ⟨x.1, subset_closure x.2⟩)
          (f.1.continuous.comp (continuous_inclusion subset_closure))
          ‖f.1‖
          (fun x ↦ BoundedContinuousFunction.norm_coe_le_norm f.1 ⟨x.1, subset_closure x.2⟩),
        LipschitzWith.mk_one fun x y ↦
          f.dist_le ⟨x.1, subset_closure x.2⟩ ⟨y.1, subset_closure y.2⟩⟩ := rfl

@[simp, grind =]
theorem restrictClosure_apply {Y : Type*} [NormedAddCommGroup Y] (Q : Set X)
    (f : LipOneMap (closure Q) Y) (x : Q) :
    restrictClosure Q Y f x = f ⟨x.1, subset_closure x.2⟩ := rfl

/-- Canonical extension of `g : LipOneMap Q Y` to `closure Q` when `Y` is complete. -/
noncomputable def extendClosure {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y] (Q : Set X)
    (g : LipOneMap Q Y) : LipOneMap (closure Q) Y := by
  let s : Set (closure Q) := Subtype.val ⁻¹' Q
  have hs_dense : Dense s := fun z ↦ by
    rw [_root_.mem_closure_iff]; intro U hU hzU
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨q, hqV, hqQ⟩ := _root_.mem_closure_iff.mp z.2 V hV_open hzU
    exact ⟨⟨q, subset_closure hqQ⟩, hqV, hqQ⟩
  let g₀ : s → Y := fun z ↦ g ⟨z.1.1, z.2⟩
  have hg₀_uc : UniformContinuous g₀ :=
    (LipschitzWith.mk_one fun a b ↦ g.dist_le ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩).uniformContinuous
  let gbar : closure Q → Y := hs_dense.extend g₀
  have hgbar_cont : Continuous gbar := (hs_dense.uniformContinuous_extend hg₀_uc).continuous
  have hgbar_eq : ∀ x : Q, gbar ⟨x.1, subset_closure x.2⟩ = g x := fun x ↦
    hs_dense.extend_of_ind hg₀_uc ⟨⟨x.1, subset_closure x.2⟩, x.2⟩
  have hgbar_norm : ∀ z : closure Q, ‖gbar z‖ ≤ ‖g.1‖ := by
    have hcl : IsClosed {z : closure Q | ‖gbar z‖ ≤ ‖g.1‖} :=
      isClosed_le hgbar_cont.norm continuous_const
    have hsub : s ⊆ {z : closure Q | ‖gbar z‖ ≤ ‖g.1‖} := fun z hz ↦ by
      change ‖gbar ⟨z.1, z.2⟩‖ ≤ ‖g.1‖
      rw [hgbar_eq ⟨z.1, hz⟩]
      exact BoundedContinuousFunction.norm_coe_le_norm g.1 ⟨z.1, hz⟩
    intro z; exact hcl.closure_subset_iff.mpr hsub (hs_dense z)
  have hgbar_lip : LipschitzWith 1 gbar := LipschitzWith.mk_one fun z₁ z₂ ↦ by
    have hcl1 : ∀ a ∈ s, ∀ z : closure Q, dist (gbar a) (gbar z) ≤ dist a z := fun a ha ↦ by
      have hcl : IsClosed {z : closure Q | dist (gbar a) (gbar z) ≤ dist a z} :=
        isClosed_le (continuous_const.dist hgbar_cont) (continuous_const.dist continuous_id)
      have hsub : s ⊆ {z : closure Q | dist (gbar a) (gbar z) ≤ dist a z} := fun b hb ↦ by
        change dist (gbar ⟨a.1, a.2⟩) (gbar ⟨b.1, b.2⟩) ≤ dist a b
        rw [hgbar_eq ⟨a.1, ha⟩, hgbar_eq ⟨b.1, hb⟩]
        exact g.dist_le ⟨a.1, ha⟩ ⟨b.1, hb⟩
      exact fun z ↦ hcl.closure_subset_iff.mpr hsub (hs_dense z)
    have hcl2 : IsClosed {a : closure Q | dist (gbar a) (gbar z₂) ≤ dist a z₂} :=
      isClosed_le (hgbar_cont.dist continuous_const) (continuous_id.dist continuous_const)
    exact hcl2.closure_subset_iff.mpr (fun a ha ↦ hcl1 a ha z₂) (hs_dense z₁)
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup gbar hgbar_cont ‖g.1‖ hgbar_norm,
    hgbar_lip⟩

/-- Restricting `extendClosure Q g` back to `Q` recovers `g`. -/
@[simp]
theorem restrictClosure_extendClosure {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y]
    (Q : Set X) (g : LipOneMap Q Y) :
    restrictClosure Q Y (extendClosure Q g) = g := by
  ext x
  let s : Set (closure Q) := Subtype.val ⁻¹' Q
  have hs_dense : Dense s := fun z ↦ by
    rw [_root_.mem_closure_iff]; intro U hU hzU
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨q, hqV, hqQ⟩ := _root_.mem_closure_iff.mp z.2 V hV_open hzU
    exact ⟨⟨q, subset_closure hqQ⟩, hqV, hqQ⟩
  let g₀ : s → Y := fun z ↦ g ⟨z.1.1, z.2⟩
  have hg₀_uc : UniformContinuous g₀ :=
    (LipschitzWith.mk_one fun a b ↦ g.dist_le ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩).uniformContinuous
  exact hs_dense.extend_of_ind hg₀_uc ⟨⟨x.1, subset_closure x.2⟩, x.2⟩

/-- Restriction from `LipOneMap (closure Q) Y` to `LipOneMap Q Y` is an isometry. -/
theorem isometry_restrictClosure (Q : Set X) (Y : Type*) [NormedAddCommGroup Y] :
    Isometry (restrictClosure Q Y) := by
  refine Isometry.of_dist_eq fun f₁ f₂ ↦ le_antisymm ?_ ?_
  · refine (dist_le_iff dist_nonneg).mpr fun x ↦ ?_
    simpa [restrictClosure_apply] using
      norm_sub_apply_le_dist f₁ f₂ ⟨x.1, subset_closure x.2⟩
  · refine (dist_le_iff dist_nonneg).mpr fun z ↦ ?_
    let s : Set (closure Q) := Subtype.val ⁻¹' Q
    have hs_dense : Dense s := fun w ↦ by
      rw [_root_.mem_closure_iff]; intro U hU hwU
      obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
      obtain ⟨q, hqV, hqQ⟩ := _root_.mem_closure_iff.mp w.2 V hV_open hwU
      exact ⟨⟨q, subset_closure hqQ⟩, hqV, hqQ⟩
    have hcl : IsClosed {w : closure Q |
        ‖f₁ w - f₂ w‖ ≤ dist (restrictClosure Q Y f₁) (restrictClosure Q Y f₂)} :=
      isClosed_le ((f₁.1.continuous.sub f₂.1.continuous).norm) continuous_const
    refine hcl.closure_subset_iff.mpr (fun w hw ↦ ?_) (hs_dense z)
    simpa [restrictClosure_apply] using
      norm_sub_apply_le_dist (restrictClosure Q Y f₁) (restrictClosure Q Y f₂) ⟨w.1, hw⟩

/-- When `Y` is a Banach space, restriction from `closure Q` to `Q` is a surjective isometry
between `LipOneMap (closure Q) Y` and `LipOneMap Q Y`. -/
noncomputable def restrictClosureEquiv (Q : Set X) (Y : Type*)
    [NormedAddCommGroup Y] [CompleteSpace Y] :
    LipOneMap (closure Q) Y ≃ᵢ LipOneMap Q Y where
  toFun := restrictClosure Q Y
  invFun := extendClosure Q
  left_inv f := (isometry_restrictClosure Q Y).injective
    (restrictClosure_extendClosure Q (restrictClosure Q Y f))
  right_inv := restrictClosure_extendClosure Q
  isometry_toFun := isometry_restrictClosure Q Y

/-- Definitional unfolding of `LipOneMap.restrictClosureEquiv`. -/
theorem restrictClosureEquiv_def (Q : Set X) (Y : Type*)
    [NormedAddCommGroup Y] [CompleteSpace Y] :
    (restrictClosureEquiv Q Y : LipOneMap (closure Q) Y → LipOneMap Q Y) =
      restrictClosure Q Y := rfl

@[simp, grind =]
theorem restrictClosureEquiv_apply {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y] (Q : Set X)
    (f : LipOneMap (closure Q) Y) (x : Q) :
    restrictClosureEquiv Q Y f x = f ⟨x.1, subset_closure x.2⟩ := rfl

/-- At every interior point `x ∈ interior Q`, restricting `f : LipOneMap (closure Q) Y` to `Q`
leaves `approxDerivSetOn` unchanged. -/
theorem approxDerivSetOn_restrictClosureEquiv {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Q : Set X} (f : LipOneMap (closure Q) Y) {x : X} (hx : x ∈ interior Q) :
    approxDerivSetOn Q (restrictClosureEquiv Q Y f) x = approxDerivSetOn (closure Q) f x := by
  rw [approxDerivSetOn_def, approxDerivSetOn_def]
  refine approxDerivSet_congr_nhds ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  have h1 : Function.extend Subtype.val (⇑(restrictClosureEquiv Q Y f)) 0 y =
      f ⟨y, subset_closure hy⟩ := by
    simpa using Subtype.val_injective.extend_apply (⇑(restrictClosureEquiv Q Y f)) 0 ⟨y, hy⟩
  have h2 : Function.extend Subtype.val (⇑f) 0 y = f ⟨y, subset_closure hy⟩ := by
    simpa using Subtype.val_injective.extend_apply (⇑f) 0 ⟨y, subset_closure hy⟩
  rw [h1, h2]

end RestrictClosure

end LipOneMap

/-! ### 2. Single-Operator Banach–Mazur Strategy on Compact Purely Unrectifiable Sets -/

section CompactPurelyUnrectifiableCase

private lemma exists_bmgame_round_ball {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Q E : Set X} (hQ_closed : IsClosed Q) (hQ_bdd : Bornology.IsBounded Q)
    (hE : E ⊆ interior Q)
    (hE_comp : IsCompact E) (hE_pu : MeasureTheory.PurelyUnrectifiable 1 E)
    {L : X →L[ℝ] Y} (hL : ‖L‖ < 1)
    (k : ℕ) (fk : LipOneMap Q Y) {rk : ℝ} (hrk : 0 < rk) :
    ∃ (gk : LipOneMap Q Y) (dk : ℝ),
      0 < dk ∧
      Metric.ball gk dk ⊆ Metric.ball fk rk ∧
      Metric.closedBall gk dk ⊆ Metric.ball fk rk ∧
      dk ≤ (1 / 2 : ℝ) ^ (k + 1) ∧
      ∃ ηk δk : ℝ, 0 < ηk ∧ ηk ≤ (1 / 2 : ℝ) ^ (k + 1) ∧
        0 < δk ∧ δk < ηk ∧
        (∀ x ∈ E, Metric.closedBall x δk ⊆ Q) ∧
        ∀ h : LipOneMap Q Y, dist h gk < dk →
          ∀ x (hx : x ∈ E) (hsub : Metric.closedBall x δk ⊆ Q)
            (u : X) (hu : u ∈ Metric.closedBall (0 : X) δk),
              ‖h ⟨x + u, hsub (by simpa [_root_.dist_eq_norm] using hu)⟩ -
                h ⟨x, interior_subset (hE hx)⟩ - L u‖ ≤ ηk * δk := by
  let M : ℝ := max ‖fk.1‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε₀ : ℝ := min (1 / 2) (rk / (4 * M))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le_half : ε₀ ≤ 1 / 2 := min_le_left _ _
  have hε₀_le_rk : ε₀ * M ≤ rk / 4 := by
    have hle : ε₀ ≤ rk / (4 * M) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right hle hM_pos.le).trans_eq
      (by field_simp [hM_pos.ne'])
  let q : ℝ := 1 - ε₀
  have hq_nn : 0 ≤ q := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  let fk_ext : X → Y := Function.extend Subtype.val (⇑fk) 0
  have hfk_ext_eq : ∀ z : Q, fk_ext z.1 = fk z :=
    fun z ↦ Subtype.val_injective.extend_apply (⇑fk) 0 z
  let f₁ : X → Y := fun x ↦ q • fk_ext x
  let K₁ : ℝ≥0 := ⟨q, hq_nn⟩
  have hf₁_lip : LipschitzOnWith K₁ f₁ Q :=
    lipschitzOnWith_iff_norm_sub_le.mpr fun a ha b hb ↦ by
      dsimp only [f₁, K₁]
      rw [hfk_ext_eq ⟨a, ha⟩, hfk_ext_eq ⟨b, hb⟩, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hq_nn]
      exact mul_le_mul_of_nonneg_left (fk.norm_sub_le ⟨a, ha⟩ ⟨b, hb⟩) hq_nn
  have hf₁_dist : ∀ z : Q, ‖f₁ z.1 - fk z‖ ≤ rk / 4 := fun z ↦ by
    have heq : f₁ z.1 - fk z = -(ε₀ • fk z) := by
      dsimp [f₁, q]; rw [hfk_ext_eq z, sub_smul, one_smul]; abel
    have hnorm_fk : ‖fk z‖ ≤ M :=
      (BoundedContinuousFunction.norm_coe_le_norm fk.1 z).trans (le_max_left _ _)
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hε₀_pos.le]
    exact (mul_le_mul_of_nonneg_left hnorm_fk hε₀_pos.le).trans hε₀_le_rk
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hE_comp.exists_cthickening_subset_open isOpen_interior hE
  have hr₀_Q : Metric.thickening r₀ E ⊆ Q :=
    (Metric.thickening_subset_cthickening r₀ E).trans (hr₀_sub.trans interior_subset)
  let ρ : ℝ := r₀ / 2
  have hρ_pos : 0 < ρ := half_pos hr₀_pos
  have hρ_lt : ρ < r₀ := half_lt_self hr₀_pos
  let ε_sm : ℝ := min ((1 - q) / 2) (rk / 4)
  have hε_sm_pos : 0 < ε_sm := lt_min (by linarith) (by positivity)
  obtain ⟨f₂, hf₂_lip, hf₂_C1, _, hf₂_err⟩ :=
    exists_contDiffOn_around_set_of_lipschitzOnWith hρ_pos hρ_lt hr₀_Q hf₁_lip hε_sm_pos
  let K₂ : ℝ≥0 := K₁ + ⟨ε_sm, hε_sm_pos.le⟩
  have hK₂_lt1 : (K₂ : ℝ) < 1 := by
    change q + ε_sm < 1
    linarith [min_le_left ((1 - q) / 2) (rk / 4)]
  have hf₂_dist : ∀ z : Q, ‖f₂ z.1 - fk z‖ ≤ rk / 2 := fun z ↦ by
    have hsp : f₂ z.1 - fk z = (f₂ z.1 - f₁ z.1) + (f₁ z.1 - fk z) := by abel
    calc ‖f₂ z.1 - fk z‖
        ≤ ‖f₂ z.1 - f₁ z.1‖ + ‖f₁ z.1 - fk z‖ := by rw [hsp]; exact norm_add_le _ _
      _ ≤ ε_sm + rk / 4 := add_le_add (hf₂_err z.1 z.2) (hf₁_dist z)
      _ ≤ rk / 4 + rk / 4 := add_le_add_left (min_le_right _ _) _
      _ = rk / 2 := by ring
  let H : Set X := Metric.thickening ρ E
  have hH_open : IsOpen H := Metric.isOpen_thickening
  have hEH : E ⊆ H := Metric.self_subset_thickening hρ_pos E
  have hHQ : H ⊆ Q := (Metric.thickening_mono hρ_lt.le E).trans hr₀_Q
  let ηk : ℝ := min ((1 / 2 : ℝ) ^ (k + 1)) (rk / 4)
  have hηk_pos : 0 < ηk := lt_min (by positivity) (by positivity)
  have hηk_le_pow : ηk ≤ (1 / 2 : ℝ) ^ (k + 1) := min_le_left _ _
  have hηk_le_rk : ηk ≤ rk / 4 := min_le_right _ _
  obtain ⟨U, g_raw, δk, _, hEU, hUH, hg_raw_lip, _, ⟨hδk_pos, hδk_lt⟩, hg_dist_f₂,
      hδk_memU, hδk_slopes⟩ :=
    exists_bmgame_step hEH hHQ hE_comp hE_pu hH_open hQ_closed hf₂_lip hK₂_lt1 hf₂_C1 hL hηk_pos
  let gk : LipOneMap Q Y := LipOneMap.ofLipschitzOnWith hQ_bdd g_raw hg_raw_lip
  have hgk_dist_fk : dist gk fk ≤ 3 * rk / 4 := by
    refine (LipOneMap.dist_le_iff (by positivity)).mpr fun z ↦ ?_
    rw [LipOneMap.ofLipschitzOnWith_apply]
    have hsp : g_raw z.1 - fk z = (g_raw z.1 - f₂ z.1) + (f₂ z.1 - fk z) := by abel
    calc ‖g_raw z.1 - fk z‖
        ≤ ‖g_raw z.1 - f₂ z.1‖ + ‖f₂ z.1 - fk z‖ := by rw [hsp]; exact norm_add_le _ _
      _ ≤ ηk + rk / 2 := add_le_add (hg_dist_f₂ z.1 z.2) (hf₂_dist z)
      _ ≤ rk / 4 + rk / 2 := add_le_add_left hηk_le_rk _
      _ = 3 * rk / 4 := by ring
  let dk : ℝ := min (ηk * δk / 8) (rk / 8)
  have hdk_pos : 0 < dk := lt_min (by positivity) (by positivity)
  have hdk_cb_sub : Metric.closedBall gk dk ⊆ Metric.ball fk rk := fun h hh ↦ by
    rw [Metric.mem_ball]
    have hhg : dist h gk ≤ rk / 8 := (Metric.mem_closedBall.mp hh).trans (min_le_right _ _)
    linarith [dist_triangle h gk fk]
  have hdk_le_pow : dk ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    have hδk_le1 : δk ≤ 1 := hδk_lt.le.trans (hηk_le_pow.trans
      (pow_le_one₀ (by norm_num) (by norm_num)))
    have h1 : dk ≤ ηk * δk / 8 := min_le_left _ _
    have h2 : ηk * δk ≤ ηk * 1 := mul_le_mul_of_nonneg_left hδk_le1 hηk_pos.le
    linarith
  have hball_Q : ∀ x ∈ E, Metric.closedBall x δk ⊆ Q := fun x hxE z hz ↦ by
    have hnorm : ‖z - x‖ ≤ δk := by simpa [Metric.mem_closedBall, _root_.dist_eq_norm] using hz
    have hmemU : x + (z - x) ∈ U := hδk_memU x hxE (z - x) hnorm
    rw [add_sub_cancel] at hmemU
    exact hHQ (hUH hmemU)
  refine ⟨gk, dk, hdk_pos, Metric.ball_subset_closedBall.trans hdk_cb_sub, hdk_cb_sub,
    hdk_le_pow, ηk, δk, hηk_pos, hηk_le_pow, hδk_pos, hδk_lt, hball_Q,
    fun h hh x hxE hsub u hu ↦ ?_⟩
  let h_ext : X → Y := Function.extend Subtype.val (⇑h) 0
  have hh_ext_eq : ∀ z : Q, h_ext z.1 = h z :=
    fun z ↦ Subtype.val_injective.extend_apply (⇑h) 0 z
  have hh_close : ∀ z ∈ Q, ‖h_ext z - g_raw z‖ ≤ ηk * δk / 8 := fun z hz ↦ by
    rw [hh_ext_eq ⟨z, hz⟩, ← LipOneMap.ofLipschitzOnWith_apply hQ_bdd g_raw hg_raw_lip ⟨z, hz⟩]
    exact (LipOneMap.norm_sub_apply_le_dist h gk ⟨z, hz⟩).trans
      (hh.le.trans (min_le_left _ _))
  have hu_norm : ‖u‖ ≤ δk := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hsl := hδk_slopes h_ext hh_close x hxE u hu_norm
  rwa [hh_ext_eq ⟨x + u, hsub (by simpa [_root_.dist_eq_norm] using hu)⟩,
    hh_ext_eq ⟨x, interior_subset (hE hxE)⟩] at hsl

/-- For a closed bounded subset `Q ⊆ X`, a compact purely `1`-unrectifiable subset
`E ⊆ interior Q`, and a continuous linear operator `L : X →L[ℝ] Y` with `‖L‖ < 1`, the set of
`f ∈ LipOneMap Q Y` satisfying `L ∈ approxDerivSetOn Q f x` at every `x ∈ E` is residual in
`LipOneMap Q Y`. -/
theorem mem_residual_single_op_approxDerivSetOn_of_isCompact_purelyUnrectifiable
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Q E : Set X} (hQ_closed : IsClosed Q) (hQ_bdd : Bornology.IsBounded Q)
    (hE : E ⊆ interior Q) (hE_comp : IsCompact E)
    (hE_pu : MeasureTheory.PurelyUnrectifiable 1 E) {L : X →L[ℝ] Y} (hL : ‖L‖ < 1) :
    {f : LipOneMap Q Y | ∀ x ∈ E, L ∈ approxDerivSetOn Q f x} ∈ residual (LipOneMap Q Y) := by
  rcases E.eq_empty_or_nonempty with rfl | _
  · refine Filter.mem_of_superset Filter.univ_mem fun f _ x hx ↦ hx.elim
  let P : ℕ → LipOneMap Q Y → ℝ → LipOneMap Q Y → ℝ → Prop := fun k fk rk gk dk ↦
    Metric.closedBall gk dk ⊆ Metric.ball fk rk ∧
    dk ≤ (1 / 2 : ℝ) ^ (k + 1) ∧
    ∃ ηk δk : ℝ, 0 < ηk ∧ ηk ≤ (1 / 2 : ℝ) ^ (k + 1) ∧
      0 < δk ∧ δk < ηk ∧
      (∀ x ∈ E, Metric.closedBall x δk ⊆ Q) ∧
      ∀ h : LipOneMap Q Y, dist h gk < dk →
        ∀ x (hx : x ∈ E) (hsub : Metric.closedBall x δk ⊆ Q)
          (u : X) (hu : u ∈ Metric.closedBall (0 : X) δk),
            ‖h ⟨x + u, hsub (by simpa [_root_.dist_eq_norm] using hu)⟩ -
              h ⟨x, interior_subset (hE hx)⟩ - L u‖ ≤ ηk * δk
  refine TopologicalSpace.mem_residual_of_ball_strategy (P := P)
    (fun k fk rk hrk ↦ ?_) (fun fSeq gSeq rSeq dSeq _ hd_pos _ hplay hP ↦ ?_)
  · obtain ⟨gk, dk, hdk_pos, hball_sub, hcb_sub, hdk_le, hex⟩ :=
      exists_bmgame_round_ball hQ_closed hQ_bdd hE hE_comp hE_pu hL k fk hrk
    exact ⟨gk, dk, hdk_pos, hball_sub, hcb_sub, hdk_le, hex⟩
  · have hd_lim : Tendsto dSeq atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hd_pos k).le) (fun k ↦ (hP k).2.1)
        (by simpa [pow_succ'] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (1 / 2 : ℝ))
    have hcb_nest : ∀ k, Metric.closedBall (gSeq (k + 1)) (dSeq (k + 1)) ⊆
        Metric.ball (gSeq k) (dSeq k) := fun k ↦ (hP (k + 1)).1.trans (hplay k)
    obtain ⟨h₀, hh₀_eq, _⟩ := Metric.exists_iInter_ball_eq_singleton_of_closedBall_subset
      (fun k ↦ (hd_pos k).le) hcb_nest hd_lim
    intro h hh_mem x hxE
    have hh_eq : h = h₀ := Set.mem_singleton_iff.mp (hh₀_eq ▸ hh_mem)
    subst hh_eq
    rw [mem_approxDerivSetOn_iff_forall_pos (hE hxE)]
    intro ε hε δ hδ
    have hpow_lim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
      simpa [pow_succ'] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (1 / 2 : ℝ)
    obtain ⟨k, hk_lt⟩ := (hpow_lim.eventually (gt_mem_nhds (lt_min hε hδ))).exists
    obtain ⟨_, _, ηk, δk, _, hηk_le, hδk_pos, hδk_lt, hball_Q, hslopes⟩ := hP k
    have hηk_lt_ε : ηk < ε := by linarith [min_le_left ε δ]
    have hδk_lt_δ : δk < δ := by linarith [min_le_right ε δ]
    have hh_dist : dist h (gSeq k) < dSeq k := Metric.mem_ball.mp (Set.mem_iInter.mp hh_mem k)
    refine ⟨δk, ⟨hδk_pos, hδk_lt_δ⟩, hball_Q x hxE, fun u hu ↦ ?_⟩
    exact (hslopes h hh_dist x hxE (hball_Q x hxE) u hu).trans
      (mul_le_mul_of_nonneg_right hηk_lt_ε.le hδk_pos.le)

/-- Compact purely `1`-unrectifiable case of everywhere extreme non-differentiability: for a
finite-dimensional real normed Borel space `X`, a real Banach space `Y`, a separable subspace
`W ⊆ X →L[ℝ] Y`, a bounded subset `Q ⊆ X`, and a compact purely `1`-unrectifiable subset
`E ⊆ interior Q`, the set of `f ∈ LipOneMap Q Y` satisfying
`(W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆ approxDerivSetOn Q f x` for every `x ∈ E` is
residual in `LipOneMap Q Y`. -/
theorem mem_residual_typical_nondiff_of_isCompact {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Q E : Set X} (W : Submodule ℝ (X →L[ℝ] Y)) [SeparableSpace W]
    (hQ_bdd : Bornology.IsBounded Q) (hE : E ⊆ interior Q)
    (hE_comp : IsCompact E) (hE_pu : MeasureTheory.PurelyUnrectifiable 1 E) :
    {f : LipOneMap Q Y |
      ∀ x ∈ E, (W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆
        approxDerivSetOn Q f x} ∈ residual (LipOneMap Q Y) := by
  have hcl_res : {f : LipOneMap (closure Q) Y |
      ∀ x ∈ E, (W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆
        approxDerivSetOn (closure Q) f x} ∈ residual (LipOneMap (closure Q) Y) := by
    have hE_cl : E ⊆ interior (closure Q) := hE.trans (interior_mono subset_closure)
    let openBallW : Set W := Metric.ball (0 : W) 1
    have : SeparableSpace openBallW :=
      (TopologicalSpace.IsSeparable.of_separableSpace openBallW).separableSpace
    have : Nonempty openBallW := ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩⟩
    obtain ⟨seq, hseq_dense⟩ := TopologicalSpace.exists_dense_seq openBallW
    let TSeq : ℕ → X →L[ℝ] Y := fun n ↦ ((seq n : openBallW) : W)
    have hTSeq_norm : ∀ n, ‖TSeq n‖ < 1 := fun n ↦ by
      have hmem : (seq n : W) ∈ Metric.ball (0 : W) 1 := (seq n).2
      rwa [Metric.mem_ball, dist_zero_right] at hmem
    have hInter :
        (⋂ n, {f : LipOneMap (closure Q) Y |
          ∀ x ∈ E, TSeq n ∈ approxDerivSetOn (closure Q) f x}) ∈
            residual (LipOneMap (closure Q) Y) :=
      countable_iInter_mem.mpr fun n ↦
        mem_residual_single_op_approxDerivSetOn_of_isCompact_purelyUnrectifiable
          isClosed_closure hQ_bdd.closure hE_cl hE_comp hE_pu (hTSeq_norm n)
    refine Filter.mem_of_superset hInter fun f hf x hxE T ⟨hTW, hT_ball⟩ ↦ ?_
    apply (isClosed_approxDerivSetOn (closure Q) f x).closure_subset_iff.mpr
      (Set.range_subset_iff.mpr fun n ↦ Set.mem_iInter.mp hf n x hxE)
    rw [Metric.mem_closure_iff]; intro ε hε
    have hw_cl_open : (⟨T, hTW⟩ : W) ∈ closure openBallW := by
      rw [closure_ball (0 : W) one_ne_zero]
      simpa [Metric.mem_closedBall, dist_zero_right] using hT_ball
    obtain ⟨y, hy_open, hwy⟩ := Metric.mem_closure_iff.mp hw_cl_open (ε / 2) (half_pos hε)
    obtain ⟨n, hny⟩ := Metric.denseRange_iff.mp hseq_dense ⟨y, hy_open⟩ (ε / 2) (half_pos hε)
    refine ⟨TSeq n, ⟨n, rfl⟩, ?_⟩
    have hd1 : dist T y.1 < ε / 2 := by simpa [Subtype.dist_eq] using hwy
    have hd2 : dist y.1 (TSeq n) < ε / 2 := by
      have : dist (seq n) ⟨y, hy_open⟩ < ε / 2 := by simpa [dist_comm] using hny
      simpa [TSeq, Subtype.dist_eq, dist_comm] using this
    linarith [dist_triangle T y.1 (TSeq n)]
  let e := LipOneMap.restrictClosureEquiv Q Y
  rw [← e.toHomeomorph.residual_map_eq, Filter.mem_map]
  refine Filter.mem_of_superset hcl_res fun f hf x hxE ↦ ?_
  change (W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆ approxDerivSetOn Q (e f) x
  rw [LipOneMap.approxDerivSetOn_restrictClosureEquiv f (hE hxE)]
  exact hf x hxE

end CompactPurelyUnrectifiableCase

/-! ### 3. Main Theorem: $F_\sigma$ Purely Unrectifiable Sets -/

section MainTheoremFSigma

/-- **Everywhere extreme non-differentiability on $F_\sigma$ purely unrectifiable sets**:
let `X` be a finite-dimensional real normed Borel space, `Y` be a real Banach space, `W` be a
separable subspace of `X →L[ℝ] Y`, `Q ⊆ X` be bounded, and `E ⊆ interior Q` be an $F_\sigma$
(`IsGδ Eᶜ`) purely `1`-unrectifiable set. Then the set of `f ∈ LipOneMap Q Y` satisfying
`(W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆ approxDerivSetOn Q f x` for every `x ∈ E` is
residual in `LipOneMap Q Y`. -/
theorem mem_residual_typical_nondiff {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Q E : Set X} (W : Submodule ℝ (X →L[ℝ] Y)) [SeparableSpace W]
    (hQ_bdd : Bornology.IsBounded Q) (hE : E ⊆ interior Q)
    (hE_fsigma : IsGδ Eᶜ) (hE_pu : MeasureTheory.PurelyUnrectifiable 1 E) :
    {f : LipOneMap Q Y |
      ∀ x ∈ E, (W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆
        approxDerivSetOn Q f x} ∈ residual (LipOneMap Q Y) := by
  obtain ⟨T, hT_open, hT_count, hEc⟩ := hE_fsigma
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · have hE_empty : E = ∅ := by
      rw [← compl_compl E, hEc, sInter_empty, compl_univ]
    subst hE_empty
    exact Filter.mem_of_superset Filter.univ_mem fun _ _ _ hx ↦ hx.elim
  obtain ⟨U, rfl⟩ := hT_count.exists_eq_range hT_ne
  let K : ℕ → Set X := fun n ↦ (U n)ᶜ
  have hE_eq : E = ⋃ n, K n := by
    rw [← compl_compl E, hEc, sInter_range, compl_iInter]
  have hK_sub : ∀ n, K n ⊆ E := fun n ↦ hE_eq ▸ subset_iUnion K n
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦ by
    have hcl : IsClosed (K n) := (hT_open (U n) ⟨n, rfl⟩).isClosed_compl
    have hbdd : Bornology.IsBounded (K n) :=
      hQ_bdd.subset ((hK_sub n).trans (hE.trans interior_subset))
    exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
  have hInter :
      (⋂ n, {f : LipOneMap Q Y |
        ∀ x ∈ K n, (W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆
          approxDerivSetOn Q f x}) ∈ residual (LipOneMap Q Y) :=
    countable_iInter_mem.mpr fun n ↦
      mem_residual_typical_nondiff_of_isCompact W hQ_bdd ((hK_sub n).trans hE) (hK_comp n)
        (hE_pu.mono (hK_sub n))
  refine Filter.mem_of_superset hInter fun f hf x hxE ↦ ?_
  rw [hE_eq, mem_iUnion] at hxE
  obtain ⟨n, hxn⟩ := hxE
  exact Set.mem_iInter.mp hf n x hxn

/-- Countable-union-of-closed-sets formulation of `mem_residual_typical_nondiff`. -/
theorem mem_residual_typical_nondiff_of_iUnion_isClosed {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Q E : Set X} (W : Submodule ℝ (X →L[ℝ] Y)) [SeparableSpace W]
    (hQ_bdd : Bornology.IsBounded Q) (hE : E ⊆ interior Q)
    {F : ℕ → Set X} (hF_closed : ∀ n, IsClosed (F n)) (hE_eq : E = ⋃ n, F n)
    (hE_pu : MeasureTheory.PurelyUnrectifiable 1 E) :
    {f : LipOneMap Q Y |
      ∀ x ∈ E, (W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆
        approxDerivSetOn Q f x} ∈ residual (LipOneMap Q Y) := by
  have hfsigma : IsGδ Eᶜ := by
    rw [hE_eq, compl_iUnion]
    simpa using IsGδ.biInter Set.countable_univ fun n _ ↦ (hF_closed n).isOpen_compl.isGδ
  exact mem_residual_typical_nondiff W hQ_bdd hE hfsigma hE_pu

end MainTheoremFSigma

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness on $\mathbb{R}^2 \to \ell^2$ -/

section JointNonVacuityWitness

/-- Countably infinite sequence `((n + 2)⁻¹ • e₀)_{n ∈ ℕ}` in `EuclideanSpace ℝ (Fin 2)`
accumulating at `0`. -/
noncomputable def planarEllTwoWitnessPt (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ((1 : ℝ) / ((n : ℝ) + 2)) • EuclideanSpace.single 0 1

/-- Definitional unfolding of `planarEllTwoWitnessPt`. -/
theorem planarEllTwoWitnessPt_def (n : ℕ) :
    planarEllTwoWitnessPt n = ((1 : ℝ) / ((n : ℝ) + 2)) • EuclideanSpace.single 0 1 := rfl

/-- Infinite non-closed $F_\sigma$ purely `1`-unrectifiable subset of the open disk of radius `2`
in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarEllTwoWitnessSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range planarEllTwoWitnessPt

/-- Definitional unfolding of `planarEllTwoWitnessSet`. -/
theorem planarEllTwoWitnessSet_def :
    planarEllTwoWitnessSet = Set.range planarEllTwoWitnessPt := rfl

private lemma separableSpace_clm_fin_two {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SeparableSpace Y] :
    SeparableSpace (EuclideanSpace ℝ (Fin 2) →L[ℝ] Y) := by
  let p₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
  let p₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 1
  let Ψ : Y × Y → (EuclideanSpace ℝ (Fin 2) →L[ℝ] Y) :=
    fun q ↦ p₀.smulRight q.1 + p₁.smulRight q.2
  have hΨ_lip : LipschitzWith 2 Ψ := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [_root_.dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound (Ψ a - Ψ b) (by positivity) fun v ↦ ?_
    have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
    have hd1 : ‖a.1 - b.1‖ ≤ dist a b := by
      rw [← _root_.dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
    have hd2 : ‖a.2 - b.2‖ ≤ dist a b := by
      rw [← _root_.dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
    have happ : (Ψ a - Ψ b) v = v 0 • (a.1 - b.1) + v 1 • (a.2 - b.2) := by
      simp [Ψ, p₀, p₁, smul_sub, add_sub_add_comm]
    calc ‖(Ψ a - Ψ b) v‖
        ≤ ‖v 0 • (a.1 - b.1)‖ + ‖v 1 • (a.2 - b.2)‖ := by rw [happ]; exact norm_add_le _ _
      _ = |v 0| * ‖a.1 - b.1‖ + |v 1| * ‖a.2 - b.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖v‖ * dist a b + ‖v‖ * dist a b :=
          add_le_add (mul_le_mul hv0 hd1 (norm_nonneg _) (norm_nonneg v))
            (mul_le_mul hv1 hd2 (norm_nonneg _) (norm_nonneg v))
      _ = ↑(2 : ℝ≥0) * dist a b * ‖v‖ := by push_cast; ring
  have hΨ_surj : Function.Surjective Ψ := fun L ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    refine ⟨(L e₀, L e₁), ContinuousLinearMap.ext fun v ↦ ?_⟩
    have hv_eq : v = v 0 • e₀ + v 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    conv_rhs => rw [hv_eq]
    simp [Ψ, p₀, p₁]
  have huniv : IsSeparable (Set.univ : Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] Y)) := by
    rw [← Set.range_eq_univ.mpr hΨ_surj, ← Set.image_univ]
    exact (IsSeparable.of_separableSpace (Set.univ : Set (Y × Y))).image hΨ_lip.continuous
  exact TopologicalSpace.isSeparable_univ_iff.mp huniv

private lemma purelyUnrectifiable_one_singleton {X : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (x : X) :
    MeasureTheory.PurelyUnrectifiable 1 ({x} : Set X) := by
  refine MeasureTheory.PurelyUnrectifiable.of_null ?_
  rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top zero_lt_one ({x} : Set X)
    with h0 | htop
  · exact h0
  · exfalso
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_zero,
      MeasureTheory.Measure.hausdorffMeasure_zero_singleton] at htop
    exact ENNReal.one_ne_top htop

/-- Intended-domain joint non-vacuity and existence theorem on
`X = EuclideanSpace ℝ (Fin 2)` and `Y = lp (fun _ : ℕ ↦ ℝ) 2`: the set `planarEllTwoWitnessSet` is
infinite, non-closed, $F_\sigma$, purely `1`-unrectifiable, and contained in the interior of the
closed disk `Q = closedBall 0 2`; the operator space `X →L[ℝ] Y` is separable; and there exists a
`1`-Lipschitz mapping `f : LipOneMap Q Y` whose approximate derivative set at **every** point of
`planarEllTwoWitnessSet` equals the full unit operator ball `Metric.closedBall 0 1` (and which
therefore fails Gâteaux differentiability at every point of `planarEllTwoWitnessSet`). -/
theorem exists_lipOneMap_planarEllTwo_extreme_nondiff :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let E : Set (EuclideanSpace ℝ (Fin 2)) := planarEllTwoWitnessSet
    E.Infinite ∧
    ¬ IsClosed E ∧
    Bornology.IsBounded Q ∧
    E ⊆ interior Q ∧
    IsGδ Eᶜ ∧
    MeasureTheory.PurelyUnrectifiable 1 E ∧
    SeparableSpace (EuclideanSpace ℝ (Fin 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ f : LipOneMap Q (lp (fun _ : ℕ ↦ ℝ) 2),
      ∀ x ∈ E,
        approxDerivSetOn Q f x = Metric.closedBall 0 1 ∧
        ¬ GateauxDifferentiableAt ℝ (Function.extend Subtype.val (⇑f) 0) x := by
  intro Q E
  have hproj_pt : ∀ n : ℕ,
      EuclideanSpace.proj (0 : Fin 2) (planarEllTwoWitnessPt n) = 1 / ((n : ℝ) + 2) := fun n ↦ by
    simp [planarEllTwoWitnessPt_def]
  have hinj : Function.Injective planarEllTwoWitnessPt := fun m n hmn ↦ by
    have h0 := congrArg (EuclideanSpace.proj (0 : Fin 2)) hmn
    rw [hproj_pt m, hproj_pt n, one_div, one_div, inv_inj] at h0
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  have hE_inf : E.Infinite := Set.infinite_range_of_injective hinj
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ E := by
    rintro ⟨n, hn⟩
    have h0 := congrArg (EuclideanSpace.proj (0 : Fin 2)) hn
    rw [hproj_pt n, map_zero] at h0
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hE_not_closed : ¬ IsClosed E := fun hcl ↦ h0_notMem <| by
    have htend : Tendsto planarEllTwoWitnessPt atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsmul : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 2)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) atTop (𝓝 0) := by
        simpa using hinv.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      exact hsmul.congr fun n ↦ (planarEllTwoWitnessPt_def n).symm
    exact hcl.mem_of_tendsto htend (Eventually.of_forall fun n ↦ Set.mem_range_self n)
  have hQ_bdd : Bornology.IsBounded Q := Metric.isBounded_closedBall
  have hE_int : E ⊆ interior Q := by
    rintro _ ⟨n, rfl⟩
    refine Metric.ball_subset_interior_closedBall ?_
    have he₀_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
    rw [Metric.mem_ball, dist_zero_right, planarEllTwoWitnessPt_def, norm_smul,
      Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
    have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hden
    linarith
  have hE_iUnion : E = ⋃ n : ℕ, {planarEllTwoWitnessPt n} := by
    ext x; simp [E, planarEllTwoWitnessSet_def, eq_comm]
  have hE_fsigma : IsGδ Eᶜ := by
    rw [hE_iUnion, compl_iUnion]
    simpa using IsGδ.biInter Set.countable_univ fun n _ ↦ isClosed_singleton.isOpen_compl.isGδ
  have hE_pu : MeasureTheory.PurelyUnrectifiable 1 E := by
    rw [hE_iUnion]
    exact MeasureTheory.PurelyUnrectifiable.iUnion fun n ↦
      purelyUnrectifiable_one_singleton (planarEllTwoWitnessPt n)
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hsep_clm : SeparableSpace (EuclideanSpace ℝ (Fin 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :=
    separableSpace_clm_fin_two
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := ⊤
  let SW : Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := (W : Set _)
  have : SeparableSpace W := (TopologicalSpace.IsSeparable.of_separableSpace SW).separableSpace
  have hres := mem_residual_typical_nondiff (Y := lp (fun _ : ℕ ↦ ℝ) 2)
    W hQ_bdd hE_int hE_fsigma hE_pu
  obtain ⟨f, hf⟩ := (dense_of_mem_residual hres).nonempty
  refine ⟨hE_inf, hE_not_closed, hQ_bdd, hE_int, hE_fsigma, hE_pu, hsep_clm, f, fun x hxE ↦ ?_⟩
  have hball_sub : Metric.closedBall 0 1 ⊆ approxDerivSetOn Q f x := fun T hT ↦
    hf x hxE ⟨trivial, hT⟩
  have heq_ball : approxDerivSetOn Q f x = Metric.closedBall 0 1 :=
    Subset.antisymm (approxDerivSetOn_subset_closedBall f (hE_int hxE)) hball_sub
  let p₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
  let u₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  let T₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := p₀.smulRight u₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) zero_lt_two 0 (1 : ℝ), norm_one]
  have hT₁_norm : ‖T₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound T₁ zero_le_one fun v ↦ by
    simp only [T₁, ContinuousLinearMap.smulRight_apply, norm_smul, hu₀_norm, mul_one, one_mul, p₀]
    exact PiLp.norm_apply_le v 0
  have hT₁_ne : T₁ ≠ -T₁ := fun h ↦ by
    have hv := DFunLike.congr_fun h (EuclideanSpace.single 0 1)
    have happ : (T₁ (EuclideanSpace.single 0 1) : ℕ → ℝ) 0 = 1 := by
      simp [T₁, p₀, u₀]
    have hneg : ((-T₁) (EuclideanSpace.single 0 1) : ℕ → ℝ) 0 = -1 := by
      simp [T₁, p₀, u₀]
    have hv0 := congrArg (fun w : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (w : ℕ → ℝ) 0) hv
    linarith
  have hT₁_mem : T₁ ∈ approxDerivSetOn Q f x :=
    hball_sub (by simpa [Metric.mem_closedBall, dist_zero_right] using hT₁_norm)
  have hnegT₁_mem : -T₁ ∈ approxDerivSetOn Q f x :=
    hball_sub (by simpa [Metric.mem_closedBall, dist_zero_right] using hT₁_norm)
  exact ⟨heq_ball,
    not_gateauxDifferentiableAt_of_two_mem_approxDerivSet hT₁_mem hnegT₁_mem hT₁_ne⟩

end JointNonVacuityWitness

end Papers.arxiv_2504_04117
