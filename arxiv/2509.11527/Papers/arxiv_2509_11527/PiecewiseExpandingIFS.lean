module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Johannes Jaerisch,
   "Equality of Hölder exponents for distribution functions of Gibbs measures",
   arXiv:2509.11527 (v1), https://arxiv.org/abs/2509.11527. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ConformalIFS.IntervalDichotomy
public import PaperLib.Dynamics.ConformalIFS.OneDimCIFS
public import Papers.arxiv_2509_11527.CohomologyCharacterization

import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Expanding Piecewise $C^{1+\alpha}$ Full-Branch Interval Maps and Branch Signatures

Formalizes the dynamical setup of Section 5 of `arXiv:2509.11527v1`:

1. **Expanding piecewise $C^{1+\alpha}$ full-branch interval maps**:
   `IsExpandingPiecewiseC1AlphaFullBranches f a_br b_br φ_inv`, together with the realization of
   the inverse branches as a one-dimensional $C^{1+\alpha}$ conformal iterated function system
   `IsConformalIFS` on `[0, 1]` and the symbolic semiconjugacy `f ∘ π_f = π_f ∘ σ`.
2. **Same branch signature and symbolic order preservation**:
   `SameBranchSignature` and `codingMap_le_of_sameBranchSignature`, proving that when `h_f` and
   `h_g` have ordered branch intervals on `[0, 1]` with the same orientation signature and
   `h_g.limitSet = [0, 1]`, the coding map order `h_f.codingMap ω ≤ h_f.codingMap η` implies
   `h_g.codingMap ω ≤ h_g.codingMap η` for all `ω, η : ℕ → Fin s` (including boundary endpoint
   identifications at adjacent branch endpoints).

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.11527».IsExpandingPiecewiseC1AlphaFullBranches`: expanding piecewise
  $C^{1+\alpha}$ interval map with `s ≥ 2` ordered full branches and inverse branches.
- `Papers.«arxiv-2509.11527».IsExpandingPiecewiseC1AlphaFullBranches.exists_isConformalIFS`:
  realization of the inverse-branch system as a conformal IFS on `[0, 1]`.
- `Papers.«arxiv-2509.11527».IsExpandingPiecewiseC1AlphaFullBranches.semiconj_codingMap`:
  symbolic semiconjugacy `f (h.codingMap ω) = h.codingMap (seqShift ω)`.
- `Papers.«arxiv-2509.11527».SameBranchSignature`: branch-orientation matching predicate on
  `Fin s → ℝ → ℝ`.
- `Papers.«arxiv-2509.11527».codingMap_le_of_sameBranchSignature`: symbolic order preservation
  `h_f.codingMap ω ≤ h_f.codingMap η → h_g.codingMap ω ≤ h_g.codingMap η`.

## Source correspondence

Corresponds to `Equality-of-Holder-exponents-revised.tex`:
- Section 5 setup: `IsExpandingPiecewiseC1AlphaFullBranches`, `exists_isConformalIFS`,
  `semiconj_codingMap`, `SameBranchSignature`, `codingMap_le_of_sameBranchSignature`.

## Formalization Notes

- Section 5 requires `f` to have full branches `J_1, ..., J_s ⊆ [0, 1]` with
  pairwise disjoint interiors and $C^{1+\alpha}$ extensions `f_ext` mapping `J_i` onto `[0, 1]`.
  When adjacent branches share an endpoint (`b_br i = a_br (i + 1)`) and have the same
  orientation (such as `g(x) = 2x` on `[0, 1/2)` and `2x - 1` on `[1/2, 1]` in Example 5.3),
  `f` cannot agree with both branch extensions simultaneously at the shared endpoint; accordingly,
  `IsExpandingPiecewiseC1AlphaFullBranches` asks `EqOn f f_ext (Ioo (a_br i) (b_br i))` while
  requiring `f_ext` and `φ_inv i` to be mutual inverses between `Icc (a_br i) (b_br i)` and
  `Icc 0 1`.
-/

public section

open Dynamics Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2509_11527

/-! ### Section 1: Expanding Piecewise $C^{1+\alpha}$ Interval Maps with Full Branches -/

section PiecewiseExpanding

/-- An expanding piecewise $C^{1+\alpha}$ interval map `f : ℝ → ℝ` with `s ≥ 2` ordered full
branches on closed subintervals `J_i = [a_br i, b_br i] ⊆ [0, 1]` and inverse branches
`φ_inv i : [0, 1] → J_i`. Each branch agrees with a $C^{1+\alpha}$ extension `f_ext` on the
interior `Ioo (a_br i) (b_br i)` such that `f_ext` maps `Icc (a_br i) (b_br i)` bijectively onto
`Icc 0 1` with inverse `φ_inv i`. -/
def IsExpandingPiecewiseC1AlphaFullBranches {s : ℕ} (f : ℝ → ℝ)
    (a_br b_br : Fin s → ℝ) (φ_inv : Fin s → ℝ → ℝ) : Prop :=
  2 ≤ s ∧
  (∀ i : Fin s, 0 ≤ a_br i ∧ a_br i < b_br i ∧ b_br i ≤ 1) ∧
  (∀ i : Fin s, (hi : i.1 + 1 < s) → b_br i ≤ a_br ⟨i.1 + 1, hi⟩) ∧
  (∃ δ > 0, ∃ α > 0, ∀ i : Fin s, ∃ f_ext : ℝ → ℝ,
    EqOn f f_ext (Ioo (a_br i) (b_br i)) ∧
    DifferentiableOn ℝ f_ext (Ioo (a_br i - δ) (b_br i + δ)) ∧
    (∃ C : ℝ≥0,
      HolderOnWith C (Real.toNNReal α) (deriv f_ext) (Ioo (a_br i - δ) (b_br i + δ))) ∧
    (∀ y ∈ Icc (a_br i) (b_br i), 1 < |deriv f_ext y|) ∧
    f_ext '' Icc (a_br i) (b_br i) = Icc 0 1 ∧
    (∀ x ∈ Icc (0 : ℝ) 1, φ_inv i x ∈ Icc (a_br i) (b_br i) ∧ f_ext (φ_inv i x) = x) ∧
    (∀ y ∈ Icc (a_br i) (b_br i), φ_inv i (f_ext y) = y))

lemma IsExpandingPiecewiseC1AlphaFullBranches.two_le {s : ℕ} {f : ℝ → ℝ}
    {a_br b_br : Fin s → ℝ} {φ_inv : Fin s → ℝ → ℝ}
    (hf : IsExpandingPiecewiseC1AlphaFullBranches f a_br b_br φ_inv) : 2 ≤ s :=
  hf.1

lemma IsExpandingPiecewiseC1AlphaFullBranches.branch_bounds {s : ℕ} {f : ℝ → ℝ}
    {a_br b_br : Fin s → ℝ} {φ_inv : Fin s → ℝ → ℝ}
    (hf : IsExpandingPiecewiseC1AlphaFullBranches f a_br b_br φ_inv) (i : Fin s) :
    0 ≤ a_br i ∧ a_br i < b_br i ∧ b_br i ≤ 1 :=
  hf.2.1 i

lemma IsExpandingPiecewiseC1AlphaFullBranches.branch_ordered {s : ℕ} {f : ℝ → ℝ}
    {a_br b_br : Fin s → ℝ} {φ_inv : Fin s → ℝ → ℝ}
    (hf : IsExpandingPiecewiseC1AlphaFullBranches f a_br b_br φ_inv)
    (i : Fin s) (hi : i.1 + 1 < s) :
    b_br i ≤ a_br ⟨i.1 + 1, hi⟩ :=
  hf.2.2.1 i hi

lemma IsExpandingPiecewiseC1AlphaFullBranches.branch_data {s : ℕ} {f : ℝ → ℝ}
    {a_br b_br : Fin s → ℝ} {φ_inv : Fin s → ℝ → ℝ}
    (hf : IsExpandingPiecewiseC1AlphaFullBranches f a_br b_br φ_inv) :
    ∃ δ > 0, ∃ α > 0, ∀ i : Fin s, ∃ f_ext : ℝ → ℝ,
      EqOn f f_ext (Ioo (a_br i) (b_br i)) ∧
      DifferentiableOn ℝ f_ext (Ioo (a_br i - δ) (b_br i + δ)) ∧
      (∃ C : ℝ≥0,
        HolderOnWith C (Real.toNNReal α) (deriv f_ext) (Ioo (a_br i - δ) (b_br i + δ))) ∧
      (∀ y ∈ Icc (a_br i) (b_br i), 1 < |deriv f_ext y|) ∧
      f_ext '' Icc (a_br i) (b_br i) = Icc 0 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, φ_inv i x ∈ Icc (a_br i) (b_br i) ∧ f_ext (φ_inv i x) = x) ∧
      (∀ y ∈ Icc (a_br i) (b_br i), φ_inv i (f_ext y) = y) :=
  hf.2.2.2

theorem isExpandingPiecewiseC1AlphaFullBranches_of_components {s : ℕ} {f : ℝ → ℝ}
    {a_br b_br : Fin s → ℝ} {φ_inv : Fin s → ℝ → ℝ}
    (hs : 2 ≤ s)
    (hJ_sub : ∀ i : Fin s, 0 ≤ a_br i ∧ a_br i < b_br i ∧ b_br i ≤ 1)
    (hJ_ord : ∀ i : Fin s, (hi : i.1 + 1 < s) → b_br i ≤ a_br ⟨i.1 + 1, hi⟩)
    (hbr : ∃ δ > 0, ∃ α > 0, ∀ i : Fin s, ∃ f_ext : ℝ → ℝ,
      EqOn f f_ext (Ioo (a_br i) (b_br i)) ∧
      DifferentiableOn ℝ f_ext (Ioo (a_br i - δ) (b_br i + δ)) ∧
      (∃ C : ℝ≥0,
        HolderOnWith C (Real.toNNReal α) (deriv f_ext) (Ioo (a_br i - δ) (b_br i + δ))) ∧
      (∀ y ∈ Icc (a_br i) (b_br i), 1 < |deriv f_ext y|) ∧
      f_ext '' Icc (a_br i) (b_br i) = Icc 0 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, φ_inv i x ∈ Icc (a_br i) (b_br i) ∧ f_ext (φ_inv i x) = x) ∧
      (∀ y ∈ Icc (a_br i) (b_br i), φ_inv i (f_ext y) = y)) :
    IsExpandingPiecewiseC1AlphaFullBranches f a_br b_br φ_inv :=
  ⟨hs, hJ_sub, hJ_ord, hbr⟩

private lemma exists_collar_expanding_on_Ioo {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {g : ℝ → ℝ} (hcont_d : ContinuousOn (deriv g) (Ioo (a - δ) (b + δ)))
    (hexp : ∀ y ∈ Icc a b, 1 < |deriv g y|) :
    ∃ (η r₀ : ℝ), 0 < η ∧ η < δ ∧ 1 < r₀ ∧
      (∀ y ∈ Ioo (a - η) (b + η), r₀ ≤ |deriv g y|) := by
  have hsub_Icc : Icc a b ⊆ Ioo (a - δ) (b + δ) :=
    fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨ymin, hymin_mem, hymin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
      (continuous_abs.comp_continuousOn (hcont_d.mono hsub_Icc))
  let m : ℝ := |deriv g ymin|
  have hm : 1 < m := hexp ymin hymin_mem
  let r₀ : ℝ := (1 + m) / 2
  have hr₀_gt : 1 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < m := by dsimp [r₀]; linarith
  let eps : ℝ := m - r₀
  have heps : 0 < eps := sub_pos.mpr hr₀_lt
  have hcont_abs : ContinuousOn (fun y ↦ |deriv g y|) (Ioo (a - δ) (b + δ)) :=
    continuous_abs.comp_continuousOn hcont_d
  have hpt : ∀ y ∈ Icc a b, ∃ r > 0, ∀ z ∈ Ioo (a - δ) (b + δ), dist z y < r →
      r₀ ≤ |deriv g z| := fun y hy ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.continuousOn_iff.mp hcont_abs y (hsub_Icc hy) eps heps
    refine ⟨r, hr, fun z hz hdist ↦ ?_⟩
    have h1 := hball z hz hdist
    rw [Real.dist_eq, abs_lt] at h1
    have h2 : m ≤ |deriv g y| := hymin hy
    linarith
  choose! rad hrad_pos hrad_spec using hpt
  obtain ⟨S, hS_sub, hS_cov⟩ := (isCompact_Icc (a := a) (b := b)).elim_nhds_subcover
    (fun y : ℝ ↦ Metric.ball y (rad y / 2))
    (fun y hy ↦ Metric.ball_mem_nhds y (half_pos (hrad_pos y hy)))
  have hS_ne : S.Nonempty := by
    have hmem := hS_cov (left_mem_Icc.mpr hab.le)
    simp only [mem_iUnion] at hmem
    obtain ⟨y, hyS, _⟩ := hmem
    exact ⟨y, hyS⟩
  let η₁ : ℝ := S.inf' hS_ne (fun y ↦ rad y / 2)
  have hη₁ : 0 < η₁ := (Finset.lt_inf'_iff _).mpr fun y hyS ↦ half_pos (hrad_pos y (hS_sub y hyS))
  let η : ℝ := min (δ / 2) η₁
  refine ⟨η, r₀, lt_min (half_pos hδ) hη₁,
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ), hr₀_gt, fun y hy ↦ ?_⟩
  have hy_Ioo_δ : y ∈ Ioo (a - δ) (b + δ) :=
    ⟨by have := min_le_left (δ / 2) η₁; linarith [hy.1],
     by have := min_le_left (δ / 2) η₁; linarith [hy.2]⟩
  have hy_near : ∃ w ∈ Icc a b, dist y w < η₁ := by
    by_cases hya : y < a
    · refine ⟨a, left_mem_Icc.mpr hab.le, ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hya)]
      have h1 : a - η < y := hy.1; have h2 : η ≤ η₁ := min_le_right _ _; linarith
    · push Not at hya
      by_cases hyb : b < y
      · refine ⟨b, right_mem_Icc.mpr hab.le, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hyb)]
        have h1 : y < b + η := hy.2; have h2 : η ≤ η₁ := min_le_right _ _; linarith
      · push Not at hyb; exact ⟨y, ⟨hya, hyb⟩, by simpa using hη₁⟩
  obtain ⟨w, hw, hdist_w⟩ := hy_near
  have hw_cov := hS_cov hw; simp only [mem_iUnion] at hw_cov
  obtain ⟨u, huS, hwu_ball⟩ := hw_cov
  have hη₁_le : η₁ ≤ rad u / 2 := Finset.inf'_le (fun z ↦ rad z / 2) huS
  have hdist_u : dist y u < rad u :=
    (dist_triangle y w u).trans_lt (by rw [Metric.mem_ball] at hwu_ball; linarith)
  exact hrad_spec u (hS_sub u huS) y hy_Ioo_δ hdist_u

private lemma deriv_sign_const_Ioo {u v : ℝ} (huv : u < v) {g : ℝ → ℝ}
    (hcont_d : ContinuousOn (deriv g) (Ioo u v)) (hne : ∀ y ∈ Ioo u v, deriv g y ≠ 0) :
    (∀ y ∈ Ioo u v, 0 < deriv g y) ∨ (∀ y ∈ Ioo u v, deriv g y < 0) := by
  have hconn : IsConnected (Ioo u v) := isConnected_Ioo huv
  have himg : IsConnected (deriv g '' Ioo u v) := hconn.image (deriv g) hcont_d
  have hzero : (0 : ℝ) ∉ deriv g '' Ioo u v := fun ⟨y, hy, hy0⟩ ↦ hne y hy hy0
  let y₀ : ℝ := (u + v) / 2
  have hy₀ : y₀ ∈ Ioo u v := ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
  rcases (hne y₀ hy₀).lt_or_gt with hneg | hpos
  · right; intro y hy; by_contra hge; push Not at hge
    exact hzero (himg.isPreconnected.Icc_subset ⟨y₀, hy₀, rfl⟩ ⟨y, hy, rfl⟩ ⟨hneg.le, hge⟩)
  · left; intro y hy; by_contra hle; push Not at hle
    exact hzero (himg.isPreconnected.Icc_subset ⟨y, hy, rfl⟩ ⟨y₀, hy₀, rfl⟩ ⟨hle, hpos.le⟩)

private lemma exists_local_inverse_branch {a b δ α : ℝ} (hab : a < b) (hδ : 0 < δ) (hα : 0 < α)
    {g φ₀ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ g (Ioo (a - δ) (b + δ)))
    {Cg : ℝ≥0} (hhold : HolderOnWith Cg (Real.toNNReal α) (deriv g) (Ioo (a - δ) (b + δ)))
    (hexp : ∀ y ∈ Icc a b, 1 < |deriv g y|)
    (himg : g '' Icc a b = Icc 0 1)
    (hinv_right : ∀ x ∈ Icc (0 : ℝ) 1, φ₀ x ∈ Icc a b ∧ g (φ₀ x) = x) :
    ∃ (δ' : ℝ) (φ : ℝ → ℝ), 0 < δ' ∧ EqOn φ φ₀ (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, φ x ∈ Icc a b) ∧
      DifferentiableOn ℝ φ (Ioo (-δ') (1 + δ')) ∧
      (∃ Cφ : ℝ≥0, HolderOnWith Cφ (Real.toNNReal α) (deriv φ) (Ioo (-δ') (1 + δ'))) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < |deriv φ x| ∧ |deriv φ x| < 1) := by
  have hcont_d : ContinuousOn (deriv g) (Ioo (a - δ) (b + δ)) :=
    hhold.continuousOn (Real.toNNReal_pos.mpr hα)
  obtain ⟨η, r₀, hη_pos, _, hr₀, hder_ge⟩ :=
    exists_collar_expanding_on_Ioo hab hδ hcont_d hexp
  have hIoo_sub : Ioo (a - η) (b + η) ⊆ Ioo (a - δ) (b + δ) :=
    fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hdiff_η : DifferentiableOn ℝ g (Ioo (a - η) (b + η)) := hdiff.mono hIoo_sub
  have hcont_η : ContinuousOn g (Ioo (a - η) (b + η)) := hdiff_η.continuousOn
  have hconv : Convex ℝ (Ioo (a - η) (b + η)) := convex_Ioo _ _
  have hne_der : ∀ y ∈ Ioo (a - η) (b + η), deriv g y ≠ 0 :=
    fun y hy h0 ↦ by have := hder_ge y hy; rw [h0, abs_zero] at this; linarith
  have hpos_or_neg := deriv_sign_const_Ioo (by linarith : a - η < b + η)
    (hcont_d.mono hIoo_sub) hne_der
  have hIcc_sub : Icc a b ⊆ Ioo (a - η) (b + η) :=
    fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h_open_map : ∃ δ' > 0, Ioo (-δ') (1 + δ') ⊆ g '' Ioo (a - η) (b + η) := by
    have hcont_Icc : ContinuousOn g (Icc (a - η / 2) (b + η / 2)) :=
      hcont_η.mono fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hab_η : a - η / 2 < b + η / 2 := by linarith
    rcases hpos_or_neg with hpos | hneg
    · have hmono : StrictMonoOn g (Ioo (a - η) (b + η)) :=
        strictMonoOn_of_deriv_pos hconv hcont_η (by simpa [interior_Ioo] using hpos)
      have h0_eq : g a = 0 := by
        have hga : g a ∈ Icc 0 1 := himg ▸ mem_image_of_mem g (left_mem_Icc.mpr hab.le)
        obtain ⟨y₀, hy₀, hy₀_eq⟩ := himg.symm ▸ (left_mem_Icc.mpr zero_le_one)
        have hle : g a ≤ g y₀ := hmono.monotoneOn (hIcc_sub (left_mem_Icc.mpr hab.le))
          (hIcc_sub hy₀) hy₀.1
        linarith [hga.1]
      have h1_eq : g b = 1 := by
        have hgb : g b ∈ Icc 0 1 := himg ▸ mem_image_of_mem g (right_mem_Icc.mpr hab.le)
        obtain ⟨y₁, hy₁, hy₁_eq⟩ := himg.symm ▸ (right_mem_Icc.mpr zero_le_one)
        have hle : g y₁ ≤ g b := hmono.monotoneOn (hIcc_sub hy₁)
          (hIcc_sub (right_mem_Icc.mpr hab.le)) hy₁.2
        linarith [hgb.2]
      have hlt_lo : g (a - η / 2) < 0 := by
        rw [← h0_eq]
        exact hmono ⟨by linarith, by linarith⟩ (hIcc_sub (left_mem_Icc.mpr hab.le)) (by linarith)
      have hgt_hi : 1 < g (b + η / 2) := by
        rw [← h1_eq]
        exact hmono (hIcc_sub (right_mem_Icc.mpr hab.le)) ⟨by linarith, by linarith⟩ (by linarith)
      let δ' : ℝ := min (-g (a - η / 2)) (g (b + η / 2) - 1)
      refine ⟨δ', lt_min (by linarith) (by linarith), fun x hx ↦ ?_⟩
      have hx_iv : x ∈ Icc (g (a - η / 2)) (g (b + η / 2)) :=
        ⟨by have := min_le_left (-g (a - η / 2)) (g (b + η / 2) - 1); linarith [hx.1],
         by have := min_le_right (-g (a - η / 2)) (g (b + η / 2) - 1); linarith [hx.2]⟩
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hab_η.le hcont_Icc hx_iv
      exact ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
    · have hanti : StrictAntiOn g (Ioo (a - η) (b + η)) :=
        strictAntiOn_of_deriv_neg hconv hcont_η (by simpa [interior_Ioo] using hneg)
      have h0_eq : g b = 0 := by
        have hgb : g b ∈ Icc 0 1 := himg ▸ mem_image_of_mem g (right_mem_Icc.mpr hab.le)
        obtain ⟨y₀, hy₀, hy₀_eq⟩ := himg.symm ▸ (left_mem_Icc.mpr zero_le_one)
        have hle : g b ≤ g y₀ := hanti.antitoneOn (hIcc_sub hy₀)
          (hIcc_sub (right_mem_Icc.mpr hab.le)) hy₀.2
        linarith [hgb.1]
      have h1_eq : g a = 1 := by
        have hga : g a ∈ Icc 0 1 := himg ▸ mem_image_of_mem g (left_mem_Icc.mpr hab.le)
        obtain ⟨y₁, hy₁, hy₁_eq⟩ := himg.symm ▸ (right_mem_Icc.mpr zero_le_one)
        have hle : g y₁ ≤ g a := hanti.antitoneOn (hIcc_sub (left_mem_Icc.mpr hab.le))
          (hIcc_sub hy₁) hy₁.1
        linarith [hga.2]
      have hlt_lo : g (b + η / 2) < 0 := by
        rw [← h0_eq]
        exact hanti (hIcc_sub (right_mem_Icc.mpr hab.le)) ⟨by linarith, by linarith⟩ (by linarith)
      have hgt_hi : 1 < g (a - η / 2) := by
        rw [← h1_eq]
        exact hanti ⟨by linarith, by linarith⟩ (hIcc_sub (left_mem_Icc.mpr hab.le)) (by linarith)
      let δ' : ℝ := min (-g (b + η / 2)) (g (a - η / 2) - 1)
      refine ⟨δ', lt_min (by linarith) (by linarith), fun x hx ↦ ?_⟩
      have hx_iv : x ∈ Icc (g (b + η / 2)) (g (a - η / 2)) :=
        ⟨by have := min_le_left (-g (b + η / 2)) (g (a - η / 2) - 1); linarith [hx.1],
         by have := min_le_right (-g (b + η / 2)) (g (a - η / 2) - 1); linarith [hx.2]⟩
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc' hab_η.le hcont_Icc hx_iv
      exact ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
  obtain ⟨δ', hδ', hU_sub⟩ := h_open_map
  have hinj : InjOn g (Ioo (a - η) (b + η)) := by
    rcases hpos_or_neg with hpos | hneg
    · exact (strictMonoOn_of_deriv_pos hconv hcont_η (by simpa [interior_Ioo] using hpos)).injOn
    · exact (strictAntiOn_of_deriv_neg hconv hcont_η (by simpa [interior_Ioo] using hneg)).injOn
  let φ : ℝ → ℝ := Function.invFunOn g (Ioo (a - η) (b + η))
  have hφ_mem : ∀ x ∈ Ioo (-δ') (1 + δ'), φ x ∈ Ioo (a - η) (b + η) := fun x hx ↦
    Function.invFunOn_mem (hU_sub hx)
  have hφ_right : ∀ x ∈ Ioo (-δ') (1 + δ'), g (φ x) = x := fun x hx ↦
    Function.invFunOn_eq (hU_sub hx)
  have hφ_left : ∀ y ∈ Ioo (a - η) (b + η), φ (g y) = y := fun y hy ↦
    hinj (Function.invFunOn_mem ⟨y, hy, rfl⟩) hy (Function.invFunOn_eq ⟨y, hy, rfl⟩)
  have hφ_lip : ∀ x₁ ∈ Ioo (-δ') (1 + δ'), ∀ x₂ ∈ Ioo (-δ') (1 + δ'),
      |φ x₁ - φ x₂| ≤ r₀⁻¹ * |x₁ - x₂| := by
    intro x₁ hx₁ x₂ hx₂
    have hy₁ := hφ_mem x₁ hx₁; have hy₂ := hφ_mem x₂ hx₂
    have hmean : r₀ * |φ x₁ - φ x₂| ≤ |g (φ x₁) - g (φ x₂)| := by
      rcases le_total (φ x₁) (φ x₂) with hle | hge
      · rcases eq_or_lt_of_le hle with heq | hlt
        · simp [heq]
        · have hsub_Icc' : Icc (φ x₁) (φ x₂) ⊆ Ioo (a - η) (b + η) :=
            fun _ hz ↦ ⟨lt_of_lt_of_le hy₁.1 hz.1, lt_of_le_of_lt hz.2 hy₂.2⟩
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
            (hcont_η.mono hsub_Icc') fun z hz ↦
              ((hdiff_η z (hsub_Icc' (Ioo_subset_Icc_self hz))).differentiableAt
                (isOpen_Ioo.mem_nhds (hsub_Icc' (Ioo_subset_Icc_self hz)))).hasDerivAt
          have hc_ge := hder_ge c (hsub_Icc' (Ioo_subset_Icc_self hc))
          have hsub_pos : 0 < φ x₂ - φ x₁ := sub_pos.mpr hlt
          rw [eq_div_iff hsub_pos.ne'] at hslope
          calc r₀ * |φ x₁ - φ x₂| = r₀ * (φ x₂ - φ x₁) := by rw [abs_sub_comm, abs_of_pos hsub_pos]
            _ ≤ |deriv g c| * (φ x₂ - φ x₁) := mul_le_mul_of_nonneg_right hc_ge hsub_pos.le
            _ = |deriv g c * (φ x₂ - φ x₁)| := by rw [abs_mul, abs_of_pos hsub_pos]
            _ = |g (φ x₂) - g (φ x₁)| := by rw [hslope]
            _ = |g (φ x₁) - g (φ x₂)| := abs_sub_comm _ _
      · rcases eq_or_lt_of_le hge with heq | hlt
        · simp [heq]
        · have hsub_Icc' : Icc (φ x₂) (φ x₁) ⊆ Ioo (a - η) (b + η) :=
            fun _ hz ↦ ⟨lt_of_lt_of_le hy₂.1 hz.1, lt_of_le_of_lt hz.2 hy₁.2⟩
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
            (hcont_η.mono hsub_Icc') fun z hz ↦
              ((hdiff_η z (hsub_Icc' (Ioo_subset_Icc_self hz))).differentiableAt
                (isOpen_Ioo.mem_nhds (hsub_Icc' (Ioo_subset_Icc_self hz)))).hasDerivAt
          have hc_ge := hder_ge c (hsub_Icc' (Ioo_subset_Icc_self hc))
          have hsub_pos : 0 < φ x₁ - φ x₂ := sub_pos.mpr hlt
          rw [eq_div_iff hsub_pos.ne'] at hslope
          calc r₀ * |φ x₁ - φ x₂| = r₀ * (φ x₁ - φ x₂) := by rw [abs_of_pos hsub_pos]
            _ ≤ |deriv g c| * (φ x₁ - φ x₂) := mul_le_mul_of_nonneg_right hc_ge hsub_pos.le
            _ = |deriv g c * (φ x₁ - φ x₂)| := by rw [abs_mul, abs_of_pos hsub_pos]
            _ = |g (φ x₁) - g (φ x₂)| := by rw [hslope]
    rw [hφ_right x₁ hx₁, hφ_right x₂ hx₂] at hmean
    exact (le_inv_mul_iff₀ (zero_lt_one.trans hr₀)).mpr hmean
  have hφ_cont : ContinuousOn φ (Ioo (-δ') (1 + δ')) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨r₀ * ε, mul_pos (zero_lt_one.trans hr₀) hε, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |φ y - φ x| ≤ r₀⁻¹ * |y - x| := hφ_lip y hy x hx
      _ < r₀⁻¹ * (r₀ * ε) := mul_lt_mul_of_pos_left hdist (inv_pos.mpr (zero_lt_one.trans hr₀))
      _ = ε := by field_simp [(zero_lt_one.trans hr₀).ne']
  have hφ_hasDeriv : ∀ x ∈ Ioo (-δ') (1 + δ'), HasDerivAt φ (deriv g (φ x))⁻¹ x := fun x hx ↦ by
    have hg_at : HasDerivAt g (deriv g (φ x)) (φ x) :=
      ((hdiff_η (φ x) (hφ_mem x hx)).differentiableAt
        (isOpen_Ioo.mem_nhds (hφ_mem x hx))).hasDerivAt
    exact HasDerivAt.of_local_left_inverse
      (hφ_cont.continuousAt (isOpen_Ioo.mem_nhds hx)) hg_at
      (hne_der (φ x) (hφ_mem x hx))
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun z hz ↦ hφ_right z hz)
  have hφ_deriv_eq : ∀ x ∈ Ioo (-δ') (1 + δ'), deriv φ x = (deriv g (φ x))⁻¹ :=
    fun x hx ↦ (hφ_hasDeriv x hx).deriv
  have hφ_eq_φ₀ : EqOn φ φ₀ (Icc 0 1) := fun x hx ↦ by
    obtain ⟨hmem₀, hgf₀⟩ := hinv_right x hx
    conv_lhs => rw [← hgf₀]
    exact hφ_left (φ₀ x) (hIcc_sub hmem₀)
  refine ⟨δ', φ, hδ', hφ_eq_φ₀, fun x hx ↦ hφ_eq_φ₀ hx ▸ (hinv_right x hx).1,
    fun x hx ↦ (hφ_hasDeriv x hx).differentiableAt.differentiableWithinAt, ?_, fun x hx ↦ ?_⟩
  · let r₀_nn : ℝ≥0 := ⟨r₀⁻¹, inv_nonneg.mpr (zero_lt_one.trans hr₀).le⟩
    let Cφ : ℝ≥0 := r₀_nn ^ 2 * Cg
    refine ⟨Cφ, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    rw [hφ_deriv_eq x₁ hx₁, hφ_deriv_eq x₂ hx₂, edist_dist, edist_dist]
    have hd₁ : r₀ ≤ |deriv g (φ x₁)| := hder_ge (φ x₁) (hφ_mem x₁ hx₁)
    have hd₂ : r₀ ≤ |deriv g (φ x₂)| := hder_ge (φ x₂) (hφ_mem x₂ hx₂)
    have hinv_diff : |(deriv g (φ x₁))⁻¹ - (deriv g (φ x₂))⁻¹| =
        |deriv g (φ x₂) - deriv g (φ x₁)| / (|deriv g (φ x₁)| * |deriv g (φ x₂)|) := by
      rw [inv_sub_inv (hne_der _ (hφ_mem x₁ hx₁)) (hne_der _ (hφ_mem x₂ hx₂)), abs_div, abs_mul]
    have hhold_g := hhold.dist_le_of_le (hIoo_sub (hφ_mem x₂ hx₂)) (hIoo_sub (hφ_mem x₁ hx₁))
      le_rfl
    have hdist_φ : dist (φ x₂) (φ x₁) ≤ dist x₂ x₁ := by
      rw [Real.dist_eq, Real.dist_eq]
      calc |φ x₂ - φ x₁| ≤ r₀⁻¹ * |x₂ - x₁| := hφ_lip x₂ hx₂ x₁ hx₁
        _ ≤ 1 * |x₂ - x₁| :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hr₀.le) (abs_nonneg _)
        _ = |x₂ - x₁| := one_mul _
    have hpow_le : dist (φ x₂) (φ x₁) ^ (Real.toNNReal α : ℝ) ≤
        dist x₂ x₁ ^ (Real.toNNReal α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg hdist_φ (NNReal.coe_nonneg _)
    have hdiv_le : |deriv g (φ x₂) - deriv g (φ x₁)| / (|deriv g (φ x₁)| * |deriv g (φ x₂)|) ≤
        (r₀⁻¹ ^ 2) * |deriv g (φ x₂) - deriv g (φ x₁)| := by
      rw [div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hsq : r₀ ^ 2 ≤ |deriv g (φ x₁)| * |deriv g (φ x₂)| := by
        nlinarith [zero_lt_one.trans hr₀]
      calc (|deriv g (φ x₁)| * |deriv g (φ x₂)|)⁻¹ ≤ (r₀ ^ 2)⁻¹ :=
            inv_anti₀ (sq_pos_of_pos (zero_lt_one.trans hr₀)) hsq
        _ = r₀⁻¹ ^ 2 := (inv_pow r₀ 2).symm
    have hreal_bd : |(deriv g (φ x₁))⁻¹ - (deriv g (φ x₂))⁻¹| ≤
        (Cφ : ℝ) * dist x₁ x₂ ^ (Real.toNNReal α : ℝ) := by
      rw [hinv_diff, dist_comm x₁ x₂]
      calc |deriv g (φ x₂) - deriv g (φ x₁)| / (|deriv g (φ x₁)| * |deriv g (φ x₂)|)
          ≤ (r₀⁻¹ ^ 2) * |deriv g (φ x₂) - deriv g (φ x₁)| := hdiv_le
        _ = (r₀⁻¹ ^ 2) * dist (deriv g (φ x₂)) (deriv g (φ x₁)) := by rw [Real.dist_eq]
        _ ≤ (r₀⁻¹ ^ 2) * ((Cg : ℝ) * dist (φ x₂) (φ x₁) ^ (Real.toNNReal α : ℝ)) :=
            mul_le_mul_of_nonneg_left hhold_g (sq_nonneg _)
        _ ≤ (r₀⁻¹ ^ 2) * ((Cg : ℝ) * dist x₂ x₁ ^ (Real.toNNReal α : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (NNReal.coe_nonneg _)) (sq_nonneg _)
        _ = (Cφ : ℝ) * dist x₂ x₁ ^ (Real.toNNReal α : ℝ) := by
            rw [show (Cφ : ℝ) = r₀⁻¹ ^ 2 * (Cg : ℝ) from
              (NNReal.coe_mul _ _).trans (congrArg (· * (Cg : ℝ)) (NNReal.coe_pow _ _))]; ring
    have heq_ed : dist (deriv g (φ x₁))⁻¹ (deriv g (φ x₂))⁻¹ =
        |(deriv g (φ x₁))⁻¹ - (deriv g (φ x₂))⁻¹| := Real.dist_eq _ _
    rw [heq_ed]
    exact (ENNReal.ofReal_le_ofReal hreal_bd).trans_eq (by
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _)])
  · have hx_open : x ∈ Ioo (-δ') (1 + δ') := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hφ_deriv_eq x hx_open, abs_inv]
    have hd_ge := hder_ge (φ x) (hφ_mem x hx_open)
    exact ⟨inv_pos.mpr (lt_of_lt_of_le (zero_lt_one.trans hr₀) hd_ge),
      inv_lt_one_of_one_lt₀ (lt_of_lt_of_le hr₀ hd_ge)⟩

/-- Every expanding piecewise $C^{1+\alpha}$ interval map with `s ≥ 2` full branches admits an
inverse-branch conformal iterated function system `IsConformalIFS φ_ext (Icc 0 1) V` agreeing
with `φ_inv` on `[0, 1]` and having ordered branch intervals. -/
theorem IsExpandingPiecewiseC1AlphaFullBranches.exists_isConformalIFS {s : ℕ} {f : ℝ → ℝ}
    {a_br b_br : Fin s → ℝ} {φ_inv : Fin s → ℝ → ℝ}
    (hf : IsExpandingPiecewiseC1AlphaFullBranches f a_br b_br φ_inv) :
    ∃ (φ_ext : Fin s → ℝ → ℝ) (V : Set ℝ),
      IsConformalIFS φ_ext (Icc 0 1) V ∧
      (∀ i : Fin s, EqOn (φ_ext i) (φ_inv i) (Icc 0 1)) ∧
      (∀ i : Fin s, φ_ext i '' Icc 0 1 = Icc (a_br i) (b_br i)) ∧
      (∀ i : Fin s, (hi : i.1 + 1 < s) →
        sSup (φ_ext i '' Icc 0 1) ≤ sInf (φ_ext ⟨i.1 + 1, hi⟩ '' Icc 0 1)) := by
  obtain ⟨hs, hJ_sub, hJ_ord, ⟨δ, hδ, α, hα, hbr⟩⟩ := hf
  have hnt : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
  choose f_ext hf_eq hf_diff hf_hold hf_exp hf_img hf_inv_r hf_inv_l using hbr
  have hloc : ∀ i : Fin s, ∃ (δ' : ℝ) (φ : ℝ → ℝ), 0 < δ' ∧ EqOn φ (φ_inv i) (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, φ x ∈ Icc (a_br i) (b_br i)) ∧
      DifferentiableOn ℝ φ (Ioo (-δ') (1 + δ')) ∧
      (∃ Cφ : ℝ≥0, HolderOnWith Cφ (Real.toNNReal α) (deriv φ) (Ioo (-δ') (1 + δ'))) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < |deriv φ x| ∧ |deriv φ x| < 1) := fun i ↦
    exists_local_inverse_branch (hJ_sub i).2.1 hδ hα (hf_diff i) (hf_hold i).choose_spec
      (hf_exp i) (hf_img i) (hf_inv_r i)
  choose δ_i φ_ext hδ_i hφ_eq hφ_maps hφ_diff hφ_hold hφ_contr using hloc
  have himg_k : ∀ k : Fin s, φ_ext k '' Icc 0 1 = Icc (a_br k) (b_br k) := fun k ↦ by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact hφ_maps k x hx
    · intro hy
      have hfy : f_ext k y ∈ Icc (0 : ℝ) 1 := hf_img k ▸ mem_image_of_mem (f_ext k) hy
      refine ⟨f_ext k y, hfy, ?_⟩
      rw [hφ_eq k hfy, hf_inv_l k y hy]
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_i
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_i i
  have h1dim : IsOneDimC1AlphaIFS φ_ext 0 1 := by
    refine ⟨zero_lt_one,
      fun i x hx ↦ ⟨(hJ_sub i).1.trans (hφ_maps i x hx).1, (hφ_maps i x hx).2.trans (hJ_sub i).2.2⟩,
      ?_, δ₀, hδ₀, α, hα, ?_, ?_, ?_⟩
    · intro i j hij
      have hsub_open : ∀ k : Fin s, φ_ext k '' Ioo 0 1 ⊆ Ioo (a_br k) (b_br k) := fun k ↦ by
        have hinj_k : InjOn (φ_ext k) (Icc 0 1) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
          have h1 := hf_inv_r k x₁ hx₁; have h2 := hf_inv_r k x₂ hx₂
          rw [← h1.2, ← h2.2, ← hφ_eq k hx₁, ← hφ_eq k hx₂, heq]
        have hcont_k : ContinuousOn (φ_ext k) (Icc 0 1) :=
          (hφ_diff k).continuousOn.mono fun z hz ↦
            ⟨by linarith [hz.1, hδ_i k], by linarith [hz.2, hδ_i k]⟩
        rintro _ ⟨x, hx, rfl⟩
        have hmem_Icc : φ_ext k x ∈ Icc (a_br k) (b_br k) :=
          hφ_maps k x (Ioo_subset_Icc_self hx)
        refine ⟨lt_of_le_of_ne hmem_Icc.1 fun heq ↦ ?_, lt_of_le_of_ne hmem_Icc.2 fun heq ↦ ?_⟩
        · have h0_gt : a_br k < φ_ext k 0 := lt_of_le_of_ne
            (hφ_maps k 0 (left_mem_Icc.mpr zero_le_one)).1
            fun h0 ↦ hx.1.ne (hinj_k (left_mem_Icc.mpr zero_le_one)
              (Ioo_subset_Icc_self hx) (h0.symm.trans heq))
          have h1_gt : a_br k < φ_ext k 1 := lt_of_le_of_ne
            (hφ_maps k 1 (right_mem_Icc.mpr zero_le_one)).1
            fun h1 ↦ hx.2.ne' (hinj_k (right_mem_Icc.mpr zero_le_one)
              (Ioo_subset_Icc_self hx) (h1.symm.trans heq))
          let mid := (a_br k + min (φ_ext k 0) (φ_ext k 1)) / 2
          have hmid_lo : φ_ext k x < mid := by dsimp [mid]; linarith [heq, lt_min h0_gt h1_gt]
          have hmid_hi0 : mid < φ_ext k 0 := by
            dsimp [mid]; linarith [heq, min_le_left (φ_ext k 0) (φ_ext k 1), lt_min h0_gt h1_gt]
          have hmid_hi1 : mid < φ_ext k 1 := by
            dsimp [mid]; linarith [heq, min_le_right (φ_ext k 0) (φ_ext k 1), lt_min h0_gt h1_gt]
          obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc' hx.1.le
            (hcont_k.mono (Icc_subset_Icc le_rfl hx.2.le)) ⟨hmid_lo.le, hmid_hi0.le⟩
          obtain ⟨v, hv, hv_eq⟩ := intermediate_value_Icc hx.2.le
            (hcont_k.mono (Icc_subset_Icc hx.1.le le_rfl)) ⟨hmid_lo.le, hmid_hi1.le⟩
          have huv_ne : u ≠ v := by
            intro huv; subst huv; have hux : u = x := le_antisymm hu.2 hv.1
            rw [hux] at hu_eq; exact hmid_lo.ne hu_eq
          exact huv_ne (hinj_k ⟨hu.1, hu.2.trans hx.2.le⟩ ⟨hx.1.le.trans hv.1, hv.2⟩
            (hu_eq.trans hv_eq.symm))
        · have h0_lt : φ_ext k 0 < b_br k := lt_of_le_of_ne
            (hφ_maps k 0 (left_mem_Icc.mpr zero_le_one)).2
            fun h0 ↦ hx.1.ne (hinj_k (left_mem_Icc.mpr zero_le_one)
              (Ioo_subset_Icc_self hx) (h0.trans heq.symm))
          have h1_lt : φ_ext k 1 < b_br k := lt_of_le_of_ne
            (hφ_maps k 1 (right_mem_Icc.mpr zero_le_one)).2
            fun h1 ↦ hx.2.ne' (hinj_k (right_mem_Icc.mpr zero_le_one)
              (Ioo_subset_Icc_self hx) (h1.trans heq.symm))
          let mid := (max (φ_ext k 0) (φ_ext k 1) + b_br k) / 2
          have hmid_hi : mid < φ_ext k x := by dsimp [mid]; linarith [heq, max_lt h0_lt h1_lt]
          have hmid_lo0 : φ_ext k 0 < mid := by
            dsimp [mid]; linarith [heq, le_max_left (φ_ext k 0) (φ_ext k 1), max_lt h0_lt h1_lt]
          have hmid_lo1 : φ_ext k 1 < mid := by
            dsimp [mid]; linarith [heq, le_max_right (φ_ext k 0) (φ_ext k 1), max_lt h0_lt h1_lt]
          obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc hx.1.le
            (hcont_k.mono (Icc_subset_Icc le_rfl hx.2.le)) ⟨hmid_lo0.le, hmid_hi.le⟩
          obtain ⟨v, hv, hv_eq⟩ := intermediate_value_Icc' hx.2.le
            (hcont_k.mono (Icc_subset_Icc hx.1.le le_rfl)) ⟨hmid_lo1.le, hmid_hi.le⟩
          have huv_ne : u ≠ v := by
            intro huv; subst huv; have hux : u = x := le_antisymm hu.2 hv.1
            rw [hux] at hu_eq; exact hmid_hi.ne' hu_eq
          exact huv_ne (hinj_k ⟨hu.1, hu.2.trans hx.2.le⟩ ⟨hx.1.le.trans hv.1, hv.2⟩
            (hu_eq.trans hv_eq.symm))
      refine Set.disjoint_left.mpr fun y hyi hyj ↦ ?_
      have hi_mem := hsub_open i hyi; have hj_mem := hsub_open j hyj
      have hord_le : ∀ {p q : Fin s}, p < q → b_br p ≤ a_br q := by
        intro p q hpq
        rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
        have hlt : pv < qv := hpq
        clear hpq
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        induction d with
        | zero => exact hJ_ord ⟨pv, hpv⟩ hqv
        | succ d ih =>
          have hmid : pv + d + 1 < s := by omega
          exact (ih (by omega) (by omega)).trans ((hJ_sub ⟨pv + d + 1, hmid⟩).2.1.le.trans
            (hJ_ord ⟨pv + d + 1, hmid⟩ hqv))
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · linarith [hi_mem.2, hj_mem.1, hord_le hlt]
      · exact hij rfl
      · linarith [hi_mem.1, hj_mem.2, hord_le hgt]
    · intro i
      have hsub_i : Ioo (0 - δ₀) (1 + δ₀) ⊆ Ioo (-δ_i i) (1 + δ_i i) := by
        have hle : δ₀ ≤ δ_i i := Finset.inf'_le _ (Finset.mem_univ i)
        exact fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hφ_diff i).mono hsub_i
    · intro i
      obtain ⟨Cφ, hCφ⟩ := hφ_hold i
      have hsub_i : Ioo (0 - δ₀) (1 + δ₀) ⊆ Ioo (-δ_i i) (1 + δ_i i) := by
        have hle : δ₀ ≤ δ_i i := Finset.inf'_le _ (Finset.mem_univ i)
        exact fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ⟨Cφ, hCφ.mono hsub_i⟩
    · exact hφ_contr
  obtain ⟨δ', _, hV⟩ := h1dim.exists_isConformalIFS
  refine ⟨φ_ext, Ioo (0 - δ') (1 + δ'), hV, hφ_eq, himg_k, fun i hi ↦ ?_⟩
  rw [himg_k i, himg_k ⟨i.1 + 1, hi⟩, csSup_Icc (hJ_sub i).2.1.le,
    csInf_Icc (hJ_sub ⟨i.1 + 1, hi⟩).2.1.le]
  exact hJ_ord i hi

private lemma codingMap_eq_cons {ι : Type*} {Φ : ι → ℝ → ℝ} {X V : Set ℝ}
    (h : IsConformalIFS Φ X V) (ω : ℕ → ι) :
    h.codingMap ω = Φ (ω 0) (h.codingMap (seqShift ω)) := by
  obtain ⟨C, _, ξ, hξ, hdiam⟩ := h.exists_diam_wordMap_le_pow
  have htend : Tendsto (fun m : ℕ ↦ C * ξ ^ (m + 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ C * ξ ^ m) atTop (𝓝 0) := by
      simpa [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2)
    exact h0.comp (tendsto_add_atTop_nat 1)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  have h1 := h.codingMap_mem_wordMap_image ω (m + 1)
  have h2 : Φ (ω 0) (h.codingMap (seqShift ω)) ∈ wordMap Φ (seqRestrict ω (m + 1)) '' X := by
    rw [seqRestrict_succ, wordMap_cons, image_comp]
    exact mem_image_of_mem _ (h.codingMap_mem_wordMap_image (seqShift ω) m)
  have hle_d := dist_le_diam_of_mem (h.isCompact_wordMap_image_X _).isBounded h1 h2
  have hd_bd : diam (wordMap Φ (seqRestrict ω (m + 1)) '' X) ≤ C * ξ ^ (m + 1) := by
    simpa [length_seqRestrict] using hdiam (seqRestrict ω (m + 1))
  exact hle_d.trans (hd_bd.trans hm.le)

/-- Interior symbolic semiconjugacy `f (h.codingMap ω) = h.codingMap (seqShift ω)` whenever
`h.codingMap (seqShift ω) ∈ Ioo 0 1`. -/
theorem IsExpandingPiecewiseC1AlphaFullBranches.semiconj_codingMap_of_mem_Ioo {s : ℕ} {f : ℝ → ℝ}
    {a_br b_br : Fin s → ℝ} {φ_inv φ_ext : Fin s → ℝ → ℝ} {V : Set ℝ}
    (hf : IsExpandingPiecewiseC1AlphaFullBranches f a_br b_br φ_inv)
    (h : IsConformalIFS φ_ext (Icc 0 1) V)
    (heq : ∀ i : Fin s, EqOn (φ_ext i) (φ_inv i) (Icc 0 1)) (ω : ℕ → Fin s)
    (hx_int : h.codingMap (seqShift ω) ∈ Ioo (0 : ℝ) 1) :
    f (h.codingMap ω) = h.codingMap (seqShift ω) := by
  obtain ⟨_, h_ab, _, ⟨_, _, _, _, hbr⟩⟩ := hf
  obtain ⟨f_ext, hf_eq, _, _, _, hf_img, hf_inv_r, hf_inv_l⟩ := hbr (ω 0)
  have hx_mem : h.codingMap (seqShift ω) ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx_int
  have himg_eq : φ_ext (ω 0) '' Icc (0 : ℝ) 1 = Icc (a_br (ω 0)) (b_br (ω 0)) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [heq (ω 0) hx]; exact (hf_inv_r x hx).1
    · intro hy
      have hfy : f_ext y ∈ Icc (0 : ℝ) 1 := hf_img ▸ mem_image_of_mem f_ext hy
      exact ⟨f_ext y, hfy, by rw [heq (ω 0) hfy, hf_inv_l y hy]⟩
  have hcc : φ_ext (ω 0) '' Icc (0 : ℝ) 1 =
      Icc (min (φ_ext (ω 0) 0) (φ_ext (ω 0) 1)) (max (φ_ext (ω 0) 0) (φ_ext (ω 0) 1)) := by
    simpa [wordMap_singleton] using h.wordMap_image_Icc_eq_Icc [ω 0]
  have hmin_eq : min (φ_ext (ω 0) 0) (φ_ext (ω 0) 1) = a_br (ω 0) := by
    have hlt1 : min (φ_ext (ω 0) 0) (φ_ext (ω 0) 1) ≤ max (φ_ext (ω 0) 0) (φ_ext (ω 0) 1) :=
      min_le_max
    have hlt2 : a_br (ω 0) ≤ b_br (ω 0) := (h_ab (ω 0)).2.1.le
    have hIcc : Icc (min (φ_ext (ω 0) 0) (φ_ext (ω 0) 1))
        (max (φ_ext (ω 0) 0) (φ_ext (ω 0) 1)) = Icc (a_br (ω 0)) (b_br (ω 0)) :=
      hcc.symm.trans himg_eq
    simpa [csInf_Icc hlt1, csInf_Icc hlt2] using congrArg sInf hIcc
  have hmax_eq : max (φ_ext (ω 0) 0) (φ_ext (ω 0) 1) = b_br (ω 0) := by
    have hlt1 : min (φ_ext (ω 0) 0) (φ_ext (ω 0) 1) ≤ max (φ_ext (ω 0) 0) (φ_ext (ω 0) 1) :=
      min_le_max
    have hlt2 : a_br (ω 0) ≤ b_br (ω 0) := (h_ab (ω 0)).2.1.le
    have hIcc : Icc (min (φ_ext (ω 0) 0) (φ_ext (ω 0) 1))
        (max (φ_ext (ω 0) 0) (φ_ext (ω 0) 1)) = Icc (a_br (ω 0)) (b_br (ω 0)) :=
      hcc.symm.trans himg_eq
    simpa [csSup_Icc hlt1, csSup_Icc hlt2] using congrArg sSup hIcc
  have hφ_int : φ_ext (ω 0) (h.codingMap (seqShift ω)) ∈ Ioo (a_br (ω 0)) (b_br (ω 0)) := by
    rw [← hmin_eq, ← hmax_eq]
    rcases by simpa [wordMap_singleton] using h.strictMonoOn_or_strictAntiOn_wordMap [ω 0]
      with ⟨_, hm⟩ | ⟨_, ha⟩
    · have h01 : φ_ext (ω 0) 0 < φ_ext (ω 0) 1 :=
        hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
      rw [min_eq_left h01.le, max_eq_right h01.le]
      exact ⟨hm (left_mem_Icc.mpr zero_le_one) hx_mem hx_int.1,
        hm hx_mem (right_mem_Icc.mpr zero_le_one) hx_int.2⟩
    · have h10 : φ_ext (ω 0) 1 < φ_ext (ω 0) 0 :=
        ha (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
      rw [min_eq_right h10.le, max_eq_left h10.le]
      exact ⟨ha hx_mem (right_mem_Icc.mpr zero_le_one) hx_int.2,
        ha (left_mem_Icc.mpr zero_le_one) hx_mem hx_int.1⟩
  rw [codingMap_eq_cons h ω, hf_eq hφ_int, heq (ω 0) hx_mem]
  exact (hf_inv_r (h.codingMap (seqShift ω)) hx_mem).2

/-- Global symbolic semiconjugacy `f (h.codingMap ω) = h.codingMap (seqShift ω)` when `f` also
agrees with the inverse branches at the branch endpoints (`f (φ_inv i 0) = 0` and
`f (φ_inv i 1) = 1`). -/
theorem IsExpandingPiecewiseC1AlphaFullBranches.semiconj_codingMap {s : ℕ} {f : ℝ → ℝ}
    {a_br b_br : Fin s → ℝ} {φ_inv φ_ext : Fin s → ℝ → ℝ} {V : Set ℝ}
    (hf : IsExpandingPiecewiseC1AlphaFullBranches f a_br b_br φ_inv)
    (h : IsConformalIFS φ_ext (Icc 0 1) V)
    (heq : ∀ i : Fin s, EqOn (φ_ext i) (φ_inv i) (Icc 0 1))
    (hbdy : ∀ i : Fin s, f (φ_inv i 0) = 0 ∧ f (φ_inv i 1) = 1) (ω : ℕ → Fin s) :
    f (h.codingMap ω) = h.codingMap (seqShift ω) := by
  have hx_mem : h.codingMap (seqShift ω) ∈ Icc (0 : ℝ) 1 := h.codingMap_mem_X (seqShift ω)
  rcases eq_or_lt_of_le hx_mem.1 with h0 | h0_lt
  · rw [codingMap_eq_cons h ω, heq (ω 0) hx_mem, ← h0]
    exact (hbdy (ω 0)).1
  · rcases eq_or_lt_of_le hx_mem.2 with h1 | h1_lt
    · rw [codingMap_eq_cons h ω, heq (ω 0) hx_mem, h1]
      exact (hbdy (ω 0)).2
    · exact hf.semiconj_codingMap_of_mem_Ioo h heq ω ⟨h0_lt, h1_lt⟩

/-- Concrete two-branch affine builder for `IsExpandingPiecewiseC1AlphaFullBranches`: any function
`f : ℝ → ℝ` agreeing with `x ↦ x / c₀` on `(0, c₀)` and `x ↦ (x - (1 - c₁)) / c₁` on
`(1 - c₁, 1)` (`0 < c₀, c₁ < 1`, `c₀ + c₁ ≤ 1`) satisfies `IsExpandingPiecewiseC1AlphaFullBranches`
with inverse branches `c₀ * x` and `c₁ * x + (1 - c₁)`. -/
theorem isExpandingPiecewiseC1AlphaFullBranches_twoBranchAffine
    {f : ℝ → ℝ} {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₀_lt : c₀ < 1)
    (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hsum : c₀ + c₁ ≤ 1)
    (hf0 : EqOn f (fun x ↦ x / c₀) (Ioo 0 c₀))
    (hf1 : EqOn f (fun x ↦ (x - (1 - c₁)) / c₁) (Ioo (1 - c₁) 1)) :
    IsExpandingPiecewiseC1AlphaFullBranches f ![0, 1 - c₁] ![c₀, 1]
      (fun i x ↦ if i = 0 then c₀ * x else c₁ * x + (1 - c₁)) := by
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun ⟨v, hv⟩ ↦ by
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  refine ⟨le_rfl, fun i ↦ ?_, fun i hi ↦ ?_, 1, one_pos, 1, one_pos, fun i ↦ ?_⟩
  · rcases hfin2 i with rfl | rfl
    · simp only [Matrix.cons_val_zero]
      exact ⟨le_rfl, hc₀, hc₀_lt.le⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨by linarith, by linarith, le_rfl⟩
  · rcases hfin2 i with rfl | rfl
    · change c₀ ≤ 1 - c₁; linarith
    · exfalso; simp at hi
  · rcases hfin2 i with rfl | rfl
    · let g : ℝ → ℝ := fun x ↦ x / c₀
      have hderiv : ∀ y : ℝ, deriv g y = c₀⁻¹ := fun y ↦ by
        simp only [g, div_eq_mul_inv]
        exact ((hasDerivAt_id y).mul_const c₀⁻¹).deriv.trans (one_mul _)
      refine ⟨g, fun x hx ↦ hf0 hx, (differentiable_id.div_const c₀).differentiableOn,
        ⟨0, fun x _ y _ ↦ by simp [hderiv x, hderiv y]⟩, fun y _ ↦ ?_, ?_, ?_, ?_⟩
      · rw [hderiv y, abs_of_pos (inv_pos.mpr hc₀)]
        exact (one_lt_inv₀ hc₀).mpr hc₀_lt
      · simp only [Matrix.cons_val_zero]
        ext z; constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨div_nonneg hx.1 hc₀.le, (div_le_one hc₀).mpr hx.2⟩
        · intro hz
          exact ⟨c₀ * z, ⟨mul_nonneg hc₀.le hz.1, by nlinarith [hz.2]⟩,
            by simp [g, mul_div_cancel_left₀ _ hc₀.ne']⟩
      · intro x hx
        simp only [Matrix.cons_val_zero, ↓reduceIte, g]
        exact ⟨⟨mul_nonneg hc₀.le hx.1, by nlinarith [hx.2]⟩, mul_div_cancel_left₀ _ hc₀.ne'⟩
      · intro y _
        simp only [↓reduceIte, g]
        exact mul_div_cancel₀ _ hc₀.ne'
    · let g : ℝ → ℝ := fun x ↦ (x - (1 - c₁)) / c₁
      have hderiv : ∀ y : ℝ, deriv g y = c₁⁻¹ := fun y ↦ by
        have heq : g = fun x ↦ (x - (1 - c₁)) * c₁⁻¹ := by ext x; simp [g, div_eq_mul_inv]
        rw [heq]
        exact (((hasDerivAt_id y).sub_const (1 - c₁)).mul_const c₁⁻¹).deriv.trans (one_mul _)
      refine ⟨g, fun x hx ↦ hf1 hx,
        ((differentiable_id.sub_const _).div_const c₁).differentiableOn,
        ⟨0, fun x _ y _ ↦ by simp [hderiv x, hderiv y]⟩, fun y _ ↦ ?_, ?_, ?_, ?_⟩
      · rw [hderiv y, abs_of_pos (inv_pos.mpr hc₁)]
        exact (one_lt_inv₀ hc₁).mpr hc₁_lt
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ext z; constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hc₁.le, (div_le_one hc₁).mpr (by linarith [hx.2])⟩
        · intro hz
          exact ⟨c₁ * z + (1 - c₁), ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩,
            by dsimp [g]; field_simp [hc₁.ne']; ring⟩
      · intro x hx
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, ↓reduceIte, g]
        refine ⟨⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, ?_⟩
        field_simp [hc₁.ne']; ring
      · intro y _
        simp only [one_ne_zero, ↓reduceIte, g]
        field_simp [hc₁.ne']; ring

/-- Example 5.3: the doubling map `g(x) = 2x` on `[0, 1/2)` and `2x - 1` on
`[1/2, 1]` satisfies `IsExpandingPiecewiseC1AlphaFullBranches`. -/
theorem isExpandingPiecewiseC1AlphaFullBranches_doubling :
    IsExpandingPiecewiseC1AlphaFullBranches
      (fun x : ℝ ↦ if x < 1 / 2 then 2 * x else 2 * x - 1) ![0, 1 / 2] ![1 / 2, 1]
      (fun i x ↦ if i = 0 then x / 2 else (x + 1) / 2) := by
  have h := isExpandingPiecewiseC1AlphaFullBranches_twoBranchAffine
    (f := fun x : ℝ ↦ if x < 1 / 2 then 2 * x else 2 * x - 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (by norm_num)
    (fun x hx ↦ by
      dsimp only; split_ifs with hlt
      · ring
      · exfalso; exact hlt hx.2)
    (fun x hx ↦ by
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12] at hx
      dsimp only; split_ifs with hlt
      · linarith [hx.1]
      · ring)
  have ha : (![0, 1 - 1 / 2] : Fin 2 → ℝ) = ![0, 1 / 2] := by
    ext i; fin_cases i <;> norm_num
  have hinv : (fun (i : Fin 2) (x : ℝ) ↦ if i = 0 then 1 / 2 * x else 1 / 2 * x + (1 - 1 / 2)) =
      fun i x ↦ if i = 0 then x / 2 else (x + 1) / 2 := by
    ext i x; split_ifs <;> ring
  rwa [ha, hinv] at h

/-- Example 5.3 and Example 5.4: the `(m, n)` Cantor map (`m, n ≥ 3`)
satisfies `IsExpandingPiecewiseC1AlphaFullBranches`. -/
theorem isExpandingPiecewiseC1AlphaFullBranches_nonuniformCantor {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    IsExpandingPiecewiseC1AlphaFullBranches
      (fun x : ℝ ↦ if x ≤ (m : ℝ)⁻¹ then (m : ℝ) * x else (n : ℝ) * x - ((n : ℝ) - 1))
      ![0, 1 - (n : ℝ)⁻¹] ![(m : ℝ)⁻¹, 1]
      (fun i x ↦ if i = 0 then x / (m : ℝ) else (x + (n : ℝ) - 1) / (n : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcm0 : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hm_pos
  have hcn0 : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hcm1 : (m : ℝ)⁻¹ < 1 := (inv_lt_one₀ hm_pos).mpr (by linarith)
  have hcn1 : (n : ℝ)⁻¹ < 1 := (inv_lt_one₀ hn_pos).mpr (by linarith)
  have hsum : (m : ℝ)⁻¹ + (n : ℝ)⁻¹ ≤ 1 := by
    have h1 : (m : ℝ)⁻¹ ≤ 1 / 3 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have h2 : (n : ℝ)⁻¹ ≤ 1 / 3 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  have h := isExpandingPiecewiseC1AlphaFullBranches_twoBranchAffine
    (f := fun x : ℝ ↦ if x ≤ (m : ℝ)⁻¹ then (m : ℝ) * x else (n : ℝ) * x - ((n : ℝ) - 1))
    hcm0 hcm1 hcn0 hcn1 hsum
    (fun x hx ↦ by
      dsimp only; split_ifs with hle
      · rw [div_inv_eq_mul, mul_comm]
      · exfalso; exact hle hx.2.le)
    (fun x hx ↦ by
      have hgt : ¬ x ≤ (m : ℝ)⁻¹ := by linarith [hx.1, hsum]
      dsimp only; simp only [hgt, ↓reduceIte]
      field_simp [hn_pos.ne'])
  have hinv : (fun (i : Fin 2) (x : ℝ) ↦
        if i = 0 then (m : ℝ)⁻¹ * x else (n : ℝ)⁻¹ * x + (1 - (n : ℝ)⁻¹)) =
      fun i x ↦ if i = 0 then x / (m : ℝ) else (x + (n : ℝ) - 1) / (n : ℝ) := by
    ext i x; split_ifs
    · ring
    · field_simp [hn_pos.ne']; ring
  rwa [hinv] at h

end PiecewiseExpanding

/-! ### Section 2: Same Branch Signature and Symbolic Order Preservation -/

section SameSignature

/-- Two branch families `Φ₁, Φ₂ : Fin s → ℝ → ℝ` on `[0, 1]` have the *same signature* if each
branch `i` is orientation-preserving (`Φ i 0 < Φ i 1`) in `Φ₁` if and only if it is in `Φ₂`. -/
@[expose] def SameBranchSignature {s : ℕ} (Φ₁ Φ₂ : Fin s → ℝ → ℝ) : Prop :=
  ∀ i : Fin s, Φ₁ i 0 < Φ₁ i 1 ↔ Φ₂ i 0 < Φ₂ i 1

@[simp] theorem sameBranchSignature_iff {s : ℕ} (Φ₁ Φ₂ : Fin s → ℝ → ℝ) :
    SameBranchSignature Φ₁ Φ₂ ↔ ∀ i : Fin s, Φ₁ i 0 < Φ₁ i 1 ↔ Φ₂ i 0 < Φ₂ i 1 := Iff.rfl

private lemma seqRestrict_apply_lt {ι : Type*} (ω : ℕ → ι) {k j : ℕ} (hj : j < k) :
    (seqRestrict ω k)[j]'(by rw [length_seqRestrict]; exact hj) = ω j := by
  induction k generalizing ω j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ m =>
      simp only [seqRestrict_succ, List.getElem_cons_succ]
      exact ih (fun r ↦ ω (r + 1)) (Nat.lt_of_succ_lt_succ hj)

private lemma codingMap_eq_wordMap_succ {ι : Type*} {Φ : ι → ℝ → ℝ} {X V : Set ℝ}
    (h : IsConformalIFS Φ X V) (ω : ℕ → ι) (k : ℕ) :
    h.codingMap ω =
      wordMap Φ (seqRestrict ω k) (Φ (ω k) (h.codingMap (seqShift^[k + 1] ω))) := by
  induction k generalizing ω with
  | zero =>
    rw [seqRestrict_zero, wordMap_nil, id_eq, Function.iterate_one]
    exact codingMap_eq_cons h ω
  | succ n ih =>
    rw [codingMap_eq_cons h ω, ih (seqShift ω), seqRestrict_succ, wordMap_cons,
      Function.comp_apply]
    congr 2

private lemma branch_strictMonoOn_iff {s : ℕ} {Φ : Fin s → ℝ → ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc 0 1) V) (i : Fin s) :
    StrictMonoOn (Φ i) (Icc 0 1) ↔ Φ i 0 < Φ i 1 := by
  constructor
  · intro hm; exact hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  · intro hlt
    rcases by simpa [wordMap_singleton] using h.strictMonoOn_or_strictAntiOn_wordMap [i]
      with ⟨_, hm⟩ | ⟨_, ha⟩
    · exact hm
    · exact absurd (ha (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one)
        (not_lt.mpr hlt.le)

private lemma branch_strictAntiOn_iff {s : ℕ} {Φ : Fin s → ℝ → ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc 0 1) V) (i : Fin s) :
    StrictAntiOn (Φ i) (Icc 0 1) ↔ Φ i 1 < Φ i 0 := by
  constructor
  · intro ha; exact ha (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  · intro hlt
    rcases by simpa [wordMap_singleton] using h.strictMonoOn_or_strictAntiOn_wordMap [i]
      with ⟨_, hm⟩ | ⟨_, ha⟩
    · exact absurd (hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one)
        (not_lt.mpr hlt.le)
    · exact ha

private lemma wordMap_strictMonoOn_cons_iff {s : ℕ} {Φ : Fin s → ℝ → ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc 0 1) V) (a : Fin s) (t : Word (Fin s)) :
    StrictMonoOn (wordMap Φ (a :: t)) (Icc 0 1) ↔
      (StrictMonoOn (Φ a) (Icc 0 1) ↔ StrictMonoOn (wordMap Φ t) (Icc 0 1)) := by
  rcases by simpa [wordMap_singleton] using h.strictMonoOn_or_strictAntiOn_wordMap [a]
    with ⟨_, hma⟩ | ⟨_, haa⟩
  · rcases h.strictMonoOn_or_strictAntiOn_wordMap t with ⟨_, hmt⟩ | ⟨_, hat⟩
    · simp only [wordMap_cons, hma, hmt, iff_true]
      exact hma.comp hmt (h.wordMap_mapsTo_X t)
    · have hnot_t : ¬ StrictMonoOn (wordMap Φ t) (Icc 0 1) := fun hm ↦
        not_lt.mpr (hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          zero_lt_one).le (hat (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
            zero_lt_one)
      have hnot_c : ¬ StrictMonoOn (Φ a ∘ wordMap Φ t) (Icc 0 1) := fun hc ↦ by
        have hanti := hma.comp_strictAntiOn hat (h.wordMap_mapsTo_X t)
        exact not_lt.mpr (hc (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          zero_lt_one).le (hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
            zero_lt_one)
      rw [wordMap_cons]; exact ⟨fun hc ↦ (hnot_c hc).elim, fun heq ↦ (hnot_t (heq.mp hma)).elim⟩
  · have hnot_a : ¬ StrictMonoOn (Φ a) (Icc 0 1) := fun hm ↦
      not_lt.mpr (hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        zero_lt_one).le (haa (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          zero_lt_one)
    rcases h.strictMonoOn_or_strictAntiOn_wordMap t with ⟨_, hmt⟩ | ⟨_, hat⟩
    · have hnot_c : ¬ StrictMonoOn (Φ a ∘ wordMap Φ t) (Icc 0 1) := fun hc ↦ by
        have hanti := haa.comp_strictMonoOn hmt (h.wordMap_mapsTo_X t)
        exact not_lt.mpr (hc (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          zero_lt_one).le (hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
            zero_lt_one)
      rw [wordMap_cons]; exact ⟨fun hc ↦ (hnot_c hc).elim, fun heq ↦ (hnot_a (heq.mpr hmt)).elim⟩
    · have hnot_t : ¬ StrictMonoOn (wordMap Φ t) (Icc 0 1) := fun hm ↦
        not_lt.mpr (hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          zero_lt_one).le (hat (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
            zero_lt_one)
      simp only [wordMap_cons, hnot_a, hnot_t, iff_true]
      exact haa.comp hat (h.wordMap_mapsTo_X t)

private lemma wordMap_strictMonoOn_iff_of_sameBranchSignature {s : ℕ}
    {Φ₁ Φ₂ : Fin s → ℝ → ℝ} {V₁ V₂ : Set ℝ}
    (h₁ : IsConformalIFS Φ₁ (Icc 0 1) V₁) (h₂ : IsConformalIFS Φ₂ (Icc 0 1) V₂)
    (hsig : SameBranchSignature Φ₁ Φ₂) (u : Word (Fin s)) :
    StrictMonoOn (wordMap Φ₁ u) (Icc 0 1) ↔ StrictMonoOn (wordMap Φ₂ u) (Icc 0 1) := by
  induction u with
  | nil => simp [wordMap_nil]
  | cons a t ih =>
    rw [wordMap_strictMonoOn_cons_iff h₁, wordMap_strictMonoOn_cons_iff h₂,
      branch_strictMonoOn_iff h₁ a, branch_strictMonoOn_iff h₂ a, hsig a, ih]

private lemma branch_le_of_lt_fin {s : ℕ} {Φ : Fin s → ℝ → ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc 0 1) V)
    (hord : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ i '' Icc 0 1) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    {i j : Fin s} (hij : i < j) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    Φ i x ≤ Φ j y := by
  have hsup_le_inf : sSup (Φ i '' Icc 0 1) ≤ sInf (Φ j '' Icc 0 1) :=
    h.sSup_le_sInf_wordMap_of_ordered hord hij
  have hx_le : Φ i x ≤ sSup (Φ i '' Icc 0 1) := by
    simpa [wordMap_singleton] using
      le_csSup (h.isCompact_wordMap_image_X [i]).bddAbove (mem_image_of_mem _ hx)
  have hy_ge : sInf (Φ j '' Icc 0 1) ≤ Φ j y := by
    simpa [wordMap_singleton] using
      csInf_le (h.isCompact_wordMap_image_X [j]).bddBelow (mem_image_of_mem _ hy)
  exact hx_le.trans (hsup_le_inf.trans hy_ge)

private lemma fullInterval_branch_endpoints {s : ℕ} (hs : 2 ≤ s) {Φ : Fin s → ℝ → ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc 0 1) V) (hlim : h.limitSet = Icc 0 1)
    (hord : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ i '' Icc 0 1) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc 0 1)) :
    sInf (Φ ⟨0, by omega⟩ '' Icc 0 1) = 0 ∧
    sSup (Φ ⟨s - 1, by omega⟩ '' Icc 0 1) = 1 ∧
    (∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ i '' Icc 0 1) = sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc 0 1)) := by
  have hunion : (⋃ i : Fin s, Φ i '' Icc 0 1) = Icc 0 1 := by
    ext x; constructor
    · rintro ⟨_, ⟨i, rfl⟩, y, hy, rfl⟩
      simpa [wordMap_singleton] using h.wordMap_mapsTo_X [i] hy
    · intro hx
      rw [← hlim] at hx
      obtain ⟨ω, rfl⟩ := hx
      refine mem_iUnion.mpr ⟨ω 0, ?_⟩
      exact codingMap_eq_cons h ω ▸ mem_image_of_mem _ (h.codingMap_mem_X (seqShift ω))
  have hinf0 : sInf (Φ ⟨0, by omega⟩ '' Icc 0 1) = 0 := by
    have hmem0 : (0 : ℝ) ∈ ⋃ i : Fin s, Φ i '' Icc 0 1 := by
      rw [hunion]; exact left_mem_Icc.mpr zero_le_one
    obtain ⟨i, y, hy, hy0⟩ := mem_iUnion.mp hmem0
    have hge0 : 0 ≤ sInf (Φ ⟨0, by omega⟩ '' Icc 0 1) := by
      have hsub : Φ ⟨0, by omega⟩ '' Icc 0 1 ⊆ Icc 0 1 := by
        simpa [wordMap_singleton] using (h.wordMap_mapsTo_X [⟨0, by omega⟩]).image_subset
      exact le_csInf (nonempty_Icc.mpr zero_le_one |>.image _) fun z hz ↦ (hsub hz).1
    have hle0 : sInf (Φ ⟨0, by omega⟩ '' Icc 0 1) ≤ 0 := by
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq] at hy0
        simpa [wordMap_singleton, hy0] using
          csInf_le (h.isCompact_wordMap_image_X [⟨0, by omega⟩]).bddBelow
            (mem_image_of_mem (wordMap Φ [⟨0, by omega⟩]) hy)
      · have hlt : (⟨0, by omega⟩ : Fin s) < i := hipos
        have h1 := branch_le_of_lt_fin h hord hlt (left_mem_Icc.mpr zero_le_one) hy
        have h2 : sInf (Φ ⟨0, by omega⟩ '' Icc 0 1) ≤ Φ ⟨0, by omega⟩ 0 := by
          simpa [wordMap_singleton] using
            csInf_le (h.isCompact_wordMap_image_X [⟨0, by omega⟩]).bddBelow
              (mem_image_of_mem (wordMap Φ [⟨0, by omega⟩]) (left_mem_Icc.mpr zero_le_one))
        linarith
    exact le_antisymm hle0 hge0
  have hsup1 : sSup (Φ ⟨s - 1, by omega⟩ '' Icc 0 1) = 1 := by
    have hmem1 : (1 : ℝ) ∈ ⋃ i : Fin s, Φ i '' Icc 0 1 := by
      rw [hunion]; exact right_mem_Icc.mpr zero_le_one
    obtain ⟨i, y, hy, hy1⟩ := mem_iUnion.mp hmem1
    have hle1 : sSup (Φ ⟨s - 1, by omega⟩ '' Icc 0 1) ≤ 1 := by
      have hsub : Φ ⟨s - 1, by omega⟩ '' Icc 0 1 ⊆ Icc 0 1 := by
        simpa [wordMap_singleton] using (h.wordMap_mapsTo_X [⟨s - 1, by omega⟩]).image_subset
      exact csSup_le (nonempty_Icc.mpr zero_le_one |>.image _) fun z hz ↦ (hsub hz).2
    have hge1 : 1 ≤ sSup (Φ ⟨s - 1, by omega⟩ '' Icc 0 1) := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt i.2) with hilast | hilt
      · have hi_eq : i = ⟨s - 1, by omega⟩ := Fin.ext hilast
        rw [hi_eq] at hy1
        simpa [wordMap_singleton, hy1] using
          le_csSup (h.isCompact_wordMap_image_X [⟨s - 1, by omega⟩]).bddAbove
            (mem_image_of_mem (wordMap Φ [⟨s - 1, by omega⟩]) hy)
      · have hlt : i < ⟨s - 1, by omega⟩ := hilt
        have h1 := branch_le_of_lt_fin h hord hlt hy (right_mem_Icc.mpr zero_le_one)
        have h2 : Φ ⟨s - 1, by omega⟩ 1 ≤ sSup (Φ ⟨s - 1, by omega⟩ '' Icc 0 1) := by
          simpa [wordMap_singleton] using
            le_csSup (h.isCompact_wordMap_image_X [⟨s - 1, by omega⟩]).bddAbove
              (mem_image_of_mem (wordMap Φ [⟨s - 1, by omega⟩]) (right_mem_Icc.mpr zero_le_one))
        linarith
    exact le_antisymm hle1 hge1
  refine ⟨hinf0, hsup1, fun i hi ↦ le_antisymm (hord i hi) ?_⟩
  by_contra hlt; push Not at hlt
  let m : ℝ := (sSup (Φ i '' Icc 0 1) + sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc 0 1)) / 2
  have hm_Icc : m ∈ Icc (0 : ℝ) 1 := by
    have hsub1 : Φ i '' Icc 0 1 ⊆ Icc 0 1 := by
      simpa [wordMap_singleton] using (h.wordMap_mapsTo_X [i]).image_subset
    have hsub2 : Φ ⟨i.1 + 1, hi⟩ '' Icc 0 1 ⊆ Icc 0 1 := by
      simpa [wordMap_singleton] using (h.wordMap_mapsTo_X [⟨i.1 + 1, hi⟩]).image_subset
    have h0le : Φ i 0 ≤ sSup (Φ i '' Icc 0 1) := by
      simpa [wordMap_singleton] using
        le_csSup (h.isCompact_wordMap_image_X [i]).bddAbove
          (mem_image_of_mem (wordMap Φ [i]) (left_mem_Icc.mpr zero_le_one))
    have h1 : 0 ≤ sSup (Φ i '' Icc 0 1) :=
      (hsub1 (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one))).1.trans h0le
    have hinf_le : sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc 0 1) ≤ Φ ⟨i.1 + 1, hi⟩ 0 := by
      simpa [wordMap_singleton] using
        csInf_le (h.isCompact_wordMap_image_X [⟨i.1 + 1, hi⟩]).bddBelow
          (mem_image_of_mem (wordMap Φ [⟨i.1 + 1, hi⟩]) (left_mem_Icc.mpr zero_le_one))
    have h2 : sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc 0 1) ≤ 1 :=
      hinf_le.trans (hsub2 (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one))).2
    exact ⟨by dsimp [m]; linarith [h1, h2, hlt], by dsimp [m]; linarith [h1, h2, hlt]⟩
  have hm_mem : m ∈ ⋃ j : Fin s, Φ j '' Icc 0 1 := by rw [hunion]; exact hm_Icc
  obtain ⟨j, y, hy, hym⟩ := mem_iUnion.mp hm_mem
  rcases Nat.lt_or_ge i.1 j.1 with hij | hji
  · have hle_j : ⟨i.1 + 1, hi⟩ ≤ j := hij
    rcases eq_or_lt_of_le hle_j with rfl | hlt_j
    · have hge : sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc 0 1) ≤ Φ ⟨i.1 + 1, hi⟩ y := by
        simpa [wordMap_singleton] using
          csInf_le (h.isCompact_wordMap_image_X [⟨i.1 + 1, hi⟩]).bddBelow
            (mem_image_of_mem (wordMap Φ [⟨i.1 + 1, hi⟩]) hy)
      rw [hym] at hge; dsimp [m] at hge; linarith
    · have h1 := branch_le_of_lt_fin h hord hlt_j (left_mem_Icc.mpr zero_le_one) hy
      have h2 : sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc 0 1) ≤ Φ ⟨i.1 + 1, hi⟩ 0 := by
        simpa [wordMap_singleton] using
          csInf_le (h.isCompact_wordMap_image_X [⟨i.1 + 1, hi⟩]).bddBelow
            (mem_image_of_mem (wordMap Φ [⟨i.1 + 1, hi⟩]) (left_mem_Icc.mpr zero_le_one))
      dsimp [m] at hym; linarith
  · rcases eq_or_lt_of_le hji with hji_eq | hlt_j
    · have hj_eq : j = i := Fin.ext hji_eq
      have hle : Φ j y ≤ sSup (Φ j '' Icc 0 1) := by
        simpa [wordMap_singleton] using
          le_csSup (h.isCompact_wordMap_image_X [j]).bddAbove
            (mem_image_of_mem (wordMap Φ [j]) hy)
      rw [hym, hj_eq] at hle; dsimp [m] at hle; linarith
    · have h1 := branch_le_of_lt_fin h hord hlt_j hy (right_mem_Icc.mpr zero_le_one)
      have h2 : Φ i 1 ≤ sSup (Φ i '' Icc 0 1) := by
        simpa [wordMap_singleton] using
          le_csSup (h.isCompact_wordMap_image_X [i]).bddAbove
            (mem_image_of_mem (wordMap Φ [i]) (right_mem_Icc.mpr zero_le_one))
      dsimp [m] at hym; linarith

private lemma codingMap_endpoint_preserved {s : ℕ} (hs : 2 ≤ s) {Φ_f Φ_g : Fin s → ℝ → ℝ}
    {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f) (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g)
    (h_g_lim : h_g.limitSet = Icc 0 1)
    (hord_f : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_f i '' Icc 0 1) ≤ sInf (Φ_f ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hord_g : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_g i '' Icc 0 1) ≤ sInf (Φ_g ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hsig : SameBranchSignature Φ_f Φ_g) :
    ∀ γ : ℕ → Fin s,
      (h_f.codingMap γ = 0 → h_g.codingMap γ = 0) ∧
      (h_f.codingMap γ = 1 → h_g.codingMap γ = 1) := by
  obtain ⟨hinf0_g, hsup1_g, _⟩ := fullInterval_branch_endpoints hs h_g h_g_lim hord_g
  have hstep : ∀ (m : ℕ) (γ : ℕ → Fin s),
      (h_f.codingMap γ = 0 → (0 : ℝ) ∈ wordMap Φ_g (seqRestrict γ m) '' Icc 0 1) ∧
      (h_f.codingMap γ = 1 → (1 : ℝ) ∈ wordMap Φ_g (seqRestrict γ m) '' Icc 0 1) := by
    intro m
    induction m with
    | zero => intro γ; simp [wordMap_nil]
    | succ m ih =>
      intro γ
      have hcode_f : h_f.codingMap γ = Φ_f (γ 0) (h_f.codingMap (seqShift γ)) := by
        simpa [seqRestrict_zero, wordMap_nil] using codingMap_eq_wordMap_succ h_f γ 0
      have hmem_f : h_f.codingMap (seqShift γ) ∈ Icc (0 : ℝ) 1 := h_f.codingMap_mem_X _
      rw [seqRestrict_succ, wordMap_cons, image_comp]
      constructor
      · intro h0
        have hγ0 : γ 0 = ⟨0, by omega⟩ := by
          by_contra hne0
          have hpos : (⟨0, by omega⟩ : Fin s) < γ 0 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne0)
          have hlt0 : (0 : ℝ) < sSup (Φ_f ⟨0, by omega⟩ '' Icc 0 1) := by
            have hsub0 : Φ_f ⟨0, by omega⟩ '' Icc 0 1 ⊆ Icc 0 1 := by
              simpa [wordMap_singleton] using (h_f.wordMap_mapsTo_X [⟨0, by omega⟩]).image_subset
            have hinf_lt_sup : sInf (Φ_f ⟨0, by omega⟩ '' Icc 0 1) <
                sSup (Φ_f ⟨0, by omega⟩ '' Icc 0 1) := by
              rw [← wordMap_singleton Φ_f ⟨0, by omega⟩,
                h_f.wordMap_image_Icc_eq_Icc [⟨0, by omega⟩], csInf_Icc, csSup_Icc]
              · exact min_lt_max.mpr (h_f.wordMap_endpoints_ne [⟨0, by omega⟩])
              · exact min_le_max
              · exact min_le_max
            have h0_le : 0 ≤ sInf (Φ_f ⟨0, by omega⟩ '' Icc 0 1) :=
              le_csInf ((nonempty_Icc.mpr zero_le_one).image _) fun z hz ↦ (hsub0 hz).1
            linarith
          have hle_sup : sSup (Φ_f ⟨0, by omega⟩ '' Icc 0 1) ≤
              Φ_f (γ 0) (h_f.codingMap (seqShift γ)) := by
            refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
            rintro _ ⟨t, ht, rfl⟩
            exact branch_le_of_lt_fin h_f hord_f hpos ht hmem_f
          rw [hcode_f] at h0; linarith
        rw [hγ0] at hcode_f ⊢
        rcases by simpa [wordMap_singleton] using
          h_f.strictMonoOn_or_strictAntiOn_wordMap [⟨0, by omega⟩] with ⟨_, hmf⟩ | ⟨_, haf⟩
        · have hfg_mono : StrictMonoOn (Φ_g ⟨0, by omega⟩) (Icc 0 1) :=
            (branch_strictMonoOn_iff h_g _).mpr
              ((hsig _).mp ((branch_strictMonoOn_iff h_f _).mp hmf))
          have hshift0 : h_f.codingMap (seqShift γ) = 0 := by
            by_contra hne_s
            have hs_pos : 0 < h_f.codingMap (seqShift γ) := lt_of_le_of_ne hmem_f.1 (Ne.symm hne_s)
            have h0_le_f0 : 0 ≤ Φ_f ⟨0, by omega⟩ 0 := by
              have hsub0 : Φ_f ⟨0, by omega⟩ '' Icc 0 1 ⊆ Icc 0 1 := by
                simpa [wordMap_singleton] using (h_f.wordMap_mapsTo_X [⟨0, by omega⟩]).image_subset
              exact (hsub0 (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one))).1
            have hlt := hmf (left_mem_Icc.mpr zero_le_one) hmem_f hs_pos
            rw [hcode_f] at h0; linarith
          have hg0_eq : Φ_g ⟨0, by omega⟩ 0 = 0 := by
            have hinf_eq : sInf (Φ_g ⟨0, by omega⟩ '' Icc 0 1) =
                min (Φ_g ⟨0, by omega⟩ 0) (Φ_g ⟨0, by omega⟩ 1) := by
              rw [← wordMap_singleton Φ_g ⟨0, by omega⟩,
                h_g.wordMap_image_Icc_eq_Icc [⟨0, by omega⟩], csInf_Icc min_le_max]
            conv_rhs => rw [← hinf0_g, hinf_eq]
            exact (min_eq_left (hfg_mono (left_mem_Icc.mpr zero_le_one)
              (right_mem_Icc.mpr zero_le_one) zero_lt_one).le).symm
          exact ⟨0, (ih (seqShift γ)).1 hshift0, hg0_eq⟩
        · have hfg_anti : StrictAntiOn (Φ_g ⟨0, by omega⟩) (Icc 0 1) := by
            rw [branch_strictAntiOn_iff h_g]
            by_contra hle; push Not at hle
            have hlt_g : Φ_g ⟨0, by omega⟩ 0 < Φ_g ⟨0, by omega⟩ 1 :=
              lt_of_le_of_ne hle (by simpa [wordMap_singleton] using
                h_g.wordMap_endpoints_ne [⟨0, by omega⟩])
            exact not_lt.mpr ((hsig _).mpr hlt_g).le
              ((branch_strictAntiOn_iff h_f _).mp haf)
          have hshift1 : h_f.codingMap (seqShift γ) = 1 := by
            by_contra hne_s
            have hs_lt : h_f.codingMap (seqShift γ) < 1 := lt_of_le_of_ne hmem_f.2 hne_s
            have h0_le_f1 : 0 ≤ Φ_f ⟨0, by omega⟩ 1 := by
              have hsub0 : Φ_f ⟨0, by omega⟩ '' Icc 0 1 ⊆ Icc 0 1 := by
                simpa [wordMap_singleton] using (h_f.wordMap_mapsTo_X [⟨0, by omega⟩]).image_subset
              exact (hsub0 (mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one))).1
            have hlt := haf hmem_f (right_mem_Icc.mpr zero_le_one) hs_lt
            rw [hcode_f] at h0; linarith
          have hg1_eq : Φ_g ⟨0, by omega⟩ 1 = 0 := by
            have hinf_eq : sInf (Φ_g ⟨0, by omega⟩ '' Icc 0 1) =
                min (Φ_g ⟨0, by omega⟩ 0) (Φ_g ⟨0, by omega⟩ 1) := by
              rw [← wordMap_singleton Φ_g ⟨0, by omega⟩,
                h_g.wordMap_image_Icc_eq_Icc [⟨0, by omega⟩], csInf_Icc min_le_max]
            conv_rhs => rw [← hinf0_g, hinf_eq]
            exact (min_eq_right (hfg_anti (left_mem_Icc.mpr zero_le_one)
              (right_mem_Icc.mpr zero_le_one) zero_lt_one).le).symm
          exact ⟨1, (ih (seqShift γ)).2 hshift1, hg1_eq⟩
      · intro h1
        have hγlast : γ 0 = ⟨s - 1, by omega⟩ := by
          by_contra hnelast
          have hlt_last : γ 0 < ⟨s - 1, by omega⟩ := by
            have hne_val : (γ 0).1 ≠ s - 1 := fun heq ↦ hnelast (Fin.ext heq)
            have hlt_s : (γ 0).1 < s := (γ 0).2
            change (γ 0).1 < s - 1
            omega
          have hlt1 : sInf (Φ_f ⟨s - 1, by omega⟩ '' Icc 0 1) < 1 := by
            have hsubL : Φ_f ⟨s - 1, by omega⟩ '' Icc 0 1 ⊆ Icc 0 1 := by
              simpa [wordMap_singleton] using (h_f.wordMap_mapsTo_X [⟨s -
                1, by omega⟩]).image_subset
            have hinf_lt_sup : sInf (Φ_f ⟨s - 1, by omega⟩ '' Icc 0 1) <
                sSup (Φ_f ⟨s - 1, by omega⟩ '' Icc 0 1) := by
              rw [← wordMap_singleton Φ_f ⟨s - 1, by omega⟩,
                h_f.wordMap_image_Icc_eq_Icc [⟨s - 1, by omega⟩], csInf_Icc, csSup_Icc]
              · exact min_lt_max.mpr (h_f.wordMap_endpoints_ne [⟨s - 1, by omega⟩])
              · exact min_le_max
              · exact min_le_max
            have h_le1 : sSup (Φ_f ⟨s - 1, by omega⟩ '' Icc 0 1) ≤ 1 :=
              csSup_le ((nonempty_Icc.mpr zero_le_one).image _) fun z hz ↦ (hsubL hz).2
            linarith
          have hle_inf : Φ_f (γ 0) (h_f.codingMap (seqShift γ)) ≤
              sInf (Φ_f ⟨s - 1, by omega⟩ '' Icc 0 1) := by
            refine le_csInf ((nonempty_Icc.mpr zero_le_one).image _) ?_
            rintro _ ⟨t, ht, rfl⟩
            exact branch_le_of_lt_fin h_f hord_f hlt_last hmem_f ht
          rw [hcode_f] at h1; linarith
        rw [hγlast] at hcode_f ⊢
        rcases by simpa [wordMap_singleton] using
          h_f.strictMonoOn_or_strictAntiOn_wordMap [⟨s - 1, by omega⟩] with ⟨_, hmf⟩ | ⟨_, haf⟩
        · have hfg_mono : StrictMonoOn (Φ_g ⟨s - 1, by omega⟩) (Icc 0 1) :=
            (branch_strictMonoOn_iff h_g _).mpr
              ((hsig _).mp ((branch_strictMonoOn_iff h_f _).mp hmf))
          have hshift1 : h_f.codingMap (seqShift γ) = 1 := by
            by_contra hne_s
            have hs_lt : h_f.codingMap (seqShift γ) < 1 := lt_of_le_of_ne hmem_f.2 hne_s
            have hf1_le_1 : Φ_f ⟨s - 1, by omega⟩ 1 ≤ 1 := by
              have hsubL : Φ_f ⟨s - 1, by omega⟩ '' Icc 0 1 ⊆ Icc 0 1 := by
                simpa [wordMap_singleton] using (h_f.wordMap_mapsTo_X [⟨s -
                  1, by omega⟩]).image_subset
              exact (hsubL (mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one))).2
            have hlt := hmf hmem_f (right_mem_Icc.mpr zero_le_one) hs_lt
            rw [hcode_f] at h1; linarith
          have hg1_eq : Φ_g ⟨s - 1, by omega⟩ 1 = 1 := by
            have hsup_eq : sSup (Φ_g ⟨s - 1, by omega⟩ '' Icc 0 1) =
                max (Φ_g ⟨s - 1, by omega⟩ 0) (Φ_g ⟨s - 1, by omega⟩ 1) := by
              rw [← wordMap_singleton Φ_g ⟨s - 1, by omega⟩,
                h_g.wordMap_image_Icc_eq_Icc [⟨s - 1, by omega⟩], csSup_Icc min_le_max]
            conv_rhs => rw [← hsup1_g, hsup_eq]
            exact (max_eq_right (hfg_mono (left_mem_Icc.mpr zero_le_one)
              (right_mem_Icc.mpr zero_le_one) zero_lt_one).le).symm
          exact ⟨1, (ih (seqShift γ)).2 hshift1, hg1_eq⟩
        · have hfg_anti : StrictAntiOn (Φ_g ⟨s - 1, by omega⟩) (Icc 0 1) := by
            rw [branch_strictAntiOn_iff h_g]
            by_contra hle; push Not at hle
            have hlt_g : Φ_g ⟨s - 1, by omega⟩ 0 < Φ_g ⟨s - 1, by omega⟩ 1 :=
              lt_of_le_of_ne hle (by simpa [wordMap_singleton] using
                h_g.wordMap_endpoints_ne [⟨s - 1, by omega⟩])
            exact not_lt.mpr ((hsig _).mpr hlt_g).le
              ((branch_strictAntiOn_iff h_f _).mp haf)
          have hshift0 : h_f.codingMap (seqShift γ) = 0 := by
            by_contra hne_s
            have hs_pos : 0 < h_f.codingMap (seqShift γ) := lt_of_le_of_ne hmem_f.1 (Ne.symm hne_s)
            have hf0_le_1 : Φ_f ⟨s - 1, by omega⟩ 0 ≤ 1 := by
              have hsubL : Φ_f ⟨s - 1, by omega⟩ '' Icc 0 1 ⊆ Icc 0 1 := by
                simpa [wordMap_singleton] using (h_f.wordMap_mapsTo_X [⟨s -
                  1, by omega⟩]).image_subset
              exact (hsubL (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one))).2
            have hlt := haf (left_mem_Icc.mpr zero_le_one) hmem_f hs_pos
            rw [hcode_f] at h1; linarith
          have hg0_eq : Φ_g ⟨s - 1, by omega⟩ 0 = 1 := by
            have hsup_eq : sSup (Φ_g ⟨s - 1, by omega⟩ '' Icc 0 1) =
                max (Φ_g ⟨s - 1, by omega⟩ 0) (Φ_g ⟨s - 1, by omega⟩ 1) := by
              rw [← wordMap_singleton Φ_g ⟨s - 1, by omega⟩,
                h_g.wordMap_image_Icc_eq_Icc [⟨s - 1, by omega⟩], csSup_Icc min_le_max]
            conv_rhs => rw [← hsup1_g, hsup_eq]
            exact (max_eq_left (hfg_anti (left_mem_Icc.mpr zero_le_one)
              (right_mem_Icc.mpr zero_le_one) zero_lt_one).le).symm
          exact ⟨0, (ih (seqShift γ)).1 hshift0, hg0_eq⟩
  obtain ⟨C, _, ξ, hξ, hdiam⟩ := h_g.exists_diam_wordMap_le_pow
  have htend : Tendsto (fun m : ℕ ↦ C * ξ ^ m) atTop (𝓝 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2)
  intro γ
  refine ⟨fun h0 ↦ eq_of_forall_dist_le fun ε hε ↦ ?_, fun h1 ↦ eq_of_forall_dist_le fun ε hε ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    have hle_d := dist_le_diam_of_mem (h_g.isCompact_wordMap_image_X _).isBounded
      (h_g.codingMap_mem_wordMap_image γ m) ((hstep m γ).1 h0)
    have hd_bd : diam (wordMap Φ_g (seqRestrict γ m) '' Icc 0 1) ≤ C * ξ ^ m := by
      simpa [length_seqRestrict] using hdiam (seqRestrict γ m)
    exact hle_d.trans (hd_bd.trans hm.le)
  · obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    have hle_d := dist_le_diam_of_mem (h_g.isCompact_wordMap_image_X _).isBounded
      (h_g.codingMap_mem_wordMap_image γ m) ((hstep m γ).2 h1)
    have hd_bd : diam (wordMap Φ_g (seqRestrict γ m) '' Icc 0 1) ≤ C * ξ ^ m := by
      simpa [length_seqRestrict] using hdiam (seqRestrict γ m)
    exact hle_d.trans (hd_bd.trans hm.le)

private lemma adjacent_branch_collision_preserved {s : ℕ} (hs : 2 ≤ s)
    {Φ_f Φ_g : Fin s → ℝ → ℝ} {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f) (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g)
    (h_g_lim : h_g.limitSet = Icc 0 1)
    (hord_f : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_f i '' Icc 0 1) ≤ sInf (Φ_f ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hord_g : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_g i '' Icc 0 1) ≤ sInf (Φ_g ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hsig : SameBranchSignature Φ_f Φ_g)
    {a b : Fin s} (hba : b < a) {α β : ℕ → Fin s}
    (hcol : Φ_f a (h_f.codingMap α) = Φ_f b (h_f.codingMap β)) :
    Φ_g a (h_g.codingMap α) = Φ_g b (h_g.codingMap β) := by
  obtain ⟨_, _, hjoin_g⟩ := fullInterval_branch_endpoints hs h_g h_g_lim hord_g
  have hend := codingMap_endpoint_preserved hs h_f h_g h_g_lim hord_f hord_g hsig
  have hα_mem := h_f.codingMap_mem_X α; have hβ_mem := h_f.codingMap_mem_X β
  have hb_sup_le : Φ_f b (h_f.codingMap β) ≤ sSup (Φ_f b '' Icc 0 1) := by
    simpa [wordMap_singleton] using
      le_csSup (h_f.isCompact_wordMap_image_X [b]).bddAbove (mem_image_of_mem _ hβ_mem)
  have ha_inf_ge : sInf (Φ_f a '' Icc 0 1) ≤ Φ_f a (h_f.codingMap α) := by
    simpa [wordMap_singleton] using
      csInf_le (h_f.isCompact_wordMap_image_X [a]).bddBelow (mem_image_of_mem _ hα_mem)
  have ha_eq : a.1 = b.1 + 1 := by
    by_contra hne
    have hlt_mid : b.1 + 1 < a.1 := by have : b.1 < a.1 := hba; omega
    have hb1 : b.1 + 1 < s := by omega
    let m_idx : Fin s := ⟨b.1 + 1, hb1⟩
    have hinf_lt_sup : sInf (Φ_f m_idx '' Icc 0 1) < sSup (Φ_f m_idx '' Icc 0 1) := by
      rw [← wordMap_singleton Φ_f m_idx, h_f.wordMap_image_Icc_eq_Icc [m_idx], csInf_Icc, csSup_Icc]
      · exact min_lt_max.mpr (h_f.wordMap_endpoints_ne [m_idx])
      · exact min_le_max
      · exact min_le_max
    have h1 : sSup (Φ_f b '' Icc 0 1) ≤ sInf (Φ_f m_idx '' Icc 0 1) := hord_f b hb1
    have h_sup_inf : sSup (Φ_f m_idx '' Icc 0 1) ≤ sInf (Φ_f a '' Icc 0 1) :=
      h_f.sSup_le_sInf_wordMap_of_ordered hord_f (show m_idx < a from hlt_mid)
    linarith [h1, h_sup_inf, hinf_lt_sup, hb_sup_le, ha_inf_ge, hcol]
  have ha_fin : a = ⟨b.1 + 1, by omega⟩ := Fin.ext ha_eq
  rw [ha_fin] at *
  have hsup_eq_inf_f : sSup (Φ_f b '' Icc 0 1) = sInf (Φ_f ⟨b.1 + 1, by omega⟩ '' Icc 0 1) :=
    le_antisymm (hord_f b _) (by linarith)
  have hfb_eq_sup : Φ_f b (h_f.codingMap β) = sSup (Φ_f b '' Icc 0 1) := by linarith
  have hfa_eq_inf : Φ_f ⟨b.1 + 1, by omega⟩ (h_f.codingMap α) =
      sInf (Φ_f ⟨b.1 + 1, by omega⟩ '' Icc 0 1) := by linarith
  have hgb_eq_sup : Φ_g b (h_g.codingMap β) = sSup (Φ_g b '' Icc 0 1) := by
    rcases by simpa [wordMap_singleton] using h_f.strictMonoOn_or_strictAntiOn_wordMap [b]
      with ⟨_, hmf⟩ | ⟨_, haf⟩
    · have hmg : StrictMonoOn (Φ_g b) (Icc 0 1) :=
        (branch_strictMonoOn_iff h_g b).mpr ((hsig b).mp ((branch_strictMonoOn_iff h_f b).mp hmf))
      have hβ1 : h_f.codingMap β = 1 := by
        by_contra hne1
        have hlt := hmf hβ_mem (right_mem_Icc.mpr zero_le_one) (lt_of_le_of_ne hβ_mem.2 hne1)
        have hle : Φ_f b 1 ≤ sSup (Φ_f b '' Icc 0 1) := by
          simpa [wordMap_singleton] using
            le_csSup (h_f.isCompact_wordMap_image_X [b]).bddAbove
              (mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one))
        linarith
      rw [(hend β).2 hβ1, ← wordMap_singleton Φ_g b, h_g.wordMap_image_Icc_eq_Icc [b],
        csSup_Icc min_le_max]
      simpa [wordMap_singleton] using
        (max_eq_right (hmg (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          zero_lt_one).le).symm
    · have hag : StrictAntiOn (Φ_g b) (Icc 0 1) := by
        rw [branch_strictAntiOn_iff h_g]
        by_contra hle; push Not at hle
        have hlt_g : Φ_g b 0 < Φ_g b 1 :=
          lt_of_le_of_ne hle (by simpa [wordMap_singleton] using h_g.wordMap_endpoints_ne [b])
        exact not_lt.mpr ((hsig b).mpr hlt_g).le ((branch_strictAntiOn_iff h_f b).mp haf)
      have hβ0 : h_f.codingMap β = 0 := by
        by_contra hne0
        have hlt := haf (left_mem_Icc.mpr zero_le_one) hβ_mem
          (lt_of_le_of_ne hβ_mem.1 (Ne.symm hne0))
        have hle : Φ_f b 0 ≤ sSup (Φ_f b '' Icc 0 1) := by
          simpa [wordMap_singleton] using
            le_csSup (h_f.isCompact_wordMap_image_X [b]).bddAbove
              (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one))
        linarith
      rw [(hend β).1 hβ0, ← wordMap_singleton Φ_g b, h_g.wordMap_image_Icc_eq_Icc [b],
        csSup_Icc min_le_max]
      simpa [wordMap_singleton] using
        (max_eq_left (hag (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          zero_lt_one).le).symm
  have hga_eq_inf : Φ_g ⟨b.1 + 1, by omega⟩ (h_g.codingMap α) =
      sInf (Φ_g ⟨b.1 + 1, by omega⟩ '' Icc 0 1) := by
    let a' : Fin s := ⟨b.1 + 1, by omega⟩
    rcases by simpa [wordMap_singleton] using h_f.strictMonoOn_or_strictAntiOn_wordMap [a']
      with ⟨_, hmf⟩ | ⟨_, haf⟩
    · have hmg : StrictMonoOn (Φ_g a') (Icc 0 1) :=
        (branch_strictMonoOn_iff h_g a').mpr
          ((hsig a').mp ((branch_strictMonoOn_iff h_f a').mp hmf))
      have hα0 : h_f.codingMap α = 0 := by
        by_contra hne0
        have hlt := hmf (left_mem_Icc.mpr zero_le_one) hα_mem
          (lt_of_le_of_ne hα_mem.1 (Ne.symm hne0))
        have hle : sInf (Φ_f a' '' Icc 0 1) ≤ Φ_f a' 0 := by
          simpa [wordMap_singleton] using
            csInf_le (h_f.isCompact_wordMap_image_X [a']).bddBelow
              (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one))
        linarith
      rw [(hend α).1 hα0, ← wordMap_singleton Φ_g a', h_g.wordMap_image_Icc_eq_Icc [a'],
        csInf_Icc min_le_max]
      simpa [wordMap_singleton] using
        (min_eq_left (hmg (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          zero_lt_one).le).symm
    · have hag : StrictAntiOn (Φ_g a') (Icc 0 1) := by
        rw [branch_strictAntiOn_iff h_g]
        by_contra hle; push Not at hle
        have hlt_g : Φ_g a' 0 < Φ_g a' 1 :=
          lt_of_le_of_ne hle (by simpa [wordMap_singleton] using h_g.wordMap_endpoints_ne [a'])
        exact not_lt.mpr ((hsig a').mpr hlt_g).le ((branch_strictAntiOn_iff h_f a').mp haf)
      have hα1 : h_f.codingMap α = 1 := by
        by_contra hne1
        have hlt := haf hα_mem (right_mem_Icc.mpr zero_le_one) (lt_of_le_of_ne hα_mem.2 hne1)
        have hle : sInf (Φ_f a' '' Icc 0 1) ≤ Φ_f a' 1 := by
          simpa [wordMap_singleton] using
            csInf_le (h_f.isCompact_wordMap_image_X [a']).bddBelow
              (mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one))
        linarith
      rw [(hend α).2 hα1, ← wordMap_singleton Φ_g a', h_g.wordMap_image_Icc_eq_Icc [a'],
        csInf_Icc min_le_max]
      simpa [wordMap_singleton] using
        (min_eq_right (hag (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          zero_lt_one).le).symm
  rw [hga_eq_inf, hgb_eq_sup, hjoin_g b _]

/-- When `h_f` and `h_g` have ordered branches on `[0, 1]` with the same signature and
`h_g.limitSet = Icc 0 1`, `h_f.codingMap ω ≤ h_f.codingMap η → h_g.codingMap ω ≤ h_g.codingMap η`
for all `ω, η : ℕ → Fin s`. -/
theorem codingMap_le_of_sameBranchSignature {s : ℕ} (hs : 2 ≤ s)
    {Φ_f Φ_g : Fin s → ℝ → ℝ} {V_f V_g : Set ℝ}
    (h_f : IsConformalIFS Φ_f (Icc 0 1) V_f) (h_g : IsConformalIFS Φ_g (Icc 0 1) V_g)
    (h_g_lim : h_g.limitSet = Icc 0 1)
    (hord_f : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_f i '' Icc 0 1) ≤ sInf (Φ_f ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hord_g : ∀ i : Fin s, (hi : i.1 + 1 < s) →
      sSup (Φ_g i '' Icc 0 1) ≤ sInf (Φ_g ⟨i.1 + 1, hi⟩ '' Icc 0 1))
    (hsig : SameBranchSignature Φ_f Φ_g)
    {ω η : ℕ → Fin s} (hle : h_f.codingMap ω ≤ h_f.codingMap η) :
    h_g.codingMap ω ≤ h_g.codingMap η := by
  by_contra hgt; push Not at hgt
  have hne_seq : ω ≠ η := fun heq ↦ by subst heq; exact lt_irrefl _ hgt
  have hex_diff : ∃ n : ℕ, ω n ≠ η n := by
    by_contra hall; push Not at hall; exact hne_seq (funext hall)
  let k : ℕ := Nat.find hex_diff
  have hk_ne : ω k ≠ η k := Nat.find_spec hex_diff
  have hk_eq : seqRestrict ω k = seqRestrict η k := by
    refine List.ext_getElem (by simp [length_seqRestrict]) fun j hj _ ↦ ?_
    rw [length_seqRestrict] at hj
    rw [seqRestrict_apply_lt ω hj, seqRestrict_apply_lt η hj]
    by_contra hne_j; exact Nat.find_min hex_diff hj hne_j
  let u : Word (Fin s) := seqRestrict ω k
  have hf_ω : h_f.codingMap ω =
      wordMap Φ_f u (Φ_f (ω k) (h_f.codingMap (seqShift^[k + 1] ω))) :=
    codingMap_eq_wordMap_succ h_f ω k
  have hf_η : h_f.codingMap η =
      wordMap Φ_f u (Φ_f (η k) (h_f.codingMap (seqShift^[k + 1] η))) := by
    have h1 := codingMap_eq_wordMap_succ h_f η k
    rw [← hk_eq] at h1
    exact h1
  have hg_ω : h_g.codingMap ω =
      wordMap Φ_g u (Φ_g (ω k) (h_g.codingMap (seqShift^[k + 1] ω))) :=
    codingMap_eq_wordMap_succ h_g ω k
  have hg_η : h_g.codingMap η =
      wordMap Φ_g u (Φ_g (η k) (h_g.codingMap (seqShift^[k + 1] η))) := by
    have h1 := codingMap_eq_wordMap_succ h_g η k
    rw [← hk_eq] at h1
    exact h1
  have hx_f_ω : Φ_f (ω k) (h_f.codingMap (seqShift^[k + 1] ω)) ∈ Icc (0 : ℝ) 1 := by
    simpa [wordMap_singleton] using h_f.wordMap_mapsTo_X [ω k] (h_f.codingMap_mem_X _)
  have hx_f_η : Φ_f (η k) (h_f.codingMap (seqShift^[k + 1] η)) ∈ Icc (0 : ℝ) 1 := by
    simpa [wordMap_singleton] using h_f.wordMap_mapsTo_X [η k] (h_f.codingMap_mem_X _)
  have hx_g_ω : Φ_g (ω k) (h_g.codingMap (seqShift^[k + 1] ω)) ∈ Icc (0 : ℝ) 1 := by
    simpa [wordMap_singleton] using h_g.wordMap_mapsTo_X [ω k] (h_g.codingMap_mem_X _)
  have hx_g_η : Φ_g (η k) (h_g.codingMap (seqShift^[k + 1] η)) ∈ Icc (0 : ℝ) 1 := by
    simpa [wordMap_singleton] using h_g.wordMap_mapsTo_X [η k] (h_g.codingMap_mem_X _)
  have hmono_iff := wordMap_strictMonoOn_iff_of_sameBranchSignature h_f h_g hsig u
  rcases h_f.strictMonoOn_or_strictAntiOn_wordMap u with ⟨_, hmf⟩ | ⟨_, haf⟩
  · have hmg : StrictMonoOn (wordMap Φ_g u) (Icc 0 1) := hmono_iff.mp hmf
    rcases lt_trichotomy (ω k) (η k) with hlt_k | heq_k | hgt_k
    · have hle_g := hmg.monotoneOn hx_g_ω hx_g_η
        (branch_le_of_lt_fin h_g hord_g hlt_k (h_g.codingMap_mem_X _) (h_g.codingMap_mem_X _))
      rw [← hg_ω, ← hg_η] at hle_g; exact not_lt.mpr hle_g hgt
    · exact hk_ne heq_k
    · have hle_f := hmf.monotoneOn hx_f_η hx_f_ω
        (branch_le_of_lt_fin h_f hord_f hgt_k (h_f.codingMap_mem_X _) (h_f.codingMap_mem_X _))
      rw [← hf_η, ← hf_ω] at hle_f
      have heq_f : h_f.codingMap ω = h_f.codingMap η := le_antisymm hle hle_f
      rw [hf_ω, hf_η] at heq_f
      have heq_sub_g := adjacent_branch_collision_preserved hs h_f h_g h_g_lim hord_f hord_g hsig
        hgt_k (hmf.injOn hx_f_ω hx_f_η heq_f)
      have heq_g : h_g.codingMap ω = h_g.codingMap η := by rw [hg_ω, hg_η, heq_sub_g]
      linarith
  · have hag : StrictAntiOn (wordMap Φ_g u) (Icc 0 1) := by
      rcases h_g.strictMonoOn_or_strictAntiOn_wordMap u with ⟨_, hmg⟩ | ⟨_, hag'⟩
      · exact absurd (hmono_iff.mpr hmg (left_mem_Icc.mpr zero_le_one)
          (right_mem_Icc.mpr zero_le_one) zero_lt_one)
          (not_lt.mpr (haf (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
            zero_lt_one).le)
      · exact hag'
    rcases lt_trichotomy (ω k) (η k) with hlt_k | heq_k | hgt_k
    · have hle_f := haf.antitoneOn hx_f_ω hx_f_η
        (branch_le_of_lt_fin h_f hord_f hlt_k (h_f.codingMap_mem_X _) (h_f.codingMap_mem_X _))
      rw [← hf_η, ← hf_ω] at hle_f
      have heq_f : h_f.codingMap ω = h_f.codingMap η := le_antisymm hle hle_f
      rw [hf_ω, hf_η] at heq_f
      have heq_sub_g := (adjacent_branch_collision_preserved hs h_f h_g h_g_lim hord_f hord_g hsig
        hlt_k (haf.injOn hx_f_ω hx_f_η heq_f).symm).symm
      have heq_g : h_g.codingMap ω = h_g.codingMap η := by rw [hg_ω, hg_η, heq_sub_g]
      linarith
    · exact hk_ne heq_k
    · have hle_g := hag.antitoneOn hx_g_η hx_g_ω
        (branch_le_of_lt_fin h_g hord_g hgt_k (h_g.codingMap_mem_X _) (h_g.codingMap_mem_X _))
      rw [← hg_ω, ← hg_η] at hle_g; exact not_lt.mpr hle_g hgt

end SameSignature

end Papers.arxiv_2509_11527
